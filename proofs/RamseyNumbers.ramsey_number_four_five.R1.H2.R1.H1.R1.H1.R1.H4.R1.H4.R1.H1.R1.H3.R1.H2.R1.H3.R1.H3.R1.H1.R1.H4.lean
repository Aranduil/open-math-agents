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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 946323) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 486176) = true := by decide
private def sub_pt_0 : List Nat := [0x5e04b0003e04b02b7c72301b7c723, 0x230630000b063000070630007604b, 0xe063000310630002906300019063, 0x320630002a0630001a06300026063, 0x38063000640630002c06300062063, 0x1002718b000571630002f16300068063, 0x1000f38b1c00f28b1c06518b1005318b, 0x49471000314710002d47101800f38b, 0x4967100039671000554710004d4710, 0x418710003d871000556710004d6710, 0x3da71000558710004d871000498710, 0x3dc7100055a7100049a7100041a710, 0x55c710004dc7100049c7100041c710, 0x4a07100055e710004de7100049e710, 0x5e4710005a471000560710004e0710, 0x4d481000494810002d481000566710, 0x556810004d68100049681000554810, 0x49a81000558810004d881000498810, 0x55c810004dc8100049c810004da810, 0x4a08100055e810004de8100049e810, 0x5e4810005a481000560810004e0810, 0x568810005e68100056681000526810, 0x59491000314910002d4910005aa810, 0x5969100039691000356910005d4910, 0x41a910003da910005d8910005d6910, 0x59c910003dc910005da9100059a910, 0x5a0910005de9100059e910005dc910, 0x566910005e4910005a4910005e0910, 0x556a1000496a10005aa910005e6910, 0x4d8a1000498a10005d6a1000596a10, 0x5e4a10005a4a1000598a1000558a10, 0x55ab100049ab10005aaa10005e6a10, 0x5e4b10005a4b10004dcb100049cb10, 0x55ec100049ec10005aab10005e6b10, 0x5e4c10005a4c10004e0c10004a0c10, 0x4ded100049ed10005aac10005e6c10, 0x5a4d1000560d10004e0d10004a0d10, 0x49ee10005aad10005e6d10005e4d10, 0x5a4e1000560e10004e0e10004a0e10, 0x5a4f10005aae10005e6e10005e4e10, 0x5a5010005aaf10005e6f10005e4f10, 0x569310005ab010005e7010005e5010, 0x55461800454618005ab410005e9310, 0x45861800456618005d461800594618, 0x45e6180045c618004da6180045a618, 0x526618005e4618005a461800460618, 0x5a861800568618005e661800566618, 0x55481800454818005aa618005e8618, 0x45881800456818005d481800594818, 0x45c8180059a818004da8180045a818, 0x5a4818004608180045e818004dc818, 0x5e68180056681800526818005e4818, 0x5aa818005e8818005a881800568818, 0x456918005d49180059491800454918, 0x45a91800458918005d691800596918, 0x59c9180045c918005da9180059a918, 0x5de9180059e9180045e918005dc918, 0x568918005e69180052691800460918, 0x456a18005aa918005e8918005a8918, 0x458a18005d6a1800596a1800556a18, 0x5e6a1800566a18005d8a1800598a18, 0x5dab180059ab180045ab18005aaa18, 0x566b18005dcb180059cb180045cb18, 0x59ec180045ec18005aab18005e6b18, 0x5aac18005e6c1800566c1800460c18, 0x5ded180059ed18004ded180045ed18, 0x566d18005e0d18005a0d1800460d18, 0x460e180045ee18005aad18005e6d18, 0x566f18005aae18005e6e1800566e18, 0x5e701800567018005aaf18005e6f18, 0x5ab418005e931800569318005ab018, 0x3565200051452000454520002d4520, 0x3da520004585200051652000456520, 0x45e5200045c5200051a5200045a520, 0x568520005e6520004605200051e520, 0x2d4720005aa520005e8520005a8520, 0x356720005d47200059472000314720, 0x3d8720005d67200059672000396720, 0x41a720003da720005d872000598720, 0x59c720003dc720005da7200059a720, 0x5e0720005de7200059e720005dc720, 0x5e672000566720005e4720005a4720, 0x59492000454920005aa720005e8720, 0x5d69200059692000456920005d4920, 0x5da9200059a9200045a92000458920, 0x5de9200059e9200045e9200045c920, 0x5a8920005689200052692000460920, 0x5d6a2000596a2000456a20005e8920, 0x5a8a20005e4a20005d8a2000458a20, 0x5dab200059ab200045ab20005e8a20, 0x5e8b20005a8b200059cb200045cb20, 0x460c20005dec200059ec200045ec20, 0x59ed200045ed20005e8c20005a8c20, 0x5e0d20005a0d2000460d20005ded20, 0x59ee200045ee20005e8d20005a8d20, 0x5e8e20005a8e2000460e20005dee20, 0x5a902000569020005e8f20005a8f20, 0x5ab420005e932000569320005e9020, 0x496628004566280049462800454628, 0x45c6280049a6280045a62800458628, 0x5a4628004606280049e6280045e628, 0x568628005e662800526628005e4628, 0x49482800454828005aa628005e8628, 0x516828004968280045682800514828, 0x45c8280049a8280045a82800458828, 0x5a4828004608280049e8280045e828, 0x5a88280056882800526828005e4828, 0x516a2800496a2800456a28005e8828, 0x49ab280045ab2800498a2800458a28, 0x49ec280045ec280049cb280045cb28, 0x568c2800526c28004a0c2800460c28, 0x4a0d2800460d280049ed280045ed28, 0x49ee280045ee2800568d28004e0d28, 0x526e28004a0e2800460e280055ee28, 0x314730002d47300056932800526f28, 0x4d6730004967300055473000494730, 0x558730004d87300049873000556730, 0x49c730003dc7300049a7300041a730, 0x4de7300049e7300055c730004dc730, 0x560730004e0730004a07300055e730, 0x5e673000566730005e4730005a4730, 0x556a3000496a3000456a30005aa730, 0x5a4a3000498a3000458a3000596a30, 0x49ab300045ab3000568a30005e4a30, 0x5a4b300049cb300045cb300059ab30, 0x55ec300049ec300045ec30005e4b30, 0x568c30005e4c30004a0c3000460c30, 0x460d300055ed300049ed300045ed30, 0x5a4d3000560d30004e0d30004a0d30, 0x460e300049ee300045ee30005e4d30, 0x5a4f3000526e30005a4e30004a0e30, 0x569330005e5030005a5030005e4f30, 0x556a3800496a38005ab430005e9330, 0x558a3800498a38005d6a3800596a38, 0x5e4a38005a4a38005d8a3800598a38, 0x55ab380049ab38005aaa3800566a38, 0x59cb380055cb38004dcb380049cb38, 0x5e6b3800566b38005e4b38005a4b38, 0x55ec38004dec380049ec38005aab38, 0x4e0c38004a0c38005dec380059ec38, 0x5e6c3800566c38005e4c38005a4c38, 0x55ed38004ded380049ed38005aac38, 0x560d38004e0d38004a0d380059ed38, 0x566d38005e4d38005a4d38005e0d38, 0x4dee380049ee38005aad38005e6d38, 0x4a0e38005dee380059ee380055ee38, 0x5e4e38005a4e3800560e38004e0e38, 0x5a4f38005aae38005e6e3800566e38, 0x5aaf38005e6f3800566f38005e4f38, 0x5e703800567038005e5038005a5038, 0x5ab438005e933800569338005ab038, 0x556a4000516a4000496a4000456a40, 0x5a4a4000518a4000498a4000458a40, 0x45ab40005e8a4000568a40005e4a40, 0x45cb400055ab40004dab400049ab40, 0x5e4b400051cb40004dcb400049cb40, 0x460c400049ec400045ec4000526b40, 0x45ed4000568c4000526c40004a0c40, 0x55ed400051ed40004ded400049ed40, 0x5a4d40004e0d40004a0d4000460d40, 0x45ee40005a8d4000568d40005e4d40, 0x4a0e4000460e400051ee400049ee40, 0x5e4f40005a4f4000568e4000526e40, 0x5e8f40005a8f4000568f4000526f40, 0x5e9340005693400056904000527040, 0x5d6a4800596a4800456a48005ab440, 0x45ab48005d8a4800598a4800458a48, 0x5dcb480059cb480045cb48005dab48, 0x59ed480045ed4800460c480045ec48, 0x5e0d48005a0d4800460d48005ded48, 0x460e48005dee480059ee480045ee48, 0x5e4b50005a4b50005e934800569348, 0x5a8b5000568b50005e6b5000566b50, 0x5e4c50005a4c50005aab50005e8b50, 0x5a8c5000568c50005e6c5000566c50, 0x5e935000569350005aac50005e8c50, 0x526d58005e4d58005a4d58005ab450, 0x5a8d5800568d58005e6d5800566d58, 0x5e4e58005a4e58005aad58005e8d58, 0x568e58005e6e5800566e5800526e58, 0x569358005aae58005e8e58005a8e58, 0x5e4f60005a4f60005ab458005e9358, 0x568f60005e6f6000566f6000526f60, 0x5a5060005aaf60005e8f60005a8f60, 0x5e70600056706000527060005e5060, 0x5ab060005e9060005a906000569060, 0x5a4f68005ab460005e936000569360, 0x5e6f6800566f6800526f68005e4f68, 0x5aaf68005e8f68005a8f6800568f68, 0x56706800527068005e5068005a5068, 0x5e9068005a906800569068005e7068, 0x5ab468005e936800569368005ab068, 0x566f7000526f70005e4f70005a4f70, 0x5e8f70005a8f7000568f70005e6f70, 0x527070005e5070005a5070005aaf70, 0x5a907000569070005e707000567070, 0x5e937000569370005ab070005e9070, 0x5ab478005e937800569378005ab470, 0x9906201005ab480005e938000569380, 0xb9062010b1062010a9062010a106201, 0xb1462010a9462010a14620109946201, 0xa9882010a188201099882010b946201, 0x9ca22010bd8a2010b9882010b188201, 0xbd622010b4e22010aca22010a4a2201, 0xb4c83010ac8830109c883010bda2201, 0xb1ca3010a9ca3010a1ca301099ca301, 0xaa0c40109a0c4010920c4010b9ca301, 0xac8c40109c8c4010ba0c4010b20c401, 0xac904010a49040109c904010b4cc401, 0xa24e50109a4e5010bd504010b4d0401, 0xbd8e5010ba4e5010b24e5010aa4e501, 0xbd525010b4d25010ac9250109c92501, 0xb2506010aa5060109a5060109250601, 0xac906010a49060109c906010ba50601, 0x9c926010bd906010bd506010b4d0601, 0xbd526010b4d26010ac926010a492601, 0xb2507010aa507010a25070109a50701, 0xbda27010bd627010b4e27010ba50701, 0x6a883110bd528010ac9280109c92801, 0x62c83110828831107a8831107288311, 0x730831106b08311082c831107ac8311, 0x728a31106a8a311083c831107348311, 0x7aca311062ca3110828a31107a8a311, 0x734a3110730a31106b0a311082ca311, 0xa3943110a35431107354311083ca311, 0xa3163110a4143110a3d4311083d4311, 0x73583110a4163110a3d6311083d6311, 0xa41e3110a39a3110a3983110a358311, 0x828c41107a8c4110728c41106a8c411, 0x6b0c411082cc41107acc411062cc411, 0x7354411083cc4110734c4110730c411, 0xab9441109b944110ab5441109b54411, 0xac1441109c1441109bd4411083d4411, 0x735841109c1641109bd6411083d6411, 0xab9a41109b9a4110ab9841109b98411, 0xb35451109b54511073545110ac1e411, 0xb4145110bbd4511083d45110bb54511, 0xb3d65110bb165110b3165110bc14511, 0xb358511073585110bc165110b416511, 0xbc1e5110bb9a5110b39a5110b398511, 0xbb546110b3546110a35461107354611, 0xb4146110bbd46110b3d46110bb94611, 0xb4166110b3d66110bb166110bc14611, 0xb3986110b358611073586110bc16611, 0xb41e6110bb9a6110b39a6110bb98611, 0x939441909354419073544190bc1e611, 0x931641909414419093d4419083d4419, 0x735841909416419093d6419083d6419, 0x941e4190939a4190939841909358419, 0x828e51907a8e5190728e51906a8e519, 0x6b0e519082ce51907ace519062ce519, 0x83ce5190734e5190b30e5190730e519, 0xbc16519083d6519083d451907354519, 0xa3947190a3547190735471907358519, 0xa3167190a4147190a3d4719083d4719, 0x73587190a4167190a3d6719083d6719, 0xa41e7190a39a7190a3987190a358719, 0x829062107a906210729062106a90621, 0x6b10621082d062107ad0621062d0621, 0x7354621083d06210735062107310621, 0xab9462109b946210ab5462109b54621, 0xac1462109c1462109bd4621083d4621, 0x9bd6621083d66210ab1662109b16621, 0x73586210ac1662109c166210abd6621, 0xac1e62109b9a6210ab9862109b98621, 0x9b948210ab5482109b5482107354821, 0xabd482109bd4821083d48210ab94821, 0xab1682109b168210ac1482109c14821, 0xac1682109c1682109bd6821083d6821, 0x9b988210ab5882109b5882107358821, 0x6a927290ac1e8210ab9a8210ab98821, 0x62d27290829272907a9272907292729, 0x731272906b12729082d272907ad2729, 0xb35472907354729083d272907352729, 0xb4147290b3d4729083d47290bb94729, 0xb3d6729083d67290bb167290b316729, 0xb3987290b3587290bc167290b416729, 0xbc1e7290b41e7290bb9a7290b39a729, 0x9b949290ab5492909b5492907354929, 0x9c1492909bd4929083d49290ab94929, 0x83d69290ab1692909b169290ac14929, 0x73589290ac1692909c1692909bd6929, 0x9b9a92909b989290ab5892909b58929, 0x7a928310729283106a928310ab9a929, 0x82d283107ad2831062d283108292831, 0x83d2831073528310731283106b12831, 0xb414831083d48310bb9483107354831, 0xbd96831083d68310b3168310bc14831, 0xbc1e8310bb9a8310b39a83107358831, 0xa35493109b54931073549310bda0831, 0x9bd4931083d493109b949310ab54931, 0xa31693109b1693109c149310a3d4931, 0xabd693109bd6931083d69310ab16931, 0x73589310ac169310a41693109c16931, 0x9b989310ab589310a35893109b58931, 0x6a928390ac1e9310a39a9310ab98931, 0x62d28390829283907a9283907292839, 0x731283906b12839082d283907ad2839, 0xb35483907354839083d283907352839, 0x83d48390bb948390b3948390bb54839, 0xbc148390b4148390bbd48390b3d4839, 0xbbd68390b3d6839083d68390b316839, 0xb358839073588390bc168390b416839, 0xb39a8390bb988390b3988390bb58839, 0xa3549390bc1e8390b41e8390bb9a839, 0x83d69390a3169390a3d49390a394939, 0xa358939073589390a4169390a3d6939, 0xab5494109b54941073549410a398939, 0x9bd4941083d49410ab9494109b94941, 0x83d694109b1694109c149410abd4941, 0x73589410ac1694109c1694109bd6941, 0xab9894109b989410ab5894109b58941, 0x521820004a182000421820ac1e941, 0x4b9820006a182000621820005a182, 0x6b982000639820005b98200053982, 0x649820005c182000541820004c182, 0x542020004c2020006e1820006d982, 0x6e2020006da0200064a020005c202, 0x5b282000532820004b28200043282, 0x542820004c2820006b28200063282, 0x6e2820006da8200064a820005c282, 0x64b020005c302000543020004c302, 0x543820004c3820006e3020006db02, 0x6e3820006db8200064b820005c382, 0x6390a0005b90a0005390a0004b90a, 0x5c10a0005410a0004c10a0006b90a, 0x4328a0006e10a0006d90a0006490a, 0x6328a0005b28a0005328a0004b28a, 0x5ba8a00053a8a0004ba8a0006b28a, 0x5428a0004c28a0006ba8a00063a8a, 0x6e28a0006da8a00064a8a0005c28a, 0x64b0a0005c30a0005430a0004c30a, 0x5438a0004c38a0006e30a0006db0a, 0x6e38a0006db8a00064b8a0005c38a, 0x5a192000521920004a19200042192, 0x541920004c1920006a19200062192, 0x6e1920006d992000649920005c192, 0x64a120005c212000542120004c212, 0x543920004c3920006e2120006da12, 0x4ba1a0006e3920006db9200064b92, 0x5421a0004c21a0005ba1a00053a1a, 0x6e21a0006da1a00064a1a0005c21a, 0x64b9a0005c39a0005439a0004c39a, 0x6dba2000543a20006e39a0006db9a, 0x5c32a0005432a0004c32a0006e3a2, 0x4c3aa0006e32a0006db2a00064b2a, 0x6dbaa00064baa0005c3aa000543aa, 0x240000000c000000040006e3aa, 0x9a40000067c0000067400000034, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xabc00000ab400000a6c00000a5c, 0xff400000aec00000adc00000ac4, 0x102c000010240000101400000ffc, 0x10540000104c0000104400001034, 0x110400001084000010740000105c, 0x112c00001124000011140000110c, 0x1154000011440000113c00001134, 0x11740000116c000011640000115c, 0x11a4000011940000118c00001184, 0x122400001214000011c4000011bc, 0x1274000012640000124c0000123c, 0x133c000013340000132c00001324, 0x1374000013640000135c00001344, 0x13a4000013940000138c00001384, 0x13d4000013c4000013bc000013b4, 0x143c000013fc000013ec000013dc, 0x145c000014540000144c00001444, 0x149c000014840000146c00001464, 0x14d4000014cc000014b4000014ac, 0x154c000014f4000014ec000014e4, 0x156c000015640000155c00001554, 0x15c4000015ac000015940000157c, 0x1604000015f4000015dc000015d4, 0x165c000016540000161c00001614, 0x167c000016740000166c00001664, 0x16a40000169c0000168c00001684, 0x16e4000016d4000016cc000016bc, 0x170c00001704000016f4000016ec, 0x172c000017240000171c00001714, 0x177c000017740000176c00001764, 0x179c000017940000178c00001784, 0x17c4000017b4000017ac000017a4, 0xee0000015d000017dc000017d4, 0x31e]
private def sub_c_0_0 : List Nat := [0x2a04409ddf022002efddcbbe002c25e102a054005a302956c00559ab75697f55900180ed1e04c0a002aed5e601810005a3c0580c00598aa380800550626c52b0598001642c9550b2966acb55bab4bfaa8000b2b65acc596, 0xc14002ace045ecbfd76d5c5d8bd6b3e090018117fe08001816d1d59ab6bdb03800c0768ead813c0d56c0058702b78703000ab38117fac3ab8b0ac25635f8bee995e1000bc979d2cb080028e58702a00008d85b0c04c00584, 0xae600302e03b47566adaf5ab600303e0cc0b80ed1d59c1b814002c35854cb06800c0768eae60300180ed1e08c0600301d5bb4782f06000ab3813046095ed5717ae0aa50bcd79567c160030260a5934cb05000591572af2ff, 0xae2322bf800ae35cac1d710015c6b7572b055c400573bff5c6c0d710015c6ffd80ae600300e00aff5c4005ffade2ceb8000ae55beb8d6f0017feb756fae15bc005ffadd5beb7800bff5bab7000ae7802b9572001806ffd73, 0xae75b996576658002b95ff6595d596000c03802ba32c0018019632d65c2a054000c02d9f02800b46b569be03000b596a536b4600299d34a6ab529a000bb6036c1800ab7606c1000ae15fec0477b02002ffd731bf600005ff, 0xa95e40032d3c35e00060065f5dc006006635d80032d1500eeba800c02da2ba00065a2a01e32e0002a19657c65a0019656eae75ed960006595beb8d7a65800196600c035e596000ae35bd96578658001965ffae55dd96000, 0x6d2d5abd0e607aca0a3b4552ad5d088bc6c0c74ad8e60015d997369af4d2ebcd770aed5854b6155ad80cba1166ad5c731ad64439800605ae8971b134835b5e80034b6ca6b4d6800c002a197b310e21bc2a0576d2da4000a8, 0x65d816bb83d0acd85ab000aeb5dabbb2e6ca1c54994766a00300e00150cb41db31078d9437b6765e2a5b0b5207a78d9414a28ec7d94b453c23494ab5e63ad68ada116ba51c000a80deab40032963f5d997605aee2a6bc857, 0x6c15e6bd8b72b4ccd8eb431a26540032cafc2dccab3916e001968a86595f596000c002a197b310a815da157b000cb4a2aad0015d6bb32ec0a972bb8a963eca6bc1e51ccd95568716bccd5b135665056d93b1d17839800576, 0x7a79594945666d102a36568c1c5b0b47af857593a1016ec745b800658cb45460065ecc41e0546ca1c5afd7e1d4ce495b3f16e3a5adb243502dc003626906aabe000aeb5d997605aee2a4732ad294d01943560e21c1b2d7a, 0x6461c0ad83d6c2d1ebe070001803008a865a0ed9883c6cecbc5494a63eca4f09e5178d61a9b270a856dae8bc0018002a3310dc4ac2a00007614db212b0000f02a06f6ca15000600c02cb45403b6620f1b3a5c65e2a58f33c, 0x78d9437b673c2795ae35d6b484437800ae95d7028bc6535e0f2b58178002ba60555a529a20bc000cb4546000e00ed97b31152c9d8e8bc176cf05b800c00cb454601076cc41e3674b8cbc548b72942f194b1d64479496353, 0x6d09702b8566cad183895d68ed88d51a8000c7d9212d32a002ba6054b8d8aba86f3caca556d77aec2a593b434215e5afb6555c51400575aeccbb02d7732a2dc5e33c6a75e4a515b6caca4378710de00300e00150cb41db31, 0xc0a575a314a2b6c7d94b5317c2f800574aeb814379e5652ab4a5354aec971b11453c22f108d792bad94f0800ae9816ba86f3caca4a5576178d1abca110015debb1951a8c79999a86ac331a115a3c2001968a8c020f1b383d, 0xc0a1bcf2b544b87859b34855ca54a2d75aef5d9b28711d4575afb3967c78ccbb4732e002ba575aec1c05e0b74223a2bc95d6d6ab800574c0a1bcf2b54aeb5debb25c3c26b4d62956d21c45b94769e2fabe1e10015d038575, 0xcb4f11e2001807000a865a0edb403c6604adb23440b24ac0032d1504ad57000c00cc0f08006c4d20d6197001805b3145001816ba25caea1bebb5773caca5aa2ad3c2cd9a42ae52a514cb857af6569afb613c615c00574, 0x1d0002bb1e1154ca9900bd1a63a993b466d656c6980065d5d95732328cca9901e217ad5d9b00065a518a3000aeb5d0a2a5b694d90cbb2e3c21655712b674d0cadb536c6c7d9180065c788f0d766555d4a283d3c65219331f, 0x694d912d99703606c0032e3c35d85557555c164a28d263ac88969ac646519951e43c4d45abb58424d7da081b036002b757303606c0032eaed5d4a29e10b2ab99b0d21a6520a33422563399a31c25e0f4740d2000cdda48e8, 0x6c4d0d8e3262b857467b603c6061a48180015d59eb450dc848cd293638c9993b386c4060693336444b00c000670d28748d20017feb781803000300b2d1518001db68078cc02c85668a1b8000a80dc15c0005765d5daba945, 0x178970730d32b95e9b136966a34c0001b0315d99757417839b02a5caee2a4a505955a1bcf2b276868414ab591a6001498566c4c799415c64ec745d8590015d6ba32e3c21c82b8aa28a96da8b6a3c41659514828cd0949856, 0x1d40000dd76aea514f087264c1b81eb631d40000db2eaec15cf08726bc789953602ba3a4000a80a614c0001b65d5daba9450ae784393536bc78995148676c982b0e800034c2a054000cb4540540a80000d818aeccbb02d74, 0x1702e00001b65d5daba9453c21c8ae0e91d4790f1b2a692d8cc38d00dcc7037000aea516ba32e6545200c0533c21c85515c2bacf5a2b606aa668680d2256c8868000640c949712b00006cae32eaec15c751872b4ca9ae1e2, 0x1d23a1093591d4c98a432a6402f4370000375daba9453c21c81e8566c63a80001b65d5daba9e11541b98e8d264e5140c0570e47905c210654d78a31481a0cc874800aec14c681946b6334d4b251a00019657e1a000193b1d, 0x692d88d583c0015d0a28bd3c83a00032eaed5d4a28bd290ced930ea17a0000d8e865d5daba9454b61b9a40180a615cf0872654c80f135d6b8848cc1996b2d42be0ea1cec845e800036cbabb0180a75d4a29e11541b993b1d, 0x7a3a81e3450ac001975760a75d4a294828c7843925b154d8da483c1d2348ae12f64e159a01e21a0cc99991a078000cd2106b2c982b056000d89a41ab1d200300b2d1518001db68078cc05532263ad992d92d6941c8ae363, 0xdf5dabb9e5af2ca5b295c0e2d75ae2101a40006981b1a15dabbb2e1535e702d7464ed952e06f16e1c5080e66a45282c8d00015d6ba1451d0cb85e8563c2ca855148170c7068000036cbabb57528a2f4f232a290060299e1, 0x65d5daba9453c21c9a9b633c665c000d030e650000d30a6574006052b6cb99515b00034c0d83c2b60019533e25e568000d3af24bc000d23c44b00001b0a83499706e17a786bb35d0e4841af0d200034c0d8d00a9816ba575, 0x423814733354b8571b1210000ceeba86faec6a597365c0b5ecf2aad6526b000576aeecb838e05ae8d84f186f352000ada5a4b8514cd000c0acb8965762b456eba95d328665a295b0015d0a286e32e96db12933320000d8bd, 0x55a51aba32c000c892d323000c8591574332cb9a2d762bac8800575424ca591000640651908002b6ab9900002b43a0965754208492e211652a4d2d36255c0006801b2b8968000d2af0848000d3036342ba9acaec61d97579, 0x674c899eb3e00034096b3d00066991b4867400196a2644c00196a2544a0029b514c06cda895135d6cdc0015b66889d9b000334c8d963212b6515985750df5dabbd7b63e1c5b2b340003498fb1f000d85a3d7c66000191320, 0x698d3eef34c00176edeb4f00176ede34c000d29a5000686d12e734a00176eeeb440016a6ee3430016a40600c0014d19bb42a6f456d1b36a2544575337000895133416840019f340698d040033a640cfda00001a04b99f800, 0x688001a934c6b0001abb516a2001a63546ae001aa3576a8001abb58bbcd5c005dbb56d60005dbb54d5c0034a6a6d50003526a6d4c003436896f9a98006a4d480034f6a3779a9000bb7735a8800bb7731a7800694d31a6000, 0x2370db40006cd701b3800688d98003636c8d8c00011bced9000011bccd8c0055b6bed84005e3bc9795af800023789ae800694d65ad0006b0d65ac800bc1779ac800b5377dac000694d4da234a000d61a2344000d0da25ac, 0xbb361eed5c300156edf5c0000046ea5be00156ee95bd000046e8dac000d12e8353000d4da23440016aed65ab00156ec9dac0016aed5800ab7646d5800afb5fabe80002371abf000023716be800ab7711b5800ab6da1b5000, 0xb9370d66302a6f4e2e5aaf56d3bef8dc59db718004ffa02bbee2800616b3290dc300176e9a00c6a2d69aeb616c77a2c1b53b596f6e9dc0bad75eec5c36a6002edd34018d45ad35d6c2d8ef45836a76b2dedd3b8175aeb813, 0xafb71ee4de9bd76aecadedb9771ae65e05ed79af0000586bb690de6001752ac30abc00029f5ceba3750002d85c359ee8800602bb2ac5ce000bd5762c2a4173000353bb74d0063516b4d75b0b63bd160db3dc26d4daebedc7, 0xc1c002d4d4da9f4517554ca24ae16b4e7a6b4dd57ac99f14ed68d3500176f00df1bcf4469b60756d7db06000be2ae6fbe0700179f00df4c02002f8ab1c02002f8df2bce002edd34018d45ad35d6c2d8ef45836cf709b536b, 0x14027faeec28003076119cf4faf04e2bb6b055ecefa258495ae130014d29bd38594b2eac612001783064edbb6bff084ee5694495e54fa9abab08800a6d4e16361000161e7ce0f00176e9a00c6a2d69aeb616c77a15bd35, 0x16e57066800036cbabb57528a96c373483c22a85e9e46545202b31c17006029b6232ea4da292d6701c82b8e969278daf12b19a2d9ad8b6000c8b0c619000340c46180016567153957185c00590b2364f0b0005fcbfeabe15, 0xc323319992d0002d80cd74aea330000541a006c69d7665d5d302a5c0de7959495c6915e5b13354224b99cd776ca1c5981e36b86546698863c3300cb5b032002ffd6f0320640001baeccbb02d7707b5d0379e5652971ab330, 0xc3e000540941280019d15b25b7b0cd575c3a8787abf8c3c00068195c3a00096b562357b0000d02f25e400590a697b1ac5ea6bad92f25e5bd4001752eba858700060157545b0d8009c74e95d61a000cb1908cc664d580032c, 0xab18840035625a56d9a3225d54ff0d24d222c4f0b617b20af69a61ba2cd616735da317d2f1e1cbe604ef517902b7bb0fdf0c4187c004fd5d8c0673620000cf896dec334c8190e1eae8ce1970561ea786bb3f80fc25099b9d, 0xc2d85ec82ea57b4ff0fde8c42d92905cead15a6f2e01bc8d75ac622a00bc96ed42c3e0029a56aa6d4e167ac356139f1100055eb0a7856a00139e9f616c2f642f46216c94daf2b58bc8d76b4800ad35aab4316ad0001612cb, 0xa7d8130b617b20ba95ee1a62644526e1f57188e76e24a68d61aede302605570dd4a00b7ab3af25bb50b0f8009cf4fb02616c2eba95ee21a4173a802f25bb50b120006ac4b59a15bbd866af88f343afe3118009cf4fb0d604, 0xc4e0027d505609632f962502789800588b1589400590bc7475aeb58be4002b652462f68e91d1d0013e958df1be53e8004faa3b7c6fa2b15620017f596c4966d89d9db3f8900053ab34bfecb55dc2d8900012d6accd0adce7, 0xc5a0028b5175b38b0002efb0f626b258b5f163315800b0f626c48009cf4fb02616c2f8a2ac629ba38ab14800b98bca7762a0016429a3586bb78c09815c4b745794fb5ef3eac6629000b6180dd1adb61c09e2800141a772f7, 0xa7d39f17558c5f4a562acaa618b8005e8bd2ae2f5d01bdd3bb16ac1a118bc005f09f4bbf17529bd0b2ef4ab8a617ae80e01bdd422772c1c5c0027d2ef58b4c16b2cba50c5f162e157159e80b0756d3928462dc5c002f8abf, 0xa7d85b0bdf0ad1642804eeb2d7bacd303a4f8869b3586bb792f2b64bd17a6f5e3000139e9f616c2f6427d58c5df7c809e2bc4b8b9b25e5bc8d75ac534c24ac280e2f9c940277303b2d66b17000c5ab068462f0017c27d2ef, 0xa938c8002f8a3eb16b25689cf4fb0b617b218c15c632c67501b22eabcb45af22b06bb849ac6300017a2a05165d58cc004e4ad139e9f616c2f642cb59ac62c0e93e21bd14d9b2358bcad76f26320013927db0cc62002724e7, 0xae6558ab000bff5cc6c0d80017fc7c8f90017fc760ec0002a042084000340b29650013ce7b6356153fe842ef5f147f1b000614c067ee35000cb525a4b00139e9f616c2f642a0517c437a29b3646b1795aede4c680015dabd, 0xc6d61e7ce3600186590b2064456d91cf617b5d279a4ba1d5d40caad664ccc8625c676c987557a0e2cc12036219c2a71ae36615716802c59fb420b2ab3a5147965b1aa6d4c84238a1d83e46c3da7ec558a12149938d80056e, 0x64656ebaa5c6918750801955acc9b10ce666b050f0f57ef8dc0032264256d91b2017b5d12e34867ece59dd75032ab59936219cc98750a99ed8d95c5456154217c51f58b45965ab0a6446052b1a7218d8000a814a29400013, 0x1a05fcbf800640c8cade19644c8409e2b5de2f6ba575032ab5993332189719db261d55e838b304814fa73b4867ece58b8a222ab6f1b637be73f17c58cc4b7155c545c7145957d305fac2aac0ea000b16fa63800186591321, 0x5965fe9b532a336a71b576aea22c4e57428a1591914944c901d495198f3314e0ea0015cd4e29c0015bab99512a20006814929200196a324640005409c1380005408b116000adb2365d5d2bd5750de972bb9e30e2cc31b000, 0x1e5311f0952c64002b75732a4548000d02578c00032d4388700001b0e4ea4000d02e45c80032264056d90b23ad155f0ae2e5f139e9f616c2f6428fcfcac8b171862d5838c959d3bc68b855c5669feb6d8bd28a3cc30754f6, 0x22801000001a4734e680065a734e680065a86d0d800bff5c4620c40017feb78b01600005407c0f80019015b64386591ab8a805c95e9e1aecea6bad7428a3a02b19716cc7ca49464389018e3606c4d219990cc60345fb8d7, 0x9c8fddc1a1b39a24a7b3c82fe820fcc21c72002b78113f27e40056f02282104000add5c892925000c80adb23644c86ba81955acc92e36219c8495c5405d552cb92bd7c22c0620f27eee0d0d9cd092249e440c4001240056f, 0x38704f1d63b5541240001b554aa80011e29717f1d800add5cca594b0015bab911e23c002b7d71ae77fc558bf1ab1bf1d000ae470ce1800ae55c4d21a40015cab7990320000adb23644c859dd75032ab59925c6c433909326, 0x920030cb202b6c8d91321c2d66acb568c5d39e9f617b213fd5c54057aba8b94e4a978c99707cc6d5d2bd33b64d5d52e2ad0e22a40cb48af8cc999b3067e43120339092494a96391af3110d9cd9fb3da8717f497158c81a4, 0x5df3fe72631618c628152055f49d62acda3145f1e63d0018056e51e9f78e55ddf3c78002fa2d4c7200300e2da4f8c58c5209fb88557cee8ac002b44e7a7d85b0bd90b3565824e01c5b49e772b057184b19b586c8d76f2de4, 0x18b6815d158341f1a000a7d39d5ee2dc2d85ea06205837cf1c5cead63ab1a456001882902b41d4002abe15c5d39e9f616c2f642b40ea5de1262b4ff5718f55ed3bc7cac2f46126c8d62f2b5dbc812400527a2eb371f000, 0x4689018e362666430810d18038fc003222b6c870cd7555a9080cb326678dc8663f000ad168ce4c7a0029f4e75713bae756ba4174409e2102b8d00062e5f139e9f616c2f1595c2d8c68c056bd585e947eb32c5594b928cc56, 0x6617cc86240c6f7f0005575f185673d3ec2f65b10d9abf8c32fde3f58ab372051fa2f8f2fe000a30b16aed3cc2cb3acb59ac800019015b642c8f0cce7a7d86e8b2eaa2eb5b1ed18ab17e2fb5f3c7f5d0a285632e2d8a4946, 0xc3a8400caad664d88673334804331fa1e1eafdf20800a6939a7c2b0a6f4e16563f000c8990e1964656e73d3ec2d85f0a849aaf15b1a4e4c5d4827edfc9dd8caa02af65d8d97561bae95e993516aea97156871c7006599333, 0x5617930935d6b18c8002d85c359afe00009355f0ae2e5f139e9f616c2f6422b634bf8c06e75589dd8c97a32ea3f3f320ac56b18cdaeb64bc7792f2c560018ff20ac1c820030cb22642c8cadd744b95d6bb57aaee1c598348, 0x14fae7520c437f28b567adab9009d8ca5b897170005b6b628b5fc0013929dabd8ac002abce7a7d85b0be15c5cbe024c565df7ca8fcfc026b16c3dfcc65882e72b6a40124004e7a7d85b0bd90a818cd5eaea6c93ba8b5e5, 0xa40c072150163045929643c88002fa6391f889dff6430013fe71ab059f39f210009cf4fa2b641574ba96dae49c750290e34c5cb5720800a7f4eb172cdc699040030c60747b1a0009cf4fb0b617c5d5a2f8569a397aaf762e, 0x66a3992e3622b8398000d0ae85147432e0dc158cb8b64b6ca9b129528c61d8e34522862199e45000b0e7ae44ab0bd6e6520a02bd322000c32c8990b232b77ceba25caeb5dabd5770e2cc1a461d42006556b326c433999b0a, 0x28a1b8cba5b6c4a4c730001a63400d8e6aea1bebb577032cb854d79c0ad952e1e50e2ca46698855a1658f03b228cc8d600065a2a30003b65ecc454870678d18c3b2763a2ec1d8001a006c69e45aea6b2bb18765d5e508e05, 0xc2f642a062ec0338d81acda2f7a310b64a4173ab45e5bc8d75ac612c453e68062fbe791280df40ac6b197800642c80ad8e662cb52bbb1caea576ba145332d143719716c524a325244f861b13331a23f1ff1ac000398d6574, 0xbc804ef2b64bd00569462565e002ef622a4780280013c4b80000343a6988a7cd87bcc04da3616b2b77310d25602bb2ac600000c0966521bb80000900fbb8d18005089f747960ab4be74c31cb3100012720ce7a7d15aabe16, 0x56d903216478659705616cc7ca49466381bda43331f851718228c8b9180011b28b5d12d9184b0fff22800c015b32080062cc62b5e0000139e9f45609364320d8c65eaf57553fa7552f1730359b80598ae7c00d61aede3, 0x638d89a433322f8c068bff1fb9180032d4ac958003222b6c8f0cd754b8ab521019690ccf1be1d21d920002e7c7991c0015b644c8d90e1964191aba57542097156d76aee065b1348664ccc528a910a3399f8fc716ce48c646, 0x3506a00001b0b216400320642c8f0c95b65c158cb8b663e524a32566381bdb1348666517180d12303f113bffc940028c52bc8f92400320642c8f0ce015d591a8c5f45d791ef9d42a3f922ba14565c158cb8b62925192b228, 0xbdd7c3105cea4159f2364956cb2aac542c945fd75d74aea8412e2adaed5dc0cb62690cc9998a515216467289350cfc7e4396723108c3dc71792caf882a16e803e08200186530c292bd92c0056e2bc578005714c2984000d0, 0x10420800049a7cbaa9fb2faaf39f0b6171054d309621565482e7082000b3273ab25613fd590002b6c8d90b2064586700d3e65f3ea73abd092baa9d6315bd1598654ba7e5caabe16c2f641ac35dbc779009de56c97a00adea, 0x4b4d230eb3323945a8c2e9205007248001a060b230001a05aea58009cf4fb0b617b217a310b64a4173ab4569bcaacaf26126bad621c80065f3e824d3e9ceaf57553fa758c56f64110545ab48820001269f2eaa7539e2b2cd, 0x3c35d94985851c1bc4bc3267030c873dc71a5884442b744e981f03e0017feb88c3186001903232b6d219fd18a2d5d2bd339aea90873d76c3acc087233c939240032eae95d40ca12652ab497e184215dc54e054b81641db32, 0xc899032c19866a73d3e8ac126abe16c2ecbc414faa810e70dd179c6b371f516c41738752e4a418c6b3ad6a978f72355807c0f800619646c88adb20642cc99991aa2d460814fa5c747f0dd346c4d219ee4965c158cbb1f, 0xc3555f0b617b214d1ac35dbc604c0aae1ba83ab00acd9ff4a1818ea00139e9f61aa4e3aa985326078d2802b51d4000440eaa50c5981b07a53559650ea000b5968d29ab0bd0750009fb59d8bd00a50ad0440009db3bb16882, 0xbe9910d60561d4000cd3236c4208004e7a7c1270d557c2d85ec845607cae0410eac43482e7568be13e6f72e1bd74caf4b64bcb791aeb58a6d80f00ab2c68c0e845005837cf22501be8158d603e00012673d3e07cae041456, 0x98af68a5c320017fc8790f000340c0b2f000c014728e0018659132164656ebaa5c6918750801955acc9b10ce666908873f751c0027fcf9be7407225f40ac6b08d0009ff3e673d3ec3555d81e34a014a160e21be740699530, 0x3c35db18058acc2703f0fd5f4e131f3ff70e0e321000150cb41c0380017fc08910c7c0030cb212b6c8991ac3a175d52e348c3a8400caad664d88673335828787aa8eab95630b595496c2a90301ad190a8030365efe2c010f, 0x5835a2baa4b43d8747abf8b0043e62bda2979100033e25ace8413563357b273d3ec2d85c24ab89f2b86ab83e6013c0754ffbe17bab4558c3564310deba657a5b25e5bc8d75ac5362350c960d746714019719744c3d58b317, 0xc899f12d1057b1960cc640126ab83e6013c273d3e57142e7fcf95c35a2ac616c2f64075642a694a18b317a03486b3ac165f912ba33865c65c7a9e1aec1604e07e70843c7cbde7b4580750002b6ce896dec646669960cc, 0x43b910004e7a7d85b0bd90c437ae9b5e96b0d91aede5bc99080053e9ceae27cae1aae0f9800499ff3c0752c7c854015a2b5a643a8004e7a7cae27ce16c2f7c2f7568b20c598bd29a57886f5ad5bd34d9b2358bcad76f2642, 0x7192c005f157ec647991770f93000070aea2debb32ec0a9705e5796ca2f9a41952395dc38b30be2b0079a1d7f792c0012d6ac56ccd5ec22f7c479e2dae8517222577f79240001b65d5d8f0872aea5152d86e32e3a5a4df1, 0xc9c000adb21c32c8d912d6a696a4ccd754b88a518aad032d89a433266633b0e8fe7f836c7fcc77bd9332680003653f26000bfe3fc7f800bff5cc6d8db000cb518a31000209ab12dbd845f24d754215dabb8cf0aa1f725e4c, 0xca0002ff8112124240056e0225d8bb000adc044bf17e0015b8089702e000190b20be2b5abbb1caea57445d74332d159706e32e2d8a4946c30cbcf0b62690ccc5508667a34479b381fce23270ff7b2f74b064f0017fc08901, 0xaae0f980049c2d85ec8568be13e6f72e11d57c700abac5a3cea15005e390a9a529a4f6a563b17a4359eb332f5babeb25d30c9a8419dd746718d82b197c883f8f0d76c9e16043650716fec1c0ea0005c0bf1762138fb273e0, 0xad17c479e2dc0364290d67acccbd6eafac974c165d34a536a563e4d420ceeba338c6c158cbe441fc786bb64f0b021b2838b7f60e3210009cf4fb0b6171d4b62ea5ceb0f5b4098ea000d599132167c4b44119abd939e9f2b8, 0x20200197576aea5145e9e46545202b31c4b61b9a41e11542e09591b7f13d124653000cb5242480017b31f64e71d9480001b034068005ffae60680d0000363af2880061548180b07a0193400356644c859f12d10466af62f1, 0xb53602b80f97f82c06d90493a4400012d6ad912f88f3c5b92e8fac70e81d0000823357b1971e132e162d4d0c7f60e1246532203e43a38b0e8002b7d71ae77fc80b871562fc6a8f08042cc640df8de44000011bfe40488402, 0x98af68a5874000cf8ad92d674209ab5ec64666b00e16c2eb2e9b5a95718b726b0057550ac85741d06659c32e32e8c98fa26ca2786bb6300b0a09b009c11606b290745f547d6391071c3106dcdd98ea703a0003357b096e51, 0xbc97947500025ac8190b406ac56ef6323334cb06655707cc02ac0499cf4fb0b617b20ae0754edbe38055d62d1e750a86628ad13e6802e15e39098badec8d3ea93acbc9b4c83a5750de92ebdb1f6cace473b3043afe2c010f, 0xaae0f980558a40c043a0491d58b96dd3f57400273d3ec2d85eab83e601562903010e8bc58bade1d444294d175a8ac8000749cf4fb0b617aae0f980558a40c04754fa0930e55953fa64b9088000ad16429b5276b17a1aeb64, 0x680209ab5ecae95d6bba100ab5d99cab29cf4fb0b617aae0f980558a40c06f85680e8126c84c7bd0441b2115145796f235d6b184b018841fae2af7000a510e56ad3fa64b6d724fa98e002b451cbd57ba1c8009cf4fb0b617, 0xba96dd179f4b1d6aae4a314c571ab2000ce8ad99a25b7b1ab074aae0f9805589cf4f824e1ac2d85ec85206035a2f82b257580663dee9e17a08832e63ed916de300df7969f91528b79129b5dc86d62f9e2258340088000, 0x15b8b31660017fc829050002a0508a100056c96dec6acc8ccd32c198c887e534b52c7d2886f28a89f21dee1ff325ee64cc5c002ffd731c57b80032d4a29440031a5c33ee8badeaca00163e39a317cd5f4c7001632b2aba, 0x56c3f2f9e2eae95e99cd7542084914b691cf5dabb855522cc05096ac86e2b298850872e81c1de7a85a8000d23bc7780032d3bc778000d2c8594c0032d3b79080032c198c8ac85346b0d76f1da920a43c7fbdc2cc5a9f016a, 0xadd5c8919230015b8b696d000c81a008264656ccd12d6ad7b2ab83e60156273d3ec2d85c882cb0e96429a3586bb78ed4dbcb7f709b45c4afd722e501302a1270dcf05654fea15cbb9d8955d4c7a2eaf4b92de5d75967dd18, 0x83f060809453d292642cc2518404000d3518a30005ffade0445a8b50017feb881119632c003406ad7b0cd3232b75d2bd33949639c80b30466f50000825655d1971973c35d82c08e139949590002b77b0cd24b46a40559000, 0x25b7b16dcfac2d85d65d185c640980ae45d545d5a54b5a36429a3586bb78ed4bdc2e05b4919627bb8f9593d465c65d8f93a202786bb0580defb87a87e138e10808002b6c8041619bd8668658b52e065c9631f4a24e94a86f, 0x5195d2bd33949639e013304664040012d6ac56d9d0823357b0812db9f4ba99719763e944f0d76c601603789c1de515c73fa46811d0b402948924b11e9990a30005735427a400573022a88b1000644d59960cc2b6c804133e, 0xae20453ea7d0015c408a8750e00096b406ad7b0cd3232b640aba57a67292c73c026608cd46000bff5c4650ca0004b5a0356bd86699195b5b73e972616c2eb2e8c2e3a6240975517568b46c85346b0d76f1da92023e4618d8, 0x5c747d7890119443d4632e17a65c9631f4a2786bb05852aa083789c28ae391a04711d00a5e1d94920be613d350ea84f7aa283e404005902ec5f8b8435544002b79ef3de000fca004109f543a74902a84005710229d13a000, 0xbd8b059719763e786bb0580de2703f1456708a07ab84c7cffdc38382200019135625a208cd5ec2b78643a55707cc02ac4e7a7c1270d616c2f640882cba6986ed4b589e0d76f196aa2cba96dd179f549d63ad1a96c068c102, 0xa7d85b0bd5760156180d68c35642f4364bcb791aeb58c254db01ab0c033e676cf02350c960d746719368032e32e3d578b2f3c35db180581381f87eb842218f887afa7b5598b016a7ba440000d030a5a80015b104cf89699a, 0xb536f2dfdc26d1712bf5c8b9548180dcba7eba9592b2000468c2ab200145e8c2c730a0028bac7a52b6a7d0ea5c8b569911a0004043a55707cc02ac0499cf4fb0b61759644290110000cf896b22674209ab5ec658331904e7, 0x6ac66af632ec6139e9f616c2f642f4364bcb791aeb58c254db018fd44cff2190009cf4fb0b617ab0c06f8568c356429fd42872b7ef45696c9806f2cf0bc8af9aed016b1889f70006ac4b481104a84f5000590a68d61aede3, 0x3deefcd2127544dd60d97390a002b71732e6002b757224e49c00572ade638c7000bff5bc5a43900056d9f049aae0f98031f0dece1ea1450e956273d3ec2d85e90301ad0fb91a432a2eb1e94ada9f43a9722d5a650c80033a, 0x8e238eccbc05ef4c58a0031c7f4f7bbf34849d513758365cddf800ade7f4fe800bff5bc588b1000208cd5ec2b6d02c83586bb78ca2ce7a7d85b0bd58aec2714a9e10b10e48290f1fee381584711d00a5e1d905ef4d0018e, 0x2582f6c82cb77f4d28b93a05752dee38e1f2efc00322658332a65589cf4fb0b6175974d28bd4b90b641ac35dbc6eff1f0f97b85c0b6bdd77e0004119abd856da05906b0d76f19459cf4fb0b617ab15d84e2953c2161c7402, 0xa96b46a6402b003ea66bdc2a33340015b4668d6a148500056c4133e0e955c1f300ab139e9f049c3585b0b99763ea0837b387a90c965bbfa2eb4619000104c80adb22658332f64e7a7d85b0bd5865d5d84e31f0de784cb858, 0xaae0f98055809339e9f616c2f64219574af4ce6baa4b1cf5dabbe1d660f5242ccda40c05f75682357a1b25e5bc8d75ac612a6d80c420fda98468002eaa99530000a9206235c454c000b2e66ccd000c8af6323334cb066517, 0xa6986ed4b58b793c1aedbfbc770809b6802b712bf5c8b94ac88d2eaa7f50a8b5cbb9cbae63e25acf4615d2e7c94ad87e51eae95e99caf145239c8c4fc7fecc12b83e0004403a03eaae468c291a000d019d19a6477b1ab074, 0xc66ba962d48a30bac248006ac4b4414e7a7d86c1f616c2ebf98061aab0c4c88ab25a74630e517092a308119777ea08248005fcc0278542a2d31c2480025ad01ab5ec334c8cadce7a7d85b0bd90aae1241f300ab01d080910, 0x56ccd12dbd8d58a2d745894227ee355eec26945295bd9287e227acc4408d00022ec652bbff2200022b31562738ecd596a81505752eba9040400590a68d61aede3bc9795b24e7a7d86c1f6160931598ab139c766acb540, 0x56ccd12dbd8d59625f3be83f169a27a40c0584d289f8bb8884fa5040019f0822b666896dec6acc556257428ace197197226786bb05813e468c2df3be83f169a27a40c0584d289f8bb8884fa23400096dec0fc3d5c2185, 0x658c844134064656dab19abd84b575516588af70d91aaea1bd08212aed5debdb1f0aad959c8e7660a09465089fb8d57bb09b9605a945290f8b787e2272215988c0a57fee1cef0ac7900580033a25ac56baa4bc3b87889a8c]
private def sub_c_0_1 : List Nat := [0x3c38c02c2954ee1bca2a4d5043c9fc21a0452f9c204c504001960cc67c56e9a5a9b20f84628b11ed031ee18d2d30d4d204c8a8dfc15a820015b8b49690015cab798d31a002ff8f61ec002ffd7118a314002ce58b55c8d000, 0x5d739e9f61607d86c249015d5459622bdab1520bcb13234446cfdf4b3b7cecdd965055d2bd339aea39f0eb3049aa307aa1e7f0a08005089fabdd7951e5180019035625ace84119a2b77b175aeaa904458997257acb8cbb1f, 0x61b89e7de2902d50575adca3e46a8cab69fa12424800c5539980b079e81240053e5d545a73e1607d86c24901b214d1ac35dbc76a6de5bfb84da2e257eb9172809815c2e05941640a8205800322680d599d32325a56ef619a, 0xc0985b0fe245fd64273abd62644526e23092ae00b541bd0ac175b642034ddac35dbc7792f284900139e9f604c2d85c8d519596abd6b5585184040015b668d5896d3e9ceaf58991149b88d75604c2d87f122fe9df853132f7, 0x5740015b2b79deac8002d75bb40146000c08bf880ce7a7d85b0baea57a05aa0aeba90b2e905196038070a28200139e9f616c2f641752b802d506f42b05d6d92a42cba414e180b58ad0d76f2de420200096b5666856e9f2ea, 0x25ad599a15b62644526e2320200273d3ec0985b0baea57b87d7f624092405412f1a90da314500c28bbb00d27092002a42cbc514670a6016d00017f5fa5d6a32904fd564bc70a5d1c4f41578800c02ae978800bcf7db03df9, 0xbd8331962fea7cbab02616c493bc24ce7c2eaf5412f1615562a41795f6c4c88a4d9f6bb979502c3d5d19c32e32e3d4f0d760b0fe03f0a4266e1deb909504000540a414800313d055e200300d19203521852cbc4f4b541000, 0x9f361d80813a4abc4002fea7cbab02616c4939d412b8a82bac24abdab15217d9019f6bb9792dc9f540986d1f9f84695b5192340029f2eac0985b122fe09339d5ea825ccbae835415c0a08003226accd0adb3e25a208cd320, 0x5eb4fe76ab8092001752bd5e341978800c356415c53fbdb889ac35dbc7792f55e5bd0d91788005f6b9aa128200012673d3ec0985b0bd90504ae08d30a5e2d61aede3bc804ef28156c97a08d000a68b2e9b53858cb3273ab0, 0x9f75216e2d1a2eda0004fab18bbeb652902761ec458a5e200273d3e0931598aaea62752175d3aab0af57311a5eb3eea0adec82c197ee32a3eb1541000ab35797a91a0014f9754e757b8130b61709246b0d101504bc585558, 0x7a80027391a5614c9ea000be28755fbbf0017c55f8f37eeafc0053e5d539d5c545a74b796ed209faabdb4016ab2da00059ab2d85aaf2c2abab297f2f15f147e97af45eb59e7eb1a6174f9722e1a3145afa5e7be6b055f4e4, 0x504da27dae761ef530b016b2cac2a0d32a62b29410002b66699a12d6ad7b273d3e0931595eb1362abaaa42b8504da27db0f5cf51575d3aab15752010c77f3d9ea52055eb2a8c3d4001576acb15ab17397a51f5a0b2a943d4, 0x6ad7b273d3e0931598aaea62752175d3ab355615ea829dcbd6cb616aba900863bf9e6f51f728c5c3752904ff11022000516c80fb8002f5a7d39d5ee21b99482802dd7a800273d3e0931598aaea62752175d3ab355615eab8, 0xa90221415457a8baeac2bd6d13ed73b0f02cac2995317dcb2aa0816000abd614e67dc0029f2ea02cfbaac81600139e9f2825d6ba95ecee9f3419f75ce5cd886903d4000af55c28c9f34196c2e65cf59d410002b66699a12d, 0xab0a0941000a682229b5385aaa08002af568b2277088000c2980d670920029f4e757aba824c5662ac4eac53aa90bac44282a8af500b2e69f6b7b20b065ba04c0ad87561592962fd7dd5040b0000934f9754e78acc4e9d315, 0xb8f726f4debb57656f6dcbc40c19b38005eb39acab0a60c002edd34018d45ad35d6c2d8ef45e050571a712af56f45141000bc1832edd34018d45ad35d6c2d8ef458302783a7160f9db8469f2e1c273bb0a6155b005824d12, 0xc02b3a783d4864002aad54600f50005dba24daed1d376d6002d4d12a76b25b5800504032d5ddba9f452a6e175d544ad1ac8a6f3c964b6a0015670b597b3366aa9b6800176e9a00c6a2d69aeb616c77a2c1b67b84da9b5d7d, 0xa0aedd345913c95860398f33400536a6eb5a63800864a09b3d546d4da0065abbb6bae2a513a9d445676177a93c9b50005d6baaa7454000a09b3d546d576db5aeb86553a88aea864002eda826cf551b536b5d744d7fb68, 0x6cf60c09ddba690ca7160f598c2ee1d15a6f772d1d125bcbaa8051ea9aaf57350a864001415dba68031a8b5a6bad85b1de8864d4d6630ba2b4dd5c5a3a15449702eaa9b0c8002826cf76db4314aa90c9b5512c073369b432, 0x590ad6773530014d157da35914dd584f8596b46aa351000a0aedd34018d45ad35d6c2d8ef4454a9b445702eba9c05970d0a5713340b000504d9eede019dabfd634eea2aaf6668008640301f01602c0022a2eaa9f15000282, 0x1f95f40012d1fd5a400324acb5d59200067cce2b280067cc91920009f563266800b0f626c5b6b000a09b3b539c50caedd34a2568f01d37a6cac273cf86d6b45ad000864a09b3ddba68d4c0b512b4780e9bd3659739a7c351, 0x2c2c1a980002c36d41000bb760d9b813504d9e193536d138a9ab5a6d51500b2eba22dae89e01c07336e130cc6970e8f502b88c600b000b0f592e2000668d5af612d33456c885c3000c92bf5c20015a6bed36afc001ab12d, 0x864d2c6d0da001719a5dc732e6ada5800104ce8d59ab000d01a85c7000d01a5b4b000c92c1dc60004b728d830010ca2a535000d587ec54000c95b532e864001a03396d4001a032564a001413536b51d5b380002c311ad000, 0x65a940f10001a43400d8d3ad0cb9289e2aed5b1955750a7800c394533348da2e030794892903c00005aefdd100156ef1dcb0017c50edca00056d9a21d43a002f8dc8b9200096b561e7720000d81b571c005c21b54dc6d000, 0xc3016508b3f6720655692f076cc99991422b5b2ee000c0372daedd107948a8ed78ba8002e55c9c5a3998b250af0000cd5ec7f4940000d21a606c68568079816ba25caea78abc576aef5ad94d79a3a948ae3656601c41e000, 0x17a791951480acc712d86e690784550b825646c8ab174a6fe88a800ad0bb176d6dc1800192568ab3791765e5abd5b176dea0004b48b5e50015aeb6ddcbc0c96f20006ac456f000065d816ba25c4255d594a5a690842bb8a9, 0xc3ebb51b6414a18440032d46c8d80055eab98717fe1ec3e002f635625acd0cd15b77f8780055eab984f0e00086584b098006ac43709000ba9566b460c5d9576b6d6bc1d844005f1c5b7210e91551cd070700065d5daba945, 0xc50b0f10e26000b2c446279ccac15aac89dd8a0002cc5973e313800c074da63d34b2ada271088608ac2aae245df552783146a3898002c85933cb12000568abc444ee9c4b25662cbab022000568c5b726e55d4ab37ab08d5e, 0x33702317000ae55c4cd99b0015cab7989312002b75720224a895000ae55bc08993326002b957102269cd3800ae4044df9bf000c907d0fa0010c87c0f800184713629c5400291e00a498a400534b4780e63d24a6d48b132cc, 0x1a61500d8d03335d437d76aeecbabce056ca970f2871652d34ae57cc9a000dfe40c940000b640c80003191b9c66fd5f88f0c80002ff8f01e0002ad9c6c66002b901138c718005720226e4dc80034e64c9511ec5d8c800189, 0x156d426580015c54228400156d43e570015cc08aa654c002b9aa3546000c498aca99580064d1a4628c5000ca466f2a65500142e8662dca800069e4d3399480001b0a99350857428acb8371974b6786bb0e90e4d3b26800, 0x55398000573552aa4002a32a4a9b2ae56cb397237e5dcbd0393ea789a797c005714f09e0002a354c800fec8bcbc002ad955cba002b75732aa5540065acb722f2e000ab681b2d800ade81903000ab68232d000caf96269e59, 0xccc002ade50ccc0032b65fcc91b9001fdccb33b2be588f799000661cc122f32800cbf95b31663cc80013ea78b2198e4320840d1ef318004fa9e1001fd8f798c00660cc29f53c4d3cc4002adaaccc2002b9811558ab00055b, 0x15b8bd97b00156cbf67100052f36e6fa219c00034bcdd9bc0032029b9b8003222999b40001b2985300066bcd51bf36000ab75ff35800ab78fb1f000ab75c335000ab760334800ab643f3400016a32f33408cce0000b666, 0xcf60033c65bcf25ce1067a000058b6e79000058fb6780015bcfb1f60019572b672ce701e1ce7700195b2ae74cea5cc628b180b9d8005902e65edeb6750019a334e6ac7d9af3667080d9cf3a000ce39c9ece7300156cbde72, 0xae6044728e50015bab98112b256400655cc99db386770019572b667ced9df2c0cacf79f1ece7600005b3e67c000a893c67c0000593967b0015c5392720019db2ae56ccf9de03e7bcee0032ae56cb67f603410cf595cbb42a, 0x15cab7991322003268d2325a1000016d07a0c0055bd05a0c0027450e9f5532ac2c53734100002da0740800ab7a03408003f2801042a655858a4c68000005b3f67f001641562a62c59f73f000b206fcdc9c68d19f4005ff, 0x2e7a2f4600002da2b458001fe5b5f068a00032a1cc0fd12000849057e5a200068434c4a34368700005b42e86001640ace80d0503f42800add5c894128000698d2d6834c002b957134a6940064d1a6698d3000d08646b4684, 0x16413c2a3508aa66e692000058f4e91000d2f47e90001a3cab690adba3c003202b1a4000322d1fa3c0001b2afa3c0068ccd0416f768d8bda380059037a70df8e8d0015c8de9bd00056472e7fd03a0f43e887e59a344e72, 0xcb7a6800534d2ba5a3a40bd31a6400698c994e34c00064593326000697a5f4c0006405434b800c9a348c66960019346999fd2a0034768c8bcfcb480b519799b4940fcb7a4f4a00054798348e783fb26349800d239ef49692, 0x62542350800608c26816a0000da34f4f0aa8bff4f800d3ab474f000d3947988508619a740030360f40b4e000a699df4de8cd1b0e4655ee8c9a574b473d360033be8cd1afcb4a0b519799b38699ceb1934940fd35a6c00693, 0xc4eda07d4f89ccc5351554c94b2751e9ba3d7257dea41f40028450a635a90002f35e541351800865a7f510006ac44b4f800a6970a9bd35a6cac157e276d14407c559b578aae38fac95a6ee4e9ed3ef53506a1a3e3e80030d, 0x627aa7550003357b1fc6a9000d5896911d50000adb3449ba9c0060f9dabfe772c19df71712ccd5f2be284dc500170a9bd35a6d4d3528efc4fa98004321de3bc003241dda94005c2a6e3e2acdabc554d69b534b8eac157d10, 0x1a05e8bd000cd18f8df9bd7e5ab8006abcd18fb19eac7e5ab40055b387ab000656cab9d355800c95a6f550009c4b2d6660fc4f716f8de7c5b72afb4eec0ebfe9fd3ad55aaea4d4a57d714002e19fcb6179d00d5600353ea8, 0xd65ad35a800d661035a000677abd9403dd66000adb3407a0f400321676cec006b0d6210759000651abd936b100186594328000cf357b26d6000190b2664c000adb343c7abc00619678cf00032c198f5deb8006405e8bd000, 0x36e0033bebc34daf6516be001ab0dee605471675e8007cf0faf76bc001752e4e55d75abb5d800cd18fae55c9cabad5f2b77d6dadf5ceba0004ab421a6251ae35c80032669e07eb8000de5f382cd6e001f437a05bad8005f1, 0x401b0f63ec8cf39c8b9ec6d92002153d9195b2000200ce3b10bb6c6d8e0032d6c5841b18000163f3b14000162e1b1000016d87b0c0055b543b0c00677cd0415f8ec2001b03306c1001a4551c68d800000b1b7d7e002b91b7, 0xd0869b5f9bdd59b463c6c1da200094677cafb293eecbd9fb4346ed100042482bd9da000366668c7d9cf671762e6f6767800ab7b376700084af5abfecd00037058d82d98002ffd731b837000016545b2c000164e9b28000b5, 0x212fa36b031dae0036a6d52979be886d6000de9b792adaa00369e6d6f4dbc956d4000c906a8d6b9343b698000363586b000bff5cc6a8d50018fb5b37718bb33690001a60fc1f8001500fc1f800198cb1ed3da001b273be8c, 0xeeeef6f0001501dc3b800b0ef936e800198cb1f23e4001b2b3dcd3db8002714f9491b6c003786f40c76d000cc1985f8e8dc6717b6c8007d10fc72ed80015a0deec2d724a33be70da2f681fed2dafb5c006b9cefa35f3378, 0xcb0663e17c20013c27d54ca8e69ee200005b706e10019a73566b1b7b7f700001603123b6df001566b4677d73b5f6c1bdd85aff6092834da1346013cd3b65f310918bb6b6d83f9a7b732cec3d97b741c2487374e416030, 0xcd11ba37000058dced7001566b4677d1804f421a6d7e4a0deeb9d83b0b6bed8dbd0f62cedb1b854b46e6bc7db876903f9a7b73716c3d97b77718380eee6dbf02cda4003346e1c7cf869ce79486921f26e3000cb521a43, 0xdc60fc3bedcdc4dfb7302d058ddb6d800cf39ca1aee600156761677026fc5f31091b82c62ce5ddc8da0ec24881db74b9ee5000348ec1d8000cb4ec1d8000925224fadc80019a2444880019a2494920035a83f9db3fd1bede, 0xc5b72a7717a7af9c35dca17cbafb69243db600369559ad19df4a1bfd85b6dbceb76eeeb862ecc060f9b69000ab35a33bed2d286ff616d7d8269c9568cdbd34f2cca34f1b9734c5987bb6f6d800ab25486e6e1c7d9aeb46db, 0xdcbb9c003561cfb94005597ae5ccbb3d9db6001920f71ee001662cbab1714005c2ab36af15013a6f4d69b534b8e3e07d6549c5a9ae2eaac7d9a36dced5ff3b8b2bd72e65d9ec8fa000c80b2965001ab6ace77d5d9a735ce2, 0xc1f3b70a615c4baa266ee85efba6656eb476f970a0006688ed1d800dd44cf758006404cc998006821bf57b26dd4000cd323995328006b303bba40033a1040740e8001a79340e81d0015cab881d03a00373c5cdd00021934b, 0xc498a28f2fbd483e8006155e58a000504a04c5f0a8008643ec7d8001f570aacdabc5404e9bd34a6b4d9a15c7ca938966628b8ba9a738f7cefaab4663ecd39a3576addb79c30a5cad76f961eebeda490f0a0002cb3bb38669, 0xc480005a8cb8e98500055b1f3714000fa1862bee3a826a6d6a390fb0017feb78af15e0029a5c2a6f4d69b0fa586b0aaf5c5b576547d000b854de9ad36a6971eacdabc543eb0a2b055f39e79510c4e3ec7bb68d54c52e4d54, 0x65a758eb00002dbbf77800ab7bbb77800403bb7770003f28224c6ed00034900a010012623418fdd80006964d31e63c0056eae44849080002c6876d800ae55c4d09a100156cb4eaa00030c57c73d4c0007d0c315f71c72e14, 0xa75bd4003344568ac0019a6473137a000648428850006490c9a58dd1bd57b798000363746e800649bc77900025a43b78800bd8d589699a57eafc0032d4548a80023f47cd077800065a8f91f00065a8fd1f8001a4758eb000, 0xc88c2184000340c21840017b0cd3fbdf80019a230df600316ce46d733700d3aa338c5866f8631926e26fa001be724e490001bf57b26df20037ba31df0000ccb3bd5eca01eef7000c9083ef60018b700d2ca54c5d15e31, 0xdf4002196ffe00001ab118dfe0030fac25868aab4013b9572716df15eadaf034cd57f393796f3c2642b7a670debbdb7d2b9df74f37e30f308c6ae23d9dfa50e90efe001ba8a1943000c80a1943001bdf7eefd00056d2a6fd, 0xe040017b2edacfc0400527a2c8af7f0004555a009e1fb958b700efa02b49d7ae0b4a48ad5fce4a5384e9d303a518c56b530df4000adb344a49480022aad004f0fdcab938b700ac2dfd836985205f2c697b700df981b7defa, 0x56d9a2574ae0037c918e0a0019032164786716df1ae85159705632e2d92c14928d9118e362690ccf180d11e6461fd9180018300990a2178340aefee02bb38200086442c858005ecbd706f0300183009815dfcbd780aec, 0xc19be809f02e07bd7036f500183009e01de1beb817036d7335612c3b9572716abfde784f826f4ce1bd77b706c1b48783dc4631bf67d943308f677a800b9572716a57633bf3838006d7336e55c9c5ac6b82efcdfa95ee2706, 0x20948f0e001c325a70d00015b86000e081f785800e11c2785000bd8e0f84800e11c2784000e082a784800d63ac02c7080002082c058001c1097f060007841ef040002a19682e05c003756fadf40019a241df400300ef0, 0x45c8b800712d621fb8a8002b68e11c0002b6cd120714001c4b58897e26002bbf12001bdd4771100187ee5604abaaff7971000172ae4e2ddeb5730e61fdf58211b82ee0d3eb8523b5f3ad385f0d197c3f7e6f5001acf8770f, 0xe2a04f8b4fa99a8adb5d3a5eac529853e9ceb091961bdea00375232464002b4013c5b726e5711c03c5b8bb1a633839175c4a3f49e9f2f5594c2285532a00ac38b000632c6ab37170018b67df05c9359917308a7dc58006ea, 0x96600196a3a474003583241a9c640012d1a835000717e0b926b37050018b6e4dcae238067d4cdaf1c5ab60136d6bd712d30584b2a94f18001ba88af1600172ae4e2dbe38077ae04abd577884e4de5c4789f144708db85568, 0x2b239403162d019f7413f034da138dc0f251c700071bbc7c6c0000a010d75ac71b0016a40300600056d10220001ba91a234000cd11a2340018b6e4dcae23c1707719c039268facaa54bb2b223a5ebbf2598cbe340037ccb3, 0x18a9f6041592ec5fa388d57ad5c2bfc06e3c002b9571344688001903491bf8e800bff5c45f8bf0017feb78ab1560030b5902524a2f1b5d6b14d291e0398f4d844595586b3310929000ce89492900034094929001641562a6, 0x253a16d4f2101af64de9c3cda47a2cf220002ac5f8d5b20a995671fe40a1c8f721e42002c81598550214268001bc8400590e3bc822c9a2e40002c84ce8dc690c7459e400006a8bf1576438ee3a99c820d171e8b247b8f800, 0xe4d60f93b60d1f32220959341a5a05f2800006c6cf2700056d8ff260014d1febea1ca6834b40b255118ab01001e03728725000ce8411a03400019154ba96000ac8e5e42f6792000cda47a2cf23001641562a62b2394d3684, 0x534f6e341bae4a003269ba374001960cc7b6f6c0001b534a68006033414d8d0000a68b5a9bb42a97c97945750dfca7957266cbc9f47cc8882564d06968166800033ac3bca8003216595ef94800a68b5a9bb42a975d074565, 0x20a43c7fe892e65ecb6be0e4800072f1ce44fc33f724bb7c880071cb20ab1530e5e44fc0df9c62b264cd3f23c5d1646ae7ee4868392f240014d2c85dd6b2d75afb64bd144b92d4fa9abab92800b20718dfaac54c56472ab7, 0x34d34a690009b537cf44de0004126f4de00069a6d4da000691fa3f400109a5e96dc94000d34bc9780032d42684c00590558a98ac99334e6fce367eb5201806f2320a43f173f18b235791800b20566d4b58d01a09aede3, 0x6c2e05c00034d3a9fa00034c280500002a02805000003791105b2043c6ae75a69775acb5d6bed92f4439195c8d562a62b239607c2a400820cdbe8e4af6cfd49853553ea6d145d544b01ab4a9731e188884de9a63b888, 0x96a990000d34c4988000d34c885c0032d42e7e80059050e9f69a5dd6b2d75afb64bd0ab1531591caf6c281fa6f53702e29aaed5dea7d4da28cb810aeaae89be89275536ad00202100056d0f275000c8ebd26f000cd010821, 0x39e001969cf39e003269b636c001960cc7b0f600059050e9f5002088ee22000722b200348790587232b918d5cea2201098933701c10800a69642eeb596bad7db25e81cafa0109cd42686cfd26480e084002b755e85d2f262, 0x2099d1ad35a0019a2284500030b5904faa1e6771f3379d76c08882a7367a3f131c494dec777af654da1d889f2a50fcf4000cb50fa1f001934da1b400049ce1bd67b06da279cf44306e549349e800196a21442000691cf, 0x7af654da26d89e6b514000a69640d13f124e70dec1b689e6b534a284500029a228ae89bdb521044a9d772f28a6d7c62d26a450000cd323af9ca00053432e89a9bd3856c9ae77a280014d0e7c318e79329b538451a5cd69ad, 0xbfe2d0714701680019113226400191164450000681642c80039159001a43c82c39bdc32810a28cea2fc55c70042000acaa6b20ab391723a690e48290f9e97b8656161cbc8607c2a400820cdc867d073514477348fc4929bd, 0xaec7861f64417a3940207e6f41b135457a01234502d7038f1ea7d4d8beb6c0e0006740700e0001a59340e01c0015cab781c038000540a014000191c8d91a0019132f8ae0019f4574d40000d86c0d80019d6301c4002b7d73, 0x83b074003222beecc0022823d9b6f70e52510f89957465d910999e1aec070559cd0081f9bd06c4d515e800a05aeecea7ad8038001a03b3766002f712887d0e4650b417e071099fa4c807000574e4c3a2b2d836c0cb8716e5, 0x6bad7db25e80439b48f01ce42fa09968d0fc735099fa1689900e0001cafa09957465d5d8f0933c888a00207e518de83607e0015d3935654500361ca6abcb2369b514c06a328928c0014d1d9ab6a6f075a169689f23400619, 0x1f4d291536a3a8958b114a4731cb588452ae95cb98c6f8366209572b15b46c800255941c0a950018661228c0002094aa640015a2b5d2214180ebb523143802b607e001474730210014d391723b20396ee80d6b23288290f, 0xad8c5eb5957aed5dd97579c0b5d1b286f0e279466b292946058f0bb176002bb32eae81bebb8a964ec745d8bb0015d6ba14565c2f42b1e13c82a995148304c705c15700034c6801b65d5e6ba6054b8571b1335422d9406810, 0x6c4d219831e66a51cca9e34220ecd511c1d6d709734d3259099c8196643670194aa46d6f0020dad80ec000d363c0340800fad180e91e001775b29251d1f889e7d56b220a2dd692a2b3941c08e49c29f543a7454452800600, 0x2550c4a7950a70020000d0ae865ca2a5b0dcd89498e865cca8c39e10ace8a158411d60006981ba68a55f537633e630658e58e902ca7950a70364000d30363402a568aed5dd97579c0b5d1b2a5c0de1c4f28cd652570c42ad, 0xe45145ea5b0dc65c74b493c6d7b2134e3242d87432a28c14db129330ed14c43336904ac2b31c2364b9a80e701a0200800fad94928eda39f55ae915234198047e227176d6c882909f8364720eb23c52e6a0414c0eca529a7, 0x7d18ef17008000d580d01a0018661d84100006c7183b0004b5ab0cf020000ace8904348b0187ead73ea9a0e5ae959597197e4d5d9325e5a48cdabedc37d73f14669556c0225c86c010000680541a606eb403baeb5d1971e1, 0x2daf8004000e456400e680d040202990521e3fcb997b2daf800400004206a91523c0614c000d3176068007232b239790e890433eab5d22c0748c04601c52c62ba86f420cdabef2ae4dca0085c30769bdb54fc0820693a9a6, 0xb474487580025ad58810e3000c806c8d9000340b60d900033ea754f5d633c003245d42eea6be05c04027e8cf000c80b90bb00161eec5d90397682a000658331f181c001640acf22e480200371bd01a088290f1ffa24b997b, 0x72eca8b612e0002a0418830014d2c85dd6b2d75afb64bd0f807e100176d0a9b514c06442890bb000c8888110000340b89100014dc5db361760028acc71774485d80096d13f4a900001640df9c6374fd47e0001c753a89aea, 0x23c66e150bb00106f4b44fd1a478c4c151760029a59021e414650132505ccbde8ab9b7759bdd06b36b1aedd26bf74db25bebd175aeb85419f44b01cc7a6d4446c8eb1f82ee278880a1a5897397108150000d0aed5d4418e8, 0x32669f3f5a966e681fed12afd44d74aeba9a2200034b011641562a62b3c90655ee87241487d340a9a175c00666fc845d8cf1103af46c4fd2da5639e4cd2f4e02a00023c6260a8eb0004034691e3370a8678001762208068d, 0x110002c82ac54c3942a71c1102ec679478b2718e1bf00a8000ac8e523c624cdbd928e51c00159b20a9b90aace3f6a497287d01020a38002b23947615e7ba4b8001bf37afc0678002b2394a58d57b22ec003240a8394943f0, 0x36255c00534e375a0c81a4c74fa0a79a6d08542cace239bc963d94f001934e2150000c929a5687e00867d56ba4579701d24a46cdabe90089e220db595a72da067b0c9b9550a514f0002093d94a00034d398cf00066af63ff, 0xb2b4e4c08001a47dcb900034da10b67259c49b65b47f39e5c40064d37c5b00056f3d45ac000d517e2ae3715c0016422c9588d0356bf98d342fc4628b18ea5600071f8d0634d09572b0560005908ed372b80c57e256000572, 0x4c3014e6988b2b388298003045c5369878fe620000d23e661c000d240e5c40032424a688c7054b2178daeb5801b9fb41680a69c6eb46162b2394b5c052e2fc02982182b5ae91172bcb4919b100302608298001a6a14c1000, 0xad0fa02994b33e6224c4862d614c005956d0606711cd0407ea374866f09863a98d888630c932633e0019a1d93240019a033318001968a80400800012534463ac8054bc6d75ac00dd05a00b1534e375a1562a6c2c14e4c475, 0x24a571f40538ef370d0a6199c52e0296b39af6cd05959c402000324b8c734ec63588939ae63d7de33bcc419f9366800015b43067c0015b39c620002a6b20ab02a71bbc6d75ac00d2c43970b680d059f8a795834463ac0d34, 0x4f21500034b0a6152af053000c882a05400006ca9854000c80aa05300069093c0601a000acd900a978f8db5d6b00374068201047b17008000152c85e36bad6006e7ed05a00b1534e375a0042ac54d858ac8e529e560c71a2, 0x5854fabb5f3bf9770dd153000cd1ab5ec25a668ade433740019017d2fa00069a803620000daa7354002b45c15d9568d0000696c9004559ad0150078e55da53d5456dad930e7f521bca859fecb618654c000d350253c000d3, 0x2a60004129439c0000455940264eb42ec3555b6902ed5855756552f4061bcdf26a34c7100057498465d321be0000202980f0256f2dfd68ab256602c100a92c21501a2a75770255e3406a8d8d6badb3f661520c1c5f6baa75, 0x7e0698e20002b23960441534fa11f81ce00056472c2a80e69f423f0388001a5b24010048ab962028ab2b419b31247aac9591cb8b8c99f941003776153402712af55c5daaa2b6d6ca4379af2ac67e14b4d320217acee619ce, 0x1005007969ad156472d5e5daaa2b6d6cbcc5f2f2d3d7e05b96b9a63d430c57c732dc0006632c7b87a8003222dc5b8003222f85f0000d23fc7940056f3e478c003eb94a30cec800ae46b8d7000ae6a58e70001ca710e7193, 0xc900401401e54d4398923c66e031695591bce70124e858a3b0b03f2034d3957ad1564ac98f3ca7587596e5d8374d556d7eafb2902ed2fa3e4e92c2a7c7a8b796e000c80b796f000348e91d2000cb4e91d2000d2d9268f, 0xd0803e381ce3e71cc29ea6028a1eac95980c5b8b4c053e49a4b796e000d2c0405301e394a99a7bd4fc0d368423c66cc49c4d1f1c0e76a635c7640a287ab2564e79e380c5b8b4c052de7c8f98001a69f8f9000198cb1ef96f, 0x3fc141cbb6f03c2c8001591caf6cb7a133fc001920537ad0946ed5c1643199d8b2000d58630c6000d58590b200056472c053e4121edb910407dc000d3090120000a80901200034b1ca54cd3808bd4fc0d311e336624e268f, 0x2f62ec6543980e2c80019b312478045591cb5a00a012558588ab95334f7a9f816c1651a0c800d024001a580801e394a99a7bd4fc0d368423c66cc49c4d1f1c0e76a635c7646abf9028a1eac9590a67ccb7208ae07dc59169, 0x7e10405a2011aa055ed90042668c00324696ab00400c2ae048cd98923c58aac9591ca69d438b24115c0c82061d64a0bdbf04e85b829e8a84a376af55c1bc31992b3bc6c68c004dc8d054cb70001a7934d1953000ab237c06, 0x39c5b4ec9f7403014a9848722e600fc437d8375038002b23940abdb4267dc000e57e0710941c4001542b0552628c02a89f30000200615702404ccd98923c58aac9591caab0d1e2e326820fc80d165bb1420539610a89417b, 0x41a861b7b7d956078090001a6a210c0001a6835068004fa9faaca0d000054fb9cf8e69b534cab41800192008ab268ecc551c08bfeae6f02f4038d700c2ae0480999b312478b11591cb8b8c99f938832af70ff1692c2150d5, 0x23f3a57fd5c9d17c6e4a1d7f3bf0650b45f8bef36e6ea1468c0033a23e47c000d023e47c00008ab25647291e31266c09013347542c900eb286bacad98aa38117fd5c3e7a9f7820734e710655ee8722d06a9ce3b3a9906050, 0x34e02809aac00e58aac8e538832af743921e3fe0397b2db018c81e33b254cf958702b3e561a6935f1cca70d8812635fac681bcaa103a07000d01fa2070015bab994e29c003269af35e00212cdc0a67640034bca862b2900a, 0x1858aac9591ca68d03c08326820fc9c401a328878ff9610a81017b2dae4a0320c0952d90c213364057762010a7040d1800c9a6c8d9000658331f121800034c2504a0002a02504a0015c53620c000d2c0400c4e804804a87, 0xe2881d139a750e9d0e20ca87243c7f8b480e358bd96d7ed019eb1d832014d0c16e36404800012ca8020d1cecc093a716d0e40e594c5652014566044b0326328e22270008710db4140e000096543159480400a02602556007, 0x56005506c252d2f74618af8149800032450e564729aa44f481610ee02af750696984a9800001b54889c0012d1ea710001a67e032af51a3000c900400c2c556409009014ab32a65231468eaee049d957a74ef1c5a596874e8, 0x4d876f47a60000348ed9db000cb6514703b676c002ac2c4564729a74e8a1df868482a7e5044764d80019234bd09724062742c5564ac8e50264a0dbc0715601c04e54a1cab1439c3388358b750f94414ef7260abcaa152d21]
private def sub_c_0_2 : List Nat := [0x502aa152ac3a42a1400559abc46913ac2a40a0400559b0e9fae62f6abca0000559bcd732af27e00143a742289d38117fa79000d2eb400f0157a86a8ab25c76f479db000d2cd3812894395f4008018982b400a0297a86a8ab, 0x26600eba132006000c4022650a140015b044088005caca943a742075833b274aff4c0000d3812010395f444ab92980eda791aa2ad428b43b6001a580c3b66dc940134e858aac9591ca354974a2a68039562873865b9403e4, 0x3ee00190c1752c00096b56172a5400020b955d0ccb2e438a2c71290c458494a000680ec5480006430a145800bd50e6f7013b940113ca8800069ca5c70156737078506f4a140180400000ef880300000c0280445000c00165, 0xa14bd9510000189d0b12ac50e5ececa94000394040123b6a22f5439bdc04ee500c4e869cb15592b2080e6c071684a06ab7a0a0054fbc4fd2da54da47339c0395628716443cbda08320765f88485295d437a10aeea5428a96, 0x84ca9c0056f3cc798004ffa02451520006ac4b48a114000022f5439bdc04ced9a7024395301f7c1e14151470156a15bd2a2000d2d068504c0395445ea87269eac8d56f4a14114073c2cb82ed744eaa52c9598b2954583604, 0xb948358f407528a9c04aa43eea200020d0117aa1c813b940313a1622b27372a2a42d6a029a1e654f827012ac50f1d8eca082d306d8f00041a69c04559250a52cc551c085e97b2ff5daa9d8e81032ea9c003408b0c7400321, 0x56d0a21400172af99baa5bc398cb1a421426ba21c63c002f619a808a9c002ac2b301c5d95e8de820f1c1b544000ac8e50264a2c3be4510000eddca0117a809aa251183cfbd0ea1e81cfb800544394040123b6a22f5439, 0x34a9f8731963484283d7463cff50a52fa628999b8001b1a998f000696020fb8e534efc14401450e02807e843b7728ac9cd545a3c0d47054e52ce70d5d4cff5099fe2d30190431e4294bd93b19678a5b579fe00020949327, 0xd1ec79feb416f4079beb72242a88000d51571c1a08002b2395511cd156f65bd00350aa88000e534e7ddf86843b6020062742c45654400f014051562873fccdd511e61565adedc762bc8220d9fe000d2ee550534efc34268f, 0x100313a0122c5564acbd96f401010003044785975746b14d007359558a1e9bcdc586a0402000a695d79557e7fa8959b5366b2000ac8e52bcf74618af814d600034b3fc140729a73eefc3421db024020ac80f01405143aa2, 0x3b6000d3808018394eddca3eefc1511280080272a27939a9b002000696394d39f77e0a88941fe41ba100400c4e858aac804156d060392ea68039562879b8a0552af6587484020001ca69cfbbf05444a0099fe41a143421db, 0xc1e142e51a7ab34d1402a49fe088f0b2ec6d5d1b533b64c9d6f00a963abdaaf11a5854229b538e1d80e2a0853fc980005ec7167f80034b34f1281fb7a0a005509a5e89f2974b40a2439334bd383ee002e5654a1c98287a07, 0x5493fc111e165c4bdb55e00482125c35c0002a1968240480007280834e68c0201289476c5fdea8737b8099f7c1e141bd2604bac795101e89e62c90c0a3ee002b956f31662c001591cadf5b9121544002b8a5d4ba002f5013, 0x3b62fee5439bdc04c7fa74c1e141bd2604bac795101e6b913e5298b24216a049ea2d6748300616bc1800034b65c4bf1b36a971b96f048c6bc0000f5ca3c35d8115752ba181524b796ab5c3000003618030000b957a809a80, 0x34e68c0201289476c5f86007ede830b2ec6c1b5b533b64cc7428de09f4180003240117a8098e534e68c0201289476c5f86007ede8285873c35daba86cae89a8cbde50a559030800696022f500c3ee5b4729a73460100944a, 0x278d830d74424c989780c36e4a07fa742c5564acdc917e0272a279a1d3a15628721e70c1fba138885c830902dcfd681b5b0a663cf6b91120000691ed3da001ab10620c0019333b0a0146c3d899f562ec6061000d2c72808, 0x6b80019234bbd4030db8ff4e858aace092d98095628721e70cb73f51ba37aaf2600017a809d8c6d78959736abc0452ba439bdd56472dca3b62fdbd03fa029d68411a5ed4867f2c30ed4d15131e3ee0019232e6d57808a5ea, 0x63d811512f6a433f83b090000d2c09e0fc6c1859df2865cdab7280c36e4a13a1a72c5564acaac50e70cb735cc08d7a0a94b8b8d7cb2cfe9cec39ae000a0139181b5f0007e5044766bc001a5af6a433f96187653b4d1516a6, 0x6d4c981e8611213e9b25c917f9513cd0e9d00fce238b9d4be048000c32e91c5800bd404cd38e57d0deae503fc1f3fd303640017a809e360c2cb9b5439bdc69eac8e5229780483e86f5728ed9f707f83d3050150ad7007602, 0xaed5d6ba1973c20f5932951d05747100c4e8588ac8bf7480253cd0e9d0302752ac50ed6d7c35e1847b1d2800c33060f60001a47b06100025a30060000184302878c00004b4603a4001727223e86c8001925ea02656597636, 0xa0981f437aa02089300001ca048d380834601030090aed5d6ba3641c57a809bb1c1f3fd303b1000c907280834e68c0203f9f404830090aed5d6ba1972ba786f501374afa1bd0500a561c0ad644bc84ef2cb7a04abdd8800, 0xaed5a0478a05215b5768900002a04788f000394041a7346010095ea026180481e1aec38abad7432ed91d89144c0e9428052b0f5903000007e7841e9a72b2395bd0bf74a9e5ee3a5000c85d1bdc0017a8099a71cb953078bf, 0xa6ea400034b1ca020d39a30080fc303f0d080313a0122c5564aca88ad003c050142d82fd562877d0de9af5ca39a2431b33b64c1454b3582bda3d8f3fd2de84d3000039b5a2acd76aeb5d07421c120f1d76d5e52025048000, 0x273a51426c124ec5c9bc709c248005740dea56baf29aef5d9d8b9382b8ac5120f986f1c000d241e83c0032182cec4002ac2b2396ba06f52b5d6bba6f6d5b97422067e1228c9a96728be04909a9f8f04ff8920014d1acab0, 0xc6d5d19335926428a9bac3234a068435c4d8001920e534e181f80083460100903f4c0141bd5c917ee940550e65c4bc941c41ac85eba092424d6d30000ae839685d0f5216a4f6d75aec1f0ac86f52b5dd084e89d4024052fe, 0x4c19505fbe80c0fc3420506f49b007a90d1ec79feaa203c9b0001591caf65ac290000394041a73460113065417e0482837a41afa2e50607e1a10062742c5564ac813250f65bb3580074d007285044a01562873c33fe6e32e, 0x37c180002f65db4867f2164c0002b455965c4beba0605ecbb6618600015a30480f0196f2dfd5e234682904fd42a18000012010564729a7346010303f0d089832a0bf7d09b1443db01ed619b804000d2c729a7024020d1804, 0xde1b0b61be6f2281ac800b9402807d68ab256472bdba0a00caf319634850b7d1fa63798e782444c9b1a155eae8bd2baa12ad75b5e5d76aee2899b800ab357561a6c00003c065bcb7f5a2ace090c15dabad744c15788d1a0, 0x15cab899e33c0006984d09a0005404d09a001a58e5034a9f47bf901003eb4004ab25658f3fd0c0cdc101cd4265bc9836f6b35d2baa124375db9486d98628576bc6abcbb1ac8001cafe4105680080480455965dc9abb090, 0x66e702343e27fb1046c337000c91a5b7902803eb455903cdf07cbf11bb579300de6d4f880064d380700000e57f20200500f008565ed95e7beff59bb3700030c6c0af78ef7c0040b8e8565e380025469cc998b33c48605b5c, 0xda00054098130000ac8e56f20800f3db6f8579efbf400003dae00c372050e3568ab2702340607c4135f10007e0d71fec411b0d640034b1ca06953e8f7f20200a2ac01f5a00900c2c5565ac9a6346134c99c6372d71bc820, 0x8480027253ba7cc2eaa595c2d576af11aa414c17a2ecc034a6842c557938e8dacf8300027d534b536f2dfd2da3805700813b83566aed5e5d95b69030563738e97ac582c0019013a274001a584d0095d2bad76e521b450cc3, 0x2b43a0965754208492e211aed5dd9485915260c000d030660c00011b214b699d28b5362aefd88bc578ec2d868480017dae0a890600053e622c6a0b30b8318130b5959c54e5b4424a60bed7054482c00300acfa36b815bd08, 0x55a5e5b13330b2cc85ca0f6b685d41c27506001079ed82e83c0032064386199b1ca7338aacd5fb52590a695f98ae9e19aac2aa2244da68946f8dc72621b836c814dd84c002b8a684d0000540891120005407b0f6000b5183, 0x15a1960945b31c0600001b0ca194000d34ca15c0001b65d5daba9454b61b9a41e11542f4f232a2901598e0b8256d880c0570e466cced0c338995a735539439da68180017c5805750de8410925caed5dc0cb2925e2a52d618, 0xaeeca42b8a90b2060000d030c15c0031a9f4c2db4311aa8c02aab049f97c671559328a0eba0e8332cb83705632ec7ca49e1aecd89a431c1d22a9d495d0f6a4b1836068ae8e1691b225860bcb3d1360602bb8473ace1ad8d7, 0x49c786bb31c6c4d20748aa7525744307b5258c19fb5068a46c890e7c305e599c26030e8dcec2d11226c32a674c4e39ad8db20430a6ec124f69a1001f13fb1fc0c00061738988d54634060ad0e82595d5082124b8a0d08d76, 0xe2d1d468cec3acff288b9222935c233998a55554be39aa37058a1790ed6c57057000c80adb216353e985b6862355180555608ada7e1835cb7c5775a9b796feacdc1a7338aba1451d06659706e0ac65c5b256438c7ca4946, 0x6d138a0b30059150eaac24608bca94cfd56d3f2789830315d5092836525902b818001389571633297c6aa2ee6d0c02aab04ab357eba86f4208492e21baed5dc0cb29af6c7c3e0a913ccc92d6182f2531b2d7c6c4d202cb33, 0x438525273486398c08d9121e8fe00c0002b6c85902c0be35d437a10424972bb577032ca58f87c1522792d61855ad89a43336643399f8f3672e1089057000c84add3e616c46aa539830c6a7d58ca696a6de5bfab370409e25, 0x28d860b23330e443039000642e8c2842d17e975b64332ce1c8004fab193a0052ef0274a7128650013eac64f39eac158256ca5204f12857000c8190d3e616c458d5549c54e5b44180315115bd089e4b002bd7428acb837056, 0x642b2a7262d5837cefb53b5793eac6534a537fa8fe255ca04efbdf9ad8c1671d48bf77f439056ae95d5082124b88f92781965296b0c2ad6c4d2199b3219d874864032261c8003216418b6bbb1caea5744a07bae8665a28b6, 0xaa938a9cafe56f3c0328009f56329a5a9b796feaee16b8365409b68aab89567304a5215c00320a7cc2e0b3112d4c6a7d58c0316570b55dabc46b022ca9c98b6842c156815c3287262cbbd7a5289c789582813ada0600015b, 0xab35b576857000c6a9a5a9b796fe9f31182c06296815c0204ee0d5dabd811654e4a5f7d17edf3a10b040c00082d4f988b1a616063008570ca1c80c0000e4c027207200180565300be9552f9af558342039000a8957b0b595, 0x60952575d405c0ade840db000bad6fd409faad15bd001ae00032b1aa941c8570d75a22b80031aa77392aa62d568c2e8430a5cd5286b800a374c16a8ae000c29885540e400188b0baa819400534b536f2dfd1c02a04ee09a0, 0xcac6a7d58ca696a6de5bfab370409e25a502b96b5291af4696a8db1e6bbefd0d70014a16b5185754215a2b7a003cc004fab194d2d4dbcb7f566e0813c4b4a46dde7c5b7da80607a2d4e95bb049fb5256f8db0013ea71ced, 0x6c4d21998aa10ccfd9e8d16703f9c40b0c9c3fde53dd31678cf79662d2ede101231160019015b9fac6a7d316b205a82b574aea8410925caecca45287d15296b0c32f6c4d202ca8d67b0ecd3aa1768f20c50590000617e2f6, 0x28a665a2b2e0dc65c5b14928c9070c362690ccf180d121aefc2c800642c8169ad66353e98b065b536f2dfd59b83640b52dda76c0d87ce39f98b55b4ee9f0166bbe4faea57445d741d0665a2b2e0dc65c5b14928d861979e1, 0x666cc86761d1fc411fe059000c859015baeec72ba95dae8514ccb4565c1b8cb8b629251920e186c4d2199e301a2435df88b000c859015b5f8bd832d596356a6a4d415a6aca844fd9f18b445ce49dcc3c2cd776395d4aed74, 0x5f815d7b0656353eac6534b536f2dfd59b8204f128d762d4a565059a94b4e72ab6a113f716b079c81640015b642b597b2fc6353e82caeba814ed59303a117c55cd3a11615aba5754208492e23145206594a5ac30ab5b1348, 0xa3844800601594c02fa4e4be6aec888005cac6974aebc034f6a15445f8b1a8d8f35ed4bd62ad39caaed5b4e4a10c407a0009f563172d34b536f2dfd59b8204c0ae251b742185310aa83cc0063da50b7294cfc56c36c00018, 0x2a444002fc5cac6b008f3620bda72111a5eaed69ce52220007a2e95d74d2d4dbcb7f522a5112623566aa5c161604c0a94c0004497b51c5dabb2c3d6d026448002eba696a6de5bfa7cc4567d1b2235770b5c1b2a04d85d87, 0x5f836e8dac65ab38c88d59b8204c0ae25a50b7181cfc9c8aec6d8005d780671d42224444002fc2983d172b1ac02444798db5ed61d762ed0275b46d8005f83d18d2ebc034d2d4dbcb7f42088cf6a9444988d59aa970585813, 0xc0342088d2962d4a0572d55bf4682c800030bf17b0656353eac6534b536f2dfd59b8204f12ad4a50c5888adda80ade7750158244400601030bf2a551b60eb1a9dce31b6b3aa4911000c6a7d58c5caba575e01a696a6de5bf, 0xa5ac6e97d34b536f2df815027706ae2c558cbf29ed1b5a6c429e53b1e8530002fc5ec4483953d2240000c2fc0aebd8328592241caa5059000b99705402240000c2fc0aec6a7d58ca696a6de5bf5ed566e0813c4a16690530, 0x30c3d00025c1ea879fd1860017d2fa9830017dd6d163000046da15a000046d815500180682af69dd3b560ac59de53000059030c6a9a5a9b796fd8d912a5b4700ad2f026b52e0d595db5b4a62d75cd45c890006340602c912, 0x9f54d2d4daab5b8056a508298ade8b8f457939188d4959d54271d9a5e0b16a0af6b2d4700ae160276beb656d2aac58735b32b56dedcdbab77514b1983be66b02b574aea8410925c3c406594a5ac30ab5b1348666cc86761d, 0x30c6a7d58ca696a6de5bfa5b4c17b0d7ab2c5ae0d29027894a60002241640c2fc6353eac6534b536f2df8f4a5b4c17b0d75ad5658b5c10278971614ca1139a7ee2d60f3907a00056cade8094c000c84ad9120b20617e31a, 0x224c68a6601a117d2f9ac19c81667d58ca696a6de5bfab836e71dc160604e94015c4a36c002d41b636c000185f98056ace3a34b346dd3b1b6000890185f8c687a14cc037d2845f3582afa7251a622b1aa4ce36263d000112, 0x5e146e95e3d62c39a940d7b0f41409d6d2c75d0ccb2e0dc1585b14928c786bb3486382a85195d0f78c1a291bc30cf5c33336703d46d80064256d60d754208492e1e2032ca52d61855ad89a433366433b0e9862c60000c2fc, 0x5328e0db224c6a905302224440031a9f5630a601302b894a60001b61647a53d030c6a9a5a9b796fee0d59ab8bd976d2dad95b5632c561346e72ab6298001903210b23d29e912030bf18d4fa299806fa508be6b046dac6, 0x9cb38d62af66d01967bd59b205a98d5a94215d0a28e865c158cb8b64acc7ca4946482870f0d76638d89a4333154ea44309c0f6a4b180d1218d81cf8e729a57e623a78665515409311283251b75750e35315802a240a6f893, 0x9cac5a7e2f60cb3deac8933335d437a124b886d56d76aee0658fb626915f19957b6662a44b07caf4a4c6728dc3b944860b90e2e0d980d6481311542a39ab9490bc606b664cf6c8e126000adb21640bf29d97fc309695b2d3, 0xa2ec0db417f1265905b210ae8cb82b5761381edcf865000c80adb22646c870c96a634666ba86f42497156d76aee065b13486655ed9987c5266a05cba041e129adc2942e2d800322643864adb236353e97e53b60738d5b2d3, 0x2a68625386d65c4b10e13a78806176cfe0300018d0185f8164890f4a7a36c32df1c038b696d309c8ad86bb079fa0600032264236c2c8f4a7a4480c2fc6353ea9a5082995a28e2f615c19694316222ad969cf7a0352479d3b, 0xca4c1edb6f040060001591ca5bdb90240ca000268040dacbb935760de1b0501be0b2002b4008ab223cf281455802807804024030b11591caf7c618af1b03e4b49307b6080e6a136f0dbe04391130984299348e51a058172, 0x7e1a11a0e8f25d01c49800adf5c6b9dff1663206fe3a0da0000400a01e010ac8e5030f64af3dd7be30cc9c313460600034b1cafe40401455802807d68008048061622b3a3c0d2a766fa11f819338c6e5ae3597c4fd00c059, 0xe3aff449993372d720412e2bda3c2c9a609b0f9be0242de7022cbf51bb579300de6d40500000801403c0c0bf15656402093327020af35c1ca3b1fed689601823d96f0cba10120596f81640034b0100280c0ab17e03c729a3, 0x71849d98abe24c0064d38e24c00014026048041591cb61f078157c85580c21387cf9f69859000c92195597fad66bf537587152af5365840600032469601009008019564ac8e5ad003c050145580605f8d51563c07606d, 0xc08bfeae1f3de037753ea87de320000530185b5392842f71be1ad70172f81f88f01900019234b1bb57aae0de18cc959de36172002ac9c00185b539054c138095628438c5ee2cc350a62d80056e2c22cc002793b7725f38ae, 0x7eb0d45c8c8000395fe8080246985714b346050099597ba5585b43ec1e5bd098c800024eac9c00186e4b114b16c32156602c08bd97fd5c5eb82868d28586b0a990b600115c68d671a2001906461a2001925598d0322a8602, 0x346050020122b20621f1cf3b62fe040c82602d86ac1b01c81956284c743580015e7be35400008018048d30ae16652c729a3372051390132c5564acbfd1904c0af43e7cf4d0071561e01b5402ac508719f216e94270029935, 0x8ec35800008018051391a6024588ac8d62ac320048ae558a120aa063ed1d864000028358ab0e501068cd3059127564e000c372010ac8bf810320970d71900019200c2c55640757e5594de342c350235c006d334c16472808, 0x1ac003048c8190002ace045ecbfeae2f5c14346942c35854c86400034c16472808346050020122b3b4c6415687c76c5f8b68102d8000c8a68010ac8d617e4ba040c8000020060144e4698091622b2024572ac509055031f6, 0x191809562842f635a3414b0a70d4240b91b6ddeb80208ec00c580226fc7840fe367d91119348a3ac631cd0d60006e4e00937eafc4780db000030b6a722c5565562842f71a029c350902e5eb377ae11da080b03acdf9f601f, 0x7110111e165d8daba3269155d51f0f33183d08880067cef87a00064450079800b955642a0486eedf81001f9fe00df60223c2cbb1b5746768f93d55c1ce000ac8e51aa579ee8df001b9ceddca127564e000c3729c8b116d, 0x9184485d00086556448e3652a2eabb06f1295d2af21c5ecf245d0006ac2e85d00015024448800dce136e50039fe4494a92c0decf0cc93a9bed7ca00001049989d00066874c96000676c9827112001b9ee502e6eedf81001f, 0x3806e539162558a1234053de636eb84761607d8738ba86b81088aff7d957271b00d513969e19f174000061628ec2c0ed8bb8df1a0299591caf6459d591cf0d488bec1740800f9406fcdd8488ba001b9ee51a66f2ddca00ba, 0x1ac03b010c87b237c6b800127564e000c3729c8b12ac5091a23b6f3ae036c6b0001ca020d19a60b224eac9c00186e40a0040245645b3f93b6359ec8dfa680385d0d77faf74980b600076c061591ca359ec8b317772849d59, 0xae0818f1bf58363c4a71698e430dfe9400de8409b146021466700e3292000ad9da28c0019113626c002ba19917a65cc9264516d6c7394000034c738e700143e86a651ce0005b1a60b2394041a30280100900c2b2fe4ed96b, 0xae95d7955834200439426f6d5b94d32847e134a509c6d4f170a60006497185b0d7157952e4d0e38943cf68089d13aaf9e38018588729a334c16449d593806e404aac8d1bcc0a012da676e1f15687a309420ae00e9c8acc76, 0x2c5564729a64e468cdc85938024c5b0d7b922af69809ca943a741db558a10611c487b1a287ceade67b78a149160fb0a65743322f4cb92c29b37e2eea716c0019199a1d253400324389b4ee4d750dfca79335b298304a6000, 0x2b35d07419965c2f79335b352784613943d81b06baf89f56329862b5df895578ee5694a6943fd59515d8bd5e7babd874d211ae001901371d2001d4d75ae85152d86e32e3a5a495d07429e610d7000c9373dc60280480400c, 0x186e4b12ac0db1a06def31ae001920b6028010090081cb950edbf996172769d0e38885c738d70de84b9335b1244a0ab43e124001a5b24010394edbf9b933a2871c49d4bfa74df3c702d8024b01cf9510ba7907e05009d59, 0x28566078df3ed4d23b0c44c31bce680350a621bcb7705c18df601833e4c10a1cb1dc4b8006198343b8001591ca03b010c87b237c740001242d802012010564728ab17f0223de847e01646b80ec044b8640d700024eac9c0, 0x182ceac8121cafc0b10933806e556468de636ebf8537f25640c13043e090e793772f0d4488c46eedf9f601f030000e7a698164dc000920100305994b00835c2c8e8ab204872bf02c424ce01b95591a3798dbaff5c1fc8b6, 0x559564090e57e024ce01b98d1bcc6dd70affb7c29bf902852c5992e2ac5ec0c5341f2579ac9ea26e120174357d8984e91fa8de00cf318842867c7701800056472b776fc07844b7226e0000400412435c2c8e80284b8bd956, 0x85645b018d084a2078180003946bbf912405002012010030b15592b2fc02c9b938024c742ac8d014f798dbae15ff6f8187b25b4bd92e090dddbf01f7d875a104102d6060006cd86a98497000010030b100412435c2c8e8, 0x115640a00c1ca060c9bf036e7e4e19620b2823766f30a7b7daf288250048acbf97b3728ed94b4c31bce680350a621bd06f650cf0489996e734423ea893a2480001bb0038070d610b2000ac80e012d61480bf85403800014, 0x13747ebf2147fa164000a8132264001591ca5a5eec31186248004320b35435469fac01640034b6490c82c808ab20600a0e5326fc1442010186dc941f92c4564e1a08dd814e10092c7401c7c9697ba1640034b6490cb73dc6, 0x1665c0b6c2a136002e3324010030b10041ca060c99a37e1a100a12801cab1046df6bd564db9f9387bb379853510048ac8597c0fd4b609200e2ef1d2617f2f6637dca39a00e7fa85310de9bc3286782444cb739e611e4eb04, 0xa1c9e4e221782143c738c23dad6c56800648022ac8140183940c1937e06dcfc804347a109400e38658956208dd814d442016bc1644d807ca876c493f996103ae483f0914393cb913882b50bd0f1ce7b5ad8590009c930a74, 0x2a02284500052c01c7050a2adbd0e10002fda08e0000d2eaca815ecb0d52d211ae001ac092521040558b6000c900455902803072818326fc0db9f900868f4212801c70cb12ac411bb029a8840201f2a1db124fe6585c9, 0x100900801858aac9591ca0500c1933f268df86842506dd4420101cab0e1a08dd814f79859afe2b45d8b6a6835c703f97b2fc45995381831130c7039a00c70a85310245bc328678dcc2504c08e116a380e00034c22845, 0x2a6121bbb7e04007c01bec50a088f0b2e25f8daba48c47d782af4c35ec164006e7865728acdea87232b5c5ee1c156472c2a2962d0e68031c2a14c40910deca2ba19919a2a899cd40d97827f2f6c0939f84b0bc5f3cd87018, 0x87232b5c01265c4bf1b5741d0ec47c914bc0106618a55ec7deaeaf8082000413351f200190c111d0002f500c36e3feace092d9808879c37ea2d8001591cadbdb609115a00373c32b957a865439bdc380060ffab252c59c0c, 0x6fc0800faa49fefb0115e03c2cb897d749868f97b55e1f2000045592b2038025ea251a25008e51950e6f70e0025ae1f45ca0187e4db853de60613085915a0805b2a450a088209e10b200219008ab256407004bd5a2500dca, 0x25c0006920925c000061b72c55670496cc04ab0e1c6820e00219324ab37808355c5ebbc483d5dacebd883000864164045592b2038025ea251a25008e51950e6f70e0025ae1f45ca0187e4db8ff2c40605b2618ea54c24377, 0x39bc96150b4296164000e501c022f50ca8737b8700122b24a35c3e8b94030026893f26dcb15594021647c90620f3fce68206f4244975a82660449baac38682376059001692d2937000046d3011000046d3933000264973c1, 0x6ef1a3798930017a8654390183fcb15592b26e4e0093d70323012ac21f1a1faef3292003078151f32c1f425e3271fe5b1cf20e000e6f254271ec801931f200007008bd432a1cdee1c004c020122b2394946b87d016707815, 0x430224fd6ed8f6984afc757da634af8004c297653cb626808db815f000640d24772a8002f500c0a7bcf4514c0003940900401003af501387232af70e00b241c06162ab2566583e887c0fcdc9c0127ae0a58c86df80848aac, 0x4307a84c93072460c0002039b261e098d1331a10c1a41127ea5437b0465900018f2a7bb4aa47b6f09852e8998eb2da3fa1831a748c58897dadec119610005ec8796d12232af743963c080e68e01feddf4538231e54c4c954, 0x1fe58aac96d1918095610f2f6530af9062c3bba3da614bb2da3f81d03a00373891a68080e6dca3c662cb21d6306224fd37499608db813029c6a26cc6503a07400194338674d400064304cce800668740ce000668888ca000, 0x1ca048025ea0270e4655ee1c01648394901858aac959126734100f9a68de84881dd12804975a82660449baacddc14f798ad0305792ec310220007280e0117a865439bdc380498200240100985920e525bd0f9a68c78e680c, 0xb241cace89402030fc9498957280896255843f77053de606130b5e348fc4a9c0c1662b5eb0934bb4d1402a450a088209e10820025b43135a5a449800865567026095ecbfe7fd5cbc0bd6b3d21c14bc961d2803a0000400e, 0xa524507c800ab24ceaf11a5d9481354fd42a4cc002f64c0bb58e9330017aae501dc0443eac803548f60972f64c0bb58e92e001566af11a5d94831026a42a4b80044f96c6787c8000115647281200803af501387232af70e0, 0x1950e6f7013008048065591ca3802c907292046255ca03b808878412f63e5401009fea908a5e020c8528fd2bd14b0c9bb42abd480af811000c88ba15f0015656192e26e002af55d5fa4b8005cabd432a9a0f925c85099cff, 0x3b72c004aacca801e1cdee024030b15592b2394a4c4a7d04a2e4e89a1d3a13ca01411bb8e22170a7bcef9d0f9d439c5b6385fd3a40ec1012697906041a4ed7a94262c58104000824be104000c23dad6c0e800864038045ea, 0xe2380782e0ee34c318cd3aa3fbed1a2205940129f536a54c2176250ad032af74a2990738040002b20200900401d7a809dee87232808807ca876e5804102a97a5b1cf8ff1ccc994e8950c494004000c9007008bd432802011, 0xc5b806bc0115854a98c25002410400324bca0480060c02605693af601cbb4088005eabb2b380e001bd6e55c9c5b7c700e04abd577884e49d3bcb88f13e15acb8a808af0bd2b5d2a9fa04d6111a02a02000718e298b6e4dca, 0xa740a48a2d926efe4b08b600005b27161001c208b9370017b1c4117000cb5179140002a19682905200192569200003896b110c2180060c0278067d011e077118ce4916c001b5dc499a167838930004b5ab1170b2002e55c9, 0x5723329e0d961f8b325914a61328b200e001bdcb216400056d14964000331963de19800379300c3c4dc006f501010706013de172ae4e2dc022db8b70599adaf12af65ebc0eb3d30a5382c432d6200afe7208ba51bd981e2c, 0x1beb835cab938b51daf9e1a32f87efc16c000046f5c0383009841127c0c0880e01c0005b6f501010778137c1804ee55c9c5b7c700d3402b82d7b2f557f39274ef3c2641b7a25039cc5d818d101d486b34fea742ee948f8, 0xced9c0b227d4f198f30e609a65a40046e940758b2000cad9573a0dccbf9c33a80eccf9c5ecc3919501c5d8001b8549eb00e00172716ef501003aae61cc3fbeb0402ee15ad3858b69f55e1780bb010002b64fe026bd8498bb, 0x1502544a8000116aecb595b9572716e135ff6695fce41164058a174e29bc017706a79c28d46b4e174f4d61be3500037ba4b37c003864af3580037b983350000ada35306003599742e8000412892e8002ea5cab9395b2a8bb, 0x2f5958e81d3cd79aa3d1da00172ae4bf63940c8e9800150cb419032000274e51cbd441e29d1d0000058e59cb001b81bf37324672c0037570071ce5000ab649ce3800e082744e8001502744e8001a4814e1800e082544a800, 0x646c8990a10aea06556b324b8d886757f512fe104800ab6690d2000dee82104000669215040003e2760191be3ee814001f37a47dc00575332cef57b2807a7cc006f74247c4006b412bc1ad5d95b95724589d631c70f0f3e5, 0x49a0019f3bc49a0037b939272001911392720000b12348200117a404800030cbaa4800001ea2f000c80c0180000340c018000172ae4e2dcd66910784aaace00bf9256ea844003222fe5fc0055b41e83c006f741283c0015b, 0xf05fdba37f48284400008b576558a18013b4e83c3744824e526b7f24a641cd21100156cc8190000d2e190de1bc000045abb2a815046b4e0d729089ac6286004ed3aaac1e18aa404824e52695324b039bae6a410000f9a4d, 0x659c1cd6733a00033466ac7d9acdf95337afca3ce564800035a095e0c6a0045abb2d656e55c9c5a81508ea99c967f359acd45672cf211000022d5d9512a8175a70635172ae4e2d41037862d826ce844d61a441e12a9d556]
private def sub_c_0_3 : List Nat := [0x9f5335b58134cd7c9293164a099800704bb899800334072994005cab9297dbc3e6b2b54cc6264000f99bc0324be0035a5abb2b752e4a403a037462d823a0001920dd1ba00334669cd58fb35eb4e0d72ae4be53a1958d666c, 0x25800193293001b9d484dd52400141b3cd5ec9948000104a4d4180002c9ed40800ae6a653d80002c98537800017c6c05800d59a2135000dd44f89f0006404f89f000b5772ae4eb44c98cdf42666f4990005cab938b532838, 0xd08698946b8542002e55c9c0372daedd107948810bf9542002f8e1316237862d824c9acae55c96f4fa14cb787cc0c54c80016237862d82c26690e399081c4f93500b296a65b683153200137a819032ed4912c5320014992c, 0x958ac8007120b81700067325464cd3e7f7b25cf4867a84b1e32c2ae0018cd3526a000414849bf37afc95480016237862d82b95726f8e134c9ac94c92ac66de1f32a1063b51b794bcdf4414c80025572ae4aa120afe418379, 0x5744f8007065746b0d22ba001c315d2ba000d0224aba001c11a585d47a0038234b0d21a40055b2a8550005cab938b709832b2b54c80a493195567d719de49138b05caf0ac91e23dacc8f0006ea47a8f40015b4788f0006f9, 0xe2428050000e2420c41800dcea426d2dc000d2d4c2980014427f14b288f6564000dd4510a2000640510a2000df32c560000e0c8f51e2ba001c325923c000ce8e49c900037ac15cab928f1f31a438e640aa4ab81c4f834a3d, 0x59000357b2807aae800595aa67240062db9575082dc94a1a10d3128d0c317009c9af0c5d5d7190b8b016466fce6f64bb14484b486b36571f0a612badc106c44cf083001b9e3331100172700d34a6c20d583897b428041800, 0x735bc817f190b8ac98f800d620bc178002b60bc178002b691522800ba84a0d31050262c6d5dcab938b6f3df1c0384d280839f49252bd3ac0f7d8e4a483b161ee23e46319c4bb52a590adb8cac01060015d2c859000190c23, 0x3920027d4cd488dace4a483920000b67d64a002d58c5162a66e4ed627d7286f582ba89a9f3013c27a209408363f3ea66a446d67252408300175082813162316d5dcabe29252bd3a392ae5242433b1711f2245ce25da9e2c8, 0x162d9ee5582ba89a9f3105026a66d593e1064a8c99a7daf9fdbf85b64b977301c9cf61163c181cb79e1245877c99e4b9c20106002d58c5162a649f5c9b9437ac15d44d4f9882813c271d73c47834d961f39c963f9e4b9c35, 0xcaf9621513e0017286e90918b2833808380b9586e800ce172ae48dec2631458d82533750099055529a9f3367ce6ab9f4688107afc942660620e1ecb786fedacbb05b05133621a4905a4f841800642eac9f000b93b586f0c5, 0x80b95b391bd37d8b788e011959edf3e7390290cb09d43a4f69c631fe04fb83c139a32c7c0029963ec7c0061986ec7c00283677abd9403d532001331d43a8000ad9d43a80019403d4cc00339671caf962151c90012823be70, 0xba96aecadcab93bc35a0dd7ec7604a8327359cb389d337a54cdf81380b9598fc2a197b0d943f27d10e596248736e3049827082104000161fecb0002ba0c2ca000008ba9ad2d5d95b95727780dd7ec7604a832734724e9953, 0x11752e55c9c5a76908ef00825486e9762e7bd15fe70212415ec841000c88bc8dd000020d41da423bc35a095b57656ea5cab927406ebf63a6760191bf2a66f5cd671cbb9c89f2a65461073845ecad1e72be589a610400008, 0xb2b72ae4e2dcaa76b1f10970497f8537709471cc817a2a7038ed000cab752e49dacd39a108b7737e6f5f91da000379352a98b284400264caa768005d4b939c0bc909107959c89762e7b40e8000b938b5b670a2f45e4001a8, 0x116aecadc9c5a2542089d162758c770a2f2ddcbd670cad954e9e69cd810400095b57656ea5cab92740ed09d4c99a52066ccacddd0889d000742ea5cab92e086f0c58dd9592fa6a4c80038309d064128d609d000254e85ab, 0xa2074c0067013a742d5d95ba972ae4df1106afdf2bf6d1b9d4bd1bf2a663cec3d67e59c4e39c919497e15715d954424096b3a60000b16b2d6002ea5cab938fb34979ce9959f2a111067400018f4805e4006ea47e274001a8, 0xb95724e99da7cba34df953940a8d5345e3a60006f0c59407680009db95727381d3cce20d5fbe52f454cc7c053a60033809d3a16aecadd4b95726f89d3196427332bf7cafdb3a97a2a663cec42a7ad9633d9c790297cb5f15, 0xba972ae4df157efd8bd1d847e0c926715a2047b33e757ad9c58fe73d8632a1532f00156d3231f0005f8bdc157b30e532000480f1526000c6cc9920000dd48fd1f80065a9311f800dd4a4d08a11000cd0f2211000274e85d4, 0xb2b752e55c9be21044e9d0d65954e9abf7ca5e8df95331e6f4ed25fc7d9a1f9041000690e399081c768005d4b957246f0c51629aac125f3a60004edabb2b752e55c93a074f2b32f18a2c4ed67080a5d8b9ed03a00032b211, 0x66e424e9883e170f04e88300172ae4be513a0bb85b7766e002ea5cab939af35669d5c74197c7718a121f2b7713bc2d9a800b95724589d67cacbc005cab92371f289de16740e80001b8199bb9d0001c11a58660cc000045ab, 0xe177c75971913bc55591d07cc0caea1bd5526fc09be87e49219636b02b83dc64cd5866d0398284b0cdd9c000480cdd9b800680ee99b800dd474d2c000668960e98001501cc3980012a250e8000e242504a000b57656e51d0, 0xbe2cd4419bf55254cc792537a7692fbe6e17acb8a9d8065c644eab257e74180375ce39773913e54ca8e2f670392ce065961854e333d8799034f096101a74104006b10f21e400041b94022d5d95b92cd44198f2a6494ed25f, 0x1a479cd400002c590b2000ab7bb4b2000931164c813e0005a6ea5cab921e441a7827c20c00079ce83153e9a27e334c80e6027c002adf1d202000b22a3cbd9672e47910600330f2054c1e400041350022d5d95ba972ae4e2d, 0x8ff9e0418001065a6ea5cab923153e9a265ef94f38e5cc2cd73faa68b24fb5616b7e4ce19c80000c566c8680e3643f449052e65ef45338000058b13350006893e81394734d1d691cc0a8c0ae0f27c590d4269cf11fcf3800, 0x47517ac3928d1af9082b3f0000219cdca94075ac10832d375009dc994734d1d6606d655266be6477bed24d3a67e0019c8832d375009dabb2b72ae48e5cc2cd73fe81d06a9a673e89419acd223a3acf980ae0f3b06a136c98, 0xc666fe51b2f7cafc51b23ac7d9a9f240ece4ce4000082d3752e55c967220d9f8dc54796669ca234e32f653e88bdb2c941bdd1af9734236474f904180001020d9c969ba804ee55c994075ac133fcae69c65eca99cfa365e60, 0x2d3750418cab94699f3e58cf79f13c33994133b34e608bc69f19ca37cc0040100000200800800dd4008010002b6cd001002000cb401002001bdc0080100056d9a00100200196801002002e4969b94f9eea0dc2a4a8e2f1a7, 0xb2b72ae48021078ccdfeb54bf9a62c8dc7caddc170020005a6ea013b57656e55c9db1a50deeac106371f282e474ddf0783f106002e55c98791651d669c1e97c1f883000020b4dd4b9220cd30ca0043973fbf2004002e4808, 0x68e0035adcabe20b9a1719e2a25159345001ad6e5706e16cfda1000e192b59f8002d36aecadd4b957259c95331e497571da4bece400169b57656ea5cab92cbc418c51b89aac125f672002e55c97caddc17083000020b4dab, 0x903b2b3dc2a68e0038909c1380037ccae69a001a2a3f40ad091f3420018fb34582ce6370a96ce6920019ceb52d36aecadd4b95724a998f24a5e4ed3e668a8fd02b4247c5e4006f747c8f8000323b0845a3a3f47e001203d3, 0xb9572716f0b47d39d02ac87cdaa53520862966904000c7d9ab34582d459cca959a590b2000008b57654b48412f2cbd9cb4547f7c78aa11e33ad401670b2d752e55c9c5a690c81da69a548bb173139609a3ea962966a9d12c, 0x25005707c2a3509a7621768ff08362b450018cce3eac5918fb343f26840033abd68545d9640000105a42097965ece75a802ce16aecadd4b95725a4b427cc691a3cab410820000082d21059cb452f2cbc01670b5765acadd4, 0xceda333463ece69e13e92a326f67484783fb9e804000b95724045d42d210746002ce0ce75a97965e82062a7d4f0f95a13f1c7d9ab34674ce6d14951937b3a433d478004002ea5c9ce69e13eb39d6a5a409dca7d0fc91d684, 0xd759d32b68c9a7a4551ebd64ba5020800c7c00aac9a218b752e55c9cecf9404041d6addf5b04100000aacdd4b939a33b63e010fc8946bfd09a3339ee1cd39a93c1a24fa315a142ad885d9f09d28408023c6915471a020800, 0x8f103f4802d0000baacdcb6bb7441e6b70421fa253b205a0b4000cb1ca2d7566b787232af74784100013c1a24fa314b4e561779db38663cc398269979000fc746e33685a533816900000aacdd44f06893e8c5b939a420e70, 0xcae8205ae896f2f9c1832f001ad72adcab92fa1bd031410001499923240035ae55b95725f2bf16ef8cc16eb605a00001559ba972ae48c5344104bce55d6af95f8b77c660b75b04100032c728b5c660baace664100b7421a6, 0x55cf9f3843c94600550800005566ea013b5772ae4e55d6acbc84a6a4bef99bc1816d082150914492dae66a08001ad72a841005566ea5abb957274682d37e494c76943b59c12fbe66f19d5ebbd6302da3389d24c4630c9481, 0x3a4d14005cab92fa001559ba9a30208dc16241554e88d0869b5f92865f9c339bd9d885da12e57d8d1e348e608d0cbc001a6005566ea5ca879af400ca265e002e4802ab375346208083728d3e3337fae5f33f121237058905, 0x302da08a2496d733449800410a86e4dca7cccbc015597e2494c75d4d1afc9960cad299c33abd6ce30ab65345483b0c20c057af7ba1cbe8d1804f0083249097dbf8151260a0399a8024399cbc92a5593049800082009f0c0c, 0xc02f98498b519658484e66d1afc74a12531d9c1ebbd680b9d4e4e89854f9f3de9268a90597d393b090e40efecf06a20dc92d559329b093000104010293a4dfe408326d0630c932f001726e53e654200aacdd40276adf4093, 0x3a48aa40c0d7b47f520b7e058d1e9a5360e66a1cb492c98d24001762cc7be0db47000059a2b45001938bb0ff2e6f65a2800d10f5b3a97624addf5b0b5197a25bcbe7058cbc0055b01a034002a1b9200aacdd4d1882020dca, 0xe32d349e800dee4f49e8006444f49e800036a5d4b80000200aacdd4d58642e4e01a720c921bdadfc6d8399a8bd0886213636c2d76e8d36c98d3a0db7ccf07f41382c79c0b000324e4ed3800002ab3726ea34524a10700829, 0xba89a8209c7d59a53386ce24af94bb19001a6934660116a32da1689cf7a49f3b49a720b09ed34dfc599a68357bf191be05a0580005432d06a0d40055b36ad340057236a6d4001a4bd06d9b1c646c2d76e8d36596a5e7313d, 0xcea0376700e2ec495f2b2f058fa1f94391957b8b4ec327ad269b34e8c924b4b02c00016b2634e6e506c1c1a8c1ed380034d68f190aa29e692002ada9e53c002b9a9e53c0029a01569ac78284646fa1689e800b9572401559, 0xb9200aac8410599af34cce1b97533a656d5cf9551aa69439a269ca334c005f389300010401559ba97250402ccac2ef3b6708dc800fee6599d95f2c47b05800104041005566ea013b9572700e8c54224ce3990d589ab4a670, 0x820007d0c315f71f536908158907615e4defca03e56058002e4802ab37502082cc7d9a3666bb1279c339ece2ec5cdec8020000b334e6b08200aacdd4b957273a4a199d9586e2a3d5cf94499a7d29b60d300194424c005ca, 0x63d005c71f430c57ec58e5b6cc9e901f73a67427908384d780931773aa87ee912a8090406bc70a85bf65676422845000dcf18950800e08d2c3586b001c103e208000ae9d8a020017c6f98bb000a4d010930018b560d0e, 0x13626c005c71f430c57ea6d23b16396dbcb464f4840a243982f7013931bb377a0031e75b56015c1edaf0344399a008164e99d14382089355e2285dcea40757b1c62b9f94a97a08a00099901a03000802742c3114be69088a, 0xa1e39c0eb60000c90608c1000d43120fa1862bdeca792bc479ac3f2d0869a0535900069cc9dc715e35461c746aad60001591caf65aa8001f571ef54391957bb5335000080f05b4e00156704604ab983381813c0c80c00016, 0x7080007d5c7d4d983488c315f1ff2d6c511556551a00930228005c71f430c57ea6d231ff62c72cb5a42056aabdc04f120fbb8a22951853de6f836209bdbad3900ce970622800654c5a105acd0e4f30aa080c16c0e0c0050e, 0x7e501f2aba9001564a9dc71f430c57eca8e4e3a74ba3c5a10621ce81773a9d3e387504b1d3800521b9e6bba8001acd3fba70013a7168419d13ab8a3a3000058c6b8e001b2b2be60d22a8d3ecdc7120000b384708002adb5e, 0x77c0027f52156aee8002c358d4a293b1762d599da0005f2bda96bb1000bc176d277560007d5c91d9a96873aa0003eae3ea6114e26ac8c315fa476547271c69f2be90815982f7013c485ba6e6ac3e4daf034cd74e3b0af16b, 0x7900007d0c3b8ef05e295978a0014cdc69b6f1400299782f0400619868f04003202d05a00011349ec55dfa4f00066af640377e0037ba4f49e000ada4f49e00192113226000969132260037b8f31e6001dd2bca2eb5d70567, 0xb8b71deb36d2d027de3993cb4f4def6567bc001933de7bc0030cc147bc00357b2664c0005a9de7d0f4c00712d6227c4f800e241ede90007544004aa081e693db616878b95cd38cb0a0f21bd6557920014cbc87900030cc29, 0x82ad1fb22802b3aa87af65e2be27e3b45deefa9ebc97a4f8b2b9a7196141bd36fcad954ace7180cf8f2d3c9001719934977c60007d0c37bd9cb5517e744135f1000642e89d1000ab65ecbf0002fc5ee1897b0003e8618af, 0x23d8ba08800357c64d38cb3e4141fd03f7a4aca018007544007d5c76f4dbcd71597e8fe8005c68cefd0005ec334fddf1000dd48710e000d606acd5800a6b57aae2c37578230e3aa2003e857dc5b8e02cedce97473ac09e2d, 0x82d9541fc171b6f79e9eaa7bf058000161b636c006b027505c0009d4226af8cbaa2003eae2dc756454ca7e407cad6cd73f42b304609c1441d2ce0b0001a48390700052677e0a00066877cef80052104e098006430b609800, 0x7c4ee8b2bb480705960bd277d08e9ebdece39775541f16af4e121ae0a6fd377b357e8001b7b6c1230900032683f07c0061983f07c0012a3267020c41a846000c48ab7cb068003263d90600009d200b0e97c037543eae2ce6, 0xce3aaa058db7a6f7800655cac3eae2bdece309a098915f0e0a7289f850001ca36f16b098002b757945e118001f5717551687ad0580052da5cc6601800ab9822af08b13a6ade4d35586eaf0e3aa2003e857dc7a5ebda7f21c, 0x96654ca7be56b683a3a4112b2838004e6a6ab0dd5bb19fcad60196513a8478c8fa1862bee3bde82eaca5984829edb1ad96841cf1def0007a422c4eac3a6a871f12b52cab0611d3d7bd4b6973198500007d0c315f715ef428, 0xcae69c65850516deb2ac28000a4145a8b0019541fed57bc003586b10a414800535586eadd8cfe13a871f116582cad60188b1f430c57dc7850f1d071de41c0029aac3756ec67f2b58068704ea11e323e8618afb8ef781fab2, 0x54263d40c6e85a001c73537eb0a4002998510a0006198610a0000162aefd0003c9a6b57aae2c3756ec67f608c38ea87d5c5e3227445bf4438fd9f12b52cb00d0765734e32cf90527bcac9e937a6df95b38c2832501907000, 0x868c4787bfa000c8e4b4340006accc198000998cc198000ce8cc1980007c900c3086600362e5acafb2a40c30001b28659a7cafba5d51001f430c57dc5b8f00cf90507bcde9b7e567e86b8ace71d88c460342881264171c29, 0x113151b7a0e001ba4ace7162267624c54000be186ce58920015d19d33a000f9bcf79e0037ba1b882000f9bc3876000c9e5639af4e1b800a2d4628bae985a00374baa2003e857dc734e32e16d2f0a10cdfd37a6de660d7159, 0x9cd4f6fd2bebf02eefb3fa0017b0cd401792000adb34466f1400535abd57161bab7633fb0461c7544007d0c315f71de4a0e3e22550470ac5aad4b2c166d814dfd3c578f00c5a993cb5b1500c2d86f0ee20ac1846f4de79ae, 0x15f716e3b82e158b4b2cf37b1059b604bce3975e3853dde2d72d6c5402a0a2a36f8ef02444953db6dfa31000d6612c258001f430c57dc78e50262a458000058a8c540003e8af4168020028b51885a38de2ae9a76f2568f14, 0x8c4002cadababd8732a401a6b57161bab7633fb040958c4e543b395001c103b0760007c47d0c315f71de3ec5403161ad0458ccf3dca91072a0038438d8cc002f638d71a002cadababc2569ad5c586eadd8cfec118707d0c3, 0xeaacadababd87107654803573041001f430c57dc778fb162c35a4de115caf1913a22e798ee4ef4ede4c666261227a99f7c4ac960b95001ac13ba770002093ba770003e857dc78c43ba2a0ee000c98770ee000c9ae3491, 0x11719e003c99e644353c8a85f236450005d4ba6a4c8d000a4217c2f000c8617c2f000c512748591400309bbf21a63242800865c108690d0017b1ab10d21a00054aff21a259c790d001ba92724e000cd12724e001be65e467, 0x5d67f38553d47a5fe4443a0a70e8002998750e8006198750e800323911220002663f87f0004e4a76aee4b8009e700242ea79eb2467369e92c0037be3792200316f0be15238004586a7656d5d5cc11872af0fa1877178c89d, 0x410f6257000575b9e4ac95001c10464ac0002a04608c001656d5d5e12bc19a9d5cc1187279c96e2875a1d6a7627159c7c9b13d0e80070413c2780070c97f26c0070871ee3c005ec71ee3c006542d75730461c9eb4f24babb, 0x72b95c65eca3e414219c586a674a4570612b23a79c968748ea9dc66626c52564f5936631c107672e56738c9595dc3c384e6d3c2dc00299dee1c0380000e15d45bd7665d8152e0bcaf2d945f34832a4710f0f57f61c000165, 0xb37111c44a34d2da5825e41c0037b8be32a000ada4217c001d5bb1a422f000595b575730461cabc4029aac3756ec5073fa16f4b697c03632eea830b7000eaacadababd871076548034d6ae2c3756ec67f6081f42bee2dc7, 0x19d8bc928cea42458905d10ab9ca800b57655f4109c7c8da2516c2a0fc5070007d032c1755dabc6577971941c8dac3aec89404eb6d6b34c5b38b4b043cdde0bafd07f41cca800df33090f0001975a27cd1c02687db5ccd, 0x3498ccc800d87432d6467b915205a496ba68fef2a1a87f40032de789032280019001b8ccd2176d939db466c87b3b2a1cc816925ae9a3fbca86a21d00092506f4c3fb001b273b68c2f2f5a1290920b95f2c2ae8f0fcb423fa, 0x7d18f86582e3ad6ac84a0eb2b5a27ca05874f98929a23b4838006d8ce0fa31f0cb05c758cadab213655075689f30e8929a23b4f991fa3e40a654003777e20fce3b427f5a4a1d00001ce5764e76d185e5fd17624bb41f8e8d, 0xc7cfe51da3aa0a8f0003f138e542574ae001c1a7f23c5f2bd81fd05478002ace1cde5832aecb8001bc2ae71413bc1ab451c02687d3636b99abe51fc96d2b2c40070c92d258003408a52580070c9748fc00195de02776c670, 0x47fa55f48c3b851280015b4588b0003e71957ba5544a00065719a36b0e04ef54b87cefe4b663e7e2838003e81966577820e9628dac3c4a0266991e1950017aaacd68abcbb720a364a02741755c971845f396c6ee8f1044ae, 0xce503a610007c0fc5a9b5a2a70325e000ce59e409e68872329963e020e4ec83800c39bc37955d97400009eddd132c40020ead004db5ccda3887ccaeb9daf8ccd38e5c7c587800597cd7122523848b5753653c13b4c516706, 0x20e65400195daf8ccd39932540b8eb20ead13e68e6b943f12a58e79ce52e883be72772f335e6adc3308e5c2081cddd3483f0e79d0d416b81601c90dc57d2df0139070004aab46abcd19ab1f66bd5d564a998f381609f2053, 0xa0558d8c45760f4ed6f51a5d325e72c49625428caa4f4eeea20ec54d23aaa1c44acb107400290dcf366250005210e21c0006430e21c0001f42bd076788b10740032683a8380055cabdbe8eb02e32a7c50443b32a0032b1cd, 0x85eea22a4c4000b4583d1e870002af55c1798208041d5f33ea66af06d74ac09aef62d846b6d0555efba843099cb4f24bad162147a0e800abd5705e608c38ea8800fa18771ef3531a435a27caf055efba7d2f80b295f83b19, 0x7dc16783aafa050e2724979cac4a851655c74ed2bd211f430c57cc4e0c255044c549ee791f9d62eb95f651f2839229cf0005750720e0006430720e0006405d4ba80045ee79cf000c32e79cf000dee896628001f430ee3a77, 0xabd0757b531a42bc27d3191789f82cf079fefb957d028714ee722575f15a30e3aa1f430ee2dc75c725e72c496255168516573daa890a3f49e9ddd409f505151b6b740ee8fc006fa43fc1a4b23f34e8fc001005ed4c67d319, 0x92ee7a9e51a624ae28539e0013e67faf65e14853f00016f656d5d5cc11578800bc83abd93f531a42bc27d2f80b3c1e7faaf7dc8fdcf53ca34c495c50a47e002a3b155a73929dd31a34af58950a73c002cadabab9820800b7, 0x1bdcb1963001656d5d5cc11872af2f9a634857c0594aec6576af0ad09f809b9e02b4a60e2c19cd40a0ec38a7925dcf00062ac4984ce49fab060e800df80838541c1230700070870f070005ec70ee1c0053155efba81438, 0xc6e6211914e28202119001c212cc040017b1c8259001c4b588a714e0037bb242324640012dbd856c8c9190009718da592330108c8006493126200025a46662000c5f4212816304028224c96001c220ec490017b1c341d, 0xb06644d7000e7a63ef2e2a253854c8001bdf244c7000c90e239e000bb17a52947e001d5100b2b6aeaf55cc102dd1fe01be82edcf4fa99abc290d2b5ec94977b161ccdae82813ad15b64b119a5efb984d3c92ec421c0b7, 0xb8ef266d0293a536e638bbbe97da6ec8f8a9067551677c1368003222ce59c002ba83306400321833064002badcf23e47800beef15748e3793374006f2e2719a6d800a774626cd1778ab36a2cda00145a8c0e378aba5e4cd9, 0x4efb2a31bc7242ea0005c68c718c0061e9c8f8a0cc410402538548f0013ce7ab13832000800fa1862bee38ee8a91ca47a778c43b8001001f42be6dc588329dc770ee0003dc7d8fab8baa8b3be09b60007b9001f63e857dc5, 0x7be32f6505094929d12053a90f5b5398cce33d5bfb6f0ee890006f7448890006c52003e8618afb8f1519acdb8e92576570f8510d0fe4630003b9c76c52003e8618afb8eea22a3359b71d217eca7500007d0c315f71cd5ba8, 0x628f4a9f4e7e14ae15a517448002f89001777d28b3a8a770658a53e9ceae2318002002decadab58582d7aa3f9fb35c5ddf4bec3ddd50fb1f430ee2dc79b53666e8eed8ae38e93ec80054e47ab4450af1d46e98c6a8490b4d, 0x3a5522006a71dc001e4c66052ea0000f77544015a0bb7517d15a0001ee4007dcd9bed375d43c98cc0a5d4000583c57852b40002dd7ad95b56b0b058f77544011fcfd9ae2eefa5f64497c78a02ede08fa71c63beeba69dc19, 0xd620dc1b8002b60dc1b800584bb294b18a51bc30f1d09b2045d42b4612c127b2b40013969e497576ba575ad1c635215a00016f656d5a24aba743782c2c163ddd51001f63eae2ab49222ee72c8fbe97d927cd99baea0772bc, 0x25d3f66b8bbbe94b47baf89c62dc00305bf94f87b80016e3dd61100b2b6ada80fbc16bd51255dde0bdb0f0eea113f6852eca52c615a535be94c6908bb0b295d8ccfb54e5977ea5206fc660b9437453fe020200a12cc77000, 0x5f0ad0000150278468e0b7b2b6ad12520adabb6af12e9af4be7e57d5de3de71a24001471760eeab8bbd12000a696a6de5bfa3805409dc1ad956576aecabc3b800595b564005bac21dc0568e52f026bb308d6dad78330255d, 0xab95797cab40003e80a8130163b2cadab9718468e0b76a03ed124faad6bb07755eab980176f145f34867f53556881df12b5a5d08e8cae279345f7da2a754890000fa1862bee38047f3851d50009e6ad318ac156800283d05, 0x9f54b682a52afb7d2978bb2332591200002a04e8e595b56892aeaedc835b2b6857ab83e8058ec971845a82b45f34d67f403c633cd03be24a08da01800582ad672c0361341e9ec23806002b6d68a4d486d4dbcb7f706acaec, 0xaebb6ae4e6adb5b320b099cb4f24badf8074b5d8d199fcba5e2bc94768d80a195c293cd53b0c0280000a813c835b2b6e11a394d6beab4a5f3ea8425223300c000fa02a04c058ecc23472cadab6a0892aeaedadb5b320c03, 0x8c751e47ae27928aa598170007eb7dbaa966002974fb77523c002e978af2631800a334596b9950014b40a813c234700bcf35af8c68cab5a5da757153b02e001120fa02a04c058ecb2b6ae5c611a382dda80fb1862bee3d5d, 0x62e3de7b48f6214ed712e6a320500052e9f605e478009f947d59817000051120150278468e017a055b577aed1ef38c0a00002a04f0052d0288907d00b1d9656d5cb8a382dda80fb5d957aae4e65dbc505e3b16133f80b995, 0x630a9f7e83714f0105380073cb060e40300156d12224000bd6cad5cb2364d12000abb5788d23fa403dc000b7b2b6ada851c448052bec03a5ebb6af12e5d94800a00044805409e11a382decadaba5a052b60ee5db4828112e, 0xa60b8e75800a3f4c56fad5a2d4a96d4eb00136e8e52f5aeba2904e1000b82902d75bf4a66d800a33459704da0000505bd95b56d4300d35afb7d05d8f75ed4c9120a7a4229c006135ed4c58dcc45db4a57827e9f495e01d02, 0xab34e6a02c4b82bfa8b013bf57e00adf6be6afa77d20a60b7d71d1f5880017430aa3f3d9822dfa053bc00540a2eb1162000a7d39e775205d14bc8d2f5c2d5630bb0a9dc0016fd295d973aaf595c2d3b8004eb5d14c96ad16, 0x61cb8ea2d16604b5695cdb0014c300df4a117cd5f2c40014d2d4dbcb7ebae73d3e9dd5670b5c1c2e04c0acdba80b12ab83e600c2aac03e000baf0dac4c354fd89ea8d4e38de2c02588002f619a80500800534b536f2dfaeb, 0xbae7083ea2e0f8004e15d73ac1f2c45d147e97adf5ed5017fd3f5b54ab00df4a057cd5f03e0013841f4eba40b116faf9a3f4a571d16a7eb5576d2b5880001f4eb9b6ba29791a61785a9cd9507c00275d205bf47e94ac4, 0xb11832f5c2d3c08d2f05aa0029cd40614bee732c400145d6a52a0aeb108d61660d4e6a030b614b1e7b557627aa353c020ae0000ad2d026c6ab64fb62eb100052aa2eb12a02f60af4b6782f90ae00164afca593ed8bac4, 0x58800175d175d015d6fcfc02eaf8772d59ccbd6a02c45e53ec2b800615519883079f6b54002e807cbae8bad4a2cf1471d34b536f2dfd2a5b53f00babe57215eb32db62f3ed6ad1c02a04ee0d595db4fb02305a773d988057, 0x9f6c6ab35325b6bc16953e5880028b8175a94c2905165893ed8d566a643aa71af7a77501692eca4eb6d7853e1d40027dad46198c6a32c75935756a8ea60555f546a78043a8002db60b4f96a8005e54eea03075d93da93b03, 0x9ecc407180025ad58860ea000b6a7e0175733ee7b3101c60001f2eba2eb528b0e378a15e905305beb8e7e0171dcaf95c8ea9cd3c162527c6b4e6a359560f85a7dd5e634bb6b305700005d6253b5eebba7dac400005e90307, 0xe8c6969532218002aee045f14ec0bcfba00c6a9950a5a4ae29f0ee00015e9a5a9b796fd75ad7a40b8174015027706b5d6dab2b618baedabd5770253ea76c158160e9e6adc71cf6a5cc40718001c74e977f141d405f0f4fb, 0xaa294512594a6000410550aa0018bb2e21838953de01c40019a25321800280d005663b800317a1138d7859a1dd85acb3682181d27dab39e34055c2b5a7d4c985874000bdd8d53ba64c55690740e80017f2f8a7605d8acfb, 0xacacb8cbef14b2786bb05812e239c6897000baeba8be307cab78a597922f80012d20896400508a38c5e9407460a3b929cfbc62c6a9950a592ae29f074000c158b817566c642ca5761b3dd5ad321c55d1b5575421782bb577, 0xe800179303a762f8000571c7471705205be0f97587412ec1e9daf25dd3c03a0000ae38e8e2e0a40b7e8471707d4a0774fb02eace81ab856b4c84bce35f0be69f55d61785acab6812e00175b0e61b4fa72af958f3c05f574, 0xa743197ccad18c0004128d51a0038bd66a1592c8a800be2876e462d9f6c6b8bd0a22b5d1b5575421782bb5770aa1f45141d12e0002b8e3a38b82902df07cbae840749cd3d85f52812e3b982a539f13ef18ab86354fa992c9, 0x5c14816faeb0e97c700e2db908755cd3012ec5f8b9152315d437a10aed5df94f260aaa3452b6adfee1c2007d96431a734f248cc1d7ce23a743274fcaf080001ab0c91920010828d62f5d794df143a1bf934b2472bc85f61e, 0x57cade8083e00015c71d1c5c00fa9a2eb08149f00b36afab52874ff0e95d2b2b2e32e3512c9e1aec1602a88e3f44508b84497232cd3beb0fa6b81f00067d1303e8005d75d4c1f2a0aa9643a000bd8669fe05500015c71d1c, 0x9c94012831040f398630009f7479dd08e000c618b52a0fa0026d4e6a7a0f970040a8e15d5e0589c8b403a0000b0b668f2e25cd4c02c0009f54a9712dda3c1600053ba2eb402b80007cb828c04000015c71d1c5c14816f83e, 0x63638c474fa5b24546a0001f74f2a3f14792451159fa754454003125f0b8e9e0e30001f57788e9f4c417153b1a80017b312acc1f58488eadb4a8098c61920017aaf66375992931618d89666b105c54ec630006373f9da3ba]
private def sub_c_0_4 : List Nat := [0x756bd48c56663023a7f61332a60e7d2f15b54629e2e06134f4c18005c54ed863109e73996096340e275f1183000c6c8b99511d90409e2599abe171d18a78b818953d23000294b18a513eddd1170003ee72cf5e2918c6a566, 0x9e6456319d605c8e91befa806ea8f8a0839b0ec718004482f1d5af55ec462b6d2a0261029ed1918c2398b58fa5389666d8db1c100002f6448eae7f0bc5ea462b331811c60e93bb44a4eea725004a0c4103ce62300017b224, 0x9cd4f56083e5c1392a3ad00b145c2000014e051120bc5eceae7f0efb2b6ada80e3636c42b353b92eb8a7d2ef18d4f009b09ada318000a70288905e2f67573f877e135ea2decadab6a03ec4707dacd311890e39f4b669db03, 0x5f0bbeb30740014f3781d047ebd1d42dda503b95bd0a56aae2725495a41d0000145ec29c5bd95b56d41122f5c26eac5e4fe1df3683a0c91a81030f88b91c0b82000016e05053cda4482f17b3ab9fc3bd7ad95b56d40200c6, 0x1f430c57dc7e280b9d1efaa790064bae960f198470c9e1f161e3ec51a8003598461920007dc63a8f4f17c5660fabbc475275c54ede4b0c4553ce598c60015730f88b91c0b845800a654c290519a2c6541f527a781d2ae3ab, 0xa7aeac1f4fea783bf8a08b18c0f8000b7028bd8205321f029e980fb1a9bc0089d0c3d18ea3ba891ab896c88e756c16718d40002dc0a2f60814c87c0a7a61482cadab6a1571d5cfe1de22c637141a93946a0009fc3bc7c0fb, 0x9c7599da3097753d9f120718c00353b1377e1d0000b7028bd8205321f029e98520b2b6ac7d87407dbc0089d0c3d18ea3d3c7508fd7a2e25b33ee8f08e4a6eae7183e0003eecadab16e29c0a2f60814c87c0741a94c1a855c, 0xa4e3198c8594ae45c4741c1a2ee8b2b55c5932871c007ec7e8630002b688c7180007c2dc0a2f60814c87c0a7a614807d8fab8bbc0089d05d98783a4f39c6eae7f0ef18cc648b88e1a8b656ed191a80002bba81a80027f61e, 0x18c0035882604c000ad82604c00190ba622e000ada4a22a0027f4f6a7a81ddf3e21dc0007d8e311c3b9712527932ce6c8571c6002b6717027337128ee0019043e813e2f896c7d8db1c38c000fab8a3e03a2f69fc3bc7ddc7, 0x774162a509e13c000f8a0840e7361d8e3001656d58b7028bd8205321f035053d5c7573f87788b07d4c2903501f42bee2dc70e93cc631951c63b98ab0949f391dfd66e2e2810e3ba2ca454473aa82c347299176aa838134ca, 0x116318eb02e475be84f52746eea871cf36bec347703e0018b67faf0775485da0ee001656d58d4ab831b7d0144740b8eb0b75ec102990f814eeae7f0ef1160fa985206a03eae299546cea871cf361ac4eb34e4a7715886b09, 0x4f11e19aaa68d1ab769dc90db21a8765439ae7a50b6018238c0055b0da1b4006f91a83500033e8a2350006f99723180001613c27800366b7e2780035769e100000a70282decadab6a0bd820530a643e01f0d4ab8eae7f0ef, 0xdb069800ca20020026991734c45c003e594328df380122e003386e1cd39ac011cd26200df08ee33e8c8778f821a003546a2a923e000290dcf344778004cc62077000ce59e4b9ec6cf5a4335e6acd3081cd40e71c0c93e9a2, 0x2a45c0080055eac28d9170019af34801da79aa3786dca873650ccecbea8d53668c7c69f6545e87fb2cd31289444369ca43490f90868002288a9f210d001b3334669cd79d32b68cd5db3f384ce2a4a8c86be594245cd3e94, 0x31000190c36310001935c693e60c006b1d6013c27800521b9e6b118001ac4110220019a735ca194692086800d999a73566b02600800ed30db33a37e54a1ca98a92a3cbe735cf4a1a1e43669ca334d9ef3e43edc64515bab8, 0x87e92000800c7c7372a0e10dbb3c70800cd79a66765f5465495366a8df6ac00d95cd18f8098028bc4a8c99a79a79ef736dd21a730e6c81ca87f436ecf0063b81119f2303bdbcea81f013e9e234306be09898821a00148188, 0xd7ac974a10d0009e0d127d18b9a334e3eda79c339e76011a31a13f2d09afc943d9d885db60478401b1870800003b4f386cf002002d5801b2b9a334e6ac7d9ac09cce8dea9951e5f21ba10d3128d7334f656cbdba14070ca1, 0x18b9a370e3e0276af482a3d27a1a1e4a3310605246ddd885d8cbbe13ac65c00176d899a73566b00238637a7d4f19588686dca8734d12a3879a4f48686d2231770c983ce749f09970004515bab802a45cc4000d1934f48aa3, 0x43ba1a2cc3ccf39c8b9a237c2add5c117a6971743a3400200319b4d7e68d0005950907581939a446000058062c47d90721d001641531fd55881a4c20e0019a400a7d4f03873566b8df9588686d005439cf50fca8736509a2, 0x47e003482234739872cee6d959ee69a2300133a2c9a447200339679d203153ea787c134d4166132f164d222300005b6f9970016ac0166bc7d9ab34ee1cd000462a7d3449e070c6fcac43436e54a1c735cf4a1a1e65e69aa6, 0xa1e6070bab722e964006722519e748001b5688cdf9a231da522f40e8411b9b3e7ad8c57072e83670918e93e0ca8605255343509b63fa230006fc7b1b37e6928005723666cc0055b47e9180000b508ab0032722c4a993c4dc, 0x5859ab900198330ecacf734d53800cc39692ca9e924a340055b3c696400001005a433c928ce488cc82598b39872cc5e34f34f3da78dcc88c00190b566fcd118ed29179b395c1cb98741b387c19528743d494e78ec534, 0x3b06fcd11bd6d133b4a192d4e5d0562c95ab550e11c2000ce8e11c200171a2ead5000a66e34d0592001330ac158000968ac1580032de5acc397730665cb2a3553ac44fa9e269ac70014d212ecb86aae72a1a892506f4c2c4, 0xa1f7bb48e93310920cbbe1d8903f6e8b531000390013b560091ccce37e6f4c76573499634a15c87b9528739ea1eb24c0ae0cb30ff48e934905900a9a84db1fd6480043ba19700003a46224c4a366ab240019058f0f790459, 0x54fb9963c0e4007f72f2c45387be492e800196b62a009027080022338462330e5dcc0a9f2ce6281c800fee655887bd4f492310001119c200204c017205923153e9a24f05e62c8ab3498cce3eacca9439704a1038e7a2f43f, 0xdb9b2f732e8942bb86e001026b10e3af1a68fc455e5435124a0de98588000e3ecbb57aaa0d9ef4b279a40e5471cd4ce91a87ea6040a9bf4910fd788001b8a980e2c43b0a72074923deb10001bf37b1797700054ca8f2ce5d, 0x1b5f5fc5e588002d5e6431165511ca03ac76962661cbb98163e5981c88c006645930f4ec2c4000621532a35889f53c4d3310000c42a6547b732cac4cb79e0fec81588000c42a65479676e1c2916b1162000310a9951e59, 0x19872ee6054f96612c35262b24006642f398b7172039b95055a2300199000dab311655118c5345988241ca0940ca509880016af32188b2a00511aa61b8a8d74659db8bba509d8588b1f19eac8bc88c004297eb1d9412c7, 0xcc38cf5645e3100033200131088d64af14724c46e13100062000a235939911caa65479676e2c426271df8bf558e3c32e65439a4c4000161e03c00042586a4c498800cc86fcde98ed28bc5532a35dcbc4007202b87372a2f1, 0x2a48e730e60cb2a9ce11732ec00409dab00442458905dbb1b8e61cd903950c865b51a5729a3d90063b81119f423bad11b78c263aa73d43464604c3899102b3185ac9592001203cd5920005408110200373a9099e88c00660, 0x2ec5987b3dd5ee000c4661cc0b10b99252a5b65fa8f06cf952871fd68ee7878d34a1e45c792f10010c8790f2000c90788f1001990989252a48e4c4661cc1965539c258800564ed97ea3c1b3e543fa73732ac900199098925, 0x55c00000e64262548bb1252e6b253ea782f398a2cf203202ad704d3d23a4e07a002c84c4001312e6494bb152cc8006d5802473987302a7cb2708c42c95e22c482c6e5ef4d2453fb351950ae16b7cd204ec5959c4b2400109, 0xcd01502a00076b6500259303120b067cc73707bd70a16561239b03ea15bfaa4130b24001d8303655b4029324dfcc6306000748e61817cc7616480072bb273b68c2f39cdecaae01c5d9f915484ba10d36bf37b95f60478, 0x263b4f38395d939db461790276ad57439194cb082dee80f1e32becad96b24a91252a8fc557000d9595f386d300476964c8171c748b59cc303439f325f064171bfee90547502db12685a9d6480053371a70342001b9e35b12, 0x24a551f8ac9001b4f38676d1ba30c71fd7e38cce380e7acd266e5347f6a04d465455c00000931da79c1caec9ceda30bcaae162638fee8d7e2693199c7320035f900e7ac32af73492ec5a69a3fbd946a26e6545025a400001, 0x60cf98e6e0f7aef6aca84d6f2e6c0f8996fe5a4001dada600b2a50e39af99a7b1230274a06476482c1989000da6f98ec25f0652042e38edd2751bfb42055a9d8931200076b69be68a9031c71d230297c1905b6fed3c00152, 0x68f8ccc800da68fecd469639f83e326981b4c1b448cb0a1b59b905a002003386d37b4fa81ab796e2169830000024c769e7072bb273b1790276acb48cb2c242733667d1b0ab44e58cf7a495748a5927698916b5030323b241, 0x6d0c496c4e259da729f34faa8bfcb480059738e7856ad3af51a78005b0b5ea5312000b2f13cf69ccac1672c25953b6abac62d2001662cf6d16549880002600498ed3ce19db466c972a5a72ee607f42c4c71fdd1af59f8976, 0x13da732ce594bcaaab026255016eadea94c4800595584b2e733660014d0989696aec0589366587738b48006cd4faac2de5e5501b3000c20bce71d3fa80b3a46b66000606cab125b0c1e9f5545e6d5c0013156c5a4c0d95, 0x4fa6893c478cc2a9a54468003955c3c59da638c006d7d7efc9c38000056ac00d68b96d76e8d34c4d48f14e00c8370af94faad74899b5c39f85a69c2b66ccc4983acb5a7552cfb686d5389a7d9db3600400559c2d666cbb6a, 0xca9439cf3b4a1e38c0053455eac29c3b40019572b15331e49602e708dca9951e598f396b2dc8b756001c76db818ea800657d950d5d3000cb19ee1ab8d00038f396792e7b1b3d6907c1a2dbaa826a6d68b083209508373190, 0x4e4984f48002c49d13da619a69840040e734129700002b3a0741aa6d0fa25231472b851c0067f1cafc8a3947000b81232460016aecae90cf24a339173cf5b187190920a3146e1da71ae9a3c66166aeaa343ab494aa6e495c, 0xcb79e1e6ed05539c15cc598419753d800cb7a4f3c6777e2bbb382817ad2632ebcd0019df2c67bd249edf8aeece0a05eb4dccba9ec00677da0aa7382b98b2e372ea7b00196b62ae0cbb2622a1e9818984000163d27a4001e9, 0x28f608ae2614f795f656cb805975d32b97adb41308008ef0066e16b503a472e40200005a00c0100137206151802000ae6776cf608a39da4f64ab38ec4754e35f03cdd109ec0068437b1e360bcd0005733bd8228e7693dc0f, 0x91470a064152d7070006ca4df9ee15398000eab3ba61546370a39dacb59ab2d9d87e2f9977670502db20ac4439807dcc1cc001b4f1d0abcb9058001da5c196b3565b6ea1293de7023cae645cbc157008003d684a2fd3d800, 0x1d0000eb02eb57654719474c237151c02cbb9c4ed01382d9dce62b9136db2451c282a5ae40e6a3b0fc746be637f72810285c1e8ea232367b4a90e600028e98551c163990733841d9029bf6e1cc001b173c16b91707400398, 0xcaf9af2c04a4c334ce4ed37f49840065507ede1d76d35dc984001d605c38ca39dab5765409a611b8a8e0167139995f3584a7006fdd59bd5ddb4f38382393ad41fe0f4751191b3da9ffa25522377a7ac9428e83980015d0e8, 0xb8ab820141c00100b38c02001aab393dd80400130e3ecd59a1706734c20033b9da28e9860103f4bee44e6a610019dca39da84b01768ec9ce3974e6ed07ccfc4ec4777054d0d43fb915b2b3dc2a804000df9b3539191c1000, 0x7e85dcf3916c098400657d953722880054798348964d24b823be93ce395e07c1c001950a39da4c3b4ee4d0e73d43d03bb48391332eae0cb6a353080086cbba264591b9130002ee87a7281944c001957324360018fb35668, 0xca97281050e6eee7903d0f8880033565c8987360e00086d950ed6915479820e6bd64a7634a43db93439cf207a1eeac006543b438ed5d954c3a4551e60d24592c136783996cec45181f9c7623aa7c1b06223ab55200800d0e, 0xcbab832d65b89918d46ecba68fecc39cc001b2b2d660cb79ee3c46300195f2d660cb79623c44c000758171cc4c39c07194786d6aecabab5dd950ed0138b23720e2e0ce31122643dc7d9a0196dd75c8e81fc3f94669e0e000, 0x6ef9c13ec3a07e385700003449f462e544c3b4f386776ef0e81f8e14c2003380e1d9e384000e348d9513c1a24fa3161b4d307ece5bbd0e73c85e87b60769971344d853ca7243261000758170e3b57654a39cc4c39c1d5c1c, 0x18addf464d3955ad51b4ff46e94a71d01489ac91f4f04eb0ff198db87b9a60e000dee9d53a80017e2af71662cc6eac001cc4f06893e8c53ac0b871813da79c33be8c5c183d1d4aa46cf6b346c27ac71d9c800da79dc629a2, 0x2b056000339d2398151b253989e0d10c53ac0b871c368b24fb5e9a43219e34a71f90da1ae4e5488879e8739e42ed821d0003989e0d127d18a0b8eb2616730d9d5b77d190726983f67200009e0f4750d8eb02e4c29e0d127d, 0x38f8cf56694ce09ab343d62ed9d4075ee1950e7460137a7a2465a7d27a141a4bfbd2d1934c0da0b4dc89e8004f09f730158dde64207e932b0000171d6398314d1339d22a8f3043ada79c170677ca8560e3ead7ac73000016, 0xd180fc106623cf98cac00027b0d8e61762a4494eb02e1c604f2a60f757073489582b00013c27d18a730bb15224a758170e3027b4f382e0ceeddf4642aca983f5aa81474562552369fef691bec25484f75927547d3c09e800, 0xb854dd61accc4279c00534a6d4e29a931586f76739603ce001901602c0002e495ca1d951cf3b4a1e560001cc2ec548929d605c38d3ea7827b0d8ac3ab4c3a473016427d03f3c13d0005609ec364f0314e615224a0b8eb377, 0xa68ecdb3536a704c561ab09ceecc00534ca8ecdb350ea6d8060e000a68ed157d36a704c561ce776600319b4d53d1919c8006cf60a1b261cc0621623f55c00022c9544c2000bb152b57654849055ef4d0ac6d03ced99d9bdd, 0x5c75ad58e3398494a917627a51ec11e75c1b4f386777e3a35649a43219819cc1c86ce621cc81385054b593d000758170e33984f4f3952b04496d5d950274d0ac41c76687f3bbf1d1b903079b6d288ea27e7046cf6a1b000, 0x136df822a1836d1934c0da6e2fa413c3a0004f4eb4391950da1d6c59029bdcc407278fa2e502050aa921d00086c75a3c6ca9025ae0341507fad49e2a49ff119f402246e8faae43a0002d465c7886c00304604ab9bc0e6000, 0xcc06221d13b88c8e9b5e0f99a0812ba3b7cf712ae01247c1722243a001be622444000cfa25c440007589ecba7e276829954cc3ab330339a6887c09a8000e6233836732071f199a405cdde1d3da0400fc39be701a5ae40edb, 0x90307488800ce00b9bbee1cd39a99a8042228da1ec4b222002b46ba07f3fd222379c712c00668c7d716014440004f4e63a397475a1d656caafd08f4050a6d9dfa99001b0e80013d9740b8eb0136eefc719eac3b414caa661, 0xa688f9611dc8d74db00c8e001b9d484d48d6001499dc3b80019a1dc3b8002ad892124002ad8d61ac0001000350b1300013d0270eb1f66a3ad9aec105381d9c734672dbb1129a0d74759cf386ab70fab4e63a39759d137911, 0xdd0631cd0d61e61e0001f31e83580062d16c1e2724faa8a8dd81a500f0002b4674ab275829eabcd19a73563ecd79527c96b474fe5f412a34f28d9a8d68ec26e10672125ae29a0d791d57aae09d5ecb0f8370d4fdc2c49000, 0x3ac04e1d66bc7d9ab70e68b05ab755b876fc14dbbc0ece39cb39eddce08ea2253450035c8896b9029bf3dc4c9441e0490009740b9bb853cd39ab6c43d125ae03c48eab81e000077ab275817608e295744eef0dd282102878, 0x7ea030004158367991b80033c62e05a0c001aab39671cb044618a0500156d061110019cb3893d398e8c09e73dba478e03f2d086987995e80430c57c0a1e80029a21f368faee1537a6ab0e9b55e5843cc0013d398e8e5d02e, 0x3ad9c36c48e34d9633dc5ed233706b8cc46d13c99c8e000ae7386aa7bf9c608e72cbb03e18e84cb697488c5e8f333a260531aede5b98cc87421e4700015021c4380002d0ea1d0002bc2ccf543a0000332763eab38cce01b9, 0x398e8e5d02e3ac04e4540f8368dcd32593ccae6474779031e7078150a6e381fa1f6e727df53e904f2b400379c65948d711ec5cdb8ace908e3190e749f0004f65d0921e80305ae71197aa9063df398e8e089611cb9cb2e82e, 0x9173f83584f0019cb2ee710269bf3db9881f9c32dc6fdb928e671cd1af83e568001243d0658e516b9cb2ee7127a731d181340b2b537e7b73103f3848ecb71be51e0f39b238000921e832d028b5ce3aa9063df2c39cb2e93d, 0x1979c45ac111cb9cb2ecba3ac04e56c8a81e6982780c0d717a5904f0019c20ad34d32fee321cf351a606d306964003488d79b81ac000b519703cd31cc74704472cba05c41db5e0f99a73410059e01055bcf0ab899c0b284f, 0xd334d006442d3036a18cad8bda446bc751b40033967060c7252f4ad0002d465c0fd08731d1c111ca41db5e0f99a734100596f3710eef258551c7381070007741b9dd000998ee9dd00056cee9dd00123a9a13d398e8c490f4, 0x31679b383eb1b473c0a850544de80f0eb0017ba1cc8b1b4003391c7cbb9c44913d398e8e5d1d60263d05a8e51970464753443e13f2c40fd0996f3c10701836b6d9e9731bb3380d78bc13c0067216a32f38e5881f9e3420e5, 0x1d60019f4501d60033965dce22489e9cc7472e8171d609f0e46532cbddae0758b5cb5b1479eaa63d0c102c318ef204cf053136e61f5b7343e1161d04f0019ca1ce71195ae2f713d398e8c09e891d632df40f3d54c7a0da37, 0x7b08eb386d804400e158001244f409e71ce413d1d36bc1e05666a1f36895d1ddc4ab9bc11f2c2abbc660a2385e83af421a61e703d2f0cbdbb7b87352ac0241e35e7009e001480f420e00190c2b1e80037ccb71e60037c8eb, 0x14668b42b11cc3970d3e8a00005f2dd85600293cf36bf40559d2817cb756cd195660007d04013d656d583eabc2dc0a11aa40680098f7aba30ee2ba34748f9100ece32318d38cb3e41406a04f35cfa1bd0208568800060f, 0x7c539c1021c8922880a000e082885100025a3b47680062f4a27dc8e4a6be271a53000bb293af4e2f14271af89f935e7b48e60f2b69dd195bb140002d960f4ee56800a513ec0bc8e0011424708e17cb66280005c8c3a9f48e, 0x75214f79be0d89b75a70d70a07c80a3760c6dd4194a8004d64766543b73a5d1d0e4f32ac20c15182d801f00016f656d5b5002829c1f55dabc4687bef2a414c17a2eca4e8830f2b38a0c5e94253634c66994fc02f391690ed, 0x9d38b420d0e4f23b476800a1f9507d8fab8af81eb425d8830473c1503a3b4000fa15f9c75541b14e0007d0c315f71f2d6c58e51622a6aa81a22800013c483ec7d0c315f716e3ea6d217bb48e60815aa845657d94e11c4d59, 0x9248800003ecf63ec7d0c315f716e3853de6882394588a9aa9f02200015641f0ca0278907d8fab8bb147b9533e50a4e3be0d899e76ea200000fb3de5819404f120fb1f42bee2ee614ef83626dd836d387695e4f63dc000a7, 0x2d6fcb2a91e80c29c0055934f9ef2c0ca34c04f120fa1862bee3e6166b1ca6e38e3e4accb736bc0d9c8c84cd74e3b0b5bf2caa47a032d2000564728547c87c9598001f42bee3ec3713a0e492530003e857dc7440a8f61e83, 0x268806fb4e3b73a5d1e2d4f2d660aed3cad0f1298002b2397448df7b22ac5fc081be000ac8e57c961d1000007c88129ad2ab269f3de5819469809e241f430c57dc7925a4348e6014f1ca6e38e3e45b9b5e06321335d38ec, 0x71cf1f5566119469809e249b85b8a9e334a6b49d3e0619094c001db9d2e8f16a796eb95b2ac0674e001f943cda6dd4000fa18771c57c742b3890764117e4b480055907d9607d0c3b8e2bf3d88a14f1d330b359b854cac8ca, 0xa1e712470007cf0fb69c5000164004ba90003e857dc71860fb2c67b11429de3eaa1f7715d48f62ccf807b0001f42bee38c307d9633d88a14ef1f550fbb8a94c29ef37c0ea400559b8e3e8618af07d9ef2c08a14f1d19ac72, 0x2b2395bd5c9a1c9e5d2a17388e5097d0f03ae9400654ca402c098042b26986548e4400e0ef4adb208fe568006499501fe523b62b9f3b94b934390b9c418543c73b5b3db2b400324ca8018729282ad142e51dba1d9f903bf2, 0xaed5d4a28bd3c8ca8a405663896c373483c22a85c12b2373ed7dd20146459c3056001952f8d0f1cf4393c81d3d87b000432679952e4ba41814393cd0f3d8074600002b60e81d000648018b12ac4e8a1daf68234f9501fe52, 0xcb1fdb81f9dda0a20498f34310c3280094b1cce7861000c9003274ca80fc058132c456556287d04d7aacba50701840ae3652a786bb06f6780e8ae86cae9710601ec2753a7022ffab8b082b5206300e80012d0ac1580032e, 0x154de9b91c6102de00480031afa4e92181540a040b74154000c68b06f6fa4140aa000348f806f0009781fe528fe64cfceed6f5024c79d534298a344434306d41406e6e820437000188685b83e90501b8002ac2c487ce7824, 0x140032a03fca4010ac8e5670028ed809bdc5241c1de6f5a276992887c0240065407f9480316200856472d5900e024051db55843c09dee8723fc0ab1e4bc184a74312f64a0b694c87db4c3286ed2c78c37c9831afa4e9218, 0xbce02932d77aea1b2ba5323a60e8002b1b18028003a90092b41d0090120032a65201604cac8e5013238055877c8024003240087781c009ca80ff290062c45664740fd087d9071db15cf9dca5c9a1c85ce20c2a1e39dad9ed, 0x250558c543eda6dbc3e07b0ca0e80033e680cac3280064876c0480b02795002159070055b583a9d38b420d0e9d09e6f9cea55f8ae15408c7002a951282ac6297c450b897941d00001604c1c36b02b567022ff587572742c2, 0x19161c0aac3585612b1afc5f74c81d000696024ed80bab20ea74e045ff572745c90cb28809959d12882152505ed9b979cfe0ca00009dee2ac941102f25e6bd97ad670ca0001d1db01202f2a1591cb8b420d0e4f343e15408, 0xc6d3f0f0d764ae0f43dbdc07400004ba901795003010d00ce10ee858f7238c5010000024058130085641d1deb0e055b5de19d38b420ce84f37ce7500a5f077c32b3b0200400061985c1940055901604c1d4e9c08bfeae065, 0x23e9e674dc9c089417f94a5e75726e2f25506aab3810000c91d481047e76c05a84194019391a6012ab009962ca8010ac8e591cf9c574504417241c50e9d0dd8e204dbe73ab1c03a9f549d7c0d79f81966e27c07a000892ef, 0x2aca50a99f2090e01b5e2b06202a463944fe1ecd4831000d2c058ca752018086823b6a1d3a2ac2c55727462db933a528604294bcd794dc5506aab383d000d2c04ba955802c03162ca856408272194a111fb5e3b60f4c5408, 0x3ab1c62dab2a1c099591ca6288f831da6f653206e52901aaf1f2ae005715bd655e57e95031001565438132b2395eca64529018f957002adadeb2b00145d690af90dc00373b4b1d556543aac02656637f1d9435c103415, 0xba0019263801604f2a0156d688315aaf0154a97c5e5b881b8003a900c043411dbab25895627450ed78d380901604f2a0042b2394d30ca07b82274e2d08343af9d0f9d58e018a7991d14159a209b81406bb8109a0ea9383d, 0x4f3438edd592c4ab13a2876bc02f2a1599b8a50eccab0a649c3705d3140c60ac390ba002e334b1d45642805d5df3f05511529aa0e2eb3b353b4c3d8ad0ba0030cc2c15400373b4b9f43d17c249333ca2bac5caec3342eb8b, 0x5e559c030006480f5d4806021a08edd592c4ab13a2876bc02405813ca8013044e9c5a106875f3a1f3ab1c7141d4174a99f202adaf1586e55e028ab52a5f128ae26d3bcaf9418809000ea403682c113a420ceae2943f16df3, 0xa7b46d84d3c9cab6a4bd190620f41880007a2565646607a0004ea327920f4002eba3791f1e5326200c40055b2b40400055b2aa02800016b5a0240000601604dd4810d0556404d5c9d18b674e04c0d8257aaf6c15836942f3, 0xabb5e1784e3618c1318d3ba793955d897000c658d595b577103dcfc5eb5766b897a65a91584f3618c162b53e12e003067030277103d8000282decadab1f63e820009500bb009d5eab9872d7ac35da02ab65b35de042daad7, 0x15a00981416f656d5b5012f335b5f035eb5769860eafb7d2840bb9ae25c00568027656d5897ac73ee8f7035eb8b6aeaf402e1657c2579c62c1828a29cf0115a8b8a6425c0070414c2e0006ea1c42c000595b5625d7a252, 0xb2b6ac4b8b017b57536703a4358d8d0970015a0098b0b2b6ada80fb1f5717792f4e2f58c474fba3dc0f8062d02ebe2744e31d8c3a9f4e75c259739bd643057f623d917a0005bd95b57335b5f035eb576982f4a6b5f6958b0, 0x27286062000e01c5f82a589e738e7b2f88073f0620005c8b868cd45856300002c3a42bd9b5ccd17b636c70bd00161c5eb1ab195885e800b1f58c5e800029656d5d6802625eaf55c586bc290af95ed335b58970015a009814, 0x7723fc001f37983d000704108388002f819a33400567accbd06680017d0ad6cd1917c00018d680260504bb17b2b6ac5ed5e160c638bd8fb1d635b5d5dde42dc7d8fab8b48695d7d1814fa8db0e5bb4ed839801888f9e4ef8, 0xde515d8bb501f571679ce3560336760c01d8d612c0f41a8d34d79b47e22f8006ea44c3d000595b57576af23e26e388f8d355ebbc85b8fa15f714600b8a7c3d1871939e63fd5834d35e6d2763f11d8300001f31fe3fc0033e, 0x7b2478af3f2d0869a050c00003ec7d5c5ce3b10583e017c001911771600018bb16adb71009897000052cadab0635a04b81362ec605ed5dabc2c38bd8fb1d635b58c417d8b6e4dcae0bc441880016f656d5d5ea6a2f97ad5d, 0x2242f80019a64732489000dd4944878001f42bcf88a11c43347fe842e443e2c1211fe000f990f21e0019f3b821e000f9bcb1fe003598cd19a0004127619a003820a11420027dd1e02e310006241f430c57edd02602c76358, 0x99a9498d5789c6c329dae65c54669ad7da622f800595b56d405b831a4046aaf55dde42f86069025c25c0a0fa080026e3d68c236beb680ab66042daad8a7cc1671aef9f947c624d7afb3d9884e4a7605d7351ba323fc878f4, 0x7c138f7930c608c169dd3c91a30018800a7725d758bba374662b639be8302beb3659d3971c55c1ff3e982d2ca06bd06000061d70e848ff0002ee7bdf459c300000b70634800a595b575748d12e12e2f809a806d78aee2563, 0x7d872b1c63304e74b7f3811ae26418cfa0f6be05b8be0f60019328c17c0035827c16e0015d6e79261ec0001416f656d5b50c483ec7d5c50634805f2c3a58bb58baf0ad157112013ac6dad8d98499a1ef6ea522eb9cb3cd78, 0x7d9ef2c08a14f1d19ac7271d986e2d592dc14f798f785254c3d800b8e3e8618af07d9ef2c08a14f1d19ac7271c564651a60278907ddc51ed9e5100df48c01aaca5369c14f79ce97463b7168412a61202a4e81773aa14b7e, 0x18771d9ae919b029c0007bcf196c7d0c315f71e2c472d551519ae9181b3632b88a0019e32d8fa1862bee3e58cf7162396aa8a90343d8001f430c57dc707d9633d88a14f1d330b350f69e1534dc07c0003d990b8e3e8618af, 0xb8e2bc1f08ad951d0c987b9b19805bd59db629f3c65b873a1009e24931bb37798f34871f033a71d89bdf965623d0186000007c22b6507b1f430f5517e17c0001f08ad9429c3de781f430ee3e9a41d3605b800115b283d8fa, 0x7bf0c4c9e791db263766ef31e693033a71d89bdf965623d0187b00017c2dc7d8fab8a14f79be01da0005b8c0de614c1f08ad941ec7d0c3b8f363480af8e95672dc390278907ddc57c1b104dedd402d39c1ce91800007d0c3, 0x72835dc9099063128896e906200373c65224002acc9831e75a2180274f3a3040ff0018ccd20f617c0f84565b873a13120fa1d89bcaf3f280d9587b80017c3033095916f5641f08adb7b285387bcf196e1ce840278907d0c3, 0x706d3a748310003e87b12117c3033095916f5641f08adb7b285387bcf196e1ce840278907d8c3b8e693198f7ca876c030ffca614f798edcf2881a73a39d2afc20b839d14393cb591773a8c7a018558e1f60c107e98b7f360, 0xbd5890618afb8f1d0c9bf28c86b8450006741ec3d8001a04983d8001f40c4058ec08027ae0cb81f7715f03d65720f8000fb1f57140983e87396f3c07b11429f656db16f5645f0c02b398418eec0a7bcc76bf5cf226cc7a20, 0x156cc085eac49716e3c518eeb4a08c08380f6c1fb7893e12826814d4d6d4b90b70003e82009e063704058ecc23b11ace90ab35a2e2cb81f6905fa96c31eae62a6ca4de22b30eec2c85ae040a70003e81880b1d81004f5c1, 0x9717a8058fb1862bee2dc78a8907622b97ea54cc787b14f1cb6296b16f9863a6571671e45380002c2cc5980016632cd39703362fdf93d92d85b6b40b30000c40596bd8a3e82009eb823b308b59d21566b416c31e54c04daf, 0x5022fb2abf47ea54f2b46e31e300000fa08027818dc1ab202c764b8bd55a3125c57e4fc4b60be0000f8538fa08027818dc1ab202c764b8bd55a3125c5cae69e0696b85254cc796c8f2fcb2a8b30003e82009e06370429d59]
private def sub_c_0_5 : List Nat := [0x8027818dc1ab202c618afb8e4a8c98d58e902330b352d7bb0600001f41004f031b820f82980b1d92e0618afb8b71c598c01ab1d0ace6166b046393f116e1ec598001f41004f031b835665c00b1f630c57dc5b8e64f62c72, 0xb66042accb8bd402eb46241f7714538b3d95b6d37bf52a663cb60c05a42fb2b11e80d1b940964cc222876a18b6b6dcc15b90596eb29dbb7e077816000ad03b6b6aed5b03da9f0ed000d2d558f6000b5d762aaa7a3b4000fa, 0x19687d04013c0c6e08530136bc055b30215665c5ea0175a3120fbb8b71f2b6557e847b191ae7ea54cc787b2d91b9692818a3986326901db6d6db814b725c6dd407b76134283811140007d04013c0c6e083e0a6026d780a, 0xbd402c76358d2035495624971715f8d59380f6cb59cd8e429c599d863c050600c0000058600c000156c600c000034c600c00016aad6dbcb7e9cab45c1b5e9ccaadb5b6656860000cd4641f36843aef9c59800cac2adf30a7, 0xb5e02ad9810ab202c764b8bd55a3120c315f716e382ccb4229f88be2a663c3d96c25469f6b9c06b03563a3dbd219859a8c08109bc1fc752dcde24f84a09a053535b52e4050000fa18771c57e5a17c69e3a33508027818dc1, 0xd885790c3d80580fa06a6f08a035bf1cd05d0681f0000635a3198fa0163b31204013d706f53f205830f421a615f71f5369081457aac96c3212e07d96b3a4035f603f05cddc1f000c9a6e0160001f41004f031b820f829809, 0xb8b71f2b6557e847b191ae7ea54cc796c80b1902988a0f6cd45beec0620001880b0286401f656caa47806814000050c86333483e82009e063706ac80b1d92e2f5611ad18907d8c315f716e3bf2d08698b6150d4da41acc0a, 0x15e2dc0025c4523f9ff0af000bc315d215ec228000147d2fb51085f0000514f698cbadc1ba05f07c002f56581680c4000fa02871f5503117c64cd3bdf0280007d04013c0c6e080b1d98440a6716b3a40e3e5dab32e2b40fb, 0x5f13f18c0121802bc1b88617c30c0070c15e2bc002d6ae95d702a5c424ca52d348c3a06556e186664708b25415e2bc000122002dc430a317c3000070817c2f8005ec7142f8006b1e2428c51800deec905b8b70017b09695b, 0xab8a013f2af7dcb4c61acbc1187003ce4a76aeea3d493a43dc7d3bf3501b73a0f7000901e50fa001ba9238f700000aa3bc5a8ba7718d3b5763d8003180243005783710c2f86000002c354760006957786a8009ca22a7d502, 0x8ba9bd3810dc6400d5900403c09a8058557aae27e7dcabc038f71f6871591531fefd0d79001ee00120100200001a03b72000037c8ff1fe0019f4481fe001886a41f600117537a702190880200356407813b477096155e, 0xaec1f15c3b035e55e27231052ef03e0006a4d31aa1120000081482aa8f5174ee31a76aec80000dee8b47f800e082584b000a714dc00d5900403c09a8058557aae27e7dcb4d658f70520aea38f7001ac41582b00056c1582b, 0x1e04d4053858557aae27ea6f68f042af7dcb2d69dc21873e87b1fa3a54797cd21a0401c760f7e0c7c78789698a3fc803cfe1a63c3e0f70004483e07c001c303e07c000d003e07c00056d91b226877769a5744b8d219ed75, 0x5643fca7b5b10c0000080f026a02acd385855727d2f8a6f68ee1002abc9f957d021815938a3ee5a630d65e081ec7488a1fa1ee0a45bf19422219190fa5643fca7b5b16e000691f41fe0028f70f16f2c0650b700000800d59, 0x1ee3dc0015b646c8990d744215d40caad664971b10ceaf4da6850f61ee0fc104b4196a45ff8f700056d91b22ae94287b2c34b8d219ed75af4da5093b031266cd7bc38a470d009a78fa3dc0032d4aa3d8002c2e32844430fa, 0xc2139169ce5a78aec60000a714ded1dc2004006ac80f026a016155eab89f957d021813e97cd217dcb4c61acbc1001c767145f15905bb079c94ed6eade57751c149d23f4218f889698af3cc78f70f82dc0070c1ee3dc00340, 0xa6e03c09da3b84b0aaf55c5009f957bee5a630d65e0800e3b27d5025f34845bd3c33ef147be9d60f5168f0293a43ec7f886df01f03e00055eb08f889698af3c3e18f0f80004e88610c0016c2b89fe3fc0053b1803dc002ff, 0x223360d3658ad17a867982431b12040b53262dc760007e4fccd70b70019776da9ea6803cda09b07c1150c05f0f82194c2c39ce2180034b54021800001ab203e9c01358557aae07c5e14857caf699adac3e000004006acd38, 0x216d6f5568cd795d0c1ea30412add92180edfdbc6537cefa80f8607da92030000224d1880000029b6ca998f80a4942995c6cf9af2b8eca6803cda6581373602126d6f6860228ff00034c210420002a02104200005335e57, 0xc00032c67880e47c006c5caf9633c47b236000a998f80a49429c6e502571b3c79cd795e3ac98db79872e8861ffa43300edad003c805ea2d8026d780ab66042dadb7b736e8306c4810f645a915000050079000136bc055b3, 0x23603ce7568cafb16046712b2571b38ec23fa406797280e47c00657d8b023626712b2e38a998f80a4942995c6cf1b8201ce1d80274811fb5e180055b5b660408f8002a663e029250a6d9eb45af2d8028305b3b74042dcdb7, 0x8f30172b9250a71b9b395c50245762b8e8104a8ace71d8846eb400fbd45b0889ce8e862c8fc64d20180b91d280efa65384d46cde5be3e703c1800015331f0149280f200026d780ab66040305b50c0000a998f80a49429c6e, 0xaba5d493127a384ad6152c24c002aca6c587bcaaf12b000bd57b56724e002c3f015ea4980066bcaf5a2e5e1123f6adae976b2b744c162685548c0d11f00014e5c15c7e247c0066bcafb161491b8112e0bb115000050a998f, 0xcc2cd60416424c0030e534256b0a9c11f0001823cc05caf9ac8a91fcb0724931592ec14e373672b8a05f8c75931873306f21615749be0da68738760ec000c80bc13700004e02c088542d4c997325014cae3f17e58737b6f2, 0x396554f9408326779e9b8403fb6df62360092a8ab800028f6cb7877b6a554004988d0e38a68001732e08f94580d9c72ee728dee614096e8ece38a4000caf9608d91124c4e49d14500134e6c1ce27400348e609304e400159, 0x28a0032b92628a4454f5681db3602a1450000532be71393022b400fbd42d42a6aa2230aa04e90316d05f9e842b40007614809018203671cbb8ea37bf16eea071f6e1ce95a007900bd4153550097b36bf4800ab66040a6853, 0x2bb8eb64d68b978442a35d8557440d626a463b00066b094e00ae8002af019c004a2b400335e69cd901b3815700156f8f1480003b02406029055f2be6b852fc720380da63c0253f5db6904ad41043014c9348628a03c9ce59, 0x2c4000ad70f2ba0015d2962b40020365d8dea071d6711d87583004828a56a040cb3e4c7dedcb87caddc101450007585aec5402e11ededbdd814f79b6c7ca080ad000290800a28000c03b024145b569f4a40c5b2bb1cad65d, 0x7cafc5f61face803c806aa0125bed7db5014042d99620000520365d32f9c6040cbd951458fc760a7bceb461101e402f538e852f95f66aa012f64e95af03402ad9810b6a5be1205003e72c47c042ba588114182c400358327, 0x27462400568cd7a4076c07430608bd800cb3980bc0008111c4ac9770002c5003f1811b4cacc712c4000761d60c101b2ee3a8dea04cb9452c42c400bec71db6e3b1450000520365d32f9c4eb16216bb1500b847b7b6f766f3, 0xda63c1faedb4825dc5aa01314665f00538b3984d498a001974bc56801e794bd9898bc698d480002872407eaa2225be0486f33200335bf11e0fd520ed3c8195cb1159ce2f8029c592f15a0079e52f66262f1a63140032b911, 0x36e002e346d36a0000a61cde55765c01323e2d50092302bbd88412b5854b0d080086442084000bb6634dc9a12466ddf999e31648604923001960d4989d23982341aa0019859ac68352000692043320032be6b2c4fc614e40, 0x31c588760000c03b0a2e57cd6588c54b8c39bcc8fef2333574e19aa36e6c4a7b5b0c00030e6f2abb84c8f91197046f2c6f3cae75b6d9a18105de3d959502738f2cd894f1cb300020df11671d1cd4ed3a9e4e536b25cd5974, 0x294710a5000389c18e2000e192f4e2000104a18dc000ab36aeb45cbc22d76e8d34c4d48f14e41c017098bcfaa455acc55c39f85a69c2b6624c0569ce2aaad3f8a1b700180d9b629314003699c9756b82081522c400335e57, 0x80a3b000060ab23b32b8012943146e4058dc5708a9765030223aec9db66de21915000182ac8eccd795c00dab7e3b4ee48f00f25ddfaec7db658ab45cb36ed76005d1c4d48f2081a62f0aab5982370d5e9cb68aa89396c2f3, 0x2c40032dd682e25c90c14a001a10d340722a0009519334f020760000c156400e671d901b38e5dc751bd4099722b1e4c70b14010218feca36f1d9f638e0c0002ac80134452062b84d93b6cdbbec22a000305591d8454929a2, 0x1a0340000d0244340000140802788aa347e62dccf18b2426bb6986d1e0f7430159ce3b132d45e8e395f6540971c52a0398ecf9a47305593b25b8a9ef37ea6e0000f00db5a2e0d59970151f03f50a6588ae18e00063cc7559, 0xda648b2d00d0c06bca4657855962b400f3056ae715952440020346fcba5200001422a3b1f9bdd1a0f67699b88110572beca24501a37e5d2440007665bad003c1e5232e36ac009487e1906cab1736eda27d4bb4924880033a, 0xa6847cda3f53880008ae5a01a181fa66b16a3b09142acb15a2e5dea38860ad58016ba71acabedba33e9b44e2a680f010a4935f13c108000437929101266d49010800865780e3000ad95b4091c40000508a8ec370fcdecd34, 0x2648f2c178cb328dcf690d2277a75407dd98ac29907d8c7285518e000a64550aa000998ff9ca001b1f626712b26932be5a0c03c1fa1c4d2134f2c98e01e4004f18e0000532d00d0c0fd3358b51d845410ec7ab20c4dc3f3, 0x34c03c5b8310000532bec53262d48a9c4370fcd4135aa69a574b472813a60e980002863b63959cae64c5ae5401676c09e59947a40ef11502afcdf91af3940000a6c7ab3b133895934995f62e5a16b724c700b00e76e7450e, 0x3ae0000a6c7ab3b13389593499af2b993da62fc558f00626388f1ca3a7164bc0ed01e4021d5b5012042d7db3014754001622a6570e98008bd34cd31ca00014f79be031c0000a6c7063b10ace573262d4c71ca3a7a4269e59, 0xbd4fc8f2000d8b9689ce58d885672b91127536137a9e29c73a04c863cc78c001d5d8f564ac9a4d8b968ebcb823e77cf0c59503bb0b21a13c2000d26557e86a8f0800ab395e5c11fcb198088a9e9b077c001a4cd6fc5fabf4, 0x3f20000a1e1d8f564b11e3a686d362e5a273960eaec4ce256735e573262d64c1e950334e432c43e07d12f26d0847910c37b6fa224fb000d885666c409d307d000014ab26d0c98b539e6a1f59e43bc7c000559c1f3e40996c, 0x7d60a0ef37a9f20fcf1800ab269335a6f10c5e0ff8000287d8f0ec7ab2588f1d34369b172d1392a675762671cd69b4212183f2a063aedb08adecfc80002864c5aec7ab26d02137dd899af38a6d430564bc2c44bcdecf2089, 0x8ea2187fe90cc0456f500f16e784001d5d8e64c5a9e3bd47d9f91e3001564d266bad12e0b63f13ec0000a6c7ab2784a99623abb10ace6bcafb172d19316a04f2c1393c74d0da2803ec7e66c03e3ff1d4fa28139e5e1623e9, 0x23dbb018e58659980c4d343c6fcf4ae963e80c40012822a78c00014cab9588f0313abb1cace573262d6f500f16e444e71b834d36348031000050eaec7ab39c4ac9a4cd7b172d19316a784b11533c795b2abf423d1b940eec, 0x75763d592b269335ec5cb4785410313f2fc4efa04dd868418800d8f56762159cafb172d4b823e77f2c1392232626c1e950253a434093cc810001622a6d9cfc800028785ad282d8f564ac9a4cafb172d19316b95b2abf4, 0x2d400005813ca961c0ab6bc0d33674e2d0833a2870bb9d543d57e385f0ac27e07dac6610b55320fa0019016a2d4002acec50a663b632826b48040a86f8131c8a71a1001b1f626713499acea8310a7bcf633d62c4479f8831, 0x8210a829e9024d36269a9e52ea624c1d553546c93000cd795f62e5a2b39c7626c7ab20c4058073b604f2c1113421f5a74e92d480716841caa4e68750f9a73614ba9853d260eaa9aa360c40034b536754001de326f4f69c3f, 0xa1c2ee752afc718ad7c52a9f804b6e928cf2fccd09b435edd49300001795c03a0522276eace5802795018e6bcb464da72019d38b420a79a1d43c9316a7a79859a9640a668608679854305b012600044418e57d8b96b2b655, 0x22249b40a00cb00c762e5a2733614f14e9310c62a173d8c81800654be343e873b4ba2d75b0b63bd0add5c1174080032ae77cc9b4cf080002802c09e540639af2b99316b564039db222814930156d781a66ba39d38b420ce8, 0xd925f92f2060003711369b452001a5a9d44c00160e01598b3c98b689c76ad61d5dc1157907224000e7b794c77a5c4f8520e00002c09815b0e49b35e57ba2815aeb616c77a2f4debbdb7bef82062a43700e20600002f2ba05, 0xcd664c5aa06a1d442e4dca7d0f9b6d4144108180012601604c0aa0406264c5ab9e40da2082929dba8180012640002f62e5a3279ad0301302a811cf65455f4e1da53644939d14939d03960d2657d37a35f8e988bc497383d6, 0x45a98817e7090da506e68d05e0038c9e1252fc4929a272319c1782f000787446d02524a4001e121bb273822d001c483406800006c340680008a6aab0045200160ce441cc4eaaa29001ac75804c098000058136d73372a1a4, 0x532c013d020bc18e573262d74a68ed7a4a36ebd97ba778b515e2614d34c3eb9b1a549300006269335e57cb464f2a00bcb049ad5a00d027850316ab947341050e40f10687b9e6f012826595302da2aaa2956e7ea9e868, 0x62f3eab5d2231570e7e169a70ad9b3312602b4d83b6a9c5556d134f40c4980059ab36bfaceda1b40818005ab06269335e573262d72c126ce1b2494bf2d11b0b3a9257ac8169a69bd310c536a5eb2b38893000d1a4a368129, 0xa10719b591a17a8fc000e60254091880002881b2c01305e6933599316afa1f33d3db4dac1f87399a625514144ca8b8005ea8728b40001424c0bcc98b5bd403cfb0b740c0000a5ab24d5a2e5e116bb7469a626c5548f20e00, 0x280c72b99316b4878baf6ac77122ba57b870c5f58d04a2000e30bd4a00000a20602649aac9a4cd664c5aa47ab9bc9f89b47d67792bdc448e0000a206026499405593499acc98b51d4be1f8d64368779f5a470015667d4cd, 0xb9449916911cb004d1fc4155e91cef4146d733523800029c648882fcae64c5abeb18c62c364738bc73923800e241b03600002881809926501962ac9a4cd664c5aa3147e91eaea6c4a1409289087e26d1f59de4af7111f800, 0xa106d11f9cf04885239b7da565387a4312840e41c800e080e41c80065d5d302a5caea84994a5a25ed96bb8716600e4534c30720037b94228400191142284001030b5326fcaf722e48e84d170003262d5033f2bdc8b81037a, 0x50c98b56f4079beb722424bc0022d2220bc18e6bcae64cc59218e70c54f1ce299178b233514c0000a20616a64df95ee24c8b488e58027564189a4cd795d01a8045d83de9dca9fea90731c64a041aaed5e234fc66bcfd, 0x22396018e6bd8b96a18e792867a844bce094131ec4f39ea8bb75c979fcc517b4e72860019322e45c0030cc2245c0009355940c04c1c8154022d4c9bf2bdd95d02911cb00bf35ec5cb4578a73d89b012b30b3573526029942, 0x5eac28fb89a001bdd0aa15001bdc9913200156448dcac179ad18a474a2788ba09aa04e3c8309a001bdcf11e20013ce7b6354a2002e5529548851238000288180983902a49aac891326f4cef65716afc9028f9b9480705b2c, 0x5eab8e84143000ae8a1142000c86109420009987c8f900056ce88f900064d03013072055e99de24d95c5abf240a3e6aca010639689789128450c4d4fa99a39b12a47134000f8dcaab39ac4889a4ea4c90aaa47b078825520, 0x6f050caf14e82136029e6166a59010000028080098151228072ba05223960189a4cd70c73cec63d4224fd370046fb76d943422870e8af62eb3f8a1800480f10e8800d8b024105ca4020c72be5a3e3104258f9876509e0c28, 0x2600e400206cb049aac82f06269335e57d8b9685a91140a080946bf862578a73d9bdd36330b35dd814f79bd60400000a206cae81488e5802649aac82f06269335e5a3262d5f95ee6580e40aa013bcf4c533eb25e26a1b820, 0xd8a64c5a928d7e0e6f732c1349b42137d6f629a153d84bc268006705726390c08908b3e63aa5e66b34c5300024d5641011f40d960179a4cd795f62e5abdccb26c66166bbb02998e7acae44d00002864c5abd9dba779e9beb, 0x4bc861beb7bc1e22497800cc2cd4b20a60000829a126ab39acd211f7e26d0b120605fb172d19316ba604d3f2bdccb23266166b2602998e7acae44d0000280834c53424d567359a423efc4da1532c481809a80cb00bc18e57, 0xa6298a1a6d7b097a69ec85024a24c4758c87fc978002c429aac953cb00bc18e57d8b968c9cd88624a22f2819311d4ff943000cb2f76580260bc18e6bcae64f382b931c29a2f2c43944a097c3125e0000a66b3262d536842, 0xbe84be73cf758cb3a71943001805662cf262da271dab586b16ae92f0000505abdd0720e40001440c0c4c98b51344bdf93dd2502680009a0414d093559cd66908fbf136854cb1206cb00bc18e57d8b968c98b5bdccb097bd6, 0x93097829e0f9fea91e9c2438c0891ecfe14a7440070414a2940001440c0c409820a6849aace6b34847df89b41359c81cdee45a80ca984fc3ca032c6573262d4d6beb47e77a7cb6b768abe66d36a71050a1c9135a003008bb, 0x7280ca984fc3c5894002fd8a9bd2f40cc1ea9279ab97a622612074a8e08a4b97442a0025046e39a7fc000143262d41053424d567359a423efc4da0426fa0c5030131359c81ca032a613f0f65d2c4a0017ec5cb59c1409c9, 0xbdc8b5406583262d4211d16faded0ac7047f3e5b59cd99afa20a26542a00018a060260829a126ab39acd211f7e26d04d6720720bf2b9937a60611f80002864c5a820a6849aace6b34847df89b4084df53683140c04c4d672, 0xa6c8547a020001acd372150006b4e8a0606204c1053424d567359a423efc4da09ace40e6f715309e58b2c02fcae2d52f4d33ffb210a853572ea8e880002849b359a4ab20808fbf12c429829a0606204e9a1b41359c81cb2c, 0x1e0f2d5e81b2b899b4523c820698b92222b3ea9109a42b11a0a0e40010c9a58e41340000a0313499acc98b524d565030130414d08fa03500fc4a99b41359c827e1e0726b5369d1c1f3fd524f33bcf4d283ebabc85161537, 0x16875d409622a7bb23a8a610c3fc7f8000280bc1011e7e99572b031cd795f6299316a4469a6954da10872658cee78ce4ec8ab247df994ccf29a5960b4430deceba8108a58a3a8e40004469a26d05e47b2ae5606264c5ae11, 0xd9e9e070a7d21a15400014b575a2e5e116bb7469a626c5548f20e0062f3eab5d2231570c2acfc5bab78b4d1b56cd99891b760306a711cd0aa0001067705e47b35e55392f5829e5716a0c764690ab3961fa656349b172d32c, 0x1802ad593ac6df0e6f23326c6ae9c329ed6cdb800ab21203016b156fc60d377c7d9a7709cd24db6d20c7681acd540e717b67c8d6d68bd4151eccd3d206dc0063ecd0e1cd68007d8df80f9260002ac008b17e39a770855, 0xd949df3dcd8a7691ccf31359adee7284233e0568b01114e451224b048e00191c9048e0037499632c0014999632c0019d19632c00373c6947e002e346a45a0036da418ed0372ea1500128111dca40c003349ad8b31a1409d1, 0xdd910d1fe5d004f1612ce3a7891c6eb1319b4ed2980053371a6f247001150f4a8181b33b2ea2d0005acd5a0650285516c4348ef15ad29240c0000a1a93567980996b50273b7622d887977303c505600a12a8b47ea486e996, 0x10104e0fb191000035888010000029d593cb575299c34a8bb52aa53000901eaa55000d2d54254000a6529a5300186613a530018fb341d1ce614e12a2d0015643016b1572e30e6f323fbcaaee133a281916a154a6818006e9, 0xce3aa9edbd9849a400d2850bc49b6ba157e42001605e001151415b53d420000014ab280429c25ce2794478916e50102f49266b1db6540b4a6200328436329502f0005749512a0006430792a000d6610c2180053219432800, 0x2d7bb029c200bc588eb3ec8341f0e6c4c5869b001b77abc3bb899b7000178b105e000180b58ab0ab564eb1b740cfc60d63ecd3b851680f3cc17a2ca8142b1a02f00002803c80009b5e02ad9810bd55a0e6dcaab275829c25, 0xf8b0d362ccabc46a9f4e7c434810d15f5e83b85525b001ba90d21a0005ac55e563487a537edb6b59c11698827c120eb37e6eefb20d01f4a60033811e99c6211680001e26cf4d5923f4d137edb6b59af356690dbab755e74, 0xdb75648f9b76b4fd4c800f136f8029e7b3d34d137ecacac2acb5a534c9068eb02e12487e4c1396fc9a7309889b01150c1b67d21f161acc53139d320000295648fbf5a68735ec1b64b6fb1f4a1f4c80000781339b83e9a559, 0x31268730b35dd83fc000140419572b82f23c2d418ec8cf3a433bd59393958f1e581c8fd0d266bd8a64e9a11f7ac14c7fbf3d2c6d0d4a649b10274c0ff0006deac91f01e9bf6db5a7ea690c826480d9c08f46f31099000014, 0x5e0808f3f4cab958189a4cd664c5ad5901f7aa5c0b77b3a10d316cd211c0c49ce35214deb6aa342010309de2de390001a4cd64fd1b3ef3420007202f040479fa65506269335e57d8b9685a813cb19dce4ec8ab3a433c8ff, 0x23c628e503b6ecff532c140760019203b076000178313262d410656caa4787fdcbc22392d5e816bb7441e626a479070001a62e4888acfa0fc26a2341434208000257342994d080045e684d0800c32eb4d08000283feb40e4, 0x403c0558bfda60c4d266bd8a64c5aab92bcf77480e47e662e04edb7ea6d0b79ea3bc33df8470ca63fc0068434c3807200002972c178201e02ac5fdc9da60c72b99316b6af40b5dba20f313523c820698b8219f55ae9107e, 0xd2cfd6396db3420001d82f0403c05fed33499af62e5ad219cb3ce59cc2cd740d5931dbb0e9bf48b23fc0001405e080780ab17fb4cd2657cb464c5a83b01f7a87f8603886bb483f31c80ec0001407603c88cb8bd5566b402f, 0x547c80100000280ecd0e91cc00bc100f017e2af2b8311fe08769e581682d5ee95ea6804f6ed591afbbce20000280bc100f017e2af2b8311fe0841ded3cb02d05abdd2bd4d34c1a4cd7b14c9e591c8cd740bf3ab247cda695, 0xbdda449ca158edbbcb16ecdba71f562340fa99017800d8b969000215464e410800029b1ed5e9016b72f08b5dba20f313523c82c5c4d4faa441f8c53767fa9960a02100195c1882f041b4c5f8ab1e00ec7f82123c687301c4, 0xab8251bb9261fe000e68ee1353d58689a00073477507134000eb1620790680687e0019c08f4a087854c1e000041968c98b58de6e33803b000050c98b57ba57890bd97e62fc559150620000a021ab3a40106c5cb42d409e60, 0xd8b9685ae71d89035ad6db1ff9a476bf54306847f800c66d34a83f33420000a02f0169bcb10219717a807e11ad1a401065a3262d71d0b70779587f85e8b39c07f800cac9bf6db5aab2804eb162cb45403f1cd9e74144d093, 0x4103545847d508b823800d61ac423847000052b46691dafd50c1a14dc0000a02f017b172d020d2008407dea0639c76240d4dfb6dad0ff9715a2ac8b58f255c1d9537ea3b4d0a183880000a1620420be5c5ea01f5a2ac820, 0xd8b968c98b505f5a005e1101e402f54b80136bc055b30200c738ec41ff035ad6db4de7132b0ab16e698b626e8ef260242816fd164229a1b6a8621d0470c4326a2ea8d44f229f0eec18f951e02f001c11a58620c400362e5a, 0x2808417ef30a756748020d8b9685ad68017846f5031ce3b136340d2c475900b5adb69bd373ec31d8e81de568347368284734217a260036ee3b84a093ab80c4001cda0bb172d4f3d5026a7aa2e33e11c0001404356748020, 0xbdc2d6010130420bf79853ab3a436318e3ac80707edd0fb8e937eabce8f94e684700005018e60cb5b14106918ed9ef655ee16b0080982105fbcc29d59d21b104deddca8d3900ba3c3d3a53cd0e082f6615410182d801d800, 0x536db5a0480bdbda1808a0bc0021f4432ac17800041b172d0b5d2008417831a6801c078d7027982f7691dbb1d8cbe71d886dcc70210000501082f0a62d418dee8040ef630472c40c4000140639801065ad2265f62c76, 0xa92ba96f53f9fd906822e1026c604d5c4a1170c60800a934f16f2fdc8341009b18b882680051ea4604f5230a5f6c6e725c45774f17a5021cc948238620017b0cd3fe08e0038a0ea7c40ec00534586ac2af4e7584b3e9b031, 0x13e271e9d9ceb0e786a3aa83fea4aea5bd4fe7f5045c2c058c09aac94202cdc30483d0e20b8134003841fe3880027bea45f73915dd495ceb7a7f0ff00180701cf89ceb1a71e9d9e14d69a2c366cb3a7bbd40c5a8e722bb, 0xa3cc1e825025e0188004f89cf80e9a601586b1a9ace39e1a7460e29be804c5d89aa3da917db1b0e55527251f6d6aee66b1a9fda829e0625e80907a5021cc2885f0620013e271e9d9e139f51ce457626b50d1f608c628109a, 0xa78b4c7f800c074d300ce359eb3a9c34f3fc00300cf2a86b15654e3a70b3c7f800c062ee7e5f40b295d9b5c21103ec002f35e53c8608001f747983b08a0826800603a6980673cf80c54de9c2d39eed3d7fac5a78aee720fb, 0x9e5575795ab9c8aee9e2d359d4e2cd2ccb2cda07f800a698069bd1f598b3db44e3b2ab0ed592eabb4217c0fb00180e8f601c2ac603109aa68b798bcfa1833907dabb1ff4de8facc59eda271ac35f150c608001fe7f962e10, 0x9e55748d2f4c574084d000c02307526030c426a9a1fe58a302794f1ababeed5ce45774f169acea71669665966d426800601c061884d51ec2ac6060d031f67f9628ff5ff842722d35774f060800c038558c0fb58b80c4d534, 0x2a55f2b7a934fd7510311ae2046800a693de72ab0a6f4e157aca9cc26800603c021884d4e69ecc5167d37a70b39654e5a78aee72628a3da917d86200018b01d34c023075231b1354df14d1f598b3c09b689c765561dab, 0x9fcb055dcf8a143069db10a3cc5d83d021f600179afba3c30400619644c859195bab364276d744b95d6bb57aaee1c598348c3a8400caad664d88670a9666da67821b5823d446d42a99524812335d2e21fe0464452fd048c0, 0x152ccdb4d492048cd74b8897e118230002b6c8e7f25c6c4842bfa8920742860ce4a76aec60800c32c899095b6475d52e348c3a8400caad664d8867333436b047abf820600273cfe9f142860ce46213ed8bb07a043fc004e7, 0x1ea236a50464975552110e600fdc230006475d10dd495613de73d75aec212acd90af4da5090c108d4fe57a5e42e989adcbf3ea74a3f046000348fa9f50018659132164656eba25caeb5dabd5770e2cc10801955acc9b10ce, 0x64656eba25caeb5dabd5770e2cc01990e066000adb23644d0e9a575aed4e0425dd4b8d219ea12496761e818d76cef4db10e0018659132164656e76ab09ef5d2bad76108971a461d42006556b326c433999d77a923ec7fa1b, 0xa6d80eba575032ab5990fd59f5d8424ed5613dc60046aee8412e36219d5329f88c9cf566c8348c3accebd3691fe86c7a88d51d5541990ea7830657833000c8eba575af4da50925e42e989ad9f521d1f8870001a47ec87000, 0x642118464ed6874d2ba575032ab599576a6d4e019e031fa211584fe9eeb046050a7a8c003951e62ec1e810840013b5a1d34596c2a9c0335613de852c111800276b43a698fc4d2af5820cc23000c3256d91b22642d0e9a538, 0x7f81c400619644c859195ba68abd12d754b8d230ea10032ab59936219cccea48725614dd65555597529759047f88d4390001fe3ec390009dad0e9a04611821157cf07a8d45802caa6eac27f50a0e54798bb07a0411800322, 0x8d3969e5551181c69c033560b067c033000c8b0c95b6473b69a574aea971a461d032ab599a2555f3c27c3515614dc7f0720e2ae29f8710018659132164656eba25caeb5dabd5770e2cc10801955acc9b10ce66640919ae9, 0xa94b6038d6402411f7ebd20ac1c8006ea6481582b00002cbaea52e9a7f38c19f194649dc236954da1c4391b949035038800df32f839000df21c43880067d13438800df32d4230002240cc19800865c3019833000d0e9a4ed, 0xdd443046000dee40c4200073cbc809056dfa2102b000deec904208400056c96dec30c210003d20ac158000169c94d0312afa70c01365ab26339d7e4fec02bfe71ac35f748179535c063559b2ce9ef4f1ea39e5d2bad72d3f, 0xb56bc898d239ce04d7fac35f938d89b0c9ef4f2aaccd0acb95b5d1f0e2cd82b000a6818957d38a6b80f00ce4600bed36520b56bc898ce75febf271cfe0e57d05db9e0ad47d72b19a793eb53ea838daa44221311811c39000, 0x26339d634e3626c327d0716061c4000169c74e29a4e758635691813b881c57354a5cf3f8199c611811c38800a7955575871a94b9c38800c02b9587d3c58a83a71cf7628234000160e54d0312afa7180c6ae01600bed36520, 0xb564c673ac658738d89b0ca793ea66ae95d6b9581b6ba7f52a8fae11cc948198471e80cc000560e54d0312afa714d701e0166c2343892f9ceb1a71b0c9f43992931608e1c4000560e54d0312afa714d701e019f8839365ab]
private def sub_c_0_6 : List Nat := [0xac15800356c8a15800062a68abe9c1435820ce9eab757c159662cf262da2d5ac3abc0cc006019ceb1961ce3a7f505752e2a933e9673136093928fafa0ac0000b5340c4abe9c535c06357008720ac1c714df40262ed0726c, 0xc034d0312afa7050d124e758d38d61ac1a6ac0179af29fd906900130ad4f174aebc794fea52e16d771266cc44af70c380f40e4001cf2c159da9f54313d52211098569f53358236ba3e1c6620880ac003752560e20037cc32, 0x674783853d56eaf96ed3fa4149575013a92c4c2b4e49fcbcc19800c060ce8f601a6818957d3828689273ac69c6b0d60d350e5391073136074f27d2e95d78f29fd4a5bd3fb20f005c204ee2257b861c07a07000180c19d1e, 0xe184384400056eb0557f19422f484e0564ef9a9260c20e46a1adc7e108158000d34e0210000d23d61c8002c1226c57538840ac27c38000e101582b000e25ac5921850ac00300d340c4abe9c14344939d634e3586b069ae03, 0x480f444d00056e1c273ac373cb0557f063e29d4ba711aaa6f8d62174bc9884435b9367d4ea47e11000160b0041c234002b70e139d61b9e582abe723d46014f02b7063e29d4df20f35885d2f262110d6e4d9f53a91f82b000, 0xc4001331ee0ac00300d340c4abe9c14344939d632c39c60cc3848da7eadea10564522369e0884ee210198001e88478cab755e26936a5e108d6c600c28f42100009c423c64231d20528c84d1871811f84d0001a482860000, 0xa6804d401e94069bf6d82f7d20083e0335869b307cffabc46961520a6cbd301d019af422e1d1f25eb169f4e79c715b1a0330005ac55d344075640107c5869b158031abd38d617140774d81e143066a2c2b06206600191c9a, 0xbdc04cf4edc0e11e0435343bc6d14005f884a90cfa141dd1881d80039b72b30a9e9244e8ef19e8c9108b64ff5483990a0ee0e01c000326b8d25038000076fc8b61247b41580012a380f6c1d80002803c4db5aab247df0053, 0x31c5723cbf3cac4a01c88400005362e5a0410373db5ad954d01099316a56763d5900e47d3226f36e588a99b49a6f80c715c8ef1e5f9e70cac0ccf86ac0761c00065d156735ec5cacc3b6dad6caab25ac1d9e40ad7aa1c8ca, 0x10995003a00d0278763173dbaf74ef16ad3084e6c3ebd2a1c000070d8b9681040dcf7b281099316a9bc426813c334c446d3ce038494884001179f96d31100000a6c5cb408206a6f0e0d6809d343262d6aca6436e588a99b4, 0x2c426a3ce5acb71ec60000ab2b0eaf2c24d8a032b1cdc1e7008d5205e9404772851a84501c0714302696621aa7c268002401342680034076a26800021401a05fd4d3ce021000014d8b9681040dcf7b2809d3404264c5a870, 0x23e303356690dbab755e742d67377605381d094b144c006ddc777131800000a534ab29bf6db5a7d21f161d5e5849b0078135019ec4d91fd94f80298c07ea6411680d15673707bd8234b329053e9cebd10d5011dc30000013, 0x2e6fd75645eda79c34dac8d3097a188700001c334439d8b9681040dcf6d6b655340427a5378e01095648fa6431cf80b11533685923caa70679c0e68c07b087d2da2180021000014ab34d137edb6b4fa43e2c3abc9b0079e9, 0x1320d413b6d7d9b7869000cf3b101099316b95003ec3d02784609a619422067000a682112f4319b1a606080085534f3808400021003870d8e1c000070cd1b172d02081b9ef6db5ad954d010993ca801d006813c241763125, 0x41b172d0b51083045fbdb40320534c319b1a60698000281c22a65ad8a0806709b8ed9a730ab9cf3b1120d3404264c5aec33c2708d10c54f0210608bf7b6f61ece8dd85a6cef1b6872cb34c4467d70c4e78244d2df5bdb96, 0xcf3b101099316a34e19b6bc1fb7666c391c03560365639afa20a265e1ede839b7d6e4710680d00010cdb5ccdc1f9a4c98b5caa9781fbde6daca0297190d1052b23ee7d035473012426e88798371aa003753641aa0029a021, 0xcb464c5a9a6cf6329f9c767bacd444656caa7848e92200e33800014a69b14c98b50e11506709b1a0698653f31a5a574b6988e41c0000161a4348001702daf746900002804e9a0d250156438454cb5b14100ce1371db30ab9, 0x1829bf07a019029a618cd8d3034c000140e19741065a1a18e867672ce204e9a021d8a64c5aec33c221137c76503a3a2f3dd073a134c695d2d1cc6900019c1c33967104395003ec3d02304680000281c33965dce2084106c5, 0x50c98b56d783e669cd7d0f9a0a265db4df4398d30001c32e820cb43431d67238f9c409ec516a34aac91f1a7b2a19c76dbaa0b340f57e2fd5fa0d2000588a9c301ea000695591a033838672ce204e9a021041b172d084, 0x9c5552aab4f5fc1c000014a68084106c5cb464c5a8130e19c72e9c7ce43386863a1a4cd740c7632f5648feca4dee633811e8de3ef343dd072fcb4c695d2da1239870001a06ace5ad8a0819aa15326fd4da0391a6f4c0c0fb, 0x482f8510874223d07d0a2000052905c312f4782383546c948460be9f92467b0e262146e9dae61a0002acd5eab97997c8ce0000529a070ad184407dabc4d8aa91e41c00c5e7d56ba4462ae1cfc2d34e15b366624c0583ad3, 0x9c64b9778c49f82367b3109c94ec0bae6a36288238351182f871017000050120f417c284510004072e2f5559c235a06760cb98bb16155dad75b6902d8a7cc1671af812ebbe7e08d9ec2886231002f3904b800028b60681cf, 0xad894977b099cb4f24bada2fe2898851e9f70e15dd1ba320f566a826b43c0cbc0d16ea795ce8434c1852e8c451625c006b3188310000824e23100050892ce785100002880ef5559c235a2b6b175dab62aed5ea7cb0982d20, 0xab3846b45b5b6d6e2dd097189832e62ecb775aeb6cf35b0c169f097001566af0cebcd4157b0c40000503804013d70404daf0156cc085b54072e2f5559c2202eb4021041b172d19316a25e7d0175d8b5eaf55ca7ab0d76e41, 0xb743e966e34a0a468695205943e80055eabb812acce39e6b16dd8d21f40017aaece035767e8d2be93205d8d20015657aaec9fbc06902c1abab285ddf41a4002b6d6bc235a1813059e63400007008027ae0809b5e02ad9810, 0x516c5fc5dac5d82ce78acb3589d1ea2eaf6a3ae5a5ecd82383546d94d2908c9f87c648a081f71245588c0007cde30fb00157aaee04ab24686952059434800559ad15b576d5eabb812b5e111a139e9f5fc5b115adbdb9, 0x43c68c7e800e293769dae5bf37eefe91349e27dc789413e00271d5eabb8107dd2d5f14be47cfc594236904f66214ed712e6a323ec0055eabab171c52f1764b846cfd1f6002acaedc097f16c2dbb6f6e6dd0d2b76232a288c, 0xbfc3ec8d0d29fb4826baca1773f26cdf65f0ade6eb31a9027cc030f1fa5095cbc833a2fe1b8fd0001c02009eb83566b456d5db8444bd6b62e026d780ab660407d00bbd52e04653e60b57671aef1f646a199de3262d78c90f, 0x3c464d8c8fea5a3fe198fe001c187f90234c3fc0070c63a4080070c9863fc002661fc3f80015b3c03f8000970e01004f5c10136bc055b30212e2f5559c2202eb4020d8b96ab5d6d62ebb70255dabc3e84653e60b38d77f14, 0x7622387f103a5b4bf878af1fe6551defb5c4f254135adc23c0cb904cba14e06bd65723f80019a647330820001fb5a0f107008027ae0d595d9579769933bd0cc7f9030001c02009eb83566b40fd5d957976e41ab825dd888e, 0x15a176d6cc83845632b4a433e97b252a0a6e8510bb1440003804013d706acd681fabb2af2edc83572f56113c43f9631ba5682ee841631fe0007ed683c41c02009eb835657655e5db5b320d5c5fe25e5c00b041b172d193, 0xad8439294fa12794c058210419685f8ab1c11e42a0930000503804013d706acd681fabb2af2edab825ef50a27633f85e0ff016084c98b52074b60a3f07fa390863f921c00375216218002ac8213262d4ef43334601255103, 0xabcbb6b610e4a53ea0a55c12f7a8513b1178274506415ff2e0058213262d45b9a62d8099f599e35d129130be1b00014f1ce1b116719b4d7d62f8000149fc098860be7c4ee8130000e01004f5c1ad15647eaecab83feaf2ed, 0x1fc2384eb1b9b34bd6b82c206381150a20000503804013d706b45591fabb2ae55e5fe25e5c5ea01664c5a8ff13a2888709316e360b64d95ae0b1150e01260037c8e01c00019f4531c00000a0ff0e01004f5c1ab35a07eaec, 0x33c6ba2522617c2f800014ad9905633365a8ad023cfa4a4360000930e01004f5c1ab35a07eaecabcbb6b6641ab825ef50a258cad290cfa5ec94a979191440003804013d706acd682d824c7eaecabcbb720d5c5fe25e5c3b1, 0xad9906ae2ff12f2e2f500b3262d45b8a21b02f1d88fe11c2804e98404c2f92910308e5bc6c8260000503804013d706f54b8ab35a07eaecabcbb6ae2ffc8202cc98b516e2886c0fe14025dd88bc13a098b61a60433ea0a3eb, 0xa2e288000824c625c00047b93b4c13020cb595b2a9e12909e449800da60841065a3262fc55e3a1c852330c5e23c11c00021041968c980b04db4c5f8abc74390a46618bc4781300002824c3804013d706acd681fabb2af2ed, 0x2ef1c4faa54be17a4fc1c000010ed332624e2f68108f726746089d2cd72d6c50419863b097ca898a8739e1773ab1c559a1e098098b51442f0452af9f42fa952f95f1ba6994fc1461b00938111400373c5f17c00161ab5, 0xdd222800559403bbf630531fc00338e728543f4005c908e0876999312717b40ce8a1ce785dceac71c507560866b96b62820cc31db2a50f40f0f8130134c422aaf0fd55eb2a6c88a0015785de381c094b15cfc234be2980fd, 0x55fb769546b02440c7f80053371a6a90300172423d0e73d3aa74279ab20984512834c2ecac86e8550cc7f80012772423d0e73db4c1301304208362e5a327178ace6166ba063b2799d13ab6567b1143f6156791fd8ac5f46b, 0x88809dbf88a00011c7fe54b93439cf2176c13aa7408ad0824e87a07da6098098213270fcb536bc5733481c142060015d6e791840c005c908f3a28739e1773ab1c0261144a0d3093ca943d03ed30260845a8ff2d40543ee2b, 0xd9272b3808a00009809dc908f9528739ea1e81c4988ad02810b501508e0001308ad59afc9468412611f2a5c9a1ce7a87a07da61c0106c5cb49e6744eac103ab8a4e91fe0fd0bb6072640f30b3500c65e1ec7606025dc93c9, 0x4208362e5abaa979311c24f13614e29e29c590bf45481a3fc000161fe3fc00344b9e3fc0004704c04cc98b57d0f4db5ccd82899449800028098f0ec708e04c3819316ba3b4a128072f7490839000098f0e81d8611c10993, 0x28098f0e81401b1c238700420832d0b51fe71e22402253b08d13828ee3fc000260263fc0a9e132611c5a88a07ede8499cd4016ac106c5cb5041c9152132590c0c544c50347f800114098380401ff6b2dedd3b81a05006c3, 0x5013070043b14c98b54de976394d8316698653f31140001307004208361e811140e7380ffca89bd2e9ce3853613c039000098f099308e2d44503f6f424ce6e81401b1c38021cb43ff2ee698204a492888673b087f800, 0xe00841065a3262d4450ff2079ee6c0fd33d0187f6c68c9958f3669251ab1e9dca21c0edf883b00009809e0f07356423e1cde5574863da9fe418870005eabb38090c00008362e5a8ed0372e90300011c130b5d899e7640ff, 0x4030dc81e5507ef79e98913b6e45409ce0a62285310300011c13020cb42d603671ce5b2081800ce00e6ac8260261c0106c5cb595307a8139d0cd0083bcc229a3b053cf626d37ec61fa0ec00039ab209809e0f4030cf2a047, 0x3cc73449b7a0e6a89bee958e5b2b3dcd8224000876700735641065a01a51489000028098099036d73340a83bce00e423870d8a64c5ae557bc978499db426a04e726f8e462df5c144ca4380003bce00e6ac8470e064c5ac33, 0x6d781a6690e2253a43ee2d08343a740bb9d4abf15e385f14aae20127c9008944067e59581d80021d9c0130700420832d19339c44b2b1ae3c62ca3211200156c590b2000050381ce5020980990302a0ec23821d8a64c5a912, 0xc5b3a0208bb9d58e07550f4f343b2a04704c04c3819316b61c0ab6b0fb8ad57ab099b4a8702f8abd7117c812a42f9201175250f59f96ab1c00001c826026d3b031030000501c84704c04c38020cb464c5ae7007640ec3815, 0x90254c87053de7040e3c447e2438000e04de0e6aca018660ec38020d8b96a430a6cbaa784540d8a8438000e00760832d656caa478a410300040c1d83908e0832d193ca876e74e2d4f23821bbd3291954700000280e481ce9, 0x73566199031c00ec238260e0084c98b521c798899ca1fe56730b35d903fb390ff00038038020d8b96937a5d2250362a4768e4a7889800028098380b5805aa8bf0ca2240001cd5940240c7003b08e09838020d8b968a426f, 0x720008183b073564238260e1974e3c442243d5f8c59de6298000e007356438020d8b96a198ff57206137a5d81a4480c0000283807fab932611c81bd307356500c330760983802116a72b30b3514c3fb79c02ce40600c000, 0x3110e4651e61a71cf4a8210000501c826026063078152060ec238700420832d19316aa9f6e46f39a24dbd2a20e6228000260260600ad871c00e6ac8470e008362e5a16a9bd2e8a681b153626795731db6ee6153c328450d5, 0x80f9c013000cae814108000319cb556714b396e0d8200019681007004c04c2383b2060600a8391140872e9c788829a378d333c0600003904c04c0c0152063801d8470e0084106c5cb42d606c54d899e55cc76dba52334a9e, 0x87232b44c1bd7062c136563cc0e72a01539a834283e87ccde9b903b08fa3a514ceab2d3b726f309f87877ee8dd2098006700b519368b4e9d38b420d0ea1e1711e8470008374185d69d3a274e2d076000f31a8ca80e40046f, 0x6f8de729a437360e251e700e022ad5e92da0604238fc08e001a74e91140033862d0834383285c0e00000c671ce432f448e581e3f442684d3594c5705d0000632ee718df0233803b0000600a67288804f551c7cbb9c6015ee, 0x14c0000c014d559c739026197a246601302a830b08e58899772b0473cc5ae0dc76d0915348a813d5178380fc21224c00633ab236ce06f38b21c00001403195809e2599a16738e72197a24b08e538f950e6be60ba69826be7, 0x280986583bcad9c739689d54830b08e588804ce3e5d1260e605c1b085a133c3976f91da2a6916e0210268a68bc2b8e6e54c1e1c325109126003420cb1caf9e519dd071591b585999a2b800656ce016ded37839af99f3830, 0xce2098728cb2c28334483bcac24f6de7b81e3f44217ed099e338691d3556776053de629ac3a8008f94e1d09bd78116263736f218c130000300534d684cad9c7390cbd13aa9060131980e4210d772edf3078ae39a29800018, 0xcf011c6603940902eacce84f33a9348fd1d41773d9628ecfd748ac40760032c67b91417400678d0997637e5439b95b2985d87d9ef48c7608e0000a018d559c607c1b0720546603809ae6c1d80003005339444027aa8e3e5d, 0x4209b69dc9c751bf2a50ecac735cf4a107632e015ee19528823a44d4f1ac42026000a66e34d2108000e3e5d1dfba3748470000500c02004209ae4e5dc75439cf6d38df950e6e56ce511009eaa38f9c744c021ca5865183b, 0xad15b47d0d05db6d69f2d815c0000c656c2211eacd6838f97738e5346d06c9fca1077c6487d6d5d85f0498a62a60ec006f9980298006f912624c0033e8aa24c001cdab35a11b4b83c43b8420fad501d10183b0000532e820, 0x945a4069800cad84423cb8bd5566b465d942734572ecabd57049aff5da3b84256c626c267253b9cd4f55e0d00015657655cabc24f7d093000052ac9c7ce2bb2af55c5fe24cbf97c77ef771f093001c64498a62a624c00559, 0xa94380006ea1a03400032028234000022892db96097c9cc088000180162af2b5eaab3846b41c7cbb9c42383b1a1a9c699cd15cbb2af2edc82354d58a05aa089bcc49d08b060dce62f80ec000841dc354000187cfa10d341b, 0x167985584013d70404daf0156cc084b8bd556708d68d559c4e68ae5d824c5055eab831176e410442ec513dd836dc5b70cbd0994c0f20c7d4078002ed1a02817613f2f86ea7353d7622f02e2d79fd124700a21440015eabc, 0x95654c7a80003002ce7281ce05acf30abcac1004f5c10136bc055b30212e2f5559ad1aa8e3e7103c08a0de909242888793fada24c0f0001caf9c0216c7e2f97356e105c8e90ab776fc55451000d0994df38220000600a670, 0x156cc084b8bd55670880bad1aa8e3e71cac2acf316b0779c1409ce03c3d4511cd1dc2b85daecabd570622edc826e92a3b111dc3d8c86503c0000c02214506e496901440000c656ab35a0e3e71ca68d8f141b15c4fce6c47, 0xad0cbaba575c0a971093294b4d230e81955b8619991caee2a428d6b5d957976d6cc00459c8019000cbaba575c0a971093294b4d230e81955b8619991caee2a6ee390c00c5eb6051001acc2883b0000602009e04d70404daf, 0x3c414428800ce1a40be4e62648a02885100066991cc60a20006583b0760005a8e58e20ec000180297aaace110175a20415a2ba32c1d9226e40640d0a111d5b55a2ec0a238aaf55c7620640070410a1440070403206400559, 0xab202eb456bada2b97697da7cb60465b50a20000a4b8bd55670880bad197738e7023d1bc2383b324f7650893dd75b57697d9ce068000149717aaac80bad19c40ce70076f740d051ad75b4572ed2fb4f96c08cb6a064002ec, 0xd600780f000104a280f0000280602009e04d70404daf0156cc085eaab202eb46aace20780c81a1d9020659220a2bb0be55ea7abb56bd6cb6a5bc282f6126068002111462152ae841260012008510a001a03c010a0025c5ea, 0x34d1c00d0000300502000913d9c72e9c7d5409ab400bb836beacdea0156cc0801acae44608c0b4b279830019ce0ae41dc717bacd428aec2f957aae4e6a7abfd76a285af5b2725b53d4b7c0f35314206400326b8d27450800, 0x34f1c730e6c145167206f3152002ac9622a61463718e144001ad353ab2588a99f981814c288000315673801a07602e5c11e572078d3c71cc39b3201622a71b8c70531e12f013000ab2fca2f06d1e1984c71d38b207800684, 0x24257805813dba3d53c88ac5a0980001802802c1da468e269dc4bf30343d4000140319c01d81908027b4801a46809ae0e793c21e72ce5c917b7206e7804c003480260279e454a79c5a22a74e0604c0000c6700340ec8f01e, 0x31567699ce16ef5a4916c0a66a5f8bf41fc0000c014ab3a412c990cd5b2865e572464a33ce5b7e6a34cf121812d4cc716e66a2232e49235d950d796f0a0e51b905a1f80000c40819648a0a80bcb63d400014ce00ec133dd, 0xcaf0187a8fcb825cd3ec2504c0000c01404c0660465780c3d748190cd5b28658ecab23f2b400b9703fb423f316e6bb698f003c2222a241cc2765fa9531f80000c5590330192c990cd43b1468fe8e122c2a3353b23f800014, 0x29c7387f4e965014820c181f80000c01981195e0366ad2196c130ca8e1b4dcaa8d026967650cb1f87664928129c3f8283280a581a0c4e90823f000018028e51b905a1fc002ada941f8002e0dea1ea0000c01908027813408, 0x4b25b8c70536a6e98f90150fa9a4af4091f80002009e04c3d6f70ca1f90e63867004c0000c0260802787a8ca0330232bc06cb63f2038fc0000634801981195e03259cd432c13013cb632a386d372b5647e1f202b81934c73, 0x165782009e1eb7065c0262b39c238eca077b1095019468fcc5b99e3161b6048a28523fc0001804c56738471d9595f620191f996f3c40d1f80000a018ce00ec131591b448c09c71d9595f6201991799748b892039b237d59, 0x4db10ac8190800244f6708e395f650fcad002ee0daf970478af5590156cc080ff2d840e06e6a320fc4783f50596d4f502c0019c07f81a0802787e5c1ab35a0b60f59700ec136c4032e39a9a6e2039b2149030000600a0fc, 0xa1d43e11eec52e7554c51b21c0019d1b02060000c01405809b62159254064bb83bcafb2a032591f878c6d3f333c486048ff0000600a02c0325df2bc063200ec136c42541004f00bb823d4dc690034fcc0f1ae1f80000c014, 0x69a678c5921c290254f1cedb79ec3ec7f11596f16841dd943a87a9a52e7554c51b2240000a0181ffb4f3a02c3c609b621592540645b923468fcdf965433c62c909e135f026ac87dd94d6b3d88a8e91ecc762d08240d4f65b, 0x238002ac95925444e32691cc1bb08c8000300987f819ccdb4f3a6c42c2638895591960b0f1959255b6f3dc7bcb603489c64d23983761160015654f1cedd81f44562d08343a87a9a52e7554c51b2260000c666ab232f62159, 0x7ea588a9c75d232494ba98a36490003e76f20c09100004c3fc87019ccdb4f3a6c42c26388902c3c603603119239950ed87d114d3b16841a1d3a287cea1d4475d1bf66da1290c1b27cede4181190001711e91d000034303f4, 0x1ac7580440880038906a0d40000d86a0d400369a0723adb49112e0000627f47d62e84693a02c024b40054b1b34c8948000315676218eda65672a1db0fa229a762d082e8e874e8a1f3a88e8ea6dafd81921856eae0911b2, 0x283ff69e7405878c09826d885640c90e1965873318eab24488b1193209672dc7bcb0491409cec2924b486602dc765fa1530a89a5f88cc7b40570e4ba215bc8d8c45ababd8a7929a504b4974fd8f8c60f8d290d4111be06a, 0x2b24a80c90e3169663240634c62489000030050ac92a925a105bc64c28678870000303ff6982c04db10ac819ce81aaf743965832a3c407caee560318e4b2a36491ce0fa22906e2d0831468750f5347554ba98a361a800018, 0x1660000c014080278355c1ab35a07a80b05809895112d206e0658ff23bb4db704d8f67941a96122aa065c6c4032f59b68530ce2610c3d810e81e4c0b39606b9fa13c7d4dedfb0230ce0007f86a0167382009e1ebb4c16026, 0xda65652ce142226785984d6dcdf02e6e9086c47800599fd42576ac14eb576af7110ce0000c014321b11f069022a02eb447b2e394cf2bd8430fa8768b3db6fd23abf12a62cc000147ea5b8a98456fedec11bed9527e89e4b0, 0xad1b4cac86701b0183011c22275cd76ecc28588a987b1da5ee3aa18b6b94c251ea7d4e49ba1340b8326488f9a2c2eefa0670000502009e0d43d40582c04c4a8896903718f833819b83b10b098e196456ac8ff39ca065c568, 0x1da4652ce142226785985419e7643380001a4737611900156762218b6b6df105b91616eaaf4e6b76bb57b04922c0000a04013c1aae0cb804db100c8f50160b095112d206e31f1617c06388a809b5e02ad9810ab23fce7281, 0x39ca06b40676a6e38ac8192e474a0384d0a833db71d9348444c13edc29291ec18b0eedf1bf8230d400016026d88564950190800244f0ffda61aab400bb836be5c0f550273aac80ab660408969037032cb0e3e31cf8033916, 0x216d6dbdb9b756eda71ea2432e1f01161ea02c1612a37032c8a8fcda6638e76112b2444eb982095850b147b6da9672985c7d46747c974a314ec3b9fc16600191c9e0ee0000a04013c3d40582c04c4a8dc1151f9b4ee0d59, 0x457c0227933e1a2cc000140584542009eb82026d780ab6604033b5304db100ccb87c063aac8f5ad01a90c5b53d448459c06320762149539528d89a3ea0d40000c01408027ae08676a609b620190d4862b45590136bc055b3, 0x1fe0000a0180ced4c136c40321004f5c1ab3a40350ed4315a004daf0156cc085b5b6f6e6dd5bb3d44865c3e022c3d40582c2546e0659151f9b4ce761171c564c82592947630a4077da135b737c0b847421f0640545a4aefb, 0xb80000a04013d70404daf0156cc080fcda619da9826d880665c3e0ab202ce70f5ad00b0ac92ad20454dc06a1da862dadb722c7aadc921b756eda70b380c444c104a2f7851b6e530b8fa89a0f9923460550ff0b8001331f8, 0x31c22b3de2d0825ba8750f5347554ba98a362a800018da7018c80ca8f701f653952995643e88a2dd8b420d0ea1ea5d4d2983ab46c350000ce0b0131592541004f5680177065c0f51f873aaced30b8438c5a598c8034b6429, 0x4c0000c02c03219c2e11b80c964c86783c6d4dc70262b24aa45c9251bb4ca71ce0d42a83ee673c2fc835000d884a8550b31540000a654da6fcdf91e135e228f562d08240e8750f846a5d4c2b8a362cc006c42b399a1b559, 0x7d82ee75638a4f4583512c0d400359a7a0d40000a6907ba3303e8d70ce00334e6acd71a0b11538ee17000014d588d01600003209b3515704c00033b5371c0b0136c40321708de7880c64035690d2398203e7bd25564c716e, 0x84a54c2437e1541f5a708a1aee8f168417d93a05dceac714589602a1540000c6dd81e7c855000028098b5e540e556748e90c7d9a091813dc39a73581934d9ecec96e2a62e42a067242fcc956dd7b2d38450d7b92e8c20ce8, 0x69c2286bce8da6104f543f1773a8a7638a2d364598c9172b7035000d609ac5c8006682cc598004604528b0b3000f95f423a228f84550000298fb34123d235642e01304c064b586aca82a83906a001567486e1c7d9ac29ef3, 0xcd58fb35e568edb2b3dc0f255b12101623acfb0012790db068e6c4cc1ede9bb8911540000a63ecd048f48d590b9bcc29e90dc39a73566b04d9580cc252a6121bf06a8edb2b3d8458544a8acec48407582f3ec3b61f4010aa, 0xd959ec5542a255b11f93f38401b4909e50ce19c00014cd004f1f0aa2bc1b5ee8b72542a800279c5a2283eedd1540000a63ecd048f48d590b9a40098260321a85516b4f38b44507ddba1a800018de614eace91d2004f70e69, 0x6035067c7d9a016669cd59ac136560339fcdfc59dc45494e40e3fa7be490b3001b4c7086a0000531f66805848f34e910cfb0551b2537a6cdf9867000052ace91d218fb34123cd39ab35826cac0642e0530d5a133c476, 0xab38fb34123dc39a73566b04c06612c0e3acfb0012792d7068e68031dc67c778a1d503840001403019f1f66805848f34e6acd609b2b0190d42cc5ce8434c6f743c788b29f4a929c81d248f78b3000051f9888366a98d48b9, 0x94240ce63a31c2000ede54de614f70e697d8f9401279a1ce7a878fc7383fcd58345aa40c006b10680d00015b0680d0006e9319ba07f8007a48207e000dc39a73566bcac1b4b5b778ec26e101d6834498778000282cf79853, 0x3219f69e70d9c120e5b770b63bcedbe5398e8c2d8000282cc29d590cf8fb3402c2479a73566b04d9580c8e18a8cd76e43581a120b59db94240ce63a30ce0000a0b3de614eace3ecd00b091e69cd609b2b0191c2120779db, 0x5334e3e04d95809e682460b059d590b617033c59da6a04ed88ac5a106744ea1d5c51f285b00022a74e0611400334e6acd6588a9c770ce00059d59cd59ac0c8530b6588a9c0e0b60000a0b3de614eace3ecd048c13656, 0x6efaa142cf52240000a16bcac75b7d7149303b940ce58b23851a1c5206002e345b1c20000c04013c16ee0d590ce0980596b0da3d65c568cd39ab1f66bcac0660d0223ac8da4c4777f31514085481b082516ca279a42078b3, 0x156cc0855904c02cb58f5c235a334e6ac7d9ac338b339a2b97655eab8bb6b6103224a050ac688868d0a84f3d513d47719f14219c0001404c2cce684013c16ee0d590ce02c368f5971846b4669c7d95a2ca39468540244f3, 0xdd2687741030001004f05bb835a2ac809b5e02ad981004c734572ecab9578338530165ac36cb8dc39a73566bcac06738281d9c8563b0486eedf893285df5c52728c9d502cc59800575b9e4e0b30000502009e0b770404daf, 0x5f33f8420000b61004f5c1ab35a004daf0156cc0802639a2b97655e5db5b2ae0670a602c36cb8c239a735819007b382a103d504484246b20fa40420005dec12729120000502009e0b63d708d68cd38fb35826cac06545cf3, 0x109068eb02e3988da074206eefe42a6c45728e91e3db3408f8d8ac07a42100004013c16ee08670a6026d780ab66042ac80b0da3d65c611ad18fb35826cac064e68ae5d957aae2ed16621077285140e15bb84812309682eeb, 0x3b419c09e70cac21055ab99790d779aa799c2cc0008a4f38b442000cac02ee0cb8156ae65e0670000642009ecd79a82ddc1ab219c298842c454e0705b0001004f05bb8219c29d5904c02cb586d1eb2e2b466ac7d9af2b019, 0x8a00bc13c4005e0000c4cecc39814f2a79252288900003004c13670109338f3661cc0a7953c9291440c001532c416c136560321004f40e84a76b380671676acdf9bd27b6574a1d81572af2a1cd1660002009e0320982dc25, 0xa6ab0e9b55e58446c00014db62af2b0a73b086022b7f6f6108118158807008a3e822c0000c0142a65881316b166494299e6224a063a89bcf7b6f651ce0267e42de560339873013a92467b424398c87000ae0f084735be37b, 0xd59ae479a5e20e8808e3d627903f6e8cb1d6000d5f19ab99c08f2b92392f04685358088ee511c00171a3091c0017b87352ac0241e35e7020e0009e9d60279af1f66acd160829c0ece39ca226dda688e8e021f368faee1537, 0x60a99622d649429c75cf7b28f3498cb71fccf1541362ac099f91ca37c8b1cd7b0762548eb2760108380009e2488d93d398e8e5d1d60268e9b5e0f02b3350f9b44ae8eee255cde08f96155de330511c2f41d7a10d3128, 0x28588a98b324a14c818133f216c13019156798b591250273a3aecadb79ec4d82f9305532dc7f33c41e49690bdce609511614e7610c0456fedec2102302b1022111405e0000995339af6b07bd82d8762548eb46d10899916]
private def sub_c_0_7 : List Nat := [0x9d143e756d31847b48e8ea6da0c883c77055c6434034517209270940d2ea1e4c66a8e0ac1500057b526a52eb0d2000197060d2f20c648349e254703a879319aa282a0540008391679041c0026628c458006f928041c00018, 0x60339a9ead75bf6de8c5b91b16ea8b3b11796ecb400c77c7a84002fe144423ac660d23243d000e241e8348005da23c488954222152ae8405e000599250a67e43d9532c416c1301902640c17e543b6229d1cabc5a104ffd0e, 0x7b0863656c48e8f65cd99e6f8113832080872545c70d4ca10c000188e904c220597c61100000b2d62aeb416c24b958e68ae0f513001b791dc28042800028062b412515cbb2af2edad98446255c97014cfc87b2a65882b3d8, 0x17846d78f52d82acb580ab6604042be70860d51b4776f20f25487a089c19041e267f5b57682a000a2cc90440000500c29ecc20980596b3cc2ac2009e1eb846b405bcac064113e79240d51b6901dade65003c956a0521c75, 0x37a6cc2187a1cbc91f987a0000a8b105b03396769e707f41e800014031a42f769a7e703f330430005880c84013c0aaacdc124a688dec0e84a96738112546a99c102a0005882d826cac0642000913c54c599250a67e415568, 0x8fe1472de7831d26064800030485060c80000619ae612b21eaac95305596009911cae5882d8260330e5966898ff9e4a62593cc0e64c6543b6228420150e58b4208c843143a87ba30943f25036dda62cc000140559632b9bf, 0xd084a23fc7881e964f3691cc1b103ee543b62282898e69d8b420c9874743a878729403f10c6d34be324000180f40ab2c111cae16c130192b22cc64e8425103c59800028060ac8c866b98472d59026589f99c002a8801ce79, 0x72380000181661eaac9530559600991134995cb105b04d9580cc7f8f103d2c9e6d239836207dca876c4505131cd3b16841930e8e8750f0e52807e218da697c700000302cc3d5592a60ab2c0132226932b9620b609b2b019, 0x1c1a432cc78275b4f38439ca876c453e6c5a1068750f25c1e80007a05596009911cae38215431108578700000283833c65b8722cc3d02acb0444d26572c416c13656033b102898e2739649d4d8da676ca7113045b6c66409, 0x2b2d5490a186f84e1f4904193ba4128cd5420940033404a09400611ad043e098b3568324006ea1d22cc0004013c1eae0d592a6098058ab9700a8d21620b6067670670ce0000c02a2226932b85b04d9580c813cb01e8598c9, 0x46cdddf39a62a08f1ec1a047dc65e92c00540000c0140b609b2b0190800244f16205595cd21110f55a005dc1b5e3d4559e62d7564fb00a2a76cc080670a61ec429f904429df3c7f4860d51b4a0078a04e74758e8f1f6d8cf, 0xab39007ae11ad0065eb02a39a2b9ec2ec602686af55c18939a9e9612f4bb56bd6cb6eb7edcd18b74362ddbb11780bcb43773d4a15209106fc15c34bc80540001365608027ae0cb80b6094058ab7e35647ad68033068171cc, 0x3202c152b90b61004f5c104c5af2b4b804a2adf8990349035ad18ed959c004daf0156cc08559c81846b41cd8982b9bbaec0903111cc3acc23b4e50570000600a04013d70404daf0156cc08026cad2e02d8250162adf89a4, 0xcac1004216b57215df8c1a348640eb40d84094c298400012eb79c3c0ae0009ec3c7ca3702000004a16c136560321004f5680177065c0f5156798b5e40ab2fc4d21900559c0af2b981ad69f0057835b611b13c1a60a800014, 0x6be8a042800028098f302a04a16f2b1790ce2c46e10920a9a8891233541e8006700540942d826cac06420559b57a30bcebe0ce2c46e26a8788e5f36d2cc05e153a43ca7388c0a8d0e520420000d1afc74a6330ce00338013, 0x27b6561e2a3dc4a98a90dc5d1965624ab7d8761411970f40033802a0260942d826cac064205ca39b1332a003c1e5ad5c8eedd61eaac8857e2ddcd219031012206cce6b46382000069d5670e6f25eb5770990c5ed38e7fd0a, 0x15621338025cac8e730e6053cb80fe9ef9241e80007a05404c13040156212e4d0e73c8100ae5439b9c01285bcac06551ee254c54974659589b700e4a13b092163c3fc660700002a026098200ab108006d5e5439b9c012e56, 0xda7966129735ee1000002a026094136560339c0200ab108070628b11b84151ce612f04492cc0e2e6bdc0e0000280a8098260802ac4267004b9580e07a4fa9e331459c67ab1a6843394397922340380000c01c05404c13040, 0x5406433aa3dc4a98a965984a19c0002a04a09b2b0674fa9e331459c67ab1a68433943979202c0ce0000c026cac16c1282a08019ee481c0328e7309785e309433800028070150250b6064628b11b8424829230586a760bfa, 0x339ececc76090150b5bda1158b420ce8a1d43e750fc1d4ddc200000380a81285b04d95820067da7b45f8e3369a039c4e920860380001804d9582005b04a19f69bf1c6606415179039b3807395da3a31fd3493fa0380001c, 0x7cad39d18670000ab30190d22690cb80eab20941316b2728543f1d624c1e8005ee058395a6eacc6669330690ab204f2b0927cb2a4e69db7b183ded1ce49090e211330ce000c81a405598348deed2003aac81c02609413656, 0x97442b7955dc2642f06815218f68661cd10a4e45e4252ce5a299067001564a99d67cb873791b1333574a79c36b62f00038e2d710e7400210a0000c82acc0643489a432e16c076c431d5640e02504d958338486ee1e8ed87d, 0xd2032c0e04085419c0ce60321a44d21970b603b6218e10b5666704804a09b2b3770f41e8000cb1ca03aac82504d958ed87d87928d1d08500005015660321a44d2197bdc0b34800eab2070098250b609b2b019d8863833e1c, 0x9d50f07e05331d09520ec4090fb1bf42a050ec81d4fa0b292432a8b074000155ee05832f30190d22690cbe9001d5640e01304a16c13656032102156c40ce63a670852d64f85e1cdc1ef683d61cde4432ae8400000aaf702c, 0xdd1a9c3d00045e19c33800c32e80338003561956a8740ca00190b9f0ca0007f9ab068b542000005598348deed2003aac81c04a16c1365603269319990d580b0cb8e519610369dc91573a2876543b7821cf057947285d1d0f, 0x8b31a2aeed3daee1f5fe13216d548560d02ad38863da198734a71217ce216718c9a74008669040740019d1bb19a00373c6c192001226e4a4f108ca085001959f8ed3b922ae7450eca876f0439e87ae8e878fc08019774867, 0x1920000a013c5a228b59e600572700d59cac1e842e1c975bcd409cee211a36bedbd7f29e3919e4d31900a8111ca41891811001165f8ef310a0000a00eab20701501304a16c13656033a42f7691cc00e83d61c975bcf79445, 0x931150f4c0d1a6001a6eacc6756409e1cde557709ce819a394166f621049c0ae0f2575aa960cf0011922f1ce19a002ac813cad8b6e4dca004228b5811348640649d6974f5829c988a87a606811001565f2ef30aea050ac43, 0x9d4e8c6543c0a653212c2a0dc7c8370007ac3a4298e900034cc81a4ab3959f29cd3b6f60b58d88ec854cb89b7d8380244a9064db5cc81f1d2001f2b7724c38000190349150f4c0d1b0000c81a4ab275a5d1cc7ace8c2996b, 0x50273b53c689ca6d69e6db356660754721dc630888ed3b23745e062022001178ed1da0030cbac1da0019d1bc1d40000c8260b60941501c01c0e808d59027958d2633d5833c74ed3157178ed88a9d1438ac8e5083820160bb, 0x78b3ea7fa3f1d4c30cb02b868189ddacd5d61a293d197dc0ac002badcf26475000d51a9df307a00183c863da2be5d49386e0000e8075590380a81285b04d9580c8110dc1eb0e4bade7bca22c59abbb4f099d09d138cf316b, 0x9d0798b5c9287396c872060bc18a104544839e44dbd98e432d34c2a02a151a73da05673415800c39bcaaee139d05aeac9d0cc277f79cbacac374371cd0aea050a82b0c40000c443cc324b424e388e1e8114509cb4f122497, 0x589950ed88a9d14382b841c1030a14bf5a1ee8c788f23da3f223c3c22e41c2981581b094f96c4cf2122154a37006981c43e7420c00c8000300454f66107403aac81c05404c1285b04d9580cbf1c392eb799dfde5577099d0, 0x32000c810101b9c0088000540e808e6101dab19c80e00006008a9ecc20e80755905404c1285b04d9580ce2db937280108a7e2798b5cba3bf24864e5b01c00008e6107403aac81c05404c1285b04d9580c82bda62af6e659, 0x2d6362ac91f7ac14c129cd7b06d8d21622a67e63ae7b18096d10c0004c000070072d62af2b55923e640e39a4a681f9f29b42a60ce3a825000690c819738e01f1d16b573ab63b18e4c9260b101c00195b465c91574390239e, 0xab34d38a55d4d98413f1a87dc06e326953691c93202b00006d4f81b00003a9a203ab247f00e1ea6cb0aaf55c1162da7d2f017a0a80019038e69007534cc2cd408819ab201c8f81cc75ab4748d304c0640000ea6801c559c7, 0xa6804d4055923e01f34eac32071f199a4cac2acb5c5e1b19c10abd60a60a81582539af60132648870352de79194f6812800c6795a2f67000e2ae9a280ab39a4e3a1f05757271a3e585889ec60f36c8e97a8d40560000396b, 0xda79c03517972a9a9fd4067ac7f4bb3fb55c6a1cc6540560000c014d58640e3e3334803a9a66904a004f0c5eda79c1caa6a7f5019eb1fd2ecd15fde9635073f2a3e95025ad0a8250006400700704a0373811e3100940000e, 0x32071cd200eab201c8fe3ad5a3a46982604c0000c389d25a6821e95d2d1fc128003200941590101b9c0068003206901280e05601f1d6adab247f561c7c6795a2f6701d234c1302b00006012eac32071f199a401d4d0f0c5e, 0xb3109f4dc4dc9bed22a2c032d0808800521b9e6f8190000600a660d237bb4855901c47c06d341fb0aa3fbd6d8810829b7c9311d4181d8db6dfd0c04502200007534c67ab00c80dd23980088250380980680003203730011, 0x1b9585596b7e432f1f3f12c454c08e5b0ba4e47e8537ac044000180295640711f01a01c55e56bdcfcb1f3f12a74d0da162d2004d403da39af9df31a82c232cb5e60d220472c67b3b337035e710a6dae0dc0c99ba609aa41, 0x1a0440cc1580f9c762658cf7018ece6a2a6073698f07ea639fa459022001f8bd67e814e3401c0000500c660d237baac80e23e01c06813a6996f3c06023214c6be0f35efcc65e3e07702369e717ac064005eeab20388f807, 0x19cc7e8cb0320000c014cc1a46f769001d4d009a80ab247c0380d0224a8d3ed7c643b1cc6998542acb5e587b2f68b7476c7c584e69a80a796df33e77ad06f4c135c28fa42137c6f609c0880003198348e90ab20388f807, 0xd2a1082237d6500640001802803a9a0135015648f80701ba42f7691cc0047421a6d7e4572b0ab2d6f68e69a803209a1547fd89a5534842d9c14f764680b8588fcbe68eadecec04543004400559cafb28b74760a79a9eb026, 0xab247c0380dd0869b5c928d7e4561b4782d795f650196599a1fabd62c46d0a98539031d5408267b07602f8a74b60640065639a7fdf40eb04c0000c0148f1b2b2be5686c0340980ea68f69ec9cd351b124940dd319aa053e6, 0xcd60e800018028038039a79a6a04956992d795aac91fa69bb02e6407ac588a98560a31d4e683310d3602126d6f68602283a000060b5e56ab30da3c1a7d95179f9281cd0fc5eb1622a614e3a82b0000600982a02203a9a280, 0x2d79580c811ab247c06813a680ae1ce5b07432f1f1619a6fc5eb2812c46d0a98539311d4434649b00302136bc1edf2669cd0b2f9ee21dd0560000680e00f5648f8110320af2dc392d795844387254f673c83a0a7081eb05e, 0xaf3d80e00e5af2b011ab247c068131978f9f8bd62c454c2985d8ea1114080cc1e734ffca31d61100003ac7c32c728b586c69b2c67b8bca063a853de69ef73671965aa91b844000396f54391957ba1b03a00005007007, 0x2c454e3a856000fd5f8bf40a80000a018a6804d4055923e221f9e9535fa58da3da9250a73ce98812110000190235640711f00e0372b16b0579633d8ca088220953d9cf3037353f17ac588a98560a71d4e6a817cf2809d82b, 0x36854f3ceca8c815d0c1d27d329d0f8570000600a55901c47c15e747ac14c7601902201c06d34cb19ec65406cb797140844196586046c40a86d0a98568c8e382ba183a4fa653a1f0b6000075340be1f161acc53139c2b800, 0x563b33a3d60a616c2b85e4c8150b0b2c088fcf2de95d2d01b2bc083e8064000181d804407007ab20369a16236854cfcc648dca042b6ca10d1ec8ce5b0bc0000c0141d8046ac80e23e01c06d3471cd4f3c41d85301e3c281, 0xc7d9a339844000061f8854cac5858f8440000500c0077314d101813501564b11b42a722a0abfb35073f07bda9fea90e003ad12940733eb0a1576af11a6fab0a9c4d7a103892b9830560000a0180235640711f00e0369a019, 0xce90218feca038764a981c00006008e612b35640711f00e037698ab1e01b4bbe5716596e0ae72cf2288c74597eafd00c80001c01c08819da62af2ce5c29004400011ab20388f80701a04c15019ce39c8e482b08806400044, 0x660032b0e5406a02ace0f9fea9056a5050b576af11a7d0f9a6bd0849092679857001564a980ea686d0b101c0320459ae6123e01c069d9d9cd6b6de7b36e0cce6bd80be96c1980003006408b35cc2394acd5901c47c0380d, 0xab20388f80701a0732b16b066111f8a64cd51d80e000030050070070385af2b0130320a808b351ca566ac91f01b4d0b11b42a60cf39673731b221cb2ccd0158d38538189042b9cd350fa1f341bdb5a609a873880df5bd828, 0xe47c089591cb9859a81903995f359c9cb102208ec87e2f58b5e792c46d0298510ad2632d8337b016cc3c7f02200088d344db9ae713d8b2a726d580f0b60000c014db6734d43e68fe760212186f6114198000320459ae61, 0x302090e7b7b7f6116450450000629a696d32fef6548a0b600120baa0660000c8113c2034bcb9584a494bb3f1da007000011da27871f668d9efc804008000047689e1caf9ace4e5872ab22156882540640001801a03a9a559, 0xdb996602ecb915b9a0b3fbca86a02f000da67869a16237e6f4ac02554d1780e000b934390239e032000089e10036ac0680ea69a33688190105e5ca81cce3b41f896224a6fc128330b6114b0b2cce6020000140314d02fbe9, 0x3922f01c0000600467001d4d0f08191561e6389a77131787201100003a9a011011b4c0cbab0da0700400003003a9a011010067699e101a0702f0b13fa157201e304a1e64581c000060046d302203a9a158546a98a92e8, 0x119c0650b40c400009dee1ae880300003a71642f0000300500467001c044038ab076478368f05734d009a80ab247c06c711b595cd3eca039a4348e600aafcf5fbf52dc2886be717c807000534d2ba58da4298e50274c055, 0xad96e28e7b81e0700000823c04746559cc23973800d01d4d33a0850e0588a9bf28dc0686b81a0000500467001a04c075340235640391f5722ac7806d23c0ec0e66166a178c76720c0390312200e0fccda0557ebb6c08800, 0xa635c1dbf1cd79aa3b67b4c811f5405e05c8e8e5b770081e22601c0000474655901c47c06bf1dc39ab35b35cc2023383e57d8734018d533e2842f000031a32ac8e52b2588a99c0818fcb6567bd0903c1d80003116776153, 0xce5a2ca60265493fd2855dabc46a6b95f9fa0700000823c0474655901c47d9ae611caae73800d0345ac0e690ce44a00f0dbcd79a8dbc760340000d16b010478088e570e04f4602a01d4d14055923ecd7309595739c00681c, 0x2d6734b115394407344e72d165309d9ff0380036545181814c0e0000300208f011d195640711f66b984729595720340d32ccd0188a48542d6588a981cd13b2a28c0c0a606800062cd004c0882a01d4d101a80ab247c04670, 0x23e06b0781c440a23486727e42a4b59cd7ce079f8a64cd79aa3b01a0019c807534026a02ac91f022023381622a61466118e7c07fc9d81e0000600981ac1e0208f011d195640711f66b984acab9ce0036f732ccd032831054, 0x2a437365ee6818fc4feee17f7a58e7be904c0000411e0359c00e2eecb2b136e001b56ae40880d01d164e8e5dcc4fc61aecb1625cc2db6708a098000110119c330389d244340e0000104795c81101a04c070e5cc2cd746559, 0xb560049ed95038b117703bdc2745f60dc0020000411e0359c00e2ee83b9640081101a5e41dbf1cba3726703b000068042b9ce1b732cc0d9767601d8000300500d00823cae408e7001a03a9a001039b716265983abb8136e2, 0x1dc6482f000cd5b85f61622a72041d8000340215c811ce1a43396dccb307606e6a03c5ccbcee603c0034801a0119c20eab9cb39cb6e40dcb99a88f1288bc0440681301c47df88dbc1e7340f3e703c0000d00823c0473800d, 0x83b9676e00123e4795c81101a04df89622a66d028c0c91414e45cce3fe0f32e8031dc2687a05f000060046700350772c91e589b70098110020a80711f5720369a03b7e2588a99b40a3032454bb90217c29c8b3fe0f279803, 0x372480d8004cc7a02f000a6880d61a6cabdc51614e3c454d967cff9ced7cb2847000050046700350772cedc0260440082a03c4795c80ea681783e2c30bf8fb3540dce211deeea22c139c0f00003003a9a05e0f80233801a, 0xa6880f38047a714dd615a3abd5737d27ee29ba557beedd03df4e81e0000500c0130220041500ea6880d4001a0104795ce7001bb732cc1d03c11e9c53758568eaf55cdf49fb8a6e955efb87bad32ffa7861c0d153ba02f65b, 0xbcb0eaf2c2a6c9b006808026a000882acc007818ab008f38e739431ae89d1262ba040c40000e01a0229a0135000441566003d4e16155eab89f8238d70bcdae90ccd5f21780034b54a17800008ce00362c9622a67fc23800, 0x4d5648f801bdd9a06503a7e217e6995336887cd38eb7d60040001a01047808e7001a04c07534002a001501bd239800f05e5869b2af2c2a6c0c70791a1af4822c83c5e8588a98038dd14477118446be162d1f00200007534, 0x767b732caeed8406b34e748b2734d46e22a43735f3e5d97b9b693fb0440040001801c004039e1023a3004670038bbb2cedcca80369a1797e3b2c588dc3ff1ba451cd351af9fd93bdcc068000140220233800d01d4d08f01a, 0x39540680002803a9a001ad184407dabc4d8aa91e41c00c5e7d56ba4462ae1cfc2d34e15b366624b4d65b07aab38aaa0085fc004003689e0f518a63fd3da769b6030100000c00ea68034046700220072a007b567874601c, 0x232b01e9626a6f3c070003e60440880067cec00880001003c80009b5e02ad9810b6b5ac0b80e00005308dcbad16adaedd1a6989b15523c838018bcfaad7488c55c39f85a69c2b66ccc4969acb60f55671554010bf804000, 0x200026d780ab660404f611ad080c070c415c680070000020340400f200026d780ab66042daa03bd52e2ac80b17f846b403f01cbb16bd5eab833a9eac35db3eb20d6c4a4bbd84d3c9cb25e4b3109f70e20bac157746cf8896, 0xab2bb2b5e0cabb846b680bbd52e0079000136bc055b30200387d08ca7cc1671aef62e3ed7ad2059547d7c331c09c50694fd11a2eefb4ddbfd3655bd4813ec56fedfbbf2b941f8bf2d8701bc8b710e23cb0c660220000400f, 0xab2046af0954235a047aed5ec2452a81a000900480170000040680e01003c80009b5e02ad9810bd52e2ac80b17f846b460c5d9576b5d6d1f4c5c4603fa7cc1671f145de3ed7acfd022dddf28948820440000101a052b4008, 0x3806817e84ca6d71f501a001ba93001c000022acd6802357976e41ab984682d075f2c644701b00000406808ab35a008d5e5db906ae5ea97002c5fe116ee0b84a88f7cb125bcc17d0805c0d505a0ebe58c88e02e0000c008, 0x1e976f50267d4df329a550a00e0150c6063882734f56120a8007120ea0c4007121480a80000101a022f54b801e02c5fb5c69afc9f8e3e04c000068010300500b83f010046af5ea97003eac80b17f5a0170957cbac80daf6, 0x7f5b6ae2ff01603d2ecb817f8478ca1113a283593e50380ab421a63ec954280389092d81894f9c906424a4314c070000824ce0c40000101a0500c00802357ab45590162fe5c09d7ca0700beb25db5b450211e32bd81fd6c, 0xa42364058bf3ec0716301707f5b2b680f200026d780ab660425c26fc222ee0c8492a00aa9ebf1becb5d6fe695a0201a102a000bb180d3d5aeb7eda82a054002fbd18a2cb501500001a06000808ab35a008d5e5dabda7f017, 0xab8bfef54b80162ff089639cc9474ece492f15a570f80620000081c010046ae55eab35a176af6a42b1b2088e02e0feb6affbd5845dd4e405458e732515a2c4318d300540000080d02802008d5cabcbfeacaf6ad0bb5dd4e4, 0x1967963f80f0000040e008023572af559ad0bb57b52158c05c1fd6cc835b40702a0620f29ead7a2d45e1685815e0a800008ab35a008d5e5db5b2b6b016133d41e0000020341501c011566b4011abcbb57b4fe02e0ff20d6d, 0xa42b1ab66415fe03a8b42da30ee96d6319f40c400001028062b402a01156408d5e5dabda7f017a420703b5ea04cdf026d6cadbbf5f51f10340feae2ff01c02c07a5dc220f27353d5aeef96fce4a310647c8981ac640d09f7, 0x32b4ed7100f0000040a00d0300680b83f011566b4011abcbb6b6641adb7a8058bfc22bda7f521039c18f8876dfa0a8133e77d4df02680f2c6851288315ae21d26b8edaef3df91e538632e4200f00002008d5cabd566b42ed, 0x5c46540d000002036b4008ab203cb616202357976d6dbd402c5f83f6f20d4478a07ce7c6209cd87605c00001011566b4011abcbb6b6641adb5717f80ebd58440b83f01f4140daf9569ac8b188e58d3998cb01a5f3cc57b0c, 0x4a3421864850360037b8f603600000808ab35a008d5e5db906b6d5c01d7a8058bfc234140daf911cc669781a9e6c06731635822835944903400000808023572af559ad0bb55a2c6c82be44756cadabfc0763161905e9d8af, 0x2c38f808d5e5ecbb6b6641adb5717f80e9718477ebe72048e80d9630794f5df01c9c90020ca480360037ba190380000680102e06ab4008ab203cb6011abcbd9769c0ad95b77e9020368eaf500b17efcb1f64111d5717fe11, 0x200980e00006006801ad002f088bf0115665c5ea01c046af55c5febb6b6d6c01e5b00b81a5ec701f902fc7c5840d8a0126de75903c9cd4f5df0699c8e320c8990100000080dad0022ac80f2d97a8058bf02e068e03f2, 0xcaf2280d80000205e0b81a034001935c6912068002badcf21c0b8000238b6e5002de80080000101a020015ca4ba9bc5fd5950273a5395317910dc76d7d7f1c8c5a59273262326610040000734ec0c0440000e1153a31680f, 0x4380a8001abe323861e4179c8c4c1353c8b2eb8cf86808d3e15f02a000ce8e40260000340081a2c4073749ab82e3840d000dcf1680e0000020380681801183c0aa5d4dfbd21e1622a6068b59a88eb1519ae9181253a3a492, 0x3902cc79e602e0bc0000eab38737955d02ab0e90e0d2105d45810adba0a80000101c0500400dc1e05671a5d4de06ce6a1303539189ce5a7867c151533f26d253be966ba456201b00000406ce339a06a7231407e0737482a, 0x2ad75b0b63bd17a6f582f00066d378bf06252d40c75d8a5ac741762b4f6c5c03f6de0f0006e903805c9296b8eb0322a031000bdb09ce3dd242c6f61c9d1830cd8bf02605707b6b07e97b114cd170de89519334edbca595e, 0x18a2c72903f0169bc5f83c062294a5b7a6de4a805800c260be7683fca55648580ba1c04c1eed417029666b6b0160028721701794858ee91bd84c0e017552d805603d00184e7190b1bcbdaf682f18a2c41e65401788809dd1, 0x33270e3938e8860bf831d490091c1882f000c9063831001c649648052453c1780001c0070e6f2abb84c07d5997447f799d00220080aac2036a073860f07e9bcb11530ad29cb5b9105402d4912c026000858dec260beacced, 0xc1e0fc8583da40e477b15f26ef901e800c1edac1fccd7224de130b80d8962533eb34e0f4007087840f0003e8df864e0bce5830c341880000203809d5923f8737955dc2603e5d6f33a00440101558406ce72815869753786f, 0x2b83d6101b5027381780b2d66a23900b0000340701400206009d5923f8737955dc2603e5d6f33a00440101558406ce7670c1e0fdb5ccdb0f38d2e8bf7220a88580b6349609bed575e0c4cb2130780f60b8c883014805800, 0x540030cc1205400000808029872ac80b5eb4837b6f2ababda9970321847f0980f4ba9bf79c724b279a4c661cba77e06e79572332081680360000a15f2d03300980000203aaccba23fbcf0e6f2abb84c07802022975379d0, 0x8a8cd748a8119f0760615341b1663a65d4b3080098000280600461cde5576ac80b219c0d7ad205ed4cb7b013c272e88fef301e00a719d0036d4cb5e780559c21d017ccb218e94cb32406c000017223a35902a0540019302a, 0x3600000814010036ace1cde557405f03218bd65d11fde784c0780217f4837b01353c538e70ccd204a067c59381179f90e50260000080801a0630e6f2abb5640590ce06bd6902f6a65bd809cba23fbcf0980f0049753781b, 0x90c05c0000103096671a5d038f1c0be573252a40b8000029bcaf1670545ae3ac0c8a8098004e353c538e701b2a60700d01790d3924402603400149a0b04c00000a5d4de5acf34758131500e00001b38c0e45932c64013077, 0x2802f79e1cde55770980f4df5665d11f3a000b818130220680b81b5020710690c4baf1d2c94d19fa42f70cc038000aa4758d0e380e000002050040184de54cfc82603805f382810ad29f3c1d23d5b133cc1502e0000e017, 0x8e524b3c0260000040425d4df15140c1d8130352c81c0000040c25d2bc59c1302a41a79a3a01b000006ac91fde78737955dc2603c08cba0040680980be06975379d002e06f3828103859c1516b3cd1c80b80000206006808, 0x2f9872ee603be06c0e02605e62cf31533807e42b4a79151920e9d22519c0f5415d8804c000010280200c25d4de0992c9e60551d606a0dd899e46668905e0000a008030e39a9e7883b10f381d23d5b133cc150540000c008, 0x198f68d392907f362943940712980d1670360bc0d000642e7417800dee4d80d800a414c80d0b36b7c180d000104a3c0d00036253dad817000004040140315670e6f2aba02f8190c97447f79e1301e00808a5d4de7400981a, 0x119832ee615edc0c862f54ba9bce818b4b27980d40d83a06d4081a0000200c660cbb9857b703218bd73c41d0559c094d281a3054956c48c869a3c1f274c59cb4532036000040140020633066117fb133cab982ba121cc64, 0x4db5f5f98b19a06c0000d0039acd201a88ade353ce5a79aca4b974034000d204b356130da81a0000040401801b8737955dab204ce19992c402e5d11fde784c078024ba9bf30e603be06a3a49204c69f422818bc02c00001, 0x33270c0b80b53c7380d4599b833f4880200000404559c39bcaae81333270c0b962c272e88fef301e00a718114de2fc0581a9b8cd74881b0160000080801a02c09962ab32e88fef3c39bcaaee1301e0092ea6f19f16540c68, 0x6006808004414848b118a370a3c0f79b1e0956c1d10928ac017000020015abb2a4f4588c51b92a63b9d802600004002162314b99e7016002ac8020040000400d0032eb0e11fde7bcaaee1301e2fd3781100538c09962, 0xb57b2b3da6f8c70720711153d3600d800002020010c516202c198dcb5655009e57cb005f2de7893006a2a26f84107010813000008588c51b91d6064540340000c00801a008829091623146e017d204a23c68ccfe5605c817, 0xdcd4d02dbfb08a61ce9181026003660c5026000040180042c462dabb2a02c09e61cbb9800d81acf009b65c0edcca369a3fb30e02c0000801606c0d6780042c4629da06795f2c01704c000008080279832ee61016008588c5, 0x37a92813000010034011052122c4628dc24a5d8b9a61da79c1ec81b0000600400220a424588c51b9987300132ec5cd7bd347f6561ece7083b9972a1a80260000c008cc197730b8e0042c46e0c56ce04ed59da81d18d46ecb, 0x100ab2ee61026008588c581c06a3181a000020098021623146e15403700419ecacf605c1500001a020011052122c4628dc71c04caa01b04caa530c68ce115339ba671a05c0980001a020010c51b82c4aa105213b4cac459, 0x4da02c0000101a020011052122c4628dc027a132de9a9141763beca4df9872ee541119ea0712a5ee304098000300200080b004414848b118a3700982acc39800d1762e6bde9a3fb2b0f67386653519527126f30f20409800, 0x162550a381a2559c76268874ce35e681a0000200680220a424588c51b8aa5eca61ce00680000d01000b4d6840279632b9052122c730e5d1119e89500b222a7a6c00b0000500400220a425ee813cb195c05d34d303066c4e2, 0x534a5d4c2b8a3604c00008031a459ae57cb11e00580000402c010000100340a0dc18a2c48490502795cd265801605c91b872b002c000080042c4628dccb79e00581b9300ce2a01a8419c80580001a0200c026036008628dc, 0xcf20bc00008ce40a8000014c40980001881e06c00008cf6068000014de05c0000101c0080400d030d9ec138edafb6d20ebf7551d59ae918bdb4d40e5407e02e409907e24943d8073b6229d1abf4b20812f841a1d2490c50f, 0x285c2f00000239c2c0000287a8260000029782480001c228238000312482300001008010000004fd422800011a441e8006cf6099a959cc33723bc5102e06b2a0060360981502f0628609d9d89520f0000027c00c400008]
private def sub_c_0_8 : List Nat := [0x7d21cc000147d61c0000146fa1b8000188f01b40000834a1b00000d8bc1a80000ec1e1a4000493510243100007acd62a259040118a740903995023849c5a1042650ea1e1615bab80bc0742fa9753146c0e00003122c2f800, 0x8c01dc00002c3c1d8000187f61d40000809e13c0003d66a17cc8045a686d22a062d30118d41cf30e1a439a18380452210620000f59a85f320114da4540c41a4e006a0d81b61b0500dc108124090e01ccc391443018800014, 0x7a0736501a0da0700003d66b15009b67b050324099008a4943dd590394d00395850217c31671055974278759521d8d41879e61a4c96a7381ba4c64f50ee1e142a490f20700000ddb01e40000d6f01e00000d0ee1dc006e7, 0xda567308060372601502f0628609d9d89520180001c8ea05f2a026035b2809b67b041883b8790f406f38ec40628609287b3b0e8e5487c0000209c87a0000203c879001a47301548d01e400008cc01dc000082ac18800335, 0x400f69a05b0ea73cc38733a4606d58070f8a043f0000110743e00001016c2d8000103283c80007804db3d820da0f4310770f33700dc7702f9c7626540620989287b430e8cec4a9038001b3d820391d7650170359501307c, 0x200c66511c0001ea810be2300000117e22c000790d806b2a08200e76c23ba31081068750f0b01780e8859b92a41e8860be2280000d25c2180007751a2140000257e2100000e1082080003c00c04db3e710559763bcdc, 0x1140000083f07e000c801a10a1569a0770f21b03b4a73a4860c39d808c2401f01f0f024c4082712a84c34cff380264274461e81c59b896001acc2704e000051f5095000035bc893000009fb0900000394008f0000082a855, 0xe60f80001882a268000790d9118e001536887c4a8980000380a815000020758960000204909200006a1a8790d8640229250f75644508b2d62326e07711c217385340aa23c4b21f0e6254e913b430f68c383f08c24c1f027, 0x1367004f8001161e43609307e1a4e009b3691904e85a13c0000a37c13a0029a04c1304844d80001a3344c0000ee1e43609212c2609da3607cf69b703f07c0003b93b1344a81f0468c86d0c5d3407c0014f03ea6809cda21f, 0x1a3804f8000059004f000004035f2899000034013f10e20010c6701161e43609e09a27cda0a104e2884a81f04884db68699fe7004c84e88c3d038b3709a00006be7144001ba0a1142000da081140284000146f628000015, 0x4b80270000ee5ac3e67007c5d82689a07c0000417309a0003b87cce05ac4608b0f21b00d5590220f83b4a73a4860268711322784f89b0fe23cdb0a013a09c0f89588c84c144ff84c138a20f466e0f8000a80fe1fc00002, 0x148241b68930600c00000d8a02900001c0f21b00d03c00c04db3d8286a22a3b83eca8138088823b611dd188408343a878580bc074476d310c240450000ee04db3d822ec1349284509d8cd9c89b09c0000681896426c00008, 0x600001e006026d9ec101c0341b03c87e1151536202f9b81dc1804e81c7684284537e29c4d81c000034042ee14e0003bd5906017c5287c0d4114039c053c054230390600000680831029400011ce1b4c4d16bca876dd183f, 0xd81e44408a00032f651a7d960c0450881502a4268300000200168b15200035670da62684d96b24b9501f9cd15026454000010035978a8000009eb09b0000344408800013842845114000041bd10a000046ac09c00004389, 0x1581a04a3eeab957b080ad00000b850ac0000060b8ab0000620c09c00069c356d3ce032db3d8208a248aa3391322a04fd343a41fd0c1b61401b80f8a96da2704a092001c642509c0642984e00001cca054800004fb054000, 0x8c823628a8108e2702088d0000600089c138001931ec138002ac86853cfb803d36a705af00a6c5862711888dabc2340000eb0e2b8001a70d5b4f38011ab232ec11546734d0039b42d71934c0fe0a02a4290691380fc55b6d, 0x7e26446855000070d383c0d59c2c16ca0fdb4c4d8cb114d9c09806061564490ad11a0ff2a0692d6a042805a240154cf0fe3171cc2a8000d51903705a0b4000d386ada79c065888ab2dbdb6850152148570150d3c66b21b4, 0x2400000a5d138000d386ace1b4c4d8cb1115676536d11a1405485215c0543487dac86d140812131370343eea71481618b0abc0480000ddac2340001c34e0f0356d3ce1609b381300db283f0300221541789a2d7950edba3, 0x2d61f3383d815af684d2a438c2bd1ecfe26ec2e738ad000007590af0000093d8ad0000075a892000020940550000f00e1a719622ac136702601b6507e06156435055d882480903fca81a5408509b8168da534138a78c5c73, 0x15a0df2a0823b611dd188408343a878580bc0742f89ada62343e85000c000d38cb115b284596b0f8a043c0b0ce1370280a90a4e4c0a869e321a2b2037092fb8518f30c23d0e753806e00006b7a1600001f892ca81a67f88b, 0x129c398520a40010f93406e14800125ab26d0900370780000a0cc06e000045ee06000004018cb195f6267981e07000008cb00480001cd940181e8779b8018005826ce04c0303c039b283f030023564658120aa1382296c, 0x24b5643d8770600f0291d2430129ba07d07e07f2a08b2d6f6b384860fc7601e00001af983f0003481a03c08b0fa0000581c02595f2a00710476c23ba322221020ca70ab43a878583a49642f01d430e48250680000623f855, 0x3481140e6570241880de710624941e08fa684442a98b4b3564b60ae0171d43d92a0ee0c32a08b2d721b383d8094dd03e85203efb439a434904cc290001441f92185200001805c75b04d9c099a408a0732b8120c406f38831, 0x7e098888840828602ad0ea1e160252590bc075c9035001609b381300c6902281ccae0483101bce20c492d590f60c005c7507823cb6534222154c585207e1a03e88b09424d0c0353a421c4abed14008c1a800b04d9c09806, 0x6202c3407d1161290c1d294e4ec4b0040a40000e012cae05f2a00710476c23ba307e098888840828602ad0ea1e160252590bc075c903c001609b381300c6902281c02595c3101bce20c49287b06a05f2a00710476c23ba3, 0xca81a4459c005c129ba04b03e1f83424800c00006be80d0001f6ca74904ec0204b0011d72a16b117609b39a408a0c492d590f6861ec4f33a59c1f6ca790c6481704b2e81a017000004e3c34000cae048ac81b0540f2ac81c, 0xa4000042a3096000041470780001709b5722081a80005fb1045dc9ca820823d0e1341042f01305c00000b60026000a9053016002c136702601b2b9a40240700584506a1b4ac8e5cc206c1503124a1eeac83c8ea1481f892, 0xfa00015671d940680d87b00001805853cd79aa07053000018298680f6d68298000161a2063530f60001898e2a41a0000060167681781c81c0d41e04b0a5b4c45dc90a79528705e73c04c29800011970298000e226c53e70, 0x30020590b200156c5d0b2000035f90b1000018058530f703046d34dc21f71f02ace20ced583c09628c3a9cf0e674854c1c1161f1ece7015a000013e11520000c699146000076dd12c0000a3dd1240000444411a00004668, 0x66d0370420fe090308360e609c01800004dcc1b0001600fc4c89f0061fc5786e06da5430803000cd01b036000018058530f703046d340559c71f07d12c06c360adab201c6b88b2d613dec8b1ce07003e0991642b40000d, 0xd314d04b6e1cd61ec0300b067030569a70a0dd80183c0962203a88a0b6214e786e0e6108e906115209c3f8240b60000137e0480003ee3e0559c5bb09211ba629a096dc202eac81100e35c4788b09ef64588b00ec1b01fcff, 0xf602c0e0851346a32a08b2d62b640d9530e214000027ae2b4000530559c40363e0fa2369a05b0c20f02587510a228458190b600004673114003382b90bf950d40850000ab3882e00ef655c86100014f38e3e0541f44908d, 0x1680f00000258e2d00000810a214001bd546a99c108500002010821000018258530540f2d585b0f79c4058333b54d03ae9639e216063531661cc539d2ce02a44d41c2d60f0000028522cc000530540182583cce21d69a5ab, 0x1cc2be948f91120000c39b1720032e8b70683405c48d85e2e0002933382e00000d1fe2dc000027921c800353ce20ab550b51342d81ce540981c81c8000308dc5b00003106c5a8000b614c3de5d00c02c199da07808010885, 0x11613c3b021cba0fc34cff0d67003e0e51701c05caa4490468578ba9e7421248b900000a488ba000039280b9000050044021700000406b0d60003b353ce20a85a87b02a130e93ed0e41cc5c37f0f02241f8b910e0de7faa4, 0xcc07c1b0a00fe0c800094e0c4c8534f80cc59456066001c32608a6001c67758a69f0251140ac128000013bf068000e9011ab222c27876cba2e43c0320802dc1a0aba8e2e8cf832000009f10ba0000342004000023c08d59, 0xf008d590b614c3d82ace2018058333b408010eaa9020c81704f0ec0d04d0b6ca811e870410bc04c19000104ae41a000ce20ab550b5316d4c1087bcba0805a011ab202c1ce7010422c4e04f11273c398321200d0bf980, 0x10180300000561f2398e50721b0e00570cc0000a3f30ae00007220072000180798e60ac00007a691500e0341345ac158493502d6396980380000388b0e34d047d590d2f68359c00720ac158000100ac158000040382b839, 0x721e43303ad702c0380640500d81c8000100606d0660005ac4d6700a3564da08b0cc1f0728393802c038038072000058d712c32c0d86c1262543182706c198000072d626b38534ab26d05ae98056198300d7c2825830000, 0x721a41d0d700a1f0728050001c4349c00ec6d0398703a40e05806e0fe0d80f87e174921141659e6014300afa8e750028000041d0300000559c4e78b526a4c04803a00001cb589ace01469a55936822c0583f092180e7873, 0x3956447953090f6838ee10640cc4f81e06c0000681e03c00001008003ae819800010034d68320000213c01c0000600468900c0000300b3b40cc29e710559743d85b07956408832a6801c4587109e1d80e40c0a25ac4d670, 0xdc39a43ee3e0d28369a3d90361b00e0b1ab223ce004806627c0f03c00022c19039cd41f71f66b02e4a8acec41630343603a2d61b6ac88c1ae1701d000030021e683a000023568390001a506e541174d33882acba71c0301b, 0x381703683c0000141b06941b95045d340740f03105bab20702e06d0740000400dd181700066b02f9a817c0d2d622c19039dc39a69a15309014c1985b13e02c4781e82016c000081c616c0000d01074429800ca822c19039, 0xc00f03588f0c00032a08b0d41b7380797b41ac001591ca01858860001950458170d21881783cab254c2405b0e2690c840d71cd4c1889f2768e802060062000040600c00009413b88c1800000201a36c2d8000d28372a08b, 0x6ee0e80053400b950458360740c4305590e81d81e02506c0000400d005a343b0000059283a000ca822c348052a616c3884e3201801286b0c000047e541161a4180771ae1e9ed16bce12183580001009412800ca822c34a0d, 0x320d80003cab20713e85c0da1d0000600e822c1e0390655643b1a20c0000046c10ec0003b83da6801c0c9a20960e4194680e80029a06000e064d107604a1c71986000022c1e5590ec0943a06000054c2403a07800006802, 0x420c4180006c0140e27d3449a02aa593161804483d0ee5359284e0862240000808610c000050389f4301a206c1d036ed31cb9879207b058224000080580b00000d8b21ec002a60961b43000000b4d01b03f0c01d045807, 0x87a2ac0000100512c5300000472c4480011620ce384408800004002088110004101379a84180038e234388580000172a03f113564088823b611ca984807820dd1841da74384a50f0b01780581d7220740000d8782500000d, 0x1161601e03f0d28342409c02e1c73587dcd5b841908981ae684fa3a00817c460621ae07c1b8a60d88d8e908796d2a0550230080000a3711540000a43a14c000040aa03e0001f8694759ad9a80446c29a540ab03e0100000d, 0xab254c2c03c07e1a50689c02e010f316b0aa0480f871cd59a606c768a8010000173202940fc7603e000040d803e0000583603a22c02d592a61600b844572010d2190073034343530080000e83600b564a980b0885795c88e, 0xc66138c834d0720c41189807a0c03b87a32ee38b589f90c8eb381ce7b51091b1331440100001801037c118001161c42981f0000d80e88b00b564a985809002c0267050220c4d81f064010000020103bc0f80006c07445805, 0x376a84300005006b0606c00001008d360c40001868e08c000020119d40e80001a0234a0050000141b01d1162700201c4fa6882e0550c01b4c581fc66138218040000744583600b564a98480780fc34a0d0b00100f9a4, 0x161c4196e1c7d9ac0e85c02e69d3eecb04a2583abd90dfa58e7ab91521cc38114086000046e604a000046c203a0002e004c6671c2703900b9c00e89b0465da9a0311340974c075d2c73cd406906c1e4034360a010c2d006, 0x22c021620b80180f84b0527bd4e046052000021621160180f84b0161c4196e1c7d9ac0e85c02f4d02186d038110128960ea28dec8920de73d5ce981521cc8a02994c280210290000233e0440014d0021621160180f84b, 0x2e690c80390591d8cb879056e384f85529c12228c0a2980ac0066166a22cb10583ac05c37a590866901cc7632ee385409f3a4120534dc13602c21800cc2cd4458170e207f3587ddc20c805c7615027ce904814c095aa843, 0x53c5382f87c81210c1a07108810c000020103a42200002c10c21800cd39ab35c7681254421800116010b1058053564eb0170561c40fe6b0fbb841900b13e12012c356aa0d0158000080a6ac843cc23959a88b2c41604e1d6, 0x56002ac88b02e1c40fe6bc7db841900b13e1221aec4068f6425800116010b1058053564eb01708662cf305fce012c3881fcd78f83eee106402c4f84804b0d5ecec40860031984e13012c0008b0085882c09c05205c231ce, 0x2c4188180430e207c25e3e1af9c44b0300001dc1e804053564eb08b02e588d21c73200e63b19771c27c244dc0166381a84300001014d593ac22c0b9620b00ac2183d0c40c03b84b3486401cc7632ee384f8489b802cc7035, 0x5205c0583581a1a1a98320005840f8b104a0000432c03e0001800405356415d340de588459d613205c3881fcd78f83ee6acd3b841900b13e1201284bce21843a89666a1923b0032d7ae0590030000ae9a004053564eb08b, 0x13e7483fa1836c280370910501a43821304a00045803c6613812832072640e39a406001014d593ac05cb10e586c1ab382811360d606b8e13e1201f4dc0600001800405356415d340dfb101787506a00045803072640e39a4, 0x560c0190350000235c8320000375b8300000375b02b0000232f02900000c02162ab276ceb09904a0000216202e22c14d593ac0ae9a00338e0e418025d880bc1a035135984220030018cc27025072640e39a4133035c70a8, 0x76881c2f013da60d40216238e0b03e81f0cc1a392094022e8c1c800007950021624820bc1aed3b920ba87246032179cf53402617c330760580d40002f483b122a003ca80fc021620740940307103b9a5ecc68ce00a4e6899, 0x520000400d70e080000350079501f8042c5b4ee4d0e0bce7a8781340eed0470391561ec20029ab2044411d603e2e1c966a04019c8b01f000008068650400003e81f0cc2cc3404566a08010a1503e00001dc9a1d951cf50f, 0x85880e8200ec1d038e69cd61701a8093de0582300a53853814c680200e41343509a08c048000282001c8000520e4148000116c81c8000116c4148000116b80b00002c0240480002c0580001605205800029b780a400354, 0xca80fc0216203e0e81280603a024e68990560c01900900000f2a03f03e094030042c4074100760e81c770e6b0b96ac1a85fce022804c1c01426826ba60201b404800010e3408000d965d8130a901400001e5407e07c12806, 0x2c202a8705e00db4dcf50f02681c2f8620215644102e3ac2684a67131c00c00006da602472803ca8010b163e0154382f39e02617c310cbccc0400d810000023490100000271f0042c40943880600c0000080205a02800003, 0x36000050090ee0f6ac87a2c475808071132690edc7602e058006d3116250ed81000000c0500a0000233c00a00000c048090000232d80900000c030060000221c80600000c02004000020c8804000010b1003ca802472e3e, 0x46000018060095671f01603671c3895309e58865823044241ed03f0f00941180001a4881280001a088110000060240200601676c0b81d03f4d03583f39ae44498630460000420503e0000448a03a00005961c7c1a04d834, 0x361f8300000280483f2c38f8659c7043aa822c762c4069c88291221240a82e000061ca02d00002804961c7c32cc7021d551d80d0260521302482b000020bf02900002b1f0160175640d9c70e2588a98231040d00bc0c, 0x9b01241400000225c0080001017412000022e8ced81013208c000092c38f8658e50235641e87702c02c11ed31177272a00710476c23ba3a1c1041f85e0260af622411900b4174102c42a022e330600e0140150482803f816, 0x5005c458560e227815c766734d05188f8c8f6b4c03f0920f016c750de0a0000188160b4000023ae0ac00006008028048032c232c72811ab3950039db08e03dd18411482ee75653c7008cb11530ad2601200104ca78396fe, 0x2c20581401b38e114b15592a60932e834d89150658e502e22e3b01fa6830447bda05c00002009068904b0e3e1ca02c0ded31177243565408f43820e330bc04c22c102c406c0000900801805034d891500b161c7c32c72d59, 0xe208ed8477461041f821d542105250eca61781b8130920a41681a0df2042403c2a6e440800b0200000200300c058b0e3e1975652082803671c229622a60901765400e76f550a405394c248370360000180a01201920e3e, 0xaca043512a018054348491830c66c14e0200000180a0120100d8162c38f8658e5ab39c72e9c702005c4581a2c454c1240c03a02c0fc98182a043486a01802c00002018030000020a80680000400601805009ce2046ace54, 0x460fc420a417743e751622a743b29e3804817809b920350363b80104ca78396fe9b01240580000c5871f0cb1ca444254d84305380d0370340015bab822e06800009014010b0e3e03602c34016196396ac8171170340902b, 0x5420b2a03f08e10408ba33b62128705e026e485d80f9d58e0310a4ca65871f02f0d008eacedb00209839218dfc284409b404e2740080000c0100180a0125871f0cb1ca046ac81603602c34010ca801c411db08e03dd1841, 0x3693341f859127590ee8a212a84c0080001cdac080000060280480400c5871f00b05e0a83406219639408d59ca801c411db08ee8c2082310943cb1153a1c0902f01300303488cd853d21b69886120004000030120100300b, 0x222c58e3304005eacc0dcd616c4f07802a144251b44300303f025018001099fa0e60300000400c0045892a05e0d1ec80b0000240500300801aac8e5c7c584058620540bc3400102e22e0682b0aca043500c15c05408069, 0x1f564b10513801a00800e0f53340b1c101c000068be02c0000762b01c0005584002a000018060082c41109904b30848014000050041230180000200601402400d5902e22c5880b81a033358690b602c0000a0120180203f, 0x180500900202ced8117479501f88208e10716d0e0bc04dc9014da601c1600c34e038228106b410206877cc2a78091119b00380000d88e040000090140100080b3b6045d1e5407e20823841c5b4382f01372405369cea, 0x180b3168bba1f3aa876380bc04dc9014da60543be61cd22904400eca64a8d382f024700228101e23c88bd273b8910ce80b0000200c4b102400003004014004058070580332a55901c15c9099e317025ad02608a130da00e, 0x1202802006ab200405e71055974e38b812425a9a00711e05c45820162228d385b3819af708338ec0799a89901827c519300fe2545009d04e004000020760300000400c00c0480102356405e5400e208ed84701ee8c2083f, 0xdc223449534d3002c4500f2604d455e7001e0000080e00e010035340402c42e1a71473604a8730842804e82701e0000080c0060701200e0000040180c018000041fd0180000088b03202c0000100601c03800011a6803800, 0xcba1c4d10110422163b81100001c0081101c00c060101ca71c0787114f9c0df92534432c15671a6830418e5415ba600bd9505207536811000006d58110000100300101e71c5c5340162c4389bf020000031c7cba0ab38e3e, 0xe00407809019b4c45dc90179510ed0ea681a9cf1a7a1e81c5265306e538b34d82229a20700b00003c0080c006020040000119e80400000201ce380f020394b0811da60485384501e0000680858804800001018024079c7, 0x8d200d0040000080b00e03c080520e24940680001e0240080c01601c0800481c494010716720080000d004b240100002001c0580601c02000a7d4d068a6c07129c0b218e66022000058010b8040000040060180400e, 0x802c5880c00002b1980a0000240680a000010058060100400700700403c05009cd78f84412a34ef6460e5402eae606809000010030080200380380f01203000802cd78f84412a34e248a71669b10393400200004401002, 0xd3001c0000a00200805809062004000030080280381088c00c0001100794c0180001e04405806010f680880000b9c00880001402c0200100a0140000d00401c0600e0200206080f00003000e66018000060cb01a00005006, 0xc008020700040000f0d20080000901801c008020020000c3970040000080a39e0040000700a0040100801e01802036002000068020180405180200002405042012000015340140000380801c0340643101200000802]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8
private def subTree_s : CTree := (.leaf 11 11 2047 63 4764 85 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
