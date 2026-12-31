import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6],[6,1,2,3,4,5,0],[6,2,1,4,3,5,0]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 64160) = true := by decide
private def ptags_0 : List Nat := [0x556630003a0630002e0630002b063, 0x78663000746630006c66300056663, 0x49a71000518710005d6710005d4710, 0x4dc7100049c710005da710004da710, 0x4a0710005de7100059e710004de710, 0x5e27100056071000520710004e0710, 0x5a671000526710005a471000564710, 0x5d6810005d4810005aa71000568710, 0x49e810005dc810005da810005d8810, 0x4e0810004a0810005de810004de810, 0x526810005a481000564810005e2810, 0x496910005d491000568810005a6810, 0x5da9100049a910004d8910005d6910, 0x5dc9100051c910004dc9100049c910, 0x4e0910004a0910005de910004de910, 0x564910005e29100056091000520910, 0x568910005a691000526910005a4910, 0x564a1000558a10004d8a10005d6a10, 0x568a10005a6a1000526a10005a4a10, 0x526b1000564b10005dcb10005dab10, 0x4e0c10004a0c1000568b10005a6b10, 0x568c10005a6c10005a4c1000560c10, 0x5a6d10004e0d10004a0d10005ded10, 0x5a6e10005a4e10004a0e1000568d10, 0x56501000568f10005a6f10005a4f10, 0x569010005a701000527010005a5010, 0x494618005ab410005a9310005ab210, 0x4d661800496618005d4618004d4618, 0x49e6180051c6180049c618005da618, 0x5e2618004e0618004a0618004de618, 0x5a661800526618005a461800564618, 0x4d8818005d6818005d481800568618, 0x5da818004da818005d881800558818, 0x5dc8180051c8180049c8180041c818, 0x4a0818005de818004de8180049e818, 0x564818005e281800520818004e0818, 0x568818005a681800526818005a4818, 0x498918005d6918005d491800494918, 0x55c9180051c9180049c918005da918, 0x5a091800520918004a0918005de918, 0x526918005a491800564918005e2918, 0x5aa918005a891800568918005a6918, 0x5d8a1800558a1800498a18005d6a18, 0x5a6a1800526a18005a4a1800564a18, 0x5dcb180051cb18005dab1800568a18, 0x4dec1800568b18005a6b1800526b18, 0x5ded1800568c18005a4c1800564c18, 0x568d18005a6d1800526d1800564d18, 0x4e0e18005dee180055ee18004dee18, 0x568e1800526e18005a4e1800564e18, 0x5a6f1800526f18005a4f1800564f18, 0x527018005a50180056501800568f18, 0x5a9318005ab21800569018005a7018, 0x4d452000454520002d4520005ab418, 0x45a52000458520004d652000496520, 0x49c5200045c520004da5200049a520, 0x460520004de5200045e520004dc520, 0x526520005a452000564520005e2520, 0x4947200045472000568520005a6520, 0x4d67200049672000396720004d4720, 0x3da720004587200055672000516720, 0x49c7200045c7200051a720004da720, 0x460720004de7200049e7200045e720, 0x526720005a472000564720005e2720, 0x4d49200049492000568720005a6720, 0x516920004d69200049692000514920, 0x51a920004da9200049a92000556920, 0x5e292000460920004de9200045c920, 0x5a692000526920005a492000564920, 0x496a20005aa920005a892000568920, 0x5a4a2000564a2000458a20004d6a20, 0x564b2000568a20005a6a2000526a20, 0x45ec2000568b20005a6b2000526b20, 0x526c20005a4c2000564c2000460c20, 0x564d20004e0d20004a0d2000568c20, 0x45ee2000568d20005a6d2000526d20, 0x526e20005a4e2000564e2000460e20, 0x56502000568f20005a6f20005a4f20, 0x5ab22000569020005a702000527020, 0x49462800454628005ab420005a9320, 0x4d66280049662800554628004d4628, 0x49a6280045a6280045862800556628, 0x4de6280045e6280045c628004da628, 0x5a462800564628005e262800460628, 0x5aa62800568628005a662800526628, 0x49682800396828004d482800494828, 0x4da8280049a82800498828004d6828, 0x49c8280045c828003dc8280059a828, 0x460828004de8280049e828004dc828, 0x564828005e2828004e0828004a0828, 0x568828005a682800526828005a4828, 0x458a2800556a28004d6a2800496a28, 0x564a28005e2a28004d8a2800498a28, 0x568a28005a6a2800526a28005a4a28, 0x526b2800564b28004dcb280049cb28, 0x45ed28005a4c2800460c280045ec28, 0x4e0d28004a0d2800460d280051ed28, 0x45ee28005a6d28005a4d28005e2d28, 0x4a0e2800460e28004dee280049ee28, 0x5a6e2800526e28005a4e28005e2e28, 0x526f28005a4f2800564f28005e2f28, 0x5a702800527028005a502800565028, 0x5ab428005a9328005ab22800569028, 0x556730005167300039673000454730, 0x45c7300055a7300051a73000458730, 0x59e7300055e7300051e7300045e730, 0x5a473000564730005e273000460730, 0x496a3000568730005a673000526730, 0x458a30005d6a3000556a30004d6a30, 0x526a30005a4a3000564a30005e2a30, 0x564b30005e2b3000568a30005a6a30, 0x45ec3000568b30005a6b3000526b30, 0x5a4c3000564c30005e2c3000460c30, 0x4ded300045ed3000568c30005a6c30, 0x5a6d30005e2d30004e0d30004a0d30, 0x4a0e3000460e300045ee3000568d30, 0x526e30005a4e3000564e30005e2e30, 0x5a6f3000526f30005a4f30005e2f30, 0x5a503000565030005e303000568f30, 0x5ab23000569030005a703000527030, 0x458a38005d6a38005ab430005a9330, 0x5dab38005a6a38005a4a38005e2a38, 0x460c380045ec38005dcb38004dcb38, 0x5e2d3800460d3800568c38005e2c38, 0x568d38005a6d3800526d3800564d38, 0x460e38005dee380045ee38005aad38, 0x5a4e3800564e38005e2e38004a0e38, 0x5a8f38005e2f3800568e3800526e38, 0x5a9338005ab238005a5038005e3038, 0x5d8a40004d8a40005d6a40005ab438, 0x5a6a4000526a4000564a40005e2a40, 0x526b40005e2b40005dcb40005dab40, 0x5e2c40004e0c40004a0c400049ec40, 0x4a0d40005ded40004ded4000564c40, 0x5dee400049ee4000564d40005e2d40, 0x5e2f40005e2e40004a0e4000460e40, 0x52704000565040005e304000564f40, 0x5d6a48005ab440005ab240005a7040, 0x5a4a4800564a48005e2a48004d8a48, 0x5dcb48004dcb48005dab4800526a48, 0x5e2c4800460c480045ec48005e2b48, 0x45ee48005e2d4800460d480045ed48, 0x5e2f48005e2e48004a0e4800460e48, 0x5a504800565048005e3048005aaf48, 0x5ab448005a9348005ab24800527048, 0x526b50005a4b5000564b50005e2b50, 0x564c50005e2c5000568b50005a6b50, 0x568c50005a6c5000526c50005a4c50, 0x5e2d58005ab450005a9350005ab250, 0x5a6d5800526d58005a4d5800564d58, 0x5a4e5800564e58005e2e5800568d58, 0x5ab25800568e58005a6e5800526e58, 0x564f60005e2f60005ab458005a9358, 0x568f60005a6f6000526f60005a4f60, 0x527060005a506000565060005e3060, 0x5a9360005ab26000569060005a7060, 0x5a4f6800564f68005e2f68005ab460, 0x5e306800568f68005a6f6800526f68, 0x5a706800527068005a506800565068, 0x5ab468005a9368005ab26800569068, 0x526f70005a4f7000564f70005e2f70, 0x565070005e307000568f70005a6f70, 0x569070005a707000527070005a5070, 0x5ab278005ab470005a9370005ab270, 0x5a9380005ab280005ab478005a9378, 0xa9062010a10620108906201005ab480, 0x9146201089462010b9062010b106201, 0x9c462010b1462010a9462010a146201, 0x91882010b4462010ac462010a446201, 0xb9882010b1882010a9882010a188201, 0xb44a2010ac4a2010a44a2010944a201, 0xbd8a2010bd4a2010bd0a20109c8a201, 0xa48c2010b44c2010ac4c2010a44c201, 0xace22010a4a220109ca22010bd0c201, 0xbd483010bd083010bc883010bd24201, 0xa1ca301099ca301091ca3010bd88301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xbd4a3010bd0a3010bc8a3010a48a301, 0xb44e3010ac4e3010a44e3010bd8a301, 0x9ca23010bd8e3010bd4e3010bd0e301, 0xbd243010bce43010ace23010a4a2301, 0xa20c40109a0c4010920c4010bd66301, 0xbc8c4010ba0c4010b20c4010aa0c401, 0xbd8c4010bd4c4010bd0c4010bccc401, 0xbd104010acd04010a49040109c90401, 0xbce44010ace24010bd904010bd50401, 0x924e50108a4e5010bd664010bd24401, 0xb24e5010aa4e5010a24e50109a4e501, 0xbd0e5010bc8e5010a48e5010ba4e501, 0xac525010a4525010bd8e5010bd4e501, 0xacd25010bc925010a49250109c92501, 0x9ca25010bd925010bd525010bd12501, 0xbd245010bce45010ace25010a4a2501, 0x9a506010925060108a506010bd66501, 0xba506010b2506010aa506010a250601, 0xa49060109c906010b4506010ac50601, 0xbd906010bd506010bd106010acd0601, 0xbcd26010acd26010a49260109c92601, 0x9ca26010bd926010bd526010bd12601, 0xbd246010bce46010ace26010a4a2601, 0x9a507010925070108a507010bd66601, 0xba507010b2507010aa507010a250701, 0xbd107010acd07010a49070109c90701, 0xb4527010a4527010bd907010bd50701, 0xbd527010acd27010a49270109c92701, 0xace27010a4a270109ca27010bd92701, 0xac528010bd667010bd247010bce4701, 0x9ca28010acd280109c928010b452801, 0xbd248010bce48010ace28010a4a2801, 0xace29010a4a290109ca29010bd66801, 0x7a883110bd669010bd249010bce4901, 0x6b08311082c831107ac831108288311, 0x7a8a31106a8a311083c831107348311, 0x7354311083ca311082ca3110828a311, 0x8b9a31108bd6311083d431108b54311, 0x7acc4110828c41107a8c4110728c411, 0x83cc4110734c41106b0c411082cc411, 0xb414411083d44110ab944110a394411, 0xa39a4110ab584110a358411083d6411, 0x83d45110b3945110ab945110ab54511, 0xb3d45110abd45110a3d4511093d4511, 0xb3165110b4145110ac145110a414511, 0xa4165110b3d65110a3d6511083d6511, 0xab9a5110ab585110b4165110ac16511, 0xab946110a3946110b41e5110a41e511, 0xabd46110a3d4611093d4611083d4611, 0xb4146110ac146110a4146110b3d4611, 0x93d6611083d66110b3166110ab16611, 0xa4166110b3d66110abd66110a3d6611, 0x941e6110a3586110b4166110ac16611, 0xb3544190b41e6110ac1e6110a41e611, 0xa3d4419093d4419083d44190ab94419, 0xac144190a4144190b3d44190abd4419, 0x83d64190b3164190ab164190b414419, 0xa4164190b3d64190abd64190a3d6419, 0xb3584190ab584190b4164190ac16419, 0x941e4190b39a4190ab9a4190b398419, 0xb41e4190ac1e4190a41e41909c1e419, 0x62ce5190828e51907a8e5190728e519, 0x7354519083ce5190730e51907ace519, 0xa4145190b3d4519083d45190b354519, 0xb3d6519083d65190b4145190ac14519, 0xb358519073585190b4165190a416519, 0xa39471909394719073547190b398519, 0x9bd4719093d4719083d47190ab94719, 0xac1471909c147190abd47190a3d4719, 0x73587190abd6719083d67190a316719, 0xb3987190a3987190b35871909358719, 0xac1e71909c1e7190941e7190b39a719, 0x62d06210829062107a9062107290621, 0x735062107310621082d062107ad0621, 0x83d6621083d462107354621083d0621, 0xa3948210b3548210bc1e6210bb98621, 0xabd48210a3d4821083d48210b394821, 0xb4148210ac148210a4148210b3d4821, 0xa4168210b3d6821083d68210b316821, 0xb3988210b3588210b4168210ac16821, 0x729272906a927290ac1e8210a41e821, 0x7ad2729062d27290829272907a92729, 0x83d2729073527290731272906b12729, 0xb3d4729083d47290b3947290a394729, 0xb3167290bc147290b4147290a414729, 0xb4167290abd67290a3d6729083d6729, 0xb41e7290bb987290b39872907358729, 0xab949290a3949290ab5492907354929, 0xb3d49290abd4929083d49290b394929, 0xab169290b4149290ac149290a414929, 0xb3d69290a3d6929083d69290b316929, 0xb3989290ab589290b4169290a416929, 0x729283106a928310a41e9290ab9a929, 0x7ad2831062d28310829283107a92831, 0x73528310731283106b12831082d2831, 0xa3d4831083d48310b354831083d2831, 0xb4148310a4148310b3d48310abd4831, 0xb4168310ac168310a4168310b3d6831, 0x9c1e8310b39883109b9883109398831, 0xab949310a394931093949310b41e831, 0xa3d493109bd4931093d4931083d4931, 0xac149310a41493109c149310abd4931, 0x9b9893107358931083d69310a316931, 0xac1e9310a41e93109c1e9310ab9a931, 0x829283907a928390729283906a92839, 0x73528390731283906b1283907ad2839, 0x9414839083d48390b3948390a394839, 0xa3168390b4148390ac148390a414839, 0x93988390b4168390a416839083d6839, 0x73549390b41e8390a41e8390b398839, 0x9b94939093949390b35493909354939, 0x9c1493909bd4939093d4939083d4939, 0x73589390a416939093d69390ac14939, 0x9b989390939893909b5893909358939, 0xb39a93909b9a9390939a9390b398939, 0x83d49410b3949410ab9494107354941, 0xb3d69410b3169410b4149410a414941, 0x3a1820a41e941073589410b416941, 0x5a182000521820004a18200042182, 0x5b982000539820004b98200062182, 0x5ca020004c2020004c18200063982, 0x4b282000432820003b2820006da02, 0x6b282000632820005b28200053282, 0x4c28200063a820005ba8200053a82, 0x4c3820006e3020006d30200054282, 0x5390a0006cc020005cb8200054382, 0x6e10a0006d90a0006390a0005b90a, 0x5328a0004b28a0004328a0003b28a, 0x4ba8a0006b28a0006328a0005b28a, 0x4c28a00063a8a0005ba8a00053a8a, 0x6cc0a0005cb8a0005438a0004c38a, 0x421920003a1920006dc8a0006d40a, 0x621920005a192000521920004a192, 0x639920005b992000539920006a192, 0x4c2120006e1920005c9920004c192, 0x6e2120006da120006d2120006c212, 0x6cc120005cb92000543920004c392, 0x4ba1a00043a1a0006dc920006d412, 0x4c21a00063a1a0005ba1a00053a1a, 0x5439a0004c39a0006e21a0006c21a, 0x6dc9a0006d41a0006cc1a0005cb9a, 0x6dca20006d4220006cc220005cba2, 0x6db2a0006d32a0006cb2a0004c32a, 0x5cbaa000543aa0004c3aa0006e32a, 0x6cc320006dcaa0006d42a0006cc2a, 0xc000000040006dcb20006d432, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0x134000001240000011c00000114, 0x1640000014c000001440000013c, 0x1a4000001940000017c00000174, 0x1dc000001d4000001c4000001ac, 0x3340000022400000204000001f4, 0x5740000056c0000056400000554, 0x5bc000005a40000059c00000594, 0x89400000774000005e4000005d4, 0xabc00000ab4000009940000089c, 0xbb400000aec00000adc00000ac4, 0xc0400000bec00000bd400000bc4, 0xce400000cd400000c2c00000c1c, 0xd1400000d0c00000cfc00000cec, 0xd7c00000d6400000d4400000d2c, 0xdec00000de400000dd400000d84, 0xf1c00000f0c00000efc00000ef4, 0xf8400000f6400000f4c00000f34, 0xffc00000ff400000fa400000f9c, 0x10340000102c0000102400001014, 0x105c000010540000104c00001044, 0x10840000107c0000107400001064, 0x1124000011140000110c00001104, 0x11440000113c000011340000112c, 0x1214000011640000115c00001154, 0x1344000013340000132c00001324, 0x156c00001554000013540000134c, 0x15c4000015ac000015940000157c, 0x1614000015f4000015dc000015d4, 0x17740000176c000017640000161c, 0x17b40000179c000017840000177c, 0x188c0000187c00001874000017c4, 0x199c0000198c000018a40000189c, 0x19b4000019ac]
private def c_0_0 : List Nat := [0x89913b4468259e9c80052c3968650da1d43ca75105b659e9dd3ca234e991537a72c8800533a1d65ecc2ab554ac559153b3400285d28b320014b50ca500014b50da1600285d2852ca58005970d2adecc0000d41ad5c597, 0xf566c00303600c89622d21a74ec0029655ac0d800e55b54e9742ea2794e80029655ac2d6d3036003949e9145d2be48953a000c0d80322a72d1556aad000ab449ac45a434d56800a2aa8c16aad5701a556800684d14b3b45, 0x3c2c01818e55b659d91515b2ea855b869544251a0b09120af96259e1481057cd9f00006815b27b3c0009f13c5d3674001e03c4c82ce000a74c0d80322a2b66d51d9756eac4349e256566c0053a606c019153b1a81f168b1c, 0x5a234d5106b54f6843e31f63853ad100052cc8a8a8d4542b4469aa20d6395742e927aa9ed087c5b8c70a72dc000a655387ab4200172ae627c4f174da0000a5a9d303600396ce3215bf676cfa99a761f2cf80052d4eace321, 0x228002ce3213c2b796c91522a0018532122a78584915000c35589e261a0014b30060639556da02cec8a9d8d45a2b72d113c5b2b9c9eb0e29cb78f130b1464517c914000c38f007c638c38002e75d4395738006454546a2a1, 0x552ab2955320d365e95aaba594b556ab1a5d4c697d30552000a8953642ab40030360166ca759f68a4508a00052d4e956b03600c8a8a8e5b4059c8a2a3b2ea855b869544ae18694eb3845585321124afd621ae144c9d7c843, 0x35e6ad6031f2a2c0000326582910a9afa6000006a0d55a4be40029668ac8a8a8e5b2ea855b869544ae016ac45b56756cae70fa4f56f2c4001456cbab70d2a8950914b38455850922d4299682fa144b1000296228c069499b, 0x56c294892ec600c7cd5ac12a6b017d01b088ccd73800228545602fa35e6b42233360000191515588a8d7cad11a6b498007a0f8c7d6200052cc8a8aac4546d157cad11a6b48498e5228a9ecead95ce4f574ade61644976300, 0x5cec0151d97542adc4a341120af96859e0341056119b5f4c0c3d9525bcb808b2c4000c7d90add3c03a570303000be469ad16000014b2c4a723956d967645455692a2b30a8d7cadcb44a849e02e5ceb7da093db380a96f30b, 0x57cbced0d9866e0618700022866d871ae358bb15f1115dec2902890654ca4b530e000b09780a81a6bbd5f0fe61c0017d2de61a000740ea5d4be800114552b118219b5f6c657fa43484d2d7380052c45072b225b7454b3ac4, 0x1d4be9532981fb67178af3586bd8881ab0355454fb00aa423d8931465a89e99000a615429880052d45e97d1954746ecbd1c56347698000544c0297800640aa562304228aa16f30d1d0ba1752ddb3ab82ce30e53cb047f102, 0x61a0014b2e7228aa562304336442a7d310d43f57aaf3406bd83500052c45154ac4608c355c3203374c83529fa5f43286d0ea1f4407eaf3586bd9019ac6254444786a000c498a32d44ec480029664045154ac460866d5baa5, 0xaab55aabd58ab34c451b0b12224d7086a001539a3347ab41095b53100154847b2f00154165b005960014b11460866ea759853ec340ca03538add782f603a28c7eb2f68c90d8680052c4518219b5d8af9798a31fabc19ba05, 0x596000d79ab66eb9c00114552b118206a55a66d79af65ea80d6580052c45154ac460866d902e761c442a754faa21aacc29f61ab2c7eaf3586bd99d9ac624a9d59b2f1fe4068bb005a4be68cad154346e8e51ea3f482a9d54, 0x5e0c2d4c01e202a7c48b2a6525a83500059645154ac46081a8a8b21b38b816e93d5d2c7d5699b582bbc3cabe1feb09780a855a0014b2cb228aa5623040d454590b1f55a66c7ed36a6eb9d60aef0fa1e568d38220bed7fa42, 0x674cdd791aaa66acecbd98562a78a9acb000a5a95ac40001a98f8e63c2b588b82b55a0016d30bb3a10c20917696d1954917000a58882a900045154ac460866c3515163ec86ce2cb5bab809ed9d5d2ab4d79ab5d8af889079, 0x62400052a435a4b55a3b4a142c38002cb0d44517630d336b9d02b3a66e6a98e31d2a2c34002cb0d4bc98230135e5398eb0d0001a88a1e0356bb15f0795968157399b608c059114ea2aa8959d98596001612f0146b9c0006a, 0xa7400035114a6466d823015805399131c63a1f43dad20f60014b2e7584bc1838d3122c39a334962a44189532142b017cd32000bc16106a228d1ca8b1614e1e28aaca5366a8a72f6a640018e31d2a2d1c002d55781f2ceada, 0x5441f43d80035eb4d68af95a60014b06a2294328687868f43980ad3000b4d6a0d435e0014b2cb228c350187b35ec769d19b5ceb097830762c34d218a7122d19a4910a76c55890a10f60028aaa1a5e0769d8000d4c118094e, 0x5d834d8734669244050ad55783507f2bb5d03a15f0000f61a88a29c57c06501acb58a66d611af0f14cd5929c0004528ad2f564b0a9d19b59600182301644b14001145961ed4e2be03280d69ac2336c1180ac5a74c8a99b1d, 0x3cb2d615985f34ee992ca0f4acca71aa5ec078002bea2aa703d86a22881501b3a66ebc8d52b268e0794fab30f4078002960f61a88a50ca1ab14cdabe40a80d9d3373554cd5950e03cab15f00052c4516299b538b9d612f0, 0x1caaf8002961faa700059d1d2ba8aa00003c450cdd3a58b4cc3d954b2f66158a9d5441f43d800a66a8d59b002a8b04aa000a66ac98f5982a4acc3d8002281ed5f51503c66e9d2b263d660a92b303c0015f515536a703d86a, 0x59ebc9790005e545694b225e40003d99a5e4a6d552ab0321115b2f8084285a5af2000b09912f2a4ec040007b334c895f2a3b2f6615ba9e57029965327086bf0aa2da2a054969af200010c20b155a600016d3968ab2800296, 0x556a6d792cf5dcbdc5081d66ad2977a425ee001612f25f0c8a8aaa354365d790000f666a94aab60466d4eac008807577af8000b083d99a602c097919b5e400180d29a54b116107b334c0955aaab2e1114c954538bbc0eb3a, 0x1a986adf1cc3a974b0e0001a8a994f640c3400529558c100007b33466d813010014a6952c4b2eab14c87b334aad8119b2a8a717baf85dcce8222035debdc00205408ced7c000a534a962597532ab03d99a6045514e19b, 0xd4aa16d818b2f66293aaa64543e88511a2423e89a9a592af473abaa28060002961fac496aa9a5783500c2bbb2f6614ea9e1d4a6800312578af0002965b743286b0e53caad9150f60b440cdd1111ec4964d270006bc69b12, 0x574b268907ba160003c2c35eeb24d519aa6ea7982d38336aa54eafe5fa29a89000592af4cd0e760aba074af7000a69912ba0014a54dd2a5eeb115baaa602c12cc018570b087ea9a0000700d3391fa0014b50ca1b6687e9aa, 0xa640028bd19a50002cc2b2b34a86ccd14000ac55907d5640015bd98570a894c29eb3366956d0b0f144d6aa971a8ab400512a5e1e1892d5530a786a0ea53b44c00515a674483c5120014a69b14e354b0e89000a5142ecd078, 0x406be19d5540014495c59756f42e94532a734768f531a3f54c002be538bc47eaa95854818304164e0b4b4b40a620014b515537546a9d54a62c1aaad59aad562abb060014c6ad2b7a620003d99ab360014b51ca720014b51b, 0x55565d5619a556c08aa29954e54981878624b55608d403ab018100052d43286d3a64543e885550f0b6e9588fa234ac00296a754da95d2aa8f51a9bd38645512a188f58ebdd890d45ab4ac002c75eec486a2d5aaa0017aaf6, 0x680e329ab00003db2e2d25ada1d5700165d5b9aaa563f6cdac2aac002cbd98556ac8a71aa60b55169d2b000a5acc2b8b2eadccd87b334540a931c60453a9451ba39474d52f55e881569b270560b587ad30014ea95d29, 0x5841eecdaab594c14cdb30a50b3299539a3d47e98d9e354bd57a10035aa96cf800204401751000016757059e000b0acdb0533765e85b0211ec6d61aa9538cc1980000f6540a930fab40002184167ccf800533b2eac94ed59, 0x686cfaad330598a9ad1b216226a913af55e83f8812e244e002cbab757045c16b4367d67d9c329034b0acdaab594c159819ba50b3299539a3d47e98d9e354bd57a0fe204ba6d180003c1a99c33b354ce0002b8b2eadc8b81c, 0x556c8acf80061a3a9532e20016616550b0f0c496500056f6615c29ba514bd5094ea641f69caa6a3a6a87eaf659766ea9b052a955aabada2d20b513b4067cc3d94d9f5940015c59756e0b6ac2c2b36a7955aca60a66eacb40, 0x5940015bd98570ab68a2cab481a94dd28a5ea86995a6a734768f531a3eab4005a5640c7d531e1b3d6980059c0fab816f59d27abaad280056f6615c599b34b298f9e1b3e3543eaa622e0ac16da36816900029d52e54571305, 0xb0b3c6bb8009549e2ae800954a1d43800955572aed5c0012aac055b0015d6bdd7c59400a60d7fafd304004aaafb3040055b9832aac758f954002adcaa98363ac8245982002bad77af200abd002000981314ce9a6002b4cd3, 0x99d2f16556aad89c65f4c1adc9592e4d8982002bacbc4e32fa69aca98356e675810055dd374c54d0992832814e53c67bcf64b89fe6c4c10015d65e27197d34d654c1ab733ac0d82b0600aae4c44d13153555ea1361143d5d, 0x4b735ebe8009e33de7b2594af35e66a5b9e2002bccc64da9aeaf560a0b58ab1d7c0015753957998ca5535d09af60014a295a14a5400267aef5e400507a0aa42bb8009a698667d5b0015d65e4c19cf2f5384d397d30400575, 0x5949c2734bc9b49be5ecdb4b2964004e79ca9bd65000aeb306adcbe4bf39e72a6f4be002bacc1ab72f96556aad800aae2709cc9bebdd7c97aa0678d6eafb3352fa7e4b33ca6b28d51d3f12f8009af3e12fa579ac97c00255, 0x145156ab7b30ae12fa9d52ea86cfae2642aac3c9e2644b51828e85ae0b585b14086b298c25f00028597d51594002cc2b81aa1f5533213c245c1582db46d012f800aea97d2ccbe9b934eadccf99c9612b4f34b20012fd75, 0x522a4281cbe0015ea5e291a072c5484bd993329254be0015dabc4bd00140a8229097800259ccb86f34e5d4cf4930f8002514a72e61b800454824dac376300011a2143850f98a00047687ce8c405a8002cc29754344e85a97, 0x5a90f943c9c50201a5f0004b28510fa3b939270002593a270a1fc9c0009666cb144c60221f0009549a58a0004b32fabd43e97ab50005699389e0004aaad28dd0c9cb5a89e18a00400e015392546310fa5f1cb0012fa5e4b2, 0xa013f4f49b6002892b8b2eade85a9ba5053a99539a3a6a87eaf458466cce3053380012cd69397306c724b454824dacd99b5304001d147687e1c4da00163904a090009653c2d497c72d1a43e50ea04034c10009653c1cb, 0x9b73d65227f4a128eba80086f2e8dc84b708e10004fa9f6a3a78800a2aa8d50d979ce00272cf59490de52a7f9cd3d27300095539534a7f9cd28d29caf4e89da82d024c73980027a4f942273000b1c92e728009b69fe7acdc, 0x51a6382fb8030c000cd5769d55ec2b97f6fe15c004ea9d29c2bd8009ce1aa98da55bf67abc57800096590cdb9ea1713fce63c2731905759c95da751c54e015dcbd780009bd38ce9aec00278a8d0be74e7e4e351d389c24a5, 0x129652437afc0013c4dc30d36e51a879eb5e2becaf4ed2f2bba8130c0013e508a14a4ebe80086f2e9295780009655c4db9ea9fe7a4e65374a1512a39cf4cacb85ca72add5951da3d47ebc1aa1fab083d99a30c15e724f1, 0xb200029bacc1434e2c2800532a7d51954b36ae982d8400166191b0744e6aec1800a45486c100029d44954d4fb00a8ecc553b020003c5505866aac000086f5e16a4b19652913bcb10012b65b1b530d28e52d7e86e9de5757f, 0x21a434002e954a4b03eaa6b5200276cf951d3bed40003e87c67a5a7000266c84d8aed3a9384e23fc321f08990013f271d769b0a3a711ee176f784c800b1c264420716301c4000d594b5e21bca39487d0603deb4800146cf1, 0x36a35cb851e83f47c7b9a4a6255169ada05a5a5a0520a4348a918bd7bc7c59cb2314440152ae90fa6b55345461e4b04d3ee7965222a00052c3dc7b80052c35c6b8000f666a52cba2ee12db75ab0000d48689a6a36a800296, 0x27f3f2504db4e3361474ed3212a557af159f1503c02f599485388004b363925b6e1ae5c20f8f7348d76908004b33f2504db4e3361474ed9e81eccd2f55873c42fb053212a54f078a2aa6e944e7598ae2cbd321776ae9ca4b, 0xf0a8d5c585aacc14aa2da2d360ecbab7a514ca9cd1ea3f60a918a235555e6ccdb9b164278ce39f86382fa8e9c42ecf75a4b1c8a838899b4e7d19ccf4b5127c8000d4a16a6d5271848b3c000695f0b083d99a53cc14cdd59, 0x52d2a892925000a588d11a00166d8299b5e8bd43d8d59b09bcbfcea9c69c2711fe19107dd98df4de0014b0df1be000aa3035c054981800a2b4f047d2100161a5c4b80015d927cea8a80006ad1255207902ac2b36aaca72f7, 0x681482c724b9b272cdaa09b0548d37cf1b2063a71d76172ec08d1251b707c7b9a47cafb90ebe73b5488d1b0f0f2a98811265d22e400598b46729534f534668c00508a149aa91000954768ed0009548750e80052c36c6d800, 0xaaeadd67d76af73aa718564e164277ca18a92e038899b4e7d19ccf4200036d48b96d43ccd180052c3cc798004b2bc561af81aab0acdb05aaf485652a3b3165d595855374a299539a3d47c0f2b856f4c4aa3035a6b68b482d, 0x4e1642714ef9429bcff0c88a8934799ca76728a5db6a21a4c46fa2a36a824f20340452460431843a35df3c70392724002969544c4988009547b0e50004b34495c01e9b23566daa940ab0acdaab29cbdd82878b0aa8cd5597, 0x3e2ce591900144a9574c240fa6b48689a54cc3c9636c7600cc110db630f2ca40330009646ad12553612cc19c40ab080f2b8b2f42d6655653653acdb052a8b68b482d354ce4802a535ac3eabaaf9e73655bd76af615a754e3, 0x55f478aa51f5b5608b482da462f44cda73e8ce4805a9393362c84f19c73f02fa8e9c527c5d9ee4a1691388330660012ccf40f66694f4a017b63915340606550cdd5940b55d25cfc9b338ebb4d89e2a38c80609db3585dbde, 0x56e724003436806414ca9f0f766c73b055c23a4d18002cea68c80009e22f4a40000f6a34c705f0c02f40007b3345dc25b6e0c0002892a91ab612cc597a16a6e94532a725395c2b733936c0f1a340b3cd612ccb366aaab305, 0x18a268394fc9530fcafc240c0258083599200d0f88004b336d4027e3973dcf6000686d00c81a339366d82d5a5c23a56d2d6336a7557029b30aad5ba27530ae19f5583561f6acb305eb4c0d529cb4a3a4002c259206a90d97, 0xa514ca9cd1da3c6aa8f8fd58760961523b361e57ab0555ea98cd954aaebd25f1025d23f99cb2330d296bc43717b2e651ca49b0934fa24f9d070a4e2143e2f85d98f743a0025c2b8b2eade52c3717b3c82597708228acda78, 0x654c2502aef66639889ae83580003519a606c150e800553448a721d54634c3c2f72200014b53a0f6078352ac53e53a9787858cb0c699aa582a616ad371d43529c2bb220bed7f8a31a60012cd1257053954cb84f165d5bd0b, 0x2543f42492457c7c00094b5e25c8a286eb0acd87b4f0434700f8920f841a0c56b30904a8e0000aa46a9100d4b6d545a56420a4b3aa643abdecf29f584284d61ae3c365e9432366cb795bd32a7347a8fd82a4628985094, 0x17a7d26c24f49b3a24e0fe672400d6aa535c0012ccb857165d5bac230d2961b8bd9e55e25ccd849a93e7421460e2882084b2eeb5954954b3739d4da781fca983eb10128381d98c51352a47c35906808a4849a01e57c300fe, 0x9e63748509a01e40c7640701e000fd80f6cc03c004907c22684d00055365d5bab89709e285a9ba5139e99539a3b478d551f1fab0ec12c2a461eecdaf560aabe9599b2a955d7a2da97c5a416986358c3e52d7886f2e651ca4, 0x52abcd70001ba37a798e0000354ff0c87c22680025958566d6629e60a66eac9aa5eb2861bca45e95e2519f4b2ea74602aba514ca9cd1ea3f48178cd897093e5ca4d9d08d0bbab8096adc3dd31204baac152355e6b87012d, 0xfaa95662ab0f74a299539a3d47e989545c06a97aaf4200c90812eaa4160a9187960e289882f15ef36127a4d9d0850e12349383fa7d4fb268ecc6408789a52a1206006c3f8004a5b1c8a875c7e3f60014b0eb1d6002cb86b, 0x81505c373bb13d4268427d078dd84f00053c28a4942431702a0b87e77627a84d084fa0f1bb26f0012a8c598b0012a8fc1f8000964d1b40686640e4d9b60a66cd72ae0536615c2b767d56aac29eab2cc0c34b84f0a7593a27, 0x67cc9d1387d54b56aacb30556b303dd28a654e68f51fa62551701aa5eabd0812ea200c9089d20b0548c3cb10128b5983af15ee9e25c4a430c3608211d3f72e65184b1d83007f0bd9e2a1ce8a1f4771f0fc26f51f14e1198b, 0x9153780317aa36ae5869509c544cc6506a165a0bd00157a55a71000916b4cd399e9866725c9de96279a564de002b4d6badb5ba75a4500163ac9a45b2874400343680640d19c9b366b98299b53aab814d9853cae15bd58, 0x4b2288c859b60a66cd72ae053662ac9aa5e8bd578ab7556a76c71d149635cdaa094543ae328bd9b13bebb4da9d538e79270109388ff0c87c22f400029b30ae05ecda535364420bd00166c3dcda9b33c41128d31d6aa1229a, 0x97301c760bd0012965d17717a001a1b4032068ce4d9b60a66cd72ae0536614f2b856f5619f32744f566ad330598aae94532a7347a8fd20b0548c3cb070f74c4aa2e0354bc57b89eb1c35d04a2a1d71960395d3f62f44f000, 0xd21ac14ab90d6001a1b4032080d6159b55e0a55c59756e2f59f0bd00080d6159b54c6ad6b298680d0d82aaf5fc66ead0295555654eb300fb4a166310a642529cb3f5c747a8fd2017b6386ba2a1d701c5e8009715e05e904, 0x45508835800686d00c81a339366cd7305336ab814ab7b30a62acaabab4ae2ac33e660a755307da614a299539a3d47e90582a461e5838a20f63a473d315c06a97886b94b6386ba2a1d701c35800686d00c81c9b36bbc5ed98, 0x7802f4003661f00d84f000680d0cc81a339366d8299b35cab814d98570add9f55aab0a7aacb30556b303dd28a654e68f51fa62a7593a270faa94aa2e0354bd57a1025d5482c15230f2c1c512d65e22787006b9b661ac70d7, 0x58566d57b051333950a2349712fa52d782ef0dc25cb99465226c4f249e93407cfb1352a435ce01fc4d04b103766d65b30870680881b49a01e0013c340536ae07012d9e642835cd5268d984f0366b22f64d0220d6000af887, 0xa654e68e9aa1fab083dd5629d66d829545b45a57ad8305b55e8f51fb0548d6199c54a408802a65d4ce5920791d203d8800f000964f64e54689e24e4be01f28cfa00f00096451094a256615c59756ecf9a01021ab42d4d94e, 0x972936cc2b8b2eadc6a8fd5841ecb482d67c9e14dd28a654e68e87d44ea999cda33fac21f08730c037cafbeb8f03cc3000094b6615c4b80965de1bd9b0c00da48424068259ac860001449548d5b096615c59756f42d4dd28, 0xa46288fe8607c27c4300001aaaa6c259857165d5b8fd5841ecaa2da2d20b43eaa6b46c3c814b89b72961b9489b093ebc4a33e83027929ba514ca9cd1da3d47ec1523b0628a79cd5b526b27d89a952180358004b336252d78, 0xa4130652cb886e522bc04b2ee9e2c1523b06abd61cfc0c13ec881f11bc42df08f7020d94820ed80e180004a586f2a67e0d557165d5b8fd5841ecb482d564d003eaa6b46c3d13b399705227929ba514ca9cd1da3d47e90582, 0x1353ec62932220f846f10b3481cdb281006b138afbc0842254078002083b6038730014495c59756435685a9ba514ca9cd1d56e6a87eac20f7606ab14eb36c14aa2da05a5a5a007d54d68d8430f5aebd48122767355e8f51f, 0xa16a6e94532a73474d50fd58453acdb05aae1eec0d562a8b68b482d68147a8fd2098336ec15235eb60d57ac30673950a1c24689e25c4a586e5dc25d782912e651cd81807d12780f0fa1ad13aa667368c812d761ec2174860, 0x4661ac002590f666a6dcf59cc61c2e0579c93c54698e0bee0030000a14a6ca7528a654e68e9aa5e36606a99cafe042c71b50660006ad984f061a51ca5afd2c53dc3701f3ce572814ee9ce83010000966895975643555c2b7, 0xb0548c301869b861c2e58e3a28a9049b50e33d02bcda48b5aeb68039dd3b6b7a8d18a7fab8b5cae60e011c388cc791f048d0d6261194e89d22ec4d37f064c21921d4200a94190004b25c04a97d84c268004aa2fc254004aa, 0x5474c969d395b5474b482d354b5d878f567289cd589e001639049b59b4268002459df3b9468600009646ad125526400f2f70f0a8ecc2b8b2eadd4dd28a654e68e9aa1fab0aab59b60a5516d16905acfac199b5e8abe8f51f, 0xaed3a9385121aa0797b87854765d5bd7b0ad6615c29ba514ca9cd1d3543f56159b60a66d7a099aac15c4f0b91e6685b5b62204a95b51a20ae0000f1545b45a68959813c37ad1aea13c002892b8b365398299b03cc08aa528, 0xa514ca9cd1d3543f56159b60a66d7a4f5064182bf58e45426838899a3d47ec1523aac5516d169b0628816aafb21392bb57b9d45fd384e219015c06834044ce58c2270181f43ccf454ac3c7b1497670cc6f89879603000259, 0x5374a299539a3a6a87eac2aad66d829545b45a4cdaf49ea0c83057eb1c8a83889a13203271cfc9415da6c28e9c42ed281ee93e7c99ca270faa94810f65d42e5d84e8250030000d5a24aa4c801e5ee1e151d9857165d5ba9b, 0xa4130419d0ab30354ce295021638e8a4b4548240689a4de00e630329b89ee77cec50b5dceaa3c4410e408000ad75b522cf493ea2a7656fae75c419000982354ce4d901e030068001ab4495499003cbdc3c2a3b30ae2cbab7, 0x354bc68f51fa413046ad9806604256d0996c1c4c34a394b5fa1ba7795c0400025998274525a2a4120344d2450060c82b806a0203144cdb9de1c40057752215c001d54788821c8320009654d94ea514ca9cd1d354bc68f51f, 0x51b6a13ecffa121c4060004b2a6ca7528a654e68e9aa5e347a8fd20982356cc50a0200cec71d14968a9049b501a26922a6f0060ca8000601936e77a8db513e53ba8ba0d3194181000061abc4a50660014d94ea514ca9cd1d, 0x18a0013cd6e940a205e800ad55b05c800af02653ecad13c0013aa771302640025986f2e13c507964a05319488a93904c0004b30de5c278628a1e2a1489b01c400259983638e8a4b454824da80d1349140183200c0326dcef, 0x570ade1bcb84f06113dcad6ea9d4338984eea4a504c648e92666ccc9a0a092d4fb1bc0013fd789730de5c1489e5361268c54f72b53a899131292502865a89ca7dd055043200027f0e30dd3c508a1427a524a0172a205ecd4, 0x1902628450a18aa4c4f24d9492826c0b95a8a205ea81ae13fa80d7250b5cc3880056f6615c0c84fe1c43dd789725d4cdd9b0930dd3c27b95b4253a8991312925029250cb506f2816db4042d998526dd84c0000f72e4bad98, 0x4f16391520936b0e84c0009548f83880095488808000a296614b8d5a16a6ca7528a654e68e9aa5e2ae15b8fd58566d82d57a3d47e904c15ea04006186067296bf4a30e29f679d094f20300027fb30ae15bd789730dd3c071, 0x1aa3502184114eb55a534614227800598545666cd297a161e06a2d51320012caad56f6615c5144bea5c6a87da16a994dd2829d4ca9cd1da3c6aa8f8fd5e2b0965d9b2a0c157a917aae0ac16b40a400318a1da0201c406a87, 0x17ac746f599a1cab03d95017a0004caa318a3206f000600b48640005661f18e31e3c0314001e23c2c785e800b2e261588990016615c2b755a2615129853d66c4c86a29ec84f0d9f22e2781582dab026000598570b097852f, 0x588c0693b04b303e0000f543a3d80006aaaa3cd870f5000b25643121e60029e0291d80003c08f5b63ac0054e17a382a7d1daa14e6945321d2002a70bda5d4a975d2d1c038000296a583800053317a3780009917a2f4002b3, 0x1d4b20a730460242c003125aa40c002db5503b07b103a684129aa9b1fd61273d98b2eac9510f600059cc829b6256656ad9a18a410000f61f0c887f58457b39ecc59d544a9ad2903000c895e312b3ab4ad10fe000a6e95302, 0xa835089400052d500a400022026152d98556aa971134000a5aa3132000a5a9f92d000442cc2b8594286a7d500303f59702b05ad0c94000a2b4a69b54e64406161af1142440000bdb0842c858006043ac7b2bc62440c6a2bb, 0x25a4d1912c30314de9c0f50340719b0f500057554a1d1ea3d4003200d4c64a431b5e0540ae8002216615c043488d2ca400022026158aa5b3142e8992d0004404c2b156e1e09430c11ecbe9ed43aa34faa212d2644d0a4547, 0x1502a00053c17b43ea3d10a2257c005971ea5740054e1d34a096934000382a70bdaa353ea93222176014e2c311e4a17b5545f0bd19630d2d8c4c96800b36c157a99baae8157a12800042ecb8f52160008809856f6615c128, 0x484d28af8005fcd2ecdac914a40caf8001514a08595d0014568b5181aa0009a53c14f4a054000a782f6a1d992bb5109915fa54ab16259b602aad55302552a7178aba150b017733a1aa29d60b3540629c0001d5f0b059a335, 0x1a85fcc21aa5383d86a00059cb359aa05308000518a56925fc00536589476955392cf4ca9408f2be5f80030c6514485e9aa5894769553929d4c8afd280f05dc0015f5ff66d64305336b1cbb95f000bf97e8a62ee000afa44, 0x1aa0014b51a1aa0009a0a81aa575549771a82a0000d4a662648215f11ea8c628c81a80008216711ea6c820002fc3506a0001a8bc4d529c43abfcc231a5fcd2d86a435fa35000244484d28c20002ce64294a9b11ec48d7903, 0x966729840003ae8a9340004d0758eb00029caf97e1d74487b0eb000378758eb0003548215d2fc0006a9042ba29c8595f000aa54e2be5e25740010425a4d0000de151474820001503569c8a80002a06ad32150000540d5, 0x9d4661385799c52be2a247b109c6c558b3453ea4f58d51163262cf450c6b0d1000a0d310d1a7b95958cd600034541a621a35152b2b19a200157aafd6134600142286a0e6880026d4d757ab04fdac558ccc0004bc9727d187, 0xac6688002754ef41cf20004e72b93c9e0001416832664ef3a25726a984709239d400157ab0505a0d58ab1d640af59a63568528708004db9b929251a5035c002bb57b8a93a8cc4afaf26b0004d3ab733e671879c95dabdce3, 0x9f331abba853e20026cd5d3447b8001a2384750f71a2000782724f13dc002725905133f26357750a78000576af73aabe1d4000688e8cb8359392c84e39f8a392f4e235d296bf57886f2e6519d4347578f04f33c92b53dcc3, 0x9c95da71cea4e07f6711fe44400269d5b995325431fe00132e5e2673fa002c84fc3e932e5e2853f600269a5e99e7d0005694f000ce89f20007b943d694f0745379c23a87c66c4db9b93d67a27a98d5dd3b1ee00091546a89, 0x5f34ed2200047c24c48b43486001975a05f00b99623e0003546f14e4660006f1043547b8001eeab87c943cd9aba888e8a339c964271cfc51d388d74a5af12c6519ae0007baae1f250e888e8cb8aed152754b3af28cc001fb, 0x5a2a6c0eac02a654582a5f202bc1738a55f811192b3205c065a2ab605897c002ed14abc185a0312224d94a5f000b79905a1b3a4f57524d0016757513d5d366d8714e354bd97c0ff67491c001341d6be550a44036cec0d800, 0x1aa3789e151000be5800c80f8a9eceaea27aba523ac103c39c7294e3555509e0005a29356f8e51ca0014b51554365cf12a7546c016952f5360780eac02a654582adc1ca4f073aea4be3940051554365cf12a7546c016952f, 0x1bc41156b0e35566ca72f65f0c9557044084be993317228788b431055e0016c3253c41102131755c000820de1ab66e9d29a354539552ad000bd99daf4408aa80032163e53d4d0002083546f24752e002aa30533697c00104, 0x1bc2684d0001aa4106f58e35453978a2a3a27c91109a5880015d5205760015d0de20947d5d0001bc4105451e5740001702c684ae4001341d74becc2f95a2a85199ee580ce8a8a5f61166d4b82c5eca9ed0a0355eacc000d5, 0x5f0ae592aae6821117d3262285a021000a25662cbaa2018030001341d68ccf72f13086b8039d1b1cbe46452f542b452181b56610992ab9576b111555c134b1c0d800ad29bd631c29de7c5638009b73d6bed01aee9d963000, 0xb374757aa1d354ab4000de1aa412cbaa3600b06cdaf95a34bcd514e554bd89e2475f0a9ed084256cab4172c86843a8b52e92283982100064cb64200443c4c596400064ad042202a64cab4000d51bc41156b0e35566ca72f6, 0x4880659d2ca0003ac9a18435c06d51ce7b3165c062a256e7256482b05ad000d8001bc412cb89854b6615c19caac4096d2ea27ab24001041aa378d514e084bd556af6542aa97c2f9592ce9519c93920019632d2d8b24000a8, 0x541000010460cb38000d5209529668001bcb316600052d525660001aa412a42a0000378991320004d075a333dcbc4c21ae00e746c701b570a82cc2a35f2a8568a435941095dac44555704d2c70360009a0eb57166151ab6, 0x57435698acc0003ac9a1ee466bc40d97e080a8151acc0f6b356101c0360006f33859a0006a8deb02b30000eb576b397c8c85a228c9933d540000488936804c8000eb268aeea1d45264a81662cda97531672b6570102a6b3c, 0xb3ac814cda10f86bd6832f35e0014b2db0d553aa8ae0b3aba89eae91cec114fabc65f45d7cd195a346e8e51ea3f481831125cec2c808ff59eaf0003005f2b4968893122ca5678001d64d0bf040540a8ecbacc56e10000104]
private def c_0_1 : List Nat := [0x442cc2b8b2e3d69786a130c8150aa2b4aa9acf1505840715b81a54b56191abc612ca85311340ab4c003335de44c732e822600088598b2e3d5512a1128249852d0144af0000de2086bcd78005b753aa8abcb38c856f9e1, 0x52819cef2dc5c2000885971316615c4d3ab733cdf051728b70001043cab60001041aa378a42d5000520a7319b4a2998d148000bc4d521d632bfca41480007c963d5c59c000759340d41015dace35f65d69ab70561059e9af, 0xac71269ccf37c145c69d4000250493425fa0012cd965f60028aaa3b3165c4c2b856ea940e02b5845416d11727aba9770002696615c4d399e144df2e1a035dd712e33b0e4975800aee189718000aea42832e20004d2cc2b8, 0x2d0bc193044618c358b1ad618000518a562ac34005a129f6756cb0c000c01222c1608000820d51bc3f9818001ec3f8d52c31fc000822ff602002c71e54548dcf847c5fe000821fa5fc0012cd8e496744885985715dabd9d4, 0xab94042bd06abd686ceaeaaee4d95437782d0200f8fc310fc8d2bba1521b22408c750f1c6d31a000a5a550fc1f800266d89632002808579fec60002db47c6a91f00029c6aaaa31300145697d985f2b45508c86089110259b, 0x9f93e684a8763c000820d51bc5a991da148ec4eceaea27a1e91f0fe3086b8e8afbb1d64ecad5ca02c62bb8575c43309b197a0d402af2833b61a23fd86b0ec658d0d727e558bb16e740fde240a92c6231e3b1a000354820de, 0x939243ac7b23c1960004b21ac358009546a4d48004b2704e0800954704e080052c3e47c8004b27acf58001aa378b51d1308beec7593b2a35c9f9562ec5b9d1b897f42a4229656ac0a013ab66500014a58651729d46a89, 0x642b795407a47c3207f18435c7457dd93b2b2858d29463c3449d28ba133fd49a890af4023f9d90c761d8cb2881062ca51886e90500f8453d63e5f91c1352eee050a90d722e300aa6591c596b696f23685500005009d5b32d, 0x65c002bb57b4ca994001ae63142468b1a9b0c79290b0650cb00031f5bb6849e91e274e8d94000aed5ed35b1a000354820de2bebe56015da5f6609e3085a368523aa16641117e16ab3aba998901b1cce8f2b2327aba473b13, 0xa5f661762c06745457f3151542a8000d51bc412c733a3ca574afaf95814becc2d1b4291eceaea27aba473b134544f0643003086b803007476bfd630aa658a5680857a0c9966c2838fe2b88e25165c2a8005775c43309b3a1, 0x95ea499a0009a692667a490012e0e8d5b99d618fa25c94e970004cb0aeb8a7fcc99946fc2932f6600014ad000d077dcb32f000bb191b3168cd2554b03142c30c20073a3570552c715400191b46692aa5818a15f2b4448d15, 0x1fabdaa987b0d200154b15142bdd8a8001aac898a80068cd2554b31646bb0e8b031434557c8c8a5ea8568d98618b019d1513dcc5526b215bb6843d13d154cc269d5b4b933d9a0b6244a506893a7582a8004d3ab6926654c9, 0x668144df2940ce779ca11600145551d98b2e2615c2b76401043480c6160ac16b400d2001a4aec646cc5a32a9154c568aaa35dd65c4c2b40d2a958b02b5b4c2c8b0aa0001a552b2063b4495c513a16a6d50aa2a60538d5556, 0x4d53a57600040c83a332da0003ac9a2a3b2e26152d9854539c8b4cbaee15d714ffa00a546813b5684580013e56934eadcca9923349ba92770ad00013e98ca4664d035213285b92375cad000134b30ae2cb8989a756d2e4cf, 0x3a2a5680d770aeb8942d06a012014193b5d888e754024d93a58acce240364834990d725e1615a63a0018a9234f333e7acd74909ed47c9f62a0024ecf49e761d2bb1962a000d72ec0af4054aa93a12bb0001aea0d3feaf26e, 0x354b8170000964b8170000965192320004d075aa3b30a884859756e0ad5c3ab7fe2a45a221774f3e82b3504ae8824b4c6780006a8d766a0006f10434acc0000d51bc52d91000268709a4168b2e2615293e56e0ac20984, 0x1c80007593454765c4c4e7b30a895c2b7598b551da2a120b4152aa627c74591330678cfa674cd2462d5243c82dc510be40872acfc22b7516a0006a98b67e00075934660c8951d9756e1046c9067910c054a327750b4b833e, 0x45531d6dad85b4750a82ed1ecad5529c263ac627f8673bca258f2930af4009b8cd16afc99f34521f0299ab462acf9a1d22111b414129636ae2d4000de1aa4fda300052d2a88790f0004107e3450003547233e000a5a550e4, 0xc75a4963810fd8ab34a00035471349000a58710e2000354c431d0003ac9a06a5476615c59756eb30550695a6bb99cce7544262d2b24578c24533485aa610039d154cc842082b616454482d022d57163a3b00cbf980cb0, 0x54a4f9922ed56e0aecc2b898f4058c5770aeb897193950b41a80480506bb111cea8049b18acce060c66c3c9d4f33d66ba7b51f3581800026965c4c2a51d0adc209191b4d29bd00a08a0c20d4991f20edb38300004107c8f9, 0x6c4d964c23291925d09b4b000a94189086f9339ca1436ca000821ca6c40012c9ca3940009a597130a95a5b3523aee83687e88ed2c0028f7ecee83f34b0003546f13f2acf9d47800269570e118400e74563afe960b62cb898, 0x696cf9a290f2630299ab462acfe6333e609608db2b5d2620006f1ce6ca000759349fe15ecb89854abb47455c3852c1154c75b6610039d158e8ed6d598544b4d5b82b616454482d0612c907b2b50d4fc99133069659446bbf, 0x21e4ae0533568c559cfc6815e861aebf30964ac002940ce779c535d0004d075ad054765c4c4e76c8d499808d7a61b45787e88ed2c001349fe15e5822a98eb6cc20073a357163a3b5b4c9176d9756eb4c1589856b6615c3ff, 0x644cc046b3c24236a253c80e04840033e68a43e0517068c558b71a58d08c846c2d06225dab1700004106f1a534a00240c5534a694000eb26877951d9857019d4a2d0b2eadc158989ce74666ccf63361e4ea559ead2d9f345, 0x612240532d069044d1510222d571639d4476bf96d3015d67085aae8060a50339de512c7945a939ff4002b93719a4c510d05242094180001d64d151d9756e0ad859deb30ae033a94ab8709152a2120b404c2a52565c1b2352, 0x56ea94181ee4661a47eaf3672b09660b52000c0000de55a2d4000de3381a4001341d6a8c5559756e1044c2a5b30a895c0699ce610030073a331e5806a56ab316aadb1ecb4ed282b5dca9990b0b672bb59213e2a0b615e115, 0x22d32d1dafeaee15d80900a073613283000136d3b4f520000075934b2eadecc52f0362619006a080a8950da554d678a82c2034ae07eb215aa6bcc21ae00c01ce8ac73a88ed7f30158c0c26c0300004d075aa3b3165c4c2b8, 0x2560000f5a5b4ca9acf1022a04596101a2420008b3236542884a30a22c0004830a144299991160003ac9a59857165d5bd2f0362619006a080a8950da554d678a82c21fa610d71d1642bad6a9af00c01d7eb091480c2ae1f2, 0x54565d50da554d6796989022a2619052f5dca955b9216576395c1505843f56c18435c74590aeb27c6bd6aa2a056b6c03afbb27654f94cb476bf82bae25b53fe64ccaa00a5512123277008b80002d4251a11310002884830a, 0xb0d61d8aa6c63333a749a521cba0731181b2d29bd00a08a0c60dc991f20f1b38f9000744c22fbb1d64eca90723236a4cb4a6f40f21784521cd9c8700035e1a8201092412657406b1b525e1695a34a000759340361a820598, 0x2e1570ea18435cae2979505843f4d7ad500e74563a3b00cbf980ac69b1639152fbb276556dad85b4bace12d35dc06895b31086afc48115262a9490b2614ccac9f02b5515dc2bae25c741a7fd00506a551213b5d91fe014ea, 0x152694000eb26963acc2b8b2eade978986401a8202a25436955359e2a0b087ead835eb55152a83a26117dd93b2acf9a290f814d18b745b490df21883121c00075934b2eadc0d8986401a820598544a86d2aa6b3cc84182d0, 0x642a9acf1de130c8297ad35dca955b921120caec72b82a0b087ead81ecaa16d9d1308beec9d9534aba10c4ce246922259b1288d75e401f152f9ddd33534a000900d9896f2037a18000744c22fbb1d64eca9191b4a3de43ba, 0xa02c796992b035639152d85d670944c7fb0ec654a4ff52740066aa526e77833afbb276556dada5dcafc7b2a87e4c89981a51188605486c15af21c594408ae5491b9415a001dd39e66a860001341d61a82059854565d50da5, 0x512c7949cff8ff402c393719ac64873f215ac89983ab152ee90c335118a3c180001d64d0e8d9756e06c4c3200d4102cc2a25436955359e6420c168170ab8750c21ae5714bca82c21fa6bd6a80758e8ec032fe602b1a6c0f9, 0xb30ae2cbab7a5e06c4c3200d4101512a1b4aa9acf1505843f56c01a3086b8e8b215d6a949f1af5aa8a969aee1ec01803afbb27654182d057e4844812b64ccac8a8a62625c2ae2c73a87091dafe602b1a6c0f9a02a50339de, 0x5a29343d1e163e438000eb26806cd786a080b6cc21ae00e746c7598b2e2615c52f544add50b205ab695152a6b3c541610fd5b00c056d232e157163afe1f20c0002091f23e4000d447687e330f9000aeac10ad0004d075d8e, 0xa741ec0f06a57034ecb87d038b0a97b120f01f4002c153054c752a50fa0014b07ba661e6cbaac53f43a97d0ca1a1e400296a664515897068e54d4f2ab0f21f6872d1a194343c80058aa755107d2e00009a0eb0d410151af9, 0xd4cec3caa3600be560ad161ca6926ac035a1e4000de0d5662cb8985714bd512b7542c803c0fd54cb0acf1500f2000540d55f34768f51f0f14c6d29aa29c3f556ac20f0000350790fb45694d360f0538d52c30f00003cb38, 0x4420009a0eb3a2610d72ce0361a8202db15034c3c97034a34c002f8406ce8d280043abd8b8000b1c06cd786a080b6c6a22a3086b803afe1f234c000d52ce2a0001341d61a82010eb3cb7d51af90f291072b3a63e6ac3e800, 0x224295989120003ac9e8c85f29485811e740954001341d6610d701b0601f4d7aa35f2b446417f00e7456723b00cbf980ac614a28c3504021d6796f8e563e6ac554d89431519622152b40455000970612bb4eab0c99d32cb4, 0x5be6e99ac0867e5ea0b31d68aee9f9330374000820de810bb6cdcbc52332681d5b521328df85272cdf8d49df2f705a56ccd4a45ea4017a0004d075aa35f2a8697b00742e80dd04c7186e8002041fe4494c000600b4967b0b, 0x3686cccd53a0009a0eb54606c872a70d4102cf2ea3086ba808571915dc661363a2b380387d5fcbe568a4d534c39601ad1a64c9858a5b1c6bcbfa2a47601980ac6a0c9966c2859009558c2a1a5eb8a8006827aba54c0e7, 0x5dac90c21ae0fa6bcbf8073a2b391d8065fcc056358e454a9ecf2ea27aba56faa1a5e3d9542db5f764ecad016315dc2bae21984d8eed06a00994344d850b2012a9ba0da1f854b8c890114b308d6aca75d4baaab66fd979ba, 0x5f763ac9d9508a139ac04e0004d075aa1758eb5a7852558000e898435cb380d86a53c5959fc0866aa3d558001bc354a6a9e0012a8a694d0004d0758305463200d90e5f2b44699326162943504049ac00552c1534c39601ad, 0x4776391507d5fc39d800f6550b6c032fbb27655560a91682c9e700e09cda55a81f8cc08c7a3a3748130118008ccf388f335810f11619b86a31187a15e8283d0000d51beb0c0034d6aacd55a8000361a8202a83086b8039d1, 0x5b67457dd8eb276555a81f08ade4c95051c658df904e7b0eeca13357cc3d0000de2086a4270001d64d151d2f3086ba7faf95434003181b0d41008759e5beb45269d90aea9d7513d5d2b014c1af00e745670c81a64c98597f, 0x19034c9930b14ac0160a9a61cb00d6aed54eba89eae91ecaa0e8afbb1d64eca82353a3d0368b0152e25ab0450460009a0eb3086ba802a319006c872f95a234c9930b14a1a82024d600b054d30e5806b576b24b3cb7d752a8, 0x8a4fedc4848098ad9fd2b92e80006a8de2945780001b0d41016f94f60e5a0e898435cb39a315651efec7a1748a4508000de1e83d0004aa39e3d0000eb268a8e9798435d3fd7caa1a0018c0d86a08043acf2df5a2934ec857, 0x19034c9930b14aa69872c035abb5920a329ec1cb41af00e7456717f4776391507d5fca9d7513d60050a0415e2e8e8dd2252370131c49420003ac9a2a35f2b44870c8264c2c51aa70d4102cf2ea27aa86978f65b61b43f0b0, 0x21d679752a723ca8e97af954218d6fad149a7649e8c8550744c22fbb1d64ecac5271361c22b1923300669974726eb038192001670ec9bf7265d0000eb268a8e9798435d3fd7caa1a0018c0d86a08043acf2df5a2934ec857, 0x5f2b45268c86006bd6d8065f763ac9d951a64c98597f1462951523b602b69630aa582c394d14f580c1cd6968648bb4dd2941a24ea84cff634a4c2bcd8a00c7944aab046cb4a1335810578c906d370f10118001d64d035040, 0x4d07586a080b6c3c87d34b662cb8982e14bd512b7542a95790a8242c25682fd1500028450a5273fa80d6352268e8303000006ec70300fa08d6c0230003ac9a1d13086b9670070360c03eafe0d41008759e5beba953aa3, 0x374001312609a273c004d297f5da724c030e6e8000d5208378d514e5e26ecc91920008c507c3d3240006a9041bc6a8a72f1478880eac412840006a9041bc6a8a72f10e276ac722a36a34c698000208261d0d30009658a0aa, 0x5744106a8de1546ba9015d354538ed2435e26e8084c11a61c4e7992284004080009713466826149130251c549b9294e78001aa4106f1aa29cbc4389da1546b8084c11a65093c4b8002a1cc91ba39f302bb4549d52cd33cbc, 0x374002c84f118c4cdd91330012e22a43723d392c84f118c4cdce992000410e88aa35c00c38a87444508001d1ad29bc01d5c0e2708f8cef9b73727acf44f531abba7600600038942b1c795151ff47920438800954804a1000, 0x4106a95d1540416db0e49ac858fadd2ce3512fb053c5684a10e8b3c9e25c2e950e6ea6c8b0abb294e79da00136e7a8bf25c4ce72576af62e893baf39e0005527850f366ae99294b36e7a8bf25c4ce72576af62e893baf, 0xa5f6600f24467480c0caf65485487399a00166c0eb052a4000cd87b334a65539502a4c718152f600be560aa15800740e8001aa410ae8aa49ac858fadd3c5684d5d9e6164f59d17f5d2508dd2789702c143cd9aba73e52a01, 0x79256a7d4f7428cd80020837993b0b4061e99d31f354668002ba20965c5392da40c19692a326428d9e8a70004106a95d33429c858a70003786a904b2e576c22a25a4be5222c027876899201354538cd25fb4291ccd000, 0x4f066cf228140273e52992160980002594c6804000013b52be5e0023c800001291a06008000025212f4e8d7a9650de52a764e93cc0100097094a58ca33b4001634a5afd5e25199b9e676a802774e7418cd8004fa9e6849da, 0x4787fcd1c82556000820074455711e1ff34720952000208356c722a3ca610e89735327c91118d4770214c800208356ae0304787fcc8c095320028450a5269e1302d4ab89867f501ac6a44d1d064c40013928187c984004b8, 0x454610e887a00e888e7a3c3ff286c84f19c73f141d2251d20a744e90d893a2446d43ca90001041aa37ac71e56468a8c21d1a102c0574acac6a91619f247719a3f96043d0206b93f8b4f9c878ae001571558305860008255c, 0xd8d7221083070000f92c56688ed48cc9a06a4141cca8fe6fc2958772cc64342c759800163cc652331256a4858e002ada499892bd48ac70012b25e4cb95e925628001aa4128450a5272bcaed9d5d44f574a62b1cce8f2b23, 0x3a2a901c2c69b73d53b4bc502916772880700028450a5272bcedd98546be56887a5432856655c0700c01c0001aa378824a15272becc2a35f2b443d15d5428f91e1ff50319d22860438a21418c64f319ad44829e60e02e9cd, 0x89820c00569ab89841805d0014228529395e0e2c34ac52240250a8594ea2141cf9a0741940cfc0700006a9041bd4228529395e57551598546be550a3e1fcb4968da1b3aba89eae94c56383f2c048ece94cb052d4794eda2a, 0x1cec4d909db49aaa0e89845f764ecaa2a0f4c2150a3e5263f83f0ae95e0e02eac51060e0000d52083794895d47ca4d114c9a0620eada90b0d61e6531937e14963b960d020c003233e532681a3bab6a423347f9948390f1bf, 0x39a000820de1aaa45919d1308beec7593b2a8a8aea3e52607841cc9a0681aada909946fc2944c72c5944606802eeee568d7494e84570001bc354822a2b30a8d692f95a3684aed9d5d44f574a62b1cce8f2d08a14b009e247, 0x74ca90001041bc3568450a5272bcaeac048f6757513d5d29899d29960b638f2b2303c39d89a4d5508a8e8a3eac6a446613615d57161830b0d61d1e1ff632735eaac72ec1a20496329719df681f2caddd070002083f087c81, 0x6425755423e03c07d03156812388a597d8c41ad6386802f058b2c4c7db1dc1308b0143c0d034e80025cbe42caec155bc2c7000dddb216504cfb5638004b25f4be80030874537cd3ab6a0667cce16c488c3ce4aed5ec5d127, 0xa1476d541d1308beec9d954541e98423e5263fa57a0e9fd2f11e1ff54873563c6704c22d6601759f1209fc091c452db220e000354b288c6aed48712cf0011cde908c598000820de1aaa4e57cbc4787fce6cc3958c20b5313, 0x8d2bcc000de1aaa3e048e2296bc9f68265e40006a8deb1cd91b394b03f025f393f5e4002634af492bb0001041bc354aeac0334c36d0a47b3aba89eae94c45fc0f0e7626c84d5b3a532c14518a566240599044b1c79591d08, 0x5e400256cc4490c54001043ff638f29d1308beec9d955e45944631269a5f06d15908b3398a34f0debc8000de1aadf8b74091c452df4b6004cc50001041bc354ffb7e0140c579c1c8180987e1a91c452db231200002810031, 0x12f06632c000bb129291198f558e0002083786ada12bb6757513d5d298ac71e564691c73b135508a8e8d08a14a4c7f4fe95930d62a3c3fea917625223c7357906862ae8eb429211959d47d65812aac7114b4a2fb5d088b, 0x146c8ceda4d550744c22fbb276543d17f5428f9498ae99734eadcca99218cecb387361a19c80027abe5688c8ab62d8913ac6b6230104006700006a9042bb6757513615c2b8003230f4cb280b2f13b209978001121d228b2f, 0x3b6ce9989014c4a658283841cbcab196ab1c79526a2a3a21e9498fe63961ac42c3632cbc573391c83f21047b2c6cbc000d51bc412c72a2b30a8d222d25f2b44aeac027866986da148e07aceaea27aba473b136426ad9d1e5, 0xb1d64ecad0198c7fc09cd3ab733e648b6328d6d9e04568e001a63541aecf000104ab87fc183390003786a90403ca8969598546be550ad1488b005395d47c4f0cd17f146c3452b08b4291eceaea27aba473b136426ae8450a, 0xf4a4d97b3968ecb0454c68a334cd3cca65e000820d51bca8acc2a35f2b452215d5804f0cd0a35a429586da148e07aceaea27aba473b136426ad988fbb1cce8f29db49aaa03d17f526a8453b4715cd1c001041aa744c22fb, 0x54933e654c92442d8319d97361a00bbac77643c9fc5a68e0006a9041bc079512d2b30a8d7caa15a2911600a72ba8f89e19a2fe28d868a561168523d9d5d44f5748e7626c84d5d08a1476d9d3312029894cb05070839791d1, 0x3345fc518a561ac22d087ab3a91d7513d5d298873d8e3a28a989a4d6426acedb3a646cc54c9e5202c141c20e5e558d97965118d1c660ae586ce6c331c070000820d51bc576ceaea27aba5311d1a1142949d0198cbb269d5b, 0x27a97d74ac34c40e000104a1142949d8e3a2611152093ca2baae20e9fd406b1a9134741961800208350ffa3c44119d070001a87c91123b43f198570001bc354822a2b30a8d7cad154229e8450a526575222c0278b480f23e, 0x94b2e61b84b8a93900c5909e366cba98e0bedb84f000b30ae15b89e0343f40e336030a71512b2355696d32df64367aba8180003786a9042baa8969598546be5222a15a2b005393c07024499093686b5d879671a9686cea47, 0x6061940d7e6386700780f000c0151ce7b3165ed2da656ea9990d9e5aec70004b85476615c18633729500ad78a93916b8009e2b5d6b80051a17ce9b845ae0016a1e45640025c27854765d5bd9857139c552879b3574c3033, 0x9c532e69d5b995325431d4000966c724b3a2752725909e33f0fa1c23c075000259496cbc000d5208c0151d9756f6615c4e72bab241582d686d00060d3338000820d51bcc0151ce7b2e260a45984f027a8450a526acaae05d, 0x372e0c38800b1ccbce8910b30ae15b8f5a5e1a84c320536ac698528a654e68f51fa62a85515a554d678a82c21fac8401a873a81c4fdce4aed38e752709c47fa65cbc4ce00c00259b1c92ce89d4ab87ee725769c73a938579, 0x9c95dabdcea0ac711381fdab87fd1e27233131933c838a92866dcdc9ea7302e3970b80006ad8e54a7507081f92cff236a3a1ae582040e10003546f2a51d0e0c3693f783044a495c1c2585f60e10002bc8eb9c3a800025a52, 0x8c237ca4bf17985185f0004b2518a30009b93d45f3b02190d6309493980009f12f180ec0cc000b1ccbc018079b24407aa9bb30262982b856f4bc353205634a299539a3d47e98aa15456955359e2a0b087e9e54547440e321, 0x1761827a49f4a12826d92c43500d0ace849d61a41a7150aa26630be00163997ce3aec2989f5a59b8660300be1be43640bf1352430a4c550c00012c9c02920012c9b4218002552391be00271d769b93d45f3b0218181909cc, 0x64407aa9bb30262982b856f4bc353205634a299539a3d47e98aa15456955359e2a0b087ed8e3ca8a9979d1034a940e0a62268148b2d0148c284a32a2d00ac9f4d900e172c84f13a67ee71cfcab87fd1e272aeca3a71129, 0x46e7c23e1c000136e7a1983980013cd004d09ce831c000157250250368a06b4cee368000e11b40ae9a280d005266d0004ada0ca55374c6a00a40da00027d32e5e29199340d484ca2462ddd391000119e4b21c4751987a800, 0x25e30263403506a150d022a0b3ccffa3c42e57241c6703e1f8ab3532b80012cd92368002bb129176440da1c03315a67ccdb51d3bccc0001764a6bb198380660005699db36ccc1980008ecfd0bb2535daae28100c708e01cc, 0x52b4143530a6545a15eb215b700cad88441b0d5d818b2942ae30bd379e720f58887e51d2330fc38055a0a888000929244cf3800013b92c2580026dcf425886a0192c001638f2a2a65ec909f56948b3e6774db9df37ed428b, 0x4d540132505a0c32c2b937a027717f92c9413d526275afb35a7a2849002208522e80685906c979308c8440005034182bd01afb36144d053f41a98532a2d0c863e1e8110374954357e4528e446111000140d060af406beca0, 0x50aa393e8c025f2b261b154af338388e15d02f87a87e40c55a01409782418900d92fa6064c8880d70b038800b4ac284a32ab1ccbce8a2a3ca66274a1524d48abb58f36964598b2422c4f95ed9e5b7570ae1fa5028ec031c2, 0x3786a9042bb678a82c2038c245201a662105921480063f54cad322a5a182d8e3ca29a85508446a949f293b4ac84158f6550b6ce89845f764ecaa2aad2914f926f5115719ccc69f33b8184db4f28f277da89e6734e985f, 0x13ab15dd29131340c658001ab02604188312b1681a911960006a8d72acff060000a1142949a3b5b4202ae281060200002ec58acd0fea91101326819235213284000027d008559107fa200400004b2494558009d13aa91088, 0x1aa41285508510576d35a554d678a813e5263d9542dbb1c8a8c21d11972580f95685662db740847736403a229c73893923c1764a52806093e180000d5a11429499d15d96391510f474302040cb3165823307e78c27d8c23c, 0x1bf2583f3b91361827d83506a0006a904b1c745151845f764eca95d5b7695531e5110202cf5a69c53ed380609c874c30000209422852933a2bb14cb05b1c794c206067288962a3b52340d41ca14ec4013a2ff9ec180000de, 0x6621059258e1fa79590ad3056b6ce8afbb27655152a51000d52784b4a46e6725909e274c2fcfc706a381a800208356c71e5454744c22fbb27654aeadbb4aa9844080444ce403a3c39aa658293ea11429498f6181024c4408, 0x176002bb57b0ac99ce2cc69a66f828b8d1360006a9042baa9acf293642610e8860b20a227205c9c35d82b1c59a66f828b8d10000271cfcaed390fa28598c180001041aa378c215d29000c445a6b4aa9acf1505840705201a, 0x6b4ed2da6243422852a6642b4291a93b3c40ac11505fab088ab091fa070b42231487943888806b61a565886322011dc801362ee6355b4bc32e674d894c958018004bc9626c0cb0012b2c329150b3613b10094c1753a503, 0x9fd40548d63a0c68c38800b0967553da10f85497b5545f0b019d0ea406ba47352601ead95702e058c99889110887898b0350014929280f0003786aaba208078ae838600a8e73d98b2e2615c2b754a52007d8e3a26111519c, 0x208378d514e5e28c4dda0f878200002594c763802278502010000d5208378d514e5e3304ae8fe97066c584a596f2be6d87e0dc25a7a8324ed2f0370000e261162071000354820deb1c6d5049aa29cbc515508a14a4eae032, 0x2f165d23aa7b36a4c708ea0c8ad9c32af05cc996c84407c78a15b164563840004c2f0ddc750002083786ad9748ea9ca69951bb10dc29148a082c322fa55cad8708009545906e800971150f3c379c9642788c67a232c000d5, 0x4913d52c04c2f03205f9e44029e140cd95f2b449e247b42c3553aeab363f87506456cabc1702c64cb658784407c78a15c5e864c58d495890e408780e26c04080022b12cdc5ac859204002cd8683323a87a8002083546f04c, 0x1c2000820d51bc5e2cba4754f66d498ea8561901f2b664cabc171060004106f0d598765d51b0058291d5393ca5f0f08114d32a375c79148a0190b52fa56cab8810002083786aa93b2ea8e97b005832966dca49b928c7acb8, 0x3c88053c2819b2756cbaa31914bd7cad135490d104b8600b06cd94e5544f123da161aa9d7b2f8560bc59dca59b73727aca49e928c5fa764e8131accc30b2135244ce1c26cc8122820c534ca8dd71e452280642d4be95b2ae, 0x3a2611152093ca2baae20e9fd406b1a91347418388005744106a8deb2ea8d802c1b36be568d2f19160a8450a526574d514e486cec1aaf15ed30438a783361b8f20045028051e2203aa014400cb95e384388002083786aa93, 0xa514ca9cd1d3f47b6358a1000355610e155ac80a70e1000a8ecc2a6544ae1612cbb36541779171445a591a271c20006a904a114294995db2ea8c643005f2b0568d9b0e21a96db0e53459c6a07c554a9ecf2ea27aba53158e, 0xa68266c20c51914d4478a100096554adb43e8501f83f0009651a23b552aa01fa1d142c39810f35374a21fd32a73474d246b3dabd17b2f807e0012cb025374a299539a3a686359fa5e8bd97c0f30009651a23baa83cc50a9b, 0xb0832297af9542b441aaea5ca0b97234427a245730990002646a0990008650faa946e8ec4c8a15503d87608f1f14a0b3d3243b4e68e8c55ed5517c30e5e8264001fa3e11b0628004b272c50800a6626450d842063144c800, 0x18ae151148640b6ed2aa61c2c86cf0fd5869e15955c07eb5d30cfea0358d489a3a0c1c4001041aa3793c15d5b659c1fa813362841f800ad201c030991420004c977552b6e890bd216a6e9414ea654e68ed1e35547ec100c, 0x5db32e57a499592007098a1c2001c101307502470800a1142949ab24f1570182814c23158e0c50001a9512d25836614d2a30f8be553d9e5a2ba89ea625d2314002ba1aa4106f508a14a4caed820e2add50d235f2a8ecc098, 0xb36794c21d15267c91123b1c235c9f8e36592f09b29199340eada909946fc293966fc77cb7cff7421fa333f8438384004cb95f34eada49995326561d90c6e08719637ccd780f8e300142a84195b36a4cbd5011c238400408, 0x17449dd30f80004106f4c63fe1f18597f478a9c5487f1c63b18a1a99592046613621ef49b488c04cff8798006fce58a20ec0004106f00a08abcc1308b6b42322647735238c001041aa37976b24b1c8a8aeaea54f42a84195, 0x9f33ba6dcd8b5031942a7d959311491026fc5b8bc9037722c06300020837a0b377352114761030014228529398cb06cdce4b2138e7e52250b3a274cac0b07192726e95aa488137e71c5102c000014bcded88b204002bb57b, 0xb0a06b4a455113e67725d4f33b679a570b000082508a14a4e6355c0607fd6094f0f8c2c51b072fe656cdcce18c2a43f8701c63b18a1df959311488c60004128450a52731aae0303fe1f153ac132b66c7c0585035a522a88, 0x608f1894c63fe53c51b0754e5757513d288368ac8f30b05ee670521d8c50d49df959205488cc26c43da73b604c231ff0580003548255c0607fc3e30b2fe8f0aeaa75d44f574ac129e28d83d0aa10656cda9318c6f4798f8, 0x26d0d9db16311926c630001aa4116094f0f8c2c51b072d057553aea27aba452aed649638bfa2aa15420cad9b3ca744c22fbb27655498e1ab80c11e2a462416266ccf2f6160000d520837a8450a526b06cd9950f8c2cbfd5c, 0x872558718002083786a95d5d44f574d8e454794e89845f764ecad08a14a4eae0304787fd5248198c3f0d48c695930c6d13f2dc55a2ac3a8ce52c4608b85cf1c4b8e10004106f0d59026a604c292966e22a8da0004f5488cc, 0x14abe568aa1b0d212c40fc352c659c4c65224da64bb637a1404644c6b61fc28000208b15601ad5dac9071d86909202c40fc63231a65cd3ab67d05b12299c3e26c2584ad29863000208cd26329118d2b61b0fc370530b1c0a]
private def c_0_2 : List Nat := [0xa00006f0d53a2b14c22223e43203e30b14accd7cad1146c1cbfaa16014bd7dd8eb276544e83a0a0cd26329126c8f664cad994920e004a37014a66d896b761c548b4698f446ba5b811148a50500004106f2c527a3203e30b, 0xe272462d8e0f2794c21d11ecaa16d86aa1142949aa31914bd802f9582a8568b0e5346549924d5801f0d6aa7b3cc2d752df2fe28c5293d29e8a983b245daccd748445301603206807cad95c8e13e48891d8c60a14042bcff, 0xc800148cc9a0756d484ca16ed6c100319321600004014c44c118002683acc21d135c01c0d9af59c08e8450a9fc0c149d5c6302a17f0030a1662cb8985714bd512b7542a942c0d254c4ed5a01b0003783c0580003548215d, 0x308beec7593b2a0e44e87104ed5ca60b498ca4664d037332b5481a99950285ba4a27ed6dc4045072000820deb30ae269adc66933cd48517aed6c548b40004116293e0b132e69d5b66932a6486426e3f1dc071000f5e3407e, 0x131638f29845f764eca87199734eadadc995324d48cd9022d0098710004106a8de3a3638312913b0e0664d037332b4b1a9035332a0524a27f115c401f0e2000820d51bc74562d9857010d5faa6b2eadc1589854aa855152f, 0x58b6615c043b2ea84492a656e0ac4c2a55454bec71e5308beec9d956300e438827169318312913b016256c631166a64a0644160e40010427d34eadb34995324320cd26ea487e3b8168000820de3a2b155fd97543661512b8, 0xc4a44ec0648b082d244672c7024b737a85e0c4320001aa37ac313f3721b204bc61c458ca69657da190001041bc356cc2a6b1c576cbaa1544260a422a54b4bce8d08a14a4d62ab421e4ec1c8e4072000820dea11429499d1, 0x1aa4106f4ac4a563928871812388a5c58524e20134670fc2d1f694d352eec388002ca09daa8b4000354820de1ae5563388b7c66a5afbe704e1c40055c3a358cd1c82b0c192634af492190001d1b0d61d8c9845f763ac9d95, 0xb1d64eca8d7812388a5bb5232ea1f807f37d0085b8001aa59413b526ae388388002083786acac57f638259b90e3208309d616822cb13e38126a46b95670af9c13861000354820de8ce1f8ab0b4812389f694d352eec5a000, 0x5a60ad900793ca7447b2a85b61aa8450a52633848326684454530a2124cc55f9310735701823c3fe734324ac5d81845bc6703e5585a409296184001041bd6381308b7c66a4388b77f8e943f0b70003786acc3958744c22fb, 0x5dd695530236122519589257e5a9682b7b3c5416101a578cc590d8e35eb55150a82843d9542db5b006e8450a0c2825070ce0720e4001041bc356cc2b8a5eb080e15d39365d5baa15441e15359e130a949f32118b638a422a, 0xab73392e4d84b095a530790006bcf91d13088891d8a85fca4681a65507360802764e8c067b07800161ac3aec6332f148b150c80009f2b4979412814c619356ddc4c926e184001341d765c4c06ab30a8950aa5080c8297ad3, 0x454ae0542d8308744f92225fc8ec3093b0c91fc484bc9913197605137d34c3cd76af6158e238d120000759340d4102cc2a2b2ea86d2aa6b3cc844c2d556eae0c21d10f1319764d30f333ebb09b9d4240004b83a361ac4319, 0xfc07d5a8c60004d2cbab7b30ae0c21d198cbb26987999f5dabd856388144df38d16e000821ff1360009a0ebb2ea844c06ab30a89528406414bd69aeeb4aa9811b09128cac492d019ca4d5e2b7b3c5416101a643638d7ad5, 0x4d15c4ea71a1502a0001bc4306b8001d64d0d7d8e0d4102cbaa1b30a884c2d54542a00d89b5b08f0e68396414bd69aee54b695530236122519589257eadc7b2a85b6599968c68ce09845871192000350401ecaa16dd8e, 0xa5eb4d77023612251958925a03381cab856e5416101a578cc421b2627c0ac7b2a85b6744c22fbb27655d2b35812f199134953cfb41308b2c4d91ea48207961e4b45563282c6b9b18bcfc018909724a4a568544d49ba74854, 0x612251958925a033949839570adecf1505840695e3310864f8158f6550b6c2a07e92cff23383c66a09845c096a4d242a0001d64d2cb8986401a820598544a86d2b2154d679498b735f6396aa2a15006c4809b5b08f0e6aa5, 0x3626d6c23c39ac8297ad35dca96d2aa6046c244a32b124afc7b2a85b609845b52693025abb3568ca7947be77a81f8710002683acd7d8e0d4102cbaa1b30a884c2d54542a00d890136b611e1cd54ac8297ad35dd69553023, 0x6443900048109d19e209d664520a049551c60009a0eb35f63835040b2ea86cc2a2130b55150a803626d6c23c39a3d9542db1c519c3f01f18cd354f335812c89a4bed1c40009a0eb35f63835040b2ea86cc2a2130b55150a8, 0x80c8297ad35dd69553023612251958925a0338480c9643679498b75aa6bc0da3c15026c1cab72a0b080d2bc663639152b81ecb6d6c0541c40f24084e1c622c7243a68c6de04c822c41500048109cafc3f3d42ac6e604c55, 0x68ca79afbe703e3b0000eb2681a82059854565d50da554d679909d8130b54d781b4782a04db20a5eb4d772a5046c244a32b124afd5e2b72a0b080d58e454b62408e309c58e2ac0968c390001341d765d508980d5661512a5, 0x124afd682b7b3c5416101a578cc590d8e35eb55152b81ecaa16d8a85b006d498ce12026d1e1cd16e3242a0623b03901e0ec8ce1f80f8c669aa799abed812d242a00035f638542d839a1a8200f6550b6c0d88b2c7025abb35, 0x46c244a32b124b40d78a85aa50a84a951a44ec30d5c4e206d1e09b6436785b839448afec722a570b60710623b03b2338c62aaa7a04bed692240000eb2680e435040b2e26190598a5eb4d772a1544a96d2aa6046c244a32b, 0x1505095c2d80367442a50952a3489da240c35704da3cabc9c661586b0ec644803c9021386740966aa3c2a000b0cc89a4c553721b0d83a57e04648c2e819c000759340a8746cc52f54565d5089854a1a8205a554cc8169aee, 0xb4ac855359e16eadd6982b5aa3d9542db35e06ce89845f763ac9d954782741d4bc0b0240000eb2680e435040b2e26190598a5eb4d772a1544a96d2aa6046c244a32b124afd682b7b3c5416101a578cc49f321b1c6bd6aa2a, 0x5b63dac70a85b0b4ecb8986406bd50d98544b55155a554d6795bd2f2a0b080d2a55dc08d84894656af15c0396620f19086716e0a07188b1c9204271cd124afd9ab4651f0e9ea07e19c0009a0ebb2e2619006a081661512a1, 0x5436955359e2a0b080d2a5046c244a32b578cc41e58e35eb55150a85b1204271cd64219c5b8280a810d9302b5b6744c22fbb27654718ce812c89a49628ab208dbd86b0f2598ca06363179f844b212338000eb26806c35040, 0xb3c0e55c06716f4bd69aee54a08d848946560a15b9505840695e33107810ec71af5aa8a8158f6550b6c542d8036744c22fbb276564084e19d2f0311d80b1104458ce0003ac9a5985700e435040b2e2619052f5a6bb95baa2, 0x54a08d84894656af198843643638d7ad54540ac7b2a85b62a16c01b3a26117dd93b2a19c1e02816e240671a8136048f92229781617f23b0f022e3fc948825554f04e814048001341d765c4c3200d4102cc2a254369590aa6, 0x2a0b080d331086c86c722a0563d96dad85f764eca8b73512f02c0781171fe4a4412aaa782740a1c60009a597130a50ef2e19966a10039919c0009a0eb0736615c06a08165c4c320a5eb4d772b7544a86d2aa6b3c5416101a, 0x36744c22fbb276544d8133e48897f23b5b43385ba0097940e6487852156e3fcc50c848d1240221e240718ce0004d0759af15006c4d9f20d4102cbaa1b30a884c2d53a26111123b5fcaa009ab86414bd69aee56f6955359e, 0xc20009a5985712f1488623b140dcd2901c8000e8ccb16eb84718001d64d0090540736615c06a08165c4c320a5eb4d772b7544a86d2aa6b3c5416101a54a08d84894656af1988436644f990d8e35eb551502b550b6c542d8, 0x7365d508980d5661512a5080c8297ad35dd69553023612251958925a0af15bd9e2a0b080d13e643638d7ad54540ad6d8a85b0744c22fbb27654f92225fc8ed6d0e39783903c2913bd1fe81cc90c21914855b11d31601123, 0x5b073435040550b6c0d8f3812cd5a33e76be07c798000d4101542db644d25b23ed04c3cc001341d60e6cbaa11301aacc2a254a1019052f5a6bbad2aa6046c244a32b124b40d78a85aa50912509118324470002683ac09054, 0x6414bd69aeeb4aa9811b09128cac492d0524a4662cae1c41daaf271984918818002683ac1cd9754226035598544a9420320a5eb4d775a554c08d84894656249681af150b54a1224a121d864902000378e08fc0006bec70a8, 0x416e1e014753623c5c88ec0004d075a9e35f63835040b2ea86cc2a2130b55150ce150b60e6861024c8297ad35dca96d2aa6046c244a32b124afd6807618c326338ec1920009a0eb20557009054b2ea844c06ab30a8952840, 0xa129c512586b0ec6476163812554604724a2324001341d66bec706a08165d50d985442616aa2a19c2a16c1cd54ac8297ad35dd6955302356f678a82c2034c244a32b578cc89f321056aa16d9d1308beec9d958cebcc0fa06, 0x5f764ecac724a2301fe409236d2574119804da4100c00003ac9a04eb2e2619006a081661512a1b4ac855359e16e6bec72d5454338542d839a186ae0540734bd69aee54a08d848946562495f93e284adc15ab83a2188ec0c9, 0x5a60ad542db308beec9d9518007d03155805025a4b67230465740c00004d0759d1b0d61d8c9afb1c1a820597543661510985aa8a8670a85b0734308120a8c8297ad35dca96d2aa6046c244a32b124afc9f2b7056aa16d984, 0x5b606ce89845f764eca8e20ed57938cc2b0d61d8c8c004d19d79a062aa82e01409645160d8c3c21241d740e61b2df4490002683ace8d86b0ec64d7d8e0d4102cbaa1b30a884c2d5454338542d839a184092a5b4aa989f2b7, 0x9a756d40ccf99c61c289be9c95dabd85671a158001341d63242729e35f63835040b2ea86cc2a2130b55150ce150b60e6861ab80482a2a56414bd69aeeb4aa9811b09128cac492d056f678a82c2034af198b2627cc8415aa8, 0x1d64d0670120721a82059854565d50da554d67990d8e35e2616aa2a150b60e686111c3ccef0560ac00075934b2e2619006a081661512a1b4ac855359e16e6bec72d5454338542d839a1855bab8036610e88fc20440c4926f, 0x130c8035040544a86d2aa6b3c5416101a643638d7ad5454b4d7702b54aae07b2a85b62a16c01b3a26117dd93b2a08d84894656af198843072150090564782741d1f244438c30afe4772f07210f0f07782c47f44819009000, 0x56940e648ab21ea4132d5b0b1328881237fa84c40cea0740001c9d048a150000de2086901c80066ece94e2db551694c80295bec850eaf7b3ca7c479e1b2ea6e942b156f4ca9cd1ea3f60a919160520009a0ebb2eadecc52f, 0x1d765d5b86a08026190598a5eb4d772a25436955359e2a0b080d2a5024485681af40a0a57eb09148cc420b2422a4f990d8e5aa8a8158f6550b6c542d8036744c22fbb276551e09d0747c9112fe476b68018773bc38e5e291, 0x5dca8552aa256e04890ad035f6955359e2a0b080d205052bf5848a46484549f321b1cb551502b5b62a16c1d1308beec9d953e48897f23b5b400c3b9de1c72f148ab4a0732455a904cb56e65110246ff5098819d415800134, 0xd4102cbaa1b30a884c2d54540e8542d80361584d9cd53cc8297ad35dca955b812242b42d2aa6b3c5416101a40a0a57eb09148c9190ab81ecaa16d87705031a33826116d49abb490ac0009a0eb0d4102cb89864166297ad3, 0x102000d7d8e150b600d89b39a1a8200f6550b6c6346704c22da9357692184000eb2681a82059854565d50da554d67a979af56e2619015058406809205052a9490ad05fa454542d5284b4c2b508a1488c2b0002683acd7d8e, 0x40a0a5529215a0bf58484e0756396aa2a150b600d89b902a7969aee148cc4a15080761844f9cda14a4c2b32422a5a0532fc27c0ad542db3a26117dd93b2b19e389622c72b261a5215e921fe3d399c475741186d202810476, 0x3e819a608e11ebce3ac7a7fc3c8f50ee524e49f899e102000201622c6f4e564c341481d8aa928b26c5f443b232421744ce23023c00259234238000eb268d26cb8985436615152f0d46bd5bb200816955359e2a0b080d012, 0x56ec80205a554d678a82c20340490282954a485682fd6121381d58e5aa8a8542d803626e40a9e5a6bb8523312854201d86113e1ace6b21a14a4c5b8033082202b0fc648454b40a65f83d9542db3a2beec9d95644d244087e, 0x5a6bb8523312854201d86113e7342ed5c643429498b70acc908a96814cbf09f02b1ecb6c40c0966a23e38bfc4a494ec34ac4422ec804a894f361468810001f8aa9567a72b0d1d6311e00075934b2e26150d985454bc351af, 0x10222e33af38f407d032925231d6561ea2ad025913496ceda4470f21dce49f899e10200075934b2e26150d985454bc351af56ec80205a554d678a82c20340490282954a485682fd6121381d58e5aa8a8542d803626e40a9e, 0x5436615152f0d46bd5bb200816955359e2a0b080d01240a0a5529215a0bf58484e0756396aa2a150b600d89b902a7969aee148cc4a15080761844f9cd643429498b70061587e32422a5a0532fc1ecaa16d9d1308beec9d95, 0x8eb024f53497fc3b9f888e51138e911299d2150000eb26965d5b86a08026190598a5eb4d772a25436955359e2a0b080d2a5024485681af40a0a57eb09148cc420d8e5aa8a8e8a459e237d8e85c84a924470001d64d2cb898, 0xd410150d98544b54a150802400c2a5a5642a9acf50a5262dc2b03a09c3f297ad35dca955b9215a05416101a40a0a57eb09148c908a96814cbf2c722a570aa16dad8036744c22fbb276544d9cd902204130628cf2b103156, 0xa81dc1d04e53cc8169aee54d678a82c20346bd028295fac2452331b1cb55150f65b62a16c01bab826c30c8107757938be211719c3f155776204001341d6048541af308744018543e48897f0540003ac9a597130c80d78a8, 0x741394f3205a6bb95359e2a0b080d1af40a0a57eb09148cc6c72d54543d96d8a85b006ce89845f764ecaafe3ee7a8f9481ab81841dd5e7c422e33c7540c0e8001341d765c4c2a5b30a8a97aa156e1a820012242b42d2b21, 0x56e04890ad00eec805bcbc56843e050568d05556d8f60fcaa0c22fbb2765415aee2a0b080d205052bf5848a46621055c0620b01e00d83a186f3c1d0002683aecb89854b6615152f542adc35040024485685a56421503b856, 0xad3f146a8818417262cd30b000233b24188306418b42acc8a048560003ad684fa9f6f3c63854000610e88810748881d0002683ac350405a7638d7d97543661510985aa8a8270a85b0a78409d1a5f69590aa6b3c150ef2a5, 0x1c0009a59857134e6785137ce54408002683ac350405516396d9afb2ea86cc2a2130b55150a8036744c2222136b611e0f611719c0f9cd5a76955359ea5eadd9015058406809205052a9490ad05fa454b43091482997e2ee, 0x3a26111155c4e21a8202a8b1cb6cd7d97543661510985aa8a85401b136b611e0f611719c0f87e9b22f01d2a5a5eadc091215a0c82d2aa6b3c5416101a40a0a57eb0914845590ad30061502c3ce01cd602f85e0b83cc40a23, 0x2683aec71af0d4102cbaa1b30a884c2d54542a00d9d13088884dad847919c1d320a5eb4d772b7b4aa9acf15058406952812242b41028295fac2452331648454b40a65f888d442931e61801dc83882559914090a80009a0eb, 0x5f83ccb308d18c204001341d61a820597543661510985aa6bc0d9d13088891e0a81360e99052f5a6bb95bda554d678a82c2034a94091215a081414afd61229198915b1c8a96c2230a83cd2283b0b92042a0002087e02e000, 0x1020ec4748148a1704700026965d5bd98570179ac05a0b73cc470002683acd7d8e0d4102cbaa1b30a884c2d545406d1e0a85b026ce683a6414bd69aee54aadc091215a16955359e2a0b080d205052bf5848a4648454b40a6, 0x1c1528508e0ac1627d00e0004d07580e3a26111155c4e21a8202a8b1cb6cd7d97543661510985aa8a85401b136b611e0f611719c0f87e9b22f139320a5eb4d772b7b4aa9acf15058406952812242b41028295fac2452331, 0x1c000b416544609dbb0540004d07586a080aa2c72db35f65d50d985442616aa2a15006ce898444426d6c23c1ec22e3381f39b57169da554d67a97ab76405416101a02481414aa5242b417e9152d0c24520a65f850977271, 0x2683acd7d8e0d4102cbaa1b30a884c2d545406ce89844448f0542d81367341d320a5eb4d772a556e04890ad0b4aa9acf150584069028295fac245232422a5095c0f6550b6c45c6703e038aaa0a812c89a4bed0a942040828, 0xab6144df391724a48288002683aeae27135e2a035040b2ea86cc2a2130b54a1508b1c8a80da3c5b026ce683a6414bd69aee54aadc091215a16955359e2a0b080d205052bf5848a4648ae2338812aa0a204b22692fb42a000, 0x550b6ce89844441501355c4e361ac3b19b2e26190598544a86d2b2154d678d78a85aa50a84a9516ea9697ab7024485685081a15780758e4548f16c09b39ab4ca82c203481414afd22a5a1848a414cbf15c322692ed05f4d3, 0xb2ea86cc2a2130b551501b3a26111123c150b604d9cdab80e99052f5a6bb952ab7024485685a554d678a82c203481414afd612291921152d02997e142571426842711a161828c0966aa3cb30280c2144000eb26806c35040, 0x5a6bb950aa5544adc091215a06bed2aa6b3c5416101a40a0a57eb09148c908a8a85aa50911856a142342b0002683ac2886a08165d50d985442616a9af036744c2222479639152b75a6594138610ac0009a0eb35f63835040, 0xb2ea86cc2a2130b551501b3a26111123c150b604d9cd074c8297ad35dcaded2aa6b3c5416101a54a04890ad040a0a57eb09148cc5921152d02997e3211e6a3c3283b9062de2a9d80b0000759340a21a820597130c82cc52f, 0x648454b40a65f8c86c72d54540ad542db150b600d9843a28884da3c39a038288561e61603283b812c89a4c418aa098b11639061b4dcbd392d61c0fb196986c62f3f0210466672e8230038001341d6d199a85135f63835040, 0x5023ce04a454de1941db220bd1062a88b2c458e4186d372f4e4b42b03e8190518c932db91828d84a144000eb2680eacbab70d41004c320b314bd69aee544a86d2aa6b3c5416101a54a04890ad035e81414afd61229198841, 0xca0ee0140a68a158000eb2680381d59756e1a82009864166297ad35dca8950da554d678a82c2034a94091215a06bd028295fac2452331082c908a96814cbf190d8e5aa8a8158f6550b6c542d8036744c22fbb276544da3c, 0x544a86d2aa6b3c5416101a54a04890ad035e81414afd6122919893e6436396aa2a056ae16d8a85b0744c22fbb27654289f25fc8ec01ada81038d9fcbc52276031503992a42adcca246158723995264ee010510004d2cbab7, 0xb3c2dc0703a54b4bd5b812242b415c0a835e06ce8a815fd2f072003522760313992763415a0580004d07583ab1c6bc35040b2ea86cc2a2130b55150a803626d1e0f30ac0009a0eb01c0e835040b2e26190598a5eb4d772b7, 0x14cbf190d8e5aa8a828b460bc1941d8b71210ea2a9552ac760eb4b40a20009a0eb01c0e80906a081661515975436955359e642261900a835e158f92fe0b000d498e31c8178001341d765c4c3200d4102cc2a254369590aa6, 0x5fac245232422ac84542d5284144b2a2304f4284685e1c838c28800b1c6bd1501b4781842f0001d64d01d59756e1a82009864166297ad35dca8950da554d678a82c2034a94091215a06bd028295fac2452331082c908a968, 0xa10a9697ab7024485685091a0a55902d35dd6955359e2a0b080d205052bf5848a4648454b40a65f8160f90560bc5982b0001d64d01d06a08165c4c320b314bd69aee542a95512b7024485681afb4aa9acf15058406902829, 0xb1c8a8158f65b6b600d9d1308beec9d95ab826d1e2810a9579389cd4de22e615860b1025913497682048c40275c1fc070000c4e7836881000fbe2a90f0c40019aa8f0b00009a0eb35e2a035040b2ea86cc2a2130b54a1051, 0x5003a5e2913b0ad28190f276a404846401c000759340d4102cb89864166297ad35dca8552aa256e04890ad035f6955359e2a0b080d205052bf5848a4648ae0542d5284146840560514246829501c0e88a96814cbf09f321, 0x52000758ff202448140001d6be5688c82fec6c090002683ac350401506bce8d98b2e26169ab8a5ea895baa154ac816aaeeb4a50953321b3c5416101a024814908295a0bf5848a6148c919884107414684d0852a3405b856, 0x2d534c7dccb0f0a463fd862aa5d9fbc66438158000d52e6150001341d6a8c6410e5f2b449930b14a1a82059e600d09841681cab0428800646c1ca79ab5820e8001341d7638d780e5464380922a0d41016d8a85b006d04a0e, 0x520532654366ae1483435b95c2a5253a011c0009a0eb01ca8c6410e5f2b46c70a85b06bce89844447c97f06a080b6d150f9264c2c528a366a1511daa7b3cba89eae95bec000db1f534c2160b0460a69cd5ac0a0932889323, 0x11cb00280d15306b4d3324992236adc7789867c2b0001d64d00d86a080aa05401335e43d9f00e21ca9ecf2ea27aba551af95a293550d2f1903d8e89845f763ac9d952a2395601ad34c44976b33a07324220faab732d964bc, 0x1d7638d780e5464380922a150b600d85639a26c2b0002683acf91d1308889438a85fc6bc87b4567c1a82000e21ca9ecf2ea27aba551af95a2934642dbb1cb617dd93b2a8a91d9cd8143e56d33568c4ca2ab0b14a158a88e5, 0xa5e27640c7307d152629b2898fc1c729d08f3a8232b60a73a53600b7f506077cce99a840058002680580a3fa56c0b04e8001aa5f449000089422851950d00f86d0900002344650811e00183ae71463fd85b2912623800134, 0x3701b5a63a0120346632927ac02e84a7102c9463980b0003ac9a1d1308beec7593b2a1a8202a808a6bc072a321c049150a803626d6c0567ced1a04892692c886b8f354f6797513d5d2a617cad11900a49930054839d6faa1, 0x4d075d8e35e0395190e0248a85401b1363217cad1284a9c35040b3cb7d800e558253d7513d5d239d269515806b447029264c2c52b2411e3cd99aed224a616d8f65b119c45aa804ca92ae0565434bdf3b46812d24b1c83, 0xa5e744c22fbb27654a88e5580b054c1ad29e238893245daccc2208f1e602d9ac09644d24491632c520c8f0901a331a39c486c4058dc06da132b40a29256cf595cc9507d314d944c7e00803fa9d7203be0c3bcaed5ec5d00b, 0x62a33e6304752411c003a195c4700bacc08e000222fc07a1a21546232e118000eb26806c350405b63dac71af01ca8c870124542a04dad88ce22d54026190be568829264c2c52b0054f6797513d5d2a902b1421ce9356faa1, 0x5464380922a15006c4d8c85f2b44a1029264c2c5280b61028d8f86a0816796fb00534b04d5b2311e3ce97aa1608cc8222fc5d4a9c9eae9224405602db1ecb623388b548745a3409644d24b196290561ac39b60d8c6423509, 0x4d075d8e35e0395190e0248a85401b136b62338c85f2b4414932616294518562841a82059e5beba950aa7a5ec0005b1f534c2160b04356cc99184411ebf023be7874cd450409890c88b191e8ae02c001341d7638d780e, 0xa5ea85990445f8c0160951610c7c0581b5b63dac71af0248a85409b5b119c45aa804c158a124d5be744c22fbb27655913492c658a2bc556c818a4103db0f4258c9197e0ea05487f0def4a6701737f4280ab2d56d00415047, 0xabc9c66116d78f0b84b8470004d01ed0965a596853bf02e274001341d7638d780e5464380922a1505097cad10d418567966a1014c000eb2681a82000e546be56890e1900a49930b146c8d53d9e5d44f574912618b01870a5, 0xd41016d8f6b1c6bc072a321c049150a8136b623388b550098642f95a20a49930b14a28eae056284a9ecf2ea27aba550d2f600744c22fbb2765489323618b019915161c111842c15f811e04b357ce14c4ec8102f42996966, 0xd4102cf2df600be472ac129e3217513d5d239d68a4d2a2b00d688e0524c9858a5648bb429d2f542ccc220a803626ec71af0248a8a10f65b6b6240816a121c59696556c3855c89f0001a98fa9a356b044e8001d64d00581b, 0x5be11c4e8e5190b4414932616295269515806b599aed648a9d6094f5d44f5748e711c02c0dadb1ed638d78124542a04dad88ce22d540260ac50950d2f812cd5f385313e0fa8532d2cd425df8160a60007593401ca8c872a7, 0x21c049150a8136b623388b190be568829264c2c528a30aca9ecf2ea27aba473a4d5bec00e884713a54472ac05826b4a788e648bb429b2269258cb106290715ac3b19232fc1d407008e000759340d41000710eb3ca8d7cb00, 0x582a60d694f11c449922ed66658e418811206e036bd26c405a84bb6788cb40a19556cedd5ca925d8c684fccd99e5ee0c00a1de5d1d44000fe204001b1232fc04f8001aa644298002683ac0581b0d41016d8f6b1c6bc072a3, 0x56c6fc1540101600075934b1c6bc072a321c049150a803626d6c04768d025910560d4101542db8ce099a4b6412402c7b08b190be568829264c2c52b0054f6797513d5d2a90a10e749ab7d50d2f3a26117dd93b2a54472ac0, 0x54f6797513d5d29356faa1a5ec007b2a85b6b60e89845f764ecac6704c22c0584768d025913490a6d9040b1f534c204eac1608c1489323580cc8b196290561ac39b60d8c642339e7a4466848177e0ea2851b00fe05596cce, 0x816796f89d64606c29a9a60a2958434964402c5409bab815ac71af0248a96c5865569c6411627da11e565631020009a16665a318238001d64d0072a31904397cad10524c9858a51462a00d89b0ad638d781245450835040, 0x308beec9d9540caa00fd5c0ac6bc0922a28493697bf07501be671bf140fb45b8b42caad86301502f4285a000abd3085b800268098b136498405e8501565aada0082a1400009a0eb01ca8d7cad121c3201493261628d8006a, 0x54eba89eae95b07445a11999a46155a71904589f6847ac730c5a0001d64d05401b1376396c06a080b6c7b00b0fcf48072a35f2b44870c80524c9858a36016796f89d646a9d7513d5d244829a9a60ab0452b0863ed25911d1, 0x7e0204001341d61a8202db1ed6383f1af1500395190e02450a97ad82ca11c633bba1405c5d8002683ac072a35f2b44870c80524c9858a36001a82059e5be2759181b0a6a69828a5610d259100b15026eae056b1c6bc0922a, 0x4e265c1e86836d0a8408002683aec71af01ca8c870124542a00d89b5b0d1a048815f2b4464029264c2c51b000d4102cf2df13ac8c29a9a60ab0452b0863ed259100bab815953aea27aba47b2db16822df68bb4e22dcd8118, 0x6f0118000eb26803951d2f5f2a856890e1900a49930b146c0035040b3cb7c4ea9a608cc8222c064606ec71af0248a85409b5b0d1a0485360ab0452b0863ed25912a85b602c0f8f60fd5702b142102e79a688b7da2ee84d08, 0x54f6797513d5d2a902b1421ce9356faa1a5ec7d4d30813ab0582305224c8d603322d44042208111e3cdf682611658cb134c90561ac39b66321188cd0962b001f80cf37e5f0d84c6140a4a40c7795cea83580a12f0b2bb055, 0x634f49dbb62028a4a0c2b60143bd5c97480014c004c6898a48d93d60a60009a0ebb1c6bc072a321c049150a803626d6c34681224829b49644744c22fbb27654350405b602d032a803e3d83f0c85f2b441493261629451b00, 0x5d44f5749125bec016094f1ce2394c58e35e049150a803626d6c346812249a4b223a26117dd93b2ab6c05a0655007c7b07e5495702b1425434bc79bed04c22cb196269920c4f89037133667b192f761d38cb50a6a5068a93, 0x35e2a0072a321c048a1081a10140480810007e42e2451200009a0eb01ca8c642f95a26bc5410e02450847aa108e59a848c602c204000eb2681a82000e21d67951af908c394642d10524c9858a549a545601ad666bb5922a7, 0xa9dafb8c23814c001341d61a8202db1ed6380587e01ca8c6410e5f2b44149326162942b1af150048a12a7b3cba89eae91ce9356fb005b0d18231511cab01609ad29e238893245da14c47881776594b350808c0009a0eb, 0x2cb00278001d64d05409b21ca9c35040b3cba89eae91cea8d7cad149ab7d50d2f190c007b2a85b66bc7f89d2a2395602c135a53c473245da5a0aac09644d243111c230e320b3f00d0198b3070802ad9f684f04c22da704f, 0x14a28c5401b1375702b1af0248a8a12a7b3cba89eae9542b6284d084e22dd4ad86b0ec642984f646238aa83d813155910530003ac20112646cc98608e0004d07590e0d410153d9e5d44f5748535bea8d7caa160027427951, 0xa223c9930b14a28c0da3c1376391506a080a9ecf2ea27aba56faa1a5ec016c2c11ca274470445f85982f32da1214c1e84e90227c001341d6118e89845f763ac9d950d41016d80b40caa00f80e546320872f95a20a49930b, 0x898c919684f0012062a814644c8e049551400007593401ca8c6410e5f2b4414932616294091af0368f0541420d41012685111e27d8729a5806b5769660bccb6848533ba27c000eb268039518c85f2b44d78a821c048a1029, 0x35e2a0870122854bc3450a0ccad94a85308c744c22fbb1d64eca86a080b6c05a0655007c642d10524c9858a5146c0153d9e5d44f57481b54826c2b22a49ab7d6c586b0ec645003d11c2740c84f2a2b06672c029e6f4d6b07]
private def c_0_3 : List Nat := [0x168195401f1ec1f8149326162945189b0ac8a926adf5b03fc4e81902854560ac029e6b583b245dacb62647733f338778a081255a41936198ff85a0260320006ab3c16800183b22693159f69621400007593401ca8d7caa1, 0x52a1a26350a0ccad82781964623a4102a04e0f49a8ca5211560332204c2d00c8001d64d02780e546be5509af15043809142a5e1a28506656c321802d154e1a82059e5d44f57481b548a566305308c744c22fbb1d64ecaadb, 0x9e000a484f402a04e70bc7e213c002962602f00025909e13c0029624813c000eb26814c2306a080aa2c72db01607c7b07e01ca8d7cad121c3201493261628d802a7b3cba89eae9036a905409b0ac6bc0922a284a8697ad8, 0x80aa2c72db01607c7b07e01ca8c6410e5f2b441493261629451b0054f6797513d5d206d520a8136158d7812454b60c2112904c309aac098c545870d1526c69842fc748e8c2c25363ce266c04f4f89eab4cf309e0006f04f, 0x5bea869798404c22c5a04f0882384e9515806b5922ed0b120c9b4c6634c7a724d85029f13d5699e613c001341d6039518c821cbe568829264c2c5286a080936cf2df60013c4e9511cab01999ad09e0009a0eb66a14c2306a, 0xad638d7812454b60c23245da1624193698cc698f4e49b0a053e27aad33cc5a0002683aec71af01ca8c870124542a00d89b5b10242986a080aa16d80b03e3d83f0c85f2b441493261629451b0054f6797513d5d2a902b24d, 0x816797513d5d206d520a8136158d7812454b7d6c184168c316015161cc204eb050b12089acc6634c7a724d85029f13d5699e62d0001341d614c072a31904397cad10524c9858a5600a9c35040b3cba89eae9036a905409b, 0x308beec9d950d41016d80b40c3217cad10524c9858a514615953d9e5d44f574adf6003d8a8b0e63ec204eb050b044a4129db101d18c8f08d2ef44b8540004d075d8e0a814c072a31904397cad10524c9858a5146c015386a, 0x5a20a49930b14a28d802a7b3cba89eae9036a905409b0ac6bc0922a49ab6204b3509e2d0313fe0a8b018230c534c91768589076203a9d7632862620d137b130278002683aec71af01ca8c870124542a00d89b5b10242a1d1, 0x14de02a0002683ac2300e546be56890e1900a49930b1462a00d89b0ad638d78124541a82059e5bec016c04f644d24503ed29e58960c8235613c001341d6118e89845f763ac9d950d41016d80b40c3d83f00e546320872f9, 0x88bf0b531f13e6bec701245406d1e0a85b026ce6aa41ce9347b2a85b6744c22fbb276540584603207d0304fb0d61caab19812c5591349125154313ed0d64708c82611658a003ea7126fcbe2927553144b86f85921abb055, 0x5f85a98f89f0246bc0da3c15026ec722a1ecb6d6c40977ed1845c678f4554ab5685572083a457ac95982a8002683ac072a35f2c11600290d4c002010eb3cb7d688c8264c2c5183a0a229697aa154eba89eae95823944e88e, 0x1d66bec700e5464380922a0368f0542d813673435040b3cba87b1d1308beec9d957a42a5ed3a81e0158001341d603951af9608b001486a6001008759e5beb446413261628c1d05114b4bd50aa75d44f574ac11ca27447044, 0x5b0a78270769020f42ab2269215a411628cf1e83f194776d18ab4570aa0009a0eb0d403951b0008043acf2df5f2b4464029264c2c5183a0246bc0da3c15026ec722a1ecb6d6c1d1b0d61d8c85611719c3f15577615800134, 0x4782a04dd8e45450950ad80a81382ac81a120f41e8002683ac072a35f2c11600290d4c002010eb3cb7d688c8264c2c5183a0a229697aa154eba89eae95823944e88e088bf0b511263e27c091af0368f05409bb1c8a87b2db, 0x5b0744c22fbb27655608e563e2748908e2021117e03d1e6a782705e0ec345388b762561ac39582863658cc776280281e8002683ac3500e54643953840b3cba89eae95f2b4464029264c2c51b005beb047289d11c048d781b, 0x4d07580e546438091af0368f0541420d41017cad149b4268405307a7754d0530004d07586a01ca8d8004021d6796faf95a23201493261628c1d09f14aa9d7513d5d206d5201235e8f05409bab9639150e75434bd542db, 0x5d44f574aa42854bc7b2db13e23cb2d0a0c2a4d1183e98cc9872b1f534274edafc0162ec3f1557a5208650550004d07586a546c002010eb3cb7d7cad11460e8640a554eba89eae95434bd76b0c5805458709d5f823822054, 0xa5e3d96dad83a26117dd93b2a4484730c088b00a8b0e63eb041ed0a52676e6300b0fcf48662f258e158001341d62a00d89b01ca8c8701235e8f2c722a5b1204298290d4c002059e5bebe5688c8264c2c5183a0a2294e6aa7, 0x524c9858a5600b7c5183a2a2b018633358214c091af0368f2c722aa5e6541f0610b00009a0eb0a60381486a546c002010eb3cb7d7cad11904c9858a307414452aa75d44f57481b548048d7a3c15026c1458e45450873aa1, 0x692a4805bb63ba1bc001341d61a8072a36001008759e5bebe5688c80524c9858a30741584e951580c30288a50246bc0da3c15026ec722a1ecb6d6c08b19919e4187e2aceec378002683ac3504001c43acf2a35f2394642d1, 0x19e2d00006a0803dac70a85b0744c22fbb27655e93da152280001592b13343a0002683acd78a801ca8c8701228406c4da3cb1c8a96c4816001a82059e5be1584e858a14be4729cd54eba89ead149a3d96d86f7a4efdf207e, 0x5482a04d8281ecb6e3ac7711633c500b70004d07585301c0a4352a36001008759e5bebe5688c8264c2c5183a0a2a9d7513d5d206d5201235e8f05409b051639150e71ecb6d6c1d1308beec9d9540c1d23380b116a785041c, 0x246bd1e58e454b62408530521a980040b3cb7d7cad11904c9858a30741445294254eba89eae9a5e4497689d1caccc5a0b713e23cb2d0a0c20f8308002683ac2980e546be5688c80524c98010e54e1a82059e5d44f57481b, 0xb3cb7d7cad11904c9858a3074144529afb1c0491501b4782a16c09b39aa9d7513d5d2a90a12a1a5e185862c02a2c398f89d5820f44750a088a4cedafc98c02c5a0b711e2ec50155195208308002683ac5401b1360395190e, 0x190c017cad154e1a82059e5d44f57481b5481be632955be1584e9513a26117dd8eb27655540610148a91e2d8136735268f65b6f49df87e152c89a4c677500994e8ef726f26669bd1680009a0eb0a60381486a546c002010e, 0x245080d89b479639152d8902c0035040b3cb7c2b09d0b1428298295f2b446413261628c1d05154eba89eae95483d96d9840df3198d0b411719c3f3bb2acc7a724d85029f13d5699e61bc001341d66bc5400e54643809142, 0x9f8a20018002683ac2a8a803626c072a321c048d7a3cb1c8a96c4810d4c002059e5bebe5688c80524c9858a3074734a10f65b61584e858a141bd4f00b1e60642787e2aaf4a0488b644d25f68560004d0759af1500395190e, 0x644d25b03e904c160001341d603951af95a214c870c80524c9858540ac33c2a861600a9c35040b3cba89eae9036a90091af4782a0a12df5b6744c22fbb1d64ecab1f5342743b2c107a44805803a14818f544c34133cf4cfa, 0x1ed638d780e5464380922a15006c4dad847919c3f0296016796faf95a23209930b1460e8288a539aa9d7513d5d2a901e89f61ca69ff2c00eec31e92ed0df20c9b0758921bc0004e53d025df95611719c378000d4101542db, 0x21c049150a803626d6c23c8cf024298290d4c002059e5bebe5688c8264c2c5183a0a2294e6aa75d44f574aa42854bd4f04e9021be852933b73198f9511cab01862ed6665581f4830bc4d847bfe0bc0009a0eb09c1a8202db, 0xa14ad949a2357331837a9a13ab0641017194f482f0002683acd78a801ca8c870122854281486a600102cf2df5f2b446413261628c1d05114a93550aa7a5e3d96d9511cab019330c0880f9768e10de0009a0ebb1c6bc072a3, 0xa14efd5b22302eae56086f5341d4000eb269638d780e5464380922a0368f05409b5b0162048530521a980040b3cb7d7cad11904c9858a3074144e6aa75d44f574aa4284a86978f65b719c3f1550bcd85f501913e23cb2827, 0x7cc483a05e04cda49b483986c505a0001d64d02980e0521a951b0008043acf2df5f2b446413261628c1d05135f6380922a0368f0542d8136734a12a1a5e3d96d9d1308beec9d95016d85030190b0179f508b13e23cb2827, 0xb00009a0eb15006c4d80e546438091af479639152d80ea13a40a9e0a60a4353000816796faf95a23209930b1460e8288a539aa9d7513d5d2a90a10e7a5eaa16d9d1308beec9d95a14a4cedcc663e54472ac0530c3176b33, 0x1ca8c8701235e06d1e0a8137639150c80d41007b2a85b6b60e89845f764eca87553c1385a03d5341dc2c2060ff19c1308b69cefda48580004d07580e5463203a8b40d40f54d07709ca785401b1361007b2db0b0179df88b, 0x534594378580004d07581b0d41016d8f615026d541d1308beec7593b2a0395190e0246bd1e2f311608005053052c02cf2df5f2b446413261628c1d05154eba89eae9548508270a00ec23c67b1f8ee5454c2c00bc0009a0eb, 0xde000759340a60381486a546c002010eb3cb7d7cad11904c9858a3074144d7d8e0248a80da3c150b604d9cd284a86978f6550b6ce89845f764eca858040bcc1308b0bc02df507e13e23c38acfa14f495b01944605d5cac1, 0x58214c2a05619e2a00d89b0246bd1e58e454b6240aa75d44f574aa405039e97aa85b6744c22fbb27654ca83e6241bc001341d603951b000d41008759e5f239560ad11900a49930b0a8a9d7513d5d2b7ce8a9d0b0514a24cf, 0x99c3bc728a5666b04b401b54814c2a05619f3182a8a8136048d7a3cb1c8a96c48139b4bc3b8f303213c1f4c4802a49234ae07c0009a0eb0061bc3504001c43acf2a35f2394642d10524c9858a5600b7c5183a2a2b0186333, 0x5a20a49930b0a8158d78a802450837d0a0ee1a82015158014c678550c2c0153d9e5d44f57481b5489341f44c33e0f8001341d61a82000e21ca9ecf2ea27aba551b005bebe5688c80524c9858a307400ca8ac0618448309d1, 0xa6c02cf2df5f2b4464029264c2c5183a454b60e68f359e0f8001341d6038872a35f2b4464029264c2c2a01235e06d1e0a82841a8202db3a26117dd8eb276542b0030df4283b83e016818018002683ac072a319000c872f9, 0x28204282b609eae6c3587800c64de8140004d0759af1500395190e02450a97b005820f40bd0a0ac002063221251560586b0aa0009a0eb0361a8202db1ec2a04daa83a26117dd8eb27654072a321c048d7a3c5e622c1305e, 0x28c314eaed028000759340b0178072a321c048d781b4780640586a080aa16d9d1308beec7593b2a080298296016796faf95a23209930b1460e8288a54542a16c09b39a50953aea27aba526aa1a5e54472ac061844976890, 0x644d25f686204c22c8cb4e0b01c00a000b0d61c100002683ac1f00e546438091af0368f02f0460d4101541d1308beec7593b2a0c45400a6016796faf95a23201493261628c1d0a51368a953aea27aba5b10550acc394d2c0, 0x54eba89eae95f26bca88e558014186090224064001341d60395190e0246bc0da3c0061382300b0281a980040b3cb7d7cad11900a49930b1460eac722a150b604d9cd5d43d9542db3a20f44fa9a1e606427d862aa08204b19, 0x7002c001341d7638d780e5464380922a15050835040b3cb7d7cad1190c01542db5b006c4da3c0527349930b1460e8288530a800c2700b08c07c0a019534b042b0f36be23c5db350060009a0eb0d4a8d8004021d6796f83a, 0x3e4744c22225fc02d5386a0816797513d190be669d5b02806667a952743445b3ac04c0009a0eb0061a82000e21ca9ecf2ea27aba551af95a2321801843a334c0a33499e1e45b0f80320026992299e050001341d6a8d80050, 0x4768a96c34d56acd59fc080700009a0eb35e038542a321c048a10033e4744c22225fc02c353000816796faf95a2a9d7513d5d239c142e70756396c22a5b63e428af00a8320478470520009a0eb35e038542a321c048a1003, 0x3e50219f84607af08ca4caa06a40230001d6139a296a27a32265c4c6592f14abc22c64d8ca40508c000273458020f5f503e0006f0dfcce07a0009a0eb0d41015458e5b607c7b07e15000cf91d13088897f1af01ca8c87012, 0x54f6797513d5d2c016faf91ca2748931f488b00d78a8024508019f23a2611112fe016b44738285ce0e96c22a1f21457dd93b2a8ed6d0915e015126d2f07005c0aab60540f80a4cb9781e23f8462aa054000eb9972f06432c, 0x3a2611112feb1c6bc0922a5f764ecaadb5b08ed6d2d1600b7d53aea27aba4738285ce0e848a4d1900a40a8cf07134c0a3340f333c7c0b602a00265c4c9780f548ccaa06a401c0001d64d0350405b63dac707e68a0395190e, 0x248a926aa1a5e3216c2fbb27655964bc26ca4441bb7a06a401e80009cd149e8299960e25e29526ca4602829000139a293d9a756c0a4ca993000eca9252b144148002683ac273450d41000710eb3ca8d7c8e563e2a0019f2, 0x13ac7d7dd93b2a8ed6d0912849346401b02b1990e02911e87a3fd86040c641eccb5d934c0a0b6526eb40a8002683ac2734501ca8d7cad10d4c002010eb3cb7d53aea27aba4738285ce0e8488a80067c8e8984444bfac71af, 0x996cb25e1360f0a463fd03992081483199945f02937e07005c47bb702a0009a0eb68a038872a70d4102cf2ea27aba473aa3050bc02a3005bebe568ae7075638542d835e049151d130800d112db3e4bf87c851488b00b50e5, 0x438054001341d603951b000d41008759e5bebe47289d63e911601af150048a10033e4744c22225fc02d68aa75d44f5748e7050b9c1d58e5b08a96d8f90a2beec9d95476b6848af00a893550d2f190d1427015a12a54cb819, 0x21ca9c35040b3cba89eae91cea8c142f00a8c016faf95a2b9c1d58e150b60d7812454744c2003444b6cf92fe1f2145222c02d43944e9420168ec6401b6592f09b0785231fe64d860409558ca4862aa54cbc1666a556333f7, 0x76e9280990f6b702854b3574000c000eb268a8d7caa19972f148cc9a5f40d484ca0a4b44489f2a1219256c9d4949d2574d832aa1653b153713362917b1e8dfa2632d0320007593d190be54a93a1a2ed80b8002683ac0a80e, 0x21cc017c8c8a5ea9ecf2a15a2ba96fa4d27aba4738122848a8140035cebc0f92220741511dafe122b687c85101609a65b2c9780549b078522b0681cc961ca68a7a904cab02651bf0a405c0c9dd72d1303401611e59a573e4, 0xb361017ab055920acb5b4001c0009a0eb3a2611111f20067b919af1b1cbe46452f540a856897e45490c4d1c92646956524464eacc5280e000378da80b0003ac9a01b3a26117dd8eb27654351af1501016c2db5503d8072a3, 0x3ac09af90068ccf71a5488bd96059b4be054000eb26800d199ee54739ecc5975441a55baf85841eecd8405eac14ce2c95760acb5b40026000759340068ccf71843a27c91128701ca8e73d98b2e0315106956ebe16107b, 0x37a6081500000e5c01300000aae00e00000c00802000b500080100076800cb300400400002978008000034f002c001341d76380d8033dc8cc05af101c04d7c8c8a5ea8150ad12fc8a9218150848240b00300037819016, 0x542a802d0ea04ccfcc18df8420b0000268560a4000d51bc0981300029a376208260003ac9a2f95434bc1702c590ad8100001bc7b00d8001d604c01af95a2c022a0cb9c93c4fe019000a5684b1a9c93c544817000378ea816, 0x5400075934600b055017e5f2a869782e054abd5b0200003ac9a013600b04bc0c85f2b455017ea5f660a8a97b42c35538ad542b5987820620c9557953088ad98b80f45a0a69302ca134212080f0003ac9a00b2f14becc2f9, 0x36693914c5e8ba3f0020001d64d15b2f95434bc265985a2a80bf297b420aa84cc447ea4a854c50789187538653c6cdc782a0003ac9a01354043d5b1785f2a869784cb30b44bf297b423d68503c1d4da14f1970e6e608a183, 0x2aac17b2aa06a66d0215152eba9008045020591e220674a9ed0cd900a201868170dcbb00cca5037372524f59473d0261f317e5e0e02746b33381a05909a03c102c85b2c995b1e2088acd8b02a04c0a47522845616dc3088, 0x46f03c0a8004b27b4080001aa620c017d83a03c0010400a014004aa3de014001341d74becc2f90fa8cc021a5488bd96059b4be0100000b00400c759340274becc07d466bc4642f95a2a855017e486c00212c16762d456810, 0x5800a0350e75e015131197960b9d6f8e513a2382229a024aa0bb3770120bc264166c41700281584e8c91c235910064000d5208984c417d02a7c21f0064760400b40e02a0012ca3402c0006a9043006213080f02001c0323b, 0x6ae230100001d64d297d980087b8872a75405facf2ea27aba41406a1ceaa1bbc1601206c000031d64d00980b004be568b0054229d5017ea5f660021ee21ca9ecf2ea27aba4642604c2c6280ae2a001a02bd7726c3312aa44, 0x5d232130261631405715000d015e8355e5be3958f9dbaee4d866255488b001406a1cebc02a26232f2c052b082d4274892e70742440d8d82ac501fbc482c423c103bf6aead8088110005aa5c1562ec3625cba07ee1b012448, 0xa001a02bd06abcb7c72b1f3b75dc9b0cc4aa911600280d439d780544c465c52b082d4b9c1d0911b0558a00207ef1215b2cf04a0640000e00402c758130064d00ccb95f2b45802a114ea80bf52fb30010f710e54f6797513d, 0xabc76c3401168a171f9015660065bb80905f0251c23246a01402800016d882e0059100140000e0163ac098032680095017ea5f660021ee21ca9ecf2ea27aba4643005f2b45508a74c00480885c02ad140ccb94c2c6280ae2, 0x4100801900000805a0150205c088002683ac0181301c02c010043dca80bf52fb3043acf2f91cac7d53aea27aba4643005a2a8453a62488b001406a1cebc02a2df024aa1302619614058c5770aeb88cb93619941a80255, 0x4c0005ea9ba514ca9cd1db3165d5c52f544adc4c2a10ce12c102c21fa6a9905a554cc86cf1b904a0800002552b406bba9104a00284825525404329dc714094004aea0ea4d48d0104a0003dd9b2ea659bb020000410f801b, 0x538bd97c5545e80a41480025b5385e8e0a514ca9cd1ea3f4818329c57cbd97c33a4067990102967a0a9a120c44b1c8148002d8899a082a0008b12124090a0a40054e17a3a47012da514ca9cd1ea3ea8ecc597040ae15bd31, 0x746080002a36002f54dd28a654e68e94e3540a57b59b2a455182829000be19d2033cc809ec029001538700bd1d24b694532a7347a8fd2060c098642f95a228d9e891126d00130001d24b6a72a304c0803d82904c000702be, 0xa2d44d6eae13c2b95730520000109204d034130001aa60013000190c025c57886e9245811e972709972ec528a4c104ff0400005e82652aa6e94532a73474ae820b083217c8b01a2b4414a4d650786cf2e05d44f48f13a, 0x46e06c1317eb3cba95393d5d2321314c74a80805c82952b3fe84a93a0018c2bcb00501a873aa86e80b00482e8280d0001043ec0b8000d56e8024154121be8e0c582c0580021337405e0b00000905f1f0150005280a684829, 0x5e0150528e56105a98fae70740495430300e0200c8164a88dc0d82004c0d06c1762ace8e5cbfa1521b196aac7120514e8456f60200000e1d64d00180b004be568b0054229c02811336010038195407ba97d9821c0480b008, 0x680012c81402800255269afb2bd3b5774c740a822900280007580e02600c9a52f5f2b45802a114e0154a8119ff42549d000c6a80bf0043dd6608759e5be934ec85733731e582a75d44f5748c84c43449d2445800a0350e7, 0x8b3ee4fa8850135c23000514a327e045000128bb37708800278a8307c0006a8353160e20e83d0012a8c10380009644a8350000181a2ec63015e83035942a0eb74f69ee9ec1a0000289d27b035000a5014d099429e80a4f6, 0x9b3793304e10c581efc1e1582e0b8bc209a0023ca088dcfd07684e000930e1a6809a21a27a088dcfd07684d000f7c563a47a03b4268009af2812604a000128bb37408e001763180aeb8833506a015781f4a14e922535044, 0x664c8d6024727aba473b135501e91f0fe9600400b03d9104351d8465283449d029a133fe50a930ae9ea804890c69ac23cb90949de4f83750d3f0c7c1e2e3049b780906e0025c4b90941354304a00012a508149f6a08e9505, 0x9fea543304406e00257847528a4e7fd000c611c0004a95ea5284cff527400ec8636e8e24a004a00015d715069ff402af2950cc76dbbb8c280128000d53160e2078460003786a9046752e13c0b90687c11b95db4367575101, 0x1b104a3747c2c05851dcfa08e0006a8441da362093743160bde2c7d090110003a4746130bb3740880006f0d5208cead095db3aba89eac048eba473b135bcaa03d4b04f02e65c03446e7c01b8074761181504a9729c423857, 0x400d00a83746e06d5b02700a0006f0d52085a8aeda1b3aba880b2327a91d748e7626b795407a47c3fa584b84f12bd4a0d12740a684cff942a4d3d5003b218c2207e12c11c16176972fe83602759f11845089a0a09c000ed, 0x9c95dabd8ba24eebc040001d604c0580e26800801af95a2010f706a600a80bf52fb3043acf2df54eba89eae905039d7383a122bc02a0c814a04950a4414e3956026263e275841122d40154a81198e66e7f8b90ae0212d2fe, 0x4f12e1752871604f66cae9abb2966dcf517e4b899ce4aed5ec5d12775e09c000d520965d51af95a2c01608c8154574990420d49358729a5801f0d6aa76176799d97f5d45089ea78970ba5438b09b357652cdb9ea2fc97133, 0x5405fa97d980087b8872a7b3cba89eae95f2b44643003369800882700000c9a0eb00aa80bf52fb30010f710e54f6797513d5d2be568aa1190c00dd00804e020001041aab06cd8aa2ba1a96db0e53459c6a07c55450953d9e, 0x50ea057f23b18aa56584c73373fc155094b42e549842a0076431b8905850421000052bb2bb85750b41a47a83ae75bab8572084000018eb2680080980b01009d30cc7172014021ee5405f862c3e0689681b8001d64d001808, 0x2e50360f04408e579f702c00035423847000a586e0470003546f1470880009a0eb0060080581395e010f706a600a80bf52fb3043acf2df5f2b4553aea27aba4140e75ce0e802ac161cb018629a5e0150640a5024aa126aa1, 0x2680080980b95e014021ee5405f8628c8a5f660872a7b3cba89eae90501a873af014a1080b819024059802df5f2b457383a582c396030c02266c5c8299429f24526d52b3fd50d0952740031cb053415154488058434a08d8, 0x2f4265819b9fe0640b293173400148639429f24502c0900e41704a6e9050048110004d0758130087b83530000ab054d52fb3043953aa02fd6797513d5d20a073af00a85046c17281a11023bee094000820f7090000018eb, 0x4c22e4028043dca80bf00818aa5414d099ff2842ba7c4f40467b01b0220009a0eb00602c0104295e010f706a600a80bf52fb3043acf2df5f2b4553aea27aba4140e75ce0e802ac161cb01860c85e0294092a85423154a811, 0x8dd3eca0a1e8900b0000032683ac0100b01c04c021ee0d409d30caf0af41aaf30000ab04042e2a006558c2f95434bc345985a2a80bf24d534314ee90e54f6797513d5d20a073af00a8dddc614102e000018eb26800805827, 0x1d64d00100b026a80bf0043dcaa0040274c32c16d81102e07e97d9821c048178090d52bc2bd06abcc0002ac15c5400caaf95a29354d0c56307741b81bb3cb7d53aea27aba4140e75ce0e848af00a80a86fa3b4700f822c26, 0x1d60380580201009d30cb01914becc0043dc43953aa02fd6797513d5d20a0350e75e0295802df5f2b457383a00ab05872c0618c9048aa85b604657d770aeb8866506a01578ca81701207c1605c05d1cddf88f0220000180e, 0x5460140000b0044d07580e0074bd505982fc010f710e54f6797500501031413a6198e044100120080000100b4a896a1f0120003ac9a00201609d308080087ba97d9821c049500370368dc088155fc01c0c81604c04400134, 0x200582103a0008dcf82198d4108002594280e8001045380dc00028040a941600000a4d0100980500001013456e09c0000526965c100000083ae7381f0000209a0eb54405c00008268ae00880000a4d2cc0080000109a0eb, 0x66210c0000502e07c045a554d67969a2322ad09120420000d41c40d0700006a8380700006a83506a0025c578372094128009712e6c3b1986e12c12b15a0ca55762e25c6759c40250003786a90487c574d52db1a89840383a, 0xa0101b9ee5a60aed2aa627cff01705c086c803559e2a0b54d78161ecb6c0cc932c086e12c6f3c71d43fa0d75d1a86b082794ef01a8350003ac0b81f0100a00202700a044f73200d40ded2aa6b3c5416101a5a6bb820843, 0x34b4d772d51ecaa0260d6014f29bc8978640f01db310140000100b0080b82e41978c35826000008eba0107f0940000b81f05009c0280b0860dcf72d3056b547b2db35e1f84b49606a37c1a8000500080581703e02016027, 0x5aa7b8d781646e0e02ecc702569590aa6b3cbace132004a4f8132d30560e87b2db9612bd8c0575c4b8e8350007c3482293b9f61081a84a74a028050001d60140b81f0100a00201104e7b99006a06f6955359e2a0f1821ac2, 0x563d96dbc812e1fc594304700d62f84481a0ee6ec894da4ae4bbdd1040d40002700a0ad3595a92e0ec0003585a71136cdd06a0006a8de28c0d40002704000c0400e05002c0101100a05c0f82c0090f80dd5d4c201c0c837, 0x8517c1f0001bc71c210001bc5241f00004e044140200060200280e03e0100100b02f57530a959fe1766381206e7bad2b2154d679759c252740066b2004a2e414ca14f49f02b8430d45416101a03206cd7ad546e058132d3, 0x98e04ad2b2154d679759c252740066bbf26ec80128b90532853d0573bc19c240430d45409f2d30563d9542db960f0e0987e12c2b0f1809850dc11c42507d24cabbf22c02ae7d4fb9a8a1135d0576209042c750480000103e, 0x15643da83b187a088a1c4099c58059cfb04200136a6b9ba130000020160b82e0df471040210000220800182c0100380b81f00a0a00100b00809e1f55d4c201c1c80a06a170170190367b8d78375aa8dc0b026070a567f85d, 0x1605c028280040100fc3e3dc6bc1bad546f5753080702c0640d86a5a617663812b4ac855359e5d67082180a1ec25d6d87f0770342384405725d090825500845903906aa567fa93a004dcef0b90521219015027c0fa1a3f2, 0x60200701f00a0a00580202f0f81b9ee1ed57530cc7164b6c3fad512e6bc038190368dc0b0260701080505d02569590aa6b3cbace132004a2e414ca14f410c351505840696982b92e20810c897ba4ac1080005809c07008, 0xb4ac855359e5d67099002527c098352d35dc0ac7b2db9602e42e0480720b80529505277949cff9434002ba7c4f44dc66bbf06a0902103e7e42ac8784c042eac6b3a20fc258563f57622161d06d282afc0500000809c08820, 0x9b00913b27faef2d25e2745033d2ba02e00161a5327e9f13d6b4d5d1320900001e13cc017caa15a229c108001d609c088200060200700505002c0102c02e07c0201387c06eaea6100e0641bad53dc6bc0b23707017663812, 0x5f080d9d02e0004106f0d55b66a8a700c250a8d7b244406ce8170009706101731e9c93601227c0480003cd8698c0b81aa4594f3c542d77978a0417000970610e8d8651aa0e5a29150a18281d069f2a041a800970612c34e4, 0x646d4190001aa3788215d3ca674d28351a80c9150390004106a8de3a26111155c2ba350b3a092e1304191a20640006f0d55b65397b12806a0006a9043a3319379842be57543d015020b86a2c42ce8250fa2a477198f2970, 0x4545085702eab883803ac63583e66c26f3e2708170001a95a450a614448ed0fc6605c0006a9041bc576c34b8976744c2024aed3a936a2105c8881c832354b6c6a20945450907501048000820d51bc574d28351a859d15170, 0x3360c9008b039f2941a80000266d009cf325294190001aa078d28352cebd8b859b4bec157a15403ac100609e03a000820d52be574171a506a59d7b170b3634d8280c2a8074170001aa378821843a3638ae9aa3cab6c6a209, 0x1914bd68ac0b304c89e19a61b686ceaea27aba4191cf1612940e8001bc3548215f2ba0901727803a6a96d8d42ce0840083f074c71512d2b30a8d7ca445a2b009e30e63eb7582da11d00d5748010003548215db3a0053c03a, 0x11a090000575c4c568350052b57911c960480006f0d520857c10a782ba66d00a8103aa8e73d98b2e2615c2a256e52006b1c592074000d5208379804e72ba0ac16ad3686d00060aa50e034068001bc35482021970c017ca44, 0x97361d8c82484c0bdaeb1878c3401200027c0b82bcff52a3409cba578c3601700027d2bd4a5099fea4e8013719ae89e18d805c002584b80da2bc4b4b984d61c1231905a00263cb02ac5ba1722806225c124af0ce779ab43a, 0x970090a082f630f1868024000a5284cff52615e803c319a0bc002c2038291920a654a4fa5c02405ea50ef5099fea4c2bd0026e335d111f20b1701200027cbb18c0575c43428350078d579119382ad259fe10505e002584b8, 0x8c91ac88064000821a53e00180a4a1052bb18c057a0ca0eb74f69ee9ec0a0000287d67c0140003546f1045840705232454c574a42a54f098663cb8ab90f803a5446e7c00801691037d1c00f07a0941682e048ba018800]
private def c_0_4 : List Nat := [0x6315dc2bae25c6340ec506a00efeaf13b11488dfe4448de47c04b880640003694105a0b80002f630f186802d0004106a8de584070523242ba52152a784c32e2ae03d0640d41682405cba0120000d60d6440350012a91b035, 0x2909e130cb0971570120103947ac0323708c0b816a940ce77a84cff52615e8013719aefc468322ad11c57ba220a47e3e38b012024002949600be098af012e2819000584071848a46492c01907e2ac0b41680054c4fa582ec, 0x54739ecc597130ae1512b754a52006ac95b6aa07b2d3b4b69890aa6642b42cf2fd2a045584ac22d02985220334a0717e3310820c51da5a04a0500498830003e0781046e018008001aa378822c2038c245232454aa989f15d, 0x612bf56809461428998abf68498403ad502c8dc0c81b91037c1c04398e04990aeb3840949f02b1ecb6e57b185c4892800d208a4ede54fb0941d1444999f842517ccf00c0006f0d520857c10a7800207530cc71732e00f15d, 0x2b501006800008025d880d77c580b0cfa0120006a80d01a0012c8db01a0000f88710d3ec04800022080070032680080580804e0147582802e07c160043dc1a81bb205a6bbad2aa6b3c5416101a87d574d783a0ba02800823, 0x5fab404a30a144cc55fb4200eb540b23703206e4423821a37c9f02b1ecaa16d80901b0342204701ed94af3f279a2ac4e0728093f27da1250910682a110120000101102f0f9f6022108d8dee0361393f00780004e0141580d, 0x5273fe8005726e335e43ab0122b1d102f1ac0340000326809c7582800a0380f8080580080580402f0faaea6152b3fc1b9eeb4aa982ecc7024c86cf2eb384a4e801373bc2e41486a640b4d77150584068d783a01400411b09, 0x24c85759c204ab551b80702c0640d8b900c0a406ca19129e80680004e04414020006020028020160381600403e05d30c3eaba1766381206e7bad2b2154d679759c26400943515027c01c0c81b35eb551b81604c3da58295, 0x5a0251850a22a0b080d1c204a8dc0c81b1720a404ca19129e804800022080070270064d0040050080b01400201605c0f8eb87d574f71af0741a81bb205a6bbad2aa60ba02800823612bf56809461428acf15058406930cc7, 0x563d96d80d12e1fc04b189328900480002208007003268010160eb0500200b81f04e0140580206e7b87b2db87d5753080798e0343fad3056174095a5642a9acf2eb086b54d781612f25c4103a0d4c817700a00208d84afd, 0x8731c09321b3cbac158f65b6c600322412e1fe4c80600009c01934010014020eb0580a00b81f00402e1f55d3dc6bc1d06a06ec8169aeeb4aa982e80a00208d8489468498403ad502c8dc0c81b91037c21cc7024c86cf2eb, 0x4abad611c2034028008236122517eb0a5a0288048060529ae50c894f4018000270064d0040050083ac1602802e07c0100b87d574f71af0741a81bb205a6bbad2aa60ba02800823612251a126100eb540b23703206e440df, 0x3e01413c3eaba018540fd4660316107bb361017ab055925ac15b4000c000058080400440700504e4d0020030040b01401f1d605e1f55d4c331c090070ba2e4f7037036064351af5a7695902d502c0e9772a66428decf150, 0x3360340000900f31c0500000c02c012810120000300b50e01c00002006018038aa40266c030001d60100980303e0809a02700a0200303397261a5284986f15272018b213c42f87bb365d4c736e00e000010111d64d00b804, 0x1c024038100220140459b0f75e21b84b4932e4e1175025404cb067526dd80900002600c088050120203dd789725d425c37b3615d712e3a0cdccc98120000240380e0600400000d0162e4078000140340900a00002403803, 0x4660317ab055925ac15b400180001400a01203c0381302002c1380d0080140f80802205c030120681ec202d535e8751ba3b028048001041aa3780a014000634c294e0d5696d32dfb3c541610fd3f47c20781400004c05003, 0x6420900001602e0600fda50440000e81e616084000140860780001904e0141581d000058028185a60640001406e060000143dc0580001204e044028fd02800006004584048000071d64d00b80403e0141387bb36100091ee, 0x560351b8260000ac168060168ec1700003005c0f805050b541680002c6bc1580004c0500681b0360001280a01203c038130200d0130000420281202604409c088280400200280900e00c128250000581432004c00011016, 0x20c00e02c03e05c198230020000e2cd066000090050220700e000044021530300000ac010030080409a0320020040001b05c0980a03005a0c41902a0540000a00b00cbf81900001201e580310000580c2a80600001302d, 0x1d6b4001800046089850140000c81681400e02c0102b01a0540100000c0d00096a06a0000181c57e0d00000100605c0fafd006000118036840180002b00400c0b00700c0b41f8030000040b81f12808c00001050c2400800, 0xfc2593d49384b238b00030000280480e384028000210480240282201404003aeb0140000b0185b6054000160303d80680004c06c1900d0160b82300b00000c0901c6620500001204e0140d0120000500b80314400c00003, 0x404c0080602e07c088100280740f00c0080940582d01a0c401caf63015d712e3448dca803704163481e49678c2580080001e0400380900807c0b80202a0b4068310140741281e0180481303200606c170330320a417ca1, 0x52602800003020090109de00c0000880504209003809050080150010100880b81f0600b0010250092bd8c5770aeb89719d8a00e1dc40d22762c48fba50060001802c27c00800001068090099410020000283504001c0482a, 0xe000018090ae0180000301201e7f80300000c03a950060000301f02e004588010000181603000247c02800006040008210480a81402000a045ae801000018008080540880500b7160180000300a044080670160000180a, 0x50020180400404a00801ba20020000381f02e00c6680300001c1802c0064dc0400001402403d00]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4
private theorem chk_0 : checkSymLeaf 946323 64160 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1569 107 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 64160 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
