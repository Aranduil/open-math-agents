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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 480904) = true := by decide
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 946323) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,5,2,3,4,1,6],[0,5,3,2,4,1,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 428832) = true := by decide
private def ptags_0 : List Nat := [0x6a563000331630001b1630001b063, 0x496710005947101c01b18b00078563, 0x59a710005987100049871000596710, 0x59c7100055c710004dc7100049c710, 0x5a4710004a07100059e7100049e710, 0x568710005e67100056671000526710, 0x4968100059481000554810005e8710, 0x59a810005988100049881000596810, 0x5a08100059e8100049e8100049c810, 0x5e8810005e6810005a4810005e2810, 0x498910005969100049691000594910, 0x4dc9100049c9100059a910004d8910, 0x5a4910005e2910005a0910004a0910, 0x5e891000568910005e691000566910, 0x4a0b100059cb100049cb10005a4a10, 0x49ec10005e6b10005a4b10005a0b10, 0x5a4c10005a0c10004a0c100059ec10, 0x4a0d100059cd100055cd100049cd10, 0x59ee100049ee10005a4d10005a0d10, 0x569310005a5010005a4f10005a4e10, 0x5546180049461800454618005e9310, 0x596618004966180045661800594618, 0x45a618005986180049861800458618, 0x45e6180049c6180045c6180049a618, 0x5e2618004a0618004606180049e618, 0x568618005e661800566618005a4618, 0x5548180049481800454818005e8618, 0x556818004968180045681800594818, 0x4d8818004988180045881800596818, 0x45a8180039a8180059881800558818, 0x59c8180055c8180049c8180045c818, 0x5e2818004a0818004608180045e818, 0x5e881800568818005e681800566818, 0x594918005549180049491800454918, 0x458918005969180049691800456918, 0x45a918005989180055891800498918, 0x49e9180045e9180059c9180045c918, 0x5e691800566918005e291800460918, 0x49aa180045aa18005e891800568918, 0x45cb18005a4a180045ea180059aa18, 0x5a0b18004a0b1800460b180059cb18, 0x49ec180045ec18005e6b18005a4b18, 0x5a0c18004a0c1800460c180059ec18, 0x59cd180049cd180045cd18005a4c18, 0x5a4d18005a0d18004a0d1800460d18, 0x5a4e180059ee180049ee180045ee18, 0x5e931800569318005a5018005a4f18, 0x458520004565200049452000454520, 0x45c5200045a5200059852000498520, 0x4605200059e5200049e5200045e520, 0x5e652000566520005a4520005e2520, 0x49472000454720005e852000568520, 0x45a720004987200045872000456720, 0x59e7200049e7200045e7200045c720, 0x56872000566720005e272000460720, 0x458920004569200049492000454920, 0x45e9200045c9200045a92000498920, 0x566920005e2920004609200059e920, 0x59aa200049aa200045aa2000568920, 0x45cb20005a4a200059ea200045ea20, 0x5a4c2000460c200045ec2000460b20, 0x5a4e200045ee2000460d200045cd20, 0x49462800454628005e932000569320, 0x498628004586280045662800594628, 0x45e6280045c6280045a62800598628, 0x5a4628005e2628004606280049e628, 0x5e862800568628005e662800566628, 0x456828005948280049482800454828, 0x45c8280045a8280059882800458828, 0x5e2828004608280049e8280045e828, 0x5e882800568828005e682800566828, 0x49ea280045ea280049aa280045aa28, 0x460b280045cb28005a4a280059ea28, 0x5a0c2800460c280049ec280045ec28, 0x5a4d2800460d280045cd28005a4c28, 0x5a5028005a4f280049ee280045ee28, 0x49473000454730005e932800569328, 0x598730004587300045673000594730, 0x4607300045e7300045c7300045a730, 0x45ea300045aa3000568730005e2730, 0x5a4a30005e2a300059ea300049ea30, 0x5e2b3000460b300045cb3000568a30, 0x460c300059ec300049ec300045ec30, 0x5a4c30005e2c30005a0c30004a0c30, 0x5e2d3000460d300045cd3000566c30, 0x59ee300055ee300049ee300045ee30, 0x5a4f30005e2f3000566e30005e2e30, 0x45aa38005e933000569330005e3030, 0x5e2a380059ea380045ea380049aa38, 0x460b380045cb38005e8a3800568a38, 0x59ec380049ec380045ec38005e2b38, 0x45cd3800566c38005e2c3800460c38, 0x5e2e380045ee38005e2d3800460d38, 0x569338005e3038005e2f3800566e38, 0x45ea400049aa400045aa40005e9338, 0x45cb40005e8a4000568a40005e2a40, 0x49ec400045ec40005e2b4000460b40, 0x566c40005e2c4000460c400059ec40, 0x5e2d4000460d40005dcd400045cd40, 0x59ee40004dee400049ee400045ee40, 0x5e3040005e2f4000566e40005e2e40, 0x5daa480045aa48005e934000569340, 0x568a48005e2a480059ea480045ea48, 0x568b48005e2b4800460b480045cb48, 0x460c480059ec480049ec480045ec48, 0x5e2c48005a0c4800560c48004a0c48, 0x460d480045cd4800568c4800566c48, 0x5e2e480049ee480045ee48005e2d48, 0x5e934800569348005e3048005e2f48, 0x5e8d5000568d50005a4d50005e2d50, 0x569350005e8f50005a4f50005e2f50, 0x566e58005a4e58005e2e58005e9350, 0x5e935800569358005a5058005e3058, 0x5e3060005e6f60005a4f60005e2f60, 0x569360005e706000567060005a5060, 0x566e68005a4e68005e2e68005e9360, 0x5e2f7000569368005a5068005e3068, 0x569378005e937000569370005a4f70, 0x99062010890620100569380005e9378, 0x89462010b9062010a9062010a106201, 0xac462010a44620109c462010b946201, 0xb9882010a188201099882010bd46201, 0xac4a2010a44a20109c4a2010bd48201, 0xaca22010a4a220109ca22010bd4a201, 0xbc883010b5622010b5222010b4e2201, 0xa9ca3010a1ca301099ca3010bd88301, 0xbd8a3010bd4a3010bc8a3010b9ca301, 0xa4a230109ca23010b50e3010a48e301, 0xb5623010b5223010b4e23010aca2301, 0x9a0c4010920c4010bdaa3010bd64301, 0xbd8c4010bc8c4010ba0c4010a20c401, 0xbd904010b5104010b4d04010bc90401, 0xa24e50109a4e5010bdaa4010bd64401, 0xbd8e5010bc8e5010ba4e5010aa4e501, 0xa4a250109ca25010bd925010bc92501, 0xb5625010b5225010b4e25010aca2501, 0xa25060109a50601092506010bdaa501, 0xb5106010b4d06010ba506010b250601, 0xa4a260109ca26010bd926010bc92601, 0xb5626010b5226010b4e26010aca2601, 0x9a50701092507010bdaa6010bd64601, 0xa4907010ba507010b2507010a250701, 0xb5507010b5107010b4d07010bc90701, 0xb5127010a49270109c927010bd90701, 0xb4e27010aca27010a4a270109ca2701, 0xbdaa7010bd647010b5627010b522701, 0xb5128010b4d28010a49280109c92801, 0xb5228010b4e28010a4a280109ca2801, 0xa4a290109ca29010bdaa8010bd64801, 0xb5629010b5229010b4e29010aca2901, 0x628831105a883110bdaa9010bd64901, 0x5a8a31106b0831107ac831108288311, 0x7aca3110828a3110728a3110628a311, 0x8ad4311083ca31107b4a3110730a311, 0x8b5831108c1431108b9431108b14311, 0x628c41105a8c41108c1e31108bda311, 0x6acc411062cc4110828c4110728c411, 0x7b4c4110730c41106b0c41107acc411, 0xbad4411062d4411083cc4110838c411, 0xbb984110bb164110bc1441107314411, 0x62d45110bc1e4110bc1c4110bbda411, 0x6b165110bc1451109b1451107314511, 0xbb985110bb585110bbd65110bb16511, 0x62d46110bc1e5110bc1c5110bbda511, 0x7314419062d441909b5861107314611, 0x6b164190bc144190bb9441908394419, 0xbb584190bbd641907b564190bb16419, 0xbc1e4190bc1c4190bbda4190bb98419, 0x828e5190728e5190628e51905a8e519, 0x6b0e51907ace51906ace519062ce519, 0x83ce5190838e51907b4e5190730e519, 0xbb14519073145190bad4519062d4519, 0x6b165190bc145190bb9451908394519, 0xbb585190bbd651907b565190bb16519, 0xbc1c5190bbda5190bb985190a398519, 0x839471907314719062d47190bc1e519, 0xa49e7190941e71907b5671906b16719, 0x8290621072906210629062105a90621, 0x6b1062107ad062106ad0621062d0621, 0x83906210935062107b5062107310621, 0x73146210bad4621062d4621083d0621, 0xbc146210bb94621083946210bb14621, 0xbb5662107b566210bb1662106b16621, 0xbbda6210bb986210bb586210bbd6621, 0xaad4821062d48210bc1e6210bc1c621, 0x8394821073148210bad48210b2d4821, 0xbb5682107b5682106b168210bc14821, 0xbbda8210bb988210bb588210bbd6821, 0x5a927290bc1e8210b41e8210bc1c821, 0x62d2729082927290729272906292729, 0x731272906b1272907ad272906ad2729, 0x62d4729083d27290839272907b52729, 0x939472908394729073147290bad4729, 0xbb1672906b167290bc147290b394729, 0xbb587290bbd67290bb5672907b56729, 0xbc1e7290bc1c7290bbda7290bb98729, 0x8394929073149290bad4929062d4929, 0xbb1692906b169290bc149290bb94929, 0xbbd6929093d69290bb5692907b56929, 0xbc1c9290bbda9290bb989290bb58929, 0x72928310629283105a928310bc1e929, 0x7ad283106ad2831062d283108292831, 0x839283107b528310731283106b12831, 0x839483107314831062d4831083d2831, 0x93d68310ab5683107b5683106b16831, 0x8394931073149310bad4931062d4931, 0xbb5693107b5693106b169310bb94931, 0xbc1c9310bb989310bb589310bbd6931, 0x72928390629283905a928390bc1e931, 0x7ad283906ad2839062d283908292839, 0x839283907b528390731283906b12839, 0xaad4839092d4839062d4839083d2839, 0xbc148390bb948390839483907314839, 0xb35683907b568390bb1683906b16839, 0xa3da8390bb988390bbd68390bb56839, 0xb41e8390941e8390bc1c8390bbda839, 0x839493907314939062d49390bc1e839, 0x62d494107b5693906b1693909c14939, 0x7b5694106b169410839494107314941, 0x4908200041082000390820bc1e941, 0x540820004c0820006908200061082, 0x3a1020006e0820006c0820005c082, 0x539020004b9020006a10200042102, 0x3b202000649020004c1020005b902, 0x4c2020006b2020004b20200043202, 0x6c3020004c30200064a0200054202, 0x6dc0200064b820004c3820006e302, 0x6510a0006c10a0006990a0004190a, 0x6298a0005a98a0004a98a0004298a, 0x6598a0006518a0006c18a0006a98a, 0x4c38a0006e28a0006c28a0006e18a, 0x6e1920006c1920005c38a0005438a, 0x543920004c3920006e2120006c212, 0x65b920006539200064b920005c392, 0x6c29a0004c29a0006e5920006dc12, 0x5439a0004c39a0006e29a00064a9a, 0x65b9a0006539a00064b9a0005c39a, 0x6e3220006c3220006e59a0006dc1a, 0x64ba20005c3a2000543a20004c3a2, 0x6e5a20006dc2200065ba2000653a2, 0x6e32a00064b2a0006c32a0004c32a, 0x653aa00064baa000543aa0004c3aa, 0x543b20004c3b20006dc2a00065baa, 0x65bb2000653b200064bb20005c3b2, 0xc000000040006e5b20006dc32, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0x14c0000013c0000012400000114, 0x1ac000001940000017c00000164, 0x204000001f4000001dc000001c4, 0x994000007740000055400000334, 0xbec00000bd400000bc400000bb4, 0xdd400000c2c00000c1c00000c04, 0x10140000100400000ffc00000ff4, 0x10440000102c000010240000101c, 0x121c000012140000110400001054, 0x123c000012340000122c00001224, 0x12740000126c0000124c00001244, 0x136c0000135c0000134c0000132c]
private def c_0_0 : List Nat := [0x760001d93b376874ce980075eec1d89d375e001d33787f4e9dd40007ecfe1d38007eadb9d3000796769d1ba4392e94003a6748e90003a7750731d2000746e91d1800748e94e63a4000f39e83cf3b4768003cb798f34ed3cb, 0x3b2001e2bc63b0760001d83b2f28ec00078ef25e41d8762001d43af3a6ec0e79d7000ec5d91cf778ef4eb9cf0006f1c23ba3aeec8001bc76273dc23bf774759d8800780ef1de9d6762001ff1bc37ae30de0007feebcdb1d3, 0x667b92824e04c7bc000253dc7b8001ee3de7c0281ee000094f89f23e6140198007bafa5f53eb7d8fb5fa033192ec9131e804a0940013d20e190fcbb20003246d0e742c324003e97ba0cc4b0e73be0cc003b13b0e8dd21c6, 0x4ae960d9a4300094d2a255366908001ee066905210144820012224548c5e12100048290921978482000f79f03e27c8f980032a7c9288263e4000199ee04c0980019532c948f90003de7c0cb1f10000ccf724f49a098f8000, 0x43c0011722f460579158004568b11695e43a000401ef32c7c10e0004368710e931436001211db48290deb244192ec9eca0a100914003d67b0f5d220007a8f552180004a76ced8007a676ced8003dc0cd2124306890800256, 0xc877c4b13d3f2870861323d487c28a133ce058669ec43e000129df3f20d8839ea43e0010f21b422848652110000ccf72474900510e00043c86d0ea2b2102580024212c9150da1c44c1910ea2b2108783200043c87d10131, 0x500e11222d0003709f1e74120a11600043c86d192312108780022044c880002423b6899050e744c001209db4840944b1e00c84f50e1f946e39cefa1143e7ac288383d4850850183cc7b065a20000905211db04a39d089e0, 0x3b8001211db04a770af2201ce845161e00c87ac85a2e1b63e4ee8683f6470992354266d0ee0004401990402745c001211db04a39d08a2045a7acf38cd1f27b03302706c0591a1dc000094f00643d4798ee1320cc7ec33000, 0x4223347ca153d81981383502e8d00b8000667b92ca5a0688bc001db4840950f2201ce7a1089dc4388b8f59f819a3e43302706c05d1a1dc00079cee90b0d07e0fc0000320a01c23545c001211db1ce8451022c3b80a01c235, 0x440780321eb02e0d4f39dd27c42c341ec3f6470992353d46cc1381646805c000253d6780320ce4223e41a8cd06a00012a1e02e7acee22f4407b03302702c0d51a03500076d208da19c7e4670003b6904129eb440870fc0da, 0x43c8800b8280a27a81aa094480dc749ec4224247d1e602e000129dc02e0d4289ea4400a117a1e2bc7980ca353ee0dc341ec3bc32c1a80027c0650e019000094289ea4400a1179312647b10b0370328d41a80004a77117a1e, 0x438784ee22f43c8803306827c060bc2243d87941a99612e7d866109410198002354284703400048276c129e00c805cef8da438784ee22f43c8801b9b33d87944c8352f07dc858ce4124703300046884c8d035000094ee22f, 0xc82580b93d3f2880860ce23882434000482094f006412c05c9e9f93d6430671e70cc000eda4104a880f006443c771178173be7846d21c0cc7ac990ce2387a8f393e2168d4f61b302c0d40b80048276c129e00c805cef8da, 0x4820941a9e00c82580b93d3f2880330513d44288d0cc4100dc0024104a76d211e00c82580b93d3f2871101df1ce8bc3306806e060bc1e506a25cfb10a1988208d035000908ed9df1ce8bd0a1f706e264f2837000904129e0, 0x3b69086f866000908cf03700005c8a835000904129e00c82591001727a7e41ba1106a7ac8621f23879d1222f1d205c0024104a0dd088353c01904b01727a7e50e220050144f510a23488cf30cb1d07b1178180708d41a800, 0x1ce6507c8fa0003395e8f9000904bb0e7000338fc8da00005c5d90744c3386700002e460f79f032c3380024102e2edd90cc00005ceda1d456f592189612e1945d80040480d020bb12e000ffa004022ec4b00002e45c34000, 0x3dc0cc2504a00025dd23a312c2b4223af3a642c5a10b0000953610b0007b819844088001d23a32124288500021425c850003dc0cc1284412cffc1c89f15a9a485000378e28848003e6e94341d906a1906607e0fa369132ac, 0x39c745c1976000908cd973000908cf9620003399095e0009045d93d264001211992380005d8171f63ec0001717640c818003b605c620c400076d210dd1ba001209732340012096222e0012119d22a001d79d321612886000, 0x750455d29810d00dc331d922e469a22fe1ba31081ac71f6664ce9622e6678ee194332000673063b800064ae633c0000b9db482908648c90003390b19d0007ccec91c750e94343a606e4c873a26328578b117372a5d8cc800, 0x264898ca1de3c0e0cb21e15ee3eccc800648d109d1e10002ed2093a274001209642c8001d1ba474c6f9ca9d43b0719d89e00005d8da9de000e95d30375fe764ce99e2c46c5ca9d13ba00067310362001211b133c000f9ba6, 0x3e67641aba52f8d48679175d0bfc641e500076c0b8c8190001209db19e33c0024235c6b8001db48438c7180048259cb38004822ec9b1dd000904ed8d11a2000f9ba574c0dcec8350d03e88517c218ea0c6915332bfc8e1dd, 0x35c7948490a760190661e61b4898b499372a5c8f393b1ac7a8f3000192b74f50003b69046b0d60002ed2093b2760017fafd25679c000172564ac002412e45c8002412d25a4001f33b2e98c6967356d30f30004846acd5800, 0x3f27ec000c95c07e4000bb4824e49c80048276c6a0d40007cc662260c8630898783d87e0000ce5767b00001722644c001f3198898321103041b8f39eb0003395b9e700005c881100007ccec98d06ae95d30d13ba59da60e3, 0x3e65f08e36a3fe000f99e63b26341aba574c7957f92420cbe88ab2c6984e8f280002e2ec8310600005c921240007ccf31d931a0d5d311a69838c8a9e5212429d80641981f4d58da1ce7acfc3471a84e4b91fb3ca0009d8d6, 0x192a6d088003e6665d2ba606e764c69153fe469a62040007cdd2ba606e7641a98d3ca455a613a658418ff90a126189561ff0002ec310620009084989300090844a010007ccccba574c0dcec90a218ea0c69e522a7fd00000, 0xc8369d32010fa665d283706a85485aff2d2490f39ff0007cdd2ba606e7641a9ff6f0ea0be3af3a61288587d402a9c922ff5584703134564a4cc858004822ec99933000e95d30370cc7649d8d6422704b115e6824190a800, 0x2647fc000c95c4664000bb280500001db4823646c8004825a0b40001769049e13c0007cdd2ba606e198ec9994001906607d40236913193408de0be1ff1c847108b452d245c8590b00076d210e41c8000f99d940033113193, 0x266854001f33b25f1d290b278e981b8e4238c94a02041984c88619d750678b11de72a810001f374ae98859681b24f0331d906a898c99993fe5dd001ea1fc810000bb02e3f87f00019cc2d000004825dcbb800382588cc99d, 0x74c199caa1675e74dd810c0c81f500a111da874e7a1e0007ccc68f75d0874001db1ee3dc001db1da3b4003a57507790b0003e6764be3a52163649e3a606e3309910c33aea0b118d22a7799636a3c0e549d0dd2e664d64353, 0x7cdd2ba62165a0ec835408424853b00c83303ea012e2369132a75845dcc99241623e5020004825c4b88003e6e94858d9278e981b9d92f88110aa26326878e096268250192ac81ba810001f33b2855131932f8e94858d9, 0x3e6811d290b42a650ec9930d00d43207e0fa3e50f0003e6e95d31812d089866132214430ceba83165c4ef1626b2854001f33b2810c9a26198854852040007cceca041ac4edd290b1b24f1d30663fe878850640fa80508a04, 0x28c5180024232e65c001f374a7648593c4081a10a9933288788510c43e42c003a574c0ddd41de22a781cab832c466ccfb4020687c000ce64067c0013233a7c4cd99b0009085d99b336001fa97d33650cc119f290c88cd800, 0x2460000b92a25400192133684d10b3a200007cdd43a53bc781c198b74c6043413a206548a321e64e590d61ab32ed910f8004846b0d600019cc3d0f000176548a9000750e95d31682e2d1cd59976844cd9132428c810000bb, 0x2d27ed93afa1fc8dc00017176408810003b605c618c30003398fa300007cc85ba674a704c09d92f862dd418d40887cef1e00d00d5101ae3568ad181672d28790f800684d1cb0230000904b01600004a891b194560000b923, 0x5fe45c8d3531f4001211b2364000f9ba50d07641aa1f0c81f83e8fa1b43e4bb8fa0007cdd2ba6302428863a8316778f0395382e0d0f97346e6749921f0007cdd43a53bc781d3395382e0c859d906a65c8e17346067461902, 0x3bc780ec98d2f83e8c99b944ce0c9915d33a678d91e51b2811a993a1aab410f8003b69046a8d50004cc67ac84080005d95d2ba000f990b3b20d5d2ba60d06047d19344c3309910a218674be1b975062ccf18d3a8811c19b2, 0x37e91ce1bf67f0920000254d491c001bf8046fc001ee06613426800386fd484a458040f9ff83912c25c4f8a548c918000254d0918001ee0660e41c8003dc0cc1f03e000ffe00245000e71ceb9e38670c001f3218ea1d290a, 0x9c138001ee06613c27800796769d79d33a491c0024612e259fd3a7212ffc1c89f490934eb3b97781345c247170001ff83948aee9dea4d09a6fd239c37ecfe12680012e259dd3bd170934003ff12e27c1ca45776ef85c04d, 0x17a0005da41684c889b1360002eca194300091de59da12c25d232487fa935d39097fe0e44fa4e4900004b04f1749392700004a9ad270007f4fedfe24d0007684bbcb12c2e8279d87622e42724849000012a6e490000f7033, 0x278364b4204684940000cc1706341a93233a920be1432e66e4da9e119e45cb024e2566c49e0d959093c000ce61c938001e11c6fd48a936220939a91681b2bd1740bd3c2000f08e37ea4549d16758ebd05ea4e00005ced8bd, 0x32e470b9a3746044d0f8003e6e99d290a218ea0ef21f72a3e8e09d93c0e0d27a26304634be10b06a674b9a504a645cb024e3624ad280006a4d08b3a530007cdd33a5214431d41de43ee547d1c13b2781c1a4f44c608be10b, 0x2783656421d280664bb9e50007ccec98d1f4e95a91e51aa399741e500076d210e61cc000f9ba63b20d50f87d198898c99eb3f08dd1b8003e63e8859d906ae95d310a2185f1d41de3c087dca9c170693d131824a0590b4b42, 0x2ec2b0560007ccec97c74c0d50f87d198898c99eb0c83687d10b74a795a11362d0344ee969280d15ca9ea1cc85876a1d75e74dd81cf3ca0011bbaf3a6ec0f29cf3ca000f99d9238374be21f198898c98641b43e9d29e5, 0x18a0012109512a000f99e5212ec0eca1f198898c9ba574c704e8b954a0000f9ba63b20d50f87d198898c99eb2165f0f293319e45d1bb2258a47068a4f3ca000330bf5f493c000173b62fc5f8003ba8751b8001fc15953a1d, 0x6ae95d30e45f44907c89516228929ac2216000f99d91c835862ba52e2bfc6412b0d0d35298b82143dcc68ed2f8ba1298003e64e46a1d91c835862ba60c83303e8da44c5c8c9b953d8608b487849e8756525300076c0b8c5, 0x658b40718fa0002ecaa955000325501e60007cd281e5212ec1bc1d943e331131930c83683e8fa06ae95d30d61c842cb41693cce544a9ac2e43e57e92b216000ec8d621642c001f34a079484bb03b287c662263261f43210b, 0xd0d359693b216000f98680d0000f9ba53b2e981aa1f0c83303ea2632679484bb04a042c7d0c81ec3c47c8b1144a687d0003b63c4788003b63d87b0003e642d281d93cade0c6a1f198898c987d0c83e9d29e60c4254cc955, 0x7842c92800075cf10598b30003254f2530007cc6d13244ce95d30f11cc3647d1d90fc1885121143eebce9bb039e424df3832fa591a291c69acb49da500003d858a9a43e0007d3a53b23146b34d5fe1a0f28001f4e94ec906, 0x4aa548a993f4ac5f5758774aecc03b8003e662d2b8003e65f4be80019caf12b0001764fc9f80017654ca98003e66092a80002e4b496800208314fca540002ec0b904208001d2ba47469404b0972144310b0f64a62cce33ac, 0x4acb397585e122968a99816589a0001f3302604001f30f296800242122244000bb0bc178001f3318964000da26494d2a05c4b00005d85c0b8001d28c84a03e46d13244ce98788fa3b2428862167503d8f03954a695096b83, 0x4a03e4820774d0ebce9bb039e4249691f4d29a9a6981596774a3856690d05089620ee0005d94728e0008b91a6069a80011c35cc513480002e47c8f8000ee765d28c84a03e4820da264899d30f11cc3e9d40f625a960e7259, 0x2386b935a6e2c86c48f92d4d21dc002f768a9b1370003e64353600002e4348680022e469b226b000e95d30f11ec940730d91f4765a693b65a51ca9adb4d00007d3a574c6052baeb4a0001d2ba61e23986c8c81f47646d132, 0x372e0ce0a9b69a470cf1ae4dc4cc67b3953c51950000192b4d4f0003e66514d80074ae98788d91907643b9c172a744860641988442b0a23d44ec822ac0ee001d2ba61e23986c8c83b21dc3210a218859d40f63c0e0d28268, 0xc836873aa01ecaedd426835c940730fa272548a99020b8cb1552bc208b2d5e8003e66015e0001f4765d31dd0ac8754d1040b8add672bb0007cc3c2b7000764320da1ce331133a574c3c4730d91903e9d79d376073c849d4, 0x28e5199c21f000e95d30f11cc364641d90ee87c8510c42c6e5d40f64d0781c1a5033c6b88e1c133a9b89913319ece54f1460ee0003bba574c3c46c8c83b21906d0e75403d95dabd5b64115621f14487c003a574c3c43b9d9, 0xc0180003a51cc364641d9218ea1341ae5764e881afe576001d28e6218ea0eca6835c4288e0c81b2e98788f64a09b899a1f4d6858f03382a6b6c822a072a705c19b12c8aec0011c372678adb395400005d95b2b6001d2ba6, 0xeeaec49a687604244f1d375e73c320da74a3986c8c81f43548d17469abfd6b87e23ea916e8000c83686613319e5916bad70003256bad7000904ba174000b015591725abfd698001f4e943f06265aaf4001f30fc1f8000bb, 0x576455a62680007ccc4abb00042cec9174dc75c8d13b57a215600914b4d31340004842144280074a764640d91cc1dc628d61c8bfc3b80074a3986c8c83b21dd5d8930c09a1d79d376073c848b513caf56993a5ba1dc001d9, 0x5cc001d31d722ae94c08fa4ae6adb62e2000764eb91a27642c7d3a574ccb4a3a68212ec0a9ae022a6ad9da68000d317f2dd5c0000f99145ba0000b914228001d2ba63b24ec7d32d28e75c8d10b22e9b93410c2a665d95b3b, 0x706c38000fa74ae98a3953664c2c001d93ae42c8d1e54d0b997f12d276e95d810c212190662bd4d6369130851cea6d698f916ab4c0013a206bf98300074ae98c09d927675c3b8fa22aca0a3ae2218190660da44c39d4d999, 0x3ae1dc7d3a53b2e989d91a4d0605733065fc31169a57616c38738da0c8429358dd32eb599593f3ca00169ba574cc38e09d172ac38001d9276e95d3268302b4d2bb0b3ae42c8d1e55ccbf8968772bc6646610a42c9acf0173, 0x3ca000eb8fa74a765d310b3cad357f9812084b5343b02184255e91f5a6455a43283ba42c000641b4c197f3141aa5d042ad7548b4c001d93ae42cf2aff25ae95d30fa69a6052bae25fc59cb83574d0001209702e0000859e5, 0x2385019c26800075cec90b35c3903b8fa74aec08491c3ca418342d12aa5019c1e5000765d81093ae42cd711c4d643049ba560c79534af725a4cd563380c4794001d73b242cd73067604248e26b21824dd291f1f6ab19c062, 0x5ccc3987a43000905edb0f000905ed30e000095f72e600005d22244000b885dbef5c4001712423b6fc1710005c476c0bbf15c40005dae2482fc971000482095f9ae200076d21a43000e95d30b1144ad9698003e66455e800, 0x569ed880000660ac15800192831060003f87d4fa30e194c3c000ce3f4c38000c93ea7d4000ce3f87f0003fe37a6f4000ce62ab84000c95c2910001db1ea3d400242120240002430c87d1ee243000324fa1f400090d71244, 0x3ea3b00010a0c8425ff83948ae91d1844620ed5cb40207d00d4227b80cc544e9f53f83086100048b01d8abbf3a0eb5d59ba62a001ff9ba374002041bf62a000850cc0c8425ff839748e8c221b6138e64fa30f0aa831150f4, 0x3e8864000ce4347d0000333dc0d01a00019c8647600071c429219097fe0e5228775c26f5bd9cb38ee08612954c03adcb40207c3080010a0c8425ff8c21d8c544e0eb3e83080039976c915d23a372d00d8ac0662a0007609d, 0x434000eda421c43880010a48676449ad374c8dc320da198425ff83948a75cd70e40ee3e9d23a3088e955b2a70b82406896964ebad088f533c910e88c2432a55883968040f93d8f44187d42a8c2000ffc778be4183b07e834, 0x1b433084bff3b24ed882e137adece6b7c376598a08344544d42a9fe4808198780600c0012100600c00117a292824d029a3f40ab104c941000ffd8822a0688a4760fc6200007e8553f8c40001db1e03c0000e21a8c9d5505c, 0x74c49095904126b4d960cc44caf49da370c83692d1097feaed6eabc748e8d9c0c2402869758d11e0c25221702e4705b239571c678032951de865062e1284510dea296f60d0e59c73e8f0ce4928782c4cd10c20008bc85064, 0x1f4aa9ab85c12034593aeb4023d5302951d6e5a0103e588000672b2564000ebba62ce5c184a4000075d5dba65783e87a8f05d68680007774ae98f31c13a2e54a08003b242ceb9ae74a418720771f41a1689554d0429219e5, 0x5a64243bac052aac9622b20003785f0ec588001c722f21490d698641b433084bff3ae1dc7d3a65646f5bd9cd6f8b106a2eb1e0a54778de4187d51486540ac55590001a05991f9fd132c54002435a6e991bbff072914eb877, 0xd04ad6893b208555962bc5baaed34109214ffc320cc126969132bd5a690c6114133cd00e09d1434ac98aad663e8a41a086454c3c2a8c2000ffca2053454c3c4431f000ffc778de4187d5148ec110420fa31500090085243, 0x670d5d85aa049ce54b4aa0000e94ec8930fcab1698003ae3e9d31672e0d5d59000184794eb9d92166b8723a5234b813590a0c824c3f0da28239d358003ae764859ae2389ad358003ca75cec90b35c3903b8fa74ae9892106, 0x5c02c4511672e0b09698003ae4a985b2000075cecba62464b584b0b000795d2ba630295d502b20009ac611e53ae764859ae74cac97f123254a8096aa000075cec90b35c309831e51f4e99202e05a64290b11c3c0d9099960, 0xc8425ff90b35c30983314620488873393e86f41a37b494734bfb7c738000f997a704000f99136f0000620d55fcd4c002b23ae764859ae184c18720771f4b44822685a6429908004d6308f29d73b242cd73a574c24d69aac, 0x28050001f310020000096436460401fa100001c538b2446cc0022f3e892c6519642483d260e91d200085064212ffc4fb0e0da8bc662264866cdce0883e893065196424838740e800032509212000764eb90a5a64b466226, 0x198898320da486425ff90b35c3098309f0dac38740e906822114b141f84399ca4937a659bd86b396734bcb7c6ca59835800212ffc358341d86cc871fc4661b40a23b0d600084bff3e86cc8788046c1ac0a2380d6000199ee, 0x748e8c223a574ca81bc257576b81682e82ce5c0a3b82212429ff8390c833049a435a61886d2262084b4a09744b2b2ccf25617e705c706b3ea7f1878f41943b01a086454c507e90f4e08d89c10160e3a0001d93ae4296992d, 0x1c8e91d1844212429ff8390c833049a435a61888c0da44c4b4a0ac22e8954cf0904ac745c733c0d6198fa9fc61e3d06509c4f63b1cb02a366000f702a054000f986e230000f99101d2000eb9d92166b8613063ca3903b8fa, 0x64470435b8e0d6001061f50aa734000c221675cec8bd4d26cc0026b184794eb9d92166b83bba574c3a074981578b81741b34d89a49692a4803a0003a53ca75cec90b35c309833a61d06043babc5a054ca3ae02e059d7426b, 0x7fe19066093486188779413ea6784fb1561cc505f1fa00075cec90b35c309a98e83caac97017074c59d35b061c81ddd2aa06f0aed681476166cc8490a7fe190660934861895b8da44c3bca0ac22e8964fa9cd33c8052b315, 0x418b4431141562958cf21917c704e8ac41d8e399c83437a7d1bd92139671de19c929cf059b9a21d0000f2a6b3aee98611d92166b9592e02ce5c19035360c1dc358e85787e96806b000308f29d73b242cd70e474a6cc8490a, 0xee3a14a9e54d6e99592e02ce5c1903a528e1888526923a47c7da6c4802fc74ac50d60000b91d23a000359e54d675dd30c23b242cd72b25c059cb832060c3903b8fa74ae91d19b3212429ff86419824d21ad31b43bc82174, 0xd64f0aaa68216001d286b2781dc7d1d965ab44720c200075dd29d974c42cd71e51849ad592e02ce5c19032128e1ac7410a4d26cc8e91f1f69b1200bf1d2b14358003ae765d309315c281610e800075cec90b35c309a986b, 0x2d05c47213c0ee3e885ad128245ca71d742c7803411c35c9a491add5e8d110aa9b2fae0ca700074a1acb89d923875cd70e474c5a09e0771f44689d3204d0ce1688fb0d09a4a70001f4e95d31814aed5ca08003ae764d73a5, 0x1ac39ccc9cb000e95d306b2d04f0eb8fa3b24288617129ccb49d955366d5c8aabb65871c000fa3b2e989d904690be8749b3000e95d31d91c81ac9e0771f442d6898123875cd725729c3ed9c21f2a4cc8a70003b2e95d306b, 0x28042da415e22a5899633872a628b9b8331400082060554838001d938e308303a50d64f0660641b45dce5a263ae554823a62d03e8f2940216d210091554ecb19c12457a579c19733f4000eb9d93a86e5c19e50001dcec93b, 0xe943593c3ae1dcecba6184554c52bc5a0cb0718c2000e95d306b2d04f07d1c70c83306d1773967e884bb02e2d5cc53783140007d3a50d64f0e38cc0c8368bb9cb74c5a1aba263b275c6115520883984ab7248ec0849e5, 0x75cec9ae1c8e943593c0ee3e88e10b5a21a0a710c0c83302f07e1b4ce0bb8fb0a4664fd1b9216000672b33f40005d8520a4001d28c20d01acec93b208629d810c2121903007e1b45dcf28f938e001d2ba62d05c4a098a, 0x4b42d42f0911b4cb0bb8680fc7947c8c53cc83c003a574c1acb413c3ae1dcec909214ec0320cc4b4178489711b4cb0a097727635873999282001d2ba60d65a09e0773b239085909214ec0320cc2e23687417727639ccc90b, 0x74c1acb413c0ee3e8ec9e572a854ce962366cb4c098a650358a419942a0005d948290000a0a0f218858f2b9574a1acb890b74c5a09e1d71f4764991cb44c6292ab2d690d5caa915576cb10a800282e943593c3ae1dcec864, 0xee764320cc0fc368bb9cb314ec0849e53323147b8ed1f2a544f10b000e95d306b2d04f0eb8fa3b242ca0a0f2185c50b2152ee87d9693b2aa6cc8ab2c578aedab90b000e99d29c130295d4db5943e000a0a0f21885885ba5, 0x2e04e4b033c1fc3089592a23ac0c8580019cc686100074ae983596818442c8510c42c5c4a097743e1ac001d90d63088590c3143588514e42c71dd2ba63024f03b8fa3ca665ca9ff290ca0a080038ee94610682161ac9e1d7, 0x282000ecba674a705ca9b90d66c8ce93206e6b0859411a27759e13f66ca786e90b0001add29ac3b2e98e0b953726c8ce8e73ae78099037640d9cd711c5c24748f8fb612cd87f1410001add29ac364674bb93274c7041b9d7, 0x5365dc1b8771f45007d9330a4a90921065e8a85688dd1403dd07a0f0003254b20f0001add290b218254321d974c705ca9b9364674bb8373ae344ee9672823ec99852548b00920a029c71c000ce55c5380019d264cd94f0dd, 0x43e2f5362c82160003214e42a2150f80019cc490a80041e71c8590c0c8765d33a5382e54dc86b3646747393206e3e99b1412382145fa4f69047c8c14e38e000e386b74a42c860950c8765d31c172a6e4eb9e036467499226, 0x1ba47042856230281942952803c14f20f0001add290b3a24304a9b233a4c91329b74c7041b9d70ee2f47da6c59051d4f3361e02154aae84b471c003a50d66c8ce93244ca6dd31c106e1dcecb9537242c8620f38e3f8a3856, 0x216744860952648994d97774c7041b8771f45002933d548390832d141e00035ba521674486095364674bbba63820dce3a0f17e4907f141266149521c700071c35ba521674486095364674993a63820dceb8771f47650aa1f, 0x33a71cb210b3a2431d303741e3f8ee8565e8a8442a0f000e94359b233a4c9131c72fa590859d12182554d9770ee83d0a8dd10ab215210641e001d2ba60d60dcebb223c2af10a8003e6784f08003b271cdcba50d66c8ce964, 0x760745ca8e7358428992265360dc3b8fa6784e4a99020b8309070e95a2ca0721c7000e94359b233a4c91329b2eee98e08370ee764859d1218254e39643725f5078bd23e3ed6410628e8548e33d2761815610b000e94359b2, 0x72a520e380074ae98358371f4704d910b212ec0e89ac38e3f8ee8c26f0409079b365642c003a574c71ca386b364674ec9c1216425d81d172a39c8513244ca6c3b8fa1c824d68a3720883c003a50d66c8ce9d974c70485909, 0x42a000e39d774c519d29472161dc7d1d941e854722d1332750f2a442123c1d82501ea83c003a63bae943583736651c7f0771f4765a42fa30231568a150007646b10b0ee72ccc8da3ca1908520f00042dd30cc214430f2a16, 0x706e548e1c774c0dd2a97d644854000e41cc1904a8933cc83c0010b74ae98358373ae1dcec9dd28e518e3a2641e6cc721ae42a428861e5238858f03957069112a97d434880e380074c775d286b06e83cd99d92084ec49a1d, 0x276410adaca3de345278e43e000064af03de001211ad35a000f79f032a654002514a40991c000216795d29d90d683c860e40ee3e89d904280855132202641a0c51b131400064af3440000859d73cae94ec86b41e4310b1e0, 0x3029551018a00042ceb9e574a76435a0f218858f038372a471d303732a954bea156844ccca8000d6e94859d941e430d60e438ee981b8771f4880c0a5732ad1c9c9950008e0ca98b3e0654002262646746624664ecc8711ad, 0x628859e538ee95d306b06e75c7d2261984c88619d358858f03832e650d0ab226d8e090a80021675c3b8fa74a765d3181578880ca8f742a00064af132a000859e538e1ac3b8fa74a765d30e441e4310b39531465468acb, 0x3d43447829517a33c6eaf413c000c510b3ca71dd2ba60d60dceb8771f4765941042aa50125a162181904a8601f2798830f71dab59258003b23e8c51c774ae9835837650500d9a15216794eb9e072ae0cb497d33ac88b9a4b, 0x314ba07d8522fa5384f000216795d3215496955caa16218330ebabc74a6047498a38e1ac1b8773b23146b0f71dabe9740d12faa78c50000d6e94859e574c85525a5572a85886095198190749c706e75c3b9d93cc2d44f060, 0x6f030c810d1696780b91e50003256e1e0000764720d618a1add289e214254e3ba606e3e874924650d20301685586280009e212ec0eb9e039c4300010b3ae1ddd29d974c7950aa4b1d26055e25572a858860642302787b8ed, 0x76071c85ba606e75c7d1d917e3a4921235964ec820605583e4b41713a86cc742563ca0004f10a0c8369d2ba60d60dcec8c51ac390c52fa3ca5a4c50003b23906b0c513c428320da0d6e9484bb0358330e3ba606e3e98cafa, 0x16a178f32441ce54da5b3c4b2930000c953e92c0009e2141906d06b74a425d81ac19871dd30372e44e59e21600062835ba513c4284a864212ec0859d73b2e98620f01ea958570a016aa690a8003141add289e21425432109, 0x74c0dc7d1d96f04ac6190264eb390aa552764103024c5589452600013c428320da3b242dd286b41e39c4a909760e98b41716403a12b251000858c509e214331130641b41add29097606b04a9c7216e981b9d70ee3e8eca4b, 0x79435ba513c425d81ac38ee981b9d9632cec82268000430f298a13c428320da0d6e9484bb035833085ba606e75c3b8fa3b24e4a91530b8be4e5a4441c3447aad14a09480010c314278850cc44c1add29097606b04a9c7, 0x3e80d047a2962e4014b00013c428662260d6e9484bb0358191d3037748e8c400ec15a0d0469fc454c5c80a7b000e984f10a0c8368b48cc44c954e3ba50d60dc7d3283666cc0006b74a27884bb035871dd303730295d93a6b, 0x4cc0e825b91250000f704b096000f703a074000198490920004f1097fe0e5d23a3088015ca12807aa10028000660f41e8003dc0c4188000d6e944f1097606b085243198191ff83938ee981bba47461107a25c5b29ec651fc, 0x3254e25d00027884bb074c428320da2d27648210b74a1acd9a0f1ce75c49aa7140254df0774963112b12b6124e4c50f01988992a8fa1eabad5b99e7fe0e4e3a624baa59061422888a41a0313e8edc268057706d824a74, 0x2009758b88f250001d31d70ee6f84f10a0c81add2895216764d98931b483c73969208a9c5024b1e071c84bb018895895b092723d5d23a3486ffc661cd1e8b651318a4aa3e975a5956e354cf1ae1003b13d8864babd803262, 0x2500004f109760e98850641b45a4ec904216e94359b341e39ceb89354e2804a9be0ee92c62256256c249c8cc44c628782551f43d575a5956e354cf1ae35890dff9c706ee91d192839a3d16ca621947f0fa0341108a57b006, 0x38ee981bba47469889485b62eb6470a74000111ff8392444a530a6200027884bb074c428320da2d27648210b74a1acd9a0f1ce75c49aa7140254df0774963112b12b6124e47a8f033c331ff928620a59060fd2887d114834]
private def c_0_1 : List Nat := [0x3ae6b9d316937c6286622612a90c84bb07fe71c3bba4746410aaaa714092c620f01aa3d50d256256c24b89392503bd0ca0c3ea734a22c04524d41a2363e89d0400ad55e4048932a5b2384940000d6e944f1097606b085243, 0x664de02f24420c24c502a725a968cf1ae358ffc1c837748e8c220344543f4a22a14c69809a83146cedc1311262ea14d103a6680c40009e21490dd23a3202449952cd1c24480009e2141906d1d9216e94359b341e39ccf093, 0x77023c26b3a76e534188000660c8190003b26cc4f10a216e9435a0f33c90c661097fe0c5148ec2883290603100027884bb074c428662264aa4a07d1c70c8368ec90b74a1acd9a0f1ce5a43b9d737c254c52cb1e092c74139, 0x7fe8190289f40a001d287774c75cc509e214331132551f471c942cb1e06f8858640d62552585e48841884bb01b4764d9a0f1ce5a47413933c6b121bff0720ddd23a30880c4fe1f40688a4761441f8831318f41de0c93ea5c, 0x44c954940fa38e1906d1d92161acd9a0f1ce5a4eb9be12a629658f04963a09cb324ae96921bff06273477ae80bc910831711262815392d2e06798830340a8bdc19bd6f614ca2134464151be9cc6f8598bfa353fa2649a000, 0x6f65a4662264aa6284aa43212ec1ff9c70ee3e8942cb1e092c7425a140178b8970272a9d2233225a4192b83140a735880ef606ba09a2314521501a37d4547302a9356f8598bfa353fc264188000ee27884bb074ae98850cc, 0xa8449beb1756823847000314278850cc44c1906d06b74a25484bb038e42ceb8fa3b2e98df2552d26cd078931ce0c45f924246b2d2b1041d0ab0b8831000764d989e21442dd286b41e679178641b439c499d774c6f9c19bd, 0x7600c5d2ba60d60dcd61e51849650b0641b4764739bd6f690dff8771f4814e6b101dec0d7408e452511190546fa731be1b8376598bfb5c0a80004f10a0c842502a2f3ca1add2bb0358331ffba606e0d1151f42884d518a36, 0x5584b484bb04ac2b92d3a614017818a161d059cc51041f471c68acb302a68618f50a81dd6895335890c663ff0720ddd23a30888a4761441f8831152631e83bc650324faa4cfe3b811e1359d3b729a0c80009e21433113109, 0x7466b90789333c39d28aac2084b52b0ae4b42802f2161d0344b3acb534604618f50a80c81a22a3e83f58193546c44956b171c22344730f0640002d87659a2380010b70675cec9ae13c429d286b41e679288951261906d0e7, 0xcc0e81d0006284f10a0c836835ba5212ec0d609519871c85ba606e75c3b9d9064855258b50bc799220e727854d5633b2080c80010b7060c4f298a13c428320da0d6e9484bb0358255218cc7fe71dd30373ae3e8ecba4, 0x2180c8831cb256764c50680ee3e96890448075c1886b12a180f31ac74c0dd8c99e42c838573092d0b00aaa441e03d5130c24b2bac8c05c7fe0e5229c7748e8c1a22a3e83f4a11354c08d80ec027286d9c89a2674c5c80854, 0x192a644700013c425d810a3b21906d10b198e948603220c72cc50680ee3e96892b0621ac4a8603cc6b1d30373ca4118c99e42c8382e1d72aa9107a8f0486ffc2a22928883077a960a80004f109760794850641b442c663a5, 0x19842cec98a0d03e9689554883c0e39097601906d1cb2560c4358950c0798d60373ca4118c99e42c8382e0f5748e8d21bff0a87347a2d9620898612595d6460621ae4808a47605363e5108030f5ec0191531711c23c29800, 0x38e42dd30373ae1dc7d1d9748e8c1883220c1a095ad1396410aa860632901221e635c678620f01ea8586120e4b2171759180a8735880f45b214c1a22a3e81546530f4f6218472f600c018003a63ae1ddd290c0644184f10a, 0x8852c80b1750aa10d29a276e1341d39136c27002ac34e4340028003ae27884bb00ee430850640d6e944a90b15c92c7a85c35890ce3ba606ee8d9d2d91c20c40010c3ca6284f10a198898320da0d6e9484bb035825521bff, 0x218278850640d6e944a90b212ec0f29d92081815b0ae496310d63a606ec64d713b4800157b005000e943589e214254ec8602084edd31e554e5a1561063ae1dc86064216425d82b615c92c621ac06ec64032437fe0e5d23a3, 0x760794ec93b208900850603ae5541a1f41988a83220545e0188606b74a6b04abff38e42dd30370eee91d1ab654eadc5705c2d0c9d25aac302af0621066600c480b1734af44d337d10e0149110f4f68d95493800a000eb877, 0x6e3e9d23a3088c5d42a8434a689e8bb734c0e9beb9110e5ed7a35f2c214c001d713c425d80772184283206b74a25485a4b1ea310fa0cc454795132437fe71dd23a324443c4023613e7d47a2d92029ec9c2a90640004f109, 0xd6e9484bb0358255219c7216e981b9d70ee3e8ecba47464ec821556329000291814092c620f5434855282eb20cadd2cb3041c3089c96906414c80b3a5b23840280074a27884bb02e242832205218794359ac7fe0e485ba6, 0x5a2418a9a15676b6d258ae0bc0c880b1756816c46b0f00a0000310c0d6e944f1097606b0852437fe0e4e390b74c0ddd23a3088a454833a1c2694d127076e3ac1d3910640001a1f413c4286622a45e018861e5314898320da, 0x1c2694d127676e1141d39100a000f704508a000f286b74a27884bb0358428323a606ee91d190162ead02d88d61e14c000343e8278850cc454430f298a0d6e9484bb0358254321c7216e981b9d70ee3e9d23a300ab2cc0918, 0x4ece50060540000cc0600c0000cc1d83b00090c660ca210830298000687d04f10a1988a80310c3ca1add29097606b04aa430c8ffc1c9c7216e981b9d70eee91d184400a344782f94963509ca1615c2802f1b30a6a454833a, 0x6e27884bb035871d9d3ff072e91d184400ca40eb90a0ee4303209521692c2f291198899261e5314280ec89315ca6868af942c9547d2b6208b392ba44278369078e700a3b1219fc3e8220479a334ec895a3b80da3041db60, 0x34e9c937bb81f0edc1e39136c1200225f0762b9328040007b8240480007b81e03c000278850cc498015148ec0a67d0321fc21879435ba5212ec0d6095216e981b9d70eee91d1a4b0a82b85010062ead047854000e95d306b, 0x3ae1dc7d1d9748e8c2a0f0434855282db20c5559806d008ce96c9a334e3d179054000e948621520ce98eb8f0188278850640a67f0031e50d6425d81ac486331ff83938e42c1b877748e8c22150200529063171e83bc479a3, 0xaa4018bab411e0140026800c794c506b74a27884bb035842921bff07271dd30370ee3e9d23a3088ce8479a334ead1790c11de9c02a80013c4286624c00a8a4760533e8190fe00621862835ba5212ec0d62437fe71dd3037, 0x56840040000486190fa9fc1941500009e212ffc8506419893002a291d814cfe1f4110018861e531436835ba57606b04a9c7216e981b9d70ee3e8ecba47469a0d720f0a839c6a0f55f292c688ae4b42802f20e648b2c36981, 0x13c428663a41003b13d8345688a8fa101100001261e50d6e944f1097606b0850cc74c0ddd23a30a82018b9292007d1148341000012625200a278850cc212e91d18804547d02da62100001261e513c428663a47460d047a29, 0x14017840291520ce8432291d814c2a1f411e68cd3855568ee06083b4ece50100870000cc10020000e95d306b06e27884bb035871d2933a7fe0e5d23a3088019482682184292190b1c2694d127676e1141d39110c001261e5, 0x660310b8005486ffc1cba474611148b3a5b22187a2291d87d4298c13e823d57aa921c34d1988600027884bb049879435ba5358e981b90a0c8368662264b2308b4af91a8add2926b4d0018862437fe0e4e390b3aee91d1844, 0x4b2308b4af91a8948c51c73ae1dc8609521621d258f05b69a1d23a32a00111509900075c4f109760aec031d949879435ba5358e981b90a0c8368662264b2308b4af91a8948c51c70ee4304a90b10e92c782db2aa9ad0a906, 0x3e840557aa921e4e11b086000e98eb877218278850640d6e944a90b10e92c78109760930f29ac06e368662264b2308b4af91a8948028541328a41a22a3e89d04c80010c27884bb049879435ba5358e981b90a0c836866226, 0x4969ec80906188abd54b3021e4e11b0310009312926b00a018861e5314278850cc44c1906d06b74a425d81ac12affce390b74c0dceb8773b2e915da591845a57c9701a821d258c41e08556d9062aacc0430991d89ec1a22a, 0x623d5258ae0bc200190310003b01a1f413c4286622a3aee99261e50d6e9484bb03580dd1325238e21993a5542cbe4b38d12d04615e26b0c8368ec90b4d083c7389300a0188618a12affc3b8fa748b394d1042aa2b818aac, 0x74c930f286b74a425d81ac06e3311325238e21993a5542cbe4688054d04304a86421675c3bba47460d1151f44c49d02d8f506492c2f005000e984f10a498949d286b06e71c84bb0358219939184d04304a86421675c3b8ec, 0xd60dce39097606b0433272309aceca68126018861e57fe0e41924521675dd23a30882b82f2b610015548a90674074479a78050295a3b88164982680300600001b9110e00c003ff8186d8438007ff0241900013c42818854, 0x7606b04aa430c871c85ba606e75c3b8fa748e8d262524d09ac433274aa8597c8d12ce0c42a00545214cfa0034963107aace008ce96c88f34669c7a0c15e4aa4130d346600c0009e2140c46600545214cfa05474c931293a5, 0x7606b04a8cc38e42dd30373ae1dcec8044962d42f1e648839ccf13c20cced561040060000190c3141add289e2142543210976071c859d70ee765d30f01ea8556d92b0c09a0f319e008000861e5314278850cc44c1add2909, 0x12a18800a5a0bccb02a0003b0ec4dd053000fd5fbbf9064001fa80100200000bf77f2fe800800006018188004822ec9b80600000c02005000904ed8d20080004f10976000c812520060000190c314278850641b41add2909, 0xc41f9968c00003903209012694c4f0003e66344e0004846a04c8007ea42429832760935fe8012e25c17f08700005c938860002ec0b8ff1000000b9db1801dc001f330e1ac002412dc154003f521214c193b049aff52307e, 0x7ea42429832760935fe9c848c3311306b0c83682a87e12a18800877100218cf8871323059634a27430400003132918662260d61906d0557ea424299c5064ec126bfd1622540089c576d24711ad13cb306010227683860800, 0x1c20000b9111a6000672ba182000018547ea42429832760935fea460fc2a84a862198898320da0027142a86b3903055493a1aa5c08d3406589104cabb1ec349a49ad13c278000c81b2399a6aff1a0348001f306a34000003, 0x33e21c7e0fd1ea3fd2ea5935ad24800004825b47f8001c6d4c7e800192a747e00048c0044885e4b4fd484853064ec126bfd6583ac7c0d51f4000018f4278b35830f80002eca60f4000cb1a613c1d60000b9251d0000f98d3, 0x64ec126bfd48c2c43f0aa12a188662260c800460877100384740862003f0cf8872023d52ea5935ab30a9102658bf44e13b18030000242342404000037ea42429832760935fea461621f855095198898320010ee384430fa, 0x5522004f0003f0420850003e61f4840007ea42429832760935fea46198004aa93b488348800000063047e07718000001a467ea42429832760935fe8aa12a1906d0010a8278600c12ee1dc430fd1f8278000030a8fd484853, 0x1981908010425a67cd709168295831100000190af1ae12667c7cadd2061883f32c20000001bf521214c193b049aff5230cc44c1906d0010c42545507e13c38cd59ae122300e28550d67208032d682340850996924e4b8329, 0x224314cf0f33cc494001db1e63cc000c95be448001f330c444001f330643c001f30e4430000037ea4242980148c1912b0b5122ec05703249aff4662261b47142a86b1f2314f30d91cc3d97f1004a65c04ca5935ad2485800, 0x2249107a13400000dfa9090a6ec123064002010792fc3cc5c08d19e6964a4001db1e43c8000ce63c4a00024234849c000037ea4242990f064ec126bfd22242c00a460c89585a8910bc9686619f6583ac7a13c1aa4695634d, 0x21214c00a460c89585a8910bcec05703249aff4662261c2430879251cc49cd61296f09649a1250003395c1340004a1230641b4fd484853760004949341ea3dd2e9e62e467873b4b25200001bf521214c193b049aff5230cc, 0x5586b46834b27000001877100b349b800484230460003b6908700e000000dfa9090a60c9d824d7fa91866064002ca8948061003d02c8d52e0911540f31ecde12eb4935a4d4000bb0b216400003654d280312900000c85bf5, 0xc89585725a0bc244859352022301924d7fa49c700b51988986d1385fc4f06ca441ea3dd2e9e635a51073b4b270000f999328800001bf521214c9a90148c230193b049aff4938e0198190008d52344dc7c2a848830c6ca5d, 0x49aff5230640029592d05e12242c9288733e49c9432a10021c00003216918008644ac2442f25a7ea425d80ae0a60c926bfd1b44d4701271f495c4393800c3fca50fd10e000019320aa0108914a00000dfa9090a6ec123001, 0x2044e0000ce63a4d40000348c1906d3f5212ec0660012745c08914a6921ddbc2fb24a001fa9090a60c9d824d7fa004640d25564688580048c004488e313cfd484853064ec126bfd0c821d258c81f400001bf521214c193b0, 0x2160000189e7ea42429832760935fea46198898320da00238cd59ae1223e8e417753674460059218230859255564184313836452d949392a4d24a50fa000918662267ea42429bb0002aed6815565a340a210a2960019f135, 0x6fd484853064ec126bfd3903e8941b248c3311329b0c836800b2c2245284e0f25f8b44b811a24a8384814c00000dfa90976014c1924d7fa745230cc44ca6c320da2ee72000952274bf1a6004216aec7132929600064ade, 0x1e4410682bb1c4b396895324a00166b2a1c0530000037ea425d8053064935fe9d148c3311329b0c8368bb9c81f4004830c810c4ac6085914e4304612836452d9614c1383d47b8d55a2bf09d904008d348599e0b87b0a5800, 0x49aff4e88641b45dce40fa13c3307a153224528a60e00ee3c97e10c21e4689a2ac6f030c822ce29600001a46198899fa9090a60c9d824d7faa6c320da2ee7207d09e00252d5593a1aa4686005914e43046112558530928f3, 0xc00a4624a1792d3f521214c193b049aff4320da2ee7207d14b1fa354939b22524a07094b000005231250bc968662267ea42429832760935fea9b1f452d962d01cc52c000037ea4242980148c4945a85e4b4ec057032, 0x10c320830fa48c1912d09c576b449d9490c0798e28c12182317e0045984e42e20e2960005d949292000018fa7ea42429832760935fea4619889832001390a6ce892515c9682f14b20c3204312b658b409a1271aa43094925, 0x1f4000018011aafd4848531eeec01924d7fa278928872561a0430c820c3e9230cc44c1906d32c24e4a57e06b21843ca68c15a22b9071342e43e8002412d453400003002355fa9090a63ddd80f5064935fe89e24a21c95868, 0x2063116ebf521214c193b049aff5230cc44cb412229b13c001fa9090a60c9d824d7fa918660640022789288720c3207d24b488178438007ea42429832760935fe89e24a21c340c820c918662260023dca58fa2aa66568944, 0x20c4f09692a198720e89121c01dc7d1ab35cbec9c0d4364bfc739fb1f40000180110e311fa9090a60c9d824d7fa3d081a46198720890771c07451329b0c8368a51062784a96e94c67e430d91345c0240b82fb1f400000887, 0x1e83986c8c825abfcd7093658ab03f12500000d1311259a1ac7d0007ea4242980110e4b462032760935fea460c83684f13c20c1887d24b16aab07c8e713c0000180110e40d230641b4311fa9090a60c9d824d7fa3d0a5153, 0x3a221c000037ea42429832760935fe9c80029184f0e619071480099198898358875ba310818f31f4524400061ec4a8320da1ac469a51ab5f64e4b91f920000001bf521214c193b049aff5230cc00221d6e8c4206278798fa, 0x7f8ff4550a75c4b9839059118331131910c8368ba0041e43cda51e6356278e433e200001211b013c00001bf521214c193b049aff5230641b4330008875ba3108192d13c320798f61f4164928e72003f05709116a1512e8f9, 0x1981902f1522aa4009294b5987e43c11318a7b0928005c4b98320c31c43d9949e60f0314f614b0002a82c88c5c4b98662263221906d17439c650bb9c855642c4312b1c44d44f1b2698494001ce3a8e54df3f56dcfddfcbfb, 0x7eadb9712e60e4164460cc44c644320da2e8fddfcbfb7f8ff492b2a12238ca59250002a853ae25cc1c82c8cc44c1906d2cd1e43ccf31942eeb4155906296000e71d472a6f9fab6e7eefe5fdbfc7fa2a853ae25cc1c82c88c, 0x24a001fa96748e5c06a93a490b8973125220600a5877100b349280060ec008e94b000921712e648ed55a717a24a001712e6198898c886439c751ca9be7eadb82c87214e494621032544b5669ec2001708000039c751ca9be, 0x3b2495242e25cc3311307230e34ca816125447581166000920320da48e4d1541722c200123bf574e935fe9d924a9204d8ae57e540003f5490b89730cc44c1906d247274354ba1702ceb5c9287230e34ca59231822b8502c1, 0x48efd5d3a4d7fa76492a485c4b98b508c0b2451812fc23a2f47d90d22a6ada8b173002fc7f2c52da0006210325445091acd6541dc8a9ab62e450002e25cc5a83510d5445a8002e25ccd443c9145525a8002477eae9d26bfd, 0x7fa764b708c2a05b4400772cc495712e657e178488a00f2af8a60d11eaa60a8000490b897316648efd5d3a4d7fa764b6877100434929142dc1a9518910f2d28b70005c4b99a8b430f22155196e0002f47d90d58c43400166, 0x490b89732472261e15416d00091dfaba749aff4eca485c4b99630e00eec8ccbafb69244cb300048efd5d3a4d7fa76492a485c4b98b316d0ee200a806a0a4d45631803123a9a72ea1a2540001db1d43a80024848efd5d3a4d, 0x7fa76492a482cc2002c96e1c01e55409b15ca51548c40f2000a80cf26691dfaba749aff4ec925490b89730c3254aa42f0ae1401e563a981e01e4002472a0581faba749aff4ec880490164b69256926ac482fc5504a8b7000, 0x59923a485c4b983c97a7eae9d26bfd3b249461902254b31548e0122bf0b7000490b89730790d491ca816019efd5d3a4d7fa764928800b25b87009b15c28160a931a2598002a95283104d80048e540b00cf266fd5d3a4d, 0x5281783c8005a4a4c2b16e000d24711ab32eb319b95224a000b3247490b89730792f4540b03f574e935fe9d924a26c46114692bf0d589b000921712e60f21a9239502c033dfaba749aff4ec9252dcaa0480ae5f626c7009b, 0xaca94b300048e739fe9d449ae54191be2a0000e1402136001242e25cc331130641b491dfaba749aff4ec9502c81e4c3b726f46f83c80048e540b00cf266fd5d3a4d7fa765242e25cc1e43517a2cc26c3b9251185b8782d4, 0x2f6001241da7961e484a4513670d712e60e434c320da2d25986622630461c299831c0404bd201690ca09d97a0009203c9090a6540ed3cb48a26ce196e0c891d529231822b960a981a85e80006417e3c1528fc1405b8000fe, 0x306769e5a4513670ca80642f62fc8812311c304790ae5d6584619610003395a97b000921712e61a6331131870e4769e58792129144d9c30a6540320da48e5a4bd17b54a48c6089115cbf1609702f400032201140be060923, 0x1884a87e2a81c0241a497a000e39ca9c52c2000ed3cb0f24252289b38614ca82485c4b98662260c83692387230e34cbd38e2e4584500c11884a87e2a81c02417d8720009206622648eb89731872f4e38c60d30e41e484853, 0x25aaa0f385c1201803e893656628000723b4f2c3c90948a26ce1853490b89730cc44c1906d247402158370a02f4715ca972318d54b3aa9254aa02e09064e5fc000720f242429950490b89730cc44c1906d24771c304b918c, 0x1c0bf0bd0002fe1c8ed3cb0f24252289b386921712e6198898320da48ee54b918c314650b38d1552244572fc55038061a98314001aaaa52206500024819889923ae25cce54c60641b45c8ed3cb0f24252289b38614c95123, 0xac1b99317a000921712e648e5fd7db492265fc001da7961e484a4513670c29a4848e6ac482fc2ce4696117f0001c8ed3cb0f24252289b38614d242e25cc331130641b491cbf98a38ae38bd17b2e4630488bf24665047167, 0x1acd2c71090530694000c95b4690003551a2775649a1000769e58792129144d9c3490b8973247692388d5acc2a4ca8c03555d4344c50004901906d2470f2424299612e41c8ed3cb48a26ce1ae25cc5e84605914e450bfa01, 0x5c4b98662260c8369239612e4630bd0771003a0c508c202684881800dc6956085c120b30618f55f2c25668661ce4ec6b1463d41b80024819889923ae25cc14cb098c0c8368b91da7969144d9c31a2774d21c53ce1803e9ea, 0x1b41b8b48cc44cb89731820e414d23b55318624898782205e98396d2462305397f68c804b68004901906d0cc48e1dc400e85921985f8f05f2c25668e21ce548fd97a0003f82b2a6220000391da7961e484a4513670c29a48, 0x4901906d172272350ed3cb0f24252289b3861b8b48cc44cb89731820e414cc48782f4380461014ba7152a1fb22693c3ea986908043e800490b897306448e44c3c1ec226001a334a22a5e8001da7961e484a4513670d24064, 0x7f4005c03a706a000ed3cb0f24252289b38614ca82485c4b98662260c8369238720dc608b496d1a84e4b91700fa44da30e0118405662ea292200b316e6507141a9fb49e0d40006622aba8700f2694bacc691300091cb6970, 0x7ea4242994d1ac4ec008873a8918320da2e8ec0e7100064935fe8cc0bc548819f955230c710f60c41c8000032064687414d06a2186b13b0bc1b88409365695d68862278aac310000c8368f60b11f2aacbb86e00091dd2835, 0x488a6cb700000638440077578684b680048c1906d00110e5d1fa909760738299005524d095150000fd48485348c24c843b01201715bb2b0fa00000a4619889843abd0c8368ba3f521214c193b049aff44a87e1d61e400003, 0x39c14c1924d7fa5dd4dae024e6c8d61291c2bf09a92a2fe00001bf521214ca693b760004439ce48c400320b50fa5403b96e4ba5b80000329a0d47b0f51a8388708800ee3589dacd138aeda490165654d6896d48c331132bd, 0x1ac4ec00a4619889843abd0c8368ba032760935fe96e20c320340eb5a249c879292dc000018792dcfd48485329a358008873a8ec0e703249aff5230642fe7987c8f64b05b8000030029186622610eaf4320da2e8fd484bb0, 0x13c38cd59ae122600b72a90080187facd2704448792769a628000031c24dcb7000006005230cc44c21d5e8641b45d1fa90976014c8014d0e45b871891300aa4709370e40009692a3a8738d589e35c8c0c0000006fd484853, 0x44c644320da2e8400e71d472a6f9fabf77f2fedfe3fd6dc3109512d3005306998730c60c9a05c1201e0588eb1cc49d6813520c6c87c860126cac3c0000061c800a4619889843abd0c8368ba3f5212ec0e70532000c926bfd, 0xf21906d17439c400c02ab15c4d12e8c330c0000198a0029186622610eaf4320da2e8fd484bb039c14c8003249aff4830c80d04ac75ad026849c7a85c252600c00003e6600c000044c61c69afc00801885980000b89730cc, 0x7607388003249aff4320771d0218b717f1ea3e52e8600fa61800003314005230cc44c21d5e8641b45d1fa9090a60c9d824d7fa0187f87830c384431295fc49c3c000006fd484bb00029182988700c1e01924d7fa3fc0218a, 0x1e47983c0007ea4242980110e751d81ce48c3303205c4a83e43007d322000019860f01c9230641b4004439747ea425d81ce0a6400618e21a84d17d8ae202aa57e92d318000018783141e400a4619889843abd7ea424299d4, 0x5fa390809ae3cc4e1a61b20fa000628d05a21e40000148c3311308757afd484853064ec126bfd30c6303c1061901a0c02d01881e0000030f0628bf9860f2fd48485300221cea3b039c9188003249aff4321912a09745a8f3, 0x1e45400000300240d2305e0c8368439747ea425d8053200018402a92a0000018010f040dfa9090a6555d815248c178390cc44c21d5e9d40c8368ba1ce2000c926bfd20c32043068256aa49a00400c3fc480b10fa42c6a079, 0xbc40c3e9501865fc741800dc24c370001863886a2fd30000001bf5212ec0a80c30fa0043c10348c178320da10e5d0e70532000c926bfd5524d07f8b15565fc000030f0541fa9090a6004aabb02a421cea1ce48c330fc90b, 0x3a87391815e3585400000348c3311306e0d600443abd0c8369fa9090a6404d70720fa0000189948c3311306b0c836800abd13c1c83c000006154ba34a0e400001bf521214c008873a8918320da2e8ec0e703249aff439078, 0x10e750ba1ce2003309592a18640954a541222d42a0f90a80000187d10e1b83c3f521214c193b049aff4e4246198898358013a8200740862bc540939ac6f04099495000000dfa9090a60c9d824d7fa218740870dc1e0e4001, 0xfa21c370787ea42429832760935fe9c8002750e715e4606b0bf800006150a82460c8368370557ea4242980110e750ba3b039c4006292d5522b85aaa84a63505a800006541fa9090a60c9d824d7fa1b8e42460c83682a801, 0x38a4902a34624e2648095e0dc0009192406e5888a99f0a8000019be39c58419000006fd400a46064424320cc76014c6d22649aff44390039c5d0ea2bd0dc1543c07d2a01505aa302fe6b0d58900d0d315417100200001854, 0xaa21c000011b448c370c110e00000b954605898cb271fc1f40000100619019108126180538782682402e2b76561e00000300229c30093210331132550c8368b48550dca94b32016501e0000032648992a9690aa0d4e406b, 0x20c8cc9556589104e2bb1e03d5759000000dcd612762e2d4001ae3564558c88700000dc1b7a3901f4000010060c9ca8641988992a8783f07b04805c15c1f4808870b243194878000004018641b45a443b172c48049aaa5, 0x3c40a00006412c5fd1318030c0e00c98a1088911a93e0320001422d0328d40c8001340e0c5038000094f198a0008c51906530c000649e8300001012031785fc000010644c8b4a264aa4006b0e41eebe9221622aad04a8000, 0x2a6580c00044c4c86d0153e4870662384488d43497831484c0c1190a04f840851050054000253c8140002383e48989919d0c8260da02806c8903498a0a04f80a9193ec0540002546a8900a8693c6054000ce3da4f800025, 0x198918a418264c53c000bb29e204002206c235834800658d309d06700000c008ff02c144000352d05c5838160000643203802c6282882813019d1181510405400064070064348bc4480a00c08406c8e11a08302c1400b000, 0x6613026000192a0cd3800758f08241a6000004018323222716eb283184ec7fb4d34a00001b2c27440cc134c1fe6440018230e5c0c600019cc30c380019cc34c10003e65e0bc0002646746624610261c4c9612c453cbc000, 0x758100dd04b788edce489b376e8a02047076a20dd80006611c2380080a724dd8003dc1002000034e6c0249b80006d9d73a03746a0209a7360698d980019ca34d8000066104208007849dd3b04534ce84d39c9098ee0d4000, 0x2a00000180172a0c83c248382418640682481f4438b537a5410e0da33a0640a96229014433abc138aed6e8692f0630cd9a5008018a6909716391272d11a84e4aaaeb1e06cdcfbac374eb9e21b80806ed3b878000914db39f, 0x47a6cc6c0d8000325081b30004c8b222668a5f4d280032e5cd1815000000c00b950f0fe85c3a70c8331c00da382418641242d22d4a81a5682664b10d65f41e0000012761817d2a74026940000172a704320e4126798f60b1, 0x3ae0000193233a14c848cc4909184b9cb170e54df07d2e6588a41b110c490958b549c4e4b81606bcd915e1ab64e734001d87621384b0b975e74c250b439672c000254da72c001ef6c23601323938635ce3800192834e1800, 0x5721280013233a3690e09a2be820658cd1340010e0da33a36cfb213130334002094483346e09a3ee268000c93d2794000980500d8169e23b4114f20007a2e1ce51e3000339461e2000339459da000ea5d51c63b200064aee, 0x3920b40013233a3306d0980500d91c38477e75818046670140f293e2741d44d11b6bc20c3dab908c0009919d1983684c02806c0b4ed1e247025c4b1e4094de5c23bf76ce80eb03008c2b59c0503ca4f89d09a236d784187b, 0x32588cd943632c94d58e24d8e0833b1138e7356e8e0132630eb9d905adf8c216b472118001324385bc1682d00000c9919d1328e0c402d4680b40013233a3306d0980500d8169da3c47311c1883c6129cfbb508c135dc3a2, 0x704c44e68e0132134ec9a70eae7dbf0483c6134001c6740e88ea847702108271e21881d4000c9500138001ee084108000d804c8e4e18d709a000ec3b109c12800001006e542990974efe8df383378ec4ec15034a8706d19d, 0x6645711519a056dc4230003dc0780f0000066742a9d92646f1d0b9f6dedf8ea9e3770e88e909b3845b0d1c016b08a8c29426641d400001006e542990974efe8df383378129d89d82c45ccd2a1c1b40640a99b2866c192a6c, 0x15c42c7e0f509a0000180172a1e02990974efe8df383762760830c80d04905a85108c134ce9322d2590d2a261ba65d2a97d5903ec9fb000aa0100333e2163507aaf96129117406628caed64875344718b5a29466078c2273]
private def c_0_2 : List Nat := [0x6f45ccb217d6841180000172a1e02990974efe8df38308c920320cc1b4898b49644aa5f43d9622e6d082300000200d2404d1180d40310c0ea1906d05526a4a0d587b0007cc8a07500000c1aa480c83682a8060083309a05c, 0x20226000001006331132550c8368b49621064242994d130b259324f2022b8000011fc8757d093130000b217d2e6d0841800002fe9c03a70f00000180172a1e02990974efe8df0463829201a87b0c8330b10da44c5a42aa55, 0x6a190660da44c5a42aa550f06f9bd0ae19619866ac908c000008031981908a946224cfc7a88c2169742e0cd00000c008641b41546622613014c849642fad086e99758cb8c9f8bf216be46a0cb0000040194d130b259324f, 0x3bcfe86c00000200d240350f01906600400c7386d2260aa5c92cb7a36a4242994d15c690659694aa43dab8d700000c008354901906d055198898030045926912a8cb0000047f1dd6122b800003002e542307710038443248, 0x2a02e1070902b8000009ce22a555a015000000c700040eebec8d800276358cc914000004992262e45a52ab091b837000003264898a68d62765c92cb551c2c1c6da46218aa02e0905f6cac808dc0002fc7f2cb1b600000ba7, 0x5047340003308610c0039a78500c1f09b2d8621dc3c40826fe02ba13460006728a310000672892d80005d9542a800122c02736e68dd15f000004018661ae3608485321e0dce89322e4898358dc228d34721992926908d9ad, 0x32054d68b82be550e7115322af1653321a83d49d91b69a390d19ba788778f116c76e12cc41a707a5700004f39269dd10400765b0b600039a1381e840310788001a3742e3cef1de0000f8df96c310e882184b39a778000c9, 0xa60dcef9800c84c8aa0b822a6455e09c662cc8a49df000324ef9df0008706d0153c8000018d71b0424299d12645c88a11b5fa69072149332620000030021986b8d821214d2285106e7448795c0d28706d19d4b21ac32162, 0x1a60011313233a331231e82c4521933311c04e4d09e80008989919d198918b095435acc5949dd132d58f400000614dd824848c704e89613ca000009ad2c41986b837310368f20641707388a9df0ceaecef80000200c6c109, 0x664b289d95b1a8d2cf80e43d2000662462643f8ee9ed38a7c1ad0d63e400064aed3e0000f4a26264674662463e03f8a41dd5f07b44c9ef000339841ed0008989919d272408aa18738a265aeafb1ac388f79e9000200699e8, 0x6941a400003198795d80b80a692123132138af0348ff57634c348003e634c698001982e1231321a67a4c198d3d0204f79be6b65c0b3b551a6000660b848c4c8b0b5639c59dad9ef0004c8ce8cc48c7a4f78662c4584d69f2, 0x2645405c20e1205400019d264665a08e43be00001b0960e534c680000200c330d71b0424d69df13260cc01e42e41557d98300000caa0810d2ca52c98300000c6624676014c5c0323ca9209906932a38c7b8d5440d78878ff, 0x1ae418640860d04901b8511b04242995c3ba634b90da33a190b10b84004549d8d60ceb444e15c000004018661ae360848530a20dce895c3066749917244c450c6a592d277ca81883d0154ae000006bf5a49013d0000ce972, 0x2000000088710e000320da2e43308a1ad12077d071f2000c5d8c9e93de000019013d20000180116a620000012484900000310c60c000010069201a8781ae190e70d117e368b9055612de8a69b50a64246b80000600423066, 0x1182300000329a7d4000031d07c8000030aa570001061901a06c1090a64103c900000118ae0d719060c341241b0620289090a67bc8010608c000d699d26435c6c1090a6744f90b810e4008000000219c4e2bc228401a68e4, 0x406400000011b680c000011d2808001ce6f46d4848531988992c8641b45c8fb34b3d26b849b172507dcfe1fd4227f8000012c47f4000014027f0000010cc7dc001ce0c86b4481ab2502315a0c11407d80000114028000003, 0x3fa20c4180072a9206622640c1e0e7064208314f90d00f6135019fd4102312c3171c48240000314e820000014aa818000012d28140000137c738000462009201a8780c87386d15c6f46d484853208314f90d03ea4b4ff202, 0x72a9201a8780c83300283139c3691315c40a819bd2090a6424b217d1061ed068cd68483c6ea105c68240000117e840003421ba65d632f927e35085a0f0000d5240641b4570188050f07dc668cb19a000018e141a00103205, 0x865fd1ce0fa4c902a2643a890ae3072c05f5a721d00000c35a240004c9132050a26210cbfa39c1f4b217d1066946e9975904d57c8fb27e8686a3002160c50e8000063810d000002e9d0c8002081e50b0000027050a800, 0x288f4e380000259d258000023452180033ae5484a197f47383e9733108706d019286c95363114627650d3823366f10a8515e8580c3b471c46ace39d7322b7416b7e38c611d12393200511ea4000000c4ca31000004a422d, 0x56b95268000027fcff8003dc02805000002519260000024552000072a4250cbfa39c1f4de2150a26210ea1c1b46740c97345a66ca1b254d8e0988a1a46276520243496d796e98c062b49648ea05a71dbf1c6308e891c990, 0x6dedf8ea98e3c6ee1d11c23a4615ac0140168cd3982a49a0001980b0160008487d3fa674992262fa374fbae32b8590e3184744754c824d3e88d897814608934000313fa674991f742a0d1148ec466414051ff6829cc7299a, 0x2a44e9642ca1f63518111b2b8935993572ac718b5ba23aa5618222a20a0d1149c7000764ce932378e85b7b7e3aa558f1bb845226c1a401454508ab00072a7f4ce95c3b24243e93244c5f46e9f75c60c5029bc42a935d0b9f, 0x2000002310072a824830c83061a0921880a28550b053212865fd1ce38e819269950ce38c23000002af126800412e550b053212865fd1ce0faec4ec2150a2620e39f74807f43399d576b74992052c8695133401ba65cbea4c, 0x33a869188642fe064b99d945a66ca199564aaed6ea6c64e6309c952062d1d6a2434963a867ac905adf8e33a26fe71d758ee3661b43e2a3366001d89d83086411ca3d02871c001ce40c934ca8671c66e4000033a8714dcb7a, 0x5baaece73b13b06f11313245a50cce9fd2e6c959c26c2a44e988b276c8869188e22c0764c61d75940b521b7e38ce89bf9c76ae58cb5a3d4720981680031014484a197f4854dc9ce0faec4ec0d8378900719ab43ac5d0e0da, 0x1f68bcc01bc664d5cab16b38ce81d11d52b0e11dfa2a4647581a1572b4e151982603c89d3999604e64815a286e251414a8508e71cd49cc47ce40bc96f47ed40d0145000dc1491c03a0e4ce38000660a414800212865fd067, 0x3520c4029f75924246e9bc38c611d11d5320e11df9d670a55919b4f0580a9399560007b81602c0000c4029f70280291b2730680ad24b9032c648c79c44948ed1e392338680e82e46668b0ab00033a570ec83100a7dd64909, 0x28028b5a364e6c241a0290560fc762867204bcd51574944c40c2144745e40580019c884ab8003ee8cda782c0549ccab0003b20c4029f75926f0f1956742e7db79d531cee1d11d2384615ac0140168cd3982a016000ec9cc, 0x206c08158000067200c00076276084a197f4360de051310854e707d3726cc33abb5ba0b4cd97d300811a28dd2e6b211799d6803ec9fa0543a9309d3023ee0141895c592b28ec9281a851405b706fc710e3184744dfcc8156, 0x482f8ca2800176905f113100076c0bbe102e000ed8177c00fc000257be094000257bc0b4002197f436028988056af433a4013c6ac6102b000361c7018432fe8289880fa5f5023451ba65cb9ac833a3087d9432b8901a013a, 0x12000c700a0109cc050003dc02004000002774c700019cc28c2800192bb0b780062e65d9c3111f65ac000bb2b256400003102204001ee7ce568001ee7cc560001f32ae55c002427ca55c001f32ac558002427c8558000bb, 0x36e240480006606c0d80019c8600d00012c1e8052a34f21b01e050042068050001929f0108003dc0840500031cb25131324386746d01538c0291c8263080791eb324e60241e37131e50814a2501200064a7e31e00019809, 0x5a0941f817262514ab1572b05686c38e26467518a1c1b405440a38030ec4ec0513105644f06749aaed6e96b3ee5bc710d41ea3a8c291b5f6b51258fb2664fca1b136a8e31c4376012de405239386050043e80348f410930, 0x1984c8ad8b833a21ccf06765a2700580000671405000306490289880d0320830462128646c3fa20002dc702b44c4c8cea310121f4a197364a9b188a400cec4d6e809000418641830d049084846432fe88000b05689866096, 0x1b82419313421802400003218430000ce63061000130300054fb9fc54ead90289000c5097d9722d6000019612840000180400c154d20060000051b9300000ac3d0872aacfc750000020c83d0000065241580033a7900a800, 0x40a1443da592e4d5c6e0003fa679a40510000d4faa480c8368ae03100a3306b94240ac246a13921602c0004620c320c1868248620288090a68580500b44c600a20151ced34721e933cb44158ea170190499302d66118ba06, 0x8c14c848ea39c81902b7a36a5f4b20830f683466a0f08c001c737236a3a80000906a920320da2b83311307808c7d43d1440164b4f90dc2847d92c9726967a4cf1ae25011800009490331130462881e03d0353ea1906d206, 0x6444c2000264898ae22406a1f4be96469c370000d836a0d5bd15c08c00004a4806a1e0320cc00a0c46d15c08c8090816b00cb24e720d218de86e04d0a66d4848090000047f16b0000241aa480c8368ae0cc44c0c402878, 0x550a88c90fc168df8a89a944609c410281680004b896762760e33a07450144e8b43ab005b88028062d00009712cec4ec19015e718c9000742e7c578af000e81d10b03200010690c56eaa0c78000021502a00000248c91800, 0x20580b00076276113206212865fd1ce6f45f5a720d42a8bd0816b246151a10dd32eb149a8fb27e86981327274354b811231e2584b8b4324e84eaba211e16d1505b00016846a293240004b89630c869d89d83b2601131bc, 0x26ac9d0d10b0184303a00c000004b307400083583a2f12c25c5c87438c649d03a254aaa43e0b0124284fa2366e2484062660180004b89630c7650698044c6f1d0b7e3aa78ca89a977088c5d0275560a0578820e84d03a000, 0xb61f0411ac35665ccfb6a5ba030001354607a4410002083148fa036001f00000321e16c0013244c81902909432fe8e70dc6f4590beb4e3088350a88308c024ec3b109416c0b307310c006a1392e0695a92e032eaed6ea40, 0x294930a913a64e95d5db52018000490820624c8580b41fac18a50b000000c938b4000cfd9f152160000410313586ac7eb06294248000031fe2080021526489884a197f4739032051b8de8419642fa11804b4e41a61006100, 0x31c11925b515bac0c5e8fb58a20c000012d01180013244c4250cbfa39c819028461b8de8be9641060301a87b00a0c5068cd41e840b58cb01800099226212865fd1ce40c8146e37a106590be846012030188821242c1200e3, 0x168484000031003fc000030ee3340000119632c0026c1d21908c06a29c32c001f30d41a8000013022c00015c06a4c913224432fe80487d2fa59041a0249ad449d0d54965c0b7307106000ae0350fa590992262fa8906e243, 0x12e318639663e819472a0c1ca000978c77d0830b306518e00064a0b2cc001f40c618c000fb9352a28cc828134f44d4001ee02604c002291d8414828003ee0a84525e2a20000e06f4bc4d4001ee038070000ff2dc38d950eb, 0xca8a85d2670260f119a640de04c000a3174a85c48881740004b02d04a0fc0b93128a558ab9582b425c5c93518c31c729663e80d07610524ccb5bc9163aa17d19aa3028221828c60002581682507e05c989452ac55cac15a, 0x48027861013000030848ea2b80d46c14276276099226448865fd0832e8af5a897d19625c4b0b96ec061c43824d82c10104a012c00668ff24254881acc6063886a0f6278ca57c8b44629018a0c60260a84526402600101229, 0x57a5701a8d84488085801326633cb0164174c1c668ff242b1926152704a79661253ee388612310260012198e53c2e8001090183a8ae0351608090cbfa1065d09922657a361120096a29b0098466063108196e310bdda6197, 0x7f40246321a1688c492b514d85f5c11266aa65c6a2ea3ee840610c20003398b1260000d50cbfa19e581aaa577044157191624a000008f022c000018e520a001742e71e6394000012f431800109432fe8060ea1065d099226, 0x18e020001427627605c84a544aa01503e14a7092f38918e220fa02a000dddcc89d0540004b0971720213208a14a28d14b775481944422a010000150080788cd3387f0100004616a26a000018f425e0007503503036112219, 0x57a5d0098c208c639218d8284129d89d803089004b514d85f5c1303710dd8918c42065b8c42f71ba65c5d13f3c0cc5938d41ec4bda4ad04624d44b02d12e094040b907e05c989452ac55cac15a054649bc92e1d80d0a89f4, 0x310ce0d584a000865fd0131d4738cd87d054001122311020303e9432fa5cd9181300020518a2457a5644f32a01800084a197f44c91300c1d457041abd2e804c6100826633cb20ba0100008480c1d45701a93244c865fd083, 0x5ba3103f89d0007cc8688a0001290d0081b419124215212865fd1ce33a8700c82a1b0630c3add1885c0b887f6bc61041800192bbc3f800010674848da0c89210cbfa39c1f4b9a1c03250cfea2d1b0cd47f92f31848c81b17, 0x30ad88b00830000206d064490870ce819212865fd1ce45a7f43e9432e61291888166a1280000833a4246d064490865fd1ce0fa5cd0e0190543600484a4342d0418ff41a2284eb141c61fd5d8b93ae350250000025b45c800, 0x2e2355068c25762e46380000653061000010870ce8da032424250ea1028c432248432fe8049432e620c4ea4066e4e881afc6283350688a1060000083713a0000419d2125cd0e0da03250c250ea1028c4322481b0cd4b598e, 0x41ab516332a22c3d5c124d2de4b800109012020ce84a1d48c50e0da0322043224803020c639971f64ccee0462e23b17d91b404840b5a0d592434000ce6023b00019d432fe86d0644901f44f21c0325659b8fb266771b1af5, 0x324250cbfa012374b987d2b2b508b0fd5a4620b58c70008540c0ea1060008480833a8706d0190c8920150d8432fe80484a1d48c4408181061f4ac89e18e374cb90d25cbecb01702e2bf0ee2dd1889b16384a000865fd0cd, 0x7f4c8dc110d2a4cdd200e33565b9b5a4d27e00018805652b307110d0000206d06449012841031212865fd00918e4359ba4c60ccd44e8c700031c25031212865fd240356cd58b96b21a000040da0c8920250820620150e19d, 0x1d4738a62d417a33d7b8080004e881a1e298000848081b419124083094208cea197f40243e9ce1d48c4638fb2667709f8000940c48480833a8706d0190c8920150d8432fe86393f1ba5cc3e9ce2b2278970c700083418a19, 0xea001b313f3586ac9793c60cca89f8006ccd18d61ab160d299613a27e000cea1a4621fdad8d518e000018cc7602e029a46578aec6984a00002484a197f40210e0da33a1900ca48094014188821064fca197318e2d1188fd, 0x3ca8700c8090941d50698427e61d83a31014809b30692a26b0d58d9362d308d0690000046d95100000c820c51d03406db071b60006d0641705c0b8b5e27e0006d06417031da32025f04fc7f9702e21d50f07500000401875, 0x1e2618003b03566b0710533e264d67189316cb16893a2063206cafe30a000009782f00012b9815d45e0000080a6368320b80f4834c21873185c0b89235ba4b4c40876985b4000032f01d40019d01014ca11fd1b41905c07a, 0x220440008f36ce7dd608d0b40891108f0007b811022000eb9d001204623d1b08f0006edd73a03120481188f46c6240003948aeb9d01ba02408c2084c7840691b2617700d09109b6366240003304608c0003302404800001, 0x240000189f1b42001c8e03129e44781136ceb9d01ba02408c20bc20348d9308482440d14431b0780440039f758100dd0220229852e3c44662f81203459e894c5811000190bf8960ca62c00033048090003e817c2f8001ee, 0x2848190e19d1b40643aa2d3fa1904b02d04a0fc0b93128a558ab9582b42e03d1e52fe055ff8091a84e4b81712988787e9235ba4b4b72cd10e7bd7f92f0566446b3284ae5e0c2986022048d81a6374eb9e21b80220006728f, 0x374561e215a0409e13b0400400001002e0928d912a7a02862c1104040e8cc46a5c17c3798a0200000cc1702e0007cca7848000005278240000041182300000c6d955276525848bf592381a332a22a08c000080a67a45a21a, 0x20208800003234584740e11005341a8860ee3589dacc3f2de15d8cc2642581689748c0946d19d3825881914807ee0dadad902e6f4cda550902fc788f0262e2c84927202c656694536c0e44fb2835640d8315673eeb09e157, 0x3394704800000c400774f09d82082e00000c708800ee5341a93b04030c710d41ea3d8172cd138aeda4b2b202080000032c25341a93b0c4918e083205c6055e25532a0b8000031c22003b9465920883302e00000d9db3a, 0x1d6610bc34a4340440021c33a3680c8080a6509169fd0c82e03d1e502a0243487540c5b5a321a3d2044c39516aa3fd5dac90468408b024650be4b70d6288388a9103040eb9d01ba05ceb1e11a602412026045770e84e4811, 0x8a57cd18d6374f10311de3c412cb63b70d20013aa7a07a1880019d5fa61cd684500000c0082005c000f9913040000018d3024000040531b41905c07a3ca674049423fa045218464965310f1235ba310968872dc7bcc40e2, 0x1a080c3a80001014c6d0641701e8f280902c1a496a1e4965c183869000368320b802c024c40fd0107942987a298674089ad438064aa01548a7bc439f73fa3089788105619cf6a571606392581205ccc9a50d41ec5110d1e9, 0x4205ac9187511a2d56d8d45f68c4f498208a4682280001014c048d61c823d7eaff2e22d40000100623c478003580dc5ab3b1fc23c000080a61d4b5a10404368321e54386740c8092760acadac936246cb888d000808820c5, 0x16aeddd09c9080789d10de0760ec000c94fe3780004b39a138f104371ee88df8b500000d228800eeee1e21ba7350081f40337e9cdd084480a234000ff19a8090816b5921a40019d0226b50e0da032550040530c82e03d069, 0x35a8706d0192a80ecfbb196747a41d80008a1a4040533e43fc6699d0226b50e0da032550320b80f47940aa45012b256c8b01a83d47b1952dc8192c94c2aaca4f413c462359689442be2343103b0760001db9a78426c1d800, 0x94115121822e0469ab862000020298da0c82e03d1e50120ed26abb5ba115aa9702e28781d80008c92d0f045000368320b801014c228cd1fe7c834887076930b732a22c3d46a8b42f03ac1d80008a1a4040533e43fcce811, 0x1b4064aa0641701e8f2a03664358722574b2bf49f8de0000240403b0c414c2d98441a870ce8da032044aa0641701e86a1702e2234c112331021da60b500041062ace11a0002985b41a368320b80f47950e19d0329355dadd, 0x60e5446f2fd27604800046496d78780000120201d8620a616cc220d33a044d68da0c82e10e0190248905aafb1e02d0f4846496d31b6240024000048080761882985b41a04583b571bc4ec7800001014c3a96b404674d6a1c, 0x41a610310124046200b0f04b2891030b53dabed258453d2d3096b19480044000124040240403b0c4611068531b41905c07a3ca4fc783071e0000048080761882985b308834ce81135a368320b80f47940925927ebecf48f0, 0x1e00000094716a0006d0641701e9012102d648d64a1e0b65c1ab8620000246d064170020f28530f40444114c062015258452463109696e59a21cc41846980ec000c41aa8780900001014c6d0641701e8f299d012044d683b, 0x6c219c8212d4482d4a9b3259c818710f62bec5cfb84334e9d41f03d734f10dd03d00057d22843770f10261ba39a139cd3c20846fdd08430003c078bb709673427043080e89c79bf086000279c2090e3cb60f1000e69e109b, 0xf40444114c0620141e984160b348b0f55d40f40000901014c6d0643ca044028311047d41d8621701e8a603d41a5b8908d507a000048da0c82e0041e50a61e8088822987d41880502a674c40fd59a16da68e43d2678d71b1, 0x1769042604c00086c9e90742e130001ee01a034003ff374eb0db3a0082104001a808269c259a608200064a81096000048da0c82e0041e50a61e808882298048b703d4ae8789192d31021da60430000246d064170020f2853, 0x767d44b21c33a064bf8157fe62184b4d208314f499e35cd8433a594482d4a99423fa8198bacb1c461820bae7886d9d639f098e882384034e12c2483d0007682704708e001ff89f072724220ad76e1393080d24013026000, 0x3ea04926abb5ba27022a1e6ae5c008800012368320b80107942987a0222080914c3ea0c402a1c33a0641dacd0b60f50107536256c288de284048000da0c82e02197001014c088050127943d0822980c4092cd0b65b81ea57, 0x5f8bac43a10086000018f20820011310b5988902000001014c468091fe0ad670e45fe23c1e8002640141895c2160ec00011264898040530123404e144170190842ac162aa8f617202400004053012368320b83ca1e808882, 0x19a10423aeb092adc051344104314d3463f812c00001092124003b056ede12b8cc0c814cb88d4272950fd90a3d824da434d06e124000cd4347dd082f808e0000893201014d5dadd6ae3509c9722e02341d83d08086866841, 0x2bc15400053760de06dab73f04402584b00000c840930c029d942c140212c00001220124000112640206a1392e412c2483d0800f4001391a81902984956e0292e90b098124000030b2130000111a84e4b903b0c802029a1a, 0x449922601014c218b80c80f5aba5956e508248550b24d1069f20d2c24218000988208608c584c98fe0590000042a85500000dd83780aa0d4e413244c1ac299c52d29546d84b170aec1906e612c1c8d0862f449c4c901, 0x1701b84834d1c824d4d0a7000d2cf4b495f6834478000240449922601014c21a0249a8185c1420dc5c92cb0954c7c84805c60ed2d7c91b062570f488965243021800002224448003b6908648641be2254c8890000048c06e, 0x228398c30f665abac580ad0003589d9ac1c4b38a991465a618539842f02b4000031e629c000e72643509c9723f610c000112648980405301204821a4331c814031422e4964479ac1c429d758c51c8bfc090001c46b05824d, 0x340f59081b60000405302239cfa93244c2ed5da59170509032050962ec0000109612c000080a63589d8111ce7d49922615a7a4588e259c54c8a1865d6935030b83d4240c7049176001a4afb41a2c4000d62762b595953, 0x40ba98c8bf040000040530b6340088e73ea808580de17046843b4a6982d06f80026490cc72053d42ec0001101014c048123ea39c6b0431763402d89c170190850de210d547ca4340a28908812000004510a20000046d8de, 0x2fa590a506b2243803bb435ea4447da6e66a0dc1b80000626435b430d600000a2b1e20012c9726aa2fc0000329a584878202645c9133554b2080000031b41912319d21e340a69611706b48d09c2f4380808996ac965aa8d4, 0x720d9542a93202bc2225c4c22f8b305d7586e85b3c476e7241c0007fe0d8db39f7582a01b00075ce80548360004c8c022645c6281c0bc1088d41417906c09d1a02700000d242467064c91324428e3d09e1062a6ec084973, 0x17610cfa812264898048d00b637c100bf6aa12c2aa5712c0b44b8251700fc3d11a18c05d0d0b43d24c4af0fd698514fe9ab10e5587896b0d255d9d9582a40dcad0f604e0e07ca530ba0e0000b3374eb1e10b20ba001ff89f, 0x40cc1ca11f24b22b4f48b1358389671530d62e042093070000009eb1080000405310e19c35800022020298e72763585d8433ea5450198d19a3fd0686b4ae12c5c11a18c21c5a34c096000009a10d6000088080a639c9d8d6, 0xa6818a12592e4808048ae61290c0304b310bfcf4893162aa84804b0000449922640c020299422e42b9013094860192c80919a3fd069a43d0028d60845fe24c258000240449922601014cfa8e7276358218bb07012d010b0, 0x404024681f2310d347e9ae69819d8324b25ec1ca505c0000449922601014d031424b25c8582020dc12c628d03e4621a69e91261ac8d88f62e0c4ae1f71126908618e21aa982e04b000388482c253490c358000224c913008, 0xc5092c85c5fe390f48b11c46b575aca0b6510a98bb0565419305c0002d0d60b10b80000893244c02029a02160818a11724b212c5c05c15cc2443a43496019a60b43582c42580001014c258b80f40449922640c508b90b0, 0x17e0005e1ba16ef09dc1c9178001ffbae7886d8e4bac76e2d85e000550aa81b0b100048c96b0915a0000405356e838478004b25082d944214d185c0540f4224003556ae16c358000702b80904b0224c9130080a602521a05, 0x224c804053012bfc720bf00a0c4ae2c90b6d5d0188f1701e87e9552242fc000080a67a4720380b8c2457012096044992260121ad2c9420aa2250182b11e2584b8b80f408cd715515a8359f85104e2c42ea563202bc5e2ac, 0x44c020298ae0b8c25080bf1cc2745a1ac68ed9c8db664b23901895c00cc999d20d0b654c9c2030a223c4b09717009c3d15515a9107a8b206c9746099015e2f01b0004a6798599ba758f08590b20000e02e3094202b80904b, 0xa66102d88710e000088080a60d8b914240a3509c83b0240e02583d1701e8b80870a82b9a40e410e0010816b40648c2a02b690b64f49ae19abf05700001014c43b4c1686206320d10e0005a1e95fe1700001207012c08932, 0x294930a93060449001100001014cf90d00224c91306407a545ab95c4b2adc9a0490b20f40001207012c0893244c0202980906c3509c9720765090285c10ed18fb89d5fe2b85c03d126510851305940d80017018c2b800008, 0x278b447232d6902741c00026439c8a036000020299f20ea0581100001014c090380960d8820c51a00892198e596048000080a67c83a9881a0314820110120f45c12d044c1c6a1392e0b397f25735cd34110001fa1e818892, 0x1295d2c88f2842e03d2bb15a08caa8540b6b41a40e31aa7a57e00900004841016404088b88461b24f00893244c020298090d695d2c9420aa0e0a210a1122584b8b81682c43d0ad3be174138f94ac640578bc012000230d9, 0xa509032050f6134fe90c13034104851022000048080a6834f906901602c000080a60250a9d12840240001101014c0913c1b2118411710440d804b0941a1a40480001014c088122783641b1711041189922602c808b586b, 0x3d2470d7313022000821061901a03c80b000ebce9bb039e024000080a6025240350f0190661f50f43691315c016044b92591ae3146807525a7f8fb34b3d26b8cf12801000005809490331130641b4020298780f40d4fa831, 0x460e01c0004386746d01948e208188050122d5691165a8574aca1e070000679330620149915c2c808811800192b541100048e02c0492d7604248f8e61a49a40b0000124b5d810923e7d48b91a6040480000925aec08491f, 0x76042404b03496d201e99d2e67f4760490003549d0312945d01e80001091c4103100a0440580925a1d5d810923e3400b21669a2745a3176223741c13a1aab509983d2945d01c00033a6c8cc1dc07a0012388276042581933, 0x90cc72cb09a0000401148e02c0492d0eaec08491f1a0314800050620e0c20b009212da409d480c501c0004866396484b0000c402bb0212025238dd0924cc11a1c1b46740c9730fa738acb725a80308b1f009200123882, 0x48e6100880b1a0314823b02120248004b6901f0fb89d26633d64ac616a9316a0fd1b27fcf817d5361f42a3723be03006000192b602a00048e29d0d0110124b4680c5208ec084b480f811d2013319eb2d7e0b54983556b051, 0x37c5a5af051000044680c520891c26b483ee2756580c65a2d4060002083406281109ad20fbacb7604243e0cf0129012389d0a202c96875200610062e325e155131802faa6c0a87d2e86657f0d90180009922d1027b42a800, 0x91d0a8d018aec0848092002c1030164401e00000802291c0580925a1d4680c5208ec0849000700305824d02c8585a93c69a2745a2f84861645da4b3d4bf0ae85d070000cea1e13c174000010a2164001812ce5a0e0a55, 0x2120242d89c0f012c3c824592b8cb5a4c19e3757d2cd13a9006ab640f6001d81090f00244e05b3d2470d73690f2000f997c0f0000043b0212024802472083146811f0ea4b4058110240e0a107809a031a404913a9018a038, 0x10e7a48e1ae1123eca188f5ba310818fa10e001d81090127a48e1ae62623c0033749855565b353ee224002470127383e9f51040c5d81090f82745a34831c1350294033acd4b9887000bfda68680f8000faa471040c402bb0, 0x288c64850c3204d25949722927e44c0003ea91c413b02120248021510e8085824d40c1651313233ad84fe8795f421c001f548e208188057604243d8871c83b43e09d69090cc72d26505004380048e024e707d062015d8109, 0x2e650cf08e519e2c8000ce6382c40000306a6b84e10f1a05247a0ae7604243c35126633d022c53022bc001ab632cec810ae00000c4e10f3a8510e2a266b64c856800006010700f235c43c683f548c424320cc760369131ab]
private def c_0_3 : List Nat := [0x302b40830512c22b46d8b21624ec4f0b30fa6c8d88376746b0cc3b0622cd4848fb06e000c08e95f4348b42d05fe418598000060101a8f235c340b08b13d42c85900013c1f4d70e3164425d815435acec5900000627087878, 0x19e0100000313843c7000406a3cc4c0d13ba59c568af06ec98aa9810a22c8020000066b87189c21e341668e006efd523109198ec1131ab288c64851026520dc000031c627087acd0080d4798e026e6b8681681a2774b3b26, 0x20100200035c340021552760dd7d00400000cd70e313843c680045f4468289097606ac5731928cde0812cd652380020000065348787822ed44288000066b87189c21e340020d13ba59d648ae76091c849683021e072b52, 0x6501eca00980006392183100ab499a8dd0f6000faa471040244e0790f62c01b89d480bfc3390606e0012387b1608083cbb02121e00489c0b67d44103100abe80224b06ed486e93358c0dc0000306e0dc0036a6d249c1b800, 0x15a50057b2849a1ec002471047d41b87c16827443bb0212024800b15f46c83d8fb15ec4483173362dc8ae0af00091c5a09d1ccec0848091f650188ad12e63dc3eb725a0570ac8153002bc00184160c98568003ea808b5b48, 0x6e001238820128085834c4960f5000af000ec084809130809888fb66acdd26098000ec0848091123eca03114062600000935cec08491c3d239126add11223c7d88f0000dcfaa471040c5d81090121f04e8b4130be8c707b, 0x48e4bc15ad11b23983388f000ec0849e92381ec3c80935c3912388925e0ad0184d5f07dc4eacb670930438001f64cd7a87b000ec08480920091c188823ea21c1b87b1c87a48e1ae11e2604e8af1124cca03644061341ea00, 0x404ec0848e613abe02c8b13645cd103724482cc0013a206bf059000012935238b011e4e8aab4c65a4f057800012935238b06583ac9e11a69a23c003b0212025238e43d2470d70790f621c5824d11ecdc9d1035f821c00009, 0xf6cd44c000012935238b04040dc43bb0212400578e613a2d17c0b211e90cc70460b2ca86b0411da3dc58ad25a06c83d9063625cc9937244c890478000129341b88776042480247164ca84789d16626047800012935238b0, 0x15e3ec99940600cb4231064dc2bc002477604240490006e21c478981688692024d16080857afa22ec00f0a6c15e001d810948e90cc70465a4d345e8cf276bdd9690615e00004a4049a809d810948ebe0c70591622783e973, 0x19ec01a8a4b11e00004a4d48e2c1d810920a38c620d55f8d450d13358c260002471608081b8877604240490011e9004c0b415e2cd0a9ce40c1f5b697311e00058a312e6dc85980048eec0848092000dc4388f1302d058202, 0x7604240490048e8085824d11e4bc158af65a3984e8b45a2be0768f70b2ba1680b14d82c84f3110fa5cc2c800130ec084a470b61e028b511a48105780001291c9d0d5234b406909800002526a0206eec08488f0b61e04c0bd, 0x560248016b24680d940d613a90059aff6282f0b98bf0fadc840872300054688004625cdb90bf000674af1771780004ea153fa5785980031c11826b281ac2743e04d0000ac97b2d1cc27568b281ac5acc72fa11e0001b887, 0x76042404a4722e46828b5111e6106d80005691c9785906e21dd81094d81e04786809a3446bb001b23988b87c1a20001b8877604240490048ec00998cf22ebe84eaff166800991642ee1506b80048eec08487811e6103426c, 0x48e4bc6f86815ecb46d8001a20ad2392f0b20dc43bb0212024802ff1b2118120df1aebe85e8fb166b150024c0aa5dd639991ee37c003b02125ac6f85b69c4cc67ac51be00015bb02120252388f406610208ed1eeb9c6f800, 0x1291c3eb7257a204700e0000325050e0000ec08480922e469a73024d837c0009d168d186d8000b20dc43bb0212025238d11b62745a0df308da1a30dd48663925ac56a24cc6880048e4bc5788f1be0001b8870b23446d82b, 0x7604247031420c1a1969402aace0700000129012389d3eeec0848bd1f69b1628b5498ce0700000b20dc43bb02120248024725e0ac68add13823c2686830836c6f87c048d205e240166380b9b1417a3ed362c567093068800, 0x1ca001d810906e21c2c8e01ba0244e2dd48091c4e9f71a2400830c80d04919693b2805543e2d61aa3dd7e21a5a43890a9ce3fa8b5a00e200091c23009480274fbbb0212800f80bf2645dd5eb401c40000489c5ba9012389d, 0x13a024739551d2380002477604240490006e21c710b30b23806e89c5ba9004e93b2801f06c8bc5ac2fc6aafc1d20000489c5ba1641b8877604248024709acb4c20df0f82f0b987d57a898728e70004c8ce8cc48cd21ad162, 0x654b250d0e9000ec08480948e16c3c0515fe119a713365ccbd260e7000ec0848092341442880076042404a4716a4f17f93b1ac469658511c400004a4048e2741b8875ba270710e02781f17f11a1c00007103710e16470247, 0x658554590001c00252024713a7dc6885906e21c710e71649306bb2c1fa610610b200091c230d906e21c2c9f713a38071009480345d81092d69306bb2c1f69b0c232f1ae0004380948e3a4aa8b265a868c22c916400196184, 0x12260578e25a0930aab28130000718c45f8388000b43082b46d98e15a0005905906e21c04a4720c320341241302bc6b8b45f0134aaad01c63117e0e0000cb49d87c6901186b80006e21c04a4713a900700b220c1a057b2d, 0x65080c5aaf860035d0d1841142600007c690118568001c02c86885906e21dd8109012401238b415a2605a93c64c16d9413b280d219aa431bab14749b22e66c49920553c2600024333a4c90294144c5f47480048e2d073087, 0x4866382324b09a4eca007c168cd57e0dd1c0b1474838000ec08480948e5cc4f07d1c000004898138b745905906e21d23b482763586fb284066105aaf81ae2d06f8001643442c83710eec084a471c0260738ad2763588b84d, 0x69c1dc000032c23a07094d06a21826baf3a6ec0849cf7ea4003b91a0fadc95e9c82f449c808992bc1340000329a45cbeb4e0ee000018e11001dd2cb551a84e56604d000021d810901291c1c03710e164688b2130b744e0df, 0x33a520b134620226594077212ec0190d34ae0c800003198919d80531700c8f2a482645348d04a6bcd6c9e0d921eb4419000006384a68d609a8986613248c675ab09938ad18331f00ee425d80d3040de0100000065348b878, 0x3064ec6b11a0a248481a6a2783656884a0003fdd810919a834450693e4024258205f4390f491c35c1e444af42660c8000ff41a33425bb0212025239f522e0c81034e2fa7383e82000000c100e129a0d46b13b44c33099246, 0x9400004a470b8c199504d0003fdd810919a834450693e491cc18090642c12684a09a90cc704649648481b0326633d690320001357d04d000ec0848093d2470d72f46544cd2633509a00004a4d48e2c07fbb02123350688a, 0x178800b99320fa8995e8200000247f8323ee8346684a5929301024048e275d81091147c8c190009a5b9950c43d2c50598bc17e134000090649012389d1feec0848cd41a228f91831609342504d278209961032aa9a5968af, 0x69c144000ff010ec0848cd41a22923983040331130641b402526add096af43e97d2c8d381eb031040e00002001025ce5820000021d810901291c8003819a3fd069833e41a44503213a9002504b0401356e89c6289a43e0b3, 0xc8369d81090121f465974408d44288000401906d00848e5dc410461b20e07fbb02123350688a0d260c048db0a21f4e71746e4319189261ba2143314e144144000c952e1980000848e20823020198898320da760424be964, 0x3f4538510220003108196e0ee0001c0ff19a080320da1980200493a1aa5d07d0660000e106820198898320da010ec08480948e4f06c8822ee144be9646a24e86a9744881440002019889828a0601091c580821b24f01c20d, 0xd432cfd0db0a2bf9548910cc000018aa0a200004247760424100641b45900487d39cdc80c0cf266330830c80a80e0000200c83686600876042404a4719a3fd069830d22281c0510cc1dd8193319e590112c60fa060351ce, 0x212080320da2c80243e9ce6e4060998660f2aacfd05e1222159206600008066226010ec0848641b459004a470fa739b922419e2543f0fd20a1e400020198898043b02121906d16401291c3e9ce6e48900c0cf2662e811822, 0x701989e0d90a80e000008760424100641b408c67933044025238664d81e43f2ab122bf17f0b40cc0006210358e1f80000848eec0848200c8368b20090fa739b901819e4cc3312318840d6386a3f45385106600002123bb0, 0x2fa1f4e70ba6e432cae22418c4d43300076042404a470fcd4834184606d44028311141e400038040331130641b4021d810948e4f06c8822ee150beb51590610330000401906d0cc010ec08480948e4cc679640fa739b9018, 0x7008066226010ec08480948e1986e87e1005f5a224010c784580660000049b0860000252387d6e473840000010ec0848dd17a088100cc44c1906d0092b88909aaf50fc0001c022040331130641b4021d810901291c33079, 0x100252387e6a2014412e76a4458582e300c000043b0212080330521f60e011247308431a92a21041f800008760424100660a43ec1c022198898320da0123743f0802fad112009154648d88af411890cc720554401803000, 0x21d8109040331132470c8368048062e81f4be8d5274b5c1ea4b044d39010b06004145e838000088100cc44c1906d00876042404a470701987d85200c5f43e88039c571120cb5444d4630510e41196009100c00003038, 0x65cd38c7038000021d81090401906d2470123311300657a1f4b217d4b4b75268d5496371a70c02180e000022040331130641b4021d810901291c0313a1aa0f4ba07d5ae5f41c1842181995105210a7840300017a3ed63866, 0x4000004bfa010000043b048e024848200c83306d2260440196eabd4b41f4be9640700c44115c07a3048608c0a2b002908564601800008760424100641b491c048cc44c0195e87d2c85f52d2dd49a0881c3025523ec2610c, 0x5e8ab46e9161401c8110004342314a0720001906d15c19889818805592691030560000890106e54208800038062014112c9044000fba1064ca84110220005ac112a107000000856044000320da2b833018805486639029a4, 0x3488184a8dd112d0920038000a4c502a35283104a800432020290851129017a086404218003445ecb7444800040864040310441484287e0ac5ad262f465e9016eaf60ac000fba105e81f80002043202011038118158fba10, 0x4902082b068308c0d6e8c4206b341c000490209a90565ba321818560000192408212ed496eb03256418e583742c15800219010014100562182181c21022c1f9568dd140a501c0000402181c0641b45706622643202018805, 0x368322480fa770e70186e4224000064904ac830c83960dd0b086000368322481048640403100ab35268566841f84e86868a158003425ee2743f0001b41912419d4320206e9735c61f5081ce1d8158002190100c402838, 0x190c8080620141c11d17a3ec452471041583f0641984306d2262b80f43cadd4b4af46083800025ce587e0000188e83723e158002190100e09d0d54960f50e0da33a190bf8194902082b18410c224b99430fc78526838, 0x5e802c000380d46750c8080f25cd0e0da03250c112481049b0189ce2b2278753370fc2d01baf70162540037a6e47383c8004320209915c44c5f5bd37239c1a8000384d81906606a1b48981115c2fa4303c82200033958079, 0x870ce8da032770a19735ee2759ab112d6254000060701a90e19d1b4064112481049b10c8080621e4a197312a02c958ea1068b4fe94c13202c003354342d07ead417a33d7b8990009204107e06e1d49680b606bdd2589d, 0x382180003300e01c00388802e244d86a0001f81ba160ac00001bb017014d242462ec584e09be70600c000644905fc340860700000300b0463683211d0ac1f8110000620e13602212e9204106a33a02c0c23112a1a04300b, 0x262640000601608c6d0380c89204121c33a0640a8cf2668640403100a00c3eb8839c565bb2d422c3f5690e616a159bc0c31b05bc3508647a0844a81b13200064ae912a00139021078084000da0c800dbb01502801d1c821, 0x4386740c8992ba20c3f0563ea0dc0b056000088058231b40e032248104870ce81919e4cd0c8080620144c97315e2d07ead42985644c8001549004eb3760c2bc003356225ac5500001608c6d064490870ce8194320203c899, 0x46368322480ac61004378186409660080000c40280b19e4cc118da0c89202b18458c2c025822070870ce8194320203f1003ea0dc3c0c50ea4b4088491ca264be8080000252387d39c279b93134622640000b04636832248, 0x734e3c540370000f852a5b044000f29e71f20440880048a25c4b011374e6852c02022001cdbc4148044000060a6ec05c07a254920958823ca30dbc1020620156605b11a7d4ce9b108a6783107c5f42740580000c0c40280b, 0x76898b934b1c86b9671285c05541399e13a5299d1162d6bad030112be0e0249660c2e68780a5806ee1e208e37e2a5d0c05016000af96b7fe27c1c8be1de8302c08e4c00dc1f049000089cd38f06e25030a5c4440781c000, 0x3eab302d80b0c83301010c1b48982015c2e4d5d0106e40c5ec0400000c0208485376030dbc1020620156605b11a7d5ff83948a258168974900945c1e513e2089598407e4a83d05c02e4c4a29562ae560ad00b2645701e892, 0x41a1a405bb0012424118da33a1903f1f53e40c8801fd0948002580500002c0480804001506831760424452473062081e82360608c000775ba08000006010834188056f030c812cc0160000303100a02084bb00a6de061902, 0x462c1269214985656907d43c458be8180fe08c0000800a870ce8da03212c6dafe0ba8540c0236ac08c0002a2fa2001180000c4745e8fb4d81f88f80b19a3fd0688a0160002c8df4866396280b0000141a80800001418808, 0x199524d018de0813310620000280b0fc37d3500c0180006d064016870ce81926650c4482a0000140419d60608c150793045cc4f3135fc2d011800010014ce8184621757e02a000020679334386746d01919a3fd06ac6, 0x4c628c55aa5038000028080543683200b04692c6a93a4386740c8155a8868668a708e2bd6b17316a574018890fa1e5c41ce13c04dbb06a0626104a83510c8f40da6f0700f01880019ca1c1c00000c02006378186360b7835, 0x3c03d52a5c0a01c03637500400019810020000033746e63683209605a0941f817262514ab1572b05680d23d04c0751c9c301afa1c23bf004700963986eae5cdb802000015010da0c8258bf83a038e05bca390780511e86d, 0x1ae11df97538003dba93e2ca5f91a89a3684650980d0001382401c03a109d537f70e7280e0007a2f482781d0000cc0f81c0008180101b00e8f40100000a8191c2021b41904b21c4e29bc0e36f6e6710010140208e5e0073, 0xa80837aa50e6e85d4b7e37e78ddc09b01e00002c014707b46d06412c0b41283f02e4c4a29562ae560ad17f0348f413239386fa06521201b00852c0354a1d9d140537ee84068000108550e19d1b40640ab6f6e6711ba01c, 0x13c9017b9bd14e6187fa4b4042c126af80aa7b592a0618e00829a6a4d234801000010015011ed42a8186d06412c0540140101a0511c80f6dedcc3981e54a13853010050ee1d1386060038e4a3e76e068010003dc0bc0d000, 0x1ba0344e8b46c4008000cf1babdc06800010018150da0c802c11a4b1aa4e90e19d0320c47f92f102b583c8e62e6ce17ba40004031bc160356d1c0100000a020cea1c1b4064188810f25cc1506401608c9d12f1aab5873338, 0x6f030c6c16f028001068690200000280b19e37406b14480bd007b0241a1a4078000103746780b01ac51202f4404d080707e2341e13487515a03c00006480de0d597068e0380000800a2745a36201a0000280804692c010cf, 0x1c62783e973286b592601c19a3fd0681058ccd57a17d4621fc0eb782c02e40f0000fc0c80e80000a870ce8da03260840a31154070000081b419005a1c33a064999430fa1e4e70131d8809080100281f86f87502800003008, 0x100158a0b45f8cdc7f81f0000200f0da0c802c01046028870ce8194984e8ac87d2e6c504e8b4038cd47f81c0000206d0640160082301401e3649e2401c60796b13a03c0000400600a3683200b004118078d9278870ce819, 0x3c0716b0d503e5cc3e87939c00c408134622757e01d1b04b80100000a0206d0640160082301401e3649e21c33a0640a9ce2b22796b33822c354b98bf0061e5bb2fc1020600986a19a8340838858c3b01081b00e8f401800, 0x8abf1201ab6cc03c0000620430dbc0cd1fe83566003000018040051b419005802256418641830d01f843a161be1645909831c92c4e32860435ca015519e2d16b0e2004000028081b419005a1c33a0640113c1b211807814, 0x140549d0020000219612f278308d885b11a054000050102c10119d4627a4f68d240c6540a0000100144e8b4358d980980000a00884bb000614c3d19d30403d1880f00001804005004425d80530f44ac6d0643ca878b8803, 0x1aa4e9bc0032e004daaa02160934079ab02814c8496429603c00240496468d73670280000432c1844bc0780000c020028da33a1900110976014cf2b781864089587a08a00c078d52345c0358134042c1268145f0900fe9ed, 0x6d4d092000d000020028022e81f5d81092c892c992262fa3549d16e0ccc010134e3084906eae81b2030860855440640000800a5d03ea4b1aa4e89922644803dd81092c85f46e20249a5b83330002a0000300800a5d03ea4b, 0x54407400005010008ba07d760424b224b264898be80d49ad3906b002480546aa4013a0658a1771ba5cc061284b42143901c000c50cf973032000028080045d03e93244cec08497d2c892c6a93a2dc1998020269c6100c80d, 0x180412b0fa4744181903200004005004054ba07d4964c9133b0212590be80d49ad390681c0161908625a1820340000800a008ba07d760424b224b264898be80d49ad3906b00038d080e87e1be1d40e00000a83486085, 0x2ae560ad01c03a599f40be23cba01139121c25111019000185e10f00c6ee1e225616e0740001c06e0f852a600380006097b4c228452ba271e1100e0001262100c80000c01406a4b2e004dbc0022e80380c9090a64683580e, 0x37a05406b78186408958032e003c0998401c935030ea71c425c59d10a64682d819356050068000100140305311a0e52293244c8190132c33e4bc9e0fa69a29c2384133cb38af81912c0b44b82504e0444f83f02e4c4a2956, 0x17c4781138d06eaa400a5c142111d1013000004098010007ccca013000018028083a2008b907a0064adbc00d01cbf97e19f278364f49ad06cd2c0780000c409bc1ab35cd2d9593b01c000030080044c91313a1aa92cba07d, 0x2e41e80192b072915268b04040357f2fc1d667c9e0d908c868f4a4c2aa8c4138360486917d199022070099660ca8300a2a506e168113a11dc6fc2fbc4744958560140001c445a25028000030057fe27cafbb0006de01cbe8, 0x498071220d930c04cb3019552004508a5770e89c7b9a3922d9db8010000dc2d3a137eee1d10f01582d955819000018040050a6ec00113244c818a100f2883784b02d04a0fc0b93128a558ab9582b4ffc4b89f2be16c681d1, 0x1686b17e34901c16c0080000c02002bb00044c9132060a6508e89720f400c95b787fe0e522a0201a03c6805b28857c6f09605a25c1289f07e05c989452ac55cac15a028900719ab35c011a48b125e0ad0d23104e2b80898e, 0x122be15498e08c13028aab1900386e88552a0380000566a1ec070000100149922640c2c101142200360250870b2410628d00240590b0bb16a4f0f534d3ee2d17c004000018040050044c91320601aec029b78006508b9001, 0x2c0d2407000010014009090044c91320649a2c10100d0dc038668ff41a60c45121694931200e3022049b12a110a0380013244c818679645ce32c090000104c9218466064cc6796453c0440000501000484a0201abf071240, 0x4e296dbc83a00e0001a2360369c40d3793240b130813000669150654526bcd1379022000848cf2661b44423645401cb18654e2d9d1481a344de40380000c014010012120109922640c0340700b0fcde0018ea5f8c09121ab, 0xfc1b8462a500e0000300800a424b20790304c9132066ec1a9188cf2662e85a21a008ec4ec24d160809bc0c32044ac6c160598498979970a8364c30671fa781200125ce9304b09700e045b39630268a432857454a9414992, 0x2fad440880001c008009090084c91320640401d120ea0fc1903708c2f601c0000501c004848022648990324d404034038bd1f69b005b510dc230b22a517401c0000501c008009090084c9132064040358113319e5905d007, 0x2122280084b1b6040c180d0044c9130181b87395e8c609a0451887e24c1904294e3f4288020000100340113244c80926a060024240200e4342d0038ff41a60c0188a0fc190370110f25380c23110a4980080000a4c913164, 0x18c868928db0f20608b1860a84f0830f8018244462a902000002b026a29b00700000a4c9131642fac09a70bd1f690cc72c500e000028010044c9130cd1fe8340184b760424020792c85f5a70040000140420d1fe33401bb0, 0x4481e4b217d6043ec0590c5529682f3526604f0038000100140200101a0089922600e1f43c9ce57a0600713319e2e86321a24a0414f0b50a83206c80c1181d003800010014008022648980680400e1f55e80e266738678ba, 0x6f00340080b05c0117e36b3560100000600a01c84bb06f014c0200101a16c05afc4806acd736c0160000300800e42429bb0186de08105b11a0089922644861000a1a1687a40788f21602c000050100100680226489803984, 0x2540083f0cc44c1906d3b021248c818c45ba081259740fab5cbeb000cc010000060024a96e8201304b40100000a0180100d00201c84bb00a6de06180b05c0110d1e95d490daa843690090680010000180280721214dd80c3, 0x14401c000060100140092a0041f8320da76042491903188b741021a59a4bc460072d492cba01554a3f050007000018040050024a80107e0c8368663b021240c6202026633cb22d75ac738c30ba53c1d00380000c02002801, 0xa020030205ba4a862103246ec0848020fc190660da44c010039844481e4b217d6a419823300004000030050100100092a0041f8320da760424919035ba080038112521f52009e1227397c24331c118a08fb2661490fac0, 0x6647a41213b01800001003006000008530020000090900200000a19002000008027f400400007012019012102d6b280580000401861806000008033780120000100620401c000010042e0020000020240100000200800800, 0x5f07dcfe2a5098821663290822414d00c00000c0200700c014048020020380621a1187a56607454a0acfe06e650b29aa8d004810c0780001a368070000081900680000800c0280600e0240085b2182343a2a53f81b97c2ca, 0x16a60bd8410142ed4d0600180000600e40a0480000400e0240780602000426208598a682081100003c0206e01e0000780602002403aca01e000062430200000618e01e0000580c01800003004004004048070060140600f, 0x2204c0080800603c0681201601804807008014073494342d0461e95985ec9782b0148c5a0801000040070022e40380000419804c00010010008e8811000048009420200000880c018000020010200180780c01c00c06812, 0x80080301e0340900b2f6004000010088900080002689802000002010860020000080200c12000400800]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 480904 428832 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1905 81 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 428832 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6],[3,4,5,0,1,2,6],[3,4,5,0,2,1,6],[3,5,4,0,1,2,6],[3,5,4,0,2,1,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 2072048) = true := by decide
private def ptags_1 : List Nat := [0x5eb150005e8c50005e2c50005e8b50, 0x5ed350005eb350005e9350005ed150, 0x5eb168005e3068005e8f68005e2f68, 0x5ed268005eb268005e9268005ed168, 0x5e2f70005ed368005eb368005e9368, 0x5e9270005ed170005eb170005e3070, 0x5e9278005e9370005ed270005eb270, 0x5eb378005e9378005ed278005eb278, 0x5ed280005ed180005eb180005ed378, 0x4c1820006a1820003a182005ed380, 0x65b020004c2820006b2820004c202, 0x3b28a0005390a00065d020004c382, 0x43a1a0006a1920003a1920006b28a, 0x4c3aa00065d2200065d1a0004c39a, 0x110400000ff40004c3b200065d2a, 0x1324000011340000112c00001114, 0x165c00001464000014540000143c, 0x18740000169c0000169400001674, 0x1aac00001a9c00001a9400001984, 0x1adc00001acc00001ac400001ab4, 0x1df400001de400001dcc]
private def c_1_0 : List Nat := [0x6a4c5093ae04803a79c9d0084fa0724c00f2039b12004491100489b62401dc18eec03b61020c28b0e341010224201020c1010a0c100ed830, 0x627512c02011a44ae8e804ecc1830044e12240242838009ab183401c3a300060e2004a181c42e0e0242d180139124d460d16d9509140088e, 0x10084000a1038800d1ebf7c1c004781403b0258b956e1042a2630a38080011b081002992100183269b82002840790b469208159830501781, 0x6a3c8361a0008a082040078c83d3040c4001a04452020040aa22000d023268c000464c1a0040a96300089428005089840002c00801004080, 0x2180c0cf0200083a6040040ac81801828402040088d0439db5382c309540803c641e702064473504008d0]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 946323 2072048 autsM_0 autsA_1 autsB_1 specs_1 [] 7 7 127 63 49 19 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 2072048 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_0 G hModel
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_1 G hModel
