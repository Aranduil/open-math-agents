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
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 480904) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6],[0,2,1,4,3,6,5],[0,2,4,1,6,3,5],[0,3,1,5,2,6,4],[0,3,5,1,6,2,4],[0,4,2,6,1,5,3],[0,4,6,2,5,1,3],[0,5,3,6,1,4,2],[0,5,6,3,4,1,2],[0,6,4,5,2,3,1],[0,6,5,4,3,2,1]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 481952) = true := by decide
private def ptags_0 : List Nat := [0x1005518b1c06908b1807108b1407108b, 0xc01d28b0c00f28b1806918b1007118b, 0x5647101800f38b1c06928b1402d28b, 0x5a671000526710005e4710005a4710, 0x5aa710005e871000568710005e6710, 0x526810005e4810005a481000564810, 0x5e881000568810005e6810005a6810, 0x5e4910005a491000564910005aa810, 0x568910005e6910005a691000526910, 0x5e9310005ab210005aa910005e8910, 0x526618005e4618005a461800564618, 0x5e861800568618005e6618005a6618, 0x5e4818005a481800564818005aa618, 0x568818005e6818005a681800526818, 0x5a491800564918005aa818005e8818, 0x5e6918005a691800526918005e4918, 0x5ab218005aa918005e891800568918, 0x5e4520005a452000564520005e9318, 0x568520005e6520005a652000526520, 0x5e4720005a472000564720005e8520, 0x568720005e6720005a672000526720, 0x5a492000564920005aa720005e8720, 0x5e6920005a692000526920005e4920, 0x5ab220005aa920005e892000568920, 0x5e4628005a462800564628005e9320, 0x568628005e6628005a662800526628, 0x5a482800564828005aa628005e8628, 0x5e6828005a682800526828005e4828, 0x5ab228005aa828005e882800568828, 0x5e4730005a473000564730005e9328, 0x568730005e6730005a673000526730, 0x5e9330005ab230005aa730005e8730, 0x5e9340005ab240005e9338005ab238, 0x910620108906201005e9348005ab248, 0xb1062010a9062010a10620109906201, 0xa14620109946201091462010b906201, 0x9c462010b9462010b1462010a946201, 0xb5062010acc62010a48620109c86201, 0x9988201091882010bd862010bd46201, 0xb9882010b1882010a9882010a188201, 0xbd882010bd482010b5082010acc8201, 0xb50a2010acca2010a48a20109c8a201, 0xa48c20109c8c2010bd8a2010bd4a201, 0xbd8c2010bd4c2010b50c2010accc201, 0xb5222010ace22010a4a220109ca2201, 0xa48830109c883010bda22010bd62201, 0xbd883010bd483010b5083010acc8301, 0xa9ca3010a1ca301099ca301091ca301, 0xacca30109c8a3010b9ca3010b1ca301, 0x9c8e3010bd8a3010bd4a3010b50a301, 0xbd4e3010b50e3010acce3010a48e301, 0xace23010a4a230109ca23010bd8e301, 0x9a0c4010920c4010bda23010bd62301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd4c4010b50c4010accc4010a48c401, 0xbd504010b5104010acd04010bd8c401, 0xbda24010bd624010ace24010bd90401, 0xaa4e5010a24e50109a4e5010924e501, 0xacce5010a48e5010ba4e5010b24e501, 0x9c925010bd8e5010bd4e5010b50e501, 0xbd525010b5125010acd25010a492501, 0x9a50601092506010bda25010bd92501, 0xba506010b2506010aa506010a250601, 0xb5106010acd06010a49060109c90601, 0xa49260109c926010bd906010bd50601, 0xbd926010bd526010b5126010acd2601, 0x92507010bd626010a4a260109ca2601, 0xb2507010aa507010a25070109a50701, 0xacd07010a49070109c907010ba50701, 0x9c927010bd907010bd507010b510701, 0xbd527010b5127010acd27010a492701, 0xacd28010a49280109c928010bd92701, 0x9ca28010bd928010bd528010b512801, 0xbda29010bd629010ace290109ca2901, 0x34000000240000000c00000004, 0x840000006c000000540000003c, 0xc4000000b40000009c00000094, 0x14c000001340000011c00000114, 0x1ac000001940000017c00000164, 0x22c00000224000001d4000001c4, 0x28c000002740000025c00000244, 0x2e4000002d4000002bc000002a4, 0x47c000004640000044c00000334, 0x4dc000004c4000004ac00000494, 0x55c0000055400000504000004f4, 0x5bc000005a40000058c00000574, 0x5f4000005ec000005e4000005d4, 0x62c0000062400000604000005fc, 0x6b40000069c000006840000066c, 0x714000006fc000006e4000006cc, 0x77c000007740000073c00000734, 0x7dc000007c4000007ac00000794, 0x844000008240000080c000007f4, 0x88c0000087c0000086c00000854, 0x8ec000008d4000008bc000008a4, 0x92c000009240000091400000904, 0x99c000009940000094400000934, 0x9fc000009e4000009cc000009b4, 0xa6400000a4400000a2c00000a14, 0xadc00000ac400000aac00000a6c, 0xb3c00000b2400000b0c00000af4, 0xb8400000b7c00000b7400000b54, 0xbbc00000bb400000bac00000b9c, 0xc1c00000c0400000bec00000bd4, 0xc7400000c6400000c4c00000c34, 0xce400000ccc00000c8c00000c84, 0xd4400000d2c00000d1400000cfc, 0xd9c00000d9400000d7400000d5c, 0xdd400000dcc00000dbc00000da4, 0xe2400000e0c00000df400000ddc, 0xe6c00000e6400000e5400000e3c, 0xeec00000ee400000e7c00000e74, 0xf4c00000f3400000f1c00000f04, 0xfb400000f9400000f7c00000f64, 0xfbc]
private def c_0_0 : List Nat := [0xa9e7001b4a4cd6d79ccee7b07a2d0e7f419c000342112e68003c275a248386a740302513e6003699bb5e0e93539ad028342a1d128b46a3de2f37abddf2fb48bf0a7960069a6c2fca, 0xcf67f4da5d00026b9bce68f3e004b2b05f9e000c5efcbe62cc34287ead2499d6099b3a0088058339dce8033a118e880471ece801cd121183a3b9d0069249cd5a4d769a3ce490019c, 0x7f6985e8e23efd8a7a34195d87ed00008e5874efc00b2d06ff4400844a0639dd00a039a155bfb4c2f47688f47ee6314d065766740074333b398008eb2c27a2002c74bb4cfe8400b2, 0x799a0caecce801b0a07be7441a20e3f850ab128c740c13546ccc793e3b3400050363401a11bf61a7ad000062f750081b1a158aaf4db4d01e92abc1b9021ba0000c5efcad00a039a1, 0x5072b3a5842b74628c5e07f44280e68562ab7f6985e951b80f40133e470060065afcfc687468001b4019021d0d3c80c00f76c283959d10688501c12e8556fed323b410e6e9e4f847, 0x6e15e0e207d1839e441d2388ce82a37c38384b73c00f75036394dc2bc1c40605e0f51c4674138a9ce4ab2034797ef3c00bc5d1179c0047119d04e89b2471cc001107abcce801eed8, 0xd086850237eab21a79e88039460e791ba0c02715024b25166c04df423f62479e880158fe0df40008b4891b9e007bb6141ca01b70c05783be8419de673d58fe0e00c00f75000db1ca, 0x44d92841cbf578c6169c988ed3374800037bb6141ca6e180aedd83be841d1936991c466013a26c9420e5fb125e3185a7a39311da66e88034ba11408d6526cfc9800f7107451da6, 0x5a0a038b37f751811c231a01c1375f48000c0944fa8000f89d22b33506b9ae9e9801eed850728afd2d369743261449d659fe9001b0a0e5181bbd101a3b9e4660138fdd23e04959d2, 0xd32392a371674cf87960434d074207558bd3000b47f08ea80059135f9a18081dfb2dba2de980348200f09e4f9f5a073a91c0704e27270074406f76c28394602bb77a5a41049f3fd3, 0x5da2e4fd3592b3699fd2e991c96228e52a1a7ef57ac685475d9479083b406003e051dbd700301887c32c4dda81eb0008e746eb10cdd50036140f701f4917275df4794280e68556fe, 0x142b0d0a8ebb28f21076f4c00d85000c2fca470d176606eaf067d127394ae3c881f8f5075f748382590f4400ac53197a40065330f411414551eed0e19559d10036141ca7b80fa3d2, 0x152afae006eb5cf1a6d28cfac0036bd4445b512a00e0700271a81ae9801b0a00185f95d136f3fa6c6603106895142b0caa8eb851b8ef2704591d10036140030bf2b9e466e2ec6895, 0x391c44ec0a022b25332aa7b4cf823ac9dec8a8d1a6d28cdc2df0d1c5ffd8007385adb6ea03b200220396353da67fac2aebe9956cad2998f4823d8cddad88a820ca1c4ef60002d, 0xacf617c11751b51d5c1a57576cc2734000b2a981d1ca6ae0d0eb5d63b47b00049b081c8e281118cbb689809d29ec2945011592997db4cf933ac9dec8a8d1a6d28cdc2df0d1c5fed1, 0x341b0a00185f94ab84f4c34287c2c84749a9e0f6954aad5aaf58acf617c11751b51d5c220d2babc6093fa2006c2800617e534253d155c27a61a143e16423a9e0f6954aad5aaf58, 0xb64aa5755b6d5add57b7d62e159b8dcae774ec5dcdb76bae7a16956e86bb4be8699446a87a88ba200089e9dfda0042db86098cc25b2f9742c008898cc4008eae110695d5e3049fd8, 0x273299811ed801a0d85000c2eab44a3ccc4a6ef4400d85000c2fca6874450b14ad26a76bc1ed2a8441a5558f5636d5fb158acb4001d16836140030bf2964ac9ad26a76bc1e6f6954, 0x8afa1a6611bfde9dff00007043eff7c00411d487be005e31c8fde0005c50b2da5af0749a9d52ab56abd62b28e1a572bbdb222f0c04f66f7023dd000c9c0d60d0be28cb3e77000bb, 0xcdcd6d749b65b6dd6fb85c6e573ba72959ddbbddaea966811cd8d73a1b4359e6e78072dff08457d0df119919d31116a43e2002fa1a6611bfde9dff1001d4ee211521de1001d3bcc2, 0x82f4400d85000c2fca687443428592b26b49a9daf079bda5b2db6eb7dc2e372b9dd3bb77369b08e74bb5d52de2eab1981d37c0e5be5a871f0a8dc6800141d1143600617596d2a783, 0x36140030b8a1581a687291c963691459de7c0fc46f53a31bc59e7ff8c0045eab1bc4001c0ebbfd1ea803a22f18c03a200e88ffab051674401007c8b47c4182f5401217d8f8622d, 0x97cc265339a6371834682f09fdc66f90009b3013fb88d51a808a2e659f559e4ee003c8fe7e863c800300d1c0830dc41f25810c0fc800d30a022b2566d33fa5ee2ec8a3465b60fbdc, 0x954ae5b859761a5f8798623138ac5f8c693299cd31aa6c679088335d9809cdd600b4d04c7fb7ce3e30036140030b8a165b4a4e6ed7839ad4f0985c361f1189c562fc7ca954ae5b2e, 0x6c73d76454b0722b0e4189241e70026cc0dc50360342808c3447082d961bcf7f2e792cb95d917cc00190d177e50037579d7f2001a0d85000c2fca0d0a164ac9ad26a76bc1e6f6984, 0xf3ccb003499f95773422295824a44b79086f80454586509a43cc004d981b8a06c2392a47dfba582f7f38dd08365dc573c13f38007edc50361370d4179f3c430e4822a3af38011ca0, 0x6c0682e3458aada553b5e0f37b4aa4aa572daacbaad2fabcc2b132accce695c52d74e04f6131fcc6669002a7b49ae6ed778bcdeaf77cbedff069b3038e552b96cba5f3050363ccab, 0x1a4ca673452f90c0d25df95bdd82534800d850728c01a692ec6e345ca3dee70251607af56900088a06c06909a630371a4f72c0ef43cb102ce10275a248d4e80604a26d200181c6a0, 0xcf754581cf4400823e1b483cc00827920cd72c7a00036824190a581fa7e401d1d73fc80064a5827cb0036140030bf8d63b4b5e0e9353aa556ad57ac5673735954ae5b2e97cc1a1ca, 0x409ea1b142d1ade8242ea840600687988ad2f1b6140030bf2b97e727f9c004012c35f30e3cfa400d801a802ed2471b7c6b1a4cd6552bcde0ea6ab6872bbcc216b77cc608593d77cb, 0x3f6247b69001581358e6f076ba9d266b2a95cb65d2f984c5cca7760f803048d9650af40080156951734000d85000c2ed0f1aada48e36f986e454b073d2eae584fcf0e6ef645acb, 0xf24344a3f7a9d0d8f47bbf8ae24f1f8c00a145985461c700e17e4938a9fc60055a0158133db412a8e58e6f076ba9d266b2a95cb65d2f984c7bcc72811ce8c946004ccd7361bda401, 0x1189ca7878984906f1800386d7f02c00ab402b0267b4aa39639bc1daea7499acaa572d974be6131008b7c647f3401f6581fbde1ae61a82d7e01000dbc90d128fdebe60035db636, 0x472c73783b5d4e9335954ae5b2e97cc2624833b987dcbf1af1964ff18005a3f7d8dbc64727ba7c6004027db7e61d79fc7e300378c28d70071fcf936969850d3df9c00bbe7f8c3be6, 0x7986ce2a7f3801851105f8c00ab402b1a095472c73783b5d4e9335954ae5b2e97cc2627b09804906705f8dcd047cf997860dfaedc04f1c3240200168fe0de6002ad00ac099eda095, 0x58011cb1cde0ed753a4cd6552b96cba5f3098b40028d49920020055a0158d04aa39639bc1daea7499acaa572d974be613100b0bc6483382c4b047cf9d78e116f9002003011cb0e0, 0x751b7ce007e444fbeb003e61c7df500037e98a32502cb8d8ffd2000906e29e90000d47e4301b548e1111b106f3911a4af04f380152a32379000211403d920b27841480b0032e363f, 0x147b524aa1b7ba42581fc0fda0010891cd1a3a8497fee0006033ec10892071adf853da008748424221346bd8005238433e90000c02454b0a05c8e4dbf5f0212002fcfe97cc3bd5eb, 0x1804168d142b100964726d779e4f35bceda1c2f08e920efb47c5b90fb80103829608321f68008abb6b757ce00018051c9b228b92c28f38dfd26051fb41e0b64c0c9fbf058008e18, 0x2b14a29ee000c4fccc60038fa6864b9c7dee0000d368e0082d1a285625901ee3011979ef708dbe0f8118f87ff105801e6f534fc40036363f7e000142591c1a7e9b58de2cf3ffde00, 0xdb80120f31096b6cb82bed801bbdaacc4e155a48849b6004d69383cded36bbadb6e76fb8da8006c0b01a03e0fd7c20c2c3f74fb88a407a9a4dabff5fb800807fbe1a88d0bb83dc9f, 0x74bd623223a83b6ec983208fd14db80040868242801ee850d81603228b99ff07eb51f0831f901fef536b8245b63aede0906dc15c0ab8489300a000f05645b800169709d2308448a7, 0x1f6da23b70720da50a00382232207175929d09edc00177f071207275039a5b6000151bee1b02fe0fd6a3e106171fbfdc10a916d87cf38241b705718b65224c6c8002f22dbedb6c00, 0x7bbf5002d7f0715c0d0fc75b2001b02c07ee02a35b22d85434f7b7906e7c7115772b6c27f41079e0500081ef040b0955db90020c74d37bf3c412788edc00d902a37dc360580e15e6, 0xdb00223bbdaad04e0d59ad62e191185a3d28000d816036cc291a17103ddb20017101f10a000157a0bad0d806d9469145ccf84bf5f1290b0fd6d28a9e0ea959aad62ad576c8001c17, 0x702316c60a9d2aa4d90002c063602af5b3b6888391a451733dfb2941859c0b65254e9460a90140135a55af079bda52ea34ca85369f4ea5000070a4683840f7ddca107b514459660c, 0x5eacc18d9000141603072f530bca6248d84769a60001613e91a54b0cace9800071145cc909a602c277ee90334b59a60008d22b3e52d96c801b3a4a5ad56c276c803699fa58010616, 0x2c06056ca611a45170dd9f097eca42c925b1b2a783da552b559aad62ad5702801b20b0ba61efa41049e96b31406969240fc7530000282db29888881efbb4185b6b16492d0d828, 0x6c601a00a6c8e202308036314e000803f23a6801b2d37b880b123920002ef7d249e96b31406969240fc41b20005df8068d228b99f094c2d56c2767802a79bda5e2fb79be5eaf698, 0xa150e8945a351f39a3d2520645f00035c3bbdaad050b30ab829a5f12440ad160704e3256006ef6a2859c8a1e250604a334d0009e9bbb06ed5660d005369c2206c5c1c118c0340010, 0x5801b2e192158400b88ef81ccf006f3700bdaacc1600de6e36ab5142d03e169182c000b02b3db2e192034ac20dc446460e42af6446b4897d68b314014019bda5af0749a9cd68141, 0x67800060b0bbdf482093d2d66280d2d39a1f8e839a40b000159e0b7beed061619ed524b4360a1cab3070322c0b000159e03104441dbea602f78d3696d46cb4460a0266059c4dc01b, 0x954ae5b2e97cc265339a63719a6a5e95a6ab92351f10a11446468319b83b84ee7450b4510846e9c00f48649f10111620724000d06efd69800077e05a345d0967cd5300b002d56c27, 0x4de9a6b49a9e0f37b4c252e552b96e174b2ec34bf0f30c44cb1333c54d3178dc6539486027b81071788770b03f81c240149da66c068d174270735a9e130b86c3e23138ac582c0a9b, 0x18b9a60b55a6dd3100c875fb0a70488d85772c9001095b02d64054680c5cd355a6e48fd6a3e2142210c46468319b83b84ee7450a2108dc90003d2040e9c0002a34062e69c2416ab, 0xd300f42ab17490c0e05d8caa00070af067240002d360501a345cab69c256d241140df058f4c2400054680c5d4e84ad96ad305aae4923a7c900014080643b14a780249095b2d40a8d, 0x59527699bb5e0e6b53c26170d87c4627158b02a6e552b96cba5f30994ce698dc669a97a501ab1006027961c103418fe2fdcbc002120b4d80c50225620206f82c065c3510002d3605, 0xe9128cc1c6f400df51006f76ab1590a2f200a882c0ba6bc68468bc19f5daf7800546120b0280c501a56201a6f85e0fef0008482c0ba6a80a2a2b2a5e96f08c708cea20005c26a028, 0x71d440ba6d0ac55634f2cd6a76bc1e6f69545dcaa572daacbaad2fabcc2b132accce68a5ec128ccde7d9bef0008482d360501d46f0602c5e5efbe1a7949ebb2233583dc23aad4a80, 0x305e2a0e0142c9594b4069464835dc8e9d780002d366071c240ba601de050b2564d6a76bc1e6f6984a5a030ba569e1bcabbc3b58882fc42431269c5779858bc6f7319780002d3660, 0x97619792fc3cc31132c4ccf1534c5e354d8c34b45a600bc424169b02e980750708a164ac9adae969840696ff24418cf034e7023223220c844af14c13949d5000546120b4d8174c03, 0x1a54d006746af158c2220cc387b09aed8cdf65118104e758200005d302e1351bc541a628d08d17833ebbec0a00a85e1c90905a6c0a03592b26b53b5e0f37b4c2202552b96e15a7d3, 0x4821e210a04a37090021033218808448100a469d600592d450b16980011a64d814068d5e0a03444592b177dba5a037da57c5e7ba232b9b48cf4058034ce44d81407a158aad128f, 0xbc5e82812658e460fe040021f1c0d877a07df535d003010e820b7a003dd0a3b123aea0fd651ec211dbc0034da5a5b4d64f7220f1d6fd40742122483541947b3d476a2000a04a3750, 0xbc2ad2e8082104bababd001488d01fa6287b41041f0cb108c20978000cf7ce5de9b36ac158b4e9f51000f644577f001061dd2b4e960b006980a030402c68f7d28f696b2698a14951, 0x1a35480b703f9ee33a893a2d0fbc2b100303eaad97e908452a20004385368dd329016e07f3dc6603bd0984904a8202f0abbc00010e14da374ca405b81fcf71981406d3daef77c4e, 0x621a4dea87f0034c0870d45fc83d2e869628590200151043874c9b0280dc1782bbfa4524933f8009bbcbdf7c33272322d0fbc2ad007b82328825d5d5e0001908c52f000043874c9b, 0x9310984485d918c0c43ad45b0e133be0de1954490006d0d47a4057a880222ea3686a3d2086be0ae856f47420523d27e4c0008b21950d2813834e092000068002a0c74fd5d8648cc6, 0x4023936e17f3808d24364985efa2b90c8303f888e480001a005005edb19906908aa2221911be24c004726c8c95142b12c307b95e44fa8788f447c92319ce69920011c884a8a12d24, 0x4681547e4231b5ee5774139900f64c4c7324002b12c3072000108e02a55c89b018a164ac4b54d00309206ba6fd7c1b446c208af99007ed9b05ed7f001c0003028212a285625860bc, 0x36498012475c9000eb0c8769f0913092375007c51d60084c80450900499d60f084422a264206e40eb0049a1a847589af11a8a849d60008052357800084452188541d61b084524c00, 0x832010004d81406084aa380e8d5239248e1f4c9947cf235e9d04e6403c20c9bda0f98070048a40421146ef6002bbdd066cbc84182e921de800c88a13af2000ed3dc1092b899eee9, 0x10892f17a00698169b304422e222c40dee803d8c9588b6506c2515930000e9b0280d1c47046fe48e914089590340490008e4d81f7ef735980068d51b903a1b884544c1274490004f, 0xc1e6d312a95cb6ff2e97cc2f9244b391ac2f5d82c0005c04c8693346cd3bb7c000a1d6a39300136073001406e092698172627efaf4b2dad2f7ba52c0ca46bb1e82c00101428c37ec, 0xa5e964c000581d36054711e482846aa8daf7df93d900f64c4c73240002c0e9b4711d246001ab12ce4542011abb3486b3cf87ebfc466befbd248004d81cc0e30182e4cb2564d6a76b, 0x5c8c1149024af98852289c62a900002c0e0501c934d2614069597c402f9a8f808948465b8ec9001a64d81cc00501ac9594b40694688d5df77a64436df2f80063af0957c002356c34, 0x26c0e609238016e302e9920285b28e6b53b5e0f37b4a5e10372a95cb74b85970c9078697e1e618899626678a9a62f1b8c27c541e126524001a64d81cc00501ac9594bd28c906bb, 0x196c35f7d0002c0e9b482388e9230491c005018a11aa3555f1efd0df8c09ec96403ef8000d981066b9313d900f293261cb91877c4300be0c6f80082bc8cf7c004562e12f53a04926, 0xd6ebafb9c47259b0411c439f2303eb08d2a823a31c23ace0016935da66f0753b5d274fa8d4eab57acd6eba552b96cba5f3098df51c96208e21cf9f59663e839090d189223e70003b, 0x2fa58708ece3633ef9572b0c6643fa4b40823c3205a3e8297c01116110b40006c0bfd680181f60a8d6108cc8abcf801699bc1daea7499acaa572d974be605f98ed34fa8d4eab57ac, 0x98622658999e2a698bc6e309eef609ec883368a5d9434093822a1b0380136073000c1724702411c47495f15896722011abb7f678705ff6c3a2b9c2782c003e43255911108e7000b4, 0x4481c94e1419bf48fda5999669f13a4000cf5985def272f802d60b05801313f058000a034d81cc0e30580562ab44a3f4d35a9daf079bda52f08803392b4b2a95cb70aac9761a5f87, 0x72619d19a68913000106e19c0089b48dc980001efc0b67815665f0a89c3690494562698076dd200047df9dad13ab397af677caa572c072619e98003a5823c223dd2e15688000a8f, 0xabdd200003df816cf1417d66050984a23178b08106f7028000a07bf02d9e284a4a5662747a24be034826094e14fa30de667ebfcd8ce350c5cac006014017e05b3c505f59bb4eaef, 0x5b3c2cf710036220ea617c00170b0342c0003df816cf142ccbe05482502acea68923281074580a00485f816cf1417d66f71007a23220706e2694005f816cf1417d6613094462c20, 0xa581d68280e2cfa9278647c1c2412c703e000be9296275986b9a0503c7846228e81c001f104740e000704624050000c0f7e05b3c0ab413acc2cf70f880bed90d7363a0ea600c017e, 0x6958000e48430401f1387969220986e261e000383e165a0a026b30ab3a9b1912240001f88880be162b2d1062812c59661206464ac000fc44410c940a04ab38f83037162f8002fa4, 0x5511c4000018391aa0678ae6b49a9daf079bda5029141a3d0a8d43a2d101c000f95a9353b5e0f69b5aa52b77bcaad48415688d5c1d58df576b2bdad838001f2b2403cb3140156819, 0x8820e98318d7a000700d408d15a551c64752504088f486411174c000400e01a811a2b44238c9e42b255d696480e484f94a00056304b24000378515800a0018391a2b4719110a4, 0x436400a0018391a2b47191d494d00c12a205eb221ad9112f40106319ddd2d900280060e468ad1c6475253403010223c8105ec5dde1d68b8240575e800e86c772a6184e3b075acd1, 0xd408d1583930454b238c8ea852504088f4864c117705e97a005000c1c8d15a38c8ea4a08111e44aa617a966c8769ee084bbcaed14c0001c0350234569547191d49410221c317, 0x7525130454b2f43ae38b05024cb4a002143671801408d4c0b97a9c018ac1c454b238c8ea20429282044791c31730148284f70462341b123657a007343825168d216421d1b1bd24d9, 0x7c9f400885ea54802e82af40178041017a000700d408d15a211c64f22617a5870a903aa40003806a0468ad108e3279246f50e91d48bd0038244574c000400e01a811a2b44238c9e4, 0xa39214401b3c9826f520001c0350234568847193c8205eb80af0f0a180f0c84aa0bd2c9bdb9000a45000cf00e468ad108e327903ae12c6fdf67f5e9f48a95042f400966486c487d, 0x7aba69e9520115c896122f401198c209c8005000cf0a4860391a2b47384d88310220c9e49143c28e960b8d90953dfa444f85e800400e01a811a2b44238c9e4522f5c0602b919c30f, 0x5e981c06b7b3d1d0fe092092cc822bd800c98c909fc000700d408d15a211c64f20803a78131f48a957b3d801107d840eec8df3d800a0019e1490c100391a2b44238c9e4709b17a26, 0x6484a1ee835c9c00a0019e0400e468ad1c6444114723064255f2820810a2af4419888cd69380248451cb222682920012cc975a092b121bc9000a0019e01c8d15a211c64f22937b0c, 0x75a917b0c303803a1bbd1ae4c20000801c0350234568847193c8787b4924e2694259927d1204905ea8a210fa004711472c84aa082115749b250005000cf00e468ad108e327924e96, 0x52000fe627a19090dd4a000fbb4cdcd70749b5d4f81c1e170f89c5e371f6a0e01ef791bee49e1b0dd152f0688d000801cb1590a0fa000700d1aa015a391064f208128783eed562b2, 0x1af60f693c5a9ec00071f73783b5d4e9335954ae5b2e97cc262463000d48f4839917a00da527376bc1cd6a784c2e1b0f88c4e2b172a95cb65d2f984c4fe944763718768e1e0a0dd, 0xa580cc08d2bc907abc930a9f7d619d772d5ccc66b328d0016078bc930001c7dcde0ed753a4cd6552b96cba5f309898006a47b490007dda5af3749c1d4e6b61b158ec965b359ed00e, 0x984c76954aad5aaf58ac80cf02baeaeeb8443277a4e0001c9056bb5e1124c0001b71ba7f92000fbb4a4e6f076b9ad4f1d8fc86472593ca6541d2a95cb65d2f984c6a955ab55eb159, 0x1025796455df7bab27001f66bb4cdd4f076ba4e9f51a9d56af59add703a552b96cba5f309880d1b2693b61b87f14aec69afd81607b08468011a0e3ee6f076ba9d266b2a95cb65d2f, 0x360067dda5af0749a9d52ab56abd62b20ecdcd6552b96cba5f30989e2bb5c323824e2b5df78892c0000cfbb4b5e0e9353aa556ad57ac5641d9b9acaa572d974be61313c576b864, 0x984c4c0e122af06c200195d31207d0947e7f17c19300001838fb9bc1daea7499acaa572d974be6131da552ab56abd62b35dae6cf65a7d46a755abd66b75c1d41f3f5f0c2bec7993f, 0x2b8edacc631500007dda5af0749a9d52ab56abd62b20ecdcd6552b96cba5f309880db078aed70402896118c8134af2c8ac64c4644a4191260000e3ee6f076ba9d266b2a95cb65d2f, 0x223e8825d5d5040020098a0fbb4a4e6f076b9ad4f1d8fc86472593ca6541d2a95cb65d2f984c6a955ab55eb15901b60f15dcb570c92c30119c33f4c65c5740636767e007e0acc922, 0xd79636141000804a0e3ee6f076ba9d266b2a95cb65d2f984c40660a0d09f4a4a08001c7dcde0ed753a4cd6552b96cba5f3098ed2a955ab55eb15901890afcfb0571cb5faf5080029, 0x974be61311072cf07684375d04327b2e8800072380662102ed80453b72e860010094fb35da66ea783b5d274fa8d4eab57acd6eb81d2a95cb65d2f984c407416b1fc52bb158d210dd, 0x1f41c0352510834700038fb9bc1daea7499acaa572d974be61313008050fa121755bd9a30001c8e01b58c543a21047cf4903c8e145000391c03311fcfb9bc1daea7499acaa572d, 0x36b628c0007080509547094fb9bc1daea7499acaa572d974be6131302f4bb426ff38754500080261c87094500e3ee6f076ba9d266b2a95cb65d2f984c407414ad14c1465251e8541, 0x74aa572d974be613101f975f13d81e1b87f6ec20b14700080270e128a01c7dcde0ed753a4cd6552b96cba5f309880d1c95a2c9db87f3150dbb4423907aac17a13e8d13a2000c848, 0xd3ea353aad5eb35bae10038273f0e4384b41a251e90f6bed09ec00071f73783b5d4e9335954ae5b2e97cc262601009406295250a90003ecd7699ba9e0ed749d3ea353aad5eb35bae, 0x1141c7dcde0ed753a4cd6552b96cba5f3098a11f3001f1046cf2ef1c28400072351c7dcde0ed753a4cd6552b96cba5f309891c40950406822e98688a7e003ecd7699ba9e0ed749, 0xa3bee110674a18824f86c8104831c44e7e00071f73783b5d4e9335954ae5b2e97cc26258a38f8b6f96f0e28e0022838fb9bc1daea7499acaa572d974be613101c7a8ddeea90e4147, 0x984c44143a384447127a98c8e6c6bd1c008d0700d2b27228f9acbb3f8be0d47003e21a7ba1801ec0e46a591c7dcde0ed753a4cd6552b96cba5f309880db0dc921fcc4479fd0c5f42, 0x4b1f73783b5d4e9335954ae5b2e97cc26220a3c9e58110cb21f6453ff7bcf47000391a8e1000c349593915acbb3f9885f42938001c8d4700cc8783ee6f076ba9d266b2a95cb65d2f, 0xa9d266b2a95cb65d2f984c4073f3251e4f43112548a3fef49c014701cfcf0f6072352c7dcde0ed753a4cd6552b96cba5f30988824f2c0886444e18c1624e00072351c039f990f0f6, 0x71f73783b5d4e9335954ae5b2e97cc262451f31bbdd59fc1bcc7f7fcfc008017bfe7e0007238fb9bc1daea7499acaa572d974be6131112548a3fef4b000f6072352c8e3ee6f076b, 0xa4cd6552b96cba5f3098c9cc0dd31b60409508d0d90e93bd1c001a0888a1b43000391a8e3ee6f076ba9d266b2a95cb65d2f984c64e467b25840033c192872c9fa559011960000664]
private def c_0_1 : List Nat := [0x35e207f168515b48001fc5aada38001c8d471f73783b5d4e9335954ae5b2e97cc2632723181ec9601cb1ba7f31d1c8abc16be1fe3feaba79ec00a4b0000e46a38067dcde0ed753, 0xa9d266b2a95cb65d2f984c440f64b49cc046965212a1a0cb85ec00071f73783b5d4e9335954ae5b2e97cc262601000c8a355e0d9c2d70d1fc5b47a40fc4d05a4001bf21a4175d148, 0x7b1f69335954af3783a9c92167f3b2b9802f92000400e46a542203641e1b01a8688c50967b238fb9bc1daea7499acaa572d974be613192232f24e5eb03bf24000391a8e3ee6f076b, 0xcde0ed753a4cd6552b96cba5f30988800662231d1b8923c79f9727000391a8e3ee6f076ba9d266b2a95cb65d2f984c440034a8459078921888cdc92000068d100392a11641e05096, 0x19e0c9cb22b1bbdd5961fc5eae4c4b00098a0a60000e102340678e5c911c643ee6f076ba9d266b2a95cb65d2f984c48bde93b1baad67d15c8243f53906b3f9600248f6072351c7d, 0x46288c62d2eaa3a6ff248d6830e4c001045476504000e3ee6f076ba9d266b2a95cb65d2f984c4067f4fab8c02f5dcfc0127923d81c8d471f73783b5d4e9335954ae5b2e97cc26220, 0x72351c7dcde0ed753a4cd6552b96cba5f309880d2c459fb72169f46288c7e2eaaa28c7260138a9137b00258d893c91ec0e46a38fb499acaa579bc1d4c40034c2588b3f6b3ea169f, 0x70a12a8e3ed266b2a95e6f07536e42e8b0e4c048a8adecbd8000e3ee6f076ba9d266b2a95cb65d2f984c48c8d01bb9d1462bc7d30001023658d84c3da881c46801312c6c49e48f6, 0x95cb65d2f984c5ba471036038284680ddcc07451a491f2c3ede63a3aa494e02920001c7dcde0ed753a4cd6552b96cba5f3098b74c0d8100a04a24842854e582d9c23d2400081b01c, 0x921d8b4c9899168cc22d0001c8e3ee6f076ba9d266b2a95cb65d2f984c406f63fb748e6031081b01c14254247ce7a854ef980354925a1d1458b0da1168000e3ee6f076ba9d266b2a, 0x3b324247ce7a9df306373d8746f62bd8008d071f73783b5d4e9335954ae5b2e97cc262e18b960a5187b0001c20142551c8d3ee6f076ba9d266b2a95cb65d2f984c406d80e3d8fe62, 0x32309d42e851004a564e3d95b050dc3824ee3a1addf1f42b6642512938f9c5a00080505a072551a8e01991842e4e3a8ac25204288a7dcde0ed753a4cd6552b96cba5f30989fcc4ee, 0x974be6131018ad84cc32112d2bc66da89ef6001f66bb4cdd4f076ba4e9f51a9d56af59add703a552b96cba5f309880db0dc85b7454bc1a6bf60571ec1db200100a11a0e01a392a5a, 0xb2d9acf68074aa572d974be613101b6456f661192d2a53c5a8ea9c569390212933b494780023b1aa515e30cec23c1e0008d3eed2d79ba4e0ea735b0d8ac764b2d9acf68074aa572d, 0xae65f65cfd886c25af875184aea930001c7dcde0ed753a4cd6552b96cba5f3098ed2a955ab55eb159aeeceb92400080508d3eed2939bb5e0e6b53c26170d87c4627158bb0d8ac764, 0x3c1fc53267b331b0dd1a6bf603d2c420b4002d00cf029469f76949cde0ed735a9e3b1f90c8e4b2794cae9f51a9d56af59add703a552b96cba5f3098d52ab56abd62b2203b5772d24, 0xcdd4f076ba4e9f51a9d56af59add703a552b96cba5f309880decd86c9fc52dd660d35fb01e962107800234fb35da66ea783b5d274fa8d4eab57acd6eb81d2a95cb65d2f984c4065a, 0x541c5300001838f08e2d259ec8d3ee6f076ba9d266b2a95cb65d2f984c4709820ba238462137184644c0001c784723406987cb712064612600062603a0702f20be5ec00469f66bb4, 0x574b000c886a05df1737c9c007438bbd5014930011a036c8acc8c27b000b48d071f73783b5d4e9335954ae5b2e97cc262033c2392cf64c3318045231d12aca6e19120ea7790820f9, 0x89431cea82b9513a79828887e95930001c7dcde0ed753a4cd6552b96cba5f3098f3d305a468800664613a856451ca412a23933124f2c0a2b8c7da543e0dd26001691a0377c5cc61d, 0x95cb65d2f984c79e9810499f30e48361b90b2a289be02930011a0e0199120c248001305a46838fb9bc1daea7499acaa572d974be613101c99b0d96e42c72842737578c231d18e4f3, 0xc1daea7499acaa572d974be6131232609dcf2d00c04a254124a9468980800c693914bab96212492007a318852700260fb9b1005004df8a95004002d039ec963ee6f076ba9d266b2a, 0x700dec9693008c8c2751080400931681cf64b1f73783b5d4e9335954ae5b2e97cc263cf4c23406d86e42c9cdd31808728461518e512862a0ae145ebb50c547c274f20200038fb9b, 0xb5e6e9383a9cd6c362b1d92cb66b3da01c03475a5b22b225a99a8124801307dda5af3749c1d4e6b61b158ec965b359ed00e954ae5b2e97cc262030123ad2d915da9764e01000b48d, 0x71f73783b5d4e9335954ae5b2e97cc262982d00892f64b0e1b2dc2742db08d101152ac80d2f5f30e3c951f0a21108c211d5e80082425eaf4008d0199120c2753e484d900234fbb4, 0x57401b0dd20a0c3a3a3011e191360962104243309e4708902420a104801305a46838fb9bc1daea7499acaa572d974be61310180892f64b0e1b2dc85af584bca30ebbfcc6f9500400, 0x766e6b2a95cb65d2f984c53003011dabb5c3fa3584bb32181ba4900008067dda5af0749a9d52ab56abd62b20ecdcd6552b96cba5f3098a60ed5dae188fe5a468a52c3817b653af9, 0x9acaa572d974be61314c00c0476aed70fe09e7af48e49926c8b5a7d46a755abd66b75c830eebe18ae496c4f8904b44db006030013ed70eaf400093eed2d783a4d4ea955ab55eb159, 0x77cb0003641c35bc5229bbe4c0044ae450444b49000f786141de4f3ba7e16005a6d777bd4b6f9b8002290912b98c8a046ae8c0bcf2da48000fbb4b5e0e9353aa556ad57ac5641d9b, 0x3011c912c35cfe4ae2a0c02881b4eab84c107a3bc14507202801cf54913aa284b510002d7da005879812fccaf221b1b9e34132596028a08037615daa85522808ad1de109f800a453, 0x7d82962a1daef5c4aa9286e0080161e604bf871944b27050002ef421b1922c41a1152c240e43a4e0016ab9002c81258883463494002674051de50416f9c8c98a8e24ee20020c5afb, 0x49490811893029bc37810b8569c4b0a01400242a9246b41bedae600578912b91410d5ca8790bccb050500106d730122480a81a71f028088692cc2810ac14003011c912c35cfd062d, 0x3cb61f21c05001de9f27c6154c275181200a81b884a5e450280119821e5c4004f981d4c285aa9240add85f6ab41422538ae1749a040a00100b8895700154c27527cc0ef27a41cb0b, 0x23819f658cbc312d4622bbc14950400800ef75309249f27c3014528c100b6c87d8cc140077a7c9e607530954906e0a1120a2002800c2553bd3e4f7518120dc14271122e12c66300a, 0x6b981c0fb2c2344003613a9dc767f1f2001c1ca580c00469f76949cde0ed735a9e3b1f90c8e4b2794ca83a552b96cba5f3098d52ab56abd62b2032d260047f3b5772d5c04f3c92bd, 0x95cb65d2f984c44ce83b05218efa3024000e3ee6f076ba9d266b2a95cb65d2f984c5aefb2c11c0662010a40d46861d89f0f6090c0c0001038fb9bc1daea7499acaa572d974be6131, 0x38fb9bc1daea7499acaa572d974be61314a8201000019891a0e3ee6f076ba9d266b2a95cb65d2f984c5aefb239600cc0e79d8130c055180c00019891a0e3ee6f076ba9d266b2a, 0x700ced9646bbdd4c2014aa572d974be61310565dfc7c04375b654701592ac808124008d77b08040e3ee6f076ba9d266b2a95cb65d2f984c4c0e0040dc12de04001d4ef2014a1a09, 0x984c4414636309d4ee779d8923d4818010e049261bc5204b2012000d0d92a98000081cdd4f9688a5671ae992e02a240009564040b4003eed2939bc1dae6b53c763f2191c964f2995, 0x11c80ac0010038ac951425872d9248011aea610081c7dcde0ed753a4cd6552b96cba5f3098881de9030021c0924c449bc52040000c03310091a0e3ee6f076ba9d266b2a95cb65d2f, 0x4229d77130a3b0a5d33cd0a0c961295801126f1489200048180662012341c7dcde0ed753a4cd6552b96cba5f3098b09d4ee1e9d810476ea7c92e02b9592b0a201bde408000084019, 0xa4cd6552b96cba5f30989837e4f248688e061b159240600038fb9bc1daea7499acaa572d974be613104e6b33b4c763f2191c964f299501820c8dddf93f2d982c420c0d831080e037, 0x60ba4860600038fb9bc1daea7499acaa572d974be613104e6b3202da63b1f90c8e4b2794ca880060832361ba60df93f2d98248680c9503000400304191b00204b741c7dcde0ed753, 0xcde0ed753a4cd6552b96cba5f309880c0cd67d3d8c0462bb75ae64613a9dc4e48431de6c03000048d071f73783b5d4e9335954ae5b2e97cc26203310240d0c3b43ddcc0323748e4f, 0x753b9fc5404117b29604820002812ab63212048000403031fdac0e3ee6f076ba9d266b2a95cb65d2f984c48c8d7d15e194677309ecea7f150c6ef300812a5a142881000012341c7d, 0x1000040e3ee6f076ba9d266b2a95cb65d2f984c406063f98dacfa23020ee4e60ba58043030001c7dcde0ed753a4cd6552b96cba5f309880806063fb59f45723181ec8d104328cc2, 0x5a33c4e1603835665f0c8140a0001d4ed783da552b355ac55aae06004a6928701800060e3ecd69353b5e0f37b4b0caa576296d8e5d6497d96616698d9ed0020323ad278b51d89cd6, 0xa9ed69406ddd4ab65924575d450060000acf040a03eb30f17e22ce0a8962d190602000086782000051404d62b32f8543e128b020015a030159e280facc3c5f67055cb160601c00b2, 0x2cd42c000601562160280018d3140356c16003ac1c0d8489849508a4590415068004c108d85400190c0341a000d8741a0e000361dec07834002410de22a0f094681a00018080e08, 0xda1e0000524e38be000f032625600078922798078001e139265e1e00017064900017362700078401f97078001e0f8825a1e00016a62000016d61f00078061695878001601ca83c00, 0x4380c3fa9438010e163c6a10e000289f4e87000140c7d0017c0678ca97c005f0289f285f0017c3e49c997c005f0f85b245f0017c4027c897c005f1000f205f0017cf016c797c0005, 0x19278a1f00234401fe207c008d1007f868d002340649e1234008d1385b828d00014f1c0468010e780b6b90e004389c0bad438010e49106b10e004380c3fab438010e2024ea90e00, 0x946636851380004481424dacfa2315c482777124a1018c83e28c81b89c0002777a8a0188cc501e49000489d19138026533100001e128a07c0016029e38e160007c2c27e3058001f, 0x954ae5b2e97cc2620b2cc45d448471246980bf8acf0852c41d48490047610773c00092818e3307649004759a3c24800fa0c01078ac2414576b8485511ce88c4f98e6820138c5807e, 0x422995875369a4f90734800e46d8abc0663f619b4000209454e41b423c640de1f884968f420000456242a9d4472e231f0782199588780011d189f1698e06780000c059bc1daea735, 0x4093d9844bea311a4b3a9c1bcf120975746d00295e0224680004481a3348833661391626368484915739c8da0001298ea4d782887e5b5c9b400027512222348e2049d1d66910668b, 0x34800048c533c448415d184baa16f04042707323400030166f076ba9cd6552b96cba5f309892769c0e0f0b87c4e2f1b8fc8e4ba89006ae57abf6034c4469a7d46a755abd66b75c6d, 0x329b40003016d33735c1daea7c0e0f0b87c4e2f1b8e49e47274fa8d4eab57acd6eba552b96cba5f309881a22ea1a122b95eafd80d26d8ea049ecc225f5188d3a934e4a56f8403314, 0xf8a0482728125cf0e36c6c9e814fc522c773d1ca08ff771a0da002b0080a160614093c873c38db163930954ee3a23b923436800ac0c02808a04927359bc76821a0f08e34971f0f0, 0x36800ac021407cdb2087be842e7872414e5027378b922751c83e003e830ac02aec66b8592c1213ef4551a94e003e83004568da04fd5d8ca7eb8593c240004823bd4f000010300a56, 0x473c4ca325f33080b40000818052b07c362886be01e90281263c838a93cf49f53800fa0c01158375d89d71064836aa92000011208e746f9b4da00011b61c242f3d0da0001048aaee, 0x61d76255c41920daaa0f80004052b030a0498fa0e42b646249344f23c5d1c34618007e43652d800563e830370e07849d0b4aec4ab86b5a000ac0501031d10d7c940931c8f970d6d4, 0xafd81f31f788c994cc36bc29c65368000a0c3e95804a7ae574a08e24c7c64cc651b6384036800ad2161a156ce5491b4da0001158906d5529c007d06008ac280f86d4e21872d01e12, 0x2b0083e181403c246d41ad1f31f2cfad6cec5f1cc6c9236800de70552d8001207884491a5a000fa022b0300aa747572ba50349b50c248d1b40002029f4ac0c53d72ba8e281a4935e, 0x361215490001f418568aa9d035cae9cc000c02958041f0c0a0db0e480844850249ce2a8127c71be5e368002c0c2b72106f7e4a39406f39bc8e60055280c8a000281604831aa94000, 0x8789ca0498b47d60a790a38689a6610c3e005b2f86c374d2c000022b014186d0f860510e108921efa39a40a07624bdd408e780ccde9239800ac02241b154a0001f4185601576275c, 0x470a476347b8a4000c398dd7cca3811154ee471d14e002b00818934c920888e39800fa0c01158a055aeb7eb84823aa8da002b00890aa549d04e00011580a0c1407c306d3983c24b4, 0x4f8b452000180b699bc1dae6b53c763f2191c964f2995c26170d87c4627158b954ae5b2e97cc2638ccb6372e482cba960002b00890aa771d14e002b0321f1653a31249a3011d169e, 0x787c502986c50da50aec4ab86b242a452000285818a7472c09269e4724649965100da000787c5018368a452002b0302c053e8a54e8eae2c09269af722bfc9b00c9328b651829c8c, 0x10a03e27ae574a049af57ec08ee4724d20f148cd068c4d180689e8b1f208212f435aa1814800fa020285818561407c4e8eae574a049e472452812745d16444d0d052003e830ac02, 0xe4724d2348b0c906914598168422f2fdbe715a000fa5601014195cae940930e789c568003e8080a0c2b09eb95d28126bd5fb0238d2812722d3c444d32c842f821b400163e8141856, 0x3e8080a162b0303e0d1423ab8b4aea4d3273281259bc827f244e3287c591a29000089acd4084198328b450e4196f89c00280f89c526d5a268e61f001f40a1606158048eae574a049, 0x49a18805c82224446d37064d8d474bcc20655f1b40110908417c7240bb8e86b79c50dc6e0046591bedeed564b50c048371439000a119413237dbddaac96a12650ca28180cc84da00, 0x6b8662520080e98272000780456060a03e0d242a48c9e314d04093373a8a05a64914dc000f030ac020f840500d242a48c9e314d040932cbf8da4f86864310e6f978dc004d965ee48, 0x4f18a68203a73c520f18a68a0ea779b49f0d6b86534002b3211b14891ad34001b3edae3f2c4611a00011583e0d140a491cf549d08c9e311b9dec1749408631879c8d62900089ee58, 0x68a090a92326964ea51940451a8c215340051921eaa93a28c000c2b008501f069215274609193c62e7964db1886b9a064f0c861be5e820bccac5590003c0c01158501f069215246, 0x1106431210a8002a0e07001d6b687c5bd4188a03c2a150004aa10e1308831205b000fa050b030ac0247572ba5024f23926949aa469161922d946022ae8bc4c78ad000022b0a41e1f, 0x180b3783b5d4e6b2a95cb65d2f984c4905024baa086d4040d6c0001808500e5ae6f076ba9cd6552b96cba5f3098ed30985c361f1189c562c0c8ec6d73195e2857c93608220206d4, 0x7c28c441500008b4c87794c2a0001808500e5ae6f076ba9cd6552b96cba5f309885491cf49aa48c744f18a68205b30da8de021acb4d27781000020c8621dea9083dd4222cc618600, 0xc361f1189c562e552b96cba5f30034c4081547636b98c285789269afd82085c4040c0800018080828072d73783b5d4e6b2a95cb65d2f984c4909354918e89e314d16c20618545d0a, 0x14011e304579a00800018a01cb59ad4ed783cded26d379c4e6753b9e4f40807020027c0703800060203822a7b5a56ef79522cef890507501c0003010a01cb5da66ed7839ad4f0985, 0x760ca291638010007d2b0080a0c1407c1a2907a69695cae940935eafd811c6902085e11a86c0ce067039d432af62c08d40400109324103800fa5601014195cae940935eafd803e0d, 0x20cce6441a32a2f4e038b4080001ed33735c1daea7c0e0f0b87c4e2f1b8f2a95cb65d2f984c4924fe435f923303800fa56010142c0c4d23ab95d2812791c91483c3e0d142d00891, 0x47572ba50249a6bc8127722be8b4f726c0441933582348b865bc5c7802094080018496505d309d442179660808001f404560b0300a1f068a0520f4d23ab95d28124d35ee457f9360, 0x9a080e8930228c4443391ae45200c8606f002d1f0d0ed070003c022b020501f0692152464f18a68203a24c08c108204dcb2643a946452a88975182c038007d028581856010103e0d, 0xcf32816000282c10002b008501f068101048549d01c5040bbc08000f1581802040a03e0d242a48c9e314d0409307164dafe8c03c1c000f008ac0c0f83411cf1412152464f0386262, 0x8199a20f2130380002243a9de5923bddae6c07800045623921d4596898dae0e00008ac4802041024f7711816623ba79acbd0680004560403090ee233a8b382615fdef8135a59ac45, 0x6121d459c1308080d77838e82377056fef70fe04d9154b45c720d000081856243bdd4595603e0679333983e002b1388e7631a79acbd0a800ac0c01121d459779d1520e7b83cd86d, 0x148a2a2058000456243a8b20406821024f53a7c46778182cf40800008ac0806121d459c1309de473a27d44ee319849d7f563df026c4b45c8a395cc545eda331e57c0800008ac08, 0x1418022b02090ea58308089622b20b210069808eb9492a815da18b68140002808185604121d4b0610112c4564164200d213f958e28188d4eaa3e11db4a22a03800dc0590a320d, 0x6116410b07f4312c452132014ef239d0d8ee8bb5c72636fbe7c2e2309f1b408000080a0c2b0216048610112c45643a8b2fe080341c0a4f87cfe7a773688c0a0027d447e3d151b41f, 0xcb120081129a09261f10662699910e6852001a0f456fc10800180a4b115720e6b0e227154187c0002061592dbf2ce79288520c6c1c0001158b2482b919e80a0001418560112008ea, 0x2828b208286589020cc4d3339a15885261a6f0c8d6c6288033783b5d4e9335954ae5b2e97cc26377bb6d2d96db75bee171b95cdf975ba1905740358c98c2b00030be020f1581050, 0x63aac6c2d7db5e04583dc60d4004722050962299184c6089d08d0d6b22d761a3114159183416550f591098c800142588a8e441217660a8af1b0e11b191f0ac16190005f01078ac0c, 0xd0d7d71335001108e241439645631d18e466b188c83e1fbd5e65934410c80045990d4ab168b158130e43a00241b480c8006b1911c8870120a1cb229aa1ade299a8008e44318e862, 0x4eb7e302c17980a6da368011c6b3a2209050e5c308a382cb1e26f51d154b0df350011050e59151c48631d08cc745990d70c2cbd47e852c1a8c505838b4f6d7868d8c800e80b1f0ab, 0x6028a0480fa4cc838073581c004722090503572c8a381d31c8e8c36a0c3b0c8996426557a274ae2f4f0e0006d6fc38aa6d000e0746d7cc84582f218fe0a3a001407c417a094bc59, 0xcb1200859df828520e30a7514a20f8833134cce68562149d0e20f536038005601030a0c822a4cc83817b583e002b03004292c820a048021452cc807114aa934efac59d307000ac02, 0x2258909322b5056467a2a4baa20c89a203a000300a965cb68839e520ac00562f8081804041432d974b1219118228f9271911990aa384efacf82c0d3fc52002f8083c56060141050, 0x2401219974b0a42253410e526fe3011c8a785cb0486f435b5b3c621d000be020615808082865b2e968612022534124dfd191d1edf8398aa0d2019943784446902a44c39000081856, 0x158ac005f06008ac08286589004074332e3a4b14526456414d04398c981724187ba0d60e00158be0c01010a196cba5823186408cc83e1c46628550d277d6510017c045606020a196, 0x88a414592812008966407cc89d1c184aade1a86a1d222084400022b020902b49844a22914800be0c0115808082865b2e96860389045641682253412a940fe8c91ce8d7513d0f45d, 0x64168a6aa5c91d189f3d0c5b40800078ac20cc4d33221cd084000c2f8083c5614828b208286589093088833134cce6834f435989ac2b00008ac592421476f5631d034002b0300408, 0x228bd72c42e196060e001f40a162b008180847572ba5024f239234af57ec06902299ac3241c5d024f771c5be615cb6881d278038005f06008ac0424020a196070a4142b10a582245, 0x8d864f2d408000fa020285818560423ab95d2812791c91a0114c0e30139dd16261c506df07000fa560285818020423ab95d2812791c91a012bd5fb02b0d2a6071a1dc813e45c66cb, 0xae940935eafd81588ee4724d2a6071d49af045100b81051181723217b581c000b1f4ac0202830115cae940920453038eaf0af57ec0ac477239269110402000011710c34202f82117, 0xe47241cc23a935e010510884e4419b322081020002c053e80818560423ab95d281a492045303984757817391c93013d9a4419ae6201008000b03f7804000163e81418022b010115c, 0x52b08eaf12f29896a11203836836f838005601141844b6f43ce08166c5c660e00078be0c0115840489a308a196cb964141a7a250d6d604000fa56028581802020211d5c53574a049, 0x2b01004502410632e4099553aa2160bd38ad7f9704c357ab7cd80e00158040506010fa08ae296ba50249a58475789781c4e6611064ba879041000029f4ac0c01010115cae940d249, 0x47121849308254c8382872c7c41900d5aa5e7a1d18e11e884400028723890ea2844d9283228fa452049b1d301100158045024118140e7a3e85e108c894bc9d0700004132aa742000, 0xe5a08201f08000fa04011581805245714b5d3a94092f107000045606010108e4a92184932872cc838073585e1008c65f259008d4c2de0400018044eb6c387f7e0040200020081856, 0x8840908080017cac7d02030040e6124ca196aed7021974af2cc8111f104582f8284c00022b164b07808000fa0c01158c00e6124ca15dae040b2583c03800560117c1850cb03b2f19, 0x49e64a196cc25796641c3585e117c8046a616f0040087061580408d7c33605047308900e00010185602808fa08300382648475714b5d3a92ca04927a99129c50b3448671691066cc, 0x4b02a24371b2341cdf3fd1c36d607001f8d04dc44a045173252cfd2afac30d507000045606014a04904000fa022b0300a0e00d72ba502480400562f81018020716410480866814c2, 0x816490ea64955747f16aac140002004be0c3e808ac0e2c822bb5c243ab2c214a91592554b02820d64f06d06df05000fa5f2b0300202020232d5dae0852a450816490ea649557482, 0x8b3977f46592932f0b04a9d08800060258e6f076ba9cd6552b96cba5f3098818a15dae1221b121fbec666c7aab90c938372c580e00008ac7d2f8041804050232d5dae0852a45, 0x222c102071575d56ca3d01c000201ac73783b5d4e6b2a95cb65d2f984c40c50aed7091b4c763f2191c964f2995cb039047b08c2027971e0380002649152664ea84c26001f90e4013, 0x11c641a52058452bbb0bed5c2b34184a2c0b000cc68e108802330c64110682a4bb29b104090c1b80d003bdd4c25524a18e58c1493e7a81be0547f068a012ee35c582e374a82400b1, 0x1b40816000100d639bc1daea735954ae5b2e97cc2620747121d459612b92a2d55a71f0633bd1c1237860522cee3582400aa4943184ea77824800b4f948b6c87d8cc1200861010c5c, 0x1702e3c0d4184592bf4093ddc466f358c2686d82c0002243a8b2c21702e3c8336434f2116f498c2db08800044830119b6ee2a044000257434b2d727980a4fe50b78f21b800340037]
private def c_0_2 : List Nat := [0xcbf3d943c2c850f09f04800060258e6f076ba9cd6552b96cba5f309881d1c9524309d4ae229652c0905be0223627b5c0e0001271f00d1b35c22002e14a300d0000890ea2cb088aae, 0x12c73783b5d4e6b2a95cb65d2f984c40c0728576b848298251b0d890fcb8fb7a9b01200018096206cde0ed7539acaa572d974be613103942bb5cda63b1f90c8e4b2794cae592a44, 0x95cb65d2f984c4a15dae6d31d8fc86472593ca6572c0b4aa272e53048f22510749b00600018096206cde0ed7539acaa572d974be613128576b80e4e3e0a6091fc4a20e93602c0003, 0xe4c31ee8e281d890627702400060605b9008000181805de8140005da814005f3e804045606010b208cb576b84808085d49522b2504555d0291a030300006025881b3783b5d4e6b2a, 0x774588c376f038000202185021464a84a80a0001010060615804360182817c986238ec48313b8060002030ac02038cd1c48363bc160002018ac0c03bdc1e3347028000803030ac02, 0x6010025601018128322a7c06ba30a701e8e52b94685088c58bc7678c10ca03000780a01011581283363041420df0d268503b4581e00009580461228281c502ab241400011580248, 0x500102156083c00010600c128e22a0cd80b60a49740a050000a0800808adbee48d0a0838b3589c0900030080600808ac4504a0c067f558b518ba07a394ae51a198a11660a040600, 0x5d4462c423b411573432bc4060006158040600914060947120145086324d8822ac6174401fbd406000601802022b0100609471208aea5702a18f78f0dc6c0f462e9dd16309183aa1, 0x2418ceeef048003c0504008ac0c020040c036ba252a8f3092c41bee48d1be5088c5c0e813bae9dd169a108e2f1038000c0406004ac02040143c0344a551e61106fb92331a024a083, 0x7800ac050081004062401c8a036bae8c29c056f99255752b8bd183d389826305000ac01020080c0722ae8c29c2400dae50752b8bc0982029cc6632b1414003c9e9960a001580450, 0xb027208f13280c000c2b01004010391406d72402bae2d4b2ad387fa3824c2c96f84836d67d3fc8c241bbb9800f9190c120057390b23d0783c000f6411570c92a83c008229b256e45, 0x8ac0323920a04f7782400080303004032b726188e2813c90477782000032b1800e0006020128e01f2406003e804ac0c010100c072280dae8eae295ca34ebd78a1115d57cc25e, 0x7281800022b01418060080c0807041208e09df2548a966482b96825546080f52da84242687bd0d6050015818010281804030201c1009df2548ac94b11c90ea778354212073b8d60a, 0x420c020001010064a010000401021bc0a000281018a50200004096080800010102016020002402028b80400062b008a0020002802081a00400050623814000300cac4f048000a06, 0x280802076f0040001]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2
private theorem chk_0 : checkSymLeaf 946323 481952 autsM_0 autsA_0 autsB_0 specs_0 [] 9 9 511 63 889 63 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 481952 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 703392) = true := by decide
private def ptags_1 : List Nat := [0x5a471000564710005e27101800f38b, 0x568710005e6710005a671000566710, 0x564810005e2810005ea710005a8710, 0x5e6810005a681000566810005a4810, 0x5e2910005ea810005a881000568810, 0x5e6910005a6910005a491000564910, 0x569310005ea910005a891000568910, 0x564618005e2618005eb310005a9310, 0x568618005a661800566618005a4618, 0x564818005e2818005ea618005a8618, 0x5e6818005a681800526818005a4818, 0x5e2918005ea818005a881800568818, 0x5a691800566918005a491800564918, 0x5ea918005a891800568918005e6918, 0x5e2520005eb318005a931800569318, 0x56652000526520005a452000564520, 0x5e2720005ea520005a852000568520, 0x5a672000526720005a472000564720, 0x5e2920005ea720005a872000568720, 0x5a692000526920005a492000564920, 0x5ea920005a892000568920005e6920, 0x5e2628005eb320005a932000569320, 0x56662800526628005a462800564628, 0x5ea628005a862800568628005e6628, 0x526828005a482800564828005e2828, 0x5ea828005a882800568828005a6828, 0x5e2730005eb328005a932800569328, 0x56673000526730005a473000564730, 0x5ea730005a873000568730005a6730, 0x569338005eb330005a933000569330, 0x5a934000569340005eb338005a9338, 0x5eb348005a934800569348005eb340, 0xa9062010a1062010990620108906201, 0x9946201089462010b9062010b106201, 0xb9462010b1462010a9462010a146201, 0xb4462010ac462010a44620109c46201, 0xa9882010a188201099882010bd06201, 0x9c4a2010bd082010b9882010b188201, 0xbd0a2010b44a2010ac4a2010a44a201, 0xb44c2010ac4c2010a44c2010bd8a201, 0xb5622010a4a220109ca22010bd0c201, 0xbd083010bc883010a48830109c88301, 0x99ca301091ca3010bd883010b548301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd0a3010bc8a3010a48a30109c8a301, 0xbc8e3010a48e30109c8e3010ac4e301, 0x9ca23010bd8e3010b54e3010bd0e301, 0x920c4010bd243010b5623010a4a2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbc8c4010a48c40109c8c4010ba0c401, 0x9c904010bd8c4010b54c4010bd0c401, 0xbd904010b5504010bc904010a490401, 0xa24e50109a4e5010924e5010bd24401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xbd8e5010b54e5010bc8e5010a48e501, 0xbd125010bc925010a49250109c92501, 0xa4a250109ca25010bd925010b552501, 0x9a50601092506010bd245010b562501, 0xba506010b2506010aa506010a250601, 0xb5506010bd106010a49060109c90601, 0xbd126010bc926010a49260109c92601, 0xa4a260109ca26010bd926010b552601, 0x9a50701092507010bd246010b562601, 0xba507010b2507010aa507010a250701, 0xbd107010bc907010a49070109c90701, 0x9c927010ac527010bd907010b550701, 0xbd927010b5527010bc927010a492701, 0xbd247010b5627010a4a270109ca2701, 0xbc928010a49280109c928010ac52801, 0xa4a280109ca28010bd928010b552801, 0xa4a290109ca29010bd248010b562801, 0xc000000040bd249010b562901, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0xe4000000cc000000bc000000a4, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x1dc000001c4000001ac00000194, 0x5540000033400000204000001f4, 0x594000005740000056c00000564, 0x79400000784000007740000059c, 0x89c00000894000007bc000007ac, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xab400000a6c00000a5c00000a44, 0xce400000cd400000bb400000abc, 0xddc00000dd400000d0c00000cfc, 0xe0c00000df400000dec00000de4, 0xe4c00000e3c00000e24]
private def c_1_0 : List Nat := [0x52074000b4f4ec000b0a400001c0ea9028009700816008fd26ad5bae57c0560b15840400b1cba773cab0081614181310c020052684ec801b0280013985180b0055a9202058520002, 0x90486780005af91a3a8c0021d0d870021f0e3cc38007a3c440f0008bc60f67c8cc5c000d06456380005c7d031b0046e38a33f28c011d51a8c011b8e1fd46000587544005128c381d, 0x7995315f002882c158e3aa0356ae000fa7b8d55800a205c6c2c158e45e3a78873f9ab0b3c81a051033045129916c627922a15263000221b10cc50504dfd490009c601f76508011b, 0x71802c55a92d68012291c92c4005e2f4723a5f58400803f47ac0008da8c98448557c00a205c6c2a168e45e310dae406acfe8a9f23502041c9dc9e2cb86be6530ab0594958570000b, 0x551d2c0a001e21b5f51d8404e41809e14c5a3d2000ea7f1d28e005c21814e40047e4121010762f48abd1eb159ad38dc80d8c830c49a010022e1d5226c18638cb9000e4719a8d2e5, 0x4f1dcacbd60a70c81c00184785862af400a30ed642b1d0b24064bc5e8e9780051875488f0b476b2bc5e8e6b200ada8c2a3147d64011797076af19068a52158004b83a0c1423eae00, 0x7d8301b1951c221b5fb0471fcea0b9fe900a84820e49e49bc8921c67d0894565da0868810002c40be4708452c4758703800b0d625c8740af0743746c7a121c0f01498724b25d58e9, 0xafd80f20684cb8335a2958d9eeb2b1c524810014ca4cfb180127593aab9e259ad00106931256400c4974b8000b293447aae1b2a1063b0a0651a9f0150a5c005130d280c62001440b, 0xae001fd6082bad9e712b3c524590f2b90c961359000a205c6cf10eafbec18fe51a04c68b6b26c5279b0c427802911b17a967106eb80031835168b0028ab8a37d8301a813c439fd05, 0xafd72c905ad1e65d09ad001455c7d830f0feb0414f3090cd8eb55a00288171b5198d169b14d867802912f6849d5f86c6f1eb200144fb061e1fd608757d475c829e6132e0cd68a564, 0x513ec195a84436c15f7f3aa900a881c838f23fc5516290e001451b05bec195a84581fd0daf82a2008751c93d0aa428cb21c010c10cb00f2f53099729a83800513ec18a3409e21cfe, 0x24d68c68bae26d6cb81e0adaefc1aa2c00a2058321a1c0aa041510a40213c9324d68c75c4dd85c93c0fd898b2513b9000a2458a6b8008ab3ca75a000302aea7f1ca9000869e21a00, 0x540e2008392792649ad1f1dc597208084bd5809c58be560c8cae1458001699729688495210022f617239001035c09dc8008d910140a00288171b869e0381540831c844885201093, 0x213f1a6011522402005102c195c67d689490832ec4f5a00288170d3c0562f01ab02a071072020e49374924f8cfad12920bb13c0c00320ac56b4005102e370d3c0702a8145c5e0356, 0x310f46a572ab448400ab3306a00510702a7800ba81901ab00400a2869e0381540a2e060c05442900849924031988d7005610080016a20e44290e949a79035ab0ad9701f7d3d0b235, 0x7f032ad016a90a1c813cc2d16118d3a584ee3404ca69d6516916005102e360cab4062e154f24c8e352758516e48187c88c5458004e6809a3206008dae2928b002882c32272149c00, 0x8d20400a28d82c191781440cc11222253346a2c458a6ca1be68825485200011331a0269c88801440b8d8702a017f0322ed58722e05103304488994f2f4d89c6284d1600510702a01, 0x428002a3126a110200ab1092859769dceafa0e001441c0a805fcd5065590259769dceafa00801441c0a805fc0cab4062ed521439028ba41e4df0b60ba0a047652146425b0a0e0611, 0xd5a027887071aaae4d22ec33c9158a90bfa4d689a94b1800482d1b3a6b4008dc957149a48024c4493a9e51490007c5eec1c52000a205c6c2a3140a3e512042c86c48b004964f26, 0xb2c55aae13c404f865812b0e43b1cbb97f68b38010894105a000fbb2d9a2ad53c404f902391258567000c49a55528ec72bfb3001d4c318934aaa51d8e57f650015caad12a80016fb, 0x4119c006c0faeeda0075bfcdd6c0002e1c4d268003a1526a91280436c3c9a008d82c78b0225ae1d6b000754804879b49694b58009aa55395ed4001d8e57f690002d44a47d8591567, 0xb2fc6c39b530c48e9b5a194e4d92af5606c64aed6c077a2208e3f6a0fc008249089e8005102c096c6b19d76008fc8242123e19d3289910905c361ca4da96d7a28500387e2ec0e47, 0x18966c2e4b4ad8f10e2211cea247bafcd8276293400f87d1b08e0005c6df7174d22acb6718d85c93c915a56c7887110d8c5138fd7efa120fc000b5146c2a9a570c6c32090d8a44a4, 0x9ecfe8141a14f90ca86710420b44c1ad300005c6c876b584f4893e9f0023655663914aa65bafc922c8733888e40046e1abb6895088436bb24005220925a8bb0046c03631fbee2f65, 0x751e0b3013e409dc721f8001601b18fdf71752135088f1eb00aa596627d930e4c2d1a2ce291044ed453a1916104ca08123a5d134011b2a11086d75a002360b7215598c07dc5e1c8b, 0x1f988030d26b0d0859304408e5e122b49a0005964e4f87d11cc0b01307d1e60001347ac92680016a23c0fcc401520362aea0b166107f84bc8e44d0002d4401523ec2d631f9362afe, 0x61a7de03d5a155a25220b50f20939a2532e95eb8101087e22c54a50480016a200a907e0d311360afe87164943d5a320aa7763128000b522119e5e0492ab24a004408e5e122b4bc00, 0xa428ebf605fae2932e169b212e93c9bcbcf1268007adb2d0f9965e0002d440104a29483f06baacaa3afd82107882cb8f309268021d0d25001440b8d805483f0698a324d873fa0a4a, 0x25080503182d80f2f1881d48e73001806308b018000a2069e0c020141be2a31b0420de00511e02d083fc25e47237802d2b63000016014fa50128a4d0fc9a28b0da678b6b11e1ab66, 0xe8fd481602035fe3f00054123f0000c18fe04801440b00a907e0d04a69144a269bdaa6039d867962914953016b33fcf2065bbd2b4486780401613028e84bfad0da0b093ca600060, 0x1f2c1546c2f32c8e252380016a200936c0a4025a4c105ad2fc5e261c3b0c00051004080d73c48b20f6da20ca600028816a40243ec2161fbfdad0b8bd9928678d09d7e36123a49a00, 0x33801451b0aa8d7e368f06c988630001440cab448bc0051355fc098bc0e3466088b5124d0011daafe310708e005102e3761009354602520121e604a27e84bf1b478a8a71ea69b6bd, 0xd43e18440d00237177da8c98808919eacc3379f20af0371bc011b51931f713293347a361c2a0de001e9155c3d00288171b4000cda944f915a24929351fa413222934d31c2f4f4b0, 0x7297c8e001631082570058002e789164dec38f450342c0002e36528b8684e2c43a34c2140835d1c97220d96a1a001483436570f5a2cd2b90c548c41040340005a8a3683540654804, 0x3f9861b2947836005105546021c09e3cec8a0644c8362148c2001c134ae005146c2aa30d9310c4d002881601b0cf08e4d0ad8146022f1807027a1479d9220c8d84c8941a79f257, 0x828d800012386daafe0e0a05a0051065aafe0486e3413340bd181b00198222d4486c00a205854af1e0c8d91c1b0c8014415b01849b1e0c86c40f1799dc360051056c05e48a0c361b, 0x520b2ac2d4a9b8e2ed168008c481a8b400a20d2b9fc2c0a8b0000b510048e1b520105a311b580aee789080df1e8a068340005a8802470da90095c14414ae0005a894884b439c500d, 0x89402699410f97a1e0ba7426004a45c6ace6895827036521ac22f10aa4260085ae86457002882b602f11c000b0d2e95c01522106c1c2ac15980f15a083800420f46c005102c0204, 0x313f8023f82834c6a46b5905e0005c6c34ae8b8b61eba0e04c59619e40e346608a25322e91418d844628b4000b8dc5c34ae5d07058422395e16a373978fe59108d23d137cb289866, 0x37318ecf2639485e002c971e24d0002d441a570045a3f313fac02f021089af02cbc4ee757d0b4006e38bc49a0005c6d48011fa8eb863b2585373c014897b427113484005102c34ae, 0x2008c011b6abf8cc2e1d208803770350985183bf0887983100011b8ec589840000f5523e232bc7a0005a885e0152070081c0002d442d0d2b8023f310bdfc04b0109a64d61bc07a40, 0x283402600510b45e1c16559f8470d2b8020411a548cc01a964a03d11800023d7a8f4006e2d3587a000e0bc5847ab0b434ae009b980ed1e918ec23773e9586608c44ba894e0b83cd0, 0xb29be3cd72912da22c00288021301d583494228706a230004c02452a8700013009b5da773abe834000d2b85a2f8b870595623bf046ba09c2c69615640cd6698d045129c170790440, 0x161b434e7600586cff6b1f01e3e32bb91072120eed22b56ae502aa2fd1e3af62606800a21180426034a3a88a2c5db44a84b21b5c58005102e36130080d28456008dd49f8ba6914bd, 0x1600016a20084cda0352010340d7f8fce877132e5e2723fbc85a001b891e42c0002d4401099b406a4020681aff1f88de677118023c7f789b6110a3d08c000b5146c021301a900823, 0x5faf448b07d1d03a007187418624d07400a28d82c021a1fa8c464c099b406a4068b1a2c83bb183856678b0000b51004266d01a90081a06bfc7e451b33c7caf160b5f4757885ca0f4, 0x1d2fc020005a88021301a90340d0e88de0ea4a0708a3f631d9e4c72909000a20084c061d4a0708a1a3122851695288c00a205c6c021a1fa8c26033688c58620ea2851619e0086122, 0x6ed803a0000c6c16a20d348a41c3e839480407bfda0530e801d4fe3687000a32638dbe3c0d00002e309801440b0084c06a4020687e0d51875289f22870471978090b4af10d854b42, 0xe800162474949aa4916558fa3f77c10946c1200002d50e3a9564a88080148a160023613009ecf9195eb98826411871aad83c09000a20ad9914230002c021449b483ade749ecc81c, 0x566140002c271b51004289e123983a7d0830d18a10f89a5e84984c6653336369ae1c01a002aae6e9a4200009c6cb03c62a5820240002c02130a279261d12105cc432c3152c10, 0x175a05e0e1830c6c26999b06ed70e0f5003e57100d20e00005ba40002882a3e00288063d00005b4370046c27321b0023613988c0000b980bc000b978b80001730b4008c0a07ad02c, 0x77a85d81a3d990302661b4dfc70070018292804ec3a24080b01cc577a85d81a3d9f03c268a9088647002882c430002d4842002884c2600054a8384209800018d8683400120b43f61, 0x8d84c7810003303c10210b4828a0c07450eab2d8044407e010d4076e01c00a20201000016908800a5b4874002011294300062212d0225284000a20683401009d8742024168b01cc5, 0x11e00939d83998103b879882d03905181fb0d5dd45211c7ac0387e0b15c0502800168f1600026580f0008e0e66402769350878840d0384048c58c9a1141d1404000138daf44800, 0x300a8223ca03c3d248883165248007a22251e10a389e2f8922915c049200108c9d6490004ec438003f8321e000641cae08064006b348b420001f580800e000d40e0c002881807, 0x82848240045354515689200fd1e2c800168e2c000276b2a000169f29800950f02144004226da40884452e8745153104740000ac8a20002a08184926da4383d57038204900005564d, 0x36a50a60541586b02c120ed604b118d6ae23000ed607a36872ca330c3f0ce2300005be180012484054111c7528b41450a389e56058181d8e4a6542c091a22d20b54465211165d204, 0xa109c82a377a98742a66014000b1f8e80033aa80a843a1211c284b288cc0001a994400a2a912c011ba891c000b8d84c743a0052a8d45a252e874ca85369f4e1d0001754198009212, 0x9e0b05420b28d42400248480a2226928f023940fd0b3c1c014000b478a84101ab3a87e0005d86ae8f75080540009a2c4600091240a823694d28239e0e0668592ca0496916851141f, 0x94a0313c098e066850c000272209802d042090100b5816080a624168fc34181ad5c1a2a78416c07633ba030000d3446acc0e14ac113201906a001d5946a3f000889a4a11ca10a38, 0x80f55c1e0e83000753bbe8240002848181811134943e0f3a81472880140012060f4381e07296d21057060004209062c2a5b4cf1088a098e06725120b42841a134546b421c742400, 0xa101400a20b058015b518263aa40b058004a198a800056304830ea60074501d000300ac60925180180d581a2402908de45b0c00002de11800744d2508c300002b18240c750f81c22, 0x60000a554210a783892a14492816da42816a11a946d621858000158858004202014aa94b0da18012068eaaef17fb3ca00c0001580c609030a6180e8b27838154950a24941342816, 0x50080000b48074004a26ca10a389e030443e8c10c2c186005800a28e06000a205c72035675454400f5f234561600014aa4242030444d1890ed0c0068a22a0c00108080c9e04c5416, 0xab55fc66818459c991e48a46e6924b24d2b93caa520300030444d250fa50851c4f02c1d190b042c0038a62a16000589a4a94214713cac0152a202b091a237158b0011b220ac000b, 0xd8258005109b97405000302c3d0c8262ed50f0152a202b0919a2d3301400a20482400160658678131c0aa4a240a5084ea31d00e3403002880603003025b1f90486b75daf45d4603, 0x6044000cb03f9ab0b3f88e266606000811208559b7053283000041e8643c1b85b54aeba081782e3444014000c0b0f406190f06c0a096a81216570d1799c7f88c4c0600060587a19, 0x3c04602650b00002d808800071702014221521c7616ff6b1152884b4049eeed125581e653e0b510f4770ec72722fac1fb473d3d9a61627aa01e008d9302c00512042a0001b9ed045, 0x4222a78020804c2224a1018e22d1ba48cc411592184a80c8940c00553404e190000c1e220a90c2c0f0005832783cbf9aa1a811982c0000b64340008c04215670c54ca190042dfed6, 0x829142ac3b458024f102000060f088a01a06024148acf7f8e9d41c093c42e507a0540003078340c047f8e80a844511420ba200d02e8808800060f068889415218623aff8abac5157, 0x514e01e00514e41a0005af0160002c5e790309c6848661681800030080400019d0040004210140004b0cf026381549448140fd084ea362bb086268e8100003078340c04028e82228, 0x301c121e07584213c012b82660a1004000501810023d0639c8c6e4a81800010280c083d1d0fa2efe6a81ac22e05834362f0795c6137230da6c95089b9f0f73b00401339acd02200, 0x39038000704ba81c0005006200c0001c180d04814140a0001c12fe06800024a0600016050381c0003048042c0b000240a3e048000c09019380600008881200009340c00028f402a3, 0x280802240080014011b8040004018080400018263a0300018081d020000e0b030a40c000380c1315038001c059d814000c068141005000301c0d]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 480904 703392 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 398 40 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 703392 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 507616) = true := by decide
private def ptags_2 : List Nat := [0x5a471000564710005e27101400f28b, 0x5e6710005a671000526710005e4710, 0x5e2810005e8710005a871000568710, 0x526810005e4810005a481000564810, 0x5a881000568810005e6810005a6810, 0x5a491000564910005e2910005e8810, 0x5e6910005a691000526910005e4910, 0x5a9310005e8910005a891000568910, 0x5e2618005a261800562618005e9310, 0x5a6618005e4618005a461800564618, 0x5e8618005a861800568618005e6618, 0x5a4818005e2818005a281800562818, 0x568818005e681800526818005e4818, 0x5a291800562918005e8818005a8818, 0x5e4918005a491800564918005e2918, 0x5a891800568918005e6918005a6918, 0x562520005e9318005a9318005e8918, 0x5a452000564520005e2520005a2520, 0x5e6520005a652000526520005e4520, 0x5a272000562720005e8520005a8520, 0x526720005e4720005a4720005e2720, 0x5a292000562920005e8720005a6720, 0x5e4920005a492000564920005e2920, 0x5e8920005a8920005e6920005a6920, 0x5a262800562628005e9320005a9320, 0x5e4628005a462800564628005e2628, 0x5a862800568628005e662800526628, 0x5e2828005a282800562828005e8628, 0x5a6828005e4828005a482800564828, 0x5e8828005a882800568828005e6828, 0x5a273000562730005e9328005a9328, 0x5e4730005a473000564730005e2730, 0x5a873000568730005e673000526730, 0x5a9338005e9330005a9330005e8730, 0x5a9348005e9340005a9340005e9338, 0x99062010910620108906201005e9348, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620108946201, 0xa44620109c462010b9462010b146201, 0x99882010bd862010a48620109c86201, 0xb9882010b1882010a9882010a188201, 0xbd882010bd482010b5482010acc8201, 0xacca2010a44a20109c4a2010944a201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xa4a220109ca22010bd8c2010a44c201, 0xacc83010a48830109c883010bdaa201, 0x99ca301091ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0x9c4e3010bd8a3010a48a30109c8a301, 0xacce3010a48e30109c8e3010a44e301, 0x9ca23010bd8e3010bd4e3010b54e301, 0x9a0c4010920c4010bdaa3010a4a2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb5504010a4904010bd8c4010b54c401, 0x8a4e5010bdaa4010bd904010bd50401, 0xb24e5010aa4e5010a24e5010924e501, 0x9c525010bd8e5010acce5010ba4e501, 0xbd525010a49250109c925010a452501, 0xbdaa5010a4a250109ca25010bd92501, 0xa25060109a506010925060108a50601, 0xacd06010ba506010b2506010aa50601, 0xa45260109c526010bd906010b550601, 0xb5526010acd26010a49260109c92601, 0xa4a260109ca26010bd926010bd52601, 0xa25070109a50701092507010bdaa601, 0x94507010ba507010b2507010aa50701, 0xbd907010bd507010a49070109c90701, 0xbd527010b5527010acd27010a492701, 0xbdaa7010a4a270109ca27010bd92701, 0xbd528010b5528010a49280109c92801, 0xbdaa8010a4a280109ca28010bd92801, 0x40bdaa9010a4a290109ca2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0xa400000094000000840000006c, 0xe4000000cc000000c4000000bc, 0x13c0000012400000114000000f4, 0x18400000174000001640000014c, 0x55400000334000001a40000019c, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x69c0000068400000674000005fc, 0x78400000774000006c4000006bc, 0x894000007bc000007ac00000794, 0x8c4000008b4000008a40000089c, 0x9140000090c000008ec000008dc, 0xbb4000009940000092c0000091c, 0xcdc00000cd400000bcc00000bc4, 0xdd400000d0c00000cfc00000ce4, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef400000e7c00000e6c]
private def c_2_0 : List Nat := [0x23a433f0023a7f3e0023a7ceb000f0731e8ea35d400473a9d69554cf4f27aa3cfa7f40904edd2581c24d7e18023755200471647294600640add9d8028346a1d124000904ed1c8e, 0x2cd6821ba8011c59b7002793d75cfa80959fd0dd4a9b4dce836bba4968d27b6ca68f2ab7caed8b35a085289a24db00170b65b000191e171296c0023add470023ad9460023a4543, 0x50001280fbbde0a0e0831ca1a009e255d56cb7252ea199ebad52210faaa1ac0bb03da86a505def05025b81400047140a00047162f0005d3686177003ba2c680ab52ec000282e1b0d, 0x7d8944a00492884b7a0023aa3510023aa5520036a19783fbc9e4003846a368bbc8023d1d46dd801680b5b0013c4acf552ea75db2dc94ba86540ab86bba0405601e8d0aa6a0702515, 0x8b46d1a1fa9399635135271602508df0077d650987e2a7e328008e4ca4c8b7d00239f65849a8c7040bd3343a26bdbbaf800018360b7b000e0809cbd0023b1e463ec008ebd110ae98, 0x9a4d66d7f4de007d37731e5c6503e28efe004dac07c6973600001c10b993879160add90135dfc008e9b4d8008e9acd4006d6a03ce0788ddf8016cba866040560280cb50771a2a68a, 0x663d6e6e815cea9bf5fc09818a38ef0033cb61ccac0e5f8008e54910d6a26c0011ca931911ce6b58bc028766c1ac0004c060400e083038df1a8da2b000054df432dd02b027733, 0x79002d9750cbb9943913b51e515090cd36ca005b0383e4dbc8016cba86604057728181796a194d0f2654551a1cbf459ceb13d609581301c2d9400bf9d9b2d20a98d638200238897f, 0x4705c74924c110e200b65d41e967630ce2308e0c000196e81580964687c831d4e4ed2c0054865ba056025afd1e73bc2dc79c13b12c00730707c964b0011c4585802d9750cdd872f2, 0x5aa880a6370c1dda70c28011cdb53118077b70ba20a533733e351b4022de7840037dd0035a8160e0f3846a368bc18000ae18383ce11a8da2efc004737576718f86076934c9167600, 0x53a908857328b130df802c4fc1e78bc0689800239289a2360c017ec185d6a18023820c0e37c6a368a450023f83c18011c18c191308582de14077b82c419e6e403b5fa63c18011c44, 0x44c118a341b1de38a700239533b455f96a04c03ecb0634bb9db0ad3d399581b4c001f68c0f39af4973cafd2e00472d7069870ab488a24918c550058a003cf3780d8c600472d70646, 0x231ad26a3571b0f2fa730987ac12c0011ca99ddfb069801a29f65873a9c880435b49aa76569ac00fb73bc0d8865f8e0569c668804c9b7c8f55a004737d7c571bb6c8ce176144f2e2, 0x1faf990445c15546a815989424400239c106229bd26a3b0992c4b14e0acb00054ced3003453ecb17c020792f7a648fdbf05bd9b8691b1a0011ca99da29f6584c00efd8373a9c88db, 0x22154008e2b910008e54ceefc8a4c00c69812239caae923290dafa78200f1071a0011c45519b1f4f03f9de0c55005f63e1d22110008e2c47f06444e486452311891fc440023b0643, 0x7b504a6812800396cba866ecca07b514055731a9f22512802d9750cdd9940f6a2811a1c795de163032ac10e6a7d3c0d05773ab3041c000d2dc55c1a904e57005b81a1907b75b37b, 0xe002d9750cdd940ca07b5038257c9550e657d2583e57180e4829c0e000e4572b8011c4569991ff004315c01007fa1caa00b65d433766503da8a013896ee3085894016cba866ecca, 0x1f47adc39524c936277d21c58ff4e19440a85742cb000c1c76dc39524c84ef9438a5f5004d904ca9c102a15d0b180004a191e60c4a00471c63e181da4d324512802d9750cdd8396e, 0x2cd52aeed8f3e2ac3c15b34b2004760c8ca4329a90e2c36bfd842735001f1001c89d98cd211a800589e2567aa99fbae873ea03a9289a24dba5773a0dd24b2a93ca4b00012e0c608d, 0x1a095dc5774bb1f778bfb6c78000e25148272a892649599cd0cb3570cd8fb3718001401c2c60c78ea185da648db72cd68a41009cb2ee5795ccaae0e0011ca9bee0cd4ae22a8d5064, 0xb69600170b891c0030ba87078959ebae7d402383cb0f3a095478000e0c2ea3407c35e6242a960001c185d468ee6795c74487436c8e470005c745a490e800e90c0ed3257000706175, 0xaa49eab29954ac74488fa8c303c00359fd783500038e1185d40a58238f0680f86bcc4e590044a26892c002ea1c70816e4471a5bcb025813ec1ee98c9c88e00b9da52adcb5dd28d47, 0x79c1caa053e9608e000e3b99e3a8f862f03b4995c003c0e0c2ea34343ccd40f3389af2995fcf408eb8114030db8f9108e000e0c2ea347081478472c16604252ba54cf3fa19a8fb25, 0x1dd7ec0020641c600018072ea341e11ee63a343cc1f5ebcd752b3d6e56ee93ead5028354acd5ab03b00070ae0f7733c751f0c0ecb6931d001e7072a814fa582b80061750e11cae0f, 0x233860e3b249a01e959ecae7d4028c6a368b1d0027f43838be552928c964e51005048efe889f0a200bc0e126cb0c012044700238a246000c0393caf80876e11e0011c461d8003830, 0x9cceaf0ee2c0d9169c62c5512c41ea4c08145fb4cce36003a5fc6735802351b45964003a75cf706272acdc493699cd26a3c000c0383cba8e9d73d1ddf9c2581d00079751d0706830, 0x105f5642612801d73d1287068301db84b0531d60c62ee139645f339a4d66d379c4e6746bbc0da2cd746188ad15628ccc64048312f81103b4d7e6712800b2eb9e8be67349acda6f38, 0xb05a0482f1cbcc4a000e0c04b3caf8ec8ce10e00074300e0948ce1838ed2b3d54cf89273a04ad9e59340bca2b35a0813eb213094003a18071d73dc18edc258298f1e63112b3d66b4, 0x5808440b5542b8908f5b185a21009bbdb3180d1102f1e18001e6259f8be8761b1966c564b289c613d54bace6e123292ea0f13802cf24944986000475984e000e335984313002654f, 0x134fe86251389246559eaa4d0eb70919003063a250ac6588a416b0102d550ae049216e6168041e01a0ec3820000e0984e242a8967f4391aa4d0e1404f5d646aa5545e43163196282, 0x1819c96d35405002005738c28526d0c00001252f402004700402000e2d96e54252f452000e31d8c064ea429054a4adc0c000e20104c6138011d200e8004c24080e47c297b868001c, 0x404a26120e5ee8758be03f3fa1c8dc81a54954d176149700290102a15c480080020261cdd8353fa189246e4149704aa9b4daa7b3ea0075ee8758818aa277c07cd173ba0bc02d1, 0x488180ee0831dc2304681500c000e3197880021e5c606000703426080e44b69b54fe862491cf67d400eaa4aa68b9dd05ef77221d6227030060629281fd462002274020071c30e829, 0xb50b88f0cdf564230d0004c25080e6d36a9ed027c0600098203912004822c7c004001c0d0944d3fa189246a92a9a0203900a35e4e57c21d60065719d464826adc02000e080369e, 0xe0404c39bb096e77417805a85c47da6d53fa1d040c3b9249a532a964b43418c0604f8bb0dc065cec33018008e22c8e49263234d460e37ca2101b000704c101cd040d7612dcee82f, 0x7616efe6e67b48cc06000704a269fd0c2039b9ddae82f00b50b806918696e60313e1cab61f3ddc869008003810130947373ba0bc02d4bb17086b62f1067f4391be1eee5721a43400, 0x6793d75a55a8f6230b9961b00004393c9ebad52506b119804947adc084e63aac141a000713cb31004000017996419751a22af2c02c1180cdb6b5fdd0ec2d19d9e060014216e0, 0x24bf9481914800381a638a548d407c0832187f0a4013c9ebac8c62274515626048814a29002389e2600006033c9ebad2a2465c505c7e8334d9eee2d894004602a904800071cdec1d, 0x9e4f5d695b0d88f8236591948d407964360000cf0213d75a56021a0dd86c762b2088f6c98a0e08d0f5c91034000086836294d3001e058106032fe0d800381a9e2a43a2514c096e18, 0xa1510520000cf020950d06c522c658bc70187d86800018332c5c2f0007278109ebacf80463a1014b116000393c084f5d64612291a8c707a24170284aac3019092a8f479748a40001, 0x8000021a9e0427aeb9f5015295601a0ab4114d20583065c522223131eedcb97e0dc62003e14008d3a48399e3000006793d75cfa81414a8e08f7865838f8d3160011c29148024145, 0x1002d54b0139099cc33cb783e1e1fc7c62000e00678a92a9a1809a4ad52aa1043ac010c621339862a1699deaf4088c400b35a080340000872793d758403431231f5280563a1416b1, 0x28359fd6e16000033c9ebad2acb8a08cf701198008c2452350160f0ac28620000842793d75cfa80a94a8c4fa291630290681832c5f061a83a363000004213c54954d09a6001462b1, 0x249316c4265b38080a16b783c3f8b838283305000033c4acf5d61a180c45954aa8816010523501e15198104acb17a1880f01a802050a0c0285e33004f27aeb9f502821a180b0667c, 0x6789516552aa0a55b00f4aa5886a7aeb81428302f28221090969844220000cf12a2caa55414b10d0c0200412b2c561400070033c0d0c0213d75aa52a20550c5802c3d552aa35, 0x8f8396341118dd9c0700004566c5d380a00e00004153c0d0c020a94ab00595458d540e0e39876382b16b380e0000872789516552aa0a55b00f4aa0d0402902088605e07634246407, 0x52ac1c2b36264140003cf27aeb4aaad62a13e08d7e932683800019e4f5d6464a01d5221189f4aab03389d324205000033c9ebae7d404a8403430052ac0e4612291a80f8106032fe, 0x4000021c9e4f5d607519408c949f5012a0e2131810aa4812dc0382017682e57b9a41c000081d473c9ebac8c9454a559c9915122027d43d516155108b556f5269c8eed7070000f3c, 0x40000207042659d3c9ebac8c94028281ca94ad516300aa884620b340b554796f0fc3ee8789981c0000872793d759192805050380ea32825484c6042a9206125a85c0311c100faf8, 0xe4f27aeb232500a0863a2416ab052c50ad407c2424aa581a4100000cf27aeb232500a079f5015295a09f452d4a403e930267864d42333a64140000cf27aeb4a82810ce071f44501, 0x1085554d1851d612882a32d20420700038019e256a9556001d8e0b588842aaa58345e07584a20a8cb17a40505f5182c001c63828421248c24a8816802c013c552c0ea81848280001, 0xab562b35aadd7017141300cfca201800a07f5182c00019e256a955043000f020cbcc160e0508424ab849e2148840b2c5eef680acbaa30500278aa051ea14ab0a828000105b0278b1, 0x15be01400814c40c0079964197501c0afc054a818060000bb80c477d818002f7f1fc0c0000bccb20cba8192b3d0382006eb238be3e500b9114c03005d52b3d03821b93ea0506a80a, 0x32ddae2b052c62e13030000294b726b064e303940c0000871e65901a53069a9e2567aa903bac92b54faca7c4647b3c474028cb25b2f984c40c177ec7e20470531d06095880c0040, 0x781800010181ad97504864b30202829817901800020803cf27aeb4a866ecee238bca07f5182800f36a5baec1904800021c01a53069ab74f12aa903dceec495aa7d6574478b84617, 0x40694c1a6a78959ed29526875d2c9255230199f4e39d360f6e030011d4c03000021c0181929834d4f12aa9039cc92b54fac91e0d0dc705c030001aeb60b40302cf3030000609, 0x88cf8cb060000c1c01866ed6e05015ba583ed88aacd661a0840b0500002ba61c2c16000e00c02c032d88aacd661a084ddbeb2c080a000080d75048000c0300cf29f5f011958002, 0x2ad44d0cd66374857d6581008000300415610cddadc959e8201aeb285e05e0d002e9b42e068000c0101866ec0a548201ac0771a014004acf5520704589d60c51942f10c701c81a00, 0x3e82ea00aa88140003030120e571a0200a682c118fa0b9182a7f430200038cd6610814000300c3819bb5b8156106d4ea40402b74b07da8156a26866b30164202000061c00b00cb50, 0x102402010000406060203cb2054acf55207043ad813e34500ab410611d462f2800400010300c080f2cd4ce15260014b046]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 480904 507616 autsM_0 autsA_1 autsB_2 specs_2 [] 9 9 511 63 265 46 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 507616 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_1 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 637856) = true := by decide
private def ptags_3 : List Nat := [0x5e4710005a4710005647101800f38b, 0x5a871000568710005a671000566710, 0x5e4810005a481000564810005e2810, 0x5e2910005a881000568810005a6810, 0x566910005e4910005a491000564910, 0x5eb210005a891000568910005a6910, 0x564618005e2618005a931000569310, 0x56861800526618005e4618005a4618, 0x5a481800564818005e2818005a8618, 0x5a8818005a681800526818005e4818, 0x5a491800564918005e2918005ea818, 0x5a69180056691800526918005e4918, 0x5a931800569318005eb218005a8918, 0x5e4520005a452000564520005e2520, 0x5a852000568520005a652000566520, 0x56672000526720005e4720005e2720, 0x5e492000564920005e2920005a6720, 0x5a9320005693200056892000526920, 0x5e4628005a462800564628005e2628, 0x5e2828005a8628005a662800566628, 0x56682800526828005e4828005a4828, 0x5ea828005a882800568828005a6828, 0x5e2730005a932800569328005eb228, 0x5a673000526730005e473000564730, 0x5a933000569330005eb23000568730, 0x569340005eb240005a933800569338, 0x5a934800569348005eb248005a9340, 0xb9062010a9062010990620108906201, 0xa9462010a1462010994620108946201, 0xa44620109c462010b9462010b146201, 0xbd062010bcc62010b4462010ac46201, 0xa18820109988201089882010bd86201, 0xbd082010bcc82010b9882010a988201, 0xac4a2010a44a20109c4a2010bd88201, 0xbd8a2010bd0a2010bcca2010b44a201, 0xb44c2010ac4c2010a44c20109c4c201, 0x9ca22010bd8c2010bd0c2010bccc201, 0xbd083010bcc83010b5622010a4a2201, 0xa1ca301099ca301091ca3010bd88301, 0xbd0a3010bcca3010b9ca3010a9ca301, 0xb54e3010a48e3010ac4e3010bd8a301, 0xb5623010a4a230109ca23010bd8e301, 0xb20c4010aa0c4010a20c4010920c401, 0x94504010b54c4010bd0c4010ba0c401, 0xbd904010bd104010a49040109c90401, 0xba4e5010aa4e5010a24e5010924e501, 0xbd0e5010a48e50109c8e5010ac4e501, 0xbd125010bcd25010a4925010ac52501, 0xa4a250109ca25010bd925010b552501, 0x9a506010925060108a506010b562501, 0x9c906010ba506010b2506010aa50601, 0xbd906010b5506010bd106010a490601, 0xb5526010bd126010bcd26010ac52601, 0xb5626010a4a260109ca26010bd92601, 0xba507010b2507010aa5070109250701, 0xbcd07010a49070109c907010ac50701, 0x9c927010ac527010bd907010b550701, 0x9ca27010bd927010b5527010bcd2701, 0xa49280109c928010b5627010a4a2701, 0xb5628010a4a280109ca28010b552801, 0x40b5629010a4a290109ca2901, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x7740000067c00000674000005e4, 0x7bc000007ac0000079400000784, 0x80c000007f4000007e4000007cc, 0x89c00000894000008340000082c, 0x8f4000008dc000008bc000008ac, 0x9a4000009940000091400000904, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xaec00000adc00000ac400000ab4, 0xcd400000bcc00000bc400000bb4, 0xde400000ddc00000dd400000cdc, 0xe2400000e0c00000df400000dec, 0xeec00000e6400000e5400000e3c, 0xefc00000ef4]
private def c_3_0 : List Nat := [0x3c5e46ba8001142d162e184e61e82106851d53c00110b3b29c0077d329a0077254d34c003b9e0684a80128950c8692c9400402130a8c4ae733e04d2c7a50212e0120038208374b, 0x270e6ef2a14214c44a1651007a72dca80077a70e6a011400daa74a0c950790c0640e7745275454e6d53ca8f22a000d8c7758743cf118109aaf2001c1041e78801e2f2a81b1e66c, 0x14a81802a36a9c84f114800e69c039501cda0b0457cc7360603258262087029280d5602900245049d38ae5e8291e908f6d31797dca290008852ee781a452002c9618850773c0d258, 0x539e4640700281802a2c000a87304a500e9607a54b050440a4009c3981ca80e6d0468e6c14c027f48a32c00e007a5296141a2d0e88b00050a82b000270e6072a039b411639b03016, 0x2189800094b01d281a07a5452f4111d93c046c84c24c061329b60874aec7a4b548dd3234109b8e4d727171a4ae2295000773c8cc520004a50e69c2a01d2c0807b6c2417360a54058, 0x7a3d5ecf745a580e944a8893c046c84c24c061329b63a27085d0e93310c003d2e265a42122a0042002a22c129603a506833131d0deee1127942046c84c24c0172fd904d1c93962d4, 0x13089ea287b115ee260022d3c9f02364261260308863d2e25daa3a270848a00743a40c657510c00f42a22c0e094a1b8e443348a1dc224f284083a6f2647ae933195d42800024a887, 0x3b8a52c790d0c88a8f47080a8000c0651629000d066a8140000e094a5304c18459d832223b8d066a8130000e094a258a826369e45233530c88a8f470804c00049510e96a601d28f4, 0x33194d6e61c801be4e65155bc3f2faa85c00610cc5c7437afc727f0f9389aaa6a1183e004a1d93c046c84c30960930980547a3d5ec430d21dee452e0b9aabf6913834004a1b450a6, 0x6fad81c0f0b859da070031110590f8000e094a099de547a088ec9e0c0112cd96f84c24c0610683e6e390e85c8d1c8fcaadb0419842e80d001bcc833194d6e61f801aaca2e155d0c8, 0x5d8a883806834004a16caec3430e1524b2624d94120ab65d602019a1c21a00164b4c30b8029a094a01c34508b1c588870fc5de8222c860e0381eaa498c525864f6931a2941003, 0x6116caebf4fb289e1f2b085da8f6b9acc4d30f801b656768bcd66f698ecb8807482042006db28e83317bb56e686f018cc60519fd981c202043e0003d341294281c4441744068301a, 0x8afcd8c7213c41e002d14d3a0202b784c003b08464a83c9b528283c038328a2d94d18f20784424ed078003407a682528180f888f2321087c00a6538a042004a0612c9e023642612, 0x28000a5b0280032183b0c936055107dcc061ea110a3c02800301408afcd8c7213c43e003631dd81e0ebc462d5210680007a6825281a0f9d8446d108c8f20f3b89936054e959b414, 0x4b1e464764f011b2df0984856c22da7c50780436dcc656f3a04e3d4ca6078050025030761901450780cd39145b2d2313ac101049b205002503076192a0da770c9e0342c16ae18405, 0x6f3a1743d0fa644eac278759a26000dc78b20f800b6df0d0d0667437a907665592e86c1a0036c3465733a85e3d3a1bd303b0d001bce8138f532981e068000f03d341294369c4a005, 0xa68252805110983076381402ec52db0d0c380f86552b22612d2493560356247578713a0230b7c0a00a681444f40781c12944b098a0174409800764f011b2df09849845b4fafc3466, 0x6ca69be1309308b61f4fafc34666f3a07a9913ab09e4b66814014d02884440f0382528500ba218a182d9c186861c07c32a9591f0984b4924d580d5891d5e204e808c2df068001e07, 0x2919c12940609442f411491e12305d2c6ac444b0cb60d00014ce094a030ec2510bd04524a53c2474905d2c5496462e0a23d4d374040700025294d0383c0a217a0881a764f0600896, 0x68000b098c4f8123524841040c004ae30cb6e17012006230cb607000140e050019c0e5204bc0a0c40bb0d8a5b038001294028301a7003948167d12085e83562225865b048000a07, 0xd35dac6431b3c200002ab5286278a3c301a00014b6c306252380d1ac6d5a498cc684210313c51e1808001aed62798d9e100001418948e03414358dab493198d084f22307801e86d, 0x35dac6431b3c44000293096d0100000a10288301e0d1aab498496bb58c8636787c0005038301e948e03420358d82d5a498cc68427a12040000508310191c068d636ad24c663421, 0x1089401184a1fa320b449d638248d8863420003102ec50b8000a5962831280d1aab498491135dac0b322403e0002840b2510fc2a1671442501b0c0c02a1b0e1008a1f4b210f5b810, 0x10c983527954a2520f0003e720d4a4f2750b38c32773d86c3a211289c54b2c54414414f008000201f07b142e59078000a100f85c180d1aab49220128883e008c1fa331c1ac6c351a, 0x4a4e98d239dc94432693ca2532a0d1083e620f23cec18100000acb0f8027294078842032119d9e01805a58200010ce528795402848f0080000a0f9cce9280d080d55a496348e7725, 0xf8ac00764f01056001309c365c4f080000f9ccea780d084f4413b85c304c270d9713c10000155a27001087a25130000adc12802720d7abda793d9c4dc41367c4d5f2fa10002720d, 0x7b43c5c2f7dbf0d8940786c4e1f220b4266a7ebcdfc1246259260a6d009344b7f8bc00f87c8bc000d85c3a1a2e004fa802c000352810078822f2c8b4b65d2f984c665339a0ac362a, 0x1600196dc2f0b0000d7abd856f785c305c108cc6a371d4a1b2231e8947e29208ac86442c0504592bd2504400884792858004a03c566c165045e764f04cb81f15800202b165041af5, 0x85c302226138591e626bb58c61100035eaf615bde170c08899280f0c028ec2a0b35dac223202d20160009c346216269b0c95592d8a2f43b002c1600250305a1da190819178000a2c, 0x18054ee15000603a290c8f1081900229063a0e8000ae20e0000ab40b00022214a03c1618051d864a8120883c1d0b02c000568058001110a512c8f3c82c461c1102c000d7abd856f7, 0x81c1017058341e1026139704a9e168c8f2a80c02848160e06518030aad5da063ba29062820920f0140e82002bc008000ab30e8000ae00a0000c1472018009401855c80620a0c2a00, 0x310691ed84d060984b46308240f0035dac63323601800743a4ca667502c00084a02800068042a312b9f0304008004241a060003c030084c62573e10004001007a501a1110c060471, 0x503db213069a84e707884442140018836d108800146c091a9e6100001812423803400010483454421089c5a1e6382401009f0245409000141209000040c080502db2250f8f4b80c, 0xa1129621058002644169c0280000828100607b64260d081a816140b24d210f170d4ec2d088841600008280c0f6c84c1a100a92c0e9a1a8b4ec160002810064b06118891a8540001, 0x3b078222101000020b16010000163aa4080c0080016441f09418000082c14080331c060c5489e9621809c4290212c0cb904828100004098612c030939c060000829b20f0982d520c, 0x3604006960a809264b038d40a6427a445202000281006020041602211b0d40c082580605490380a0002b380a0064b68ba0c0002c1404040180242361a820960138c066268c3c5c35, 0x2a3c040001804c4050000814180100008054f01000030082cbc05000140809020000a6c0280004040504c0a00010100203069c1e26c109a82202000084e03000101608008181442, 0x4030081c02000100408170180008010193002000200c0449010000408]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 946323 637856 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 183 49 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 637856 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6],[5,1,2,3,4,0,6],[5,2,1,3,4,0,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 1542064) = true := by decide
private def ptags_4 : List Nat := [0x5e671000526710005e471000524710, 0x5e481000524810005e2810005ec710, 0x524910005ec810005e681000526810, 0x5e691000526910005e491000564910, 0x5e921000569210005ed110005ec910, 0x5e2618005a2618005e931000569310, 0x526618005e46180056461800524618, 0x5e2818005a2818005e661800566618, 0x526818005e48180056481800524818, 0x5a2918005ec818005e681800566818, 0x5e49180056491800524918005e2918, 0x5e891800568918005e691800526918, 0x5e921800569218005ed118005ec918, 0x5e2520005a2520005e931800569318, 0x5e6520005e45200056452000524520, 0x564720005e2720005a272000568520, 0x5e2920005a2920005e6720005e4720, 0x526920005e49200056492000524920, 0x569220005ed12000568920005e6920, 0x5a2628005e932000569320005e9220, 0x5e46280056462800524628005e2628, 0x5a282800568628005e662800566628, 0x566828005e482800564828005e2828, 0x5e922800569228005ed128005e6828, 0x5e2730005a2730005e932800569328, 0x5e673000566730005e473000564730, 0x5e923000569230005ed13000568730, 0x5e9238005ed138005e933000569330, 0x5e9240005ed140005e933800569338, 0x91062010890620100569348005e9340, 0x89462010b9062010a10620109906201, 0xb1462010a1462010994620109146201, 0xa44620109c46201094462010b946201, 0x91882010b5062010b4862010ac46201, 0xb9882010b1882010a18820109988201, 0x9c4a2010944a2010bd482010b508201, 0xb50a2010b48a2010ac4a2010a44a201, 0xa44c20109c4c2010944c2010bd4a201, 0xbd4c2010b50c2010b48c2010ac4c201, 0x91ca3010bd483010b50830109ca2201, 0xb1ca3010a9ca3010a1ca301099ca301, 0xb48e3010bd4a3010b48a3010b9ca301, 0x9ca23010bd4e3010b50e3010b4ce301, 0xa20c40109a0c4010920c4010b4e4301, 0xb50c4010b4cc4010b48c4010ba0c401, 0xb49040109c904010bd4c4010b54c401, 0xb4e44010bd504010b5104010b4d0401, 0xba4e5010b24e5010a24e5010924e501, 0xa45250109c525010b50e50109c8e501, 0xb5125010b4d25010b49250109c92501, 0x8a506010b4e450109ca25010bd52501, 0xaa506010a25060109a5060109250601, 0xb490601094506010ba506010b250601, 0xa45260109c52601094526010b510601, 0xb4e460109ca26010bd526010b492601, 0xa25070109a507010925070108a50701, 0x9c507010ba507010b2507010aa50701, 0xbd507010b4d07010b4907010a450701, 0xb4928010b4e470109ca270109452701, 0xc000000040b4e480109ca2801, 0x5c000000440000003400000024, 0xa400000094000000840000006c, 0x12400000114000000c4000000bc, 0x174000001640000014c0000013c, 0x1b4000001a4000001940000017c, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x89c00000894000007740000059c, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xabc00000ab400000a5400000a44, 0xbb400000aec00000adc00000ac4, 0xcdc00000cd400000bcc00000bc4, 0xd0c00000cfc00000cec00000ce4, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xf1c00000f0c00000ef400000dec, 0xf8400000f6400000f4c00000f34, 0xfa400000f9c]
private def c_4_0 : List Nat := [0x3b97996ef1c41cf68c2895a1cdb4b9b03698532802a3200a1558a21aa9800772f3bc70144a04a0eb128ced306c83801b69637051313b00020b25d76c1c00603132dde0077c1cee77, 0x20220328a67938942a5cb197ae408811b4ab3284400331a13174e4022ac80715eaf85440001ddc8e71f390010e4b260333c000502c9d0b000eea63e97996383da3036512b36e0e00, 0x778e162512a439b73b371ed301e3f284d00371af9443001800ee111c10162512a159b64000044b25d2dbb480003b979de3865a99267d838482c9d3f8d0673c4f945625905975da74, 0x934b64f2c94cae5471003218e2d3280174b826128007701964225b769d640402f3bc70d366ab8a28c0b029287f3f27416261a839a89f2313074da4528cd2c27298c60003b900225e, 0x3115988d7078e00003840442c7b3e23030904b958600048980c4ca08800ee5e1c3bc224001964b720769d460544605814943f9f93a0b130d65c9f2519486cc3880c00779048e48dd, 0x78a5c63065159b61b332801e003b80e101118055241647426147c3da30310f883c1e2f37a3d5ec541d3e9eef87c8c0003001c20223861b281e606203c003001c2022163d9f11818, 0x1c22130a078fc970b860442c3c5e0ec9a8f09a48609c2aa255e092eac1c66b2236e1a30001dc1e4b1e2f09a0384044ac8959abcd4096dac0d8300000e10110b1f0f68c0c43e2020, 0x3b92d64b42683c00038403c06003b8442c0f258c194901d85470994e1a8a8b207800ee0f2580c60ca1daf09f0808a402a9284c287f0b8614d10ae2d81dc6b022124db0d6b8e00077, 0xf3ed58841a0c00077019a9b86e0784502187dbf0f8fd7f3fe006460051643008800dc6a45ad098300b048600001a051c180f055f68318000ee371f2fd48310a0002c14092682200, 0xc852ad6b0b02200019dcd4dc3703c229b450c0f6a5091900a6875402151b011c21288943fc99277f27c711c92c8c3aa91407dc40f001dc6a1d552d450375f87400fc7e8e00018, 0x600b828ce5a2cc4c252793976090000c261e1b03c366c4ba64a6a03300580a2171859cc5048319e010000c1f0e6da5a766e40a603c134aa64aaa13419d80115621458cd11889d00f, 0x8d47e33168c45c22000083cd90e4c05812003b80c1e6c4086c12f00c0c9e30e4c2b5e41e4b8552a990094d1e01001dc060f4086cd8fb3e20870ac7f0d83cff4204d2a85009aa0064, 0x1b2b01e00904bc0c0903000027758b488809001dc1e0104845f67c1c059fc847fc00241b1b2b00200321454a120000cee090083c30a53219a15118946dd50989c70091d8a2763d15, 0xa001f6824b064360047a4ca0180004410144d064280045050984e10adc28004db541614000cc14113a020b61252a9d10042996832df6833cec12000e8b6a709001daee398440034, 0x50378740e06ab9b4530680006a50b0493a02043ac22de3909054e00900006a50202824e70a048000300ac42c8407a95588319810149f73848281800044107305c8242140c4883698, 0x1dc020d8544a370989c723b148f4563f168bc6232124e9e008ea20ac4e60a738150c171434424000146824003b80c02163e0e108fe7fc001ea51f9bd62181aa7d4e85092080408, 0x6f1c8ea0e703245e14000042c9d02029d6df73844e010059d1349b701acecda08000ee03528fd3ea70a1e0fa3a0c00002771fac4de0d0b00810eb502a1cc722f85c16916122c6e14, 0xc00002b64f86828003b92c9ebc09000067700a941a16090fcde14589e8fe180102140a8730e42e0b5726ca40b001e0fa390c000ee0101a941a3f37ac430355685c200204051d611, 0x40e822de3a838544670368e46960b84b81d001309a9f0c000060152808f47f0a130724d5b27d7ab10c114105708b3cea140000406a50104962086f2b8283d5386028000183856c9, 0x548b442e008001d4eb3786000035280828180702022de571d454196785000013b80962d21f83888e90700006770a0cd4a020c2283a3f7501084794487030000180466a752809629f, 0x5282c289d02060e0108546e131c8ec7a3e09051cc32df08814e8e00ba35724805000ee3721a01a2170b80014737386400033b8054a16058513a040c1c01a3f37ac4200a0bb7c22aa, 0x290340001019dc0c1602a616209084c0f40a528387e1b9882c000f058c814000080c2c0d050c8167a43841622091c9052c002aa8e07275814004d0904000341b2b41600019dc1a16, 0x580b0f058081484880800400018182ca50400908020000d4a08030580a980d808281856010389701000ee0b030161ef0883c4e6f284c28de0d01021cc08000182c9102a612c8f, 0x1d4e811080001c0d042593a820aa15321a078000a083d020000d7d838000b030c81a0002820149e05800087725828000605020000201a040c00020400a00010051804000180402, 0x6601006ec2c00c0008018081c090584d2a99023598c53018001c080202812134c8308ed8571ac080006838f8100002816061882c000a00b4814000502412000302c0a0a13ae8200a, 0x100e0982010000404c0c0e000200c0b0202000060402c0408000181200050001020777f8100004081ddfc04000341c38020001c080283c26990181d606b36b6c06000482c200f, 0x4e81c00040381815069d0b0080003838133903800180d03ce00e00061dc0b3706000181001cd8180006040073506000187702cd0180003834193306000120e990300004038260a04, 0x20082d7e01000040a0331804000101840a0020000416026c80400040501858020000404040d00400040703504040001c1c0d4280800070100538010001c101503800080e]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 946323 1542064 autsM_0 autsA_0 autsB_4 specs_4 [] 9 9 511 63 149 41 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1542064 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_0 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 637856) = true := by decide
private def ptags_5 : List Nat := [0x564710005e27101c03928b1c03518b, 0x5a671000566710005e4710005a4710, 0x564810005e2810005a871000568710, 0x5a681000566810005e4810005a4810, 0x564910005e2910005a881000568810, 0x5a691000566910005e4910005a4910, 0x569310005eb210005a891000568910, 0x5a461800564618005e2618005a9310, 0x5e281800568618005a6618005e4618, 0x526818005e4818005a481800564818, 0x5ea81800568818005a681800566818, 0x566918005e491800564918005e2918, 0x5e2520005a931800569318005eb218, 0x5a6520005e4520005a452000564520, 0x5e4720005e2720005a852000568520, 0x564920005e2920005a672000566720, 0x5a462800564628005e2628005e4920, 0x5e2828005a8628005a6628005e4628, 0x5a682800566828005e4828005a4828, 0x569328005eb228005a882800568828, 0x5e4730005a4730005e2730005a9328, 0x5a873000568730005a673000566730, 0x5a933000569330005eb230005ea730, 0x5eb240005a933800569338005eb238, 0x569348005eb248005a934000569340, 0xb9062010a90620108906201005a9348, 0xb9462010a9462010994620108946201, 0xbcc62010ac462010a44620109c46201, 0xb9882010a988201099882010bd06201, 0x9c4a2010bd882010bd082010bcc8201, 0xbcca2010b44a2010ac4a2010a44a201, 0xa44c20109c4c2010bd8a2010bd0a201, 0xbd0c2010bccc2010b44c2010ac4c201, 0xb5622010a4a220109ca22010bd8c201, 0x91ca3010bd883010bd083010bcc8301, 0xb9ca3010a9ca3010a1ca301099ca301, 0xbd8e3010b54e30109c8e3010ac4e301, 0x920c4010b5623010a4a230109ca2301, 0xbd8c4010bccc4010ba0c4010aa0c401, 0xaa4e5010924e5010bd904010b550401, 0xa48e50109c8e5010ba4e5010b24e501, 0xbd125010bcd25010b4525010bd8e501, 0xa4a250109ca25010bd925010b552501, 0xb2506010aa50601092506010b562501, 0xbcd06010a49060109c906010ba50601, 0xbd126010ac526010bd906010bd10601, 0xb5626010a4a260109ca26010bd92601, 0xba507010b2507010aa5070109250701, 0xb5507010a49070109c907010ac50701, 0xa49270109c927010ac527010bd90701, 0xa4a270109ca27010bd927010b552701, 0xb5528010a49280109c928010b562701, 0xb5628010a4a280109ca28010bd92801, 0x40b5629010a4a290109ca2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0xa400000094000000840000006c, 0x12400000114000000c4000000bc, 0x174000001640000014c0000013c, 0x574000005640000055400000334, 0x5bc000005a40000059c00000594, 0x674000005fc000005ec000005d4, 0x79400000784000007740000067c, 0x994000007bc000007ac000007a4, 0xcd400000bb400000abc00000ab4, 0xdf400000de400000dd400000cdc, 0xe5c00000e3c00000e2400000e0c, 0xef400000e7c00000e6c00000e64, 0xefc]
private def c_5_0 : List Nat := [0x284424c430000c04a249b1a8240e8000613098010c870e07510130000db06605801daee8300c16131a0fd4403003e9ce683a078260001c1a060b09b001600803e9da3b2900ce803, 0xcd2f87cbbdb0f078bc83c52343007e860004c361d0498048d26998498d430000d06c1b84930852218000372292930120004cc00404af586140a84424d00480026a00a0657acf, 0xf218d06c0918000034011d785b2d2e8c0000980cf41b569a4a2790e1810c7f4111812bc2496d0ebb2d02400b6419190e0001a088c7f4100006697c3e5ded8783c5e4864d2c47e86, 0x980d80a2241a448511b9289e124c2b4f4445ca142abd020151ea04a1fce07800b38524c6200400135e81408176703c20c43f80156ac281455a510004c067a049e038790dab4d260, 0x7101d6cb40801c00130e06c3a24361c46e2371a3c08072ba4984c31401c000309980f41b049e0387956a108e8534be1f2d83a0eddef078bc90c3f0eae40215692f4fe0f022f81e00, 0x7b8542c050332850004d2c47e2300360d874168ed4412000241e09002e9765b2e2f01e002210d78090004c06696c365b4f87cab4f41b049e03879301d108474283dbadf5e380b6e1, 0x6ab58c8120000c0e4f34be1f20909078a49004800061303824d2f87cbbdb0f078bc9e6f47abd89e120da20460e141106ea25c8182abd09000262d0b2417a061b80006130da2130ae, 0x7c84876526eb7c1ee02d151021b36090502d550557a0c06abd329e012a0a0393c1d838020004c3619011d804000184cf6a65b855aad6320a00003099ecd2a2480785a0f531682ab7, 0x39d1340e240240e006934cc2626a0240002211141e070000ddef834be5b0f07881c9e093d80824a2480b5e4280790c0400098ece89a030397a150b2a824000980cf6696c365b4f8, 0x86858c67e6b8542e000980ccc07512414a28188bd2e6f0d9f80a0a199b438083eb1d1a500b861520a0004c061b3f014dc1c051f1908e0c868a0a9050012a96190cd2e280004c0434, 0x80c12102470c2534e28542e190d0b1045e637235dca157321488180000c040a6c05c0f0151242042d05001b0d96d36db8de7005c6842242682e000184db0a2480b60f0884c2a170c, 0xc000260305060cc2803a89202f189bc36191f8695c4913a78641c3e9d8740a001f0ea3819000d0741086800d56b190cad70c800061305009b0d96d01db6dc512403cde16c0a0b07, 0x51759a050315088852180006883b8c8387d3b0e86400098287e180d8182cbd0726866521c86000cb66178becd1c800060f409686600018fc1402361d05ae8748a1d41a7583ca4ec, 0x11040524c3508800c2590f44489110009261612c8ac4a0030d665824800145207910b4bc21800260a010e40c5d363340a321e10c1e98763add4450e879621d0000dd0e9228002639, 0x800184b22d918aab853af8c82c0004d7a155c92854c25916c8c555c29d92641500026bd0aafcc2102630d666a2b8a45493150000613222606c885e854e635201ad40af1622c94bf, 0x1048a4db0788450d96d00800130182c3606440e42452198c0000309828301d1d90c46740706c0cbd4405572444c0d8442a160417cd03130d66570c00006882019d3a10261a94e30, 0x1126054361604004000982c04070c06414062e8843ac631874000b0102876433a084000b0981c3019050c0047e1c8540aa101000161305060607e010e4ba0566860000b050c0fc6c, 0x240613442108000e037f874000b01bec1e817e07cde180002db2da080001613038d084744d0389009050000451038001603098280e180c8083a391d90c429a0d8581c880ab5d7244, 0x182d3e880aa321f0e1cc1e210c6b8b8df0888c26170a1500004030581c728c4f8b8de676c901b4e36db71bce07138444000384c16340536c1e1014068361810bf420000e82c0efe, 0x866c22fb0d484d1700006020382c261b112813e880ab257c2a0b0e4768c6cb69b6dc2937846b970038484a170cd843e04158e40800008c24b61a8cbe33002711620170000413, 0x98093e880aa305c6b188acbec2518a49889580e0948b100800002460c586a41593914b01d12916201580006130da201a0e6889400020980c36224fa202a8c5f3254008378945c08, 0x1287d7e202f30d484e0400004c251930400001808260b0382036221527d10150b0e4768c048815ed02c88d72481487cce2b611547a9b0f80004622630d465f15800922c310a40003, 0x6008000024fa30101f040000e130f8802cc007120121f0001c161f1a1d040200001cd01a1783d44421000144901787c0002058e5183b041d03452078200003098093e1b0b2202a08, 0x341d034311689c1e972109864c502824000b0f86412ae0d0fc02010004c16030f8643688028807e0d048852037189bc1a000184c3688068398a0d0004c0ea2600809009100000c0e, 0x14365b4db05240100916c4222240f0642c636b8550a7420a2008be06260a6c508938fa0d0002c0ea2100d0847404800160704034020951300682734004000b0384c100d0087c323f, 0x60af828191208c18000581c02082a03c121e75915d40a00149d8090002c0e130182002286cb69b609052405a1e88066221631891ae15442141ab5239f4b81c4180400130182c0e01, 0xf8153e020007416fe7e82000100080c267e4406c0c000982002060503002000382cd8681a03000130581c0608009740c0a3a0ec78cd02a14a60f4c3b1d6ea22831100a0004c160c, 0x802c2439029759a040001006fb01800040b043f008000300804000382c200122ba9d604760a004120480800080800416131403c301b3f0303431010ec72910201000010804c04a5, 0x40081826050080002390080006010101c2e010000c20015281000100080c0430060780803000182601]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 480904 637856 autsM_0 autsA_1 autsB_5 specs_5 [] 9 9 511 63 138 41 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 637856 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_1 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,1,2,4,3,5,6],[0,1,2,4,5,3,6],[0,1,2,5,3,4,6],[0,1,2,5,4,3,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6],[0,2,1,4,3,5,6],[0,2,1,4,5,3,6],[0,2,1,5,3,4,6],[0,2,1,5,4,3,6],[1,0,2,3,4,5,6],[1,0,2,3,5,4,6],[1,0,2,4,3,5,6],[1,0,2,4,5,3,6],[1,0,2,5,3,4,6],[1,0,2,5,4,3,6],[1,2,0,3,4,5,6],[1,2,0,3,5,4,6],[1,2,0,4,3,5,6],[1,2,0,4,5,3,6],[1,2,0,5,3,4,6],[1,2,0,5,4,3,6],[2,0,1,3,4,5,6],[2,0,1,3,5,4,6],[2,0,1,4,3,5,6],[2,0,1,4,5,3,6],[2,0,1,5,3,4,6],[2,0,1,5,4,3,6],[2,1,0,3,4,5,6],[2,1,0,3,5,4,6],[2,1,0,4,3,5,6],[2,1,0,4,5,3,6],[2,1,0,5,3,4,6],[2,1,0,5,4,3,6],[3,4,5,0,1,2,6],[3,4,5,0,2,1,6],[3,4,5,1,0,2,6],[3,4,5,1,2,0,6],[3,4,5,2,0,1,6],[3,4,5,2,1,0,6],[3,5,4,0,1,2,6],[3,5,4,0,2,1,6],[3,5,4,1,0,2,6],[3,5,4,1,2,0,6],[3,5,4,2,0,1,6],[3,5,4,2,1,0,6],[4,3,5,0,1,2,6],[4,3,5,0,2,1,6],[4,3,5,1,0,2,6],[4,3,5,1,2,0,6],[4,3,5,2,0,1,6],[4,3,5,2,1,0,6],[4,5,3,0,1,2,6],[4,5,3,0,2,1,6],[4,5,3,1,0,2,6],[4,5,3,1,2,0,6],[4,5,3,2,0,1,6],[4,5,3,2,1,0,6],[5,3,4,0,1,2,6],[5,3,4,0,2,1,6],[5,3,4,1,0,2,6],[5,3,4,1,2,0,6],[5,3,4,2,0,1,6],[5,3,4,2,1,0,6],[5,4,3,0,1,2,6],[5,4,3,0,2,1,6],[5,4,3,1,0,2,6],[5,4,3,1,2,0,6],[5,4,3,2,0,1,6],[5,4,3,2,1,0,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 2072056) = true := by decide
private def ptags_6 : List Nat := [0x5e9178005ed350005ed250005ed150, 0x5eb278005e9278005ed178005eb178, 0x5ed378005eb378005e9378005ed278, 0x5e9280005ed180005eb180005e9180, 0x5eb380005e9380005ed280005eb280, 0x65d020004c3820006b282005ed380, 0x65d320004c3b200065d2a0004c3aa, 0x1a9400001764]
private def c_6_0 : List Nat := [0x46303e55d8c011080e8d36201036080a1080221dc20efb05018ba210043ab240150bc94064b326, 0x3207610083308041810020b46010f82]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 946323 2072056 autsM_0 autsA_0 autsB_6 specs_6 [] 5 5 31 63 17 4 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 2072056 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_0 hmB_6 chk_6

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_1 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_2 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_3 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_4 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_5 G hModel
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_6 G hModel
