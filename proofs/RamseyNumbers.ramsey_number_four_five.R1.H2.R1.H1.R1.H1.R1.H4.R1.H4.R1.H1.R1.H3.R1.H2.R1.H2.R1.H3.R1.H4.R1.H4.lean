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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 179104) = true := by decide
private def ptags_0 : List Nat := [0x5a471000564710005e27101802738b, 0x5e6710005a67100056671000526710, 0x564810005e2810005a871000568710, 0x5a68100056681000526810005a4810, 0x5e2910005a881000568810005e6810, 0x5a691000566910005a491000564910, 0x569310005a891000568910005e6910, 0x5a461800564618005e2618005a9310, 0x568618005e6618005a661800566618, 0x5a481800564818005e2818005a8618, 0x5e6818005a68180056681800526818, 0x564918005e2918005a881800568818, 0x5a69180056691800526918005a4918, 0x569318005a891800568918005e6918, 0x5a452000564520005e2520005a9318, 0x5e6520005a65200056652000526520, 0x564720005e2720005a852000568520, 0x5e6720005a672000566720005a4720, 0x564920005e2920005a872000568720, 0x5a69200056692000526920005a4920, 0x569320005a892000568920005e6920, 0x5a462800564628005e2628005a9320, 0x568628005e6628005a662800566628, 0x5a482800564828005e2828005a8628, 0x5e6828005a68280056682800526828, 0x5a932800569328005a882800568828, 0x526730005a473000564730005e2730, 0x568730005e6730005a673000566730, 0x569338005a933000569330005a8730, 0x569348005a934000569340005a9338, 0xa1062010990620108906201005a9348, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010a14620109946201, 0xac462010a44620109c462010b946201, 0xbd462010bd062010bc862010b446201, 0xa18820109988201091882010bd86201, 0xa4482010b9882010b1882010a988201, 0xbd882010bd482010bd0820109c88201, 0xb44a2010ac4a2010a44a20109c4a201, 0xbd8a2010bd4a2010b54a2010bd0a201, 0xb44c2010ac4c2010a44c20109c4c201, 0x9ca22010bd8c2010bd0c20109c8c201, 0xbdaa2010bd242010b5622010a4a2201, 0xbd483010bd083010bc8830109c88301, 0xa1ca301099ca301091ca3010bd88301, 0x9c4a3010b9ca3010b1ca3010a9ca301, 0xb54a3010bd0a3010bc8a3010a48a301, 0xb44e3010ac4e3010bd8a3010bd4a301, 0xbd0e3010bc8e3010a48e30109c8e301, 0x9ca23010bd8e3010bd4e3010b54e301, 0xbdaa3010bd243010b5623010a4a2301, 0xaa0c4010a20c40109a0c4010920c401, 0xbc8c40109c8c4010ba0c4010b20c401, 0xbd8c4010bd4c4010b54c4010bd0c401, 0xbd104010bc904010a49040109c90401, 0xbd244010bd904010bd504010b550401, 0xa24e50109a4e5010924e5010bdaa401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xbd4e5010b54e5010bd0e5010a48e501, 0xbc925010a49250109c925010bd8e501, 0xbd925010bd525010b5525010bd12501, 0xbd245010b5625010a4a250109ca2501, 0xa25060109a50601092506010bdaa501, 0x9c906010ba506010b2506010aa50601, 0xa49260109c926010b5506010a490601, 0xbd926010bd526010b5526010bd12601, 0xbd246010b5626010a4a260109ca2601, 0x9a507010925070108a507010bdaa601, 0xba507010b2507010aa507010a250701, 0xa49070109c907010b4507010ac50701, 0xbd907010bd507010b5507010bc90701, 0xbc927010a49270109c927010ac52701, 0xbd927010bd527010b5527010bd12701, 0xbd247010b5627010a4a270109ca2701, 0xbc928010a49280109c928010bdaa701, 0xb5628010a4a280109ca28010b552801, 0xa4a290109ca29010bdaa8010bd24801, 0x40bdaa9010bd249010b562901, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xc4000000b40000009c00000094, 0x14c0000013c0000012400000114, 0x554000003340000017400000164, 0x594000005740000056c00000564, 0x5d4000005bc000005a40000059c, 0x61c00000604000005ec000005e4, 0x7740000067c000006740000062c, 0xac400000abc00000ab400000994, 0xcd400000bb400000aec00000adc, 0xdd400000d0c00000cfc00000ce4]
private def c_0_0 : List Nat := [0x1d40f115603c0d12630dada0097cc6d6c859a06702608b2cfe854517a994da710ed8c35600c1f2963448ea3688a28001003c4c2c3795db0002c1cb2ed600b4c9ed40093494e969, 0x562801e06890542efa95ccddc581b56d48a75f9a40a004eb9dd85725b412c41ad800381d5656800113fa14bd4cad202b738218140a00b6a2d880502802db29031d15911080de276d, 0x57ac17a41b6800723489bf840227d4051e1538cd66f11259395f6c0056c63130202a315b0043e56040dc4eb600a6265160008d69160f004be62b3408440a26a2ae0f45ead2ad0f6c, 0xb6d21f52ba4881a2fe5214e94af21a900131028b0720f45ce2733a9dcbcbc8505aa16e2b455b2db0f7d4addc0310069cad17f15ca70d6d1a48b27b600072bb1585463359bcb4962a, 0x2bd6242450025f314501458391583d165e4282d50a4439f2714618db626fe5508009018c1c40a007d4ac40d17f14e8c0098814583907cbd165e4282d50b715a2ab6aab61ea8d47, 0x4490abeda258f1e03026cde9000a343c060493d2400a455522900021d1a1efaa40128eda9391290007d4ae8e1f293f690003ea443f470005861469a92e8c000b0c26f46004e0f4a4, 0x13234fe85039798f4d21d380a0098d210211ad2ad660597a2570100397a26b64e85830fa77161a2421e369700002cbe622c660a870cb07a2cbcbb5ba157c0b542294843af522927e, 0x958dc367c5d8f47a005baf87e63342c5a2f821920b1257d0102d13a48007039665200067343e57000a282c4c85468025f31a42042205a2d304c5e428140131a420422b302cbd48b8, 0x491f84a5880db00131029910a113dcbd1aa85c3e149491ed28090f8c1d583259fd028342add0e88208307caebda48002a30261f6b60089b98c74a00016626497a35488508aa29216, 0x619d62ec1165c400d08bc3d270c08970e4a5b81c22415ad9f582241632ee0008bc3d6918149dd832daddc0007631460eab3160a9616f00178c94c4d271321db70026205322e1f03f, 0x52890167d4a05497350580108a01584582b35298ab712b800077258bdbda057b85c8e45967acc582957dbc00d087c24d328b8dca5b123b9c203720056c60a53e8443896b90023328, 0x3221422b85dd20f72f46db13894004c40a645c2ed0a117c1ee936c7ca10c43e6815d9b01058952410000ec792f9895df50126970e4e680116dd187a1d49471385bdfd7005041049d, 0x80025f31029911ab808098588608d693a050001662645c4bd1aa4428457748080f50c949cce820009dcf27a94004c40a644284570bba41ee5e8d54269283da501015181e8026205, 0x200c3017914f400080301e533d005147a8252aa913019e4401075034a60200528642ef19b8de780052c45d4370444032179bc04009dad29400a8548f51a000e075543d005311a5e, 0x3c48a7a000b0c2453d003aa632fa2a00bc05528f602a9414f4708880802632fa2a00bc05433214a3d54a0a033d4452655100b0c01007913a8e8ea00294301978cdc6d49004f62f10, 0xa2c0550ea401780ab464828133d655b254160ac8a7a001a8d1e3223c5b000381cb2a940098cbc4d4580aa1d4802f01554881c21d68c9054f4e910198d5e3373cd2400059ecae5479, 0x64a240b371abee202249418e46d67db244558c3648b0100054352b80802632f13515005e02baa02a8a4d290eb464cf41289b60d468f19b9e1d400954402a313ac8ad800a4cc65e26, 0x23b6602004c2812c42b60000b0f7d4ae54203c24a444523b6692001b8c6573d004c65e26a2a2554802f3a970050e20694c9808d0632a80802632f13515541c54405005e752e1034a, 0xa8c1116f000166f359112ce8e18c1108cd9a48000afb953699f5b2e9ca0d3d004c65e26a2a00bcea5c1e80aaa44c0552871ca1990b3034f692159bcd6444b3ac62d8197d9b92445, 0x2f3a9707a02ca9f710b7a05514a118590ec9b85cae6e69e90950000202a3173004de6a4ba49b9b172005142a30445c00005884aa02ea98cbc4d453d0f40ea94385a94e6644f48549, 0x54001510198cbc4d4543061cc3d40179d4b8599ea6f35a486496424b2a001319789a7ac8541e2e12bb7801510198cbc4d4a1ab267b2b3c9e26f3d0005ae1379e80203319789a8a80, 0x219fe020098cbc208d522a00b3d0b4aa92000c4de6a19259fe7a0098cbc20a473525d4426d404003c7abd8d0ea004be6226a2aa11aa800406632f13515005e752e27a8659dbc0ea8, 0xa4271f87c2e9092501000f534a4882ce7a684e5bc0131978407a9a522a00b01039d53911a4becdc9275109b501001e66f350c92cff49004c65e101ea69494da72a203495501a5208, 0x2ccf40131978411aa802c067b2a7dc402b6fba1f46c3065c04004c2936ae80088bf0d96f00406632f080f534173c26df92b2e24498416d4f40131978407a9a522a00b01885be7b49, 0xb5cdcd73004051731978411af74d9a02a9a7280c1318b7802632f2f405161002ca9f7102dcf6df0d2c9b5cb3d00234b46e4e3982d6f00015f710b7caa028b98cbc208d0add13691, 0xa6d3a9f5080dcd4351a954ea955ab23c0b009ec3e575927561b5579e8027b319797a028b2ddce1efa959e0f37486964d4e5b9800b46b735d0010145cc65e1046dbcce594d434b49c, 0x2533c16001d82da03c97cc61f1826b98ea71ab45e4b0d85978c46959adc580b00531349c05558003b05a45a03c97cc56ce626cac6e79414a8396e312ed022c0e002632f08234bca4, 0x66b69b2542ab8486488bc409c5188bf1e2b859d2197470a80de7272e1c5accf004c65e1046a90bd4da753ea10145dcd1ea120546a553aa5567b6f338f9c20b2ab6838000e116300b, 0xe2e1f00b1fbe4160080d215e489ec40684d0b1fa7a00244416651a44dd975b9e80102b30440400b72a155c24888138a2f15c2ce90cbadcdc68163f35800a80e2de632f082354805, 0x22c8aa20001911227d10d3c00b742aee907b04442a0196b0019ea80e2dd0b31978411a056b4f5700ba7b849110a81441600789e0f337a8000983ea7b962e46a7800983e223969e00, 0x5c40690cbada92e4310b1faa40098cbc208d67aa038855b81416d65c40690cbadb3a2f10a7b96a31d57b84831d0023548438ec9e6e041a1fa3a0046a90864b8ecd4061655474004d, 0x27014001c91114086b492a00003221a9221c002a038b742cc65e1046a900acf05b597101a432eb71da91366f3525abc84e63a916300b0001416ce540716f1d37cc65e1046b3d0ad6, 0xc85d592b000d46833664740145a6572ba106d348d21e2b2de30003d5759e436d000f5680812e28cf004e2967a3d0000b2e3b1de600b004c65e0508234170f7d4ae54783caa1b4d9, 0x9b12e3b2b46d14282f3fcac001c95cbc8a04494ac007a7f4da684b734a64e66778f1c2926c0ec26695aa0ab90b510925e0035b9a2658333be56008ecacf64f283863a000c4ae5600, 0x46bfa2615ad915554ba601ea54b0011cdc8fa9001c6c1308b052bba6000bc6471a2c0f4b000161efa95caa5e763bcc0208d0e468d738958008a04494e001313b1de652f001e8f134, 0x374ba564c23914f6139449a1a4310b48fa100aa36a6008bb38ea6f9404c012b26015c2d14904e988d55d76d0100a00a2802001ea575b9c5c64c43a6002564c02cbcec7798374204d, 0x469b42a9101002526d48b402a1246aaed0100a45028003d1309b1373199d43c7c17874d23795a535c36a352215a980297107dcb8dc750111c8b5309ca00e0853808007aa5c40eafb, 0xa000a24890ca4e921001ea564c02d2ea6e121ca4286d97340ec14004ac0a4da9c4e5c77a9802bb27469b42a91a5800ec776ec4c9aab001ea564c02d2e5cfb8800aa6e10a10ebb27, 0x1e89b1373199d5501d52c004c55b39c24d89b98ccea1e0fdf0b32f0cda47d2b05eb8a1908000b2b262ae5c023c0519d217093626e6333a878e47c1d0bd2993b48d35c5085c1097, 0x131572967a342b5b0e53d5491642cc2c7289b9a490c85198a25b0f3599e003d016564c558522f2e014019d2128d2ea6439239d168b001e8744059a2c68183f22c015d93a343953, 0x3821588b003848e33581f46a17a923e106f45800052b26015572e0a45d16cf7093626e6333a878f82f348b6b31988d6014001e99e43aed3abd2746d36b74f1d32166b8afd4096cf, 0x671ac912856000292b2602c0b2f3b1dc20dd469348a157f2ad555203aac0014014ac9805709348a8b8baacec779822c0002959322f2f082342b5b3eb0466ab00384ea479422cf617, 0x88116700435aa8fd0001888e6e5892ce18650916d05509e144f64c001e8eaac9c4a24c4326000f5379a92c280005cac98020a22d56da46856b67d550cc08c13aab29802001d4dd00, 0x8dacf6c1232ac008d01014284c979d8ef120e1342cdd551f88831b5b040c463d930007a010511a4c458702caa01c5ce9289310c980087be8381c001ea532721a2c008d010149917, 0x32ce1c27e371cc443b862cdf05b75000ec7796ae40002058149ae13f26062ab2239624651db3d72df172ac00ac7c1799e007abd8ceac00009643b72aae2e7403119847b1caac012f, 0x3a2e6432b730f0cce9958008f5267418db2b0044dfd52908000a025cc5dcb1291194eae91db8426130045c2647098019c136b9c8af0c098000a02262a956b94680d50e58948aa300, 0x16cd9de3b70ac0a0451ab15d47b2f0654a120034a62db1d935bd2c7d1d8af2a489406812671ed041917276385b37acdd40055130040555ae5d5170981a56e1491f88cce3d8895600, 0x709b4e43c59c31f05b32800244c468080b0f7d07008a872c4a53273b19654790c3bc765770b5ca03c34b38f6b685888380026234040b02aa9570f7d07150e5891d82465952093479, 0x70154a8e109000040546930241c0b2e4cb17099d250a8709199c6f6c1ccdd0c89b98cc587480800749581e26e6330f1d2a8000140412468702cb926011512289b9a00032219a9e91, 0x4d9793ef908960f6ee1987000105506ca47c1b8d910cc1313000122791a66e3259907cf07c96038007d43c0a130e1da24fd3504c012a6c9e425362887000059bae5b212951442600, 0x9b068a67c1b8d912cc1307000763bcc020a432cd096e009129c86121271085e7ca80ae11771ec6865001e0a7337012cca003b1de60105200cd4918107099349b12dc049721848283, 0x6d849b21c4684c0a2c132b4f77008839729d0b5b01c008c190bc804c898227f0e000261c95364f0129b144260009bea1e05979dc38fe899ac38003b1de60100e468086b5524a0465, 0x55058091314800171846808261501c48520005c611a0209b340a126c9dc1cae1485972fe18081980e001e817180136c24d90e0380a7f089ec52bb5723426aab6a1114290002e3002, 0x104d48aa0aae65e2c132b5123154000f429029de5e0e05c611a020985973137f1948771b82904ca4001e81c0b8c234041366d1840cc520024b263a99400053b9d81718468082629, 0x352a9221623052204f14800f40e05c611a0209814ec29522a82b123b90e4b263a01400053b02e308d0104d48aa0abf624b9149de50093824092dd2515550c3638c4ee000282e308d, 0x144dcc600580004b2710a0631302800171801008000207015b2138b92250753a22c040005c6004056c8391a13668a5166b0224954470ac40285009800171801015b20e4684d9a03, 0x608d1b000540a4d477522ae24745cb06202b66800623460ae400130aaac00a4610dc5d11540000428520000413061dc000e551a80002301200013010345200072342600b1c601c00, 0x93001a45f99378503b702b8a8ad118ad9d22001ea751d001ea7318003219239878001c9c85800f31d9b40001283a1d652fa001e9b28b329d487286c800f5693a10e50d900335491e, 0x6b8002616668000a0b14920d47754335b0d97d1d24f12804cdaeeb54000524885a921f188ea527d261332c6f366bb5c00292442d491817c755ccb9d8ec5c696bac1f8246b8000522, 0x75c696a7795cb21f188ea52773e34b484cae658f06e2d973f04a2d0004c0492688365c000726e58000109e56006cb5d82318f360f32a001ea6d3425b6000348847862cdb59aa6477, 0x729d2506f83cf296003ccce1a73864e96c371032d922f9e000b05a774e80113369ca52903794d26e168820a87b110858b390014ca4e197800e47336436506f36001172916bac000b, 0x1bb093c79818825c9e0014dc07c1e06d3d0b7c9de65302f27800020983a961b5503034fd891b696000704c046c484be96aa063f6246da5800260236240a72e374bc1a169cb89fa5f, 0x550325b121411964e13011dcd5400008260e9b8362675239940f2870a84d2466ab944a3e57a046b5400008260ea6548180d5554c01137f1baa4002a951c351003f6246da60023f4b, 0x1c9dc0cab72444f681a654cc2fb308000412a993dc25023c4dcc281e2caa600098380553283848d1272830beaa7105aa600a8d4ea9530000aa8fe970a08eb273182a8000104c1d54, 0x17a00bd6c528b4000e4020000a80282c5a616bb054e313cc785a00608c63d368fc013cfd38410401f9720ca0093dc44321834a9d4e000728a22003bcad069e001d13c3166b08d437, 0x1e9166521ca0ea5191c81ce1527900fab31990000783c851b400b1b694e000117cc200b501550eb058b4c3288e35d82314f47a41303cc0268fd38410401f9720ca0093d864307f, 0x53902d243941d11aaa06859d7137f1f4147124a418c0001234800c0ac4880003d0091a404599487283aaa81a1605051fc7838a89d688630794d050c8d4f640001e82c14a30cd82eb, 0xaa894c000183224a2001e9b31092b68804328944007a904d09651001e804a746b68816921ca0e8c60605412fd0a1c02ca2482e4fc892531c3ca628c148000288d4f61928800f402, 0x25a35ce3a632a9380c01a89161a372692468213b920603940938003d0094eb96c36a664b738e91a0d0222e48033686d36914d2b0825f48408e6c6000091aa6550342c0489ae40002, 0x20a48007a0129d1a515cb61b5337dc40969c219bdfe920681117138b00cda9183930a2003d009386f53ae5b0da9992d1aaa01a89161a3724a110d299c92092001e804a75cb61b533, 0x9e1be527422119c053293f58c375887846885689d220043b105ec60044d252937a4c10c639240a6e168950f62210b15240048c360e73292418c0036a4546447014a0e6f73959349b, 0x421d45128611bc72933d8202a00883eca292a5a48000e0104ca2915500d441a97b81207c398d86f3862a48000228a341a04899e436fb8824418038d24400029cae6267999a4922a3, 0x30109dcf82d9b00013010381aaa06340e41286420aaad0f8a1608917954000e10ac05f4a43954000e09808d8aa06530349029385a0550ace5fc6e0a8001c13012a8194c0ab88c0e6, 0x1a8c998cb141b0000e09808a2fb8824aa40d5505406a253068aae694980deee2d1a21a822c8d96a55000382602a90342aaa534cd441a374e25ce009148aa6c420a15cad119540002, 0x441a4b61e5b96c000e098081aaa0628a98fd493c90859112cd240001180b4e8490002602071e8f2789bcd5fd2e06aa818a2a61b182b314211122f1fd24f66c00008f079833fa6e21, 0x1e4f137608d464cb48800260207154f091512a8d8000983804553c9e26f353624a27529683154913296ce627608d464cb2d8001c88660bce600098081c0c3988982b31009e190a, 0x6c4e5a752381ce6c2588c85e86190001c132a96d9c6c30138a2123c9e26f353f21112471f8f05ec7711fe7a920004c04793c4de6a9139cb41a7e420fcc0e83000026020609ce673, 0x27000f2618f52e068f2b919a03200046b40f135150e2800144aa783c96d9c4e360c84f541380026023c9e12228968304e7d4197c7ce8138000413071b0b6ce2a9e4f1379a944c092, 0x30c7a00fd2b9c2082d000156d1f72334fc4d2138016000282d512a169864d1a98138aa318f9d23d007e95ce104028021e263fb0d974880b04ce74721540126138dc503218c3d9626, 0x679085a0089814c31a994c05a273c870aa328f0f40c114b25d4a41168001c3d1e8019a7e29935c0550002ce82d16800c205b50b59a6a272ac4cfd6395ce10c851a45a00072249c00, 0x4310c00d928920c6e819000f443168000ab6b50b45248351f89cb2712b0eeab8c3f63b3b4a4fa7f40a09366b3717b318e1f34b4a18cf2e07c00055b44c5ae2669a8fc7726cca60e0, 0x1399b1e0c10e942c5d9b000774f20d822a300003e055b5a8a2d9168c98f1c16305669e341926026218454a5b000156d6a0f945b22d638ca382c5999cc4649809886115287c000e, 0x17a4800279822598b119941face10a2400261a93a6ccd44800b61f02ad8c1329821838b316521768a430000ab63444cb61f321b10c2c13306609e43000c8683fac576111fd20f686, 0x69471bf3234940ee9e51b3906c110a18000e51a8c00868844cb61f02ad924c159a78d13053099623f6b1ecbc3d4d248000e4d268004e218614c0013a24ee9e3520d9a389a4d996c9, 0x3a316352b3bac9906a66cd26c2f58ab8780b0021a265b0f814167462c69cb2b1c1dc66cb649a99b339b0bc3e004344cb6055b1e4ab4b7140cb12e1e14dc0550044cb61fb521a2092, 0x3baad494c891f80c474782c016a02ad8b60b14920d47e27388eeab8c44a3a1f3419884e87ab700c9440cf8aa2602802908a2a801ecf89da50ad3e691783e002d8156d1343154161f, 0x4f4b4f20005814cab2713a1f4757493462fe10176150c3493400fa029949b2e3f1b8ba0739a3cd3516a934000e509cc00427016c9b2d9acdce64d0004eb65b000145248352c9c4e8, 0x13416053ca4922c14081cd4775581a24060043c16051cb08ead771bf922352c088e3058487922003fb0d97011ca4800317f080f286a9089667900049a686000f0f2e13c800765b, 0x160a15f512123e5c22490000b1f3ab5dfc2038c10e20030a7922003c8189a0b02acd02fa3a8f40e088fa5930530ad4478fe698802a0026815249160a05f43d038212c98a88f15a79, 0x2994ee61489a9072c1c32d92c28c1d4151d719f128351992a7cf36f978f2000a9dcc22a418540132980b03855a42ec2a002682c0c790a8e52332981c44e92160717606000e66530, 0x20369b00b00014ca0605acd02fa1e81c107e272592718211a63a9a9d81800062682c0a15139e665304c0e112a1883eceb4c8f8c0160065b244ca1004c9123396a2400cc650993000, 0x3baae65300a4481864134a8d80c000094e8d0a05862aa3f31c1809253f5207006000d00a6690134147f0e9565b2d3e1067d2c0f9a640001e8743a001e82746200000cd97182c0c00, 0x1e82aa24a47cb8fc221900168e41c89c2a15000300c680299452485907d481427058011d8c050000602994a2d9168c818c1618b264623003000d905c780a6516ca06451031a0806a, 0x391060000300c68029942ae90f9d4641426d28b677051a82a000721cb6000a8c88015001d4804d20002653016136204d000986a80a81789a003b984d483050e104400052104af, 0x1e8fcf72e70d44b4af04ac44a7394354d20900014ea0a3502624ab27c7812003da047e3f00506843ca1cba8858438010043640f4d932981793a1113b91e2750cc40f2003bcacc06c, 0x6dba876e1048000a65031a018160a9e4281f04b05f4755a3908c471e2b40c0097384b45884a18d23b49820f6465ab946c4600014ca0c031a02c153c8503e91994c04c87a04fd289a, 0x1c09c58bc0483000d2048301b316d8ec8ade8c9da2e4737b38120006024bf2299379083b06b811c4a2bb91fa5206801a4df708edb6e091150fcb106a543aa9a2d703c0c002d9cd22, 0xa4ed281e9f3484c1600269ee3d1d9ec24150001582c87d11c287b1e821347f49cec3c0d002c80c05328306556200a50839878341800068501a009da527ca10f3481a005a3907348, 0xa45282c0d0032d9216068000cd905b8cceb87b8e81600590180a6506145b22d60ca18640148ad080c002c80c053283182c806be8ea1470b904e159da502c699f2b9a41c1dbe41800, 0x86054000c030a54884068000a650602c1ac1643e828150b4ed287f34cfa02d25c178180006b04180602bde166703a042a000602d6406029941a807bc2cc229984c84ca1a4034000d, 0x3801f2f8308ee88d02b87400675c27a65302f054000c03014cad97d0542c431e81c10844b24d495137b38d8a0994c03807003e9b20c02994fe083d90ea2470a2be5cb19d8804a69, 0x409ec5a371f4b56036038001a067bab0c33099016ad6e7209c40000681d00067bab0c3309909816673face02fa0e8000eb3060180a650a9e4293b4a4fa7f40a0d0a861d1d158bcd2, 0xe880161c57d4482ce58340421d0001d000d033dd5861984c84d485da14166757876a24108ac1a0ce10874000e4c874000d03014ca07403dd5861994c04c1d4d558403d942d1c8be, 0x579048c000307df21d038300a653ba46566c3ebe016410b2be9020000740e0c0299474203ba453d2b361f42816a407d5e410f8003a0d994c0bc200001c1a06403dd5861994c04d48, 0x5a2edf040238001a20984c83e0702a6072345a2edf0401a0000e0d104c264981c8183ef90e8300a65059182c2c3009c8e711a12a5a340004ee04a0009c0b107d9d6991f5591c00b0, 0x478a00a002382c0e341c03441320e8300a650b0b0b627188c0151f028019a30968c0000706882642c13814ca47058742c0c03210627118800946a271dc632d188000e341c07c1a05, 0xa42bea20a058319c8f1402800211140818004222816005a91814000980c06000104d44070004c0804000140c06000397206000181a070fbe44132980d07047058155f5120b4042ce, 0x99074ea1f190281400028180e516c36834e341191701f000140c6a3bcc26407a432d88b4051445ad81402db41a069f02a5271b7642530e8001d4d06800f54e058000a6a3bcc26403, 0x52196104f4ac8c100001690af0544d971a994c0061d20b842053080000ce16851c85040817020000282a3403984ca90afa88410655062499c1d0004136f92f0400005a4010d477, 0x45b6006da354cc361d411f03e914f189dc0a0014e65306e904992c799783e003d12c3a000544e90cb5784168820ec683e10000140c0324b85a147299c2081f00018ee91353bc361d, 0x182820391c52908b50a121593b7c3bc3c3a13b485810000140c293501d041a9a4d85ec92729020000301690cb050a5486a423300e4819bb8d0637789c14000281a90cb0544c2051, 0x149a80677421f89c48331a084dc7a8982d15100000a060f840526a03945b02b0d210fc7c21068000503040526a018e470843f314906821115dce00d87c00066d360360002818526a, 0x649b02b321609e6c3577441f62311032047236c316a5706000200a0a0684e2c694c8461e3b8a947099da0caeac0f8000d349b0bc340003028201f0d081482b6489e6936178400005, 0x1520cc2627702800100507d014a649b265302f03168f826900e91a060000c05050403f4a649b2642c400319415270116d1a44bb9f6231088204d42c0300013a78800006400401439, 0x2d9a80e030bc6a6679085b1b01d1b39d7e2d080000a0a0310c0e1764200186c01c68f215772ce605e088204efb761ba04722bc1020000532052a42703000060504018510d8b26477, 0x8d06006170f8444f107d9d0106d723b6045d9d41010001ea5d3ea54b1043e00028280c102183009130c4cd00c8364c0bc3d2db603a3773b005a1700014140640320d80c98178863d, 0xe850753b738785aff0b89ac1620c060007ab0860000eaf05c00060dccc3aee780e958f67b9a02000040501800053201008001b0180899020000a02819906c064c086802f0400913, 0xb307c001a0f880427730cb03400994c04c21002b1eaf67b9a04000028184e293542c0e48319e1dc1f00040301f14922161800018201b998741a0b16c504d303b986581f000183733, 0x104b0c21800014180a0a4c8ee6a02471229e95840408c5834a77011f1582a626b0540006693fc361d9985800080a05000140c0682d3b0bd9c3d5f0fb4aca2607050000eb2038007a, 0x7c12012f9048005220859202a000283010140b4c8ee6a024702acb0c4ec34ba30a0cd217af879beae1081000145d18478f9108000cd80e8d9e61e000e834d20d000193b2b0680077]
private def c_0_1 : List Nat := [0x2828015ba1602b83db58220200014180a030202816020a4d47701c6c2b3b0d1a50a090bc5602516c042be015c07508bb7a0dc02000100402000a0141404149a8ee038d9fe02b8, 0x5d8a4906a423e4ee07520b8082d570ed60d01b091f804000281014028a56e8580ae1f04842290d4037c85e4f5f022b88a3b7081000140501852b742c0570f82421176d80e8dde804, 0x480014140281804b742c0570f85d84808f91e4b9c2b12d1604a4481c11ca78020001414028196e8580ae1f061022ec76e1583408a3c1215e26b6820dc08000501428b742c0570f8, 0x400018020082276942f03a7d0eb2d9c3e040005014b742c040402002e1f00204984083e6800800140501812040dadd0b015c3e0ae5981810000a03050081b99add0b015c2ed7a1e, 0xa185a057092cd0216819ca19043789d38113f848001400818367f088644f360b000040102985a05732164a2fb43339c250228f1cc12000104010000201330070000818048000815, 0x289ec180b000280414008180a1230acd023d0b030a23a078342a9a059045a904e1720702359744ab605800280c010047a121d984fee0089044e9a72250bc499f4541800050180a01, 0x6029020d000080204040281207321a0a2274d3907a753d8fe20e127830000c0281c0e0005811ee090000c10098d020000c0280c060005812580c00040160b0002802020902cc83e, 0x1b004000305ad4060001019b00200010020d0a03c0200011440800070080210050200a0902071f66e9703084e00100027380600018044d010000d1e830000c052cc1400068582000, 0x8080e03]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 480904 179104 autsM_0 autsA_0 autsB_0 specs_0 [] 9 9 511 63 617 37 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 179104 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 703392) = true := by decide
private def ptags_1 : List Nat := [0x5e27101800f38b1c00f28b0c00f28b, 0x5a671000566710005a471000564710, 0x5ea710005a871000568710005e6710, 0x566810005a481000564810005e2810, 0x5ea810005a881000568810005a6810, 0x5a691000566910005a491000564910, 0x5ea910005a891000568910005e6910, 0x5e2618005eb310005a931000569310, 0x5a661800526618005a461800564618, 0x5ea618005a861800568618005e6618, 0x526818005a481800564818005e2818, 0x5a881800568818005e6818005a6818, 0x5a491800564918005e2918005ea818, 0x5e6918005a69180056691800526918, 0x569318005ea918005a891800568918, 0x564520005e2520005eb318005a9318, 0x5a852000568520005a6520005a4520, 0x5a472000564720005e2720005ea520, 0x5a872000568720005a672000526720, 0x5a492000564920005e2920005ea720, 0x568920005e6920005a692000526920, 0x5a932000569320005ea920005a8920, 0x5a462800564628005e2628005eb320, 0x5a862800568628005a662800566628, 0x5a482800564828005e2828005ea628, 0x5e6828005a68280056682800526828, 0x569328005ea828005a882800568828, 0x564730005e2730005eb328005a9328, 0x5a67300056673000526730005a4730, 0x5ea730005a873000568730005e6730, 0x569338005eb330005a933000569330, 0x5a934000569340005eb338005a9338, 0x5eb348005a934800569348005eb340, 0xa9062010a1062010990620108906201, 0x9946201089462010b9062010b106201, 0xb9462010b1462010a9462010a146201, 0xb4462010ac462010a44620109c46201, 0x89882010bd862010b5462010bc86201, 0xb1882010a9882010a18820109988201, 0x9c4a2010bd082010ac482010b988201, 0xbd0a2010b44a2010ac4a2010a44a201, 0xac4c2010a44c20109c4c2010bd8a201, 0x9ca22010bd8c2010bd0c2010b44c201, 0xbc8830109c883010b5622010a4a2201, 0x91ca3010bd883010b5483010bd08301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd8a3010bd0a3010bc8a3010b9ca301, 0xa48e30109c8e3010ac4e3010a44e301, 0x9ca23010bd8e3010b54e3010bc8e301, 0x920c4010bd243010b5623010a4a2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbc8c4010a48c40109c8c4010ba0c401, 0xa49040109c904010bd8c4010bd0c401, 0x9ca24010bd904010b5504010bc90401, 0xa24e50109a4e5010924e5010bd24401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xbd8e5010b54e5010bd0e5010a48e501, 0xbc925010a49250109c9250109c52501, 0x9ca25010bd925010b5525010bd12501, 0x92506010bd245010b5625010a4a2501, 0xb2506010aa506010a25060109a50601, 0xbd106010a49060109c906010ba50601, 0xbc926010a49260109c926010b550601, 0xa4a260109ca26010bd926010b552601, 0x9a50701092507010bd246010b562601, 0xba507010b2507010aa507010a250701, 0x9c907010b4507010ac5070109450701, 0xb5507010bd107010bc907010a490701, 0xa49270109c927010b4527010bd90701, 0xbd927010b5527010bd127010bc92701, 0xbd247010b5627010a4a270109ca2701, 0xb5528010bc928010a49280109c92801, 0xb5628010a4a280109ca28010bd92801, 0xb5629010a4a290109ca29010bd24801, 0x240000000c000000040bd24901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xb4000000a40000009c00000094, 0xe4000000cc000000c4000000bc, 0x1240000011c00000114000000f4, 0x1640000014c0000013c00000134, 0x1a4000001940000017c00000174, 0x1dc000001d4000001c4000001ac, 0x5540000033400000204000001f4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5fc000005ec000005dc000005d4, 0x6740000062c0000061c0000060c, 0x6bc0000069c000006840000067c, 0x89c0000089400000774000006c4, 0x8ec000008dc000008c4000008a4, 0xab400000994000009140000090c, 0xbd400000bc400000bb400000abc, 0xc2c00000c1c00000c0400000bec, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xe7c00000e6c00000e6400000e5c, 0xefc00000ef4]
private def c_1_0 : List Nat := [0x1eb198800c92b15a00562b43a1e572b0017ec8e48013ec86440172c7e400150b36331d8b5ce3c012a95cb25b8dc7000b4621fb371a009559adf72bf0108d8b45630002919081eb8b, 0x283a0cc5000181e1683a54016fb90341a00624aaa166bf6341a95100c9ea0d0031696955c8112a0062d2d882906a541a009f4fe834fa859adf72bf50e9544a4d1a8ec5003118a3c, 0x4564c00ac570181ea2a0d2e9e00763b4d94b00100c7279fb2d10b93089a054100100c72765a204d10811e27e002d98c80cb938024d279fa0a51260049a4e839f8012aae0ab152a00, 0x2b00a0e6286942a7cb3b96e60144072c00a5900becbcb0001aac4ac99892a63d3c0a0e62e4e5239412de964093e5596fa3dd3c01297e6524eb76e8e72a000291ce09bca0009c1c, 0x4726c4d970065d58956e87108ae7d0181e7a71b308398002b328dd0e2b80c0f7197082cccb8024cc45d3a06596000355895933129e291962deb0894e595ca2540181f4b319e2214f, 0x410e538b738901f4cb3dcfc00c50e65c00ac570181f1b9f91f2e9b3c4fc000d562564cc4954ae592dc6e2f2cc75ca40df95cb900c72765c084c88628733000562572b97816600a47, 0x7c921778bbdd9454b31cfc000d625a2ceac954ae580507492140f9953e612e850014664763b4db4f00035589593312552b9653e5b8dcc62f2cb94831e7e05073172f1b94e540c48, 0x3dde5941cb77320020221365b133df300006ab958c45152c80884d96de0166f41f2b9792bdc522663e5c006a09a872e009148d01950003558c4952564d3fb45cecf74bac295c06, 0x400bf322689461d23983650f102890025512190ee5112002e566462744a24004dbcc9e398eca5099900312552b964fc1aac5701b2f2dc6c9452c75d6611d991326c8edd278e63d98, 0xcae37306a0b499e196c5e518eb98d8c08cbc59904d4009fe5730c4954ae580d562b80d9796e35bc6a77c491c88201a8013fcae601aae09ab00cde3523460c4954ae599796e35de41, 0x20b30b99700035892a95cb142a496852224637b3624009f83558c4954ae58ae0365e5b2e981aa0e16933c3291b884cb1b98c5e598e2f47220806a00312552b964fc1aac5701b2f2d, 0x24270e2f00ac19ba12359a5aea11fe58000d561a80b3f89018909c449c5e01583374247f34bd9487a121d03e144d4110cd72894dd31200035591b8804a246971b742af0cbe5a2400, 0x35586a02b1254b95e10512b30311a36b30003558c49504a0c150d49a539319658000d561a80b3f6244b2d10091fe458e509a5c6dd36855411d0bc48011206ab0d4059fb125406, 0x73100b6cbcc8020cdd0a1ad211200035586a02cfe248059e602b1d4121252b300419ba69cc000d40d560172d3f89655892a95cb1428d96e3860ef59e2e4c1583376502f2014164b3, 0x2a2655eca11cfc005b7d3f0f6b300209912591b523a622a205decb2d988000d563127e6a02ace4b2314b1e24157847b321a1ca0942b78ee3902ef2016d966a003c072825bc74d881, 0x984cb34009331254b0639388d29618eb320006ab1893f62c964629894fc0126624aa7f29c98ca7e00931a81aac624aa572c0d209428d968e56e620742b1d8b77a9161930facd9659, 0x311a373f001a9600d563125415570182d1b232e6318e4213944e537394006a06ab1893f5701a379a83c5c1f9592b523c292a31d10399f8024c0d624aa572ccc8ca521b50cb65d8b, 0xcda541f2683e6aa50ba8cb71d8b5cac18e4d4426c4c783840a7e0006ab00aae031a988c892c8ce0294dac18e5926abd863dcd800d40d56312553f4ac964629583960cdd891ad5cb9, 0x194a43683cd62c41247aa046304471f8d6df858001ac4954ae592d5429d445fcd0020f2606b1254b063e649d5285ca6a2831d63978c3369f9b70b001a81aac624aa572c9f8155c06, 0x94c225b51a9119b39ca7a8dae44cd8000c0f83b5cab9c0042e7e0d563124768bca561567bd2b840320303deb298841c6283471b0c6e6cd8027e6a06ab18805cdab92a0f0349a0f0b, 0x409b196e659cfc006acdac1892a931398f0b9f835580e62a0872b73639966cb219648aca57a40461f4ce74019b85835589572c9624e5004fcd40d56312552b9666c53254ac98658b, 0x7c6e0f997280336c7352c2160d5631254e55701a36465ce394445a5a2136262d98604e5001ab36b0624a9cb269f93a52e50066d8e6a5842e7ec4954989d9d92b522454410e63ab7, 0x92488c7180003558c495119bf182285936fc2dc60000d625a2cf2abcdeaf77c85ac27e4ecc801600d5631254468c05b333f00035892aa95f6a30b001a81aac85e6dcb234ac295c06, 0x954208cd56ca573929cd80230c4149a81aac194992a166aca0ac3b44664000d56019ca6a624aad173bcd9ee97abddd6f90bbc5deeca2a5e6440327ac61a0d92da6c865750abc262e, 0x8c0001aac03394d4c495461eab063e667e462730e4c300b41dea00639a9600d624aaa51ba8e39724d4426c4c783840b32008c035892a95cb053997ae6c415296d45ea003503558c4, 0xcb312552b964b552a751a84c10a0003558c4033d40b1b8c4fc650acdbd401187ab10530a916550324850024c160aca27e0006ab00cf502c6dca6a624a960c79f9189cc3930c02d07, 0x7aab9caac02e58d4c4954ae5820554ba610b935ff12950ae0314c89ee62678e77cd279379dce6300006b12558bbcccaf70bbe42c00ae51a84daa00faa95660550001af5573955805, 0x8ddc49ce994c7c1cc5410e56eb365964a8af4ca684623004a5911f38c4828821cc756e802dbe63e00562b80a950ab220cddcc16ce27f74bf538d34192a08e90045dfa717e802140d, 0x951a9caf5570172d0ab2c6160c7118fea36051a855552b11b7306fb1bb14015b205c3e4e4bc22523d1cabd6e5935acd9623004618e6a58035eaae72ab00b96624a974b9481183f70, 0x5a2e878bf06ab206ae078e629293ea122141248bdc6cacb9c9f4720023910405d0004703452c18ec15a03558c4950301d06c9ca504395bacc80cb57802331a3f1f6366a0003558c4, 0x4a1918af278e536266296d452d37b4402496e0040100811bd8a00118f17eb4833762e2f319f61aaf0022960c711b0568af5d0f17e09431c8fc720008e06b439419ba633900046c7, 0x4ac11526008327e158344a500e2849512d71800400236083558c4954ae5846451c8020c0ac1a240e66c94df96cc4b542090031254236091914b063ad01aac95cb15cba0b0f17e7e, 0x148ca42af0031254233511802b406ab2572c936271429668825b67a8da6a76aaa5aeaf6cac5b6b56eadd70123c54288b672000541d061e001ab0e23024002306ab1892a60b1cd446, 0x954ae58c70a8f182cd928832d9896a85a20000b10640d564aa572c5705960c166c864a2009cb5439a6380002c414c8b2a8192304000d57005883211ad1580f57c86483131a396000, 0x8d892a35118e4d181836f00156038eacd14da2e724b383eef74a7ddaea750008d892a35118e4d1008ca520d5640c1d064144c34b4101d54c1f4f951962859adcea000083558c4, 0x624a8d4465a03558ae4722174d92192d80dc1a95226c70b4a0ea00624a8466a230041b2b961c864d181ca4eaae5806dcacd104b734a1390001aac5703c02235a31053241898d1ce5, 0x7996cbe618130000720088d89268a8c93e003908d830e3a80002235a03558c4954ae586a231c8fcbf3a8313a203c0965b017fa98b81d772853e4365838210c390000223391f97e3e, 0xab1892a66a7452c10a5a2e7799259ef40fbbdd29f76bab1c002339470f8bf05005680d624aa572c100965aa77f9da02a12e301dc250008d7e7200ad01aac3636c71158437c2a6b, 0x14b6e081587039e6767c00c588d01801a225119ca380a3e005680d5631154a19fb00658b77421820e3249154001288ce51c050041aac624aa572c96d9d55689f8a46508688001b78, 0x620355823009ca38754f80d5ce50785a11077a2c016779429c762044334ac010027cea0d5600c78030008ce51c00ad01aac624aa572c3e02a32bf12b1da2aa970fe60df85cc87126, 0x5c8a6a166b96345200372b81e1683bd0fa0b3bb81346321c91438e14800022319421be29b92b81f24151ad1c25004aafd7fc4e170181c56130583118027c9306800022a19c180600, 0x6ca88d8c572211c6f139bb1b4b502e83cd95090c4e0000a211c276cb40862277af0b827002211cba27bbf304358b28c0275e09c00294ad42cd72bf62f1cb914800032ac44730e25, 0xbd83eeb7c920a91c63a5ddafb77bc0b0000101a39100d950a718ae4a83c2d883561ef02313da2e724b3dd0c777bad2eec0300005e80d954ae588e5789e5b2fa5cc575339acd04e00, 0x23340ea00974c0e400954ae59266d52e5b8ec5a41dee85c810d8ae730183307612306e04000041e2b4b1a8012a95cb2df528dabaa20696e38d58b5c8f00001955cad173bcabacf74, 0xcd64f369d4e0d40001c98583c3501008000080e4c2c954ae580431aea0d109acd2669396cbe6204004aa572c931caa1515754c0d54ab562b35baed7abe758ac71087d89a4c006f, 0x884d00d356d4da713a10e5df2bc11010000101c98598f5703c78041541a206a030100126164aa572c6d1aa693349cb65f3135001b52a95cb24c9339572a151add4eb354ac5592600, 0xc6a7c060000ae4de9610be4445c5e27c00c57e211f4793d3e52c00008367ca810c01fe79498027c3e1da46521e1ca48d4000080e4d2a95cb0583cc7ab81e045123a5b8e390ab1733, 0x23335b2812bb4d600000cd66d38578025aa85116e96ac0048e447f550000703934424806574fb1e9f002213621020000203024f90a8ba05081aaea18a81f448344248066d1a92745, 0x553c20726954af212c572b00cb45a0020f1b93642552b9662d68bc379199a818ea0e3ce794e6108b400445738d35a89780000bc009039ecf276af9a4cce4a2202c222b935ad0006f, 0xce61191e1a86400dd71a10dae65e002793b5a00002037801207264faa9693e42a2e814206a4d5d8da181a891ba351e934aa653578b0a72fd3e00cb901c6bf0044572315e000069f, 0xa4d2a994da72d080dd719a882b937919a4bc001c4b8225c2d00001780124d2a95e4258ac0ca88814b1a8024d8b954ae591b81cf5e18e392417333234d15eb477ba1786c21b996284, 0x9ae4dc455036422576984c0126c891960d98310ca8a18f04c260001bc20635031c4909c1a800069fca8d67cbc570d400018d80d3f957801207269f2151740a1035278da1d128d47, 0x5cac012000080e4d03780113f951ae455c068d84d0a8b06a4f1abc232c1b3062b951a71e4004c0126c8a1572df3513a0cd518af00001cacd66933936455cf0024aa572c561cb16a2, 0x30f2123c0065555241a80002130b00e7c8545d02840d49d0c6744833765117a2aa80d46c6d1e934aa6534134e2001136355cc386209001bc8cc56697c4c315d8d4000104b206204, 0xb00c6a3327a204ed92195ca8a169b703c0b50378ce0b00004132a09858073299cd26a4f833765117c5819726f23335030c3ec34d2ef5dae85e9f00054664f4413c000901dc23771, 0x982f1aa2372803ca113c18664f4411486d901800d6699289c00011e026552b9604c2c031aa7ce5515154e9754aad5ab159ade2d720b8345c0d5c642c0080b00004132a1e1194413, 0x141e40063fc34040000ab724ae0b13e50353c80cec11402661b050311dbc884f19c4ca0462db1a3e302e4fc786dbf8a602588080009954ae5803542b200ff3c80c000104ca80635, 0x78264813019dac08b5152ec32a2fad9c4263aae83c00c92b816a22f9b942a00f04c0192c6e390a0b00004548e0698cbf2aa5bbcb43f35b341200c90055a795700cecf0643d82c4f, 0x471e40676670f172df8e0a12ad07d14c7800c92b55c020782648131397d1c26019d8f0d026a78eb705ec6ae295273f0780056e495c033b3bd6ce2131e110ba26b404e0056e495c02, 0x2b4021627c803c00c92b402ae019d8f2020782648130f1c84e5f470f07d1a99cd15f3a6d05867200980324ad5703c06950311df5076b14830991f00324ad570081e099204c4e5f, 0x3c1ec4ec86733c1e572c221ac2a0980324ad00ab84ef07b3dc2c4f3fa024027002b724015700c4e471f22054270064802ad5703c4e2a472201aba14b684e000f3ea2afb4220e4027, 0x2b92ca8ce6e1e886fb470cc4e0056e495c0326959be0b22a88a600c90055ac85700c548e0698e554b103409a3f14ae5bf261909c014b1016972ef2690db220006495a015700c2702, 0x779b0580000c0db42a5d158019200ab55c034d91de64f81b681eba9214c4b14949f109131280324ad81e195c031ca08a913589f84a6a1280324ad00a6d5c036403c4ef3923e4a6d9, 0x15cb2d92c8032401568115c03ca094584f861f8f91c2b0015b925700c269b1391c4a2c27c30fc7c8e04c00813fc949e00c90055aae0191cac4f0b4a0548e06ae8522ca59f816e0, 0x2a221b9053f10d00658b239f28419ad1cc75000d4a6d92b951a6dc8290cca8e6dad46c88002b403921a84cad35022b806608cc32684f99bcce45351364965421b70ea003f1f23860, 0x422e1cc6d228015b9200b655c03152381a6321881decd35914019200ab55c0f01935102a47034c64514ba24c4e14801e72429a2000adc900426042b1655c031a9d5a64f7994db24b, 0x628a17228002b40235078aa486b004aa572c228015b9200ab8061322884e08e3016dc06e363bc2600c92b40213022b806562cb60ea0f14b64964579be4a8226e10d1c338a4a40cb4, 0x1000121b0480003925684c8a0d45a168142a1d128aae3582c50264951a8f48a4d2a994d108f29c79019d81e701f078f1144b06e401b006495aae01c700c47723588270000044302, 0x6993de65319b64d41b5c9f83c0056e495c0325951b905219951cdb5a8d8360056e48049b5700c4a471613cc10c0480324010991516ae069ac1685a050a8744a28845002010000409, 0x333804000c92b402ae0795808036c89436f3408a99a8e0698c401b006495a015700c084b3f1800d1140bcdf254113722cc3218ed1c25002b724010126c12590991516ae069ac1603, 0x7f9e4060056e4802ae0184c8a8545834d60b0126c12270f010522a6cbcca833949a908b9821f8040000e495aae07810061b26a21027f1043cf8040064802ad5703d022a88a380c63, 0x282a380c232741a0000e495a024c546a409109e54c1d0fa84beb7029da3878232741a00803fcf209002b404030a8389f1d0200004ad0aa0909290180004030100324a8499155900, 0x48841b2d22b1844a99fa603aa63d84d7c1b230fc9cdf098015a024eb3429060a87035290d8015a023d81414738cc7018464e84c0001c92b4040910a62a35206a9c3aa6501ecbab7, 0x403400ad010140e0d798542f13038015a02038141c10860340001c92b40498048841b2d22b182692538f5221f0dadc0a7603c6638782327412002d97dde611fa74360000ab40592, 0x3a44984310680324015680813017fa98440706c181c1064bc427177ec3094084481c00182922426005680802220a85de210069c569105c398ce0d000055a020b85444da899711eb8, 0xc90055a024c02602073d29e002206854352694e4c643b6301c019200ab404098081cf5001129de60e094941a7102b0a24310680003925680812f3074040e7a5384a4a4f8008a1860, 0x38080ac25c46c2b2688040c80f06a525445394c8120bc9ba01200568040f920101584b80ac986af010ad196090686416857464c2000763b4da0d000095a07c90564d8b352501200, 0x32491f2f4c5e4d67295b868aa394384c00ad0100c2ae636b9dde1a082342000371b56ee71c84000025680c2a10070240c7147be8bc746d82400025680c2af08e9c49e09080015b92, 0x4a23d138b0819d2e410fb5140542218996b71085c000200ab426030ac749ef004815f310108196e8f2d8401200012b412050704c1e068804c00adc901c040e018564c9447a265410, 0x1d21c2e00012b45a050304518676f38c746c4684c00025680724070280c2a131abc23a4f04a023c1a0b81822b86119c42395032d2419048015a0701648021501c75011e27bc06b26, 0x12b4021304814061578474444f7c884b6b70b8015a01016480e090280c2a2b1abc23a22400b63c1a09a702e103390518d40f91156a4509682600c901c041a5182d4a1f0e219d658, 0x706df21b000055a020185444f07d038f41b7db2c34544d05c00ad0100426090280c2a100b83a201e7c889f45e3a36c2000012b406150cbe8361e001ecf3020d80002212dadc3200, 0x6d00e26600f32e060f883e410743ea6628592b86880875b8e41000012b4080509c401206048015b920380820a30d8242e130285648f9058654ae80e02400ad010242e1301855e0fa, 0x83014086079a3c5634863a9005b86bdcec080000606da159911e04002b404010a82606da0400c56644780c0002568202a096d00e26600f01220f93a05df48f2e00c00ad010102a09, 0x2810c008700251ea3158d06aea059b1de080000d5a01014180a6004381e66736c31c22b3b029129a260240003012b60c05303cc106486200cf0d5a9d85aca449301000012b40203, 0x56c9847870400006ad014180a6002020120d32431006792ad45c2d4bb0c1804000095a01c901c0a608cb801a6736c31de2b05a52644539034000147b786809000095b920080c0f06, 0x303cc0920040d226831bc516a76053ede49a11330a44c4307d567b3c326226534290080001ab403920380809248301710f34a224118b4b824191c3b028989a040000497618301200, 0x2630c184645024000356e480e02024fe0c05300201e35860445a8048ad64b8b34241720c04000040356804090602981e7200b44d06370c4510c76293ed9822040015a030080a0c05, 0x1ab4020701419e605300127e0804c92401689a0e53143b029f69a1092d8cb29562c984e61a2818040000d5a010380810049fc180a608cbcc1e35862021a76653dc9621632ca558b, 0x94c7824695082d738b1c2440c00040255a0381c302c608b9f41c0f0046a380d070001807379181a0d00008089d668501a00c94a90a0c000206a0a00010104f048000802568381000, 0x5ae5498b1c07d2210002b40c090400c040406648140702b764cf08e9c5384869960a4d46cbf424692706542e80583c0003568241002020280f929f83c0a066ec6e2e0d0b4750618, 0x503bc16130000c020604025bb1b8b834203444940a4d308000060103024100202374fb1b8b834203444b09865018b4e4a49090bd0e110002410040501c05929347507298f048d2a1, 0x5aa34bc6e18295d6142735c180004ab410040104c0a1182040904c64350e2127a21c6015002b40c09040080604c90280f280284608106ea511e89c592098976434da81f7e908d219, 0xe9b0dca40a00004ad03020120508c10200c09bc0e29c24149a60c000095a01030201205080d112482934c26005680c120803010040c0284608106eca026154e1c4eef67b8902469, 0x783090076984c95040380004ad0480c10040501c0add24321a6fd2c065a94b3482dde07002b4060604024040406015ba894e1c5ec7a121d1eeb582048d2144d3710c5106000041f, 0x100c02110080004013000400010700c0001048221802002b4040503804020002008100903004071b8b8401b1d1a22584c3280c5a7252c0485e87008001208]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 946323 703392 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 368 46 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 703392 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[1,0,2,5,6,3,4],[1,0,2,6,5,4,3]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 447920) = true := by decide
private def ptags_2 : List Nat := [0x5267100056471000524710005e2710, 0x5e8710005e6710005a671000566710, 0x5268100056481000524810005aa710, 0x5e8810005e6810005a681000566810, 0x5269100056491000524910005aa810, 0x5e8910005e6910005a691000566910, 0x5a2618005ab310005e9310005aa910, 0x5266180056461800524618005e2618, 0x5e8618005e6618005a661800566618, 0x524818005e2818005a2818005aa618, 0x5a6818005668180052681800564818, 0x5a2918005aa818005e8818005e6818, 0x5269180056491800524918005e2918, 0x5e8918005e6918005a691800566918, 0x5a2520005ab318005e9318005aa918, 0x5265200056452000524520005e2520, 0x5aa520005e6520005a652000566520, 0x56472000524720005e2720005a2720, 0x5aa720005e8720005e672000566720, 0x56492000524920005e2920005a2920, 0x5e9320005e69200056692000526920, 0x524628005e2628005a2628005ab320, 0x5a6628005666280052662800564628, 0x5a2828005aa628005e8628005e6628, 0x5268280056482800524828005e2828, 0x5e8828005e6828005a682800566828, 0x5a2730005ab328005e9328005aa828, 0x5267300056473000524730005e2730, 0x5aa730005e8730005e673000566730, 0x5ab338005e9338005ab330005e9330, 0x5ab348005e9348005ab340005e9340, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010a14620109946201, 0xa44620109c46201094462010b946201, 0xbd462010b5062010bc862010ac46201, 0x998820109188201089882010bd86201, 0xb9882010b1882010a9882010a188201, 0x944a2010bd882010bd482010b508201, 0xb48a2010ac4a2010a44a20109c4a201, 0x944c2010bd4a2010b50a2010bc8a201, 0xbc8c2010ac4c2010a44c20109c4c201, 0xad2220109ca22010bd4c2010b50c201, 0xb5083010bc883010b4883010bda4201, 0x99ca301091ca3010bd883010bd48301, 0xbc8a3010b9ca3010b1ca3010a1ca301, 0x944e3010bd8a3010bd4a3010b50a301, 0x9c8e3010ac4e3010a44e30109c4e301, 0x9ca23010bd8e3010bd4e3010b50e301, 0xaa0c40109a0c4010bda43010ad22301, 0xb50c4010b48c4010ba0c4010b20c401, 0xbc9040109c904010bd8c4010bd4c401, 0xbd904010bd504010b5104010ad10401, 0xaa4e5010a24e50109a4e5010bda4401, 0xbc8e50109c8e5010ba4e5010b24e501, 0xa4525010bd8e5010bd4e5010b50e501, 0xbd925010bd525010b5125010ad12501, 0x8a506010bda45010ad2250109ca2501, 0xaa506010a25060109a5060109250601, 0xa45060109c506010ba506010b250601, 0xbd506010ad1060109c906010ac50601, 0xa45260109c52601094526010bd90601, 0xb5126010bc926010b4926010ac52601, 0xad2260109ca26010bd926010bd52601, 0x9a507010925070108a507010bda4601, 0xba507010b2507010aa507010a250701, 0x9c907010ac507010a45070109c50701, 0xb5107010ad107010bc907010b490701, 0xb5127010ad1270109c927010bd50701, 0xad2270109ca27010bd927010bd52701, 0xa45280109c52801094528010bda4701, 0xbd528010ad1280109c928010ac52801, 0xbda48010ad2280109ca28010bd92801, 0x40bda49010ad2290109ca2901, 0x3c00000034000000240000000c, 0x6c0000005c0000005400000044, 0xa40000009c0000009400000084, 0x114000000c4000000bc000000b4, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1cc000001b4000001a40000019c, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5e4000005d4000005bc000005a4, 0x6bc0000069c0000068400000674, 0x71c000006fc000006e4000006d4, 0x794000007840000077400000724, 0x89c00000894000007bc000007ac, 0x8c4000008bc000008ac000008a4, 0x904000008f4000008ec000008dc, 0x9a400000994000009140000090c, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xaec00000adc00000ac400000ab4, 0xc0400000bec00000bd400000bc4, 0xcec00000ce400000cd400000c14, 0xd1400000d0c00000cfc00000cf4, 0xd7c00000d6400000d4400000d2c, 0xdb400000da400000d9400000d84, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xe7c00000e7400000e6c00000e64, 0xf0c00000f0400000efc00000ef4, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f8400000f7c, 0xfbc00000fac]
private def c_2_0 : List Nat := [0x637339ac763cfb29954aebf51b0d4ac953b2d52cd55b4d5aaf5894381569c520695a1b4fa9cb2e000656b36a093e1c058700013ca694566d458940014c9e4e290b128004a0fa7d, 0x230744f54ca84a4c135528eaadf739b0b301ab000ac607ad5400a850ab436aa51966a80041a247b530020d301da9000c03c64d44006d2b8756f4b001b0ac1c5b528007da452e9528, 0x3bc35800b1dbb174594300010100d41557950955c018dc763dc14c9452a9701cce68fb565606d2ea91e28aaa612c39eac00aaa2038267ad54018dc763dc14c94667347d0d54aa63d, 0xcc300143a75ae4b0c00004c2209832bc018dab2af2b8ec7b829928a552e0399cd1f6532a964ba613113a256ebb2355c4cce561142726432549f3257a1800135daddce5843374646e, 0x637339ac763cfae0a64a3379dcf67f41a1d1d595795d2e5a954b80b9d0cee65555ea46132ddbe4557ab02526601e9bb043c378b2634b698a0ae3d0006e533fb7401117a1e0df0e, 0x63580180d499f08b52aac419509b154e216e8031a8c532b15c1792bdc40c40f0c9492609b0000a64622d4a20570027b409f218018d3ee671d8fcd3829928a552ea27a308f5947a, 0x46a9c42f400634fa84a9b824ac445b7918a6560e03d265204c70007a499bc150dc955a136f0031a7b9284864a456b14361f53bd0018d3d8de4cc445b782ae0006351aa71987decde, 0x6b4b000da841861a001e919b4f400635087d6ed4dc0f71c0e918f486b74018d7a9ee4a12452b4641b62a9c430d006364cf83a8818a3510c95543309a29ea00c6a2d4aabca84a4c13, 0xc69f509399d4ee788686985dd2c7a20e5c7c934f8288b5288e800046298493e00634fa847a49e42606c915aa9b97141a69a08cb8018d934809e1146ab05e1258228652e003dce45d, 0x636814c4629958757bbfd4a1e0aae1f2e32cd00013e0d22d4a23a00031a8486d08fb399d4ee788630bba5940a62314c733a979fed70f0d1892c0063434a5559d72af8095300142, 0x281c8018d9f1c8ea237c401688b2d851c6a39284c36ad39002598d42434faf4a14e6753b9e219dd4041cba7d4c391d446f8802d1165b0a38d4725098655b2e00635eea53e0524d4c, 0xbf4ee853c43374e53fa09c80142c69f509399d4ee78867a436592e39262ae8c532b15c0707c102b267cb8c68b46216c3cff390031a843ed01073e393dd4b4c0a49dc9261e055aa9a, 0x6ee0e02ce1e115b2b6960681e8c5646c363654b103d2e001eb1a7d3960509399d4ee7886a13770784c2e1b0f88a1d1116ab1de568b89628a0651c9600305816e8031a7dc0212733a, 0x9105c2ae38e98e8000c69f4f472c0a12733a9dcf10d426ee0cae3d652625c6c2b3656d2c0d03d591b0d85c2a36511a9680702c565c00c69e9087d39604ae3d4c32a733a9dcf10d42, 0x62a306612934b0012e73e34fa7a3960509399d4ee7886a137707406f9b08a976486c1cac8dc8828168e388c540004bb1a7d3d1cb02849ccea773c43509bb83369199498ab83d591b, 0x6be60dc62001eb1a7d3960509399d4ee7886a13770784c2e1b0f88a1d132b45c4d0118281947298000504a3940004bb1a7d3d1cb02849ccea773c4350a8744a022d572ccad15763a, 0x3f1f41f55258ea52639e8018d31650fb99c763f3590c9e47247200634fa7a424e674729de067886a14ba58561e25d934c452ac360e46ab237221486828168ec8d42fc1998b2efa, 0x396355a1b312291a333100034adc698b287dc74942d273d50b26d7c7e43259131000358d3ea12733a454edbd3c4335c001a56c942c1b9363732e88166a388445234187a36159b27a, 0x5a01809103d000ca6751994018d3e868e484a9ce6753b9e498c47a929f24ee04350a391a051880126c69f4e4849ccea773c09a3466c4a28d4f486a150e887a001c9eaf73d0024c1a, 0x9fd05ae00316354cac392302b261a3103c327b1e8018d3e9c909399d4ee781a310524a1256a28368d3d5090ca45387cc400c69c8c41492849141a5686d1a338dc741c0c158a64865, 0x1eb7cc80049e30f400c69c8c48c3ea12733a9dcf28486531e9ee206bb0070380018b1a7d39212733a9dcf28486531e9ee756bc35e8de03c101eee6b8031a72421f6a6989f3780086, 0x3695db438001ed2aa9289598ea03b18dfae32b9e800721c6350902741f6fd806ee130b86c3e20c4ac0da324b1b06c764613151e55a8a1462b167a0f255526c2b28144641f2d1a007, 0x9ccea773cccab0c53d4350afd9cc0675bb9ec267f0ba0c368b0fa3c46931340310031a72468e116a752884c400c69c90862462b0363874408c81593474f63406b124432059e83cfb, 0x190031a38559c9166409c94f83593b146e204a14ca4b1298031a721c22cfa849ccea773c192194af9100858a640049b1a38559ca85438ed1017458d048648c190031a38559f4e484, 0x320007053a5b38c40019139e853000c8784526b647000c69c8708b55988a63253295f100090864ac51a0c80062c68e1567d39212733a9dcf3333d43508659c09e77499ed1e7f45a0, 0x569255b0dd26915e43576b8931db018abfa981435175300d14a40f340003a1db158000ad3117a058c01118a60f1c1fe9300221043c43000e47d3d0027146a3d6ad66439000c54a, 0x62a6020350c414047089380015a42401ae1b0ca95bc767e3780032805694c844922d4a7610b1475530c49c9a194bb780032805694c921c25ceca50d35d364e6b80064f493a6c9ad7, 0x5692484298e1bce04325dd0154d86918f47fba83c0f6235058de00089e8c47a000ea98650681e8c824780a70058a21ef40056916a5113a00032ad248361945a955d273a8809cca, 0x5694a8b7a2c86e237eb38ecf4005691684493a06d514bb25b21104c19e8006f5692484298e036864bb5d36f53a9d9e8fd0bb5c015a0d231fe1e62381d4360bc9dea00078b1a8e0, 0x9379643a11b1530ca108405b0082c10e0de005694a8b7425d9211163b20d0438b78015a49210a6386f35d16a57a3d564e84bb24222c7641a08716b800742362b28422d7647816f5, 0x7b3dce647652ccc23f71acc01138a1d1ee00763f416738644c06f6001d8eafd7a802b41b4d8694c8c4ba4908867a3103cff3b3b01b04029c226f400089c0ea7a000275a45a955cf4, 0x6a2000032180984e3190b7800320f2e04e31123b970006856836b356a29481a462983cd70056924841c14daad709b7836864ba6c348c532649ef40bc340ef57f879883b603806cb1, 0x97cc2629e403fcb47572cdd703e4c9348b07133804e3177200015a6324665330d4d53ca647879ff372d395c000994d26cb8000c8b0e52d1a97080479004c3063c1c8ade44adc1e46, 0x76c1cec253a295fed883454b20d233958eb120a200032412209a452241d90692200064ad4c139dcfd1384d2327183d40032ad249fe7580a60ec4e7ebec26f4000cab49294caa572d, 0xad24a532a95a95fe1b4ba084a261841ce8d883164be0d05b95cec792104862758bd80032ad249904e67260ec1752b20015a493b84e88592088cc38a8259000195692529954ac4c30, 0x52bfc360d4131c4c3083c904ef628c4ce66e5bc30bc044f144001228a64a2003c00e18f60004eb49259ca6552b643d8ec754bb254c1b130455e124ec1a3eb6019c41466862bc0032, 0x492ce532a95a74a2af05bb23ec8051d54caf003a606036c44cb66e802bc0032ad2496729954ac26af76400a2fd270c4f6ce4c2c82e304ea94b45c7114400320584eb49294caa5675, 0x28abc36821849c9c310ba0ca20019146b49259ca6552b4ea955e7c93938627b59099da762e401c45a57802b4a559abcf6c8803f4eaaf005694a9294caa569d6416cbae364002b4a5, 0x9dbcee84208487322b04480019138628357800641b6835d001a56bd2b49294caa565873165ea7522378a2832714400326bb42b492130c20f272284ca2ec75034a200192ceb492, 0x5834d2d8018161805000c89c310ba0d00001956924af56a4460889384ca2001935eb49294caa56d00da00345172abc489164098607576bd4ec24000c9228941898604390b1ccec8, 0xdd7c0b604221aa6c0498e0a69b09800655a4906da0d71229a001a56abca2276f2089a059384c25207e034ecea02800655a491342a1b1c11567076cca6542696cbe6131403804f20, 0x2b06944991f281ce57651841e689148c1613000c8fa860e0c12eed1c09b077e6edfc1a001956abe05b0212c563b2d9ed0130d2314c240f31040ef068aa460500569496a12002b492, 0x2fb1dc655211a1683a1a31962eb8f87852f20a800644e23459060057d4a2c4628800644d268012e820e09000050d84e7146b58e29497098000a1b3e836733a9dcf27a3829a5d36d5, 0x178d50172960620009d1cfb48a486c0a84121348a83288702a294030cda07654101e15000c862290006c274742014387da4524484d22944348f41a79b3163681d940f82055fa76, 0x5281cdb4e8083cb15009800654f07800654d038027146a3d6ad60129d4802000d814274742520fb49121348a510d2790615548c4686d03bf82e05001b40eca8203c0e006d2dc5234, 0xbd5b6f24eb95bee37009800656e27002733a25000657318800657b0d8000a133ec04b0e71e5452ece648442a4691c2dfcee3c86612fd389292817000c89c15002acfb484ed24b528, 0x6712c000109815567d315b2eb6d0b93aef6fbc5c2a37173dc8637401c6004951f12daa4d76b904c295d92c0032bb05c00053eaac26173a9cd4a6d9edf6d9189e5f0073b0ddd0624a, 0x900080cc2691484d92c00002133e92e565594ca89600800154aab45884aabf019c62e55000151700528858a3a532acfa3829acd92b2780b015222a800027d2592a773c9e8e0a66d, 0x35d80c4130008574271488ddc6200014027d0992d3b48a4960fe9494211564d22bb5f8d9331ac24a654a54da0708bfa9c293d83d7504a808476771f3cd8cc1678a0be000949c30af, 0x2a5e19d51130757658001f69375a405eef78a889972bb1d16000013e918dace25802563e4e8f800a595c01cc5b1f000027d0284c9684a427692462c250fe5f6ab319c3e36b9ebf00, 0x2c000fa4d7e3b40aaba4d2078e42fa98aa1231000fb49a44f6fb3cbe4ec364abd0a6f2bb1317c0013009f40a5842128ab3b25cf27a580033192013eca6543e25d26ea58a405cff77, 0xd92af579a8898bebb0e89ddc7b003252e1102aacfa7567055fc197ec1806718b9cc00013e918c44b67294ea66001f49a3822a75ccd935988001302805567d2c135f8621c2113c12, 0x4c328306157580b0003ed26903d9edf4af3cbe32a761b3092af5790d800027d0284cb066a4d20f64d1e3b5c8e20a97d4b2b3aa6030ae94ca826003ed269005649cd4b3dbecf2f93b, 0x4e9a8b00009804fa05a4d2036a5958f0e65594ca8780002804261b52d7cfb49a40f49a3c2c3f1c4754c328d0618558010ae1e000367da4d200aab2c298aa122c000fa3dafa94eafe, 0xb03c516e805aca442d1f0014a76801d59acaafa113b603509dccb220888fe3c00004fa05098f08c5825b394a3e3a84c007d02955089d949aa543e1f000fb2b2aca65455001f47062, 0x958f9165f103d17c773745cbe0000a9516ae100217c5f004a6543e0001402a5099da0075af9f47d49a40f530ca30d8116ae100217c3d0001402a5099da0075afaacfa462c3287861, 0x2e39928402109164b0138b9a523089000013009f40aa53b400ea3d2f9199a0b1f4ad3a5a2e189cce76a8fc7a00800154aab45acc40f16282c572205800260500a94ed00559f69348, 0x9db74942a0e5f9761d1489ddc01000cafe2a000f426013e8148c6d363288084459596cd9600d8443b752518ab1160aa20776b19c82ba110007a6d009f48cca099b00a1ca52d93a6b, 0x362da32c01d80d8403001f402134214c700545aadb4b71bb010c2264b382223750b6220304c6458002b1b1be22001f6921b9ed20693c254ec2600009f4263d11524373da44f30656, 0xcbf42ace1e00400e2090240005559f40213018d0b02432274d4e64f1ac58c9088c813060cb882403002d9b23019000643018000d81c5b0b0000109815567d4222c70531615d9c56, 0x3d15aa20500004e4ac01800e401008000aab01a94028b5704440c51082d7c700145c020000a100a0352c00aa76088000a0352aacfa011f0d257484ed24d45d2c3993c6b2d8246082, 0x98216b1860968f04c8bb5890356abf42a1900004e49f4e9acb4b908800e47aa4dd69017bbde0161d1489ddc0b001c8f403a4d22ea17bbde00a320986ea6088c2ec981c133241600, 0x550695696a4db2ea13a45b42e08275dd6b18b7de0b570b8dc86374240486456a88480001391e806aa0d2ad2c4c3c355ac15773f4207c828482400009c8067a3aaa834204b0ec2264, 0x4e86aa4aa23075203b2230c0c6c6b0502cfc09000e4013d1913e6b160c88a4b1a1a8bab9670c02afe0900002723d00cea2055069561943848c89d08968d630048440001019c8f475, 0x88487410368d0ba9d0d240764461818d8d60a059f81000004e47a01a5816649401e9c0f4faa834ab4ed40d6411f8b0644525b5468157719c20cf7998c200039004f403089913e12, 0x2c86a026d0ea4042b408b0ca23009000f401019c92c0b3227c2012550693a7f208400001019e82096059b43a342ea15681a08b0ca23009000f44503090220039004f4034b02cc89f, 0x2800e403009e8207609526d9750d84c1748b685d020d275dc436fbc5c00b71195c862152da8c340855c62e86f808757630133b4100042ad00c15001c806013d040ec644f96dca9d, 0x160c88a4b1a1a88609670c03ab209000f40139524360ba42580aab0684000030d226a81d06800e47a01993076c0db76da2a275fadf7002dc4657218dd005183a1be021d5d8c04ced, 0x880382200019c8f408098695f520c83436432331c2e13001e8e401040498e172352417484b01432001a420ce17001c9567f0904c00013d048c80505a582400009c8f403a427e926b, 0x2327c0a0854075208e1db0cd845033241d047931c2835319523eb01402c0001391e8268508d24360ba40352c0502800067a09a14355257ad00808230461051268c048c3608585cea, 0x2281992cb6b038281663bf0a81e580340072009e806100d5488c644f81410ad4e02cb296550fc3a7e480ed866c22819920e8231c28162a3f1601e05800e4013d00c20644e0695b52, 0xd2bea4468402ea00d2c8445a901da45860e3611592050000de4c77518c14540a47da25208800e4013d00c20649401e9c0f05d403552578648c9f028212caa1f875203b2230d8c6c, 0x2db94b3375c0fd029a1091a10270425d92151330c10003d1348a8304000f401390f80b2b4fa9d3aa52d81c00723d020206402aad3a9409014007201804f410324a00f4e07a7c0a08, 0x40000a724201c00013900cf43e02a9e57484fd240e1a57821fe5972a70d63273914d409182082cea0b99c1c466a014007201804f4070d2bc7c0595d22935fb04b65f3098a7d4e76, 0x18202a066b36c283523922260d000040e72018202aa32ba940cd60a0d42ce17e178160003804e4050182012415195cd4a752bfc1c1f75310283570824009463838120002804e48d, 0x1ab600c00039e8e4050194c709b4c54d920b119d516060741028167e02c0001041c8f4071c324a69b4c26aa6d504854743b5802c7e0d529b4aeda73b706f5134921d523889e41600, 0x4dd4daa16750305b106931008476b448ca3327c7c16003d1c8100503804a6384da6135536a82cd8a73b094e8a57f87d883a5801812d416b1dde4130a8c0c00028203ec403035ac59, 0x6039d4140b3662860023bd686d2b8ddb4090001cf472028200c534c54c70d552a2cda3a1dc6560c123830007a3901ca6981c32416a53695c440b0001cf4050180410068394c70d4, 0x65456cd9178e42d06821c40c0001c89e00a060000a72009e80e0329a62a60911a2c0c384da69aa6d2b88946df64d447e690748943230502c00013d00c0e06298e136984d54c1609, 0xc3a85a2b88b4c90498744814508f818000539020060703068128b1d9b0acb6058000a013902116a752884120002804e47a038207053a9a6136060488ceac44582d4e760fb25480e, 0x280406060faf1146f014600400051c802a7008000c0a9e828000a039ea780a000280e7a9d82800053912814003d1c80a070400ca6386a81834ab458ed640905b3896232ba51b437, 0x100205032f402000400404230080004073d54c04000480c34020000803010080010013b00400010402406063881230040002812090000814ff040001072]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 946323 447920 autsM_0 autsA_1 autsB_2 specs_2 [] 9 9 511 63 323 51 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 447920 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_1 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 1759904) = true := by decide
private def ptags_3 : List Nat := [0x526710005a471000564710005e2710, 0x5aa71000568710005e6710005a6710, 0x5a481000564810005e2810005ea710, 0x568810005e6810005a681000526810, 0x564910005e2910005ea810005aa810, 0x5e6910005a691000526910005a4910, 0x5ab210005ea910005aa91000568910, 0x564618005e2618005ed510005ed310, 0x5aa61800568618005e6618005a6618, 0x56881800564818005e2818005ea618, 0x564918005e2918005ea818005aa818, 0x5aa91800568918005e6918005a6918, 0x5ed518005ed318005ab218005ea918, 0x5aa5200056852000564520005e2520, 0x52672000564720005e2720005ea520, 0x5ea720005aa72000568720005e6720, 0x526920005a492000564920005e2920, 0x5aa92000568920005e6920005a6920, 0x5e2628005ed520005ab220005ea920, 0x5aa628005686280052662800564628, 0x564828005e2828005ec628005ea628, 0x568828005a682800526828005a4828, 0x5ab228005ec828005ea828005aa828, 0x564730005e2730005ed528005ed328, 0x5aa73000568730005e673000526730, 0x5ed530005ed330005ab230005ea730, 0x5ed340005ab240005ed538005ab238, 0x5ed548005ed348005ab248005ed540, 0xb1062010a9062010990620108906201, 0xa94620109146201089462010b906201, 0xb4462010ac46201094462010b946201, 0xa18820109988201089882010bc86201, 0xbc882010b9882010b1882010a988201, 0xb44a2010ac4a2010944a2010bd08201, 0xa44c2010944c2010bd0a2010bc8a201, 0xbd0c2010bc8c2010b44c2010ac4c201, 0xb5222010ace22010a4a220109ca2201, 0xa9ca301099ca3010b5083010bc88301, 0xbc8e30109c8e3010b9ca3010b1ca301, 0xace230109ca23010bd0e3010b50e301, 0x9a0c4010920c4010bd243010b522301, 0xb50c4010bc8c4010ba0c4010aa0c401, 0xb5104010acd04010bc9040109c90401, 0x924e50108a4e5010bd244010bd10401, 0xba4e5010b24e5010aa4e50109a4e501, 0xac525010bd0e5010bc8e50109c8e501, 0xace25010bd125010acd25010b452501, 0x925060108a506010bd245010b522501, 0xba506010b2506010aa506010a250601, 0xbc926010b4526010ac526010b510601, 0x9ca26010bd126010b5126010acd2601, 0xbd246010b5226010ace26010a4a2601, 0xb2507010aa507010a25070109a50701, 0xb5107010acd070109c907010ba50701, 0xbc927010b4527010ac5270109c52701, 0x9ca27010bd127010b5127010acd2701, 0xacd28010bd247010b5227010ace2701, 0xace280109ca28010bd128010b512801, 0xa4a290109ca29010bd248010b522801, 0x40bd249010b5229010ace2901, 0x4400000034000000240000000c, 0x94000000840000006c0000005c, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x5640000055400000334000001a4, 0x59c00000594000005740000056c, 0x5e4000005d4000005bc000005a4, 0x784000007740000067c0000066c, 0x88c000007bc000007ac00000794, 0x8b4000008a40000089c00000894, 0x8fc000008ec000008d4000008bc, 0x9ac000009a40000099c00000994, 0x9e4000009cc000009c4000009b4, 0xa1c00000a14000009fc000009f4, 0xa5400000a4400000a3c00000a2c, 0xac400000abc00000ab400000aac, 0xaf400000aec00000adc00000ad4, 0xb4c00000b3c00000b2400000b0c, 0xbec00000bd400000bbc00000bb4, 0xc4c00000c3400000c1c00000c04, 0xcf400000ce400000ccc00000c5c, 0xd2c00000d1400000d0c00000cfc, 0xdd400000d6c00000d5c00000d44, 0xdf400000dec00000de400000ddc, 0xe3c00000e2400000e0c00000e04, 0xefc00000ef400000eec00000e4c, 0xf1c00000f1400000f0c00000f04, 0xf4400000f3c00000f3400000f2c, 0xf7400000f6400000f5400000f4c, 0xfa400000f9c00000f8400000f7c]
private def c_3_0 : List Nat := [0xa2546291b8bc6a3201004725541aa84e6746ae80414351d2d002003aa0c3e0a0000414d5008025541aa90456133a84c0158a9552a75200562a152a9002051db4d72d4007cce6b369, 0xa7d62070f9d502773f9e4fa7a0100506ab0386805e10eac4b66f30994d21f369a804015581d06715b96cc00332008027141aa8066344a8d6e531e93c864d2392004012aa0d540331, 0x9bc0e2f9005300213003e6051da6d5ad36aa90040200aabe63b4da80040200aa805f30281c3e3b39a550a9343a404e8e010051688130052eaaf0ac43e854300d140200a5d5402f0, 0x3e42705823fa070e8a46400713b3e9f6fd7e45000137802a050d8743e672e994c21c001d105690f0007c4c2b6243800352620e1a00a72be9efe38be9f6fd7e40c00753c8d60400, 0x8d00010076c020001308871231a8e352340009871249107046351c8eb7808076b84400160cb923a000b869c91c0001410d78d0003c1d49878007c19c68660019c6a36005027c651a, 0x8d800f68d11b3d9a669380026338dc7a3c0009878389149224231a0802238170d37564052e2663c000984438928d04010916a3940a160cb76380009844389248c681a086986832e5, 0x125122076f4b42d3044954b8ba2bb90206d75224008904ad1353144800263315cc4005e2eaea60000b065db2d001a8d2e39500026f982c1204358cbce36f17949c00138dc794327, 0x9900106a60303da289003e4271c4a01e54d459b78333244af1743586a0d1c5229000bc5d5e2f000138e2500ed444b8974e33c8cde03a0520d1c6533b3a64000481dc6ba0004d671c, 0x5400074354d2a000e32f1404a9a4f4c05e5e00140e6471dab8a000408ed5c4798141849a151ad545e004cce6782f170b2be610dc9e50541400078398e266007c84d263a44994be8d, 0x51801f23b51af1690f24bb546007c8d48f0f76a8c00137ccc9c65e5428d1a810f8ecec3523c3dda5e0011d5c351d12568470004cc068129ee66730fa08768b0628d46007ca6950bc, 0x3018d94d0342a8003b1f2b94a0036035d4ad609ac7c6352a8c00d15895cae0009acda85249b79c4169938cbca32820d4c0f3696dc8b44d0c4a000714c9c6a8519cd023430275a023, 0x32a40aa0009be566d42924ca0042b859dc552096d62404094000d55a16cb6000994926d45994008570b28d54d63595560b52ead96281610f884ae2a800c66565340ccb1001494a81, 0x11a74ba0009941281e291d5064439a044a440004ca0940f20d0a522ab51240c49839663e6f388bce3220ed52440004d281e2aa15066546a04be3e7115400137ca503c3a203890263, 0x7040e42054696cb6003e238cc2466280425b003e426351ca1ca00009be4a4936a2cca0944903818552d91082db5417492ed232a5483b71b587c614011000134a078e6811a0952063, 0x5a268823112bb42c184815800137c912546935149263f1f14168412da689c50003e4270f5a3b892ed0b0605c464a249008a028312eac2b139484e0003818d606001f2139124e3eaf, 0x2811254692924cc86361b3d94574a2480a0c0600026040b344ae6c07299104c2b801f213224a8d45249940e6813218d86ca2b0d4b688438780a0e28a41a21628001f2bc1a96c00f9, 0x775602c2668bb41a31569cc7c0d00532ae5e0004df250221a4d452498311a811f95c3c742e930bca607ba0b478190d1380c00130a6355317800135e220ba007c84e1a0a3b15c0013, 0x9948886a28031340d0f20cc873408941800099401a1e41910d40c4d2d0c92a290fc7cae1b1e0683112a598428152b4c800351a56c640004c886a062696850951492694988cc085e, 0x4c1a750f1114c453690d4423143418a66218004e2053b0086430004ceaa60787928ab22b4512e4022785e45001c05e6e778bc00744109088000989506a60f03c5433740981a00, 0x1f0e0001310234864a228fd5c324c8f870e24397c989a1c00026750f10c884a228fc64204ca9c70653421d348e26080004b252548a0009a4c187340834ea1e21994d09a471749843, 0x3a879284349830643051254423b4da700c210009042c9610585a29143944200061d094481fab9843e36a75b0281f80026203a8792843498307074410c860675130992281485958d2, 0x6080680d468843c174195c1476508905e9f64888400009c51fc7119284f81e8120cbe255a0c584281509dd4240004c68331f87d4c210004c86750f08070a61f8c84245410800013, 0x27b095c6d2c129582f0004c3c9314a981e2673ba0d65a2a3a57c5816800261f46a38d029003e426203dbc5e478418291af3329a0a22167adcc6250021d1a4f67b34cc210004c8693, 0x12e8600009a38ce686709400f9098312643101ecf0f1790943c2d180c9346a328191a5f713814a200017498f319000261e4a2981e2f2e968a6e8180014c9a44858deef65aecdc37, 0x69998c0075d239be0a1d114006e163b83273213e08ef7b03d1ecf5220010e8d2690c01605c3189a3f003c1e2f21c3cebe38005329d4f78422bd07824187000a624524eb760586800, 0x5a07e62341900026345fd38bc8b491fa2af1acd3e2ef2ae46070861f90c88451a000ef4ca753d24911a4b5dc6e768fc2e6fae9148e48131f48a0009041cc4800311aa5f23801e0c2, 0x80c80013100c838118d2481010100002620062500e3241a986009092441f1d6f86cdee41900026204a01e54e21297c6476199313432000944032050c800137cbc5e4324a0c0129a, 0x1d031690f383b47e00098c9263e02015c43e003e427058203064930b879c0d91d8f9163e0004e1c718a1e8f70d7f0921e3e00180d281710ec7cae209006ab41d800261c08c692408, 0x209120b041aad0d44071204086332b81a03b1f001f2131003064930bbac823a1fb706a8721944c0c822001f213060c926170f0807c3f1aa1c8686269451e3e0021d023921801f220, 0x82c106494101a880e240810c66570365a03b1d80026f9104160835970c934b4199065e3e0004df220060c926171f2482aeb221060b041aad0d4551900026f9060c92617100f82aeb, 0x3e4750f4d2d0de2e233b8e41606001f20c1001c74321fad0de07003e464201a9746400098c9283e35388760703800263e3538840401925018931da042c6f31995963b0004df293, 0x4993d00561b9cc7e0003ac8f0311f001f2131a96d7a87218eca24f480ec00f9098ec6a5b5ea4d0e430b1449ecb1d801f25b1a904deb91d800271c0e05d22320004df294060d4ba20, 0xb08dc01032f1c4ecfa7d855f95c7ed69ff018005400713b3e9f75d7e579fb617f58ec9660a80026f91d269683e49a0496491bb0806b62717166030005406d459964060009a69683e, 0x1593d14bb0b03000130187906751917c14b43b1ec5c244f83000f9098e8401e1924c2e3b87831dc92450fd1a030ada006002f59e061578562b365ae58c70370a8006f60b10dc015d, 0x172c8f02c1600058424a8b000a6368bcb0e5170000e2e27ac8f02c11a884600098552633068b4f02e00094be200004cea83198a42a000980c3c323aa0d2617062341a683d9e18ecf, 0x4800240904800261e4a02446d7488181200090c02cd30c86dde230005060d30902c20ea0b0000e130625006930b05430b45dbbc0c205332c1ed711a045833150b4f0150004c0e93, 0x600cde2049860ea832b8f91a5110002385d0aa0d4c1f2988000130f2502423742441e1f001744a4c0a800260306054129a5a0cc565eac0994c250f83000134a08106a60488c1e91, 0x873cc3e007c8d42a835307ca60c0000c1820138c8125d0ab54a6830f80c0013498ad06a60f03cba5374168da78138a84e0074b9c50275109c0013498543c752ba34a20d3c0ac0013, 0x9c7dfd14784824324918a800137c81c06e119250410582030309111b10821b6d0a0000709a0d4c1211b4d22190d8100cdf100000e03708600cb40c00026f982c125c7919bc65ef2, 0x7c82c0705820d44e120004df20382c10640c0f860509112bfa062a8a4940526964a25729058003c9401058321b77808001201008000205b4c04000e00928d3083a84c53091e42400, 0x87ad1daeb1a12462143982c000709be406e105a4c24180f85c0ad47136c1c0413105683d52184c490018000e1301b841693090603e05710102ed40721478a430a3014fe8a0980013, 0x87ad1da70248c5dc738e0652808003e426053b4086b1b02801f21378bc9e60b2d9757a210201400130e03922920201000118d4702017043740a046c010011c0d03800f901c9c7479, 0x2801f2139381410352d97608bd02418168721c1ca24f07340024d860040001432450e5c26a21021d1b21074411cad0020084c2e140e003e4270410c1a110705801f20309c9c7479, 0x4d1a100004e2a0e0004e200b000101005009d5060a8c82c1c5f06891689f18888200a0000d92100004cf60e0004cec0b0004d2608000140275418123c250501000014189c2a04, 0x4c660a000100a050004d28050000408040004c3c040000408010020cea0502020140b0746c20118b034d0120a33c2a4f5f2f4b8040004e26150001d3014003e62412003e62211, 0x680002045a26837310583c00037682c000400820160e5a2687c0a16828000344838000404094169a0682c0001068180e0d0001dc2070000c1a0d0017c0ca66883c1a0002028520b, 0x408050503c1a09070400e160888006257f0a8252593008272c9485004007ccac280009ca0260009808040009c50240001bac060009c1022007cc14200009a441c00020381a25, 0x408b4028000405008240c07008000608028000801028081e09038187a0e3f88c2c626200c1403003e4820a003e474090000808092e81000f91a8240002048080004139741809, 0x404033980400060280892020001802051880400010226802000302c0c00028081406]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 946323 1759904 autsM_0 autsA_1 autsB_3 specs_3 [] 9 9 511 63 288 29 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1759904 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_1 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,2,1,4,3,6,5],[0,2,4,1,3,6,5],[0,3,1,4,2,6,5],[0,3,4,1,2,6,5],[0,4,2,3,1,5,6],[0,4,3,2,1,5,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 1684640) = true := by decide
private def ptags_4 : List Nat := [0x526710005e4710005e27100c01728b, 0x5e481000564810005ea710005a6710, 0x5ea810005a8810005a681000526810, 0x5a69100052691000564910005e2910, 0x5a2618005a9310005eb210005ea910, 0x526618005e461800564618005e2618, 0x5a2818005ea618005a8618005a6618, 0x5e2918005a2918005a8818005e2818, 0x5a691800526918005e491800564918, 0x5eb218005ed118005ea918005a8918, 0x564520005e2520005a2520005a9318, 0x5a8520005a652000526520005e4520, 0x5e4720005e2720005a2720005ea520, 0x564920005e2920005a2920005ea720, 0x5ea920005a8920005a6920005e4920, 0x5e2628005a2628005a9320005ed120, 0x5a662800526628005e462800564628, 0x564828005e2828005a2828005ea628, 0x5a8828005a682800526828005e4828, 0x5a9328005eb228005ed128005ea828, 0x5e473000564730005e2730005a2730, 0x5ed130005ea730005a673000526730, 0x5eb238005ed138005a9330005eb230, 0x5a9340005eb240005ed140005a9338, 0x8906201005a9348005eb248005ed148, 0xb9062010b1062010a90620109106201, 0xb1462010a9462010914620108946201, 0xb4862010ac46201094462010b946201, 0x91882010b5462010bd062010bcc6201, 0xb4882010b9882010b1882010a988201, 0x944a2010b5482010bd082010bcc8201, 0xb48a2010ac4a2010a44a20109c4a201, 0x944c2010b54a2010bd0a2010bcca201, 0xb48c2010ac4c2010a44c20109c4c201, 0xa4a220109ca22010b54c2010bccc201, 0xbcc83010b4883010ad222010ace2201, 0xb9ca3010b1ca3010b5483010bd08301, 0x944e3010bd0a3010bcca3010b48a301, 0xb48e3010a48e30109c8e3010ac4e301, 0x9ca23010b54e3010ad0e3010acce301, 0xb20c4010ad223010ace23010a4a2301, 0xbd0c4010bccc4010b48c4010ba0c401, 0xb5504010bd104010b4904010b54c401, 0xb48e5010ba4e5010b24e50109a4e501, 0x94525010b54e5010ad0e5010acce501, 0xbcd25010b4925010ac525010a452501, 0xa4a250109ca25010b5525010bd12501, 0xa25060108a506010ad225010ace2501, 0xa4526010b4906010ba506010b250601, 0xbd126010bcd26010b4926010ac52601, 0xad226010ace26010a4a260109ca2601, 0xba507010b2507010a25070109a50701, 0xad107010acd07010b49070109c90701, 0xacd27010b49270109c927010b550701, 0x9ca27010b5527010ad127010bcd2701, 0xb4928010ad227010ace27010a4a2701, 0x9ca28010b5528010ad128010bcd2801, 0x9ca29010ad228010ace28010a4a2801, 0x40ad229010ace29010a4a2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0x12400000114000000c4000000b4, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x774000005e4000005dc000005d4, 0x7cc000007ac0000079400000784, 0x82c0000080c000007f4000007e4, 0x8a40000089c0000089400000834, 0x8ec000008dc000008c4000008b4, 0xab400000994000009140000090c, 0xbcc00000bc400000bb400000abc, 0xcf400000ce400000cdc00000cd4, 0xde400000dd400000d0c00000cfc, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c]
private def c_4_0 : List Nat := [0x6107468004cd0450a0478a6840051a8451410037e566487434d0779a3f1fa997f06dff0065b30ab35004acc90e86bb42aee77cd0008b46011d8009acd1bc0076190c8006f370b8dc, 0x8032d98551a800692b3243a1a2b1e9b585414c0a132a21a8a52435004acc90e86cd9bd2c96ccc413498b083ac2004acc90e86cd9bcdc96171beec01cd4563d1a1b6852d998826931, 0x21a4d12f181ca57002391a132a89d3873141540141378a1349c14954005b6e175bedd2e0d4012b6e0d1baec1a8491a8e020d000346ecacc90e86b706b35341dd84577e3f5fcff, 0x378a95c364c245423b4c95400eb748853200128a5d2a2503ac42980048a326476bba35238dbbc391c6087e3b208f47cda004723426644999c547f2296c30914b8c0ba00482585e5b, 0x3e108b61848a5c60a100488ae693e48c38d56912162b35f14142009119054ae1b4957f243726122a31da64ae001a008c8331a80c248d4704caa57529490e5990b25945a2e9d8da69, 0x1a81818d569978c0e76880068024622c2635519c0509f398196200139ba822814a8946002a8d00464198d4a4842a1650e065085d386e13a84008c4584d085965b30b47632285262a, 0x320cd42a52aa2d18d32f33cc6b1098d8c2673b3203e240d1a52cdc6e8009cb327ac100036e0016683032cc009048a5d2c2e4b001a65f7339c12d300395c809698006802320cd42a5, 0x639d0f0a8480651441581f054a8002947c2f5424560431292572a8000d46802320cd42a52aa2d18d32f33da2b10998dbae975b7842733309070903c0e9bc004d27048de000d46802, 0x6f2b5aca866825a4cf098f93421753883e2534a59b83e000a47c763d9e0323863ba8c23e002454a361f0ed32a7601a886494b8f800a545a31a65e6933c2664379cccc6b0fba8c438, 0x1aa4cce70150d92d0d88c3e209a002110e164b0006a340119066a152955168c699799ed15884daa5c6f2b5aca81f19ce03610ba87c001a8d004641995542b168a95168c69979aa5c, 0x31891d6e9480e0747b328006802320cd42a52aa2d18d32f0d47c5f691719ed15884d5acd6c3a012621c31cf63b6010d6ab96e18800251da4476004c98db0e810aa0008c4584cc834, 0xca2802001a8d0046419a854a5545a31a65e67b4562134d1946c616e87cec7b3c31d5a690c91120b34000402001a008aad11a99066a152a2d18d32f33d343e2fb48b8b109aa0ca62, 0xd004351227c0c8d4704c48001aa7ce60612001d81246a380804000d00464198d4aa8b4604d42a558b45a65e678f8bed22e0053e6f35a743e4d14891229756988a02e3a2014e41, 0x45a3162131f0193c2912a4144ce6d07c3c0908b5418a57094874c43b06812004622c266437998d6ed770b87c2c401f054ef3b0507c004622c26643a1e082803e0a87c0043a28282e, 0x3278521e51350380c97a96605204800686419a351c6f0e4bda730529484a001a008c8331a824061246a38de130fcc85d310e34810a52916642c9651b4b409000d00401021906635, 0x65b30b4240034c185e6a884003401049168c098181264198d55ccf6d870d26e15118427669b5c7ea52a2103c004622c6864198725ed398294a41c000d00401021906635120259e25, 0x4b092486a0f9064a7f1200068524221cb21e00024680200810c8331a818248b462c43c215294a44841248e48592a07c38cb66495a4d53e12164bd21870006e34a2d18134215c2c76, 0x129ee0a360b0011a8e099902c6a3710428833f9d85416000d46802320cc121c58a351c1e52b4cbccf1204d1475171a5f8fd1fbf966807f8b04a78828d85c008040e0225004890887, 0x46a382616018914a524386cb32164b28b476369a454ae1b0ed30994d804000869b48bc24000d0041c46a382609320cc6ab10f295a65e678905c16441d028697e3f47efe59a01fe2c, 0x290a9087c2c90996cc2d8612297180040001048d00464198d51a8e0187934a567b4cbc03000d0048e468041264198d4069c120a14a524396592ca2e80c00091a0080204320cc6a1c, 0x5a881721c000c098ab0b001aac30382400013b9a06a172a2700c0045a3146840985ce0040000468fb85c60660201800d0770a80800341a808c83300a4c06060922d18b11084d4a67, 0x199dca406653246a93340124413338a8d2ed91bb83af179bd5ec092e271eef87cbe978bb21824001333b25945a49a7c36090b2f9784f0e03c3c201331412005c384961e002f17c4f, 0x15208cea4260288ce77201c14003b9a0f216272050450058006801320ccee5203325945a1aa4cd004049e42c2a33a90164673b940e09001f4a02f5e2f94c2c492a43616000d00264, 0x19900c3346a38d07709824a4734386c0200008d0c8333401812060009e8229512805009000046864199a0ee52020d5260664b28b4093d02c147e218c17abb530b124a90d818004e, 0x438081a0000a391a0b4a03480a56991c160032434ff0e8793e207c88c5e25158a034001552b4c3a0b0000cc80a00005f70b864ba6e030300c00af6811c0c001b8801a68018006801, 0x4000c8ed7702ddf0d8743e207f9148d0e0d46a38264f229f178bb528222e502f134d8160fc4e2d14040011a8e099915ce3700c8f6aa1c058008d4704cc8683b824d867398a83669, 0x47020263d339ec1294158c4fe0800004c88d4704c106905825280d52b4c8e08000051a8e0999016094a1390640439141a003619c540b000051a8e0982e44879182128090e9cd4a1b, 0xd8481a190f1c90c1a0680010bd5f140381f5b039d0e90787800085d0396ee024870000938a24321900028063d3e1e05a1b001341a5e7339cc016000287a3126ab01a0000828068d, 0x282c3d0684c280d0000c14be5ec361d0f88050bd2f98cc265128a4562e4972b9094140002024bd5f141481c0c87c20b674038280001a2d1813098001408018247a760a48a465e, 0x9850bca40e145e2f37abd832957b87872375a0340008098483489638403c000095886d96418c3400050f45a49550640003052f97b0d8743e212f98cc265128a4562e4972b909414, 0x28003613068001403068597abe280f548192c1f22e1c0f0dc3e6c498150a4365330b205000040a106c8140003054361d0f8844e2d140f000060a0b2f57c501ec361ced77034d893, 0x8822d187c09b4c9e490e9797abe34140186c0807e22b642044840f6ab48a6cb6610c180001828268c458c8ec785606870c77483c1e000504d5cba700c8f0ac1c040001602978280d, 0x9eca2520509810cea51e810000a018221b0e87c42221e8bcfa540e5b314820500028060186c3a1f10012bd28200eafe22020000c100506048d0020ecc25e0200028060802c361d0f, 0x4400800010402806044a009a10d8748a472406048d0379c49a73279d4a277299e0167a050000cf80d42294840c00004060a013421b0e87c4012209c4fe2339a048a75249dc9a7927, 0x6105416f4098183a2052ce07b399d4ee793d9f088728f01000020a0400ddaee013bd282b201a14a1223a2d18d302000020a0400e1b0e87c4004d0022500b111ba94d058091f02642, 0x1504200000b401e00020941a0002828160b00012000c000100a0a7f810000402829fc04000080669028000403023f408000100df80400029da0201000060a00bb804ef783c80809, 0x404824000482c260d078502a615296182078342214220bb181e000b181cee50381c00e67201c2c000401c0e00050dc2a000482c261082c1e130a1408822e87488c2800012882200, 0xa0000a0a1583c00014a034000c0482c260d0383d48140b24c1800050c82c0002828541400030a20f4983c00051f83c000f0482c261206818bd050a984eec12c0340005008180c00, 0x584c16000482c1600018241200060341e1434048341b0980d004252865a6030000d0803000149c14000301a0f0a1a14a120c86836d306000068c0d800068b0d0000a470c8000a40, 0x332594c60c0880413000094002000148c0500030090402000090202000200b0181c0d05831842b083bc282e2263048000b09040000c05afc0ec1520400e00050d82000018401a00, 0x681c0c04308a04411743a44605000242003068480807033040a930b04c28770a85c502208ba1d22302000120d0a8091e39743a446170003418030b96404cb660602800060340607, 0x50f4080002004020000abc02000103c080001040ee020000828020003004c9651680400058340e06021840a0209021d4eb11808000807020000d028080e0602185d0e9118480003, 0x200c0202008001aea7588c0400008082a010000c22030001002021e01000030202524040001406280180002020205c0a00010100800]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 946323 1684640 autsM_0 autsA_1 autsB_4 specs_4 [] 9 9 511 63 216 41 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1684640 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_1 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 515440) = true := by decide
private def ptags_5 : List Nat := [0x5e4710005a471000524710005e2710, 0x524810005e6710005a671000526710, 0x56681000526810005e4810005a4810, 0x5e291000562910005aa810005e6810, 0x526910005e4910005a491000524910, 0x5e9210005e6910005a691000566910, 0x5a261800562618005ab310005e9310, 0x5e4618005a461800524618005e2618, 0x5aa618005e6618005a661800526618, 0x526818005e481800524818005e2818, 0x5e2918005a291800562918005e6818, 0x5e9218005e6918005e491800524918, 0x5e2520005a252000562520005e9318, 0x5a272000562720005e6520005e4520, 0x562920005e472000524720005e2720, 0x5e492000524920005e2920005a2920, 0x5a262800562628005e9220005e6920, 0x5e4628005a462800524628005e2628, 0x5e2828005a28280056282800526628, 0x5e682800526828005e4828005a4828, 0x562730005e9328005e9228005ab128, 0x5a473000524730005e2730005a2730, 0x5e9230005ab130005e6730005e4730, 0x5e9238005ab138005ab330005e9330, 0x5e9340005e9240005ab140005e9338, 0x5e9348005e9248005ab148005ab340, 0x99062010910620108906201005ab348, 0xb9062010b1062010a9062010a106201, 0x9c46201094462010b94620108946201, 0xb1882010a988201091882010a446201, 0xbd882010bd482010ac882010b988201, 0xbd4a2010b50a2010a44a2010944a201, 0xa44c20109c4c2010944c2010bd8a201, 0x9ca22010bd8c2010b50c2010ac8c201, 0x99ca301091ca3010bd883010bd48301, 0xbd8a3010bd4a3010b9ca3010a1ca301, 0x9c8e3010a44e30109c4e3010944e301, 0x920c40109ca23010bd8e3010bd4e301, 0xbd8c4010bd4c4010ba0c40109a0c401, 0xbd504010ad104010ac9040109c90401, 0xa24e5010924e50108a4e5010bd90401, 0xac8e5010ba4e5010b24e5010aa4e501, 0xac925010a45250109c525010bd4e501, 0x9ca25010bd925010bd525010b512501, 0xa25060109a506010925060108a50601, 0x9c506010ba506010b2506010aa50601, 0xa45260109c52601094526010a450601, 0xbd926010bd526010b5126010ad12601, 0xa25070109a507010925070109ca2601, 0x9c507010ba507010b2507010aa50701, 0xb5127010ad1270109c907010a450701, 0x945280109ca27010bd927010bd52701, 0xbd928010bd528010b5128010a452801, 0xc0000000409ca290109ca2801, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x334000001d4000001cc000001c4, 0x5740000056c0000056400000554, 0x5bc000005ac0000059c00000594, 0x89400000774000005e4000005dc, 0x8b4000008ac000008a40000089c, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0x9a4000009940000092c0000091c, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xcd400000bcc00000bc400000bb4, 0xcfc00000cf400000cec00000ce4, 0xd4400000d2c00000d1400000d0c, 0xdd400000d8400000d7c00000d64, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xe8c00000e8400000e7c00000e6c, 0xf0c00000efc00000ef400000e94, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f84]
private def c_5_0 : List Nat := [0x6b97682130c5096e750202842740383594ba0029d8e4ca1000d4791a500807233a605c9718888ea1204821a541001e46881438cc446f11000683953d0001285e21022d70035cd46a, 0x2c11916580011c968b6300e8a0058ca201048150430754250d2e215da0c2f425b8100e0a06b2a88003aa103d4300504b8840c065114100305045d0c212820058ca20104812e98282, 0x1987cde0b000182ccc51800b8c42ba8d84470b025a409002050e4723801ae5c58ca20104811a826673c8d080721725c5ebb11048b0b63112c12a656a78be03230c95022005154cad, 0x11000e6821007800ba58ca20104811aa880b5e211aed6340528074419e4e02305801754458ca20104811a8b8791a500e4226b0bc82684b9d2861e0482016c24c95d1a494628d0287, 0x3541204e57339dd00675bb40c0058ca20104811a9740b39a228619110d2807217079ac68208bd781f0b069004a288c94cad3d018848c4f9249e990300102871987cde1f001e4e01e, 0x9422104063e858b848421c828206b2ecce2353964b494058014528351e47216340514e7e2905801283528872d65519d6ea7270d4a0364e858012841018fabc55918160058bba5100, 0x3511468790a0000cfa941a944f67cbe01600941aa52b18001944717b4ae04f896419f32d83bee5d087e4be16fd05cc218fe6b919567e088180006941f5048805864fc842302c000b, 0x39359844117820d8090480030140f81968081a849acc23480996bd2a0d8000b032f8aa44530d4000b034a0d481220ccf01f00044d0d608800280b034a0d540539e4ac160002c0d28, 0xe93400e57312400e9763a89000088602872773c1a2f2043cd642e23800300b034a0d45c231e46839a011c22a42b824801256910a2b654a009a0e1ba78120008862506a05970f234, 0x97cc0ce12171006ae17138c8c5856ad89635001d460314b844000b034a0d5369486028720b0446c097191c90e873925b0d995cdc9adb963725ade9737e5f3017101c4e104800e079, 0x2c0caf601108e00034a26c119b8943a9a208001728350d073404704dac17208bcd836000240d280a1c8224d1a8d400140f9c82c0b034a0d53694b61b32b9bb6e58dc96b7a5cdf, 0x9e4927b259f49a7f2716899a209004823e35000246a362082c0d28354da532b9bcb25b2e97cc26213a115808b79913015349aa608e1227a40fe1c2321838000581a506a220ccf04f, 0x9302400090581a506a9b3cd16039bbc892f073921d0030002c38130a07c24036329896030002c2d4202070000b034a0d53604870927573ba090ee7847270f28f4e5e6359d48a7723, 0x704c665339a8481200090b47e6d09002506a05819dc487439c9212368e884c42698c260463848000b180998860a12382614090001606941aa6d1c9bc78ea3516c89a323134924f25, 0x1cc27f2f9f02492e774121dd389ece6793a9d80c0128354da532b9bcb25d2d0480006090180012180a058e42e048001606941aa520977121d0e724b61b32b6dcb1b92d6f4b9bf2f, 0x3502c92e774121dcd06b00ce67508899a268091156e4e0a1a58055222982800058197eac21850000b03238ac4734ab97e43090001606941a8281f0d20086323b824000b034a0d536, 0xa4dc3803440244a0d4701d861709048000b034a0d4451a131341c004a0068804864160635124e6e774121dc75088505ad1133541a1647114689a0a0000d2835158729a0b0000d28, 0x11b3ce80505801e67304801e86a03002500301802526a0302c06e9953a092e7018000d289b0526e1c09058068e0e80c01289b0526e1c01a2012165ba691c176b0b8806b018025136, 0x109d0280001c3cd4f77b125cee874baddaef788242230498491018011e59e3e30d08240001c3cd4f77b0640a79678f8c142090021e6a7bbd892e7743a6827208879e6301024d8202, 0x76bbde209058d0989aa0888e0111808126c10108d9e74028240003879a9eef624b9dd0e975bb5def10482c2472470510488a18641600879a9eef624b9dd0e90c0110875a1b3d8207, 0x880910730f0646079498f80ab76424852020000e1e11353ddec0924b9dd0e98040e0b0784c28310c8682d2297010c526020000c410e3c89c7cb705800070f353ddec4973ba1d2eb, 0x743a6000981c160f09850080b0c058610875a1a452e5710b257028010021e6a7bbd8e4701a02c0002879a9eef624b9dd0e941220e7430c9c84434028000609879a9eef624b9dd0e9, 0x43cd4f77b009b0d96d10c368f0a000070f353dded211a80a3b1c6c365b4452626824008c010120001c3cd4f77b4846a028ec71b0d96d5091c3e2293134050000e1e6a7bbd892e7, 0xa81400030282e1e6a7bbd804d86cb6a42358ec7221118944e29158b45c128803b3c24140d9650a0c6185c2aae5a92818000183418a05a8f018004d0581a176186c00035fa6c7816, 0x4a97c0a0001c3cd4f77b4846a026c3663ada8e01458250eadc040001c3cd4f77b009b0d96d4846b1d8e442231289c522b168b82c0a094401d9e0c1a0f876143b1656ebf068f18677, 0x419d04612000603288060000c0b0580006021c8fa80c77a9c40a2504c6a361d2a16d9ac03302c00030131c4b1a8d8757e6660338aa090000c04056697d9c961581400030119854ce, 0x58247866151b81e142b40202256a280c40f00018060b1e0a8dc0f3326936c01296e03000a0000606010f0ccce53b1c701212c6634098d874b6c00480016e43884418793d9f08a1a, 0x58f0cc0907b90e211061e4f6560f050104c578ccf81a419d046080002c06e480030f27181c160f0985430b8b904191aa080000c0c0b1e199a8a032989aab8041757214000180602, 0x10c86ea50a0000c0305998780816390e211061ec12a007a84f80e040000c02198e14c0f0000c162c72044187904a5c5e2911acc12000182c58e408830f2201709d64090000c0406, 0x5b51423d090000606058b03a162d83822000181816c04e0f41c000300ce2091e83c12000102c220c041c4287b3c9f0241a3a08d065653825421507024000b0300940c51b8540006, 0x2dd8e0109000100900a9c0ae438d048a1100024045600d0402000402ce00900021c8f504820000605809b0d96d075b69a6e095ba090000c100916046010112b4cc412040000606, 0x4201424d86cb68fc7d23014000b030240a110b038b6ff06179834339848000b0302422160716dfe5e418140e120681014ca02800120b03020221607178b6127fa0c1ab802d08e205, 0x6da69b84c6e8340008060391007471f8fa52068000a0b0485c02074d30c1a07000301c846d208fc7d23040000e0483018000280c1210070002205028000c09058581c5b2f3fd820c, 0x4d220141302308020006038e20c000300cd86c83000050402c120d098311c0102269840a060001c0c081f8a45358030000b013688adb4d37098dd080001c0805809101003a381a45, 0x30f4040000810169c008000e0101090020002820168901000160104018048a4b0e002000202c0a9b038000c03060f02805000241c0c025048a0400004108e02000160e028240207, 0x808180f008000203]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 480904 515440 autsM_0 autsA_0 autsB_5 specs_5 [] 9 9 511 63 160 41 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 515440 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_0 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 1039008) = true := by decide
private def ptags_6 : List Nat := [0x5e4810005e2810005e6710005e4710, 0x5a491000564910005e2910005e6810, 0x5aa910005a691000526910005e4910, 0x5e2618005e9310005eb210005ab210, 0x5e6618005a6618005e4618005a4618, 0x5e4918005e2918005e281800568618, 0x5e9318005eb218005e6918005a6918, 0x5e6520005e4520005e2520005eb418, 0x5e4920005e2920005e4720005e2720, 0x5a462800564628005e2628005e6920, 0x5e4828005e282800568628005a6628, 0x5eb428005e9328005eb228005e6828, 0x5ab230005e6730005e4730005e2730, 0x5eb248005eb438005e9330005eb230, 0xb9062010910620108906201005e9348, 0xa446201094462010b94620108946201, 0xb9882010bd862010b4462010ac46201, 0xb44a2010ac4a2010a44a2010944a201, 0xb44c2010ac4c2010a44c2010944c201, 0xb5222010ace22010a4a220109ca2201, 0xa44e3010b9ca301091ca30109c88301, 0xa4a230109ca230109c8e3010ac4e301, 0xba0c4010920c4010b5223010ace2301, 0x9ca25010bd925010ba4e50109c90401, 0xba50601092506010ace25010a4a2501, 0x9c926010b4526010ac5260109452601, 0xace26010a4a260109ca26010bd92601, 0x9c907010ba50701092507010b522601, 0xace29010a4a290109ca290109ca2801, 0x240000000c000000040b522901, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1d4000001cc000001b4000001a4, 0x56c000005640000055400000334, 0x7740000059c0000059400000574, 0x7bc000007ac0000079400000784, 0x8a40000089c0000089400000884, 0x90c000008ec000008dc000008c4, 0x9b4000009a40000099400000914, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xbb400000aec00000adc00000ac4, 0xcfc00000ce400000cd400000cc4, 0xde400000ddc00000dd400000d0c, 0xe2400000e0c00000df400000dec, 0xef400000eec00000e4c00000e3c, 0xf1c00000f0c00000f0400000efc, 0xf4c00000f4400000f3400000f2c, 0xf9c00000f8400000f7c00000f64, 0xfcc00000fbc00000fac00000fa4, 0xfd4]
private def c_6_0 : List Nat := [0x81003a818e94a2b0b6d2bfb703060300c1babdbbbc0600b60306b10300646f31b100be06060003b10300768d171064d200162b3e8d003a3c3e1e7600768d3a3a, 0x231e1b5e59211c55543737003c441258004d4e0f0f00033d496a1576571b41590d424c13130057581c5700030e94414b404a1515000e0f4f9400039a8e000395, 0x7711003a960c00033d1337153f4d0f761b41591c5a11674c0b0c740b0003133d1576571b410d424c111500033d371576571b410d424c113700033a3d3f0f5876, 0x496f643235126c1433561200033e454500450f543c1f4500803b5400034949003a904a00030f0e944b474a462a4200038f370003981c003a7815003a9713003a, 0x60600c1c2490003c0350003b833000b8e9b810c131c374a11157a7c7e7f424954451217323200382466443532000b8e9b810c131c374a11157a7c7e7f424516, 0x131c4217553c56003a235500320b810c8e9b131c374a3335490654070700030707009ac5079c9d9e9fa0a134674c08070007990700be664b0707003ac454003a, 0x4a423c3e27292f611f2a5b27005e6f2c2a0062602e29003a2127000b810c8e9b131c27290d0d00034c4834286c60292900034b4734276d612a27000b810c8e9b, 0x3e45290d2f6327612c0700070b8e9b16270d122e1712007273392e0007656a6b56366427000b8e9b3207560d6a6b362764160700320d07560b810c8e9b131c37, 0xf2b040e714f051200033a3d82838485868788c0cc89cbc3c9c40c0d1100b6c6938f92910d00c7c80c00033d0b00818e0b0c9b1113151c377a424a7c7e7f0712, 0xf151400033a3d82838485860e944f41401d53213101025c0405701500033a3d82838485867613575e1b2318594458141a6814003a2131441300033a261e445c, 0x30c0c003ab8c0b9c149cac4c90d0c0c00070b111b11003a03128283148485868788898a1b8b76131c5e2e181b003f8c1c000fcd090eb14f0405711b000314, 0x53172700033a0f2131015c6e041d003a7778797b7dd209b1042b055e0102701c00030f0a00073335110cb91b06cd0a0600030a0a004d4ebe72730a0a0003cc1b, 0x944f1c8f4746903027213101025c0405700200033a0f1ca3aca4ada5aea6afa7a8a9aaab0127261e2b5c1c00033a7778797b0f0e4f7d1c1d27261e2b5c1c005e, 0x612d1d5d1d001f225e1d00071c0b14121c0007021c3e37294a2f13612a1c0003151c003a7778797bd2b27db3b5b41500070a02050e0007150b120500033a0f0e, 0x280f00cd0822003a0d0d000350200003941f0007763c3e37294a2f201e61931f551cb15d2d1c00031e1e003a8f92911e0007060e763c3e3755294a1c2f20b16e, 0x1095eb12b01008db1085c3c101900383b23743925755108191a430800c72101095e6f2b22008db1245c3c102100030f0f003ab15e2131440f042201cf5f6952, 0xb121180505003a08050007010a0e05333506b9c109b1160400071d1c0a1f0e0905203335930cb9c1491b1eb154ce12040dcf0f01d05bd101003a010100c72219, 0x261020009082f0a000802290900040506270800030407130400020b0600034a0300023703000507120214020003021502000701043335931106c1b910161e44, 0x20605011701000703060108090402b1162d712a02000a]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 480904 1039008 autsM_0 autsA_0 autsB_6 specs_6 [] 8 8 255 63 126 30 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1039008 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_0 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,1,2,5,6,3,4],[0,1,2,5,6,4,3],[0,1,2,6,5,3,4],[0,1,2,6,5,4,3],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3],[0,3,4,1,2,5,6],[0,3,4,1,2,6,5],[0,3,4,2,1,5,6],[0,3,4,2,1,6,5],[0,3,4,5,6,1,2],[0,3,4,5,6,2,1],[0,3,4,6,5,1,2],[0,3,4,6,5,2,1],[0,4,3,1,2,5,6],[0,4,3,1,2,6,5],[0,4,3,2,1,5,6],[0,4,3,2,1,6,5],[0,4,3,5,6,1,2],[0,4,3,5,6,2,1],[0,4,3,6,5,1,2],[0,4,3,6,5,2,1],[0,5,6,1,2,3,4],[0,5,6,1,2,4,3],[0,5,6,2,1,3,4],[0,5,6,2,1,4,3],[0,5,6,3,4,1,2],[0,5,6,3,4,2,1],[0,5,6,4,3,1,2],[0,5,6,4,3,2,1],[0,6,5,1,2,3,4],[0,6,5,1,2,4,3],[0,6,5,2,1,3,4],[0,6,5,2,1,4,3],[0,6,5,3,4,1,2],[0,6,5,3,4,2,1],[0,6,5,4,3,1,2],[0,6,5,4,3,2,1]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18), (2,19), (2,20), (2,21), (2,22), (2,23), (2,24)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 1014192) = true := by decide
private def ptags_7 : List Nat := [0x5e8d50005a8d50005a6d500003e04b, 0x5e6f50005a6f50005ead50005aad50, 0x5ab350005a9350005e9250005aaf50, 0x5a4e5800564e5800524e58005eb350, 0x5a8e58005a6e5800526e58005e4e58, 0x527058005eae58005aae58005e8e58, 0x5ab058005e9058005a905800567058, 0x5eb258005e9258005a9258005eb058, 0x5eb358005ab358005e9358005a9358, 0x56506000525060005e4f6000524f60, 0x5a9060005e7060005a706000527060, 0x5ab260005e9260005a9260005e9060, 0x5ab360005e9360005a9360005eb260, 0x5a9268005a8e6800524e68005eb360, 0x5e9270005a927000524f70005e9268, 0x5ab278005e9370005a9370005ab270, 0x5a9380005e9280005a9280005eb278, 0x610820005108200041082005e9380, 0x4a102000421020005d0820004c082, 0x4c102000621020005a10200052102, 0x4b202000432020006e1020005d102, 0x4c202000632020005b20200053202, 0x5d3020004c3020006e2020005d202, 0x6190a0005990a0005190a0006e302, 0x4298a0006e10a0005d10a0006990a, 0x6e18a0005d18a0005298a0004a98a, 0x6e1920005d1920006e28a0005d28a, 0x6e32a0005d32a0006e3220006e212, 0x111c000011140000110c00001104, 0x1144000011340000112c00001124, 0x12240000121c000012140000114c, 0x143400001244000012340000122c, 0x14540000144c000014440000143c, 0x155c0000154c000014640000145c, 0x16840000167c0000165c00001654, 0x20f40000188c0000188400001764, 0x212c0000211c0000210c00002104, 0x222c0000221c000022140000213c, 0x298c0000298400002234]
private def c_7_0 : List Nat := [0x809c0b8e24068972812e2f868575786c796700897a06046706000a8e8f498e0071727490475e0403689c002e2f6390000a9147922e468d00900a0a000a8d0a, 0x808248832e4734000a8d7a80890b06504b46233432355e2004612000620e7d4d7b3500800b8e8935335e6204032423682300800b9c8e2406675e620330316c06, 0x80484f914792462f52010d4a1659564e3b285301000a80011358544c3b295501000a80829634352e2f864f5284130d974913000a804d473e3f1e125a490d3500, 0x6d11000e9710000a9147922e2f9364949539386c04000a204b46920391230b5003000a92918980105e04036c03000a9291898a80818c868b8511106d10000a20, 0x30316d23000a010306479c4a205559271753133d20000a0103064a96919298470425669c201153275c284e171316376020002e2f6d13000a3b3c1046992e2f, 0x40400870b880304000a1e214903000103010003069c044725200c1155272403000a8e5b2445446940417024000a0696919298118e58243f3e29110023136229, 0x7a7c7d1a1c5c1c007a7c7d3416571a1c5c20007a7c7d14165916000a4b461e0e1f834863814d33500c9a590f11000f9b0f007a90513031630b000104060080, 0x5b181b000c0d521b000a4d55275313593d17002071727a7c7d1b170b1513235113007a4d5990131717007a7c7d741c1d1b6e1517591b007a7c7d555c151d6e1d, 0x10a71728e0322900b764d04771258544c3b3c2a2b6e04000a041b96110c8e0322126090635854053110185f6b193664263a6a6f0904000a114d552f27171b8e, 0x1e0e1f04767702000a464b4d55322d2c50049a590f04000c0d5d04000a010671040c7c13177d7e163b050b53302822605c0243426508077002007a7f51050006, 0x107070080034d07003403140d070300737480575a1a15550700040102200500040a46040004011e0400040183040002068204007102020006010a72024b4611, 0x701042e01000206011b010005040201030200050204]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 480904 1014192 autsM_0 autsA_0 autsB_7 specs_7 [] 8 8 255 63 69 29 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1014192 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_0 hmB_7 chk_7

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_6 G hModel
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_7 G hModel
