import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 129696) = true := by decide
private def ptags_0 : List Nat := [0x5d04b0003d04b0007304b0003704b, 0x7614b0006e14b0007314b0007904b, 0x3c0630006e24b0007924b0007a14b, 0x1c00f28b1c00f18b1000f18b00078063, 0x396710005d4710005147101803538b, 0x5d871000518710005d671000516710, 0x520710005de710005dc7100051c710, 0x5a471000564710005e2710005e0710, 0x568710005a671000526710005e4710, 0x51881000516810005d481000514810, 0x5dc8100051c810005da810005d8810, 0x5a48100056481000520810005de810, 0x568810005a681000526810005e4810, 0x4d691000396910005d4910004d4910, 0x5da910004da910005d8910004d8910, 0x5de910004de910005dc910004dc910, 0x5a491000564910005e2910004e0910, 0x568910005a691000526910005e4910, 0x568a1000526a10005daa10005aa910, 0x520b10004e0b100051cb10004dcb10, 0x520c10005dec100051ec1000526b10, 0x526e1000526d1000526c10005e0c10, 0x5a9310005ab2100052701000526f10, 0x554618004d461800454618005ab410, 0x558618004d86180045861800456618, 0x460618004dc6180045c6180045a618, 0x5e4618005a461800564618005e2618, 0x5a861800568618005a661800526618, 0x4568180051481800454818005aa618, 0x45a818005188180045881800516818, 0x4608180051c8180049c8180045c818, 0x5e4818005a481800564818005e2818, 0x5aa81800568818005a681800526818, 0x456918004d49180049491800454918, 0x4d89180049891800458918004d6918, 0x45c918004da9180049a9180045a918, 0x5e2918004a0918004609180049c918, 0x526918005e4918005a491800564918, 0x49aa18005aa91800568918005a6918, 0x526a1800564a180055ea180051aa18, 0x51cb180049cb180045cb1800568a18, 0x526b1800564b1800460b180055cb18, 0x55ec180051ec18004dec1800568b18, 0x564c1800520c18004a0c1800460c18, 0x564d180045cd1800568c1800526c18, 0x526e1800564e1800568d1800526d18, 0x56501800568f1800526f1800568e18, 0x5a9318005ab2180056901800527018, 0x4565200059452000454520005ab418, 0x45a520005985200045852000596520, 0x5a0520004605200045e5200045c520, 0x5e4520005a452000564520005e2520, 0x5aa52000568520005a652000526520, 0x49c7200049a7200049872000496720, 0x5e4720005a472000564720005e2720, 0x5aa72000568720005a672000526720, 0x456920004d49200049492000454920, 0x4d8920004989200045892000496920, 0x4dc9200045c920004da9200045a920, 0x564920005e2920004e092000460920, 0x5a692000526920005e4920005a4920, 0x59aa200045aa20005aa92000568920, 0x49cb200045cb20005a6a20005a4a20, 0x5a6c20005a4c20005a6b20005a4b20, 0x5a4e20005a6d20005a4d200045cd20, 0x5a7020005a5020005a6f20005a6e20, 0x454628005ab420005a9320005ab220, 0x558628004586280045662800554628, 0x4606280055c6280045c6280045a628, 0x5e4628005a462800564628005e2628, 0x5a862800568628005a662800526628, 0x4588280045682800594828005aa628, 0x59c8280045c8280059a82800598828, 0x5a482800564828005e2828005a0828, 0x568828005a682800526828005e4828, 0x45cb28005aaa280055aa28005aa828, 0x460c28005aab2800460b280055cb28, 0x5aad280045cd28005aac2800560c28, 0x5a9328005ab228005ab028005aae28, 0x556730005d473000554730005ab428, 0x5da7300055a730005d873000558730, 0x5e073000560730005dc7300055c730, 0x5e4730005a473000564730005e2730, 0x5a873000568730005a673000526730, 0x55aa30004daa300045aa30005aa730, 0x55cb300045cb30005e2a30005daa30, 0x460c300055ec30005e2b3000460b30, 0x5e2d30005e2c30005e0c3000560c30, 0x5ab230005e3030005e2f30005e2e30, 0x5daa380051aa38005ab430005a9330, 0x51cb3800568a38005e4a3800564a38, 0x560b38004a0b38005dcb380055cb38, 0x526b38005e4b3800564b38005e0b38, 0x520c38005dec380055ec3800568b38, 0x568c38005e4c3800564c38005e0c38, 0x5e4d38005dcd380055cd380051cd38, 0x568e38005e4e3800564e3800568d38, 0x569038005e50380056503800568f38, 0x59aa40005ab438005a9338005ab238, 0x5a4a40005e2a400059ea40005daa40, 0x51cb400045cb40005a8a40005e4a40, 0x5a8b40005e2b4000460b400059cb40, 0x5e0c40005a0c4000520c4000460c40, 0x5a8c40005e4c40005a4c40005e2c40, 0x5a8d40005e2d40005dcd400045cd40, 0x5e2f40005a8e40005a4e40005e2e40, 0x5a9340005ab240005a9040005e3040, 0x5daa48004daa480045aa48005ab440, 0x45cb48005e4a48005e2a480045ea48, 0x5e4b48005e2b4800460b48004dcb48, 0x5e2c48005e0c48004e0c4800460c48, 0x5e2e48005e4d48005e2d48005e4c48, 0x5e3048005e4f48005e2f48005e4e48, 0x5ab448005a9348005ab248005e5048, 0x5e4d50005a4d5000564d50005e2d50, 0x5a8d5000568d50005a6d5000526d50, 0x5a4f5000564f50005e2f50005aad50, 0x568f50005a6f5000526f50005e4f50, 0x5a9350005ab250005aaf50005a8f50, 0x5a4e5800564e58005e2e58005ab450, 0x568e58005a6e5800526e58005e4e58, 0x565058005e3058005aae58005a8e58, 0x5a705800527058005e5058005a5058, 0x5ab258005ab058005a905800569058, 0x564f60005e2f60005ab458005a9358, 0x5a6f6000526f60005e4f60005a4f60, 0x5e3060005aaf60005a8f6000568f60, 0x527060005e5060005a506000565060, 0x5ab060005a906000569060005a7060, 0x5e2e68005ab460005a9360005ab260, 0x526e68005e4e68005a4e6800564e68, 0x5aae68005a8e6800568e68005a6e68, 0x5e5068005a506800565068005e3068, 0x5a906800569068005a706800527068, 0x5ab468005a9368005ab268005ab068, 0x5e4f70005a4f7000564f70005e2f70, 0x5a8f7000568f70005a6f7000526f70, 0x5ab470005a9370005ab270005aaf70, 0x5ab280005ab478005a9378005ab278, 0x910620108906201005ab480005a9380, 0xb1062010a9062010a10620109906201, 0x994620109146201089462010b906201, 0xb9462010b1462010a9462010a146201, 0xac462010a44620109c4620109446201, 0xbd862010bd462010bd062010b446201, 0xa9882010a1882010998820109188201, 0xbd482010bd082010b9882010b188201, 0xb44a2010ac4a2010a44a2010944a201, 0xa44c2010944c2010bd4a2010bd0a201, 0xbd0c2010bccc2010b44c2010ac4c201, 0xa4a220109ca22010bd8c2010bd4c201, 0xa48830109c883010bd662010ace2201, 0xbd883010bd483010bd083010bcc8301, 0xa9ca3010a1ca301099ca301091ca301, 0xbcca30109c8a3010b9ca3010b1ca301, 0x944e3010bd8a3010bd4a3010bd0a301, 0x9c8e3010b44e3010ac4e3010a44e301, 0xbd4e3010bd0e3010bcce3010a48e301, 0xace23010a4a230109ca23010bd8e301, 0xa20c40109a0c4010920c4010bd66301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xbd4c4010bd0c4010bccc4010a48c401, 0xbcd04010a49040109c904010bd8c401, 0xbd664010bd904010bd504010bd10401, 0xa24e50109a4e5010924e50108a4e501, 0x9c4e5010ba4e5010b24e5010aa4e501, 0xbd0e5010bcce5010a48e50109c8e501, 0x9c925010b4525010ac525010bd8e501, 0xbd525010bd125010bcd25010a492501, 0xace25010a4a250109ca25010bd92501, 0xa25060109a50601092506010bd66501, 0x9c906010ba506010b2506010aa50601, 0xbd506010bd106010bcd06010a490601, 0x9c926010b4526010ac526010bd90601, 0xbd126010bcd26010acd26010a492601, 0xa4a260109ca26010bd926010bd52601, 0x925070108a507010bd666010ace2601, 0xba507010b2507010aa507010a250701, 0x9c907010b45070109c5070109450701, 0xbd907010bd507010bcd07010acd0701, 0xa49270109c927010b45270109452701, 0xbd527010bd127010bcd27010acd2701, 0xace27010a4a270109ca27010bd92701, 0x9c928010b452801094528010bd66701, 0xbd128010bcd28010acd28010a492801, 0xa4a280109ca28010bd928010bd52801, 0xa4a290109ca29010bd668010ace2801, 0x72883110628831105a883110bd66901, 0x728a3110628a31105a8a31108288311, 0xb3143110b2d4311062ca3110828a311, 0xb3163110b4143110b39431108394311, 0xb3983110b3583110b3d63110b356311, 0x728c4110628c4110b41c3110b3da311, 0xab944110ab144110aad4411062cc411, 0xabd64110ab564110ab164110ac14411, 0x62d45110ac1c4110ab984110ab58411, 0x92d46110941c5110931651107314511, 0x839461109314611073146110b2d4611, 0x93166110b4146110941461109394611, 0xb358611093586110b3d661109356611, 0x62d44190941c6110b39861109398611, 0x83944190bb14419073144190bad4419, 0xbb564190bb164190bc144190bb94419, 0x5a8e5190bc1c4190bb984190bbd6419, 0x62ce5190828e5190728e5190628e519, 0xbb145190bad45190838e51906b0e519, 0xbbd65190bb565190bb165190bb94519, 0xb2d4719062d47190bc1c5190bb98519, 0xb394719083947190b31471907314719, 0xb3d67190b3567190b3167190b414719, 0x629062105a906210b3987190b358719, 0xa3146210a2d462108390621062d0621, 0xa3986210a3586210a31662108394621, 0xab148210aad4821062d48210a41c621, 0xab568210ab168210ac148210ab94821, 0x629272905a927290ab988210ab58821, 0x6ad2729062d27290829272907292729, 0x9b58729062d47290731272906b12729, 0xa314929073149290a2d4929062d4929, 0xa3989290a3169290a4149290a394929, 0x72928310629283105a928310a41c929, 0x7ad283106ad2831062d283108292831, 0x839283107b528310731283106b12831, 0x93568310941483107314831083d2831, 0x62d49310941c831093da83109358831, 0xa314931073149310b2d49310a2d4931, 0xa4149310b3949310a3949310b314931, 0xa3569310b3169310a3169310b414931, 0xb3589310a3589310b3d69310b356931, 0x629283905a928390a41c9310a398931, 0x6ad2839062d28390829283907292839, 0x62d483907b528390731283906b12839, 0x839483909b148390731483909ad4839, 0x9b5883909b5683909b1683909b94839, 0xb2d4939062d493909c1c83909b98839, 0xb4149390b3949390b31493907314939, 0xb3589390b3569390b31693906b16939, 0x73149410aad4941062d49410b398939, 0xab169410ac149410ab949410ab14941, 0xac1c9410ab989410ab589410ab56941, 0x51082000490820004108200039082, 0x43882000690820006108200059082, 0x638820005b882000538820004b882, 0x6c8820005c882000540820004c082, 0x3a1020006e0820006d8820006d082, 0x5a102000521020004a10200042102, 0x53902000439020006a10200062102, 0x541020004c102000639020005b902, 0x6d9020006d1020006c9020005c902, 0x4b202000432020003b2020006e102, 0x6b202000632020005b20200053202, 0x63a020005ba0200053a0200043a02, 0x6ca020005ca02000542020004c202, 0x43b020006e2020006da020006d202, 0x4c30200063b020005bb0200053b02, 0x6d3020006cb020005cb0200054302, 0x543820004c3820006e3020006db02, 0x4990a0004190a0006dc820005cb82, 0x6990a0006190a0005990a0005190a, 0x6c90a0005c90a0005410a0004c10a, 0x4298a0006e10a0006d90a0006d10a, 0x6298a0005a98a0005298a0004a98a, 0x5b98a0005398a0004398a0006a98a, 0x5c98a0005418a0004c18a0006398a, 0x6e18a0006d98a0006d18a0006c98a, 0x4c28a00063a8a0005ba8a00053a8a, 0x6d28a0006ca8a0005ca8a0005428a, 0x5438a0004c38a0006e28a0006da8a, 0x4b992000439920006dc8a0005cb8a, 0x4c192000639920005b99200053992, 0x6d1920006c9920005c99200054192, 0x53a1200043a120006e1920006d992, 0x542120004c21200063a120005ba12, 0x6da120006d2120006ca120005ca12, 0x5cb92000543920004c3920006e212, 0x53a9a0004ba9a00043a9a0006dc92, 0x5429a0004c29a00063a9a0005ba9a, 0x5439a0004c39a0006e29a0006d29a, 0x5bb2200043b220006dc9a0005cb9a, 0x5cb22000543220004c32200063b22, 0x6e3220006db220006d3220006cb22, 0x6dca20005cba2000543a20004c3a2, 0x4c32a00063b2a0005bb2a00043b2a, 0x6e32a0006db2a0006cb2a0005432a, 0x6dcaa0005cbaa000543aa0004c3aa, 0x6dcb20005cbb2000543b20004c3b2, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x1dc000001d4000001cc000001c4, 0x5540000033400000204000001f4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x89c0000089400000774000005fc, 0x8c4000008bc000008ac000008a4, 0x904000008f4000008ec000008dc, 0x9a400000994000009140000090c, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xabc00000ab400000a6c00000a64, 0xbb400000aec00000adc00000ac4, 0xcdc00000cd400000bcc00000bc4, 0xdd400000d0c00000cfc00000ce4, 0xdf400000dec00000de400000ddc, 0xe2400000e0c00000e0400000dfc, 0xe5400000e4c00000e3c00000e2c, 0xe8c00000e6c00000e6400000e5c, 0xf0400000efc00000ef400000e94, 0xf3c00000f3400000f1c00000f0c, 0xf7c00000f6400000f5400000f4c, 0xfa400000f9c00000f8c00000f84, 0x10140000100400000ffc00000ff4, 0x10340000102c000010240000101c, 0x105c000010540000104c00001044, 0x10840000107c0000107400001064, 0x10b4000010ac00001094]
private def c_0_0 : List Nat := [0x3be83a354989284a1159108d92f0000b6979262520b892d288d3498001178ef1de002555040b89712a05b4ab4163cd068f89392791ba0e00117c7ba0c00117c7a8f20023cc9b45e8bc0023f4801be828004b69742dd04, 0x103438002764f88f85fa414f208d1f00045f31a868009392de6401ea18078002c852e49a86000a0f1e68347d8ff2043487d506ad684d0a066a71592ce29b42c0022f1b34280022f19b4240024e49e46e8400021442d4810a, 0x4f06296ba771354480026a24d32665cc7a1b442664c5a2330e40d100011e6655068ff1f68880047c8c13d27b062b9d74081a200011f50ea1e8f80050f4821702ea5da1e0011f0bf1809e12027704943c0023f4b80c573ae8, 0xa244f16ca500894540027e4d544c8c2c429eaf8b228857ab08b2abc50e3d68a00038cbb56c2bd38eb5d5e14f29e002892795b2b21351294fc462899c8136b5d5e2784fa53c4cac25ac536898005b0af4a55130006256c2dd, 0x8e7217680f000a995393c53eb6689023524b596ea7601e62d3b80f000b5e8b2d904662d6ed1700011023ae15c04aa8b00046a079645104600c68a26554ca9e8ad12278b652805b4ba11d76ae03904a970d15000995532a7, 0x52aaf8e382452945c0049da289152da5c0b89409d9175509252b0d2292a1948261216a1d3106da2a00117c9ea280011a81e4d4b228800f49a4a68a00f0014551a81e5914411b031a28a995393c4a016d2ed1701e03c0000f, 0x4345c18aaf2932ae3f4ac90120a41c8490b21a43d180b69412b11790a00127a5522d460002c44fd45e8b800a2e16c2224f4ba4ec8b05c54a921271181a6af9612472cb45c0049da289409d91755093d2b13c086525272ed, 0x91733a44c8aa2e00267c8c9872e25ccc499d45e66cbb9972f25f4bd99c00117cbfa2e00117cba99c00117cce91800117c8b91600117c8c90e0023e2562c845d60a6f0d61b93d479a0d2180000f46a07a4ea36a291e683515, 0xa0e42c8190449a41c844be9bc9d917548af8e325f0014612fa7d4e8305302751ba97c000c04c0429249640dcb0a8c0004832193d27b1812180006b12cafa4300059249a4348d99d21e44c8b914b240011890c52646c87, 0xb69742e260230b255284408eb1176aa206272171aa35c84a92f800276a9154a6e2788e55189a592001418315881115f164510af561165578a1c7aa600008d4078219812140f5175060c5622c990d1e68325f8f91fe3ea5f, 0x3560bc93ae451e8e8850834c4a100027e3907196a2b9a2f4615fa842923d26728f4c89c03fa84000594a6a565b45268c0005a6ae0a6d170009f82d8304baa3d7310a08811d42aed5a6ae0e414d5a8b240023501e0840f25f, 0x25249973ae3000119769c854ab249da6d4dc2696480008cbb5511c8278a956480055eb8d73118544a9495a840008d52fa7e062a11731ab5caba9471ac5c8a347aa5f0008d40f00f04297d3f031592abe60485508bb5729c7, 0xa2e0009e93c553214002304ca0854200046a07a42a5f4609152da5c0b8a128baa3a309bc9d93c55297c0006b17e9253e90a18098a8c000230a0d72ae306545c0012924cba17280008cbb4e42845924a4932e35d00c942000, 0xa309153f0210621fd492e612d46c0005c4de8d08526290aa8c232ed13498d370d4a360011a80f4bea100f25c042a4a8ba6f4c92148523948f4644a86f55a1f841a8ba340013226f4c69b86a5190002fc4b27d54a30242a6d, 0x99d1fd41c8124d4700049d54ca9d26d1ba289402da4f4ba17123919236b0561149582001532a727946c0023501e97d4201ea3546d2da5d042a4a8b8434de99176aa490a35151a6d5202606926ca340011a80f4bea102e51b, 0x48249a64ccb98f4466650d90331661c8600007a6082148a96d2e14c0b8a0e4312699332e63d1199943640cc59872180051d4b69726085ca38906608009814712085b4ba9002e09548e1bd5ea5522b47400479a0d1f23e915, 0x47417069a394be0011a81e01e97d4248617e98d3e8c04c530410a9212cb993f5180b69751d05c1a68e4078000621fd732e60009152da5ca3017260800a3497d1a80f5093080f26421498960c8652408522a5b4b85302e283, 0xa309252986e5ccae1490461b4a85340d39840005fa7d18098807a632128d40f25fa30924372bf508b995529290d30800021062b224300017e9f4370c04c498c07d171e0bb48aabd50c59879abc5cc0028da505080002da5d, 0x65458001660e0b09339490440916e8700008d40f4c246e99410c86a24b668d51e54ca9d4205b4bb458239c85db3080050c992ba173d1135920565d1e0009e93d8c0a3400007a3503c2fd31a7d212301314c24b69712685c, 0xa4200007a3503c086435125b3481280cf27692527917086aa96c00003e10d6c04300016c2224f5543388b248a400011a81e93b4526100f4b69702e25019e4ed24aa849e45c8d13c4a61c28b12851e4a551ac9a3e001582b1, 0x94b48e6b00045f2929180046b4852805ba4097527a9619c08d242634e8b303888255d480004d09a53740022f9ad35e6d4d89ac0026ecdb9b9370004d09bb3740022f93f48800031a429402da4f19c49d4752100033c9428f, 0x5540c66f8004dd21460a6d9ac0026100f46a07a8fad89acb60004d617e98d3e8ce180aa127a684c416c6fa504ce4f26b00046b48670ac49532a24ed14a452811b4e09bf3726b4d49bb4806793b55093c2da4922e4695fca2, 0x54a9bc4cce00013596c23503d37c5fd1aa38a955209b9be0016c00f46a07931a7d4dc8e8848c0a3816d3da49a3137e6f8005b130807a3503c33c9dcd6a394685fa400b69268c4df9ac0016c23517e9f53706e57e45573283, 0x5b130807c8947b2285fd0fa3122d31a5390e33884c8d2929b924a835cc4a5552e6000b611a81e9ac086432c8a254328f51a47c8f8002d898403d1a81e98135a6f8ce52098c608bf4c49d68d0dda389d152ce0136bb66b000, 0x5254753580001e8d40f4c25b08f92da5c5cd1e68347c5c6b266fcd65463389da904c63044da625da3467026c47c00164ae59ad37c002a354a4ec9e2a99ac001372a4136b9400115506b8d728325c60011a81e47c96d2e05c, 0x1b7479730000b61712eae40004252e2470de9214085b1060bd1dae45d033e8d9265b00008510903c26976a6b476b242da5d49011837a474d60012da5c08cb240009838e4254810a03c33e8d8d24709ad330461bc9716c821, 0x4c8424852904c698935a6f5b03495480f0008f93210a4c403c84a904de4f4692a35449b04c2d80004288481e4d6b617325b0b88ed208cfa371e68347c22aaf14406f4d60000f2e447690467d1b5ccb980001ea3930010c86, 0x4de07935a5b4b8b602e2344d600242aa34da8f00f25c592bb44d0484dc8cc6a2d800142a618215b4b6cc52739888f93580045f1ea3d8d993d2e261c9d98b1f066cb998c8f25d4c70432ee604bc97f2f65f23e0008d407a3e, 0x4fab980000f4d74256c49da2942964279a24b9811a3b468a106f0cf2764a5452a84fcb109591822e53d5726b00008d2da5d0b608c0000f4d6b6284c9da294293cad64ecb74c5a775ae2617300093727066ad800003d4ba3c, 0x24e340002bc5585309629250326e4d80022c46d5cc9b000ae15c91990c0003586e570b200000fa152de61a6ba353111f25b4b88c06e2da5b6088a780001e9a9645095b0941420d025344d3f2c423045ca7abe1a0000600c1, 0x4ba8cc2e0df4640780026b17e9f4682e601ea5d1e26da2e07a42aa59c0bb5758494ba9002e23e4b80780026b5cc03c6850aa292de4ed094db21552ae529e2fe8ba7d9c0bb5511c85909247b4869364648dac2502531492c4, 0xba9380f00001e9ad730d003c53d352775b0126820475b2628c5add01e0000781e29e9a96c26b5cc9dc682ed5ac08d6c84913697519a780b837d1904900034135ae601e2fd3e81ea12b624ed14a149dd3c18b5b226576849, 0x5ce4f49323a5d4210248004b8a49624c025347141a3f4804552aa540de340005040b89702dc9d03c93927d1452c081492c4a424a418127506a39479181c034d42acf2365252a85d0003be84a9f03c1240051b276aa12793c, 0x2cc9548c0001de92941842a081712e031042b1068000a080cc2e80001f4102e25c0b61251e26a08a08562030062ab9638235b5429419494aa950b30490014102e25c0b603c24a3508a174680210409e54b2c75cc0c019a39, 0x27a0014113d21492c9e8004b8a096810a0628c95506f2949013c11827a0004a07d99932c8c0001de340a4caa231411572820b811c8525c4a88c92585b0429556986f0469011d0945cc9a5198d41a0002555040b89712a05b, 0x16c2e508a0b41c8da390de4f4a7cce5cc90e600210409e49e80045f1ea3dc9e96f30e69c9d9a53163e09498c1a663aaf0fa53c0005c2368e43785ba11414b350b01e1253e84408e1b575ab85563bc8b05d5243401013d, 0x4809f43493d0001702dd072cd4163cd06a111f63f93d4741bd19239485205218690faa0d5ad09066aa5591192320000784908811d758ef214a093203310826d712430008ca6194f99d31007a429803bc1090a4d4a248aa42, 0x4841244a48946c8fd2029691430645a7390f23a4849392a90c3506c490a0d4490924c351452a91a49ac0048847b25d2180008811d702420001707785ba0e0c15728208e4291924b48e10818919506a35240f655aae84186d, 0x1c0b555c0005d6b782383055ca88002e75d017441aae504ab47b2890004f42e0ef0b6ab94104408e4296223249691c10820084465682481ec42556aba51620c36a404fa1f52580027a97822ac4040aa82e0421de16e83ae7, 0x1ba92c000475404689e2ba542721258000b8978228421de16c9eac40420813585d50492d6810a596ba11924710246544a404fa4609e8000b69214483055ca08220471eca8976ab851200022830062ab9410d05a011c7b023, 0x4bc10a8213d5c81147785ba0e25244a3647e902450c191721e46c8e92092c180311a0a3d6810a04691d6e9191c092135800588aa8108202c89a48ba4b58e0cd73c9392a90e4c06c932b0941c9a2ca4689328a50ea6e42a9c, 0xa089ac248d00660c1210d000097821045a089ac248475364f42d8d05a08c818a4855459068000092b913cae64648e52fa771a626c6fa954640012f04508541c68021a292366049d90f33a45c8991434000023040b4d4d800, 0x9c537683cde5d73702381e5beb1e49023040b69194909128da4748a90f22c0f0009a1411758479bd372714dda0e0cc182e7589248102d252c8ca4801e91323a454879160780022f27a8c8004e39a936a6bcd827a0012f042, 0x141c684d003c114220490461a51b1150669301180091322a45c8791b23a4850a52e3be714929293964b03348739c4bce99e046677ced06600117ceb23200117ce60660006801e08b341725040b69612c91904600268504, 0x5c89008aa544aa1bd288004721f434cac9569780000f47220128a304a54112e05c4a20011a23b19e948001290629311da4290a4ed51aa44a41212880090a945210009113203ea390008da8483323200244a3691521e458d0, 0x4bc00007a391009468d2414a20012680f47253c3ed0a9932054bd11252a112880001e8e440251a3453c3ea5e993205255110629352da5c2521712813b90aa9127aa30909340000f47220128a370629292f2364f69042da4c, 0x4994248aa4a4980011b02301f41c19a4c4980000788047293528d040b897018a5ea3497d26800a081712e236a12a5d2150a4d29c01025f00094407a39a081712e05b062934a787d4bd42a64c814b09654bd11252a9d2791b, 0x12a9fa4caa55492689d81e00008d57a4d49816d202e447eb9d7450e0ba20d3d01e0882555f2c757ab18a881e000b9c2e81e49941c6848d91d2417223f0b690060a36a0808c07aaa4961a94481e0000796f84403c0011b507, 0x90344526ae85ceb912712a54c16d2785da0811023aaa576bb48b1c8490af07b16550411c0002301f41d1b0d091a4640f115292a5c0f000046abd26a4ca0e34246c8e92016d2023603d24a8649324c0864aac44c090e4c044, 0x55e0780002301f41d7201e0d253d57a4d0fb32665ae75d12066605da2327527522255281534a2a472965404758e081624a92589f80f00049c4a954116258af56128138c34d5f2472ca4b00001e04603e8386955e1f66494f, 0x4980000f25608e1763e12c48346835a4b0011e68312c000b015f9650ba0000f2565089409d917550afc8d04700141c0f042a089702e01e001222680234721a44a2af08400007cd01de1091a82300141c1180f03d2211c869, 0xfb32665ae75d1206654cc3594464ea844a14889dca049eaa25113ca4693a528324b72a021a4955c9686923148c2053382452a720e32bc58853410add08600157a4d22e4693f2aa4af2a410843086001260424a20025524b, 0x4b64f15f096132bb5701c8064b84218000d61b9615162cc4f00001e0869068d0bf4f803c3eabe0d61b95fabb584464b328650eaf07987d00007957a4d12c265622bb5dab20e425a5780856b2d729a1f40001e55e9340794f, 0x3c9068d07f0bab405fa4049646417a8f51cb3c7007d00093440118a349042e8004a210c2380003c03c2187d4ac11e3e05d0d84b120d1a0860002180f0d28d86811591aa5ca487d00007957a4d0869068d0bf4f83011f87d, 0x554918000bf5cc98d372624da34ca680003c9068d0bf4f81b9611660d692c21897590aa95c85d592a0c8c91900007920d1a0d62fd3e24b1a1234219152929a84bac85541743fad00fa91564aec5723bca828f5a836c9e000, 0x130080c4a4e58734e6aa564af3641800045f35d2b80045f3692b0004649068d0bf1009e11ad0a49c002682eb5d8b266f4dc06338a6ea925a24a51923c1009e93d898130002684e29bab1d690304649068d07f06000022831, 0x38e8f418a43a34905398201300011aa4a0d890c0025b4b88f42e0804834611e80096c94ce380096f4524ec8991522e43c8d91f2449349392a90c4023c06296d2e2530b9461208980013426ece25d6bb0e3ac906337a6e030, 0x4c4a3573032a32ba8418ce000a0d5728f21491cb31504aab6ca49270004a0d5a6f5d4b983f8824ea9d0c50ce00033893a6350230438a62492428608004de8d0679c70012de8a49d91322a45c8791b2ac4c4ae95f2c659cb4, 0x534254c5ac64860006792848aab88b928000b993126d24e2fd31a3a1a68f4000235cc9b642a504c442924a6aa349953aa308f262860d065b49d13747c0dc1c4a4ac224e00011a5d4d48d407845042a496203119ca3c9390a, 0x562b08b22430009a811a644df46485262022995180cf0220024290a5882540893b552a54690e0520044002c412ab054d24331462c41acc532a5574280022541570110003381184947a99137d1990a4a11ba430fc8f400292, 0x4c49b4852492969151d07149034d54a951a23c07aa615721b8a827f58a0c9218004c68e869a3a00008c6725c4ba9a824a3d022b993126d21521524a504862fd31a3a1a68f40051a4eb1e4c5150a0cb69662748f85241906e, 0x4d54653210a4c49bd548d24c2a40848ce1c0a551801112a4a149011000085182452981a943ac20da3380026a0461246723d48699137d194824286da62460914a606a50ea21612551a803954a611a4038001890469712eae6, 0x214925368c11a6a41408d10689b15886e2a0b15648485740440026a46a99137d192149880793b1a8a40690de4d8a646d8ce01e0013210a4c54653780e4d48d407aa91a4a413090919c04422ac405e0c57528d10203c00235, 0x1c00011ae64db21528262214925350bf0e346a3cd068f80453a98a3169d16e06e292b08088005cc988852490e22fd36a6a46a08c1098929697118237022aa54a8d1090a41308f00dcae53f950254b140880004697173262, 0x2121b46728a48e0c4941ab4b6a680880f0011e68310a27635096ac1520a063e0d20dea1d402472926b26700f04296c08a94134b257100f000090112cd0220014d2999800892d80f00008c2480e01eb993126d02298d370d3, 0x8c07a5d0920394b4854dab9920c79a0c9908551958e9a91aa4f5531f06912b5209854627f2121b46728a50e91c18928292a696d02205e0000729690a9b57326421408c24a41a32b1d3523501eaa46912b5209854627f, 0x96f30e4e89829f3151ad0d06331d2da5c24c1704d14d4de8d28cc850fc9b4702905023483786a552ae49dac9540260004854da42935235212350672a94c23487000046e8c0e3ae618298936a6e5520bc4d8d152aa406d09a, 0x1294682d8001de4ae442364834102e25c47e0c41005b4949a52024222a9512a86f04000077c7912941811a3506296d2e05c4764a94212938e9aa8a92b000990852628f91f63fc8124c9aa8c9491c0a1d4406f25400018514, 0x58c34c1a267558088082d5020001178100200012682052416c000301de2601005b46a4ac1894b1348dc948200004ad732622149251a8310465345fcc12529f5318da5909a1648d354252c0002346b4101885c4b84ac00080, 0x1de36c84ad35203783580003c9068d0bf4f83011fa4b1a123687d0a4c44282d80003c9068d0bf4f83011fa40496342468430d61b89e2c22cc46687d0a46aa18a6a8350e98c932464b73068b2e30fe16c4b0f058eb7ca8a95, 0x4f83011fa404b61f44cac955cb84d6882022b9d4a12690aa58c48db5baa286f011000b10852e0064ba1459261b64254ea9019e3495007d00007920d1a0869242d89717e9f1258d091aaa82e87f56aab8a48990fab4175a45, 0xfa1fd630345d0a2c930db53a0440010a50e7207b2882364595087f0003509da905403483e80003cb1124aae104b9c9307d52d2149d92d542b182404800036c6f28a0fa0000f241a3410c082490b625c3586c506201620bf, 0x100b112d01104296c5fa7c1808fd2026803eab8240825c0b35648345c207c0010a50e3004c87f5c0b541902251699c8491b51007c0001e4834682181049216c4b86b0d8a0c402c42142fd3e0c047e9000881f4d0b7424099, 0x209242d897023424198ef5d6bb16481000007808241a349242d86b0d89682189717e9f06023f480a0c8508058804410a5b03e5281218951099c84a8b064b9d701261332154b01100007920d1a0860412485b12e1ac36283, 0x94d2da5386b0b60023e06b38ca795b1160d60014fab722e1ac004dd9dd3442d8009b8118240009bc118230004b69726daeb5d8118230009bb38a69a32066000218efa1537548cd302007c002360200440001e49610d20d1a, 0xd8000b31655841ac0001e4b416c0022f8f51ee684e298937671cc39c83649ece64d53706684693b27e504a18fd3a2754809d720a764830b7211180460008be3d47b0b734e3e4aa957276774ad93f2c2504b19472ca524b5, 0xd8598b22c00840440f86951e4293128521298d470830220012881106800008a4b0863bc0f8330903c8230970d28c02285b0d69615986c5a01f4a8acf5ba0d0a725d5640c80f8000b61ad59a584b2ad01a07d0006b0d6aea, 0x4c420d732ea51cab42d8811ec35130ac701c3488aaa801c0000884204607c852625cc16c3e8830deba9238321028e1188d20220001181f2149897305b4969f531d191023508aa8c5503483e80003c8ec2d80003c92421000, 0x2140442128f0d82113ea630dc20955a8c1e6b146e8df59cb70a480e0000d128a4c03e0394690a51e10808a830d2ba9470824fa98438aad1eab146e8df4ecb70a486c0000791a0110009441a24c03ea0c3486c022a3c8507d, 0x468e44100003c9404000003ca103f80003e42c210110e2b99368d305eaa44d8d14c21b84caba0fa0003481f46a1b00001f068944238ef066118240f20d20000725108e0d08c01f0009440f80e01c001260345061a40728d, 0x60001182e613498860a752149b81782249226d3a06e0e2ae84c8840009101885c4768d094a522764a122a6e0d41f940aad1ec1740023046e9482e0000ba8d51e509252a1024800a081712e03149a8d4248ef0880c022000, 0xfa4564e87f1014501811727691927aa84b69702211aa2c1240024c084044b291c0e01100008208812418a5c49a4a42ea6a5cc0c05f94d1df42a6ecd34809c539024060000410440ba4a4248314b896d26a301083bc79030, 0xe2125242905cc9b4078d11369b0370995741f400069214108088710fa1256105d108124002510689303800e24d1f665cc78ff33286c8198b30c420000684b0380004a21fc4013b234aa02e80049807c2380e4a242c21235, 0xfe8dc4214d0840000fa4c0924553726d1a61240025149807e4e87f1014509d9494d09dc6f8490001a52601f08e03836251214044210710929214407d22b2743f8800bb4501811748c96d2e5160881100006903e42821011, 0x2142103707d0009440706903e9897305b0221fc67830276a2d540d24c2a284086e0001740fae60d60002486903e9882e8000841a48504900011c3600e4a207c34811084b99310444fa98c2486e0d6b08b22464b69728b030, 0x29225c0001e4768d4950215069a88a898000079258102591f63fc8190520d1d8430900cc778944b69702e4844a4a489528312c4544b8004c4a3573032a32ba84189600025077ae64c4428400000d61f43f80003e1a408d19, 0x5a6264118004d4380102aa0d453144020000454932831340000824b086120198801de4284bcce1288d44c4c00429aa881155062600001e4a4a486d8214f226000043020120198941de8d49624b12e262602c4a380c535283, 0x49610c240331283bc4010a47625e61cc5a1b31c4c25b4b81704d51912c0801180004008c10000046b10118005244a51a92b06208ce3d194c89bd22a300fc4a03528155a3d8118000469712dae629a9d5369270452154b274, 0x4b625c000944a29704b00010011c360451280003f0424a208c400000921b83f0000fe0cc240000e09442386c03e930348444c4b980886e04611418c7d8fe2113514990320943c830df211441090660000f05c0620000f010, 0x1a01b04c8ce1a60006081f1349b06880013407d350d00003044d2a919a000600421363486080017e1a5480c00002642109a0d21fc0f89b1c02fc0006b0b626c0007e1082680004812c25c4c099000b696d8221300004a251, 0x4a332c240000900d079ccd0900002424c918120000480fd33c240001e60d2620f300012128cc31e6000780495003c8000de0ba1fc378f00003745fa481bc0006c89a03e1a4078dd00034c400421e2364000d10fe1a42485d, 0x2500008e12652849c0009a1372149300023625128ac92380008d11722cb888d8001e42584b8322340008b11758c464000f51001fc4a91700042c6689b25a458000d91ecb1c858001a61084c8db1ec0004a06b0623d400048, 0x86452c000340d89440f86901c930238444c4b982d86e108044118454b60cd2e0981c09a9480d24d83387880f4901bd43cc398933e464cd99665cad1b76e44f4000f00921a54393c000f709492b000774ee40525200278bc1, 0x443494c8cf0014286e0cf524a696d0f13149cd6923e4b6970110cf0001fc1803000011c360694a207c070444c4b980886e046114188950b633c1827e5161a841aad060000798472789302400e37857cceb7329c000f91f1, 0xae2d4b21650000797f96400049c8c85d0fe3d83598116cd24a88000ba464938d30849440f89612e0c04d89a1ec1ac3f8f581652de217c16505a2c1f919e53da49f016905ca800079cf44e614f0004253548530033d4d290, 0x1ec1ac4b8961e4340600421e01243481f4980d0d94f12ac4f60594b7885f0591c986e538a81518b22d4b2b490ac0a0b44107303f87434f656184b30001e634c400c02363a0738e68943a00022f1cc3980009612e3442e86b, 0x898158b2c218b43f85b34f0c24399db2c1906280022f1903200024c2783cc2e87f24e4644b0f208e1b04c8d03653c4ab13d81652de20b22f859a064222a308e2d1f02caf381403a2d4e60b300023249c9e0471e61fc6885d, 0x114189b99660001fc6885d1642c62618a0009309e0471e61fc4b8962cc6ca7895627b02ca5bc43147261b94e89b0482b1f029f07e2b9652cc0004b8961801082e87f1e01241a24c1341a40f87e27b02ca5bc4819088a7437, 0x152d19960b031423a264360ca1e1c9bbe0c667e8b08e0008bc720e400101e0a1f638e0006f07f1ea1a8e3000297088d680043886e2d1ac0011662ba1a3560009e0470fe3c82e8f34980d0d94f12ac4f60594b788598c5077, 0x4640000f2fc4620007905d1e69301a18a0ee22831373390000210d308e3404c91924e3647985d1ec1ac3481f0fe3d44024c0900d08e11722c344070f012c7184bbc62510921141981871ce5902434f0a119bd2f65d5d90e4, 0xd66ca7895627a3e8ee16639c6ace4c198186b2114218b4748a71ad0a22a0e8a1a11c8ca259f68a91c4eb8591748d91900003cbf91b0001e4258238f60d6464938991a6340360bf1ba7211882802e0e9a33982ea35409b06, 0x40f1351f000819090a714b470f122620647a0012613c08e3cc3fa323653c4ab13d3b8738d59c98186b21145a29c7451c239898f61031e47ae8f0003c58147451c80040a81e25a380001086024c27811c7987f12c25c6885d, 0x3d27b23aa3e40c80cfe4453e70b6371e1443189268003b691d25000807010ee2470013de7ca460013c4f84317967c4e7bca4860021842f3e29080023886d12e1a9f541d1c5ec1d23b51d12000040e8f90314e8988fc00206, 0x47d135ec9f74211d21f1c2350588b01a337cded270009e33ce7aa423e10c4f8c0a48706e7b2467950260b1287b0928ec42649b3ed2744889a874fbc7449a000f99fc8e91bd151f78e1114f4a2e44317d270003e0781ecbeb, 0x4fa42931a621b4914a614a50eb083686d0002dc4fb4449e0000f2444880000f2414820001a06c4a207c34a4c01c11c222625cc16c3708402208c22a5b0669704c0e04d4a406926c19c3c407a480dea1e61cc499f23266ccb, 0x5529a9360ce1b63c56392d58c908f840a86290cf8c16837025e54f648c935e29d83bb09a7da4e3e67f23a46f4547dceb470806f58f4a2e3c68862f8460da000c1169312208218114824612202106293c368ef1b811823000, 0x4230562d1f73ae8410e45584f1250e86d0007f200c784007ae041ce42b02e0c1fa3a9152391cc3e7154778009e2f306e00008e1b03481f4a203a78cf39ea4a02206e4c4b980882308a0c44a85b10896c19a5c130381480d2, 0x98933e464cd9966c8c79566e4460000470d89443481f0881b8422625cc16c0882308a96c19a5c130381480d24d93c49406d1b891d253cb7b1014ee3ca3c82a5ebbe97dc7b5fd0ef47d13605856162800e59ce4631e22b851, 0x25a0c44aa80064b8964a9458cdc9c282623c790bab076befb8630e6262779b5b3d1203980022f18c318000340d89440f86908e039260444c4b982d86e108044118454b60cd2e0981c09a9480d24d83387880f4901bd43cc3, 0xa2cc1c2f8c65e6528000470d29312880e0d807c1a06d06730e620440dd33e464cd99665d312e60b62100882308a96d2e0981c09a9480d24d83387880f4901bd4395a36ef908c4053b891cb51b31f2f75ec3c590aaa46dac7, 0x528b19e2be4230f7523c053966ccb51ce8ae398a53972e65d60fa1c3490f4b01be6ee398000474a21a40f80e0d8111312e60221b8118454b60cd2e0981089a82d8e0520349360ce1f20c47880f4901a8378db58e6401311e, 0x8ca2e02c2272983980001e6005300000e0d807c34a510689302386d06730e621b70889897305b0dc2100882308a96d2e0981c09a9480d24d83387880f4901bd4395a99f23266ccb32f215548db58e4b4188955000c9712c9, 0xd89440f86901c93023c4d0da111312e60b61b8420110461152d8334b82607026a520349360ce1e203d2406f50f30e624cf91933665a3e0ac2c609c0b32e568db8e649476cee9d19e53d08c43d7b477a7b45943716105bf2, 0x6e8934000340d89440f86901c9302386d0889897305b0dc2100882308a96c19a5c130381352901a49b0670f101e92037a8798731267c8c99b32ccb95a36e911e2bd87c8462029dc788f5cf2244000928ee9187c691000034, 0x3c8f5e239dc325014d915649b198efa0b82901d101f549c93c0014b85c938000340d89440f86908e930070444c4b982d86e108044118454b60cd2e0981c09a9480d24d83387880f4901bd43cc398933e464cd996700b09a5, 0x83094c004113c452e15c103f10b92900040b1362441240d046239e44a00001a06c4a207c3484749891208c0c824f1c222625cc16c3708402208c22a5b0669704c0e04d4a406926c19c3c407a480dea1d400db58f30e623d8, 0x19c36c78ac725a0c44a80f4901bd400325c4b254a28758d30e624cf919336658e6488f1e0940c82304cba8a949e928ed9dd36463cab1c97c0f5d281e449b19d291d24a6832282218e71c514985176d20730008b313ce89f8, 0x7887912b00045089e342550008f913a527d673129a0b890826054593c883204a54000f55f39fe4a60022bc58418948000340d89443481f08e0392644d0889897305b0dc212428110461152d8334b8260702901a4aa53526c, 0x520349360ce1e203d2406f50e55a61cc499f23266ccb31e6c91f44d0da7252a25749b19633a26416fad2b2017d09580025447d136342557d6805f44614ac7312ba534ae0010a2098eb028f39e482295c004578b0838e6c0a, 0x58d30e624cf919336659b231e5589ec12819044e4a562ea2a5ebc4749b19905c578b015d0d8b539ad1d2c1680a209dd0a560000797ea580000d00724c08e1b12881f0d2111312e60b61b8420110461152d8334b82607026a]
private def c_0_1 : List Nat := [0x1092152da5c064b8964a943165d4549f2680964000340d207c3625108e039260e678c8f8368440dc989730110461152e25b0b621242833130381480d25529a9360ce1b63c56392d06225407a480dea00192e2592a5011287, 0xd207c222625cc16c3708490a044118454b60cd2e0981c0a40692a94d49b0670db1e2b1c9683112a03d2406f5000c9712c9528b19ec46744ef5c5096b4b2968000470d81a40fa51088989730110dc08c2283112a20d6305b, 0x4c4b982d86e108044118454b60cd2e0981c09a9480d24d83387880f4901bd43cc398933e464cd99665cad1b73bd11d2b960346ddd2f0000da4f6094114b4936244473c8974003f04b49680025a45089a3325a00011c36251, 0x1303814810047c1b6428d25529a9360ce1b63c56392d06225407a480dea00192e2592a51634c398933e464cd9962a52c96b7b0f75ac1e42421da23b243bc3119d25f0008bc620c40000d03625103e1a423a4c01c8f836844, 0x108044118454b60cd2e0981c09a9480d24d83387880f4901bd43cc398933e464cd99702a091cf32e568dbc582c068dbba5f0008f92f41282297d2f00049811c362510d20d00fc4d0889897305b0dc2100882308a96c19a5c, 0x4d49b0670db1e2b1c9683112a03d2406f5000c97128798731267c8c99b32d2e9b336100e020a01c6979f83ed44cf622420b4be96a04c1139a65cad1b78ae580d1b774ba0001a06c4a207c34847498038368444c4b982d86e, 0x4b82607026a520349360ce1e203d2406f50eaa48ecc398933e464cd99665cad1b74bce180b1b0738ddca22600000798aa5e0000d0362510d207c23a4c01c8f8368444c4b982d86e108044118454b60cd2e0981c0a40692a9, 0x1e92037a80064b8964a942ea96a2690050f30e621b336100e020a01c6965309682d609dec3dd60ee70f20391c86d223b2b2c2189caa630000797ba610000d12881f0d20392606c08e111312e60b61b8420110461152d833, 0xdea00192e2118b2543bd87ba7903144772a585328004a21b0070470d207d260341ccf191f06d4ac9741318d4c1044222628242a4372e602208c2283112a16c4225b0669704c0e052034954a6a4d83386d8f158e4b563485, 0x130381480d25529a9360ce1b63c56392d06225407a480dea00192e2592a51630732d69653380008e1b12886903e0d12644d0889897305b0dc2100882308a96c19a5c130381480d25529a9360ce1b63c56392d06225407a48, 0x89a1b4372e602208c2285b10896c19a5c130381480d25529a9360ce1b63c56392d06225407a480dea00192e259330e620e4368cac462654cef71c40624b40002386c4a21a40f8444c4b982d86e1092140882308a96c19a5c, 0x90a34954a6a4d83386d8f158e4b41889501e92037a80064b8964a94044b1a61cc44ba098c6a60825044ba8a94c6969d61682d500e020a04c214413ba7738734df9be8b0968000470d89443481f4980d2088444c504854a5a, 0x8a0c42d8844b60cd2e0981c09a9480d24d83387880f4901a86d9bf360eb0b981663a6c0000470d80381e02a6ee0f0000344a207c3486c01c11d2b44d0889897305b0dc2100882308a96c19a5c130381480e678c4011f06d, 0x5cc16c3708402208c22a5b0669704c0e04d4a406926c19c3c407a480dea1d2d15527e39836a805524746dac798731267c8c99b32e0541232e568db83c360dddc89a334886a2c25d0009443481f08e1b0222625cc1b808823, 0x27e5552ea60813044cb95a36e0f0d83777226901e00008e1b12886903e111312e60b61b8420110461152d8334b82607026a520349360ce1e203d2406f500964303d880a790503d74c00001a06c4a207c34a4c08e03822262, 0x89b0f5031cf8789680020e88e779f846644c6c0000340d89440f86901c93023a561ccf191f06d0889897305b0dc2100882308a96c19a5c130381352901a49b0670f101e92037a87500aa48e8db58f30e624cf91933665a5a, 0x681b12881f0d2930070470889897305b0dc2100882308a96c19a5c130381352901a49b0670f101e92037a8798731267c8c99b32cb01a337cddcd80001ccf191f06d4ac0f21ec3c8186c1ec4484b4779ebbf08ce89c1e000, 0x80f15e2c1f5437061338000d207c2386c4a2110372625cc044118454b896c25a6341715e2c1cd4ca0002386c4a21a40f8440dc211312e60b6044118454b60cd2e0981c0a406926c8cd195138b80b09753180003cbe92e800, 0xda111312e60b61b8420110461152d8334b82607026a520349360ce1e203d2406f50f30e624cf91933665c4d1ccf191f03c7c8f1ded3e314265cad1b73bc968d82654cf19a32a274a4fad00bff3ce8523a83c00078505c14, 0x3eb1c51e4f648c8227dbec4228f00007f86d0d50744149b1a0f120c82a8f0004f29e88c80013c4983cc2387f9e2770ab1b227a8c91e23d3928fde23d7297060eba4029c0f0fdc738e8748730000681b12881f0d203926047, 0x47112cde97b6d8485dcb9827c9000008019a470930f308e1200710b13645c8b1dc1ccf8debbc429c8e2259bd4787391c9ab3c8f60e892f8b4db0df1a3242ef91e0000fe770733e329d12d1c3c49e24f4a5bd74648f60c1d7, 0xd00707e0902680f87934a48d9ca67000f15ec1e44800012607e1e611c2400e2384986689b22e4588c8de1a0264ee0e67c68f086240378675b613677276c9f3e07305ed1e00010011c680992384988589b22e4588c8de, 0x17e42c4da384804a0ba8a93c910533a6827c9a4720c41f6d8daf1214d6001178fb1f60003481f09003992a6932ed2d348000684f12606903e184ad3254d20002407e21626c3600e12ccc08f8c4260e817712105213988a68, 0x21626d348e4188cdd7919702cef1b19214d20002e8d11341a40f87e47102a259281482a21926e86a83a209de672ca464a6f0008bc648c90013d9231de7d87fcf3c768eb3ee34a2d3eb1ad3700024e1fc2e9191bc3cc3f116, 0x8966f4bd8ff4d69bd1c2402509a49f40a32e6dd373bc86a0a5074414d0055852f21889a00024c1e60d02411722c42c4d86c01c1f84b1274d218444074778d2c90829188d8d880154d20007987e13407c2400e1a01b08b916, 0x4d200060047100264680421a63448d8971363343489a03e1fa259dc256399f197b37a4a1193d77883e91e2381fe21c1aa4025e9ad37a6864acdc622680003788c8d3084264680800903cc2391722c1b00709624e2fc6e87e, 0x4506105cbb56523ad3900045e3ac7580012e2582e8d10fc77a34058170bd1780c94e20003489a03e1f992b371889c00009b1e60d07811c24c1fc6f0cd25ef1030085710db09e9102968e605a6f00110934a6b0008a113c67, 0x3b8f5d3426b8964ac733e32f66f4943c41f49bd338a41510c8ef339652325338000903cc2391b12e1fc8c8de01c49c682674e065cdb9de4e4fb01a93d76c4f8ce3ab2d85c5d22670004649387f0ba3d86c86903e3cd389de, 0x8962c01e17b11702de31283a0871ebbdc78902a1b20f3c8724bac427b09bcda2083b6ed5f6468032844ff8b87fb1d42d0bd4309cd3a00003cc093980037a5edd926f00010860047100264680cd1361746889a0d207c3f12f, 0x86a9d93a0001003d43f8471e61212613c2383447809638c25c0711722c580d19be8962c045c0972618e8b19f77c745e2bd87ba790e4bd74ea9d8001dc3bb0193a8001ea1fc8c847132340400f31ec3649389612e3442e86b, 0x8a6145150591748d93b0001003d43f8991a0930240342383447809638c25c0711722c4647b0d91e70d604c4b2f62c04592811a1943c3930c7458cfbbe73a745e2bd83c8840bf44076a6d13b0001ea1fe258b007902de3274, 0x3a22c13a43a4ce0007a87f08e264680f61b22008c92789702de30b00789d0d62768129bcbabc58147453a0001ea1fc238f30d207c698c00842584b8d10ba1ac941b71c912c5803c816f1a0c9ac3ed0253b32c20440e2a421, 0xd6771ebbc425112c958e67c65ed3426b4ce900582764ee7c8ba8a968c99c003d27ec7793b80023249c3f85d1ec1ad14184172d293b0001323408c9270ba3d83587f1ea9a2259dc256399f197b78899cf917515302da31ce, 0x4ed19e342084f400079a4c068120450620ecde53c8009e2f2d3c00023249c7b06b0fe3d41a0481e442c79847278930ee3c43e45d605b4639c2c0450620ec6adf01cb872690d61be2c0de5340001a02647a91924e1fc2e8f6, 0x4a207c3484701c930222625cc16c3708402208c22a5b0669704c0e04d4a406926c19c3c407a480dea1e61cc499f23266ccb378674afb764f60007910b1e611c9e24c3b8f81ebbc439c72cd5c393486b10e1be2c1080f1279, 0x4f0f10a59984f89f53f3e33bc6c9f7a7f00112623a554fc000210c01e442c400474f099cee3c41f4f813d40b2966613e27d7c66cd3d00022e4585f8f376ed5c7227d0001200713c4983cc2387f32e568dba7b4f80001a06c, 0x1ec1ac9388008e2646804801c771e23d748099c7d2684f09e8582764ff02da31ce2d86ad40a477de9dcd996a4fa65cc9c137446753400001c120798472789303fa329ec9dcc79b22ac9349ec68864789408001e442c79847, 0x4f2a08002787c6f493e27f0003c86887f0ba20023bc40ea2a054c318649f53e1b37c69e8000421803c86885d0fe3d4798473b8f11eba404ce3e9340751502a618c324f49f53e0b04fcf8d3b1de364fbd340000843003f8f5, 0x8727a0d21ac8ec6f8b0211800399f7a084fc6f0ceb794d00004c9190843004004801c258360d00d63c8858f308e4f1261dc1f499de23d74809a0bd3e04f49e13f9b34fa65c1399882702c0c1ce3968c4d5c393486b0df160, 0x200798470900389e24c4ce771e22683b6929f04f11ccf8cde95f33a9f0a5c0b39c744d5c5a37c68cb03794d00006f1191323c88593c4983cc2384801c99cee3d7788901341412f4f81411f23c902df51ce3967b4d5c07, 0x78af60f21520003000704808434c8b0bf3b8f12788e67c69f0a599d4783e87fb582a4a0a0c1ce356548001d73ea76a38c743e6a08000472789307991c1e0120070f2216674af9bc9e28c93715235c52dbcb9334669212152, 0x85c7511e000180108698f00924f1262684ce3e8ee1db494f80731521fef8da815f2a4000210c01a246d2607f0ba1a44d01f0fc4311e0873b8399f1bc49e23e93e15240af80edbd2152c959b8c42a4000ee3d7788549f01db, 0x2be6754228683052cf89f24f90c5420001e442c79847278930ee3e039c72cd5c393486b0df1606f2a18001d73a87ee38c743e6a10003e07aef11f1a7f3e4791f51ed8007f1fcc769e27a13e4074788521228300072ce3c14, 0x1c120793cb2ea791f7a8934a652341e285ea294580008e200698c00841a40f834090e5cdc0e582040195b560eca28000bf22e45879b597743ad448001e442ccc1f13e49f618a880003cc2393c498120071dc40af81e21bc, 0x1141883b1cc50d0e60c1d73a914c2b8b54b05480011924e038240f2216f11eba4040af813d28b2ea791f53ef4087b544bf934a64cd3c688c8788f3a8a51aa280007f78f0314603c40af0a039cc51a000a5c115180008c927, 0x1f4738d996a396e621c02660c354e3c1485a7d1338000843006689b10011c4c8d00fc0387909a03e3cd260340902584b8d10ba1ac7d1dc788f5d33a682a49009b2057c09e9418e63665a942288516a293e91f32e09d9d40c, 0x7a49e13b9de4ecfd5340000843003f85d23249c400340903c87b06b01c11c3609712c548edbc52f82c903a781f4398d9a884fb02ccb87404f04da32310520e9338564ce0006004210011c6800e0d82fc6e8991a6f4a02a47, 0x32e9f443a684f48ca7b4f89f45b1f4c667ea808f0c01a0079d4400d4ce0027dcfc9fca200000e09011c798970ba3443481f1ec1ac4b0f224e6dccba764d69a633a7c0b02e19394c6943a01416c7365b0003ef7dc9d93d000, 0x1df0223b9eb5160003f8f624e3404c86b12c25d4503c0db02cd5b4602e5ed18c380a28023b9e7423085458000ba1fc939191ec1ac5917c68ca28000421801743f9272321200711b1a276ca90fa3b8f153c2071645f133bd2, 0x51681d4723e34081836a407b0d61dcc4c7d2fd47f8874f857cf6a701defea3b90c3d7034efc6634a585bf28b0003cc23a0747c818de44c51c000939190fe3442e8a92ea7c8ed9dc816738e5a8a078901f49ed802a2cc50b1, 0x4649385d1001fc798470900388b9163b6549339f22ea2a5458e6366a3d4503c7ba6f0cebb94ce0007910b22e45903a8e340ee5478001801747910b0fe2fc8b91608434c8d8d10fc0382413c49899c549f23b65487d1dc, 0x1e426c668f30681203f86b2320382386c78af61eea8b2401d8ce828078a4499c495242203a0a572e530b682c07ce645280013407c6806c090038798475ecce80b19736ee5d4900078af60f32910002fc8b9166b0ee47428b, 0xd0070482163c84b06b08e1b13b2890f2694d382b8925301d2920004649387f0ba1201a10b1e4258358b22f89e81419a7d29d94487934e0aca619a0003c88b91617e3cd0119a7f4eedad0ed334001178ed1da0003f096, 0x85c7494c8003e87e614a9900025c4b0470d8300210340901a40fb981d01581d4493bca2609c107403f83a32b52e000070481e611c8c9a5380a25cc96d5120006f0cd1364754a8000902fc8b9161e69e13e9966b4eec76996, 0x13634036034090a546f0cd1645f14b9de34a58544a99744e809981a0e8a699a1105120000f3225340002e9270fe3d48c8991ec1acbe0b240ea645397268ca640020782702d1e3ce48ef093a9d053308a0fc16392868ecc51, 0x2a43e8ee0e63665a9e50a51645f13d19a730a49f4a027d4fe8cb2893cd02d4c9ce42065cad1b7357168d80a5000464938470900388b916404658be3985131254b9bb352eed448008c91e116a970004649387f0ba0389e24c, 0x26702ce71ab9ec778983f57ecce45c99a000f45e519a33400007048334f91eea8b33a6680000e09011c7985d0fe49c8c9b732e2c8be19a4f4ed8ef2927ea668000421802004c8d00ba49c8c84801c4f1260f308e1fd339db, 0x367d80d0004f03f85d0d22680f8f00929303f3d19e2568ef3f57ec2e5948c91f6ce5a790c512000210c0090038798470689308e1261363343f09a03e1fc2ea673b8295e89db2a43e8cd4f146465cdb93d4fa4302f36a, 0x23299ced9521f477052bd133421d44bca524779fabda7ec9f0c53dd4ec5f05280001c1212613c08e3cc3f9b72b465dea3e64f679df2401800809490007a33c5192899ed3e27d00d3cf006002027b0f913e44286f0d908289, 0x296f49e397515266a05a8a39c901ec1ab7e4fd67b2083bf0662d1c743499c000f22164585f8421a681cd02407b0d61f90ff3bef08cd0000fe200239523b876d338a540e8f90328f0db130d9a7c7a22940004218046c68927, 0x53481ccd3c53340002e87f24e4654d0b22f8a6df52027fb000fe9ea784a68000d01321fc7a8f60d69d9f93f53068985bb4a536001203d87c8fc9faa7c44c77a2129a0001086011924e1fc2e8a548e39a78a322a43e8ee3d1, 0x3e029da338f284a740000e09011c7987f232378db99727ae5c9f29c0001fce71d1357168d82670001086004801c4f023a4c1e60d052a471cd3c4a90fa3b899ccb95a36e6694d2890bc215b919a00081d1f2064f91314d000, 0x136930238d113246c4b8961bc3cc6ca9527834052a479e2668b9a9c06a21cdb95a25e399191521f47713e18a898159778e853a8e60540b86e5527b1ae728a793914235c001fa9de296f454f0000fe3d47b06b1b2a549e0d0, 0x2a43e8ee13e35c2c8be29b740cc4902727ea9ad389ae000778f0a6b8cc9c8000421803344d8d013246c4b8961a21743f0a548f3c4cd1735380d44392f1cc5487d1ae7b5134ef1e10ac2c6332f35de9ac631ae000108600cd, 0x17b1a02c0b84e6a7c001dd3b6f394e80018011c79a4c278038240421a666852a479e265cad1b74cf02c7d1ae1fad2cd70000843006689b01c3446809912e46c6f05d0fe49c8c87e09029523cf13345cd4e03510e65c978e6, 0x1a79e002a041740e81501511148eb9da8546b8004588af0510a9f48f085d5000081505cfa1f40000382424c27811c7987f1a02644b8960ba34435c0b36e568cbcf63607794f43e7d89553e1e73147fcbdc768eaa6cf705a, 0x7a2fd4f22a20001746886b12e25a342550b02e0f114c810159508008e31c8fbaa00011da3aa003d70214f8000900389e24c1e611ccd0a548e39a78a322a4770cb95a36e99e059ae53af08f89f253f0dd3e3da87c77a7c4fa, 0x47c8194d44c7a252d4fc183ae76a39c743e62940015235c8190399a39c7461d29f0003442e99a14a91c734f1464548ee1ae7a252de3c0b39c744d5c5a9ec919043f57d88467da9f3fe851eac38162a8150aa243d05cd7000, 0x13407c3f19a4f88e21bc4a8173d8bd8b03bca794dc68170ca59c8c935c0002384801c3c83f85d0683cc8b916899134de19d4f8f4538075152221de19a000108600fa2a40004d90b23c398001dc2a429523cf11cc668d7207, 0x4b0a880004218026c8580e0900d05291e1f4770eda4a9e28c8c78723346b9e8a9f35c000a5bc781681d4229f000a111c2840001743f89a0d207c3f19a35cf69f19de40e2ca7b33864f0dc631ae0003404c87f1ea17468869, 0x5490f02b8b541896221c460a278606aa4000038e30991a21749e0d00d63d8c898d39901e1cb822e62d4a23475480021c43b398a8c0000e0902584b8d10ba1ac5294b848a7e0598f40e81523a843990421c4390a22a02b8b5, 0x160002400e14a63d23aa23b881d02bd7546638f8c0d5488321e4393986380044388c785520000900388593c4983443f85d14a63d23a0554677103bd7545060eb98e3f67523a4732c4a90540a9854638000d10ba1ac4b097, 0x14a63d23aa235c770c740b87c660f89f23990213c15a36e6c22c05716a02c5917c54cd240a973288c74058000ba1fc93919234a944b0f28102c8be16574c0a15300024e25c4b02254a0003f8f523226405a7e1605e8ef27a, 0x78a8e13c44b2562c1192819ecf5d3b99231c6c8ab1c93e21445424d27b090d62314fd066119f60a67490d4548e28a85d23654e000ee9dc79e6380004801c3c885a4c1e611c4b8d10ba1fc8c8f60d625893899278340e3094, 0xd84695292712c264680de38c251e2bea54e808be18a4709e1f49dc3244a53a98e4646c8ab1f10a22a27b24d27a8c6314130ac0a01d055894e8db99fd0245a8aeb1a5500007a8f22163cc2393c4982584b87f0d83442e86b, 0x23249c210c01001207984722e4580706c12c25c2e8d117e3747b06b13234d3c27750291cd9c051f4f14be40b39c72d509a5380779043ba8270661902638e1445430668c3555080023242c7993c4981746887f0d625c79047, 0x756314000c0084200238f22160383609712c1746889b19a2fc6e91c24c1f87983413407de2a384f0fa95398a404aa140bd425301523bf94ee3e8d9aa1296660f29de3ce9f63446423c0982c0b8274c21b70c9124cf93b800, 0x7d23e4ed9b32d44e5134663ccf153c0b22f8809fd19604c478c8b6da2c6d0e00901d6314a59e78f01685eb0967c32c6280045e32c6580024c1084d87e4982fc6e91c1e0344400d34f0da86290e60ce142fb415e8c980a0e7, 0x1a22fc6e8f60d626469a973671253c19604c32e059cb3ce8460cc3238e1445430668c354738002967b8f3c64196000668d0132200698420fe49c8c86c21626c0711c24c3c0e30470683cc4b0971a21745f8dd13407c3f228, 0x80d014f88511506c8c795639302d1893d0ac0a01d4236e64e0bf1106cacd5b408f1ce0008c9271801084004701c1209e24c0fef14be2783b83e9f4bf27ea808d98e77f51dcc79563d64f6190e700011c4000e0d82584b85d, 0xb61b8420110461152d8334b82607026a520349360ce1e203d2406f50f30e624cf919336659b231e559ba19600049c4c85d1e60382413c4981ac3f89712c3c82386c1364646f0cd54a3048d8d1304f14be2764f112473bcf, 0x76a2406080024e3d8070481e6340359190fe25c4b0f208e1b04daa518237866bc52f89e1a51451ce694e01de41006a064237a452ca617e32d02c2b028075014e71386f4da0880c10000d03625103e1a42380e498111312e6, 0x80202c000d01321fc7abd77c69fe2526b2f62c1340c500081d1c2055063040000b18281d4200b0001200705d0fe49c8c88008e3d86c8f306802c5298f48ea88d71dc8167c93c27c256f521bc4a1645f0ef27718a6f4738c1, 0x1884cd98b06220059d58e85ded341416c000f11e88c5794a48ef29e7ec9d8738000900d1e2072512314000421801743f9272321201a1ae14a3e8ee2a2016306059f24f03145917c4d0a49190729ed3e0b64fa7d2035011e7, 0x705f9b510e4d031a1b9b035b08ca897e000258792ef69a0a1340000901f87910b2384988f9986d45f80007f0ba4649384801c4f1260f308e3c08e1261a21f84d8bf1ba378668d00d8258793c42f82c8cb95a36ee15b505f, 0x1b2a548d8d11e611c3481f78881e0596c2f82c9989102fc4cdb50881c86d19233f5e43a063140070eb61bb4f8105b40a153610e508088f37ccb04780045e404808001801085f8dd12e46c8e1264981f83fc0b7890c87f306, 0x81639cc782648ef293d1913665aa8b08f0be405b538521c02c0011924e1fc2e8491e69308e0f078881c5917c4f4f28721b469e55dc52767d4809fc9b62b2e30808000fe1749389b19a470930340fc3784b8f00924645f8dd, 0x2f6c1d8b0c606ec481b80024c4707807e498da9c290e1ce0008e1260901f92607f6d447c8727b11e000210c013642c2e87f24e4642406c01c200238991a0258e30971a24988e0f00fc930d70a523c3e8ee00b78881c5917c, 0x2781243f0de1e69308e0f00d82002391b180f10af9bc7b0f14368e71c8d3c8715870e6d1f33ee36c564fe2697180dd01c6407c705824651d80dc0024c2781fc7992712c3404c8bf1ba1f8180940da6d0afbc58169e8f8017, 0x368c1df31b62682b5b72f50a854c001d73a90ae389f3502000210c00d83404c8340900382388013642c7987f0fc49c4b00b0da7705291e8991353e3d131e91cd988f1c8220b50267886b87d0376485286301766254c0007f, 0xa8a04000421801b02400e08e2008587f12e46c4d8cd1a02648c8bf1ba3cc3f0342384984b00b0da7705291e8991353e3d131e91cd988f1c8220b50267886f0d73d878a3e9770382a6a060c1f02670359817b2dad81d68c6, 0x1c2004b1c612e344248de1e69308e0f008e1b005c4c89a57cde06d4f86b9ec3c514a4787d1dc788f44c782648e644d9d1611e390a985f69e561c39b47ccfb8db1593f89a5c628107ca24a980052f191172890002598b318, 0x2cee153817061033d7508900eda827c06680014b3e27c93e4312a6000210c013642c3f80e0900d05291e1f4770d700b0daf162644d2a6900f93d77d27b47798f0e46680580048efe8778ef0001086009b2161fc9e048, 0x8ee845410cf6922d22c965836540f3a9700115e2c165504000059dc334f11001ae4051e23b9fc35c000210c013642c4b0970ba3442400e0d82002387f016770cd3c41621585291e1f41b53e3d131e09923a4a3665281b9ae, 0xd826c668bf1ba0d07987e13407c368a51f4f1e0918f04c4cd50a4a60e2206333a5440008589b19a4709308008e2948f1dc3e04cd4ebce6d4f90d9aa100049c8c8d30849440f89612e0c04d89a1ec1ac3f8f5788808be478, 0x8ee79d558001801fc4013c4983cc238421a6470780491bc1b47d1dc37eaa0ad1b7542aaa053c579c85c7eb9069e5515580078b028e52aa00053e091f05500002400e278930798470fe65cad1b7360a9c000421801fc2400e, 0x19a26c7910b278930798475566b8058a523c7705888a0c41d9ebbe331e91d251b3480ab1b627826d02ca59982b46ddbb2af0007b4f23ea5580004b8961a21743f9ae016771e223e0ac2c50040b87ca5c36aa254ea0955c78, 0x6a050556278566054270506cec44983e67de57089b1849e0005f8dd0fc9e183310188acc0040b87c52cf89f2862a9d411cc4fef69491de564000070480682683481f0fc63c3933864e319588001a21741a00e0902008e126, 0xac0e5ebbe3480ab0d9a786d84d88812081652ccc15a36edd8d70002167184b8c00841fc0706c1323404d8d11e01248c92712c1f9260de19aaacd700b14a4787d1dc56291d25190a2cac91f1007aef8d278262d44d97785f, 0x3e1f8d712814a4787d1dc480ab11c40b86e9aca59e54ee7785c8cb49e63c39339652325558007b8fe90124f0001086009623625c4011c24c26c6f0cd0fc1207910b278930798470162948f0fa3b86b955aaf56293d23a4a, 0x36f174ef3da8d73ed2343740d12e1a9bd41cef13892106adb1388003ae76a152b3000120070a5556928c79ae2508c91c29f8170dd359f13e47b8f2a463bc32e7dc6b3ae76a152af0001086009b2161fc2e80e0900d04d069, 0x8e07795a4f6018030000340d89440f86908e039260444c4b982d86e108044118454b60cd2e0981c09a9480d24d83387880f4901bd43cc398933e464cd996708d41626f0ad0000f310011c8b91621626c8d89723849a05128, 0xe40320c1d73b51d2398cb4e0568db9975680300024c1e60d02407f0c22203a2b4196000210c01360381a0481e442c9e24c1e611c3faaf14aaad2507231e6b8942320164787d1dc296660f89f23dc794ad1b75669c4f38cb, 0x2c66a4e24192c47555011e0006a0b11c26fa588001ae25002c529dc018f5d032008170dca5a71494f7527a023cf1e00600001c1211918f9eca79388000843004d90b0684f1260f308e1200707f35c4a05291e1f4aad2518f, 0x3146a1ee98f18a6a000127232808be3ea4ec6a00004218026c858f012c7184b86c100264680471e60392613c0906b8059dc018f11034378168002b18a2502948f0fa4e291d253dd7a893cc8297404a7a8b47804c6ccb516c, 0x6a0628c5000294ee1db494a75fe9a87a3000f51ae0001200718f3500002e8d11624780009612e1587d000084300070480162947d1dc35c4a0063c440c8008f26b3509294e98f7a27792aa893ce7aa3a80c000038243c4, 0x52e640e11dc794398a92b356a5b15b3dd294ad80007f294528000f0238e155b00008e3ccdbab50009309e15a566000680992d4abc000471006cd558000d803813297000f46001e74e20004b9c612c3c28b1c200042cc8190, 0x186b862a47794fe538aab52e640e111e1f43981b901294bcd778c606e0003f0c618c0006885f294001e51011ce4040000b3b8f107d11e40d02c061ae2a429462bca7f29c55b247556a5c7314a5440dc1b80048eabd558a5, 0x794fe4c81c24e2a5d55ab606ef755b9014ec529f52f35704d4bf2ba5766d95e0370004988e36a578000799b636c0006689b266aec00126238db95d00019a4d49a80019a378882b80004649397c56e000ee15214a02de2206, 0x566ad4ef2ab4f46b8a09206ec504000480fc480900001bc464a09410004988e36c35c0004b91b0726600010b1e4660bf000494901ee23823cade05c374ec7c93b935000770063e9016294731527888187d11e8166b862a47, 0x33429523990384929203f91cc548a0a3e4e29d860a975566b8cc1b95deae8a51144ee504000f0238e313b8000fc9308a1140003ccdc9b900026c669364ec000210c02009c400240816ac8a597e3e27c8f28fa3310c624be3, 0x4804d4cd14123c228cc1b94f4f8d559ae5649da1f18d398ad95d135000719c0aba0004f0aaab6000038c698d0003c08e3885640007a87f1609e8000480681d8dc800068930311980000d07988a1140001b9dc016031f4935, 0x8013c5190377d29014f8c13cf02e3b1e53d45061ba6b48cada7dcfd3ff3fd5d141001401e12ba0011261f20856c0001b9dc14a4d4d400c7d290060c0b3e402c731523349fd5891e2820001b9dc018fa4058a51cc91d25190, 0x1e41743a87500011c799be26a0001a0480e40dc0010b318030000a51cc548ee00b018fa41b9359e26a2001413b6ff54f99a562f8c8f00b000a7cffbc77b4f8cef2064d6a7c0044b784818f540b296a7c001dc0182949a9a8, 0x562ad80007e192ac40001f0d2ca54f80003e2699ca700001743f8b9334001e92701526300000b39c6ac5280c1cc549251d19e26a01bc5a54e4d538075152220a09410004588bbbd282000798341102200005d0fe2a454800, 0x57cafd602c00003c08e38a580000238f3380afc0024c2785855f0001ea2004308600049c8c97557a0015d3f57dc7795d00048093cef2927def513f9e4574001ed3ec4f879dfca4f49e001190379ec630ef3f57ec6693829f, 0x9e24a15b3cb1827c95e8a9514f8d41aba4f4b00608000d63d9a32c00002646817b5740003f86d56c000a080b39c6ac528e62a47715b2473207095d3c7296f48c62bd152218a52c0480ab060c007f2a28fe12b318001fabee, 0x152af4f900b39c6acc64f656c4a0ee3d73c8ab1f53f9508a19042114aa9fa32204586000d643c50c00005a83582b09422865749e9602840000382419d5840012613c2beb04000471e66f1418009e33ce7a98c000504ee18c, 0x1a62646aacd0003c84b0285980006e8bf60cb2c0006b462b200012712c0540a8000fe174592c50006aca59f154f0220a9ac3ef1562a1d5588000528c13505055b3cb3e4af454ac3514b0c0028a40ea280014114a304d43cb, 0xc2184000d10ba2a16700040eadd62ac3016294609a848e72cc8297282030e71525140555eac85963e9662cd870b3a0a1d53a87d21714359eacd68143000719c02d00000382419759e0006f11928650c002a5234ea167000]
private def c_0_2 : List Nat := [0x58650c528c13504ac3aa4752e504a927c2a6a111e01557ab3565a3c0001d4308885a0b45430750001fd3dad1000b0c058a51826a1239cb39c6ad621430eab38308885a10220a9ac3ef1562a1d52860003f9b05a00001a24c, 0x7ba7c9ebbe92567b4778750001fc1e12b000b0c528c135091c059ce356030a192b0ea8f1432a75084d4a5c134f28153b2a35969c569ad40ea0000f869656b500007e188b4c0001f134ce9658004984f0b028400002ce71ab, 0x2b0cc95194a226000248f069ea8c000de2b0560000cd1bc44c8980024e464c2279000fb8779412868f1bd1410001203f1234780003f24c22450c00126238db4a08001e66d0778001e63906080014a770a08c13501d5e2a40, 0x3788c9402820004c9192e44c40008f182a0d60ac22829e4cd113450220ac0ef7cc7f0db281294cc199131226001e22a32b29dd44a81586a040006c08e0f961800498564ac8006c2e1c9894a660560000cd2624c400113, 0x7a274553c5a11e001253dd22600005a3956c7703abc411f134958fa23ca85512b511e00005a3956c1d4e70a51cc548ee27c7a26a14ba47494640e5aab55ef60e108f1103048993128307951838294bb84780023625c1c038, 0x21c6c127800359088b6000788b155bb3157081d67ab356a5b15e1135a63a134158000a546cb8f226000ee07578823d0380b14a549e8acf566ad5338c549ea48ef0c50007703abc4016738d58a52a4ad847c4c40c44cd40c5, 0x14a0012613c2ac23c004054941d4001dc0ea02e78bca016000ee07578823d5bac5016738d58a51cc548629a852e91d25190396aad579c2202528ac16c49e22060b3f5dc0e21941e26202c002bc49e93c000480fc9303f91f, 0xba3d83589712c3c86811a54a5f0591518b22d4b2b490ac0a0b43a31f2000698421f23980000b0eaf44d408f7882951f96c3926ad0dc168b0868a78c529d0d8fcc175327c06280029ef12099f055105cfc8c500011c799b2, 0x3e10c880c2281908c5b14e86e3dca78c32a039c4488900046c688891120000f8696585400009b08430c618001a61087e94f0008bc7b8f70001fc2e8b616c0000587535023c52a3f3930dca74121f2540808000fe464938d1, 0x3200006885d1705cc0000b0eb3c559acf56a316030e74f8f888f1522b04806334d2cc0012607e21e5600001f134ce0a90001a0264b99010003344d92f1ce0003f91818a001e200b0eb3c5e89a811e2951f8c5816598733ce, 0x4ce000058759e2acd67ab518b01873a727eafd1359734e0a7d58a4f0003cc709dc0008bc708e10000d0798853200004480b0eb3c559acf56a3160329d20239de229a538af01bad32cc9c9fabf44d65ccc82702cc0003f130, 0x9303f10e21c0003f04823e9c0004f149e99d340009e2184440c54ce000240340e893c0007f27a5980010b1e4648a90000161d678bc4112b3d59ab5534316030e753a598c81dc49e9f1f111e2a499c6308900007c34b27, 0x22cedd508000843007f29d000548058754ea2944794e9e25991fc133903a0632815a6a75408000161d53a8a511e774a94f121caec62b4b31cf141c0e656ea49b001253a0004b1270240480009438cc5149000596da444281, 0x6aea8c001520161d53a8a511e53a7896647f04ce42814e093d512cb53a560900c679ad30732810009c127acb5a8319510002a402c3aa7514a23ca74f12cc8fe099c83baa0533ad4182b4d4e8c5542f34a0aaf6bea0400117, 0x5422216a0e818cd8009af31f4f58f19b5892a8d542bc28cb0cda8001287198cac30004f06814628c0004c8d0306af00006c1a0069540001b23d9daaa300046cda9b50001b06801302600151a7049eb2d920c649e0005f916, 0x244b58000bf22cd716a80019a26c9c1380001087c0f80001ac7b3495860004ec168b07e527c1749e0007a87f16893c0005d13a274000d02d05a0001520161d53a8a511e53a7896647f04ce41dd29e7c0c73c556e93c732a2, 0x47f04e061c93ba9c16990e576d2de28c31f10dce84168b07e50d417186000449520161d53a8a511e53a789668228fe099c8818724eea8129e7c0daaa278a9f533ab75a83a0633602d093d61b351f04e16aad61f00004d90b, 0x2a53c4529668228fe09c0c3929a21b9d082d160e5a1a86c7e60bc513e0749e6c7453a4e0daa4f19499c0007e1943280022f1943280001f0d2cb52780003e2699e1b5000174688ba270000058751129d4479529e2294b3411, 0x9e259a1b9d082d160e5a1a86c7e60bc515327c0e93cd8e8a749c1b549e328650000161d444a754d023ca94f114a59a089c8186b2d338f8240560618000fc308ac00045e308610002b04806334c2400006180b0ea2253a88f, 0x1ae2d8a82674fa3280007e1909f40001f134ced338008170662d4232ca6d4f824f586540e38d71ae0004c8d31ae35c0009624e05d278000ba3445a9b500025c4b4217865942b0f8000224a900b0ea9d4478a547e30ca7268, 0x53a8bc0011b12e0ec1d8001e63a51780045e3a4748000d6b596b80003cc056b0001b23d9da2a2000464939813020004b8960b2a04000471006f46b80018602c3a8894ea9a0479529e2294b31c847e328e4c222d902c7c29d, 0x8b42d9339504fab70001b55b0b5d6b80024c471b7adb00026c859215b40008b117772b64000d75749a21b9c9832748fb4718e48a94093845e8bc0022f8b46d56c2d745e0004b8960aeb600040b3022d9512d745e0eca8421, 0x8e2748ec800112548058754ea294478c329d3c4b31dd19512e048d73a08bd02be17b0b656d2db182b716ea0e8803bd6f143478b7c650000fe6596f80024c471b82de0010d91c2dd0009a0e4c193a47da38c723f0a049c2d7, 0x2cc30ca70ca4e0b4c8734b3b23dce816c813058e4c584350d8fcc17532aec448009e2b4d3440b86eaece48f7847088a80b61ee000650892a402c3aa7514a23c6194e9e2598eea8f47112e04be178a7415dc183b27e0fac2c, 0x5fd0b88101b05a101858da0544180001e470208219bf042170c021a1690617e9fb0550b5ce9f32ef1cd151068e4c30e182d1b43dc0018037ee7c6d0004674646d14d4603280043586ca28618000161d6788892a49d4478a5, 0x4d43387880f88e9fa091e28d11190490082ecacfd8ac830bfa171020360b42030b1b40a80d80003c8e01085c4901a9228820866fcc019d3783de0b9063f7062171023e6c2e1382a6b8e748f8185ec3dc0001e82e7ec56418, 0x3ba2850d0b47a6bdd7e84a05a0000f10a4c4b991dd191c0a40692a927746d2406f50020e1926c1508d41085c10410c1025b4b8144a5a0540e4d87bbc7036731ea81b000078852625cc8ee8c8e05203493643215052d05a35, 0x37e96d2e05130052d2581b78b04a0502d3948685a2fd054101f03d540c68105c4a2be6f06d39d6f2fd40b955094c5c0b80086452cf146841305e0521e3f688e3942e3e6368000820866f47f97b614e7414840000079e2c0a, 0x160e757e0290800000f02a78c2082181b0806f01d44b5f82c81d00073a5f00c1427c0de53a955094c5c2000003c0a4ceafc8962c80d80003d0c8852625cc8ee8c8e0520349360a846a0842e2480d491437a8050e20821820, 0x4da37d1d2480e21000001e1048d410a5c0490c92d8513125d0c014b49610c852625cc8ec2e519040380dfa904903483786a5529b149a875009148e8a81e8524408d555cb4965017826f1a059cb43440a0530b0540e8de97b, 0x520349330a80a252d25a480dea1ca4a9822a10c2e06a526b255c9bf500205651891e8b4963a4530005e09bc681672d0d102814c2c1d17b160d180b80003c4286fa644929203887100007841235042970120404c892573262, 0x3e6ec613976030311a42f61580e800189766209259495a4b1c2d843826f19379cb03691e788c46c84881d17c284f82259924ea6f0d91566e606c0039d68c6f05944b0740000f4321048d410a5c0481c53125b044b991da34, 0x1c092037a87292a4069266500205652a927746cc4a931e8b4a190a80621a9228430406fc2894b3001000b8e576686a0bc0a0367ed1c20540e4da1703a78e731eaa0b1f911cf14468d04005cb2e1182b1d8b482ec05c001bc, 0x48206de9bd248e4bd9b8856d209205a1a82f028ed09e1610b91b2310a60e800205243029cea1a1680a92c024000089e3bc23980880014b82704902822000731e9bd23b606c0008246a0852e25b04492c852625cd4641205b, 0x1a89209dd1b25a0908f8c405b02d0d10277ac2c150240008147fb5b6140a4168005cc06c410430741010282478b02816b658084b8d93690480004124b086f1a05a474346c8c79568142c11882973adcc911106ca10000082, 0x500205712c952946c0812c254b4a61cc5a1b31c3524550e6fd2e25b3010c8a585115005c0d806044f08bd9bd04839016a051ff0298521a1680a52c39d054018000118168688140a6162c01523173a0a41680090a9b573011, 0x5800800028a540f60fb1df7aa080003e1894ae93d2c0036000a5c5843430d5e81084605c0009a03e4646806913236407006020000c4a9690a2091a82105eb1c9680f1944ed1b8434dab980882012a351480d24d84292406f, 0x29704ca7017393064471d2036639e282004912ce42c88943e8168004f47d9644718e4085151380440900006b46c0880006c0a60840009712c144100000161d4e9268112af40d8203aaa8225a74574b000d80004112d3a2ba, 0x82623ca7268897128e40fa580b201782004e0e8200130860015291a7421000009438cc5c1d00012c3c8138270003409e14205e0004494b82653a1923904009225c4a3903e964024000224058759e2548eea7511e29534166, 0x3c4fd233abf08614c2e00022c45ddf853000120071a5086000c544c4e8090003e07be4787d2c80360004494b82602c3a9a811e2953414e02e7260c88e3a40915e81b3b610d5d2c03149e93a44c02e000058753502944494b, 0x40b380d82447308e0b9f44f4040ed4545909382e02104405c0007f0ba2ec2e000112af56700b80c744edaba1aeb013d024584171ebbe97eafc88f0715782061d20d54609000047100704408007acfa100071000224059e4, 0x8e22b1b4bb65a60316a80c0003ccd88ac00046c4b83f07e0014a8d97242780029511c2380001e63c238000de2b62080000e0d80a4388001003647b0d013211d37821000f89f18fa0360001688901652e0981780cf40ed9d1, 0x2584b8581040004c9192f40900000b0eb3c40bab359ead462c063a20b4449f1040b396401b048084061f42020fe0a00c00034c2110207e000058759e2acd67ab518b018e8c173b47d11c8e71ae1c489ab81042384f03f, 0x3e42a410ac07c64ad5b80c00002c3acf102eacd67ab518b018ed80c79a74416c204720914d89e7b406cef1e18cefc9068822e62384f00020202c3acf1566b3d5a8c54f835d3939b7eafd12a8711045cc4709e0001aca608e, 0x410fd5fa1e2018000058759e20b40bacf566ad462c063b6031f03df784f547d11e3c2fd5fa2551045cc4700c00002c3acf102ead44480c4f48e4f92bd0424ac060000161d678817566b3d5a8c580c76c16889018f348089e, 0x36208b991e11c06c000893ca02cf89f279e76de68759e252d5997e56a315f63f43ce7a8411738ecff0f70170420b4168000d69cc168000ba3445e82100025c4b05a02e0004480b0eb3c51900c3a06b10d9ab3933d953bd0, 0x5bb0d4e8a0e882779fa02d3c48320c4153f006c000890161d67880c81652cbf1f13e4acd5a98e79e314edbcd036fd5f91e10180000588901902cf89f279e76de68759e252d5997e56a314c73c33ca0b4ef2723c29f232be3, 0x4ac2380001b01822405a7580cf1de81db05a789ebbe940c7adefbff7f87fc16800017018ed81b7a0f1d3a80c112fa1eb1eb40cff6003e03fe0b40000c11202c3acf1464b3d59ab55343153ac067aef8ceda7c7c08e13744c, 0xd69606a8000161d4169a811e03052a3f7ae7744481b296815e288e29c35e202d913c2b05dc623fe30e3b0c41943500024c27858c6500038cdfc6200001c6706180011202cf59ed7fc2ec0010b33c2b00007f49a2780007f, 0x182951fbd74d052deac4b29d03223a0b3931622b9d036ab606d0d51be09c200e500049cb38df0003d835b471b40000587505a6a04780c14a8fdeba6811206ca58201a8f562594e81911d059c98b115ce81b55b03546a000, 0xc63dc000483263940000b0ea0b4d408f0182951fbd73ba2240d94b9e2352193cd57a39502bd811c77d5d0d77cf1996c9ff13cb6a312891e8b7877b634e0439b90d400026c669391e80004481b1a90c95e80b0ea0b4d408f, 0xc80006f07f0c8190000d12362304600011202c3a82d3503515781b864af4200279e29c0063c34e2398478a547ef5ceea682968144728b29cae86bada1581c6203ab668708728c11de3ddba3051f82b00024c2ae3f0000d1, 0x3042b0000890c80800587505a6a04780c14a8fdeba6803652e25c4429d03223a0b3931622b9d036ab606a88c0000b46a2af1cc02c3a9a811e03052a3f4d02240d94b9e30c9e1abd0809c05644b29c480472cb118190dcb73, 0x47e6b96d398026ac8ed9ff118ff5fe0ac02e05c0009438cc6856000278578460000161d4169a811e03052a3f11206ca5cf17ae7746a2af0c823102bc57b02395e8bb29cae86bc4075627877c6275a7fc5645f0c80008c899, 0x1180003200b0ea0b4d408f0182951f88903652e78a3240a238a701713d3da20add86a8380b80002e2243200c40a900ed9dd4aa2300b800513191fe9fe1180001688903652c05875018814470d714a6a15d06448039cee88f, 0x1800007048352350000471e67105d8000c8224461e405a02c3a81b35023c5280c47e05e2594e8187244f4674a473105bd51580001680b0ea06cd408f14a0311f81789653a061c94d0224a5c320200822c4574366d56c0d5, 0xb6044118454b60cd2e0981c0a406926c4aa2e02c25d02e0003604706c0300000b01802c000751120300d94b05a6a0478a547e1900bc4b29d0304728d392230f20ac8d0955291cc7c0775563ea3d08123b4641942ec6a375, 0x64b8964a9458c9540bc68172611a20170001743f8a1118000939192d62240000b4aafdcd42978070100d82d0ea00005a557ee2940640380806c168640003442e8a005a0003f8170360002386c4a21a40f8440dc211312e6, 0x8d08fe25be029c951023ea8c62244621402e239efbfc40205c0009712c12c470000fe05c0b80008e1b12886903e111312e60b61b84248502208c22a5b0669704c0e052034954a6a4d83386d8f158e4b41889501e92037a80, 0x812f24f10e70003d835b441cc0000588e05a33c728000d69746780013426c1809712c1ac0fa5108434c678b900002c6e2423e09e20e1ca15800005a558d0fdce60640ea05c47c038082381681b02e00005a557ee731f5bd9, 0x1689dec973104f5472c06112230e50e65bb164a320c1cf3c4833c7220a70738001a05b888000506b0561102730060830001a01b00c018000250e332120400005a277e0afc218e7506b09dc0e700002d13bf07b2f1d1f1de, 0x25cadc9c8000d63d9a112e0004644c9692580007a87f13e4880011622eee89000001682dea9cc44ef65f58e72268508a91f896f10fe1538b6371e99de1ce001032074071323b1fc23e001f1a3e22a0020022d45d1e089800, 0xfe1ac7a80400800278cf39eb0c217bc83e22a0e60dc4ea72ced80483b061a3cf63ae7505a20848d1c5f64fb276010002113ce4ec9d8009e3075e61cb7904ec9d8008b33c60e1f083af32019ce27600005be520d12cc5436, 0x3bd11c5a43c87a8385a00001c1212613c08e3cc3fbda36e568cba573602d00007f0da0f2241de82252c5400001605d05bd53982e473c6557e10d5f1202444b0e53995504e56e90678e778880dc838010f80040003447b05d, 0x6a8571be34e1da480001de411068880004eaf9502a5a20c000070484984f0238f30ba1fc5a24489a6dcad1971ce9a5f5bf04028c88c4f67c8f8c50a5a4cafa1ffa523ce85105c5b1ce0003fbda4aa461f80e70001fd220a8, 0x19c3fc188f101e9203506f55236d6392d98731267c8c99b32daf19e2434583b327670309f319924019c6100006811c362510d207d260444c4b982d86e108044118454b6970198981c09a9480d24d83387880f4901be61cc4, 0x4d83387faa91b63c56392d12a03d2406f5000c9712c90d5214822271841e816124a2cc38338396a8dc0878390009302386c4a20d03481f40b10633bd8088989f18a15cc0443702308a96d2e0331302113505b1c0a406926c, 0x7c6418f09834ea284b5a0b2211041cbf075f3c4709972b46dd9388b0c41d9bb0390009442386903e0383624c40a111312e60221b8118450622dde3bda7c6f60831e141644220c6789a2452da5c0662604226a0b6381480d2, 0xf719dca8670ec0012886c01c11c3481f4980d1028444c4b980886e046114188b77b02452da5c0662604226a0b6381480d24d83387fc8555236c78ac725a25407a480dea00192e2592a5143ac698731267c8c99b32de3bda, 0x2545ecc1a9098733c694c49189b2668ce9963c4ce80f73c9203d06f0d4a028b0760e00002386c4a21a40fa4c01c110370844c4b982d81104611418895106ab43786a50a425480d24d8a1d2da5c064b8964ae92be675df9a5, 0x1c0a406926c19c3fd028f101e92037a870d4aa46dac725b30e624cf919336658950e0fde3425520a675df87a2bf459aa0670e0000238704980d03625101c1a40f8444c4b980886e0466f4228311222dd2e25b1089a82d8e0, 0xd81a52883403e4a0510444c4b980886e046114188914b6970198981089a8c19de6ccf4c9814b789024e7add1668209bb3b0ec0001a06c08e1a40fa5101c930222625cc0443702337a1141889116e96d2e0331302113505b, 0x77e4843b3f70f4410380000681b12886903e038238444c4b982d86e108044118454b6970198981c0a40692a94d49b0670db1e2b1c9683112a03d2406f5000c971287987311f62553fe671aa15e6f8d38e20ee8ea1e800047, 0x148efe3446724260cef3666d84c042b370720012886c0d207c23a4c068814222625cc0443702308a0c45bbd812296d2e0331302113505b1c0a406926c19c3fd548db1e2b1c96cc398933e464cd996254de97b0e110433079, 0x4160e6038700009443606908e0d00fa05088989730110dc08c2283116ef604885b10896d2e033130381480d25529a9360ce1b63c56392d12a03d2406f5000c9712c99873124283937a1c0bd9db25e9d523bd77893c43d8b8, 0x7af11e331e10e0a451307614296a33c0a360995059e38b301e0a3cd41a880fa9d3a01149444fa9f08c9f31e78e11bcf78700001fdebc478cc968e7a0b3611603b0001323408c9270ba1ac7b07f306fc08c3e42d62852d344, 0x7a2728ed89f2d305e051d33b10b2391f347112c5917c6842cc000972360d4520000fe98c42800016f1d1f1153bc1c1348767d6f8900a047ff1dcf387a0001fd328760000382424c27811c7985d0fe6dcad1970789105a0e7, 0x2c0ba0b7aa218561cc0f42155f8433bcf4ca58b33e103903a8e16814c428002163c8d00b400002dea8863982161fa691489f1f5bd37a052c599ec3deffe3b9fc10a000938992323d43f86b0ba3d8598b3000731e93c7, 0x10a0004b0f204a0940005d1e41cc3980001605d05bd51587300208610af65e33e51849a5139e557c77a21bd11667c2070fa23c39c520121dc4b95402f204010002a5234e94770000d63847380003cbe0708002163c8d38c2, 0x2e00005817416f54e60ac0082161fa698cefc0411731660dc02000016f646787a04a9f0520b300002de8bd32962900000b416f54e62bf086779e994b166f44f807304b03842a0751c2d02988500002deca278863e88f0e7, 0x7b2f9513aba1af179511ab42c2180000b0bcf9d0a4022268b0463ea0bc000058b31584884340605a290029660bc1780024c0681782f0000161cc1bc0400a4885980001605c5ca148047f909be557435d5108500011c401bf, 0x8bd1150087a0003c83fa591d800005a0b008215f38ac0bc05c5cc0210c8145987a7b0aa95d0d7394b753e2c27a6e74f78cf8f041829a011d91146780018046c760ec0002fc8b35e20c000071a219e000698421fe2cc0000b, 0x4d289d5f9de7a6f1ca58a457435c432a241e86a04c1619e4b844c067b0758fcc748a28742f0004f447a228cf00035d02bd80a6729612dd10c000058cf41601042be71581780b8b910c8143d3d855447c961ca1d90262ca0c, 0x118598a723f808f11feadd86a9a0a581057a8605b0da0c80006f07f0c01800000b8d05cc4101b026399cc07a0e2214430001ba2fd8708500034c4c8d80f40000585e4aafdc2f0000160104281717282c2f3e71581e9f58c2, 0x5bf0101688e0eaf785627a0487f4973ea1120100000b88a218540cf1f439c560001aeb0829886000815ec44540c2a06b853584b761a9cf0ea0000585e3980105cbd97d6814599fe4a6ad9ec20b4af1a15d0d70ea19043060, 0x2e3446708715e2c1b54369e812282586178563c439a37c878ee25c0dc2f0000166d50dac339a37e01bf325c488878001f4b30320ac000a948d3a90c80006817f0bc000058040bc730322551849a513a0b57eaf9f8be7, 0x39f070878008d119c21abf88a8185428358414c6f800506b056137a0ea000022528d119d5f04357e1790287556d114ef2061482a16f8867b81780000b00894a34467086afe2bc58436f1a1b9e50bd114430a819e3e94105e, 0x894a3446757c10d5fc578b086c2f43380e1d4903c63c043e218fa23ca082f00001694a3446757e10d5f0758af1616c1b543637d0390f1b9060ef110823040102ce1aa480001f83f71d239a1d220000f2a8c3e0f10ef278, 0x2cc480002bf086af8ef2df1481780000b009161294574366d56c4688ceafc21abe0bcf65f59202508e2262dd3bcf61031cf7b82916f8040011a233abe086afc3a8df47c815024078c080552410822a30102ce1aa4800000b, 0x833032121f343514228c234564a82e2bd1524bc950000d63d9a412f0004649398525400005804250481ecbc686e9ad2a9e541e77a1112000002c94004470b75ec44c88281a1a9cf788f702f2558d0fdd061e235023c52c21, 0x21e0000212026e6b09ca551849a513abf57c7786f87548481c878c200002decc3e4aa30934abf57c1d49c8000164a89793781306d4d3d94aa9a4ef13700002cf29537b30f11f13700002de30dc5349f21e12f001162111ad, 0x8d0fad2920c409165f51cf394f809d800016010901373584e4613eb21eb3d59ab54f8a68382047d4454ef4688c6830f3c3b8ee80461000016010901373584e633bf04183162c91539e4540024248643c878000163720e1f0, 0x4d319df593b28c4ec003ea7b0810a30004a48322cc4f39488529c724404ec002bf086af9bd11500002c0212026e6b09c8c21b8b3d59ab54f84ac9d9de4d2455f5bea4083080000b0084809b9ac2723086e27c2568154d255, 0x7f076c610000160109013735830a06424276956343eb4184e610c633d87f23b804000010901373584e4a30c28488b1172043de37e1194c4a4729fe939000f16051cf2980000592000830a062c2582a0e0c9f326e6b09c915, 0x4064e5161ef7faaa8eac538e48849d8008c71dcfe13900002d062277eef65f59460088fa2420540918c9045a8190ece7a01788f823b9e255e488f3c311d84dc0000b7d6f64e4a118ee30900a14870480004768ea8b5fd3fb, 0x44ef651c44c40c4a10645a39ef11ee1e235023c52c212cc54800004506b056113b29aa109ab79276000070483465340000b41889decbeb28c6b22d1cf2769f06e2424864ec0000b44efddf5bd9833092109f32967b1e2207, 0x7b8788460898643b09d80001689dfbbd97d6518b980426e4ed1c44c40c9c625aba1ae548e494d26af70e788c1125540d8e65b41c4ad95c2bcd953e9370003745fb0d2bc0009397d2b80003604a2b60008b11777c5540000b, 0x2220001a24c0ca1940004218040c818000164dd13bf77b2faca300439253542135276548ae44840a8121cc6339885108bf827600141ac12b8570000f0238e4cae00051c2d11f3795825480000b44ef649423854f13103409, 0x21ad80468000170261e3d9506b04a98dc25f0861942415240c3295c222234632712a0f0c60ad31ca579b4ab22ce194000cd1bc434b38002366bcaf0001e60d04688d00012478353222000329112a099d698650001f926111, 0x11e294b34193a47da3947144206c0000b3c489dfbbd91182240d8ec2230c80d8000fe234888004a21a40f80e08e1b0222625cc16c3708402208c22a5b0669704c0e04d4a406926c19c3c407a481b6b1d5482606ce609e921, 0x51c2d11f2b6898b048acf67e08c88880001689decbeb28c5cc410047ee4dc9d81b40c81d1f20356d1313e42235b090f13c381f02072a162728b1feaaf2443b00d80001689dfb9731050f2049e20ca4a225aba1ae06dee1a8, 0x39473e1c86500002c022277b2faca301b2224bd040653588322d1cf78878a0ac088427e0ef41848490c0d80044e4bd041112e620a049e28781949444b3bd0650e9f68e51c51086500002e7b3f03188c897800016f6503207, 0x4f10c4f8bca1182248843e50cadd6292e22000005cf11b8908f84313e2f295f04357e4a03ac0c3c29e15b20540ea91eaa862201962b13b43b094880009e31689bbcc83076ce7405276002789f0862f2e0b9f13b0f289b800, 0x154000688aa1540000581b8d119c02208220779e33d93ca5b15f04357f0303abde0bc6b60ca1d27712d5d27a3ec546394718b4891409385ae4ec002b758a5462d1cd2caf587d13b00002d5f04357f3c4942b61b89083a9f0, 0x57e011041103bd0303abd978cf78f29ad0bc5b09dbd889873e2d0aa8966287d165154000058040371a233a08220779e31ad57c10d5fc0c0eaf782f13b7b073e2d089119131ec9e52d90650eaba3ec4ba3947115489140ad7, 0x1c3cc23962036000058040371a233abf086af9041103bd0320c87543a2a91c3d889881a259f68e51c4fc2812704ecd616c35af4d6fbdc11822476432040b3811004001090a59ad78873d6bc5a2760000581b8d119d5f043, 0x16372189f115400005c097d6f6500822470815024398f11dd0d1fc8788440841c3ce0880000b7b2fad00c0956d0290d2198b10e63c4771942ec6a2113cea1a0c9ad8647d80d82059d1ca389f85024e0110220001209e24c, 0x812790111108991360540f506b090d1e28722cd5d13d0c8544880001e4650a88000fe45c8b0bf1e61b5de35b1c84f40000b8122a9f5bd947081502439434441434234f8440000aa0204408800054e6ad0b4788ee79c88000, 0x3bf1e1eaa013990e090000016011141ab25e821fbbeb7b305e0522340a810904784030e1099cc8da94d0f16e00002c0222825e821fbbeb7b27905540a54e815020102410e23c2012c4000858f23485440000b0088a1eca79, 0x3c89020520e8b072904a53240000058044506693c91041c6b0a8a1b3564bc9aa087ee724b13c4240ad953c112aaf74460891cc44000283584554aa8000160108820e35886d143eb4305b8d596225e821fbbd940a81207120, 0x25ea109aaa729a821fb9c92a2790a581081504a0c20e2b90e6261fe3ea804fc46c2a2000058044506693cc09789045071557ba230448e62a200005804450fadec920812f1107459418735f43d64024800000b0088a1f5bd9, 0x2a2571201620c03989613e808179fb9a814a8f4b305e0003788c93e27c000301228086401ba3d2cc1800000b0088a0cd2791182247316200002c022287d6f6604bc441d169061cd7d0f590095c00002d5b1100088a1f5bd9, 0x3c8815f00604fe440a5c24830730fdc3982e838a88001e63ac9f00015423c1ba6829c5994640c0210c8e4c588ae080daad81aa0dc000f61b2ebc900000160111419a4f24b0910e60c0000059100088a1ec99a4f2ad89012f, 0x4feabd558e62400ddf84057f44f95f8ef2a2b3cf3a898f0420b71732e89dd5094a2ec5dca880038c46958177000038c89760000d0798922e80001a24c0d05cc0001f0d2cbcb70001801088410800002c022287b21791c3c4, 0x29c598f14112ee000059512c4011143eb7b2179023f7802570f20aa7a4778f3bf025e035194fa9f05700000b2a258a03004450fde0495c41c7362c92f4105700000b0088a1f5bd90bc81102a382206693cbc47c079055060, 0x2eef09f5a533be440a5c24830040fdc3982e838bf000016011143d90bc814ae177784fad299df220784a5c2483082cfdc3982e838be800016544b1004450fadec85e4088e0cd27955eaac7302d0e6ffa02a019e223deb3c3, 0x82e88cfda1e8307a636a2d8eb1e0be9e70020011c2074090463c1fc2fa000059512c4011143d90bc814ae177784fad299df4f08111c19a2fa5f93e2cf566ad4628017f4394f38828f11190080100002c022287b21790295c, 0x4062d14719a4f22902f2af556fc1fc8e651e480779153f85d89f1c2294e10aca772e8440b71510003cc7691000002c00804450f64479a814a8fc2f000016011143eb7b24402f205408544b115c2ee94de11df4f000604a0e, 0x1a0264be17b89a5440000b0088a1ec80140e81a262b647c9f05a3eb3349e4303e178a5447282d1040ac7306455eae9e99f03df036009ec3f91dc3000012c3c81582b00002c022287b200503a060c0f862623e582ad93e3eb, 0x168a1ec80140c81d1f44c56c9f03002b48054cb13d380817800800016011143d900281d0344c56c8f93e02b2c50102f0a405600005804450fadeca530022d103a063349e5f0bc53bef39e10e52a22081586405600093919]
private def c_0_3 : List Nat := [0x3c6f344702d1ce4b87d089810fd9069de86f3d81580000202debc047e53c519004148fd54d2cf566ad4ef3d97cab467b22686f19cd5a0d0080000080b8093c5f93d711e6a052a3f2ccf65e31e0296f380200000800400800, 0x12c25c6885d0d61685e8641040000f2fb0c80006984220818000001889199f39de88efb0ff85e00002c00cf1534f9415c667aaf9cef1ff7d80ac004f144c0ae344673bc0ac0000b9e2a69f2bc63c0f095d2264f862919004, 0x44c180b71e13bcf0a2027c7ca8143802b00000405cf159f11df64687ec9f0f388c113102259ff8ed1d516882042094471042b8a70201dc3c6a7cb116e2dc0001a0a22dc000358f6680588000d02e25700006b1ecd1482000, 0x5600005a0756eb14971770000040580405600844c0305a5b95b0dc484782221710489e89716e00081503c442e20000085e88efb13e1e7896fe0ff96e0000040585e3c2779e14404f8f95028700bc0000080b0093c41585e, 0x2dc1d8954192fa734f9c4f2fc000eb41639a73e2d17d000f41fe1ec45af4dfe9dd2dc0007a87f16e1780006c01c0b0160000160adecbeb7ee94cf0bc240aad82f29a0560000580405700c0102d1125b8bbab6534f79f2a7c, 0x8f65fb91140c81d470b4898b048a97e784f7cf802d0ec5309511100002dfb82b78f131609157b2fad29abc102010ff2ba73c0b0bf0897b0f842f0e52fc00005bf07b2fad29bf757820415bd3296f1c021203203982f146, 0x3080007a8ae15c0007b0d975c60c000421a641c8380000202c15bc77a6444952ba009199f39ff804fb129a2c57e10d5f4010ea2304498a25c6000000b056f4c953c73c0f9cf49ff8045f8003c27aa780950000160ade9bc7, 0xfe3ccafb4d4f6390c700054a469d318900042cca98500042c4d9242480002e8f20ee1dc0000b7a6f4a009ef20e00005bc71aeae9e99ff3fc8b083c018f0230449ec25c60de80ae3086145700003e1a59518500046c600e3, 0x10c0000598325c640c28008ed1d5168c600002d133c71aeae9e9bec102af08388c112218bba061682ce264450a678cc2c32312638a088600002c6baba2ee4b8c511e0ee33c431e324861619366312318a098e10c0012613c, 0x7d48e15d82d40439e3b18e194648ca9992186680100003e2699b99a0001f92610c2180001a0a63320014a99432a0000f31b328000358643240003605531c00005a2678e35d5d3d315c2188f8c63f8629ef185112f49f51ef, 0x574f4cc198532033c411e311cf4067800016f4d038df52278c463d0104238ca8000160ade3bd32224a86baba3140088620640f13001000016f78c290c00002cc502b78ef4c8892a008600434023fe898448127b0f4801406, 0x72c33c0000b002899e994b812f1e204673f878df61077a073ce6c5a83c82c430000160ade99112fc0092100200002c8898044c0ade992a78e010434023fe008fe3fb8ed1d4ca8cf004000678897b0fa9010cf00002de38d7, 0x44c218c022d45cff23c3ea8c0734e79e38b30850888600002c15bd329600a04804300fb08396e39e7362d4594106000000b18cf9c15bd329600a048041942ec88bf62dc73ce6c5a8b2844c00000022055f0cf2220007811c, 0x32a0002e87f24e4647b06b17c621a298800002de3aba1ae654c1a157a68c8c29904f42094888e39ef422d4593c71a27b208320000058890250184102d32a00005bf87bc7f0c00000165f815bd325452c014090082b9f38c6, 0x4226161b27a2fc000ee9cf7d7169131cd8d0f40f199000002c0082b78f009e992a3fe601f3a262fc9086baba29600a048043211d5fe1fc1942ec6a02d39b100ca8897ec20421abe6f85f80000b30a6213d3ea39f0da2d211, 0x10c5f902a9139e231e3c023fef9d1319c7f8f410a9e38b31a10419c00002c471cd1051663aa11338000021cd42aff0ca80001600415bc77a64a86baba29600a048048047fdf3a263005fa3b1fc1942ee201117ec640449cf, 0x7a652c0140978e010950868045f8ffa057cea44e799c8ec7f0650bb880b7488a113202180000b056f4ca5802812010950862fc815489cf112231e3c023fef9d1318832b1662d211339170ce0000160ade994b0050240212a, 0x18c6408388c1125b873120338612070fd1fa000698491463f40025108e1b03481f4c4b980886e046114189e1146f4d928fd1460003f839338000009fc1942ee20111320000058867d6f6415bd33d27f9e117e00002c0082b, 0x620cc0274096de73c7240a6a45001b00011e6a052b750560000080b056f1c010867b2fadfba531025f8630fd45a8b8b74783f83285dc40086af9be00200042c791aa2dc000058867b2fad29bf75782040102b7a652de3804, 0x28050000340d207d288470d8f602206e4c4b980882308a0c44a85b10896c19a5c130381480d25529a9360ce1b63c56392d58d21407a480dea00192e2592a50b58a1987311b3130192c39d69b306d00c71aef0c6d518190d, 0x98731267c8c99b32c3c99640a2ddec25b4b82604226a0b6381480d24d83387fc8555236c78ac725a25407a480dea00192e2592a516306a37a5eddf99e05267490d16251130513dc1425ac1b0d861c065aa3700c64c19faf6, 0x89a111312e60dc044118450622de240840b696c19a5c130381480d24d8288ef412819044f920b41115e2c21b0ae2d60c2583f07d428c718568740c8004981a40fa5108e1b0070340881b9312e602208c228311220e433033, 0x10210d5f37c06c0003f814032001288470d81a40fa4c068814222625cc1b80882308a0c419cc398933e464cd9962dc488390cc1e5ec1960291200ca4a1b80da1842f3e2050001e13e10481b0004a211c3606903e0d102814, 0x2d62848904e0c6d040d05145d188b19c46f81440011722c3cc23c78780710288000923c08e0f36a8e547584e0003402386c2789308d2a523237879c688c00681f16175451dbe34e1da0f8000992321ac7b226304d101c800, 0x45d1d63c163388e0de01122c20f624030060000360301282fc6e89b084c382ab1361e330180000f2218ff08600111221a0610c0022fc5e45a1e40009623625c8e12623249c3f85d0fc3446806c278930798470b00f5ebb70, 0x1e0718400471a02643604801c2fc6e89712c1fcff2057b03fdaf1a0242678cd8a8a2c6f4bd82933ac3a262018ea0f82c0510600500a00017e45885a056bc66ccf1fe8be218180300003cc239c622e4583f13c49846c4ba2d, 0x69a0f8000f009293079b542aed35bb0e407c000668421361208b91617e3cc639365ba685df35d1d20f4000f221626c0708008e1f82411c24c68090c4733a8e225c4137a48db803000025c8d83d0520006984222c3c84d90b, 0x1940b4fe4408968e00c8d71ca0d9ee8891cc0e43d4600280a51e0305bc0f81800008e2007983e3786f62583e0001084d8cd09049c8c85d0fe3c89e0f0238931eb8a12d67749b06d32631c9ea5981273c1e95f72a0f8ab8fb, 0x4060c11314607d11c9c92889679c28a118327d80dc6c8e47581800086ab74e7851000004058bb194010168368807f01f205784786062110ec0f8002b625679d4603e00002c00c78176328183f088e0d8180000160063c0bb, 0x16010460892ef1347d11e40039dfe08e10c001ec3ea4041e80000b7ce0080222d45c5b8633fc8f0238168ca1760ac183d978c601131e08c0908f19e7820a307d11e1ce0c0000010045b86322d45d1e0650bb056ff1f3804, 0x1942ec6a37518e00005be7060fad130020081e8460893105dc5423e40ca385a44c3f91e010882208a5c060b77302a0001272f02dc0000b008f9c183eb44c1e846089310009e312a10cae86b92e306628061fc1051e054000, 0x1b2e34660002783409f8c90002587902e05c0003f85d17c2f80000b150f9c183eb44c011f508c192209fe4781942ec6a1fc25112c289e7423064fb01b8d91c8eb01b0000040100452e0304740311e53863c408c627864800, 0x16371f586044c0a4881b606ce103090e1b0b6db181505200035a611b0000529847deca1a883606c0001a24c0cc0d80000b002fac30226056331f798406c362308295bc390a1829000470783951c80006e8bf61036000295, 0x1040b80000b0362f8543e7060fad13002008ff04702d32462017089192f611c2054ec7f141ac12540e86e0180525641b050812184ca8c107039204271052000248f06a4390000f0238e383080012c1402800052a9781b000, 0x7d6899e11e181882e1c9958ae845044787de6204483600000623be70053c51908f3502944f1669eca320612b4168161cc5732a0a40000b7ce0c1f5a260040100d82905d00c479a814a5391c3d8118224c401b00002c4702d, 0x4981fcdb9972b49ec8c3de0a00000581b78c0c1f5be73c0908542260040113f28c3ceb3d59ab53bc315f7c03118224171888f00d8000a80360d902ab607006c00070256a301c00000202c0203015006c14c0305c0b623be7, 0x7d6f9c010a8036f18951e04840d82814b8126543808f350294a722f2d86ace481b00002c5401b78c0c1f5be73c0908010360a052e0499525435c024037bc600172c15851e10bc598b4a109a94d6f21c0000f308e1200713c, 0x202c020300371d417021004fec529a811ef9df5a2629c0d91fa3888112dec09e57435c46089310e60824630e030c540c41500009e0d02902a00000e33e1c00000b44c011e312a3c0ae86bbcd30678c44bf306c00005830, 0xde1300007a8902304497710a00005bd944c1803d08c1125dc9744849e0a440abc10ae6416030000264698d6052000058027ce0c1f5a26036fee7888f350294b30a8052f194607a10c06c0000b1500c00dbfb47c0a414800, 0x1fc2e8d10d63d88c9270845ac588a16845f2051cf8b01b60943e0981300006c03e11c1a25101c9303490a4c41b97308404616c3e8450662852da5c98733c4c056989230701b737d3352fccb16465c709b009856924287, 0x8c4ec0c381e0002584b8d10ba3d8359272321fc4c93c1a08a1133e840117df88b10acf18f34662d628470b422f902836a1039e72a2c04c2f650a0381e35a778f546203c0009e24c52a1b1041607e80782501e0000799001e, 0x3ce5aa063b03988462c45743015c5a9640940004b0970ba344358b10ac078258a01c2078001272323cc2380e0904f12607f2363647b0d0132f18f322844d199f43f140117c0f3c579f0160317c3d86c8c79562d4eb9269ba, 0x4581f4000d91ec1ac400f5760d144987200049c8c8f60d6264683c52f8d08b53f57a4014ef4f10980008d87f1ea2002380e22e458240341323406c8f612c25c6885d0d621c4fbc54051e23b9c530e6a5dd8727bcf2c029fc, 0x8ef185808b78a1b4b4a9e75c6cc1300012c3442e91b12e2647b06b23249c3f80e0d83c8858f308ef18f322844d1982b0b103cfa5f92007d1178250e106a130b4b422f85e036a9e04c1c9161aa0fb1e1cd1c403c0022f477, 0x1003cc238482789303f91c1e0258e309701c3406885d1ec1ac4fbd610e099d71bd88cf94e01a52c2659c53cb0be77a8b40c322731043998b115cbfa1b16ad24250001ec1ac4c919098d08b48350003d43f8992323647b080, 0x826774949d0426840ffc5809412800478802858e4c5a094000f31ec8640d40006c1a217435a788ccf95e91de7d87fc2ac5f8bc1e45e86404c0003f8f51323422195178d199f902606a27c2516a00aa7a7880500046c7a8d9, 0x1c1203f8961a217435bc63ccf14fea7845089a331bd3ff1e028432094130d918f49b1882a0bd0c8128000422783646011b17e3744ba950d69301a3c61fcf79fd15f71238d8304f3281903404c0008a116be94580d5e340b, 0x89903ce79f182c760eb4738e87cc0280012e3442e8f60d62587911924e264070482789308d2a538c2506806c03cf591322878c798028a009710ca8c661c2d081416b04c5a89fbe7095118d2961752c640d01a00020079847, 0x4980d07811c116189ca81e00049c8c8d01323d87a87f12c25c6885d0d6f5c5096b888f1a3317b6842c20506d39f024a59de0a0fb1fa1ff09717e2f0790b42f43201a0001fc7abc63cc8a11301e7ad10c0281a160f160544d, 0x500007980e0901fc400471e04709e24c4f0f18e01a52c2778a5bd2822658debde72a57c0f00024e1747984701c1209e24c1ec1ac8c8990fef5e224662d62840d4477ca700d296132cf780f3422f41b6091de034000400f5, 0x340003f8f5232200238f61323404b0971a217435a2844d199e31e600b111eb81a78a2c0bd01e4fc6f41404b140385a10262d4f9cfe9ff0951e11685a17a190028004fd188ff84a0002646808008e3647b3f17e85a8d9bae, 0x960c00004a202a48258000d83400b04a00002de33d93cc014f1c31864ad567b9b3122287d0e70600000587759839c1400001693ca88e723c09800001016f65e312a0040127888f350294e41660611984f0853cc016191e3, 0x3fafa9131e68cc0780f000016f19460264f4ad8052cf566ad4cc1b96ec028000f510022c13000016f65e312a00806a01bde11c0b4130302ee4ba2691e03400005bd978c4a813028004010448c90f4798028304f078e192b3, 0x39e3b20bc323f6b38104182c43610c04b0181c8258001325bc2580047cad81c01e0000040581b004011ecbc625406a23a8c0140784608925c0915b2cf566ad462c03060a1a1f01a00002cef2a70ec0c00000b002f19eca91, 0x348fa2381e2e2815e11e1818a3208a0b87212c264323d60f9022177d705d131fb83086e2b9c9410fbc0d0008f11ddff0d407c0f8001e83befa82600000202c0d01e40a8f8b8c477847860620b8730454601b00401046089, 0x568fde3a2250a8000eea757ba4602780000202c0da2c7d6068010043fa80a2244b7844a941ac15841306e27c07d00c4702d0970250b9cd8471654213529ade426000016b38100d8096000479a814a5381f00000202c0d802, 0xaa0002386c03e1a40724c0689441e06d06730e620440dd33e464cd99665d312e60b62100882308a96d2e0981c09a9480d24d83387880f4901bd4395a36e9ee1b44c40d12e1a9cf438f61eec1841c460fc1f58809d6389de, 0xd2039260344a21b419cc3988110374cf919336659974c4b982d88402208c22a5b4b82607026a520349360ce1e203d2406f50e568dba7b89881a25bd87bb3ca7a1189ec918ef3f77d8955131ff3cf17e3acfb8d28b4fac6b, 0x46114188950b62112d8334b8260702901a4aa53526c19c36c78ac725ab1a4280f4901bd400325c4b254a16b14330e6210d66218dc726081473caa3936a63a42d0004dc8c9ea1de7d87fcf3c768eafed1685600011c3601f, 0xdea1cad1b70789ec27bc689881a259bd2f61502a83112aaa46dac725ab1a42a80064b8964a942d6158469187a87785090023a1a89099ea2c1692f016680d8c510a62604c99f05a0000d02386c0d207d288440dc98973011, 0x5c4b254a16b0ac2348c3d43bc285fdbeb3ce9563105a736059308a668a1900e01600011c3480e4989443603403e1b4f38339873102206e99f23266ccb32e9897305b108044118454b69704c0e04d4a406926c19c3c407a48, 0x11c0f86901c9312886c0681b419cc3988110374cf919336659974c4b982d88402208c22a5b4b82607026a520349360ce1e203d2406f50e568db83c4f613de344c40d12cde97b0a81541889555236d6392d58d21540032, 0x130381480d25529a9360ce1b63c56392d06225407a480dea00192e2592a5143ac698731267c8c99b32ccb95a36e9ee2604f78c8182a44b37a5ec2a8a12d61588c3d43bc2340b2013fd1d4f3c618f08ba312551701612e80f, 0x667a1e10d742e0f01e00000900dee9cd582b0a2d4595084d4a6b79078000479a814a0f8e4a3f86ab750b833001090b60160001fc0780f0000d0362510d207c0724c08e0f0368444c4b982d86e1092140882308a96c19a5c, 0x8b41702e00002c0081a0360080222c7d613148bc57b0f18079e83da899e14663fe35c0b033806f74172c15844563083c81213e0fa0683084a1d20d0660020b4093f413c0000b0040680da2c7d6a45e300401ef14f6816, 0x80cdf503c9e223cd40a54d00f8b304c45a7ac173eb44c3d2333d57e235cf1bc602c8e1479c978ab6604add5b4840c08b65bc368779410a80cc002951b2e182a0008f11dc6384c0000680d804806fe8174783fe7f1ed83c, 0x8060cc0000b0042941981a0088b4f582e7d6161e30363c6fc42c0000040681f0a535023c0223f0a3024e4a1539f1682c00003406c014788ee7fc2a8ca1a87f015bdb0aa0002388038a1540000b4586201e00000202c0d002, 0xa80000080b0660680d8020081551682e7d700de6bc39e223cd40a54d00f90016688112e1909e3feae86b9f026318de30f447004c462d95b4b78778546c6438098000168b44116202604c0001b0080cc4608907815417058, 0x2648c9860340000580403606809a2c7d61501683c1120cc2a9fd4044aa258dc4f804c0029101e1540000b00806c0985405a0f044a2c7d60ce191e83daf08039fd5220cc0001306606c0140379b3c4479a814a7a0b3432, 0x1024556f3ef2486a052bb806e0000100405b00c5283e819044081c906f0e62ba1b02000005801008f186e00f4705c54d1fd4f911de11e10a8000058040348b00d8337d64a9489fd0780000588c112410198001ea1fc5e01b, 0x80691601b7d60cc1e03a256f15ec1e844cf0a331ff8c4afc21abe0eab7dee81a00002c0083c0a8f180201a45806c19beb026008fea074705c53b3c23d10c808104024324c904b822a0d60ac20740dcc746207400000a26, 0x560e8b14030186106c01502c0f1611fc1be1508346264c154409c219e1602a0001a219c2c0002166982a8000682b42a00000204e3b3e7008f522611140d18828a110780007b0d97600e8000340901f00d80001600409802, 0x82244600f256371e30130351d80101b2e8664159628061884743229812e0b42209e760eb03c85d1ccf981b000464b80620003788c9470b400005801008f9df5a267b02244606001e4ac6e3c60271d8010332e606cba199, 0x3a00000abe22212488049000004023e744cf604488c0c035d5d0b30271d8012c207c7f06f9068071882a92405823840abc384d99d683c308189781100b01241e0000923c1aa8490004988e3710c40003f1340780000585a, 0x8c418c0000b003101e30130082242882b02c82108c620a80000584b1d90c81580019a26c9d01d00000405bc61664ac0981a8ecf9c010047d6898303d81181502d01b07910424c621763500e82b32500c4701b0001b06801d, 0x7ce008022ba1ae06c0e863582b081f1fc8071884702d102af08ab9e7e01549202c44c1801e1c27b037cb985a112ccd9b3ad2ce160c23040360000580100803de30138ec00a26206403101fe08e05a151ee88f3502944f0c7, 0x1120dc00001016f180981a8ecf9c0100425603c0d81d506b056103e3f900e3108e22afc1133d805a0b04481605606c0000101604c02283582b08fe46222a1d94213529ade4160008971290301d0000040592b78c04c0d476, 0x4d00f8b34478190444f20b39319e1cc5736ab61068d502a5886d16806e00000be744cf080100411c0de239e18190450582b872224e6c57392821f783700002c0080411c37009c767ce0093e283582b08fe02c8c40581b82b, 0x8ae3e50d81b00002c0081a7ce008023c61b806d0220740a8e13b3eb7848981b88c05a1cdf9c0311e2953403e2cd11e0641102082ce493187315c4ead841a3546d0270405a02001000000405be744c3700103780623cd40a5, 0xed0dcb60360000040581002606a3b3e7004010168738073c51908f14a59863c6213d3d80d83e470f641b01b0000040581002606a3b3e700500e78a3211e6a05296618f1884f4f60360f91c3d906c0dc0028c8188f905c58, 0x7ce7812122606c2055e05559eacd5a9de18afbc2a8000aafbc21abe0eaa307d0ac82078c2a800016008022323502941f09e8193d83b055000004058370360400981a8ec00802128470f791908f350294b30c72971884f4f6, 0xfe3c8a5a598490290d03600002c0801b408815f592a0360000580106c0101b88e0360400981a8ecf9deca262547813d2421ce156314683f879cf1a8c8203e80d800016008083d92540900da7a25c3240208906e2387381a, 0x882818248518c4844f3c1906c7d81b80024e4643f89612e3442e89b19a3002109a0d207c3f4191425ae0a0368130a4e79d88151690d85716b0901b9338e70a07f0cb676cb0640360002584b8d10ba1acfc059174b581b800, 0x56c0400981a8ecf9c0100444c4a948aba1ae230448371945cc2d0338c47bc40abc298eb5a18a58060653e02c35a0640044c8828180c8190005cc2d0330660000080b0360414881a7ce7809506044c0795b0138ec0101e44c, 0x3c627a338490002381e28c0610f94303000002c7d11e1ce0f00000b0360400981a8ec0100f0197d67bca60335060dc0c8000160040980207c7f160ac27e11888a8370000055b44c40d1020494b3ce77a310330000040d81e, 0x25c60c1302600002c008040360400cbd95222300d3e73c04a9132b60271d8010501ae0f8fe153582b0a01c6222a0b233c192fa78cfb428034000058040360400cbd95222300d3e73c08995b00289b1201840379a23cd40a5, 0xa0224a582614b00def2c1584068d6c16058760eb46a8e87cc0d80039a73e2d4595084d4a6b7903400005bc67b2040013ea00a798f1a788641400c80001600802010036065ec92a52223044849574068133de14a0400000b, 0x2de33d92540104488c03206e2680a25c0a55b00252e0304740311e9a0b32d429ea75e680a0000288f00a00002c1227a25c06c0000b78cf6495004574064460890364b93d01900002de33d925435d5d0100040115b291, 0x650090002951b2e2c0c8000144a948a050180000580102004c013d978c029f522600a79a331e34f10c967ab356a77862c627f479c050000160040cbc67b24a8010041182240dab689a0281e28c88eb3d59ab50603160180a, 0x900dfd02d7e00e4648198c40900c8000020900e9fc47d11c1200040a941ee9fc0480000580405a239f581057cafc0c9840485d0880bb5e31e01481900025c8d84105200000abf01494c08013222328b99148f0188842b1, 0x88e2a941ac15850240d0190000300ca424f07c00600000202c083ea02600967ab356a315fd1e78c477a333f044c0640000b018fac05010004064479a814a8fc2628c4020f91c44c01800005801020fa8053eb4a617809802, 0x59eacd5a8c5052f090281e4f9100ef4623ce7fdfc019000004050195340a53e03888e5c4f0829000004f801956ab3c012b318a0294d0130088e22014c3bc0ce313f83d40a400001018028024f1250ad9214032e281cf81e1, 0x2c0200a018f0902c4c40c1440f0198320d8fb0300000280c8292967c01803305200005004471130a62068120cc0000b0320100608c0040f941ac158500c0d1ad058fedfc1e90600011f28c0520000080a0260080ca9a, 0x1b8009e28080122302884b11d00ce4c1906c7d8040000529080600c00002c0c804018230050027848140f0d70600f960ac2806068d682c7f6fe0ff00c000004053c240a07806013009131034400a20c1044623fe8463b030, 0x14f090280f25604e2620688002004851032059044623fe8463b00800002c460891d80640000101602902c4c40d1000612b02004c013ea7ba23cd40a509827900c627d67fd133e70120000580a784816262060180100792b, 0x184acb89e18220400208e05a12c15c3211277df50290000040600a026008023c240a4ac078d70100f960ac28060b4149fc06e0b231419848454e3a0a8cc0200000b004030053c240a4ac0403e7f6fe0ff02900000406004, 0x140a60c82c7f6fe0ff0300007d8f9c718e47581480000202c0400c014040010042568fa2397140a786064114170e414c037be23cd40a54d0724264574026d56c21b7d63551301504009df504011209c000010148f804447, 0x89f01f40311c0b4183d50260581584b1130c9f51df020000058010600100103e8060b4472c2582a0c060dc4f802808013058fedf33f88eefe90091511206a3102b42813e1c41842c04c0000b0080081f40305a0306e27c, 0x1809c0823803b1300480f40c2300140311c151fdbf83fc0080000b008028138104711310301d0121444488c1aeae85980c01e020011a814a9a0e4b982c405838815262b34098020003745fb0a0260000580801837008002, 0xe0002e87f24e4646c8f61e611c600420d207de33de7b2a45010b22f8fa9d70051d06f082b2e0200007b0d975803000001016f5c02131010024b100a0003d43f8a70120004602d80a020000017af024a600400002c0200a, 0x51c81d1f20634080c36bc57b0f74afbfb7d655ca29e644c7f00397b2f110dd81051243b5978070003cc4c91901c0d0240d1234a944b85d1ec1ac9389675a6d1d5b767085c8ba9970e864c2f807752d053084d15ebe5a281c, 0x168aad57a037f6620fe4780422088229716ee600380000200805bc651caad578dc018220b112201000d47be97dca5cbb0ef38401ca53870060007910b0fe4f1261191bc3404c9271b23d8600420683cc3481f2c219a02810, 0x12042029cd8aea109a94d6f20280000b002009e32077ae8e10286582e7ecec1d385d1c8f981000002c049312c40240000b004004e62af78c029030b451d13160803262f14910077d25322c28426a535bc80a00000805a8e, 0x16f1a03c1438e7d61701c00002c013d3556abc6e1cc8488681fc2357a2a47600c02a304a80150003d44e01500002c013d378c058e600a80f050e39f585c0280000b004005e9816398abde300a40e8e1ebc09506b0561008, 0x660ecad8378480e4819500060001a0480f00e4002062a51301b8001287198f833000378aa0300002cd5d0d7026e603882c00000800aaf7aefa50317700f1301380001600800bc6244021eba0640f131e2ac126200c01800, 0x7d2fb813a0322a489fdc700480400000278a53091027014001039ad8b0a109a94d06e02400002016f19e9aaf5560280a81c00602415c3252eb381016259a09c474050200b0a640a03b0e62c283582b08a72067300c21c018, 0x523015f59d6406fa40380040e81a262c151c2d0018090147c20381001001c122913cc06a22bc33c601c0000b00281d0344c582a385a3eb7e07f88a91f8c40900000100402c01a07012028f84078287d4e3a06898b05470b4, 0x16f5e262dd06c090000010170640194b812f5e029cd8b4040b8a05413038a31e07d60400000180af5c0194b7ba010149f081c040000020160040194b40c81e26007398aaa0c9ad2d87c0ea9f38531c4fd281270b5e2d1ca, 0x48e60f318d1be554139e3059078138002363007502c0002fc8b35d04e00005801584b046bbeb7e07bcff0c23f8456312890480000100700652ce64192d8754081ca8467c207242852814121f38e2a049c22a27604000001, 0x652e049cf020010f840e38f06413c4c5ba018ffa117f63180300024e1743f8f201c3644c8691a04640f89a1425ac161f53f10523a1d8852964030060010ba3824e4030263c1cf3df0281600000435d5d0b33e0aad57ac2, 0x160040194b812f5e029cd2e28151c40e870a0d609f029e78138a787e0390270fc04e0000080b00401c0194b00c5c502a3881ca0d60ac23e0782193eb7e009cf620422a4e4030000d6340071191321181380000202c03bd7, 0x582b08c1aba03001d5ba9102101ce61ca8326b4b645a3aa7ccb2c298e209140a2a5ae0180005d15609000001016f64f81e0865198f191500b1a00800000303a221e000e0000194b00e040030277ba011489f004903803000, 0x16f65488a42966b4b601a2caf408f1e388a0b0000020164b0bbbd925c4781380588a09c0000b0044b0c18107b2290a59e37a10200d15e41a6b60faa217209c003d23ccfbdfb1150480000580200652d57aab00cf65ef283, 0x3940aa2cc5a29a05caa81700000805bd956eaa8f3291394061612c1506290a582c02e5541514d061058ec4513e71d0eb1f77a1114f182a00002deca91148068daa1b7a00c0f191e88a0c00006b2c80c00000e0d80a815000, 0x34aa804809000290a5c0900e73c0d205814f40f31e31be09c0000b0040185200800652decbde506b05610100484b00bc0981c73c0d01b814f40f31e38cf1a08a810000a0d60ac202009d5d01780e05c0000b004f655ba91, 0x64a0b00001d1668e16d03d20c14c9f02a0008e22620603a2cc940c11f6b6d6d03d20c09c0001000c2900194b506b056102404e818049e38640a4f840d048001612c1506291e801a05305a159d60520000120740c37deb1e6, 0x470076263dd40c144022083e10641b1f600600000802016040030a401000ca58242508e00ec4c7a8f746ba06812010e7abb3cc09c152db1103bccd02c5bc59c182b1478052013fb1942ec66014000200698e20600000f869, 0x3e27c95540a015050e3c1e3eb1581121041b1a0030000020080592c756f5d1c40900873d5dadb054798083ad1cc0500a0000683cc48014000464b6810000079eead100c0000580329601852010028fddf804357cafc3a928, 0x584ad8c62427947c08080a0109e09617781273c879379ed0948aa469f67f1f6462556a25d5807574018000471006e00500000202c01003250f79ea29a59eacd5aa3803a779eb806898ae86b8082581442b2a7556eac80814, 0x23251407800016009e300300cf4c1f23811eaacd423f4d005a048043987240e2dd2626045b21c1b40280000b002f1801cf15349f1eba3801e0180000101600c033c61b8a693e3d747003c01800002008018062a69f141ac1]
private def c_0_4 : List Nat := [0x1820280000100402c01bc600cf4d57aab11e6a13403e47f1011c01d166ae86bb980e20280a81c01f0c9e282024404cb12cd00c0000100b002f19559a855ee616d08f47ef5e78abd032031ec0ef75ab7807a3c5be03c000de, 0x296010f83d70073c60c8363ec0400000b522fadfb8ae20e10d5f2bf18c3285d8d46f803c000020073c46b8b3014018022bb574abd559a84d0e616d0706c0b6ce11581823bc7bb2475acd0910107b00280000109c3f072061, 0xa00029eca9125873cc1c365569194400f021064d61f68531c5409384544ec02000410845f6010000a227fcfd01e0000080200c52c021f0a011322044b7ae00e78a3201403c28a46510041043ec4233fe7e80a00000405806, 0x402c033d78971015d0d70088e13d3d92182255781280cf48169e61cefa9fb0713de7f421abe57e455cf402014af15418e01e0100009438cc8c078001bc5740500000202c0144b1aeaea20006297025eb8039e28c8021f0, 0x11cdd8130008090004c0240000218a470adc050a401f01a2501001e0004702d0780400000b0022911c3d9008adcc50061ae4304481280cf48169e6050fa83d3f63fb17c21abf578e780780000402c9612225c02800001, 0x2ad31b11580240004d90b24a054000d02f20500011b37404c002951b2e24090000040040580431401801a3856ef640500f55eaac479a830a4b84f0d7894049f4c6205a31c09c760280e9163ea7fc0d407800132340c3814, 0x57c3b95e2a82040280000200202c0218a01f131030067b2a44052ba2444b001aab11e6a04f01209804c083e945c62009000016009ecbe83c70c8f84073986b4d60f80260000080b40c0bc090e800680009c620280e9cd0c3, 0x1400005c027a0ffcf600a00000401cf1464010054669ec03e2c4574370dd1c2068980100000f4710da20a0901e0022143741403c00002016010c500601f131030fa7b2a449612201439c17aba024290080257a078dfa043, 0x1600c0203e584a0d6080a22afdc5200629681d488093c70c8149f081a024000020060101f00624405c09800016fdde93f63cc0480000201600c0203e148b0960a8300d3c5194f69f13e8069fc7d9008839220140683b1ad, 0x1b843c0900001402604809000024550090000280112256c4b0bb80a0000253c00a00001c058dc3e00240000b1b8908038000160180194b0080f941ac1584290051157ee048048078120a40d1e37e80100001340c02404800, 0x59e00d5a8c5014000020074f802400007024024d600700004803cf10070f80380000e0055b17100e0000980a00e784038000153c40180b1b8a300500002404c0a2080240000918c9ec0500000a9e200c00c470260000480b, 0x500000588204e000039e704800005bf7044000039de04000000c4003c00000bd70380000112c0340000112202e000038169e8058000079e405800014016f191c0150000189581400001d67813000011e381200001003ab3, 0x86d0ce1ba1a060000151010940b0160001287198e02c00001d5982a00002c9702900002dec82800001d4d0270000680b80a02404c0481503807a258207d8088121ff8eb1d86302105c09c143f404a570f184004200005904, 0x2a0000501780c0240ac4b894074080280300cc3d01a44c074000018cc068000017d20600000a02404c048150060580b81a042628139770500a6262ba0300bc1e02c0613d810033020094203f43c605c0000100ea7819800, 0x44898121ff01f1d4170030000740501780c0481382802a00c103f67d8898121ff01f1d4170030000062f80f0000280902702f0180a8100060580481a9ec03e1bc348b086c018000140481382802e0240a8180661e80d226, 0x57c10d5f812822a316f80a01e01804399056a5c0300000c0555e00600002de30010285c40a80002001800c4700c00005bc602881c08000004aac07800004abc0500000311c048000120280901780c0740181c03c081fb3ec, 0xead40c00000602804806034af04080f02a0780e41151805c0c3992480747408a0422a56743202e00001acb5a80841080000eb4c10800002b780e800014a5c3982b03000005bc60289d80b8000164800a8000060240e020, 0x44000011d303c000011cc03a000038380280000180603402804abc10203c0aa2602e0a80981818afbcf081c0280740f00c81d01c10abd41505e0c1fb018000010650420000580c01800005bc603c00005bc60288140e800, 0x4a09e03c1483c06c14a1f41a5322b45805606c0000754e0ac000023aa0a40000303a82a1f02700000c0301a0140255e08101e0551301705404c0c0c57de7840e01440b01c1081d41505cfd81e3b115a3902204a0003fab4, 0x1020700500f02a89a338170260a80c1e118afbdf302401878c0d9f281273c0f42985105140a2a270075052d78b40300002903c87e37c703de078000030140240301a5782040781544d19c061e303805c15013030314041e1, 0x2710196b82184005c0000300c069134670180540a0120300a8099fb4451ce3a0220360000180603489a33809018048f081502881603a0b50d0380e1f20330620322243e0b44742809605c0000b7ca054000030120180d2bc, 0xf62e0e21a92c719dbe16104200010be91711163020104200101a2d7af1805c02100002df801e00002df581b00000c04806034030091e102a05102c07416a1a1e01805404c0e2268ce05c0dc188ac78d100228511c8eb281, 0x1e2b182d88490a96d2e0325c4b254a18b58e9a9439495a4261749a541096812a06341131df9bc04a00034a5103e11c071a50dc211352625cc04411c098725ecdeb9e33a4a0ef3d32960940004701c9308982145c8b1f4c76, 0x58c96d2e0844d4a1ca48982d216e428325c4b254a18b75e6cdfb89f688fadec909520349362d25d3028e502139f16012bf09ed3c6794f40420012606c4a21a40f80e08f160222625cc0443702308a0c44a88355a1bc35285, 0x1c4fdc518467b208502c07416094e500e000f6502a0781cfad024173f716a118253e23720c1de42d1723c1e704a00218c0d3bc8062e4783ce0940024c0d811c3481f4a2111312e60221b81184506225441aad0de1a9428f1, 0x40805a7c4fa01a0920081901c0180000b004038070001e41fc0700e000039260470d89443481f088989730110dc08c2283112a20d5686f0d4a144fac64b69704226a50e5244c1690b7214192e2592a50c5b441e2245d79b3, 0x890b15531651f40480000c05208a27012000038064328567c014c14022000048280200000301001c0000300358a47a2680d000024018150180000300347c024000030380240301a578030090153c205102c0e02e06c0f12f, 0x3a04802c688ce0810414b0170b115a2a8e80480000c0528762700b00002c028050000240180c01c0421f01d3c6888088130540480c01200003007010006024031e34450561f01d5a11600942b8e889514c282027800d020, 0x1e00008009018050028158ce0800201d024014000100120480b82b0300140ac674100480000e02078d110110300022c45743605c000048180100001001201634015000038080123c688906c150280000180c0200240743e, 0x82919c149e383c8361f00105652e164103ee044008000180380800501e0280300903489a339e004e78e0f20d80e04a2c4525113ea7c016002020e682678693c8f28200200000bee002000015000240000600a0140000600f, 0x2038081e300800000815002000008040020000280c01c0800214b03a8222c45701605e160088e8a049c2d70080000280300c0240bc578b0170fcad789a0208f2820100004b052010000060100120380180603478013a26, 0x87c07402c5783c0acf84320060000180c00c0240243e03a01415c5836ab60150132cab31278fa58662404101094028028001287198e80a0003409e144010000060040060380300987c074a5c328207c07d11e83e59402800, 0x600800c5a0020000100c03a00800002006868018000180180280e0060100080283d058f821c84000800007004b100100000a018041f700a0000080481002000001009054028000060040820d0020000180901803407004, 0x0]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4
private theorem chk_0 : checkSymLeaf 480904 129696 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 2089 90 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 129696 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
