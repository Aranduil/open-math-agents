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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 946323) = true := by decide
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 480904) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 129696) = true := by decide
private def ptags_0 : List Nat := [0x2e0630002b063000170630000f063, 0x1c01718b0004f663000780630003a063, 0x51c710005da710005d671000514710, 0x520710005de7100051e710005dc710, 0x5a471000564710005e2710005e0710, 0x568710005a671000526710005e4710, 0x5da8100051a810005d481000514810, 0x5e281000520810005de8100051e810, 0x526810005e4810005a481000564810, 0x5d4910004d491000568810005a6810, 0x4e0910005de910004de910005da910, 0x5e4910005a491000564910005e2910, 0x516a1000568910005a691000526910, 0x526b10005dab1000526a10005d6a10, 0x5e0d1000520d10005ded1000526c10, 0x526e1000520e10004e0e1000526d10, 0x5a9310005ab2100052701000526f10, 0x4d661800554618004d461800454618, 0x45e6180055c618004da61800556618, 0x560618004606180055e618004de618, 0x5e4618005a461800564618005e2618, 0x5aa61800568618005a661800526618, 0x51a8180049a8180051481800454818, 0x4608180051e8180045e8180045c818, 0x5e4818005a481800564818005e2818, 0x5a881800568818005a681800526818, 0x456918004d491800454918005aa818, 0x45c9180049a918004d8918004d6918, 0x5e2918004609180049e9180045e918, 0x526918005e4918005a491800564918, 0x5aa918005a891800568918005a6918, 0x564b1800568a1800526a1800564a18, 0x4dec180045ec1800568b1800526b18, 0x526c1800564c18004a0c180055ec18, 0x564d18004a0d180045ed1800568c18, 0x4dee180045ee1800568d1800526d18, 0x564e18004a0e1800460e180055ee18, 0x526f1800564f1800568e1800526e18, 0x569018005270180056501800568f18, 0x454520005ab418005a9318005ab218, 0x45c520004585200059652000594520, 0x564520005e2520004605200045e520, 0x5a652000526520005e4520005a4520, 0x564720005e2720005aa52000568520, 0x5a672000526720005e4720005a4720, 0x454920005aa720005a872000568720, 0x4d8920004d6920004d492000494920, 0x4de9200049e9200045e9200045c920, 0x5a492000564920005e292000460920, 0x568920005a692000526920005e4920, 0x5a4a20004d6a20005aa920005a8920, 0x5a6b20005a4b200049cb20005a6a20, 0x460d200045ed2000460c200045ec20, 0x5a6e2000460e200045ee20005a6d20, 0x5a7020005a5020005a6f20005a4f20, 0x454628005ab420005a9320005ab220, 0x4606280055e6280055662800554628, 0x5e4628005a462800564628005e2628, 0x5aa62800568628005a662800526628, 0x458828005968280059482800454828, 0x4608280059e8280045e8280059a828, 0x5e4828005a482800564828005e2828, 0x5a882800568828005a682800526828, 0x460c28005aab28005aaa28005aa828, 0x5aaf28005aae2800460e2800460d28, 0x5ab428005a9328005ab228005ab028, 0x5d673000556730005d473000554730, 0x55e7300055c730005da730005d8730, 0x564730005e273000560730005de730, 0x5a673000526730005e4730005a4730, 0x5d6a30005aa730005a873000568730, 0x45ed30005e2c30005e2b30005e2a30, 0x45ee30005e2d3000460d30005ded30, 0x5e3030005e2f30005e2e3000460e30, 0x5d6a38005ab430005a9330005ab230, 0x5e4b3800568a38005e4a3800564a38, 0x5e4c3800564c3800520c3800568b38, 0x5e4d38005e0d38005ded380055ed38, 0x5e4e3800564e38004a0e3800568d38, 0x568f38005e4f3800564f3800568e38, 0x5ab23800569038005e503800565038, 0x458a40005d6a40005ab438005a9338, 0x5e4a40005e2a4000598a4000518a40, 0x5e4b40005e2b400051ab40005a8a40, 0x5e4c40005e2c4000460c40005a8b40, 0x5a8d40005e2d4000460d400045ed40, 0x5e2f40005e2e4000460e400045ee40, 0x5ab240005e3040005e4f40005a4f40, 0x5d6a4800456a48005ab440005a9340, 0x5e2b48005e4a48005e2a4800458a48, 0x5e4c48005e2c4800460c48005e4b48, 0x4e0d48004a0d4800460d480045ed48, 0x460e480045ee48005e4d48005e2d48, 0x5e2f48005e4e48005e2e48004a0e48, 0x5a9348005ab248005e3048005e4f48, 0x5a4b5000564b50005e2b50005ab448, 0x568b50005a6b5000526b50005e4b50, 0x5a4c5000564c50005e2c50005aab50, 0x568c50005a6c5000526c50005e4c50, 0x5ab450005a9350005ab250005aac50, 0x5e4d58005a4d5800564d58005e2d58, 0x5a8d5800568d58005a6d5800526d58, 0x5e4e58005a4e5800564e58005e2e58, 0x5aae5800568e58005a6e5800526e58, 0x5e2f60005ab458005a9358005ab258, 0x5a6f6000526f60005e4f60005a4f60, 0x565060005e3060005aaf6000568f60, 0x5a706000527060005e5060005a5060, 0x5ab260005ab060005a906000569060, 0x564f68005e2f68005ab460005a9360, 0x5a6f6800526f68005e4f68005a4f68, 0x565068005e3068005aaf6800568f68, 0x5a706800527068005e5068005a5068, 0x5a9368005ab268005a906800569068, 0x5a4f7000564f70005e2f70005ab468, 0x568f70005a6f7000526f70005e4f70, 0x5a507000565070005e3070005aaf70, 0x569070005a707000527070005e5070, 0x5a9370005ab270005ab070005a9070, 0x5ab478005a9378005ab278005ab470, 0x8906201005ab480005a9380005ab280, 0xa9062010a1062010990620109106201, 0x9146201089462010b9062010b106201, 0xb9462010b1462010a9462010a146201, 0xb4462010ac462010a44620109446201, 0xbd862010bd462010bd062010bcc6201, 0xa9882010a1882010998820109188201, 0xb448201094482010b9882010b188201, 0xb44a2010ac4a2010a44a2010944a201, 0xbd8a2010bd4a2010bd0a2010bcca201, 0xb44c2010ac4c2010a44c2010944c201, 0xbd8c2010bd4c2010bd0c2010bccc201, 0xbd662010ace22010a4a220109ca2201, 0xacc83010a48830109c883010ac48301, 0xbd883010bd483010bd083010bcc8301, 0xa9ca3010a1ca301099ca301091ca301, 0xbd0a3010bcca3010b9ca3010b1ca301, 0xa48e30109c8e3010944e3010bd4a301, 0xbd4e3010bd0e3010bcce3010acce301, 0xace23010a4a230109ca23010bd8e301, 0xa20c40109a0c4010920c4010bd66301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xbd8c4010bd4c4010bd0c4010bccc401, 0xbcd04010acd04010a49040109c90401, 0xbd664010bd904010bd504010bd10401, 0xa24e50109a4e5010924e50108a4e501, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xbd0e5010bcce5010acce5010a48e501, 0xac525010a4525010bd8e5010bd4e501, 0xacd25010a49250109c925010b452501, 0xbd925010bd525010bd125010bcd2501, 0xbd665010ace25010a4a250109ca2501, 0xa25060109a506010925060108a50601, 0x9c906010ba506010b2506010aa50601, 0xbd506010bd106010acd06010a490601, 0xb4526010a45260109c526010bd90601, 0xbcd26010acd26010a49260109c92601, 0x9ca26010bd926010bd526010bd12601, 0x8a507010bd666010ace26010a4a2601, 0xaa507010a25070109a5070109250701, 0x9c90701094507010ba507010b250701, 0xbd107010bcd07010acd07010a490701, 0xb452701094527010bd907010bd50701, 0xbcd27010acd27010a49270109c92701, 0x9ca27010bd927010bd527010bd12701, 0x94528010bd667010ace27010a4a2701, 0xacd28010a49280109c928010b452801, 0xbd668010ace28010a4a280109ca2801, 0xbd669010ace29010a4a290109ca2901, 0x82c831107ac83110828831107288311, 0xb3943110b35431107aca3110828a311, 0xb4163110b3d63110b4143110b3d4311, 0x828c4110b41e3110b39a3110b358311, 0x93546110ab584110ac1441107acc411, 0x93d66110b3d4611093d4611083d4611, 0xbb944190b41e6110941e6110939a611, 0xbc16419083d64190bb164190bc14419, 0x82ce5190828e5190bc1e41907358419, 0xbc165190bb165190bc145190bb94519, 0xb3947190b3547190bc1e5190bb98519, 0xb4167190b3d67190b4147190b3d4719, 0x72906210b41e7190b39a7190b398719, 0x7ad0621062d06210829062107a90621, 0x83d66210a414621083d0621082d0621, 0x83d68210ac14821083d48210a41e621, 0xab58821073588210ac168210abd6821, 0x829272907a927290729272906a92729, 0x83d2729082d272907ad2729062d2729, 0xa3d69290a4149290a3d49290a394929, 0x6a928310a41e9290a39a92907358929, 0x62d28310829283107a9283107292831, 0x731283106b12831082d283107ad2831, 0x83d49310b394931083d283107352831, 0x83d69310a4149310b3d49310a3d4931, 0x73589310b4169310b3d69310a3d6931, 0x729283906a928390a41e9310a39a931, 0x6b12839082d28390829283907a92839, 0x9c1483909bd4839083d483909b94839, 0xb3d4939083d49390b35493909c16839, 0xb4169390b3d6939083d69390b414939, 0xab54941073549410b41e9390b39a939, 0xac149410abd4941083d49410ab94941, 0xab58941073589410ac169410abd6941, 0x4a182000421820003a1820ac1e941, 0x6a182000621820005a18200052182, 0x639820005b9820005398200043982, 0x6c9820005c982000541820004c182, 0x4c2020006e1820006d9820006d182, 0x6da020006d2020006ca0200054202, 0x532820004b282000432820006e202, 0x43a820006b282000632820005b282, 0x4c28200063a820005ba8200053a82, 0x6e2820006da820006d28200054282, 0x6d3020006cb02000543020004c302, 0x543820004c3820006e3020006db02, 0x5390a0004390a0006dc820005cb82, 0x5410a0004c10a0006390a0005b90a, 0x6e10a0006d90a0006d10a0006c90a, 0x5328a0004b28a0004328a0003b28a, 0x43a8a0006b28a0006328a0005b28a, 0x4c28a00063a8a0005ba8a00053a8a, 0x6e28a0006da8a0006d28a0005428a, 0x5cb0a0005430a0004c30a00063b0a, 0x6e30a0006db0a0006d30a0006cb0a, 0x6dc8a0005cb8a0005438a0004c38a, 0x521920004a192000421920003a192, 0x439920006a192000621920005a192, 0x541920004c192000639920005b992, 0x6d9920006d1920006c9920005c992, 0x6d2120006ca120004c2120006e192, 0x543920004c3920006e2120006da12, 0x53a1a00043a1a0006dc920005cb92, 0x5421a0004c21a00063a1a0005ba1a, 0x6e21a0006da1a0006d21a0006ca1a, 0x6dc9a0005cb9a0005439a0004c39a, 0x6dca20005cba2000543a20004c3a2, 0x4c32a00063b2a0005bb2a00053b2a, 0x6db2a0006d32a0006cb2a0005432a, 0x5cbaa000543aa0004c3aa0006e32a, 0x40006dcb2000543b20006dcaa, 0x3c00000034000000240000000c, 0x740000006c0000006400000054, 0x114000000940000008c00000084, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x1cc000001c4000001b4000001ac, 0x204000001f4000001dc000001d4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x774000005fc000005ec000005e4, 0x8c4000008b4000008a400000894, 0x9140000090c000008ec000008dc, 0x9b4000009ac000009a400000994, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xaec00000adc00000acc00000ac4, 0xb2c00000b1400000b0400000af4, 0xde400000dd400000bb400000b34, 0xe1c00000e0c00000df400000dec, 0xe6400000e5c00000e3c00000e24, 0xf0c00000f0400000efc00000ef4, 0xf4400000f3c00000f3400000f1c, 0xf6400000f5c00000f5400000f4c, 0xfa400000f9c00000f8400000f74, 0x10240000101400000ffc00000ff4, 0x10440000103c000010340000102c, 0x10740000105c000010540000104c, 0x11140000110c0000110400001084, 0x113c000011340000112c00001124, 0x11640000115c0000115400001144, 0x1344000013340000132c00001324, 0x13640000135c000013540000134c, 0x13940000138c000013740000136c, 0x13c4000013bc000013b4000013a4, 0x1654000013e4000013dc000013d4]
private def c_0_0 : List Nat := [0x5082d1f60002544ad3dbde0007e5190237ba001e002d798000091e405a001e63dd7bcfb1fac0a05a0481040b504048000af2267fa058000c23d4f8020000fd416812040a080900004102810000816f75e607405a308f502d, 0x4c41482ba1a45f02e288000e81854c40b0008dcff0234789dcbd97d1949f53aa4402a31d48a7452045e0500046e3746f8ca47c8e9ef2662c4585f623d53a928570ac4c097c7abf5000fb11e8b450ca10a23ec00037458a3f, 0xac8693991b492a3c5694543f1580005322a4a4f7a731ce3a88c24c8aa000092128a8000092118a60011b9fe046fd52223b1bc8e9ef40a0609f5311148a286cf422081610c758e64611492b89e06679e050000247d229000, 0x78a0922c29478cf25e3c590002d08c2338b00013fa6423515c00012424844188448aa0cc3a9e83dc30cfc8533de7a45745500004909211088a903bc553f23162b09d3de7a4548b11ba910560b449915400231436374f489e, 0x4c60c62c8448b427429c5b1869c88d12a256a392426a2883ed1045b0007a01323550c46e2d8003de7a4548b14982b0752338b400131a7e23098c00012424844221f93fef2c299153e87bcf4bc11cef09232018aaf0de2457, 0x25491d1a0ea1907bcf409d8b6000299153de7a5230a98ba00009459424844220244c60c62d945231161001e913a14d3445c1867a01323554046c3221b4582bc592958b60012427251c4aca226a4403ee2e00002484908824, 0x449184000261f67ba3000002484908a7106315d390242351708d00002414d0489d8b64602b2314528c08d8514ec1dc3a45e8be00009212422a85510318bc00140265237174000128b2849088448b715c18c5506717538918, 0x8c2000092814cc849088448b3184f79e91522c5234558ae0922d4588b40000926650316e2ec594248444e85341317c8d4558ae091340268c07a0f71f3490374543c0782058a3201784a594ba297882bc4f3c5486f18320f5, 0x8b80000921242209131831088794f64613e2f01e0bc28c45108aa8652ca5d0482622718c2c1e84402a2310004f67f0950a84e492461c63000049422275282782b22828ca194b8f604c881018587869ec89c620007bcf48a9, 0x3e2091318318c45148c2484668a04f89e8c08c54faa00c28cc00012424844122334c60c5240448c245504c5c13e1613da6a0a20987da2b4062c872a1a4c02ad1980022a9a0a22488c08822e29f5402a0840611f086d2e0c5, 0x13e1623114422b18cfe0334e6a3c8c4560002a1248c81868d13892a8c6000092124220c4f2a2802c51946a8f1860ccfe46200004909211062f002245c066a8d5207418515a2b0003d07b85445c00004909211088794f6461, 0x434849088443ca7b230a654e6098950564331685801847687d159161569a52c0f68b4000092655467c5e02a41841d0f61e542484547a4902c2a07b22b4769a48b45a0000490921108899940c5a3ca7b0f8c6146715c18c56, 0x422110f29ec8c20c43d97d546a903a0c2434324fec5a8b8160fe0a84922c05aa288c40000921242316914016030a3e2d000024a8cf8bc05483083a212422110f29ec8c31682c21b1502c11045a000049519f15481d1e00c2, 0x3e2a8d520748c716a2e4640b07f0540b049316800012424844221e53d9185519f15481d231a288c805947c64000049519f1780a9061074424844221e53d91862d21a4511705a8583f91900009f13c8c6318000247c5e0212, 0x980c27f8ce00009212423171188184909fe3002453ea8030c6600004909211089185402491504187b204787190948582569a62e0268ca000092124227f01327f4c80589529652e9ec89c6400004909211088794f6461, 0x4511a5220c71bca910d0748d0000614698d2000550b24971a4000128c4849088443ca7b230816232991390242289f9138798d0000094623e2f01e0bc2424844221e53d91862d0798cb1984f8584cb19cfe0b044e8a00b465, 0x3d879509211089194fe8c41bb1a1402491ec9894d8e604c7f23280002479509211089194fe8c48bc376311f17807b2340188cea393fc690489114e0c78d0000091e5424844224653fa3122f0dd3e2f00f64618b87f04fc68, 0x53e18635000024794f6456424844224618ca1f22e17b8c47c5e03c178488083204786f11e2c684fe9914d8161eca594ba35226f185792b4da86c30c6a000049092110480994faa050c3d43081644486d470b28d000009462, 0x8bd1581897d5489c4610564868c4322000001d8621e98d600009456424844221e53d9186314652f61f22e46a1508800c0b051d1a8000123ca7b22b21242211230c650f9170bdc5e8c47c5e046a03119d4727f8d20912121b, 0x4c8fd4d0c78dc000090dd424844221f43df185e02014ae41e3625614e31d2246d00041c842608d80000946a8ac849088443d27f44e8534128013912b2549c53d8794608c428a0000004a35212422110fe9e90a69884ea00, 0x3c8000094568d4849088448d68006e9e88dc4ac3212b000049092110891aa2b46b400374f412b4189b4289e43d6f35e723079e1e5e83d1226a2858a8e51a0589580002484829a094e44ad1ac678c84ac000124248454d824, 0x2283ad24a8f000f010aa15000049092110480994e26d0000490921102c061479e400004a352124221122b46b4011b44e92b2560000946a424844224568d68006e9e825718d18a1b0f27900b01851aa5c5912b000a39158b2, 0x8c80000946a8ac849088448d7179000dd2560c4beaa48c8274fa1ef8c2f012b0c2158910958000248490892b063158beaa48d411235a001923762f1e83c89b50a8c2436a3c3a21f3e81ee3200046886d208644fa9882a23b, 0x4a35456424844221e94001d9000000244acfcc6a8ac8490884413a148f79e98c82b86f8ca4ca1891f02447a31c562588c8000092124221123509d3d24acfc8523ff1591a9fc0c40991f0c91bd19d3fa4402ca594b8af, 0x13c154f7a734722b91025844a4508c9071d093633800025158650df8c84acffc6a424844220c7546a906146047c90432231434278f78ae15896230000024a9151a1242209136a9c4fc7ccf746002c2d03a0ae43e88631c60, 0x8e01e44f2a44da308f9a1a0e91c4002304621d02a0644cf1c0000128c1158650df8c84acff9f98d48490884447d19c18a7f8de2b8f78760f3179182310e8150322678ce001101ee0311bc000df468a8d520c248219118a1a, 0x2fb19c1227f02c0614829615f19c000128c8802301e84248451fa7e04c0593fc6700004a3212b8ac849088441be32a304670488f6389ef15c7ba37a6d04c0c55029f49041e3625f1eb180000128c84acff9f98d51583b45e, 0x43e8ad4721b22c450612754403ad48000024802338de8ac31e350768bd192301e82567fd0921147c904612a42fa9fc0b018520a5857a9000086d20864482000094568d41da2f464401180f412b3fe84908a444303083caa4, 0x2c0614b29715f1c000012424844222903df191004603d1158132a047e31c5627e4da058bd97d490a692b46c1f119c000128c8802301e82567fcfcc6a8ac849088768bd19c63a900489b41329a4fc5f51aaa08e00583209e, 0x8c07a095c5647c3263727f2f67923880002480095c5642484633c704fd1c40b23e4fe3263380002519d004608c84acffc6a8ac84908a7e02c9fcbe8c9548a8d208c28e200009464401180f412b3ff1590921106231d3fa44, 0x244ad092110485894e1ff000049092118ad1a8959ff8c8802304670491c238a904fe5f464aa45469046112b000049092118ce092380445207be322008c07a22b46f3c84208317b2fa95d4800002484908c670491c232200, 0x4b0864560c90005f4ffaa354918a2a453088801089f43e80000917d1928fa358dd42a3090da8f0e887cfa23013c7d0001e93fa1d829a62422000092a35484ad0921108818cb01f43de7a54e3c00e83e8612584362b900000, 0x4ae2a4530883253fa48048588ff8fc540a7cbd9f43df1794d28e1ea1a03e06345e794f63c00c31a50da25150324000124087d00012b8a914c2217d8c4a91519ff3e8276291ef3d2f003a0c91848691a0574ca9cc7e855, 0x883240b27e48e3e8f78664245f6312a43c8a8c4ea154621d0648000247cd0a8008a914c220c902c9f895a471f47bc122128ca18c3b29b42400095c538a83240b27e08891c7d1ef0cc090bd87c5368a4318183ca7b22e212, 0xa44663625a3f29c862a2500004901a030004ad08c548a62b87ea3f46aa00121194c88600012b8a91bc570fd3d0a000c2120009fd240fc4220022a4531920c4958440f218c4e876422a6c638244308f46e9e40004ae2a453, 0x3d2846369e53f28602946f2104192ba180008486517b8a914c648312568d4fe1608dc860004548a63241892b089194f24523de7a5e00c74228490c24903080d128dd1be7e4292652c05891f21200115095a11030910fe0a7, 0x3ca7b22e4548a61100b46f0304185429652e7d057bc378886c28bc546ef18309e4001152298441920c50917b4301e4f207c3ca7b112c5c8cc88114906150058fa4684fe324000123e2894002122f7152298c90624ac221ef, 0x1924ac5b24a15c3f4f4018452a18330b60005185b2290cca11f60b12c48f85b0001924ae2a4530889fd088242c4929091fd7d88600045b8ba848000c9257152298443ca7913fa110d0929142331627f4f200044af01e0bc2, 0x1628a00b14644ea18330b60002d84e9ec3ca4ac348c90b09951a8c33c89287b8e74c4790000c946715cf20001924ae2a45308879031a188de2d8fe8533f29891fa4a8ae848b10b60003f47626546a30d1f8008a91be29816, 0x3d892a2fc552344680023a46e7f9ee8234c40c061a755483190980002484d090004748dcff1e40469881802e4eaa90631e400114e2a12b16c0c419a6d8b49a4319e400032495c548a61105b09d13e1a4f29ec3c87f454a4a, 0x478468f4a1c3c810c11a13424988f404405e0c13a8c65481d43d22f3da18455a9d48e0940ba8123400229c540887900023a3c88488d1fc427150958b60623222d1ff0c69a48d0003c88dcff3dd0b07a0f745c1d884c648b6, 0x4748613a8c6190318003de4748dd3aaa44ec5f0631290b08e5348564328c030a9d2c2a048c11b452318003de4748dcff0230609f5310150a64a53d85645d02d154634322cd15a18000f792223b2344a5098004748dcff0de, 0x4520011d11a48837d1e2393fc8ddee9e408608d092624d2110178301869d55227645605c8dc5d4922b4f68780ce8a48d0003c810d09044494a04760ea4300953029d1ea8ac002024064210c0000248090100046e7f811bde, 0x4ee1483ba1b4da0000920c4e60007d0ac50c8f4b02720007a4f7c611ba2c52224c1589b4004548a6110f29ec8c2960002373fc08e0523c7bc8e9098c818c9d5321e906046821a7d2528488aa7b4423a873a564ae0c87e281, 0x482000830ae4987f08a24e0002d92c4538a84ac221ef422058f4a4e20c2b8840fd48895d432801bc0903aa3e482904000b64b114e2a12b0887bd088168a4f00f48c928ca594b8af4da7e53945949c9cc830ae21044d1da57, 0x15ea3127000024805008003f22d92c12b8a914c221ef4227a5208fa15841d2223d15c5807bc6f4ae1483aa654820005b2587967e629c54256110f7a1102d149e03c17847a52081849c9812fbc3788395e2a371eaf19e43ca, 0xc6190f7a1a15c1e8f724e0009b629c542561105b1ef42205a293c01929052727214e8052f9064820023625a49e30857a8c4e400120a6d8a914c220b68a4f00f49ef1924ac7d0ac20e8f4b00f753ea81008f50c2969110c2, 0xf60014ba4922e2b87da1f0f67bd1081450c0013e9148a2a011640b42a8c0130653ce9c8001622c2a0132a9c2285f13ea77060800004538a84ad209e50627fd1f1604009942905200037c6ea37452fd62a12b3c8904f2833, 0xa408d1f23a7bc9ed3b2650605893320047a79c338554628c205a3d0000901321247a0011ea9a18e800000dd1be8dcff3dd49c14811a3e474f79002662f8a901827d5340553927b4caa185b813424090f387b0ce884f70ae, 0x49c1481187b47a9c8182775480bc63a73472a194725b492465242951d297c7abc678af1147c520f21d90b076000f31e0bc251e000570e63de8743b28e0000548a29250c0013e9144923ac732574e40006e8df46e7f9eea4e, 0x13a1dd0d8520001d909a4446e7f9ee852453151208c7066148000123e27cc3a8c7000378290304eea90638520001843a4162328580001282a464004634341ec000764269113b8c918e8a5520790008dcff0dd1bef751d3de, 0x7a2f49e985247208d14a7d4c445143249501144731e8460278f3a2f04c8f94f3dc7a8f55edbd77b4098004538a84ac5b22506227431a9a4601991c800024f38f9800024f34f88000247acf58000ec84cff0521889dc18225, 0x16c8e8640520008dcff0764888ec6f23a0f20982945242c86d0d05704c000f20430460c0f44510a40003c8764883791d2134768dcff07b42c148132394e608c21c513d0098003cc0ec9106f23a4768dcff1eb3e27cde7bd0, 0xa4f783b1e94387908d0430464a5092760609f53da650888588a8793d6855108671ce3a93229e4ac3d4be2605023f4130000247c83c80004c8f109bde0a431a29c542562d818c5a3fe14c31a690ec001149e44787a5ef213, 0x609f48aa215023a90c0fd14e9808d00079879021a12088838130220468d933a6b1840c03b03218ca052328b02e2bd4b91b28c9b07b1ee0ce189140c60000501128118c001e60c2060a843b000024828290003fc8dc1323c, 0x3f87a094a2b0f49a40ba633da91c7c9f2000f30f20434240988d032548a8c6111a000f30f2043424111070262348c93126918a99d3b1f250205c8da965242bc8d0003c810d090252c49a22ea2b3e4001e60262529ed3b265, 0x426001e61e40868482220e3f60988d20a1840c1512621904a4fe20a000f30f20434247c8190443f609933a751907f0f41290f49a43c86153a5854081402e46d41a9715e828001e40868482220e3f60983b2674ea9d0be8c8, 0x3c810d090440a48381320a46c0954ea2b4ee0bc1929a414001e61e4086848220c20601d9099197a90513e83242c05110a8c430f4d14bd2840f420ebcf8350660b9f13e68ac0042182503a08c0f4520000941342c0000940c, 0x4faa680a814064a4c6122b4e08ec001e40600bd3ba0a0007a4f2043424110131fb41c1486320a4569d51da7d05e9dc8d0c83f87a09487a0ea8c8f6a1d1551b12e11a0007900a81445a8ec003cc3c83081822b5308ac001e9, 0x83305d148003c810d0904404c8391e3de46c08812a3d4940bc1929a49c000f20434240941101402ea111e80004c7a4f20434241108d3de46c08812a3b4788840a017508468003cc43029e36206478001e61e40868481320a, 0x5280c057a4b52e29c8da024067f056a36000f78f2043424098178324c41d8f91294ec7c8003cc49c79021a120884681323641408812a3d8289f54d29d02a0c949a4a184861099194e0859460a74531b2101ed83a27e0d215, 0x3c810d0904453a9c94082f064a6939000798f78fd8264e41e4f6a830b01a4fe2654d82b46407c0c280d2528614e9c80046c4449680a8304faa18001e83dc2b54180013f18c342154d61853900079879021a120880500ba7d, 0x1d49793d8e715446d190f81eea29270004be974832290008410446c40c941028ea41a9ec0b0ec52e81c0c20500093d0281640a001e60264ea308182a23e40008d0263c810d0904449c8a5ef1fb18c7c91b27250209463000, 0xa64a53d85645c185188694ca8d464069000a794e9614de001e60c63faf78132753e430902a134de2bde8a4581af40f8bcf3e68e0003cc4207f9028a73e88a4838ea49c9793d9061ce2a9102380b02b0f4a05000f3053907, 0x2c49bcb0aa00c28d5328681907ec7e0004de58834161540185328332fa849250311f89f90f8160d0001e60264ea7c86120f5440b934800252161340564628c030861000318febde4681a4348004de318febde2349a53226b, 0x4c3f132a324d23153b2a40b046cbe2201d87d12e0a7440000170c33f87a02c269000318fe91a0a64a48aa7b0ac46113a650009f5311151f8000631fd7bc469378692c4585500614ca8d5348c81f87ed3183306284830800, 0x23414c94a2e4f61593780079846509c0e82d04a07c114d6001ea3d6532f6031bd94d2001e62134410353e4024cb00e02c0680f021328000250253280002500110000798184132205025f0beaa454630830800798318fe91a, 0x45e2783080079808200c048069f0000127be9bc003cc18c098612693d6915358af42c8160a0304d2001e60261848e0308c63faf788d26515e814180768285f10b2694d69bd3927979ef4de83d24d2000f89f34e4000631fd, 0x234318febde0c314e2a0c916c0c43445a3ca7b0198aa8b81613d9fc1902a11a2604663a925058000468308b6257150631fd0a618d310690d1154340007983188d02647018534a6704681457a207c09bc53a653e01913e22e, 0x24f88630000ea31cf441678230de13cb788f25e2bc7186000308c92571522985804c2d81889d0c61a0199e83dc3746f8ae47c928121627d81a4003cc546a9061068000f306485804c794f60a9154970610c58bc18400026, 0x621a0198c318e7e46ec613d01d52b2711d4184003cc187150134530621a0199e40d27bc2c1291ce9ecfe2011d42b853a6018e001e645404d14c1886806679034c520c232539a7718484c8cc5e7c7034618c67c29bc61800, 0x160130c418a970620001521606e8613e897821a123f880c220eb41c7c8638000b009854869152001e60c345297883869000f30131e40d27bc30a418c28046186100029e3625a4ae314618003c81a4f78618a914c2c026, 0x3113b97b4ec96c730c40004a473a764b85ec62000798184130a918e2a8622a21851a533a4b4fa2bc11a207c07c1378644f8898548007982a43082618e29c62246164314640c70001842c015162948640004109480a0c5, 0x2c43092d24b8d80548d162000f30130a70c2a893e8c24ce92c118af3e08803227c44c588000a90c231c8d1068d881d032480300b9248c70001850404342483d0384440c3207591a000184f920e190000308304ce311ee8c7, 0x4c58937be015e2a43085854430933a755223e1ef2324faa6d3ba0019480d2f8430263e4fa2974042b08b8163f404c000610b0418731f44ec10c651fc194001e60262c49bdf00af18e92d510c218e001e606104c29c63aa2, 0x194001e606104c31c5391a3e40c12d25c1d65ed3b0ca00004c30a5e4ba41cfa04342480c220c81d23ad3d8c7000184b1013152418fa04305e8492504447a321333de02600101a5f0860b8fa24920e80924018152001e60c7, 0x60995028af15c001e60c804c31c538130c2162360ae4ae968fe0301d884057000798848130c714e110643de1d24691e0c8000f30130c714e04c30a0a544918610154963a4003cc04c31c538130c2468652a248c3080aa4b, 0x7981841301318e29c570c823432951246184055258130000c12e25b2f6328003cc04c31c538ae4c004c30c6c4ae968610304ca818640af0888146400041a85075043420320003cc04c31c538130c232a360ae4ae968218c2, 0x5303f1ea2707a4f4c65000510a247d8e90003212801304c184638762f81612327d046329440f92c2981330f64d8a248d8ca000a1d504582c09986500028a5194b8c800018533a4b0460553e8c700004c1317c2fa1a057000, 0x42483c188eb41c1a0003cc04c2b92e0c24aa99457a4a190940308680eca841720842481d078441d68383400015c970308ca060328003cc0261841341418e3083b2162f89292aa6515e9ad393cf7a0321280ca28894474823, 0x4de8a5f010715e8092f1064060cd2a2491849393b8ca000f305706104c928340a73e895421a3d18484933267088f78fda0e46c08c340000c23290406808681c340007981a0130ae4b83092aa6515e9286425002618504043, 0x8d82b9280c8030a0528a801fa31c003cc04c0b8610610861a06546c026809031ed4ca1d81807882885935a2e8a48c04e8c70001a06546c0261847d83305c8186382e0002b93b8ca0d096d3b0ec1f6001e606815c04c130a7, 0x4d68544fc5204409515a6247631c94868000049058c70000b9090681951b0570130b09dc7dbde18e0c4f69fb0f437cf40580002b93b8ca0d09d12c8ea18e001e602605c308638af1f80b8002454ca3f00001318e0cc340ca, 0x8631c2902e51ef0d01a021d60b8001e404c148218c70f28542b82e00010c2221204c001e60260c204c172120b03087e0af0d011018a050ec04c003cc15c0982c0c21f82bc650688d89406428105c84830a3c3da0c20a216, 0x15c0bc21a704164a43b000410830738ae0001d9082041ce1d80002f0869c1079290ec0020e0200ec39453a37040000f80510ec10d03a0f1cc1d80020842039c3b000024fc434000024fb4308007989bc633e10b0000f2026, 0x7ccfa109c0e81e9ad0b4147d2fd010020000048100200010420f82082cf04183c20ed070571134ce3d46202000092d410f515c001e1876418810738760000bc21a704164a43b00082107e0b3c1784081e18760400003b0e8, 0x790648207de185308684e0fb912c520a61a0000124121a0000fc0b0f8c104538a832434270040001e60441f89bcfa2297c241c750c64a6f8c18a6e0d0001e61193d70587e0587c6185f73f00d0fc9f9c1783306e0f3e5, 0x2262bc578000261a0100e54968883b0af15e001e61eb4e4f3de80fc232f49e9bd47ad061ec4197b30683bc1d84908057c2215e0000942315e000098201f9178341131ca2b8340004968883b07744a2b80001351e145e1876, 0x7f1005ff3f9806fea023fb7fa04830800024ff009000024fd829000040148100007de1a0578614c2319f704304c1e50a8c70a415c29000040fbc30a617dc9ce290c44602782b22f4f014c630008a427c4ea2f188000098fc, 0x4940502c000040f307c0f6504908610a800004c103cc05c14430a6f7c044d111e40b0f91f33e77d23a01320208680d090ad3cf18d16817150a5d190b71f0871410c20d0000098207980b8289e41ca888f811302a149103ff, 0xb07ac729e404c9c9e7bd07a244d2946c40c08811a8a0d0001e601305c160f58e54e4f3de83d122692d1124643a1dc308007980800982e3c8098218510c29bd0c2037c016089be4444f99f3be91d0fa8340a84c48c817beb, 0x15e1e113a2a0ee2bc001f64501dc5780042a7dc288ad000a15420f9150001e60130400b82c1eb1ca9c9e7bd07a244d25a227a4f4cf20260f21840a2528d8818182570d09882a22e7b21e14d06553cf55eb861000f300982e, 0x4400021a1215a81c2209f0f48188422118a05c12a464faa34110f606499a2e82200010d0901752e51927a07088818840c505e1e057a7e43a0947ca6650b1747b0250007c12587715e00057a4b1ca7ac28a2a3ec1e03c000, 0x4a093c540f60443e543a9f0c8f55ecbd704a001e601305c160f5a7279ef41e89131907900a04342405c72a5049e2a1110260f29fd440220460880005105a7acf89f31caf3de83d122608a2909f13c8c01100004514e2a044, 0x1ca9c9e7bd07a244d258430c2095038304a28890a8260f29483446c4c49f5280542288b8fe0b51607ed1f0550ce19535026000f300982005c160f58e54e4f3de83d1226889e93d33c810d0a8260f227d091064423200a017, 0x4a0000a0174e64a53d1f43def0c2985651e8b8110000289cd3c27925405c001e40280500001379810d0902e0b07ad390e579ef41e891349618412a6040e0c0130c802805c112504fa3e411a87028001e60133c80b82c1eb, 0x5c000098141ec0852f9ee1ca311e1a8f05c000103cc05a3e141287540308b02404862d0168000400511124b8d81d1041ef1888e411a155400841680052aa50a2826000051398170444a473a7a1d4975e1a8f8a43102b230, 0x798081410c2190a2095a4305c3d8108673dc084003cc040a08612894842dc17000028f301002d05c88925c6c0e8309041ef1888e411a154600843328948490c5b82d000081e60c81f0a09440c21f258495a4305ca25210b7, 0x8d8820178000268752682d1ca2b9258af0600b8000143e88a48382d000051398172529e88c0221ce3a92602200004c0a02648c9f4109134e605c948e74f47bc2b1180a689c108001900b52821f1f0a20109612c0a8010800, 0x7a29bde80e579e9c8289f002b14e2a12b4da7e4188b21627a4fec630f698d120664468645582200004c1302104444c6402e0420000a01305c0bcf582d0a29410f8e88c67e2309f97ba0c14102e00004c0a0e515c92d28030, 0x440000a0210449cc0b915042000109440443201182200004c0a02004c39417a22496941288748d83a6290c447282011a304c42782a22f0460000a0133d67d0168514bc87d2422c20c1e924826000f300981404244c8b3e0, 0xf3009825042050111137c0f454aa6f7a045872bcf4e4144f80158a7150958c93f29285946c42287c18c633d23752221b1bc2b03d2603fe3f51a2350ae0880002104a04c110e53d60b428a1f45b18c110000429412946c, 0x5c7c1fb8a705e000f51fe0a20b8000210260940a3cc04114828a2d226149fba2080300e023f87f2fe9fd8127faff8fc3ff02a09800022042050098258a7150958c902c9290f0fa4fc0c5208b68c3148f48690a22b10c823, 0x940982205e08c13051462274f31f51668690b81202a88816a5e1540c0003cc14e1d91101500004c103cc04a44c0a852440ffdfbbf8802ff9fcc037f5011fdbfd0240480001304af30118260a28c44ea2a44e44c0a852, 0x4a04c109eb4e5148622151caf3c4f3d00f28bde88182268b1258540ee9883206351408c0002302a0984fc634600bc0a80004a04c2882f0000500a8c44600540001304a0881185105e0c00b1ed3ce7d8168b30248640a815, 0x867b40b8e820c8b50181852e9240b0330f914d408a91ee988090000263a00b8e52267adfb85202e0000a0223e80b52f1ed20d1bc2180004a04c108514447c1120128d8325250120000c01783200005411830000051e6022, 0xa81854a0630001582c06100004c129130b0000168320aa1580002145a154000430a214c2a000044058298000671502880006714c2180005a0981980006405e3182d0000c0090170000940a013044084288121ca7d016a5e, 0xd20ccfc87400018c2b0680d2000099160d000032066808190000640cc19c3200079900c338000cc0c1fb86600018429066000190180650c8000104010ca00030a200c80021280600c001b4c3d87d1022144400d11403000, 0x15a0001992b156000538a94c02a8000661502a400025026394540000f21ec4f8ac14e0001687c13e0000a1ef0f80001687a0f60000a1e90f40003b0784881e4000740ac18c590780001d0308631601d8000540c2a5830800, 0x18815c628000ec2dcf40c40001d85b9fc184000308510302dc00022030060000250264a05a8000405e85a00015e2c454a5a1660005489f8d82c4000a70a210c188af00029c2a24714e000568780ec9085700015427c558fd, 0xf4a50341f9164a585824415891c18a5a2569807ea4244019433c0419437ca58e61ce0001001304a394730002f44a0afafb1ca0000982523a37c000202cc3280002d0669606400018a3191a0c70001e43d8de18c00061017, 0x63cc835e1ec000320ae1663a4758f5774eecdd8eb000080128132f057093b021ea001aa0ea39eed5da1c31d6000ef9e077a3a8001cd398d50748003b8775d78e800008c1781213c1542c0527ee2a03e46c04d14e2a053, 0x1f00001281323c3e8000202d03e4004251ee3dc0042784c3dc000eb1ec3dc7c1cd6a46ecdebbd1d6001b5346300671b40f80003d87bb4639ad48dd9bd77a3dc0018831cd78c5b9e36c3dcce3636c86547b8006cad98ca8f7, 0x708d9cdb3660702047d8f5774eece78411303f074800028abc7e0006a8ddcd50fb000e88743a075c76dd7ba11d6ea5ca8f81d2da8ca19b6d03e0000b315c1907b0f83750a0dc0f76a6014c735638adb4c2b681f23e8a7afe, 0x370731a9b776f0614830000a210c0b81532466dc236736cd981c08120cdddbc3523c04180006415c2cc2884302e054169ba1eaee9dd9cf0822607e106000cf1c918b1f6000320ae1661442181702a0b59f8e96d4650c919b, 0x88312621c4788c4180043d894d7c7d800716cd0c48f80010fe208048843ac000151662b8320b42be2d4e93a265ce14739ab1d0e81d71d53b6ebdd08eb7523e0748fb20c651b54281ee0147c8fa29ebf8748001ec419b51ba, 0x22a0000ab441cece1ae98f228000841c8392eb1d59bf210001c43a620e6fce3baa2100019938931841c00015668e2c739ab87b0fc010eb0031047b90688711a23c491f66ba1434600400212c3237e749c58f83563ee1ec3f, 0x2520000a2ab2360000b8c405a184c81150fece08b1bf74ee988c91a0000889c9190001840b8c405a6408a87f22c4600006102e310168560c66fc8433271241cc81150fee608b1ab270e39c61b422e00010acf22c0001112f, 0x2106fc8a1172304689c117000054308171880b4843a97542348c91a25439daf0f622a1fc8b11a000468e438874c41ce39bf7544680011a6ba63c9533874c6fc8d000086144c79c807a4a4950000a210c0b81505a0d83f11b, 0x1ba9106f21a4368d42ba3a4850947b9278507846d9455825e8afb2d28c000278600e6c08a280012e4f968939000050fc12f000052309170003106401702a6fc8b91a118eac8388d71041c0001702aea5d508d2340002b063]
private def c_0_1 : List Nat := [0x58eaec7005000013c39b0e2c4001d93b13c658400354694375220de43486d1a857474908a334f7781344c16128c000b0bb276278cb080028a581608dc77ed5cf1b586d8610c137270858ca7b292c2000bd1282bec08b0000, 0x49e8e889a8c69478cb10505821400034a8a914c220b63de7a5208dd8a4f0230a011869105626020a78c64a6d782f09e192b422059278de4b11b12ba5a0ee8690d8fd46a15d1d1135181d54023f48e3046e30e6ae44828027, 0x1869105612b422059278de4b11b12ba5a0ee8690da601fa8d42ba3a226a30f18502f44a1870500011522984416d149e03c178490630a017867a46e9ef1869106f2588d895d2d07743486c958ac4c03f51a8571929b508816, 0x87a594b197a250c38f117b0923888591e356c7d8f1a3284d99bd1321a0bb451ac2112221cf10b0005ed841a32c6dccbd8006e2c24b197b000dc5b99a32d0001a50c94db1522984416d149e03c178490630a017867bcf48dd, 0x8d895d2d0774369807e8755006383e92d272d2864bc1784f0d278de4348d42ba3a226a313202453e9090f02e5a21c98e167172d50a315c03c17da7bbc09a5842836d2fe42ddf9e21b85896082e0003790d05747444d46168, 0x8527861636d85d0bcf14300be05800431690db0c205f000d51a534f23a52c283b277039428000296474f09e377c395b79812fcdedb9b72346140000b64b09b62a4530889063092b3de8440b1e91bb149e02011869105624c, 0x6249a0a602e00032536c548a61105b452780f05e12418c2805e19ef3d237461a441584ad0881649e3792c46c4ae9683ba1a4369807ea350ae8e889a8c4c80914f8755009092618e0fa4b5a513905c4fddeb542ce1407bc28, 0xe213800020026094b00710000803885f0001102089855a1400002305e0484f0550b009a2a4530a6a50970527ee2a03e46c0f41a0fc8b252c2c1220ac48e0c52d1174ae59c95a601fa9086f0183d07f02ba340490a0a1016, 0x8d891c18a5a1682d47a85077a1383907509c00010ad10ea000111400e40021282305e0484f0550b0149fb8a80f91b0134538a814c3d2940d07e4592961609105624706296895a601fa9080c1fc3d0880328678081382f05f, 0x25c639890772962da191bf3a4e2c7c1ab1f70f61fc4189310e23c4616c0019c33638c2d80002163a1dc0002305e0484f0550b0149fba200ca19e0242504d15229853528a58341f91602c89587c1501e9220ac4c03f52115f, 0x31c1f41734a09cd205b1e22842e4170001730aa1742d172002143b4172002128230242781302f0aa1622a4530a6a50341f922e1f0293f71511b03d0b252c2c1220ac48e0c52ba5a2569807ea4244019433c04192d21a8967, 0x9cd28231e260e11800376186de06e800346689c20c3000080040080010941182f0242782a8580a4fdc5407c8d809a29c540a61e94a0683f22c94b0b04882b1238314b42d095a601fa909100650cf010af8f725c060f4258, 0x1ce08c1781213c1542c0268a914c29a9452c1a0fc8b01644ac3e0527ee2a03d2441589807ea4225e0681735d1bc060f41fc0ae8d01214c4d08803286780857e362470629685a0b51ea3dc971174ae59db50b9302de06e980, 0x4c03f52112f0340b99b9c96703b8662200ca19e0215f8d891c18a5a1682d47a92e22e95cb38183d096004046284bb0270a6690374e298128ead9ba84232edf1952e6176118003cc14c298001bd77ad24dd9c075213800425, 0x692ad89f1b8084c6dd4c2e21644db5b6e5e2654ec91d714d90d902e000ccdc518823a00010173226002173476d660c858000460484f0262561f0834251cecd8178550b115229853528a58341f91602c8293f71501e9220ac, 0x8a914c29a9452c1a0fc8b01644ac3e0527ee2a03d2441589807ea4225e06a128e720ccd9972200ca19e0215f8d891c18a5a1682d47a8f725c45d2b9670300b99b9c96703307704685050a1484e5d90b1a40dd14c408e2981, 0x28ac8858000444f46e8000460bc0909e0aa160134548a614d4a12e0a4fdc5407c8d81e8341f9164a585824415891c18a5a22e95cb38c93bd0a1de9428530b2171e23861ddd4bab31c701a484600008c1781213c1542c026, 0x164a585824415891c18a5a168880328678084ad300fd48457c5a8f520c39d9b02e1d4d202312f034cb8e912e22e95cb38183d02d99b9c911c7159c3491983b8822ec5e42988111356cbc57503b07e375d81dc12a42c5b000, 0x2bf1b1238314b42d05a8f51ee0b87534808c2d8a136a172478c09e2386dd9d58c332ee104084405c0001c042088ac022000046049da8b9136478000f784a08c1781213c1542c0527ee2a03e46c04d14e2a0530f4a50341f9, 0x48e060f425822e149fb8a88d80c52b8082569807e846386ca1d4bab31c71d9c0b6000088a18460010947390666c08c1781213c1542c0527ee8803286780809a2a4530a6a514b0683f22c05912b0f82a03d2441589807ea42, 0x4882b1238314b445d2b9672569807ea4244019433c0416a57c5a0e71ea4199b02e62450a140b96d46045b3481d4de0d09806eed299c1bd388eac170000460484f0268a914c2987c0f40bc2a8585281a0fc8b252c2c1220ac, 0x66cd70c702e66ed39a69bd05c0000a8e900476dd81dc20ecc5a18e76b8ce0c733216c41800015392d108a0e76b80b9a6b4e37a2d8000f784a08c1781213c1542c0268a914c29a9425c149fb8a80f91b03d0683f22c94b0b0, 0x6b86399b91911c4a0470000c205c6202d3ba3744b11425000010ad6228000009ab714ccc74b9931acc88a0b666c2d80043d002004000151d2009d132e1d039dd73433b641c8f00002a39c1702e0000b8c79906ba0b800015, 0x1702e0000c41901e43d8781520c85589f0ccd11af09419ab00520d75923b8702da232000128e01c0001e60d71ae001e60a4148000320300d416422afb16c0001284508a0001006a0d400030817188ccc170e91ecd0c5b336, 0x128255d81060002cc320ae13e2a8548660f00c83c87b15e2c42884320cccc5a95f1d24781708e1682d88c8fe31c3d9a1802592290812c019a2e1a12f308075894355384464000430a20b5d4baa2340f4e410b250001e6020, 0x1ecd0c990bd14850d648dd1fcd1052000042c84a18007980805e8bd0000cc64940000d08c5b9772c6acda39d27a0006201702a2584abb0264000578b123295c8c8000e80b48b9190003106401702a3a48333305c3d9a1919, 0x5b4b006b8bd000f30500a0000770eebb0148000320ae0a210c2b0632322cc3c0320e81e43d90623c3a4010b42be2d599b8a11c3d85b3432644f420128270708b90a458033066b566aa758470000cc500548320c22a84fb33, 0x27a464598560c62b86411a0de5189c08d710c34c504a72ee593416c2685502db1428c000620c874650c46146000e8dd5c378670d4a180018e10c2882427a000100700e00001683225e4a0000a90c81983c032592380768a0, 0xcca98530d755238076ad828c000610300a210c308c405a4a03804b148d0c7b34206c51894916078454a61da69274448b542a80e88b000028ab4aa000028ab8a600002a05c169280ac1f8949160164580001715e3140a869, 0x2502cc570643a2245aa1540740ac0f07105600009921074000570c20c80c021851166158538792801846202d2500d84905d0962d4af8b416c3d81483c016530a31da1745808ab493a2245aa15407402c0002163458000064, 0xc82b8288431884646401702a2bc628e90044788308e148d0c838b52be2d07b33816c40c5e89222c1c0258360164a48d08c0deeac46b8861a6281583a318e79ce9ab016000320ae166d4da48f53b4ef1a51cf0740006202d, 0x20e2d4af8b41ecce05b10317a2488b05d0961c48c11a1181bdd596011a1285c3884d0518c605b022e34871213aecb18c1480220001016524200010ad221c0000990e0e20008c8c818829c180150100f0000c206027c550b3, 0x68641c818f66702d05b0bd0ba1c0258110365c81491a236044000af18a1446381705ac358081b0b846c0d8001840c04f8aa1662b8308c42325000b8150d23202b12805a0f05693d0a81907488e148d0c05b5e22a0088f106, 0x71a6adcf04a69473ce8bbd7783d4058003aed1ce782934ed507bbbb374128004288550b61742f3c50c014c31052002143b50520001693d0a84398c1d7036000620c213e2a8570300c84645992805a4785a95f1d223852002, 0x2ccd6c0d80039271dd5011000054058e705cce00580015427c1806118e144318561883200b8150c82b85990623c3a4010b42be2d4470a468641c7b1036702d85e89222c02daf1150220640d94226e4608d08c756235c418c, 0x15c4a073b2e3a400805811756721d517266ccdc009ab1aa29084398206631cf18a0722200d85b59a170782b75d00700e00079828c2e0000c80c0578b115627c638ad0ec29c3c8700babd878b23292cad740bc0b600010167, 0x16a39d970013a46ac0133766c4e0b91150fe071cd05b7304c82e00c0ba068142fb61e38478ae90180000a2ac0ba0001100c01800010ad00b8000c61b573c16c0007b0f22a84f8430a205c0a8b32322a4190660c82dc56876, 0x384421c418c71a6adcf18a684129a51bc3a2ef5de0f5094001d00e80b6000308171880b40600b022eace43453a4e85d00dd12c1700e0000c80542b0632321840b8c40a20b4570b32502a8610ab13e02c08bab390ea85a15f, 0x8710e8460000c82b8598610c603005811756721d50b42be2d42533d662cd8e10b60de07096b463746e5aa04a00002c08bab39016c521d20de00030817188190570b301802c08bab390ea85a15f16a4543f81c0b6748010a4, 0x56d4c1d0f572e010d58090010f40200400005c6204305a144320ae1662d4af8b40160442533716ccc8063ab390ea9a281c3a50d1d043612d0dc4643c0801740488e1ea735dd3bb39c024003546a43a84700004402404800, 0x374011b5346774eecd5994300638de3686dccc9af1d0316d25cf1b30180008c8aa13e144218c21880c0578c50c82b85980b022eace43aa16857c5a80c094cc99bb3e6bc2d8b90090b6774819d2710cc45e98a06c12c3830d, 0x5c3d99eb313841bc0601c742e25991d231a639cd3463570a0020f7012000598ae0c83d9a90ea3a0d4cc73466ad0a0ec0f76da615bc3731f23e8a7afe038000320ae16602c08bab390ea80482e1eccf4e133116857c5a8f5, 0x260949304a000080bb03a0010f47582e0010f61f01c881108158008646dce51a47160700002004a514060000260949380b000080bc00900001801002000026191bf3a4008010000c82b8598b42be2d405811756721d5009, 0x16a2d8000215a82d4001e23c6efc5a000690db0c20a30002b8320b3688d386f94b194be04b0000444c4490000e0779dd88e00077cf03bc0e0000570641670c81d15b09412cab85b6021bc000202e216c0001304a48c25800, 0x8842381bc3e880258000706e4dc4cf8370003103080202a05c2185105a4a0348336e2dc849082346ec04b184146d345a38016cefc4d9d6084111a18b770237cc083506eae01a800028ac05b80000405c6206105a2d04e046, 0x2ae12c15c328670d43808e776ef0dd03506e2585e386872698d2c3b7342f4e78350010f1d18bd0002cc8c8ae0c8dc9b899a308e05a71826bc06c6f94b5f02f0000ae0c82cda6b431be52c652f812c0004709606f1401b800, 0x15c190598e169837ca58ca5f039c00002300605a537e168384000b32325e4e5b2f300d3da28d51ba000598630ac5006512e178354000216382f000372706dc1c11de344dcc4b0006e65a1b8b833440dc0006415c2cc3785b, 0x12c16cab84b8650ce1a8e83750dcc98e73b6ccc7b0e8000190570b30c20ac1a8376e41c9b9b833442583785b2ae12e1943386a3a0ed8e933c6f4781431d00021e3b03b70e61d8f0000774edba41d20006e8e768a3d874000, 0x5f037c7a80068a3d878800004678d10e868ad61a19833ac739a38e80002b8320b31c2d706f94b194be0740000c82b85982b06adcdc19a212cdc81b86f0b655c259d01d0d0c708e768272c738000c82b85982b06adcdc19a2, 0x94be48180069ed6dae18f1e2001b9b833423a000381704688738000560d5b98e7346685c10350002b8320b30560d41bb730de16cab84b70625873bb033c3a0788f569e37ca58ca5f039c000c71562cc8c98f320535ae81b, 0x260948f908000080b59070000b8708f120c619c58e10002cc5706402a37c6514b2064180002305e0484f0550b0149fb8a80f91b0134538a814c3d2940d07e4592961609105624706296895a601fa909100650cf010ad83a, 0x23e710dd33f23e001ad34b6ae711999d7878d08e6c3987647c000ae0c82cc0102e6e639c741a21c2cd0ad83a0944580399c86ecbcc034a67e2d0cb35867847870800758e48e498a726478000b315c190839082a6c008b000, 0x8650ce1ab5a168d61a59cd86f0e5c343b34c2f43789567e7708f3a43902540005108605c0a82d0fc0d99991e390e90200950ba254000ae0c82ce1943386ad69ab91f660cf0eb84b2ae16da284a2b60e980921000d5dad34b, 0x2322cc0b87b280320318c40c20b45387902a1e01934b12acd0dd1b768ad685a3582421f8bc93f3ae3605ebbf34c769c33443984545e11e0ea2e9de09058036000021272478000b46b075cee3bf730769a23993182f400121, 0xae1943386a0b81a8e10e0239b8b7212a360831867160d40034d69c6106c0000040ae1943386a0d47088e6e41c1b8bbb668254e68f686ecf59799731ccf84a8006970ca19c3512acd1a29ba1b0ec0781db74625400056, 0x1be52c650f02420001182f0242782a8580a4fdc5407c8d809a29c540a61e94a0683f22c94b0b04882b1238314b44ad300fd48488032867808024ae00b5f43c00043236e7287c0d8000728dbb347166907d98934cd1a15895, 0x246000620610c60080b81505a27c550a7086144588af18a018331a3104249b11b435ae75b70b5350505a83bf3166101b07e692530821e00580417bb0e1c848c000251c839000022020040000ae0c82cc0a83536f0c8e5334, 0x326df9c00b4056000570b30601900301702a0082185105b0c8158351ee0700595c0126dce543f882031c5c4388d11e248fb12a360d342a242d71ad8360fc48cc7b60314e74c61ac692efcd4b6c168108a601c00048cc1383, 0xca19e020092b802d7e8d80000080e02b6700d44ab366b8cdcc00d8168715c03593020d4000026fcd60c08d8000640c735c12a0001a98e31ed741a8000040719ab5b374650c7b46670704c9b8006a00001011756721d5194, 0x32c6f1d53743740d400002168e004ab376ba63d9b1c577e6bdb2983242000598ae0c80547c8fa29e3607d8000460bc0909e0aa160293f71501f2360268a71502987a5281a0fc8b252c2c1220ac48e0c52d12b4c03f521220, 0x328da8e03bf6926f5a40b40884980000203830dc03681684859c09566ed74c798b66cd21cf19737a6cdb692300007008bab390711d51ba3822e490800004071971ca002691c58357043edbf366168e0090b4a670045d59c8, 0x38cb8009ca348e2c1a9231f64999c011242ead9bb4a3906f1d53363746508a87f308dd073b6a21c6081c081282d1c5bb6d0880b0f01045eec387200100005c0a80205a10c2881c12acddae98f66c65dc19a2102655d49ba, 0x140498000c702e0c02d06a08abe891800004efcf0c281722e4000790f61d06e0db8502e49080015c1905981500237ca58ca1e00d4000b315c190180c402e0543086305a1445384313e2a8588af18a0183315c01202c060f7, 0x67e5809b1310002cc5701506031c288a9064190030aa13e008330a70861842b12806a2d1ac0012b80240580c1e03b42c8195943d0720a620ac116f3bf6b2294161155d6ae407927000f30528a50001e0010a906419960aca, 0x86308309280ac18c3483306a004ae0090160307bb5a168d60908b9246b04930a01703d07210524eb798135914a0b084aeb01e4c49fabe26c414000022325002b0636b45bce0b3f2c04e09b00014e5002b01c754ea4e4170, 0xc210c288630ac4a09183520a3d9ac0b40025700480b01838022aca1e8390532de582294660cd170bc9af3572121097593f01ed40931df08a0000a2bf24c0005509f1843b0918001662b818078064190030aa13e008330a7, 0x18070660cd1422e1abb051e01082caca1e8390532de212d406c9266dc70c73baa67a65066000752cf0dd12600005c0a8510860b44c1df08238084800028acc700001662b8180a90c80183c0320cc1d03c87b15e2c4010c2, 0x2325009816924e49c0002164049c000e73003b4003cc0403046080006019054878064008030661da165652c114c164000b315c1e44f8af18a05421851060008548320c8018330740f63ec2283520a3d9ac0b40025700480b, 0x642a84f80214e184319280a210c0b8150d20cc2b04506a4147b358168004ae0090160307d8cc0b2be96c86a14ab04530c15943f9af35904e1197813f01eae876927704e041c0815782d88600100004c8610c000158318b3, 0x12acddaeb4e31ecd9a69bd01e0000103520a3d9ac0b4002e006180b3490f5b00e7342dfdb09b1002000010f66b02d1c00c36cc024c1b5e30adfdb39b1016000010b470030db337d6ca6bc048001662b8320300f0198030a9, 0x168004229836fae10211af342d8cd33ba7764242c80000410c288b4002d5c21045774eec84845000009ab81c24c70dd533d3741140000218805c0a89b138efc1a80001ece1a7827022eedd59c87546e40780069e1c013800, 0x6a2d0211af73c6c444b7f3423fcc2b82692238d4bbb2f225c7001e5f438d7a059596b308006a0000803605900000821851186df81a8b40023d8058450b260dbeb84084685b21a6774eec8480b000008218510163d861b7e, 0x588c9c368492bcc253404d09200010ad711200012813040084360e57724fcbcb220d800212bb30d8000320430a205c4f8b32323106402d15c4a0610aa1622bc180021520c8030661860700080f00802cc336619452c6fb7e, 0x6cc024c18d00d4efda3846362d9dcf1a11fe614441a7704eecbc84911cc9c79af40b2b2d66100012000599400c84642b06305a018640020f00c85683c14e310610ae18a2bc3493d02a005dd97927edf81a8b40d822460897, 0x8cd1c5986092ea0523a612acddaeb4e31e6f5a6849000045d63373906419b049000ea9d4995016000570640f21ec308aa02e0545991915a0f05589f1622bc180021520c80306603800407804186df81a80b1be52c65186, 0x9256c1d04a3324580390604e01c0002712acddaeb4e31ecd9a69bd04e0019c34f04e045ddbac372721d50270000700080f776d20dd0f6092418e6c3486f0d82c800008cd1c5986092ce1a7827022eedd61b9390ea824800, 0x6fad94d80590000080e00101e01004b80168df82cb7d0d4619b4365360024000021ecd603500002e0542884305a0040e00b0702042c8706e609ddd0980823f02c800002070dd04900e7361a43786c09c000ae0c82cc01004, 0x6e61c047372146d7836baa752468950cc000004383bb3746e59f86d0000082884302e05461b800380040780430cda02c80b070204360707766e81384900a4182c80002e0542884305a005b9827774eec4c0411f81b000002, 0x2e310641400f00c8010d02705c8dd44f774eecefb4a168381b51c11b6784729ad1f6d61ac91822a1fc459605822e045800004618bf3686fc30c7d8001c113a260e500112a25c4d1c00000134b6de5f868000004d600081c, 0x776291c01a53bce607dbbc38673ddfbb0362681b380d000008308171880b45706418e1449e8540d20cc2b1286662d0f09d435aefc7d9d76b0d648c12922a1fc38b4223656c2501962aaf40680d000158319191661ec3a061, 0x472199b8689476db51cc39ad29d80b43aededbd1950320000300401f0fa2044488d12224807116ea5d51c866646806b861ca7500cb4a3980340044f774eedd4baa37606400051086008e433307a035a535a0e06188317e, 0x6ce01c000021664642b063168ccc6817927e6985eb2f1c03ec6a9a517a000010b4666d6094b571b6380ccb686fc30c700003686c1cf0e0000d5da11d71b6000010d034c2d0ed9cd732ec05e9b41f62f4003ba7766ec5c000, 0x754ea48d0b823e4a80c8000040040e0700daeedd53a923447c9500d0000182185100403c680070090fa2044488d1222488b752ea88d03d390ccc068191706985eb4a6b4694ef1062fc3edb43bc14870ce7b9877eec0d89a0, 0x168d69a50590e0eedb882700eea9d4b9f390731998090000086204305a1440b8150120040e37e186165ac0cc00f0d21b00d03209ddd3bb116d783f9840a0e101a0810d8034000430a20b40b81506c1f82808b0000080081c, 0x24278134538a814c3e07a05e1542c2940d07e45929616091056247062060f41fc0ae379872e11820d0000ea76e064000230242781345405e1542c4530a6a580c2940d07e4581e876eee04e04616a034000020020700480d, 0x27e5e5de3723be28da434964e608a09122ba07879a6806813553aaa1763898582c182d54972eb140b68758502a422c0286c2b4be592b1021e078004320b25583615a65622c000202e81b0000202dc164000202d414000023, 0x460484f0268a914c2987c0f40bc2a8585281a0fc8b252c2c1220ac48e060f425822e149fb8a88d80c52b8084b44ad300fd484378fe057468090762200ca19e020c925e3286f94b2fcde5c08e60702dc080191e0dc0ef0d9, 0x2569807ea4244019433c046f2328c30df296399c000d2060783003409abec0180004a13c268000401cc1a00071600c1181213cdb9ddb713bc6e9de372752ea84109237865c5a81e302cbccd1cc732cc999b8a31a0780036e, 0x664768068000e023851b4903c0000a8090380040797e69400c470e76e4684068006dc1c1b882305e0484f0550b009a2a4530a6a59dd9de6e42480c2940d07e4581e8104014758030a4fdc5407c8d81e85924415891c18a5a, 0x1ce3b4d099465edc9d53a93361c8de8b8734375ccb3231a0100001c00203c0497e00a4182480d6e639cc08e8328cbcd119b056ccc068000040345a01c00203c0497e00a4182487011ceedb8b7237407851baa752720cbb33, 0x2542d9ac004000004383bb006734cd1cc688e2599b8a31a010000150040240e00101e5f8029060920103808e776dc5b91ba346ea80580332ee045a181146cbd9919a0060003080d038004078092fc01483049008619b9837, 0x77601013809038664e6b9f01a000620170c2008008707762380181c6e2dc8d1882124010369ba1ec1a99e8b632eefdd59c30080000b8c40c2008008706e2239b909210468c0181c754ea48d00b39065dc080465e5fdaf359, 0xeae7dde0071300dc0680008614401003002070383bb00809dd53a92347201e80d03c1a9a435a6664a46d8040000082884316870dad3bf1ec079a19323b00add804003c0002185105a0f4e410b0560005234303c00000870, 0x168d681a845008db8c18011ce3a00f00000401001809002071d53a92342e006b58168079ad36e39ae7d979991da03400056004320318c40c20b40b815002071d53a91704fce411a00800c7b12a6b4ccdaf0db22a1fce691e, 0x1a0240081c3286702481e0000085706402e054218c70a20b42a13d2501a4198560c603402003012005ac0b406ad69b70453060787d14f04eee9dd8411304240804203e2258c82b014af09800a00004c8882b00000801b58, 0x6983c5adb5c372730c7b3300a0000080401e1246810600a01400001004d2c02000002009b780300000404803008034050f600edcc73994326cfc0080000400c050f66b40340081c04e01e1a43686e079b51c13a8e8803800, 0x62cc570648650f47c8fa29e644ccb8b20e420a9afc014001b54280120000082e00a01e1f0d088003e2100500005c0a86100200873b81704259b98811242380c8b677001c000030080b8c099400b0ca19c3586e671c5986, 0xf00040103200c1901815321041d7e0bb5b60ac1b84558c134302dd08a000320300bc1016e04500009426040000f3069037000f306882b000010599192ce06dae18204e001adb5c304078000ea772070001c13a8ea006800, 0x815863851864b181a84d098edd7004f01c0741105062219489b0c0440001016d0ca000129240a0000129200440001100e01c0000990a09e0001182f0242782a8580a4fdd100650cf0103003409abec260001662b83c8a7, 0xf306b065000f306982a000f30100be0400000a8170f200c598040cc018168a9064008008c70a22ac4f8a70865905d8381023dd5382214c3049081c772edc1a84416eb39db01f1e60a9930220001e01903002a01800802, 0x5400057003166010180060c8198548010040c8b204528e54c84107864088100a50540ac328670d4c98300f459c088000301520040103200c19a1903459c404801020d41a800006864164362f50d4000324322aa56573867, 0x14e2cc018300c80102b0010040b46385100c114a390820e0e040c321765901105e08017c062fa09ec44152b501cedc5a0b703ec98608590d8b78158256180880002524a094000252440ac0003086423c4188a0540ac32ac5, 0x2008190c1068b183280002a05ca01230601900084305a008638510061589e8540082cc8c8060702061905e08017d8500c0322d0220b777e07c080b6258c60c135c2cec98608590d8b78158256180300001502e10c57079, 0x33ae202280002a05c2182d002008638510f21ec018560702061943386b0dc02b8b01a071dcbb706a1105bbb677e07c080da16c030860220002cc2b0630060105718603c4b81390820e114a38226240303280c00001818078, 0x15a065dbbb9242785dc2e61322ec32b2a06e000180640f00040103200d0c8301562b4b18150371aeb9c15000798350150000cc0b42882014a0a87e00e5d60380001502e0b4218510042045a035088efce03ac7290f0ca9b1, 0x82b80080215627c0b8c405a1841c0818650ce1ac371180147b82220c4f0bb95b09409c0f11625cc40a3845032edddc9e1382751dc3956665287700e1321c8150370ce24811000042b4c338000020083b0171881e45383c, 0xc6004010171880b42b0610060105709f1560889c05b2ae09c1c0818650ce1ac3700a3dc0cbb7772784e09d4770ccdc50990e419c9609261e51c7714a01c0a81b80e000010598ca04e09c000150861448c8b30c818c2b003, 0x18d89af9ad368071dcb9d76e6a01a84476c0300001502e10c1680100431c288790f600c2b0381030ca19c3586e0141106f01c2d01a8447722dddb3bf03e0406d0b638074c863b0712030ce9b173003000015086144320b3, 0x704340071c1044ce19b09531ed7407000002008060051ee0245a1e1382edddc33837a2559b822000004013821a0030028f7012071dcb753727799c3b812a7019b80e00005c0a82d0861440100100a3dc0480a1cee05c1081, 0x1020e0d100c00a3dc048b406a111dc8b776cefc0f81016c700963ab37865415331304c60a594d670040000510860b40a817002008020b47726881a881088ed9d59bc77e760ceba1664ec0830956700a8000010180147b809, 0x770264390fc0ce0742092c0541159c33612a6f59b8100002b80206402a0183c0010040c86f94b098c456302008a0009e85415c010320c71566098b94b29ace01500002a05c2182d002008288030ac4f42a0ae008190638ab, 0x460484f0268a914dbab743442041c0b708a0004a98f6ba104000020020380800c00a3dc04811382eaddc9b9378dd01500002a00401017188184168c70a210c018040ac030028f70126881c0271020400cbb7772484f09c1, 0x1a03e47d14f054ce04a84166ecd8e004e044efddc3b77721088203508a368350a659c1782005f5fa030000150f0008190640603616305e08017d7e86a0003a81181213c09a2a45377a778229816a2d401b18f0fc53022800, 0x67010411000022eac080b93880440000202a004020030861440e3b976e6f01abb608a1080800000800c0618100a3dda342801c000598ae0861444f8aa02a010018790f6018330a9002008190640600147b80901803808381, 0x40105a3b7018604028f7022088ca3ab664138149bb3c2ee0e83a074c4182700000600800804168edc028f7172030c0811044651deb503a072dd734020c75dd404e0002b8598040c80c06514b1be1782005f5f40a80035c, 0x98138c902977ad40dc02900018c2b11916600c0b8150f02a400802064184030640cc5003d87415627c56876168edc0c8051ee4840616926026014ac63c208052bb859c1c87a06a5dc33c77ae605200010b1f0d400001801, 0x19452c2616926063cc8029038ee5db84e1b4b183286d14c3cc823b808c49d779a119e3bd7284e0001e0548010040c80306658cb385306d000005deb503bc1380006415c018598030080540080c3020147b81104437c6514b, 0x15a014150df19452c2600e0185a4c09303c25040e3b96a2364ef2c60ca1b4531271e6bbcd08cf1deb94380000c61588c86415c2cc0a8040f21e0190060cc2a8008020c200c3d87415627c3b0ad00a030c08f7022088150df, 0x296130b493009c1c1dc073040295670f41c82996d0cd142bc87501c0e40a4352ee30a33c77ae60520003c03213e2a80100158c1b4909047721cc00056232190570b3008054308630f00040103200c1980187b0e82ac4f876, 0xac46459803004004918611845003d87415627c568767705a4983062201a9771a119e3bd7304e00018c2b11915c2cc0a8040062a41906400c1983c8af162008008612801ec3a0ab13e2b43b0050186047b8110440a86f8ca]
private def c_0_2 : List Nat := [0x4400001015002010018430a2071dbbb976c1142102c0002b8598a90641900306614e10c3c87b004054008040060a40280c3023dc0882205437c6514b098efddc073040295670f41c82997d82c09c0646d0b408a0a400063, 0x86e6700719438074dd38290001588c8ae0082cc0a8610c61e43c0010040c8030030c81983d87415627c3b0ad01c030b49812600147b81104437ca58ca0980a8149e1282ee4160da58c1943687314c49c792ef34233c77ae5, 0x8158620c205a18c278470b84389d00c000010018790f60040105108605c0a82d00a3dc06181328038114328670d61b99c01a071dcbb706a0b06d02977eee0210733bc0a9a8b5b0820d83f14c00a0000180c0450ca19c35, 0xb41d40680000227c550020861443203002aee1df88e0323a8820b406a1083682c0bc1002f82a12073c4a80c01a0300002d02a29c8c8b30084a0068280361aca600d0002bc628171880105712805ac157d07f03453006800, 0x1664645381505a10ddc8dc01c3281401b0d60884a85d07c038001280082cc8c8a70f20a00d8ba568088000010042bc6286118e2addc8b460e45406afb29a038000010040145706416631c0b82d772ccce23a909655c2daf8, 0x861440a80100800c0c8da1680d4210450440003c87b0c205c62078002008190060c80c0643b877e031dc8b41b8751db872132b183284d0c024c0700e0000b4610c40ac010070df09e11c4a87501c000008020f61e494004, 0xa2cc570040c850091bb9666c0ce23a986412cab85b5f052da7850040c181f0000c20a41419022a034068000082cc8c8a702a0b4308ca2ce06c358956b81d48a8290000102b0c41840b46f84f08e2543a8280001e43d802, 0x8d80c52b8081bc7f02ba3404811c0b268010000c706213a1f44ba802884b49f2d108e000008020c205c620af18a3188c8790f6015dc3bf7722d06e1d476e1c84c82805203583adf2ea0f8c718d19ae299c9c407c00000802, 0x39c301cc30630c2540400018805c010010c20548c87428048c0202e7722d1db8721320a41400817e3c58318631ae68040000460484f0268a914c2987c0f40bc2a8585281a0fc8b252c2c1220ac48e060f425822e149fb8a8, 0x750040e2024000015c332f1f009000389664ec1d380802c0000280870ccbcc38080000c00306102e310548010040c8610aa0cc29c3c940246011dc3bf01c089dc83e168750268e476e1c84c9a90500a5670e314a0b8043ba, 0xa0000020630ac5004ab4f6b8080970bc09c000638ab00a2cc570040c86b5c539a388560c4ba96b812c2d94b5f011c000050080040138665e625cf031038edceb1af7300f800005008e19979893ae6b5cd031000eb0121db, 0x666040e2052000e5dcd00e08e00001804002054288430046c00e3b976e6a01a84208a038000010041840b8c4770efc0403e01c76c113b9168edc390993a00a01480d66211c2705073ce68d8008000004020d030cd7db099a, 0x9a070083b77526bc259570b6e70841072a6bfc270000f21ec0286102e310598ae0081903c0010040c80303015e315dc3bf168370e201976eea43909909655c2d8280520357c14b09cb183284d60e13400004736e1cc3095, 0xc21583180402c021df9db1284ec2384e268134071ad368e75c39860202559984d0000b4620c80040044f8aa02aee1dfb8a0421344308777204016104044e443688409a00010ad50420000080200a2cc5706477e1480738a, 0x15a05c0a8ae0c8ea4051ad7344d0b602110ee45960882a6d81c436233013400010388040000020080142185102e0541681677e02026b8665ee8cc4b9708e038748a43902341eb98072220270080000515884e000008620c8, 0x2c090083a90b655c2580a276250edbb8168edce804d71e039cd05204215c2e35f738668d4b6109a000598ae0c841ca9aff0b80000990d0ae0005381702a2b83206e110e70841535fe148000050ac18c8c8b305a3106403c, 0x396efc12008020ea59d80a09655c2d84d038edc1a8420a4d44c08e7702e082204d0000540b8510860b422081088000010010081442181702a0b40e3b706a3d41b07e298148000c818818c3086415c2cc0080200a0b42b3bf, 0x22c15c000b315c191d505209655c2d857378e28d51a873ae5c839082a6bfc290000041442181702a0b42109b168e1d981a835ee69c818967463c1b07e29815c003a57506f02900000a2b8320b3002008218510060100b3b8, 0x84f8aa00a005df80e7702d01a81c772eec820223541b5c882a3861059883a074000010170861440a8ae0c82cc74baa864d2db7819168761dfbb8136758210450a456c1d06f09415dc51bc37ceb01d0003546a1ceb9e, 0x310640610c60080085600a0b5df816048021dc1db1284ece584d666e280703a032edddc9d035a11425871234450040000082b8320b3736114db3982106199b9570b61702280015c19059b9b73c140843372ae16c2e045, 0x70ccbcc488e1eee25ca1d10de4740881600001402002002ee1df816010e1997989048ee4e88477340f8da0080000100080200a10c2881702a0b5c332f312ee1df8b40626b5db84772ee8ce80e9388e604683d07222027024, 0x42cc80618775e078ccb810420006202d3a22441082100000800bb83bc74599b8a07409000010022eb0378100002a84f802002015dc3b911c4100e3b706aefc1106d054e199781630ecc99b9d10de475d601002c00002804, 0x10ee1df81c772edc471040440d47b86d054058ce177020091c4b323540840609575ece0cc95b0941bdaf91672a030000aa13e1580080218818431803038ee1dc9de010058ce375278238823b706aefc1106d0546a842933, 0x8640288338212a104cab326627400400000a00dd100b332e081200000a011c332f312038da39e0420000200300ae28ea1d770ccbdd6981312665cab817041bc05816000015d4bac0de0400000100427c5511916600c57064, 0x15627c100a5178bac77016000184620170040043203002a0181e0ad068181dc0990e43a82632805004000005002009dc3bf754ea4de9c376e0300000100400c023b877e020060b476e040e201601c6b41099c3a8d8d99824, 0x1d40200600a00e39dc0b8204e0e0408671f84b00e82158c0800b31102c0002b01505a3100b8020021840306406000c020ae010030053821ce3a9dc0990e4e04408671244b0138071ee0705a06002051c0b03704200033140, 0x1562a84f87b00c190330ad0ecb18100a55dc1a9670ef1fe2887a2e6040000570640082ce1943386a028788e11be12cab85b2963297c01d0001846207b0f210c0b81505a00c0205618e1443c0010040c9df81c1b8ee04c872, 0xc205c6207b0ac18c320060600f0018ae0082cc8c8a70f22b43b008018ee1df8ea0381c84c8dc02c4c0c096903a08030034042ca8a38100362e814ae3020000318560063106402d260684400670420003c14015200401032, 0xa604ce32f02c0000200368cda8c081000010c2880200200c023b877e0200600a020edc5a035084ee4471de0443dc3982a02c60473b81704110040000040042884302e05416bb706a2d1a8b5b0820d83f14c02c00001001, 0x38a0306838170402c05800670cdc4a80c000020084281ee03003808000004038d001403c03800190310318610020080180400aee0040103bcee45a4281ee4f84bbbf3020599781d6ac72c06049664ec0069d701800002003, 0x60540b82d1903102185118e0200100115c010320071ee024f081c76e02c050e7702e081c09a1022dc0f8b625809ddc82c1b4504a582a624194068000020080e3b706a110060000040200080500e3dc049e1038edc08baa, 0x36000318610f61e42b0040060540b82d1903102185118e0203c0010040c8a00060cc2ac4f8071ee024f081c76e02c050e7702e081c09a1022dc0f8b625809ddc82c1b450432ac60eec48530ee5d8044000630c21ec3c856, 0x6031c28835586aa02f01f5c8080000630c21580200302a05c168c818810c288c7010008008640605005589f00c198038110be1002f0f70127840e3b701602873b817040e04d08116e07c5b12c04e5043bb126043b8722ec, 0x36305710cd21c1f42c827664c90ec1d329ce90108001903103d8430a20540b8080040042b0030c80c00307914e06c6080702217c2005e016028738f70127840e3b7702e08408b62180e1dc89a058368102fd17608000064, 0x64e084df1352c001c000060601903d87915c1509e8430a20b40a8170040042b00400618c308c41902b41e00818e0140580a702e080681e00e3dc0494113439cf081c76e2045b12c0702dc0f80c04051d8c3b90583680885e, 0x8605c0a8080ac31c288640600180180415c4f42a0790f60b4640c415a0f03094000e3dc049e11345040e3b9058edc6d00b01439dc0b8204e0e04080c16c2dc9601f01a0780885e0be06c6085904051d8c3165c43348707d, 0xac00c9800e0000240580500801c0600d0040040401976eee4f08108503dc1701d1e2dcdd53a930c66cddb9a76c038d9b9e01a0000381601a0000480565e030000010120146800a66a02c0000700800cc080900018c00802, 0xbc1016f0180001905700302a01c638ab01c020a78102a22d80b00000e464598032d20480001501c0200380b0202d8d09a2706044000230242781345405e1542c4530a6a580c2940d07e4581e84b020040b8302000003863, 0x6e20600c8807061200d86524ebbc778160000c0628af0241002fb090360003086415c00c008020100385589f168070a78166e20602303516cb20778190001ec3c8060cc1e000802064190180b47720d4160da1e8390532c6, 0x4c8e013000184040010041e4018ab13e1ec038740ec2b40b0b47720d4160da08c1cc3286d24e3cc67ae5030000308080f6004010790c82b83493d1883200a80300e048070ab13e2d1dc8350583680e04629e54134016, 0x340180300004401803000020070c800e310019a11002d8018000020085a01c00602801800002dc46800a01e0280007b00200832030012010018a70f22d1dc8350583680e0f70301782005f05406dad8135b2be85d003, 0x600b00e032049898120000343080808c0640000d02c058000140a231c0681f0300000781100804c0180915c31c5582d02e1900a014000050a5b5c29a169570140000341a813000034010b40220000192815c0100d00f, 0x405804018034b90050000240186080800006c180640021780100001a004008000020080a807016038040b47720704700a6e4040d18b60020000901a0ca06c0001a0f606c3c8da03400008801004ee40d8000260441601a, 0x12d700a8000360c00700111e0400000b8640380000c00a0259a80b0000280587901c32c05000018025ad80e00000c3200415c52c060000160580c80e27a1500c3190160000a0510860342100b0000280380c0e833803800, 0xc2b00409e00c000030220b40401303243801800018054208080000040580605600800001034060040025bc0040001b0600042000100001c2881401a0fc0380000e03c05010006a940380002a05c018c70b400c0000c, 0x70060046280415e00802b0d0020000900e00c1b00280002402c030590080000080e00c094008000061440681407600c0000200a0241986901e00d5c003]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2
private theorem chk_0 : checkSymLeaf 946323 129696 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1170 106 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 129696 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 1501984) = true := by decide
private def ptags_1 : List Nat := [0x5a4710005e27101402748b1400f48b, 0x5a8710005e67100056671000526710, 0x5a4810005e2810005ec710005aa710, 0x5a8810005e68100056681000526810, 0x526910005a4910005e2910005ec810, 0x5aa910005a8910005e691000566910, 0x5ab410005e931000569310005ec910, 0x526618005a4618005e2618005ed410, 0x5a861800568618005e661800566618, 0x5a4818005e2818005ec618005aa618, 0x5a8818005e68180056681800526818, 0x5a4918005e2918005ec818005aa818, 0x568918005e69180056691800526918, 0x5ec918005aa918005e8918005a8918, 0x5ed418005ab418005e931800569318, 0x56652000526520005a4520005e2520, 0x5e8520005a852000568520005e6520, 0x5a4720005e2720005ec520005aa520, 0x5e2920005ec720005aa720005e6720, 0x568920005e69200056692000526920, 0x569320005ec920005aa920005a8920, 0x5e2628005ed420005ab420005e9320, 0x5e66280056662800526628005a4628, 0x5aa628005e8628005a862800568628, 0x526828005a4828005e2828005ec628, 0x5a882800568828005e682800566828, 0x569328005ec828005aa828005e8828, 0x5e2730005ed428005ab428005e9328, 0x5e67300056673000526730005a4730, 0x5aa730005e8730005a873000568730, 0x5ab430005e933000569330005ec730, 0x5ab438005e933800569338005ed430, 0x5ab440005e934000569340005ed438, 0x5ab448005e934800569348005ed440, 0xa1062010990620108906201005ed448, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010a14620109946201, 0xac462010a44620109c462010b946201, 0x99882010bd462010b4c62010b446201, 0xb9882010b1882010a9882010a188201, 0xac4a2010a44a20109c4a2010bd48201, 0xa44c20109c4c2010bd4a2010b44a201, 0x9ca22010bd4c2010b44c2010ac4c201, 0x9c883010b4e22010aca22010a4a2201, 0xa1ca301099ca3010bd483010b4c8301, 0xb4ca3010b9ca3010b1ca3010a9ca301, 0xac4e3010a44e30109c4e3010bd4a301, 0xa4a230109ca23010bd4e3010b4ce301, 0x9a0c4010bd643010b4e23010aca2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb4d04010bd4c4010b4cc4010a48c401, 0x9a4e50108a4e5010bd644010bd50401, 0xba4e5010b24e5010aa4e5010a24e501, 0xac525010a4525010bd4e5010b44e501, 0xbc925010a49250109c925010b452501, 0xa4a250109ca25010bd525010b4d2501, 0x9a506010bd645010b4e25010aca2501, 0xba506010b2506010aa506010a250601, 0xb4d06010a4906010b4506010a450601, 0xac526010a45260109c526010bd50601, 0xb4d26010bc926010a4926010b452601, 0xaca26010a4a260109ca26010bd52601, 0x9a5070108a507010bd646010b4e2601, 0xba507010b2507010aa507010a250701, 0xbd507010b4d07010b4507010a450701, 0xa4927010b4527010a45270109c52701, 0xb4e27010a4a27010bd527010b4d2701, 0x9c928010a45280109c528010bd64701, 0xbd528010b4d28010bc928010a492801, 0xb4e28010aca28010a4a280109ca2801, 0xaca29010a4a290109ca29010bd64801, 0xc000000040bd649010b4e2901, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0x14c0000013c0000012400000114, 0x554000003340000017400000164, 0x594000005740000056c00000564, 0x7740000067c0000066c0000059c, 0x8a40000089c000008940000088c, 0x8dc000008d4000008c4000008bc, 0x9140000090c000008fc000008ec, 0x9cc000009b40000099c00000994, 0xa2c00000a14000009fc000009e4, 0xabc00000ab400000aac00000a3c, 0xaec00000adc00000ad400000ac4, 0xb3c00000b2400000b0c00000af4, 0xbc400000bbc00000bb400000b4c, 0xc0400000bec00000bd400000bcc, 0xc5c00000c4c00000c3400000c1c, 0xce400000cdc00000cd400000ccc, 0xd1400000d0c00000cfc00000cf4, 0xd6c00000d5c00000d4400000d2c, 0xdec00000de400000ddc00000dd4, 0xe2400000e0c00000e0400000df4, 0xe6400000e5c00000e4c00000e3c, 0xf0400000efc00000ef400000eec, 0xf2c00000f1c00000f14]
private def c_1_0 : List Nat := [0xc0d328d4ba3d2a9149018029b64bd00ea569bb4e6833c9fcf40600a1536c97a09552d7830182c7a476a00c008f5007816000182e000300536c97a260bc248f090023f74bfdd6ef77, 0xb85ea3f7f9c596d003b500c0170bd00e3f74bfcc2715bb1d7ac55fb0d800600b25ea613601c7e6f7fa7562a353aace2af5601802f530b2567034ea880ea60300566c97a01d4ad376, 0x454823e0001a2914008fa29140094cbe8b5ab8df70003c100c012997d16b571b95def1790180c017a94d16e5750180c017a01ca65f309c516b56fb2dbad16d095b00600b55a42400, 0x9800114d44a91d407938089f32f002280696480f51ea0111614f08001b0daa657001581d0985e36ad5b02210045680114378f130708f5680006ac5600158ad570695800454865200, 0x1a45164105a814e5c9b00007305787439369ba455cb4688d86c00560bc671d8d04e6e0045074388f4aa6c983d56b666c0001ab15e1d0e259303956b4c080885ad15cdd842565e33, 0xea6c5f1e292da412168bf55c107131e452313491d02792c0a040001ab11530904855e1d0e010110b1b4e25f395a2b9c5221e82c6c001c8e937390022916919b299a84023a867000, 0x9c2b9a90c5a1fdaa0001ab15e1d0e4c06cd35b04c2ead8da6c5f026acfe70360000e7ae80f0894f3f0009c562e8c4f4008a9048618d53fc89a80b1eb54008a5634c38ad4684c2f1b, 0x47a5537361e91872a298106006635b3082006ac0a731b98352006b138ae30d50000d1447864c8ff315a0f4dca698000060b5029c451b0022d23365ea99a84024a8604001e4fd2336, 0x2b23b1a09b540003450d95e1d0e105ab3747a54983d37b5d12878e9040003562bd16919b2554c2f202849f1d8d04daa0001ab06caf0e87082040442e712f9c9bd68410000d14d5, 0x6fb81c26c1b001e2d92c874008a01abc381d1b105212a95a593108964e52aa6969b9680881352607f50430447053870008a01abc66d52628142227229d382a15cb8e04082340fd02, 0x6a10576b4979b95ad320800061c0d0200b0c382a5f226302d88200452b0068f4a9307b7eb9a4262cfbfdde67789a5e66b7b9d5f2793ea050687440e84d12a56b9bc3a000e8d83a00, 0x13da2cca70022883209087a444100228061c0da8044419048417229d3e5ec369d898b2275b400f2960000d58220e06920412c2a5f22630ad808793c43482000187034981106e72a6, 0x524c88f004b3895aae69ad01041002287a36231ad8e6030965f496002b0068a4b1048ed4800f4569013c622a0c20800068a0e06837399953e636b09105d0a75d8200b0c208000750, 0x5a298c2587cad000030e068366e5a015033086284e045552384cb40000d20a55207954a93037c000345070341b47a547b3152a92649623c01b20001a28381a0dce4828f4aa6c7b31, 0x4709e77189d1ac16d49812c820001905b2b415870341b9e8b930e0558844aec70000442676380000345105b21c0d06e72e880089beb44a099f21e384aa572e964b568000e069be1b, 0x3c9f5fb0d629e0a0e67880070267a38400038eb55dc380f265aa00451323ad5298e11ce000228064119870341b15b9044a055930430e4c09d680001870341b9c905b2b415b813294, 0x208891e954d9307b3167cce693554885f2ee3e051de220000d58410e06836335a38140a1113901ad517a41302a8cb85320c7885d5ae53ebe58e5822a98440056071c80d7fbd00808, 0xeb809e14265cc441a62035cafd8781566ae6b8f54c652091d687c3eaac82007013d945373a8608803ab4d8c455a0004e2e6128400baba104000354bbcf47c7c8a8008a01870341b, 0x6639c90272bb25760201001143d37b89820045070341b5716daea61eb00008a01904381a2606c3ae00a0a8447b0f3956898610e04ce716a1451195f8017ec0608e5680001a28381b, 0x1782c54020000c381b012803a220d2d130c21c099ce2d144645c4100228381b0e888344c700509e2a20afd567a7283580b3029cda2c1531b8ceb81c34c050623808003c86c105d18, 0x88381a0d82c3cab3e314aa5758940001c0a008341b20899d0ab171f04b137fa341a7862bf8a041002b006e7173a2321e062a882000e06c3a411780912148e80800020e06c3a1a, 0xd9057ee77a2e1d0a055a850a7a8bb1418574f904000211070341b39ae1d0ab50a14f85074afc008a01ab241210f4ea453b6f89c19195c00006020e44dfe0d284ea762774400f273, 0x228072090808381a9d2a6453b5209cc0e88034cf2b80022807209087034e77a211421e54c89485b35375420056008441c0d06dd0a055a84f51662830ae9f50801581c0a008441a, 0xb359ed01249ce8e6a452980820001a29549f39cc54b322311da8930048ed724929cc008a904843cdf91140001c0a008341b20a85701e742ad267328210820017096269332981ba93, 0x2daac280001888381a20ad130c230285ce2d170a232410008984b40e0c142a10000d141b0d2606f1e8e130708f508003e2612be8c0004500c041c0d06e41212085ca0e8502ac4f3b, 0x3b24c100069bfcc641000701a858c034000345050041c0d06d1e954db647b31524c88f004b3895aae69b4410170000d14020e068361420a3d2ad91e85e62a49911e00966e999c85c, 0x9dce810000185c441c0d2d130c2300b9ce96002287a476a1d800034505c441ca7dac24a7612e878055d97000034505c28020e06d20369009e433bb30367567b4395fb16058488208, 0x4984000ac042842e020e069d0500604e24100000c2e220e06810105a2618460738a05b19040000602043a02e140e068a01e54ae1cef9081e9ca100000c2e020e06c105c3b2584e0b, 0x7ca90b6745981400034504010a1904842e1401088381b13d981aea8c59dfa0bb401424b33999a62d49911c0a0001ab1140850c8242170a008381b0809d0b3bb343e2d3ab40301612, 0x71014001c0100800030d8682817042840a0213cec1b3a72878f8ab0100114050428641210b809d1000f098fa79913dd6c362c808008a0182143209085c04220e0680ae8800795322, 0x1a2a6332518d8f85e7ab894a6d3602da8a43211c311650104141400041400f48a2c7e10002288e446a04000088b460162e31a501a00564622a0c0580106858c02000030128cda6f, 0x7817434004511c2e0001dcc2800018083ca83e9edf210002280403904844f3bb34eace1e17da02473988d9473202b50100d158408ec546280283c07a6944113639d48de0c0340002, 0x1534dfebd1f1f9c704350780048404345400012484e00584a04c000183677669d59c3c2f74078008a1e888001b0e0883800454cc440001cd0380001cc436000100e44a81528c2ad8, 0x6b019665a621901cfd731d402006405d165d363e9dab30719c0cc47ec340201002ad4c5d130001a1074321c033278bc29740f47e52874586a6a1c91c924d27130882e27688f16253, 0x438cc9f744585c35350e0883c0107394aeb11c09854c76620a08ed3c00400848cc11da0c3c27c540056030180069bfcd026000093a0e003a1904f458590e260a80402006405d1601, 0x210b800034c8b4005834b205600008882eb715000060254098008a96878008a960700003958680003950500003480400001068e878c20080004034b834011f9483420e8640bdc014, 0x550e00001478b81a81053f45a3b120b164e74f928a4b57f19c6c00008bc5c105baf8445f40321fa69198001a391db085e0000840281a0e0781a26073965c2a478ad6e0a168ed64b9, 0x5c814562e0000d5e1e00205fa1725c1a161a022393e1f3cbe9d07c41a141ccc2a87000ac02010008a26068000108050341c0f0b85e33408d844174aae65d0b0517470717c0500003, 0x7e1906c003619d66d019059fce68a1e0428342bb0520000a05fa148fca5861c47ac8141e038b856b93619c845d59b4066e6100a49cc40e000048c198000b22158ac0001590981c42, 0x129c5f404000051e2b050780e291b05878de0a8c93cb327191885a071593ecc3ca15901500004741e47859bc32598fc783712b9d3e85421599a3c002c528431e000660e118e800d0, 0x1148a462b2c4919062aa495f6150e406a28017af02800008523f29022dc0b2291888b1246418aa9257d854395102000074f0e00115530a800291f94a05fa1c0a85c970b022393e79, 0x143ac6c0000818080d178412ab9051b03c0759b406210000041a1003010da22478283c0759b4062100000408b736850520d178ad7c090f01966d01881800034c0ac011f948a40005, 0x6208400011b01820290a25414040f01da08743378dc944085c970b4f9e44a717d0f000010304052144a828081e03b410e866f1b928b3188cc9a4261ac8969f3c87dd0fa079759885, 0x362e40c950520408791c27ce10b24338ac4a19b4868340021d0cde1b0000206080a42895050780e81022cda08718a1866de21134dce2910d878ce109c0f30b4f9204200643d41e21, 0x5c83caafc620c4b6b30300006025180800010201820290a254141e03884d8367e03c681725c153e1a3cba008000084052144a818141e03810426c1b3f01e34640d00001080a42821, 0x9248c120000adc0a621123d682f15af8121e1683c51180480002b702d502a1c80bed01515f0bc280001d702000008104e02150892ab705204961e68c2d3e8e039e4e2241dba1f40e, 0x64025021c68870000103320128f050780e0f7e0104e020a219ea15690d8f0624fc60946b59250761c00004b6c420135643a0a80166d0188500001020096e62080222c1404c94535d, 0x1c27c0e5838052164867158940e3d8ade8521ab492845030010c368a100cac415800021c0323c082701025020a3cb443c384f81c1e5838051f836859219c5620039887b108000c04, 0x408ac4200008183a0a3c8ac709f671c0910b15800020643a243a0a3ca7de8563d83856003d9f5e82100004080240a016ebe2c0be44290e0000204138080c8f0e0860081051e5a21e, 0x74320340400004d6855bbf4fe040000408020e019a2815b82444c801000021c0307512878e8699009050780e0f7e018000602071a289438863a1a0e000020602009128710898b0b7, 0xbb1d9c520b800b2631f31c2e00010040c098606c44955b9fc0e497ec183c8b0d029d11e42a0c30cc2b948668d1c84c00ac09828008a9902400011505c0ab703000051d69bfe1204, 0xe014c4087e9fda0fc3307000010204d908f0e3f1060f0f06414118f3ce22dc0b87000010204d908f3f81dfa1e42a0c320a88479e6dc0b87000010105d6c3761ac83e526385c0059, 0x8c0b4500b0000c2029b4574e61201801141209000076601800020409b2038b70298810e57e885f8e4390100001642dc0a62044591e6607b403c7e0c828230a79b682e210001026c8, 0x1390cbc9f04000dc2705b2c8a9f470901600009e846c45913816007ab78ea6a7f0200001010100a2247b20c40887c59ca03068bd640b3303d221e1004538ff27064151e01801680b, 0x2045fe1905479e7116e05c08000100406b77e9fdca95020781e16818216cd305b0c6e3b7ab784e5d0200050308882c00010100d6efd3fc0c08950f05a18067282016b9192f47633, 0x89ac3cb703810000201ba1901a0304e0e030000404035ba54088541bfe061303878320a8f3cdb8085b1658e521f338060001005fe3761ac83e526382000010100d6e957e9fe1806, 0x5bb780e6e7e09c2a1405800020401a25111e053d46a3019b0ca2254f82000010100da6ff023a0d6955b8443c0f03c2618861b019ea6e0a89c28040000802ff6980c3a878ec2434c8, 0x5b81ce8494e01000010100c088944478141e042511c0b230192ab78601c06000080c0889443d63c0a04238a20e3e1e9281e7423c1e0b7602c00010200d12888f0283ce84783dea6b, 0x18080106864151e441499cb24f0f874db21834000208bfc320a0c4781a0000818060204adc0e708602c000302960120001899f27b0400008014781800020080c0c098606c4495, 0x6e1487cce0280004010181810095b9c218743f82c3c0506465086a7e8d9e819054480a000100c0c01029ac22b70f0e00e708601400060100406ff638343c3807bb206745b814b005, 0x12d80e000080c040602014fa61130396e0b3807a18744e1500eff088319a84353adc659028000606029f44c0b0f184320a8f37110597901c0002030101009058780aff63864151e, 0x28183206000380a0a05000161e070001a0b05800100c7c8340002019f418000100cf6080000406060101c0a041302416b70f1c0320a86478fe881bbf5a22e010000a02698140005, 0x406023b804000600adc0200068240c000301510050001066040001010540200016084e020000a0631c1400020140c52050001401022c80800030140e370500014068f018000e, 0x280801038b0020002805fa01]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 946323 1501984 autsM_0 autsA_0 autsB_1 specs_1 [] 9 9 511 63 306 40 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1501984 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_0 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1308832) = true := by decide
private def ptags_2 : List Nat := [0x526710005e4710005a4710005e2710, 0x564810005e2810005e6710005a6710, 0x5e2910005e681000526810005e4810, 0x526910005e4910005a491000564910, 0x5a9310005ed210005ab210005e6910, 0x5a661800526618005a4618005e2618, 0x5e2818005ec618005aa618005a8618, 0x5a681800526818005e481800564818, 0x5a4918005e2918005aa818005e6818, 0x5e6918005a691800526918005e4918, 0x5ed218005ab218005aa918005a8918, 0x5e4520005e2520005ed318005a9318, 0x5aa520005a8520005a652000526520, 0x5a472000564720005e2720005ec520, 0x5aa720005a8720005e6720005e4720, 0x5e4920005a4920005e2920005ec720, 0x5a8920005e6920005a692000526920, 0x5ed220005ab220005ec920005aa920, 0x526628005e2628005ed320005a9320, 0x5e2828005ec628005aa628005a8628, 0x5a682800526828005e482800564828, 0x5ab228005aa828005a8828005e6828, 0x5e2730005ed328005a9328005ed228, 0x5e6730005a6730005e4730005a4730, 0x5ab230005ec730005aa730005a8730, 0x5ab238005ed330005a9330005ed230, 0x5ab240005ed338005a9338005ed238, 0x5ab248005ed340005a9340005ed240, 0x8906201005ed348005a9348005ed248, 0xb9062010b1062010990620109106201, 0xb146201099462010914620108946201, 0xb44620109c46201094462010b946201, 0xb9882010b1882010998820109188201, 0xbd0a2010b44a20109c4a2010944a201, 0xb44c2010a44c2010944c2010bd4a201, 0x9ca22010bd4c2010bd0c2010a48c201, 0x9c883010ad222010ace22010a4a2201, 0x91ca3010bd483010bd083010a488301, 0xa48a30109c8a3010b9ca301099ca301, 0xa48e30109c8e3010bd0a3010acca301, 0xace23010a4a230109ca23010acce301, 0x9a0c4010920c4010bd683010ad22301, 0x9c8c4010ba0c4010b20c4010a20c401, 0xacd04010a49040109c904010accc401, 0xb24e50109a4e5010bd684010bd10401, 0xbd0e50109c8e5010944e5010ba4e501, 0xacd25010a49250109c925010bd4e501, 0xa4a250109ca25010bd525010bd12501, 0x9a50601092506010bd685010ace2501, 0xb4506010ba506010b2506010a250601, 0xacd260109c926010bd106010a490601, 0xace260109ca26010bd526010bd12601, 0xa25070109a50701092507010bd68601, 0x9c907010b4507010ba507010b250701, 0xacd270109c927010bd107010a490701, 0xb4528010bd687010ace270109ca2701, 0xbd128010acd28010a49280109c92801, 0xbd688010ad228010a4a28010bd52801, 0xad229010ace29010a4a290109ca2901, 0x240000000c000000040bd68901, 0x64000000540000003c00000034, 0x11400000094000000840000006c, 0x56c000005640000055400000334, 0x9b4000009a40000099400000774, 0xa1c000009fc000009e4000009cc, 0xa6400000a5400000a4400000a2c, 0xac400000abc00000ab400000a6c, 0xbc400000bb400000aec00000adc, 0xdd400000cdc00000cd400000bcc, 0xe0c00000df400000dec00000de4, 0xe5c00000e4c00000e3c00000e24, 0xf0400000efc00000ef400000e64, 0xf6400000f4c00000f3400000f1c, 0xfbc00000fac00000f9c00000f7c]
private def c_2_0 : List Nat := [0x8310eee000040e0c48030000103851220c000042492498500e003a3f80201003e1fb0f039706c014200401147ebe9dc073c2102a07004500e0c6b01c002f1f2d5dc00773e4e874, 0xc5654007ec52520087bc628007f1d21ef087801fc7477c3c000106201fc2d5129056fe00030028051a9456fe003e1f4fd003b9f25b7d001dcf82d30980587c801dcbf60961f000, 0x3598da4b307835dace5f0989ca63e0ae1a000082d2013049bcaa7b43084a0e07307d4cf44028c570c001d0030e86c41def088c31e50a79bd1e8007f47e3e0000c7a3c007f45a5600, 0x8602d201304a48ded5634361c9a961a4d6636903c1aed672f8c44e6e1f04c2b5089800a64f0acb47c96000020b4804c422c3b1dcf83287000030c05a402609491bdaac63d8853469, 0xe1adc0b511b70006f371b1d02600004ded56302d20920484e18265083c1ab55f1a4d6636e2613ece2c084f8a60d04c0013349acc6d24f83c1a2d672f8f84e6e001a4c32ea840001, 0x1d0025509b70dec64cadc42593c0c05ea743994c81247adc00743598dba841b43000746e148aabf179e03c214db7000266a9f5b81e109a544b50e08dc0dc00099aa7d0f085449f, 0x33331be43568f0ee160ca800a0037b19aa136e284ce6553b3cc4403c0842aa2310001e40129e0c400009bd8cd509c31b8a15a9556e5f3537cc4d08693c9686438140a0047b381b0d, 0x340e1be6a30a341414629dc201659900aab502800e86f6335426dc50814ba690129c70770b1016a55178c17e02001e1081b0b000dec66a84db8a186014c4842029cc88f688481a61, 0x4802d08910a014fa1e109d53e48021dd401909800e8522a9e97e1e179e00a00009bd8cd509b700491480280ad930b24ca6468808000101240dec66a84db8a12e81502050002cba69, 0x5850041340a2870053e878427e4f85408846a28090293b84c00013a04d029148028161401349b271380fc08ed3bb74e4161b2cd6a551c00004653204da47138338260000994c8d1, 0x1d0022f5f8c0b2a743994c81247848000148a40280b0504c0ae61c1f4a085439640a00008843880510b0700000a4016053e878ea7e0e44225118985446845a8e40a0000a45200a, 0xa000e27076bace413000040a07071f44238893982413051ecfe5389b09e8586003800013ea209a8b470543680098000312439f058a289bd0240002808aa1242058ca4f3e30c1c0e, 0xa154f6861087d4c304044de8300009c302a0d330600000b9a240b03850fe3089a1de81400006247b3f94e26c27a161803000005cc0b03808421f4d2993c0329b490c137a201462b, 0x7dbf06cb5291557e05001d00a0e049e0fa2f291557e30000140e020702c60382ea6806d2389c1dabe391889c7c0d0a54c0e00339986731000025528218ba000083816050380a24e6, 0x40288580e001d08cb51b0f5ae1e00004420537954f60e0f1e57e1c2cb990e0a03a441c003a1405ec84212c3c000f149360e001d002050383812300f08470a28844a23130abd04684, 0x4904812142a9ed0c1f17a992c44109f0542b7628de8120000418442c8cd38bb1584d00f410801cce704048000c3781554210903816763d8c81c0000838426f02aa8048c1c0790815, 0x833b57d0522051007c2c0d164367fc116d0081c0a0202001c4e0ed148912a14001d018013c1f45e3543848007406004de055503824783e8bc6a8707000027406038de05550081690, 0x8e2732301562b2228d184bc2988400441982c1c0005af5da59382ec1600389cd76052c30816002d9657405001d0020c378080aaa46038701205a40ba094d00e0ed2099c4e03f, 0x5148000c008e08cd261978cad6461cc2a054d118000c3a004e2701fb598ea73297918152e049bafc03181f682259297cb21a11800ab6391870006b1c4e6057489060006b2684624, 0x80c09def078808ba727240ca7042ac160c66001d002ef783f1f6f17fc01d3018140e090583155208103179b65d0000e0e550000962b22914c8a0872820000148a401453000052493, 0x4000180140009c8ed152914a1f0f0000274010c1def01c1184c21041206cfc7fc29f70078854250b80c085e1e8199a087082afa0c582a9ea1281841781000009d1f8fb8542dff00, 0x299486a4a1eb593424184562d178c466351c8e8344aeb4a0a04200701b9cee6360c000a958934c2351eae04200370995e1f0011c90b20f0001c0804000180110821001e14a8d4a2b, 0x78aac9608000846608010ec48ab1a8f57024000f0486937099b22400009b4b83713d8c3c00020041e0fb19aa2155ac8484f1a0f1722100319aa6312001fc7400808101e0fb19aa21, 0x7a40a070482c18aa9029819d0e462b74e2732f38996b326309765113000e821559207a2f4d0b05c94120021efe7892c2a9a359a4b8dd108021e020408466246a9b8a8e82bb098235, 0x3e0496821122ac940800004190f7f0983c1f0421de27c010e0284b0a884249a2e35c6a12003f8cc5d398d4000c87bf8e8010421de27c0112448b41c110961509268b8ff854021701, 0x30ee8330865be1f501a04000160ad4c1f0003002fe3a00956c71f4562c360420db4ca30850000c041dd68d510048281200008dc5474274ae1400008dc22740480001060081087, 0x41dd061205084c61b43a689e0a00005fc740900956c7050fa38308ac6a2d198bc60140006005fc74012ad8e3e8ac586c083ba0c285229c741e0d203ac862068a38c80a561d8300a, 0x420c246732b3cee1b0500844d62e3f1ff0a7dc2c5f007a1f6030281c120b062aa4102061cb7448003a1c4e63e74888000c3b880000c4185000740500956c7389cc7ce9090001801, 0x8191a0a482a94dc87214b2d4c700d18804003a418900000c108c007f4087a003a40478007f3d076007f40070007f42c6a0000bec600000c28580000bfc56003a3f04c00063f8e801, 0x280ec0a0000a40240001311a66730029344b02bb8140000831180a003f846080002014120a19cca02389cd9602000202812339959e2012058360a01358b826158b060351c0ec783d, 0x100187e0e1a0496409252b81600011f40ab52d02d3c7214b4c4006070c8241e04ab836007f0702c00053b8b6595f82800501d8280002389cc44e169ba41078052ac1212032680aee, 0x5702424750307532a60b81c00020d9f40ab569818247b04b840e700a2f81c341fac95c4a038000e9a01b48e27076af8e462271f0342d5301c00020d9f40ab505b093c722c0a5a6ba, 0x2ad4fa0c0bb4c0c123b02474e1383b4529e4b0c430004c9ec0c17000080a2716b103ea60c0a828ed220792a0c00030f80b00008fa055ab1c360b039c99aed268501c422287950b0, 0x699c9dabd15168160500450765c158e0783d8191a0a482a8480cdd6f17902391ba5c2a007f0541400010158e0a5abe476163e81c160c0b860e4cd76af4544c532a032420a01c0002, 0x1c0af88a0ec144b4d1f4b817158307020058f01c3d0f40c8d0524154248103179ba050001df5140512c0a9a0280004077d450144b3e8ec0a5c15854703c1ec0c8d05241542406, 0x8e85c00010e874009048c6dd2ea0807400018e07000748d06c00fe8c86800748c06000fe8b85c00019305400fe9284c00749203800749083000fe9001c0005038140013753a4e407, 0x700252fd0512d340c004a5fa0202c7a3f2a9581c19229183826150bc9c305c55a1012500183db1283581930b40d1601abe0380002920d000e8360c0023d1f954ac2e180d06c381d, 0x68682a048f47d6a9a5c03c2c254223d12da2006c28c625159280b17010000202b11a65f272d0360000a4c2a007e81c2f1e8f838a0135583800741784c00b54d03c4a284210c8094, 0x55a102c9a0334c201166af4164d0a318666d2b0795e0e000080a0b5a1a5b06d63064c21f5002c00014880400fd2804d5607003f63d1f03830085009aac0800010140e0c0734c2eeb, 0x82920aa0109019a6dd6f040225e5ea04ac391bb15644d1985014007e8107613004aa56040701001292e0301c000205e552b8f47c0e0e0c2d53440129d40800010163d1f038102401, 0x9ca408020501c0a2b1c0f07b032341490ab4215402120334dba10089a59abd5a3549a5636850661e57830000a0981c0e0002bf65213020081c210512c182b5a354fa381e0f60646, 0x5f038000e7eca5e60e003f6520e070021ef207001fb290204c14070280856381e0f6064682920180e63858fa55008480cd36e840d23966af568d5269b428ae2503000741f03800fd, 0x5934281e19804000503828040e0606108ab01825a4d83581968d50d035dabe6715c9ce30a11c3cb020814000e09828040503830308455bd5ecf73a80c129869360d6065a068b00d, 0x100408080080002075a804000103a68040006004020005061568400808240307825a40100028040106061080608b4c0400010280e0c0c211560e028042406698419abd]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 946323 1308832 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 224 49 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1308832 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[1,0,3,2,4,5,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 1560352) = true := by decide
private def ptags_3 : List Nat := [0x5aa710005e8710005e6710005a4710, 0x566810005e4810005a4810005a2810, 0x5a4910005aa810005e8810005e6810, 0x5e69100056691000526910005e4910, 0x5ed210005ed110005aa91000568910, 0x5e2618005a2618005e931000569310, 0x56661800526618005e4618005a4618, 0x5a2818005aa618005e861800568618, 0x5a2918005aa818005a4818005e2818, 0x566918005e4918005a4918005e2918, 0x5aa918005e891800568918005e6918, 0x5a252000569318005ed218005ed118, 0x566520005e4520005a4520005e2520, 0x5a2720005aa520005e8520005e6520, 0x5e2920005a2920005aa720005e2720, 0x568920005e6920005e4920005a4920, 0x5a2628005ed120005aa920005e8920, 0x526628005e4628005a4628005e2628, 0x5a2828005aa6280056862800566628, 0x5e6828005e4828005a4828005e2828, 0x5ed228005ed128005aa828005e8828, 0x5e2730005a2730005e932800569328, 0x5aa730005e8730005e4730005a4730, 0x5e933000569330005ed230005ed130, 0x5e933800569338005ed238005ed138, 0x5ed148005e934000569340005ed140, 0xa1062010890620100569348005ed248, 0xb146201089462010b9062010b106201, 0xac462010a44620109c462010b946201, 0xb9882010b1882010bd462010b506201, 0x9c4a2010bd482010b5082010b4c8201, 0xbd4a2010b4ca2010ac4a2010a44a201, 0xb4cc2010ac4c2010a44c20109c4c201, 0xa4a220109ca22010bd4c2010b50c201, 0xb4c83010ac883010a4883010aca2201, 0xb4ca3010b9ca3010b1ca3010bd48301, 0xa48e3010ac4e3010a44e3010b50a301, 0x920c4010aca23010a4a230109ca2301, 0xb4cc4010ba0c4010b20c40109a0c401, 0xa49040109c904010bd4c4010b50c401, 0xaa4e50108a4e5010bd504010ac90401, 0xa45250109c525010ba4e5010b24e501, 0xbd525010b5125010b4d25010ac52501, 0x8a506010aca25010a4a250109ca2501, 0xb2506010aa506010a25060109250601, 0xbd506010b5106010b4d06010ba50601, 0xb4d26010ac526010a45260109c52601, 0xa4a260109ca26010bd526010b512601, 0x9a507010925070108a507010aca2601, 0xb4d07010ac907010ba507010b250701, 0xa45270109c527010bd507010b510701, 0x9c528010aca27010a4a270109ca2701, 0x9ca28010bd528010b4d28010a452801, 0xa4a290109ca29010aca28010a4a2801, 0x240000000c000000040aca2901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xcc000000bc000000a400000094, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x5640000055400000334000001a4, 0x59c00000594000005740000056c, 0x5e4000005d4000005bc000005a4, 0x8b4000008a40000089c00000894, 0xcd400000bcc00000bc400000994, 0xd0c00000cfc00000cf400000ce4, 0xef400000dec00000de400000dd4, 0xefc]
private def c_3_0 : List Nat := [0x773bdb0f568115a0004bb64b04553114009b3c19c0ed56c801e0f378b6000311ca992e004ac34ded73589c1a71370c52c004aa592e2f4a801aed86c9a9ae006d1acd6006d3d8d6f6, 0x52899b400613c1e4f57a248010d379a8547308a252c1c6132d24d93207000a663135b20086a252c95379ad2ed05ca0c385f393002c6e3c068380086ae5061c0e0012d0d359bdd8ed, 0x6e3752ed978960c2144d99442c579234542c3a8a80040211e9e400371e030f1001a9af0d359bdd8ed4abb9de1c3a04510964925da0b05ca09b25f301853c786d10028303d070008e, 0x879adb6dc6bb745411448ac1a976c960c2034d99414c9150021a6b6db71bb0e87b5de2314b904e23e138ad142b00434d61c6db71bb1088c3a1ed7440a81af118904e26c158a800db, 0x869ad46f8543e9f6fc5d0a87c0f3f20c942a001f102481f0021aa335be1f4fb7e29d7248150021a6b871a8390f153e14efa7dbf1723e089f504480e000fc83248f8010d88072230e, 0xd8021a6b152c2090181bb1daee77a492a1c5d1d11283140752c5f391cd2ebf0b1b8f01a0d8021a6b584120303763b5dcef491c902870d9812c735aa5db2653c18406c90500c001c, 0x35e1a0c0922482002b9103ada4a8a000440ba383a0043a2112150d80055040e434d6b080aea06ec76bb9de920186d725f3020c2a884b25db2b53c02404c401800541c5d00c360f, 0x4b9c4d22116ae0da0805b48100006b656a0204b10cc00150721b0e6132d990f32259b26400344824800351ac66208006038528f400d71500c510d35904ee301c0f484706d22c582c, 0x5e95c88a5040021b1001991a1111535cd6976cbc4b066330021a154400c54d735c41a111041a8d2976cbc4b06604001785722294d40086c40061544342222a6b9acbe60333c46243, 0x5a9958a1d212c90a0a04000ee842117d3c420043620030421cc8d0888a838d7359a41a6a788c486710c0845a6d362d17a0b2fae0e4002b9114a6c0000c541c6bc342a8832020cc69, 0x302d10c6506ad4d400868211264018a8380a362f414000e2ca1b100182112646844454d7359a418976cbc4b0615a874148505000062a0e434d7100421cc8d0889c92ed978960c214, 0x140b1683d3b818904c04294c2080035c540314434d62c1e9dc36145a021b29678880623f38a3052080000c54d7869ae200844991a111051a8d20c4bb64cc58309083a08001a8d85f, 0x76bb9de1b4b25410d714361ea456a029689a0609860700e000366b03088ee7018028010d35c39470f493b1daef77020010d35c385403043c21eef763b5dc030000c541c8686dae6b, 0x35871b6dc6e8a221110186d689a34830603821b65e2585f2d49aac0119c12b74217c0400642d804493f808000801c3436d735a552c1c582edb2616d130a63056268961c00434d6ec, 0x1c34040835be1f4fb7e2ed52a75c92412000443436d735c4038db6e445ba28011304070470302806308e056f104b657a313523c7e2946008000b6b19498a53081194090035c110d, 0x4001ee6b7c3e4de570ba380600869ac0608013e152fa7dbf176090e0741cba54128040001c34040835be1f4fb7e2ed527c409243a0001c34040835be1f4fb7e2ed527d411283800, 0x168756a611c9791c7b1b8d1381c000084225630740002389b88e3c1aad532500e0017ec02f83800027b9adf0f97d3ec366f7ebc5fc391e10dfec6534009e5401a68ca0804801aa41, 0x3c0844a2d2f2386e9a06149a621003dc369a379adf0f91c9b85a6d031e03c5a4eb0c800c5e83000f735be1f239371e0345a2d879281e00009ee6f80c08d6f87c95492ae5f8704225, 0x4870f8812487000f70e054fa82250700002073dcd6f87c9be03026db71bee171b9038ad10874e26e3b1508e331e10d6ae532a683e9017a2922360e00004f735be1f26f308e4f66e, 0x8002428771c0ed68a5271486e325087000027b9adf0f97d3ec361c0a059fafe7fc003e771c0ed68a5271486e325085800162580c3e000e3dc3e163ea089416003dcf8812487c00f7, 0x3c078781d47b186c33279454010000082a70120b54aaa308e01e8f3d2f86c103704000ad5715438000b3dc366b37824281c2e85c066d1b90d3c0300009ee1b35be1f2fa7dbf5fcff, 0x3780e03020b20d826b7c3e4365e23040fa153e07cf09e0a0d0e079120e14a1000008723c0ea3d8c331a93ca09f0f800041601b0438462f3dcdf018120cd6f87c86caa7c0aa082014, 0x4b83000f737be0d6f90b00e02c141c0838100f9dd346505acc18b81c91c3a8f0180134657b86cee14379b9441d06030000208071ee6b7c3e4703b5a2949c521b8c9421f0000838f7, 0x3041c0a000402c7702814000c02bad2a1b05050104c32a6cdc2e0d239626113b640a006db71bade703880a4c1006d1c1430bc43a8f1881400024d2d0761600008763d08000043c, 0xdc261020261c11c010a002170a080019ace6798c1800060400a0e3c26c266d0a3ad2a1b0c81c3405002c414280d000200c02838f01336b6db8176e85000130a06c26002e978140e, 0x6508c38007b0640a0c8296414f00bbbdd8ed7706800027b0160a1a0b31448ec76a55dc1977829e019003d804058604019050a3b1da9577089de0878194980a529a1b2b52d0680002, 0xb3141c44259a106be0900c00f6018400b050d830283036930a4066b06400704700428007b01618108286c18190098834163b85086951708810650e0e91aa211840009511020ca93, 0x40a6f0600002f702801ec03080160a0c0d850a6303684c02800cb14980605b5802007b00806058286c200c0a14c606d09a00d0125606400f60100c0b050606c2014181b40219, 0x8301000100d8300c0b0408012144731c080400064040c018040a10098241454231c44a1d5607824825e84412000286c36000d3d9f21a000040af80d00002035786400010280cfc10, 0x280420041c0ed4a54270c930086fb85c6e472b99cee874ba986095610cca9b231f504601f2f01e0b00030041b12834e20900019ec0c6e018000c7b36c0c0006014086d3b85c4107, 0x1c0ec86a52a13810654d81830584781000027b018021a0c80c20050210c703b5293810654d8c930462a37dc2e372395cce7743a5d4c304ab0161508a057a60030000c020d3d83203, 0x3680400040d0640c0c0280420c53095e020a811183a8f041f504561f2a81e01000640c0c02068200102b14c25780c083a8f051182a113e2acac0800011ec160300004f60c8303404, 0x80004053c0100001013d87802000100a015f004000304018b8040000c08c5018001802018040a1903020d024562f8a85c4700c000101a901000030380a007b0300410008ec4812, 0x10100d8601000100c032c80c00040501000030d018ae0400010041b03808000202a6c040002004360d]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 480904 1560352 autsM_0 autsA_1 autsB_3 specs_3 [] 9 9 511 63 157 41 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1560352 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_1 hmB_3 chk_3

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_3 G hModel
