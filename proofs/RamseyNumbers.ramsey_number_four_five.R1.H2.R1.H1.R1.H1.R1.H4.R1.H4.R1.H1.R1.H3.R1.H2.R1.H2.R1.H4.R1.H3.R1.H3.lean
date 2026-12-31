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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,5,2,3,4,1,6],[0,5,3,2,4,1,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 428832) = true := by decide
private def ptags_0 : List Nat := [0x78563000745630004d1630002d163, 0x596710005947101401748b0c03928b, 0x5e2710004a07100049e71000498710, 0x568710005e671000566710005a4710, 0x49e8100059681000594810005e8710, 0x5a4810005e2810004a08100059e810, 0x596910005e881000568810005e6810, 0x59e9100051e9100049e91000498910, 0x566910005a4910005e2910004a0910, 0x596a10005e891000568910005e6910, 0x49ec10005a4b100059cb10005a4a10, 0x49ee10005a4d10005a4c10004a0c10, 0x5a4e1000560e10004a0e10005dee10, 0x454618005e931000569310005a4f10, 0x556618004566180059461800554618, 0x45a618004986180045861800596618, 0x49e6180045e6180045c6180059a618, 0x5a4618005e2618004a061800460618, 0x568618005e66180056661800526618, 0x4588180045681800454818005e8618, 0x4608180045e8180045c8180045a818, 0x5e681800566818005e2818004a0818, 0x49491800454918005e881800568818, 0x458918005969180045691800594918, 0x45e9180045c9180059a9180045a918, 0x5e2918004a0918004609180049e918, 0x5e891800568918005e691800566918, 0x45ab18005a4a1800458a1800596a18, 0x45ec18005a4b180059cb180045cb18, 0x5a4c18004a0c1800460c180049ec18, 0x4a0d1800460d180059ed180045ed18, 0x49ee180045ee18005a4d1800560d18, 0x5a4f18005a4e18004a0e1800460e18, 0x49452000454520005e931800569318, 0x49a5200045a5200045852000456520, 0x4605200045e5200045c5200059a520, 0x56652000526520005a4520005e2520, 0x454720005e852000568520005e6520, 0x45c7200045a7200045872000456720, 0x568720005e2720004607200045e720, 0x456920005949200049492000454920, 0x45c9200059a9200045a92000458920, 0x566920005e2920004609200045e920, 0x5a4a2000458a2000456a2000568920, 0x45ec200045cb200059ab200045ab20, 0x460d200059ed200045ed2000460c20, 0x460e200045ee20005a4d20004a0d20, 0x4546280056932000567020005a4e20, 0x458628004566280059462800494628, 0x45e6280045c6280059a6280045a628, 0x526628005a4628005e262800460628, 0x5e862800568628005e662800566628, 0x45a828004588280045682800454828, 0x4608280045e8280045c8280059a828, 0x56682800526828005a4828005e2828, 0x456a28005e882800568828005e6828, 0x45ab28005a4a2800598a2800458a28, 0x460c280045ec280045cb280059ab28, 0x4a0d2800460d280049ed280045ed28, 0x56932800460e280045ee28005a4d28, 0x4567300059473000454730005e9328, 0x45c7300059a7300045a73000458730, 0x566730005e2730004607300045e730, 0x456a30005e873000568730005e6730, 0x59ab30005a4a30005e2a3000458a30, 0x460c300045ec30005e2b300045cb30, 0x5e2d3000460d300049ed300045ed30, 0x5e2e3000460e300045ee30005a4d30, 0x56933000567030005e3030005e2f30, 0x5e2a3800458a3800456a38005e9330, 0x5e2b380045cb380059ab380045ab38, 0x45ed38005e2c3800460c380045ec38, 0x5e2d38004a0d3800460d380049ed38, 0x5e2f38005e2e3800460e380045ee38, 0x5e933800569338005e303800568f38, 0x59ab40005e2a4000458a4000456a40, 0x460c400045ec40005e2b400045cb40, 0x460d400059ed400045ed40005e2c40, 0x5e2e4000460e400045ee40005e2d40, 0x5e934000569340005e3040005e2f40, 0x498a4800458a4800596a4800456a48, 0x45ab48005e2a4800598a4800558a48, 0x45ec48005e2b480045cb480059ab48, 0x460d480045ed48005e2c4800460c48, 0x460e480045ee48005e2d48004a0d48, 0x569348005e3048005e2f48005e2e48, 0x568b50005a4b50005e2b50005e9348, 0x568c50005a4c50005e2c50005e8b50, 0x5e2d58005e935000569350005e8c50, 0x5a4e58005e2e58005e6d58005a4d58, 0x5e3060005a4f60005e2f6000569358, 0x569360005e706000567060005a5060, 0x5e6f6800566f68005a4f68005e2f68, 0x5e706800567068005a5068005e3068, 0x5a4f70005e2f70005e936800569368, 0x567070005e3070005e8f7000568f70, 0x5e937800569378005e937000569370, 0x990620108906201005e938000569380, 0x89462010b9062010a9062010a106201, 0xac462010a44620109c4620109146201, 0xb9882010a188201099882010bd46201, 0x9c4c2010ac4a2010a44a20109c4a201, 0xa4a220109ca22010bd4c2010a44c201, 0xb5622010b5222010b4e22010aca2201, 0x99ca3010bd883010bd483010bc88301, 0xbc8a3010b9ca3010a9ca3010a1ca301, 0xa4a230109ca23010bd8a3010bd4a301, 0xb5623010b5223010b4e23010aca2301, 0xa20c40109a0c4010bdaa3010bd64301, 0xbd8c4010bc8c4010ba0c4010b20c401, 0x9ca24010bd904010b4d040109c90401, 0xa24e50109a4e5010bdaa4010bd64401, 0xbc8e5010ba4e5010b24e5010aa4e501, 0x9ca25010bd925010bc925010bd8e501, 0xb5225010b4e25010aca25010a4a2501, 0x92506010bdaa5010bd645010b562501, 0xb2506010aa506010a25060109a50601, 0xbc926010a4926010a4506010ba50601, 0xa4a260109ca26010bd926010b512601, 0xbd646010b5226010b4e26010aca2601, 0xa25070109a50701092507010bdaa601, 0xbc9070109c907010ba507010b250701, 0xa4927010bd907010b5107010b4d0701, 0xaca27010a4a270109ca27010b512701, 0xbd647010b5627010b5227010b4e2701, 0xb4e28010a4a280109ca28010bdaa701, 0x9ca29010bdaa8010bd648010b522801, 0xb5229010b4e29010aca29010a4a2901, 0x6a883110bdaa9010bd649010b562901, 0x6b08311062c83110828831107a88311, 0x6b0a3110828a3110728a31106a8a311, 0x8bd631108b1631108b5431107354311, 0x828c41107a8c4110728c41108b9a311, 0x83cc411082cc41107acc411062cc411, 0xbbd64110bb164110bc144110bb94411, 0xbb165110bc145110bbd451107354511, 0x7354419073546110bc165110bbd6511, 0xbc14419083d44190bb944190bb54419, 0xbbd6419083d64190bb1641909316419, 0xbb984190bb58419073584190bc16419, 0x7a8e5190728e51906a8e5190bb9a419, 0x82ce51907ace519062ce5190828e519, 0x83ce5190734e5190730e51906b0e519, 0x83d45190bb945190bb5451907354519, 0x83d65190bb165190bc145190bbd4519, 0xbb58519073585190bc165190bbd6519, 0xbc1e5190bb9a5190bd985190bb98519, 0x83d6719083d4719073547190bda0519, 0x6a90621073587190b416719093d6719, 0x62d06210829062107a9062107290621, 0x731062106b10621082d062107ad0621, 0xbb5462107354621083d062107350621, 0xbbd462109bd4621083d46210bb94621, 0xbbd6621083d66210bb166210bc14621, 0xbb986210bb58621073586210bc16621, 0x73548210bda06210bc1e6210bb9a621, 0xb3168210bc148210bbd4821083d4821, 0xbbd6821093d6821083d68210bb16821, 0xbb988210bb58821073588210b416821, 0x7a927290729272906a927290bc1e821, 0x82d272907ad2729062d272908292729, 0x83d2729073527290731272906b12729, 0xbbd4729083d47290bb9472907354729, 0xbbd6729083d67290bb167290bc14729, 0xbb987290bb58729073587290bc16729, 0xbb94929073549290bc1e7290bb9a729, 0x83d69290bb169290bc14929083d4929, 0xbb989290bb58929073589290b416929, 0x729283106a928310bc1e9290bb9a929, 0x7ad2831062d28310829283107a92831, 0x73528310731283106b12831082d2831, 0x73548310b412831093d2831083d2831, 0x735493107358831083d6831083d4831, 0xbbd493109bd4931083d49310bb94931, 0xbb5893107358931083d69310bb16931, 0x729283906a928390bc1e9310bb98931, 0x7ad2839062d28390829283907a92839, 0x73528390731283906b12839082d2839, 0x83d48390bb9483907354839083d2839, 0xb416839093d6839083d683909316839, 0xbc1e8390bb988390bb5883907358839, 0x7358939083d6939083d493907354939, 0x3a182083d4941073549410b41e939, 0x4b9820006a1820004a18200042182, 0x541820004c1820005b98200053982, 0x432820006c2020006c1820005c182, 0x4c2820006b282000632820004b282, 0x543020004c3020006c28200054282, 0x543820004c3820006e3020006c302, 0x6e10a0006c10a0006dc020005c382, 0x6b28a0006328a0004328a0003b28a, 0x6c28a0005428a00053a8a0004ba8a, 0x5438a0004c38a0006e30a0006db0a, 0x65b8a0006538a00064b8a0005c38a, 0x6a19200062192000521920006dc0a, 0x6521200064a120006c21200054192, 0x5c392000543920004c3920006e212, 0x6dc1200065b920006539200064b92, 0x4c39a0006e21a0006c21a0006e592, 0x6539a00064b9a0005c39a0005439a, 0x653a200064ba20006dc1a00065b9a, 0x6532a0006e5a20006dc2200065ba2, 0x543aa0004c3aa0006e32a00065b2a, 0x65baa000653aa00064baa0005c3aa, 0x6e5b20006dc320006e5aa0006dc2a, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0x124000001140000009400000084, 0x17c000001640000014c0000013c, 0x1dc000001c4000001ac00000194, 0x5540000033400000204000001f4, 0x7ac000007940000078400000774, 0xdd400000bb400000994000007bc, 0x10240000101400000ffc00000ff4, 0x1054000010440000103c0000102c, 0x1124000011140000110c00001104, 0x11540000113c000011340000112c, 0x13340000132c0000132400001164, 0x135c000013540000134c00001344, 0x13b4000013a40000138c00001374, 0x176400001684000016740000165c, 0x189c0000188c0000187c00001874, 0x18a4]
private def c_0_0 : List Nat := [0x7c5f27cd2b67c007b9ef7c12b678006799f68036674006719b6700066d9d0d99b0033fd49d575400cd74cd3753d5022d2c917559405dd50009127cab70c91000fb3284769f4b0034bcfc221a0ab62c22, 0x33895649f5001f47d40d7d00080a0308dfc001ef7c1f37cc007c5f208df3001ff80201561f2001fc7f5fe561f1001d5671f0001d5675ef001d561dee0033561d87001d5679a00019c6759e67c0d67800, 0x691bf1a5fe001f07bdf3681ee7f89f2ade67f1ff695911684d15847759d6001c06946b7fc007cda07b89f2adc3798d025db437dfe001f3681ee27cab70de6338dd255b37f4007cda07b9d527cab70d95, 0x418a281916c9b106dfd6d0fe62800781e1121fd001f3681ee27cab70de6159f637458691f5001d57c1ef7cda07b89f2ade67f1f4631f50ddfd0d9d64ada47f991158587d9d6001ef7c1f67e0187d800, 0xd991374007cda07b89f2adc3798dd254cd6ccdd001f3681ee755d627cab70de63c49737d956d0370d8cf6698a001f07bdf3681ee27cab70de67f1f40412b7d58a7f8dd255e36cc6933588668374ac00, 0x25192335e0784cb694004ad8a6f5be2499a001c8725ca3c18a001cb731cd3c12b001d5681ee7cdef7c18c27cab7f1e67592b629ff694dd16856644dd001ef7c1f77e41864400755d66c9b17f4dd65437, 0x7f0d0001ee7cda07549f2ac9170d9625c97001d5655a5001d565cdd001a07558c3759a695b43ec4769d8b0dd95250ce648940012b629b232ddf779156d00076ddc775146c800754dd6692b629940dd95, 0x11cfb69c1a0d98b6549533992088007c1ef0881a7f026068000899b6742706822001f4041e406c1a7e9fb0601a0035408822001a0755ef7c18c11cfb69df4658d03c5936549762d9a25997039bf09424, 0x374366942209c472acce70c953c410040000981070010001ef7c1f4338007cdee2acab001a07b89f11c00651b60681b11c11255e409c27001f07bdfc254000441b099e411c006d02208800681d53418c, 0x9424254190001008836338943c5a52ac0e255bf094ab001a5038246fcab001c369c68250007cc681a0000402211cab339c3254f16940e091bf11c007558c0d8004ad8a781e132c26001d56582200094, 0x658002fc966cdce45115781e132d8c001b333049621a403c49001d5091c0790df2b0bf64d895605a6a44c165d35640033cde74d580001b70da70946a16988624bf4ac006719d561597f0240001903de3, 0x6f1b327cfb6dccb785d908dec034050140067c0c0919c6751477dd206d4064cbf6e4187a52c01405001140302461c0f018693340565405001d27001b0159301400699c11a4ac620690004962496631cf, 0x3cfc1a405001c0790df06d400152b63189168492b1586a44c165d3014007914006dc037d932fc96738926e4da7e0176780570da70946a62005001e406d40700df64c96738bf249b9369f805d996719d, 0x19d23304c6498924c06000ad1ad8901800374ab065a511d9a04022014ac1a4a06499333005001ee755a07c1ef091e4700df06d404ac9f565b365993664963edce73c056e1ba32cda75de008ded035e7, 0x6680500026040220d8dd11d946d8ab065a53c405254686a40624d936244c01400649881280600010088dd2ac19694f10d805018db7d9d1159146a593128936200500010089a53c4dd11d9a0d991159a9, 0xcec4700338ceb390d8007b82209800cdb37088000141705c00681f37b89105c00d557f5ed67bf01000366dc40659372daf735c575bf00c00366d9f6901800040056d0d001400040220980533d9325c96, 0xd5497258701e47b940a0003551c47f206501c4000175525c96390e93ae8f26c006812225c006812025800681ee26c93001a04706b001a047c69001755b30c130006834b1280001417328d96d849001a0, 0x2c4ad00017017552ac260d847ce04a6d8561263ba487f204e7930ac000053a0efa48ab0001701426ce03611c4925355d984c0330c5aafc1ac4a6d856d74932589726c712824b8c48e280007b88e23800, 0x5c050983611f38129b615849d575d2ae3ba48791ece7930b80000505c26ce04a6d83611f55d984c0330c5aafc4c84925069d75364e0d4144ac238c79b4ad2c4b69d8ad001ee2e0b6001ee2d8b1001ee, 0x22c006812633000681252fc00680f82e000681ee2709c00017017660330c5a826ce03611c4925069129b64d75513056d74adb4452358b83a4eb2fe531d076930ad00005d54eb3a4e41c0791ee442fc00, 0x11f38129b615849d547192ce63b8efa3c7900017014a009b380d84712494d57661300cc316abf06b129b615b5d2b49c2e0bf3326d1c48b3364b1c0791ee501c00001755330bf398ee3be8f334007b88b, 0xd5426ce07042d09314402803611c49253661300cc316abf06b1a44a6d856d7479274bf9b8ac2acaa2d8ad39a848c45e206381e4007cc5e178007b8bc2b4007b9f32a8aa001ee6809d2740005c0509836, 0x2ece6a0cbc1787f8dc70000050983611f38d74d631cbc146530f850970bc00005d7426ce0c70d84735a7a97450102532f0007b8bb2ec007b8b42d0007b9f32a4a9001ee23c8f001ee6809e2780001417, 0x1ae6bdb0214ac001f6644794fca01e4007c1ef280a0001fa7ec18280007d99150079000170140cd9826ce03611c492504ad575d1330c1a56abf06b28070100c54250b1e49e3326e2b08f274a92d0b1, 0x7b8892240001406daf55d74cc25f66368eb2acf800355d74cc25cda36cdd37ed83c4007cd4c37c007cd53374007cd4f36c006811e368000147905cac33cd9125b66c84877dde454d0001ab6b1ad214cf, 0x1f3539200007901406daf55d74cc25f66368101c0d02b0cf03089348e439a95a488a34d1e7f51430cc49611f000ac33db2121df77914450002b0cf471b2121df7791547800680fb470007b88a22800, 0xdaf5d04070343660330c5ab55130da25ccc3c4f847ea2495264aed83e0007cd4d4ac0047cf801b6bd98f1d575d33097368101300cc316abf12048a9c49526b611f001f355126001f354125001f352d22, 0x379c0091d16fcdc03c00754de3c1e46fc2437800739cf32d2c001d5044ff664ff000056cb3847c264544d33dde6bc4847c00015b2ce1df098cf121ae6bc8647c007b9a027cfb6d89f001a046d1b00006, 0xd98dfd74dd36d1b334bf3e0101c0d0d544c0330c5aafca3e96348e41a40fa853548ac33700005ca06d89f47c0f62c0f000ff6c80f3f51577d2c3700f001d5379c0091bf78cdc37000755b2661de03d2c, 0xbf30cd9915a84e834d2048a8fa58d21a6c34b000c329ea8520454003f526b5cff001f3528fd00006daf5537925b5cf0001f3520de00005d7406dad1b33755d98db374df370e83ae9e370000147901b6b, 0x37925a70d2390e6a4a9534c6bb0cde0012b482a24800001406daf5d040703400cc3355d98eb3bcaba546950000014f801b6bd74101c0d0d980cc316ad544c46cbf334dc3c0ff4b0e43ae8f370001e405, 0x343660330c5ab55130de39069a58de001a0474e4000051e76601b6bd575d0404c0330c5a87034120bf0deb60fd49a9c348e439a85a54d31aec33780001479d9806daf55d74101300cc316a1c0d0482fc, 0x3e0dc379192589b475204b0dd3fc9b00006dacdc37896464f836cf048000014e63be8f4740068119464003e006daf5d04070343660330c5ab5513140378db374dfb60e41a696378003e006daf5d04070, 0xdaf6626ce7d74ee3a4e4258bfa48f80000501b6bd989b39f5d3b8e9d54da25ccca48de0000501b6bd749b3b8e90407034355d984c0330c5aafc1ad1946e953700001b6bd74101c0d0d980cc316ad544c, 0x3753715bddcde00375dd8dc00355be49b00303c13055a47000005d77660180cdac101c0d026ce93b8e7370db3751503000014dc378f801b6bd989b39f5d3b8e90407034355030f03fd153700001406, 0x502f652000dd163500003c1204b0003e115464cf2b11e451fd480007bb4f464007574e454001e4f8454f8001eed4115000053e0f8001d5d44f8000d0250ac33da74511f7f4f0000790144934338098d0, 0x84154001f07bc350d4007bdf00ac2b00306c1f085a553002f3bd2f5589500014ad614b5314d5397253c00c731dc797953800c7f20c857953400cbf2ecc18353000d5756d5d4b002e8be8de52800dd162, 0x5880001b5d58b6b5ed71c69620035dd9b7158b72bf3735d57fc69620035d59167c6962001a0491240035dd7b6056c0054c705354e595590015833d58000ac54c700ad4ad614b530352107355158001d5, 0x5bb17c655e588001c1535a565543155895e58800c65531c14858ae35a177c3f11b9582583105880054c705370b56d6858d69001a059d670013c49d6459c004bd18b296400162d8963002dd538de58870, 0x5dd6fccc020035d5d57fc316c5bf155bc0005c0556026ce03611c492504a6d89b54c70522ef5414ad614b5335d56d754e52458ef1ccd675a185c9ef060162b7b655ad870096200163d8f6461c0054162, 0x16d88001f316c5b001ee7cca62980005c050983611f38129b6158499222f2298700147556c0600007cd55554007cd4751c00c63145796f001a046118001a049d2700148bbd4ad614b5314e00ae3c896b, 0x26800680f63d80005c0509b380d847124944635d49c4a6d93c59d881443e1b8601424e18c42aad88001f318c63001f318060000170155e09b380d847124944635d129b6159673505161e48298e18ca7e, 0x2be70238a8a1987001ee7cca529400014260d847ce03e1805096c9a2bec79c0a862c0001417d74260d847ce04a3505161c3e1b8601426b268afb1c632a224624007cdee2a0a8001ee2bcaf001ee6809a, 0xccd2f4616f6016ec495e620933d98962d871858caf101952a328402001ee7cca1284000141709b3812943296a39ad01630007cd4350c007cc611840005c05d74260d847ce04a6d85661e2f3508a268a5, 0x1cd540d40054c06dad4d539725dafb528005280200800d614b53f6b01870008de0080001417522ef5414ad614b5307054c9b56026ce036128476d84925159d755b589630096859569c6d6b5fd3c49ef1, 0x56000542e657b0c53d54000170175d0983611f38129b64f049251274bd186018853c933d98953c0001493d7426ce04a3d98b61c61632bc40654a8ca153c0001b68da88400002528700ad4c0d4cf2b084, 0x95e3330180000052289aa1569000170175db289c2e1622988bafca150e554066c2289aa156200017d76ca2e09c9c25d284af42ebf9ea6c49534406a65880001417d7426ce036128476d8494e49459d24, 0x5c050983611f38129b6158490f8c492580000170175d0983611f38129b64e449251245612f461623593b148a622cb6afca151d4316d69601873d4c4a1569001a03d4f500017af66c2a1870000543cb8, 0xce03611c4925124129b64e456d75584bd18588523596960189924e1228d38c25b270c5a25580000505c26ce03611c4925124129b64e75d1b860141899389c2e2249b0af6240001426ce061102aa62400, 0x1701426ce03611c492504a6d93c49ed159800dac061c0de522e30d4845517ab909b5d55056d635317c562f6bad74ba6fd599695af19c4560c29825fb0fbf96e5730158000c3718581690001701426, 0x8fc4e1babf298618b96e000170175d59826ce04ab449c2e16940661284af21c989e8a622e7e5a400681ee26098001ee21c870000505f5d09b38b44b82716612a5cacca52bc40b1aab984a618c3889169, 0x1386e0e25794d0b43c61ad18000017014260d847ce04a6d8561254316e868fce15f800014170983611f38129b615b5d5ba261385b0e26143ea6994aa5d00005c050983611f38129b615849284af21c98, 0x6d8703795026f5d551754e5245815e4d469599691493b359742b49c2a17e6015400005600872627f6000005c050983611f38129b615849602288fc45198d1302a6600007cc6619800014260d847ce35d, 0x1858b8e6b0315910000505c26ce04a6d83611d354bb5d204521086315b1b589755809862e61a90ad16e2863000680f262c00d756959960c6d820015e56160000170176b210060d426ce03611c492504a, 0x5d74260d84714b381099145c9a3d58c972b32708e316caa24d1630000159145f5d0983611c52ce0492512e632ca49d8c001a045d1700005d74260d84714b3810863124946092e140d363127b22ca, 0x11c4925127129b64f061146c8644000141709b380d84712494129b615b5d18c42148816313935051c6d885fd27645922845b896282d98c002a4b018b6480005c050983611f38129b615849138d18f991, 0x45cdab2ac24e196000170175d09b380d8471249449c4a6d93c0187037950645951385b6499100005210260d84701870379509399345c60142c765400210061c0de542539391764c0005c05d7426ce036, 0x66228138389559100005284872627e6600001417d74a80189b49826ce03611c49251275fc84129b6158703795065a4e64c9846076892282d997000170175d09b380d8471249449c4a6d93c1385b1ba53, 0x1019960917b2a333459b0018c6698260800014260d847140d38e99a000050983611f381385b0e2a36640001417d7426ce04a6d83611d3c0189b5fc49250561c0de541912a197184511007b59e5d22cb6, 0x11f381385b0e199a992565800014260d847ce18245c9a3d6ca96d2e6540005c050189b1c0de5408463026ce03611c492504a6db5d4f127644c766d978ed9535196b2125644000158c0983611f3818451, 0x129b6d749c2e127c6d754e5605d0d65a52e4d5622618b985690000505c0626c703795021191c6d600983611f38129b64e57563056d74c743cb88ec8b315954ed742b59693993260768a1930000509836, 0x21c6e0001701426ce04a6d83611f5d6013c654d41463b94cc70f860142ab6000005c0509b38129b60d847d771b5d539654d66015e56180000050983611ed1b205018653654000141709b380d84712494, 0xd847d75802a06e66958350518ec6e0035d59b1b5d57457958560000175d2a0260d847ce0d63bcc71bad14baca2618b9546e000170175d498260d847ce04a6d856125391471b622535fd551b876a6a28, 0x359742723b22cc51b917268f51a65b6264934c6e000170175d0983611f38129b6c6d395d560630d64ed742a09c1b97e1b800014260d847d75691b8b62b4b52f19a560d41463b1b8007b8b52d40001426, 0x129b615a61898382f00005c9862e6122c0005c051bb1b580260d847ce04a6d9396335d22c9862d17985822386e000050983611eca9384e22c0005c05c6d600983611f38129b64e5756304925056d753b, 0x1000005c050983611f38129b615849d762621d6e908ef2f00005c050189b1c0de540846471b580260d847ce04a6d9396335d64c6e270cc22cbc284875b8efa046649635afc4e1b800014170983611f38, 0x5c050983611f38129b615b5d1d87b206252bcbc8b88e53c0001487262332f0005794f1b80005c05210260d847ce04a6d856124061c0de5409bd758c6471b5d5395806e184401ed992f0ad23a288fc87, 0x49ac2a04d80180005c050983611f38129b615849d754f2f0d41463e894872f00005c050983611f38129b6158495625d108c72f2289c090346422f0007b8902400005c052b48e2a228284872627f56000, 0x3a4eba646e0000c1c0de52006bb03510000cb32d60c350000205c0556d63d754a5336b5f0061c09b379500d426ce036128476d849250845516510093490973db1b5fd3c49c6e2f04e16c3898087262c0, 0x4eeda2f0004b0790140c1c0de540c062e7eafcd4550004b0bc030703795062c40d74962fed553c001e440d75364eada528004b00503070379503018b1009bd74dd4986e9f89625ed62f000014400309b, 0x54c700accf2b0781cd600ac007560f580007c1ef0b82e00002d987001b55d7484db36ddbb6fdc14f5c575551540016d5af2a55000c5716c5d7053c004b079030703795026f5d62cbc5294f55097b3138, 0x190001e405030703795026f5d21154daf6c36cdd5c76dbbb6edbf700ac260b894ce00f461244e4644be876605b270bf330b893c541ec81b323d4e8c0954640007901697346bf190007cc640b80053c2e, 0x1165b8c7b5530cc89795dee4cd32961b285f6e65870a01000ba75c1ec005340456d6858c040030cb7d5e1cc00014791900c26d751c0de540df5c4f1a7aeb39ce8384d3a5d4770c0f461244e68bb18e4, 0x2e0c0a913a4eed43c40003070379485415356d635a35dc6c7359484012e3c8b6bbb0db37573a873101884001f355806000020194bd675bd555b58f5dd988453c7054f6c37968db548c9f6edbf705ad6d, 0xd744036cdd190845fd7bbac7037950a1d9849c9470da733cac51e973c53c53d1447dfd3c4001e40503070379503475d270b83025553c0034017014790307037950346eb70d4769c9bd74cc100bf6d91f, 0x3e00c26c9710096bac703795047eda51dc349d15464cf2b11e451fd3e0000140c1c0de5408724cf63025449c001e4d00140c1c0de54087bac4026d364e271b3090462963c0c03225647c00340790309b, 0x3e1b603dc33c1473d902442b419000340790309b3c4971009624f5d36cdd190845fd7bbaca91c0de5413c4bcf8a5ca151dc346120470f6451364e2cc3e00005c400309bd7670ab0ad4390f9b914000d0, 0x352a33467f26d0f1010e3c52eaa917312863e0001000c26cdf4aeb63c400212873c000014793d8641000c1c0de5435da5eb43452743aa54d8840001734040030703795026f5d36cdd190845fd7bbacf1, 0xd750e43eb6464004b04003070379503c1093d99852aa5958a93e0001e4170140c1c0de5435dad0c72e0f0352a34bdb6128f8454f000070379500ad6fc4b135c115000790175dad0c72e00c1c0de540f0, 0x309bd757f130f8000bc3e0bc0012c014793e0d4316a33e0004b0791000c1c0de5409bd74f8375262a11e465989553a4eedb3e0003d80c26c971009624c7037950d75262a2d64649897d1e000400309b, 0x1e5084d2b348000340790307037950409c351c94d752f480015542b0ac001e5104f2a40ac00030703795054d5b58d68c6c73594040ac01004001e40c1c0de5412f409474311f4e6a3480007cd5247c00, 0x4bea421000340051e4173d80c26c971009624dc31907037950d74844951fb58984665f2ecad2711752a6232288360e89f6864cd362967b52800014793d80c26c9710096d74c9a20d7b51384ed2052800, 0x1000c26cc93ea99b50e73929354c00680fa3e80005e7bb489a548001e4400309bd76a44e93ba96db41d094952baed4a000d01e40c251153e07037950579c351c641009bd751e2112547d190057b5293c, 0x480c8ad910000d0014790ac0c1c0de54102210944555e70d471904026f5d5ed554414a3452ea5ca64951f549364e0ab2ac00014f81000c26f5d54eb63e4c8b5299368cc2acab001a03e4f900005340f8, 0x26f5d3bc403b8dd49a99190000147905c0c129151c0de5412e344f85791c0ac4026f5d190ab212971cd989f9262a171431174665f2c4b64427d4d93ab1a7c2942b00079015191000c26f5d361384ee99, 0x3795026f5d2f12f345b64082b314f0375261b82b000794b01703070379504bc2b6d82b00079014d00304a45470379504b8d15791c1009bd742b358c7192b44310942cf63c67eaad17312930ac000140c, 0x7905cd04b005030703795051c4026f5d494db47c84465150054a4bcd16d80f1b8ab3b8efa64840000534079100db0309b4947037950d74262533803d194bea44e93bb6c840007905c054b04003070, 0x70d1818c68a911eb29364e2db184001000c26f5d2fcccb5868000791000c26f5d4e93bb6c630001729b5d47c842a15500468184638c461000174b0053400c1c0de5435d6d80f129c34551f2107355473, 0x26c97100961c0de5402b51dc303d2f461364e2cc184000152c05c791000c1c0de5409b0ad2536c6162cc0408681b9b64bc63b0064a249625ed60ac003412c1e4400acdb0309b4947037950464734bc61, 0x25d1c4600f1035d4f8d8190684540150d014d17baae6e43c6e000051e49b360703795016c548d468000053e4c8a2c64000d01e40c26c97100961c0de5402b51dc303d2f4635d4e93bb3063000d01e40c, 0x9c0bb2b4a81ba7135d3da20c91cd153e084af90e210004b0791000c1c0de5414340533aac84000d001479100d703070379500ad4770d1816c538d073000d00147905d2c03070379503002b51dc34909b, 0x379500ad4770c0f4bca1d74ab9c09c2c400681642ac00340794b0a603070379500ad4770c0f4bca13d86118e5421084000d01e4054b00c1c0de540c01849b25c40258db494a60ad4770c0f4bd1c2875d, 0x36d252992f47118d749027864b32ad2fcf042d0fa266d3b97fa88f1001a04a0f0000d01e40c26d38101361c0de5402b51dc303d2f2875d2ecad9c4bc000790309bd75384ecb12d80034079210a603070, 0x309b494a61c0de5402b51dc303d2f471182875d4d938351392f0f19c48f276c9430cc3ea89ab4ef31d09a8a6d5ecf1001a04a90c000794b017014d02f00c1c0de5402b51dc303d393509b4e0404d884, 0xab4bf3c10b43e899b4e95d6a2190001e4054b0d005f5d3c4b13580c26d3b1013a1c0de5402b51dc303c8459cdb494a64711823c9db250c330faa26ad3acc543aa29b571314001e4054b0d005c84100db, 0xac484000d01e40c1c0de5402b51dc303d2f2844026f5d3c4b14e93b190bb2b671190001e52c05c053435d3c4b13580c26d3b1013a1c0de5402b51dc303c8459cdb494a64bd1c460a1316712409e192cc, 0x4b0840307037950190c02982b51dc303d2f2844026f5d3165f4390fac4640012c1000c26d0942eb131400340051e52c0307037950190c0210a60ad4770c0f4bd182844026f5d270bcb2a544e93b4250b, 0x5402b51dc303d3d1912f470a121093258f69c0732eca8455143e073000d01e52c1035d4e93603070379500ad4770c0f4bd1c4609b59cab2fc734555e58884000791035d2d8644d93a2c464000d01e405, 0x298003412c01479030703795026f5d4ec9e0ad4770c0f4bca13ea57300cc3591816c528cc84000d04b07903070379500ad4770c0f4bca11035d4d93a1cd2753cab1cc00340794b040d753a4d80c1c0de, 0x9c4aa240f0191433e0e4a8ad837463000794b00534063d740c1c0de5402b51dc303d3c3589b4ec731912f460a11010c278cc3ea7195c8f2a4c0a24eb21115004a65c526a8884000703795026d4336ad8, 0x4b0791cc0c1c0de5402b51dc303d2f460a11009bd753b35884b309d2fcf9958c018d1516c528cc630012c1e40534040d74d618c0c1c0de5402b51dc34607326d3b03d2f212cc2fc9d284f9958c0a24e9, 0x1e52c1cc0c1c0de5402b51dc303d2f460a11009bd746824c9625cf69c2cc950bb2b4a81b868000d01e52c1cc0c1c0de5402b51dc303d2f471182844026f5d59cab2fccc53ecc1a115579621a00034005, 0x1e4631a0bc1840c1c0de5402b51dc303d393509b4e0731912f460a11035d274bf3e671958c0a24c71451557943404b5a7e5c34c5b000d00147918c68184d403070379500ad4770d1816c518c851000d0, 0x5fc4c01001000011035d5c57bb7c2b000794b00534040030703795026f5d0aca151dc303d184bc641cc631a138351391845bb310c278cc3ea7195c8f2a4c0a24513bd15004a65ed26a88010012c34005, 0x1035040100000c0d4e418c004b00c3d4610000c144da16c000d755144001004c531720d4350032b0d435000015344c00001538400000c2682b00004d980c00001564040035d0307026cde0042bbaeee, 0xa429003751bc97000401302f0bc007c1ef0bc2f000631c093258001cc8416c8eb30930000c45c8e00079030354cc8400079030514d073000790312e1c0004b00531c6e00079014d61a0000148e19000, 0x7b8b32cc001e4562d8003400f2c400040610ac641a06e970962689426c69298ab000179b0a60000c1a469000054b04a26c0034094250001004c0042f2b0cf1f950dd4970a49a268007560e268007c1ef, 0x54b00430cda0012c010d435800680f4350004b0040ec3b000942c4b6210731427613cbc314c7000178a8c500079011322f0000107913c4f000790305014000144ad2b4000d4bb2ec00010b32cc00, 0x1804f314f40000c1806000079011313d8000ac941a4c718c6116e583a4f19d8f40003b358da360eb8e0f100079144543ac0001479144d8360000ecd6368db14e373a4000d47914c53000350147935cdb, 0x4525821073b39150000c144b545000144aa440001449e42c004b00c0d50741c000152c0d4c8424004b0353e5050012c108420012c011053e000250b12d86926c101842b298b32ecad2a0c73d0bc3daab, 0xc1456c478004b0354390e00119479204911900040d892400001d85200011e0d0cf2b08347d20478000042f48120001d584520000401307e47c007c1ef0d03400323c93256051e00001d7d190010b, 0x29000030a5294000140c144e83a0000152c144c93240001116458006811645800031434a800030514ad2800035030df37c000147934527000790112d4940047920492eb490000315e490000d40c5a920, 0x4569380012e4c4b12f06b41d094152b4cc438dcda4565a1cceb9622b2d1360000c0d4b42d0004b03510c430000417933000041ac6b0012c47132000d070d31000044892e000042912b001f37b8a4, 0x7574153c00757405380005db65340041d094152b4b9312c5321acbc4d89a4e119040fd43ab5401394f115a014a968df1a073aad4c000d0a614a0012c014c04f0004b18b4e4004b00440100000043f4fd, 0x1141580007cd41504007c349578007c34856c001e559564007cf47564001e556558007cf46558004b1555540068345554004b1545500068344550000155354c007bb4354c0001552548007bb4254800, 0xc8007c0320c800130405956d00164bed6b00300bb8de5a400dd566bb9675a000130405c96700164ba96600040130025d964000790d53d4f4001e52f58c00a92a64ed62000791453b4ec0005e6658400, 0x4281201de517e378d875428007bc0701c007bc120480033d4e53d5254d54555565655b5791943a140c96e5bd0a3b170d290a000176dd7000040008ec3b0001010a428000be1d5bc000be235b80000832, 0xd29701123789c721de3a42800008771dc000be095c400590035bc002694d465603f50e4a12b41d24295614016258c10298ad2ed25424df49e99362764f5683a105a008e260d6368642b0cf59d6b5b6f7, 0x5bc005349a490cf5394f54953551555595956d5e4650e3f410580ac47d07425054acdf4a0a5299612ecad27064368d6401624956349e80a6498238d83a2764f5685a5674296bc3ae757c2925d6f5c4ec, 0x16eab4ed3ab3974000790d53a4e8000d4dd374002692749509414df4a12aa0299458d83250aaa6833690a0009a49d2a4252837e993a0c9416802391629470495074912b53258428da4c96f428003428e]
private def c_0_1 : List Nat := [0x4e97542d7696a76530da358b42eca64c9115dd0a000d0a41770012c0d511444004b0513e9760009a49c704951943907415603f6ab1a13ab391646e7f5d4000111b46c004390742505a9cda35a83b0cdd, 0x34cd300004014895e400010995d4007b9a026499001074165a42d1045115aa6585309426d362c5614d54c00079031354d4002690a45960b094c0011943907425050409a491251c10a5d12b580fdaad3b, 0x416a44ed3ab390b5da7695d7d5f898a017f0000521d7e000352a57d0017641533114439417c000514b045114005d8c9425055d579a3d7b001074154c4ad755e6a94a2a734c84a0ace16d4c000790140c, 0xa2ecc5f93c2113a962550aca52a2c7530005d8c942505114438f1820014c5ed763250742505a3ece21258296a75f09a5fd804e5815f0004250532576a2d8100005010e060000464fd269604ad0a43909, 0x644005f1895307336107424df4a0a54aa99961804ae9c63000006dc624001e4514f9880014c1cd074393b5ed7c0017b29658970b35ec00a9eab3f57b0010742505530c95d97b5f18226919429164391b, 0x425054d8da3594c269194017fa0cdf375745f0d321282b385b4d800439071cd3baad7c000d6369094143b10e375300041d094154c360735f1192509b10d823acb18f18842d8ca9d2b4d9914d80005e69, 0x212cc24c00144cc330004b192608004d9193d90e4289a5d10742505a0cddaacd324e8224c004d97441d09414d65309a4650a4010e3d97fa0cdf376ab34c93a094c001603f6a45fc0001479010d25d000, 0x374a8a02555f9920011924d1b269164d8f64390a4250537d2aa02c05f93c2a255630004d9193d90e4289a5d1094149337d2aa0d7f4e53ca009300136464f64390a2690741493580fd5fd825f2ab4e4cc, 0x7f4fc000d069d9500017651920009a5f13c24d16425054c91164993444003428c64c004b1026480063136464f64390a26907648a1954bb2b4a85f2ab9c4845f0004649346c9a459363d90e42909416c0, 0x7904d3f9fd038002501a12c3763d31095953385a280594fc5778c0e038007558e12c00250ac33d954c4ce1a8863f18f1601a12c57068007559015c0005ca06d85712dd112c007558f63c0078dd13f04b, 0x59d6b5a04d464f643884aacdd0ad1b2b05d0e85875059282d13f00013130280001311a16400592d9160001444d134007cd5713400014513bc37000514301a000942b0cf655313381a12c3763c6c039d2, 0x6311b33d4e53d5254d54555565655b578102b11f582b951d685a4fc8ce34110805c2e7d28293b171110004d911534bc269246316041d4cae54724d165f13c605755851464588429056480e06acc4f569, 0x2691942924438f624d754598c5f13c605116494d038bc585146441a622cc212ab112c23f04400051498fc001192697c4f10542493459116480e53136534bc6057549107585146441aa2c376210ab313d, 0x43110f82ccbb2b66741c004b05143c4400105425074d974530442509b13c432c6372f0b65d49348161228b4450fe8ac7610c00030511d876000d090cfe000050308a228003424524c005313641d05, 0x2689618c6116c2b4ecf64ea58b38d6438002386316cdf4a12ab58f4000101842b2509b2c4692d8f43e04241d0a180741407643961960bc1a40018c6116d2b5d6a79404f43800030351d074000178c10a, 0xb05604fc000d4064d80001451241300008e18c5b3796d5ad1a59d88136ccb093d51eee49800593024680005e7c444004b0b82e0001a49a3d0961842b972ab2a10f0006316d3b3d93a43ace5d50e00069, 0xbb181bfeed5715c0018361331604004d947b057c00043490610ac96960bc585324c5252386316d3f99d4c5f63c362cc4f6fc136bab59604fc000143523d4c000432386316d304423c36ecc622fc4daba, 0x2f125585324c526bdf0903844238ac33c6316c781df11be13f1d7004f5365f2ccb055c620a1583750a6ba60d100a98c8542d1e0000082d0b4007c02d0b40005e1a630007bc2a0a80005e1960c00522f6, 0x10c69269243e0610ac9696107040f6444bc585324c45b4946323acc622fc4d844b0560ae9102857c4fd1a49af70382957d83633110a82d8558e00164bc93f000430ac6926896184f89612441c103d911, 0xa2996000430ac6926896184f89612441c103d9112f125585324c526bdc0e5d0442386316ecc36188bf11a4d97cb053f28560ae91063ae763028642150b58e000d088990001ef0a028001836303263000, 0x344804d9e6d48d1e0001308d23400341c5678007bc1304c007bdf00340d0002f8319c0002f8219b0001786d99001f005014001f00b02c001f00781e00164342fbbaa2184c28660000140c38597000d0, 0x4c10b442846380010c69268962392433cac47cab0406116c2b3e0442e10796174494f6444bc585324c40e49af71e18e36d3dbf3006204d59ec25aca158147ae9965f53c65d980782c051e27419966d9c, 0x14514b0f23c800681f33c8f2000c03c8fb3290270e8d55cf20000c0143539ce7000353919f0000c1e52c014e4a3c8f35cc8958e4000042b8ae001ee2b8ae0006316cdd3fd9600051010ff3fc005e52b, 0x69067699e202409001f002409000435b51f66da6ab8b257103695a6000e747d9b670b23a9a5d28485c1a6000176e1a5000403a8ea0004c2c8b20000219c6700002155a4002388d46d55c00342a040800, 0xb0d343c8004390f1e175658692688e2e061258f43e12ba9d25b01240ac1041d112f0ae5e4cf5394f54953551555595956d5e2b0ab18c5bb30d86228fa119fbf11a39d3c3c96d40b09bdd474d93f55c77, 0x3421e348002d560284df5f684360c93a2c5a09252f06323a579c4b14f0db64cc300051224b5000044b005030792d4aa278903c9413d684224d230ec5961342240001005030792a89e2414150e8434ac5, 0xbb8dec01680a560284df5f6eb5e4c316c1aa0894038e73a0d365ccf2b0d2b0d1f25c20494bc3c9714d015504b223543504005929d50c0005dbb504007bc150540005e724d0000be043c8007bc2008000, 0x2c80010c2d0b21830c00504b559eee37b005a029580a137d7dbacc35d85b06a82038e734d97648d2b0d06494bc99d344141564deb4e40d95e147a143054000081650c007c016058000112c4190600167, 0x54953551555595956d5e3d10e43cf8110b841c784452b5d57963aa7659252f2c0024db4f68fa0d77bf0e85f5324092651c4dbdf005a0155acc32c8771d65093c6d024003a11f66d9c2c8ec6974a12170, 0x99d2b5e6822ac00324458d4990004326d75584b4452671a4c9116351e000144691a4000112c35099278fa99c690012c0e038000e9358f1b32ce49415000631845b0ac102ac6933d4e2b09a53d2423896, 0x2385b054614ad755e58e2baa7494bc1e19f360c995c7800009624f42591918c8e16c15490614f0381e07800078250b12d89b264ab5852b5e6a713cb23f8741da4f1e00039ce8a2cb2000432282b2d114, 0xa396c2c8000d4bf258004b00c145082380010c841ce5e1e00010c093e06e110b899e864ad7534ec3b1cf60ac000ac5b184630258946524238152589426cb11e258584bc0240002519250b1624f425863, 0x4140010c841cc70acab1400fa0005119866000431848e310ec99d2b5d579a08df4a2ba3d0000f8c4184da3583b8d8ec0012c0303e0f8000152c030c4310000d4f035000144b22fc00010d0031c348a91, 0x4ad604b80e43a625f8982bd0f464152d9333c4d4978db14e2b4986613ac2054001e44e138003424149800040f861d0f0000c2bcaf00043531085f68fae0d84f6ce438000d49d4200010ea74ae5899cb4, 0x3429661c0010cbc4e12b5812e96a674c588421324d17e261415b0005317da014100017995340000940538358ec41ac3465604b8103f4f8ad50e0012c0310140400024432f13849105368d640106b0d92, 0x3d98734c841ce8297916422cc054000254d26d19040b1b4d1b270ab44587000095349b464102c5243eac35d51b96ad34ed0e0000910cbc3e8154050e5b2c35d46b96a6736188531085f587aa13d05400, 0x1c40010cdf4a2ba4ae5a99cd853108a21a60007967d9f001a0cf59f0007965996001a0cf196000050d99300043054df4a12aad9004e6bab592b42267054000244349015534b126d064c5194b90e5d125, 0x40130ed3b400130c63180000821084007c0210840010002545510009a26d50dd4c16adac768c26b400341c76b0007c1ef08dab001d86a4c130400341c66a4005932a69c00144044751d000040d471, 0x5da1318001307a1e80034164934910009a099936599f543750a5ab544216b29e850c63b6b4088a2cf823001a008822000cfcd4226298d0db38cef4b365b6245f17cb5408d9d0880033d8a364566a0d9, 0x250b12d90a481a726d50dd4d9635da2ddab8b9a91e8e3674d9000d06a99d0004c2dcb7000175926f634006b5890409a250b12d90a481a726d50dd423761a938c911e8488ba473188c364001008c23000, 0x12800130e512400250b12d89b761a932c911e8488ba473188c12000099936599f250b12d89b635da2ddab8b9a91e99d0d892cf8470000505c260d847ce04a6d85668422125a36a8920d800624bb0409a, 0x4302415268941acb12f1a62acb662410543750a52b4b8fd4ce5a99cd81cd884eceb531085f4bb416c78e23ca2071474c40f8b84292069cd9a2c47121ab5442108daca7a0b3cc490e84a0840059252, 0x9185400100582b61e80010c156249a2506b2c4bc084da3c4233f52e3e0ec26c10af51e48135122ab4213ab384a000179b84800009b1528b0e8234c230000910c15268942c4bc1ada6086c321073ac821, 0x2d93d18c918d92e3a299305ab6b1da3085e000178b0910012837eb62952b36073960da3587a5409add49426d333ac602c6381585b4ba3639e99305ab6b1da3085e0005115056000041e4d04f85e15056, 0x2c4b6dd4290d891cf85c1f0a22acf22ac001004c2e8ab000400087c1f00005da324400006e2204001448118c002952837d2bad85eab4db21258368d61e9506249add4f84e89426d3318053970b18dcbb, 0x17262318a20c000543750a430828ba6b4415b8300004c104410002f834ba000436241047b0c268942c4b6543750d032c46183883049b31500b75e173ba43000001b80b7001f00c0300002664d9667c94, 0x1792b26d50dd4307609540cab5194298ab35aca32ea740c000131372e8001004c434ab001a94c532761ac768cb2540010d892686337d2826ebe47895250b12d810543756ad446b318c3945204ab0c03a, 0x2509b64cb11ad962f19f084da3b0f80ecf108d2b4b84a37d282946017aad8d8db2113d14ce94e8e8afa444225c47830695da51942c4778de70e2f73e8a41500043624a52113a9706426853250b14f4db, 0xa3e38420eb9786400043250b12d89b24d20352375d4d699cb4584c50f86000009055330ec4f6983008ec31cc300004f0ec942c49b5d421969880c0005d4d66442100043024155418926b75370de04026, 0x57c60000152509b2c4305e57436991969880c00010c942c4b6054301814c36e5e361883ac640c000342461900010c30250b12d89b054601d0645d4d608667478b4314600000910c150c06014c748d8e8, 0x10c090c09a49119055795d0da601a6968fa99d053613b531085f4b42ed01a2187a2cfc6209845ac76451ab0cb84c96d5fc0ebdd63180936642d24c005e4da85c930013f46410269240a2126302ab9f11, 0x958e5002fca10c14a0d4a0a8f39ce2000050d4ee3640010c09054304649a490932f588bf13b1ccd84c4c14d9753591b99d4c422884a0fcb1cc2000d0a44c1000094ec73040b1b4d1b2716f4448a2f400, 0x268d824c15084e24ae67402622bc984653b3e17f3f5601cefc4916dbdcac33d1f4f4f358e7fa053f271571dda419e367885f0f46d0358d751c2049713548d9e8670004c354d500079394f30000521cd1, 0x269245b6f724d19360d54c8d40868f530e736467388670012c27ce20004324c30269240540e305905d4d60b667664b43540024c302692446415360bd622fc3093235021a3d4c39cd919cc20004302430, 0xd52201b004980010c30269240557535a6785cb40b59935400024150c09a4916dbdc934641019ce2354e80dd6f4351b19c00342944340010c15bf030268b14c8d44f421b3925ac6cc4e4e200015bf030, 0x7bdf00601800164abd4500043374fcad9370013a210dba3e81259283f0f5498004b00c3d4f5002abb1cf53d400024150c09a492f724d310384d3556f39ce822997a3e844212b58199a64c3498d500004, 0x5b6f719cd52c65e4f70030d194e8db4c893040cf99d003e2622857e261260dd37a927f495632582352a801343d81e371d42300167598ac33d1f17c3d1b5456963406012194755c5e266c0d235c20f400, 0x4a04d4088d0000910c930c09a08c8a2bc5f9890008c0010c090c1199793a2116d19cd54c8930409a490234acae2ce62405002985f2e0e8a11283f2c708c0010e674ae8237d28ae85f000430543026924, 0x8c0010d6d19cd54c830269244641508d753591646e67968b4494f65850195ca14dec008c0010d6d19cd54c8930c09a4911905423531085f4b44768fa0cff3a12b5808d1eab65850108c004641026924, 0x580fd97a994e8dfb1cc1000430c09a5d4d645a674217db5aba58023000433082324c3026924056fc388675d4d64580899e5a4212504ecc7ad3d04c007bc08020000256f304e819c005b467354b108d88, 0x94e884499283f2c749800024d54e88438ac73f682a10e84980010d242952aad90140161ae92b388000253a210df376c73540010c0904cc224c3026924464154c44d08d6f39ce834d97a3e8442096, 0x5f68f476833fce85808db5ab64e41300043024c14c8b104cc205430269245b6f724d1933e5e36d3a4f70030d26258cd2e28f3a05f402622857e260af4de80236a437e820f6378d8750f40001035334cd, 0x1903d002ce9d975308003f1281cd3baacc1000433f128978231cd3b330f50f400054134682300043024304649a308135d4d64591b08e67969283f108494f6b1ecc210130004304c930c1192683d53108, 0x2fcb14c8bc4d5022984dbf03d1c0af9c4c1001894f43d1b8c10f40010c09624fc4a09a110b810a5e3053bb1cc10000c668c10009a250d44f5203d066624fc4a0b626c10af44d0f4c95d8c1309742f04f, 0x380000d54b49800024c1364e61e08e5d8c91cc8434d283f02b0411da092b2fe762c532350bc4d6fcaf44d3d40001404398e60011b334c3000091e08e5d8c91cc8434d283f02b0428646c96272ce5d282, 0x2a89e242812a4a9000d0030054b0351e41701090278aa224e0a10e12c91c03cc034487b08a9274f93c13e992fc568a9000790d52c016d6a3ca935cc8958a90000c010790152c0d517a0487380d1300e4, 0x754240900013164100170082f33cac7f47e6502957c9784c03810b96dc4682e381c83c834570c4340cf2600c001302f100021f95c0a497810b99dc161560b058004b03505d1c274f93c2642c80001489, 0x3d1c651182ca8f23cd7320e5992565a92d966ce4faf2cd29a48806c0ab6596f7c245433cac7f416d6572d6c035207b61513ca184ade63090252f81112d8f1a88568803000174709f6501b045e404400, 0x24b12f0fa1ad384c8104411400cb5638da600e69600c3110103eb64dcb837e86044004b08b03c004c10b44281030001440300c000140c1e4d00103549840130025912c05ca962c98278aa2428429089, 0xbd740940005e680cc003108e4c9104a1910684d24c2f0c4003429b0bc00024c4239755e58e17e825f52838825000434c8b14e0bc3e8110541a059344f5014010537d2a17aa809000baefc4e01600043, 0x491322c48e311010952b5802f5f6b6441286441a6204d0c25a46525040f63f17f4086e0940010c255812b4048e4c8b199c334f6593cd25032562602f000433108e491322c4250c6ba5f4df0cd3d4da59, 0x5e6840c40010d244c8b1584b42bc334f656965250bc0002524041324ad755e4b3090c923844a10a64a08aa082400043024b32b975639794ad244c823090250bebaa117d3a05f090004a04dae42f00043, 0x2b8315f4df15262156b9bf176136840bc004c0c9988550012037d36ae454000434c831490b1ae454584b42bc334f6a8959250c400025755e68239ce8a0e9c3504dbf054001244a0a538961325764ad75, 0x1c95c4f0293c9712308200044239322c4104e0bc1ac72b39001cd3b5ec7e000179847200132464102691803c6a000022085f00002118460014e53c55001764f1390e0990c40010d244c82f4ad755e58e, 0x164580013f33c5554953551555595956d5e464d9040ac47d76325328d6331185f5c2e7d28291a9713a85f0004326816350b14f5244c810238441a8a6294b41f91a5b709209635f256af5003f6b91a800, 0x44238844e97b1640010c090942f4f139491322c561294b4450af0ce674f4d4325769668b496711cd884696dc243133cac464f6112ab2a0dd3f4fc3fec1ae51b5f13f17c5d25c3a571d459ca0162d1, 0x8c8d08c004a0fc0ac841ccc11a0c30f49b268709c5822843d000431cc843d5759d8d61e1766494d038bc090330f43d001244c8b1090582f05f0541109000044ad0440010c1023844166592d0bb2985f, 0x36a5920800250b1620d82d97413cbc1906a00043250b13d25e325760c43d5d04f2f2380bcd60f400026764ad75b0c3d000094a03d08d3b3d93a9d92b5d6c308c00025283f02baaec7238c43d11b330cd, 0x4ce2b1380002443250b13d03d6206a208641aec34ad604ce59400f31383d000434ac942c4b6360eb159382144ea957d0ba2b138000d42e0b80034242214001a8942c588360b615864a9c3b1900010d79, 0x431c0845f5080f6a54e43d00043210731c2ccb050b5d97d9783d0012808d89465241983d210731c2712bcae31c23000942c4f40f4db4f4530581a0c0c9138565d04f9103d00009b0ea7358560012b, 0x2614122c0010c73210232d1282509b140b14d4b621589040bb428422988e3b030ac81a2f08964450000093d9744ad752ce82228d33125c224005f5080f560190d61ac585d48500009210d3b12825d064, 0x1c08b0f485040fc2ed604c40e1904d51d753591b4fc8daa2865d0f62f0371ba554693c5b6f723ee763028665900b43d0011a5b6f74fc2957d8323f110a82d6648f000d087c8f000179cc8d001082857e, 0x46d1643aa8a193d21485000352148500005342ebd54ee3be8ca2d0c21400025743da83b1d1b19000025743dac746ccca3c5000009324e80dc13a18cc0dc0010c0908cb45f5084a0d3210731409a46524, 0x238da9602d0000908d085f54c21560a01394592b5b524bdc8b2ecfc0403d2d128b1d3b1a13a52a86b384d311764d2584c89b368f803860665900b42d00043024fc0f4235f5085312819056b0c8e310d6, 0x15ac33111ba1ac71a02d000434912b58060a01634e518a95314f44d05885000179d460000093f03d08d7d4214c4a085582804582d5d0f6a3ec73302d000234217d53085582804592b0f4b40b4cc04e8f, 0x4cccb1e861a02d000942c4b61983d08cb44a0564ad3396085368d606a382340005e2d21400025283f0370f4230b58065c85b1e861a02d001085311b3328f21400024fc0f4232d17d4214c4a02d14085, 0x5f48f00016040f8401342857e261379feb536536a0050000fc040232d108531280b51a4784dbe1314c81a0dd50090d643d1d311020b400dd4de57ef70dc00024fc0f4234214c4a0371402d2688d238c4, 0x4c4111109913400239284784d142bd264004b05144850000432c4bc1ad324e0113e815068cc0593d3505024101414934a85e04400416c437c93000b10541a0593d4e0bc4c9345b0ae23c9000043966a8, 0x1fabb544992547e0004c524990004c4107e0007914852000c95d88ea3e5836864000430b4232ecfc0f57d4214c4a08b134161f9310392e648641590623aa84393d134002c4114f5761f87e000fc0404d, 0x368f83b23729874481a759c471f8996a5d8254ab32ebb9a99d27c62282530609eb3c47001649e4a00004c188620004c29c9f000094a1ab546bbb6099279e5b3c18264001000248c9e0004c3dc9900128, 0x22c474d0380e00005e2811c000243d08cb44214c4a02d1349a250b11acbcb0d2b1904a11c1a0b4000244d2682d2506b0f5282c4bcb0d334b92b2d89b540de08cbb3f0102d1085304a332c74ed3a14a5a, 0x5d0d6a3c2f000090b519250b11989b08d8922c3d5f5084a030068164f4384e11858c47b06575806ab0c210580010c09086fc405006452b5e454aea8339e824a0470002d464940c01a2c4b61989b08d89, 0x37c2e1e2c313831000160b4e9aa65a4ac2f0004305aad9797d0b40032576116888f02e08c000252808d4c420b40f42d464942c4160bc6b2f2c31912b058000b519624160c48e5d8c9250234214c2342f, 0xdd4520d8c6174a22545200375cf8972c091148005437526dada66401283a175da13400099936599f250b12d83667491cf85c249a9128002410111c0010eb21cd0524ca54ae580f4003424c0e0000257d, 0x429021084dad852900226ad42519a9de31138f79c3832220c617083088003424a17000dd429255ac510e3c38220cb3e28822003750a4942c4b61484a0c85dc38955105200214848320c800099936599f, 0x6ad42518a376378c45a5de438c38340d000dd42940cab5b838000351fc32000432506b2c4bc058230c4300682664d9667cb60e1204f6c44b84e4ccb4910da0f4c40f84754189dd4dc37829040bb398fd, 0x54189dd429040cc3f53b0cac72950a2ed073d05e0d26202e061283a175da02c00024de1cc0b50de2b354402c000080b02c007c00b02c00294de4cd2b099936599f26c342554428b3e8a434000de37375, 0xa12384cc0b00009208f40bc3d3ac3b0c636b107413822000942c4bc058230bcd83ac0b02c0010c1608c942c4bc1ac3108853b112e02c7a11c3d02c00024430c416250300689baf92014ead1cc742c4b6, 0xae97d37cdd1e06999c2bb0c890440010c9426cb11acbc02d08350230c0480680b000f4058450897936882210539604e2945608c0011576326848e13308800250b12f06b0580b530db39c82088c95d845, 0x8c2f4c82436900a112e580fdad40b000235d8c94c40e4b992a11065e45923c2f001753586b1653123d2e08c00041385d0f6494bc2c5314ba8446d16b2c15000430240b4649a05815045310392e64906, 0x145580e0004ed3ab3a7642032001602c51858d7fb093b0bc002397632416a12c55e4da0447329658044005d0da046c51cec3a9c6104400369745d85b96ac31cc110001602c9a46538040113257611015, 0x1c127aae8137ca52600fa64b22ecdb39cc26211a5b709bdc1911877691707434a0759c66c8c03c007c01d074004fd19271322b0cf7f4da648b15d8c98e06d0f03815c270658f12c860640005c2709c00, 0xa64595325903c002c4c902d2b03c9a114b64cc192151e03c00269334ac9b6257617e38368190012b4c8b1239763240b059245805836900088cf2b1191551f040443f55254d54555565655b5782f0c97f, 0x962a72940f0000f3597502c160449426c454ccb1160b66248517d1e0440010cd65d5763249a4656045859a065949d3c5f6a50440010d763240b058114ac0f251310389a4659249160142fc19d3636980, 0x1d0190000f5d08e5d8c902c16a1175358112c5321609a1144f2d88547961228b43fa2b1d01100009058c903d745da8402c944c40e26919649240411b142fc4da9c39cd9434110008e03d753581123c84, 0xbf0854f4eb0b411000163257603d74044190889a46560494443f4f6a91394f28103c000440f358192509a46560494443f51b3d982064000452b03d742380b2c5321609a115332d88547961228b43f84e, 0x5a41300009b1e7f1a02f0004303c1696a673614c5f69909c0010cf64940f05962609394013c25a675041d00043024104900f02c163e06e2e05899d0d5317d3a197a64190012b03c0b251330c0b1068b6, 0x3c164ac11268135811635a674217d506b64f0110012b03c1626919580fd0641349d3c588130004303c9a4ad19580fd0641d3e8104900b058274007a5897d37e622bc98181630bccc334135296b4d967, 0x440f05aba4001d98a8342016000432681103c1604cda35900066b62841d98a83420130014c426620740010c09464133e09a400d60440f5f4df3747898ac32841d0640010c1103c1699eba5f41300043, 0xae87337ec30640002d140580002d1004c0002d300440002d0b03c0002c0f044132509b0c0b106afc084d44f42d3ac6ab103102c000241103d1904d750597d37cdd1e02bb0c8904c0010c9a04cae5e575, 0x1947509dd494c180ade206000101210ac00b9d5c20027002409106d08400024dd37ce736686a091b074005f41a251193551b068001ac1a0680010cd65d4b14c93d0cc1a0000f0441310c09a117436aa9, 0x60770202c084d20a008000d0884210016959d6b5a00e6482167028020d26780a3b427020004b02709c006802709c00628fb329c409c007c00a02800342200840003c11025675ad6d47e350846f0e85d, 0xae97d0688f0209426c4f2c46b0ccb6480543143e0200004c110244303c195d4d6ae81a23d7437ccf2b09a4651f4911649410054243751b3d81d4c40eb1ec04d8d31cd475a568ac6cc59d3c5ad6dc26f7, 0x5d29c39cd943415000d65d4081648f0640004c0f044d65d41a23c191ac942691905415000435f4d65d40823819bf03314019000544d9324c4190001303c111ac942691905423060000584304c195d4d6, 0x559253419038b60949a0680047920bf018000084ac150000b0440f04c160208e0558ea117436ac596073020000208e5d4d6060154c819054000596147920bf0190001104c0905494269194901046c19, 0x60c50685026c9a58101ad8df5f4c42b0cf47d194c80e622a64947049d639656936c1d59e365ad6dbdc210782c051e26700d1259e074000556959d6b5a0d2084280840005e1c0840046cfd4eac707400, 0x4e41d0000803c13580185d1252f6c2a99390900005815960fa08c000580804c1510c183141a26c9a58119bf050406b65f41d08e595d1252f6b10740002c162b4102113a444230001604c1510c08026fc, 0x2b0cf47c18620254952758eb208c0c5a4db3111659e992fd6b5f56d086f70782c051e26700d1259e09c000201303d60a9ac24e425000160540804c0fbf0183141a26c50269195801d08d2509188a9ac2, 0x36d67a656b5f56d086f7078140fdd005000054160614d26c5026919090fa180240000805416bf0180753326919161950685009c243e860074000544302c1303c0902011bf01d4cc9a161950685003960, 0x32992614c36e5696525074000200b581394f00c06800020160541826d330641a0f8c5064000541d0509a26c3e06414000080544304413bf0246201d06160160946540e33c1a140254952758eb208d69]
private def c_0_2 : List Nat := [0x16812618b99005000054b01721cc0990050000804c435808e406b6074003429a064000204304c150501926919580584c53606ab61101d49ea55fd3a050000200b04413054430649a06814161314d960, 0x34007bc1c07000592d0074000580b2682664d9667d892b47ccfa2e0301900040008b9030000201502c1303c1110c144b9312c4bc1ad3258138068036001903188260b2456ce0753d5f405014004b017, 0x74000440f04d4c422880700002c1603c0810c150512e4c4b10149a2d933624ad3f410540de2f06b5f4df0ba592113a4f4d596096334c40f871941023ad1e69d67064c69440c0367a2e9e50741c08216, 0xb1f0c4284218c3413472500b75e17a1eee90042557426bfd810040049802d6426000250982500002d6c2600002d682500001b8401000d0a8823000080441310c0d015890512e4c4b12f0db16699ad9ad, 0x5a884c53200cd46249a08c102b4f83b11e29814000013680d00001358050000b10c0f054090580804c110512e4c4b14c8bc015506249a378103f4ad2d80d0725936c844e93d14c1da2023960964783e, 0x145f41d000090201102c0f004050341310c1436ce72fc03268f108aad0500002405034130440b020144b8180716000e995bd970500002c0105989268102b4f826cec2981c0000f0340504c1102c01, 0x2c050340300c000040f0140d0440802c1605043075506249a073750a4ad3e09426d333b02e47920060b18e02269d2e2d87618c190d8c66c40c9aa2e1047d695e1768812c02084e050e40c00164cd022, 0xc49023000180212e0880000d31060000441c4e811000110581808001970110001c004f8004000700b2b420000194641c000032501900009310180000934c11000030440d014080240f2fc090000c, 0x480702dea0080006c5a63c0b0000a079ec07c6c63c0a0000c0340b0142d01400144a90b40000d950ac0000cce0a000088050342500c265dc27000180513609800024e709400088050342300c0f19c0f, 0x20fd018000102308af701000008de010000440f0500d0942708818064280ac150140c008020012c0d40405c79498401300259148018f92758b262564b6784beeed6572d6f32ba87b61b284a40a84d98, 0x88265a407000010940607403098220840600009031970180000406031630040003c2209006000060700704c080040a588010000a03c500280000d920280000c0e00c000301a0200003008580070001c, 0xc236640100008004020a8010000608823be0020000201c2000c0101583004000140c26005000020242900800004265a0090000608c07c44080001c040070000208c220dc0600004018070b00400001, 0x40042205416]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2
private theorem chk_0 : checkSymLeaf 946323 428832 autsM_0 autsA_0 autsB_0 specs_0 [] 10 10 1023 63 1322 75 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 428832 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 1501984) = true := by decide
private def ptags_1 : List Nat := [0x5a4710005e27101801d38b1800f38b, 0x5aa710005e67100056671000526710, 0x526810005a4810005e2810005ec710, 0x5aa810005a8810005e681000566810, 0x526910005a4910005e2910005ec810, 0x5e8910005a8910005e691000566910, 0x5e931000569310005ec910005aa910, 0x5a4618005e2618005ed410005ab410, 0x5a861800568618005e661800566618, 0x5e2818005ec618005aa618005e8618, 0x568818005e681800566818005a4818, 0x5e2918005ec818005aa818005a8818, 0x568918005e691800526918005a4918, 0x569318005ec918005aa918005e8918, 0x5e2520005ed418005ab418005e9318, 0x5e8520005a852000566520005a4520, 0x5a4720005e2720005ec520005aa520, 0x5e8720005a8720005e672000526720, 0x5a4920005e2920005ec720005aa720, 0x568920005e69200056692000526920, 0x569320005ec920005aa920005e8920, 0x5e2628005ed420005ab420005e9320, 0x5e66280056662800526628005a4628, 0x5aa628005e8628005a862800568628, 0x526828005a4828005e2828005ec628, 0x5aa828005e8828005e682800566828, 0x5ab428005e932800569328005ec828, 0x526730005a4730005e2730005ed428, 0x5a873000568730005e673000566730, 0x569330005ec730005aa730005e8730, 0x5e9338005ed430005ab430005e9330, 0x5e934000569340005ed438005ab438, 0x5e934800569348005ed440005ab440, 0x990620108906201005ed448005ab448, 0xb9062010b1062010a9062010a106201, 0xb1462010a9462010a14620108946201, 0xb4462010ac462010a4462010b946201, 0xa9882010a188201099882010bd46201, 0xa44a20109c4a2010b9882010b188201, 0x9c4c2010bd4a2010b44a2010ac4a201, 0xbd4c2010b44c2010ac4c2010a44c201, 0xb4e22010aca22010a4a220109ca2201, 0xb4c83010bc883010a48830109c88301, 0xa1ca301099ca301091ca3010bd48301, 0xa48a3010b9ca3010b1ca3010a9ca301, 0xa44e3010bd4a3010b4ca3010bc8a301, 0xa48e30109c8e3010b44e3010ac4e301, 0x9ca23010bd4e3010b4ce3010bc8e301, 0xbd643010b4e23010aca23010a4a2301, 0xaa0c4010a20c40109a0c4010920c401, 0xa48c40109c8c4010ba0c4010b20c401, 0xa49040109c904010b4cc4010bc8c401, 0xbd644010bd504010b4d04010bc90401, 0xaa4e5010a24e50109a4e5010924e501, 0xbc8e5010a48e5010ba4e5010b24e501, 0xb4525010a4525010bd4e5010b4ce501, 0xb4d25010bc925010a49250109c92501, 0xaca25010a4a250109ca25010bd52501, 0x9a50601092506010bd645010b4e2501, 0xba506010b2506010aa506010a250601, 0xbd506010bc906010a49060109c90601, 0xbc926010a49260109c926010ac52601, 0xa4a260109ca26010bd526010b4d2601, 0x92507010bd646010b4e26010aca2601, 0xb2507010aa507010a25070109a50701, 0xbc907010a4907010b4507010ba50701, 0xa4927010a4527010bd507010b4d0701, 0xa4a270109ca27010b4d27010bc92701, 0x9c928010bd647010b4e27010aca2701, 0x9ca28010b4d28010bc928010a492801, 0xbd648010b4e28010aca28010a4a2801, 0xb4e29010aca29010a4a290109ca2901, 0x240000000c000000040bd64901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xcc000000bc000000a400000094, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5fc000005ec000005d4000005bc, 0x66c0000062c0000061c00000604, 0x79400000784000007740000067c, 0x8940000088c000007bc000007ac, 0x8d4000008bc000008a40000089c, 0x99c00000994000008fc000008ec, 0x9e4000009cc000009b4000009a4, 0xa2c00000a1c00000a14000009fc, 0xa5c00000a5400000a4400000a3c, 0xab400000aac00000a8400000a74, 0xadc00000ad400000ac400000abc, 0xb2400000b0c00000af400000aec, 0xbbc00000bb400000b4c00000b3c, 0xc0400000bec00000bd400000bc4, 0xc3400000c2c00000c1c00000c14, 0xcd400000ccc00000c5c00000c4c, 0xcfc00000cf400000ce400000cdc, 0xd4400000d2c00000d1400000d0c, 0xddc00000dd400000d6c00000d5c, 0xe0400000df400000dec00000de4, 0xe4c00000e3c00000e2400000e0c, 0xef400000eec00000e6400000e5c, 0xf1c00000f1400000f0400000efc, 0xf2c]
private def c_1_0 : List Nat := [0xcdd82b15ead576b75c01802c37eca00ed783c853eab52aa54c0600ab586fd94095b70b9d0182878436d00c008c4d07c14000182a0a0300586fd94258c0248c09002458ecce3f2391, 0xc56524599a55ff0403c200c018aca00e458ecccea9574beddaf977bd5e00600bf652754801c8a9399b3dc6d56cb752ae16f01803293abf5cb3767b500ed803005cafd9401daf0790, 0x4380006a5528014aa65386d4a0099ce6af73c5e5f3403ce00c01339cd5ee78bc664725930180c019499d5f198f0180c019401cce733aa555ee789bfe230587096180600c260c2400, 0x8f94c6162460693ca3544982d28914aa66b33701d95010747c00583132a660001a1e0d59b056abf5baed724400018d8a48a5686476a84906d4e0002110de99530000687438024487, 0x1b80eca8083a7200593646f2153c7c3e2f65488000343b2565239247ca4851b47915620ca794726914a255399d0f086da8f8015a1f1432a74004392c60ad9c8010e0391c919321, 0x593664549910029237908d8a41945524008c0d4846c5256d240003593653ca35448919488901d665899b2a0c0e14c624400465202d211b1495b480023272b32c4cd940e8a46c5348, 0x90439f3143412d3a8f655385c2a395358630a62ce9658a980102828e5480059102ca9e0001a1d4c3d6cac89820b3596c9222995e423629228329e540f036da4490c77124881e9400, 0x373faac00098c4988baa802a519a7c56a611aab64d291178a1862b8a0cd07218a002aa86aa8022d5414acaaa002c98c7ac9aa002431642a0a2b160021c07528ac662d1c4321020d9, 0x6c37958343691560450000d44989995166ac11560000343b66a519ab471e105081a13a8fa70ba9a7241b94b14b7f28a982161d5c010e7c9c8e40043844d2916d0bc50ba6190d3422, 0x21a75663c87000226948b78010e7c9c0e40043b6593528ca66ae84903e49645089a5229a178a044c3228010e034cb26ae849012df30e6cd4a331c65040d0723ca751ec717560e221, 0x81a0ea9d59ccec200a9466bc2f1430ebc008e32820680fa3d862eaf002ad57829d6b000a9464f2783844a1d5719af95e2f1d96a388e08079487000559e1570000d0ede8e3282068, 0x8ca648aed39560e0fe6713ec2336f32a1075b0801b30431d2800035352a9e996482ea5198a555b24576c08e4707f33ab04fb08cdbd1c65040d0754eace67140000ea519af37a38ca, 0x77c350d64004861a853f4321a001482d2161001f4fd139100006878a58ec35580551642964c7e448d9a5926b379b47c0087018f0a6da9090c6c529c2294619b200294d98254a0e3d, 0xb33b8a0c73da69941e332256635b30010e03259953a8fbc0aaeec3bb0c2eab399d980087219dc129ab28020f61b2002291f91592aaef83d52c31f0054a0f07004523f2280432a961, 0x74a747c660000d21228859626760428a05666d416ce837d1ecb0c774934b8666313400e48b99ace0043c8a049042481c91725d98ee094d59800870192e4502885ee267604261457a, 0x89820ec9824a889a660c391d2b6420cdaeb33396078ca0c001302c3fa00c8ee7a35d60503d8d468974a86030004c45da484271507cd77723cd62c4fa243c2c0000db5054046da462, 0x4e9a8cca66c85daeed0283c1909078014a4d6c84c2f00863b4160506424cc003b596264d001e0f4fe1a80180c1610e068008a47cb220a7c8ac818aac3618861600006874848a2165, 0x2d3a47b54648421d1c1405c00875280c5834a85464724928d5420f0b9647b5451b243a9d34471bc280780006e94f16c3a9d0b8010e03528d5422c1a48e49259dcf1fca02c86dd29e, 0x6512deae00c83c002859a46ca0707424cc005282c211c088a1225a0021d4a0307a88583491c924a172cba53c1d50a70b417002950e0307a88583491c924b3b9e542a2a30ea853879, 0xc764638f421e4aa90ac9e572c664827878b31d8dd12d92b9d9320d0029410136c99800c67613c2e005280d0e2c1a48e495092d46773c07a882efe5016436e94f285387b35968ccf0, 0xc2da42582c016a08130c86a42670000d0f3b4e26e786b372ccce005280c1e2c1a06c1a1f33161386b36ba41a0052acd226e03c4a1ea6330014a034386c5834783289617cc6341b99, 0x1a9468a833875e0ca25e631b99c76448792c9e572c139013d1033622cc708947100800001a1d4a0f160d01aa84b19de0ca2593e411d09834008701a95501d0f99cb0b3489b81368, 0x68000687528b01e401a3c1944bcc6367f99c76448792c9e572c671e2cd0096480de40d919a9936800044d76064d800b23d4ca5800a50996a08a60444d000001a1e773e9e99c0087, 0x4380f016d95606d968b519800a54380c1a0f160d247242019a4c6294602db2ac0db2d16a3100006e94f1ac3a9c33000b23d34b2480005280c1e2c1a034801b4007ccc582e271d26d, 0x622cd226b21a0150900dce40e3a0a8591ce5353754d225e20000a504b6564360986a42800021c06a591c924d2833566d15ab4d6eb95dafd82c56353449b2b2038d950130d484d600, 0x383389eca0f9d5666200378505a00294583431034b23daa25993522d4641a0001a1d4a620683c58809da7a78679fd028342a1d114d456cd182747068010e03528d24724934a0cc28, 0x4320000a509d24a7211b14914720029417523136427168aa18e00052a9a4507310014a0d078b068591ed512cc9a9464b51c3427cc4a604c20120052b26a5192d54c264576c0ab072, 0xa05068543a2514e000528d1b2b209a6c34a0052d8008725a1a3ca0000d242366207c50f04d8014a80380d14d22882f2ca4d6d2f43e3b52060348000294e0c97784ce4b25348a1b0c, 0x1a20098994db68866e053c00e2807425882e1b099dc800021c6eb34890c2d394d8013637502cd23390b200000343a94120d078b06870403656c13bae020d47bb606f746bbdeaf067, 0x49ad2c9e380010f2392498792899998d6005283c580938240d6a6912f0743b620240087018d13d239249a5066482a1b280892d86ec459a44d66b003680e910f8a1e0b60000d0ea8, 0x21869a921290b0000343cee78679fa34da9c0f0289643214159269078014a87018b0680f06824d73b4ecf0cf3fa05068543a25154d46a39c026d9a541080688e03400a5018b0680f, 0x9a023c2c3690938d40e9053a2c002150d214000006879dcf0ce8d9f83c58632034496436d1c000632d20a32400000d4a879dcf11aef6484c58306d48486526a0b000a54384d6691, 0x203785ec315b3caa546a0a801526834638572a840d0cf478b854ac150010e032c8351b3b91cf24870a849ea32995cb25b2e97cc2622c319010a2c0021e64d18410d0a005280ddec9, 0x77b2426808f101a9492094a421a4626860c3110e5fc922c0753e1d002950e0309a029c3c2b94db5212510c325289418e48a231f29aba6bd30d94b4fad83c88448e0800031d49a02a, 0x181c29eb2558ec4eaa65151a4a9158b000a509a000922861c000a56a0b192d902488302055af076300029454d977810931388d9458005284d0149590121922150014a0306964582a, 0x5d4860d909a022a1d0029416049141c600052a1c3a2c18365de0491062202021af17a3b160014a2c0e8342670502ca42191b1c9934f620ec4eaa78155a4a9158c0001d06b5058c9, 0x931ae508833121562f1b87de02c0000d0e43b444ad2b625920000343d3aa5196853458311a532966b42a208648894096c8616001b4b31ba20003468aac5085002022a2c002943a2c, 0x1a0047888251f88699881bc0200438b2472492c98d60a942200e663f2b10c168135e02d6a9004020052a59576118c5958001787de09600296c231a92022a8f0021c58291a48e4925, 0xb65583491c924a6b5e804000d5eaac5e1f652f400870e83576da5992e403327aa57a0043928fc434cc40debb002943a9006d8441524cb40ae566a2b0000343875209e54034588f, 0x44de075775fae6ec7e03dd604d780b5804020021c78bb443000003438752001562781a3491c924b2635ca110665daac6e280fbc17a006cbbc406f912f0743b622b0000343875209e, 0xd50311028d3252908dd194803c497a0043b5068ab918ee48aa92958a81f05349940e5c8010e030ea4002ac4f2a01abd1888100a34cc7980d429158932181b606e8ca40702d79, 0x5c0ecf80001a8d6c0001aa004004380c3aa84f2429c0156009823c4410e25063e01e9a911d8dd70b6a652c0200018083a9000ab13ca806b517231102f546994414a6721830de90c1, 0xe804b29951aa01a2c9dcf0f84221a20580001a35a80a20958389c449b4743b5b9f000030e804b29951aa01a2c3e351725218af642881bcce9106160010e3c4410e25063e01c9091, 0x4a01814a89305a50665c2cc0f3989018001f14329700043c9150004380e773c51b50144129158389d6c271120636af872385b81800872114c86da518010f234a00006943e0000687, 0x4cae520a66a1597a315aaa876a6003a900e3710dcd48c708597a004401898d571a993637892300ea6002954ca6001b082d426201c4b9000343a016a008b2b64c904a4d872924587c, 0x3d3fcf4005282c16007dbf1fa78530000cea5304ce08071b88346c462c86e0600294261300019d4a64822d72a60029804067522040ae5a9bc76275a268d86a03b754c0001019d4b6, 0x8935088a7002e40c807b9e932a646028f8a71bc846e000329826eb4002dee7a64d2554797b2e4348c050cd86b90001826eb05a01ee7a648a9c7211e949a8b90004df09a0d2a8007b, 0x599d40f026bb58c86400009328b4426c0e778926c00375c8080cca6683899014581d10a7002e40406403dc6ea70b3d8f0797f8dc00375c81900f73d26404a67c36a42753701ca510, 0x653341c4c32265163413311702f8d89400a5aa99000b901191b4070e0dc0ca637448ee9926350a45672b31124112a4156311280172020e0dc0ca6430594e9b26350accc449e44aec, 0x2c8a800e673ba0d46a000186ea64d23068640e84ce080711b5642a4789d922a000d14cb63e080c8004d16014251b800068d128000ca65c8dc4a0a1a1f06206000dd7202032984aff, 0xe84ce01a35202426b71064da8f590d8340001a4d1e00431aa4a8d3204c3c1a47c846a194a0d4000351250000350a3c009454234001d00ad8b286000186ea61525151253507402b6, 0xe761a00018541a530d426aa0f200b0f74d97c0c00010d838934d9b46a00150186a1a010706c934d9b4340001a71360001a792600011acb1331a1f1940e8dc605236000a86a06, 0x2505531122e81d3e15000182670402824219218f1c61d75bdc167a64900e4b20c8010e3c1e000260650484328038068d42a0e8d9d6f76d02cf4c9079c964430021c86360021e782a, 0x241ddfef0130a188120000f004c0021c964b0021c24120000ed0460001898576610c0015031e9324c29b686c4a8911996783cbfc80000101900a07bc85b4f83d1e4ea364cbd9ae52, 0x440c580361a1208d79b4900864cbb0c40087bb9300087bc10c0003ba9000012030f03202459f0a68d6d4997728241982a00030f032020a900869945a2062361a11b0b690912f044c, 0x6d12c6720090000c1253218d5251e234c8135038c0c000306404120d1a9262a1b28d328b2ca20da614dbfc36600a84800034e8540019030f02415600c458a0718480012030f03202, 0xe9c1a000183a6a1e3a8241977c104004570480006058c1b2688e0bdbc1900018d43c750486013778480006020c244186d9b0260052810080003366080b3446a385a6f30d7436, 0x34cce38317f040809447b0c421000018241d3506854ef058c033526cbaa3269164ce3831080b8808f150010f4c20000074b188010f4d160000c1d3508068ae469be4b0435865d42a, 0x80a8241d09b6608603402ddcc88d470b4116f30d342b113b18c4e088000c2a09075de0b18549b319083a8d11c2d55822de618cd34227c84000060e9a834ef05d4a322c183645412, 0x53012451026d95ff132c184106a7019dd2154c500b83e08b2e85440904400a5a18480087a084400060e8a820117504a080491061b66d080000c1d08ba8201218364c269650480006, 0x83feaef33c169bcf9178cd86080001820a63d04425040248a204db2bfd67130f89c10c30c0e426b00f1b13e040000d241300040175279048000608045b304309a416f3088000c10, 0x402c1e58020000c047782ea5191836420c5091e5e2111eba832688e169bc2b6182c0006023bc24797c82ea5191836420a622b3a0475ac2cc664faf0440006023bc17528c8c1b212, 0x118c95aaf1f044000405a4c200b000f0100f080000925322341e0003008da6905bc1943c25a6dbf200a02c00043c985fc99210201600020dc6a080001004020001820a6023bc60d9, 0xd0010f370c8010f360c00007350a80007340a0000c046ca401e0b4682a4d28332e1667e089ecdc9988111a8ab2b0a6a4d009000040b5981c38ca4103a050141859f4e53c1758c8e, 0xda913e782e85dae7d02c295e650b000f474101bd781d00011764a3d264340002019b2900782c24141a05452180cce034ca4d0bd66113f048000602365200b3d9b932b317b461044, 0x1e3406000202c5e3b0ea643c2931ba9686c11002a51c343a87ad16815c3c0003010040f05a41b2120d2cc5e3b0ea64ae890d8583e34478a45d1c090000c020d3689720420596633, 0x903c168b3e2343f2694199702824079e06325baa406c34211aef4851cc2c0002018240f05889167c4687e4d28332e0501a2b8782cf031a2496dc1c80e4044c713d532d964ac2c00, 0x470fc560002265162a15000bc24470a80002022cd22070d0716ead361051c994589046000d0da241a00010240b0b0bc76228e078d099751e8b216000a4c6b4751b04400020080c16, 0x2cc659a93c824000202cd49331d4822993d16416001eb40ae566a04400020302c1e120b2cd22070e068462a158e870be3f044f27b373e620446a12482d87520cc702a902c0089, 0x319a820ea3404882c83603c16826995d2e1b0e03114910b1f03ef02585e405b10a115ed702814006335040442d0b000080b4ca2c246a083a8d060773202c2da9088240063bb4a016, 0x895cac6a080780e2f48ab4383a1581400120598cd410751a082056395da607148bd6a0500010046a083a882d43603cf88d05498392815998513a598e00ebe3f111b607000100c02, 0xd870188240a7c14910fa59e84b0b80e405bc70cd5e3638c28140052d842400030100ad94802ea5197931dda6208b510a561026422000301126106c94576da08800040b09016a4c7, 0x48000c040481422121a24c1ed9480d8ee467fda44c4b622582c00030100a11090d1260f46c9a50660836520b859aad6ac43b8244cff0480008020301422121a24c1e104802d2ec7, 0x4c95c8ed49d11074bc008000c0a0284424d904804deae008000c040284424d92b264120137ab8160003010120508848689307a364d2833041b29005859b4b3288a04eed7fa04ed0a, 0x56080b2ae068001405021be44572b3501aae6d8807e9006800080a45a40844a5982c00010341014005303d0c6a0480002067781400060201526906c83c22121a2364d28330281601, 0x4583476277f89806134786c060005014080d4589dfe76132c4c093532340726334a0060002828020d3d2983eb8143fcaaf03b348965101bb71c7f1b4280600050100206029bc1a8b, 0x531d84cbf589dcfc60498424c919419822d207329e03625946160f000354c552a4e82200020280a020080d160d5309428100aacd22183b865ff38130d95aca2a039a40f000100a02, 0x180004010200cae0f4d3281d1b0e0354cb83e04c760e000280a0401958aed4220354c083bacdb8271ea401e0005014080d0183dfe7759840c29301800140502004040f4680d160d, 0x8080503820361c48a54202649a90c2070000c0a974489010000482c0e0700010040a01815169004231661c3ba5d947a039640e00028101a032b959a80f7fb281cad132400e3d, 0xd87134a4211813e020000408900080002044581c00060481c3e0600004087c0300004050381806010509c76080e86c38c74d29018761345e36b14798050ac783309ed2251122601, 0x60102009b601000080a0a3a008000405014de040001002052c8040002029e80800010040a5e0180004034b80800020301c0a01]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 480904 1501984 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 380 45 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1501984 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 711328) = true := by decide
private def ptags_2 : List Nat := [0x526710005a471000564710005e2710, 0x5aa71000568710005e6710005a6710, 0x5a481000564810005e2810005ea710, 0x568810005e6810005a681000526810, 0x564910005e2910005ea810005aa810, 0x5e6910005a691000526910005a4910, 0x5ab210005ea910005aa91000568910, 0x526618005a461800564618005e2618, 0x5aa61800568618005e6618005a6618, 0x5a481800564818005e2818005ea618, 0x568818005e6818005a681800526818, 0x564918005e2918005ea818005aa818, 0x5e6918005a691800526918005a4918, 0x5ab218005ea918005aa91800568918, 0x5a6520005a452000564520005e2520, 0x5ea520005aa52000568520005e6520, 0x526720005a472000564720005e2720, 0x5aa72000568720005e6720005a6720, 0x5a492000564920005e2920005ea720, 0x568920005e6920005a692000526920, 0x5e2628005ab220005ea920005aa920, 0x5e6628005a66280052662800564628, 0x5e2828005ea628005aa62800568628, 0x5a682800526828005a482800564828, 0x5ea828005aa82800568828005e6828, 0x5a473000564730005e2730005ab228, 0x568730005e6730005a673000526730, 0x5ab238005ab230005ea730005aa730, 0x910620108906201005ab248005ab240, 0xb1062010a9062010a10620109906201, 0x994620109146201089462010b906201, 0xb9462010b1462010a9462010a146201, 0xac462010a44620109c4620109446201, 0x99882010bd062010bc862010b446201, 0xb9882010b1882010a9882010a188201, 0xbd882010bd082010bc882010b448201, 0xb44a2010ac4a2010a44a20109c4a201, 0x944c2010bd8a2010bd0a2010bc8a201, 0xb44c2010ac4c2010a44c20109c4c201, 0xa4a220109ca22010bd8c2010bd0c201, 0xbda82010bd242010b5222010ace2201, 0xbd883010b5083010bc8830109c88301, 0xbc8a3010b9ca3010a9ca301099ca301, 0x9c8e3010b44e3010ac4e30109c4e301, 0xbd8e3010bd0e3010acce3010bc8e301, 0xbd243010b5223010ace230109ca2301, 0xb20c4010aa0c40109a0c4010bda8301, 0xbd8c4010bc8c40109c8c4010ba0c401, 0xbd244010bd904010acd040109c90401, 0xaa4e5010a24e50109a4e5010bda8401, 0xacce50109c8e5010ba4e5010b24e501, 0xbc925010a4925010ac525010a452501, 0xace25010a4a250109ca25010bd92501, 0x9a506010bda85010bd245010b522501, 0xacd06010ba506010aa506010a250601, 0xac526010a45260109c526010bd10601, 0xacd26010bc9260109c926010b452601, 0xa4a260109ca26010bd926010bd12601, 0xbda86010bd246010b5226010ace2601, 0xb2507010aa507010a25070109a50701, 0x9c907010b4507010a4507010ba50701, 0xbd907010bd107010b5107010acd0701, 0xbd127010b51270109c9270109c52701, 0xace27010a4a270109ca27010bd92701, 0xb4528010bda87010bd247010b522701, 0xbd928010bd128010acd280109c92801, 0xb5228010ace28010a4a280109ca2801, 0xa4a290109ca29010bda88010bd24801, 0xbda89010bd249010b5229010ace2901, 0x34000000240000000c00000004, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x5640000055400000334000001a4, 0x89c00000894000007740000056c, 0xbb400000994000008b4000008a4, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xd0c00000cfc00000ce400000cdc, 0xdec00000de400000dd4]
private def c_2_0 : List Nat := [0xc0b01b069e0010c0140c562d174f9ed70531d32126428c2c40c497f2c150665e83dda320c0ce292b001dcfc3a9180002139100245230504c00803c8e4140095cb272010504de201, 0x95800020f06c361cdd389781cef4a1ba305455cf800b811a1802a04f9ee78169e83c1b0d871c4bcef649c162dd374f0008600a813eb876c180c04162c557037b9c0c8c89e80228d9, 0x879297afa2a1095700333e8008600a813eed6c01808b18190cd40545cfc013c89cf4007225c506a193bcf0007b91a1802818ac5a2ea04fae2568a11cf27d3d0c0582f132622cf024, 0x90b0bb0d3d801f8ee04841df40000341f0d871c5b4ef9f024d8f79f00036199e44e78004300503155027cf6b891cac6b3d0c4fc1e0d86c39dcd9389781c0411a51769b7d12e5600, 0x95801deda78ac41e423841984775a3f49c240ba2e56003dae2780b7780812b143000240b0843416005c1ed0c014fa8103158b45e573c9f4fc30168a44c2e4c3c0ce800403ac9dec8, 0x1622a0e3a322b0980078aacc9400021a7d3f76cfc00168a44c2e4c459e066b0211dd14249f8000c0458c0ce13e0003c1b0d871c67800432e1b4ef959b9b60f83059ca23361f98e59, 0x6800098183dbb5b006022c60603219a916cf00219704c9e8d4ee7e91ab098002594d58ac002b18a522034158001f1419eac00219712b9e4fd9140033b42d148985c988b3c0cd6424, 0x6d3be233e63180fe94152d62b168b92a30bd2a1b9564c0006002ac3f24c6aee6c81046bb4d92ca6fa46a3400d01a8e914236c835dad80301157032d9a9d8ac002b0743a001de46ac, 0x192c006f064bf41c8d7aac8c6356418c000151071dac60783a1c292fad560928ac5a2e038c3e11b00209997acf00108ee8a119b8ceeb46800027b5c21898186783c1b3c86c38188d, 0x55c0d688d58360d2894d1105b066112c75053f33c6c2d0000c18f0678005a773f48cc8401f34d7a54168005a2c7c430c85c498b4000f073e160000c05dfa8d00005441c678602f14, 0x98e81479402909894318f4e6ba06980c30e26000ae584f1cc00d469194c6003ca00740a4a2447a882b9613c4c00454e63a001ec022d508710ca216800027b5c131441c318180ab1, 0xe0e94cb89224e4a4158aac06405a1dd14241196dd873000e826a65c2001493201dd14232dbadd86f16801707b16a00f2131d02a492520ac498030e2d126403ba2846242dbb02600, 0x5582d427303400926e451d000a103401fc7024c05146c33bace60005825de1b0c852260b000e826a63a071422d398e4f6ab03401fc7024c05146c3719dd62d0010472ab3d8002674, 0x341c61871ec00160bc52244a3a0000805818b4009f50870400009a99703a169314474922524a6320aac7aa53d960ae207604c00ba4403c1a60871ec002d511307413531d0727b, 0xe080143a262ac820639c00926e4513001225128038131d0e52493201dd141e2d965d64c00488263a401e4980a9249482204328d0e1c49900ee8a0f08cb6eb050005a7476b18f686, 0x39a013666803f8e04280b108e7300489442005019401c1d1ba00664d1e5087e8b45cb318492000122098e046b93c80244a2100280ca00e04cee8a1c1b973001199934730048944a0, 0x592e8424d001cc1522510800c4c5e83dda180bb9a28a00e04d0c0c67bc090a86287c704d5faea465765a1800ed7a10988c126a180122099dd141e3cbad000091288400a03131401c, 0x39af41eed0c05e28e650071008664935a2135fb8ca64b5436870643f134006f36afc9a5326800e60a912884006262f41eed0c05dcd1443134a63f62320a086003b6441354314704d, 0x34831123683500fc9316172180c000d8a0771b0024413543003e6d0013244a250070400a09818e6bd07bb430178a39900866480de84d0fae55032242c9ea27268009922510801406, 0x6c01606b43487dd80c0048944200503c9aab26280385362030fc641f42d245c060009b2251081400a098e172b40600c90f47a89c180000a880c0546ad206ab0e3c5fa0f0ab620b13, 0x4da48a848000309aab2648944a00e04d50c51c1f8b63e4da48a83600135564c91289401c1002826bd078317e5354314707e320fa16922e030012251080144c5e83c9a133683030ed, 0x899c86c0006028120781c08e048000301412084361c711b00244a2500709aab061dd14802d9e5269a2a030004d5593244a250070183629b1090933f151369a3c83000a250070b63e, 0x40f4000c052d1e21b7781ce10239800180a9102c12664fc000c6d00030152209848202786934000a9104d428a0f1e5d04855818dc6680130005b2a24c9000060286c487786c3314, 0x5d93016094fbbc0c1b0cbd60e0d260007a770602a44125d93016094f8181ef52680018ab2daa80f03811c098009104c704c26aec3c79741b556b43996ca8d430b087aa81e114fef5, 0x7c2dead803011562d81971286a49b007e4c003bc7b221b284180a6d83e16f50301156b37e1702c5049ab080c4260006c3d400f4000c1e9dc9a4c084361c711e8009a3d3b8301522, 0x768602ce58a44ce41718b68fe783c8fcfc4c000f5566d239cd88c529a00003d1b48874401ca4ce60081c08e06d004886ca1060280c0481c08e04d000f644365083014ef2614830bd, 0x910d9420c0504c993c18bb5b006022ae0673352f5806429914fcc113930000a910d9420c9e0f426180b4522617189fcf0531f939827e138c4003d910d9420c0504c984d401257a0f, 0x3810a02c4239cc003d298c499221b284180a030109aab16c0dde7328b10a1147731c300d1f361266a2a2709a00264886ca10602a783176b600c04558b6065835270a8634a0c4003d, 0x3c22c3e1f000a062737a8fc003d910d9420c0504c1e0d86c38500e3c0a000311ec886ca106028264d39bd41e0d86c38500e3f8fcc0cc1e800983d1b4890049371cd36663980200fe, 0x2e9b04f1b000824680ae8d2310004c74280004d44a00e07c012c0604c000a8cc9a72260e8bdb60c00488140a0004c140c1b28498311e8a07e06022ac5b030fa2cd4e76e1201400, 0x818f51e44612e88e2234bbd341d3d2d87e37650f400541ca307e000542c18a210016063a1e9a5129a22075847a238e5deca290f400d81b05dfa3d00015189d18c0cd2d81b05dfa31, 0x340d1b066c1a5129a22308a03d728dd0852132f46200050883a7a5b1506eca1e800150b06289401c100e8623d35b71746e12919deaa3ba3ca03e2231c62000542c183a510806205, 0x29a91648000e93ea11024004ef0a0662710250f80007011b5fe4101000023e4fa8416447781cda01000503619899100006020b6068b3536030167e0f8000a8583144a0100143831, 0x20145b01209340004260145a6b6c0582efb26001208b1b1acd503260001404060e8904c16bc59490130e4f448001ad74d82305921140b930000a060e918db131e8b8ca2091a02ba, 0x28620185830880481914d44c610dca2e626000143100c2c184535308a2e60d94908bd13130009f509108800368100ea124002160c1d0047c0424131183626a2cd503809040200, 0x88574d827115fac9818d078043e084000a85830624877930e7030227d42200c8507b13880bd048510884006a1e8800a7300279383d1e802160c18921de44260105a3d81a70d44c, 0x262e9b04e22859f60100018086b46134829e809a89800108c4030b060e93ea1058f4d68c2300984ef2894833141e8001421858313e315082db8ba4c9191825371983aae1e8001431, 0x770581805108c5189e20919fe70343bdc4be0c90c96783ba28480c0002874660ec78f51a8dc7638310039d38e937884003a80bd8820e46199ce9c749bc1800858307431008847a04, 0x450e8001314018186b262313aa2209a40b010600014060083144a00283838f00b8561ee21d0c5d225371bceeef5e1441800050e91841253cdb62615abd08b51c0e8003a03004080d, 0x9830023a510101a4881bdddcef078ac3273460847a2696cd1e52f9acce604a9932a62614a18c740009a1508b51c0f40028098145a0e582813af0460702e158792994394924c8059, 0x372300a0009828020c1d0100a2d07281e0f80e0548683420948cda0200014371ac4c8c000504c4c1d9449c860009828740c00a88080d2440deeee7783c5619398f4421d020001428, 0x98104004000a01474768ac1a0e87010000a1404c02044fa8440a20291032141f44e204a460305e0100028262041214562a11221324518be01800098a00820512853eda77920040b, 0x101d1da0e06c38080009a7042942b98c2a00052d96a251c3696e30230300013050a04404108143a313d468731b654706c4a1a47454f987c463e729041242040004c1421428740a00, 0x1b000261510004aeea2b34cca930e0d91c3b5e038bcf57a0e86c002119d763a004993036000a0260a8b45e3015753a0de9b6d06434df8a0bc34000504c5001020322d170e90e3015, 0x1f0c0001e1c2eca63e899486ea81f000a035538f800da7799c76002d9552a1a000a015168b87630150d0d9cee904164aad304000141312a4d5407041ba0608000280222548d8acd5, 0x1d8002620070361c30000a0141300820f40c110c0623f650d1dac6158e854851003810008730c1a5f4435c783a00028260810b9dd22542071028e0d2a860073740860001d8e95430, 0x1a0361f114fa8428050004c140102020767a060887821028c4a8ca1a3b58c2b150e80800050f1da2b180f00013050802c171a45078001402827168b87487180a88060ed0b05c3114, 0x4c08bd6d805646d03a84ee0d29375b46c05800142809898c32d9a4ba6a2f9b32a6e0820a301e9f5082c10001404e4b38920200013428156cb51c01400280504c562a6daf61c4a, 0x14028080515b6d7a4a1a0ea1f113914a24770c8140013140100a0154821b6bd254ea7641058e87c4f3f9d4c00d87014000a5eb6c743727b68ea240c2787c0014029b6bd250de223a, 0xb0ce280b00028501300815daf58581016db131ea34851cc6d951c209263a025dc78489c010005013422d804334fc502c020002802ed7a8d09ec23a924a41836b693c6c37bac1600, 0x81004201e2a40aed1803cf608462d95a41651286f11010002628101d02e164645030050002826040081616f57680918bd131e8b80b01000260a058d0308205800268565025423d, 0x129f84800050ac860c05800501301289401c0081010f16d8c4829b801b81000098a0140251280380410005da0e630acc2966517c830c5689810001402895111b948ee040004c500a, 0x50a002ed01288400e0403e1cc62f9f45292064583b178c02c00131402804a210005da0e63021180b87090be963ea487e5814b78182f04000260a510801ca00e439e25f18a59365b, 0x250d09e1854a7416565d03a082641ad86e236d0a400130502004a210005b63427861529d05959740e2fc384800098a12c921c82c001301289401c10005da080782db6bd020200013, 0x4009060c19090000a098a004a2100202e01120a6280385898f4832e0c994ad2080c0013050a052240128840080ba80020e15bc1520330bf994410180050130509004a2100202e01, 0xc23019160e8be2e9a4db86306f1b39c1800050a0260801289401c1000c02340c03017160ec5d349b8c165260300028260251080101750070031412074869b78c20dc0e7a8040013, 0x49964060000828261217285087e07898c9093897618d631008000a0980944a0100701017018322801462f41f0b1320d08321aad5b41e11bac0200050a026030128840080ba803834, 0x98a006311fb280c0009809e23101820120e031ad320300004100c5aac870275bc34580e0002826221087078a006000260a4da104a08000a026318b45e30151001876a04d248389b, 0x112c8060037955d4d62c83000010e045470e080200013019e80c0806018001305024440e06085d2e70e095461a550b4dc0c0004c1499410881c00008296ab61c09c5cb7868b01200, 0x1c9c0c9b74888124317ca252e09506c2a0803000141312818fcaa371b40e6c4d018005b03018000c74165acd732818000a098a006068b074871778c602a084da4c4a6e2d831ce6b, 0x18183a09110d1b02b043904a840607060a0018001413008183a091100c68087209508d815a890a101543818000504c02060e82444031a36056374206c10a242840550e04000260a, 0x5008943487c44e4148928c32020000c0c2805009b64a1a06e220200006190a38838000187434e20c0001c100700018506d04104100080bfce0080000c0c06002317a02030001413, 0x826a1080001c01050b81e00011dcfc0c070000e0103100c4d66b9941800008282602060385c264201c001f010080006140280210038305caa320384c095700882ca010000c28, 0x20d0133b2093c300d02921749e5495c0e00030401c0a01804043705b2010040c274ec6c23a2802000701c022c00800020701040060614010304a31030168a0b0159a9e1c969ae0b, 0x780406db008000410050380c280192808181b82d9c39008140e970080004061403814100384c063705b20953a]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 946323 711328 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 290 36 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 711328 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 1820592) = true := by decide
private def ptags_3 : List Nat := [0x5e47100056471000524710005e2710, 0x5e2810005ec710005e671000566710, 0x5e681000566810005e481000564810, 0x524910005e2910005ec810005aa810, 0x5eb21000569210005ec910005e4910, 0x5a2618005ed510005eb31000569310, 0x5e46180056461800524618005e2618, 0x5aa618005e66180056661800526618, 0x5e481800524818005e2818005a2818, 0x5ec818005aa818005e681800526818, 0x5e491800564918005e2918005a2918, 0x5aa918005e69180056691800526918, 0x5eb21800569218005ed118005ec918, 0x5a2520005ed518005eb31800569318, 0x5e45200056452000524520005e2520, 0x5aa520005e65200056652000526520, 0x5e472000564720005e2720005a2720, 0x5e2920005a2920005aa720005e6720, 0x5aa920005e6920005e492000564920, 0x569320005eb22000569220005ed120, 0x524628005e2628005a2628005eb320, 0x56662800526628005e462800564628, 0x5a2828005aa62800568628005e6628, 0x526828005e482800564828005e2828, 0x5ed128005aa828005e682800566828, 0x5eb32800569328005eb22800569228, 0x5e4730005e2730005a2730005ed528, 0x568730005e67300056673000526730, 0x5eb23000569230005ed130005aa730, 0x5ed138005ed530005eb33000569330, 0x5ed538005eb33800569338005eb238, 0x5ed540005eb340005eb240005ed140, 0x569348005eb24800569248005ed148, 0x910620108906201005ed548005eb348, 0xb1062010a9062010a10620109906201, 0x994620109146201089462010b906201, 0xb9462010b1462010a9462010a146201, 0xac462010a44620109c4620109446201, 0xb1882010a9882010998820109188201, 0x9c4a2010944a2010bd082010b988201, 0xb4ca2010b48a2010ac4a2010a44a201, 0x9c4c2010944c2010bd0a2010b50a201, 0xb50c2010b4cc2010ac4c2010a44c201, 0xb4883010b4e420109ca22010bd0c201, 0x99ca301091ca3010bd083010b4c8301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0x9c4e3010bd0a3010b50a3010b48a301, 0x9ca23010b4ce3010b48e3010ac4e301, 0xaa0c40109a0c4010920c4010b4e4301, 0xb4cc4010b48c4010ba0c4010b20c401, 0xbd104010b4d04010b49040109c90401, 0xaa4e50109a4e5010924e5010b4e4401, 0xb4ce5010b48e5010ba4e5010b24e501, 0x9c52501094525010bd0e5010b50e501, 0xb5125010b4d25010b49250109c92501, 0x92506010b4e450109ca25010bd12501, 0xba506010b2506010aa5060109a50601, 0x94526010b5106010b4d06010b490601, 0xb5126010b4d26010b49260109c52601, 0x8a507010b4e460109ca26010bd12601, 0xba507010aa5070109a5070109250701, 0xb4907010ac5070109c5070109450701, 0xac5270109c527010bd107010b4d0701, 0x94528010b4e470109ca27010b4d2701, 0xb4e480109ca28010b4928010ac52801, 0xc000000040b4e490109ca2901, 0x5c000000440000003400000024, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x334000001d4000001cc000001b4, 0x5740000056c0000056400000554, 0x894000007740000059c00000594, 0x9ac000009a4000009940000089c, 0xacc00000ac400000abc00000ab4, 0xb1400000af400000aec00000adc, 0xcd400000bb400000b3400000b2c, 0xcfc00000cf400000ce400000cdc, 0xdd400000d0c]
private def c_3_0 : List Nat := [0x91c29dd280e1b24ebe3c2f8001f17a04322a74a04001f17b846d104c255030675a0ce47754388168100472208e88c4a271482ba459164ac6237198d25401158bc5a2c0083c710f1c, 0x5504d4ca92bad120de029956ca7001d0ecee8d00180c119464011c4a07d02d25f4411d118944e29178a9ae2e004a07d02d25f4406c98772a0386c0aacd4ca92a45c011c844243232, 0xac512ea60688ddc0d001c832ef6007046008c870ec6d549ca2aac35b4858e07508d0ce7710341a008c870aeb4379b5a42c7009046fa3680238948bc64681c84424330a91bba34a7, 0x82a1496cd44ac49e31190dd78c02122c2aad530a0ae60618a0000b0ab89e6ad531c0c0fa300005024810a0004a162c18032368020e871180238948bc64383453c411d11892593113, 0x4e9345036301205f057d92858cd442c0a2311922dfa1356a5c3ae9759a846001b349c842133d9fc223caf4c0004ea50462869390851f94af23d2a114ae5d2d14001689d26a50906d, 0x4e93529190d0c96231691088b2611868002a1612e0a310047129191a0353a4d882392c98118540aad4ba997ab60d0a0b465338b090d96fba10a5271314c61a000e484d2140012823, 0x4ac14942c4404d5a970e834011c88239a4283daf44c008e0d89a32122c062d272180844413088f6b381bdd6c5e120005e2a254146200123905e2a16414480013088490312002380d, 0x9ab542156f0fcaecd61989c8482535c2a008e0e63a1350934785466b087e5f7212096d80a8023a1a3328826155704c011d6f27cd01351068011c4a0353a1a1b0922098118985e48, 0x468c82a561d3ba1e1f60868008d4e86416008e0541a3926c7416de2b19878c263a6544cd049dca2c404802380d1cc749a152c9a07e9a6430d44cd3b82c9ec405802380d4e8e49b1d, 0xa834165391c69546404a35be59343b8391959a3c6c035b00c0009468541b1d4702c65249288834de2caf9dcf40e205820b004723b1e8fa38120b92496110985c321b0e0684d3ca1, 0x68000a5391c69540b000163aa20480006140b05d5e050049a673a02804020001804020000821e8010000c1e05000342a094682ca7238d2a80656333b83e598cad1203402ad80600, 0x17329b64c01000784e59050011c0a0e974b5100098af87a90404008e00d84ca3984c8e1280c01da820a00238d171904e2f70980238914b8ea6aca23cada3292083c011c592287213, 0x6204d8acb100f5740d00470264780bc060415b84c000547a64369b7114056cd6d1301e000280e386649024c83905b18ba5f99cd25d0396988fe0c5724148361a8381a0f0126dc414, 0x35ca6544768b8c0e2149820011c04008720b6300800050147544de340080003028081a5d04289bc68040000b3306990d2a2068000a030137cd0624940cfc0a51a3c1c34198341e4e, 0x299cb00f458f99ac8279dd8c0f000081637102ed8a331a885800f004709ac606834000506c69540d0001638020444624988982c6f145c454d60d002e5743305800051c019c832b8, 0x711259c437b9ada41242c181e0002c701a382e314a45b5503400050100cce0d07a6c263e6693d8c724e31428980c88570b70383400020182c6e275c3880e3068850000591aa82600, 0x959ae5214004700a672c054eee4631226a98058802c0001a7190ef3a3918c1225bac2a008e00c700f2c16dde9c641d1c8c60912dd60f004700a02018e136131f1499a9c6293cc6c6, 0x7802386706cd25d2d078509ac60b83400050bc6954170001638020b44624988982e28378aae0d6170000833355c4acd7290b0000a023385936131f3349ec6392718a144c0666ab8, 0x20cd1e260000c080400009762600009702400470822300015301f004708e1d00369c6dc0728d4a100d000060e0700100170b800c27e8205c011c028e01e522daa8280001a718a0e, 0x2c0ac340005411ca7f060acb09a558f8242c1706c08b30d80004d2170000a8b1600006120900050e2260ac00054d8a000030603000030502801341309801357807c460b698dc4826, 0x470700d0003428170d03c1628710f99a49673690c2e022b9460c0732c16000b99c340b15b89b4dc4106800672c02c583e61a68180b0002c400b0019c341d131f436ae06411cc7e, 0x696c2a7562bb0ec5c31b918c3180a1104d919002384818800280d1884cb71a4e390241200034a49c62848b82e724d25c6b0d4542c1b88c484c3100472262600472281b004725a1a, 0x5994642e422099f068281824a403adc60290f84800030381c00030301800026e8c8000b6f83428121904ca4c52e18e692e71068662e721ac2d1588c4836260580106856c8cc00df, 0x42c1870000802c2833712190adb1a800bc29198004a51668b4011c26894000b140ec2665170c824e22f30852e4359b1e2fe031bd5c904d040a05148b304a2d70840007f404105200, 0x8b184a1577148e2d46a9e82a0061380941c00040ecef08800ee7209840000b1404c7610168d58c38711798403018000624408723203001acd8f17f00c0cae018000611018010c83, 0x180016032a84404e4170482833799ecf8d401000060b328e02a1419bcc387b3d008040001358040067ad1a82f3e09038001c154226563094385e79854dccf5a12c3ccd160ec2a00, 0x669005a1332ca673150906c4c14950766cdc9a0218c177121105060400223120a002381209002713709000040b2c155deee0894806b7499c4d407170e1f8f31885d8c0300080301f, 0x950626ce39a084240001b456e4c1bb40487b3cbfc2a0001b456e301bb40487b3cbfc16001b0d232080001524030002c0403140ec7ccd2002046d115984bcc9010000628058ec043e, 0xebc255189905258260d06e5f16984c4240001854e27c718901c37498540003680e05c0749881c6273ebdc2a003a04422000080850130a91846d094ce62a3826048362e1301c2893, 0x63170621878070011c2106000010100c10240901cf6797f854000105834040346270a4200984800010100c102405848f0074627040138a86036141302c00011284822c60108e5215, 0x28000aaa540780a000082c1a0201858222007b15c8c62e09c70318083c000105834040304090265207b14b8279a4b9c41a1c3902c6b0a4544c1b0b000020b0680806081203d8ae4, 0x100c1024058340a1008b14265c35cba531578068372b130500400008082ad01c00c10240901dc80e028195c0a023e00a00008480415680e1c80e05870a40f0182048077cafc1805, 0x8d00c000305c89c8c61880c000504064d624058000401470200003010064203000140608018023920040000a18120205807038005a4f03800060502802391f0280004018f00c0001, 0x3cab93ef306195e432420040003030180006038180008030e1e67b120885501030000401048b8f6065728014043385de23279a080c000102412000181c16003f0a40e000380d8c13, 0x802058060201000047001000081003110080002040045404000045c01000044802000040a780080002067f80400030402c0238799e44822154040200010041603048185c04]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 946323 1820592 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 202 36 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1820592 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,3,5,4,6],[0,1,2,3,5,6,4],[0,1,2,3,6,4,5],[0,1,2,3,6,5,4],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5],[0,2,1,3,5,4,6],[0,2,1,3,5,6,4],[0,2,1,3,6,4,5],[0,2,1,3,6,5,4]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 507888) = true := by decide
private def ptags_4 : List Nat := [0x5e4d50005a4d50005a2d500003b04b, 0x568d50005e6d50005a6d5000566d50, 0x5e2f50005a2f50005e8d50005a8d50, 0x5a6f5000566f50005e4f50005a4f50, 0x5a925000569250005e8f50005e6f50, 0x5a2e5800562e58005e9350005e9250, 0x5e4e58005a4e5800564e58005e2e58, 0x5a8e5800568e58005e6e58005a6e58, 0x5a5058005e3058005a3058005e8e58, 0x569258005a9058005a7058005e5058, 0x5a935800569358005e9258005a9258, 0x564f60005e2f60005a2f60005e9358, 0x5a6f6000566f60005e4f60005a4f60, 0x5a506000565060005a3060005e8f60, 0x569260005a706000567060005e5060, 0x5a936000569360005e9260005a9260, 0x5a4e68005a2e6800562e68005e9360, 0x569268005e5068005a5068005a6e68, 0x5a936800569368005e9268005a9268, 0x5e4f70005a4f7000562f70005e9368, 0x569270005a8f70005e6f70005a6f70, 0x5a937000569370005e9270005a9270, 0x5e9278005a927800569278005e9370, 0x569280005e9378005a937800569378, 0x5a938000569380005e9280005a9280, 0x590820005108200041082005e9380, 0x4a10200042102000658820004c082, 0x53902000621020005a10200052102, 0x532020004b202000432020004c102, 0x53b0200065a02000632020005b202, 0x6e5820004c38200065b020004c302, 0x6190a0005990a0005190a0004990a, 0x4298a0006590a0004c10a0006990a, 0x6298a0005a98a0005298a0004a98a, 0x4c28a0006d98a0004c18a0006a98a, 0x6e58a0004c38a0006e28a00065a8a, 0x4c2120006e1920004c19200053992, 0x6e5920004c3920006e2120006da12, 0x6e29a0006da9a0004c29a00053a9a, 0x6e3220004c3220006e59a0004c39a, 0x53b2a00043b2a0006e5a20004c3a2, 0x6e32a0006db2a00065b2a0004c32a, 0xff40006e5b20006e5aa0004c3aa, 0x102c000010240000101400000ffc, 0x110c000011040000105400001044, 0x114400001134000011240000111c, 0x122c00001224000012140000114c, 0x1464000014540000143c00001434, 0x166c000016640000165c00001654, 0x168c000016840000167c00001674, 0x1ba40000169c00001694]
private def c_4_0 : List Nat := [0xc216ba6a29663c6d20766f773854723d003e3c3d983c006abbbc6a00c1c39000905656005554a29000c169690029282a9028002d2bbd002c2b902b00b3bd7cb3, 0xb5b621b7a254723839a84b00b31110aa5d0f2058558e88a12d4a06437d99334e6e4a0048494a4a002a2d8a4a004d4c4b9e49004a49489e48002a298e3e00b390, 0xaa5db4c2664b4c2cb58f21a296575472a1394ea82722a42700b34a1110aa8e802d2106a27d1f33834c00b390113d10aa0fb4c24b8e882d2106a27d1f33684b00, 0x1000b3bd28692711c62c10aa0f336e681f0f00b33916106d10001034ba6a6f2010003f404198390082c72c00b33d90c21611103e66273c6d2700b3903d4a1110, 0xb56b661c251ba02500b34911b406b5271100277e3c3929270071cb29002a2d69270049118c84bd467e763c3944459411004929247e763c391b459411005c5aaa, 0x1c009c2a352c00b7b893b92a00b3ba29167a76601d7494551d00b33c39291697246166049c350c9378362500119a854846bd7e3c392576441d941100b346b403, 0xb32d0a3c3929079204ca66c9c50400b3677e0a0a00b3c4c669072d8a7d04c8662d00ca8a2d00b311a99a8548bd7e3c39251db4b5b62c4704a86b66351c1b96b7, 0x111c492d01c1c20712bd7e3c392f2cb6b41d24258401008189352f008cc41200b30c127b079e0501b4b5b62c2a702f0100b3499c072790042b2d00892b2d2b00, 0x8904250048499a1d00646563ab0300b3a9011188031d4906277b8e0c0100b39a854846bd7e3c396b29161c74561d006260ab1c00c103069a0300ba6a1100b3a9, 0x945957a21200015b5e03a5041000611c040010010100015f5daa0100b3a901a5031d2716745672c212bd7e043c392f941e5857a20100b3c1907b270c2527002b, 0x12726b8121951c37bf75be1c00c0951c00320e6b1200b3bd28690f8507899c2106a2ba6a20100001100100b35e5ba91d271610741267bd8c281000393c015356, 0x690f85078c56122a810e6b721c30378da6b62038b46f1e00687f050500b31cbd28690f85078c56100e126b8121a29520308d1000b3bd28690f85078c561f100e, 0x6b813121960e00110d066b80310600b301bd286916740f850749568f1c1057a1051eaa9c4e0627a4ba6a221000b3160674ba6a765620457e3c39942700b3bd28, 0x42991c0d0b726b783723a70d0001b3bd286916740f854999103d6f1c2e911c00393cc4821c0001304e6ba40d22761200b3bd28691674560f858c100620070e12, 0x3c398203000403569f060300585957a20600b3bd28691674560f858c071006200e890d2105a21f0500b301bd286916740f8507892110498c568f20a257a1129b, 0x130010ac12000e0f7b1000070f0f001413157c0f0007b3160e0005049d0d00060367070004053c3992060001480500014904000301860100b3bd28691605036d, 0x117429e8b877f02301d0a009dacad02aeba6aafb01819b1a2761742226887b25d33a4926130a302000e90060006030a0300130daf1300131012ae13001012ad, 0xf0d13100a6b661b4311880b4f51a90b00120d1303010a0ca21843888014311d0a009e42a218518814001213060310b31925810c5232a90c00120d1303041005, 0x30d1213060a6b0b021d04099e42a21950250200060e0f0b0a66c4ba6a7626247904000f120d13041005030b0a6b660ca2141a42028b02001213061952250c00, 0x50102043b010001036f0100010376050003130d43030003070109010005039e030007010d13084205050004026e753a0500020e6c0200020e7304000f0107]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 480904 507888 autsM_0 autsA_1 autsB_4 specs_4 [] 8 8 255 63 123 34 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 507888 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_1 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1033648) = true := by decide
private def ptags_5 : List Nat := [0x5e2c50005eab50005e6b50005e2b50, 0x5eb350005e9350005eb250005e9250, 0x5eb358005e9358005eb258005e9258, 0x5eb260005e9260005e3060005e2f60, 0x5e3068005e2f68005eb360005e9360, 0x5eb368005e9368005eb268005e9268, 0x5eb270005e9270005e3070005e2f70, 0x5eb378005e9378005eb278005e9278, 0x4c3820006b2820006a1820003a182, 0x4c38a0006b28a0003b28a0005d382, 0x4c3920006a1920003a1920005d38a, 0x5d39a0004c39a00043a1a0005d392, 0xff40005d3aa0004c3aa0005d3a2, 0x11340000112c0000111400001104, 0x1344000013340000132c00001324, 0x136c00001364000013540000134c, 0x17640000144c0000143c]
private def c_5_0 : List Nat := [0x2000b98604000d367188d00d5b3770b8680683c68e461820800192850e903000c21206004168f22b07802441610007591f40cce803a7999d, 0x8d0c9a02080234e1410152a04810004301000c582530c0a404011a7061400314314014a143a40601a8408010aa1a415a208100105e54b30, 0x84e9e0700e5dbd0c0008204002021e2073e80fc1000809f3f210159a0400088041403404ac1820050803000c0810074402560c1802640180, 0x105020c080080958200141011c080050210d0400143260a0038282180020c080020e1c006]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 946323 1033648 autsM_0 autsA_0 autsB_5 specs_5 [] 7 7 127 63 38 9 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1033648 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_0 hmB_5 chk_5

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_5 G hModel
