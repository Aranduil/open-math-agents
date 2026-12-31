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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 260768) = true := by decide
private def ptags_0 : List Nat := [0x564710005e27101801738b1000f38b, 0x5a671000526710005e4710005a4710, 0x5aa710005a871000568710005e6710, 0x5e4810005a481000564810005e2810, 0x568810005e6810005a681000526810, 0x5a491000564910005e2910005a8810, 0x5e6910005a691000526910005e4910, 0x5a9310005ab210005a891000568910, 0x5a461800564618005e2618005ab410, 0x5e6618005a661800526618005e4618, 0x5e2818005aa618005a861800568618, 0x526818005e4818005a481800564818, 0x5a881800568818005e6818005a6818, 0x5a491800564918005e2918005aa818, 0x5e6918005a691800526918005e4918, 0x5ab218005aa918005a891800568918, 0x564520005e2520005ab418005a9318, 0x5a652000526520005e4520005a4520, 0x5aa520005a852000568520005e6520, 0x5e4720005a472000564720005e2720, 0x568720005e6720005a672000526720, 0x564920005e2920005aa720005a8720, 0x5a692000526920005e4920005a4920, 0x5aa920005a892000568920005e6920, 0x5e2628005ab420005a9320005ab220, 0x526628005e4628005a462800564628, 0x5a862800568628005e6628005a6628, 0x5a482800564828005e2828005aa628, 0x5e6828005a682800526828005e4828, 0x5ab228005aa828005a882800568828, 0x564730005e2730005ab428005a9328, 0x5a673000526730005e4730005a4730, 0x5aa730005a873000568730005e6730, 0x5ab238005ab430005a9330005ab230, 0x5a9340005ab240005ab438005a9338, 0x5ab448005a9348005ab248005ab440, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xa9462010a1462010994620109146201, 0x9c46201094462010b9462010b146201, 0xacc62010b4462010ac462010a446201, 0xa9882010a1882010998820109188201, 0xa48820109c882010b9882010b188201, 0xbd882010bd482010bd082010acc8201, 0xac4a2010a44a20109c4a2010944a201, 0xacca2010a48a20109c8a2010b44a201, 0x944c2010bd8a2010bd4a2010bd0a201, 0xb44c2010ac4c2010a44c20109c4c201, 0xbd8c2010bd4c2010bd0c2010accc201, 0x94483010ace22010a4a220109ca2201, 0xbd083010acc83010a48830109c88301, 0x99ca301091ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd4a3010acca3010a48a30109c8a301, 0xb44e3010ac4e3010a44e3010944e301, 0xbd0e3010acce3010a48e30109c8e301, 0xa4a230109ca23010bd8e3010bd4e301, 0xaa0c40109a0c4010920c4010ace2301, 0xaccc40109c8c4010ba0c4010b20c401, 0x9c904010bd8c4010bd4c4010bd0c401, 0xbd504010bd104010acd04010a490401, 0x8a4e5010a4a240109ca24010bd90401, 0xaa4e5010a24e50109a4e5010924e501, 0x9c8e5010b44e5010ba4e5010b24e501, 0xbd4e5010bd0e5010acce5010a48e501, 0xac525010a45250109c525010bd8e501, 0xacd25010a49250109c925010b452501, 0x9ca25010bd925010bd525010bd12501, 0x9a50601092506010ace25010a4a2501, 0xba506010b2506010aa506010a250601, 0xbd506010acd06010a49060109c90601, 0x9c926010b452601094526010bd90601, 0xbd526010bd126010acd26010a492601, 0xace26010a4a260109ca26010bd92601, 0xa25070109a507010925070108a50701, 0x94507010ba507010b2507010aa50701, 0xa49070109c907010b45070109c50701, 0xbd907010bd507010bd107010acd0701, 0xb4527010ac5270109c5270109452701, 0xbd127010acd27010a49270109c92701, 0xa4a270109ca27010bd927010bd52701, 0xa49280109c928010b4528010ace2701, 0xbd928010bd528010bd128010acd2801, 0x9ca29010ace28010a4a280109ca2801, 0xc000000040ace29010a4a2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xbc000000a40000009400000084, 0xf4000000e4000000cc000000c4, 0x134000001240000011c00000114, 0x174000001640000014c0000013c, 0x1ac000001a4000001940000017c, 0x33c00000334000001d4000001c4, 0x39c000003840000036c00000354, 0x3f4000003e4000003cc000003b4, 0x56c000005640000055400000444, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x774000005fc000005ec000005e4, 0x9a4000009940000089c00000894, 0x9f4000009e4000009cc000009b4, 0xa4400000a2c00000a1c000009fc, 0xa6c00000a6400000a5c00000a54, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xcfc00000ce400000cdc00000cd4, 0xde400000ddc00000dd400000d0c, 0xe2400000e0c00000df400000dec, 0xe5c00000e5400000e4c00000e3c, 0xefc00000ef400000eec00000e64]
private def c_0_0 : List Nat := [0x8b6f800fd971206896de800b68f6525035b9dd23776527e9d890d1de08f7a1d054b778005c25499bd00459d01d262e3780054a5849bb004ba2e521225b7400108565d1742a0183b9, 0x14b5dca65aa555ab11ab57b3957acd72795dcce6b2a00c7e432354aad5b3197cb6572593ae802bb5cae0022ce81e931afc0002a52c2adf800748f0d26b7a52549f50a80953042e14, 0x47e031f7f6386810a7974f11a34cbb72a955aed5b33989295c38aadf000fc227166000854346f2e00dca914e29198f62d9600398b6f1de0e9ee8fdf29f7e527ecbb7a76462369bc0, 0x3b0694ef7a6efb83aa59e5e3fc214b952a9caa554f04cabd66b95e67e624aef2eef8019747bf4751b8b3a0fe3d72a70f04c80e624aef2ef0801c0a113412aee0800ae1c57700001f, 0xbcef0009262d7acb7ec663f4554aad72af59cb000b6f147b9b783acaa49581a4d6e77bbb2965400e62dbc7783a47e543f96044bb7c12ca801cc5b78ef11f951d07f2c08970d11afd, 0x78a3dcdbe656ef83173e8913a48334037c0046236673544704008f1d3437cdd441f5bf1719a326bbe006ec909d120d22fbe002311b4d99cd408c7b2dd2eb7ec663f5576bdddef578, 0xaf2ceeb57aa556caa2ac800663d8b5540154aad500157acd5c015bae5d4017e59acc01952dbdde28f7365af9bc9745f7c7d0fd0d8f65ba5d6fd8cd16aaed7bbbdeaf179ba0032a5b, 0xa2226e80047b98b6f17be56e81a53a5074d0aca311bc11a4ce6b977e9f0ec48aaacdcb54ab6624aef2ed6401952ddd034941d3414eac7bbc51ee69745f7c7d42a183f33a1b765072, 0xc668abd57ae02c008f464ba2e7dba216ee944d9caf112ab55eeb5e6f2251502bb800ea4a745e0008f464ba2e7dba214755549b26bc24badd96756abddc00726835c107a4edd80143, 0x8b5e401257795eee000e8125afc3bd7000f17302c0a7d8baa462554eb44960b003c6680b2aaa52c27058011e8c9745cfb770d24d4cab1d2004e0b4e998d30080002e81f05b1dbd7e, 0x973f4e69355de874310fa6d2c4bbd001cd59783daa90078a3c3493532ac740b7ecb8e631bccd2f41d053f25a77058015ab82f150ef2dbd0025cfdae2b58eb83197b19aa3be62ee6d, 0x47bf5ed543192d669bab0eaaec965d787a4211dd7313c923b8af950023e5cfd05b9ab2f07b55200f1a74d2f412bd92d669bab0eaaec9af5d71f3caeb1b337c002a7766667dec008f, 0x441f62f7cde18f2ac96588c80e84e9dc96fc4d8f6f8001d0c5369d25e540005092aef80005b9ab2f07b55200f147bf65c73be657781249aaef43a0fb45707abd0012dbb18b277800, 0xcac5d0bbee170d2dbb6489dd85e253f01600e187c94a8e1801f8d22f0dd50920ff0c00b34dd58755764dd6bdc2002498d5ebf632eb57df003781249aac741f4dab4945e7e654008f, 0x2028c3ebf50d55e298e15f2f80011caae837ca990f6256a7080124618732a00805951e3a5086956c70fa8c48318bde800e3720ea0000acbd9e08f7355200f105deaf92aba4d11455, 0x180c716788cc2294e2802caa3e200036129770c0173bd5f0018facdd6f400b2dfb1954abd6400e647d65e00bb2c02f493729014612be4b8160005c01cd59785e9ca23b2a4c34c6, 0xabdd794007b1038954736ec46f0af2a1d0ece404690f18acb06e4b431fc14c07e514f17588d5f92006371c96fb59a6ead5719dd62a7fa1d1409c8003c52833e3800c7c578cb919c6, 0x3ecaae837bac5b8f596307d7fc259ad095be0039846f65472410200f8318d45b2efaa80c00101ed5e4ef139354bf6331f57baf2400407308decf0af02da7c3ddf12a9c6e4dfb198f, 0x44a75f6243ac5e2c60e2801cb546935d3872022cf3356abdd6618fced773dbe003c016e611903940cdf6ed3a632615b8af17e2306f17951f4180005f2818e611bd9e15e0d8484117, 0x59929e294bb0c2ec00063d9e15e05b9b766378a3022ac4a29c61be2627449171c714d66585f1401bb262744917e2f278a0030458c64c3ab4c715185f021b2433f2401bb2b349be4c, 0xddba425ca0004461c94dd52f0726944aad57bae3f3ac6cf0126199aecc001651804543c9003c422304a714000c7b3c2bce6e286c2420e1c5c107d428928775acb183e9c512fea957, 0xbacee8b32ae81d6f99cd73800fb05209371518734009565ba1d9308acb04c863ff28abc3e5a6c14d2a2dd6b2c0e645c769de21e2a911abcc000313ba779800e1eec969d7e8ef9600, 0xe2cc10ab70d84a2e0c0021794b72abee584b462762e3b5b80396fbe6b48cb0b88f3863cce24b6a817ab2deae07bad156e0042c5f9c3bb2a8f9c00aa2162efb691961711ce23aad57, 0xaa4c1e2304a05276723d34a247c0555a8957bacc001cd694b4ca8e85cec01540feec96fbe6955a46585c473817ab55eeb3b99577339a98000483b8badc00f67857816e6065d99695, 0x7303126b755a99ecf0af02d5a1fddcc1d1764ef1097547df2e2a7f1326c14d2a29e2eb11abf380157ab55c00300a26f9600788c02894bb00018ab0fa4decf0af02dcc858b8ed3bc4, 0x7e1806ee8a472e6000aa603219dbfe473d56c95772794ae801cc230feeebd990266b38663c45df88e30521d014e472001ce7303126b755bc03f30dda74c64cbb34a2c56304ba6000, 0x55de98e1fddcc1183178c56589d259fc4c734dac81559a2dd41800acd5d8f540fa8eb20073031575e7b5e98e1fdda9926f005ade609de208ea9c8aedd6aeb23c9a5f6b388c5c1478, 0x9ae70fe788db4853910003016e6dd970c4f1ac9006894bd3f4a5c1c80011a8c3b3ec153596b480e78cb42c2f7a002778848aa55e25103c56400210fb1a6000af02dccf07b03126a6, 0xc8e49fa76bd3ec800ac9cd58a07bd00261bb31647017fcea35189de21daf554aee79f623ab664151b9a948ff9891bb4af930014b8392002351930632514e344ef10ed5d7de64099a, 0xdd989e32e8bee8fb9099f172000ddb40909d20091bf1744232679000031cd30dd98af4f7bd00018e6986ecb95ebd4ba2fba3e8928759bade8000c734c3766278972bc0bc82311b75, 0x8d9fc4cd0c98012a9c26644015ebe5e98e0c05b9b765c313c7208c46e49fa767de440e94539fe36294aa709990003f776c799cd4f8a85fc58989c200df899885b0ccc1c92e4400e6, 0x542ff288a41c554fba4dacc61c26fe5000722540b74007dcb0e4d0e2f2495548955f2800af5f18e2063398c4f14a29f272e8b8200a8399bef8a726864c008c46e49fa483b3ef2223, 0xe4001fb2ebe31d1a76cbcd5f6b33e2a22c54e04f2a3751bd5d4554e1002efc03f50b80008aa9d1a767d94667353e15151c10002c195ebe5eb20c70de4c40c6730200b33a1f2aea85, 0xca70e5cfde0f0b908d3b65df69b59944ff1b14a8aa957bacf2bbc0cc83000f19614790007302c195ebe5e98f9010653861b973f7839399f0a90f196720f8545470801353ba71f837, 0x9620ef40006391c641e2595241f6388036a24c322cf69b55aee40b7370e5cfd6e535e1c114afedb6eb7dc2e37a0054d90c80057af80ca9a44180005832bd7cbd6418e1bc98818ce6, 0x6e89d82178b3f39675608022b2c41e5000a9c9189e393002a4b9928be48001f02b1ee97ec668b5566b45c6d570b5dbadb9000031240bb2b8dc841e207d8e1bbd0200b33097262f15, 0x180a9ba9d0470800fdbd0319092b96413ac1e064000f064a9862278bf00000c4902dcc9dc9a14fb9460bedbdc02110548c1006490a7d953782e2a20c59341423a9f8000952291333, 0x8d908ea9ce5000180b7370b93177486cb8c9e28ecaa9d7d92f920046049e32c5495792003ea159ea83370a2a115398f740844a59f6de2112939c200374609b6f6e915ba0020e58de, 0x4522506fc99b754f78e5f28000c05b99e0c9e28c48317429f728276f045d889dd724000c49727240802ccf24007803016e6e5226667d54e48c4f1c9001f72cc91f50b336f1490096, 0x7db782875151094ed723b04001f0d8618f51daedb57b3d76ac0153dc6b763b0d76bf5c000624816e67ee43241f4ef2726853ee5254178b05394fb6f1d4544220a9dae47c80022c14, 0xcabf00978001f8c905d9801cc5c54a14760c05ca9ba8ee445b5e51d832b7fb1001440ea7d8001f6de3a8a8849c6b8508ea7d7801cd902e2a50a9d1d83016c13ee53252a6ea391316, 0x1a29f6dc94d290e4148dc58d48e5dc165406bc000172cbd39b6211a69fa7140161743897e480246ed2eed8000b963ed82e6c817152854e8ec18c8bd5512447bc26a24d7d8d5b663f, 0x624a67c9e5214cc6c5fc2d362acc30c3206a172401ca3f508ba1c4b8d8451fe5001df252ef2800f03164490ca14f1da11b1372400c173640b8a942a74760c4902df72cbc3285442, 0x61c8c39ce00199aa797db58a2071529f9400973f468763335b92007831f257a0602dcc1b104b9fbc1e4f211a76cbbed367f8d8a539913c7299fc10039816f063883241b973f7837a, 0xe8001e0c7c903017c8e7970c52e7eb291a76c8bef60293fc6f9e007802f91c163e4818e654a590aa85ff2477ca5af3994517db7895b34e6547fcf0021454424e6c1f6758b23a55b3, 0x5ff41946354a58ccd63c9b1a1151df27a00099e4af40c05b9ba0a94b6fccc428aa7393d13d740010b88a3b2a7e11191a9d1004cde192bd02dcc62c8921e24219b43311b618983923, 0xd9aa50ac30e04e31cf0031f240c645eaa89273535e1c1e7ccfa0fd5a972adb354a15861c03461fc6ee08039f33e0bc018e6e8214f8a99a98b22f1650cfa000e7f058f920602dcca8, 0x30168c39bc62b2c258a504d6811e3a40073031917aaa31f25c1e7f0c16bfe82a52d7b33747a200e8cb8627368744003be8b40f3d1002a323c6e80018fc369bf56a3bab325ba5c, 0xc8f43a32e463c62b2c258a40e9be9000180b2e3278a4be98c05315e88018f92e0f0c18c8bd55016e6e7f450aa9c8f4a5c5c64f1497d3180a62bcf003edac9b3c046911547209f9d3, 0x31917aaa02dccc7c970787cfe4b4dfab51dd59925ce42a423ce42a5136a828929bc9cd98ff2b920064b860c05b9ba4a94b72476c9e572400965483016e69772779c8e4803240b, 0xbd551cd9565145a0476b58ec560afdf324b5e0d5f2a0064a49ccddb20128adfba90abecab011dad63b170401904eec582e62e2a50a3b06248162a216c1be04c95fb19b361c8c3995, 0x1500092aa751d29a6e06ad76c003f414ce6a88ca367b1006413a3bbc65534c1731715285bd03016f1650a8843453ed94814054591d2a3f4e20ae13a0b29a2a006413bb1b20ec18c8, 0x135e0003013456d00064bc1e2ca18598017ec663f45aab35a2e36ab85aedd6d60802f40c4902f21ab4e8a876c915003205c06249cc9d548ed0ac1bc655342a2891dbbb1db2ee0a06, 0xb3325e092b9322f4c1c90a816e61da5896637d956f0a676217a3cd604eda478e633f19989d801f7684db581466bc23a5548466318198bc001891d03388658c004b5f87a3c72dad15, 0x60e4a613b1539b26663eb3f26000659992f0495c9917a60e48540b734ef2b7bde2a65c7d9d80096637d9565c8ca405ef190e6bb32a007df3415164df2c4d15c80025afc3bde0000c, 0xbd46908c469da6afb85944ccca600d330c492ec40c3c710d00125bb95c90aa4d07362000624ae4c8bd30725309d8a816e6955ec2e62bc3c51a768b3ed040a53eac000c495c9917a, 0x4742c1800853551c279103000e6058312572645e854c1c94c276342e5ed52960219876d53cbee16d6476fc852d8ab7c28515382c01930624ae4c8bd30725309d8a816e6976ac0978, 0x8a5d9cad5aa57b3957be5d7355d9d801e20b736445490471828e34541e046b86504452a715002170a3c8d001917882dcd0c262a0467c654b4662a006ed529642998187934b5a443e, 0x245e9aa30134527600af672f975cd576f4007bbc4080b734ed1d47460d0cc7854b48903f7d44b8852aa55b30c48ee30269a9d801eef10202e5afc9f850f4784dacd4fc77defcfe48, 0xa3d272417c88dee4ca210f788fb609fd8fb0c9001ee92566586e07c8bec3b920002dcc0c31121e2f7154ed59960a0468f49474ec000405bc5ef3b484b5f8143d1e136a71f6ff8959, 0x9dcaaf662243ddf59247430f0cfce578717ce2566eb5dcce6e760005b9a7793242a4fa6997450e73b004ec16e67d64b76a94b198fad59709c6314c98001662293c5ef2e46234ed14, 0x7d8f65b9df1835eb92d8002010ae18e78b2dcef8c15b57ae4210002df53b31149e2ac0fe44552e46234ec158a52536a71e9fdf615002b03e18154a854007bab32c205600016e6, 0x7d8f7260005be9ccf17b88372f7002b03ef77d29d29938a21b3517a4a35ee0043098ff173b2cdf63d4e394f1546ac06af7acd0011830972681193002498d5ebe64800b6cb31afb59, 0x9451ee51c907e20d567e6cf4774dbee939a6a800173b10d65f4089704a8f147b947241f0ab9a189cc99db919a2f2a10b9b77c9486195d66c00283f3833600130f54e952f668009b, 0x5bea7621ac8225cf728e483e1573321aa663c58a189c89583275f3b4d3919b2f38d51543e55ead759e5dcfc64823540078b14313963b24d1bc761ebeec4006402e7621acbe8112e, 0xa3cac30acc91443cfb0f000f285331a644904742c42009d82dcc1510d6724d50c51e1412333a42a009d887241f05beab2087b9465c12a3b56090ca49ddaa001ba712a7a2f3ee0800, 0xabd51de005b08090798a4acd2ef77802b3927bc11df252486572ef001a9030382000ffb07b802a6916a802cb73be306bd72608016cac5b0032cc5beab00015241e6760b73085d273, 0x7b02dcd2e8b816e885331a654cf915786f755155ea81e0002e76150f2d8419277caa8e0539cb82a009dad8419260b543e153cacc3c0b733bce72e8b816e885331a59f22af0deeaa2, 0x5b08025920f879f4089706214663c3a6189c15741204b11f4e90c91807800b6106483e157804816e63ca6c3c210c3a6559102f4046c9b30c0bf480f0016c203cacf24c10f855e012, 0x7d055e0e695428cc7886242910455e48230400055e08c7302c3c0c30240547c77b4912237dd98970400305807c690fc47c464e6318ef002a1d0040a34b8e3325a6c54000abc016e6, 0xccb3ebc38e2552bb57bad8800157302c3c0c9db05ecf07897e2afb449fe44a642a080ec0bc26c52cb20f12a957ace659f5daf5d6b200e26333159003c1579203845f6f12fcec000b, 0x3c42a2157bd359936320a5899ccb23a02f91148f62ad6005e3987c8b590012e8b9f6760005be83c157b3c1cc0c8223a187a3c132213bacd8ac638e2552f55782001acc91858c00c1, 0x9def118f13182df4f66b43170c96b8dc4748540f6b89b5c000c73b462e2c8a802655a43d5c000f9636959000291ec56c6009d8c5a29b4481d7179caae000157b551cd049d879e00b, 0x7b3c0168c78cd0c6d6c8b2c2e3186710f154aec419f57af5d5ac007d3599e788605d5aa803d8d36d6000dc470c741ddac0060c103c157839a76b8518c592e5202e000e60abc03d04, 0x25ceda35c865e0ee7c8b1dc001d1ee46b800820782af005b99707a8635b788c25bc570008bceccd2abdb3c2e37c8b58010405be9ccb86b4ba2e893340570005c665cc1ebdca98215, 0xac802093f039fd4d5c00055e077399e43c0b732495792dd845e2635c1540f2e2fc56093fa42395600052a10504003ee685f9dae0001e0abc016e67d411709255e4b760708bc6692c, 0x6588d96008b2a029cb4db2c6759002ac2af03b9ccf21e7b02dccf131ae0ab2e2fd222a8eae26d67599fa0a44a8b40119343af0e2ebc4abd5170003b9e41615ae2ccff59911e104fc, 0x8d059153828aa005c2ac2af03b9cc3c0b733591c60950d0f02a3e08da42a002e15615781dce6790f02dcc632acb842ad474a86878153bc4200acb2c609b08ab7960a96ab400c9, 0x8b0ab220abb6f8540073055e0773cae15a63b3131f8558b22956c1e3f1814c71500170ab609dcf2157b3c016e610d9abc2a56931f88a2ac5a44cbe3f1814c710801f991056437ccb, 0x5c085f6d118325275e08acc54ad1f712a957bad12f4787e6f8f955108022f3b334055a0048358540055855e07739879cc2115241ac21002e156773c855ecf0732b4c64cb33f2bc55, 0x4e28aa957599c894f10f0016c20c9305aae64287d500b043eae9229fa1914a79a6e8e55e4dacdf775aad5d45540a80016e60abc03c7739886f60c9d83000ab0abc0ee733c879ece6, 0x913b02e5ee1084012a73214180b4eeec3d224009dba1e0039b769260a142ec754708bcf1650477ea70f002e92a7321416b61002324fa0faa02a1e6ef0b8a5e0a80324c16ad786f75, 0x2e280c95a01a627a38e10c8ea4bc1e2ca539087c14526bdee1e0003016e67ec5e76158a4ad0015004a818fd730553a1e12084c45278b29ba300a80124e642831fa0be0326cc27, 0xf0001615a3a3a932b7845018e60f3a4c45278b4c709267b298218210f96ac000bedee7f63a9c2801001d6189c008514e010002e8e8ea4cade11406201a63813878a3346f6bc7c1e, 0x2baa83c000a83016e68a51d1d52008790a7d698e04e926438d8218aa2d6adb392064aeaa00800020b95bc29b470a831cce931149a638493298218211056ac072ece3ac4161b80cd4, 0x2f6ce515613d51c65e00031cc7d6989124c15ab210a010a82c420682ce0262a1931c4e04913847e5e0003193b64d0a800bb5510c42003eb4c488547062a5225a89dc754ab6ce4819, 0x52505f84d35bfd724352000c03f4aa90007e82ce0ce748517800010a83016e6429f5a62449321821e2f2d83e77619fa0b38339d2141e0001827383b801cc0c3eb4c489260b210ab5, 0x700a8007e32089a8b800391c6415680124c10f291800c5aa759001736ce3ac40304e0a2a37106655b7255ea8ab00321241e748042a0c05b996c180f8144077a834cbcc355308f857, 0xaf5f03ce900c7588135631c0c04708c9269a6fed8a505520003c0c7324982a44ead580ab56ae1882a030a800920082e3ac4098a9a8fe19065c7501b0a8000c4e82ce82a7d1046489, 0x190447b6a0a800b60c083241e000042a0c05b98555ebe3543cb698083241802b4cbc772030d84a24e1accb5459deaae01000aabd7c0f031ccb5602904a7e323503c00150313a40, 0x6aad442197343dfc8e034921d6232aac004337191d4a400356acc0aa0915a9c005369c8c0a80018e60a806548e0f27470926433d5ac1ccd516b5dab55eb62a108664918329ba1c01, 0x6a50c12ca000313a010ab9982d55aa7148ab642e05599aeaac00d5b3ab6d225b5352d67bb6320000c0085582d55ab993a9c522ec16aba84aa8e0618bf9a8571b3a940135580018c1, 0x951e561e043f4020000854180b7327556925657b7624205f180d55aa9176ca6b3946347784ac70527eaac017c6ad52af75cee7996099584dd5182bb5800fe6a0d9960064095702a, 0x35978007e12be55a65112fcca008282502b95d30d846b6e80156ca90450ce5e7c9780081354e2147165001aac35530886b35a1ad560008026700c005f1835e4902c000b0600556b6, 0x54016d500b29545721c616a7185444f25e000044008c93043e0f9706c3c0c2f07c005e32aad945e0032a411433c29f2743f4e194005cae8f4650034cbd056eae53cba9019586c2, 0x6a38080ca388f9c2b1853e6167c219a1dced31978015005b54bc9e60b7596366f2aa304d164c8bc0011205812890215bc0051ab5ba00a802daa0117ce1562540c81820055460aeab, 0x5b56a8e400a2d960910a7956701642a9e7373002acde1132d3c0972000c9566f000160151b745cca0002c02b53842a2279608003e0b6a8065c5e04832709252e48262fdd81e28e2, 0x1cc61d80005b54028b0fb2aa8c173025acfeaf06524e90055886a4752aa9e137300016015a9c223103cb04001f05b5403502f22d82caaa559c8e621a91d4aaa784cbc00a807d82ca, 0xad3b400223db89da0051b7470ec0007c16d5655518356108a9c9ad7488401aad63a4001f6082daacaaa00516e674a7988ec10bb5de210030d746d7780002704933c0817bc3b4002f, 0x88c40f2f10002daa1f2f0865cecaa23aa401725ff0181c13b5240c78888f7844f4e30c71c3e25da0005ad402c078204d33865c40e2f10049a50857800016d5bfe02a95e1c5d5db58, 0xd4ea1ee0005b54029e4b9c486f17b000bc010e0242142c923c0f40768003e0b6a978432e47549d8ed7b02554ab26e02657f161b93c5e0002dab5400ce1967178d5cdd32adbd800b5, 0x910012eaa12c2c001c04cbe020005b56fec1c04e09aea409ede0c07f800bc1f05805daf617bddbab560bc459b8971e0e3b747c486d0d3cbb4000b6a8045eddaa0b2ad57d2d6f4da7, 0x6247156870d30956007f82dab2e9c23e444d945b2d76a5588acf699100016d555c62a239992ac005d1e32664006ad5981547828dd8864e486500005b55d4b040971d70b6ed504556, 0xe26d35cd70002dab1897a049a5375dd0fc5300279a8098e0016af13c448f2b37d869da0060201e0ab0007c16d52f3b5ff0155a792e432f0003eed7f97816d500c8916caaa55844aa, 0x6bba92eb02932450eb85b76a822ab32400b02925c16c985bad00c01128dca4064800161f2f225db016a90e38bb2995e6439a886b24b93c9e9aed70002daa3c2bcc9aee9db8e481b5, 0x8bbe1491c1ca49ba190b88976ef10801ab7f7c60b02f80002c3e5e55ba9af1c322d582f13c3d4cf12291a9d6d7003a816ab1128dbaca20095eae5290a1d6d700179121f05b5602ed, 0x587cbcab4480530b5789e0e3128e1e4450355025920010979121f05b540253bfad5e3803c1c49b12819e4a6001087c16d57b90e38530002c3e5e55b5592d72995ea550c18851d46, 0x10ba8c8de60551e08651c9d38210007c16d500bdcdc970804d24a5a7cc7762dadb36ae63aa33146e52088400010f978425364bde3897370242013492969fbb16b859a560f800a621, 0x7c1601104c3240f2f041932ea601438199eb5c0001106481e1f0d87a573d3b8159200572bd72ba25178000b008844130c914d54ea0808400d5323797cbfaa28544292980016d5, 0x6554197280002dab2265552ac2a115d1a806910003e0b00c8a9e1c97c0e9974479ee51220002c03509e81910cb9bb75442da780016d5008665f03a65d1d87baa55a4400030425f03, 0xaad71a94f1148946c852b20007bac818fca5ae002894303d6400c05fa150f27aa801d4216b87c17922f48a5143a79ed80be7821a500005b5670d46508aa956a7800020681ce03819, 0xab350f606a1d8801541155a9e006b87c0297582ed900e7a18e44ae94001d46379844292b9a868ac0a7d9e4ecd0970a0b8e79100124a585b2000ea10b5e50c8582ed5eba26130000b, 0x10b5c160175132516351b76cc407a3341c255293000ea0f82d46dd6559080f550b94c6f3660444a2895c98395c97d9800a36e90082e5b20003e0b6ad529f62ab353255cb1802a94f, 0x750bc26d8958b5db3505130001f05b5402216b931ee976a040269252e4a575edd870350d4e48d6f54abdd6b3453e3ba486087c94d8210002d46ca202ddcab70002ec75c51a713800, 0x5a305ab7fc02603e012603990d7083d85822c763498007abd09063913cda8113db9d80696b80154ea08320002105ad5e278891e566b4bfb570181c12603e014929590666060d967b, 0x2600441920782e60f533abd5c6333800424c102cc17305a1e803920787d926733801fb4c02870333d33800420b00ad582f13c4489871753d4ce6a243ac98001082d6af13c448f2b3, 0x64816d50090d3c655d2e45ef735b0e9ead71b4c642602c6d9e6f13001aa6721ae9724a3500168b32519c000b7b3dd68b5789e0980005804424c104c324b35a19c20af571284200, 0xa7ab5c6d319016e92b26cc9fc260064816d500dfd30b459e00d7815f30b0422c1e113d8638e1f126a0002daa01c91a94e94135fd30b459e00d7815fb0f0422c1e113d8638e1f1226, 0x301d6092c13002499774494c06a0002daa01bfbc7007126b5098001082daa01134c1ec2f7bb76fef116600e3a526e999626000843e0b6a8049820c9099506a21a78caba5c8bcd6c2, 0x98420b6ac623a1c2b8904f20a92942e240008416d52189ac6d68c07098001087c16d500898201349297252baf0bc401c0d6ed6f542610ec75786c8eeb59a29f2486a458b676d8]
private def c_0_1 : List Nat := [0x8c4bcd54f26a954759a290008a2120005e258c1a800574a0e4355126002bc2105b5486260f93146ca20289ca24354bc389412000af3aa813472d44a000420b6a90c9a9caca940c6a, 0x6ab76a9564910caee9dbeb75c4d156d1a9b599066a4bb623bc2e4c0008416d5218983e24c91325ed44a07078bb5cb40f22400136874503011766526000420b6a90c4c1f008913c4c, 0xfa7972ba993ea573aa9540e44d474da7146450166ecf01008002400883240f05cc042d5218983f1897d309ac9a1a78ca05a7b4d5a4c0008416d52189848dd264629f634f090000b, 0x106481e0b98085aa431307cae940d8725d174f2e80b741c8f1f24dbad44df579bd5108a172c587a020009041921082daa4c2b8083819a8008002105b54985712004419207cc08626, 0xaf57d2560c4d84481e472d6107801002131f3309001b50f87c00c5636caa1510d07c00261087c16d50090c4820986481e028c4be984d64d0d3c6502d3da6a1511080400015784801, 0x1080016d52beddd20263ab02f50a8ed4ba1dda24f5c3a50884000b0131d6cb25abc4f27859c1e101d0f00016d510898057f4c602a98126e0a5e5774edf07aeac617695ac307eeb88, 0xb22843c00012b0020b6383a5b16a96ddd2b6a8ed51fb4d732a5d17420980001012b042c85b02daa194b8e69edd1200004ac0082d8e0e6a95c3c4310d4a5a5d0224c789e6a0649b39, 0x2dab54012b16c934d6f490525ab7ac4480000404ac10b2016c7072d9bacab22804c107a3d4c6cc1e0945120260012f0b1e0a240260002c04c7562d9d3b70f092a3b51307769ae, 0x60d59bc2a65d740d991800004ac0082d8e0e4b841e817642d8c66079b309030209493a3a2eb8a5c06383e46000012b0021005b1c1c569bcd40c899f174003020cae28819bb88ac52, 0x1b26098240f00004ac05b1c020e184b4099910b216cd508065e84caa57490b25ab04f2f559958152e7fbee7a8f18002ac2a240003c01012b042c805b1d6cd50b932a8364b84060f5, 0x5600416c7072d842f4a589060ca1080004b60f085580105b1c1cf4a589182c86ad529e484bd76079918001eb4c300900001012b190b6058412ef74c08859a4d1884000b108786097, 0x21bf804000082daa025b0784224bfbc7004d97bf8e20100090421e012b16c0b6a90dfc4daee640c9e7bd3e3024000843c0b0131d6cd54c28dbb642190142fe26b69b60a120003c02, 0x51395b64105284040000d4c177ebf87b013026e058f2f7f6084046632ce21893a125ce685f60f0987c302c0001bf5fde38023135fc1e00006a643013f89b8faee658ac6ac82c0050, 0xb3a4531692b90ed550a8dad1f0005935a83c50394381a2031943c41ecc0cb0502ca81e2f16c5e6f164202c0151a823ed9399e47a3e7d05800020bb2a453043013f89ad9ba511b840, 0x4c4003e1c0d2aa16a18f590c9302f078000200c018ea0980f074a366100b6cd531844ea90f80355b40f87801736a82c00020580800012d02ea657d53a76faeda07c160000808b565, 0x100560af308c001301031c4800008083daa6307c32aa57084493057978ce531080004ae5525f54dd5853d670925890000101060b2b010800325a1ca5c3e00016ab6ee9a85443dae, 0x1ec260d073c8740002d56ddd354d6ee2ac48523a858138e4ac7a0000808b0391bb3474000080b54211207b6ee963d5706f81807033522c2546e9faa6b77048523a858138e4ac6000, 0x54885f50c72161dccd158c0000234c5026737a8840001012d48a7854c48d314099cdea1e0000803aa0f084481d4baa960392cb769f09789143a00180843daa0cb14395247074749f, 0x7a04516f3973d4bf21964106000008083a364bd5032c563264401c0f558609d20cac26ea155668a4e44335e8fd1a965ea200000aa9564bb9238ea5204ce34d2080002024b914f0ce, 0x7a8c000011831482b559115526634c8060000125ea957ab0a9912a0335149a5ade9f53a820802a95615192bacbcc8185400008092f540f558833d9584dd42a322e28b628993910c6, 0x60703200010746c971010e602463b18380c100008d2a9e83c100c060000a46a3cac1e0c230000a123b91800200e8d860f14c9048600008083a364b8c038c520ad48aa93344c2070, 0x30eee26102312400f5670b88c000087440260c87c6c3020bc48600980658e1900004041f4baaa16361344dca2f16901e9c43083dea260000840986ea7e602463865545e298800019, 0x13c804c00010d94640728f098aa750bc27470f8000202100743e260c90d464d20071ca49263a99013a38640001010643ea350100923c263a99032a3934003c14096404c0000404cd, 0x100432c612314401d0fa5c3826183e468ce1e1019a4e70b7c121f000099ca9dd89e403c00004050a7ca5cc24f669013ae21a0265613398465cf32f8d0000200a8c80e56698553bb, 0x1c8e92e1c1a28c80e56698552278a04c62f50c80004011225c3d54ab0c33b59cfe8342a48e3ea573f272219a404ea58e659970d00002aa25eae48adba948138e4ac6000788783c00, 0x509259a177618553bb13af6d8198c870621497074320096c59081d0002c2d1aa721d49247f1ec38000125c20460c80016160b000041d0cd942c364b858000101074401962b18481f, 0x54eec4e1f0d0ec4119174bb28140ec6cb087908740016098c698200000802164fb1848a3203959a615489d2e268a3b02631a607c000b010053167b4daad69762b1d41306ea8ec840, 0xb65b6dc2019c54465f1308c00160803e98260046a9c23b85cae22300009e8f2098800001010752edd51901ca4966bb0c22054eec4f19081183e00010052ec64f891464072b354461, 0x83d41e00058080297b3a62d36ab58643a1f11cc048a2509099c61540a54ebe315b2da20b70cedf15a717c4c190002c04014c59ed36ab5a5c3a1f9809144a121338c2a814a9d7c62, 0x97920f6b559af9806c118002c0944d083e00123181e0c0e8481e000b07c11330984a98120005a852e0484a661f000580a06a107400180d83018000b008200f13529e65f07800040f, 0xb4be9406048c65636000082c0f09baa5f4ca51f80c0918af03cfa321ce1e34003158c1a1880004164b83e681f9984e9427a18b8000b013a833544b88c901a0f09c000b0105aa8ea, 0x10052e0fa70b868361c8ea2b2ca407c786e5abc4f045892a4d2668c8b8001600bfa1f0d031e8f2c687408b1041e0002c1a18819fc6e5abc566783cc4874000125c3d2b374707200, 0x4b83c5c3497d3294094589de943a29384e000102c2c2e4b83c33540804d8c340d07a292b1e825c8361a0028525400d800010125e2b2c0f8d1173582184a9bf660d0012e8be506800, 0x8012663400004041630b3953bf1da1d0ccc781528adf1fd06487b1800016010b0084e9707866a89047d483d56186773fa0d0a92393f95d0c264e79d2d9a5f673d46a2e000580401, 0x5804970789c5d15a54b0262d3fb9e285c28efd980f0005804019652a2a97958c19a34a2cd46a59a40b42099229bd3afc1f8b400020b339523f43a1a8324781ec6a00822098ca8, 0x3acd49ccd791088ecc170002cd8870fc6a000b004f479874091c4e0544d507c1700002b5789e08b12549a4cd191680004164b826392fa004c3e0763030214d372d5e2b33c1e62427, 0x170418c19aa2d53b571d1ba1a35180c0000b010042d2b1db4037543acd478cc21334604e91d649030001508ef21e002635b1d0002c01014ad2f4d998b4dcfe868198c2e4e8eda035, 0x1700002025abc45a45383d460000102c4f2b0d83c33544b8b820301a1c5e357370e85c000105802c64bc34f479870d6048e4b028c245258d150992ac846800058082c970789e561b, 0x1e2d660245a2ccea3c000f0f07a888f000d2812d066790a26c78000b43e1a7a3c9da052e450d000160580802279583c33544b86c5cea978c1bc48b150e8ac6271f9e90446c85ea59, 0xab55c74a4958ec6ad03acd468cc21334c24edfd0e46481a0009447790d0000b1383c3354170d0788d9aa29fa761fb79cc2e002ce2224380b47e000b0d25d1741a2a47356f0f07800, 0xdb183a269986c000b0b552af561d290410f1a1d8f4798bc08d88891d0cf6200005a1f2e3b0d0000b0080aa956ab8e9492b4b86c689d4b1e8c25c25b6040cc19880000b010042d54, 0x88265e130da3c18101cd3418000102c368f485481e194bcadf413089c9d4c6598a82200010581e194b89c361308a325ec6a60300c23a186c00020b09c1e194bcac5cfba0081da24, 0x58581819aa25e571404c706d426f0203c140000816160606c33544b890341e95c507ae4048d8220001058360f4ba411e1104cbc27490631848070a3807c334ea5b220c000580497, 0xb25c1e0c0884d194c06000040c4b8458c140e89824110000822c60ca5c281a180b42014000581602aa55eac3a523fac406644cc34000105022c60625e381f80bb4dc10a68500002, 0xb25c18c5078411815089b9fc1403050000b0b066a9560631d8b99955742e4892c9038850a0018f30592d4e611000082c0b0631e60c50cd512eea97d300d99ae92164b53983c0002, 0x982c96a743c43834000c16470960a00004160631e60c50ca5c1e100a4ba2e1a955d02e1b592d5e2743c4381e000585aa9572456e486e87c38da1b0005a5c069da2227410b8680002, 0x2cbd2540e0700004160583c18c7628652e1a03011fd413a23920b2a890408000585804014b8318a1007b1e6019aa666555d2ca3828ce54b3c35572456e486e15c399a440d0002cc7, 0xb00404977f018b28e0a339530e67c90882b6683c00020b02c080c63cc18a19aa25dd52f180189199ae83800160580818c762866a89707811d52f03666ba0e243d42204000040461, 0x40bce2cf04000094d950546474074b940e372b408008e202000ec0c038000b02550595dabd6c18000102c2c970cd5018c563cc0080e085345a6e7f01b332aae9201e179286c0800, 0x89ec212a07049baa360101e0e5140480002980918e5e090480002020bc20dd981784810000082cfe55322540f63cc02f0e92045d8110005a4b0f36844001304ccc1e00cc830086e, 0x4c2c56a2c3c11624b0549e4421318d361a7100800020bc5810117f4c6005981d1e9705a4d36130d87c4e2810000585b32040659ed36ab5821fc1109366876c12a064c080005808fe, 0x52225834050001604160334329cee833e08000580404043158c24ac804189f51d905e4095395d832a6cccdc077f4d1a20f1a2a9567b0380017541655eb60c000040416630918a04, 0x381014fe06375c730120c8a74d640300002020be174d1904d400c000080c7e5502800160131848c5038113ea317901caa219534dcfe054ae2809142a812000b318623b86c3cf4d2, 0x544d540e87831c6e50781400161b9021dc43d091720f000c8511906000100903810180f17d342b1319039cb2e20017880500008100902375c730120ca9ac80814c1e000b0081009, 0xba8094f1101580b578bc0cc8693814000b01005d4041153e60245a2fd66be3581400020b0100e054c00459a3d208954c803535fc32099d13401000082c07020201205373f82006, 0x2920080000e3c0e000282ea80600006ca0500006fc04000082c0b00baa5e05b3a62d36ab5812d87b008000a049809144bf50af85204000080a0175011bac012bc10d2702000040b, 0x4008095401000042c070280c0200018365e03000074405000100c07]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 946323 260768 autsM_0 autsA_0 autsB_0 specs_0 [] 9 9 511 63 747 43 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 260768 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 645792) = true := by decide
private def ptags_1 : List Nat := [0x5e27101c02b28b0c00f28b1002b18b, 0x526710005e4710005a471000564710, 0x5ea710005aa71000568710005a6710, 0x5e4810005a481000564810005e2810, 0x5aa81000568810005a681000526810, 0x5a491000564910005e2910005ea810, 0x568910005a691000526910005e4910, 0x5eb210005ab210005ea910005aa910, 0x5e4618005a461800564618005e2618, 0x5aa61800568618005a661800526618, 0x5a481800564818005e2818005ea618, 0x568818005a681800526818005e4818, 0x564918005e2918005ea818005aa818, 0x5a691800526918005e4918005a4918, 0x5ab218005ea918005aa91800568918, 0x5a452000564520005e2520005eb218, 0x568520005a652000526520005e4520, 0x564720005e2720005ea520005aa520, 0x5a672000526720005e4720005a4720, 0x5e2920005ea720005aa72000568720, 0x526920005e4920005a492000564920, 0x5ea920005aa92000568920005a6920, 0x564628005e2628005eb220005ab220, 0x5a662800526628005e4628005a4628, 0x5e2828005ea628005aa62800568628, 0x5a682800526828005e4828005a4828, 0x5ab228005ea828005aa82800568828, 0x5a473000564730005e2730005eb228, 0x568730005a673000526730005e4730, 0x5eb230005ab230005ea730005aa730, 0x5eb240005ab240005eb238005ab238, 0x910620108906201005eb248005ab248, 0x89462010b9062010b1062010a906201, 0xb9462010b1462010a94620109146201, 0xac462010a44620109c4620109446201, 0x9988201091882010bd862010b446201, 0xbcc82010b9882010b1882010a988201, 0xac4a2010a44a2010944a2010bd88201, 0xbcca2010a48a20109c8a2010b44a201, 0xac4c2010944c2010bd8a2010bd0a201, 0xbd8c2010bd0c2010a48c2010b44c201, 0xb5222010ace22010a4a220109ca2201, 0xbd083010bcc83010a4883010bda8201, 0xa9ca3010a1ca301091ca3010bd88301, 0xbcca30109c8a3010b9ca3010b1ca301, 0xac4e3010944e3010bd8a3010bd0a301, 0xacce3010a48e30109c8e3010b44e301, 0xa4a230109ca23010bd8e3010bd0e301, 0x920c4010bda83010b5223010ace2301, 0xba0c4010b20c4010aa0c40109a0c401, 0x9c904010bd8c4010bd0c4010bccc401, 0xbd104010bcd04010acd04010a490401, 0xa24e5010924e5010bda84010bd90401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xbd8e5010bd0e5010acce5010a48e501, 0xacd25010a4925010b4525010ac52501, 0x9ca25010bd925010bd125010bcd2501, 0xbda85010b5225010ace25010a4a2501, 0xa25060109a506010925060108a50601, 0xa4906010ba506010b2506010aa50601, 0xbd106010b5106010bcd06010acd0601, 0x9c926010b4526010ac526010bd90601, 0xb5126010bcd26010acd26010a492601, 0xa4a260109ca26010bd926010bd12601, 0x92507010bda86010b5226010ace2601, 0xba507010b2507010aa507010a250701, 0xbcd07010acd07010a49070109c90701, 0xa49270109c927010bd907010bd10701, 0xbd927010bd127010b5127010acd2701, 0xb5227010ace27010a4a270109ca2701, 0xacd28010a49280109c928010bda8701, 0xa4a280109ca28010bd128010b512801, 0x9ca29010bda88010b5228010ace2801, 0xbda89010b5229010ace29010a4a2901, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0xbc000000b4000000a40000009c, 0xf4000000ec000000d4000000c4, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x674000005fc000005f4000005e4, 0x8a400000894000007740000067c, 0x8ec000008dc000008c4000008b4, 0x9a400000994000009140000090c, 0x9f4000009e4000009cc000009b4, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xbcc00000bc400000bb400000ad4, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xefc00000ef400000eec00000ee4, 0xf2c00000f1c00000f1400000f04, 0xf5400000f4c00000f3c00000f34, 0xf9c00000f8c00000f7c00000f64, 0xfbc00000fac00000fa4]
private def c_1_0 : List Nat := [0xbe5b6e36eb85befa00442c80f7c005daf37794caaf17a95df6f77cbd8025b7d97cc6fa00949ff2a00a6d9c2c47ca0027b5e0b6510693108580176b38101b08ca002fd3d0b0cd0616, 0x97cc71d96c6e5f16ef64624a187bf60f0b890061f0d87001b842b2cb800b664640fb2c0094caa5750b3da2e54fb4dce596ab5db2faef64142d80094caa5750b453ed32cb516c436b, 0x733fcc19a005b3134e94d3ea352954ad318b974c14131c7637198ac3e1707983c400c2e5739b3320077b20a198005fb0783005b25353aa55aaf5936e5ddec82862c0129954ae592d, 0x768703b28280cc3c83ac0002614918500129b66269d4fa8d4b32200fa6739985254eab9aab566b1550053a534fa8d4b36213720e1050a9e70014e4ca8734e430405fe78cd800d85d, 0x3d624015594e269d4f4b2954d51a9562a798109bb2f083694130e641879aa0a86c64261105bb59e993a90d255800557134e534a6552b974c13f31c7637198ac3e170798cd9e14014, 0x788c714000d159f4fa0059d4ca50645c11168c1c51e4a24b45248239e2b19050e069f5170004c22f1c600050b0313a0c38a830703cf9941f71400099ef158a003d1e078c50022f15, 0xb953d4aa6b9cb3305b10ac91189044622e098b802cea55362411188b45f14784792892924134850864098888e88b80123675329411168c1c51e4a24b452482691cdf4d4829102286, 0xcc11f14b21b63400083735d650d8c8906c1175628585068b3c998d004924b7e52a98358a0027d4223ac0014aa604026331823b20dc9f3c28028ed0e0762555004a6552baad62a167, 0x9638013d44a36b199004f4fe8444d571aa652b5d650c120d822ea91848588dc7001dec8cc0fb1436596248f8d004f54ca5449fd093e9fd02835546d62858d2d8f9915500635dec8, 0x5571d898f478019a9e9fd0889aae354ca53727cf19d50033321476c2c381e08c7a3c0041a4c499d004f512843f8f88ed7591406d8acd0027a7f42226ab8d53296198e0896e4799, 0xaa87d1aa15b8f046c17f8996e009e9fd093e9fd0283425fadc4c717fadc011e9e9fc8ec837554401f46a871abf13405fe78c7000799d60bfc4d8d004f5408c3c0a600276030c7955, 0x80bfcf19e002de111e9e9fd093e9fd028342a251b1d9828554401f46a871abf13405fe78c6801d347c70023d3d3fa127d3fa05071d42a25196f9874d1d6e009e9fd093e9fd028342, 0x2812c019e132dd65088f0f04636cfba8401f070b13ca991c3b438c76b19209c2c10d2a90001d4c5a0d0801aab01de80013d4667c00c15f8f33c009ed543e8d50e784cc15f8f2aa00, 0xa4b1c9949001ecf90ea48028f49a5d20019ec6c7aab3d3fa127d3fa050687452dadc4c90a6300962e758e06f274ac863e300767dd600a45292a008448e1a2f86315d64b1c0dda127, 0x59634ff3e9fd028343a2c233ceba48f04836cfba8401f16279529291c39dc389214128118633c98940025138434a0033cb78f4f4ff4c60522922f1748e920086420a09567c863e7b, 0x5bcf5087f640f965988429d183b1ec997ec01b8964e4b0da349600c6ade111e9e9fd093e9fd028355a196e8ab24a3091a1f460a4763d76d3061484ac8e400f148016f3d4247aaa5b, 0x45e7a7f422de1029646607cb24829d183b1ec997ec01bc9c363846a50004b9ea10fe29640fa3c200fa911a90cf3004c2e7924000298f4f6464b1007d488dcf0bc4cf22580052f4, 0xa63e0cc6c514660000ac18381e0eca25c00ca45d2689aa9ba2e0094caa56cf23bad272c974c337310f8a900a64a0531eed63628a3170020d2621758025350b953ee77bc78a928cf, 0xae5772f29bcdea9693a7d46a554ab55e94200829d311f901b1d09933e846619d10cc017c08413440071b8437a10011ca0d7a5802b296a50023f213e52400219666e62001029a5c94, 0x9309142eae00293769048ab95dd083d4b22004f51b5d006785f5c00526ed79bbd3eb884aeca6f17aa8d4aa956abd2866a5530464122d0995323300482447c094874200bb212ef78, 0x8e794ea51708026c04f27078675782a0cb00b870d8df19800677b91526ec8a60309163c08e7d4a1f45002ed4919dee455c173057e8a180f422885368830347741e0ced3aa28015c, 0x3339a3f203399c0033a4dd8fe84910f91411532a1161fae0b918bfcf0c07a830827208181a3ba0f06769d51400038197c9c001fd083e53a944093aa96d1400a4dd8677b91229508d, 0x450008f948b8304089404aa573098b20662a33802ed77bcd24668a94de2f57bbadd29f72a8d4aa956abd28da6633a6240e74b8454a1f103ac82476222cbaa419800bc215922c006d, 0x1f0cd909c0016cdcb24b803299533d419f4f9f4fd12b7a05306741a15128d8e4a99c01942399d406e6424c662a462246407083b6088a33800fc7d9405e7a8a46300728a000d02f9f, 0x37114af037704a2e435a47c4a7a78c10f91f002d1b4250447e0b1f004f45cf1098c1191f002ad92258b8004e227cb9c00ad4111f120804c618400aee2572095c801143444abc0196, 0xa59755ad3ba5d00089532dcf52e46489aa391a52522592ba3ce11283822b8daba000c04334316b8003b89df349001888a9191000fe84460e55f25c7a5066645911d11a25329d4091, 0xa150c6145258ccf864a3ac96d4b56914b2d5669e89b0a5c80118a7aea10fec31cabe4b8f4a0ccc8b2442db44a644ae584e748c7cb37447abc015d421fd8725c7a506664592216da2, 0xc0c05d4393c868a959080244d553c7c4f493abb201741811cf46e41bf432a647844b2402933a2443043623e001e0f57d7400245da5915b123e0057a30fe849f4fe814161a8122ed, 0x60a4354152400a647868811c69848070701800607c7848401226aa32427748bb4b23025c14f84d6692c008c3fa127d3fa05063e89a62fe42917696460c4259f2420013d25d900, 0xbb8015acbbb5deec00942195ad2bb8a0ac91bb8010cd5bbbb450767f5dc003cba8c60eee3aa449e4d695dc00861e060fa926a8a122ed27dd5a44dbb0015d0a5d8c10c6c369a5d175, 0xaeb0e87455b8ce8e95652214e8c57ae6444b6a9e8eb2101e8a98100cb10a80300525fce3945f16486bb0f0685961b5522273addd94f0838c0a868172d0a80067470a854001dcf0fe, 0xa1a5e8b034e00d64885b8ce8e9525a307889a600c00200a8314d060e079fa4b001fd09009f4fe8141a125d38b25ba22ba030f8314d2e01800fe849f4fe8141805092e9c5911d5ab6, 0x822832c4572bdaace2c93da48a00245aaed269f2eace001b1d0b671860fa9c2e2bd8892292bc005c14311023f5780122ed220fcd2cd4e00118c35c89cd0003fa127d3fa05060142, 0x970703c8dccca1c59e11d08dc3881bedc25f4500006845b8ccc888450802a0c532260d2e0e0791b28716786a387c384be8a002116e333200d18681e3004e8a44a280091442df457c, 0x18027a8a463c078225cae4013d45231134c602dd4027713c000773c40dc4009e9fd093e9fd028342a1a5e8b484ae6066b7004f4fe849f4fe8141480ccc8b2442284015062991306, 0x63228c2638040ceeb7000ccc94e4c9a2b2e4452dd42b70018202ff3badc014ea7d42a352a9d52af56450006664a7264cc4162178baa4340027a8a462e40668cf0f1134c602dc4aff, 0x954ae5968b95a6e76ab85aedf6db73e00197b95f6e6f0002dc4033068aa52985c9b4d9a24c86032e372001315972a29406181400eeb9000cc55294420cc94e5b87d306d3591ab2e5, 0x941599aaa182c0d86d71d5001063e9fa5177631595439581b0dae3a38015d0290bb4fa7e941595439431b0dae3908015c773c1720686139d177210020522773c40c4e745dc080129, 0x624860521002ba094740552057526b355430431b0da6974408001f102a41413855500080a3d52acd53e9f82f7748d1c005c361b5221f1027aac00aa354d86d74110d2cdaa000fa7e, 0x9a52650e37f150c491229455ad2768f0886a5ab660e4d90c45783706800100954484017c592bea976203126921a3abc0086be2c96ce31e060fad590949242848bb49f7569136a800, 0x52840107a25460124969248e0732a2447efa6ac14a211753c4f8540005718ed82870a800c4c581010004a6552b198a96e0d100414ee4324b25ab2be68a5f710cbc1f047994cd5eae, 0x3e0ae46d1581a4b29b4084e9200328c608ed288c40085401028e009627d40982e3900033322bd2cb7000ccc86d4c2bc0194ca99c072a95d42e589a7dcef72cc7e59288806a1500a6, 0x18045e2b5001b0dae8aa0022a0d53295dd0794caa5633153950ad869992592d593a16b979791cc13264ccc873456b48788640988a2fa26bb63b49aa4261200088b950bc04d50007b, 0x4c4b32f095b0f050805d2444c5964b48044d6d008005d479015ad21e0a174911313592da01424011506a994aee198aa5309aa2610c64593a16a472ea3c80ad690f050ba48899f51d, 0x84a590ad8324b25ab2cbcbc8f3299cd2ac3c5b2b4c04364ad400864096488d2ab0001a33152bc0509000090c81360fd6c804788c0400011b16c3c14201223f0100253155911e552b, 0x198aa8e6c56b48509118ae874d576934f97518800509106a994b075d020e6bb7d4a20b103f0c1daba000a1220d532956aba5d899f52882c40fc3076ae8011577036532a958cc54b5, 0xb90c4000d52a98662a5bac82129954ad0ae4cba0004cb81d1cb2e84889cc2bb56020e8da2117d9202000350a805ba94662a18ba16c28488fcb2d2670e8a2566b4424202010001a80, 0x581707ec65d0019ccb20125acb11d33800702eb59623a67001aeb25d319da3f240ed60ba001bcb906580ed740001ca4620c4420c8e3eb3d429e31001e9224f0b28004946463cdd73, 0x12174d837b39aa5c1fa449000582047e6f002e8f27a241be3291050154d3da6d7afc8b6c104a0d72400126c80ab6000ba241bd8cba002e8826d2f41960ce5d001744a3d1c60cce, 0x942b5603a178002a0c0f4186200ca2954c8042e54a8473380d22a05b9647e6e56b490ccb010c490d5288e8acea3e0be1642044485e0085bc4e642000460b1d040bccada55ba0842f, 0xc7e089000c8864fceb7b1080194ca99c065423a0c5e0d10321406e17800cf94ca9508e8301caa568017b20dd2c5066c19301780328a640214cf952a11d062f1885418ed63070b23f, 0x1c8e1649a80dc07002023c5394e28a06f002502cc8cae3c537fc8600858a3f3d8a95333908014fa9544ce0094caa572d97def2c942463f0b8ac365e64c877ccca734401500183, 0x4f22c266a9181c012903ac9afa01081c00910c9fa0cc72305926835008442004422d8ec70031c886968334b4c70022252e5746208a6a638859c9363800b4c4384388ece00610548b, 0x783c017e54279481a229b0d5274148c701159bc8c021000be104294940de94bf643227e7b123096ca999f2cf07694c3385c387c1c9e52312045d0281c0e00038802e1f44419aaa9, 0xa0d168607000be104237a509129c25b0a17ec8644327e29bb64cf6a999f2cb27801d22a707a1b40211848e1a7b26b340e005513632bb3c8840094bf64322210c49c349d221a646cd, 0x190000e331783c2c21420c8c8d707800068c190edda32000cc1a2a5bac842004881c662f2d2001b3d4200d18641935dda58078005e9484108df4c03cf67d3f3fa11218dc7d014148, 0x325303f416ba34a1481dc054226078028543a28ec000f038cc5e16ca8c9642a9f4fd0889a0530414149d568543a2d212a32000581e0719991080d15215008333055dac628c11d4ba, 0x1909c4b9f7f8803e775203c0100710c80142a251b1c95178006729068a90a8020acb2847252994a10078005e07198c81e0d1521500b22081c00320781c662f9ecfa7e7f422257f40, 0x210001e9403d7abe32c7ba4309f7fd985f60b0d8acb63b206000bf600945e0007a52bd8fc801cee787ba85de6fc88603000038cc1f3d9f4fcfe8444afd814032532822fa5d207755, 0x99cda7139571bce9a03f988c2e83780164efd0064fea46e018fe0077bd4fc6a831fc00b28cb6cf261d01bc01959f4fd0940a09600094c7d4eff958f1530067230029b4eb3df87d4b, 0x37cac8e6796c207d2f0c9f8a6b2784c9e8a381cce6d389cab8e8053ca9e3211044300a00d0418c469741d0000f4a63f21910c54eff952401e5584c04ac8e6796c207d2f29ac9e132, 0x711e1909306881808c1383c000707a503042cae3eff90236469805a41ddc4781dbd5de580ce0148470fa9c250c79024e51902802981807a509007cae3eff90a9d23223b2c4ab0980, 0x142d950786128c82463c537fc26005ef0a9e58ce0f00656552b96067361f17802532a95cb200a04c2e4c3540c8001f4c028580e3306960303b193fc5e18005212a18000142c07, 0x43a64c8b2740ec625f7dddd92551d8016888590541831833843838940ec00050c0cc2c0f448a90795954ad4c8503b913e77508a464009702c180a8c8a4000f028580ec8231e13e18, 0x140ec2a85188320cb00e550c3287c9f476001d8600a330b03d122a41a9852154001e8e874c99164e818831c706290e838f958184a6000c014661607a245483530a40e77711e19747, 0x39b2a8615b0a2066ec4822304904a48b0001d83d008540a187e530001430330b03d122a41a990a071494d5a92140ed646d58028eb191d8003005198581e891520d4c2929a480ead, 0xc0cc54321d884a602568a196923762410098c00800050b03d12181d884a6023d161aa33152010b472f92474d6010015e405b17c003b02858300f4494c04b7108c8662a52a990085, 0x641231e5ec26170c181403c002f4f8a0000394a5ea6670c000043d1e1016c41418590e030697d4c2907800043c1e81d5a4024ac40e002092964070005884050001c0a1607a254ca5, 0x218c8000f83354606a22c89e691138bc003d1e30c68399439cae910b0010c812283c00021e80e523c0383d5a4220ac88f50a7dedf171532958407000087a03948f080b6208581e94, 0x4a1b01a8f53294445d61040747a38855aafe6315c7400078f407291e30d4e16179e82047190dced97500e800d71bbedc2253040c6e001bbf650252ab15922e23c1712081b80168ab, 0x3341068ed6a854168e25000040747978446d1e80e523c619e4e0d51a628a1987f198ae416310800301cc6c8200010f07a1f1023876000101c7a03948f2a172a7dcc7d8f282c910b6, 0x199915e297326484430010d93173040c8400010f407291e0e88f74591b47c981da98848205b5438340ee2a50501d000043d01ca47c6d03a3c445e2112b30ddc50d08400011b4783d, 0x29802532a9583440c8b6260dd2c25000043d1d20c06430688190482f10c000394835296c2463f0985c3866a6672525d64c8239200188cb1280002368f4783a56a0c0ec347a98bcc8, 0x31d3930040003ca6221e8f186278000e527a3b40e44752aa891e40adb4eb4524541ef796ae22134e008068091f0200007290692331812a8007a3c61a45da59270c056cd5f134f50a, 0x21ad80e031d20d646c2523cba22568c9860448b54ae341cbb9f8651290636f117094000f1e8f186041a0e5ce912715d7d073d34e0865020001e3d1e30ca6271140008b2ba1d6065b, 0x4b2994b7b966588cb244054620c6141838349439caec61280004071e80e523c618e906ad21ac96c32361291ea6529744a0c6a8703d281b9043a10509b80e0038979ae4100008783d, 0xc786dbd2ccb06c0002028954e071e80e523c618d02c3992b9da78f2824528592b83442b747a98f4715b1088ada040ca25173840c2c000413224320001404071e80e532a958f1863b, 0x12a9c08ad0b0f964c223a981b6c020000ab94b0580002028940e3d018f02c1b0214d6c222427d2cb72a0100002028584aa71e80e532a958f186d517c196c87588ac606b04c812911, 0xcb21902a72d11c9e8fb96242071b9820a118049c124fe0795dd106221f0d2cd11000080702809192a95cb25b2fbde59020d785b191322d4ce681b000172a07000080a3d1e00e5207, 0x263a22e445603c000702810448c954ae581b2a086f62a536590c8153a5f1210041c6308f04966acd2493a04a62178000a0440a9c10736a3e84a000281c088c954ae581b2a0854d7b, 0xab232552b9606ca8215329db2d43d1583511180000a0403808368c954ae592d97dee688f07cca660f0001c0a0411232552b9606ca821bd8a94d96432054f890802230093824a060f, 0xd95042a65389810d96a1ea78563e4184c0003810040543089020f2cb2d197b954ae5996ab3a0c4d20d95054ad5329c604d5e099f4df288d60c7c354f16a260001c0a0411204b2d2, 0x786c7e0f0001c0a0401089192a95cb0365410dec54a696cbf2c8640a9c1e59ab2b5a4cb7408cc4269dcea6f351862410258c06c0132998c0000702810448107965a556464aa572c, 0x690fc9c1b669f059067715c0200038100a0f43058d8995382503542253ea06d33864b8a0a9d2da44e5e0b8d30b0d80008070283e9f5033a050c161fa311e0d0ce2c320002219022f, 0xc9714001cb80400050201d02860785aa844a7d40da670c9714153a5b48d99800b58aeed4e1f002000281c080240a181e16aa1129f5033864b8a0a9e60668c151b696ac651b16c01, 0x98381519851e82c00078040e020283b2694480531f2ac84ac2c46ac4b13ea143a58ba140064b2216000040a7c3d83a46a609838000500a99501f07800080702a310c0fa785aa06d, 0x101c1c13900502a16581ad102a60ae0421f46a78d5071a8e1d524ced2c2c0007804040e09c80281535a205419cd06f3a367508401086b9ac3600038080a4749e74dc9f0c8001e01, 0x1f8fb14130001e011102a31190c8304a00078040e0202858401705462324749e74dd5514088000f008140807010820c1c0bc971e941983508035c1905b4b756742e00078100205, 0xe2c0448f163e47e61630bc00b0830b18c2e7cb7cc22c002058c1c4da88c22e00165a4442b37c5800020041e02028584b060e2c044a58c898118a85e3c22948d8cc5ab2369912c26, 0x478b05f5417800080f008584b063e87438b01915d8c612e37c6800012b5242319000080f02804441612c18381e941f7158f4a2c1a910179c4966163110aed2180001e01020584b06, 0xb62630080b0004c220b0642c000203c02050b0960c1c580883d283ee2b1e94198bdae6d322582c00008140e0f01010441612c18381e941f7158f4a2c14a471802216118dbb05a34, 0x112e04b72b9e3d28310ac183928c48814a086a04052b0381c525032b9858c2f00059d4704912498cc130000a07a853e54cfbdcad112ccb094000f0085814798b0880005078894a26, 0x158f07b066330c72277c89c00b0408b8f67c919a4269b170016106630b9f2df308b80030a4c18583c56b0cb239633e44e2c000b47ab0161ee46d1349653681098c0000f028040816, 0x5923cda2711000080503d429e225c4a99f7b95cb32c10590400005020041e02112e04b72b9e3d281583070522052ac31231080220ad494044fa2617a3df227308fd8c10000b0b42e, 0x46ba84624520180016078140207011e4382693ca31e1e281f9299d11088000402858020f0e1e5601d3ec971e94111c1245712b181c138d89800e230971be250001004b0750385a17, 0x1c46e3411118001e010b0400a790dc1838060b8643d280e9b8e228cc88800160201c02100311cf2b00a085b00d37554360002004201602808f2b0114181c1435854421b440181a36, 0xaa0fcc2c60300008070803c0216029e43617830700c190f4a0fb8ac7a506623150748eb0128c98c571180020010b0100a02079e43617830700c190f4a0fb8ac7a503aa501b051a2d, 0x1c02000060b0140e1001c101cd3833b4eaa10ca0d10a4340fb381900018020569c10400c232c8cc1900058080f0801402023cac00c1b8305c38190f4a0fb8ac7a50444b11ba91e27, 0x37666aa19000080207040d920ef954c65617000180405820205a94c7e431591040000c0f02005a6190e4401408584a0da1e4402000010283c080682039a60a5805cd8a543821790f, 0x400e0107808104741b21b00c18c18387d94064000107870fc7d9405c0005010400e0f008206c17198a9088d320d5af282387032d849c181802000140410040d82e3315210c8d7, 0x280810195900c2908cc320fc3e833b4ce75a9a840600028100c01078580e020cac8060819834c8a54b264cc6d58398150a5e84c221a899f9dadd3a941244201800020f0e06a381a, 0x87c06000080806140a819100200018080f00838281335c29600a0300002080b8080706442c818030005820070280c0506769d4f092508612e8ac7a6694942019988030001c2016, 0x203c0a1101800060f00870020001804041d0100006078300c00040101424060001806078581000040184042030001c08b00200004160082c0e00028082c09030000605528140002, 0x18040101c740200]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 480904 645792 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 436 51 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 645792 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 519536) = true := by decide
private def ptags_2 : List Nat := [0x5a471000524710005e27101004738b, 0x5e67100056671000526710005e4710, 0x524810005e2810005aa710005a8710, 0x56681000526810005e4810005a4810, 0x562910005aa810005a8810005e6810, 0x5e4910005a491000524910005e2910, 0x5a8910005e69100056691000526910, 0x5e9210005a9210005ab110005aa910, 0x5e2618005a261800562618005e9310, 0x526618005e4618005a461800524618, 0x5aa618005a8618005e661800566618, 0x524818005e2818005a281800562818, 0x56681800526818005e4818005a4818, 0x562918005aa818005a8818005e6818, 0x5a491800524918005e2918005a2918, 0x5e69180056691800526918005e4918, 0x5ab118005aa918005e8918005a8918, 0x562520005e9318005e9218005a9218, 0x5a452000524520005e2520005a2520, 0x5a8520005e652000566520005e4520, 0x5a4720005e2720005a272000562720, 0x5e8720005a872000566720005e4720, 0x524920005e2920005a292000562920, 0x5e692000566920005e4920005a4920, 0x5e9220005a9220005ab120005a8920, 0x5e2628005a262800562628005e9320, 0x526628005e4628005a462800524628, 0x5aa628005a8628005e662800566628, 0x524828005e2828005a282800562828, 0x5e68280056682800526828005a4828, 0x5a9228005ab128005aa828005a8828, 0x5a273000562730005e9328005e9228, 0x5e4730005a473000524730005e2730, 0x5e8730005a87300056673000526730, 0x5e9330005e9230005a9230005ab130, 0x5e9338005e9238005a9238005ab138, 0x5e9340005e9240005a9240005ab140, 0x8906201005e9348005a9248005ab148, 0xb1062010a9062010990620109106201, 0x994620109146201089462010b906201, 0xb9462010b1462010a9462010a146201, 0xac862010a44620109c4620109446201, 0x9188201089882010bd862010ad06201, 0xb1882010a9882010a18820109988201, 0xbd882010bd482010b4c82010b988201, 0xb4ca2010a44a20109c4a2010944a201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xbd8c2010bd4c2010b4cc2010a44c201, 0xad083010b4c83010ac8830109ca2201, 0x99ca301091ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd4a3010ad0a3010b4ca3010ac8a301, 0xa44e30109c4e3010944e3010bd8a301, 0xad0e3010b4ce3010ac8e30109c8e301, 0x920c40109ca23010bd8e3010bd4e301, 0xac8c4010ba0c4010b20c4010aa0c401, 0xbd8c4010bd4c4010ad0c4010b4cc401, 0xad104010b4d04010ac9040109c90401, 0x924e50108a4e5010bd904010bd50401, 0xb24e5010aa4e5010a24e50109a4e501, 0xad0e5010b4ce5010ac8e5010ba4e501, 0x9c52501094525010bd8e5010bd4e501, 0xad125010b4d25010ac925010a452501, 0x8a5060109ca25010bd925010bd52501, 0xaa506010a25060109a5060109250601, 0x9c50601094506010ba506010b250601, 0xbd906010bd506010ad106010a450601, 0xac926010a45260109c5260109452601, 0xbd926010bd526010ad126010b4d2601, 0x9a507010925070108a5070109ca2601, 0xba507010b2507010aa507010a250701, 0x9c907010a45070109c5070109450701, 0xbd507010ad107010b4d07010ac90701, 0xad127010b4d27010ac927010bd90701, 0x945280109ca27010bd927010bd52701, 0xac9280109c928010a45280109c52801, 0x9ca28010bd528010ad128010b4d2801, 0x240000000c0000000409ca2901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xc4000000b40000009c00000094, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x33400000204000001f4000001dc, 0x5740000056c0000056400000554, 0x5bc000005a40000059c00000594, 0x67c00000674000005e4000005d4, 0x6c4000006bc0000069c00000684, 0x7ac000007940000078400000774, 0x80c000007f4000007e4000007cc, 0x89c00000894000008340000082c, 0x8bc000008b4000008ac000008a4, 0x8f4000008ec000008dc000008c4, 0x994000009140000090c00000904, 0xacc00000ac400000abc00000ab4, 0xb0400000af400000aec00000adc, 0xbb400000b3400000b2c00000b14, 0xcdc00000cd400000bcc00000bc4, 0xd0c00000cfc00000cf400000ce4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xf0c00000efc00000ef400000e64, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f84]
private def c_2_0 : List Nat := [0xb9af3322ebae6af39bbd672f79dbf5fe6c6c453e60a96c00021ebd0b4d801364c0540145ac566d380c66542a0205ea004004eac449a800128a6f105800040b8e008005b1d0553a15, 0x99e960f0296ac01054db28fe8d6ebc0267c5833c9845616a80015b9af2e82e82c6d1a52651b5ba7773e30caea628bf520071310578c00566b4154f58ec95caeb056d96cf57b319f, 0xc7e468d470f0032792ac8002a2333d19e1474052295495b0032a140a00137594f56ac6b60ab06c95caee012ba911d7e0b6017586c5aad5af8260d0fb9a68b7259d9d07600414dadd, 0xd1e9b49a5a6802954da5d2c009b0a054347656af03c1d5f08d1346536328e65a438d8b493410294f140ab400bc5b4157c1e0f00136130f3742abc33328fe0aa5651e149ac9ca9116, 0x8053eeb46a3d22938cc953a999200536c8c20ac3d7a972088016c45a18f2400b2309142b86b114e5d32081698c000f04d0db20033c1511d1a8f48a4d2a974fa8d4f4154d08f345a7, 0x301746ed080160c22e98dc4ae3308018cd602ea020100801186c603b840855091450d56da391f9f7b0b8e7256a8018373805d54d0f460a180a710680004130b132600bb8569b73, 0x5ea9848d500311d036cc0020ac10aac092f05c14b4397102994e3e140da06d5002b5361a0a3042a764a8772d9ebbe4960495c64f40d5818047845cee73422053e5f3f98cde673401, 0x6139464e500275484a520018215cb5ddaab6b9c029f75a329a8f48a4e673420cdb15622a6a800940b5210336005ea9c579a0053a99990030537056a84c1a1f73660c66462b91182a, 0x26c34760a2b402c000801aac072a994e45238a184c55719180000acde713911cea0b3c174fb0d81c2e0dca00608543e20523954d379c4e446246030000471510188b183190ca35, 0xa3d32914955802b1952ca600001220fe8a984f36d4c483111434a710a91724a5a2c43e6813aec28000090c883fa2a613cdb5311434a75788458b3829286e315cb98f6645d3a02401, 0x2c9893d5acf3af019fae0685d5d6f57ad56bb65b6dd6fb85c55a1987a2977720080152bd15ab400ab0a920b2cacb1470316cbe131185c3aac0169b9aac9059655de0051bad3e9d46, 0x522c4548c6dcd84ebb6000094537aab400980a9673c6200aad3d5a7c3af019fae1445d5d6537abc4eb5439cf6b369ded96db75bee1710a2297b0a0785000bbb905000010a2602aab, 0x4a00002980a964c414219113d462451e9149a2ada945156b90d0817a85000154f51a8f48a49226a628043a9f9928ab580d54639334e71051400a55d899ce005ecd842c16a8013c15, 0xa4d2a961400cd69f2da8d4d289b62a60cc7f6525000154f51a8f48a4d29bae3081a102c178d507a98000042a9ea351e9149a5d3e5b350a10d6d05888ddbae914a51b72e740c4b8e6, 0xa351e9149a505128955b415307f46b755ef00992560940027928955b00623050ad1a8f48a4d2828981bb74cc295336c8aa710ac4d0817aa6001114db28f7ab7da6000154f51a8f48, 0x5136012918e4ef0cc01cf4ca9d0002b379c4ea793ec36062d85c1cb4001400b7a0a959a97478c24c0002a014f51a8f48a4d2e94942502ca65b664d69e3da8a96a7544a0002a9e, 0x873e12cf9879b0ec004c05136018dcc51a1065374e0fb36c544c836b4e800150a25088234da605d8f96e42b4764ad6e74c218b9a68104a00088234c051373a5804f306462b90493a, 0x6000128153b27a8d47a4526014fcc8061d354c416379a73a34401f601295aba3da6000019a9d92814218f12c9b4c2961e1dc62600094b985428019b912e938174e6b476adce92b35, 0x5961a8c0001144c3162370c8635a26000764f25028019ac0130913937580431e2593798612961e1d31e316043000553d46a3d229300a7e661d357dbc0da5246b295a2c60391aa8c, 0xab70dcfe2db14543d6dc0800158a16d8ab11e8614adc00051aa2c1bb75aa003b2782a94cd39c40a40f90d2a1400a6d30c26d91d80c481078c835083a5aa00520a88eb162128b6f1, 0xa0062302391ec92b09e4f936ca09829bb2743408003714b767c004f0554cdb228c54f0710a907a278a4f000434a80622764f05428fb810ddba295336c8aa710a907b147f1ba0400, 0x5336c8a3153c05cc213218d48e413884009e0ab0040a75e8a28a001088182200035604434a80622764f05428379f299b64518a9e032f730841ea47409cc8b19e00086953b2792815, 0x800ec9421a544305cd082369e0a850c8c00f456742641b483c003b250869510c1734a66dce88ad36a018c80021a54ec940a005ab11814f137455336c8a31624bc4210108013c15, 0x2d96c00029b1d800021008000025e99000152914800020a85400025d90c002641b584200118503c14000093c1e000096c1400008021000050027621a5443059887858dd578d020a6, 0xb4c62077383ec02006c04250ef008f93c9a008002a029bce2735aada69404ed4a68000253278000200ca1b01915af40200292010e8e32498401f3b2d0b65394a5000152994c0015, 0x24800059a5b00004e753002e82e4d00005731080020ef8d004f491782510021c74022b070f0c490db4d0040002a2a680015241200002c6a5000108d3be36801090d29286c0acc801, 0x61348a89800054c46200054944a001ece4c0838c4eacd600004c6a66b000002ad2f40015adaec001400a3636f05d80400214d0794cb639124401f802d0b60b5d8002a0b058002a49, 0x315d64b432b1090567780400622bb10ae005daf56cdb690811ca46a11dca000aa9148005daf581826ab54000272b540002c0b0000015daf428214d2996c200fb01e0ba252d0c498, 0x5db55a8bd2b2614ca759529cef03d9c99f078e9e5050973800ae095839c0015a4ac80015a429c0002a3a98000253a600002a315800100a00576bd4c46daaa65b394401f22b511d2b, 0x84886515f97d86627c679ea091a3fbec01625acc400025aad40015b04bc0002aeca00002cf4240015ae408007b24bbd44cf58144f87909b11f53273171f6000a944a20000c146245, 0x73bc1f6514db0988635804e087f10a694a980fb9c000252a9400ef8d1e9f60046b59b08e73800030508115cefb781491ab08d360121354aa400e700c146245083ec3cbd1767d3502, 0x8f804000458188a8c22a00152018284134f029235611a6b04c08a84d0000305738d952107d94536c22e04cf4b0669313400288420932741fcb86310cc1609a06a94b800548060a10, 0x9826c269a0000420bb5e9ec92a26f2c026728b0e4a83c18cc0a8005104c021066a94ea1798150000182aa534bb6aaf4aca5692994eb2a5151e07b391259ab03e1d43ecf839906c82, 0x8405641891c19afc3e17000010815134a96f2c1f6514db08265c091e46ca12a000c4492d308ba4c7baa4000122a68c449c996988f92826800152d16800011e15020de583ec6251, 0x4415e4a70000f0202688405123119590b45b75170000108150b83c2289a207067be8f85400004b89a67a84f61e1ce01f2194b4d4b8002a004207c37b34f6700f44872967ba680054, 0x83bd44fa3eb41fa5c384c202694d18b26d58917000013164cb4d59643e9e7fa5baf2eb22b29d4cd50000b2cd50037960134d00002101e3e8fad07e9708a313a0c9bd0c3164e0719, 0x6a9a6210daf19a50bd75c08e000188f1d8f76a99ac90d45a0a191949b5400310837620711322e5d0c49b5400708940e1e663a3dce8009840658715ebadef0234ca21f5e38000023c, 0x984b122d5000f1aade580c4241c80c5e068238000023c2a040b8706ab7863304d245372c240e43c5c001147810134411364218e43c981007d68ba25354005c008f02062c9968e074, 0x96a1393083f1f3772c36c8ec525330aa5369170019fba9c443043316000540084078452e33d92a1101c0c5932d15d88f952355ce329296120e979c88ee57004c25871738002031, 0x34970005c3115d846362004b509bba419a7d6811db79fba8bc5c2111892189000004b5772e188aec231b121393081d0ee5834b6d8e4762928aacc48002210d331dc00622bb08c6c4, 0x67c462e6f08c00743b9a4e8003e95c021020a5dfa4861310964b001f61a698799038205d3ac01355ebaf00f7814a2bd0d34c3cc819480000262c9968b8905ebadef029457a1b0f, 0x7e10520009ac24b85700841217725b353ee72c12136744bad9881f25800059262001bcb006a5c0048331d1ba9a3a000054d3a001213584970ae5400840faeb259d1a0fd11901b64b, 0x23a40824866bf1a07d258003cc262928b6cc05955a490000803eb45d128b0009a92d20583a601f2192580004b73a002ef3584970ae010839c90584da94e8975b3103e580000420cf, 0x8335f87d170012039c825e129f118b8433987b7aea8abc90d6f7fbddf84600015e96e000163d3e000ace12e000acdd20002595c02622eb08b8002b95002102e12c721e52b6cb098, 0x2502da23d1180136a224060000125a58b8230f06002002595ca80108295b617172e840184c3f5e247240158ad20586000576da949654009285c4861314ba472c2605c000092d2c57, 0xa500472204c1184ac689128ccd02580148271eac41639002702ea54b07886234a8b840a4138f48cb12502dfad43d825962300260c825170003c565329d650087d3d148bccb79c872, 0x5290c5c2004a91b046118003c565329d64010b924b4cb2945a9599a785c00960f060aca653ac8029c0ba94461da512d5854630f48c98102c502687885c000b2f150001e2b2994eb2, 0x2e002014f2b80236132a29486071749c241a0ccc8340001304a80000a703c180508d94040f9edac9823319a24a118003c180098892f05182846040fa61ac4662b44944b00078300a, 0x3d924ceca4d1fca2dd510002e1e0c004969c11b2e367b3932835000f834b86483945148b4b25800026e258001e2b2994eb2cc95c4376bc2def97d0f836fe9832476682e4136e3e33, 0xb33ac0002b1b7000010c30588ca6682996493919dbcc400271464966800906638b758800014b58200015a12c0000878aca653ac830174b52944f05194814806526890666e85c0018, 0x3e1e8e8090948cf40081a597abb6e595d767814a2bf2fb0cc5967c3a08350532dca65495838012cbd5db72caebb3c0a515f97d86628d3fb2cf874106a0a65b6d4a8489589c0c0015, 0x321d16a4334a58001700a5988bd6e2eecb0275ca2cf5f97d8663036541ca4804e378f5173a1f5a2241d391e2533d0002ec45eaec030729201bc9c818243e126c48e329a1daa22e00, 0x68243ed821a588cd65420d34de918481a0000b19b2534b00002174825cf5395eaeca49c10dd2773d9fd00e8644b011ad41a150c1ade45456886c7f834009106834000406c841a00, 0x9caf57621ba2585ea848becbf246194c8ee96fb60b2881543cc90e5e064be00012f178005eaed22fb9214dd2592f939f05f00054b259003aa4a53540002e904b9ea72bd5d804a49c, 0x468058ada2997c00174825cf5395eaec43740697cc4888da45b02f62b64a60d00491d2536c000be0106b2c2e7a10dd120979caf5773b9ecfe80a92ed0510000083596ca0ba412e7a, 0x74a4510a8068002e904b9ea72bd5d8351a21ba17c5e512f3a5231b00b2e773d9fd01525da0a2000173d086e85f17a412f395eaec1a5129c707a5e6117800174825cf5395eaec1a51, 0x4c02cb8d874bc942fe3989072f0001a1e511ec43007d5d8d57821dfd6f7dbe17c000d17878e2737d3f4f8fc67908bc0074ba826170005d20973d08673745eaec1a8d2897c5e5e, 0x6d978001e3d836605f7d378ea5f00005967b069cce51b0ecc1f4fd499f264cf212a000014e02910ca440003c2333220002f3d250f400c709112e43d000029c4d1790021118bee85e, 0x4fe3b20242c8ea2659003a9be91125d0428400328901e06c68b309af4373e2f6fc9108276b17c00014e26c2e5e6e9e83c88659ed44ca10aa20176bc2def97d2f874341fbfa605c47, 0x16576bd00b1894d0689ecbe00009658c9629a35b45900004b2532f02e381e17a513f8ec80920f03404a628952c8001a012dcd4c04061978005e28b28901e5ec0a505f420bcf494, 0x2f96576bdca22030014e17894553db29fa0a0ec6ce49f8b644aca653aca941a2e154005f2f16576bd253c430014e03596fe0507635264d20c0855561540015aca2000906225e7284, 0x5952b324b2b968260006804b2bb5e97d08565329d654a11b2cf6ca053e8f8cf2311db60a00004b2bb5e861380a65954be5e0e85e361339374f4565329d654a0d1701400012acbc00, 0xfaa85e3a74c70a6010004c3c01052f5765283886e8904bcee7b3fa018985410d000261e008297abb2941c43744825e773d9fd01960d2d2a5ef4126060000a00a10925665a98a4a7, 0xf1117abb2941c437416988c6e83cc6cb45d7b83400010f0b57abb221d0401f01aa992ee17909d31c29828000106828c4130f2f5765265c1c43740c46d221a2618deeb5741e4e820, 0x550587a2f7cccc700a00004921e222f5765283886e82d3104c987c4cb98e8750646dd05a30be41800009243c445eaeca50710dd05a625ab1c140d28399d093493a64a53098000249, 0x218b84009523508c1300004199444300c490c125f23394f8885add06800020a0f2f488bb65948180000988921e5ea4088bb4b94a0e219ddd27a2d9fd001941260356a74050803eec, 0x82868a8a5219145cd40323a561800552aa31ab39aae1a001594ca75952b3257a854826040fd52562e8aa19e4180c000c8982b878e350a9552422e1845646850c000aca653aca94a5, 0xcc95cb42105189ba18bb5e16f7cbe86946130207efed21706000011641434db694f91d086a47c661a0011462d48ea38340000989ba5206034aca653aca95992b9681550a9061462c, 0x311481a565329d654acc95cb4180d0de0ae5161144ce06a18d0ee20c000a40c069594ca75952814a3098103ed2764ad3064170ec8d15688a10ace771f83400290301a565329d654a, 0x18008ea43983a5d341981c00010602830cb7816834c72229420624c080061f64ae8fc4a79ae162b3039a234ef801c4060000910203c22be9aa983bb9c40265209c650c0d000020c, 0x1000020c05110aca653ac80e417814a2d4accd3c0e00009108adb52840067d06128c4077e3a5be71344000e000083014620c32de0442d0694adb6380c824752015984a03ba64a37, 0x662c80ad22914de0410752e9f51a98080005878a22abc45821be0e08c801c000532da2522311c1adb03800180a2501d9652600362d84011cc30dfc39a3138a010002b850c000058b, 0x36a19e802000048ae56db4a0a8e9f3ba223e03800020a01169e05206034aca653aca946203bf88ae552b6da505238127ca45f444360500004180a0101c88452b295b7545311d4ea4, 0x40ac40e0000828880d659480a000100c184a3eb254220522c4d06b8a8a8dca064018060001830146201169e052069594ca7595280a4a3e81d46130207da52b320ba2a2842a319ce3, 0xaed7ac0a52c94e036088b042d1c4100a002b298060005030040302a6040ba0f9500ed409819ed2b478080005012601403102e83ea506290a4077b10ca6275881c000305149ec53, 0x2501000025daf6720a4c2d88ab06901018004825c14000100576bd65bc020442b2994eb2a501cb0985b105bc371b4c80e000080976bd65910aca653aca94f05290c8a2e6a1c00e00, 0x6da788a4652318104a66020000202aed7b390500d4eb2cc95c087b1007d38b408128b6fd0380004075daf6720a0229426434e2c04c040000976bd9c8280e584c0314604691198cd1, 0x4a81018200fa90a8a5099184f1b6a2c4e4062dc79a7061a83400025daf40b3905010c82e45295bcb03917018005daf40b390545486074c19010286982000025daf40b3905260c828, 0x6ab78100001004089c582d02044160983d046d8d00b18038002b9b0280176bd02ce4080a3d80d4eb2cc95c100c068800ea45289d624a2dbf408005daf420cd02ce4140353acb3257, 0xba272722d5a83196d7350a5bcdd091d4a30a90c8d040d00010020204086e82d22270a80946c6a46380903dbd18450661e0c000100454100794aa41c89d620b2dcd480193043d868a, 0x60c6321031f96e520d0000409046e8fca2ed8c490f035660340001010800e1f2a084100c06910157465b5e722d5a9a9bc12074c838199383000011c0fe1c0e00004040410820880a, 0x280008021001c3e0c0707806a55229c4e39592c6960b2dcd69e05304b18631133780600008100444116a0a60d6430dae4f46a0198f5121397edd4d03800040094c4444068b4689f, 0x32091c8df400be0ec10600008020f2600a4703b18200c32039988172051124189014000208190d0e40a224831207000048a45b9018000214c94cc0380004986d9184a45632b98665, 0x3a1f4fcff018000802018300a0d5e9d2052807084c9744522cd22f7fc18d85b87384c00d000044424af0e0b71307000020429828893906b05ae2d17a36480d000040404029118c0c, 0x298797a44814a01c21ba0b45f248e144b6dd43438c04061824000202004a60766078889c6d2341a740f824a8b564bb89a194c8ee6a382dca40e003e9f9fe0d00010060c298340ecc, 0x8228d4fa3b01400042514c2213079442add07800080246945ecaf33a682a0001010907b6eabdec9a4004c0004331fc1e11000555a0f00004159f9c8b45e221242c1a00008100407, 0x4001800010100c88c64e0862a43ba07c5e646fa300a000080808030283040b15a2744e1f2a2940da810dd05a2f74ba8a2129180c00040100c0e090596e120d0283c101f2c271607b, 0x891040c00021a102cc06800060401018100c4c08162b4342043ef1528f6023206bd572510b8200004409a0cc13068008e466d830000612305be2f0400002020207888c6028920ee4, 0x151903e9c58040882c0f36e200b1e82000050214c0e000281c0c00018080d152181518641007d6805000080c0558b9040b64c3181805000040406042758c2008111300d72224282b, 0x18000205078080003030140e01020862a080111015749c8b45e0985c90528d6b804000602014060221878180b4c16c3e5886a71607b0b1d820fc3780800020080c0a040310e2a8c, 0x18040528008000806028041c01000083c040000c09020180004bd]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 946323 519536 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 412 38 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 519536 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 513968) = true := by decide
private def ptags_3 : List Nat := [0x5e47100056471000524710005e2710, 0x5e6710005a67100056671000526710, 0x526810005e481000564810005aa710, 0x5e2910005aa810005e6810005a6810, 0x526910005e49100056491000524910, 0x5aa910005e6910005a691000566910, 0x5e931000569310005e921000569210, 0x524618005e2618005a2618005ab310, 0x56661800526618005e461800564618, 0x5a2818005aa618005e6618005a6618, 0x5e48180056481800524818005e2818, 0x568818005e6818005a681800526818, 0x5e4918005e2918005a2918005aa818, 0x569218005e6918005a691800526918, 0x5ab318005e931800569318005e9218, 0x56452000524520005e2520005a2520, 0x5a272000568520005e6520005e4520, 0x5a29200056872000564720005e2720, 0x5e692000566920005e4920005e2920, 0x569320005e922000569220005aa920, 0x524628005e2628005a2628005e9320, 0x56662800526628005e462800564628, 0x5e2828005a2828005aa628005a6628, 0x566828005e48280056482800524828, 0x569228005aa82800568828005e6828, 0x5ab328005e932800569328005e9228, 0x52673000524730005e2730005a2730, 0x5e923000569230005aa730005e6730, 0x569238005ab330005e933000569330, 0x5ab338005e933800569338005e9238, 0x5ab348005e9248005e9340005e9240, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xb9462010a9462010a14620109946201, 0xac462010a44620109c4620109446201, 0x9988201091882010bd462010b486201, 0xb9882010b1882010a9882010a188201, 0x944a2010bd882010bd482010b508201, 0xb48a2010ac4a2010a44a20109c4a201, 0x9c4c2010944c2010bd4a2010b50a201, 0xb50c2010b48c2010ac4c2010a44c201, 0xb48830109c8830109ca22010bd4c201, 0x91ca3010bd883010bd483010b508301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd4a3010b50a3010b48a3010b9ca301, 0xac4e3010a44e3010944e3010bd8a301, 0x920c40109ca23010bd4e30109c8e301, 0xba0c4010b20c4010a20c40109a0c401, 0xbd8c4010bd4c4010b50c4010b48c401, 0x924e50108a4e5010bd904010b490401, 0xb24e5010aa4e5010a24e50109a4e501, 0xbd4e5010b50e5010b48e5010ba4e501, 0xbd525010b5125010b4925010bd8e501, 0x9a506010925060108a5060109ca2501, 0x9c506010ba506010b2506010aa50601, 0xbd506010b5106010b4906010ac50601, 0xa45260109c52601094526010bd90601, 0xbd526010b5126010b4926010ac52601, 0x9a507010925070108a5070109ca2601, 0x94507010ba507010b2507010aa50701, 0xbd507010b5107010b4907010ac50701, 0x9ca27010b49270109c927010bd90701, 0x9ca28010bd528010ac5280109452801, 0x240000000c0000000409ca2901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xc4000000b40000009c00000094, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1d4000001cc000001b4000001a4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x7940000078400000774000005e4, 0x7f4000007e4000007cc000007ac, 0x894000008340000082c0000080c, 0x8b4000008ac000008a40000089c, 0x904000008f4000008dc000008bc, 0xcd400000bb40000099400000914, 0xd0c00000cfc00000cec00000ce4, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe0c00000e0400000df400000dec, 0xe5400000e4c00000e3c00000e24, 0xe7c00000e6c00000e6400000e5c, 0xf0400000efc00000ef400000ee4, 0xf3400000f1c00000f1400000f0c, 0xf9c00000f8400000f6400000f4c, 0xfa4]
private def c_3_0 : List Nat := [0x71ba541630c85144e437b8c0147b1281d2e35da2d423a37a31ca15b180176891206516a111d8800a246090480000ce802008d49a76fe8c8007c532e301fc003e8f87c007f464fa7d, 0x1f6451d001f63ae5001f652e4001f650e30051dc7647222d43631c389d28c091c5cae20051dc7640ca891821713a422717239000a64fd8c36a246086c80045a8441630051d1362, 0x720028ec78dc79cac70044a2913718028f4893cc1c5499938e68e48dca9cb2b8f4b2432d8ecba492292ca1c40094065429a2a4a000190da9832005126cab28004953125004bd3f22, 0x4059d87a001f488440020d281f908003e6a58c50007da744c005b1eafcb6003e8f47a003ec462200a5d32220034878a4b087800fb0080000faff7f8021d0f87000fb1088000fb11, 0x6c13000ca431d876b9938024947a8490014fa8c90007a79b4562445f8a165221c93d527a004255122001f5e6f300116b4f300452427a3d00188c02233160d1670a0ea0479a99387a, 0x7680ced545c8d85aec1680014307900ceaba7a8a46000220257eed07980005426130004c0ea74a43d499300086101c0dea6a9049b2e83d84d9521358f911271db2cfe855c930c06c, 0x48b7c98cf3abc8f24c00174ca3f790d9a3093f010980044278aaa55107c6c007ab44b8300043cb64c520754d520954cc0b01437c5a5d323c99603168010c2d1680198b0678a1be30, 0xfb00955208040005c080400010aa840014f533f42e5c000f8a6c426801e66a62130010f2dbfe01028241e10cc580a17e3035384986f2a2490ccf26880d6776cbc9725e1e21c6000, 0x7f43cb6ff8040a0907841ea9511a6c4c212479b459a4449b0495527eb994c160e00020190d4846c3e08000341c53068010f2dbfe01028241e1124168c088bf14132444d1b3356a29, 0x9f8700147ab5222ae28fb8d8ee488439ff588040a08fea4d2a1f078896e114d89c50f4100e48588c02233160d11437816a65183810167604000e28fb1e8f568ab8dc910875629149, 0xe9780147ab042aed64243a20e471c5a2e30754f27c1ca08b68744a2970348b100e470a458a30d41d6029817462e801069411170007daf130007dad92800898c0c0007da10b4007d, 0x88391c7168b8c1d55925572ba4cafd80d66a68b3562441a24ec2fd732982c6c0051eac10abb59090e88391c7168b8c1d53c9f072822da1d128a94600691638461781746358014ca3, 0x4a300348b1c8e118b435a983a9d4e190ba0005d18d600a3d5821576b2121d107238e2d17183aab24aae574995fb0174d66c350f59ab1498d2c2fd732982c5d0051eac10abb59090e, 0xae574995fb0175e6cd588e4688bb0be5fa190d298288c4f0adf47c36149cc2210a9456006934cc86c0051eac10abb59090e88391c7168b8c1d53c9f072822da1d128a5d34949a26a, 0x158028e1008002ac106b3aa7957424fa1c1c88505c82d71d0e2d448bd14602b1f14d28c00d1ad16a61c03918fc0e97d38521e9342000a3d5821576b2121d107238e2d17183aab24a, 0x26930653a8003a1b2f29126201ea1930543580109641e949265d0046a4d3b2916c980086cea322d909249400080c08acd24800fa4522800fa49180021a018c8ac5a00083356233, 0x809ad16bbb10f076e9551c0a0c05e838ea000e86cba752e800ea9a3299daa75000f47c934a949430135a2ec6391c3a5547227301780b3a801ff00358003a1b2ebfe006b3ac04a45d, 0x6a154ee000e86d089a3a99056773f2347e912a27cbc1e1f80010043b3502e137b1dc0015093d8ec004c35558660200da0750007437192e9d5346533b54ba008c8f47c934aa08a4a1, 0x8e83a46ec9285c2a646a038007d8e1dc003d49949430135a2ec63974ac44659042b4b2002e874363f1ea4d045250c04d68b44aeec43c1dba562b4380200868561d992770b9d800e8, 0xbc34022b00800ba1d0d9d8b31b421dc5645072842a1700210d71b3ba6a610382cc60f0884c2a161574c30aed50a800de701030d004e0a800211b3bb963c84158208a1b4d45240c0, 0x7beccc0b09801f8f017115566600148b4a1503a0e45d000045aa60c8ac08178da6932773311436eb05b00d4a15015cb2000904da81b00040d70129408b7049e41a7b400e05c005d, 0x7582c145d2d948b4a150380e413000f4ba522d374ba006424cba18733dcaa0970375e26a2e80020d97d95460c155100ba00008b54c192ca2d143b5881074b4420f424132ea4cb6bf, 0x1d84c011b421dc564590a5142a03904c000116864265900800b29a4c99cb2001e8f82e8b450ed565926b1142a0391640017451484aa02c800022d53064b28445a28763a58ad00813, 0x7a0d08cc816800703a5d84c00010c84c3a2d008005a591e8f92e2d00268ca676a964008816c6d0877159164294509c0e4e9168007a174ba55164f288e476a716800b2880985d168a, 0x1bd8ac939108dc00a06e0346e002605c028c09a2c350e883907a528924cb64d5fa791068319252896353345a37130f1b0a906941202d002fd268b0d2ed14ad06815f8ae16190b8c1, 0x1b80098015105d36686aca1d2712d191341a60b08804f4b0b4004c008f42e8c09a2c342d510dc4e5a39aa53ce91f0852ca82705c0010260045aa29805d183d4996d7f339acda6f38, 0x8dc94eee591c7a3b200880098010080020010bc6d089b3b9a1aa644d06823211811492ef2097d78552b29402000805c98014d9a1aa644d28a505a4fba4e22d1bb99ce1108800fa48, 0x1b294ac280000494110bc39181c8822dc81a89078b8bb590f03e001f1243c004604c3800080042efe0e2d4661f14b6c2e00080c83c286d070001035c0a093c834f6801c0b800204a, 0x2f825f8b0790b850004197076bb11000941f1126c2f0e0e44116e40d4493c1e29a503e0025190aa221100050220d21838171100002285294d10361123176131e2cc44008d211341a, 0x628dc88ee16800024a0c85d163b87441c9120f04c1e2e6c848306c660d4124434bb1b0ba621b41e0000ac1504414800024a0c85d16bb1da261d10724483c135a2bca6fe3280d809d, 0x489403a90531381e2516b7c540f0000560ab220d400015a2bcca474eb3c12280000494170f865170e88392241e1104d76891daa850642a9013a29078b4140b6cb183044770280010, 0xd81016eb05000024a0f8642f0e45c4026e4890781439102a922283203d3a8a0e82800012505e1d10724483c1f0ca2c14391a880c8554e83c1e002505c328b09c3a20e48907872aa, 0x2505e1d10724483e09221a5262000004941f0503822170ca2e1d10724483c22350119c4434b1036001c8ed760f000054c9c0e838004a0f864151b42268b277320ac931490b001ca6, 0x17080006505128f0f8221a5824d20a1135210d07c00010512822171f14dfc8c41aa980190702c06f05e3389c09222543600009283e19050442e8b098381e1b5d08006ce050001411, 0x2cbbc325f43a05784011001180f0ca2c400000929621b3287ce8cf102311c170d268360000864129d100002001329283ecc580c9088c1f14dfc19602743a8a1017c3e0000ac1f8f2, 0x41aa98009660dc441d5300c161f5e2d0801f000052a9d1410c440004910d29304800021b250442f0e464401ce401c499c4434878d4c407000941b1005c44110d800200a2505c5633, 0x51282f1b089dc364434825829b3226835212490412000084198b01906c000108128360e0f85e367722c84349a3221c12cc580c81c00008401c1b05129090e460822019724483c6a, 0x724483c0905230388b0d20d2896299a99ad1221a57ec1272a478315dbd058346b8380001051281c0942438271045b90321a8907906944b14cd4cd4f34488696091880c8560d01200, 0x2082400090d9282f1b3b910d29305178c0120c398160000824144a4243a20e4890781c194584c1eaf5520d741f35011800b5e1019c4434b10120047a98801d4e07c0001252121d10, 0x50b09821a279392c050002414a23bc6e026b4607116b705d90420274be04805450080009051de370135ad9120205800132605000940a0485c371b089dc88696082d36644d06a4249, 0x4828604524879df286a908c2bd070002009052880a6f6102c604524878a2ef4dca1aa612c2f4160005025440537b097ea10d171889641938a029538b84cbd05800120a513a4e273, 0x4804200a510080acc5806c6e8c0589c0400048294444029bd421a059b8e6a0071712c834b81c220c06af98c4e280bd4e05000281201502857aec280502c4b5f34d96ed310440010, 0x35c0636590a9dc92040001c120505008e00335c0637282ca68ee493aa50060004828020503809088bb1224260f500753a545600d70ba0f01106030001414095081c0002050640a00, 0x18280299018000c030395c0600008280a9a03000120a008140e0301012026b4584c1e23450753a575681970ba0f02128010000c0e720200006097480c00030200c0007048280b63, 0x604050180a01010fc0200008140a000282812078d9642a7724814000802250080003020920800020ee0800004151b040000205051640c00]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 480904 513968 autsM_0 autsA_1 autsB_3 specs_3 [] 9 9 511 63 231 46 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 513968 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_1 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[3,5,6,0,4,1,2]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 775600) = true := by decide
private def ptags_4 : List Nat := [0x526710005e47100056471000524710, 0x5aa710005e6710005a671000566710, 0x5e48100056481000524810005e2810, 0x5e6810005a68100056681000526810, 0x56491000524910005e2910005aa810, 0x5a69100056691000526910005e4910, 0x5ab310005eb210005aa910005e6910, 0x5e4618005e2618005a2618005eb310, 0x5aa618005e6618005a661800526618, 0x5e481800524818005e2818005a2818, 0x5ea818005e6818005a681800526818, 0x5e491800564918005e2918005a2918, 0x5ea918005e6918005a691800526918, 0x5a2520005eb318005ab318005eb218, 0x5e45200056452000524520005e2520, 0x5e6520005a65200056652000526520, 0x56472000524720005e2720005a2720, 0x5aa720005e672000526720005e4720, 0x5e692000526920005e2920005a2920, 0x5e2628005a2628005eb320005aa920, 0x566628005266280056462800524628, 0x5a2828005aa628005e6628005a6628, 0x526828005e482800524828005e2828, 0x5eb228005ea828005aa828005e6828, 0x5e2730005a2730005eb328005ab328, 0x526730005e47300056473000524730, 0x5eb230005ea730005e6730005a6730, 0x5ab338005eb238005eb330005ab330, 0x5eb340005ab340005eb240005eb338, 0x8906201005eb348005ab348005eb248, 0x89462010b9062010b10620109906201, 0xb1462010a9462010994620109146201, 0xac4620109c46201094462010b946201, 0xa98820109988201091882010b486201, 0xbd882010b4882010b9882010b188201, 0xb48a2010ac4a20109c4a2010944a201, 0x9c4c2010944c2010bd8a2010bd0a201, 0xad2220109ca22010b48c2010ac4c201, 0x99ca301091ca3010bd883010bda8201, 0xbd8a3010b9ca3010b1ca3010a9ca301, 0x9c8e3010ac4e30109c4e3010944e301, 0xad2230109ca23010bd8e3010bd0e301, 0xaa0c40109a0c4010920c4010bda8301, 0xb49040109c904010ba0c4010b20c401, 0xbda84010bd904010bd104010ad10401, 0xa24e50109a4e5010924e50108a4e501, 0xbd8e5010ba4e5010b24e5010aa4e501, 0x9c925010ac5250109c5250109452501, 0xbd925010bd125010ad125010b492501, 0x8a506010bda85010ad2250109ca2501, 0xaa506010a25060109a5060109250601, 0x945260109c506010ba506010b250601, 0x9c926010ac526010a45260109c52601, 0xad2260109ca26010bd126010b492601, 0xa25070109a50701092507010bda8601, 0x9c907010ba507010b2507010aa50701, 0x9c927010bd907010bd107010b490701, 0xbd927010bd127010ad127010b492701, 0x9c528010bda87010ad2270109ca2701, 0xbd928010ad1280109c928010ac52801, 0x9ca29010bda88010ad2280109ca2801, 0xc000000040bda89010ad22901, 0x440000003c0000003400000024, 0x114000000640000005c00000054, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1cc000001b4000001a40000019c, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5e4000005d4000005bc000005a4, 0x7ac000007940000078400000774, 0x80c000007f4000007e4000007cc, 0x89c00000894000008340000082c, 0x9a400000994000008b4000008a4, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xc1400000c0400000bec00000bd4, 0xcec00000ce400000cdc00000cd4, 0xd2c00000d1400000d0c00000cfc, 0xd8400000d7c00000d6400000d44, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xe8c00000e7c00000e6c00000e64, 0xf0400000efc00000ef400000e94, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f7c]
private def c_4_0 : List Nat := [0x78911725f4f8b04c8422000ef623a3c5d67033220884857931684b5c0f58a9c2c8cd3e4400331ba66b10016d6004bd180ee081753e2b1720ec2000480d2e0708065b760000266c09, 0x46ad82cf63b061204b395892c932793000c978965766f33b99ac6525800887d2591000b6b00251a97080643aee6da60e4280227d4a5913bc896005b580120c0db26c2983b806c474, 0x2ebc8fc2915a94980004ad8884c0600c36bb4c005ce5f0b195e25962a3cc44400174fc2b18a94ca00603b8ba5f00110127d46a5c201d4c131dcdb390a00e045da94b227791300097, 0x8065e8ee6d96c0e9f140b9044c00110124c4b8403a98259c8b6bb03b6c2cf6619d8b4ef25801b4ee0b3d8ec187a92cf82d7b9e8924b00110120c0db69300300aecc08f2cbc4e810, 0x420b67c3400024884b2603036c96d2600601161d021623bbd0689f158b9062c001d0c05d3fa3cfc342ca95e4291a001b4c9773c4ef621627cc059478b0002c132105800259101297, 0x3e2106ca0548e0529a779085ea117801ecf7220b492a94d0a484dc65ba4d0474392c00f7a555a9757a65369d4fa854aa7544dd55545169358c844001d0ba7e470acb33d790a55236, 0x7b898882d24a688447752acd06a6b0d0002c0a824369809bd81874080d176c3018bc567e419704cf217801301361aedec2f3c9f9063d2e3dc88b1169249c9a17801301361aec9678, 0x301898a0c000305ef10d82406e0038d0b28e4798868001783006e003bc458090da602615618d0f07c41a106e36500e0b09a70ab48e69558d0002f0600dc071788b02a090da6026f6, 0x80b02abb4f8646082130b9d8150002418970ea6020152cbc4e45b791f44e2852aa408db0c859ec183b241eacc169e10838122242a0046a3cc015000b0120c0a86c5ef11a2ecb28f, 0xd46ea70a80013008743e6c0c13040007b408e41800048312e100ea602a076d8642cf60c1d9ea27249e9128b190b5447c4210848b4442549e901d8e98409003dcf027000241897, 0x139f01815420b1241c418bc66186206000273e0302a840d06106324f021baa3089095a8a3188d28180005594db119c514a3210bc00090616472f1450a0a0a76788c5800462487224, 0x898244d379ece27c1f1745515162145d77182e96de22f0009df0f904831f4267dcf66afd9f4d1ff33988900027049f01815422a0481c418ac58185daf066ca6d88446696c8600009, 0x98b4003c2dac06400311818a300009c49108882502269bcf6713e0f8b914bb210bc0027124422209470bcf68121174c440632acf25629b64446d53360c622000911c9713c422312, 0x80604e097c090442f7cc40611147871187a44879f8fe7f89464c52e900aaab0f00012270c3e1f22488444442f1823c388c4c9e9121e7e3f9fe25192345abd5f8503000250b5ecc1, 0xe0d5183500040301e3e1615a4f2c8244e0c0aa10681c4c8d4000551a7484575d92864d37a1d46800028d094bb211bdd2050001464d15b95468000b859ea320020d286d10b605a00, 0x5244b49b01275ba610a069803318bd804000f02420273e0302aa81b20d282d11885b236000782009139f0181542060388c4ca2472341b0003c090809cf80c0aaa108182c2b49e2d, 0x605509018140e08021c4160c41842e8930a85cf61940a0d0e8945a351c14970e248725045028010da40a014000809c12180f1f01815422a06a3627ab512110e3c92e83158b1e228, 0xf00020270102849108890412269bcf6713e0f8b8928a7410830000809c127c06055500a0c20d282d11885b20a0004012273e0302a84010e038924c964587406bc83000080244e7c, 0x4984000757a1dc14006442a334a5ad2e13018141e0704048001210138081424110be203088a3c821c4c860f642758103c325f36cba02000404e0a1244222090c1ec84022092494e8, 0x49874382042860007b4508040000a5444800371b1ae22002fda65e35b743c0005061a66e0c001a2d73b9b1a6180000991198d0e0f8b58d90a38df8ec7a3f20908297ed330b14a522, 0xc07844ae081093cbc71894727c0800005194ab4c2e7605135e8ce6fab0286a4bb6c1c1e00465a2940b85c0002049059119a52e9bc38081f15d4c12d369d4fa8061d01e112544897, 0xc2fc3c210b06530990e06000021133814bf68af8a82100465288e2a078000204ab884106446647261cc953e1554061069416885b21800465081c0ea2524991a060000204b223241, 0x633e82e0001465280925339be4288c41f40c11a0df0f90a00004ae6712820000146412100c255a61705339be42350792e140db40f6203388d4809000703a8c0f00005191133814f5, 0xe871324a6f90a23101ca48708902ba808e92280516010000a32944b8252a1b0a2b8f61711925067e3c8b8ac3f6205000028ca5d2a1b6c25166ae3da304611419f8f2ac7c14c7cf9, 0x1c2e882a3379c1c8040000a3209080892a140e87132010f125ecf00204c2cdf91be248257ca01f51088905ca676a354d4555b814011991a4c408242c904a040000a3209080892a14, 0x8527dda1508a100a001c105740400464121011254281d00878f649020b8f8151c2e882a3241c158a2070cdb60100008121011052329500878921d3d87132df7b3c02c0409814f815, 0x80c0a070482c1a10b76d9cc1e8315038940a853b41c00012b9689a2808d8e871e8380002009f2030281c120a7702ab8a0644f8546684418701200009f2030281c120b06841287242, 0x41bc828296d810007c00c06050382414080e27a259a4a028280a003e006030281c120a045d18d9a89048380c830a1280a0a0700004ae5a140c89f0a88d50ca438a48ce20a000027c, 0x82940c80504af0704f4481000012098d1209000093e1554210f81a0e20c6623650a5e61179374b0085e0140002009f2030281c120a040713d9a892c0240aae281913e15422a03811, 0x95c500f8c0f68f0d8752e0900008027c80c0a070482c1a100457040724205429da9f9e8568084a0d0e8945a351c0a1c4b82e90040000412bc1c13d120500010027c80c0a0704, 0x99018000400a7c5d140501a2113890180156abd62b2f500d6ab75caed78164131ab410980725c0c166d83c0c00af84c1c0004045ba080000978e32c02c0004008249439050c17e09, 0x37ba40c00020040c0888ca2633c884ca7729254e85d2a9c9ee5737964b65d2f0525c38070ca60060300009d2db01a5c1e0d7980c000398028000200908c8ae0400012040327e622e, 0x90b81803000040809018213e2ea545296058844e24030000808010444651319e01a2132754ee5210254e85d2a9c9ee5737964b65d2f0525c3a070ca61d2db338350cb2218200071, 0x94446200494d0a8206750167f2a9ecae592d974bc149703ba4ce862290d68050000802036737cc92788c40a0491c3100a000100dbe01671924f1188416090380c08080001c021f49, 0x802033c00400018700c00017b80800020080d9cdf3249e23318814009320f81502010000806df00b38c927]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 946323 775600 autsM_0 autsA_0 autsB_4 specs_4 [] 9 9 511 63 138 40 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 775600 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_0 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 260528) = true := by decide
private def ptags_5 : List Nat := [0x5e2810005e6710005e4710005e2710, 0x5e4910005e2910005e6810005e4810, 0x5a9310005ab210005a9210005e6910, 0x5e6618005e4618005e2618005ab310, 0x5e6818005e4818005a4818005e2818, 0x5a9218005e6918005e4918005e2918, 0x5e2520005ab318005a9318005ab218, 0x5e4720005e2720005e6520005e4520, 0x5a9220005e4920005e2920005e6720, 0x5e2628005ab320005a9320005ab220, 0x5e6628005a6628005e4628005a4628, 0x5e48280056482800524828005e2828, 0x5a9228005aa828005a8828005e6828, 0x5e2730005ab328005a9328005ab228, 0x5e6730005e47300056473000524730, 0x5ab230005a9230005aa730005a8730, 0x5ab238005a9238005ab330005a9330, 0x5ab240005a9240005ab338005a9338, 0x5ab248005a9248005ab340005a9340, 0xb10620108906201005ab348005a9348, 0xb14620109146201089462010b906201, 0x91882010b446201094462010b946201, 0xbd882010b9882010b18820109988201, 0xbd8a2010b44a20109c4a2010944a201, 0x9ca22010b44c20109c4c2010944c201, 0x91ca3010bd883010bd682010ad22201, 0x9ca230109c8e3010b9ca301099ca301, 0x9a0c4010920c4010bd683010ad22301, 0x924e5010bd684010bd904010ba0c401, 0xbd925010bd8e5010bd4e5010ba4e501, 0x8a506010bd685010ad2250109ca2501, 0x94506010ba5060109a5060109250601, 0xbd906010bd506010bd1060109c90601, 0xbd686010ad2260109ca26010bd92601, 0xba5070109a507010925070108a50701, 0xbd1070109c9070109c5070109450701, 0xbd6870109ca27010bd907010bd50701, 0x40bd689010bd6880109ca2801, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0x13c000001240000011400000094, 0x33400000174000001640000014c, 0x5740000056c0000056400000554, 0x5d4000005bc000005a400000594, 0x69c0000068400000674000005e4, 0x89400000774000006c4000006bc, 0x8f4000008dc000008bc000008ac, 0x9a4000009940000091400000904, 0x9f4000009e4000009cc000009b4, 0xa4400000a2c00000a1c000009fc, 0xbb400000abc00000ab400000a54, 0xce400000cd400000bcc00000bc4, 0xde400000dd400000d0c00000cfc, 0xefc00000ef400000dec]
private def c_5_0 : List Nat := [0xdc0034357adb0057dada00da6c1a1b6dda0018196dda0063d9d900d9863f4087d900414287d9000c640a0b650d000c0d650c00a2a9b7d8280e6aa200b7bf38d8, 0x7d4b954c04785f2de00034357a7b2d4c004b4c974b0095cc066495008cde531819136edf00758c30de003f402a872879a95f36377add00dc5fdc00db7936377b, 0xcd7cb863ceb9ddbabebbbdbc0b000a0b6665bfcc010a0001048c010075640c9524582add5d632825002425732400755c5a50dddf95e0e19500758c042d5de100, 0x4f1c1c001f751e1c791c004fab65004f1c5c0098a84f4f0075250a0b5f655c5a05dddb792c318125007526242779de2a6f65002c3170270026277326002d28, 0xb002d28cd7cb8ceb9babbbcbd1e0b640c63dd0b000a0b0b0061be1e001c2a301d2d28801d00aadb655f380a611d0075255caa651cde1d2a6f1c005c1c79271c, 0x5645d0013146c27300e9b5d004f9a30004f9927000a0b1c78604b1d1e066402058a25007e8b3c1e004d4e971d000a0c640a001c1d0baa5d79650a2c386386dd, 0xf6841003c2b692b00380ea7a342a460420006640241388d93a74c3c426859602126610ea3a441006718196e61004fa560004fa64200636241428741005d5506, 0x1a3b02505824201a001a1b6e1a0070298105645803938e204c26536129003b2993682126612900426359862b1059003b290f685900dc5d41551442632b863b29, 0xb0f6c15110e7c0b000a130f167d0f000a1410177e0b000aa9b7d828750a001c0b0adc25415955d9381a5a1b933c7026210a003b025820241b00d938293c2b93, 0x27300f28b6aab265b31013adb5ae141a51b00c2c317e0964b108052a7d0f00795edb0c5f0c004faf1a004f2214004fb413004fac1000a29bd90c5e622c0f000a, 0xa00a20ddc0ad938425503933b1b58206172530b1e091d7834357b0a00494a960b00a20a0b0f6a55086406091e0a000208058a0800a20dd90f28520f000b0aa2, 0xd9da0edc6a5538c0cad20ac1cb0f6410d002c3cfc9c513c6c70a004fc813004fc210004fd10f00a20dd9da0e6a38550a0203930a00a20dd90a6a0e575618196d, 0xdda2730180c0c000a0dd90c5c9c719d2d9e0c000abfc0ca0dda0cc1cbd95c1071c32dc41800a90c0e000d0c5f36377a0c00a20dd90a280c5f36377a0a00a20d, 0x1619923290968248396f7d2318000c6a0dda7515d6d7113516181992180043449419000a0c756a35160dda15d6d7117133969183473a6f7d2318007468161600, 0x8a6f231a000a0c756a187719160d54da15d6d711717b76460b84123e883d902e8a6f2317003f408812000b8f8b12176b0b000a0c6a0dda7515d6d71171187b34, 0xa0e0bbfd3015b5c14750700ccd3010701000a0dda0c756a15d6d7111877541916840b4645940b000a170c756a187719160dda15d6d71171121a2f91833e1600, 0xb01d90b00010c09000a14715b080800070108640309068b0800070d011514d5d414004f1f1500010bda0d00010d0b00bf0101000a07010b5b0100a8bf1f0b00, 0x13c6c705000a0d0c07095b7f9e119fa014684c0478054b8a0500044c647803068b4d4e97040061a12414000c0e0b9d0c000c0e0b9c0c000c0d300c000d270c00, 0x80a7f1000080505000a0e0d09070b017f0515c0ca93d2c1cb0f10d0c3cf11c555c603c76413c905000a070e0d010b5b05c0ca93d2c1cb030f10d064c3cfc9c5, 0x1cf0100030d101103000209550300070501026403020010070306040803000c8e9e080001050d10070809026403068b1d125820241104615304003b12851200, 0x1040d02d001000302890200040b0f0400020ed204000207150200020a5b020003]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 946323 260528 autsM_0 autsA_0 autsB_5 specs_5 [] 8 8 255 63 145 32 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 260528 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_0 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 1029792) = true := by decide
private def ptags_6 : List Nat := [0x5e2810005e6710005e4710005e2710, 0x564910005e2910005e6810005e4810, 0x5e9310005eb210005e6910005e4910, 0x5e6618005e4618005e2618005eb410, 0x5e6818005e4818005e2818005ea618, 0x5e8918005e6918005e4918005e2918, 0x5e2520005eb418005e9318005eb218, 0x5e4720005e2720005e6520005e4520, 0x5e6920005e4920005e2920005e6720, 0x5e2828005e6628005e4628005e2628, 0x5e9328005eb228005e6828005e4828, 0x5eb230005e6730005e4730005e2730, 0x5e9338005eb238005eb430005e9330, 0x5e9348005eb248005e9340005eb240, 0x89462010b90620108906201005eb448, 0xac462010a4462010b94620109146201, 0xac4a2010b9882010918820108988201, 0xa4a220109ca22010ac4c2010a44c201, 0xac4e3010b9ca30109c883010ace2201, 0xace23010a4a230109ca230109c8e301, 0x9c9040109c8c4010ba0c4010920c401, 0x9c925010ac525010ba4e5010924e501, 0xace25010a4a250109ca25010acd2501, 0xac506010a4506010ba5060109250601, 0xa49260109c926010ac5260109452601, 0x92507010ace26010a4a260109ca2601, 0x9c9270109c907010ac507010ba50701, 0x9c928010ace27010a4a270109ca2701, 0x9ca29010ace28010a4a280109ca2801, 0x114000000040ace29010a4a2901, 0x56c000005640000055400000334, 0xdd400000cc400000bb400000994]
private def c_6_0 : List Nat := [0x857b773a7c00851c1f7c7b7b00797a1c85003b430f8400014748050b5e493003466d2d8300020569480047480c4700017d01000f135e82007879800722153b81, 0x5a5b8447050952550f2e4b77005b2c773a5a1c5284302547460b5a008085078477007c56692c285a7f5b003a1c8405475a00773a3a005a5b2c2c008283843e, 0x95249550a0c026358312764454b180e3f0c003b4316195a50150e615b001017635a005b5a798007228407005a5b3a77227f3e167475385a00470b0949740a7f, 0x554513565e1f3433206f212f5353003a45563e1f47344855006d6e3434002c1c4500797d851f563800813a0c227f18163e2c1c0c00747538180081075b47050b, 0x440a256366310c00070c536d3b4856692c28057e47070001474805345e2d65663148000c0713195e69616d00612d656631610034336f4c2f0e6561000c07383a, 0x7c810884470b0c05524200302e46342d0c00813a227b7f3e0800074b292b69813a0826521c221857370700813a2b0c1d1c2242441857080800815b52470b0949, 0x3a185d22158440470b1300071307001319420f616916185a155013000713525e81163a18224200074253483b3e387b3a070081085b470b0902490a036c530007, 0x570f0007130d3f0f5e0d0007133c190f610f0016123f0007133c195078401a3a3f0d421f8443610d00344c33420056691628127a3c3c00717236160019078116, 0xd071613043b3e282c2b1d5c1e2a5406001604470b4906195602036b040004470b282c442b19000d07810f3b470b0949060a701300813a08224b181c45372b, 0x3026462c2506000d133b060801470b020c342d65663122000d0608070f6938221351342013002e341f137922001f2d4113005e5281083a4b221c45182b375708, 0x31276458392b5915003007130f3b0700060d18377662170e4e130030817f470b46074b0d070006154e4f1a0d0026252c0700070d0608133b224b6981470b095d, 0x7b3a0a0001470b020c342d65663107008107110f3b470b0902490a036c0300071330116111000607150d1318323766760e174e070007810f4b3b470b09490a63, 0x30756690b3c16043b282c261d5103000307695635292c2825736036325f0b0003070a0b0700060b302e342d672f104d0b0006611b4f0e6566310b003b3e38, 0x2c0528437e1c3a0b00034b080c810f3b194716050c000603080b3d2c2816057e55430c0003292b160428435c1d1e2a540b000306810d7f184337237617244a07, 0x1040f060003040b010a0100040308030003075e06430104000b040147050100030b06075e383a1f3433206f214a1a144f5412356a060006030c075e560b3c3d, 0x1020368010006040305030006040b02020004060109010004064706000181060006043b0400]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 480904 1029792 autsM_0 autsA_1 autsB_6 specs_6 [] 8 8 255 63 99 23 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1029792 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_1 hmB_6 chk_6

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
