import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 105120) = true := by decide
private def ptags_0 : List Nat := [0x4f663000780630002e0630002b063, 0xc03528b0c00f28b1003518b00037663, 0x5d47101803938b1003938b0c03928b, 0x5dc710005d871000598710005d6710, 0x5e2710005de7100051e710004de710, 0x526710005e4710005a471000564710, 0x5d6810005d481000568710005a6710, 0x5de8100055881000518810004d8810, 0x5e4810005a48100056481000520810, 0x51891000568810005a681000526810, 0x5a491000564910005e2910005de910, 0x568910005a691000526910005e4910, 0x598a1000518a1000596a1000516a10, 0x5a6b1000526b1000568a1000526a10, 0x5a0c10004e0c10004dec1000568b10, 0x4ded1000568c10005a6c1000526c10, 0x526d1000560d10004e0d10005ded10, 0x526f10005a6e1000526e10005a6d10, 0x5a70100052701000568f10005a6f10, 0x594618005146180045461800569010, 0x4dc6180055a6180045861800456618, 0x4606180059e6180055e6180045e618, 0x5a461800564618005e261800560618, 0x568618005a661800526618005e4618, 0x458818005548180051481800454818, 0x5e2818004608180055c8180045a818, 0x526818005e4818005a481800564818, 0x4d49180045491800568818005a6818, 0x4da9180045a9180045891800456918, 0x5a491800564918005e291800460918, 0x568918005a691800526918005e4918, 0x564a1800598a1800558a1800516a18, 0x568a18005a6a1800526a18005a4a18, 0x526b1800564b180045cb180049ab18, 0x460c180045ec1800568b18005a6b18, 0x4ded1800568c18005a6c1800526c18, 0x564d18005a0d1800560d180059ed18, 0x51ee1800568d18005a6d1800526d18, 0x5a6e1800526e1800564e18005a0e18, 0x526f18005a4f1800564f1800568e18, 0x5270180056501800568f18005a6f18, 0x5145200045452000569018005a7018, 0x4d8520004585200059652000456520, 0x45e5200045c5200059852000518520, 0x5a452000564520005e252000460520, 0x568520005a652000526520005e4520, 0x4de7200059a7200045a72000516720, 0x5a472000564720005e2720005a0720, 0x568720005a672000526720005e4720, 0x45a920004589200045692000454920, 0x5a492000564920005e292000460920, 0x568920005a692000526920005e4920, 0x518a2000458a2000516a2000456a20, 0x5a6a2000526a20005a4a2000564a20, 0x526b2000564b200045cb2000568a20, 0x460c200045ec2000568b20005a6b20, 0x5a6c2000526c20005a4c2000564c20, 0x526d20005a4d20004ded2000568c20, 0x526e2000460e2000568d20005a6d20, 0x5a4f2000564f2000568e20005a6e20, 0x56502000568f20005a6f2000526f20, 0x45662800569020005a702000527020, 0x45c628005586280045862800596628, 0x564628005e2628004606280045e628, 0x5a662800526628005e4628005a4628, 0x45a828005548280045482800568628, 0x5a482800564828005e282800460828, 0x568828005a682800526828005e4828, 0x568a28005a6a2800598a2800458a28, 0x568b280055cb28004dcb280045cb28, 0x568c28005a6c28005a0c2800460c28, 0x5a6e2800568d28005a6d2800560d28, 0x568f28005a6f2800526f2800568e28, 0x5967300055673000569028005a7028, 0x55e7300045e7300059873000558730, 0x5a473000564730005e27300059e730, 0x568730005a673000526730005e4730, 0x598a3000458a3000516a3000456a30, 0x51ab30005a6a30005a4a30005e2a30, 0x55ec300045ec30005e2b300059ab30, 0x5ded30005a6c30005e2c3000460c30, 0x568d30005a6d30005e2d3000560d30, 0x5a6e30005e2e3000560e3000460e30, 0x5a7030005e3030005a6f30005e2f30, 0x518a3800458a38005d6a3800569030, 0x5a6a38005e4a38005e2a3800598a38, 0x5e4b3800564b38005e2b3800568a38, 0x5a6c38005e4c38005e2c3800568b38, 0x5e4d3800564d38005e2d3800568c38, 0x5e2e3800460e3800568d38005a6d38, 0x5e2f3800568e38005a6e38005e4e38, 0x5a6f38005e4f38005a4f3800564f38, 0x5e503800565038005e303800568f38, 0x598a4000458a4000569038005a7038, 0x460c40005e2b40005e4a40005e2a40, 0x5e4d40005e2d4000460d40005e2c40, 0x5e4f40005e2f40005e4e40005e2e40, 0x5e2a4800458a4800565040005e3040, 0x5e2c4800460c48005e2b48005e4a48, 0x5e4d48005e2d4800460d48005ded48, 0x5e2f48005e4e48005e2e4800460e48, 0x564b50005e2b50005e3048005e4f48, 0x568b5000526b50005e4b50005a4b50, 0x5e4c50005a4c5000564c50005e2c50, 0x5e2d5800568c50005a6c5000526c50, 0x526d58005e4d58005a4d5800564d58, 0x564e58005e2e5800568d58005a6d58, 0x5a6e5800526e58005e4e58005a4e58, 0x5a4f6000564f60005e2f6000568e58, 0x568f60005a6f6000526f60005e4f60, 0x5e5060005a506000565060005e3060, 0x5e2f6800569060005a706000527060, 0x526f68005e4f68005a4f6800564f68, 0x565068005e306800568f68005a6f68, 0x5a706800527068005e5068005a5068, 0x5a4f7000564f70005e2f7000569068, 0x568f70005a6f7000526f70005e4f70, 0x5e5070005a507000565070005e3070, 0x890620100569070005a707000527070, 0xa9062010a1062010990620109106201, 0x9146201089462010b9062010b106201, 0xb1462010a9462010a14620109946201, 0xa44620109c46201094462010b946201, 0x9188201089882010b4462010ac46201, 0xb1882010a9882010a18820109988201, 0xbd482010bd082010bcc82010b988201, 0xa44a20109c4a2010944a2010bd88201, 0xa48a20109c8a2010b44a2010ac4a201, 0xbd8a2010bd4a2010bd0a2010bcca201, 0xac4c2010a44c20109c4c2010944c201, 0xbd8c2010bd4c2010bd0c2010b44c201, 0xb5222010ace22010a4a220109ca2201, 0xbcc83010a4883010bdaa2010b562201, 0x91ca3010bd883010bd483010bd08301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd0a3010bcca30109c8a3010b9ca301, 0xac4e3010944e3010bd8a3010bd4a301, 0xacce3010a48e30109c8e3010b44e301, 0xb54e3010bd0e3010b50e3010bcce301, 0xa4a230109ca23010bd8e3010bd4e301, 0xbd663010b5623010b5223010ace2301, 0x9a0c4010920c4010bdaa3010bda8301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb54c4010bd0c4010bccc40109c8c401, 0xa49040109c904010bd8c4010bd4c401, 0xbd504010b5504010bd104010bcd0401, 0xb5624010ace24010a4a24010bd90401, 0x8a4e5010bdaa4010bda84010bd66401, 0xaa4e5010a24e50109a4e5010924e501, 0xa48e50109c8e5010ba4e5010b24e501, 0xbd0e5010b50e5010bcce5010acce501, 0xb4525010bd8e5010bd4e5010b54e501, 0xbcd25010acd25010a49250109c92501, 0xbd925010bd525010b5525010bd12501, 0xb5225010ace25010a4a250109ca2501, 0xbdaa5010bda85010bd665010b562501, 0xa25060109a506010925060108a50601, 0xac506010ba506010b2506010aa50601, 0xacd06010a49060109c906010b450601, 0xbd906010bd506010b5106010bcd0601, 0xac526010a45260109c5260109452601, 0xacd26010a49260109c926010b452601, 0xb5526010bd126010b5126010bcd2601, 0xa4a260109ca26010bd926010bd52601, 0xbd666010b5626010b5226010ace2601, 0x9a50701092507010bdaa6010bda8601, 0xba507010b2507010aa507010a250701, 0xacd07010a49070109c9070109450701, 0xb5507010bd107010b5107010bcd0701, 0xac52701094527010bd907010bd50701, 0xbcd27010acd27010a49270109c92701, 0x9ca27010b5527010bd127010b512701, 0xb5627010b5227010ace27010a4a2701, 0x94528010bdaa7010bda87010bd66701, 0xbcd28010acd28010a49280109c92801, 0x9ca28010bd928010b5528010b512801, 0xb5628010b5228010ace28010a4a2801, 0x9ca29010bdaa8010bda88010bd66801, 0xb5629010b5229010ace29010a4a2901, 0x6a883110bdaa9010bda89010bd66901, 0x62c83110828831107a8831107288311, 0x734831106b08311082c831107ac8311, 0x7aca311062ca31106a8a311083c8311, 0x83d431107354311083ca311082ca311, 0x6a8c4110ab583110935831109316311, 0x82cc41107acc411062cc41107a8c411, 0x7354411083cc4110734c41106b0c411, 0x83d44110ab944110b3544110ab54411, 0x83d64110b3164110ab164110abd4411, 0x73584110b4164110ac164110b3d6411, 0x73545110b41e4110b3984110ab58411, 0xb31651109316511083d45110ab54511, 0xab5851107358511093d6511083d6511, 0x9358611094166110735461109398511, 0xbc14419083d44190bb5441907354419, 0xbb58419073584190bc164190bb16419, 0xbb545190728e5190bc1e4190bb98419, 0xb354719073547190bc165190bc14519, 0x7358719083d671909316719083d4719, 0x82906210b41e7190ab9a7190ab58719, 0xbb986210bb166210bc14621062d0621, 0x7358821083d68210ac1482107354821, 0x729272906a927290b41e8210ab98821, 0x9c1672909c1472906b1272908292729, 0x9b58929073589290b35492907354929, 0x62d283108292831072928310b398929, 0x731283106b12831082d283107ad2831, 0x83d4931083d4831083d283107352831, 0xb5209310a41e93109c1693109b16931, 0x62d28390829283907a9283907292839, 0x731283906b12839082d283907ad2839, 0x9b16839083d4839083d283907352839, 0xab549390735493909b9883909c16839, 0xb41e93907358939083d69390b414939, 0xabd6941083d6941083d494107354941, 0xab9a9410b3989410ab9894107358941, 0x521820004a182000421820003a182, 0x439820006a182000621820005a182, 0x639820005b982000539820004b982, 0x6c9820005c982000541820004c182, 0x542020004c2020006e1820006d982, 0x65a020006d2020006ca020005ca02, 0x4b282000432820006e2020006da02, 0x6b282000632820005b28200053282, 0x5ba8200053a820004ba8200043a82, 0x5ca82000542820004c28200063a82, 0x43b020006e2820006da820006ca82, 0x6cb020005cb02000543020004c302, 0x6db0200065b020006d30200065302, 0x5cb82000543820004c3820006e302, 0x6e5020006dc8200065b8200065382, 0x5390a0004b90a0004390a0006e582, 0x5410a0004c10a0006390a0005b90a, 0x6590a0006d10a0006c90a0005c90a, 0x4328a0003b28a0006e10a0006d90a, 0x6328a0005b28a0005328a0004b28a, 0x53a8a0004ba8a00043a8a0006b28a, 0x5428a0004c28a00063a8a0005ba8a, 0x6d28a0006528a0006ca8a0005ca8a, 0x4c30a0006e28a0006da8a00065a8a, 0x6530a0006cb0a0005cb0a0005430a, 0x6e30a0006db0a00065b0a0006d30a, 0x6538a0005cb8a0005438a0004c38a, 0x6e58a0006e50a0006dc8a00065b8a, 0x521920004a192000421920003a192, 0x439920006a192000621920005a192, 0x541920004c192000639920005b992, 0x6d192000651920006c9920005c992, 0x5ca120004c2120006e1920006d992, 0x65a120006d212000652120006ca12, 0x543920004c3920006e2120006da12, 0x6dc9200065b92000653920005cb92, 0x4ba1a00043a1a0006e5920006e512, 0x4c21a00063a1a0005ba1a00053a1a, 0x6521a0006ca1a0005ca1a0005421a, 0x6e21a0006da1a00065a1a0006d21a, 0x6539a0005cb9a0005439a0004c39a, 0x6e59a0006e51a0006dc9a00065b9a, 0x65ba2000653a2000543a20004c3a2, 0x5432a0006e5a20006e5220006dca2, 0x6e32a0006db2a0006d32a0006532a, 0x653aa0005cbaa000543aa0004c3aa, 0x6e5aa0006e52a0006dcaa00065baa, 0x6e5320006dcb2000653b20004c3b2, 0x240000000c000000040006e5b2, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xb4000000a40000009c00000094, 0x12400000114000000c4000000bc, 0x1640000014c000001440000013c, 0x1a4000001940000017c00000174, 0x334000001d4000001c4000001ac, 0x56c000005640000055c00000554, 0x59c000005940000058c00000574, 0x5e4000005d4000005bc000005a4, 0x674000005fc000005f4000005ec, 0x6bc0000069c000006840000067c, 0x7940000078400000774000006c4, 0x89c00000894000007bc000007ac, 0x8dc000008c4000008b4000008a4, 0x994000009140000090c000008ec, 0x9b4000009ac000009a40000099c, 0x9fc000009f4000009e4000009cc, 0xa4400000a2c00000a1c00000a14, 0xa6c00000a6400000a5c00000a54, 0xac400000abc00000ab400000aac, 0xb0c00000af400000aec00000adc, 0xb6400000b5400000b3c00000b24, 0xbd400000bcc00000bc400000bb4, 0xc1400000c0400000bec00000be4, 0xcdc00000cd400000c2c00000c1c, 0xd0c00000cfc00000cf400000ce4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xff400000efc00000ef400000e64, 0x102c000010240000101400000ffc, 0x10540000104c0000104400001034, 0x110400001084000010740000105c, 0x11240000111c000011140000110c, 0x11440000113c000011340000112c, 0x116c000011640000115c00001154, 0x11940000118c0000118400001174, 0x122c000012240000121c00001214, 0x12640000125c0000124c00001234, 0x13340000132c0000132400001274, 0x13540000134c000013440000133c, 0x139c000013940000137400001364, 0x13c4000013bc000013b4000013a4, 0x143c000013e4000013dc000013d4, 0x14640000145c0000145400001444, 0x14b40000149c000014840000146c, 0x14e4000014d4000014cc000014c4, 0x150c00001504000014f4000014ec, 0x15640000155c000015540000154c, 0x165c000016540000158c00001584, 0x176c000017640000168400001674, 0x178c000017840000177c00001774, 0x17ac000017a40000179c00001794]
private def c_0_0 : List Nat := [0x9d400254401804fce02bf693a73e0d49e000710e2c1893a0024ec9e75600001bab0060024e3ab7560025cceb9d13a4000039a86aceacd6763360e74e800130a72ce89d93b64e4ee0073a6750030012e67ccfa0012a6564f9, 0x6cb3b4004a89552b6574057ee694d6bd09da000eaca87e700a009d893ceb0d74ec359030d6bf679e6aa4f000950f39e81a935afde76000951006013f393e745d5c9e9d506a0e49d3a0fde4f000951009f99cf38d0320c1d0, 0x13f27ecbc9780025ccaa9fa0025cca99f800001c9e93c000eaca89552b64f4ae3b13ba7d9d1838704e7bf693c002544aa95b2b8e11d07ef3ec004a89552b6573ac9da6ba770009512aa56cae6f6eb2769a67a0660d29ac, 0x4bd2ec004bb52c4025ea424ba2d27e0001804c1214bd0004c080ab74ba304599004832ec003cb79c6ae5d0009572f6558009572ac004ab9560025d4bb9572ac004b99772ec004bc9752f0004b99752e8004bc9780025e4bc, 0x8451322245288b14e23c5489312e254fd0004c02e22e9fc0014a2962601715b2b74382fc809049f89053481503483a204911643292b4fd000780f985b9f80025d931204add2f0c02602cc802409760025da962013f0608b5, 0x3c88350705c4384113082f05c8455d027a040025dcff56ead4604bd3e80580ca0d881246800ca4ad404004419022c88523ca0000098ab71804c0fa0163c93f42d85d45b3fc004fd0ba874814fe5263fe209e33f510e28455, 0xa5c5fa5416740898ab71804c0fa0163c93f42d85d45b408002973ea96c60130485408005024a8a5d5bab402e050f220d41c16d1605c52a4153102e4c2aad5c81804a96d5110f4b60014d297528a58982af56ead00b814, 0x56ead00b8143c87e906a0ea061710e22c0b6a508226105c9895d025580429370b82209391faa0030ab51502f19e178f72140d14080023c52c9094a85b436415310301a00b8f6a615720956090a0d09bd0aa3416e1791f503, 0x288351e2954a686817503a0941a7e2160601e52da000012ee7fd0118290a81505197418000c0198abe828000d41ad5123404a17939d04000a582da3c52ab3544a8e0601783c4fc46940835d030014094b8bf9fe7d51e4bd, 0xf698930aab5300c0680253da85561c220bc4291f26f010800002960b68a14aa1b20a8b1214fc49a85a8387b05ca3931079a0e00155a520602dd31503a0e0010e2550f140c004bba033fc609f502e8025ea963c816d162b4, 0x42e8d41723c05e33cf72148441793a23f04a0256126e214024000cba0aabcf082fa02001308cba0ab350b87997a0025dcff52ca56808c13ea8f25ea4202ead0f20140b6835161fa41c86c82a000308a283d060d41ad3b078, 0x3e6055004fd3c8905279021802d12fa590000245f92f26230520a000012ec048090013fd0013056ead0609f547805c0a1e43f48350705c4388b02da944824125e82ea0298a8106b0d28d404aad0309650c8b80bc8fc04800, 0x4de9695a90b2202d94bac153e9183401a8667dd0702d9760005aa564e033485a974b2000808b44808000000925e2fcf98154013f4f225916b2ed2f8c0260900048000124bc5f9f302a8027e9e42022d1204bb000024978bf, 0x1102208b29fa00004a594a28611d1f348293d2685d186330f121656a1a43ba8c598b3c2e02a9768d50706e034a7e5e80005a1e4669e29760011d0094009665da414be4092c8004747cc04a5948293d269021868752b270, 0x9fa90527a4d97a1745ba1d45c9a42e0ff526964000cd4ad3f6810b23f53fd678781980b0f0cfd001088ee5020000252ca5143140e5e8cda0295a8080019b3f6808b2844772808003f47fa7f82c59f4040002b0ee32cf04ff, 0xd21dd67a8c5992ec2e02a41a8891aa0e16e1b92ba9f0314040024f4828e8049024309442e8cc3c48583487759ea31664bb0b80a8fd20d46b40a2d20e1fe1ba2bac153e42a2c81858d1614f0263dd2f4000094b286128d01, 0x47402520a4f49b2f680a004e09bc8591052eb04662554d030d5812e527159489ef8af4191305f44541cf1a600ed2f40045a8b31611805e4e88e43d0074a541c0005d0b888a8300097a93527a414740250c2510ba330f4a16, 0x220a5d60a9f19a9a0662404982f9584448c919a21c5a8b341e3882b058a350850603488d544588d11a6384578d51be3646e40000015acf1981e0161e1a12002810be560ac683d0800083507018a0e0022046417d40400259, 0x88690111c3486a16e1ba334490e02e134872a492c800a0511221c768cd08e344778491a6384258d51ae3646f8dc900000093e68e92ccbda0340a840be0451114bc4319a2ca84a00430800004bd4b28e8f98094009c13790b, 0x58233016a5559cb3c6182b44c83c360253be798670b64a51ac002000122f95421816a4012b27019a4045a297476431540004000267e2a816a9467eaa80000250ea5619aa5d2886b04440162ac74dc9c087aa800140958c44, 0xba1ac8090c5011ac000cd9fa9585ac6e0008002dcfc01293d0b05d4781ad4b8cc0f2b39678308d6002812000131c52caa849e93635cfc0b68582e9f54780914bcbba12aa0000094304005a26d4e0408faa3c21409160297, 0x16893e808ca4ac8000044020540235800400026812a88d6860f51008470923724f1689c13690284b0991e42821a42a1529d5500010720da102d50ea560ec335642c905d1b8002a841c80004c6ba111b94ba5116a4010ea70, 0x8840010000989f0ce2044188515a3249188b11a24c4a89713a358b34e04045a23b218a5c65a6719a0a83b1e255000004c4f400aa219c4088310a2b4649032463ac458f111a3cc498f712a3e44b8fb1fa3fc8089c40235a70, 0x131185a9024784354b8cb4a8aa10720d49c9086210153e9b41290a58113800200166aa10720d0129b9381011688ecfa10c21ea5d4f0cba0e06533a9f566ad866a4225ca4d494424e6aec8182743479c304460000b817aad, 0xb6065462914ae4123e000a071ee3d8008ea4291e0ff8f60654f02504cb1a3d8003d08242e47b000b01608258ea002272360b61a53ac6b0001703527689c001000091671185a9024784354b8cb89c2d06626688c001000b3, 0x8fa0028145a430945678798d71d62c90a4783fe2bc588f71f14daaf8fa1711b2350b69d50406e034a7e3e0005188254905b04c4d0f6ac553e09e3e800430945678798d71f02e2764120980ca9e8f80010c25159e1e51b1ee, 0xda0691ca155188a03047f00086128acf0f31ad4fa5804aa780c8c34228e0139334eaaec2d82e442a2882c7e000835072184a2b3c3cc6b8ea7e92aa9b8fb41d4fa5855a0941727357602d10a6e0b64114600b00095d4f10f, 0x80004c464a232d541fa430839068cc59e3343cc6b8f802e3f5074aea7812c7f4ecaf42e02e4448d88205b5111f8002a841c83404c46430801288cb198b3c3cc6b3f43363e00b8fd41d4f0258fa0993826f4448445c05c, 0x2188ee2300016a40886a3c88c0010c2511972ee84acf4220b1540004000255420d88c861288cb8fc02c3c1e105eb346687942e02c0047e40002623251196aa0fd21841c835678cd0f31f10bc6b0161711d9f40320994f00b, 0x1669528147159eb31330cd05a4045a24e484788fca3b518310810764b2a7d13a6e40678d1790f53c7d929a020f409d5d9f600001d1c1f6206065492b625c7d8004bb8fcb3e3f8001980b03c1e18fc001000b388c9c0808b4, 0x86710220c568c920648c658e11a237c698db1aa3600900002d000095502ce23297196950fb0cc058784fa2114204040d2704daa7c5a90249c7e51e02d214b35604750f6794ef10e19c94cfb000016025002a888ca5c65c7f, 0x4eaaad03910034a7d4600086710220c568c920648c658e11a237c698db1aa362590007e54b82404408d63a000000b41602b59e7e40045641316e2f27150b1741623045eb216487a3ec0022b1dd40a0240580001202e389f6, 0x5509c137900410a441585e4ea9d08828c0011c52c901526825491000581802f26e4ec86d0310f268a795681955000238a5951840549a095244001605e4dc9d93990f51800238a594e09bd02100058a4d042914aa0ac9985e, 0x17c2d4862564e43355400085b0be18a66000a4a2b20943078d1822f3ec1783028f40c7b48021b2689994baaa0461e954a730321b1511f600115904a00524179479ef0580ad3b2cf4cc4306528c3ea409330008e29654607a, 0x4e09a08002c51a84415c460004085910a479100004563df08e12425526a4a21c448b717213c298570b15426d3fa9ad04a8f2069aa192661688ec862720580acfca8559e3343b1e255000082a6a4d8402192661662d127a3b, 0x4060ae348004e08108002c416b3015c690011c52ca40a051954bc688ca0023425617c4b8faa3c0491a0000761947890e82425c8f234000a051781687619478a328004ac4ba2345e00111880a8e52c0b0802114ce0ae23000, 0x2cade2d0008ac4bc0aa088b200149a18200a4a2b45b3ce7f4302308b915e2c0008e29668145a8b202611a408b10922bc268510ae1642d43110232c929292564b4979312662f02d3d216a34c570011a480a0c52c0b0802cc, 0x4564d0992b58d80003005b43089c801344a80ad4b822046b1c868683d31b0004568b7171048688caa5c1602b50ab3c3b46a00008811ac78ca0022b1ef8b24c62d4590002f80b9f58b40022cc5a56e4c22c8008aca4d0492f, 0xc0abd079fd20a9a8fe21a2010c89a01856a2f8fc0b385b0be18aaf001158f7c2384909621c448b717104c6c8b20580aab717c788344654e40b015aaf55e00149a920c1158f7c2384909621c448b717104c6c51f1a8f10be, 0x55115c8045840c802351e23ec00149456412a4cf78093ba78e21c448b22fa3520055e86d1a23626889d5b05e40c0654107a0f6b39428ca40c0022b1ef558a086528200115a2dc5c3df08e1242588711213c298570b149293, 0x4791701223045eb016086c85e00147a900bcabc004568b67be11c5c48109212c278530ae1620651ea421926650441459a6c3f84105a1fb49e2d45f25c4b4061428004d69b48228200040080a6d40c0010c4568b6824fb45c, 0x8569a93642c864998598b449e2d45f4314aca04651f60003045a8cd4ad0c40023045eabd578008ad16497ab426005904a85001158f7c714307d9429e34608bd579002030bd380b23ec000049dd8ad16cf7a704da40a201f5, 0xbe81cf7233438800999f5204aa13a07a5531014620700040085a084ea0ae2000004e1b13aaa00561f00d2aa5500022b00b3ec821498158b24c15a28500115a2d9ef3eca1547a9055f08e2e2a884909613c435050a622105, 0x17ca4d0c10141116e2e4573fc9814bc655501a10ea6000119486aa80000b015a6059e329300004469014600043115a2da9341040503c5c8ae7f9001e20d11954b82c0569816787640e0010c2932030bd48c564108c11785e, 0x526a45412084310c9330b34740893902b508981278b41987f967a000ec7894180016a2f866a564c0000059f6522a4e2b1ef50b1c503a8c17c980f1a3045e2c82f05f4ac8cc652845061f1038008ac7bc059f650a81e38a8c, 0x52281d482af8471721242584f10d414298890ae162835090c942a6616b0c460a1d4aca043b00b0010c9330b347493c110c01689c92a8cc50a00134a6a206a10004568b681d57c5c3df08e1242588711213c298570b0059f6, 0x167bd2b0be02e7a435a6642280c1190b58e9c40045640aa3c0ac65568ac9049334cc0022b1ef16a30618a56502329038008ac8163180b8b67bc652814e20b43c9e916478e3145d8c317e301f600115a2d9ef0167d949a08, 0x461a563a81000090359e24e20011ba7240e998004ff8fe81c0045640aa414780b3de7d903c745091c85925617c3040ba4046e7a435a664227b41186958e7d80020746f158f7a7116443621a9c8882f90380040e8de2b205, 0x3df17141c2584f10e14c448570b15400001715a2d9ef51ea41029f64cc9c540c5c50709613c435090a622432856a16161f60010b61743050a00211c2450600005c5640a999408228cab1cf706a50200005c5640a999089ed, 0x130b5540770b69d5498690b8b051906e84600128a9721aabc0000b8ac7d804c2d55078c852248b2835074754f28cc2d8694f09e00000b0b81a93ca7900002cfb00985aaa112a930b64bd122240004c02e22544a0022b45b, 0xef158f69e055032e16c2400002e2b1ef50a0248142d478aa0591e384600005c32502a155428500002e2b1ef4f0a4102a8f4cc43538a841649e00027855e02e2b00985aaa0f190a8468c5198780b89e53b2c00da9e00000b, 0x41c8351680b0130b5541e33de8f13b8be1643290e879590b241742900002e2b1ef0ef09015a0541a8380483085aaa0f1a331641e02e23c89c8253b22d2051ee3e818032ab6138003ec02c9885d9fca4c2d92f45a8b40000b, 0x85aaa22b1ef3c62c91e05d45a945421e20b6a4d042750b87b9191f90dc8350729f58d1ee83c7d4100023587846616c34a755080022b1ef520a3d40a84507095408008ac7be13c234a30a516c4447910c59427001158fb459, 0x2187f9480004789dc65284001104fd44c502000ee4224102c87fa3c4f0001044333b878c590ff478770004563de02d3c42384ea0404c2d55078c5923c45a175289e24108cc3c2cf05a8350747c41000005a7884f08d40809, 0x25c4082d29c19478a11a0d41d09e172455429e80c2b6186064999f43b80010720d04aa8d6350704cad50881a85c00220c2758ab1c1310c3fd09c004412167f536827218b1a138008820b53929058e088859fd84600220823, 0x53c9e0001e288283906a7856ead80d5073faa61148b305c0bd451f32688b80022e45217d14800032ad54f0bf18093d3c0008827f85a1f449ea08599e2000820ee4224f110621c508ab112294458a711e2a44989512d40a84, 0x1989b12aabd2060641725250400136a821688ed4100046e9ca208cb166950fe8bf034a7d170008828351bc55a0478e21c448a114a29c5488b11e24c4a896a053d1e245c4b93c24f4842cd411e20008dd390b41989540c8c0, 0x4a8788000b41983012aa2e00082220c55a0478e21c448a114a29c5488b11e24c4a896a04ee10d46e2d53920d41d1d4341e204a9ed1724f1687f8132828467880024f1683313626d57a414171f35100c2118005042cd278b4, 0x528a5880a6c3fc2e12223f2067ee118192608654f05e04a77e17800a06954ee82c846001272422029b1368b8504000ee208883156811e3887112284528a715222c4789312a25a8121a9c91b8b53c513627a2e49e32c598bf, 0x52aa588012f4d69b50d8b70b61811f1dd2071690d2b52650c4002823ea026209e385e7f535a6d16e40521a3e52aa58879034ec7f21802d0569516681a43494c2f1de05d0bc0000941a7763a8780b61a11b43000002620900, 0x89e95480a29000a50f2218260ad95b8153e683d088bf18892909c3245313d0f22f2089541602f590ab03b44f0001782fa3f4382c88226989e0001602f590ab03b44d000864f2c32880000990183e50c80000988340a21c44, 0x56c878002965291008221c0b88be110b556e9755a0be3ea9040b9dd3c82cc5a80052ca52201044381710f0bf3e69040a8c13c897c5a8b50009294b29445e7740aa0b02e8a52f9012088790f00052ca528020f4230c914c4d, 0x4681a2414830b4a594a1032668652e80005c0c107a4a000a509821c56c17c5aa2900082220c55a0478e21c448a114a29c5488b11e24c4a896a04f110201277086a8285eabe18a062024c14a26c4da8705c05c0be7745ac5a, 0x4888a557c23266ab14f25d504438129fb45200281443889116239e33f8839081df3e4a096702f0587ec81a915291262544b898434812725040003d07c4681a2414830b4a5081c405040014e1e355cad9251fc3be7c83d07c, 0x3f800166aca194a08002ae206a24872c00d08ac3007a4688ac0002b060839360002689515a82ba0e97400441a048222a9e3887112284528a71510f0ca17d11623c4989512d409e2204024ee10d40c4054a28d4d89b4ff0b8, 0x3c4408049dc21a8785f0ca452a554b1004d69b4fe2af25e9510dab756a16c301dd426058682103e8ab80c0b72647c5098004d7104fea8e52ca56814438882f8f1a5d55c9b12a12f53e8ad411fc4350c01707a058778fa0cf, 0x4827cd4b0be2024c10e2b70b8054ee9f100002620d02887110fea6b4da4054aa9625e9510d85b3bb1695bab502c840fa0308622dd5d0ca486ab8129323e27c400208883156811e3887112284528a715222c4789312a25a81, 0x4d69b4fe24f49a2dc81000883408651fc3f800004c41a0510e222413e6a514b0be194405469fe0569b211a0e55c4cc0d2b543c00109a08883156811e3887112284528a715222c4789312a25a813c4408049dc21aabcf8900, 0x3f8000ee10221520506a0e8ea434f21e24227b434ac2588098f880020477085481a051ea3cc8b410a0e4647884d1da1442a3c4000ee20888278e21c50a051562245288b14e23c5489312a25a8121a788812133e287903100, 0xd21dd612c44a88181306a4227a00d10f53298c171fc0008350702540c000f3a360d4b11618273f8000ee10221520506a0e8ea434f206b3e27f0138695868d8351f10007708110a9028350747521a790f12c2588098351ee, 0x42209e3a82b588951469eb25ea0d4ec268550a10f0004104087f9dc215206810b23eab0160a0605aa594702c42084413c75056b112a1eb25ea0d4ec268550a1098003dc7ac369eb0007708110a9028350747521a790359fc, 0x426878161f959e83cf38260eea6d0c13042600004a082043fcee10a903408591f521ab0160a0605a84c80a1e8460b0fc93059eb39079e753a0943e42a3d90a141c2621a001041021fe77085481a042c8faac058281816a10, 0xa042c8fa9fc0488dd6002d8ea840161f904cb3d671e753632c3e01949a77cf30ce16c948868003b84088548121a84d06a0e3c91d435a1e46d1383c10d0001a43b85b4ea8780010d4104087f9dc215206810b23ea0b4122c0, 0x204429040ff903408591f5048b056020f0567e508027588a68f5815506a761342a8507f0002082043fcee10a903408591f53f8091602c121a83c159f94a88400a82753ab12151eb850a0e1310d000434ee2082043fc85481, 0x3d91d413a0f3f2000ee1022148207fc81a042c8fa9f1048b05601e23da8c51986c0da7b1620273f200086a082043fcee10a903408591f5048b01609fc8ea840161f904cb114d91002c7994e86e8547b61428384c434001dc, 0x283fc002083b84087f90a903408591f53c47c41210d580abc0b9f95887f00aab702c840f5c75164000ee1022147e5622081ff206810b23ea7c4122c042283c131fc0007e4ee1022148207fc81a042c8fa9f1048b04f106e, 0x41e8453725605aa5c1182458cb1cfc86e542438129e63cc000592564e084507a030320b5532972187e40010da047c40010d8ec7880010d8cc77000456214434004339032447f9022140003b0680b49dc810001647a50ec64, 0x86f0e109a2987898c002c05824392e8002154081110c58eb10344343c70d61bc384268a61e22b00002e1fc3987c84e1ea290010ea1da130000b54b82221809163a080002c92e1fc3f80005901a420809001fc0002c9019e7, 0x4530f14e0001649b93829746e0b080a814ecb0087a9c000a061ca810004b909a1d8790f42ec3e87ea04000b2215408970be4787d53602452e0b62326d0007c11b8244d80005926e4e043887ac64d6000855020d10d0f1c35, 0x4ba98d35aa153e7e404a7a4f64c8fc80016442a38a8c4dc86136a564148450182d52e08c122c63f2439509f90002c93710a43a9780d210400a7105134206a51050002151c546218a0416a1a1e386b0de1c21353808811ac4, 0x215408970be4787d52782452e32c16a673f80005910a8e2a31372704314090ea564bc798fe208456a5c15a5d4c69ad629f904e840162cc1947dd011f9000915628b604e8090100016442a38a8c43a9b90c1e64bc7f13822b, 0x2c933a2b000435001fc05a0b10120859eb39254244144b9472892087f0000b24c8828000b24d0820000b24ac8080010d40083d4ba5104808e13ac784a42cfc9e70d27f0000b24e0860854715187e5369fc1687e4000b2, 0xf49a94ea6b3bc0005922053a00086a3c4bc7a0ff1050f69ad1fa9c3bc2d8f400016487d4e0003e2a0e12c26850091338684050a80ba9d4d60021128384a4283b06891922d338001649bd2f00048aa2c82a4a0002c932a45, 0x17ca0cfe211056b3d66a2b25ca352502e3d07791f0ce19e938ef0003e243541c714807f10882b05a8089728d17c8f167acd4560b8ef1e53f61e83da6b46a7780010d3e31c52002d4042f89723c2089094a8b7198414ef26d, 0x92f2564b1de0002c90e9fb000434f8a838e2900fe2113bd2654ba5104808963a9084b098f44289252621549492f2564b1de0002ca341e80007c486a838e2900fe21105a0ad679de016aa23f42d3bc000869f18e290016a02, 0xa0520a45c754db20e4248c91b21a47a909151a244c873fc7e8861fe00140a22490886a40001ee0da1a917a6d00009c112c14940008681742283c0b47504808d531fc0007c4869de02e7ed0102d0ed2664949a93124e4a49b, 0x4e47f0981e152ca546193247c868000b22648c50d1052069b8990000c01791a2310ec8c4001e13e8170f08003e2a11529fc044a94000b243a9582e8794e47f00010d02e778fe01556e059252c45847acff1eb0002c813210, 0x4ac87465079590b24171ef0007c4868174040b4ef1e38690d61bc388788a50d21141e7b40b25f56c06152aac04808d5321a0009c8fe05b528a58822ac0002c92d2a50002c92fa5f0007c40ba021940b40aab756a05952824, 0x2607b919a1c46416c80a91482411372af05d109565071708651f85e3de001322610f2abc0045641c8351680b3ec02616aa85268254905b25e7b50d90020aab01703059aaac3c8194b6ab8002654c41e556000017158f78be, 0x500a000010d0160b50d07859e0ae122ba0007b91982c0eeb3d0d0003e2434ef1e38690d61bc3802e7ecf5a1a55c7ac002ae4490e5570003de84d570001647bcf780045b158fb45941a838f79f585202c04c2d5501ad5705c, 0x5929fc121e90d68c11787a5740022346905aae80000b574a5d28c2204908d4285b500a4c80c275000005950684e0011b06a58e088859e784600005a974a20914285d501088000b24fea00002804e040085a7f4fe0008090c, 0x25c8f13f8244d8a5d3302d4307e459a4f1982d10427f0002c93fa7f0009fcfaa184a20b50d05c0f0a393f8008e2966812ba4fea5e2302d1947d53f8005751c52cd024fe090f49f50d632911a5617c9fc004714b2ae94bac8, 0x21a7ad4ba51406a003580b44698d622c20469b53f80004442d01a030002c901a030002c8f49eb000778f59e63bc00086a7f4040b54ba51048a001110b3cc7980010d58eb1411a6d500000f890d3c70d21ac37870a021c8be, 0x8690d61bc3857402d17a2346084d60a2987884c002c05821b1608004cc1e42ea7757400086a7f3d6aea112660f21750d0780b8a390d0000168bd11a304c6b016086c844000869eb0d602d11a184c680d622c20469b55d000, 0x3e243638a134807ad0d00b4307a101c9a9361a1638232188110180021b1c509a403d61ad0d251406b1c1190c408868000b2408810002070f30b5012775504b90d00021a7ad3fa1a426a00112033da86034a130007c4869e3, 0x9252655c4949312564bc96426000592044080002e93143a810002243de7bc0010d3e27ae38a1348080d4ba044cc1e42ea023ea2f90180021a7c501a978e284d201eb0168602d1f517c981012370ec811020001651a502000, 0x4041da4949a92926e4ac9692f2624c8cd46e82d5b8162608310600040605497a0b416000f890d8eca423bc8f205236459020007c4869eb4cc02616aa84271d94847791e40a46c8b426000869f1406999021eb8b48083b079, 0x1948090600021a0ad088160460b14d82b0007c4869eb4067bd0605a2047a22d4929352524d86892b25a4bc989320ad08816046a98f40004260ac1580002a0894d2130007c4f41023d0000f890d4067ad0980b0b47d48145a, 0x4c68bd622c20da0880010d3bc80c0b02342683c0a82254884c001f121a77901816046a6c159eb3de7a0f1c3486b0de1c43905eb210612e56ca980c06b4c6a6161825426000869f13d680cf79e83c70d21ac378710e4fac5a, 0x4271d500a0f494088002c45851d500a5d21e97900800164805008003e2434111de3d680cf41e38690d61bc3855c7be1e20c452849332130002c940a120007c4869de3d680cf79e83c70d21ac378710e509a123dc0894006b, 0x4200b167c24410b38049de8ae90d34a6a40284d0d0004e68e05b8ce49c84c000b62068fd00800165178ef00021a089081de02a0540020002e0580aab702a000869f1044840f5a033de0580aab7569168971de000434ef022, 0xf4000f890d0448411181652e0b01681541e0654f02657e82167ab056a2f936266196861278b4460000869f102a83c1121056ead00b8be3cca5c1682c59ea6e1202625c8f10d26c4cc32d0c24f4f088c0010d5800554b822, 0x8e29010101559f0909728e17c8f16720f0127790d21804c1de7e05c5363411b0194889ad2b90e4d44380010d02a83c112104460580ca9756aac14f02d05809967ace4109da1212e4607790c2570ef3f0822281a0a24ef87a, 0x56c7bc16a720124bcf98c43e477d2206c5282d42f06c000434fd85a3f87b51786e0bc1b13e06c000434f8815044842389e652e9001682c404b3d040be8484b91e10e4d899865a1849e2d0870003e24354b82d044840161e6, 0x86f0e15707a4cc8bd60c3c4521b0001f121a1b1019eb3de7a0f1c3486b0de1c4390447b03d12e3f884917ac10f4000869f14067acf79e83c70d21ac378710e41121002d16905ab70f4000868150448403d10e02e058fda02, 0x4341586c02a089081ec3da1e83d00004808d632c70dc1e80010d3e20890806c046055079eb4067a0f78160570d0f1a9b86a0be1bac88708321c92e404add5b0ca3f07dc6202b000434f88220d87ad019e886878cf6435, 0x8860b0001f18880ac000164480880001521aac158d0702c000f890d0448400a86c0460ac122c70f4a0c160164a242cf39fd0d3094fc8150004343602b0480890802302e059530160004343602b0480890802305a0b15f82c, 0x3d47b0001f121b10e2244588e78c3b4483cc02c3c9e8000778efac85920b8f300002a435069df00005486a0e3bc0008681540a4380002b02c0b1121028721b03d0b5204000f8c3716a000f8c380f400086c3486a1b00010d, 0x58cb1c13a9721682cf38693ba7aa370b4492830000b24e082c0001521a1ac3b1ea4060000a9dd3f8000871ef4784b8f91f75427e0fc80002a436839f80002c92e1f700005486c2e3e4000f42673d81ac3ca723de00086815, 0x430000ef9de3e29c95ca0405ca1164a1200077cef0153e2b1812a0c4249c95c80905c77564a04508830001df3bc05486ac658e09c1290b41683cf3869016774f50b44928ec609043f69f42d2120002c93720f0007780a90d, 0x3be064602b249e2fd060003be778f890d02ab196382504e831289e43f4848349ed3cea0c884254c40b9642bc5309cd42076a0e05cf3800164874f492e5624c40b9f043405c0046441b41d59a18266064fa21a000acd588c0, 0x50c8a526a1417ea9034a360bea548185e53a8bc0020116e979148003be778868153f6944f3a2d2624b9360c1418a6d59ab405e0685fa61424935279f340c88c9a239450000590b616e9bd1180021a0554c273a0e05d09000, 0x2c911222000054ef1df3ce79035a283f6945360c145e8ed27a1749c2fd0082e05eaf53129b04a2e00ca1b5401a50080002a79130a864604110a25e4028040005c0bea191800002a77d289e73c81acfd8c1180a6c17a61, 0xb60bd2523459098482a5e53a2dc2f28947c3291400002a77cf89e43ce1ad1420145ea594aa7647616c17a4a468b21309054bca745b85e5128f8652010002c910a4a000054ef9e44a24c02e29b4448d81785b4c2a508222f, 0x3bc77cf3a513c88063aa724088a03422f2601714da1c4660bc2da615284110080002a434ef1df4031d4f3a724501a0f2251408a594aa760b64bc17a1b3da4153103055696c0ca2f000054ef9f13c89450222f52ca553b23b, 0xd01da4dc9a4b80000a9e7012775142970d67ed17a5b2021711125b00077c868154ec0bd54d07562a4d4b12e4b60000a8093ba16c8024a45e0000a8093ba811142960b64bc8021b4500000a8093ba4c08085c4388a000015, 0x4e298c0010d02a77cf89de4b68153925d41683c5a10450ca501702f57ab256729b04a3293023849c4b9318b63ee7dc000c256a068621f34c60013020c4c0000ef9de554ac00c26000042c59a3a4ba0000a90d3f6808359ea, 0xe0008681541683c5a10449e93909a3e16c9dc000b24dc9c109a654a741c6225454032d35ac90ec84c000b2440884370604e89ac0010b1669a523a6a0002c80a50217c98c972844d82cc5a2414de4153480001681542a66, 0x2c8048ca4ac2f860d01a111c5462404cc09085ac558e9b41182300082d079044c00000a9df3bc434f8a013ce96d361f74e4971029e605c0bd6728757aa6c650254c04b901a6a41683d25277168410301e349c8f94e807, 0x4c042c59ac4046935278b44bc415202294464b91ca1a04aa60038004d49cd2921aa0e30d5b24025ca552000041a0250327447233929507186861512b64aa4b8ff0cc52a9014326a0002c90e05f43e1a0f55030b81ad39240]
private def c_0_1 : List Nat := [0x3e0ad1598bf0300694c1f305c4d1439f70007c4608ca40479c0010d3be7780a9e740296d3926c40a97003a764760bc5a2864bc82d2e90552a9f897025434a60038003e24340a9df3bc79d00a5b4e497102a6c3cc7dc03a86, 0x3c80646029849e9390b82e1709f13e800164ab13e0004bc96d2f92e4da9e0001df02a43536d07032acd368003beac14c0c14180bd2aa6d00077d2e25f5420652f80052ca5482a5b000054f31f03ce7dd06201000054ef9de, 0xbca111a86b4f0001432612088a80010d02a77cef1f13e0815390263cc9e0862513c81a8f3a014fa9fa83a2a884ad94326125ca114aa424521ac2f214452000868153be77902a725300b93125b25c97150a7e000054ef9de, 0x21a7c102a7204c798f3a01014430858b34ba9792fa485849352790525ca1d1f82e16c9000500002a434ef9de04c804f31f03ce8a502a723c87e83527d4388a81744250e9880c00a4f0a509725c542028001f1208a950c92e, 0x4021a91492e3f69702d2c54661a4050003e283d05a840d68d50b8b74288f93005e52a8a4001f13be7780a90d3e08153900704c7980525121842c59a5d0469792fa48584935279054daa1c9702e47e9005b00a00077cef015, 0x432000868153e2778efa513ce798049dd408a10fd026402ae41702f4c4b392d85c46c8cd33a1b0001a835a364020000a8093ba8102d05b25e86cf380052ca513005a00077c8681500e098f327240a7c00520b218944f21e7, 0x422028000153be01c1300a0127750222852e1a88620b44442c35ac500e0000a8093ba945021e743616d4b2940b84c10ca1c2088100010d02a77cef1f1528799421fa4c20b817c424c4b380c0ca4329045c23f0bc8d519267, 0x20a9da2726f8fa7e4000b2016a4d48d062087840025e3f2024fe0790ba798faa3c0ec80c03a97014784f72280b89f14b29540886497a1b5562dc9923e0ec000592af436000ef030432000ef1df05c8100010d3dc7b80010d, 0x46686c000153e0824002455128110180049a93c5ba00000a594a1043f20000a90d25c814f09e10002c804c560168b42ec2d3d2aa0f085b3f28851b1ed2001714920920a8012c5073c20005900b0b68851b1000b894549078, 0x438028f90003bc09d0e0003be0640c8000ec80d0121b3cc1e4669fc0ec000f88ca436000f88be4060012f0764049150220a59a784fca004327d51e20301441003a8e196824fe06b4368703b00002a77886c304380003c077, 0x45000145a0a408808002033c27a8f900016c9351f0b82069814a9ea000808f41f23de97133a213d87a82e9e652e86cf39f54b601c2e1ee3d00000a90d3d47a8000680f27a8f50003bc77e3aa210007c962aa13f0ad951819, 0x4b68f12085c45a401192334b899c8000021a054fd25c00077cef2324640011902e19eb3919000164b353203016e99545a7020a8c80001501216ceea2d00005514a290007c0eecfc452001079024064389723c4827bc82a02, 0x4881a0882333dc9d4038770ba000f41022008c907a0321c8251412e4ba8f11f9ef0d641546a721967bc000153ba79059a5d00080d271e12068fd19000206a511f10516e82c8180020480cf920f17093527a280127f11485d, 0x3ea000161f50001d8f79ef0001a0609ef0001a0811e80004340ad083ce304f81020001a1019000001a03b0760004340ad080ec0002e9fb0d00008105d0ba0003b1e83de401018094647f10785d4788fcfaa5b0d64142e221, 0x3f60589893242c905169320007ec0b131450811198d04ce4c155acd52ca546193247c4c8000154ca2fd4b1f026099c0001518897cf822f25e961328001662fd2c25f000ad1598c44660000a8093ba85d2105c450000fa82b, 0x825148000ba8650c80002c7ec810c14124c50c8b84b68a498270568864001de02c4bc0d2965664c13800002c7ec60a093c40ac162248721e85a86c8ee86c81245264864000094084c9338d04328a4990003e2a0933800, 0x40894d22a624f83313f2575967e40423147c9f40025e4122d14ea7d4fca193085e0108513e8003e20200400017f41465a7e0009793c2584a27e53e0cb268aad3e8003bc77c0c27c00077cef2584ae0613c00042c90430270, 0x488a15410003be77a8228500005486a065040000a8093ba1709822c458000fc80845a8511f2365020200005f0bca554080045e4054b2800007ed2f1e125c4c53c22f202a4d3f8003f680d2729d4bc4390492e1688fd3827d, 0x1864bc0029d3f697901a4e4fa0253f9fc85a8fd4023c4e00214e2780bca511f22d25e8d91628219e9d90244e0da94d10a444f90b15042b3daa0c678003e2a0d54426850a0c001de21a1b8139ed3da000fe2523f09cc61a82, 0x175112670008a512a250008a42e2440008a4341314580011485d25e4bc000cf3c4059124390f42d43647753a7ed2f13125e86d22a04414a25339040f8a551a05e25e000fd8162629391fa70010a702f29447c4bd5a2b2, 0x2a7ee21c443f478cf81dd85a8bd5412e52c4042e2223ba0003b1003d07bcf11f54327f097a2c4b691112a674faa0a3ba8951686cfca024360011485b5160002ea85512000302943f21794e2850001751aa820001751b27d, 0x85920a2d51a0011f9050bca51460003f680ceea153f433d2524419e0011f85a0c0910001fb25c9fc871fa0007acfd9dd3f47740001521a7c621c440128149744588f120fd24e47e2d134a0b3f40002e9dd45e000869f1, 0xb8170001fb40685467a3241ea714612e21c1708285e522170001fb51c8c9078093f880d1fa3925c4c48829284e4042e25146c1dd16a750b8000049fc3f680cf920f17085946a2d25c4c51d2932201a61390153e95cfc28e, 0x16a1b23b9fb2624c946a534f83115913200097907a91400a480010d02a058f39f017e951590d0a0e94d488004368bc2e24e02c33d162325180010d90147e4bc81a8c42a8c80005d5388540005d42a404002293ce33c0005d, 0x5468613e2a50001714c2a34309f152000436a85518003bca8550800560ac80d0bf43093d508004369394c000436a300b13219ea4c5c2970008a42ea93526000fd93151aa4c002290ba4c8990005247881582c02c8921c87a, 0x17eadd54a2e198791678775580000a9e43c80010dab656e0002ea1656c0010da0c56a0015700755e0002e9eb55c001522a554caa956000530aa45b0b841eaa80021b49eaa40021b414a980025e48a811052cd40034105000, 0x86cb34001f190eb24001e38ce78c0010d3c678c0029702cab15c0bf5683014c2a6580b040021b578b000001649a2e05fab24a87e15c8d0470a655d2bc000778ef8255740000aa1a5720010da4d5700000b2ac014abd5aab4, 0x4f61a4859e458a00004a460000592710148c3010c2ba56909d628bf3c01b8f00003bc06a1380021b20a1300084b09a1280021b0d61300084b0940010d8690940042484b090001f190d094001f190b090002cd16b088001f1, 0x8540005a0b349f0a4001e0578a492f0164922fd5cab24920012305d4929240020902c8cd2e8c042e9261406a5389e887a490001b43527a8500000b2bc16c83c5c2b649e921628c04304155a4273e6af00024658ab1400110, 0x85e0012342e85c000370694f70b8002460baa21440004120594e8bf4caac8301f857294d020d0510a20001df3bc4340aa9d3e09941286e4bea69500d0a0e94d3280018897d2f8004ba9ed3a0691a09d54d2654ca0002ea9d, 0x3e2a1142000478780f00003c017124249578a38f00004521754728e000918872bc000174fd2490001a097248000059161e03c0000f02483c00015e24956c92217a48000a492f4293c90a80b28885c93c300c04307cd5a427, 0x786e9912a84000f15d39bd44a000be98c6ba864000762fa5f4004ae2c85a5a69ef0001a0b49690001a0b21640012e4a314b67a780000762fe4bc00076302400001e00ec400f41ef3c47d50c9fc25e8b12da8444b1dc3b000, 0x4001f83f23450d4001de3bf3bc1a835000a62192a486602a1a2af4fd0d00021b4e10d00005d4e09c00021b47f0cc0021b2030c80029702cae2180bf572aca188004368fa18000793279e628435cd88cc19a332e75ae800, 0x8760021bc3a8740021c4d68740021c4380010e21c0008710ea62c380013ae6ac3a0013ae6a4380010da1bc370013ae72c370010da1b00086d0d80043686f39e1b0009d73121b8009d730e1b0009d600801000005312644c7, 0x880938788d75a5100000351e43616944000083cf420b4007a0001de3be1202400052e05a1e8e5466ad46000a87c0fd79c3f0007781f83f00077cef037072f2e1f0001b8379e5c3d00000a6c3b38750f0001c0005361db43a, 0x7e30f0df8d787eaa6212a51e5040051b3886bc6220003be126218004366e27799c06a120f42b649e3c86c2f187c0fe20a1540088d2f1012304704508f5b7108000d81e40d42444050428441ad28820010d8359de12050082, 0x35e6c606c470006a8d440688c0027799b88a000114b9910770f1ac98490e43d42284b2121310080c4bd609e28ee648c79e08633a65d4fa02c7bdaea97868f264f1ae7a4d88cc19a73adbdc039433267e7783586a738dd43b, 0x94314c000037571480037c0050620cc4c33b135c844f00000cdcc4d0006d8dc3f0898001be4a475a001be3ad9df3c1be0006f8eb677cf2336eb4001af363036258003546a201c4a001006011a8892000019c7890002233fd, 0x6c71567c1c59e70662b3e49ee6e22b0009ea6da2b0009df3c62a8003386c5bac54000f3e22bd093d11e2444989472a0244b81cd91ea19c73114db19c5760efce61c375b13e51c5294314c001d3760efced1c375b13e51c52, 0x731168e00029b06761d3aa7caed8dbc5b00114de7c458931662d000808f3de83b179070ce4bac6f66962bc58330d94e2bad7306c651bd494313e294590006962bc05398699e4458001006019a58ae0022340788a6be2a1b1, 0x8ac00203bde38b1740045b8a6ec5e7c457a1126254047eb165b23d439c6700139b730675d545c38a6ddef4590010620cc4c8b800229bb179f115e844781d16ce9c3b89312a2cc5b000f41e7c478a6ec622b766c66a1b219c, 0x12a2554ad95d015fb1c93ad0862e8009512aa56cae9f67460e1c139efda2c8007a0f3e2340788f14dd89ce8ad05a0c1d1384715fc3f935f15800453762f41e7c4739c00a234458ad165b23d49d0670db3b6736e622e99d, 0x6ea674e9baa7f8de0e2b6d7b667e3100088a6be2a3756dc6623100088afe6581af964d8e59c61000745e91b436aeaa3000097317a24c5f00114de7bd088f15a5cc5e893158004a89552b6574599dd174e442139275dfbc5e, 0x39c009e44457a06a8d444a6c6dbe7cce887674e573b2358661ff37b39318c00453762f3e2f9ce00515a22bd08933e67443b8c0eca0b4623546a1b7b6d33118800453763159e7c49877115e8461359189b23d43386d9cdb98, 0x3866fa023ad39328e50c5a00114c0119d754e9a2e1b78ac001e7bd08a712e2dc5300115a29bb179f115e845f39c00a311c38c716a7cce895ceca321ac34ad94ce36435ed8e59c530012c657c6400115a29bb18c470de7c5f, 0x8092e67ccae8c9168004537a0e6dcc4568a5168ceceb744e7de49b636e6960dbb0877015ec9c98c51680049f8c51880045b6f7284cc4a375a6f6081b836ce22310009de6862d800984e7dcf8008a6ea9d31b636f06dd843b, 0x8406e60f0003887164ec1b365198003d079f168d5453754e99ebbe736e6d9d83bf87670e02c0339318e3280000718e31800821058e5bab75b28651c6300103a29bcf7a0ff5b23d433916a2db9f74d135e43c33b4f4e599cc, 0x8a51a2349b7388ec0e4c9f8c716800405811120e03b18d200201c06381121d8c68000f41e79aa8a7135d8bc878676a334038cf2de5ccf996b19233800812fe2574a995919c001b283c71204416387198004666f872ce641e, 0x8d6001e83cf35514e75802744e7de4c528d06dce23b08ce6ee4fc638d400275c36870009ec4dd8cb19c0049c9513666e4da9b7194004389af0e0004368cb0d8004eb9cd1940040e8a6f3de845a3552e232c679d6009d139f, 0x8de7124ec1880a74e7ccb39612ca37000806fe26c1d3874eda378007a0f3cd54538da71201c069b11221d3c8786f24ed1ac81b1b800416830742368008d4f41e79aa8a51a2349c483c715d53b08d675cddbd28d80024fc63, 0x7dc68400471393012029aa8e200206c0f3b52e67cc4895cffceb9a57811c40049f94328e38000786764ed4208dc00229bd081d16a373fd804fe6243b1790f0e1d9d73b4741d640d3591680045a81cf3de81aa8d51b23740a, 0x960fe2593f80012cdfc3f800114e2d49e786f21d53a637d1b00045379ef422d1b181f036371d23a6ec20c1da8a4eb6384718d91ca2d000805121ebc4d9d6685e4c678e4002613cb792e7cde49f6f6660d039b73b3bcd099f, 0x16e170811e74bc0592e9031468b0fb8db2060002eb0e3ee0010d85c49c8fd1c816458ae86027e3ce79c002463ee79c000682044080001520483d272443c2058f39f017e3015a1020001751a4750006c5bac54330dba38800, 0x6fd10881c40504404508831e235d6910300086c819013ee40c0005d3ee7dc000b23ce7dc0022043e2d8f38004371d50a83511423c81a4e1bc3945b25e24a48c89afe09802a1f03f5a840c001df0981300021b8ea8547b223, 0x7f2d91ea1d7358670db3fc38af6cddbe83706e9bf103001058014029733e4d89d27f075e38cef33840ce2bd336c6ddf8bdc7d06e9ca19d340e048180043674a38cef3380d6014b99f2fe0eb9b1090d99eb1b7376f91ee1b8, 0x6dcddbdb8f0000ebc6f8ec000e21aa36cc39eeb0e0006d8e23db61c6e9870003886e1bf19c3313bdb6b0e001061db1c487500e6c2440011a2349cc44000229c5a93cf0de43b179ef42014b939c00a743c976d1820b103, 0x77cef04b09600229c5a93cf0de43b179ef40819aa8d48812246061d059e49c48f100e741030012a23b3f43a474e05c78000714e24048ec0022d49e79114de1bd079e6a91046a7631820b1c461d1da3c3e6362749fd30e, 0x8f6001e1bd436d1e8ed3e43706fdbf47a000e99ea3fc38af6d871a07d0e50dfc7a0006c4d63f98f2001e81988a716a4f3c3790f3cd546a388881b2a443626b1e946f61cea9f31a036ce51ee9bf8d4000db99f74ce74d030e, 0x8051a80021b8a716a4f3c32071c252ca67a127dd637b330f21d8bcf09129c25c6a8052e4e70029d0eda3cc7a3a51c41ac7b7b8c39d51a073b1f1270f21b03d97830e0000d67784b0903c46b8f55e11f0001b67c86e0dfb7e, 0x4468563e8004371081a84849c404790d81ed105782158ea1305b90211423c0525e87c0fc8c11c5b6408001d136af4a3d80093cec60b4188c11e8001038a716a4f3c3790ec5e7bd093eeb18741639c8825cc6a61c000d29aa, 0x76d1e8d53dc36c12229bc379074a38be49de0d4dc3848ace76211021e23946b8de8fb1fa3fa1516c97892923226bf82600a87c0fc47c810011d64008a11eb5047800436404fbc800000d4508835a51fc0005d42f1f800441, 0x3551a9ee4b99d06d9db3db399205b23fc3b4dd5f2035370e122b39d884408788e51ae37a3ec7e8fe8545b25e24a48c89afe09802a1f03f11f1580021b61d14a2d0027a0f3c81c9e7631b23dbac6f6661e91ac6cb1aa5cce8, 0x4cb214002292744e8000481e2b56418004360d67784836cf92211021e23946b8de8fb1fa3fa1516c97892923226bf82600a87c0fc47c8100086de81038b5279d8c6c8f6dedd619861d14a3d04800514de1bc879ef48d6365, 0xa04da42c905beb41489923180405d0c82bcd5c080000d0578af0003e2320640003e22e85d0000d0ab8080100001746249000079865aca5988106625342e312480c400079a480cb4ba952480003cc32c3c2cc9200012305d, 0x6230460000ba4d89b000164c589b0000064648c8003be0ec1d8000d057c5d0000ba7742b8004372e6740359de120788d78fa93e3f0de8fe8563ac8016c2292f20a24a48c89afe098028fa43e08720c2b898122b9d7293a, 0x73a67dcd8357291e824453786f21fc4817a8f7ce2bd3020171271010ae058790d81ed10512169174bc10ac758721301d8b71141e8052674bc82e1143e08646091425600b708c8ac1302449b08c5aec705dab456709c08000, 0x8f412001453786f21e7c028f32e6743b6020748e9bd47d1108810de1e23946bc7d8fd1fd0a8b64bc494919135fc1300543e07e23c08000436c3a2945a00500a5cce876cf4081c9e7631b23db7b758661e7c796cb3e62b1a0, 0x8ac681cdb9d9de0d4cf810354711b2a448066c4d64789d11bdf31b67bb108810de1e23946bc7d8fd1fd0a8b64bc494919135fc1300543e07e23c0800043715881c5a93cec63647b6f6f41d6198340e74cfb9b06b3bd87452, 0x8c8744d64166ca67277b643a4d8e5984300116a4f3b18bc7380146c79114de7bd03549123340380d3e6741c395cf24d63657f4660e9b7b7fc7241d8004371b229c5a93cf0de43b179ef4081b0e8a400a3d0488f6eb1bd998, 0x7a0f40037c82b05ce11c176100ce60430013adbe49e762f222f1ce9d10560bc04386704e6406076001e7bd08a716a4f3b1790f0c0845e39c0081d8437933a2021cc39300dd61c23830640800093cec62f1ce34b1627ccae, 0x7781c8390001d879ad511808014841014c1157a5d3121dc3c08f59888448979130d68148000066144c000006658488000d21a95f08f000ab820841000ab814829000ab81002000012879ad5118000ef04a094000ef9de, 0x49f1f86f09611cb8c2288c10f0a92e8b641e2b00008a110f38460000bac34228004361d90ac7590088c5b08a14493e3f25e4143788f11b0520e4052af0826258225d0f01dd6608f12265110979306261ad02900077c22841, 0x21a77cff1190001d8bc983130d68818000bac44810000063ac758003e23ac758003be108210000ba2b05d8003cc8d90b078596b30680ac00086c7183d014104560e9446be5078de1709761508d08ab5c4288500086c05041, 0x86c9912324a0010d85c244a39249230008a42ea8d2440003b2212325e8c006664a198001f11b43680021b9d71356a08c4faad84b0f34bab5c5d842122650c42f41d640843103442464351ed586108002c45844648c800, 0x29a4089cb3f24a0000194f2040010da9351c058690004424643490b3c81980021b0ec83c1eceb89af5e1520a11a108690da1bc4095b0662f260c4c1250f8244ca35a310108001e6198b2d662040f81dd291e43f08b91387c, 0x2020010d81626c7752710147e301382b417e4040021b26c0590515f3d43010c2025688cc9a2413ba00127a4217098107a3e16c57c0021b02c7d4679315268c9050b826c0011485d2624c4001fb4504c4988000ec260c1979, 0x904b1242027217218fec873ba000861e44021a48600021b2289b00041e4945b08c8542300005d4944940021b1c63a511a0f0842e15b0661a4af03e10308400092901122650c41032060010d9010b8828f520f4042e082a41, 0x17021d5e1dd2647a8148004521753f9ea0008a42ea283ba0010d876170974438bb2064d88648810e0008ca210b84d9244892187a90790b1707915b06926c0008cc2644297a1510c5867b6421dd8489716490c000778869f1, 0x84b2123bc262061080021b9d7135eb9ca758deccc4ed37b16e0839b0521702b9e202c8921cc880f4b261142484b2123bc262060a40021b33116dcd83d9d7135eb9ca8a5189b2c681c60a44283909410927c7e1bc2396a08c, 0x10e5b1109ea2324da461ec0d22ec2100021b22cf50000ec230819562f260c4c34f2d8000341562ac0003416c206000340032e4230001e23eb0e64407a59308a124259091de1310310e0010d85c0ae78a1cc880f4b2611424, 0x50c464b627b3f0000478782d800139a8640c0b48c8003bc8ad22830060000ef9de06e0dc004eb89af5ce53ac6f666014ba688ae6c210290001084396c02c89021000016af11091910e1a53e8870008a53c88700086c3b042, 0x3be778fda9117c92907a9d3d69782d0600b6a54f826047c2dd0b81a42201c6596c4f69e8128070007c4ef9de3f6a445f20f4bc9294e85a0c0a553023e16e85c2d9eb0607e129a6b4e80600d025540068001df3bc434170d0, 0xd05b0b60002e4614cb3472d80010d85c1b80c12403751c7761522342a16c440b700086c1babc0168bc1105c51c48c6e25e8549240d1dd0608542d8880600007a84b148b582d800452174040300001740381a0007c40a90d, 0x4bca15329720000c02e24816e5b0560c400086c561e418897a484293d02b00021b2be2d90787c170ad8620004362ec5615f16c1f0560000ba2b0560004bc3105624f4001f0560004361d9241012ac6209b16c2f25b000003, 0x4040002c0750cecdd010001ea12d6b2010007c4628c500086c7a8160b657c5b0d618083d19ab63fac99629fe00086d209e820a9c2151fd00086c6e037854a48fc05b11016c002460ba7e0fc0004bca711a2002e47e00029d, 0x3e6104239345da8fc19902272be1900e0404000018e01c0000f88e01c0000ef033066000ef84708e0003b030189220faac98490e43d42284b212130982f278a3b84b06e3707a9fe2044e5743200a231500a0240400001a02, 0x24488d07a151710a84688808a1140021b6f73ae26be57e06e2081bf726310fa81640433c98a934588c8990b84040003b21b060312441f55930921c87a845096424261305e40b4eb404938748ed1ac8606027c568a845f80a, 0x2c083d0a8b812c2394431d11c0010d83d24486111a7c42aa84428850001a0ab95700086c2e24e02c3a4722181809f15a2a117e0297c8412440010da2f08a1712701619e8b1190450001151601651c9242280043638c6e1dd, 0x52ee802a028c40f422abc2442152416c1580a40021b07a4895e1983c47d40b4392c855c3d42284b1dc42a4f8fc2fd5927c5722385b25e414a4929c293103410bb543202140024641685c002864c4811058004660585fab2, 0x364f5d0100011c695db9c338306847000772f38e09a776e2380001080810c1dceb6f8f3de8220760f20e144d754f5ce53ac6f6661b2b6b362d91ea0297111162dba605200275c4d7ae729d637b330d94d8c0e8d0df110452, 0x73ee98d922b000ff5ff9b1414000d2cb99f280a573ff3580ec0001079ef4275c3a0760a66c20288ef5ddd1b2052002241c0762808000100773ade7bd080810c14c6a40511623c4b6c8671c41c1758724e53c8052001dd08e, 0xec86de78106f80c222b98736310fac885930921c87a845096424261305e40b3930960dc6e0f53fc4089cb201ac93d7ba334187f80037c79ef41d9bba79269510469760f20e149e076828e537b330d95b59b1084f51cdc5b, 0x3ea058ff0cf262a4d162322642e0620000ec86de78106f80c222bd0338e61cd8c43eb22164c248721ea114259090984c17902ce4cff24e1d2860600d61da9f15a2a117e028f984108e4d176a3f0664089caf8640380ff000, 0x820facdf99f726114000107a0f3e23c48086df0e545293eeb0d2a208af115c319c736e6226baa1891881e845244af042a482d82b022800437135e83cf88f121d645788a041c319c710e6dcc44b81cdf1f2bf0371040df8c4, 0x528ac22c9e8beec4e741576c70ce1407052001e78100528ae22b7c7a111e25c0e08aec5e41c33b5055b1a023990102280079e04014a2b88af4225b64338e21ea4476f9120e540408714a4fbac70c69510045744f64dc462, 0x8b278428c482b1a0d43ba76e0ec9919c3313bdc3029001149b5842736e7467c4d3424c49900073efb22d931000ea9d31a219e000e13b077e730e1c0618800202c088902140037c762f2110415387022031cc08a000083cf, 0x7a4740b60006f8f3de8452440f224f16c9de670992027af134989a12d8001e44522d8e61cd8422d8001e83cf7912781dbb0338e4442c9f3a0f49b11bc33eea8b600076ee18cc08500103a079b10760000837c79ef40149aa, 0x744e74153fc0024f44888e7d4003cf7a05b1dd3b188d12a2416c000f41e79aa6f85b201c068d13622443b0050561d3c88c0ecc1dc453b4d8cb60007a0f3cd537c35072cb600282aece1d4d880a7320f3b0755180da03b, 0x332e69cea2b45800097cb920063cc922b4560003b1882f2d6515800020df01496c8052e4fabba879149011ce80eff515c72020001e83cf076f20e646e7f68ac0016c8052e67cbcf7a1184fabb13fc0ee23c3b4047420a9f5, 0x4880025c822910770f1ac98490e43d42284b2121310058278a3b99202d3a5e4cba9f5018c792f3c07bd0cb5d8631100822c6dad8a779ac338d9519000045220ee1e35930921c87a845096424263c51dd60ce97932e65d198, 0x334675d8b5d39d1e61e49d4580025d49e6c4911229ac35cd95eabb1020738e89ad6f7059ff1c4398dba109a3374f712280048a761e19ae356f2522800781074d71d5786914002443a2ee8d59ae7929100041576e738d73ba, 0x488f25b119a4fe00203bfd4d6731fd9da3b29c20927900103a079d44e0002104213b276e06a6b00100a1e4526f92e4e74727aeff4d94eb744e7de5bcc37c6c61040d3b2970004e97932e65d1986ca8ca4f22c333021b8b9a, 0x51a002541a4356fed498003a506e091d33b303e0f9db522001e5bcc3620ee069d23a706d468000053621d3cb798ed8d883b81a74d4280093d1c9ebc5289a0093f8008050f22925c4ff27a3925c001069be402972e013c9ab, 0x100a5ccf980e9713fa853572e9e49ae7a4d89fcbf8330668e939b700e74e719f76d058e29b57e2f7a2da5c0009fd2e407804f5db3bfd50aa34d94eb744e7de49b78ce669d81b5376ded4280051aa4606a9338b06e0e1d4, 0x17e02978c432fe0010d8765780d67784697235c7620c2d058924101158648c79363025fda697f0001a0b11620001a0b416800086df40164fe93c70a334180297d03f4180010d8164303013e233542bbd3f8003be77823046, 0x7f0660cd046736e01cecef06a73a1d99f76674ce93e882c6ccdabf12fe7f117a8c1ae3b14ba8e24697a152490340210a89b104b44bf800452174040080008a1000080100010d9d306a5fc2e24e02c3c86c2181809f15a2a1, 0xec86c9b13600005951aa54f8aa5598db56abdd508001ae3614c285000dece849f76d1493f800890830ed37c3a6a461da28000ec1359d36f88300041f842768c08004360420125c348f2de63c98f31225ccf935cf49b13f9, 0x1042916997f00086c04008000ec0e9b7c54202823ab602cad55a0bf552bbc76aa1000af02e162490578808ac26c63cc612f2fad2d5b0005791221004b020691e643e5483d550962490578808ac26c63cc612f2fad2d50800, 0x3592c1fc4b29692d91617f7992e0d8a280000420125c890691e5bcc7931e4bf83b81a605143f96c8f50ce3793349fcebbb084074ce81bf6f8e19f484b37a0d5cf99d734a15509fc45ea314b8f551c48d2f42a49206804215, 0x338711b722c000508be98c678914004e97932e65d49e9f52b9142443586ba59b657aaec4e71d182c710e93d46c868d2200095d191140009d2f265ccba9f48a2571ac35c0a4d31ad7fc0a4002329d2f265ccba9f4914cc365, 0x909098802c13c51dcc94e97932e919029862911161ae6c4660cd37131e4bcf00290013a65ccba464910112c13c4770f1c390f508a12c7732522164c249090988002986252d22b5d793279d89ce8791b116362358745b2c16, 0x38a72a01c213908c80022c4649e5160004f33ad3c80080f2e61d4e89b0f5dfec4d364a35be2444f29e40041a82e6c9220004592e67ccae796f31e49a535c8291900034e691e4a2c0012e4114883b878d64c248721ea11425, 0x700ad8004038aef2de31c86f6669b3c9e357179508007933ad3cbb0384eddd61c580672210c9e89af5d46800392f01d61cc38527e01c523830653c80034e8c919000464725e01cc806eb0e09c238707119000760709dbbac, 0x6f8b0dfea6b586001164047607091928d5427160aab6334ded61c5d843081c34ef3572e9e62e3338d94d8bd48b66fdcfbe133ab0c003c934adae0299c34cf317180034af2de31c86f6669b3c9e357179618006cf27a2f1ce, 0x38aec1db1c98a51c174000808d9dfe99a6f670a4fc5283010e0c9d23a90357180093cf5db3c4d334009bdc5293eb0c0022c8088c946bb0384a84e2c1556c669c337b587279ebc4d3784c550800459011d823251a709509c5, 0x8dca84004e97932e65d1a5045220ee1e35930921c87a84509642426200b04f14773246b9b1198334e74ccbcc3545fd2e43131e4bcf028d000040bfa2c2fe00116404464a35509c9586b8e2f1ab97515ce62e8458001be3ad, 0x702be8004f03373c8cd800045220ee1e35930921c87a84509642426200b04f1477324042364312969157780093cec5e49a57a4d89fc1985426823db9d82c664e93cc7f26a950800792695b119893cd76361aa3331e5fcb78, 0x2d278be98c33ad31cd8ba48b0d218c7c78b080d53dc36cf6ce640731e4bd0cafa00008a441dc3c6b26124390f508a12c8484c401609e28ee648a5a4548a001cb397336be8eabb135c6ade49d5000760eab8c3aa000e71d1, 0x25e86582000354671b73000013a5e4cfa9732e814a8d93cec4e743c542bbcd69d182c6b00b169786695bc1993aabe9aeba63546d9f8bd434474a38afa0012e4114883b878d64c248721ea11425909098802c13c51dcc9297, 0x1f8ccc88b0e6621bc318006785049b8fa61accc6c8c51a629c57ab766cc39948630c60003b0630c6000bc86373618c0005d61cc38000b2628c38001f115e2bc001f114e29c001f11a634c0021b644c34000032825040018f]
private def c_0_2 : List Nat := [0x2aaacc628009723148417e0161859bb3609c138000032921380010d02a13805a055500261680b000c38888a72fc0000197e18a0006286f2221bc0021b2224440005d6144440000331c1940030433a630becb943219484063, 0x84c400149a551af0dd89ce878a84b49ac3a3059779ad5f4660eab00508f14be98c33a915a64348622ea3e0f56da711b73dc36c68df43e43a4ff0e29cc6fec10318651901cc3784e18ad1430906222cb0698af6500a400154, 0x7983bacc0f0a083786e1989d54587300086e3f06f00086c5d865000170fe2bc4902b15c25d09c83c308630001a0f906100086e4804e0013a5e4cb997527a7d1dc3c405811297873221609e30f4b261142484b1de42192, 0x1905dc0215e318d30830000ec5e4640006c52b86280097263cc90ba10e4d85d8009725a0b112f200d345d0000c621c9b0af00017080aa6490a395e073000170f30630ca1dc39acc5941e1022675041bd3a0cc512a3924863, 0x20c000578730c641888b4531061c0215e2fad3002000792660d719a95ce75b8999798970d51530002bc318731772e4b449e9f4314d71d520c445a298830e010af17d698524000af0e618cab153008630beb4c22200039863, 0x4738833b1700444d719a982d881480022252488800007300a48000072fc888000072f8830009720a43187315e400c9106052000148af0c61cc5dcb92d13a5e4cba93d3e8a49982a6ec4021ce7350f0ccc6c2bc630beb4c, 0x2aa000aa1552a8000f8c8f2aa000f8c8e2a800086a902a6000b407315e558c9188200321a2949001279c03b135c669b14ae2220008886392608a1ca5084a1ea11063000436491110013bccd9060013a64f4bc9732ade4829, 0x300608f798e0009193918e0001705d10154c921472bc1740025c9682c42ecf31903262e910980304d345d0000ec608c10000ec600c00007a52b8bf000340679f81770012e4a49dc2a608a1cac13c65503d22b8447aa12c8d, 0x48c1a0f31e6000054f31e60007d8851f041c834608c005c939278b3170988f300048ca18ea80042b1d5118b655264d4419b00086d4919300018c149069f52e4aab967305dcbf3db1740594bac12ae5a4b218f324d4cc498e, 0x668864840fa000f25e51af360f34ce3643506aa01c0631ea340024685099c002464f49700021b4849080006855c03c07800792f284425000086e149f20001d8bd17a000a5c0b2af014a9551aa9554ae5199933aa798f3000, 0x4bca5c0b4b948b0d0c99f23c93a61899b854940a99543b878c114390f508a12c8d3d44016099268a798c617d69803c149066c6f281baa90de9085f8cb466a043c29a4b899c83aba57acb1020fc6781487d12a5b6d7c8b28d, 0x582630b49922a6550ee1e30450e43d42284b234f51002fad30cd82920cd8d2f1933e47907d2a51989f86000a536adc7e2b404c2503b88021058d2e317134151af33c2523e80021b85e420001df04c0980021b4823f000063, 0x3c6550ab9690f4648c6434863088cdc2591a7a88017d698798c4b452f43e85b10841ea946627e45c3000529b56e7f47e1e45680984a077100b14b1a5c62e2682a35e6784a42a00043657c840000c60594bcb948b0d2189e6, 0x84b1de46a2b3d4268003ac93e2500006393ce00c73de9f4444149069d32e5cb1a073c150b407315e578c918c2005f5a605400018e4f38031cf781490672c681edcfa2233a5cf17e731019b1cb93b854c0b02252f0e560a45, 0x376724ebbd61340007d4461f4000830ba1f50860f9bb22c769eb0fa000d8ce64b38092e67ccae8c8458000ba3930847d0003912b9141d66ca671b21af7f52cc5d000052419cb4fa18a2e8ee1e22a608a1cac13c65503d422, 0x7bc150ce89a73c6802a00000514a7d4b939c4444a4e973c0a48349e18a269b68fa3764a5d11a9134000dd9d77ac4a4004218286e9f6bef36e6d1c30fa0013e8628028a52e4e71111293a5cf3ca93ce001489a1f4e84dd421, 0x2d25fa573f934058cb18002c6fc90c9bb7586d20dc1c38c58c004208427350c8007946a8b1bf14326e8ddc212c6001d6094367149daa1900057cdd1bf759048d99b683458c0041f8266f4e34122be0027d11193ce027498e, 0x524000ef83e07c0005baa454a16d55290000a5c5b8b7000f29e48dc51a001d6094369149c2a2b00018c2a4e99f4445e502920cd8cd7c9e7012e4a49553b854c0b022872b06031e32a855c3d19231108a12c8d3d440064345, 0x93ce00d019e7e467dcc99c4566ee1041436edf0debd44330194922b00018d49073176a48000630533a5e5037972770a9816044a5e1cac13c65503d18f32508a12c8d3d4400979e08690c42da8d3cca408400a4fc3901f2f2, 0x20c58dcc0549d2445e536335f2795429257267279c555940027a9bd572001be41f36f06e0e1b6542f51ea9cd5500021041237cdf20f9b736d071ea2a138cf555180039e759d62a10000a48316373015274cfa222f29b19af, 0x110bbd7780014120d778000c61cc5d8bb000b6e1041237cdf0db9b6838f50e32db000b320f9bf39af516d80037a6f9ea2195980027d22b2fc152749117940a48336335f27951aa85946f4df4067a8865650009f48acbf029, 0xf2991672568e8c293306b0d4afd2b0003ff1cc1725941cc28000b25e41e5342566141a9332371662d127d01a10958000b24d09595f86b46e2cc5a2fa61400127a47a0242e842665f4001392510d61a885ac75e40006e037, 0x4ec30c99a3d1682cd3424d49608c668be54e08c000b243b1d1289ff5369d86193347aa3d03c734b342283a3e5624b91f0001649463a21f43a9b83506d4cc8dcffc734b34210750742c0b92c29f1964415d9ff0002c9372f2, 0x2671d1289ff47a81e39a59a1141d0b24e4b02e0668003e09b016abf47a000591e943a4cd7d0b33e08dd364232660003506d4cc8dd3d0b343493d260be2660005926e47c08c3527246e2d059a6842c334668001647a50ea9b, 0x54000592563d28753702356095c0a50217c859318b325c9b11e0230002c93721d3d287c66acb59c0aa810ca42c7fc998b30468dc35023000944169f040b41c65ab14b0a64970b82208fd3a9053fe0005921f3d2875370cd, 0x5a30861a9b4aaab4350ce4e48dd4fa640f21dc5a21f4b01b4882bb05a0005926e4b49495825719cb2d6702d4d27a43ca720d61a4352c705a000592ce5609d1438790ee7a40a02d40ca783486a57c0b4002660d21a8122c7, 0x4a06158257028050000b24ac7a41182a1fe8350721f4dcac40a2514b01dc47a9f04a4413d2bb4ea17c17105514094000b2046958f4a1d4dc052810be4c64b91e26c166935278b405a9bc348140009051f9050d20005926e, 0x1641a83da1f3ca1ac17ac658e84108827046001048c01860512ba22168060000b24dc0503c2724a2bc83510b43a7a50f8ff58eb103da6c048949182865902ce84205476869268b44d29000a000164958f48230543fd0720d, 0x2c83c2720d49ba8102404699130ac819442d38ac7048000590784e41a93720e41b41c122610f60b90fa535321ac882c7048000591f00f09c8350143ec9b8858b358eb1123a3a0d62d10ea1f4de3043d90549a90012000, 0x41243943a0404a986148270004340aa4004a00110a0f16842c11ac2048000868154d408c002460ba018030005380ac160164490e43d0b50d806003006000a700c02303000011c2853608c000143ec4283c27204609129023, 0x56e7f4f207758ad80168008620594bc3436e0aa0d82c0010c40b297869082091be6f80a81580002c66d77a828542d88420f54a2e12dab73e67f4030243c80a8000764360901200048c090120004124391702404e0900020f, 0xd20021881652f0d0151b88340bc000639f48acbf0549d2445e502920cd8cd7c9e972b296dc06176770a9816044a5e1cac13c65503d18f32508a12c8d3d4400979e08690c4159e6058df20d1be0b70845b10854283d3f22e, 0x7e268c17b64824734af86d000400c12210d8001f93f13461a9b241238c6da0d06b0006f4dfc1f0d400031ce99f4445e502993d2e45d9dc2a608a1cac13c65503d18f32508a12c8d3d440097b043c0fc9f882f8246f4dfc1f, 0x14a4205aaa50141b40004c402b5a100f616a0002584c8401300008d4a0b504780002ca5e1a43151a66c3c8e337b07ce6b6411f0a846a505a81e40001616c42107a181804988a27c568cbcbb08f000f51f31cd3021e4003f2, 0x6980b4000630d9279e51af0d6e000b2c148a55cb49920da1b4000632a6550ee1e30450e43d42284b234f52c152e059e51af06e41a1a431336a343698c2fad30078798410481537c834768e33e66c838cce3cd11ea0a15089, 0x9d33e888bca93ce00149066c66bc2a02d18ae584d15533b01835adb546aa16602d000fc9f886a8246d8dc41a0d6000318549d33e888bca052419b19af93d2e4b1b984565f9cf02d0d30183586c0da5a0398af2bc648c617d, 0x80ceb0d286d00070a4fbb68a4150001cc5d00b0000639d33e888bca0520b4d449e70041a5c955176e59cc1dc2a60581143958278caa07a31e64a1142591a7a88012f3de7801582c6f86f55cbdc9e667a2aa923380ac00063, 0x88a1b5d84208427083cbac7647215b1ce80d3e1741c583423db20be3393e5b2cae542304003647a8670de9bf6d6fb5f099d17c002229af363151eac5537f3cd5ccf711e000e11a580c7160ab8656c6683c80079a72416054, 0x6ceff4614eb87465e268c3392328e63fb35e766793c119a669cb0c10013be780cd000ff603b7c75b1c2294d85c6eb0e1418832748ea40d194001d84208429acedb7c81f034e98c3000f35e644718400203c9e8bc6ade6bcc, 0x700ec415c071fe6a5e68c12146744d39e3400ac0010672ce60ce1a08aaf7279cf6214001e51a89f0ec603be03533d9e68c19e71862a8ca1fe3fc000ff841048df1b66f83fc0006a37aaa07f80020c6be2a0ca00101c60bd7, 0x837048e81bf759084eb8690013a67d1117940a4169a893ce01d882b0d61a60389a352f34158003513e2039a9182e888519d13400031c9e0561ae7d1117000a4834e92aa1a5cb39e3401a4004e99f4445e502905a6a27c49e, 0x6f9084e610a00106a0e1c51fe000833f033ae60ce36435e6c5f209a00018c15ce99f4445e502905a6a24f38020d2e603bdf7ac5545db96730770a9822872b04bb9e32a81e8c79922fce7a1106c84b234f512f608781f802f, 0x31e6499e90a0001a08510a0010e49710a0006a27c380352f348590a7da2684d0007a93dc654f38aa42c0002b9d33e888bca0520b4d44f893ce00349a979ae884d10a7a93dc654f38aa1a4000ff2146e085000837048e29bf, 0x16e0c0ee1e22a605a1c9e32a855cb487a8450963bc8d3247a880290014abd5a989568acda28bf4f8584bd2a93fa42c662ba536d48bc10e0009193d90b0012e4a5946490428ee1e22a678caa07a8450963bc8d3d440097aac, 0x2aa2edcb3983b854c0b022872b04bb9e32a81e8c79922fce7a1106c84b234f512f6087bcf03f07b90c4179a3824d91cc9bf35e4281580083f2e5c0413371048180b72144048705c2d05885613631e6488012f69a42800101, 0x9d327a7d4b93500b4ff1d10d26ba299ad352ff1b340735e66659b966f68a0aac716dce6de39a33acf904d00039c745d9069000ed20b1a83a20b41780095d184168000c60a4834e993d3ea5cb80222f28169a80561a44d407, 0x82b05cde97e36a6e2103f237c438004b905673814ce9134f32793b435315485407810710e341713400031cb90567380102920c2ecee1530450e5609e32a81e8c942284b234f5100608fc0d1b9b730554850000c60ac14906, 0x5f2b862bf83326c1b302f00018c14ce97986a5e509a9f40ae5c9ce05e008ff06c35c711d3c07176770a9822872b04f19540f464a1130484a7aa4682f0013ea748290572e4e702f1344384d0009720ace749e9f46d9be1fe, 0x9f13d67b82f00018c4d4b9056738010299d327a7d1a89e60b5ea4553fc7443606935c6bc65453966f1cd49ad45101db33dc176664ee02287322160b7b3c61e8c91ba593089d4c2484ac124242619400014ce99f4f31e51a9, 0x2fc314168ca36a4420b10e05a000da9a0765059cd99833ced5ee9c62200027d02905a314bf02f9720ace71069d22688741882c6d1f919e366dbdda9aa1940027d0c52fc0bc149067bcfc0c719e736268000291340bcd40ca, 0x7ba7189700005ef79f818e33ce74888000c72e43602f052419cb36d194f785d8165825a4b218f324d3497980442328004b9056738e8c163fc0bc0102920c675b80bb02ca5d22c348620a86500005f2e4159ce05241a74cfa, 0x3d44bcf04348620a83480005241817b6335f2e4159ce9d20b4ff1d10d26ba0b45321c6c0970ca7f8d90d310a7b6f79b81a005a0001490605ed8e5c82b39d3a4ff1d10d26ba0b453360328ccb6634cf6c889a073a660cf3b5, 0x3c10d21882a2660020344638ced4970006f9054dabf136867cdf37f1940003182920c0bdb19af05af525c82b39d3a4ff1d10d81a4d712e82d14cd83e636f064e3406176770a9816044a5e1cac13c65503d18f32508a12c8d, 0x5af503497e18a4b84d11005a0027d06918a5f816cb90567386512e831058db9b57e24b80002920c0bdb19af05af525c82b39d3a49713325c000318299722ecee15302c0894bc3958278caa07a31e64a1142591a7a88012f, 0x9d20b5e61b09720ace73b4794665b31a67b6444da91082af50e906c00018e7482d7940be5c82b39c008149069f4315cb36d0d86b9d399d6e02ec0b2c12d2590c799269ac10c02210d20001490605ed8e5c82b39d3a67d1af, 0x9e4ed0d84550d2438853de6e0675cb199340d99ed9a60520001490605ed8e7482d7986c25c82b39ced1e549e0d26643636634c269f8ba7334e41ca9be0d20000149e8f7054e93e636edfdc29be33ae404d00005241817b63, 0xd2000bf3db35a6a5b306c000f3e2d3d03ea5b23c99873ede5cc19d0d2001cdb983406763382f0000a67d4ae0560b5e81ac34a661b282b00069ccd36705a000d699934cd98158009733a4149060567380102f6c60b5e63ca, 0x25e5f5a590a0010e8d24d84042ec000296cedda2438038000a6c43a79af2de51b035f0384d0007d6fb4d019e7361b0000290560bccc069334d9dbb1a479af2ccc9b06f41a40002b05e66014cfa0d2665e706c340dd9bd1b0, 0x4e073e093b238016c0044d83e2ec0b29721d0d21885b3cc16c0029702c12de50378690c5468f50b6a417b1084fc16c000632a6550ee1e30450e43d42284b234f517d25eb04c618f28c5099d90e00018c398af2c4578c798c, 0x800268001d625effc61a197fa4cc001d73ad03c9780089a0a4d4910361034889d625c2521d4529b04b8002a13aced44a45225c00210baf3ae73dd61110000a607c0017616d509d676a252291100004285d82981f135d785b, 0x2be000d444b338d90b100089a0a610c1f398555e503b35112cc0b646ec670ceb982be00014c3a177362004523ae250aa800736e60ce9460001a414cfa134680bf3a37b6fae2692e7a0f34d243a9b11484a13384307ceb9cc, 0x9f52ba268292c6724eb83b2205a400420842720df9d67aa58c000296cee00e18bb380ec8af8001341a414c4d2be681b3b80176700dabb2134000a344d0533e8bf3a37b657cb13ca8742ee6c4521284cceb12f352ffd0cc07, 0x129384884e20540008812e81f050eb9100007408840f25c000e79d6826440004fa95c0a5e51697582522902a88e309da92e3830181500021443a1881652f0d1e544d2be6767d4ae052ec9c11c30551b60d83b22070815000, 0x5400014cfa6cee005d9c07970f0cc39d6f2664d609a876fe01d9d32be00014bcc79e690cd367134001cf829792e8c5d9a06ce1b00039f89a0acafba33401a4000299f41a43644d1352b8af9a07460aa1d4d88cb148d94df, 0x176fc1f282b0d2418b499a736660d1bcd73866434800052f5e242020d86c2071af768f14e91d96f85a40046c3ea1b00002b052f5e243a62be668348000533e81510673f1343486c2be680cd17e79cec4d61b281f0f0d6c5a, 0x84307c949cc392db4bc0006f727c348000520a9ebbe57e112034ceb004e7df5c52380809c019a794250d79ba81c604150000520a9ebc487e0f945d869792f28d7c0e360604dfc203b4df0e9c3b837070dc0690000a4153d7, 0x526be071b030230a241e50006fc97c203c00027d0c50521a62918e35f038d827f31e00014bcc7686c0dc40e31c748c700083505ce018e0000a62444d7ae608004fa18a0a40139f7d6fb6291060d26e8bc448378f5cc0000, 0x432428bf90e8627a40002a3006081490672c638a319d6cedd9c00bb36463de63b43609c2072443a4638001066ec6be07377360671e698f000418151803053e8628297aef95f80bb31e780f298131d038e0110522e18c7000, 0x7627c206a933ad0860f9d7399000150007ae442072916f8910eca708247c00011030275c99c1435a74ddb910000f2de49ac81f034c09ad2669fcf780031c0a8c01829f4314148bb796f24d640f81a604d6a7f3c04bdf4bd5, 0x9f5035b1cb3450fe0aaceb796f24d61550013e81545b6c72cd143f8053035b3bd7304518ceb963006f6101cc2aa660cd3ce2aa001e49552aa0020fbc33ac669e01800000a67d02a18a600c118e3d2f5cf7c3a9b1148d9069, 0x7360bccd2844040ee1e45c8b474cd6bf83d20001545b0533e9ebb672aa600c114633ae58d017e31cf261d4d88a46c84a1f02aa000cc19a79c638000296cef5e7d4eb86c009e4c388a51966e9a1340314f79800000aa2d829, 0x9d70d8013c93d30e2291c018b19434b809ba5e0f00fa2aa000dd9ba7defc8d019d72c780001558900aa2d8299f42ede5bc93d2314d640f81a6b4c0bcc4fe780ebbe97aa58ca33002c6001e4bcb2ab1201545b0533e8cc02b, 0x3406f1d08c53d27a4001ba2f07a4000029d70da1c4658a45541545b0533ea6e9637aed9c611a018a1a4d69bc2f103ceb16300000a75c368711966ec520533ea241c0404e00cd0c50d23e8bc12f2c60001545b9f455624163, 0x3af2b9fc16300116e1006a37adf1c81a07e467cdbb7f0d40001545b9d600a2916373c250f4c48380e007d1a00d66ee1041437a6ddbe0fa0000a67d0c51f45e0978fa00000a291631293adcf3ca2aa0aa2d8299f4f5db3c47, 0x83e16cdf3ea0b60021042137a759be40f81a6c0e9bb03d20007d18205516c1486a2c6f284d1993ca668d01e044b07cb18006ece41bd1da3ca000aa82a8b60a4b1b9b31e58c0002a1f4608351bb2ab16c14cfa340781f51e5, 0x3341b017800128eb2291d076d064d81cf81a58c000fa176608aa82a0533e8b197e3d275c2dc0f3ec6b1bd3cd33216c0019a3ea7d8001f5842f20eb1ad81e7d4001d725f03de39ac3ea0007d0bb794608aa82a05275c9783b, 0x8b60a5e509a332794d019a2d27f8000fa3045541545b0520be0740f3fd082109db05e0020786c794251d603b8a473dda9fe00103e071ac79a664f2b663346a5e3b633b66bde286c0005541545b05258c159ad79a661cd82f, 0x3fd03cffa0139e9c1bdc1625e7020fc1237a7f8003b575f14897869402002079ac076f28ff8003ae58d3f9ad3fc0007d0bb304554150299f416c1797e95cfe0351fe35f038ed1b06f86d8e9c1b87616c0002a1f460835155, 0x1f4675cb1a02fc0be1d4d88cb14a6e89405e0027d0290b6f5db382a8b63e8ceb963405f8c11558407a4de82f75b0ea384d88a47a4000fa3045541545b0533e82d8c53fd080f49bd71a16c004fa0b63147d0bb30455415029, 0x5ee8cd5a8fa0006081482f7920acfb15f0b600014c0d81e60a1d0bb9b0f5c881b205e00014cfa05516caa8fa30416debb6733ae58d017e3d20bceb92f81d0020f9cc37ad8cd7bae36c9c12202a0013e81485b7aed9c1545b, 0x6081502984275a07c0d0b66c0998c37602edf39d3798429be01652e43a1a43116a16c000168402dc1b84b8423707a8fa446a950c0c042a0293e2b4466abd292b73e68b866204268791450a300c2d54108816a0000b2a9, 0x340d9dc00bb3646d4873b220c1b02d8003040a4eb92f83e4288743a177361ebc00364730f83fb214001e59ff21c0001492f83e75c154fa20c3e9b1b769667d9143a47b86a08500005303e0702a35e765d23ae3589c1d78fa, 0x7924cc0010a0540a675bee7d8e80ddc21374759d0bd581f0350cbd441912cd6bc922000015029890609ebbec3784280002a05216df73ec33e6ec85448378f5c2d80072b084d01ba3acfa4850000540a4c105b3ae428ddbf1, 0x33af59f29be1f40008502925f07ceb91021d0e85dcd87af000d91cc3e0fecaa8002204282d82a0524cceb92f3764a4bc41f7e27308310e8742ee6c3fb3647c099800220428150298426e8eb3d581f0350cbd44186b4d802f, 0x8cb27c4a0699bc0ae704e30b6000150290b6428881331f5084eb40f81a55417bcb7927bcd69f534eec1e63dc3a074d0cb866cb3bcce02f000418d83b03a074dc31550004cc8810a0b60a4eb92f83e554830fa72cd8dbb1cc, 0x70066815800056608afbc83340ac0002f6f61a4e845276000a6c1ad874f24aa800128f26294eb8753609980081d03c85110001082109db21400015029890609ebb67004fb0d04520d23e80002f9c80aa75c36004fb21c452, 0x28cf34cc1820000bc7d4200b60a814c528e0251d6a6b7a8f9d0c9cb3651a1c019a3000001482f1f44401585b2c62521d4529b05540002905703a0790e9d660a104213b60ac0002f266554d682b0560001580230070101448, 0x35866206b793b4669be45a2aa00014c3a17736232bd76cf374d018000016c178694ff14a1d4d82aa000178fa052440aa82b35adedd81d00560002d9809b10e81590605e3e814982186428d6c0f0560002d82a053039f39ad, 0x13e8158c52fc0a5ebb673400bc0002905e16c15bac1284ce294d887458cffbb581e73c1580005616c178292ab03cd606c6f61a4e7c524033621d02b0005541585b05e3e81498021c4183606c0000ac2d82935a554c03cd, 0x4668d03e72d2e9de5c6e0760080006c0b60be244fa0572b9fc0c5052e00e00022be419cd98f330269da3b53609c0010000b73e815cae7f0314bf02a052f25e506c20cf9cd018f7361b0003c97946bc3600005f3ac5d85b, 0x5d023db23d43386fcdeb6b7b2fc0ceb9b05e00224c4a80872415800798419d649f0a914a023b69f52b9141d07f86bdb1cb305400001106052d8cd41a98080a4001b035f038148009f40a41502b2fd2b862bf805f1202d86c, 0x33b19c360007966942d85b00000a02bcb8ae6981645a79010ddd1320b6000013c979512414bcd1851281502b3940bc2a000798419d84208420bdd61c28093ea572283a0ff0d7b639660bc003cc79a418e40ba9f501201cf8, 0x3586c5e93e71761a8db1c5836dfc212207861a80037c7747302106a0d4000cf9997542ec003b393a268003a774ca1047842766ed0db08f000ee9de1b611e001cc39a33233c36000004668d006c8ce006269b2762004001a0, 0x82a70601c0535210c628000041a8cd4028930040088f74e664d4c056d8d98d83e51766d8e337c82f06912842184001da3ae7786f4e684283e2ec00002805168b608f000008cd3cb31d15c2dc02002e983608f8d5015b289a, 0x18adf08319a19e695e699934cdb1b30fa360680ceb637d6fb1ed1a83962ecdf42038c10a0d0bb000df06106a20c668679a579a664d3366360d8df29a8396895d704238d0687d00000500e02a2035072cd4bc419e00001417, 0x79a040cc4587303e8398af1182444c10e1760003b39b730620ab17968e43800076130260000633b854c114395830c4f19540f46209cc2284b234f50c81f43e8000761f43e8000031f43e80018529e6599b8fa000008350c2, 0x14bb0238c2000a5c223cc87e3a154aed54a308001de3be110220000a81a9cd90605a16c5d800004668351061842ee2999934d015b64046cc694d8363350711da3bc75c108e6bc70d4000010631841a88319a6f82ee021a6, 0x4c48a9021320001bd2105f1c20002e06117083c3080043636c6d8000ba8506d800004f31e6c6a80b15dd141e86a0594b8c25703845f8db568ad46000a87c0fd798c20000094bc0574507a1a84406b3bd428c2530a90748ed, 0xc30a8a7a4945e5561842c0bca0615a955064e8a394c3dcc182393a0007f21695500018d5c0618549786d8730b8af1244301c22d02f13252a4cc8214f00083d3f0b81669e09980048c4c8990004164c94b2954624c80025e, 0x1caaa511a152aca08418965a02ec000020b83a277a8580ae8a0f4350880d5e643d1ca1852f42a4925590aa232264808f15f5f858c23afd87c0fd798e500086cfc16300086cee95f0001101acef12a209681560002bd5c0db, 0x6b0d8b741ca0002a06a176d88ff9ad184000011a534d0145d8000d42ecccb7a73a661e5906360dd835000004150353cd7986622bc6a076de5ceb9b80a6b0d8cef06a2ee013d208867dd141e7cf16df28c20b84e9428e8, 0x79af2c72c0480a0a5b137336103a001a7226749da3ae8a473434bc73944e8003863867060d113000698d4b6d1ca000010540d515c613cc8d40ecce16280a39606bff226d89192e88b4311c30c40009fcebbb03a074dc3113, 0x2fc54caa1dc3c608a1c87a845096469ea2f226160994122408a6b3e3000003187315e23081891328260bcb4e2fc0003b1832f2001e6bcb052150351a72d85b0003b475d148e686978e728b6000388749b19690000082a06a, 0x12e2756c1960003a02209531e63c000461d826d6c18f000009bb3e533a6f1ec1850001102117e300dd80b2978690c4230ec3363a0c109b12ab60c180002ca5e1a4313cca0a150b621083c99a2e4b6adc7e1e400c60800063, 0x8c1104ea828550c8fb88916caa9078dd23e4848a2fc06c0281c0a1070002218a1142000508f25aa284001df0700e0001de06c0d8001960b8a61460164303015a0bf2b25acb32b712e2104eb1713a000230441d03b0c7c75, 0x79af2c7293a35af5a0040f81c0a679455809015cb169768eba291cd0d25b1b684439707cc1c1b36e6142303857036c308951362241c0001121714c28c5480593f00a55e224000ea1dcb60448005710aa1906152eb0030800, 0x6ca6b1b102c5d0ec0e29c2086e1a291060b669d163d76ce72ccec202626842d8000713bc833cb184671e60380000082a06a72c311e6bcb1cb0160213a35b03a07c00070e18899cf6db05e0d2013064401c000004150350c4, 0x39a6c1e2b633501a80000234c6a60085b00000a01c05352150000540700e0000020d40e02d8c2796418148e5275016021ad81d03e000a12d2eb8b61cd71edb4e5838000e19c41cf142000010380a81a9e6bcc8af1aa02b6b, 0x388719c40c4000009e690607127872c0580886450b626e7178d83d6184720ddb8f75ef1cdf1c638269df5c1628c739ef4123962840037b0d2706293b51840024f1ae78eec4eb1d16f6284000020b70102a106334665e3b66, 0x7361aa2b8a1352f323544a892d94162e8363085e442017c69c35000005016020e5142000011067360e24f3cd0a816e022190d4285ba9b07ac396008c23906edc7bc737c69df5bde28c1a800106350311d71cd396e3c72800, 0x38a73a0d89a0012e5e8913000008353cb8ae2844d03893c6b05f0bb6c4fcccc9ce73aec4cd0be000008d6457071279e61b1814739d8b80334d88162e884072c5f000004f2e2b83893d008d302c458f20508000040e24f106, 0x38cf302a06a0000081c06a79715c4d4058086963535d002285d9bb4388004001ce36444c508000041a9e589a80a6941c46a6bb279d8b8035c005b1001000008353cb8ae0e24f0a11342f9b29a58d4865ae9cc83cdf0899c4, 0x34e004d28bb80af303699c7613bc3c8010000e24f06a762e00d719a6c41a8000028030080083893c1aa291ce7e66ba761983581a5fb40c43275c350000040041c06a76905a249d1796d88cc06a00000a00c02388ece0bc49, 0x7900b0008000040e24f06a8bc1b4e74ba79aed42a05b3830120b1c60da0000103893c1aa2f3b17006b8d399a0032e9e69060a816db9b968086c1eb06d1841b400380390ebe10c1f38c6f8ddc127d672ccebde0da0000106a, 0x795125d60943847062941905800001001792f2a2483893d12a0202b8061501782c05600001001792f2a254048920add60943847062941905600001001792f2a2483893c72015c210560000103893c1a836c5734a2ec00c05, 0xc600800bc920cf2816404350da41c49e8bf12415bcd0a8ebce0bb239ce00a4a9783e71a0904b06eae1548dd0d4a957b06a00107e108f60d4000010017920ade68547951241c49e058720e4c21058000010017920ade6854, 0x382ec8e7380292770a9822872b04f19540f4648c442284b234f51001901a8a593966c0b000063004005e49067940b2021a86d20e24f45f8920ade685475e705d91ce7005254b8160d42fd5a2b501471a0941f862a4035000, 0x36e70def37033a0e0003b170065c3500035e74e07038001278e53d705800000ceb0560000082b002000013c979512415bcd0a80b0e43ac128706293b505600001063002f24833ca059010d4369056f342a44907127a2fbaf, 0xd05bc5f0000c6004159532a8770f18228721ea1142591a7a8be879582630c513e284ce05d8000c60041587315e5783698a3181e4beb481340003b17b0f20003415a0da0000100105670a02106350da5b18383a7279eb06a, 0x312321680360360286ec4356a8cc89aa93fa098792954b84c4a70c80003d8a804c5d64c400297466a6d548cc2260003b0dd1ba000c219568c3740007603606c002ae03606c000844fa4955b8814ba320000d51acaa461000]
private def c_0_3 : List Nat := [0x862608cdc401e40006e9be0d61ac003e53a474e070dd0000ac014193850120b9c37aed9e0019d3b4e11b63fb388e0c4d01652e2ec64434862609cb2853363a0ab0c80001100b29758255c5f0c21770d2189821d0798cd895, 0x3853ee021cd7820e1e73c09741ae26bd7386321be8dd26268df89b436ee8c6e80074afc8db931000005c238a32e374000dd36e6d9f88c8000004011c183270a02417432320354126d8711b486b1342ec7906b000a5c0b434, 0x1e5048358002b45acad000007334b5800007330ad000007328a800029600415cc629600000c37296000010dd382dec9c93a79cf402dc0439a71a08149000004169ab274001bdcee9da0b49c8000040add609438314a0bc19, 0x75c56a3b4ce6c66d0e9bd605a000a580299334e0b06b8f0568a84cb1e4002674d199e1ac000dd79c1ae0b37b8f00b65d02d00052c158021baf38d3ac399270a7dc042a12e8e6ccb0d60b5ebb672b4e344d0bb33b339b61b5, 0x9e80e00000205a695d609438314a0c9c28086a8e6bc105a000010dd2920b62906993e4e49d3ce7a0ef88305b33273a0236c0520e0e6bc50840b4003766f46c01c0002960086ec17833324169061e470a7d838808540e6ccb, 0x8085b24f3b183e70ce5b696e0675ef2252d80000102b385010b59c3762ef2268c82d8000158027aed9e2699d83eda4e596b000009e0c0475833483038780374791cb7a66d0e9bd6292001d1ba437a3c80045b9ea374004f2, 0x7526e0b58000040041582d34aeb04a1c18a4dfa0bc193853ee021aa782524b61ab2d670e09c4d2df3ca2a97b292000bdbf17e468cbd8003686ddd23f03465ec00002292f06023ac7803c8e59b46c6f58e996f000008159c2, 0x704e24cb96b0000ae26c9e898f9cea1d281a4e8000020020b601b85716dfccb9cc77e150d33c027200015c4d0580b42d8000040ac1694975e705d637b2724e9e73d078e4182d99993d136023660525acd84636c60b4003a7, 0xc6004398af0da230c50910f2261a516f0000ac0140380adf0e644d05870a4fbb06ff1482a1a6774e8cb59a22720001580289b279ebc04804708161c393f0720dc522724e8218c534cee8b5c353666e1d1bf134410c00001, 0x12a2356b9880000ac0104338d00e0293a6f87324f27089af9df89d47ab034d99397a4741d80547745bc0b29730b0d21898233663c9c8000c6004b79532a8770f18228721ea1142591a7a84c079582244c510227cce8c2800, 0x37800015c4d93d0560b0c8275064640000560082dc0589b279eb9c33844e60d9a10000ae26c9e2730720d0c827200015802087134e313a8064e4dc3f0310ee9d4c4a0a8f3c9c80007a110b798502ca5e1a43130466c740e3, 0x3e00011686e5289d02f1f00008a42e809012000049fc43c8d83c44e01200114930260001312614087bc002290baa00f48000b8a61460161802fd5a1dd0000ac0105b80b00e2682c93cf5c0805434ceb04a04338714a4ebba, 0x5816e029a1190eb1bd9a734c6f1e813033053db5c311f460002955000ae0ee8611b67f11795552ea3857a5e4930b2181e90350ac2f281010a0d4aa7d3de9e0f71305161dc04a754867c0f6826408a892927c260001149f0, 0x2e85d0000e81ae558fa800005006019c13e0000158028371360d1a139aeb8d53be3790041602d3dc0001596f52e058c2c3486266cc144d93c6f1f29b7310fc4de0003a663e071bc00000a01c051fe6840002b0051364f3d7, 0x79c5bcc29bc3b854c0b02252f0e560c34862609be1e32a81e8489e63363a04ac2284b234f50983eae24b59978a4e61cb49f2ae624ba3472f406ca40d5184aa5b60c0198731aa948000b403110b0bc13d4a2e429052000068, 0x84ae24b5c8d32f148f536b72d27c3c8982ae624ba3472f406cfb2d00c42108592556e13c5c25f196b914d13c20ece9968fe290000018fe1fc0006a8c2552300663553ec0003180100410c9c9ee3e01120d9cd75cdf4d51a8, 0x81f1b4dc3e731e1187628212c2716c1ee0002605f4522f327da71742d60003180200210c9cc1b3dc7c02214880a715be1cb398eb9be9a87745bcc29dc2a605811297872b061a43130478caa07a314244f319b1d0256111f5, 0x3d45acf71cd3f1061d737d3546a1e7185378608fab8232edd9cd98f7ce620d1ba53fc000e21c682e7e00002b0050160084389b275be4173987b9e9362366fc8da19f6fe7b80002b00410e02c9d82e3a02244d93c73deac0d, 0x15e1ce0c3ae6fa0ecce1d021cf49b145b194328001d5408804ea80048ca1d008000d0784f080039a7e1d71aa350f38ff8000560083180189b279eb948387004219dc2a605811297872b04f319b3c65503d09132b08a12c8d, 0x39e5289ebf34048146d08c00086d91a0500086d922020002286f0395aa378002ae0d004d008000ec610c20004369dcb90004361682d00048c1742d05a00082507a4a0b4800300bf4a834065a870b40012305d2e443800063, 0x3dd2023ac0593b05c460731222bc4c08f0a8f39d337c396328512153c22d92f2232beaa48705a034899211ec3f2790b910f5749f151019014a7cc210451275465a545783bc7404469c8049633e282379d39b81c60f5eaae9, 0xb8058602b417e7cc050e407c489749401b40002ea121940001580289b279eb948387004219fe0e65f8b79ff3dc8563ac804462d8f0a424bc57c822893aa230ca88c00018c158020031364f3d729070cff17e087004b79ff, 0x28eba446000005015461b807afc89110e0000ac0128c0b805a1a1800871364f3d738700602c9d82e6144785474ca914c0c05682fcf9844288369f8bf207a6cca01041b4001231042080000ab082080000129880a3a5462a4, 0x5618c0104389b279eb9483870042208c0b8a621928c548058112c118002a1a091568abc8118030a2fcca8cc11e7fcf42b73e6a6e028540cc1801349d1d2e984c0ca6f905d021cb398d106d34367c438c23f14b83901f143, 0x861846d89529e05a18ac04662fcc0193180ac8ffa880df0142a49d2caf39d337c82e72c8745b11ae087d376736489d71b87e4c74b00430000ecce16a138df5bbb1e3a84880002b89b279f3ba73620ee0696a138c7887000, 0x72ce60c73ac391008e21cd354eb89e8009de3346ec5b070fc4ce1a27344f40000293d00db588c774151e83cf2c4488000023430160193a38b06c460001184c0a78438626142180005600a4f44d7ae520e188f118ae0eec01, 0x8aa664d1bac7d2fc8e41d633ef487d000056008218c889b2789814f862614c00051f44889e9408920b0168050000088336979eef0a01a9835010e3140000008830296d2ef0a0140000710d4c04280000013ba79ce989eb69, 0x4e260d19a758ee0e41c680450c00003280500001ca38f00a009cb280000a041b8384e89d000004714de404280000319942f24889e8000c6004c50796b64880002b004419cc3966d201421c4d93c0402a029352e9e7936c, 0x12308a12c8d3d42609eb891184ea0082c05a50c0002b0c6008830431911364f3d76d2e587d16f3b854c1143958278caa07a12308a12c8d3d42609e93a6f8e24cd3ac394500a1c491f40000137c20c50e02854398f10a1800, 0x695040ba0fa0001a0ae0c400000a00c0279ce98d53a775d16ce20c410a2140000200a10c6449e20c3e8a18100a80a42dc02802735d71c6389068211836ed038d80290000ac00863005134b79973b854c1143958278caa07a, 0x3c65521a07a122628cd8e8845096469ea1301e49e93a76e311a51740d2669c4cef1ae558a20000560083180180300814843191134e68852de770a98160450e5609e32a81e84898a845096469ea1301e49e93a76f068621c6, 0x93c521b11ac35b03ca40000040a4a23ce00a0407d40180410c643ba76e600bf18202ca5e1a19b1d0521c34ef1ae558a5000004664cc36b73a108a400000418c00c018040a402843191148b79853b854c0b02252f0e560982, 0x1f4510083ce74c528461c43005f8c101652f0d0cd8e812a521dc15c362f9c1e8e311ab5c1480005600821c02802528e20c81f4014a2010052f38461487705f94b98002d0d0cd98289b279b2bd581a670c7b7d7ce6fcae000, 0x27a23cd4bce10a52014800004556014013883fce30292de614cd01652f0c4c13898693bccd9f5052001dd0cf0520001580289b279eb8431911480282905816c4a40534e698080050000ac0102900a10c6444d93d00a00844, 0x58278caa1741881e84898a845096469ea1301e5a5043000008aac01804015bdc63053014e33af6fc6601480005600831955803008644528e0eb4e5c636f71364f0293005f8809dc2a608a1c8913c65503d42284b234f5098, 0x8045bcc294302ca5e1898286866cfa8cf000008aac01805278d51ac75d03ce59ad3aedf1e7bb03782140000219055600c0200a710e33af6fd068cc1802fce1a1898202ca5e77c343ea66c2d8000c6004b79dc2a605811439, 0x79c1b0d44f28aa1080002b00455600c0289af39d49a81cae9cd186c0000ac0149e2aa23cccc01805134d5198778395ce8420d81080002b00416c148c82ab0060144d6c4da1c388519ef39d49a81cae9cd1885000008aac01, 0x891342a3ce74cedc461c43005f9dc4313040594bc343363a04a8427ce38c4683d5ae16c000022ab0060149e36263e06842000320aac9e05210c478420a8f38a408c7740a4000290863202d885084108000022ab00601042, 0x38d0142a1cc7880a4000022ab0082d8858926a9e705b0000ac0105b052320aac0180411002c4d770e9ce21c676edfa0d4f23005fa2ac313040594b9a3868fc0cd8e81c60f44a88d5ae2140002b005278aa88f05232200c02, 0x6cef5cdc92e7a4d88d00850006c82dbd739c746544aa95afce5705b000700e1c0280272c2d80005618c0115580300a26c9e7ae32014bac0b65bcee1530450e5609e32a81e848c2284b234f509827a4ea0d37c76e500d43ae, 0x938eade53b898527e504a275a16dde41b10a16c000853843220d1c180b020d2085001308644a89f2690d5cae1f4320001d03850007d000385016021c838272e099b9394f89ef1b719000042c0280272c428009852a0d21ab, 0x892f08e5b7d3eb1364f37673663df3988346e94428000045bd4b98586205a1a19b05255600c020867b8fc41875c6f0e5b7c0860003196f2a6550ee1e30450e43d42284b234f509858224414c5227b27c9c84375c16c21800, 0x38c72c42be77e263e06be539e6f9e9411368214000010045560140130a5bd4b8168690c4cd98200a10cd53af38d125e11cb6fa7d442997730620d1ba510a000158022ab00a009852dea5c0b43486266cc10050866a9d79c6, 0x2724e8ba37c69472ce637d3ea33dc4b96730320c4b473ec5e80dad00c42108592556e13c5c25f196b914d13c20ece9968fe03600034152190000158022aa10e2496f52e6161881686866cc102980300802c4d93c6a9d7bc2, 0x860a4aa9f709e7b8278003005f8c104f001278aa81b11e150463ba086000318010040a4aac01804110b79853b854c0b02252f0e560c3130478caa4340f4244c51e63363a21109584b234f50980f210c42c053dd1489ec9f, 0x10a0f80504a1bc21400120236c0c4280075d1b41d83b0000ac011558030160149d6f87320b82989af55f91cf7a4d88da19f6fe1880002b004556014011d11340dba679c1124f09507af9dd38420840007188d07ab5c1e800, 0x81b03ca38ed08e5317504200010e4f15503623c2a04f0848563aa2316caa52f0853005f8af99b084000158022ab0060291e89a06e4f08f0a8e99e70298041124eb7c82e72c311b37a473c1dc0d81e6e0510f37cefc5d3846, 0x2ca439be4173666e0e5bd20760ec000020c610e028292ab0060104493c1082e298864a31521dd1b4058112c11d2028f99e856f0d048aaf0c0198811801986551c89867d274312ba308df20b9b3194970e59cc7a4810e7b44, 0xac011558050041d9f88300a6268427a46d0d9bf2084000011558050041d9f8053278e7c6d81e1080000293c5540d88f053006014050a8f382184257036c309303ba254a7ac002c8ce1899317e300c02885641be4e862, 0x81d81b2ab006013ce0d86a2794550360001580207606c1495580300802c4d93c7e20c04275edfa0b9aa93a10e36c0f7ac6b0db97b74d156790050000ac01005084df8aac028020ecfc418053135e9362368679f9043, 0x817039eb1ce37732462c192a05b265cd32b40a40d8000d734a680290006a8e09c677006c000020c6556014010520ec02c5293f282513ad39606cd53ae272600bf1013b854c0b022872244ca1e32a81e8b5c223d509646805, 0x76864e69cb80315ca4a791e46edeb1817a6d8d5c8cd0701080000200af0e024028b05253c9c88420ec0000200af3c2a01b809008a49c83930840d80000a52c013cf0a8419e2bb14327360f9cb802d8e2b949036604ec9c9, 0x561714601648b0d03100000a00a02c033991d9bf84884272e0104b06a10d4c432518a90ee8e709e0295bab808229942aed5c02102180014028a3a84f00012025c7c57036c309301e83cc500a45b210c0000200a06de1bc5, 0x10a000010630561885b20f55501601abc184bc019836014abc208325e84cc738cc56e7cd7cb010cc414360aa2005f411a0810a648b415e698214000684da2140007604608c001f118e1b00004809613d6c8a414d1d435800, 0x3ba3d07986b1180000280205700ce5c05399084dd3d5214d90219463ad00a2eb73340dd831085570184980f41e61ac4280000a00831403397014e63d5214d91ea4766fe12210c020963d47886b8542d90792424c2154ba8e, 0x5f2bd18086c15a38855117410cd4c901b000014241cc84212c7a8f10d6a0a151f712c2705b2aa41e3b4749242284997f03601410423ad811e0002e298864a30ee81643013d5b8c014c2115a1762e25658c88d000ae030930, 0x80282b0c6ec5e2bcf036f0d4204b36410a01c05396732014218b03c8dabb876eeb23b0488ba6ea0cb7f7aa429ea3640865184288c11a3d47888f0d6442150b655483c748b8248450930d25fc0cc1b00a55e104190cc, 0x6c8f54ed891000dd1b99d911a000011cd39700c460000b8a621928c3ba0590c04f56e3005308a5685d8ae9716362280002b00af0dd8c52364251d345d37a739f3a6b10a00002802787012014584f210c000023966aa01842, 0x1e23d63e0480961ae150b655483c5c12424c460693010720c8050320000140108c80501025a796fe0c9782fe1ac2a046b645429adfb1ce3a224419000296014014c9805011d61c99a7175bf95006532d782fe2b40a4541ba, 0xea1d400005842ae0980f31ee53c0b23356a300052fb094228000630e6010c906b000014158af2d040002004000009b5b6a3380e40000280610a0203238b0601900000500e3b4191140c819000064ae0308f31ee1ac19000, 0x52e7993f00400018c79aaa54c6484680402ca5d19ab511a000052fb094234000050c6aa511ab78427700b02252f0e5609e6430a94f18be1801e86622e32a9f0f9ab4844791291342ed0944f2046b0a283a80663e23000003, 0x6400002802036f0c024200866aa01c053980100000200af0c0dbb10850120103b087162108857900ca0ac17386709054188bc0e40206274cf80de8040000143584b7622287a88c0080100006311a88d078b854c64802016, 0x72000013f37ee75c1900005a7200d80000806c0200000af39e3bd00a806c0d80000a0081c82d805124e6bc503600002802036012254498080c8a4839393084020000047220144939af141c8000040140d80489215229845, 0x8c864e61da7ac67c221e856eae15489d1eca0a151f714a3489091f2283597e04206c2043f00a3e60d021b030a63ec820430000557104300086c21042000175860420010c8ee89d5700ec000010080c8d592f7a46ecdd3f2, 0x38cdf20d4523647301cbc10d2668219ab35cfcc3580000401601219802730223763ca769eb40e81e6f8233f007610c750d91dcbb01b00a08a4c0a78620860000b23356a1880003b13b0a85b0b841e1140000200b00a0083b, 0x252f59d21be346fc04880000401610c1f802731b11783aee91eb1a337cfc046800330d88eb9ac81e228003c10d266042800002008021ab7e60c8d73c10fc0000282b0020100110603700a00c4939a86472cf275d154e21f8, 0x58000010f514872c25b6906aa14412d310a000009a505a720163c734ef5cd5c5e058000028020561ae0fc2120d00a00c49396394e64f275d154e21f838d06a291b275e1f84288a11a245e91bb33cfc83f00000b07e109d7, 0x3930101641f396394d43ae9e4710fc1c68ab068d908a346e91f89bb11a00002c1f842fc1f91be114000158010040b4e41a575e7041644d84307de39c934e26a0201652e2ece343486260a0b19b364ad83519a6d8e1c42c12, 0x7462440006b05a0b0ddba311a00002002809009161a64f21f8000020020100282b20c1ae10c1f0fc0b4161c9808235b4b6332e605ca3d67ee6f8dd9ab81c764d7bae724e90e3169346911f806b0000140102b0d70843f02d, 0x5f80d81880a55e1301a0cc5ecbe1818891302b9668a8411096289942061b5a4831000436280a80007c4558980007c46308900077818831000118220451b61844a89b112114000050020080241f8426f9ca1976d0e68cd19f, 0x37c236009cc0d60c8dd9ab7a4e8df29d76cd03a079ac75e718e7c16062e50cb99a6d00d00000200a0ac3180400307e109be11b004e5baf38d049bebae08c1101d8453d0add5c2a90cc2747b0e81d81e4bcc2a1a44848f914, 0x507e109be11a0c601031000008020050d70860f9be11a246009cc11472c1a03b08af48d73e5302d9a0740f358ebc189c639f0581880033cdec349b436714a0c8450001ade0bac7466a8d9baf0760000280100800a10c1f, 0x724e38e219a08af041900038c6a9dc84500001402001728e60cb83b000010008323ae6ade93626ec678cbb98064000028040020c5f888a83f0843582d392f89eb08e30275e049ab7ca6f4db45b6fadd8d19977300d000005, 0x3ea0d00000200b08600bd305a234c09c97ac0c80000200a01000c1f84222818bf1069004e63d63020ca77c5b346f95ca1ab32e0ec18800972d841d8000040140203184307c1a401398f58c086b0fc72df888a0640ecd1b7d, 0x82d164190000050060147b1430560b1c40640000200505652c01031134a5c5dc3102d0d0cd9820d70843f41f06472c1a0457006ca649f882ceb8da9aa747339d782c2b53aa659500580001580433ae58cd1a0746114004ef, 0x5707e1082c37c0c44d2971770c40b4343366083587e396110e60e812af581e9810646741db96356668d040d7486a9d791138cf4a091c13650581900000a0ac0080483f084161be398f58c08310d61f9c03763646ac191f8, 0x8690c4cd9f505a0000202b0020140106b84307c3f0311340594b8bb3050d21899b0580ca778cd1ba0d01c4013540b5d79c938c7c20b1b28241a842b6c0580000100583f084161be065005b182d302725eb03200000402005, 0x38d068ca179206d240c80000418c0080400a2bc3c86d5786281601b80473600c128c71acca9848a4d260c2012e00ca0bae51de0d00012b2584b60c83200086c1883100005486a13062000010049df0060109a02ca5c5d982, 0x6b3be009f51ae8551181952e57cf0819000008020010c68545b2a63140b00dc028021107447512eb412f2230deaa55e19b15e1b5240792c67e544a42034169301d53d8898188cb4f8ae887a54544a7c0caee0a00d0e21f8, 0x8adcf40660f20281acef772d72219845e2970ac94e630b949d838000008008040c67755b9e80cc1e42e02251805a1a13e5826281601b803008e21f838d068ca17929ace41a000436800188000040141601b80486416839, 0x5743290228a00d3bd0a8820ee1b8f40660f28615a16627c25cc50350d60e04f2d204110da481c6f83107b04c6160f42c8200009181e83d0000558383d0001d80e01c0001a15701c0380000e00d6920700007604008000001, 0x3c8ae8188ca42a8104128a00c0806c36c63065cacb9d032000318010040100282c0370090c82d0730040c8348c6a314c46b8a5060781cd824a90052af0b8b04ca81617ceb8d51dd3e6300662550628b8f22b70c10d011239, 0x2c91a8b63ce9482f8ce0f6a281880048c1740c0180001d90d82704e0012302704e0015e1fd20a920f9aa5040000010040033bc1601b8040642e298518a90ee8160448606000a3e6ade1a2b455e1804b9661988b91ca55, 0x4aa1e41601b80447d552190d6db0cb93526e109ce8f617a451a8b3204a61d9c03100000cbe0250001d8128180009180a0140010ca150b641e2e0692bc5547dd410243c80602f83152a9f00b8170001740b81700017418831, 0x2c2471a832e068078363e55d26ac9b83b01c000ef01e03c000238ed5d80d00000205806e01401088b909c00e208ba47100e000008028010080ac3c82c0370090c86b07803969b501ec2f412b5101c0000100400201415863, 0x80ac1601b05b3bc0cc2a86435c5b20f170adc330d2578aa81002719805c0b06d0e6629410143c82d113a7c04700a008441d00d5680920307dc3a2c547414d7203186aa821380a4089d0b325549096c3c91f0d6039f8bd6, 0x7c46481e000008020010c60661942a16c83c5c2b70ccaa869020578a080b8143c82d00c02344e9f00b0733141b562a3a04e332778d705806e00c021d07dc16835088b40298920e8b901880e8b6689f880e00000831801, 0x4320654142a8647dc5b2aa1d035d078b823eadc6906657808013ac502e3311d0160281cc36a483c87b11398a4b62d13e0230309555000e1061c1b606a32e02dceb725c8450a2b3261a6345e81e6acd001900b00000c0f01e, 0x5aefc41f81f0000ac322d703207df801d00077c0e8190001d8860180000ac008049de350698140766ac0b8009de2081abf1344f9df289b08cb7c0a00000401000b6c73a65c07000004010008050c60d67782c03700a00844, 0x3a07c100720460ecd581404eb5c0a0003bc0a0138000040100082b00a1e41601b8050042219704629d90ada2824759d02706208c000030ce0c40005d04e09c000b262a09c001f11a208c000033160800002b690ce02912a, 0x63202c0000205618c0080405806c1680b5713bceec0180436c308ea2ac3640743526053c0b0bf58064d2f1f2466300378623e817d0b8cb534ac93e253470770f1abc8721ea114259100603cc3127c0296098a1042541a844, 0x7a46ecdd3f20160000200125e75ceb1ab818038000050040101601b05b3be0140108886435839016ae06d8612607747509510453cab016466b006c8bf18064d5906f4ba038ac017028311e03ac1285d452c523f10604f96e, 0x736e482181f0000080282b05806db13d2803008d03803646d4fc41602e000010010080141580b05806e01219802039e93f33766e8f01ab7e4e41bb41e3b4f580a0000040141601b8048660082d016731be1c493b14a3580e, 0x4327360086b32ee61cb19a780f044a1cc355148fc4187051b498bd633c6f9d181f000008028010080500582c0370090c86b7a4d880b81f32e669cc3c033c5ddf91be02e000010040020140b82c036fccd5b62017008e6b90, 0x8dadda0740f32c08c000052960080a00b05806e0121939b0043581f700e41cdb9239808dbb0433b4dec34bd67ef148df4c93f1060a81b4996e8cad4ce03e000020170286b8e8bac046000010050020100b8140160b00dc02, 0x80806c0000b00500c0b80001600a028140000080282b0081ac1601b8050050c80b02805c0fc1e04667422b96334f004a1be8a4f58fc46d0160000100400a0ac0f89a1770c40b2978686080b80b05806e00c027006c8119f8, 0x4e0a02787d5aa0b0002828547dc4089c12c1fc5b1e461e83c598e75520a0000f109074d6904f5047dc4e0965a2c24238e75ea09c004b99f2692573b63af14a380230004188b1da0370380f80018269cd79d9798f04d21c9, 0x700f00780a54a1b41cb1a04803c002460d0ab93483900005570838000ade758510e2ce1739420ac3f01a0005aa0c8288710681d418b3a062000018580680010d8320640002eb120640002404f0fab54168001e2120758e0, 0x914c2a41ce3b405047082bb01200006f3ace9c1b091070080dc1e20b007ad204e13c76c2a5522d85c20f048000e9c1b0903c57a2bc9d71360e02d5050a84087f16c790f620f166add548660f83b43c97d0501b018834, 0xe001049fa3f680cf629d05001c59a5f05896128a364689f065a8105ca6a141ed06201c0026257a1e0188003be778170d05560b80020953a97859a654f0180fc82c0009790024f4f02d014000006644138000d0ab80600c, 0xae09c000ed1ce0dce9c1b1b888c07a155dea084e09661203c000373a670e0e41b552a60778dc55497a152a609c13c1698932120c442152404798191a224cc5958272c8cb40b0070502198980700000cb38280009182e807, 0x518a5d4712349297a1501a010bbd0a80700074c081a7392eb0e1c1c8366e0ce3a806e682759c17aa73c6102406c0301980a55e11c208071ce3b57c0e001e170138161308b81402c22a01c0001560a0b0000155fe0a00021b, 0x7782681a000af2758100da579241011580309b18c0f25f5a400f000f31e798a018000e9c1b1e3070fe29751c48d24c2a1b23dcaf84f1d23b4190a64fa0204080800026449b09010000e981034e725d61c383601cfe22f, 0x2da5d95b8a6108c64038009d7134e9c1b0910707880818403c0b157048ad159a332da9f21397656eaa4051f3446abc9a25245c331021e45142004f006632a08530080000595a8c0014aa41b01a1eebc01200003412e0f81a, 0x34870a02007000040bf81f75adf06090681cd91ea1d3047011fa9c98e114a278076d201c001066f874dd69c98e114a27b9870b170081a775870e0e41b71aba275c4d83ee4003bc10101714c4325180590c0c009e55d5a0bf, 0x5310c946016430300abab417e5ccb8ab714c210513190100000817f18269c8301f6f8eb403c0d6c6dda59a289f5010e49c5758e36381c38a506e0e1d439ef522e1b6340f8c038000205fc0fb7c18269c039af3a4f31ddbb8, 0x3d257d11a153de290048324422883c97d0ca030c6348012001e600f02c55c0fab456a300052a906c1286a8f35e003c0001617e5cd5baa9446a950c00a3e69f0b8aaf268949170cc408791450801460198ca8214407c0005c, 0x59e5089f18a318ce00480020c675cc420097084080081ea0246e0373380c1e68b7018058ab81f568ad4602f70100003695e490404561363146303c97d690030000081ea12c083cc01e7f14ba8e2461b4af25e854a99248f3, 0x390d91ea40337e715ecb7c82ae18debf04886c9c499d730021dc19c0602dde68090b8030040008402dc180103b8788a981687278caa07a8450963bc8d3d41e4be8b55310c9520c0014ad1578bf45c3315b9f33c81803bc33, 0x2fe418080c134e01e4f45e356f35e602f054726024fa95c2e8ebc1f7f84580d807000040bf8c134e01dd80088906927d421186f35e64ae81cd90ce1d0758720eb36500e00003bb00205fc609a720d010e13ac395082108c3, 0xa81f80441433a0ecd5809386ff5ff90a012000a5805008008058170280ae0f4021342ee188070a81f8044143646741dcc92a132cad4d37020a4d000900002c0202b00405c0a41e8042685dc3100e6982a1c238aedc04000, 0x86201c2a07e84269804414012031b39c375934cd94c98ba5426595a0526e9ea90a6c80594bc34830edc7898283213c2437f3360d5428825a403c00001008014d5c5e018000010170280ac008040160160f4021342ee18807, 0x852c0100b0560140b8141350780b29717700a1a43100e150d307e843080044143653260cc1801203088367386eddd64d38ba5426595a0526e9ea90a6c803ca33906ec23c038002960100100b00a05c0a02b83d0084d0bb, 0x8a406c000100180300001402e01c011c593b0660c45c804f50061d43a50340600001edf00800002805c029cc0130800780000e0200a01700a008e5c02018025f39bf37afc0048004d67300480000a0500bc2183e73004000, 0xc64d80c4880300000200127c5359c82a0000a005854052000118247600a00002300a0920a0270000400a01738a0900001f01c08c00008028724073d2046038000070106ecdd3f20460000d81f8e007c0000f75a07c0000c, 0x5a001232ae05a0b40010d2320b4001f11be094001f11600680001402e004020050160203182b0a87d00501a0f2af1d6c528e0039be1c5654bec1298602242da4951250d099c82027ece0088003be044088004464cc16000, 0x38aeb62947001d050c501c6923109433905a5349f820862ce1a08e60c80640e82e5cc11017830804054e1819000055810150007c45483000077c2002f00086c1702e0001758802e000004318040100b4c5122684618a890b, 0x75b14a3800e828af00c0790544c8b1c313c8059d80f70c48cd440bf1960b00527d564a68fa0e112c9f10e26752894d020110322f00880000a050058040c60ac03817002008ee1e30340942a2735790e43d42284a0583cb7c, 0x1620740021b038070000c0430ad05fa4d48288c9a23f0380015706801a0340000502805c0580701003a100096f8715d80547e0e8cdd0190000254b92556e2e008818000014020010c60200a0174bc64cf92a6854629be1c5, 0x52ea685faa9180860624521285cd3aac1314038e2c1404454caa1dc3c70e43d42284b234f51793280aa18c34336608068a0090c7d6e1711fad719c92703c0003180403c074912dd040074001de0420800000303a074001f1]
private def c_0_4 : List Nat := [0x2ceb6294702e6770f1c390f508a128796f8714073b00a81549635c042d44018205bc04c0000321200c0005d024048001de3be7acfd8120261260d812000c9d6b020058000ad95d0b60840001402e0143180800201036816, 0x2a04d8f88b120b5c103f07466e8058003be0e81000000a0500b80b0020200227c02ceb6294702e6770f18796f8714073b00a9050090be026ce47c80301a3100a813000004020796a2cc0018030000500b80b0020100427c, 0x1d080a99543b878c114390f508a12c8d3d4b04c529701adf0e2bb0828150ca17905460a1a43185c66cf30775349d45f9735523a4662a54303011701c4aaa6c0527c4a4018130414089d00e81e04216dae0b91180b01281a, 0x840025be1c5828088a99543b878e1c87a845096469ea2f26501518285d0d2189e60ee9d54d0bf552070030c04305cc5180d0160c07c3390ab20c10b5c63e4b0058000020100280b0c60501581700e020368161891484a0a3, 0x8690c4f3077146064c100d85ca693a8bf2e6aa4662a54303011701c4aaa6c0527c4a4018132040169d028b390aa4fc7eb1f0242f8098150606d9f88e407cb98030000100500b8050c60100086d52eb04c50161891484a00e, 0x6f87160a0222a6550ee1e38721ea1142591a7a8bc9940550c61a19b3040182f0605280180001402e014318040100ac008070da0594bac13143122909401d08004b7c38b050111532a8770f1c390f508a12c8d3d45e4ca02a, 0x4020170280143186d2a6550ee1e30450e43d42284b234f52c1314058622978a425007420012df0e2c143285e4154348627980c0063c88b9549080220180001402e014318010081b54bac13140586245212803a10009, 0x807004e18093606b5e01ca39107c05800760ef4ebc577580240002300b080038000080040d82400a18c0606d3b854c0b02252f0e5609e32a83103d18a845096469ea0f20184a00e841050ca17905460a1a29552c06030006, 0x280a00f805046040e20098046acd301936cf50851d281a0080037c9512aa56809388fd6011d295d2be59cb1012002543d16f91e2554ad7e9006019d295d02dfa9c6839064d900b7ae744049b035af00ec1c883e0240041c, 0x2c0894bc3958278caa07a3146521142591a7a8bc82a3050d14aa960301800580052e058f2009552a951700a55e024002973ba9750799316cb000480000201031827018018398af206628ca1796920140001701e00800804, 0x552a950c0c00388b80527c22740d2902640800d3a0f8026ce47e80200001c1380c0080043180552e0596098a044650a99543b878e1c87a845096469ea2f20aa1a431336060c105e0c0a50068000020103182701801cee153, 0x43180226c00c0000110e008000020020103c8010000103182701007c1480600201c07802018014ee15302c0894bc39582024059e32a81e8c5194845096469ea2f20a9a49828690c40c1e61461dc06c2e5349d45f973, 0x200a1280100000a110020000080187a004000019e3006000019dc00600001802872008000040c600646801000004f5001000010aa00400000ca9804]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4
private theorem chk_0 : checkSymLeaf 946323 105120 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 2304 90 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 105120 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
