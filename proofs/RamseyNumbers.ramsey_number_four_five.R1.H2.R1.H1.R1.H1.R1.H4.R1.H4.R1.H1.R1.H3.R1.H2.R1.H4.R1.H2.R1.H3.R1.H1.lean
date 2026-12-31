import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private theorem hmB_0 : autsB_0.all (isAutWord 7 187040) = true := by decide
private def ptags_0 : List Nat := [0x630630004b0630002b0630001b063, 0xc00f28b0007c3630005c0630003c063, 0x516710005d4710005147101801d38b, 0x5da710005d871000518710005d6710, 0x564710005de7100051e7100051c710, 0x5e6710005a671000526710005a4710, 0x51481000494810005aa71000568710, 0x5d68100051681000496810005d4810, 0x41a810005d88100051881000498810, 0x5dc8100051c8100049c810005da810, 0x4a0810005de8100051e8100049e810, 0x526810005a481000564810005e2810, 0x5aa81000568810005e6810005a6810, 0x596910005d49100055491000514910, 0x564910005e2910005d891000558910, 0x5e6910005a691000526910005a4910, 0x5dea10005daa10005aa91000568910, 0x568a10005e6a10005a6a1000564a10, 0x564b1000520b10004e0b10004a0b10, 0x568b10005e6b10005a6b1000526b10, 0x5e6c1000526c1000564c100051ec10, 0x564d1000520d10005dcd1000568c10, 0x564e1000568d10005e6d1000526d10, 0x526f1000564f1000568e1000526e10, 0x56501000568f10005e6f10005a6f10, 0x5ab21000569010005e701000527010, 0x456618005946180051461800454618, 0x518618004586180059661800516618, 0x45c6180059a6180045a61800598618, 0x564618005e2618004606180045e618, 0x5e6618005a661800526618005a4618, 0x45681800514818005aa61800568618, 0x518818004588180059681800516818, 0x45e8180059a8180051a8180045a818, 0x5a481800564818005e28180051e818, 0x568818005e6818005a681800526818, 0x5549180051491800454918005aa818, 0x458918005969180045691800594918, 0x55a9180051a9180045a91800598918, 0x564918005e29180045e9180045c918, 0x5e6918005a691800526918005a4918, 0x568a180055aa18005aa91800568918, 0x59cb180051cb180045cb18005aaa18, 0x5aab1800568b1800520b1800460b18, 0x460c180059ec180051ec180045ec18, 0x5aac1800568c18005a0c1800520c18, 0x5aad1800568d1800460d180055cd18, 0x568f18005aae1800568e180045ee18, 0x5ab218005ab01800569018005aaf18, 0x516520004d652000496520005d4520, 0x4e0520004a0520005de52000518520, 0x526520005a452000564520005e2520, 0x5aa52000568520005e6520005a6520, 0x516720005147200049472000454720, 0x49a720005187200049872000458720, 0x4a0720004607200045e7200045c720, 0x526720005a472000564720005e2720, 0x5aa72000568720005e6720005a6720, 0x45692000554920004d492000454920, 0x55892000518920004d892000458920, 0x45c9200051a920004da9200045a920, 0x564920005e2920004609200045e920, 0x5e6920005a692000526920005a4920, 0x51aa200049aa20005aa92000568920, 0x526a2000564a20005e2a200055aa20, 0x460b200045cb2000568a20005e6a20, 0x568b2000526b2000564b20005e2b20, 0x5e2c2000460c200055ec200045ec20, 0x5e6c2000526c20005a4c2000564c20, 0x564d20005e2d200045cd2000568c20, 0x5e2e200045ee2000568d2000526d20, 0x5e2f2000568e2000526e2000564e20, 0x5e6f2000526f20005a4f2000564f20, 0x52702000565020005e302000568f20, 0x59462800354628005ab22000569020, 0x598628005186280059662800456628, 0x5a462800564628005e26280059a628, 0x568628005e6628005a662800526628, 0x4168280049482800354828005aa628, 0x5d6828004d68280049682800456828, 0x45a8280049882800458828003d8828, 0x5da8280051a828004da8280049a828, 0x45e8280051c828004dc8280049c828, 0x564828005e2828004a0828005de828, 0x5e6828005a682800526828005a4828, 0x55aa280049aa28005aa82800568828, 0x568a28005a6a2800564a280049ea28, 0x526b28005a4b2800564b280049cb28, 0x526c2800564c2800568b28005a6b28, 0x564d280055cd2800568c28005a6c28, 0x564e2800568d2800526d28005a4d28, 0x568e28005a6e2800526e28005a4e28, 0x568f28005a6f2800526f28005a4f28, 0x569028005a702800527028005a5028, 0x5d67300051673000514730005ab228, 0x5d8730005187300049873000458730, 0x45c7300059a7300051a7300045a730, 0x5207300051e7300045e7300051c730, 0x5a473000564730005e2730005a0730, 0x568730005e6730005a673000526730, 0x59aa300051aa300045aa30005aa730, 0x5e6a30005e2a300059ea300051ea30, 0x5e2b3000520b300051cb300045cb30, 0x520c3000460c300051ec300045ec30, 0x45cd30005e6c30005e2c30005a0c30, 0x45ee30005e2d300059cd300051cd30, 0x5e6f30005a4f30005e2f30005e2e30, 0x55aa380051aa38005ab230005e3030, 0x51ea380049ea380045ea38005daa38, 0x5a4a3800564a38005e2a38005dea38, 0x51cb380049cb380045cb3800568a38, 0x5e2b3800460b380059cb380055cb38, 0x568b3800526b38005a4b3800564b38, 0x520c38004a0c380059ec380051ec38, 0x526c38005a4c3800564c38005e2c38, 0x460d380055cd380045cd3800568c38, 0x5a4d3800564d38005e2d3800520d38, 0x5a4e3800564e38005e2e3800568d38, 0x564f38005e2f3800568e3800526e38, 0x5e303800568f3800526f38005a4f38, 0x49aa40005ab23800569038005a5038, 0x51ea40004dea400045ea40005daa40, 0x5a6a4000526a40005e2a40005dea40, 0x5e2b4000520b40004a0b40005e6a40, 0x51ec40005e6b40005a6b4000526b40, 0x5e2c4000520c40004a0c40005dec40, 0x5e6c40005a6c4000526c40005a4c40, 0x5e6d4000526d40005e2d400049cd40, 0x5e2f40005e6e4000526e40005dee40, 0x5e704000527040005e6f40005a6f40, 0x5e2a48004dea48004daa48005ab240, 0x4dcb480045cb4800568a48005e6a48, 0x5aab4800568b48005e6b48005e2b48, 0x460c480051ec48004dec480045ec48, 0x55cd4800568c48005e6c48005e2c48, 0x5e2e4800568d48005e6d48005e2d48, 0x5e6f48005e2f4800568e48005e6e48, 0x5e7048005e3048005aaf4800568f48, 0x564d50005e2d50005ab24800569048, 0x5e6d50005a6d5000526d50005a4d50, 0x564f50005e2f50005aad5000568d50, 0x5e6f50005a6f5000526f50005a4f50, 0x5e2e58005ab250005aaf5000568f50, 0x5a6e5800526e58005a4e5800564e58, 0x5e3058005aae5800568e58005e6e58, 0x5a705800527058005a505800565058, 0x5ab258005ab05800569058005e7058, 0x526f60005a4f6000564f60005e2f60, 0x5aaf6000568f60005e6f60005a6f60, 0x527060005a506000565060005e3060, 0x5ab06000569060005e7060005a7060, 0x5a4e6800564e68005e2e68005ab260, 0x568e68005e6e68005a6e6800526e68, 0x5a506800565068005e3068005aae68, 0x569068005e7068005a706800527068, 0x564f70005e2f70005ab268005ab068, 0x5e6f70005a6f7000526f70005a4f70, 0x5ab278005ab270005aaf7000568f70, 0x99062010910620108906201005ab280, 0xb9062010b1062010a9062010a106201, 0xa146201099462010914620108946201, 0x94462010b9462010b1462010a946201, 0xb4462010ac462010a44620109c46201, 0x89882010bd862010bd462010bc86201, 0xb1882010a9882010a18820109988201, 0xbd482010bd082010bc882010b988201, 0xac4a2010a44a20109c4a2010944a201, 0xbd4a2010bd0a2010bc8a2010b44a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd4c2010bd0c2010b44c2010ac4c201, 0xace22010a4a220109ca22010bd8c201, 0xacc83010bc8830109c883010b522201, 0x91ca3010bd883010bd483010bd08301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd4a3010bd0a3010bc8a3010b9ca301, 0xbc8e30109c8e30109c4e3010bd8a301, 0xbd8e3010bd4e3010b50e3010acce301, 0xb5223010ace23010a4a230109ca2301, 0x9a0c4010920c4010bda83010bd24301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd0c4010bc8c4010a48c40109c8c401, 0xa49040109c904010bd8c4010bd4c401, 0xbd904010bd504010b5104010acd0401, 0x8a4e5010bda84010bd2440109ca2401, 0xaa4e5010a24e50109a4e5010924e501, 0xbc8e5010b44e5010ba4e5010b24e501, 0xbd4e5010bd0e5010b50e5010acce501, 0xa49250109c925010ac525010bd8e501, 0xbd125010b5125010acd25010bc92501, 0xa4a250109ca25010bd925010bd52501, 0xbda85010bd245010b5225010ace2501, 0xaa506010a25060109a5060109250601, 0xa49060109c906010ba506010b250601, 0xbd506010bd106010b5106010acd0601, 0x9c926010b4526010ac5260109c52601, 0xb5126010acd26010bc926010a492601, 0x9ca26010bd926010bd526010bd12601, 0xbd246010b5226010ace26010a4a2601, 0xa25070109a50701092507010bda8601, 0x9c907010ba507010b2507010aa50701, 0xb5107010acd07010bc907010a490701, 0x9c527010bd907010bd507010bd10701, 0xacd27010bc927010a49270109c92701, 0xbd927010bd527010bd127010b512701, 0xb5227010ace27010a4a270109ca2701, 0x9c928010ac528010bda87010bd24701, 0xb5128010acd28010bc928010a492801, 0x9ca28010bd928010bd528010bd12801, 0xbd248010b5228010ace28010a4a2801, 0xace29010a4a290109ca29010bda8801, 0x5a883110bda89010bd249010b522901, 0x62c8311082883110728831106288311, 0x730831106b0831107ac831106ac8311, 0x828a311083c83110838831107b48311, 0x9ad431107b4a31106b0a311062ca311, 0x9b5631109b1631109b1431107314311, 0xac1e31109bda31109b583110abd6311, 0x828c4110728c4110628c41105a8c411, 0x6b0c41107acc41106acc411062cc411, 0x62d44110838c41107b4c4110730c411, 0xb3944110b314411073144110b2d4411, 0x7b564110b31641106b164110b414411, 0xb3984110b3584110b3d64110b356411, 0xb2d451108ad45110ac1e4110b3da411, 0xb3945110b31451108b1451107314511, 0xb3d65110b35651107b5651106b16511, 0x9ad46110b41e5110b3da5110b398511, 0x9bda6110abd66110a3d661107b56611, 0x73144190bad441909c1e6110a3da611, 0xbb164190bc14419083944190bb14419, 0xbb584190bbd64190bb5641907b56419, 0xbc1c4190bbda41909bda4190bb98419, 0x728e5190628e51905a8e5190bc1e419, 0x7ace51906ace519062ce5190828e519, 0x838e51907b4e5190730e51906b0e519, 0x9b585190bc1451909ad4519083ce519, 0x731471909ad4719062d471909bda519, 0x9b1671906b167190839471909b14719, 0x9b9871909b5871909bd671909b56719, 0x9c1e7190bc1c71909c1c71909bda719, 0x6ad0621062d06210629062105a90621, 0x62d462107b506210731062107ad0621, 0x7b5662106b166210839462107314621, 0xa41e6210bb986210bb586210bbd6621, 0xb2d48210a2d4821062d48210bc1e621, 0xa31682106b168210b41482108394821, 0xb3d68210abd682107b568210b316821, 0x629272905a927290ac1e8210b398821, 0x6ad2729062d27290829272907292729, 0x7b527290731272906b1272907ad2729, 0x73147290b2d4729083d272908392729, 0xb4147290b394729083947290b314729, 0xab5672907b567290b31672906b16729, 0xab987290ab587290b3d67290abd6729, 0xac1e7290b41c7290ac1c7290b398729, 0xa4149290a3949290a2d49290b41e729, 0x5a928310a41e92909bda9290bb58929, 0x6ad2831062d28310829283106292831, 0x62d48310731283106b1283107ad2831, 0xabd68310ab168310ac148310aad4831, 0x62d49310abda8310ab988310ab58831, 0x6b169310931493107314931092d4931, 0x9b589310935893109bd693109316931, 0x72928390629283905a9283909398931, 0x7ad283906ad2839062d283908292839, 0x83d283907b528390731283906b12839, 0xab14839073148390aad4839062d4839, 0xabd68390ab168390ac1483908394839, 0xac1c8390abda8390ab988390ab58839, 0x9b1493907314939062d49390ac1e839, 0x9b5893907b5693906b1693908394939, 0x73149410b2d4941062d494109b98939, 0x7b569410b31694106b169410b314941, 0xb3da9410b3989410ab589410b3d6941, 0x4908200041082000390820ac1e941, 0x69082000610820005908200051082, 0x5b882000538820004b88200043882, 0x6c082000540820004c08200063882, 0x6d8820006d082000650820005c882, 0x4a102000421020003a1020006e082, 0x6a102000621020005a10200052102, 0x639020005b9020004b90200043902, 0x651020005c902000541020004c102, 0x432020003b2020006e1020006d902, 0x632020005b202000532020004b202, 0x5ba0200053a020004ba020006b202, 0x6c202000542020004c20200063a02, 0x6e2020006da02000652020005ca02, 0x5bb0200053b020004bb0200043b02, 0x6c302000543020004c30200063b02, 0x6e3020006db02000653020005cb02, 0x653820005cb82000543820004c382, 0x4990a0004190a0006e5020006d402, 0x6990a0006190a0005990a0005190a, 0x5c90a0006c10a0005410a0004c10a, 0x6e10a0006d90a0006d10a0006510a, 0x5298a0004a98a0004298a0003a98a, 0x5b98a0006a98a0006298a0005a98a, 0x6d98a0006518a0005418a0004c18a, 0x6c28a0005428a0004c28a0005ba8a, 0x6da8a0006d28a0006528a0005ca8a, 0x5cb8a0005438a0004c38a0006e28a, 0x4b9920006e50a0006d40a0006538a, 0x541920004c192000639920005b992, 0x6d992000651920005c9920006c192, 0x542120004c2120005ba120006e192, 0x6da120006d212000652120005ca12, 0x5cb92000543920004c3920006e212, 0x53a9a0006e5120006d41200065392, 0x5429a0004c29a00063a9a0005ba9a, 0x6d29a0006529a0005ca9a0006c29a, 0x5439a0004c39a0006e29a0006da9a, 0x6e51a0006d41a0006539a0005cb9a, 0x4c32200063b220005bb220004bb22, 0x6d3220005cb220006c32200054322, 0x543a20004c3a20006e3220006db22, 0x6e5220006d422000653a20005cba2, 0x4c32a00063b2a0005bb2a00053b2a, 0x6db2a0006d32a0005cb2a0006c32a, 0x5cbaa000543aa0004c3aa0006e32a, 0x4c3b20006e52a0006d42a000653aa, 0x6d432000653b20005cbb2000543b2, 0x240000000c000000040006e532, 0x64000000540000003c00000034, 0x11400000094000000840000006c, 0x14c000001440000013c00000124, 0x1940000017c0000017400000164, 0x1c4000001b4000001ac000001a4, 0x1f4000001dc000001d4000001cc, 0x564000005540000033400000204, 0x59c00000594000005740000056c, 0x5e4000005d4000005bc000005a4, 0x67c00000674000005fc000005ec, 0x6c4000006bc0000069c00000684, 0x9ac000009a40000099400000774, 0x9e4000009cc000009c4000009b4, 0xa2c00000a1c00000a0c000009fc, 0xa6c00000a5c00000a5400000a44, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xcfc00000cec00000cdc00000cd4, 0xd6400000d4400000d2c00000d14, 0xddc00000dd400000d8400000d7c, 0xef400000eec00000dec00000de4, 0xf1c00000f0c00000f0400000efc, 0xf4400000f3c00000f3400000f2c, 0xf7c00000f6400000f5400000f4c, 0xff400000fa400000f9c00000f84, 0x10140000100c0000100400000ffc, 0x10340000102c000010240000101c, 0x105c000010540000104c00001044, 0x108400001074]
private def c_0_0 : List Nat := [0x77498345270000b556d260000b55583b00156c16d5c05a0028a526a4f4e69d54eab60b6afd66ac559016800a2949e9cd4eab76001db021140b4a7a8705a0001dd14a4c27c7ba80076002b457f2656000055e0ee6295cd7f, 0xb0c0000b017abf6099a3365fd6100c18f52b614005831c36100002da149eac180007f4281f581696d247b89f5016080003e0800fda5d810000c41855fabe0000b81664957c0054eab61a2ae00005aaaaad80005aab2a7000, 0xb1362ac5d0d53b6309b290000bdd7c979b1800285d0cb1600016a8c0f6b14622c7b140018b31435d6240002d50362000585b0f61400582b0ec6ec3800b0e0c6c3800060d0da288a064a1caa2e207c0fec35870000c41833c, 0xb26002c8b1e67805c0d03e65964800041084cf2c8800a28a894428c54c1e551000a72a8a9c80005aa22c800005b636c7800b0762ec580005b60e86d8db176380028b54ac543eac6590312c680062ac5cd73150000b5482a6, 0x160e8cd9b00160e8c59a0000b540a7a19a4c94aad006566400596b2f6600002da2d65c0002da2b6580002d51965400019b2949aca0000d00641dd94001451552ab5440cc1a591b240fec9b24032059962a200005c0d32c, 0xb68550ba1943687551a21536a9549a9952e87800a1d43e87000686d14450322a8a1ecf000521622cad98b3366acdd1aa374768f520a383116388eb38d16ce80006423d43d9c0000b54451c000a229128800146e8e51b, 0x5e4542d100068a1ed835a10f44d4192b663605ad0800552a1c3e08f5fd68400287572062d0000a99630a9d9f001675a2d9e1140c943d4ba99632a680005aa76a6000a1f52ea5800a1542e8650da2152c0014f19a4c968510, 0x5bad08aada1686b7400342680826d080005aa84192d75ba1017e29d50ca415688aa2b45a8c519a3546e8ed1e1ef4816f2881a6311582d9516556d0da2082b74002e3638556d1000118d16ce2fe0f768580da2143684002ef, 0x5a03356e80005aab40b2fc5420619b33564a78d763262ab68c0002d53aa4156adda9653eccb42b42d02d134358c0cc4828b5ba0010488b686a2c19da20000b5568165f8a86d0018064b999b33508078d7f2ec31ca50728e3, 0x52b6a800290a4d6915aae2b51671815a6148ae6d48003141dd5cda8000a42931535bb68ed25a6688c950481964d69c00583b4b698000e1314b42d2800666cc40c9e366969000154064a86d180005aa75482ddb4752c9927a, 0xb64be0005b2a596c80052da5f4bad900005aa958a938b62002d5daca356b6cdd9ab3152aa5d0fb5d682d80000316aad5dacb5b52aa5d0fb5ca1ed78001141dc4fb02b5c00016d28b5a00016d49b58002c1d29b56002c218a, 0x6396dd71830b70a00202fe31c4dc9ab19b68002c18f7b70001a534b4556dc0002da576d800583a556d400583b676d00002da516ce955b2a576cc0002da60a66d9800b06be17c00005b4a14e29da525e6952995f14ae985b1, 0x66acd8f1db4b7622aa8d0faa4be04fb2e65e106da00005b546a880066acd8f1d2664ac9add033a96be2dd80066b6e6dd00066cc95759e32aabb2dc800a4c0599ab363c6a42d82dd57352ed6af8b69632da979b6cb9296041, 0x5c878d9b018b54a340059d5214998d83e63806591a096736a4ab2e456f6dd1503c12228020349b2aa36d728d000a42a6286b4e24550ac108028d7b5a90000b6a5d104f569c00290b3b536cfd4bb4f6a6d7db4b3a00293016, 0xb074a6d780005b4a2d9d29a5200146d9d5214980b31c6480f820afe6766394a306602396d4db466b622ca9e31c769d722d75d654017135504bbc508e30016c00c5aab52002cea90a4ca356e816b60c701f041676824ab321, 0x52149acea8d68a38ed231b07cc719e01951f69ede98ab54102dbaf55e96f871800694d2d153116244e2df00057222acadbc5cc292de80058eb14625bc0014981f588b66229722b7b6e2982028f51e0014854cb5e5e6d9800, 0x5b43552aa4538a6c9c5bf00162ed5dacb5b52a86daeb7a002cadbcb3a002d6d88b576d6db52cb716b94031100149871833060a42dbb1d032b8d975a9b49610c5311b7cbd546d4cb184d5660d01a2b7d47800b0744146800, 0x1c60c019a8f636bf96e816b536d2c533666b6214a1e3b4e395762d91a838c005261c60cd4803e51e10188da750e292ce88ab056ed9301951e002c588ab7b612d32d05216feae587b0463eafafeb040014803bb7e1a2df800, 0x64761ae1000b297069384165a78c0d32a1c60f2addc1000109155261c6106add9fb820000c81465567c005261c6a3da1da1b3f43ecadc01c600147b4368368446587b8000162ac611c235a1d870000c019b4251e00148526, 0xb8c0001f83eb02d2da48f7148a02e300005b716e28000d0aaee20195556499231b0617140006855571018b2306971000068556aaac931e65810ae200007c0fd8f592b876180d0336476480001702ccb6e1800a4e106e0842, 0x534a5068a914f81e89bb19b9600016a9a534002ae290ab753aa5a8db2a312c3b406840bae5000594b24625c900170ae3dc800162d485bfb0b71c00290b1f49c34590a72a8ae131d6000683c5c558e0c6e331bb84002c1dc6, 0x6697440055cb3aa0c680d1a98bf2a5dd000153ae72c366d652e7800b92ae6e65ce00153aae526b95732e6819b980019b3353c77340055c52156ea729aa996ced7ae414a0f2e593426cc357e87d05cc1593154b98002ae54c, 0x558d21a303cbac0019b33425574ec22af189571485d4a98ba946dd55d4001592bc1a6b796f92abaa002ae2901a23514d2bc51b7500055cb09655430d153543ee9582a24abe89dd300162e87d0da1d446e9000a4f690720e5, 0xa3cbf290288188ac95e12a1a6b7aec00011d61da18c4066235592b11fcc740cab62a434d795d80000b56edd6554ab14ea86520bfac55d7684d00175d70000b6d3d1e5f8ae69018f510c646207a578ac9588d3bae00016aaa, 0xa314668d51bbae23aec58a51161da1879066c301e0a161ec758f19151000016a7aa2b45a8c519a3546ed3d1e573480c5288a463103cd24564af169d2519ca200002d50c2394829d4f54568b518a3346a8daad528c06ec5a7, 0xf41f587dd80001ec3f30fbae000528a667974c0034814c295a4d8700039872d5ca9c4a96f2af1c9742e8aeaba6312c38d11a8adee0af21f43ed96aea00153172d0f146a22c380005ab76eb2aa558a754329055a9ea8ad16, 0x5f9429485db636b889a95259ac657fb061a0628528914f8ab994032254cf96d8f7bb60016e98f506c649addb0017618dafe0f663c3d319bb400016a8655b7618dafe5ba1ec3d2ac5fec40198a66777640008e11b74eebb06, 0xa963dd5caafbb57717f5ddba6bfd8e0913181f5672942546300028614cb946207e59c3e09530c5be6315fadd1c89f0c600006054941ddd000a1aed0a614abcd72ddb31cc6d711352a4bfeee00005aa514ea86188b16a5aa1, 0x5f863179ddd5fec703eb0f26a6355a98c0000b54358718976562a9053b43ed718ca96bf18dafe676b74482835fe4d57980005aa18622c9b0e296db98c4f4b147bdd8510c6cc600005aa18530c459229579db7b0ea7556d0a, 0x188b16a5afcbba63052ae257ecb0f1ae55e6c3cc587e0fac314a2cd1f2341575d90000b556a9d50c31162d4b5f9776c3a90a1f6b95c98c14b76c9a87e59ac00680914f96797980005aa1ac38c453aa4156dd958b43ea5dae, 0x50d61c6229d520ab562d0aa1f52ed72ba572bcd8dafe676b76ed98f1222415607e31d765922e4032bcc003121eeabd6a8cebb200016a9d50c31162d4b5f863052aadbbb7656ea7c50634179acd61e1f57980005aab54ea86, 0x59342a87d4b1141ded72fc605576eb55e5bb6958dae206167992b076882455a2f3610630001385d878cc83365e60015a2ad02cafc5231b060d144715150cad00028631829579dd8baebf99d87a1222418318c0000b4c60a5, 0xba2cd16f58719ec055d2efbaebcc0003d1f22853fdd7000346ca0e45bc33d7783c63abc8ab587000c656a87d64a002938fb144c058832d0fb6516703305c5599cae4078bcc0018c5ca3ed5a00005aa754329055a310c62c6, 0x148c4eec800ab8a51482b41a2a6979b195a0b56ebd0f114bcc0007d58cb20625d70001dd79d88b9e000c5077a35662cdd9a5e6002ae2941cb73c732ea5e6ba80055c5283954855ba9cacae4ab4b9c3454d283b94bcd9298a, 0x823f996af3001571482eab9ea5072af3bb6bcc002eaab8a5072b195a0b56ed8d1a98b96ee0fb51223d7f13531a1e95b5db0000b544a8900143c455dc000c657555c5295394188fbb2bf8c687a56c4e15baf2b8376c000fb, 0xa9cbcd9b0e45bd7643bd885124c976ae61a233c522efb0e3e580af30015714a0e55e6cd8722de254ba98cad05ab76d5a5d71a37714d5d9000baaae2941caa42a7527b9ec65682f3254b78725d011f7657f07a56c34069af2, 0xb2abcc622c6a28d0ad089068745000514516ab156a8c060311a1ac511d4500002d516bcc0054eab757293a941caba9798e666d652ecddb65eba800041078d2aed800b71766ec800bac2907e27cbb20017555c5283954855b, 0x5f85e6f28005f65495a81763c0fc1eaefbc80004695250978c005afbc177c670d3bc3788001502aab62f080005aa72f000005aa6eef8001c7451485a9b69778002f8521656cc2f3b34312cdd1ca3546e8a51da3d4828a000, 0x540a7ef58cebd6000168c45909e9802cebd429469b4a5bc3def580007828145dea000c996e3271d17a4002955a00caf4000b06ca199b311ee39c712debce00016d4b2649e9680cdbcc00016a9b558ab418aab516a16a5de4, 0x2ac9d8f5a507accd8698bbd80015fb29140ca40002d636b88a929b50978d568315561a152a93bcd7917e17950a2418030814b6dd71de7b50b16f58a068d7ac0002d59cab2cca8b5029ea8ad16a314668d0f7bd062af4832, 0x514a814fd9cba629594ac55ff6dc0a8a00faae1a3a931a83dc69adf5360001883268b7b00002d558c6d715e32a4a114dd8ebca296f60322a8a7d4d80005b60ef5b1b5c45494da84bc6ab418aab0d179af22fc2f2a143eb29, 0xbdc000342935eac4ad43316663880ab341cf7b81eaf12f37857e5ee000bd98f156bdc00194a9b0816dd7b0fd4fa295429791a85597dada2ab7b40002d558ab54d83f65200016d83558c6d712ab55a0c54ddec68b678aa28b, 0x2c8269332702ec88003086056e40b03ba4c1a00aaa864e102f75b900005418afe6366340c336bdc002c2d8bb7e0ec34293bc543ea5dee0ef6b8452a86057b420348bda002c283b0d0a4ec5dbf50f7b6f70406377b0195eb, 0xa1742c0050aabd42e86567ad542c0056aad15a6b5000a1b5aab5000b73436b3d670014b2b352ba514aadc8005ccc2191307b72101a3348454d26dd016076a4af70fd526c880056f0797b8002a75500cedc8006116e59ab22, 0x5249f56f537b096badc31fb6e2954703260a4d43d2b502e6359b50c00160e9b5360000b699d330000b69c50c0016141d86852762edfde2a9743ef6db0b53682d45ae114c8a85b220000b68555dac15baaf561ac55b2b256b, 0x1faa493e8a550a5e57d93560a54af6537000ad571040b6e3f45127da6e0029b5aea6c002d3d35a3b4dacc59ab3746a8dd360015fc45308a6c00016d5da6a001805850761a149d8bb7f432d6d33b5f782efdaba6a34c67536, 0xa7000293d88bbf78191138a18002c283b0d162edfa93644c0286551a1ed0aa95adb5f782efdab19c34d3eadeb096e18fdb70642955428e0eec880058bb0b6fe865a7a6d6829ba87a180018003b0d0a6d94a93a6e102dbaf6, 0x66d6a40c31752a63d8b57fb0b57eebafe58f71975000a4f432c757f0015a9750161c949d3eadf5bca48952934fc1f6b60005d57780b8e666c0587229231b4329c2e6b703f1a43465fc8aaa9301ad4002ae031aa4002c18cd, 0xa4e9f54957fa18c5ab53225e75b1735895beb78950180016e07e34868c29515349b12002a5a8db33685a13431215b0003363201f55baf327352d76d6a000a4d3f07d62c001750e6b52062c4a9531e060002eabbc05eb556c, 0xb2a31157aba19f624000cf1a23940c55ba9d61d77b1e1f361c002df5bc4a99a18a5a8b556156a0001f43f2c25840000c55cab753ae75cc5cd7656fade1caad0688cf66ca0c525875dec787cb16000baaef017030cd80b0e4, 0xa860f2a22e1a8b51d70800b7162c4fd4ba1f43687280b5175688840bda3128955c5aa9fe8992aa1c0003c0c4630b283eded000d2da4840b7157144d951496e6e50c4575788002b756434d6fade2556e40055c1a2a6a87dca, 0x5d4c58732df5bc3955a0d15075aac3ae11f6289a5ae1000062ae0e556833c68a9ab94bed41a90a9d652c38fb1442918f3495016255d5e2a9143970ae463a5597080005b42a94d4ba7752599d3da954fed7540b41505562aa, 0xab6b86e4b16568b7eecb2ebb765197ab4000cd59b1e365ccbc20b2e000c5970dc903157072ab41a2cd94d283b94b9aec8a45bd61d5a0005c37240c55c52039ae7adf5bcb416a0e55683449529a5ab772ebb16000062ae290, 0xb2b6297f0a3144291a5d11000ad072018a9d49eae2ea1a0b8c208fa3184d868b0f4fe1f98b0005683900c54ea4f571755ce66ccb8c70e54fe31170dcc5d6341418a4bb0bf970800ab8ad9630d0b76a6aee2e1000062a7527, 0x1f76240055c52153868939534add46dc1578bd5790a4b0e002ae55ba9d655430d1272a695bd4ba1e052ca2bcb04cd6b5000a4e1f83ddda144c701988d60b4a40029aab8a42e7ad0a23772caac61894440055c534a0eee08f, 0xad4ac83d88f6060bac3b42584000d75d0ab8a42a7527b0f53146afc1a1624699386316ed592b9b99612c3800578ae56727e5644e2d20e66316814898fb980003bd98b3566e8d18a5ccbb4520e55c56ec002b7b82645792e5, 0xab8a42a75d1b4d610c55d0584b54952d3ad5655430d12683514d587a1f72ae958257544a89ac200162ea5d0da1eaf2d308ab0e0029387b0f2abc47b055fc0cc7d31cad4002ae290a9d746d3584315742ad9ae630b4c952c2, 0x160ed956a00162e88d4e5f1782c2815b7f6bcbc83d5cb44400068078052d9ae4a22002ad83bb0abe071b16000ad15cac21ccb84002bcbaabed7e1795840000c55ca9cba95a0e45c23998b283a2372694a7f5843955a000, 0x657b1a298c2a7730005adb116aec5db2b0ac881ddbf0d16bef01332f36ec0bac45ca2981eb1d5fa542e5000658a6edd80052038e8a2f8a976a2932b9b40a1ed30326360f8205b75eabd2df5b200162597b2f0016dc52d89, 0x322c06e5000b92cbd5cdca5014e2dc588bb4b82c5d61b64c46c2dbf65e00016d60bb4002e4b2f572102e554bbb57780bb3658805ade03bbb01a17f58e31a1ec99319b9400199dd1b776c81d868bb40018dae2b980c2e8800, 0x62d6b6dadb6a237283403c521532d98e35c96beb558cb294c59ad32314b4c9a29463234548a7c26a1e95b531000c5a88dadb6b6dac5d4e5f1782c2b2207b6feef938b5f5a9491792674c469ae56314c93f077314b2d9782f, 0x315714854ead4a36a5de25137bc005d4687684475e200149c1988d685750002b4031572caa7f50d43ea5dd4572ac87356a000ad00c55c52153a93d5b5d56b6c429aa996ced7dab1a44d868ab72694c56fb0cb3e3ea99000, 0x1c8639488e400149c1982e682d128e88fa3cc0e90079a38c0c0055c52156ea728da977994488f684d001756a000ad00c54ea4eba970d32ad54e2a5def564a25588e456c342dc8d3b82bc87d0a3638cb419991600b84002e1, 0xa3546d818e46857c68ed22a3d48072000a4ebfaf80a4be20017318abde28451b4a676106f800031cd2c20def0006398918e000c4d8114f5ecbd49c98e000b840c55c52023847da65ccc9d935d91ca392e68e40015716fa94, 0x5bc4a9708005f3630722b814cad00058862d614345dfa189f869a921c80000c54eab8ad1708e4b116ce992b7b82bd57709f03000170818ab8a4072077bb8b41815d91c80000c2e1ad55714855ba9cbaacc289b2b62acd59b, 0xab8a403baeebb8c09685d95dc002ae2900ef53a93818b4956ed6a9aa996ced7db51a36d94a52c26827eedb0e5eb4c4692ee0016b6c45abb50ba80022a68d778210175dead2c714fb52b999b2edb705e570aec1cead0002df, 0x11ec6d8700019aa56d51325ccc0c0058319a334000cd1c2b986680003153aadd5ca4f691482eeb10a26cad6a5f376d732f53156998908f63628d89af6272bb80055c52153a93da4bb22918d88e11ed16d30335b77a57c800, 0xb3566e8d532b4cc7e99000b11662cd59ba34c0d77018a6545179832b18c6d4503fad9625a5ae61f462949312baf4c80002d514a2800581ba363000588b3166acdd1aa4e38d875bc58eb22b62e6b55606e8d3200038e93dc6, 0x516b146259000149c71d32b21712c931bb260c2c8d320000d018b23b8800016dc4b200007181ab28cdae2daa0621018dd32000bb80c53252163e93868b214e5515f261ccf820db761c002de2c75901e2c4b00be4002c4598, 0x538a74bc9535ef7c80002d558c6d4d8305c5715a2954b38a955280005ab898daac5360c2e65b7638bfd50138526a96f3aa50000b549aa55580c1542a0b5034d628c45180c6c32da1fca94000312a6632e280005a552cf59c, 0x60a81a2d9059029552afb5f85e55280005b6dd5631b5360c18e2ff5c4a9545a7e50b67af3db12700c6f9153be752ed1b08b50a940002d53aa195688e412b1da0b44a1552c452fc542ae6ea8321c2ab13e5a41cd7cc0002d, 0x14b61996b231ceb7d6f12a65a0018db1cb3aa26de2c707eb205032d120ca9919e365a00045890673618005c2b11662cd59ba354c979d14aa56655284007e292de2b55902959e5862a4a7d52800b856668a5525e6a6d715d1, 0x5c4d14185e32a4a6ef5a84bca1f44829267c39edc2dbb200000c2ee61d70ac4598b3566e8d5320802907e2b552aa60992a05c23417dafc2f3618000185dcc3ae1588b3166acdd1aa64bcd52b1b0802907e5bc58aa61640a0, 0x68cc2c005396281a03daa665a001872eeb8e1dc0c09f1a4c095a88f1a40018709f5dc1ded75e8a1e34ad6ae6b57610690005dc062c4598b3566d875c2a354ca8a32db0cc6d96348aa56e2f418ab9b640192985c239d87000, 0xac3592b127a00158140a7aa2b45a8c51954746a8dd64a3b58d3d000b1aa8d852a669210555d6f078a8c00042454ab5a384154c0018add758ec2c3d309628a8c511ae692a981faa3000c56ebac7b1ab196432d35cc2c508a3, 0x4f49e80002daba9eab3a7a000b898dd35bb542da434665158540a9bb9422ab2d8506152c3ba9c688c1ca9dc5412bf142d36270a040002d558ab41834368b6784503250e53d4e29d5ee5e54e00005a9e940800ac09ea8555e, 0xc8a929f5dc0016dde954c0001882f670a8c002ee61c34a938e3b0a3480030e5dd71c3b8181a4c6d51ddc1156bef034268054069000604b407e2a3000c39775c70ef62c0c5e81a54d685a81abc9e87e0cdad034800583, 0x6266389ca8514a1f96518e000b41815a6b7010194307000a9d4faa0270bdc005de02f6804558f5e76a59b2ed02c6349b2a654c0018cb175d5662cd59ba3462973346b70ae46903b514a8d67b0160c241532ee676b647f2a6, 0x5a16e184800bbc109152b454c53c9bd8831cc8ac2b07568002c5dbf0ee22a87b42bc177c1913854ec1c005850761a2c5dbf64463ad7de0bbe4cc9c31831c002c283b0d162edfb22a9743d5caf7b40c1c1931b07e101a5af6, 0x54c2800002d532a64005de02ed1951b0907663c0b3365040018ddde02ed099dafe030b655a31e5ca3e16b82f2a20ed41585614281798a0000ced8d84108570d85000bbc05d152b468cc24c7b1f66cc9adc0e75c2ad000302, 0xb52cc19b04054ec44992a41ce3e18e951000c697e8e263a3f5881345e034d762a40000b5522990017780bd7f31b6a59b2820017781fdc307c54400342636ced7f018bbc05d6cab45cac7850338546a08a883b532bbd8514f, 0xa9069151684c8ac414fa6ea1d53800a4e0ec5003f2a2c8da12d95480bd8f301322c01915885e6a28a7d8914b4dda4aa053f6e069ae1548001902d71c4a90000a0684062ef017598b641fae563c5441d82f5aea094ca92, 0xfca9c000e35f1452a5aa4000545918a007e3f2c283eb8d606e12be696d26d5532b717354c0e75c23f0000a007e5459183ba4ea90692a7568c7817b20316b2c7127eb921f5490fa6963f0202801f8000f1991640c0417ab4, 0xa2943ea5a90a4c31153db0b7aa1d64dd107c102dbb4a696bd57a0a3568a503f30a60034c488905b4244002934fc1f9850001f63e5572b400038d7c514a1f52d48526b516c8455826056d153840636b8ae603054e001542a9, 0xbb96c943b310803e5a55b75e8a153f0fb6004e06998b5a43ec000e21f0c747d800a4c0f848a864fe38d7c514a1f52c205b7694d2d732f55e83e47dd822f235153aba064b5d6c88b1f2001a5b4a454cf59f15554e00071af8, 0x1cf70ae6dcf52e000502b407e3eca8b23b0a0fae3581b84af87e349b4d4cadc5cd53039d708fc0003ec50342a4ca4071aa407cbe28a0fc080a8543aa00ef4d9549395680019f5b71f8000a8b231403f2930e35480f97c514, 0xa965514d30b0015714854ea96a3544d95bc4c2800526a4f572f02855a4b680056cb1cb480052707ea5e9ab49a3ab4ac5dc764542eaf3114f552ec02f752e002c459851570acd0a2b36afa8dad200149d84db8500a5d4c09f, 0x30c6c69527b48c3aad83305cc800a314a96ae6c22c2b92c55722d41f4bfc3ead51a6bed7e1796280016a2e10fab556a00005d49c19841078ce58a800ab956ed9d1156eb919c8a5b92c50003426800b988000b6561587000, 0xab7572ca0145217359918ab4cc2ac429aa9972d859365beb318a0001a549c0c5a461d56d8831bab8a418a323b83651805cdb08c6946a9aa994c468d9f5be3e96f800585726f6b1755eae93fa8619ec680007d0fcc658b800, 0x515782a5b39000bd5722da628a9196d85b1006542ad266000152585b28064345cd6617095155f676064005a6b52069980005c4c6caa01a0001a29d2aa5560699a01902cccc0c80002e0699981a000a901f03f696cb40054e, 0x28a42e6ab666462ad331268d62144d9551a28d8831311c6458f330001572a754b616a6aa62df5984d89ab1968c001792e403353aadd5cb28051485cd665698aa33b05c0cd90819000b9152019b0aa15632c818806400527, 0x578ac958abb1a6b780028da34a340028da374768f5203156116f5ef148a3400522a46312922b257834d6f52519cb780032dab8a42d9932a7152eb5289b2aac451b4b6263eac529165a001722f5660ce40cb2da9d56eae594, 0x2f34d800547a8d4c40002d5589f2d20e6a32002c1d45a3000016d43a2c002c1d3fa2a00016d3b69200196ae6b11661632c8b34312de0a3b36bcda5af607c5e6add5c5f6a428d28db08b798828d00160d6f2de000b9ad288f, 0xa4ea294227dab80fd915b11a64e13f5c90eec4d8c1ae51a00146b2db67572c2a8d000a36c5b2d5cd43e86d82b92b09652c919ad26d653da95456a0541a2d5128c53665a0029b03e694d2c50d36000b9aadd19a6228ea42f6, 0x50aaf020dae690b040002d520ab587add064ab155041b3e0f16e800688c2046077592b740002d53a63163d4b5f943d482ddbac9f2d72b9baa39942000a4d49d452844fb571915b11a64e13f5c90eec618c9ae4fa00146d26, 0x19b466d201852263c3db126324e14e800b0a38eef31b5c40c14e153b8aa12f9a840000b4c629d50c23963d0fa96bf150a845c4b057facd1a09f1580321fa34d9f34857827d4200005a23963a9055ab89609355ba6409c31c, 0x58c3119828dab8a428d0cd510c6d712de2a97994400053b622cc59ab375714851a19ab22de2c6188cc1468185236294a2880f8c498c93831aad944000564a206a288000cc13ea8d50953aae5b3a9743d73582b92aed612ca, 0x636cec1a2f3b1d52ed4ae60680000bd2706805819b240680019828d4faa76c42c6590312de2f351038ee00420680c59d842000ac019830676c6c20842b8610800345b2253ec9d9c648c6c0b2b0000a76c4598b3566d645bc, 0x1f49ca9260234c680312acb6544000084cc07203407ed2c5103e58f49d9154b4fcbd8bcafb1a64e149034000cc072348068a2163dc7b0b52e87d275cd6bad4a875c57b2f295206800021034aa4235a2b43b3853d44000, 0x6600fda583e511622865c7644a4ad7979266a7572af6630cf80bab05100000d03f560d2d580000343e8512b52a84dd662b0000240a830453a0001fb4b07d49c210a2068cc16958e5ccbdad497956abed443126446295f288, 0x1f6001a10a02a2c8c7dab407e3f01da97080a218fb4b67e0bd901e356171d915a6316cd1659901c4a496c8fa14000293a8a5e762558000a4e0ec1fa97510c7d9f82f640ce95828a5e76254b800b0544543d4b5600001a042, 0xab40c01d9510000b54628c000b05552abb44d08183431180c54628c0015bef53371160b945ac10000b6b72b40000b6ac2a200160eb5a9700160eab18b00160eaa15100160eb20fc000a4286d8eab962e93868b90a8aaf8a0, 0xb503a19a2c100005ed4b2755600050526aa549d9f31f67f6a594aa20001dd685e811577050340b5f780a818b0003eecc59ab3746a8d8cdb7176a8ed51ac747ea98fca42546b351caab5a4c5a97aaf5b5512b4ab2a31a0b40, 0xa620eec2dd11f20240054bb936257ad0f5f8af57b09107f6158dae25837b004809000c3ad92c131cc8ad454bb5f782efd0c266540aab042a0002e38a0a4d54a93832bd8a88202ab5c56ed4d95269177d84db8b2152d6dadc, 0x5b756d65800b1028185527b3166acdb100d0a42cad1aa374768f520a38312f85b85857c43e07ab14c656d800a9cbcc50090596002e418b500542d5b49b596b69ed4aa1f52e8aac2a81726a0d89a2cbd6a25180125e55d548, 0x55600046aab53753aae27ca4f691480d2b4ca894d800b9cb0eca5cd54400046aab56a54818526a4f77ea95e5b1d798482a253e10160dbb536af9a45a6b217354d8000309f0185dea4f54955d8fb8eaac0008d59749c198a0, 0x5ccc7d9701ab2964ae22ab00172004d88b3145179d9ab3746981d8c514ac14fa88bd8c6c04800b10b2d44ac75562405029b0600ca93a9f5a4a7c00588b3aa26de2c71202814d952bbb548192b507749c0bad257179150179, 0x636b89945ab666cc6f4032b5a78c99334585642e2809001722c45145e6af94aac3264b2c00298540b8469afb5f85e561800b181014531b53f7b15f000b9149ed2532556002e4009a4f69071aabb4d6a81958163602400527, 0x5bca8970000a9d5714818a5b76916f0006136996e2dd0014d68d55e5c166ecc59a5b80000c5b031ea456d8001a4062a72a2a4f612d22d200157155acb001616c40fb2a20240b816b52cd955800b9002555acb316a0020150, 0x60cc489c0e100153ad2018b576b687dbd5c4c25723205c40029384164000148a7c0f42357fb0900143ea5ae0ab8a42add4e692b72d253d03145548a7ca801eaa0b19a2c1eea22bda305e698abaa90b880055c52153a93877, 0xa815068b544a3152edea87a4c0caa755bb495180c0144f8b8ae48e15840cc7331d1c2002930e308356edbdeeb7142c730005957255d88e1c23840002d554ab1a1b45a142295cabcbaa386a4da4a943987ba7c52376c3d98f, 0x520ae6932de5bb56ea75ab6934696e0e1b5b66d8859ab314f68ad40a8345aa2518a623dcc787ab92aed612bc27039adc3121ee0018c31931e63c0007b268a18c78005755207b800520b72d5dada3566ecd598a1ed269ed15, 0xb3746c7c30abc4b0a8ed1e189482910f8001572caa89b1153a93d5b5a172564ab1564b080d14f146c404731e686c0419d8a0f2a45698fa3236e55bb1d19c3e1780f8001704c8b00322001480fb31f6215d800ab8638c7800, 0x5846440055c52153a93ade5bb56eb0b10512064478f80003e00c819001572caa89b1153a93d5b5a00614887b632b583d18db92ac55b5d55656e46994f1d17058801911c28d8f01900153a93da4ab956d5dd88b30a26cad9a, 0x1200b990aca00161ed6db6b6aaf4005b3a9743d8d2c25ab7256a0d456231157abb000a42d98d319d69d7dab1000af53f8d41a8002c25da1f15714854ea4eb796e8d2b04a453e5880f4644c8800a3a53e8dd9bb35662ee5c9, 0x322002c254ea4eb7aae5da1f06458cabd1a560948d8a1f0002a75275bc6458c31935d5714852cb0956c0cabba16af6f75c95c8b295e800ab8a4296584a9d49d6f55b3220655dd0b57b7bae487d5c8b28c8800b836500a300, 0x5a3117f58a554ab1808e51420b99c0e50000b55eac7516ab59dafe6361041e58a5283955907c63263571b2a2700515b8e5000af4950fe63cc04741aeb14c8d688e51ca001802ce60b6294a3011fcaf4003126261051534a, 0x632b5acd87aa36b1a8f520a47490740e55ae4aa92ad919ec557e04226a4e0522f2084002ae595b1153aadb101a49f14852705c232f80e5148394000d25229f2ae58a6321e9632d6b2b53a93ad53224a8522d71ca23074000, 0x160cc89910000b6982baa5f44297528a5b4aa95991001612a75275bc1080cd5cab633d8d2c259572472800a9d652ae290a4eb796eb46628ad8678001f1612ae290a9d49d6f2ddab634948a7c11ec42d7588b31628a7d9a, 0xf40517f88d0280013e291ab956ea701405cceee083c56f724c607a630c649a1365de0500054ea4f56d9c03c676b9019d94028c840a0004f8a46ae290a9d49eadddb6417041e2b7b921e98c3190f6a189a1915e16be87191]
private def c_0_1 : List Nat := [0x160e8b8f70014995cadea9c0b80c5a4b083958d2c2032b56e4abb5beb85722e911a3417e1531a374d3f82e0014995cadeab6a447bd841f03958d2c2032b56e4abb5c2b907e8146120b80054e620b7c0a014000a453e191, 0x1f8002c459860766adc59ba3b46d56000a9c5554f8a0644c1d4daaa000cd19b584516002d5dad1f74e16e2e6b7064400584b56cced68fba716a68d2dbab89f2cdadd05c3deee0fd3180007ed971fa002cb0fd0003decd0f7, 0xb914c8205b8636a05a42a55020015608a0eec8ac2b1fa4ec457bd4b52e002e4584b0573ed55e8636102c0ab0510a30005c80136e16e5dab116628a2f3b34afacdaaca3758e8f8fca4359a8e569188a5d6456d53ead1a0a8c, 0xb9ccbd52800b90a954a877b1169d81d32530a81708d35f6bf0bca95000a32e42a50ef622cc5a7b34b9acdd3208146d79b1bba3476a9032b77641528005a17a04531bb10100a7ae654a001465c852ea0466d8863e2294b800, 0xb9374a892b0254ac53fa945c8ba462529082ae93e2e3010020005830100200051355eac00055ba9d49ad9a9a5c8c5420b235c6c70a92ad001622cc59ab3746e8ed1ea41470622c8b2aa7eae58c63949edd8a5080a2156000, 0xb4eb98045325e602000008b4d6e99300800002045588b30ab0a7d9ab54c0d7659b66ccd68dd1da3d6e29051c189656ae015a64a594f29819c020005c954b610c55aa5a8ab0c7db255b52c0431a5aa020005b2a9d49952d84, 0xbd8a218d89000143c66d98a3566acd92a0003f004d8419ac7d732f8bc0069468e45116240d000013722dc535bb4b72c20fcb1742eb0a7aad1602a5ab9010a0550aa9550a809c8fc0017214629752acdae6b3502a0eec2d88, 0x5cc05d9b2ed02c0ee93a8a5e6b0d4f840bd82817f2820f8a496288b670c101e87863ca4cab0e75d8100003276880bc9c80001206ad5dada717207e12aa3566ecd598b7aa1d99b313c6cd2c2b22582641490e74fd72448589, 0xaac71ddeb674500d50fb7a0f40003ba4d49d5555c1216c40bda92720f418da1140228ab5885e6bb6b603100157048017b524e58f34307a0fc455885e75b0a8aed0805e6f42ef5fca981e8001f64c804db0b5377ad05a8, 0x67222c0054e54549eca2ec5c95aaedb20079621a389f0f000145b350f14e2c431602abe2d98e65c8054002ec5d6b995c831bb29f41e8780003481883dab8a453e5b30f41f18cb1835d62aee0786100c40015568ad1104878, 0xb080540018c322054732ec5ccae6dc5d9bb44e41ed61a4c9f4040312ac020005c702d77ad4ddf02f52d76afb2f2558005882a24e400015a716218b0e6b67571558e44fb77d978311cc0003c09f1cc001522ab11627c002da, 0xf44e17cab631a1e8002ec5cd7343c59402c3f03c000b576b47dd1ab363dc7ed4ba1f6f55ca81a9d57017527b489f00c0f7000026ef5a955663140800afea64c6000a9cb4804015b2839800015b9acd2c201500078ee6b32, 0xa4d49eae18c1fb78142818b5205ed02ec66ca2ca8a8a0817a16a2cc1cea0949b256306b945800ab8c883b990630c649a28b001570480fd00034aa755bab83993e291a4e3dc3e0425a023d8808ab11656c50e8ad4c6573078, 0x51800155dde1c6a147ca8a000242930090356aed6d38b903f09551ab3766acc5bd50f7447c8f9000026ef2aba4ea040bb36318060c5d885e6a282056c5a97a176acc516a097d9ae062a4d760e75040018cb1835c6b800179, 0x4dca640052723416c5db515300003d5c9a4ea582d8bb234d454b8009c938d372960001e95da950001e946a930015714854e1eea880c98a51a0003d2a25180006907a5044e4045c70ee055465266446b8c807a0001e94503d, 0x55a9b525a5c92ea6000507a1299956800484aa52f4f09e49dd560008c4aa154a5e9e53c13baaa0013d279a775520023144e484aa0005275402a083048698a980029e53e8ad500009252451da9f0012424723b53c002704e2, 0x56400269cd24baac40002304208a69021000be9580fb5600017e2fabcc551580000f549d658e35443987b8e55bca355dab715f56d723155a03e020814616c69672d42181414ba985300029385015ea614caa6554ab239a4a, 0x634b396a10c0a0afa39a429953213bac1000af63546c476af80007aa4eb2c71d5b5443987b8e55bca355dae462ab407c041028c2d8d2ce56eb5054106090d315e800494ad13cd09a0e9555b000a114152aab400134667a5d, 0x1a2344000305dcb140008d0309f0185a05b4b0c002b25629292e509a0e9547d000a4e0cd80041638b8c46ddd06600293818066c558e32c1f40cc0007aa4eb2c71aa21cc3dc72ade51aaed5b8afab6b918aad01f01040a30b, 0x6f2daa0512e2f64c1d30d1000608c1ce214a00157ad30f21e40027f5281e43c80052149ac218ab4ca04210e5032add725c914a0518588d63574d9e2d54fe3f846800b9223561a83bba3455f8c411a000aa2c55f95713e27f, 0x1e94c52759638d510e61ee3956f28d576adc57d5b5c8c55680f808205185b1a59cb50860506120bae8294030ba4682b026c0f178134618c61598a62a6c78468790676254024255932270a3d43c80249c253a8370080a5, 0x1caa355dae40781047c014612add6a30b05d7414a0185d2341782b0268bf559953ba6084290395302bd8ab1a59c43028136618c605331e0676245c0fa1a31cd532bd9c2a794fc6a43c800db20c84b07c5293b814f80980d1, 0x1f455214c372f68360cc0c4241a9c987400035c0517a6ce550001f3958370f88fa0012ee5d24c1b8002c2281ab753a938e5ab81096f019576b92ed8f8392866130190001ea93acb1c6a882aab21cc3dd589c9ab6a016f2d0, 0x5303956f28d576adc57d5b5c8c55680f808205185b1a59cb508630905d7414a0185d234158136078bc09a30c5fac6159953ba61e419d8952090954c619904751ea770b93c9101d603252501be7260596303bc932410f5874, 0x28c2d8d2ce5a84302803c6120bae8294030ba4682f05604d17eab32a774ec4a8007215429021562ac8e4ab65822e0688748e6af54f29f8c31a8db20c83e7b49dbe02cb1822623f0720003d2b658349d658e35443987b9c9, 0x3920e58482eba0a500c2e91a0ac09b03c5e04d1863180f2acc19a904ba2e2350452068eda63710d2931b297b3344ba1b3592605960b49942083e788740001ea93acb1c6a88730f71cab7946abb56e2beadae462ab407c041, 0xe8afa36111152d41bb86f6d25eccd12e86c345d107400056c963b382c8fd07cf11a20003d5270a0b2c71d5b5443987b8e55bca355dae462ab407c041028c2d8d2ce56eb50860af57b1852158953ca7d061b6ae0ac958a19, 0xf2b0665111486ddc688000f549d658e35443987b8f85643956f28d576b915bd89562864e483915f56d8aad008205185b1a59cb50860506120bae8294078061748d05e0ac09a3180f2acc19a9057aa794fc61ae06d906242, 0x29323e4220d4ab22caa0000f549d658e35443987b8f851b5c1060e91248f1c994900160c748e90001e958ab256c1d239a4207349d658e3ab6a88730f71cab7946abb5c8c55680f808205185b1a59cadd6a10c0a0c24175d0, 0xb12ac5591c9432ad83a473484aa6308d14bb3208ea3d4ee17225cf2440758aa4373700286bb740e80003d52759638d510e61ee3956f28d576b9020d5b1f005184ab75a8b418582eba0a500c2e91a0ac09b03c5e04d186589, 0x5bca355dab715f56d723155a03e020814616c69672d42181401c87416e455a80390001ea93acb1c6a88730f71cab7946abb56e2beadae462ab407c041028c2d8d2ce5a84318482eba0acc530185d23415815363c2343c833, 0x57c00016d4257c00157d1555e002c1d3e55e00069018034c3a9399a0015c0c1d750029be662a94852e65ba4c314002bb00100200000d73002002b85723060027fd014f034400502a069e03a0000f549d658e35443987b8e5, 0xa79204ae9469e11a26291b36d172c700090d214f258a002d5dada70a1c1f5365e8a9d5d032bc22805180055638eef0a3636a704708e000aac71dde1f80f851b4b14600293527120b06d82c3000a39799505820015f516, 0x22eb44d3ad3000424ce2d15a2000901aa798b4400583240480005832124240058322e45c0048d91e8d1650001a21d163a6f998aa5212c70009303a2c59e33323127458f1e6792c847f28d31a6145f3916380091f2351dac8, 0x9de9853a241946b58004f19991893a24153c8d22b4a345cb58000185a57209c99a5b96e0695abb5b52d43b3166678d9a5941f29f873ac350a388480d4a1ed269eaafa815055f544a3028d8d832605192662a94c9311184e1, 0x6002395a9535f8bd94383267a1d06898a4988516b2d74671b54fc64372838ae26f5b55da57adb98938531cf19de9c16b000462a656d8002c4711efada0015c6ba2d70009303a0d1314b1e524ba95eb2969a6f5ac90d384f2, 0x93131120a9695c991384f05c600170cef9e49c1214af5c400278cef4eeb84002d2272060cd33366278d9a5941217216e5b81a43e53f0e7586a14715abb5b52c6a50f6934f557d40a82afaa2518146c6d4e0305b082566990, 0xa7aabea054157d5128c0a3636a70182d8118ae8472b52a6bf03a0d131519154a33484768b84a49643713b2d391b23d6415a36efbd698005c6aa5214b295e9e1718001a21d137ae24e8b8d31ca34832ed214f29e09dd71800, 0x466bc8002ee47f28d31a61988a597780094837130a41946bb8002d61a21d171a3d5a69be784ef4849d2520dc4c290651ad3000b59691393356aed6d4b1a406199b313c6cd2ca0f950a2413f0d4b90b72dc0e758638a87b49, 0x1a95104751856a28d8d832060a71812cd67ab60a9990412bf1802d65a73323126f9e29d177af2372838ae2f660245cd3ad197684d6d2d20013117baff60200118a9e53e8cd7f800988a597b8005b731270a635ec0023ba9f, 0x1b914119ad658f189542e35528f537cf058e00169a9e5ac000b10af388b4d69800150570dcba25a60003a0d1314060692d2273720cd5ab692b7199b31b5b4f6dc1e3a1f52d57b3450f502ca5411f29f94289057cb0c738e2, 0x5dc002784ef5dc9d1718000e8344c52d7466a7e3226faecbda78cef5c48f5710005b4b5969a3353eb5800462550aa537cf29e09dd6d0005a40200ad94a9c0680b139b8f7799119035d6a29c5df13ea4873a7e0ef72468874, 0x9888c27091734eb45790000e83456900802b652a701a02c4e6ef322320a4873a7eb8e6b83bdc9b5027e9c5df5acb1d80ae253c570dc8a85c7331549da2e02f9d22ef0003443a26f5c6bba78a744c690651ae30008f5384af, 0xa9c3e4480fc0349fa932a4694d2d9883d1a82847108e55c0f4005b0662b1c002d2010056ca54e27371c3a0d13140680b5de644641490e74fc6b83bda8b934e04fddf58eb5a522ef8c51b57723391ebc9322a99e09bcd7000, 0xa08cd4f0a8090419a62d20002c057cbb5ea0006e10c5a40017ad8956ea16e09ae000b4804015b295389cdc735d6ad63db0b5a3e448538a1e9f942d26b7a39c7103d1a80f97788e6375356c2ae1180f40003007cc6d77800, 0xe8b6947ae253ca3c0050fb5b6ad82550b5ec5aefafa2f378188048ba81a02828f5369f1858d2572ba95e584634b556a0a815e4308334c51e00016d4f608001119db408c0d818004227c0e0424606002938dc8a0b497aada, 0x5a8a0d3e2e435cb54685d05be88d7e2b32a774d69211380c0d47ca457918a36aee46723d712649888c2709d243b0ed3e0005533c137ae200149c68874602b8971a9e998aa45404820ca6d5e000a4e2f88f85e69ca6c000d1, 0x84002ae55ba9c0f5702d04f952d85a9aa98c416facc1144d9515cb19f724a788a000b095b94fb6653c0003d5c0b42a7527ab956c7ba7c0857703c5b34f80001eae05a1572a70f70e8344c52c2573724172bb63476c728f8, 0xeec884faec0fc6418c87c0015c2250420000f47b8420137795598ca4ea0960dc90f00f4000f9b616a5402b92a15b2c40780000f47bd4eab75729388ab10a26caa8d1a410ab52915cc1e03e58a5f2b418c98d11ebac74138, 0x804e59107d62ea4ad407726422d52dafb944cc73b0d53a2896cdd808000048aab31949c7cda902ecd83c18bb10228200a4bd0bf8c687b632100005882a23eeb60095cd6a445000122aacc65271f36a40bb36188b256327d, 0x372520741a20f5268428c519d772d7466b893226197b3bebba6faf31d6bda440f6002ae13226f622f05af618c88998780003dd402810136c80baab318b1293ac32a0102de0770002455598ca4e3e40c017b536c19b07c, 0x99e22c000741a2b586e4a407a93668252084500f9ca30f6bfe5e88a98c1f14f15c3722a1173ae590b28584af7d6704450001b9290688745dcb88ed17017c9867787c53c570dc8a87482280026f5ae8cebbc75af2912bd87c, 0x59ec18fe1a3114f15e194d11623c648ef80e2441c4b24f03065795e382218b59d57e20bc004bd10c26879b9910c002231ff10c51dd8c0213c218005260769301c4af71c0a41c00012c25e5c89100133e6891211e000e60da, 0x6d604c1c0000ee4e6e38d10e84801ea4d9a09482103ba4cb0c4832231f7240c5a902f6c2d007d3544c80433658827d495dfb5f72873ad60803103f1792675be520dc580ab972b0d5faa76859093382981f82f5b2c303c327, 0x9a40fc000dc94878d55dde56ac6ca9ae5548bf14507407a34526cd04a40e25924c95e77014b6b09e03651bba0b25a83d8826b6e297f87310f2f41f838000f120403f07e002c18f107e0006e0744f089a57c1a2bc70427be5, 0x3c62395a9535ca8a9522fc26ac30d54d00a943d452522982201c21407f2c8fdc4f6ee8e82787b9460e0001e35cab343a2141232c93c4af2bc705d40136a4079e1bd825e0fc1f80007efc9d307107e000bf03f07e000c017f, 0x3557798d83059aa100a83d49b3402a50f2401086e1093380e1e288007eda5a80710e13441c0001b92903a03d1a29366825209e07a51caf0f68d22bc5645c0fc005c70e83441ea4d084370ce2ab5297798d83059a64104b00, 0x1f8cce9e9e34fc055578e71a838aa008ea82ad55f544a3028d8d832060a71812cd67ab60a99904122317e2e5600ae93daae1fc4501c2da07ea794fa3305e000b11c44260fc1f800372838ae3df07e00155a940e84e6e38d1, 0xdc5e8963a20dc00268ccf3969743ecd01000010d1fc8441f4005275b41405790c0702a0241066981ec0029e53e8cc1c00005f49c71aab05e0003b939b8e1d06883d49b34017aab514c39522f8bbcd24c8adc58ea1e878f9, 0x95e9e11a4b28962c0439f3946d7117082000c783e8803961b8438006982c2593714742180054ea4e1d0688380903718f55b49a0802607d1012bc3723439712c41000ab89fd67d4ea4e44c3e9fa4345fc0744380ed99b992e, 0xbb60f16a014616c241731aba00cd41ad55661e54a0d014cbf17d9532684dae9b186181ee520dc380844414628cebb96bae24c92f43e57605e0006e4a450654c0c0c457f742a7527ab81d1290d149a0e05404820c2084310a, 0x4987062d3f647422c005832042280027510c8f2784f24ee220002759e93cd3b8860012e65ba4c1040003d5c915e710b13a807a0003a0d107a9366804205f53aadd5c54549d482de5ba3987ba8051aaec728f856eb92e4841, 0xb954b2d79336316e17ea9d33865d8f8a01227cc0dbc10d00014f29f11465db28910002211e4f1aec906572744a09c847ce18993c9182629bc23c002534a023e64c7e4e623c002724eb18264a3646e94d2a46c11e000bc95e, 0xbbf6bcef8c42e8b001e8821b8424ce0888c48e626a9e53eb5c4519711715d1a23b9451691608f0d12ba662509a025cd13c807a002c191012e0014f57053f4e0455adb10c5ad9dabb6b5715586809d612db0e4b8ec893ed0c, 0x5e74995092a21222a9edae1c434c06d15a815068b544a3028d8d8325380c1a22dd1185f13d89103611de99f295d13128009000710b12137ca1a00007a0ee4e6e382fa4d49d6189031f72460018b5205ed0132010cd96209f, 0x27371d1ca9f53c65c455705f85d0f1ae502a77e87a871b91344590933915d1a23b0131690a3e527af061201b3cc2467f04f4a079e260090016c6a72b88ae8ee2d44d53ca7e5d4b75db6a4e00f91203f004b495b8b9d98a7e, 0x5e1dc9cdc707aaad4530e54838eef5b3692b7163a871f23f199d0fa7a9f80aaaf1ce350711dfa8023aa0ab557d5128c0a36360c81829c604b359ead82a66410488c5f8c015d27b2e8894340dc104024444620120003d077, 0x8205185b1a5aa4958482eba01e6ed8631b8208441c04231891ca9e53f1356b9b64180362bd7e4688ee5122c11f3301ecd098d2f5285779fd5e6bdd7cafa034005845023e0e4a1986c0f40010a4981322d37a4740340007a, 0x923248dc08b0001e817809a9d56eae2a21cd49d6f0f751ab415d8e51f0add725c9082b500a30b634b549280d0a02bc8606805e00293863180d48340000f40bc04d4ea4ea896f0e6ab8a355d8f71caadee4ad45a156d720f8, 0x2a62356830b05d7403cb1a06623db8091144288005831aa288000d71ad238488000f549d658e35443987b8e55bca355dae456e106ad8f8028c256a2d06160bae82b314c061748d056054d8f08d6340cd4000a01622c47800, 0xa4eb2c71aa21cc3dc72ade51aaed72041ab63e00a30956eb516830b05d7414a0185d234158136078bc09a30cb12262684bd434ab2620a40001ea93acb1c756d510e61ee3e16f28d57639572041028c240c2e956eb50682b0, 0x9c23040007a07349d658e35443987b8e55bca355dab715f56d723155a03e020814616c69672d42181418482eba0a500c2e91a0ac09b03c5e04d18658950052460b7006c0de33c6d56c5501b0001d63aa478c10001e81ca98, 0xae06660b40b0d20a1b691d83a72dbbc6325ce88960c90001e81ca98a4eb2c71aa21cc3dc72ade51aaed5b8afab6b918aad01f01040a30b634b396a10c0a03055ea9e1820003d52759638c730f754519e479c98db311182ac, 0xae1074cc8360001e9212a99e40da93acb1c63987baa23ac3e072ade51aaed722b7b128802855b62ab4020814616c69672d42182898482eba0a501e0185d2341782b0268c6019b692f62bd598a62a6c7846879500a421b8c1, 0x4c62900007aa4e141658e3ab6a88730f71cab7946abb5c8c55680f808205185b1a59cadd6a10c144da457b506120bae82b314c061748d056054d8f08d5280f178134b12a41212a91483253ba439e0ddd101d606d0dc609cb, 0x56eb51480a4333048142a6989374e48389a1401290280001ea3129eae0b5c5252759638c732a25bcb4146a801ef2f66a9c90702c66623c050e6db68c1050002c191b1820003d52759638c730f754531a78d76393386664c4, 0x670da0fa11148a98f2c318222945200053ea79061b693129c1c50047094a684c98987250ca3f4e88421bcf39e8760520000f51895ea9eae0b5db4b50a4eb2c71d5b5443987b8e55bca355dae462ab407c041028c2d8d2ce, 0x148262684bd434a9a620280001ea93acb1c6a88730f71cab7946abb5c8adec48f80731882855b62ab4020814616c69672d42182bd5ea9e53e832b802f530c24175d0528061748d05604d81e2f0268c318c2b314c54d8f08d, 0x9a00d8005831da0d80007a0720bd4c52759638d510e61ee3956f28d576adc57d5b5c8c55680f808205185b1a59cb50860506120bae8294030ba4682b026c0f178134618c6159953ba60cec4b501081c1b497b1440da31028, 0x528061748d05604d81e2f0268c301c8365302bd8aace21814159953ba7626312bd53ca7d061b6183131af8c910907c678003da7ad4f8c9001326614d005e8fe3924a48f3ea830a44c69d26e8c100133276a551480001b0ee, 0xa4eb2c71aa21cc3dc72ade51aaed722b708356c7c014612b516830b05d741598185d234158153ba7131af8c910907c690000f549d658e31cca896f0f71caa355dab75a8b9020d5b1f005184828226b4185b1a06636c175d0, 0x5bc3dc72a8d576add6a2e408356c7c0146120a089cc25a0c2d8d0331b60bae8294030ba4682b026c0f1781346180d8178af62ab3886050b12af54f29f8e4830db24a1a491e7d0d38c08c11c4dd1a400131a749ba34c0007a, 0x19e34a358d55588c26ac6d0f6ada7e2554d7418140000f40e417a98a4eb2c71d5b5443987b8e55bca355dae462ab407c041028c2d8d2ce56eb52624dd56c1ee804f6470956458d50001e867a425520e54c52759638c732a2, 0x566061748d056054ee982205e2bd8aace2181410023086274a6a87b19f1b55b4fc4d6956830d2000af54f8cf0001e81c82f53149d658e3ab6a88730f71cab7946abb5c8c55680f808205185b1a59cc255bad405044e684c2, 0x59638d510e61ee3956f28d576adc57d5b5c8c55680f808205185b1a59cb50860501a53746a87b19f4011c0d20001e81ca9898534293acb1c756d510e61ee3956f28d576b90208f8028c255bad45a0c2d8d033050038175d0, 0x56eb526e8d60f740074000989375290d60001e81c82f53149d658e35443987b8e55bca355dab715f56d723155a03e020814616c69672d4218142610d28d7182262bd47e30554c721a692923cfa1a40003d0399a00bd4c527, 0x440e417a985280f1781346302998f290a013683dcdd400a9a18cbd14b044378ea494ada3939848533131a3c9e23b4004fc9f49ac750000f40e417a98a4eb2c71d5b5443987b8e55bca355dae462ab407c041028c2d8d2ce, 0x15eaf5254724840e417a9854d2f66aab60f73327da634d71c4770000f549c282cb1c756d510e61ee3956f28d576b918aad01f01040a30b634b395bad42182bd5ea9eae0c24691130660a00702eba0acc0c2e91a0ac0a9dd3, 0x53d5c1849130660a00702eba0acc0c2e91a0ac0a9dd3044a501e2f0268c605331e5208007743114b0467e06f4d74192aa447303b80007aa4e141658e3ab6a88730f71cab7946abb5c8c55680f808205185b1a59cadd6a10c, 0x1cab7946abb56e2beadae462ab407c041028c2d8d2ce5a8430280ed1aca98774e11da0003d039a4eb2c71d5b5443987b8e55bca355dae462ab407c041028c2d8d2ce56eb5017a9815e430280d21da359534d50f72f5282bd, 0xf43487403905ea6293acb1c756d510e61ee3956f28d576b918aad01f01040a30b634b395bad41db189542a91dcab131cd58e21ed35a589f942284a791da00017ce19b4ab06b0ee0001e86903905ea6293acb1c6a88730f7, 0x9c2a99550220001e8768d21d149d658e3ab6a88730f71cab7946abb5c81047c014612add6a2d0616c681982801c0bae82b3030ba4682b02a774c110395302bd8aace2181410023086233e369d297aada45a6b4ab41811000, 0x1a40003d039a4eb2c71aa21cc3dc72ade51aaed5b8afab6b918aad01f01040a30b634b396a10c0a0a99550280001e81ca98a4eb2c71aa21cc3dc72ade51aaed5b8afab6b918aad01f01040a30b634b396a10c0a034874022, 0x8d63540007a0440e417a98a4eb2c71aa21cc3dc72ade51aaed5b8afab6b918aad01f01040a30b634b396a10c0a00a270cbd9aa1ec6926b1da3bd31c7146033e3682800132e662421de0015b255a0c3b4004fc49542284a79, 0xf60003d2b30a00003d02e0720003d0140500003d52759638eadaa21cc3dc72ade51aaed723155a03e020814616c69672b75a8140860af5300e4178220513747407ba003555e8cf8c28e12144c182088000390503a2680d5, 0x576b915bd891f083020d5b028c256a2d06160bae8294030ba4682b026c0f178134618acc5315363c2364e4d08c08fe3926c48f41867a4144327ce4a1986e7586a8e80013ca781d81aa001548a419e0005da961820003d31a, 0x59638d510e61ee3956f28d576b9020d5b1f005184ab75a8b418582eba0a500c2e91a0ac09b03c5e04d1862b314c54d8f08db1233d20a0344327c0c9d61aa0640007aa4eb2c718e61ee08a27496462a795129f36c3956f28d, 0x28add84ad45a0c2c175d0566061748d056054ee99fab1313a4b296462a794fa0cae0c558d2ce2343054a136078bc09a30c630a4120a0344327e53b9a1e28697f86c880346079e924a679e28f30013e93a4b41e20003d527, 0x36d6250657062ac696711a182a509b03c5e04d18631814cc784683352042cf88191e6aa67a4f39993b66316f4807610d1e044e911ecc397345950786c7f101cbf8140001ea93acb1c756d510e61ee3956f28d576b907c041, 0xa00064174a30c6495bea621e6002804fe4f00b8004fea029e00c8000f408a4b29689c8c63926c8c29628352759638c732a25bc3dc72a8d576add6a2e408356c7c01461244d6830b05d741598185d234158153ba67e94f29f, 0x820a18587b59cadd6a11a18313a538f15fe344318c024ad547880052c8c63926c8c29628329eae149c2dacb1c756d460e61ee3956f29352ab918aad01f01041430b0f6b395bad4234c241cdd05533d2664ed48929d7fa52, 0x5d234158136078bc09a30c5fa1405315363c236e987b066c5630c723f49b12c4710283cd01a211e28f2784f21aa5b53bc32840f84e413b868fea4314e0280024b52752c16d658e3ab6a30730f71cab7949a955c8c55680f8, 0x526a55723155a03e0208286161ed672b75a846860c4e93f29d7fa52a00064318c024ad54788000452594b0e8a4eb2c718e61ef13918a9e518a7cdb0e55bca4d4aae456f6247c20cae0106ad828612b516830b0737414a018, 0x4648ec884c592f1591d1734a457ce13f5a0477486000a07405292748c88cd1c2c822000128a72a074051990c0009cd39501a068cc810008e33c51e4cc4b53b536508a129e47980092d49d4b05b59638eada8c1cc3dc72ade, 0x5004300002289d2594b23153d5c0740144c83c479a3f2180500044e92ca5918a9f53d49d658e35183987b8e55bca4d4aae456e106ad8f8050c256a2d06160e6e805014c061748d056054d8f08d078bc130ca320443139463, 0x8e49b12c12f25e00097aa94793c27927725e002832449d73b501a214790806a92f00099130cf14793308a4eb4d846d3c92aa109108a000a0d4113c92a00141e84a4423600134a5aa1142676a79228000db20c83c4480007a, 0xa4eb2c718e6518b796855b1ee39549a955c83e02082856ec256a30b073740280185d234158153ba608a270141932594b23153ca7cdb5894195c02d8c15284d81e2f0268c305331e11a430789c0422448101f3102d808a461, 0x1cab7949a955c8adc20d5b1f00a184ad45a0c2c1cdd00a0061748d056054ee9b150f6b3ac4a961828c48d05b53ca7c0a0c925f270f893794ebfd1c50003218c601256aa05000570a4eb2c71a8c1cc3dc7c1c04224489b800, 0x1cab7949a9556e08a4b0bb0b6b9020d5b1f00a184ad45a0c2c1cdd00a0061748d056054ee9d892193410c9c983e08db10848c24e13213d00127264a3f2700026fce14dc4bc0007a0f21e40002292d13a93acb1c6a30730f7, 0x50c256a2d06160e6e8050030ba4682b02a774cf890b62a1ed6702292ca648d44e5b6a509b03c5e04d1862fd14cc7846d899be4bd1613d4347f21f41f3932f8e5c5f8d497c89cc67ae83cfec4027a00293acb1c6a30730f7, 0x1f01041430b0f6b395bad40452594c91a028c241cdd0528061748d05604d81e2f0268c30a988d0a174c3c833b1242cf893d4008c07421a3f907deb9c91b636a678da00149d658e35183987b8e55bca4d4aae456e106ad8f8, 0x1caa4d4aae408356c7c028612add6a2d06160e6e8294078061748d05e0ac09a3180a054ee987b066c540fc3e81e258bdbb303e0000f8816ececc6c01f001346679cb27a00293acb1c756d460e61ee3956f29352ab918aad0, 0x56eb516830b0737414a0185d234158136078bc09a30c6301405315363c2343d83362ab3ac490c520830db22b5324682d8da938868fe41f01e7249e9132ff0143481f46128d1c2509681d00f80004549d658e3518b78730f7, 0x9eaab51ca799ec07c0052759638d462de1cc3dc72a9352ab9020d5b1f00a184ab75a8b4185839ba01e58a87b59d4189550455a190938c269e3680057004527c0a496a4eb2c71a8c1cc3dc72ade526a5572041ab63e014309, 0x5d2d1269490012d0a007428e0011ca9e53e8aca000004527c0a49689d49d658e3ab6a30730f71cab7949a955c8c55680f80820a18587b59cadd6a5705ae07d4f8a820c1216dd76aee97abcc754cd5ec6d25a93934123ab4, 0x3e242ec4a1d3a40f14a2f0268bf58c0a663c23419d019fe5cceebe87ea53ca300c2f66fca2aa66cb0425f8ad32c93e31a4037c2b1df0ac0007490ec2729e000a00d129c00123a4855a5300049f92d139ea2325912991ba3a, 0x3e2524a624d29d401032241588da38a3f4809d27a0ac00008a2701492cb6ca74ada0149d658e35183987b8e55bca4d4aab715156d723155a03e0208286161ed672d420c1224e14c1b4c240c2e91a0ac0b0839ba0140a9dd3, 0x768540004d39a2934a480029d400a30000451380a49603ea796d947a4eb2c71d5b5183987b8e55bca4d4aae462ab407c041050c2c3dace56eb508349f6120e6e8294030ba4682b026c0f178134618140a9dd3b132726810b, 0x89d2596dd27090b2c71d5b5183987b8e55bca4d4aae462ab407c041050c2c3dace56eb50830a8028c241cdd05280f00c2e91a0bc1581346301405315363c236e98332167c5e91132924f61780c2f66e95336581e2a8bd071, 0x56eb516830b0737414a0185d234158136078bc09a30c0a0298a9b1e11b6240fa9e462b6ce921d28e2b12921a3f851926c5e2a128e58a002805521297c8cb1a0e581f0008e9194db2f8000688745fe8b11a4d82a800021022]
private def c_0_2 : List Nat := [0x8bc978bf1e53d253c560008bb1d4a62661b45f8002d74575dabba5eaf31d6bda662a00016da31280550be48d5ae8aebb45d8b097a3e48047c2b00002293e0524b44ea4eb2c71a8c1cc3dc72ade526a5572041ab63e014309, 0x7b82b00050124a48e8014f00008a2701492cb6ca3d27090b2c71d5b5183987b8e55bca4d4aae462ab407c041050c2c3dace56eb50830a86120e6e8050030ba4682b02a774c0f8c993f624214d04a4518eda231592c4a82c8, 0x9681d0318c024ad54bf000a4eb2c718e6518b796855b1ee39549a955c83e02082856ec256a30b073740280185d234158153ba608a2701f19327c0a49662a1ed672db28e2b1269464a481a4e4602167c51fa749e89013994f, 0x8356c7c028612b516830b073740280185d234158153ba6c543dace93e07c648ac540a648d05b1763a0bf2ff4a40ba8001929e18c6035503e00293acb1c756d460e61ee3956f29352ab918aad01f01041430b0f6b395bad4, 0x1f01041430b0f6b3984ab75a80ba8001915853cc0000a4eb2c71d5b5183987b8e55bca4d4aae462ab407c041050c2c3dace56eb50a0063180a648d05b176d545600002808a4b44ea4eb2c71a8c1cc3dc72ade526a55722b7, 0x7ae6340052759638eada8c1cc3dc72ade526a55723155a03e0208286161ed672b75a81d05612531800293acb1c6a30730f71f0bfd269db446a64211d243a70108c3b31600293acb1c756d460e61ee3956f29352ab918aad0, 0x7c0a02292d13a93acb1c6a30730f71cab7949a955c8106ad8f8050c255bad45a0c2c1cdd0528061748d05604d81e2f0268c30280a62a6c7846dd362a1ed675894624694f29fae0830db137380324f283d1d0200fe113, 0xab6a30730f71cab7949a955c80f0208f8050c255bad45a0c2c1cdd0528061748d05e0ac09a2fd630140a9dd30f60cd8a90c1ea37a1d80c2f6701b284232a436083703d0085e90de00160c8690d00160c6f0de00160c7a8f5, 0x5604d81e2f0268c32c4c3a0fa8566819600008a93acb1c6a316f0e61ee39549a955c8106ad8f8050c255bad45a0c2c1cdd05280f00c2e91a0bc158134630140a9dd30f60cd8a80c2f6d94cac106d60a87a80004549d658e3, 0x1f00a184ad45a0c2c1cdd00a02980c2e91a0ac0a9b1e11b74d4a1365207a0150896c61c9c8186876658e493d9a044cfa3d233c00293acb1c6a30730f71cab7949a955c8106ad8f8050c255bad45a0c2c1cdd0528061748d0, 0x78bc09a30c4246354caa0090c543dace20c2a10e9d26302998f08d066431480de1eb08d0002533d0c0c3012369041c806d0e4d8cd1cd01001f4e28de00072458bb234600293acb1c6a30730f71cab7949a955c8adc20d5b, 0x30cd8ce493d0e410a680872fe5410d41b8ca8b04f0000560a68118600008a27527029259658e35183987b8e55bca4d4aae408356c7c028612add6a58903e600c598c96242d6830b073740280185d234158153ba67c54a136, 0x113a93aa0090b2c71d5b5183987b8e55bca4d4aae462ab407c041050c2c3dace56eb50830a8b12874e9496300c241cdd0528061748d05604d81e2f0268c317eb180a0298a9b1e11b74c1990c52108e1dc304000944f196, 0x56eb516830b0737414a0185d234158136078bc09a30c0a0298a9b1e11b74d8a87b59d624c598c96242cf8a1231aa65500a820c1206f502a067744f1c0ae0108c1d750035debc8044ab3f27d8c20ce4a5a789e0015ec02004, 0x1c756d460e61ee3956f29352ab918aad01f01041430b0f6b395bad4ae060eba8de53c0045410609097a662a9536634005708a8a796dca81bc0001144e92c050c001fa4eb2c71a8c1cc3dc72ade526a5572041ab63e014309, 0x48298e5199e00149d658e3ab6a30730f71cab7949a955c8c55680f80820a18587b59cadd6a29b9e28fd31ca333c00293acb1c756d460e61ee3956f29352ab918aad01f01041430b0f6b395bad4998aa54d99600113a93acb, 0x532632589f126e324741a39f53f12489e000a65361a38e537c8a1a30009b133d08a0a910d18000440504f18d03f13a93acb1c756d460e61ee3956f29352ab918aad01f01041430b0f6b395bad41504182419647867a792e1, 0x4c897ccf4f0478678002644bf3cccf00092ca65361a38e44e13213800007c0a02292d13a93acb1c6a30730f71cab7949a955c8adc20d5b1f00a184ad45a0c2c1cdd00a0061748d056054ee9d89300278c699e53ca7d50038, 0xf6b395bad49e2b854dcf21e60001101431a07e4b44e5404e0da0e83193f07400004407e270145404e24b29953e2791c0e837d3b479a741d00014ca6433d1c954cdf4d29d2389be0009114cd064d737ccf4cc9cc8f0da000, 0x5b66591e5765af1bd220f34829d131c9c3193f0e62729f63083392969e3a0004f09e49ce81cfd46c9b4df1c89528f8e600092f299289c800123e46a2c37c00293acb1c756d460e61ee3956f29352ab918aad01f01041430b, 0x22740d2886e6e6080f988146ed70f0000a4eb2c71a8c1cc3dce91c01f0724e61cc0008450ea198747300009e03e0501149689d49d658e3ab6a30730f71cab7949a955c8c55680f80820a18587b59cadd6a18d1d02a083048, 0x1cc3dc72ade526a55722b7b123e00fa113803a04f01404525a27041ab60a184ad45a0c2c1cdd0528061748d05604d81e2f0268c318c05014c54d8f08dba61ec19b1559c43054106090b6ce921d3993410d25287403c9ea50, 0xba6431b802184af48f29e00015caba801aee97abcc750089989c0001d02780f81404525a2752759638d460e61ee3956f29352ab915bd891f0701089e053ca7d5020c36c4e01ecd04a46327e2444b54184f000a4eb2c71a8c, 0x9708490c9c93a50e94f04862a1ed67106150140a9dd33e242c8690f1eb3ec6106769e3d40058321e43c0052759638eada8c1cc3dc72ade526a557203c0823e01430956eb516830b0737414a0185d2341782b0268bf428153, 0x910e8061e01ea62ca74ad0280007409e0855c0c1d750020886f577af20112ac4e92c050c64fc95b49d658e35183987b8e55bca4d4aae456f6247c21d03e106ad828612b516830b0737414a0185d234158136078bc09a30c, 0x46007c00022a4eb2c71a8c1cc3dc72ade526a5572041ab63e01430956eb516830b0737414a0185d234158136078bc09a30c0a054ee987b066c556758989d2580a01f1d027ab80429703789c29e432724859f14247490e906, 0x4723447a800ae115074000b063646c800a4eb2c71d5b5183987b8e55bca4d4aae40823e01430956eb516830b0f60cc6c00c0440e6e8050030ba4682b02a774d8aace1027c55ecb88b27022e23894607d1829713c0025645c, 0x8b3180caa7447f4067a2733c000293acb1c6a30730f71cab7949a955c8adc20d5b1f00a184ad45a0c2c1cdd00a02980c2e91a0ac0a9b1e11a1e58a87b59c53a52a319808b13705823112dbc9c23160011c8d129c000744ad, 0x4549d658e31cc3dd460f53811716f0e5526a5572041ab63e01430956eb516830b0737414a03c030ba4682f05604d18c07b0665ec6c00c26cc318aaceb12d943534c12c7801750003253c319956d6798002064489491c409, 0x5a0c2c1cdd05280f00c2e91a0bc1581346301ec1997b1b00300a0220f2c5567589218454781111b2ac5268f538062e2e1e60140dc0e84478307cfe1f521d4020823832b166305014e88fd39cf41b2000870d16d665487000, 0x6d2ed43790e00149d658e3ab6a30730f71cab7949a955c81047c028612add6a2d06161ec198d80180501131559c3c0f337031614829000a4e1548ab701e000293acb1c6a316f0e61ee39549a955c8106ad8f8050c255bad4, 0xa40702410e78317017500032110a79956d614800252a4eb2c71a8c1cc3dce4ade1caa4d4aae408356c7c028612add6a2d06160e6e8294078061748d05e0ac09a3180a054ee987b0664314800a038121e93c18b808c35238, 0x33ae40c98720e73880e000a000652998b0001e9ca90e00036693acb1c6a316f0e61ee39549a955c8106ad8f8050c255bad45a0c2c1cdd05280f00c2e91a0bc1581346301ec1997b1b0030110502a774d8aace2189347a9c0, 0x526a5572041ab63e01430956eb516830b0737414a03c030ba4682f05604d18c07b0665ec6c00c02808828153ba64d98aace218a406c8525621545b8f06d22880e0482faf49e08e83f41a8e03b521d2611823808810db118b, 0x20cc248248f0443a0e045c4663a44f039ba0a501e0185d2341782b0268c601997b1b00300a2fd0a0298a9b1e11a1e4175000333f8a786349c1a1b5b7a12c654e140d82b24cf48ff3c8f6817000a4eb2c71a8c5bc3987b8e5, 0x25f3842211a0a4002724e24561100052759638c7328c5bcb4149d5b1ee3954aae41f01041430b072c240c2b7b12a410c9c94a5051da86f08600293acb1c756d460e61ee3956f29352ab918aad01f01041430b0f6b395bad4, 0x50c255bad45a0c2c1cdd0528061748d05604d81e2f0268c32c489e0380b912206044c543dace20c3a0e045c20923c748331aec60bd8d8028140a9dd32190340e87f086ac64c05516e455159e56bd110fd21e7ae14821800, 0x528061748d05604d81e2f0268c32c489e0380b91220662a1ed6710620923c110e838117119b180665ec0a409086654f00d15632625285516e45515a9923416c5db5308600293acb1c6a30730f71cab7949a955c8106ad8f8, 0x562864e4a528c09d11fa109e93ce1b9d803800293acb1c756d460e61ee3956f29352ab918aad01f01041430b0f6b395bad40aa2dc8ab501b200293acb1c6a30730f71cab7949a955c8106ad8f8050c255bad45a0c2c1cdd0, 0x1d12982e00149d658e3ab6a30730f71cab7949a955c81047c028612add6a2d06161ec198d801805011039ba0a500c2e91a0ac09b03c5e04d18605014c54d8f08d62ab3ac489e03835c821068b323c740e905c10c4b0d9, 0x5604d18c07b0665ec6c00c0280889b30c0a0298a9b1e11b74d8aaceb12431481c094f2d0170745628e4319254327262e0686d62044b19581a074f59e80fe795b2c8f7b435c74a2b20014a0a4e29c0878379d484aed4fe043, 0xba01e48641f0467e1b850f22317c6b9bb2bb0ddd209d1fe00016b7f1ae002b8451afc2780057091ab22bf4553841a00001ca4eb2c71a8c5bc3987b8e5526a5572041ab63e01430956eb516830b0737414a03c030ba4682f0, 0x15caba8018948c54cd77af20112ac75222979374e3222002714e44bc4440052759638d460e61eeb7872a9352aadd6a55b5c8c55680f80820a18587b59c3c1589c9b12866b8183aea005848185d23415815311a0f178039, 0x737414a03c030ba4682f05604d18c07b0665ec6c00c0280889b30c0a0298a9b1e11b74d8aaceb1207021d703075d4740de1ea004541060915dc78365af2ac4bd004af95f4340c913c709b8a3b2583fd0691194a1d11c81c, 0x5c8106ad8f8050c255bad45a0c2c1cdd05280f00c2e91a0bc158134630140a9dd30f6c545406a0ff0347f8000872b034000a4ea586091a0b6d4c21800a4eb2c71a8c5bc3987b8e5526a5572041ab63e01430956eb516830b, 0x5604d18c0502a774c3d83362ab38060d82f6070212b23801545b9151b2288343691025fc7f94f3260162e1060903c00e0008bc8cd1580500a000174b4326000732931ee6e8553b429e00293acb1c6a316f0e61ee39549a95, 0x4f342282a441b200293acb1c756d460e61ee3956f29352ab918aad01f01041430b0f6b395bad41504182434d1440000a022a4eb2c71a8c5bc3987b8e5526a5572041ab63e01430956eb516830b0737414a03c030ba4682f0, 0x1cc3dc72ade526a5572041ab63e01430956eb50110140aa2dd8aad06161ed6711514517124c592080e6e8050030ba4682b02a774cf581c0664308734d4b402a15020102d7c7f8008c51cd2d91b4f342282a441e00012d91b, 0x26c0f178134618c60280a62a6c7846dd30f20cec4c5c1b23c245a449094196ba494508222c9eb2083fc3509280c43a1708f6cc6808d9a16e66e0a7a3c8f89dc8e85c6f862000006aec53c0018831246c87000a4eb2c71a8c, 0xba6430db2333168e22cc892167c52380b85446c3fa486bc7e92cbd906e0001b81d01707805800a4e0502aacb1c6a30730f71cab7949a9556e2dd6a55b5c8c55680f80820a18587b59c454510226120e6e8294030ba4682b0, 0xab6b918aad01f01041430b0f6b388a8a21e00de2f23c55247c5f05e6a80dc0052759638d460e61ee3956f29352ab915bd891f08440a0d90aa2dd6a55b62ab40208286161ed6711514407011309073740280185d234158153, 0x5d2341782b0268bf58c0502a774c19a9091e7ac8223846128c859f1854f484797a3f4f05b318999c1b4bfc6828656dd302d25a4b40002d7040b4004d099c974c480031149c0a05559638d460e61ee3956f29352aadc5bad4, 0xba64301b86825a6d919a2b3168e22c90b3e30a80e87f3cad35af1fa4a0f5e6a10006e00293acb1c6a30730f71cab7949a9556f56d723155a03e0208286161ed672d40440502a8b722a0dc341881440701e3090737414a018, 0x6161ed67115144088c403705c64e528d91e010e7e24490941915a6b53337ccf037000622938140aab2c71a8c1cc3dc72ade526a555b8b75a956d723155a03e0208286161ed6711514407011309073740280185d234158153, 0x16e1541110094a0b929a331a24b40052759638eada8c1cc3dc72ade526a55723155a03e0208286161ed672b75a810d15a9923416c5db53200002938140aab2c71a8c1cc3dc72ade526a555b8b75a956d723155a03e020828, 0x59638eada8c1cc3dc72ade526a55720f80820a15bd895a00b9298d13b688c3e428286819174a3310002714e04d050c002d70f95d83e000a4eb2c718e6518b787b8e5526a555bad4ab6b918aad01f01041430b0f6b380a115, 0x50c2c3dace22a288113090737414a0185d234158136078bc09a30c6301405315363d74c19d8925b1706cc8b489419248ff4508222c86a0fe4120710e85c23db31a0237414d0b733113da589b246c8de1ad0340c1fc00527, 0xba67ac1b81c5280f1781346300cc8629094b3f021a3846062e589db44642cf8c2a7a402cd897a3f4d9a1d97d138eec218008b836645c8448823c00527028155658e35183987b8e55bca4d4aab716eb52adae462ab407c041, 0x49100e1f9412b66e1d345f8965742e381056002c18f61ec002938140aab2c71a8c1cc3dc72ade526a555b8b75a956d723155a03e0208286161ed671151441fc6cc844896250882211ec2647904073740280185d234158153, 0x1441fe4782211e8e06cc84488844783090737414a0185d234158136078bc09a30c41a41028153ba67ac1b81c5fac605331e11a0cc862902167c6153d2017090bd366056f04be99f33a1b6071f7237420ba9f6058da1c90f6, 0x2fa67c7f86a854438bd02b0010fe0692e21c000409ef81c5e8353b20d40008dd084d03fc0007a7380b00052759638d460e61ee3956f29352ab915bd891f00502182e4a6345119db0aa2dd6a55b62ab40208286161ed67115, 0x528061748d05604d81e2f0268c300a05516ec543dace22a2883fc8fb1208847a0d0a054ee99eb06e0718c0a663c23419a901b2846422440860b929a381a276d11a4d05728d1822e52d38e721693a88bdfa43b1e40b039bce, 0x737414a03c030ba4682f05604d18c0502a774c19a9006e1fe479eb11e0acc98684708c0c5ca349a42cf88438541b0bd40d0560003d39808600293acb1c6a30730f71cab7949a955c8106ad8f8050c255bad45a0c2c1cdd0, 0x6e0000a022a4eb2c71d5b5183987b8e55bca4d4aae462ab407c041050c2c3dace56eb502a8b722a288158e8056002938140aab2c71a8c1cc3dc72ade526a555b8b75a956d723155a03e0208286161ed6711514407011309, 0x1cab7949a955c8c55680f80820a18587b59cadd6a106150c241cdd0528061748d05604d81e2f0268c318c0790a00cec4a9069a2e0378b46e6d991dac82b65e81ea0d0d41ce440cb0e60003d3af0e60003d3970d400253947, 0x1515c0c1d750035debc8044aa1cc8690f170d7864b150f6b3883318066a403507f41a1d45e83d7a2e58bd0cb808ef0cda4147f3b035000b06374658001cca4c588b40fe2e00007a7421fc00255a4e121658e3ab6a30730f7, 0x7322f40058322c2f40052759638c7328c5bcb42ad8f71caa4d4aae41f0104142b7612b5185839ba01400c2e91a0ac0a9dd30443a2c4814056ac40e29426c0f1781346192e0f8ab23923787aa4d06e8483e90c43308811848, 0x1a0ac09b03c5e04d1863180a054ee987b066c556710c5215c0c1d759703a06f0f500242cf88a820c122bba4daf20112a8374250883e8230e6434878b86bc324350ba0ecf443a9a817a5e8cabb29f62b81b800782f28368bd, 0x15c000618c22361d8004598b929e5a2300e928d1b0730001a83a2390d400252cb4462b6d4b1cc0d400293acb1c6a300a02b5643987bab13923e072ade526a55722b7b128640e02208356c143095a8b4185839ba0a500c2e9, 0x91318124a474828fe760bd00149d658e35183987b8e55bca4d4aae456e106ad8f8050c256a2d06160e6e8050030ba4682b02a774e2c9eb2081cc3b47315d2c67e23648940e83237410969eb4944d48b935ce41700003a088, 0x1ba000658749f891124d061960011b0889f53f1248cb00149d658e35183987b8e55bca4d4aae456e106ad8f8050c256a2d06160e6e8050030ba4682b02a774cf88370280ad592b13920714a136078bc09a30cb128443b07d, 0x56ac5590370d40714a03c5e04d18c07b066c54f5c2a2f5034368f50ed1cc6586d0001e9cd8f500149d658e35183987b8e55bca4d4aae456f62411014056ac5590370d4106ad8f8050c256a2d06160e6e80500ec2f6398cb, 0x52ab915bd8904405015ab15640dc3501c08356c7c028612b508586d91e2f62e0f536c8304b03d0da00293acb1c6a30730f71cab7949a955c8adc20d5b1f00a184ad45a0c2c1cdd00a0061748d056054ee99f121762411014, 0x95938d188cb000b6e6a8c300030c61507a129545c00006e05015ab256208a93acb1c756d460e61ee3956f29352ab918aad01f01041430b0f6b395bad4b121a85c0dd9681d0601250da1b40052759638d460e61ee3956f293, 0x21b3da8025547094a44c6048e9d11fcec21c001592b149a3448690d000ac958a4d10c9d4824fe4709493a46021a001272709904100052759638c732931eea30a74a51873d8658ba3a42d056bb71ba00118ce41969b865800, 0x5183987b8e55bca4d4aab75c8106ad8f8050c256a2d06160e6e8050562ac85c0dd49a7240c4f6a009545a0ad4a522ddc23817a2f4002b256293693acb1c6a30730f739237639c5c21c4362ccb1470374002b25629362e473, 0x73740285890da9345c0dd17a53a528c34627314b06d0000880a01c0560de93acb1c6a30730f71cab7949a9556eb9020d5b1f00a184ad45a0c2c1cdd00a0ac5590b81ba936398bd1a22205e8000440500e02b06f49d658e3, 0x49a53a528c3a008c5292963987490ec3a12c2f55e8dd0968e15a44c8c01913a23f9ed3b12a84b0001e9c98dd00160c760bd0000dc0a02b564ac40e022a4eb2c718e65183dc72ade526a5572041ab63e01430956eb516830b, 0x1d8001592b1a4eb2c71a8c1cc3dc7c5009ec9567e48b4711664790e36c8310883d1ba00036837a4eb2c71a8c0280ad590e61eeac4e48f81cab7949a955c8adec4a1903808aadb155a01041430b0f6b396a0a820c1203534f, 0x1ee3956f29352ab918aad01f01041430b0f6b3984ab75a96246e8d124a9d4440c00c6d5c8245c9fc4347610e46c1fe53cb048e42e47a2b4d6ad2709160921240052753216c8d37822c0011b2398b2438004898e68d93ac61, 0x5604d81e2f0268c30280a62a6c7846dd362a1ed6758915c1d22e07394e3009290b3e21fc7aa5512d210890ec3d01fc0022b224795ed05243c46611ce29c0750760000971cc368370280ad592b103808a93acb1c756d460e6, 0x12c1b814056ac9588220929343fcb49f8912832494b516658c9446c8b935cdc0920000a02b564ac424a4d0971cc3683703808a93acb1c6a30730f71cab7949a955c8106ad8f8050c255bad45a0c2c1cdd0528061748d0, 0x5c8adec4a1903808820d5b050c256a2d06160e6e8294030ba4682b026c0f1781346181405315363c2365287f96917126d004a48e22cc8f8c06d90627447e0f67a4f34207621b84b0001fd3629952c7303f800236ad13c87f, 0x1c756d460e61ee3956f29352ab918aad01f01041430b0f6b395bad40da124258ae21c30031b5724a124000741a293487000a4eb2c71d5b0c819d5a0ae00012425837a4eb2c71a8c0280ad590e61eeac4e48f81cab7949a95, 0x44c241cdd0528061748d05604d81e2f0268c318c05014c54d8f08dba76254810e47230092c731111708687394e42cf88f50d8259e699581a7acf448f1d81cc0004b2521b4002b44f341e84a550960000a02b564ac693acb, 0x8604f06f800b0637c6f8000d4936804f64a48d92ac4c8c09d11fced5521a80006a9693f12250649316658a360d400293acb1c6399462de1ee39549a9556eb52adae462ab407c041050c2c3dace0280ad58ab20921b41b81c, 0xa0c4a0662b47f83800e000a4eb2c718e6518b787b8e5526a555bad4ab6b918aad01f01041430b0f6b3836b090737414a0185d234158136078bc09a30c0a0298a9b1e11b62526d009ed3fe80a0644837c7b1713bafd5f5435, 0x714f29f25a0ac0001404549d658e35183987b8e55bca4d4aae456e106ad8f8050c256a2d06160e6e805014c061748d056054d8f08d078bc03cb150f6b3ac481c056ac5590370921b43986a1bf2d27e502a06910b89dd, 0x59c4545b855084070113090737414a03c030ba4682f05604d18c05014c54d8f08dba60cd2d8d98e464c1b86825b23e4848e3da8e1181b894642cf8c2a0185ecde0496d30345597f0d6ed006000018361a8049000a7e2e037, 0x4709bcc586a00149d658e3ab6a30730f71cab7949a955c8c55680f80820a18587b59cadd6a11f17c1782484900149c2a91516ed5024800028ac815d2759638c7328c5bc3dc72a9352aadd6a55b5c8c55680f80820a18587b, 0x2a6c7846d8925b23e4848e41a6e00619349a8e0c586a00149d658e35183987b8f83808441e80c0000700a022084ac81580c8e61255486a11f22c1bad74789100357600c0000a2b2056032398495521081112d8bd23d1e193, 0x62a1ed675890aa2dc8a82b1d01a84788b9220dce000c1d2249a6bb20362061501b000088158e803805293acb1c6a30730f71cab7949a955c8106ad8f8050c255bad45a0c2c1cdd0528061748d05604d81e2f0268c30280a6, 0x1cc3dc7c4b49f940d2ad0649296a5c4b189870108a37921248db20c07a1a80052759638d460e61ee7240e01404556c72ade526a557203c0823e01430956eb516830b0737414a0185d2341782b0268bf4280a62a6c7846dd3, 0x95b4027fd014a4774399c006e8e22646047e1a80052759638eada8c1cc3dc72ade526a55720f80820a16850040c08a5681c028add84ad46160e6e8050030ba4682b02a774ec4b151bb0c14f9f147113039800a4eb2c71a8c, 0x11f20e398b153e325dc1371021a80007a73e23c0024da013d9292724ab1811c29f9161cc0001c8c208a93acb1c6a30730f71cab7949a955c8adc20d5b1f00a184ad45a0c2c1cdd00a02980c2e91a0ac0a9b1e11b6243524d, 0x4aa9ae8308100007230d2759638d460e61ee724110e55bca4d4aae456e106ad8f8050c256a2d06160e6e8050030ba4682b02a774d8a87b59d6265286a0e72d27e255a0d3d924a5a9712c62649438048d35a9618246934a64, 0x1f01041430b0f6b395bad452c3048d05b6aa2480052759638d460e61ee3956f29352ab915bd891f0830db473ab6c5568041050c2c3dace5a8438929c94322b115ce11033b531cf111e75a1b88f0013ae78a209da9ac47800, 0x24ad5c4780003808a93acb1c756d460e61ee3956f29352ab918aad01f01041430b0f6b395bad4b131843510e4ea300319258e6a794fd7036c830478929587010883d0d400293acb1c756d460e61ee3956f29352ab918aad0, 0x8356c7c028612add6a2d06160e6e805062a1ed675890361a85c0ae0961b447ca54d8a654b2a01d01fe5a03749a8ae8048f47006c0052759638eada8c1cc3dc72ade526a55723155a03e0208286161ed672b75a843860063, 0x380000a006036ac43546425a0ac0e4778f0124478000280180dab10560701106a32714096c8f47062d37c778f0124350000440500301b5620ac740f0478126784f24ee1a80001c04549d658e31cca307b8e55bca4d4aae4, 0x820a1848185d2add6a0d056054c46ad06160e6e805014cc780e01400c06d5886a8c84b64848e3700ae479ed0443a18a87b59c4545b855ba6a51484731e096cc98689068e1184a32167c421c2a0d82a8569ba37f035db06b, 0x1cca316f0f71caa4d4aab75a956d723155a03e0208286161ed6711516e15403570478370c9c504de40252a531a206c004f09e49dc0a0000280180dab10d407024aa900c00047d2759638eada8c1cc3dc7c2de526a5472ae4, 0x2008f06e19394a0e1298d104400293acb1c6399462de1ee39549a9556eb52adae462ab407c041050c2c3dace22a2dc2a81b044a785101b0000180e01b47923c11022000370c9c504de8e0c58220003a04101c00149d658e3, 0x97406e784f247c10c0001b4de62d292384e91800d80000caa40a01b0440711e0dc3271713798b4a48e13a46005600293acb1c6399462de1ee39549a9556eb52adae462ab407c041050c2c3dace22a2dc2a806144a794fd70, 0x737414a0185d234158136078bc09a30c5fa1405315363c236c484314408a3947753f3c6784f21aa96eb82d72006d9062034425bebb4e1840ffd31a622773922ba6947d25e532544e73e8110000560180e0f01b864e2e4bb, 0xab63e01430956eb516830b0737403cb150f6b3a5d45749211481a3b932dcd2e86b00010d2223e9741a8004bb9729102180005749d658e31cca316f0f71caa4d4aab75a956d723155a03e0208286161ed6711516e15403309, 0x453ce7a02ba4eb2c718e6518b787b8e5526a555bad4ab6b918aad01f01041430b0f6b388a8b70aa0185147253c96eb84ed0d54192c06b47d2ee2d24989925134a2f95623c00006a4eb2c71a8c5bc3987b8e5526a5572041, 0x528061748d05604d81e2f0268c32c4cb99763c06c8a29daa794fc5a4888328322849223c8d97780056e2625a4b3334558004b11324a26945f2ac4780000d5c00e29e1440ac0000605608a7a4f311e070784bb9748f811000, 0x53ca7eb810036c83122506450821248ac4b01ae4a24c4d3296522531580008dd052ee7852340084315c9d8ac00008824d2759638c7328c5bc3dc72a9352aadd6a55b5c8c55680f80820a18587b59c4545b85500cc241cdd0, 0x5a03e0208286161ed671150562b06c8ac00008824d2759638c7328c5bc3dc72a9352aadd6a55b5c8c55680f80820a18587b59c4545b85500cc241cdd0528061748d05604d81e2f0268c317e85014c54d8f08db131ce768a2, 0x8fb23d30900949295298cc0000186e193a4eb2c718e6518b787b8e5526a555bad4ab6b918aad01f01041430b0f6b388a8b70aa2881c29e53e40252a531a22b4005270aab2c71a8c1cc3dc72ade526a555b8b75a956d72315, 0xba01e58a87b59c37556ce19bea642c118176d4c6e8001b09713cccda1012d334be25e37400505a0e9e46c000a4eb2c71a8c1cc3dc72ade526a555bd5b5c8c55680f80820a18587b59cb508a8b70aa0186e0680441263fa30, 0x4b246c3580004412693acb1c6399462de1ee39549a9556eb52adae462ab407c041050c2c3dace22a2dc2a8061562b06e06815b1cc6625b1ba2ac0052759638d462de1cc3dc72a9352ab9020d5b1f00a184ab75a8b4185839, 0xba0140530185d23415815363c2348dd052ee785fd0dd00008824d2759638c7328c5bc3dc72a9352aadd6a55b5c8c55680f80820a18587b59c4545b85500cc241cdd00f32de5d0f01b228a76c570d411481a3ba0cdcc35a58, 0x59c4545b85500cc241cdd00a02980c2e91a0ac0a9b1e11a0f17816d3b01ad1f4b99763c06c8a29db168355064923752c44c9289a517cab0d60028352759638d460e61ee3956f29352ab915b841ab63e0143095a8b4185839, 0xab6b918aad01f01041430b0f6b388a8b70aa01984839ba01e46e0ad0d11cc6625b1ba361334e19bea642c118176d4c2c0009d54253c8dd00008824d2759638c7328c5bc3dc72a9352aadd6a55b5c8c55680f80820a18587b, 0x1a0ac09b03c5e04d18605014c54d8f08dba76245586b0b03c06c8ac1453b54f29f8b410cdb20c47741a2fc704508212488f4ba46e4b9e14d5086518c92051e8218001561ac11049a4eb2c718e6518b787b8e5526a555bad4, 0x820a18587b59c454158220920191e0f09e22894f29f5ae402bb4e14c6986522539bb3541c02b00149c2aacb1c6a30730f71cab7949a9556e2dd6a55b5c8c55680f80820a18587b59c4541582209201984839ba0a500c2e9, 0x5a0c2c1cdd00f2c543dace4669d2800199fc6002f9211802481580000c3725a4a7318088000060441242182b1b864c56c5c0371e278a334e862c0d80008749c2aacb1c6a30730f71cab7949a9556e2dd6a55b5c8c55680f8, 0x9200293acb1c6a316f0e61ee39549a955c8106ad8f8050c255bad45a0c2c1cdd00f2c543dace4660ac21d000333f8c005f242300490490008e12946008600293acb1c6a316f0e61ee39549a955c8106ad8f8050c255bad4]
private def c_0_3 : List Nat := [0x1c756d460e61ee3956f29352ab918aad01f01041430b0f6b395bad45373c2792770aa000110061b949d658e3ab6a30730f71cab7949a955c8c55680f80820a18587b59cadd6a04953c2a0830485b632d2f0051e69353a146, 0x1b48e52d49c9a092126d079ec3083392969e160000061b913a4b02293f49d658e3ab6a30730f71cab7949a955c8c55680f80820a18587b59cadd6a0498b62a083048462b6c65ca44bc8e4798554e931a8024d09200293acb, 0x73740280a62a6c78469c293e601290439389027a2721a33fe809dd2e6fd4248000920186e44e92c08a5dc9fa4eb2c71d5b5183987b8e55bca4d4aae462ab407c041050c2c3dace56eb522dc75150418242315b632d334a4, 0x59d624248383b688d26aff20cb6c214d09487490e9133f48e61d89617aaf40f4307a47a4110000b0124030dc89d258114bba4eb2c71d5b5183987b8e55bca4d4aae41f01041430956eb500c2e91a0ac01e2f097457d6830b, 0x2355c0db20c07a2585e8490440003d39a0920000d85800c3722749604549d658e35183987b8e55bca4d4aae456e106ad8f8050c256a2d06160e6e805014c061748d056054d8f4bb11b2e8e149f078a51781345fb74d8a87b, 0x94c720e30b377a160003fe74e4e82c00003601a93acb1c6a30730f71cab7949a955c8adc20d5b1f00a184ad45a0c2c1cdd00a02980c2e91a0ac0a9b1e11ac543daceb123724fcbb97513a4b1c20b0088658f152c3054f4d0, 0x3964ee0b85800149d658e35183987b8e55bca4d4aae456f6247c296462a79061b6ae070108c36ab6c5568041050c2c3dace5a8468608066120e6e805014c061748d056054d8f5d3218a5c101377ae7fddc8582c316a21a32, 0xab6a30730f71cab7949a955c81047c028612add6a2d06161ec19839ba0a501e0185d2341782b0268c614b31559c4682db6c3048c54f100b12830db5703808461b0c100cbf4280a62a6c78468790b0319ff3a72624adbdc05, 0x5a8b4185839ba0a500c2e91a0ac09b03c5e04d18600c9a086a1b00f226c543dace23416c19b182fedb028153ba67e8032fd14ca402c06c82903cc901e27cff89612b8b4e14b2c636f71051f12f2771ec8a05f00149d658e3, 0x1a0ac09b03c5e04d18605014c54d8f08d0f2c543dace218032681134350d80785f8ae11481a3b458dce499cb0be00293acb1c6a307310c1ee3956f29352ab915bd891f006e4b296462a79061b60455c0e021108356c14309, 0xb01b20781e27cff9c292b03c00262c4734c23c004cc98c8f0358004c805154a3c0d000293acb1c6a30730f71cab7949a955c8adec48f804406e4b296462a7ab8211380830db00608356c143095a8b4185839ba0a500c2e9, 0x1ee3956f29352ab907c041050c255bad4030ba4682b02ca17d8aad06161ed6701b92ca588d039ba0a501e2f0268c606082c0e0f3828153ba6212c4822462a7ab8211380830db05b00cbf45331e11aa421b1cb9828b22bc17, 0x5a8b4185839ba0a500c2e91a0ac09b03c5e04d1863180a054ee98a60f60cd8aaceb12a5860a31234a7ab81b64187010885f0d133035a3c9e280d10a4193844cfd02c0e0261e741286c23c0701e03c00293acb1c756d460e6, 0x23c160002414c728d3a2504a340c2f800a4eb2c71d5b5183987b8e55bca4d4aae462ab407c041050c2c3dace56eb5278868532a80541060903cc2c0000372581152759638d460e61ee3956f29352ab9020d5b1f00a184ab7, 0xf6b395bad431a16266068532a8054106090658478000372581152759638d460e61ee3956f29352ab915b841ab63e0143095a8b4185839ba01400c2e91a0ac0a9dd347816101a414c728d3a49c0be940899faa069ce793dd, 0x50c255bad45a0c2c1cdd0528061748d05604d81e2f0268c30280a62a6c7846d890852e65b8921bc864e49c24247490ec3a1240025c4b94982480001b92c08a93acb1c756d460e61ee3956f29352ab918aad01f01041430b, 0x618c6028153ba61ec19b1559c431484a45322ad501d243a730830489a044d0d2508752c40797f38a7cc5136686108c5919505480012bbd7201c83900028094e270ab00001a93acb1c6a30730f71cab7949a955c8106ad8f8, 0x5bca4d4aae456f6247c1c04221c91886853ca80db20c07b340d1ced48896a8307200149d658e35183987b8e55bca4d4aae456f6247c0224227004781b92c01820d5b050c256a2d06160e6e8294030ba4682b026c0f178134, 0x367326821a87403c28153ba67e889a2b630234530790f60cd8aace3e616043c230dd43e329e52ca0b5e910a18f24df215705a000e91fe43b08c2c000044078478920b01c80f00003c23c0dc9604549d658e35183987b8e5, 0x26c0f178134618142c4a9080f08c2c1e57670790686e0002c05786c9721600052759638d460e62183dc72ade526a55722b7b123e10e82200c208e01d2422106ad828612b516830b0737414a0185d234158136078bc09a30c, 0x1ee3956f29352ab901e0411f00a184ab75a8b4185839ba0a500c2e91a0bc1581345fa140a9dd304e09a7982600160c8387200149d658e35183987b8e55bca4d4aae408356c7c028612add6a2d06160e6e8294030ba4682b0, 0x50c256a2d06160e6e8294030ba4682b026c0f178134618c6028153ba61ec19b1559c431482a03a4875159cc150418244d08bc44cfd21a87403cbfb662f40b4370206e01c9b902678c664d241804e00293acb1c756d460e6, 0x8220f43799d128eca0986c71a0a8c306f00149d658e35183987b8f84227016d82d53d340db20c07a1b8002db53268c344ed48896a8302d00149d658e35183987b8e55bca4d4aae456f6247c02200c0784121138006c20d5b, 0x59638c7328c5bcb42ad8f71caa4d4aae41f01041402756f6240d82200c0784106e9c28025e9c94320366aa113800f184ad46160e6e8294030ba4682f05604d17eb180a0298a9b1eba61ec19b15218a4211431040040529b1, 0xde00293acb1c6a30730f71cab7949a955c8adec48f80440180f0824227000d841ab60a184ad45a0c2c1cdd0528061748d05604d81e2f0268c3028153ba609c374bd9c2864e4a1e4601be1d1fa1086c5da83d12809c00527, 0x5183987b8e55bca4d4aae456f6247c21138006c37a9e10f2f6632990d02480052759638d460e61ee3e0db20c07a21c0052759638eada8c1cc3dc72ade526a55723155a03e0208286161ed672b75a82a0830485b63ce70a63, 0x3a487501a2148298e51c944a09d0fd502a0617ceea1687617c002414c728d3a05f88e94139d030be0000301e10408a93acb1c6a30730f71cab7949a955c8adec4827478249159cc8bc09c0000603c2081102747949d658e3, 0x8a40d1db740b80001b0db86c2480052759638d460e61ee3956f29352ab915bd891f0089089c0036106ad828612b516830b0737414a0185d234158136078bc09a30c0a0298a9b1e11b74d8a87b59c2a08304832c8f0378f3, 0x5005fc3843606cd51ce83a1560000301e10409c2faa053c06c0682248298e70c943460acda4fc1280000352759638d462de1cc3dc72a9352ab9020d5b1f00a184ab75a8b4185839ba01e58a87b59d3c570cef47a4742e457, 0x8ae8f6381ee7ab0b4700450013300352759638c7328c1ee3956f29352ab9020d5b1f00a184ab75a8b4185839ba0140cb0a98b4dd1218ab0001e81d03a000a005583a86c36c0736d0740001b36d79e0e81d0000f42ac56000, 0x2a6234285d3b124300581d3e64f8f73fe85a56ce3c4c8567e80580099949d658e31cc3dd4629e36c01aad8e55bca4d4aae40781047c028612add6a2d06160e6e8294030ba4682f05604d17e95311a1e6c490c15602c0e845, 0x3800f020828612b516830b0737414a0185d2341782b0268bf49b0505207cc9f3fe25856dc63b30b00740002200d49d658e3ab6a30730f71cab7949a955c80f0208f8050c255bad45a0c2c1cdd0528061748d05e0ac09a2fd, 0x6c2ac0052759638eada8c1cc3dc72ade526a557203c0823e01430956eb516830b0737414a0185d2341782b0268bf428153ba6430108846ba1300000649916a93acb1c756c2628c1cc3dc72ade526a55722b7b123e041211, 0x4e17d4f1b6418249503180a054ee987962ab394805c1293300a11f17c179010ac074614229038ae8f52610a8bf1c22d0a90160749b9e50982ac2c0b37ae404290f297b1084c00b0002b5d90db1660003d39d15a001e1c07, 0x97b3844c21e46105203c180d27ccd2bb39c42c0ca45a0160014c86803a00293acb1c6a30730f71f0b7872a9352aadd6a2e408356c143095a0c2c3d8330737414a0185d234158136078bc09a30c0360880301e104702c4a11, 0x1ee3956f29352ab915bd891f00880301e104844e001b08356c143095a8b4185839ba0a500c2e91a0ac09b03c5e04d1863180a054ee987b066c556729004e17d4f2a036c8304900b4793315491f17c178568ac074210cc81d, 0x5a809c2284c150418240520aaaa51e05200149d658e3ab6a30730f71cab7949a955c8c55680f80820a18587b59cadd6a11f17c179a70520013754f03810f402680d60980003429608a0017bcc40d009c0052759638d460e6, 0x43272526d001ac8e2261f384408c4235e0460001101b4783ce63069128002624dd4e893680069000a591885800002e93acb1c6a30730f71cab7949a955c8adec48f80440180f0824227000d80dab6c5568041050c2c3dace, 0x1cca307b8e55bca4d4aae408356c7c028612add6a2d06160e6e8050590d70580aa6e2e50390a90013740dcc404549d658e35183987b8e55bca4d4aae456e106ad8f8050c256a2d06160e6e8050030ba4682b02a774ec490c, 0x1ad4003e4da988106ad828612b516830b0737414a0185d234158136078bc09a30c434140a9dd33f444d8c0a663c2343d833218d340707d1f4080549eb41a8ba1b4e39c85e8b49d445ef09fbc682600380000610549d658e3, 0x2a774cfd113044018412113802998f08d0f21ec19b1559c431481eb41a8b9e14a49c85e85922f86ceea3400f0d872db84192142a40001b00c0366ed2759638c730f7518088411c01cab7949a955c8adec48f842208e5ecd0, 0xf6b38862901f408054ac86b91a0360b0154dc485072832d38e5826865048c20a900149d658e3518b78730f71caa4d4aae408356c7c028612add6a2d06160e6e8294078061748d05e0ac09a3180e16249b30c0373410d050, 0x59638d462de1cc3dc72a9352ab9020d5b1f00a184ab75a8b4185839ba0a501e0185d2341782b0268c600d80601a088411c0b1284411cc601c1c26ecd01ad400edcbd0f936a6213661886828153ba67e84a0a663c2343cb15, 0x3603420d5b050c256a2d06160e6e8294030ba4682b026c0f178134618c6028153ba6c543dace218a4054106090162624dd12808e684c62267e90d0d6a0076d1180e0e02a43ec2480e03cf49997a5048390266e403800527, 0x268c314f1b6418248293180a054ee990c52021e684c63f48691e4360dc03cbfb6c34864a0b41213a1301303a04c002c18f40980026204c0460002900ba4eb2c71a8c1cc3dc72ade526a55722b7b123e01100603c209089c0, 0x4820ae0944034a3263944c4b09b2834fc48802c0052759638d460e61ee3956f29352ab915bd890360180f00d044208e00f842202c0702352c16eadb155a01041430b0f6b396a11a6120cc1cdd0528061748d05604d81e2f0, 0x1ee3956f29352ab9020d5b1f00a184ab75a8b4185839ba0a500c2e91a0ac09b03c5e04d1863180a054ee987b066c556758903c208069c042202c2900e53c6d906092046a586091a04d3303582c478210380980b8f3901a21, 0x5183987b8e55bca4d4aae462ab407c041050c2c3dace56eb50830a804406c03589462b6c2c4a401c078e64d04a0600a845e4791d52225a1b40380029fae04440f000016a7c0308f0be2080700004406c0352759638d460e6, 0x526a55723155a03e0208286161ed672b75a84185458939830e70a4d03d3f04082300149d658e31cca307b8e55bca4d4aae408356c7c028612add6a2d06160e6e805062a1ed6707615c1b5a781e00149c05a9f090b2c71d5b, 0x97a0996bd764791d52225a1b40980000603603a4b082a4e02d4f84859638eada8c1cc3dc72ade526a55723155a03e0208286161ed672b75a8418540229a12f62f23c8ea9112d0da04c0029384859638eada8c1cc3dc72ade, 0x6161ed672b75a8418540225ae0ac0f24d9ed355225768ea8f0160009bb3425e8d60f9400158000360180749601a20a9380b53e121658e3ab6a30730f71cab7949a955c8c55680f80820a18587b59cadd6a10615008811cd0, 0x53e121658e3ab6a30730f71cab7949a955c8c55680f80820a18587b59cadd6a1061500880f24d9ec9123aa3c0d23cc130000360180749601a09a6e882a4e02d4f84859638eada8c1cc3dc72ade526a55723155a03e020828, 0x180d80e92c20a9380b53e121658e3ab6a30730f71cab7949a955c8c55680f80820a18587b59cadd6a10615008984839ba0140160269a11791e47548896a830761b019c94b4f04c0000d80601d258068269ba20a9380b, 0x24e4a6840260000180581c0371881152759638c7328c1ee3956f29352ab9020d5b1f00a184ab75a8b4185839ba01418a87b59c91135d068e21d86c06725298d5491f17c179ab00e00006c0300b53e03a4b08204c17e6200b, 0x6160e6e80790a0c543dace45735670a334611ac074fc0ec0981623c4c60523891f17c1792c356a1019013000a4eb2c71d5b5183987b8e55bca4d4aae462ab407c041050c2c3dace56eb515491f17c0b0160000f4e8016000, 0x5604d81e2f0268c30280a62a6c7846dd304d23d1820d9c336a611d243a9411c1faa0540d289ed3ba8de20c3b42c0980000b0371b41100603918813c4e01b49d658e3518b78730f71caa4d4aae408356c7c028612add6a2d0, 0x3e60b211bd221431e553e428a0e800091059078f6c8f91a40c160001d68364782c00002c0dc6d0440180e46204f49d658e35183987b8e55bca4d4aae456f6247c21138113806841ab60a184ad45a0c2c1cdd0528061748d0, 0x3918813c6d04c07515c8f46149d658e3ab6a30730f71cab7949a955c83e0208285a07b55bd8943a748344a4422702273095a8c2c1cdd0528061748d05604d81e2f0268c317e95311a142e98790f60cd8aace2267e9284a3, 0x26c0f178134618bf4a988d0a174c3c87b066c556710c04f1b41306803a7490ea2b91e7b51820d075250f982c84609426052042211b10bc956930b0caa7c85141280087cf481b05200042863caa7c8514260000360880300b, 0x52ab915bd894a53423582c46d30a5222e0740002281d3980b00046249b19c3e01d97a0980052759638d460e61ee3956f29352ab915bd891f00880300b038844e001b8c513820d5b050c256a2d06160e6e8294030ba4682b0, 0x1f00a184ad45a0c2c1cdd0528061748d05604d81e2f0268c3112206422700280a62a6c7846dd31160f50505207400248c920988bd1b9ff890148004e49c68b42600004a0180581c0371881152759638d460e61ee3956f293, 0x5c83e0208286160e58481856f309dd89c0b80001281b00c02e2700d038088135004a51ac1d23807400293acb1c6a30730f71cab7949a955c8adec482200c02c0e01b04b13806826a0094a68462059354e64c28d60e820d5b, 0x3f5340e4d8943202e358840440180e21138113806c625284d81e2f0268c305331e11ac561d05c4140310f05f08b374ffa2e3eb0cc459b50b8002522969ba9368023846c22c2f800a4eb2c718e6518b7968293ab63dc72a95, 0x9a00940344e01a072310225284d81e2f0268c305331e11a1ec19d8943c82822cdd0189342fd0035e8e04580c00149d658e3518094730f703756c72ade526a55720f80820a15bb095a8b4185839ba01400c2e91a0ac0a9dd3, 0x1d41d825a693a219cfa4130ea61de005c00140a81a350ce0011ba0ba07120fa064001382711d40be0002e00b03749d658e3ab6a30730f71cab7949a955c83e02082856ec256a2d06160e6e8050030ba4682b02a774cfd46b, 0x5c83e02082856ec256a2d06160e6e8050030ba4682b02a774cfd58904402e310060380966802c9840302e46b4227022700d5284d81e2f0268c318c0a663c2343d83362aa40e620046135452a4d0be8b845c919240f517864, 0x1cc3dc72ade526a5572041ab63e01430956eb516830b0737414a0185d234158136078bc09a30c0a054ee98a6b127ea6846b0593080605c9ba934fad004708902923645d2900600003749d658e3ab6a30730f71cab7949a95, 0x5183987b8e55bca4d4aae408356c7c028612add6a2d06160e6e8294030ba4682b026c0f17813461814053153b127b50685243494281a5146f104290009a00b2614dd4601480002503601805c4e01a07231022a4eb2c71a8c, 0x1a0ac09b03c5e04d1863180a0298a9b1e11a1ec19b155201482e4d0432724164c29ba879001cc8753545285f8228b8ce88b8270b0f385200094281a5146f13e31a430b80001d00c04a06c0300b89c0340e46204549d658e3, 0x5e04d1861c93981f6709f301d1583580e00122e442450d600227c634e690e3e8640000e806025a4eb2c71a8c1cc3dc72ade526a55722b7b123e011006016071089c003713806c6208356c143095a8b4185839ba0a500c2e9, 0xaed0e91e00f5531f08f85e4eedf00700007402c0d8528d6942275034a21903380601a08a3101c9481a26e825a4eb2c71a8c1cc3dc72ade526a55722b7b123e1089c008356c143095a8b4185839ba0a500c2e91a0ac09b03c, 0xa51ad2844ea069443206700c03411462039290344dd91eb5e93acb1c6a30730f71cab7949a955c8adec482508356c7c028612b516830b0737414a0185d234158136078bc09a30c43444d089c062a1ed6710c01d2f50e9d2, 0x520724e604b15d0c45285f4d3044ce9a0826e48151860180001d025a4eb2c71a8c1cc3dc72ade526a55722b7b123e011006016071089c003713806c620a51ae47a509481a26e80e10e03c0700097b19d1580f0000e80581b, 0x8cf2f4a800c00149d658e31cca316f2d0ab63dc72a9352ab907c0410500380d80601713806cda4000e8755000180940e022078c255bad46160e6e8294030ba4682f05604d17eb180a0298a9b1e11b74c9b07b0676258a90c, 0x1c000135004a51ae6122e0180000301b04402e274620380341d00c08b3740580003601805c4e01a03a800250391881152759638d460e61ee3956f29352ab915bd89018074161508ce0300001b00c02e2700d01d4000e00c, 0x4117a6d1ff45d0c5ae18135e738554117681c40700000c02e26d2792b3124b0dc01b3740604859638eada8c1cc3dc72ade526a55723155a03e0208286161ed672b75a8418545004a53426101e45d3da302440d298676aa9, 0x59638d460e61ee3956f29352ab9020d5b1f00a184ab75a8b4185839ba0a500c2e91a0ac09b03c5e04d18605014c54d8f08dba61ec19d8962a43148496988370069c0423374060a8090038a4a4d9a12f49e8800567f1291f3, 0x3808440d90e110300319254731cc3b0ae0dad5c0700063d37526d004a48191201b9287ce1201e46d1813a0204e53d00d8004809ce228200013fe809dd03c0010322e899180f9a744c33d12027388a06c000060171364ad27, 0x41a8e01ed000326bcda8c077a0640000601c3725600e00002c072b256201a26c95a4eb2c71a8c1cc3dc72ade526a5572041ab63e01430956eb516830b0737414a0185d234158136078bc09a30c2a6234280a662a1ed67589, 0x5d23415815363c2346e49e9772ea53c5c89c7095901912c2f4248190009340300b89b25693acb1c6a30730f71cab7949a955c8106ad8f8050c255bad45a0c2c1cdd0528061748d05604d81e2f0268c303d833b1221e47a2e, 0x1805c4da4eb2c71a8c1cc3dc72ade526a55722b7b120382c01908b18a39ab15641fc07000a4eb2c71d5b5183987b8e55bca4d4aae462ab407c041050c2c3dace56eb500300b92a0388d0c189a16184839ba014053018, 0x1c6a30730f71cab7949a955c8adec480e3983e1089c000c02e26c950333851748f10e06c104714d69a64584b03200131a615520800047d8fe98c0d80000c02e4ad2759638d460e61ee3956f29352ab915bd890d01fe39819, 0xab60a184ad45a0c2c1cdd0528061748d05604d81e2f0268c30280a62a6c78468195644f66821a0372f5188688c40640052759638d460e61ee3e10e9d287406c0000e00c02e26c950328c40d81900008d1c90e03600293acb, 0x13130a6d0a24a29d010d038649c86a80d00008a3682398536a70a5145723d1c236a0608c0046245c08235c714d29648d8230008c43446204400293acb1c6a30730f71cab7949a955c8adec48f8422700070060171364a841, 0x1cc3dc72ade526a5572041ab63e01430956eb516830b0737414a0185d234158136078bc09a30c5fa1405315363c236e9b150f6b3ac490c3808440cab19a7348e582292c034118a820c120cb23c0de1547981b98c98d01836, 0x21a0840d8879c323c0f80e00149d658e35183987b8f85268444b0bd1ea0840052759638c7328c1ee3956f29352ab9020d5b1f00a184ab75a8b4185839ba01418a87b59c2e05706d6ae0640000e00c02e26c95a4eb2c71a8c, 0x18018c92b5503200293acb1c6a30730f71cab7949a955c8adc20d5b1f00a184ad45a0c2c1cdd00a02980c2e91a0ac0a9b1e00c0365d88d97470805c9e1b803a26b150f6b3ac4c9694aac8870c00c64950c9c94731700cc73, 0x5c8c55680f80820a18587b59cadd6a11a17616cbf24d8b92ec0cd004a406c21a724e89027a0190011324a23845d16c0d800a4eb2c71a8c1cc3dc72ade526a555b8060172545d85bab6b918aad01f01041430b0f6b396a11a, 0x6160e6e805014c061748d056054d8f08d078bc18a87b59c0346e49e9772e8e115f01c8c48d05b177138bf2b249a06468d0103d400b9bf501a0000580601a3724ac4d01c8c6272b293d49d658e3ab6a30730f71cab7949a95, 0x1c0000354e01a00293acb1c6a30732de1eea4c72a9556e018058060001eae480b00001805c9589a034210820388c64b4a55624391c80600001805c4d92b49d658e35183987b8e55bca4d4aae456e106ad8f8050c256a2d0, 0x1e98702a0001ead00250000181080d03c06c05a85044095a4adc5080a2dc32d016002c453c0500003d2c304a0003d2c10440000f00db8e0840001b01a4e40f00001a06c0d8000f41dc0d80001a0264b01900003627009, 0x3205d0b5b0044a87df403c0001e85183a0001e86a03900171e9352758624142817b520c47254b5dabed458360001e9470330000181081e01a06c058f9176062d80250100aa9c09f02a756ef82c2d60b0001df2e8301d582c, 0x9000129ab2082000070190780f40003c52ca64a003c0000340301e0360840582c4fca141103306cd256e2c7b60b2c1453db70ccd5250f55e054ea8e71c40e6a01df11d5055aabea894601d31b5380c81815359acf57e5f3, 0x923a017a5391e120212b68e7211212558c241245a3621b3e42822e46138e7222f4d11563a2430a0000179049f33fab8183aea00670cd7aef5e6be57d13c8f5264c84bb32a4ba764d13f428000472a7824800ae007229a39, 0x9fb3293b05000041086cd79609b92fa4699125d2e85b0009b0258550012106c26c0a0002b80423075d4008480923a24782f4a6ac55b0508e6908434612088d82922e9ae9b92fcc84bb32a4ba430900014b2994bc14800570, 0x666a9287aaf02a39cf18e23c47701cd4011d5055aabea894601d31b53854d7e1742f0ff42f000562ac82aa564cf3002d80009203929ab256323c240864ea220820148c21491b22e0a01567f4d74ab22d26a5f9f33202da5d, 0x4b52502f8004a6ac55905509693a6026e9861792e05e0000180f00d0360853c05e1f2062d8025bbc0201553813e05c0a9e2bbf6bcef9742f05e5fe85e00002c1080d036078032784fca1411036692b7163db05960a29edb8, 0x54943d578153c439c71039a8077c4754156aafaa2518074c6d4e03206054d66b3d5f97ccc81742f0c0112a297d41780004901c94d592b191e14239c780961564aa9653214a3fa300b61782fcf949a8e27f05000099a82247, 0x1109540a48b21b29d1825e9c212400253564ac42582a0540000d80d03c084058060bc3e4600c20316c0128080554e04f8153c577cef9742f0eb4150000160840d81e00c0353f2850440cc1b3495b8b1ed82cb0514f6dc333, 0x589f9428220660d9a4adc58f6c165828a7b6e199aa4a1eabc0a8e71c40e6a054157d5128c03a6360c9811a235265de482c0013e67ea460c6002c191c0bc0012a2769941400004809323c07253562ac82802a8e721043275, 0x9391a46a0a00002400e8e694c432751104123085005922e2e0dc1da96835cb096a9301600049b3f91b2748c01ac000060160780d80d04203a39a534ea140430140bc4102408812e1248688a94f2c12f4b50c620670852, 0xd61b431a3caed3c67323f4e495651cf99fa984a18480000b11ca530da142538630dc18c00255a0c968162394a7134a00819c24be6fc9445891e355074ba9224b86e0012c25a8630c60012a23a8d81b40024d9fc9d02186b, 0x9bc9a81600049a8e27f06b0000b01e01909021a76a55a0c8e5298508c31354fa4947e18c21a4d9fc18c0044d08938c35a47a0b41d340440012522626a45f1d2362624c09766386b0000b11ca9f0901256ba5389b1853a850, 0xf56c8208000f46381e80001006c0a83c00006c0f00d010060cd333010000150d10e8ac55924d0580001e82a054001298415620b01502a0001241623953e0f00ca53090140368869da954375064b411031c948989a435d07, 0x57418c000480921400000d00c0f00f156120a917e2fb2f21240000d08802c4f9ae0900000301b01a0842081e0883f2dc5b0a6b42ec027a0880000f58b0880000f00601a0f6935de548105450fc6043858d83e5e96f820800, 0x160340301b0100f0240500889f81b2cb5480e578863062285a586b001652a7139b8f6be87d4b0d60c47c8900349fa935bd1ce3886a03e5deae98dd4d5b02301880002d6813e8310620009cdc7b5f52d63ae8b081ac0007a, 0x543443a2965fe038160710e40000586d0de2dc388000901400403c39a5983686e0de0001e008090140059d52d62edd486e0000181e00801a140240442d6754e69664fc0cc358e719d7845003254ecf90da1f7cc1b40001e, 0x39a86df0077000064150d10e9262560dc49a1d5590760000181e02101003428048088734b31c42c41d53f02206639d638e20d77845003254ecf90da137c61d40005009002c0403c2c4710b30af0ea1d4001cd16ee983a800, 0xbc22603e96e0ba281f03840640d55385d0000180580d03c1207c89056a9f81b2a411c0e43e80000c0342200b0780202405039a5981c15c372e8c5427e0661ac738cebc2280192a767c24c3c87b0001dd58ab249a1e400166, 0x4e89be72d764881fc4005d0015d4c18800008ceb84504881fc000060160f00402103c03428044090ac4e69660543443a4714e919119c8f53cb224107b2b86e5220b708514a2aa7e0440cc1b06b48039c672dcb60b2cbccf4, 0x1160004247310c21df3a225520511e0880000f0041da3aeb88438000a0120b816c5c4218000480a00201e0382b86e5073e01080000c82a1a21d02ea4d084ac83fcac1b81d42e8004883668307f0000a8688749301751c464, 0xf62dd3f0220661ac738ce5b97844c0a0064a9d9f0841160000c82c0ec1752488b9702083a85d00002c0303c01008406850090110161cd2cc0a8688744881f06cc840f62dd3f0220661ac738ce58f7845003254ecf90d888, 0x9e4aa51e0920001e96208f0000181e008042034280480880b06c9cd2cc0a8688744fc0881986b1ce33963de11400c953b3e436220468000160181e00804207806850090110161cd2cc0a868874ae0108405764df1d51c48f, 0xba0004907b1e024c000060780201080d0a01202201e39a5984927e0440cc358e719cb7163886bc221dd50a0064a9d9f21b7ce8884e8141240000d81e00c034108440163e6d4db0bbc336e5017b5ecac4788710cea85f8be, 0xe95c02118310043800a6f8c88e24787b16e9f8110330d639c672dcbc22605003254ecf84208b0001c80c85d0581d86f0751041740000b0e4064160760543443a08d1262dc3b0000160a8688740321d81605d1162345b893, 0x11a2dc4987b1291711c23391e22c00006078020068500901104582c39a598150d10e89f81986b11a39c675e11400c953b3e4362104a45c4708ce4788d0001d46e09400002c0303c0100840f00d0a01202202c39a598150d1, 0x8aaaa42eca492a22d284600ba00120a7255222c0014c47f1c42e80001a0a83a0d10ba22c0480e0320e0aa2db11b27c4b57091a4e11c0090001040d82134e45d6889600022c150d10e8935294d011a0000582a1a21d01608b, 0x95b2726846013a9d045ccc13e0000d80d00c0788b8972122701edde5f03f287b023f07f8f83d713a0000d82122e4244b9a7338689e589c0009793a47611a002274965fea594c896ae0108c1cb81004e1268014709bd644cc, 0x89c27c5289f0000180581e042034240504a4942698a299932d394714b246c518220660d835db00c4b2c329790fa5c8bb38b14a0001e008090140059703b46e4ae0a817ce90518004a0945294d31440024b44e5b61600485d, 0x11a27e80ca40a72726846013a8fe662a911a0000300b03c084068440101202803c3725712925199934d548a34fc088198360d639c675b059614cbcde10fa280b2032706a9d9f03514a14c002222e0769f08a50000242ecad]
private def c_0_4 : List Nat := [0x5f03f287b023f07c0f53d214c0000d8211144244b99c34465de409f0009d11e4f1aec0744680001217656c4e92ca782c2db11a8d91c50146e14d2f2748f2b84298008c814c4ecd00a60024b44e53c8c56d85801217656ac8, 0x7dc2a400579aee17400496012176568535ae234548aa99919013a2b0a60005485301217656c4e92c94a6809d14c1614f8aa0012580485d95a14d6b88d89c30c0ea9f998299294d01520000d80d00c0788489711427c1edde, 0x90945399d91f22403e83306c1acb20540225e5c4811000018068210900201106b58e5e4f1bf015600028048078020059e22f06e4ae0a8184e94550000901400403cae0115549da456541501708ea570dca669ec360bc1e2, 0xa00f00300d0421200400992d13854cccae014d4fc752b86e42c2662a02767b4d01b0968bc1e22553dd28cd14a1408550220d62ad63db02f219d1b9e30fb1f238a710233d0088000a05b808bfb0220000300b03c1400683c, 0xa713a4b009ae0b5c08a3caed5e00eadb5335ea788a94829124e4fc3460440057089d2580881d5b73314f82d14d34008800ae0b5c29c960135d82e811456a5854a449f89b05601100142284a79158002bdcf64d836054800, 0x64a9d9f0a541c0440000601a11024008078140dc95c1b02a93f0330d639c675e11400c953b3e15a8385800000c034220480100f0281b92b93f0560aa4fc0cc358e719d7845003254ecf856a0e15c000bc1e2452f8856800, 0x8eb3b421aa94e42e0000585b6998598001613d85900004206c0300db5e1ae9c0f904a14c0000601a110040480a00f22749601214c08a9e2b86e42c2db4622b93346f0a42c28324993896a662a91469f81986b1ce33af08a0, 0x4b49265c4b189925084a3610211639a9e53e2284f83dbbcbe07e50f6047e0f81ea7a427c000bc05529526cf6a012b52aa521709d11e0438c13c645a3608a075500bd0000aa5a24d9ed4012aa521709d021c6006e8d85e000, 0x440cc1b0e719cd24c8ac7b601896584dbc20a0f187d50c28287ae52c02394e03206081553b3e59ab601f22a1fc6409a88c528c31571ab248e3de3b6e0d85ec42944020e9c310000360340301e12e0aa528bc17b3f12ad06, 0xbbc0598f8cdb94c880b8610774315193311ea494eb0c0803103f0e71406b1572cf60c819c89223e2f1ded8bd7bcdf81202400160c840bd000a22ef0f91c62f0000410161202200d0101400d8060420f00f17922e69c04a7e, 0x100f02824d012570dc8585b68c4590b30482b030a7e06639c675e11400c953b3e15a838120001582a8308000a602526cad13f3fc1250104800010844036078058480780200684100d2908b9a70121887cd89178062d4db0, 0xbc2280192a767c84d0fbe4148000b115e974188001682d738e7022b06e00004c9689c0465a49f4a52726824d95a0901ba9e086b5d3a0625321567b0a419e990088005415d82ea96152154520cf4c8188000060a603422048, 0x1482a4468684882fc468009da9b0560bf00014c24050ae0b5c088099aaa641b8a411a0766625214d3405e8000a01202980807802cea8dc0c4710520bb15ee9c5200000c0f00405301a140240441b8710311d54fc0cc738ce, 0x9f89b05602d0015c00eccc05a29a6802d000a7ab82d75415d82ecdd94ea583423c1522fd220bf000a7ab82d753e044048384702f5505760ba236620d60873422627414c3715b23f9ec33c468000a6120285705ae0241ba96, 0x9f646d2226b254300002504b129238a6118e0022646004022e520c60000266ea9f17f3851829eae034d1e4608e33c570cef4d68f4690a98af18d1d8c00009452ccfd152000298480a15c16b83753229016a3caf15e854a44, 0x1f64c8a8da8b60ccd98b1b3c6cd2ca0f91fa9fa930e7060b34600000220254fa9e11a2fc16cbd9bb385180c01b834935c711da34e662a94842340008d0120454fa9e17e0b66ece14612f6b80a618133154a4289a319280c7, 0x1469f8198e719d7845003254ecf9070a518c000630490920000403c0880342081b042078058065a69f81103306c39da4adc58f6c165828a7a3895250f55e0e6a008ea82ad55f544a300e98d8c00646409aaa761e0fc63000, 0x90044468491b8208048c6998324572529843323a8cc0009491c04389832e7a2734c4902530cc000985394a4196001220b0a0c96924cd018e324004f6a0c9367e4dd4b42064a0c70000182980d088020240500786e4ae2a9, 0x11a1246e0820123311e0cf1a0bd93a57615cb5d2246f1980000305301a110040480a00f0dc95c5c33c6790a34fc0cc738cebc2280192a767c838528d00001206601111a1246e082012324572524e930a3023645d29067800, 0x97e97c6d00011b5c247c620228dd27c558c690c6a8000854068198a49a350005029feb686780011b189542649492551b2508d633000048022234248821b83302c2db4632924aa364a1132304d048222c4eccc11a00024011, 0x9ba3740023711b18808809ae010a2aa438e918d25a519843691c2309ba36c0046d1aa3680048b9089546a80009014046c62022331548140a45ac5223cae020a47a3645c33c6a2371ab1552624396d18d20a511b4330004c7, 0x293dabd85d49b29c40ce19be148e9968176384700001b8bd4e216274e3840007a65e3800008d8ce8de3101101290e3a4634969446d4c24708c26e8df0003306da3746c2363100989e9466122e948aa1548144791751c230, 0x621881fa138e722d212555520527b57b0ba936538819c337c291d32d087df203a000710e0cba1c60003d2871c20001081b03c0180684401637299dafbc0be29a17912005c72584b94be95c3361c0cad69c739169092aaa9, 0x92d260099329228349b4aa0e86923807e000058210820780300d08806c6e0e0a70336878e104a6b9a4adc58e3e448333a7a9f81b0151c6abc738391c55004754156aafaa2518074c6c6029c0640c0c815367b7cd7e300, 0x92aaa07781447808c000cc0122340646b1ad23d2946d4568cc5e83f000330468110128d81fd01a063516d2381b92923680c0180011b0cc11b18808a371b6375218df8e918d6ba519a1309174a4550b1554a3c07e93c6783f, 0x49a96a4a08108b3746780009027c1529f0922086e0629f89545e8c70b0b6c4e8c000095524d0617a0001524d9ed4012aa5246c2e13a4600c40001f88d01923eb80cc0131ac6b011046370778d21a69ae3882300134e31023, 0x1813f126873a00aa53a0430e600239a559ed41a4224d4b55c0530dc94e90840c7292891c6000013e0a8604739163552ad705af3da8324d4b433c6e03a94e90840c7292891c1d0001ab5c2458cf17a33c004739169567b506, 0x971c5348c00003b9560d297a3b5358230002340646b4a123eb80cc01235808a2b01f3841187314cad86e00f0000842081b07427cd10970551cc398629f895642570114298cb8dc484aa40a1a90bcf24398008e60e84f82a, 0x548054f18391b65e57daf10c60c450b4b02a000ed5943c43e542890548bf0b81787f636c000530905e46000007e2340648fae0b5c660098d635a310114a003e368231b925460576478aa63aa724b51c40780097b3841d020, 0x732f6708a604033e3884b4d208c000480a00201e0c001a01ab82d7456542bb23c5531d63e1da2e09112d2779eb3d8951783c4055fd8f90620e40000d02f7781880000c02c0f02101a06d3f2850440d96e2c7b60b2edc333, 0x11aaa23924a8c4aa55600997b35670ada1a634840a6b8db1c51800f000236310110123300646b91e3581f80fa06944320670471b515ce1073291540d25529ac69c71018000104714d29ae7d83900123eb846b8c408c6e4a4, 0x2c4aa15600f8c2aa40a4725329b0d485e3aa5ac52068ae01080180291e36a4848e5b4171180671a5250119ad07f6c0110bb15ee9c0100000c02c0f05001a3e43e83306c5c82786070c15c2b36f07e002c19260460000880c, 0x1160fc2b4ef9d097924cea0ae000410dc0d097d1ecaa0ac00122a679540fc000410360848b9a705400e7e48b5a28ae8048f47003c00266a0c9ad24ca392894001800078020240500361040302101a02c0608d8c4044049c4, 0x4893951e2a93b45c1fd8310000201080d00c78c18ac70340680005701800a268111b820846ca44a13426146b4611b648c9213a1782f0009c53811685e0000300144d0223704108d8c4074344a44a003e6846b13b1b518494, 0xbc0002f0570182363100997b356708310c68c2478394660c40046d923249268670c60000403c0a01206001a11b1882f0579c208004cd597a0300144d022370412508d68c23683a92412d26a3745e5e0f126994c90d25cfd, 0x749355b04b4962086e1783c53dd22475478050ed1707f60c40000c11a044010821b91342b8310bc942684c28d62751846d0040001880c11a17915c8f9212391c0670bc000188110043704100c11b1b648c9213a19e68252, 0xbbc7786684e08cfcc6b95908c000068210360780304458f61066dca65613000002018236310098db2464904c46e0c5178571ac94132461062002684c20741542b8000100f02804818006846c6d00518808cde94c94921cd0, 0x4430457ba70620000300b03c140068c01f22403e83306c5c827860710138000080901402983c0980340f0060841187c8900fa9f97c1721ce33a87bf3bc2714d98a07e2a70f91423d90a4230000420f02201b01a14eb85b0, 0x8d723c6b57052c5ac340a408c0000100c11b188048318d6359282964c9184188000100f02405000c0840680b00403046c6202202418a389bb29d4b1d52d699022c61ae02092849091c710b12379bc8bd16c949b2118275b0, 0x9a015c2e4dd9888e126c919253fe80a350040002405052c5ac340a40b800023031018046b80d49208dc2b80009014023002018236310110123594b16b4c829230c7208a171365700848e06d04e0001202800211b18808809, 0x133768088710d2940101149aac8c496639a1d5fccb2486044000530901401e00803430004cdd94a00958c98019190e68d90ea8f13a48b964b843fa4c7f29252ec99022000b19669a4030000090222363100c0040c42304e, 0xe627c150620933f0410dc4aa2f4638585b62742300009814c240500780200d0c001337652802a02218438114a444158c98019190e683147922d70a440fefe673a590220003a8821b8364188000a6130280480780200d0c0, 0x969702b8570009b136cc30ae0001509f0741cc2329eae0298274fc49b4005c2740860e8000500900f0040dc2c47114f5704aa3b67b25a49b29c409509293866f92f48ea65165073aa5ad244974bb1a8b31cd7e213800048, 0x9e218c0026e4653023a25d4e313e742400c60014b2994560a926d0046c10d641be8e93012025d89e1880002a9628d9641be8992163a4c04a49552ecf99fb30d38a734cb3aa788520c0001252ad4da92d2e4970bc001592b1, 0x4a42a4338004b492534c940c000122a5693417c0004b0aa16c2ba965332542f0600c49542fd044d6178004889188ec3100052ca65504950548ac30247a08954314f90c6180004b49fa18e61a5d9808b22fa5f4e33b829241, 0x9d4234000434a4236260730000aa5285f89b2546e5044d21826d4e146c19d2ec9d49618839a2b9ba10d2908d92819c002724813284680090ab203980089a8d86e49a4992752e0679291825fa72483322772604e729833800, 0x9bb3e67ec714c73aa7727113e0002585e0552955b0674aa17e26c951b820925a4c0c52692e873a0136926a2e4d33767ccfd8e298e754ee4e22400002a46c1ce6ecf99fa236654634e4b2238a2b4d3384398004e6b8538a3c, 0x56c92e4e85700016e52ab60be16c0004b05417a52ab61043724ac4d0be19d2a89093a9752e06213e8d850c600871c45485e0009ca640a14a49d27727394c981314bf1420027ccfd4a2236264ee482284005009b493517269, 0x2128f14b2999e2b848b8151f3778339a7338689e58150001e8c78670000aa7ccfd0be3a252cb40aa2354b2999dd1d12f57646f1d96b85f0013f67c84b56c2086e49589a2342aa368e91811aa519112743985f0009702bca5, 0xc09324d25d0e732a3aa734e93f4300004e51851b49d4ba284300004aa1828205f00012c150154ab4112d46046d1355b24794b2502aa6b52c0540001b00c0340f02109625c1505f08694a3ac6046d13630ab61d12962e055, 0x52ca648b89c07b7797c0fca1ec08fc1fe3e0f5c0a800096ad86e49589a1542f89f0c00001505b0bc0553946146d23eb82d70c12942aa965328aebb45c478aa63f8150001781505b02a9ca30a3691f5c025ab61b92542a85f, 0x9bf400512308d20f4002b153d5c06ca5b8e4a7c560d80549713cca090e92d1d99307b4011c2504e51801e80092124ab82334892d01e80007412c0aa5b0740000d80d00c0784b82a0bc16c2b815a00934300e894b2d02a909, 0x101202800b562734b302a4b63605603d063294740d99309994c9d52d61b45b8bb7520f40004856296c560d80540f459ca50922086c8dc07a00158a5b054a7d4f5701b32611583d9148ee43a569369165299346499d19cd6, 0x121119cf64a6344398000101200f00b00c0840d84401a0f0280f9b60336ef016a180eec48bcb94a8d915a902e23c3f306b5e4cd4e8a052439ce19f17e2f6c64067000120280080781b94ca9654029cae1b97461780003c, 0x100f024050036ac4b31cd94a2ddd485e0dca66c48bc690269f32961f36c066dde02d4301ddca546c8ad481711e1f9835af266a74500250f0c7e2819345723d1c230a013ea58c02240534338739769990c24889342503867, 0x74ac4b31cd16e1b94b29922e69ec48bc1f36c066dcab5f77991133618d29a403d752269f32170bc19c740909f899a7b4842a01780000d0420f02081b3384241282a5a3400ef1ac7d0f30650900001040302101a1100f00b, 0x9f52c43d3b04b0ab52ca489401780000601a0840f0500901b94ca964cc3e6d48ba1721e9d525e2e00503d0000f4efc3d0000101202800b0dca654b2a0360570543a30ce0000300d0881041081b0160201e0480a0078154a5, 0x461400901aa78e225cf0b9754768ebae20ce0000d81e0881040302101a02c1e0480a0020154a5074ac4b31cd16e1b94ca961f36a6ef01711e10012d891796c066dca0f00f42f0678e63a0e780f8a064d1587391e7411c230, 0xcea80ac1b9150e8c2f00003c1400300d0881200d82108202c1e0081f36a58f82a94aac4b31cd16e1b94b025290a648b9a7b60336ef016a180eec48bcb94a8d9101711e1f9830406560601ec731d059c07c503268ae47a38, 0x84c528090000a01200583c0100340301e0429f8738360d633af08a0060b34c8364094e3db086c0940012c2ad490966500780001200403c0a0a810715c3721dc338000a01200403c0160aa5283a562734b30b70dca594c85e, 0x288d680800003ceee1e09a0d8000220480a00181080d0160781e0080552c67d5000456c03ea7e1ce0d8358cebc2280182cd26a0cc192a707ccf96597950c239a4828a1eb72528701622d041c1c4382682501277a73e1ebe7, 0x94a1793f0220660d83586d1ce339a49915b8b1ed82cb2f2a594cde1050a18d391714143c4729c0640c153b3e5b00f90d88c4f619e398e801f140c9a2b0e723d1c230a013ea589203541e00906c3a60426bb6e052145e3885, 0x1401444729c0640c153b3e5b086c7f08c55c415b810f05139271a6a45e3fdba8650500002800d08802d65aa42d4165ad4011360a00047301e8c00ece10240000583c00c1402404401a06c108410100781d03d562734b302a, 0x29680554812000d0988155bc0144001aa24081014829000424ce1f078a0a4000410160f01080803c0182804808806c06810074ac43a8dc492208ce1092cc9f81103306c1ac738ce58f6c0278475965e6f09e30fadad432e5, 0x9f5400082b10ea2086e19c212734b32499f922c901aa0e68ce4781208b368140f9b122f00c5a9b60096ef01663e336e532202e0ee86029b5ea8d9593311ea49a1b0c080310288fa330ab8f6bc57827d0628918526f615bec, 0x100f00803a5621d46e03d39a598155009f40483dcfc02c926518ea52c1b437012001368754dd02c000155000200e9588751b82081ec7302528c490ea08b374090000160180f021088120068410360f0040500740f63982a, 0x53e05c00010074ac43a8dc1040f40ba444934180b8000060e9588124a00403a8dc07a0aa7e07b9aaa811b4604829ca76aa902e0001d2b1024940080751b82081e86f52ca640180f5408da3044c4829ca76aa900600024050, 0x9da00c00236470a7c0c0000060a807cdd074ac4092500201d46e08207b1cc494f648922d1c460898905392a902e00001810074ac43a8dc1040f4150178e603e70cd51253f12226ba0c03c0003a562049280179291311b230, 0x4a003c0923803119245a3c4891be7b57b5ae1f2bd5780240027e244a0c9264a26b9ba1b54b012001182262414e422e7a4f39da1a924d0601e0000803a5621d46e08207a0a80925000603e6e8170f73d9220188c11312088b, 0x97c8bc080000160181e008042078068500901101503a562598e683d0201d4410dc0062dd3f0220661ac738ce5b8b1ef08981400c953b3e0254027d0889f80592486d946a587500300002c1d2b10062dc080751b82081e82a, 0x564ac4048cf0b6ad82585792b2302f8170001d41889494922d1707f92892409000013376528024a4ac64c46e8c80c51e274916b843fc744b2044000099ba8e25280246e04401ab20622512848b3129103fc849ec9243e494, 0x491168055b00442dc5f3aa0140000300b03c0202983c0a01202200d39b1307ca7e0660d8738ce09f785b28a00140c953b3e07c86c1ac3801400004cdd94a0091c0109248d808812562ac9268171b8ada45cf64aa04000002, 0x553336322352049de3d011000042478099bb29405011467405288640140000d8410a61202803c0100181080d01723c04ca500518226274552908ed170196372709093381f2808644e66264047411465c5325c562032449cd, 0x1e0280003c0a01202984c0100686001091e0266eca500402808c604e8aa5211da2e032c6e4e10f93fe80a354e71a52e963394fe40500001404247ad7013376528024a4ac64c0319129608da5998a9aa70d760f88f27fd01, 0x48604000053098120280080783000d5019640e043087486570dcbef0200002803c09014c26008180068014604e831954a9f53c908ed170205134b31cd7f297634a3b2b46ddf780f0000265280202002801ab20ea0c44a250, 0x133765280a01e8e14f84918c3711e2741a00280000a0133765280201e94958c980ea9400823b590b5c0881218d3341c251a0203c000094789d2bb0d09aa0e0090004869de5947a4e6044000024a4ac52807502094631c4f, 0x22000240020ea12558a9f8c29491c04347f1300800000402639831562ac80aa4d56c16c258579ff404410dc94817c46c749dc8dd3a47d01e000240099bb2940100aae010841075484ac630aa956c1253a0d508602800048, 0x246e4ae0101b800804a5202a05e76c750622b11c2b22f078853057590fc00c0004889245850602e002264940308ba5201500003c080dc0040241c44d0633b67b2440240002400994b3740500f4e93c51e0dc93012421a9f, 0x4a48e021c4c47e03c0000994b3740500f0200444100a00014c240500780200d0c00132966e80a01e0406e002022048ae1b9030ac40646439a0c51c4ed48805c3f8b28989611991b590965f6811000120280080783000d00f, 0xae054270cdf03aa64b40a496803c000020120294b071562ac82a80f8e604253cfc08a956b8484014000052960041c5592b10aa03e39a6455202526a749ec10d2ac8b0200000100a52c1c5592b10b0a7d4f44d8c35c0534a7, 0x1f3ee7e25b0b615c0801156c20a26ca413a2342ace19dc8b81ca638fa03c0000a0132947405513aa64088009672d0690100000080180a0129540784b4b616e8226b4b525124a4796603c00053090954050091031ce424f6, 0x140252207f9093d9359509c2074080000383a03a8180000280100901e1095901002405d2207f9093d935a5a2a12f0078000040265a09402e000012b2084024188d9968048000020133f05625b0200000500201200e81d02, 0x4668ae6a81d0380000101801e02804a440ff2127b26b2a00727081c0001040d8210e2a594c9a722eb440e0000040244a4a50e2a640845c02e0000780a47123d1581000000807ab102e0606c81001e0023980201eac40b810, 0x120600845c1b8ad8088009aaa642a8180000080bab101eac92680a0120602581149420a4a89d0ab3540880000405d5880f56493404c7319e0426aca103a0600000203005c6c81c02e0023980203003c0500903922d1c48f, 0xa0d3852d2db928a7d4f249022138088009ed2d11981100003c010091873da6aa9f5321c5594614aa9927e4ed0869d00800000402407817562ac9268118e73d92ac8b0860413a4d5532aa53200f0000440101756203d5924d, 0x16e9f8110e719cb9ef0d0f052a9d9f21b1100400000f014008048100221095901794b3844a0750393f12903802a0963aa41478340080004608ce330250000280126b0fe070002990e205c0001001e0280100949b3f12a881, 0x562030e681116e2a1d18150000181e0080a60342804808803c050024fc0cc738cebc2280192a767c19c088000160180683c0100686001e04206c208500901102984c004024082b10187340bca59c33544a0751040727e093, 0x8ea9793a0d0020002b818395b5d526801aef3f2bca55008094000480040455901501e029500491043704e81c0001402403c01002c0780a5406e4ae0022cc734088b7150e8c088000a61202803c01002c0780a5406e4ae002, 0x9aa0c558ab249a0440001102003c010095b605c1c2b15640600a80002003c05002012a800a8110382c1292b20b615e5282416618a4a44c4600440000f0140080481054005408ab20392941289d9689492682416513059a38, 0xa00024048001a20a804800012028078100220095001c1602ba528b3004000080110240080c29902e155588020000400881201e0280100994b38418ab156c2086e44d02a2b80c0004889ac5850602a000080020120440aca5, 0x13b3aa36a5e4613be51a410220000129601499807c4e5543701fd044d692651810000a805800f0000292d8711583614b266014000012b15640b02d85709615401d000c0a5a4aa4d9632d28124713b410742660c602800002, 0x182980d0881200403c0a00294b010158046272a02b86e45527e06639c675e11400c953b3e41c2b4080000041040d8210202b14b11734e02817a4aa002086e03f5a2045500ae0220000108205f400a80dc8c519e47856, 0x5542086e1508cf23c4ea308da03c000020901040d82122e69c05019a012595000f092998410dc15cb44078000040280826c15836133072a00046274620b8992b8080028176be57d13c9151ece901400001500462bfc5f811, 0xc00480000200c0340d0c00a60781081b082110240080781400501992d40007cdd98893408042070570dc8491b8324560614fc088738ce5cf7868782954ecf9070ad01e0012684204cb686e010000008050199b54024b00f, 0x1e04a5282a0580b868a5b158360119ad0309983b00a00006c2080b00c034108480a014c0f008078110d512039a59ab80421d0a783d95c3722dd3f0221ce3396e3d0bc2260c83e06016dd0701800000818ab15640b02d857, 0x4d8ac55904b01e0000d841042028090de0540b0170d102e96c6cce1158360119ad01f1700fa3391e03c0001b0820840580609014029808078110d512039a5983d8b74fc39c673d0bc2641805b7436210078000421040d80a, 0x53e05c002630413300c0008c51b4102308e205c000480a00201e00203336a804969bb311268420200e0ae1b90928b86e0c90562b030c5e5905e0f12694782ae38a4b4f29867c4ea9e89c5314a60240000501201f2954c817, 0xa014c6001e00c0364ba7e0440cc1b0e719d6c02d04f5977843eb876d22809f8545380c1e1cc75b07e40e000078020240500165c0ed1e22f03085f3ac0300000150049a0554fa9e14c0540001515c054000170311c517230, 0x4969e6534f846a0700001b0820201e0481800680100601a084282690411c51822e9248be48a4a1b8208ce10901e05cd10973c45e154c753b45c02fa7948afed21a7794c8d657018044072d816a0fa0700000b07802010848, 0x380000100a5323605650001f1386f2ff4892d00b80001e02a70cbd0240705604b4d605c090000100f0280481800680100f02402a5eca59c25e0f126949405c410dc02b1881047145c8c248c9245e0711e0145c2768b83fb, 0x15836025cc44d605c0f8170001200fc6299812531a9f8e28c00f80009090954c724c612638c6d46007c000821b89100b8000901400780a0249b0b58ac1b005c52244ae02080e48f8c4aa23922e9be99d2fce902400118a9e, 0x989375268120011880f81502a002662634793c40f8000140494cca502e9286e082030aa40a23c0300000303c01014c06850090110f11783b45c00c27e06639c675e11400c953b3e452889f4818000028078125332f652ce1, 0x39a1ec5ba7e06639c675e11400c953b3e4362100780001e0a8688744c69be78812000008055009f43a935ced4c69be7880f000028078120540380c8741a2a657f80a0000080780aa000494cce194b2f40ba4a1043700c015, 0x2c0303c0100842981e01a140240440706e4ae0580ec0642102c2cc7343d8b74fc088198e719cb72f0898140f80192a767c8380900001402c0303c01014c068500901123980f0541d0688380253b535d0616606416166, 0x8e60e02c01294a124410dc02e3266601200005c0c01700006158ab249a0600000b0f62dc0c00000c0340d0c00a60781081b0821101e0080901401c1b92b89f8110e719cb9ef0d0f052a9d9f07941c05c000090540483a015, 0x14cac40b8009f53f00b2499463a94b0710400001507403e000054ed01f3300b87203205c0000a00403e39cfa02c9694b0589929a530c7202e000050480131cc0a8120709bc2c4f194a124410dc02f31834812000028244ed, 0x280147301e0567d0129f929c0b8160409254b0589620440e29fae0b5c16a4447853c0180f0000280147301e0567d4a702e05a6e0580389a6395704c28f2788200000280100f8e729c0b81f02c0814b0585640714fd70, 0x1b8124120000040280481c0251cc07cda070b6c104fa946259249831013b400a6f04600004d702a00800000201414c2405001f36a7d4a38e73f124ca796837024a9f53ca801ba991480700001a180ae00b80003430172811, 0x140d601909554ecf83b8050001402403c0100240100a8e603e6d01c070b6cdc95c5fe04a7d4a300a14a768264b40943c0050001202984c010068604d099c624b19ca7db25d19026000ac6660250000280184693e00c00048, 0x67c19c018000040280480604206860053016034088170881200403c0a003e6d473038bfc090385b60822f0529da090dc95c9f528e4f8258c8060061cd0f61e002a7e0440ccc4c6649039c675b00cc11df6aadbc21f45a976, 0x77a010000090040280e0128e603e6d0385b60817f9831000042e8520093b4598010000080500900c0f00405301a1402404403804a3980f9b40e16d8205ff3e8120038bc14a768054b53400c2b24fc0cc738cebc2280192a7, 0x821401e0060160240881b0420340b8530901300400a03c00800c7301f3680e0385b604a51cfa5fe08c01ca448eab4a60243549364fca004a0600625d4b27343d8220660da5f8b11322d8c8adcb60238b41d37cc1284d013, 0x8bc8fd2680793f280b31cd0f61e00c25d1622d04c8220660da5f84a322b72d808e2d074c09be677a268008000a01201e0080120080547301f3680e0385b604a7d4a35fe08c01ca42986e4ae0b39cc1480200504c96802000, 0x891cc0081503e03e708190300b13f0331ce33af08a0064a9d9f06700600020850078024088060160280d82101a05c298480980200101e01f28e39cfa9b4070d5038024bfd6d82004609001ca448e530008049da9be734f1, 0x93f36d2a0010001200100a0120180581e042034600508e60040f83801f28d37cf1482090ae0150545517fadb2f9290104798bd2352010e8bb27c0c0220660dad80475961343eb802c00100000a0120181e0080a603428048, 0x16eea8028000a6130048480a00201e044002734b308710d6dd1121b7ce010000090020e063003000008048480151cc07ca30020a80f81507000caa2ff5b6010be4a40413b4248b3a0d2064294c49313d2ba598cb2fc8726e, 0x94898d1fca300a0000480103e015378140580100380000207d5480301c0b002005000034600440a6140240210100f00300400a9f8110341ce33ad85e10fa2819f5a30080002984c01212028008078004059cd2cc21c430be, 0x91e075790060000040480300c9bc0a0030000240300b03c084298c001a110040480021401e0382b86e451a7e0440d8738ceb60b2ef087d14054ad1b3d67c838528060000040480205407c02a6f02801c0c80e0e4bfc1c0d0, 0x1401800a9952c0813346f908149500c600e000018020140140b00600000c0280a9f80100000300800c0000600e0100200001201158ab249a01000001012aa40a26f00e0000084103608404c4e5b4040410dc8da09d19896, 0x8038054d20080000400e0091700300000c014a300400004003009148020000115c00200000601002a490060000280a0053e802800006018038010d002000005006020030079682900180000e140030482d602000004]
private def c_0_5 : List Nat := [0xc010018e40040000700201932001]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5
private theorem chk_0 : checkSymLeaf 480904 187040 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 2009 109 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 187040 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
