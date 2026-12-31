import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[1,0,2,3,4,6,5],[1,0,3,2,4,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 1624864) = true := by decide
private def ptags_0 : List Nat := [0x630630004b0630001b0630007a14b, 0x65063000350630004d0630002d063, 0x780630005c0630003c06300069063, 0x1c01b18b1002d18b1404e08b0007e663, 0xc02d28b0c02728b0c01728b1c04b18b, 0x1800f38b1001b38b1c02d28b1401728b, 0x1401748b1804e38b1802d38b1801b38b, 0x4947101404e48b1402d48b1401b48b, 0x516710004d671000496710005d4710, 0x5d871000518710004d871000498710, 0x5da7100051a710004da7100049a710, 0x5dc7100051c710004dc7100049c710, 0x520710004e0710004a07100049e710, 0x526710005a4710005e2710005e0710, 0x5ea710005aa7100056871000566710, 0x496810005d481000494810005ec710, 0x4d8810004988100059681000516810, 0x59a8100049a810005d881000598810, 0x59c810004dc8100049c810005da810, 0x5208100059e8100049e810005dc810, 0x5a4810005e2810005e0810005a0810, 0x5aa810005688100056681000526810, 0x5549100051491000494910005ec810, 0x5569100051691000496910005d4910, 0x558910004d89100049891000596910, 0x55c9100049c9100055a91000598910, 0x560910004e0910004a09100059c910, 0x56691000526910005a4910005e2910, 0x49aa10005ec910005aa91000568910, 0x49ea10005daa100055aa100051aa10, 0x5a4a10005dea100055ea100051ea10, 0x49cb10005aaa1000568a1000526a10, 0x4e0b10004a0b100055cb10004dcb10, 0x5e0b10005a0b1000560b1000520b10, 0x568b1000566b1000526b10005a4b10, 0x4dec100049ec10005ecb10005aab10, 0x4a0c10005dec100059ec100055ec10, 0x5a4c10005e0c1000560c10004e0c10, 0x5aac1000568c1000566c1000526c10, 0x51cd10004dcd100049cd10005ecc10, 0x4a0d10005dcd100059cd100055cd10, 0x5a4d10005e0d10005a0d10004e0d10, 0x5aad1000568d1000566d1000526d10, 0x51ee10004dee100049ee10005ecd10, 0x526e10005a4e100059ee100055ee10, 0x5ece10005aae1000568e1000566e10, 0x5ecf10005aaf1000526f10005a4f10, 0x5690100056701000527010005a5010, 0x5ed51000569310005ed010005ab010, 0x49661800456618005d461800494618, 0x4d86180049861800458618005d6618, 0x49a6180045a618005d861800518618, 0x49c6180045c618005da6180051a618, 0x49e618005dc6180051c618004dc618, 0x4e0618004a0618005de618004de618, 0x5a4618005e2618005e061800520618, 0x5aa618005686180056661800526618, 0x51481800494818005ec618005ea618, 0x49681800456818005d481800554818, 0x498818005968180055681800516818, 0x45a8180059881800558818004d8818, 0x55c8180045c8180055a8180049a818, 0x5a0818005608180045e8180059c818, 0x56681800526818005a4818005e2818, 0x5ec818005ea818005aa81800568818, 0x49691800456918005d491800494918, 0x49891800458918005d691800596918, 0x45a918005d891800598918004d8918, 0x49c9180045c918005da9180059a918, 0x5dc9180059c9180051c918004dc918, 0x5a0918004a0918005de9180059e918, 0x526918005a4918005e2918005e0918, 0x5ea918005aa9180056891800566918, 0x5daa180051aa180049aa18005ec918, 0x5a4a18005dea180051ea180049ea18, 0x5eca18005aaa1800568a1800526a18, 0x55cb180051cb180049cb180045cb18, 0x4a0b1800460b18005dcb180059cb18, 0x5a0b1800560b1800520b18004e0b18, 0x568b1800566b1800526b18005a4b18, 0x4dec180049ec18005ecb18005aab18, 0x4a0c1800460c18005dec180059ec18, 0x5e0c18005a0c1800560c18004e0c18, 0x568c1800566c1800526c18005a4c18, 0x49cd180045cd18005ecc18005aac18, 0x5dcd180059cd180055cd18004dcd18, 0x5a0d1800520d18004a0d1800460d18, 0x566d1800526d18005a4d18005e0d18, 0x49ee18005ecd18005aad1800568d18, 0x526e18005a4e18005dee180059ee18, 0x5ece18005aae1800568e1800566e18, 0x5a5018005ecf1800526f18005a4f18, 0x5ed018005ab0180056701800527018, 0x49452000454520005ed51800569318, 0x45a520004985200045852000456520, 0x45e5200049c5200045c5200049a520, 0x4a052000460520004de5200049e520, 0x56652000526520005a4520005e2520, 0x5ec520005ea520005aa52000568520, 0x456720005547200049472000454720, 0x498720004587200055672000496720, 0x55a7200049a7200045a72000558720, 0x45e7200055c7200049c7200045c720, 0x560720004a0720004607200049e720, 0x56672000526720005a4720005e2720, 0x5ec720005ea720005aa72000568720, 0x514920004d49200049492000454920, 0x518920004989200045892000456920, 0x4da9200049a9200045a92000598920, 0x45e9200049c9200045c9200059a920, 0x5e2920005a092000460920004de920, 0x5689200056692000526920005a4920, 0x49aa200045aa20005ec920005aa920, 0x51ea200049ea200045ea200051aa20, 0x45cb20005aaa2000568a20005a4a20, 0x59cb200051cb20004dcb200049cb20, 0x5e2b2000560b20004a0b2000460b20, 0x5aab2000568b2000566b20005a4b20, 0x460c200051ec200049ec200045ec20, 0x5e2c2000560c20004e0c20004a0c20, 0x5aac2000568c2000566c20005a4c20, 0x59cd20004dcd200049cd200045cd20, 0x5a4d20005e2d20004a0d2000460d20, 0x45ee20005aad2000568d2000566d20, 0x568e2000566e20005a4e200049ee20, 0x566f20005a4f20005e2f20005aae20, 0x5ab02000527020005a5020005aaf20, 0x49462800454628005ed52000569320, 0x556628004966280045662800554628, 0x45a628005586280049862800458628, 0x49c6280045c6280055a6280049a628, 0x4606280049e6280045e6280055c628, 0x5a4628005e262800560628004a0628, 0x5aa628005686280056662800526628, 0x49482800454828005ec628005ea628, 0x5968280045682800514828004d4828, 0x518828004d88280049882800458828, 0x4da8280049a8280045a82800598828, 0x4dc8280049c8280045c8280059a828, 0x4608280045e8280059c8280051c828, 0x5a4828005e2828005a0828004e0828, 0x5aa828005688280056682800526828, 0x49aa280045aa28005ec828005ea828, 0x49ea280045ea280051aa28004daa28, 0x45cb28005aaa2800568a28005a4a28, 0x55cb280051cb28004dcb280049cb28, 0x4e0b28004a0b2800460b280059cb28, 0x568b2800566b28005a4b28005a0b28, 0x4dec280049ec280045ec28005aab28, 0x5a4c2800560c28004a0c2800460c28, 0x45cd28005aac2800568c2800566c28, 0x4a0d2800460d28004dcd280049cd28, 0x566d28005a4d28005a0d28004e0d28, 0x49ee280045ee28005aad2800568d28, 0x568e2800566e2800526e28005a4e28, 0x5aaf2800566f28005a4f28005aae28, 0x5690280056702800527028005a5028, 0x354730005ed52800569328005ab028, 0x514730004d47300049473000454730, 0x498730004587300049673000456730, 0x49a7300045a73000518730004d8730, 0x4607300045e7300049c7300045c730, 0x526730005a4730005e2730004a0730, 0x5ea730005aa7300056873000566730, 0x4daa300049aa300045aa30005ec730, 0x45ea30005daa300055aa300051aa30, 0x5eaa3000568a30005e2a300049ea30, 0x51cb30004dcb300049cb300045cb30, 0x560b30004a0b3000460b300055cb30, 0x5eab3000568b3000566b30005e2b30, 0x51ec30004dec300049ec300045ec30, 0x4e0c30004a0c3000460c30005dec30, 0x568c3000566c3000526c30005e2c30, 0x4dcd300049cd300045cd30005eac30, 0x4e0d30004a0d3000460d300055cd30, 0x566d3000526d30005e2d3000560d30, 0x49ee300045ee30005ead3000568d30, 0x5eae3000568e30005e2e30004dee30, 0x5e3030005eaf3000566f30005e2f30, 0x5ed530005693300056903000567030, 0x51aa38004daa380049aa380045aa38, 0x49ea380045ea38005daa380055aa38, 0x5eaa3800568a38005e2a38005dea38, 0x51cb38004dcb380049cb380045cb38, 0x5e2b38004a0b3800460b380055cb38, 0x45ec38005eab3800568b3800566b38, 0x460c38005dec380051ec380049ec38, 0x5e0c3800520c38004e0c38004a0c38, 0x5eac3800568c3800566c38005e2c38, 0x5dcd380055cd380049cd380045cd38, 0x5e2d3800560d38004a0d3800460d38, 0x45ee38005ead3800568d3800566d38, 0x566e38005e2e38005dee380049ee38, 0x5e3038005e2f38005eae3800568e38, 0x45aa40005ed53800569338005eb038, 0x59aa400055aa400051aa400049aa40, 0x4dea400049ea400045ea40005daa40, 0x5dea400059ea400055ea400051ea40, 0x5eaa4000568a4000526a40005e2a40, 0x51cb40004dcb400045cb40005eca40, 0x4e0b4000460b400059cb400055cb40, 0x566b4000526b40005e2b40005a0b40, 0x45ec40005ecb40005eab4000568b40, 0x55ec400051ec40004dec400049ec40, 0x4a0c4000460c40005dec400059ec40, 0x5e0c40005a0c4000560c40004e0c40, 0x5eac4000566c4000526c40005e2c40, 0x4dcd400049cd400045cd40005ecc40, 0x560d4000460d40005dcd400055cd40, 0x568d4000566d4000526d40005e2d40, 0x55ee400045ee40005ecd40005ead40, 0x526e40005e2e40005dee400059ee40, 0x5ece40005eae4000568e4000566e40, 0x5ecf4000566f4000526f40005e2f40, 0x569340005ed04000527040005e3040, 0x51aa48004daa480045aa48005ed540, 0x49ea480045ea48005daa480055aa48, 0x526a48005e2a48005dea48004dea48, 0x45cb48005eca48005eaa4800568a48, 0x5a0b4800520b4800460b480055cb48, 0x5eab4800568b4800566b48005e2b48, 0x55ec480049ec480045ec48005ecb48, 0x4e0c4800460c48005dec480059ec48, 0x526c48005e2c48005a0c4800560c48, 0x5ecc48005eac4800568c4800566c48, 0x560d4800460d480055cd480045cd48, 0x568d4800566d4800526d48005e2d48, 0x49ee480045ee48005ecd48005ead48, 0x5ece48005eae4800526e48005e2e48, 0x5e3048005eaf4800526f48005e2f48, 0x569348005ed0480056904800527048, 0x526d50005a4d50005e2d50005ed548, 0x5ecd50005ead50005aad5000568d50, 0x568f5000526f50005a4f50005e2f50, 0x569350005ecf50005eaf50005aaf50, 0x526e58005a4e58005e2e58005ed550, 0x5eae58005aae5800568e5800566e58, 0x527058005a5058005e3058005ece58, 0x5eb058005ab0580056905800567058, 0x5e2f60005ed55800569358005ed058, 0x568f6000566f6000526f60005a4f60, 0x5e3060005ecf60005eaf60005aaf60, 0x5690600056706000527060005a5060, 0x569360005ed060005eb060005ab060, 0x526e68005a4e68005e2e68005ed560, 0x5eae68005aae6800568e6800566e68, 0x527068005a5068005e3068005ece68, 0x5eb068005ab0680056906800567068, 0x5e2f70005ed56800569368005ed068, 0x568f7000566f7000526f70005a4f70, 0x569370005ecf70005eaf70005aaf70, 0x569380005ed57800569378005ed570, 0xa1062010990620108906201005ed580, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010a14620109946201, 0xac462010a44620109c462010b946201, 0x99882010bd062010bcc62010b446201, 0xb9882010b1882010a9882010a188201, 0xa44a20109c4a2010bd082010bcc8201, 0xbd0a2010bcca2010b44a2010ac4a201, 0xb44c2010ac4c2010a44c20109c4c201, 0xb4e22010aca22010a4a220109ca2201, 0xac883010a48830109c883010b522201, 0xb5083010bcc83010b4c83010bc88301, 0xa1ca301099ca301091ca3010bd08301, 0xac8a3010b9ca3010b1ca3010a9ca301, 0xb50a3010bcca3010b4ca3010bc8a301, 0x9c8e3010b44e3010ac4e3010bd0a301, 0xb4ce3010bc8e3010ac8e3010a48e301, 0x9ca23010bd0e3010b50e3010bcce301, 0xb5223010b4e23010aca23010a4a2301, 0xa20c40109a0c4010bd243010bce4301, 0xbc8c4010ba0c4010b20c4010aa0c401, 0xbd0c4010b50c4010bccc4010b4cc401, 0xb5104010bcd04010b4d04010ac90401, 0x924e5010bd244010bce44010bd10401, 0xb24e5010aa4e5010a24e50109a4e501, 0xac8e5010b44e5010ac4e5010ba4e501, 0xbd0e5010b50e5010bcce5010b4ce501, 0xbc925010ac925010b4525010ac52501, 0xbd125010b5125010bcd25010b4d2501, 0xb4e25010aca25010a4a250109ca2501, 0x92506010bd245010bce45010b522501, 0xb2506010aa506010a25060109a50601, 0xb4506010ac506010a4506010ba50601, 0xbcd06010b4d06010bc906010ac90601, 0xb4526010ac526010bd106010b510601, 0xbcd26010b4d26010bc926010ac92601, 0xa4a260109ca26010bd126010b512601, 0xbce46010b5226010b4e26010aca2601, 0xa25070109a50701092507010bd24601, 0xb4507010ba507010b2507010aa50701, 0xb5107010b4d07010bc907010ac90701, 0xbc927010ac927010a49270109c92701, 0xbd127010b5127010bcd27010b4d2701, 0xb4e27010aca27010a4a270109ca2701, 0xb4528010bd247010bce47010b522701, 0xbc928010ac928010a49280109c92801, 0xbd128010b5128010bcd28010b4d2801, 0xb4e28010aca28010a4a280109ca2801, 0x9ca29010bd248010bce48010b522801, 0xb5229010b4e29010aca29010a4a2901, 0x628831105a883110bd249010bce4901, 0x6ac8311062c83110828831107288311, 0x7b483110730831106b0831107ac8311, 0x628a31105a8a311083c831108388311, 0x6aca311062ca3110828a3110728a311, 0x7b4a3110730a31106b0a31107aca311, 0x839431108b1431108ad4311083ca311, 0x7b5631106b1631108c1431108b94311, 0x628c41105a8c41108bd631108b56311, 0x6acc411062cc4110828c4110728c411, 0x838c4110730c41106b0c41107acc411, 0xbad441109ad4411062d4411083cc411, 0xbb94411083944110bb1441107314411, 0x7b564110bb1641106b164110bc14411, 0xbb984110bb584110bbd64110bb56411, 0xaad4511062d45110bc1e4110bc1c411, 0xab14511073145110bad45110b2d4511, 0xb3945110ab94511083945110bb14511, 0xbc145110b4145110ac145110bb94511, 0xb3165110ab1651106b165110bd14511, 0xb3565110ab5651107b565110bb16511, 0xbbd65110b3d65110abd65110bb56511, 0xab985110bb585110b3585110ab58511, 0xb3da5110abda5110bb985110b398511, 0xac1e5110bc1c5110b41c5110ac1c511, 0x9ad4611062d46110bc1e5110b41e511, 0xa31461109b14611073146110aad4611, 0xab94611083946110b3146110ab14611, 0xb4146110ac1461109c146110b394611, 0xab166110a31661109b1661106b16611, 0xb3566110ab5661109b566110b316611, 0xa35861109b586110b3d66110abd6611, 0xa39861109b986110b3586110ab58611, 0xb3da6110abda6110b3986110ab98611, 0xac1e6110a41e6110b41c6110ac1c611, 0xb2d44190aad4419062d44190b41e611, 0xb3144190ab14419073144190bad4419, 0xb3944190ab94419083944190bb14419, 0xbc144190b4144190ac144190bb94419, 0xbb164190b3164190ab1641906b16419, 0xbb564190b3564190ab5641907b56419, 0xab584190bbd64190b3d64190abd6419, 0xb3984190ab984190bb584190b358419, 0xbbda4190b3da4190abda4190bb98419, 0xac1e4190bc1c4190b41c4190ac1c419, 0x628e51905a8e5190bc1e4190b41e419, 0x6ace519062ce5190828e5190728e519, 0x7b4e5190730e51906b0e51907ace519, 0x9ad4519062d4519083ce5190838e519, 0x83945190bb14519073145190bad4519, 0x6b165190bc1451909c145190bb94519, 0xbb565190a35651907b565190bb16519, 0xbbda5190bb985190a3985190bbd6519, 0x9ad4719062d47190bc1e5190bc1c519, 0x9b14719073147190b2d47190aad4719, 0x9b94719083947190b3147190ab14719, 0xb4147190ac147190b3947190ab94719, 0xab167190a31671909b1671906b16719, 0xb3567190ab5671909b5671907b56719, 0xab587190a3587190b3d67190abd6719, 0xab987190a39871909b987190b358719, 0xa41e7190b41c7190b3da7190abda719, 0x629062105a906210b41e7190ac1e719, 0x6ad0621062d06210829062107290621, 0x7b506210731062106b1062107ad0621, 0xb2d4621062d4621083d062108390621, 0xbb146210b314621073146210bad4621, 0xb4146210bb946210b39462108394621, 0xbb166210b31662106b166210bc14621, 0xb3d66210bb566210b35662107b56621, 0xb3986210bb586210b3586210bbd6621, 0xb41c6210bbda6210b3da6210bb98621, 0x62d48210bc1e6210b41e6210bc1c621, 0x73148210bad48210aad482109ad4821, 0x83948210bb148210ab1482109b14821, 0xac148210bb948210ab9482109b94821, 0xab168210a31682109b1682106b16821, 0xa35682109b5682107b568210bb16821, 0xbbd68210abd68210bb568210ab56821, 0x9b988210bb588210ab588210a358821, 0xabda8210bb988210ab988210a398821, 0xbc1c8210ac1c8210a41c8210bbda821, 0x5a927290bc1e8210ac1e8210a41e821, 0x62d2729082927290729272906292729, 0x731272906b1272907ad272906ad2729, 0x62d4729083d27290839272907b52729, 0xb314729073147290bad47290b2d4729, 0xbb947290b394729083947290bb14729, 0xb31672906b167290bc147290b414729, 0xbb567290b35672907b567290bb16729, 0xbb587290b3587290bbd67290b3d6729, 0xbbda7290b3da7290bb987290b398729, 0xbc1e7290b41e7290bc1c7290b41c729, 0xbad49290aad492909ad4929062d4929, 0xab149290a31492909b1492907314929, 0xac1492909c149290ab9492908394929, 0xab169290a31692909b1692906b16929, 0xa35692909b5692907b569290bb16929, 0xbbd69290abd69290bb569290ab56929, 0xa39892909b989290ab589290a358929, 0xbbda9290abda9290bb989290ab98929, 0xbc1e9290ac1e9290bc1c9290ac1c929, 0x8292831072928310629283105a92831, 0x6b1283107ad283106ad2831062d2831, 0x83d28310839283107b5283107312831, 0xb314831073148310b2d4831062d4831, 0x93168310b4148310b39483108394831, 0xb3d68310b35683107b568310b316831, 0xb3da8310a3da8310b3988310b358831, 0xaad4931062d49310b41e8310b41c831, 0xab14931073149310bad49310b2d4931, 0xb3949310ab94931083949310b314931, 0x6b169310bc149310b4149310ac14931, 0x7b569310bb169310b3169310ab16931, 0xabd69310bb569310b3569310ab56931, 0xb3589310ab589310bbd69310b3d6931, 0xbb989310b3989310ab989310bb58931, 0xac1c9310bbda9310b3da9310abda931, 0xb41e9310ac1e9310bc1c9310b41c931, 0x72928390629283905a928390bc1e931, 0x7ad283906ad2839062d283908292839, 0x839283907b528390731283906b12839, 0xb2d48390aad4839062d4839083d2839, 0xb3148390ab14839073148390bad4839, 0xac148390b3948390ab9483908394839, 0xb3168390ab1683906b168390b414839, 0xb3568390ab5683907b568390bb16839, 0xbbd68390b3d68390abd68390bb56839, 0xab988390bb588390b3588390ab58839, 0xb3da8390abda8390bb988390b398839, 0xbc1c8390b41c8390ac1c8390bbda839, 0x62d49390bc1e8390b41e8390ac1e839, 0x83949390b314939073149390b2d4939, 0xb31693906b169390b4149390b394939, 0x93589390b3d69390b35693907b56939, 0xb3da9390a4989390b3989390b358939, 0xb41e9390b41c9390a41c9390941c939, 0x6b169410839494107314941062d4941, 0x49082000390820a31694109316941, 0x69082000610820005908200051082, 0x638820005b882000538820004b882, 0x650820006c882000648820006c082, 0x521020004a1020003a1020006d082, 0x4b9020006a102000621020005a102, 0x64902000639020005b90200053902, 0x3b2020006d102000651020006c902, 0x632020005b202000532020004b202, 0x5ba0200053a020004ba020006b202, 0x652020006ca0200064a0200063a02, 0x5bb0200053b020004bb020006d202, 0x653020006cb0200064b0200063b02, 0x64b820005c3820004c3820006d302, 0x4990a0004190a0006cc0200065382, 0x6990a0006190a0005990a0005190a, 0x6c10a0005c10a0005410a0004c10a, 0x6d10a0006510a0006c90a0006490a, 0x5298a0004a98a0004298a0003a98a, 0x4b98a0006a98a0006298a0005a98a, 0x5c18a0004c18a0006398a0005b98a, 0x6518a0006c98a0006498a0006c18a, 0x63a8a0005ba8a0004ba8a0006d18a, 0x6c28a0005c28a0005428a0004c28a, 0x6d28a0006528a0006ca8a00064a8a, 0x6538a00064b8a0005c38a0004c38a, 0x5b992000539920006d40a0006cc0a, 0x5c192000541920004c19200063992, 0x651920006c992000649920006c192, 0x63a120005ba1200053a120006d192, 0x64a120006c2120005c21200054212, 0x4c3920006d212000652120006ca12, 0x6539200064b920005c39200054392, 0x53a9a0004ba9a0006d4120006cc12, 0x5c29a0005429a00063a9a0005ba9a, 0x6529a0006ca9a00064a9a0006c29a, 0x5c39a0005439a0004c39a0006d29a, 0x6d41a0006cc1a0006539a00064b9a, 0x6c3220005c322000543220005bb22, 0x6d322000653220006cb2200064b22, 0x653a200064ba20005c3a2000543a2, 0x53b2a0004bb2a0006d4220006cc22, 0x5432a0004c32a00063b2a0005bb2a, 0x6cb2a00064b2a0006c32a0005c32a, 0x543aa0004c3aa0006d32a0006532a, 0x6cc2a000653aa00064baa0005c3aa, 0x5c3b2000543b20004c3b20006d42a, 0x6d4320006cc32000653b200064bb2, 0x34000000240000000c00000004, 0x840000006c000000540000003c, 0xc4000000b40000009c00000094, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x18c000001840000017c00000174, 0x1c4000001ac000001a400000194, 0x33400000204000001f4000001dc, 0x5740000056c0000056400000554, 0x5a40000059c0000059400000584, 0x5ec000005e4000005d4000005bc, 0x7940000078400000774000005fc, 0x8ac00000894000007bc000007ac, 0x904000008f4000008dc000008bc, 0x9940000092c0000091c00000914, 0x9cc000009b4000009ac000009a4, 0xa2c00000a1c000009fc000009e4, 0xa6c00000a5c00000a5400000a44, 0xac400000ab400000a8400000a74, 0xbc400000bb400000aec00000adc, 0xc0400000bec00000bd400000bcc, 0xce400000cd400000c2c00000c1c, 0xdd400000d0c00000cfc00000cf4, 0xe0c00000df400000dec00000de4, 0xe6c00000e5c00000e3c00000e24, 0xf0400000efc00000ef400000e7c, 0xf4c00000f3400000f1c00000f0c, 0xf8400000f7c00000f7400000f64, 0xfcc00000fbc00000fac00000f9c, 0xfec00000fe400000fdc00000fd4, 0x10140000100400000ffc00000ff4, 0x10340000102c000010240000101c, 0x10540000104c000010440000103c, 0x107c00001074000010640000105c, 0x10b4000010a40000108c00001084, 0x10dc000010d4000010c4000010bc, 0x11140000110c00001104000010e4, 0x11340000112c000011240000111c, 0x11540000114c000011440000113c, 0x122c0000121c0000121400001164, 0x125c0000124c0000124400001234, 0x127400001264]
private def c_0_0 : List Nat := [0x6d4154160004154164170c341500006d84c84d0004184190c384c0007ce7fc05306d0007b07c07dc7ef84984a84b06d05305300003605348f0530003f74080df84b0001a11bc45584a0007c07c17ef848849000185847848000213233443847, 0x8104a48110fe81281343a0007fc3f23f87b17b27b37b48067b580a7b68097b97ba4b50004b74b839c7fc47c47b4110e02cf48443a0004384b47fc06e11f40143900043843943a1754380004b44b54b639c4b400006d41784e0007a13f2417000, 0x7fc3f84b580c80b4b50004b74b839c7fc47c47b4120e02cf4834b60004394b74b87fc43a06f3ff12043b4384b480e8104a48110fe8128134a40004394b84b74387fc3f23f87b17b27b37b44b43fe12043c43a7b54b57b680b7b980c7ba80d, 0x7c27c67c447b0004397a17a27a34b47fc7a445e06e41841941440e0c341340d21845e0004b74b839c7a447c47b45e45d21845e0007a17fe8077ff80043a0007fc3f23f87b17b27b37b44384394b74b843a06f3ff12043b4a44b67b54b580d439, 0x23610147847a01e01e00041c39c7a112041b43143e42c1be0df0fd44e1a14a230a45348d43223710047a47801e4b50004b512043143e17641c4321a541b41c00041a43043d17641c4321a44b500080581303705448e4a400041841906f47c000, 0x28b2144544920007a181541c12041b43e1be0fd44e4921a141c0007a141a43d1be0fd44f4921a141c0007fc4b74b847c39c8064398077fd7fe7a147048e03781542281781821441c4b541a43043d42a1be0df0fd44f41b1a14a330a45348d432, 0x40430a06f45a3fa2354b50004b52354b645a7ba4b500001c0394047ba0003f53fb1894b60004243fa1a503a3f54b500018527745d45d0004b74b839c35c48d46f1a143e41b4491be1fe1a542443623518917645d42818549245a44501c41b000, 0x2173fb4b50004547fc4b74b847c39c8068077fd7fe7a112043e0df0fd4764434b24b31a135c46f48d41b45d4b53f406f7ba23546a40f4921860c44474202171763fb41b00042446b01d4921864477ba00039c35c48d46f1201be4b51760e2436, 0x4a401e05441c03745441b43d0df0fd4764434b24b31a145d35c46f48d01c23545c46b01d30a49243417641a40544703a1fe3f501c0001be1a53f33f506f0c441041a0004233f946a30a01c06f03949245c4b51be41a44518601c0003f44050e3, 0xc380680701d28a1a144844344f0fd01e1bd42942143d4073f600f1754463f53fb1a401245141a00001e7a91c200006e11f1bd3f601e0004554270df0fd1254433f61c201d0004b47fc4397a18068077fd43a7fe8018028038044b74b839c47c, 0x7a77a81c243d43e1753fb3f541a4b645b0381a545148b48d23641a0004397fc8068077a17fd7fe4b406e7c747b84801d1a128a4430fd41a48d44844f35d01e1bd44c42143d4073f60ff00f46d41a0007fc4397a17fd7fe7c747b4b406e418419, 0x4190c34398068077a17fd7fe7c747b84801d1a128a4430fd7a27a37a57a67a77a81c243d43e1753f541d1bd3f640747c41a1c039d44848000f41b0007fc4b406e4184190c34398068077a17fd7fe7c747b84801d1a128a4430fd7a27a37a57a6, 0x1a548d0150007fc7fd4397fe7a101245900e01545248c48d23700e00039d1bf48244600f00f00041b4397fc8068077a17fd7fe4b406e7c747b84801d1a128a4430fd7a27a37a57a67a77a81c243e43d41a39d4804820e141a0007fc4b406e418, 0x41c0004884890e101c0007fc8064398077fd7fe7a17a27a34b47c701c06e4184190c347b7a57a67a77a884801d28a1a14084430fd1c241d42943d43e8151bd8161754073f68183f53fb21428b41b41a00f00e4460e146e4480ff4b644a45235d, 0x4430fd41d42943d43e1bd1754073f63f53fb01c21441c41b41a00f45144601200e4594321a400e0004184190c31753fb0e14484b645b4510382164594510004184190c31753f54481fd3f640744347c00f46e46f0ff35d44a45100028b30b432, 0x42c42a27601900048848928c01200042239c7a112043143e0df0fd4431a14a230a45348d43217610047828c47a48901921442c00f0007fc7fd4397fe8068077a145e7c747b7a27a37a57a67a77a88484b406e1c241841901d0c328a1a1408, 0x41600e00f0007fc4b47fd8064397a17fe80743a80180880280a80380445e7c747b80b80c80d80f81181201500e4b74b839c47c4a481405447048e03742200f43043d0df0fd4431a14a330a45348d43217601221442a01923610147847a28c00e, 0x7d97da7db01d41328f4144010e001d00005449047403728f49f28f0007f741500e4177c37c27fb0197f84387b17b27b37b47b57d37d47d57d67d77d87d97da7db84c01d01d00005449003703b49f01d0007fa7f90190004ae4af4ad35c015000, 0x7f503c7f440d46827603c0004387a100e43d0df11e4710fd7ef7f07f27f343249f1761037f63fc42a4af7f50547f44b04b146923541a0007f47fb7f57f628f0007f741500e4177c37c27fb0197f84387b17b27b37b47b57d37d47d57d67d77d8, 0x6e05541841b00035d2344af41a0004387a143d0df00e11e4710fd7ef7f07f27f37f77f801928f03c41a03c0007ef46940e4680374261044b04b123541a0004387a100e43d0df11e4710fd7ef7f07f27f343041a30a4a349e1a130b7f684b45b, 0x1a11bc18545542200000e43843d7a10df11e4710fd7ef7f07f77f27f87f301928f7de7dd47b7c87c97ca7cb7cc03c21447e41a41b4307cd0124444a31a141d0007ef41b41903706e48e41b0004b14b07ef41b05503741841b0007ef48e4b04b1, 0xe7a10df11e7f27f87f301928f7de7dd47b7c87c97ca7cb7cc43935d10441a4af3fc0544390004b04b143021447e41b7cd4314390004441a14a24a30124310004694682354300003f23f87b17b243b3fe7b31760e67b44007b50c34190c4408, 0x5547800035d0fe47547600001e39d47d45e0004884892152cf47e46411f43a4190c340040612218845346f30b35d48e45d00005903d48e43a00000e43a4517b04224220000df11e0fd47145100000e7ef4220df11e43947143a0007ef7f77f0, 0x12347d4900003fb3f518842b84827746848c0000c44184190c347a00042241d3f23f87b17b243b3fe8487b30e03fd42742b7b47b528a1a148848944344441f2cf21542d45d45e47643a4190c340040618847845d00048e30b4531bf1224a94ab, 0x48d2364b50001fd1884531bf44c4a90554b50001020fe4754b40000e07a184b41f47a48c0e44904781020fe4754a400041f48e03d2914184194884894430c32cf4061fd4214a43fb47847800018842b23327740e4a40000e011f4904900000e4, 0x42b47a4b53fb3f548c2761a71fe3f34644b70fe4b84762d02164884a40004714b22d02364754b800044a23648d1c039c44c4b905511f41948e03d4b70003fd47a0e00e44904061a71fe4b448e03d2914184194884894b521544a42d464122453, 0x7cc4b70e44904b448e4b840d47a4020c30394194034530370701227cd4a94ab43143021a4310002774694682764b80004278484354b747a4020c303940c4252762774684b700084840d3f548c18b41f4b70000e07a14a41a11bc7c37c28483fd, 0x42200e8487de40d4677dd47a40284b0c31a11bc41940c4034354b748f03945307007212249c4a446842603701b49135d0564a97a90000544a94ab01b01b00021421a0124a400045d7a142241d00e0e04a44274358487de7dd47b7c87c97ca7cb, 0x4b32d035c4757c70004273fd00e1bc07347843a0544434b34b22d035c4754780003fd42703d42b00e7c61bc07341f47843a49b1a305444344d4b22d035c4757c600003d4ba46406e43a48e4ac05401a4b27c60003fc42603d7ba00043145d7a1, 0xe34061a44531c112249b7cd00041f44f1877cc0001a11a84a14a00387c70003fd4277ba42b03d43447821446b7c606e07346047800003d43a48e0544b24b301a7c60003fd42703d7c64787c748e06e47e4b92d039c47d4780000540594b2471, 0x134788484b80130003fd42742b47a7ba21840618818a41e47800043145d7a14227a93fd42742b47a40d7ba4784184193f67c741f7cd01321444f4441fd2d040601300041f42b42746b7cc1874217cd30b1a24587cd0003fb4340384a128a448, 0x40d7c32761a146941f21818840645d0007ef7ee7ed4317b57eb7b47ec7b37b17b24310007ef47a7f07f628a1a17f54437f47f37f243b3fe4000e00e449047643a4b04b14190554310004220137c07c17dc8483fd42703601300042245d7a1431, 0x84b0c31a11bc41940c40343548f03942545307007212249c4a446801b4ad4af05601300000e41d4220137ef41745d3f843b3fe2131850e040848848947a4312cf4004354b44900124b04b148e4a30550374194310007ef3fd47a42b4274317c2, 0x40b42545312107107249a4a446901b4ad4af10041a00048f17542503b41d30a4a349c1204b906e41b45441a41a00048f49a4a21204ba06e41b45441a41d00000e41d4220137ef7f07f741745d4317f27f87f301928f7c24b84677c340d47a402, 0x193f821318540847a40017543c3ff28f4380190000e40e04904b44b04b148e05541803d0374374a201228f0007f77f041701300e7f27f87f301928f7c24b87c340d47a84b1a11bc41a4184190c301900048f4b840d47a46741a4034370c303a, 0x84b1a11bc48f28f41940317542503b41a06e4b94ba12001900045448e23a41a00048f4b840d0c341840b28f4a343749c0371204b906e45448e23a28f00048f4b846703a42545312107107249a4a446945401b03749135d0574ab28f000417013, 0x4390004b04b10ff43100017517643c42200000e0df11e45147143941d00001384941701941d3f821318540847a40017517643c01900000e84901941b0df11e43947141d0008494174518483f841b00001300e4170198483f87c24b87c340d47a, 0x7c12762364634a91207c100040f4610c31204104ab2377c100003703b06e0724977c000044146f0724af40f4610707a90002761884104090c34af00005405847546f07221449245449103b49c00046a46b7bf44f44e18745d0004310540584af, 0x4082d00e643c4014397bb7bc7bd7be45d49c7a92147cd06e07247d7a900048e03b4257c14414af7cd0004af40f0c341040a1894af0007c140f0c30564104a92371204ab7c10002762364104a90571204ab7c100042603b4257a97c07c17a9000, 0x4273fd7b04383f23f87b17b247a7b34007b41757b543c3ff42d84a28a0e00e449044342147640648e43a18930b4184531211c04a94ab0553f200041d7b07a941d0007a93f87a900041701901300e7b17b24387b37b47b57b67b942240047a84a, 0x7d30004273fd17501c3fb3f57b00e042941c2144547cd0007ba3f618a7b00004273fd48e7a917501c3fb3f541c0e07ba3f618a7a900042748e30b3fd42d4214b67a94060e40e27ba48844621418746a7a90001894531211c04a94ab0557a9000, 0x2761877cd44e01e7d300046045f39d7cd0003fd47a42743a4184197a935d7cd43e42d4214b67d34060e40e27ba48844621418746a7a90001891fd44644e0e246f1211c07d37ba3f618646a21548946e05548b03843630b28b4587d30000e04b4, 0x1c47a3f53fb4b627644f44846a0e10172144467ba0e041c4597d34621201bf4ba46f1bd35d23744c01700007339d41841946f03835d2374947d300042d4214b64900004273fd17543e42d4214907ba7d321444448801e0e247e45e44400046a, 0x4443fb3f549001c01746b2147ba0e041c45b44c7d345903806e0734ba4b91200170004184190380380001882164467d300045b44c07339d41841946f03835d45949323644c0004641204804b94620e106e4484184191c003846f48b23644c000, 0x1c48848947e43e42d2152cf4624061fe1a77d443a4184193f647c4764ab05544a1bf46f4532374760007d406e3f67d400001228b01c47e43e11f7d40004a14a00120380e006e43e4ba4b91200120007e842941c00001941d3fd47a4270137a9, 0x2140e07ba01200043a49248e0544b24b347535c01700000e01301941d3f27a10124714431bc01200000e01301941d3f27a14273fd0171a11bc7dd7eb7df7ec7e07ed7e17ee7e27e37e47e57e67e741c47628b2144920127ba0120003fd47a427, 0x3fd47a0127c240d7c347b84a28a7c84437c97a97ca4447cb49001c21446946827601200000e01301941d3f27a14273fd01228a2d02917dd7eb4a14a07df7ec30a0387e07ed49f7e17ee7e27e37e47e57e741c01706e0734ba4b939c12047d43e, 0x4ba1be01900041501505401347006e44201d7f67f54b04b17f000e4177f27f37f440d43040b18a4b827640684a46621684b18640407344f4ba4b90160170000134157fc05301300001941d3fd4270127dc03601300000e01301941d3f27a1427, 0x4744733f82d040818584a01c0007f00177f14134114003fe0e20170004150150544b14b035c01d00e41701347044206e0173f84003fe17542243c12346f0e24040191853f74210734ba4b901601700041506e00e41784a4273fd42128a073480, 0x360004150150544b04b101d7f67f000e41701747a01c0137f54420367f284b7f384a7f418c4300170004150150544b14b035c01747a01c01347007248d4173f83fe4393ff03a42423540f1852134080360004b14b035c01d7f041500e4177f1, 0x43b3ff41506e47a0734004ba4b912217646f41f0e31be4053f200041501505401347006e44201d7f67f50170364b04b17f000e4177f27f37f443040c23546518605384b44f44e0734ba4b901601600041500e41784a18c0530004b14b0055, 0x4662760170007f14134144004010e40160000157f04150544b14b035c0170360167f147301c4123ff47a0e34000150004150150540170364b14b035c01d00e4170134700163f83ff43121384a18501600043b3f83f23f740812528a213455213, 0x7b17b27b57b37b401700006d01501600001584c01601500001d7f67f04184190167f50360174ae4ad05501600001601340741500e4170170fe4387f27f37f440d40e18a4b82343f542917601700001641500e4174013fc7f22347f37f440d465, 0x4ba4b93f212043740303a1a700006d47a4024350393f200001606d42748f23340d4b821300001606d00f84e1bc01701c3f801d18584a45542e1a703600017642243b01d0004177a20fd7a348f7a41a17c27c301c00041500e41741b45184a3f8, 0x1706e1fe1a84ba4b93f540649439c0e328e42d45321741d0000134054150544ae4b30170593fd41d00041741500e1bc4184194070c37c745518540d4b840500041718540d4b840400000f84e06d4160361bc1a742721348f47a84c03b41a06e, 0x4b54650004864872cf43900000f84e06d4161a17c37c21851bc46247a01341d40723506e43a4aa4350004ba4b939c43100006d47a1a745348d18923741d4404242174300007ce47a41342400001340541741500e1bc40445541d4b1479470442, 0x1853fd42d43043143e47a7d27d11a749f1fe1211bf39c42542e4b67d04207cf11f01341d47048140744523705405921703d4714754a04a101f46600000f01684e06d43e1a17c37c218542d3fd47a7d27d11bc4622763fb4357cf4247d043943c, 0x4454470e143000000f84e06d1bc21340443d42b41e27611f3fb4b544548121546600000f84e06d0361a17c37c21853fd47a1bc1fe42d43e4304314651bf39c46641e42b11f2763fb4b544548121546500001600f84e06d4161bc0361a17c37c2, 0x4304621a71fe45348d18823644a4aa35d46600000f84e06d4164041a70361bc1fe43046439c47c12045348d42b18823644a35d0544b243000000f01684e06d40484a7c37c27d27d10363fd1a71bc1fe4304311bf39c46612142e4b67d07cf013, 0x4b94627d27d14664644352767cf4243fb7d043917543843b4b521300000f01684e06d46640484a7c37c27d27d11bc0362134654304623fd1a71fe1221c042542e1887d07cf01340744544703d4a04a128c46600000f84e06d4041bc036213465, 0x46646147446903600006d41684c41a03747301b0584914740004ab4a923547300023a4a444246600006d1a703621347a3fd18b4534250711221c03f446500006d47a12107040243000000f01684e06d0361bc1fe40421384a3fd4657c34307c2, 0x161fd1fe18b1a21a645049748a1861c11c04634ba4961894251243f741f47a12140d4954610380544ab4a901801800044f44e1fd18b00041684e06d00f1fe1bc0361a721347a84c3fd18518b4674254534560721a148f41a0374a24a3430465, 0x4b84650004694682764500001fe18b0181bd1fd1a21a64254534581c01864631a721342a3fc17610241f4911750fe43e21300041605449135d44b4b335c42a0000164ab47323512144b41f0fd17643b21300046112141f42a1761a700006d416, 0x4504637d21c07d148d47646147c42a4700137cf7d047e48847a05640901800006d0134134000e410043b48800006d01343f44b46547b4134000e40e243b47e00006d47a4af47b00006d23643f44b21646535d4700134134244af476000016233, 0x1606d2390fd10340023900023918842b23900046323744d4ab35d49600006d41601645047a84c7c047b40840a2332190c344d40905718846f4611bf4920001fe18b1a21a61c11bd49721300001684e06d1fe18b1a21a61fd0181bd21318a189, 0x1606d4924501884611bf48d49647c01106f3f91204212390fd10340001100041642144344d23735c42c4b20e605447023900006d00f47c1bf49748d40a3f403d12023944344d48f4a410142740043201101100001684e06d8482194134a4000, 0x1fe18b1a21a618a01101100049245001123948d4914321a727646312242142c17601100084e06d00f0167d27d14004327d07cf01384b45184747042742a0fe7b043200001606d84e4507d27d147649646147c42a4700137cf7d048847e239000, 0x7a401800001600f84e1fe18b1a61a20182130114254534581861a712401d7a20fd4517a32397a448648746946821501100044348f2912390004164211221751a746341f43d4911bf4614730540fe3fc1a700012210144d4ab35d1a7000213018, 0x7bb2137b17b27b37b442c1bd48e05846f2d04397b57b67b942800018618a45f42c00001600f84e06d4517d07cf21300006d47a0111fe1c11a640a1a51c049b1a700007103a49b1a600001600f84e0111fe18b17601d4267a245118618a7a3467, 0x12543243946f05845849405735c40a4931fd0394091a700006d47a1a503a40a45800001600f06d84e40884b41b3f87b14557b228a7b37b57b443200041601600f06d84e0184253fb1a71fe47a40884c01118b1864284677bf7d27be7d17bd7bc, 0x1257d14282133fc4004084af4320e62332194864874a846f05447328c45949323601800049445b23747300006d47a3fc4001763fc0004167ba3fc4260730374983fc0004ba4b947c42800006d0180111fe4253fb47a84c4081a74284544260e6, 0x84c44205805447649103707247a0361fd1c040944548149b07028c49947e00006d84c07247a03645803b1a649b40a1c047600006d01640844347a0fd1a73fc00006d01d4001a700084e06d0164160111fe18b0181a718a4504544267d21c11bd, 0x721bf48843b4970ff0544a94880004b24b30ff49700000f84e06d41601347a03640984c7a211e7a32397a448e40b49c18846748800006d41684c47a03644205805446f07247649103747e40a4470c307140949b1bf47f49928c47e00006d416, 0x42523501d1244ac0fd48b00006d01647a03640a0c34093fc0180130e64114204884980fd4af01d43b4250e11a44400570ff46f48b1bf48800001606d2334653f840d0fd47a3f749800006d4160180363fc0e642047a40a0c340984c44d05746f, 0x84c47e0134884851fd40941e46f05805644a41e00006d41601600f47a0361fd4090c30183fc0e641e84c0724761c007048b03742a4a94ab0ff43c0fd11e23941e00006d01647684c07201341247a0363fc45449b49921a21428c4af41046a46d, 0x1fd1a440a49945a0c33fe12042010444d4b223541e00000f06d01645447a3fc0df3f841b4090c303947e49945a12043b10444b4b301a48800041500e4033ff45147e00035d4b34b235c42a00006d0363fc41e4131a70df41e00006d01803647a, 0x1751894214760003f741f42d0734ba4b912048b0000181fe1fd18842142b17548800006d01684e3f747a49012041f48c47600001600f41606d0360183fc41e2d00e544240743905441b0df42a40047a47b42545803b29047645c4a706e49b488, 0x23628a41f42d44b44c44c00001684e06d18a4507d27d10114261fe0183f747a4887cf4397d00e440048800001606d18a4500180111fe8474764270384594a07d328a48800001618a4501fe84718b0114541bd0183f70734ba4b947648841f48b, 0x4480e318a0000180111fe18a4541c144c45b18927642145947648d46f1a421728d41f44043f0ff18900045b47323735d44d47600001118a4541c148846f44c44c00001641606d01118a4544501fe0183f747a4138474274760384594a0188276, 0x3f744205905447a4474212cf0e349744548c47600006d4160161fe0183f747a18940d01118b44c2d043984742728a2904a04a14530381c145448e43a18605446a46b4b24b301a44c00006d1fe0183f747a1893fb18a1fd41f4460e244c000421, 0x7d121301d42540045884c45203b45b21a44243905846f0711c040a21300000f01606d4160363f741b01849844346940c40d21a0c384c44243948748640905805446f1bf07207145245828c49149903748800006d41601684e44c01340703641e, 0x84e01606d4162134b88487cf7d27d17d00364984434a484c27718943b43c4264977c003b4920544631fd1c012044a48d46123621a00006d01684e03649844321347a40d8484244392d021300000f01684e06d0364984433f701841b4887d2, 0x363f742d05949741f42b18818800006d0134132d018a21a00006d41644c03641e3f747a0134424070540594761fd44541f0e24974904b60e621300006d0364984432131892774b82194a447a84c3f721a0e644205846f0724544634921c00e6, 0x41f0e23fb4b618821300006d0130363f747a42421a2d03fb44818821721a00001684e06d0e603647b1880137cf4132d02184084507d27d17d04001a70e44277ba18800001600f06d0360e647b1881a74514134391880004161894074420540e6, 0x46d42d1be0e346e21900049847b42b42d4211874880000fd1a747b0000160fd0fd0004984634434760002d045045221945846300006d40d45800084e01684845200006d41343945000006d47a21a00006d03641e3f747a21343921a2d01fd446, 0x3f549245303a28e41247901201200006d41601201200006d41241200005621a23640f45927749200049335c4941004234342360e445347928e48c00021949847b35d42b2362164770e447847800006d47847800044344d2190e542b236216187, 0x21a4762133f535d0121000e247744447848c00006d7a94780004164444440002133f721a3f541f4880e310147846e0121220120004584530124432d02900e545042745201200049847b35d42729030b18a0124941a301200049335c49421348c, 0x4500194184194aa4ac23447705547949428e0190004264590fe30a4774940554ac0004a744901e4aa00041601e01e00006d41941900006d41841800006d0190190004434983f748e47843a4544071862344494a40004a04a130a49c0004433f7, 0x11f4497ba23411f00046f48d0e330b47905547749328d0550004821be4804b928d11f43443400048d2904434982133f721a3f518a01941f44401900042b42d18744400048d29044349842d43e30b49c2133f721a3f518a0e244618746a4a4444, 0x48d2133f721a3f529044318a4980190e317548941f42b0551870e446b7ba21401900042748d30b21321a3f517543d42b18746b05547043a45440718623444905500021321a3f51750e348d30b43407341841905511f4a70fe2347ba05500001e, 0x4272133f544318a48c0190fe41f42b4880551870e30e446b4897ba2140e30003f721a47642748c0194432133f50e212144648005539d4780fe0000550e317512243d42b48139d4ba46401e7cc05500042142d4441870e212146247f39d055000, 0x84e3f87b18487b24277b328a7b47b50190000e32d03f721a4764272133f50120e211f0190fe12144e44547f18a0120001bd39d43118a00035d10047711f0000e33f721a41f0120fe0120002133f52d00e546342729048d0550fe0003f721a476, 0x43e42d7e91a20fe05510045346d2372171be46e1a200044e4451a21867ea45401e1a20004167e748900000f84e7e54820000167e447800006d7e34630000167e246200000f84e7e044400006d7dd43400006d7c230b00084e7c318a00001606d, 0x6d4130fe0000120553fc0e30002d04390550002133f721a3f54764270e32d02900121a241f42b0fe05545321927610142d0120003f721a4764270e32902d045028a49f01918a30b4347df4447e146246347848248941c2133f51750e2421, 0x4820004160544780003fd46341e3fc44105546e00084e00f84a46300018a43430b4447a446200084e7a27a34440001a221a29001d84d41c42e03749c43400041603703700049f49e49d30a41c0003f73fd21929000084e18521900006d3f81a2, 0x18700001606d47e47e00040b40f2194aa4aa0000168474aa00006d40b40b0004167c04a700046284d21a05846e48941a49e4433f705541e4414a400048c49d48f49e00084e1a149d00000f84e1bc48c00084d4780580724824a748900041606e, 0x21540b4237a40e14443ff40c00006d3ff3ff00040c3fa7a40e14443fe3fa00006d3fe3fe00006d40c40c00084d05835c4a749407248205621a4aa23645349c03a47e18741b3f740248c4b94ba12040200000f01641b41b00046341040a409187, 0x44d4614091be1be00005640201340c84d05821a35c48e07245323649240b40f28c2194404091a342300084d21a49403703b49f4a349d29140841100006d41140c00005684d05835c4794704a707249440248628c49240c45303a4020004863fa, 0x28f7c31a10c40004171bc01c4383f84220e018584a42e42f03b23600040c4122151be00035c84d05805640201340c4111be4122150560003fa21540b3f97a40e14443ff21500005684d05821a35c03a4234a74ab07145323640b40f465277219, 0x46d43f1a33f440a48c4ba1201a144401c7a43fd4b81bc00001606d01c01c00043843b0e01a10004834844852cf18500005649384d21a40c1be05749428c4401a34093f30c40c400006d4160c40c400000e4171bc0c44724874842363fd1857c2, 0x1c49d2194ba4b93f22151204030c400006d41628f21500048c46301c2191a201c00084d05805649330a03949440c0574122151bc00084d21a48e07248245348d0564930c40c31bc4944731be2774100c400048d4532371be00041218528c486, 0x4013f80004504393f421a0c42904a741e4704410583f400006d4143f40007b57b63f300084e7b428f00084e7b323700006d7b223600006d7b121500001701c1bc00001606d01701700046284d21a4a448e0c40724821bc46f46e05543940848c, 0x44b4964a34a21a301b00021a01b3f73fc41e05544101b00084d0c403703b49148d21a46246e4a718503648c01c49e2194413fa46505521442546846943001b4800712cf41201b00041601b01b0003f73fd2194b84673fa00006d4003f900006d, 0xe34240fe3f71a123900041e84d4620c47b81bc4a701b3fc0fd0e00552394414700581a100000f11e0e00004381a221523623728f3f31857b73f41a10e03f843c1753f921a0c401b29003703b4a70560581bc4254a93fc7c1277465120291, 0x84e7d040b00006d7cf40500084e0167d140400006d7d23f60003fd21a42703d4012130123f54021a80e43f61a800006d4054020004060fe0110134074010002913f33f442401240000006d4043f40004524584b83f30002903fd4b8458291, 0x46b4b24b301a05400046a46b27601e7cd40400021a46a46b27645848c40246048203d3f64544020000164167c63f60003fd21a4583f64043fb42740542445040b0e42143f803d2180001854262143fa21a4240122183f44584637a442f444214, 0x21a3fb0111c11fe49b1c01224211fe00001606d1fe0183f747a44c41318940d84742705428a4433fb0111c143a0384991bf12141f1fe00006d4160160181fe3f747a18940d44c41384742701118b4a04a149c0384531c145448e43a18605446a, 0x42b12140200044240747842a3f600006d41d2140000132140e40e400006d0382180003fd21a42746a46b42927621801340201240618b4043f601103d40703d00021a40601327645848e4543f64070541fe28a46f44335d3f600018903641e3f7, 0x1020003fd21a0364061a83f50e443921446349c48c42d46410112248d4040001a83fd21a0363f54060e446349c48c3f648d40242d46412240200048c1a84634a14a02183fd21a0363f54060e44424780594a84b249c3f648d439214427235435, 0x28c0fe00006d41617512112339d4364b903806e10200003641e3f72134240134424070590590001a803d3fd21a42703648c4633f54064a149c4a02180e44392144024041be4311024827ba48e18623444942a0e400012348e454478102186449, 0x21a40618b03d4270134070594423f644347847546f28a0fe1880e63fb17541c43d7af7aa7ae7ab7ad10200041e0e642d0e60003fd21a0e40120fe0134061a84271fe40705944244347828a4b24b34a14a023542b4974904211021211c047f481, 0x21a4244060133f34271a81214070594423f607344347847546f28a0fe41c1c04a11880e63fb17512241f4811bf01f47f01f00041c4a00371a884d4013f44761c00000541891214581c07a57a61210000167a71c00000167a81210000e40123fd, 0x1901900001f4441214064411c07a446230b1bf01f00084d05821a01384b1223f64703fd29018c4a730b4571bf1c000084e7c41bf00000f01645112200003641e3f721a4240133f31213f646f0fe1880e64643fb12212100044448c0e03f7012, 0x3a21400018541c46205545049c28b18800018841e1a747b1c04060e04710550550001221a71c00002914000e40124244060130fe48d4533f618918800041e0363f721a4001fe0fe0191881214580fe00006d7c51210000e401205910244301f, 0x2141a246745345607243143049e49d41a49a0374334a318c46646946847407101040301000021a84d2903fd3f73fa30b4b848c18c18a46846949e21445307243143047407101040318c00000f01001000021a3f729030b18a49d3f2175403437, 0x23323300084e06d0164b721900021a21500001c18c28a21400001c18818c00018a7b530b28f4522370c41221a83fd49c21a0551880002152360c400023918801c01c00001c46349e40001046584d0c442503b01c00048c0e43f42194b821a84d, 0x23600001c18c01746321923400018c01c3f345221a4b83f748c49e49d01021942523347e43703a2190001752330fd05921a84d3fd46542503b41a4824ba4b91202330003f53fb1890590590001a201b3f943423321a7b84633fd432233000016, 0x7177163ac3fa0008323ac3ac0002360df0df0003f40df0df00001c0df0df00023623600028c3f54553f90002903f53f50003f43f53f500001c41b3f500039d21a3f40002343f739d00001c3f329000021423628c000215236236000234408, 0x7bc40d00000f0167bb40c00001c40b1c03f31a840b00084d40b40b0004054a703b03747005847849140b00001c0134050004034044053d040400084276140500084276040400084276240300040140240200081983f84084140200083e3fa401, 0x28a01321a43284d1a241e4704424a707212543c43b42618644f44e01405644148d0e10ff01400049447928e0e100084d0134700724a744221a4774930e11a347945c1be0140394aa01400084e0140140004167be4120004167bd41100000f016]
private def c_0_1 : List Nat := [0x1601a01a0003f701221a4064140004140e34064241a13f70e300012284b01221a4064140000551be41300040b01c84d21a48e0724530e14524b81be00018c01c4633fd84b0140e10001a74341bc01b7b841b4387b940c40d41141245d3fc, 0x49b48128e1a600049947f28d03a00084d03b49c05848921a47e03a1a643646f01701243749d01a00084d03b49c47812241b0171041a23fc4b24b328a01a01700021a01a4aa18723503a45c01a00048984d03b45421a0c303941045a01a01a, 0x1a60000e34141a70141a101703a0000173f31c001a1a849c0170003f31c042746301228a4064430fe35d46f01a00001321a84d48905803b47801a03a12012201743b01700084d03b49c21a3f73f249d12000049741a3fd41e44103a1a612003a, 0x39d21a42200041a41d00041741a41a0004053f641a0003f241e39d21a41700023428e3f200001c40b03a4140e30551be41b01d84d48905847842545444918646a46b27628e00084d23528d0001a74782350004131a641e39d21a1a700023403a, 0x1c23484b43300042e4584310004303f218942e0003f242e42f3f200042e42f43000018c01c01a42f00040544242e00000f37137100084e00f1ad1ad00081942a42a00081a81c42a00040183f42900041d4234230004224914230001a641e, 0x1a48944000001c29d43d00000f36c36c00043a36a36a00043a43a00041a43a43a00042248d43a00043723629c43900043743700041a43743700043644143700041e39d21a43600043143543500001c2024350001a2431433431000215433433, 0x3c0002342193f746521a46600001c18c4054630551c001a03a03d44218b1864650003f546446400046103d46400045746100001c1c04570003f545645600023445d45600044e4514510004056784510004404131a641e39d21a44e00001c18c, 0x1a641e39d21a1a600040b45445600045646446a43346b01b40d46d40c43300018c01c7b946d00046741146b00046741246a00023401c43812284b46621a03c43e3fb46700001c18c23440505501a03a44218943e00043e03c17503c00041603c, 0x7984734740004013a647300071e72d3c34720006f66e73b346e3af7344710003ed7857863ec46e0007727737743e246d0003e93e53d33d776c46b00079546446a0007937943ee4640004160b30b30004334564560001a6269456000456440413, 0x1634534500001633933900029048448400018c2f148400029048348300018c2fc4830002902900002144804800002344434800002142902140002904802900004614274800007647633c24760007847833ec47500047272d76e3e93ef6f6, 0x79947648749a0004873f949049237f38949648700044e49649600040568849600000f38938900000f37f37f00023649249200001c2b149200023649049000001c2be49000048048348433934548648700048548648600040b6ba48600042f485, 0x73f4a80007637643d04a70003ac3ad7184a40003bf74a7493be0040008194a20040038244a300300081e4a34a300081f8224a300000481900400081b81d4a200079c4a049f4a100079f7a03f04a00003f149d49f00079e79d3f049d00072f798, 0x47d42603c1704ad0f634849430a1a52fe4931003446015a21b810969c34400084e00f1b81b800001c40b18c6b22fb2fe4941015b016d0d84ac4ad00001366c6c02834ac0000163264ab0000163553550004a83b778c78d3f13f079f4a9000004, 0x84e1d405600040b01c18c01721a05649330a0394944aa05747e18741b3f712048c49e23303900040518c01c40b71c72b7363b70044727497750551c001a3f303d48e44246342703a01228a3072e418b1fe1891fc4431bd18646f3fb3554ab, 0x1cc00040118e4ae00018c6aa6a32dd4ad0004b24b331a3950007667653d023a00000f3951f600001c18c41b23a12049e1d40003f701221a42405501712000001c40b18c84d01748e07203946f21303a05605749e3554ab5f303900084e1f6057, 0x4b24b33953504ad3252bd6001dd19f5fb6c432c2dd2f53006a16d13882bd00018c1991cc1f01e56c45cd2ed19f2bd6be5be32c2bd00001632c32c00084e1e51e500084e1f01f000084e19919900001c48d0fe4ad4ae5e65de1cc4ad00084e1cc, 0x7364a33b742a00474970070f4723ae7057804a47106e63cd3d03cb3c34a775470e77e4a93c03d634421a84d0391be4890584784541d44633fd4084322c92a528a1f63712bd3554ab65703900001c18c48d0fe4494414913b70046e623a3cd4a7, 0x1881be0564433fc4983453554ab4272fc3072e46b205700005605749e1eb3453554ab5ee0560001882be2c92a51be28a45548f4983454ab0561eb5b81be00084e1eb1eb0003891f63716801be00040b18c01c78882479279e79b72b71c003775, 0x1be28b1eb73676c3db28b0001881be3bb4736e73c13cd6f53b272c1eb3d67367503db28b0008323a01eb0003be8351be0008328331880003bb72e7430573b26e76f53cd1850007206e83a405700005718523905641c46205545049c28b056000, 0x3a54a36e87053c03e400b00b00072b71c00379b79e7887928240393db46d7774a33e305642a4727003e47057804a47101853443c003900028b6fa3440003d17647633d028b0004a43bb1853ab3ef6e73cd6f53b272c3d628b7181850003bb188, 0x7363e300b00000b7003e47054a471049d7374503e37363bb4550000397003e47054a471049d4a03bb3ba3f073670e3db3a441c6e77503c945000018883538872c3d01eb71c41c00018883283571d1853a083871c38800083583718500082442a, 0x71c82400b4557003e47054a471049d4a04623bf7363df3db45077700b0008244554724624620007003e47054a47106e649d3df3de3cd3d075446200042a3a54a37053e482082345500072b71c74973700b7003e47054a471049d4a04553b7472, 0x7106e63de3df3cd3d075449c00003972b71c00b46a7973ef47378949d4a04507183ac4624726e63de3df3cd3d075400b0003bb3ba7366e741c3df3db3c975046200049d3f14504a045000081983e83f8408413b76e73cd3c940345000003972b, 0x7104a04624b600079747347249c40245040478979c3c13c349e6f66e679d4af3e93ca4b06fe7643a18437684b18454b500046d8444b10008467824b00004014af4af0003e53a67044af00081983e83f8408414043b73c96e749e0007187113ac, 0xe148207241b4523f74b848c0534ba4b946946839227026a0530003f027239964d27000006d05305300040b18c01c3bf01701a21a84d08d0bb48905845448d1d44633fd4321244252512705100bb00071c72b03900b7994b57974737187113ac, 0x40245040478979c3c13c349e6e76f679d4af3bf3b33ca7376f57643ac8436ef4b139e7753d97867850bb4424130531c03f303d42746328a03a44318b1d81f905918642603c14116d0721f90001ec15e55907200040b40501c18c44248e21a84d, 0x45d4121240004160b90b900040518c40b01c4424130531c03f303d42746328a03a44318b1d80591861f742603c14116d07205900000b7994730396e76ee3c13ac4044027117104a046246200040518c40b01c00b79903972b71c7974734b54b6, 0x3dc4680007437443bf46200040b01c18c1f982400b7990394734623bf0047377443ba79c3b770471179d4af3b342a4a346d7753d978678505901701a21a84d08d4890b905845448d1d44633fd84b43212443801b4257b925140c51040d26e411, 0x1c18c46384b43801b7b940c40d41141245d1a25101802534f25061d20944f64b700041609409400084e1801800004160a84b600041608908900079c0043b779d71070342a3b34a370446948200040146946900046d46839f469000775776, 0x18c0040894633bf0e13fd84b01701a05847841e01d4914494254b72510e100001c18c46384b43801b7b940c40d41141245d40828a7373ac6ef4a440239e40446d7752634b64b703108f50625625362c6222e34b700041608f08f000416031031, 0x3d1ec3fb45803c14115e0a84184190be0b44b758912914355517b58457b6010e100040123c60100040112912900018c46355f58918058900045824b2445194b70000890a80a800041646d4681ec0a815e4c00a800046521a84d0e10e100001c, 0x79d4823ac6ef4a43ad39e7047753b33af3d97797867850e141b3f345221a0534b83f701742501001000018c40b40501c0043b73bf3ac6ef3ad7043af7374a439e7753d97857863b340240446d4630e142645444044241305303a1c018b1d8189, 0x3ba79c0107364404b842942a8404a376046d0100003db0e170467846e7600003d33af72e6780007004b84b80000037104a43ac7056ef3ae4b80007367037793ac6ee3ad0e170546d7773d244000040139f0e100001c79c8240033bf0047373b7, 0x1c041b03a43801b01d01484d0ac7b942548908909840c45440d26641141245d24e25850612400041609809800018c40540b01c2194633fd12041421a44218b1891ef4651e11d53fb42603c16214d13d5551240001f982400b799039003124462, 0x1000072b71c03900b7991f98240104721bc49d3de3df7757704a347342a49c00b00071c72b0104721f982400b03900379c4b842940242a8404044a346d7753db0e13e379d7047713ca3d77034403a16fe1241bc00040b18c01c12441e1bc122, 0x84e00f1ae44000084e19319300084e1e01e00004737993c03c77641f900078978a3a91bc00072b71c42a4a382446a7974b503903900047372b71c40245040478979c3c13c349e6e76f679d3bf3b33ca7376f56fe3e33a17540390003bd3b7749, 0x21912042748e28a2e41bd4434ab33969a1ad37142849c0611e000040106106100041e0363f721a4001a818b03d2134240130fe46f3f61864541893fb03c4261090617600610001c912c4bb76000040107c49c00041607c07c00006d428428000, 0x27026a27000001c18c40540b03641e21942728a44321346f12042b45923311f0d530a4215c76904941ee7742b03485ba1ee00040129377400018c5dc30f5e96ae19677300084e1961960003ac1cb71877200040b01c18c1e019344028e41e18b, 0x4a43ac6ef3ae70b71c3ca3a16f43ec6f96e56f703641e21318b1fe18977221912003d46f45342748e05318628a2e42f11bd3fb42644347d12f4ab3397731ad1cc69a55137f4ba4b93923991ee2700e645b23316113330a2fe5a21610003923ec, 0x5244996d52760264aa02600023471c3ca3a16f94a43ac6ef3ae6f77367751e028e41e1611ee73316100001c18c40b40521946342712001241428a2e42f148e44218b1fe7724431d51bd46f4ab33977344069a37142849c0611ee00001c18c40b, 0x21a4540fe1d44414633fd3fc84b4322a52b10e51a237137f42524302667c2b038536138c17a63162d63324702600084e17a17a00000f3853850004055d267c1b22b000084e00f1b21b200018c40540b01c21a3a12832c129648107139c38c505, 0x40521a2762172654aa48107038c63f26500040b01c45421a0982581d42764aa0c34632171d40004053a148138c52467c29646300040521a3a14100714816332c136167c1d400040540b18c01c3a16f46e53ae6f74074423f649c01701a48948d, 0x4a47113ac6ef1bc3bf3ae6f71f97703a16f91614074423f602649c01701a4891203d148d21a45441e12241b3fc43244143801b01d2a52b137137f7b942540c24340d41141245d1d472308924e2654100c30710ab4aa4812162c153216100001c, 0x79d79e3f03a578978a3ef1d400000b49f79c72b71c77573601079e1614723bf7371d482446a7974734af70471146e39e7036ef3ac1610003bf4a348242a3ac4a46ef1d400040b18c23401c40573677500b49f71c00379d79e3ca039700710, 0x26551007803108f6225060bb27d17b4ee4db4074630004011c440700040107807800041607807800023418c40240418023f25350602508f4f20bb61b6101902650004012d219000084e1900bb00041602502500079979e79d7977890bb059059, 0x1d818903d4261ec3fb45803c14115e0a84184190be0b44b758912914355517b57b58460105900040b23418c01c40240401701a48912021a84d08d45441e12241b3fc4b60584784381a201b01d28a29a4914497b942540c25140d41141245d263, 0x81e8243d23da70548200016100b7373e179e49f0597034823b382470446a79747305900040523440b01c16100b7373e179e79d74949f79c0033ac6ef4a41d43ad40239e79970440446d3af3b33d977978678505946344205328e1c03f346518b, 0x7930004015245240003a63a976c52400016100b49f7370595247033ac6ee6ef3a405900016100b7373e149f52446a6335240007977894733e970463300079e79d82450570471146e42a3d34a346d5240003a44696ef4823ac42a7105050004a3, 0x18c40b2343ad21a84d07f3f784b0b341b43801b0147b948940c45440d24341150141226945d26900023401c79421a3f784b41e01d03a42579400018c40540b01c2343ad0551c001a3f34653fb03a44242603c12f18b7727937940001f2167551, 0x1c43e84d4784b301705848d4894540e177746d21a3f74323894082be84b43841b49743b3fe7a20c307041027625057c63f0ed2296560ed00040112c7a20004ab34a6567a100079426979400040523418c01c26905501a03a44218926900001c, 0x5ef00023401c21a0533f784b01701d42563f00023440b40501c71c3ca3bf3ac6ee0e177746d43e21a84d05307f3f740843201748905841e2a52be37138945444148d2437a10ed47e0c307108c4aa48121652029b6f92b137f67c57c00023440b, 0x2f123300001622f22f0006b228719c5b97a500084e19c19c00001c29d2a36907a300040501c18c23440b42728a44334501248e12346f2fc44203a3891b51114ba4b95ef1011402334945a230a5a200023401246f42d4212701fd1d742b5ef100, 0x2701fd06f1e50fa42b5511001575dd5784d017c03148a01e00040131317c0000160fa0fa00084e17c06f0002344ba4213ff1fd06f05f4e705f0004ba4b906f06f00001c23440b18c28a4433ac72b71c10114023349430a49359032e2db6ae6f9, 0x6ee0e177746d3ad48242a71c3ca3ae70b6f773379478657c63f0551c001a3f32914653fb45803a01248e44242742603c12312f18b77201e28a2e42fc46f47d4434ab3455a269b1ad37136c4284ba4b90ad49c36f7a37a522f23342d4215ef05f, 0x1204424141fe48e18b1bd47d1893f721a4581213bf7033ac6ee4654263fb12f03c46f2e477241303d3ae3ad6f71ad37136c4284ba49c36f7a37a523342105f1fd01f41f7aa1007ab5dd7ad17c7ae48a7af05f00040540b18c01c2343bf7033ac, 0x48242a3ca3ae70b6f77332191203f741442748e44241321a18b77228a2e42fc1894653fb1bd44342603c12f4ab34505f69b3895a242875e3d17501e114d07c05f00040107c07c00007c0984bc07c00040b40518c01c23421942728a4434ab012, 0x3ca42a79901e05f41e1221c041b3fc03a43801b01d01421a84d07f2a52be7b942548943240c57c45437138940d75e2437a14113d10ed41275043c45d14d2580987a24c801e00040518c23440b01c71c72b47201e3bf7033ac6ee0e177746d3ad, 0x3d37043ad39f71a12300049f42a39e81e0fa48246a6330fa0003e13d239e6f771f3cf0fa0003db0e13d370405f00018c01c40b23471c72b4720593bf16100b49f79c0037037793ac3ae6ee0e13ad46d7775246f770b3e178a74379d79e482056, 0x1e114d4ab34507c42837138e69b0ed00040b23401c4051c021a43237112201448945441e03a28e3f648d44101d4253fc2a584d7863bf3ac17c6ee46d7773ad07f2432be38970d7a10ed47e0c307108c4aa48121629b5200ed0003db12317c000, 0x3db0e105f70446e23300040518c23440b01c71c72b47205901e3b43bf16100b49f79c0033b278605f46d7770fa3e17104a471179479d79e0ed6f73ca2191203f741475e42748e44221a18b7723d128a2e42fc1894653fb1bd75044342603c12f, 0x7753e201e00000371c00b49f79c16101e3e37773db0e123379d79e7117033ca4294020393ac8404046ee1246fe7643a17687717553c000b00016100b49f79c72b71c4720593bf01e0ed74323346d0fa01e00049f7773e10fa7107115240fa000, 0x2f146f44316133c27000031c2dc6a816100049d4a00ed0fa0003db3b77340040ed00046d00b3e201e7680e13e38247710594554b87113df05900001e49f79c7037790103ac0393e479d79e1d46e43ca6f774b3c00590003ac3a2718039000776, 0x6e40e127032e46344241305328e1c03f32131fe42746f28a2f144316133927000072d4723aa74232e00001c2343bf71e2701c03fc21a2a52b129a43237137f31366f27000000f36731300040501c18c23440b2191204140124274424131fe28a, 0x1891c03f34653fb45818b1d803d42603c1411ec15e0a84184190b40be4b758914355558517b36f00040523440b01c4024042703d171e3bf46344205328e1891c03f34653fb18b1d842603c1411ec1e115e14d55527000040501c18c23440b3ac, 0x1221c041b3fc28e03a4381a201b01421a84d2a529a3f67b94894320894b648d40c45437131340d41141245d24e2634e725320550a07809151f09100040240450608f06450a62d23f4e700040523440b01c40240442984046d3bf46344205328e, 0x23440b01c18c3ac6e442984046d72d32e09121912041442748e44205318b28a1894653fb1bd1d544342603c31913d3670a842857c00000f2da8193674e73670000163753262e46964e700001631931900040518c40b23401c40240442984041e, 0x5ef7a571e70e3cb0fa00083e83f7a500079c4b83b74290045ef7330007468405ef00079d79e4685a200005946d00b0030e10fa79c4b87037793db05f3ac79d79e7046e43ca3dc74b7688244557997713d970578678527036f71e57c0fa000405, 0x1bd1d546f44342603c33c4ab13d0a842837137f69a57c00005971e00b0fa49f79c01079d79e3dc7687033ac4697186e43ca74b46d5a205f7790031d432e7993ae78678557c32e00071849e7047a600005900b0fa7765a21eb6e47334a03bb3b7, 0x77157c1221c041b3fc43801b01421a84d2a52b17b94894784320894b640c45437137f40d41141245d24e2637a743c43b4974ab33965532e0001421634cc7a700040518c23440b01c21912041401242748e44205318b1fe28a2e42f11894653fb, 0x7790103ac79d79e5a26e43ca4693dc05f74b7187a676832e3bf6ef1d47997713d978678527036f05900018c01c40b2340030fa49f7033ac79c01079e79d46971842984000b3dc7686e43ca74b46d5a205f77905971e32e6ef3ae7867856f73c0, 0x7763c91eb40470e40232e00046d00b0590fa27079d79a3db71f7763c91eb40470e4020590003f04697036ee3ac27000046d00b79b79e7883db71f72e7763c91eb4046ee4024737007990063e43c03ab6f70fa00046d00b0030590fa49f79c703, 0x1221c03fc28e03a01421a84d2a528a2c93f64784323711f62bd3554ab6572bd0000ed3df0fa00000b4a146d0590fa23301e7765a21eb0103b76e47330045ef71e7a53cb70e05900005946d00b0fa32e3f046879c2330fa00046d79d79a3db71f, 0x3f741442748e44221a18b1fc28a3072e41894653fb1bd1f744342603c3554ab17316d32e4283711f669c32e0000bd0b94c632e0004160bd0bd00018c40501c23400349d3bb4a13b75ef7a57003ae49f77e3ec7054a46e63cd4a73c070e83241e, 0x5ef7497a57003ae7054a46e632e1eb6e470e3cb32e0004a149d0fa3b77493bb49f05900b32e7703f03dd79272d3ef32e00040518c23440b01c49d3bb4a13b75ef7a549f0037003ae7054a46e63cd7547703cc7887927803ef4a972d2bd219120, 0x7a900049d46a7884733ba6e76e63cd7a800042a4504a382446a79747376800032e05900b1eb6ee6e473370e42a4a382446a7974737330003e249f3dc3cb78879271e8244557003e47057804a43ab6f57433b273300049f49d00b4a10033bb3b7, 0x76870072c49f49d4a18323ac7a87977707a93db3cd7b26e73a43d27057a80007777783a07b200049f49d4a17a87a97b13cd6e771f4733db3df76c7a80003ef3c56e73a97b03a67987993ee7b100083e7177b00006e66f53ba3b27927803e4, 0x37f67c7b300023401c76476821a3f74084322a52be2b137138937f67c7a800001c18c23440b1c001a3f342728a2e42f14434ab3396b07680003cf71f3db3e177873300005949f32e73372c7687007a86e470e3cb3f07887927a93e44a470532e, 0x44221a18b77228a2e42fc1894651bd1e14433fb4264ab34503c12f14d07c42837138e69b7b600001c2343ac7181221c03fc43801421a84d07f2a52be4784320983713897a17b37b41527a24d37b600006d4d34d300043c43b4977b400001c2b1, 0x1fd1d735c31b5dd7ba00003644844728a0547b800049c0c24be7b70003ac71878675e7947a80008244a342a4a40037003ae6f73ac70e7184a173379e3ca1f97700e17787a87b674f73300040518c23440b01c3ac7187b62191203f741442748e, 0x40b23401c4054194180a90121204424141fe48e18b1bd47d3f721a18945821903d3e22082b62bf51120653e04b04b00001c18c2344053f721a4141204421893fb21942728a4430121fe46f47711f04b42b66a22304b00001c4053ac7b8479, 0x7004a46ef3ae70b3d46f770e3dc79e3cf7a83d071e71878679470f4a12191203f741401242744241321a18b1fe77228a2e41894651fa46f4433fb4264ab03c12f1707b74184190a90997ba04b5392b247744611f35c1a44884941402db59004b, 0x52475071e74304b41e1221c041b3fc28e03a01d01421a84d07f2a53f642548943244148d4543712432b22cf21648107139c36941062e25004b00001c40518c21a3ac47f07039c4aa48118729b08c5202b200018c01c40523440b3e23ac6e4003, 0x4274424131fe28a2e42fc2f446f44333c4ab3456ae00b00001c2341c03fc21a2a52be4323713897b32bf00001c23440b4050598244a342a32e7104a43ac0037006ef3ae70b6f770e7186e44b800b4a17333e23dc3d479e70f3cf71f7a83db3d0, 0x4b03c13ca7648434b184500b00000b46a79747332e4a171070349e63304b00040501c18c23432e05900b4a10038244a342a7007104b83ac4a46e471870e6ef3ae6f704b0103bf79e3dc3ca1f97700e103977874f71e7b64a72bf219120414012, 0x3a53c06f74b50007447283c032e00079d79e00b3b872c3dc4a17a64047977896333c13e53ef6e76fc4b07443ca3bf7644b58437674b18450590003b883504b0004a105932e00b46a78879778947304b3ac6e47187a640249e3e53e940479d, 0x21a84d2a52b13f67b94894784320894b648d40c45437138340d41141245d24e2637a77b432b33965509100040523440b01c18c46d42984009121912041401242748e44205318b1fe28a1894651bd1d546f4433fb42631c03c13d3670a8428091, 0x40523440b01c21912041444205318b1891e44653fb1d51ec42603c15113d15e5554b800040518c01c40b23478272c3dc77546d4298406e76fc3ca76432e3ae3bf78678571e72d4724b576f0916f757c41e1221c041b3fc28e03a43801b014, 0x70305900078272c3dc77546d4024044298403a10913c174357c7443a53e44b56e828b74c0910007823ae3bf78678571e4b857c00023440b18c01c4b81221c041b43801b01484d63f09c7b94890894b640c45440d25b41141245d24e2635064b8, 0x71f05900046a79747309100042a00b4a14507a649e79d79e04b3b883472c3dc05946a7998243a54a346d7753d32337827033e43a14b56f728b74c0590004a149e79d79e00b3b872c3dc04b8347a645042a4020030598244a346d7753d3233091, 0x917000033ae3bd7057927803c057c73300005971809170e70000b71049f3b93f07926e63e43cd4a77057803c057c6330004a471071870e3cb6e475d3b072c3d47527533a457c0004a100342940242a8404040590918244a346d0e15a23b73c9, 0x7bc2202027bb7bb00018c01c4fa0427bb27d6125a31907bc00040518c01c6551ad36c5b768b17b19328520b60c7bb0003c83ce7107a80000596e857c4a478071049f57c0004017857867677a700046d39f7767753d476700005970e718469006, 0x71e77677500670000341e1221c041b3fc28e03a43801d01421a84d07f28a2b13f64254894784320bd48d4544914493832437bb7a21704d67bb00006d4d64d600040b18c23401c43801b7b940c40d41141245d4544781a243c43b7b413e15f339, 0x42618945842728a03d4a10037bc53329d27d20250b60125d26057d64d1091b669a6087bd31e7be00001631e31e00017a2055bb7bd0002342b77742bb5c76901b67bc00084e00f1b61b600018c40501c23440b3ad4a10e13c971f3b774a01e004, 0x77450b5c117957c00084e17917900023440b18c40501c2193f721a4654264141204421894583fb0121fe46f48e03d29d27d20250b60125d57d5811090f860866a2057bf00040b40523418c01c0121204424141fe48e18b1bd47d2193f721a465, 0x471e73374a77677570e46900609170000b0037a757c3c079249f7a83ad7947bb2191203f741403d01242748e44241321a18b1fe1cb28a2f41894651bd1fa46f4433fb45842647d33c03c12f1707b74184194280a908a39b37f7be7bf533209, 0x7c300040518c23440b01c2191203f741442748e44241321a18b1cb28a2f43031894651bd1fa4433fb4267bb03c12f1707b74287c07c17c200037f33969e7c100000f3917c000001634f7bb00040518c40b01c2344a10597180e13c971f3b701e, 0x7004a13c971f3b700471e73357c3e479249f7103ad6e87c241e1221c03fc28e03a43801421a84d07f2b12c63f64784320bd48d3837c07c34d67a27b43397bb65957c00023401c1c021a4327c084d1220144783fc2c611d1740de7b435b7bb65b, 0x4011267c500004221f4fa7c400001621f21f00023401c4a11c084d0bd21a4321220144783fc2b149f71007f4387007c32c67c04d67a27b43397bb6597c300001e3d174c3cf3c879d79e46873300040501c2340597180e101e70e469006091, 0x1ad5b755a19317a17d19757615d00018c01c27d2026125a31907c800001c40518c1a24384730e17a21297c57b43397c61b636c65529d27d2025d47c77c60007c74407c700017a1936087c700040501c18c40b68b28520b6d66182e81905ae7c6, 0x3b700471e0063c03bd72f74a49f7103ad70000341e1221c041b3fc28e03a4381a201b01d01421a84d07f28a2b13f67b94254894784320bd48d40c45449144938340d24341141245d7c37a77947c47c64d617414c15d43c43b7b413e3397c8655, 0x74a71e15d2191203f741403d0127c242748e44241321a18b1fe1cb7a728a2f41894651bd1fa46f7944433fb45842647d33c03c12f1707b74184194280a908a39b37f7be7bf53320977450b5c117900600040501c40b23418c0e101e73371f4a1, 0x7be0003b083557c0003ae6f77053cf3bd71f15d0000597180e170e70000b00301e57c00623a71e3b97103ad6f76e83ae00600040518c40b01c2340597180e177601e77570e46900609170000b4a10033c079279949f73371071f3ad3b73bd004, 0x47c23a17704733a94a87c300001c23440571e72d4a73c672f7bf41e1221c03fc28e03a01421a2be2b13f648943248d3893836887c200040501c18c23440b2191204140124274424131fe28a2fc2f446f44333c3456ba7bf00070b83470d57c, 0x71e72d4a73c672f76815d00040501c23476821a3f784b4084320142a52b137137f48967e76800063300646d0597183ad70000b4a100315d7c315d0000060597180e109170000b4a10033ad15d7c33d23e472f0060003ad6e87be7053cf71f3b7, 0x3ce7c30007967973a763300001c23440b3ad41e1221c041b03a01d01421a84d07f08d4254894542432514fa15d00005971809170000363300646d15d3d23e43ae72f0060006330060597183ad00b4a10037056f73cf15d3a23e10ed5247433be, 0x74315d2191203f741444221a1894653fb42603c7b01f900018b7b07c67177187193ac3443c06333c76f63af3eb46e7057c37b000012c12f7177170001d513d5497c60007727b01c97187193443c06333c76f63af3eb70546e7c37b00007036f5, 0x40501c18c23471e28b3d17ca7772bf2191204140124274424131fe28a2e42f42fc46f44333c4ab3456ae7cb0000e17c87c97ca00072d4723a976e7c90007526fc3ad39f71a7c800040540b01c2347183ad0916e874a7443c06f828b3ca71e1f9, 0x57c7cd7803cc83883a75475283c7cd00083d3b07cd0003d13c923a1f900000618800b79d79e04b05900000b00305970071870e00649d79e71004b3b84693ad83472c3dc3a11f93ae6f77cb3bf7434735247990e17cc00600071f72e3c77cc000, 0x7007100fa7d004b3cb7887927cf3c07cd75d7880004a10590063ac00b1881be3b75ef7a57100fa7006e61f98358367ce7cf3cc83883a75475283c7d07d000083b7d07018323a07d000083d3d47d00007887923e47cf00077e7cd7ce000835836, 0x300b0061883ac1be6e60591f94a778849f71042940249e8404043b784371f4b10e10060004a10063ac00b1881be6e60591f98327886e771f0910e182446d7b24a33a442a7057003d27880000063ac00b1881be6e64a10591f94a73b75ef7a5, 0x4e04e00040501c4586652062802aa51148a66820804e53f04e00041604e04e00001c4a100329d2a37a31b638f5c569329978800040129929900000f38f38f0003ae3e472f05900000640242a4044a384382476376446a3c247379600b0004a1, 0x7d100001634b34b00023440b40518c01c28a4434ab7cf6682877d00002e44ab6b77cf00018c40b01c2344052193f721a4654141204421893fb03c0121fe48e18b1bd47d45842728a03d1b638f5510d45c729969366821122f64f64f00040b6b0, 0x1203f741403d01242748e44221a18b1fe1cb28a2e41894651bd1fa4433fb42647d4ab03c12f1707b74184194280a909939b78804e33864f7d032d7d148a0322894be6900792c35447d200041603203200040b18c41334b32f6a04941991a55fe, 0x28720e0d82994de0de28957a7d400023440528e3f66851b86025d034b1cc5ff7d300023428e1d21dd5575601321e55635570004384a17a21704d64d600040518c23440b01c6e73ad3ac70b3d47860063c274171e3b16f73a879e49f4a1003219, 0x23440501c18c00349f41e1c01220144897d328728e3f684d47844901d43803a7d40d87d55ad5661967d40004011c77d500001c1c012201448941e49f4a10037d47d37d400040523418c01c41e03a28e3f61c084d1220144784911a24383fc, 0x3a879e7004a10037d241e1221c041b3fc28e03a43801b01d01421a84d07f2a53f67b94894784320bd40c45449144937140d41141245d2714d643c43b7b415f14e35b5577d32877d446c3776c534b5ff6c219937700040b2ed2e36d06d3377377, 0x991f639b7882bc2c42aa53d5310802bc00041608008000040b18c01c2344051c001201a44205503a1fe48e18b1bd47d46f71e6686933282af4775392bc2bc00040540b23401c18c6e749f7103ad3ac70b3d47860063c274171e3b170e3ca70f, 0x3a42548905847868542649127d2022436126d32d85310004012d82d800040b18c01c2344053ca79e0063c27416e749f4a10551c001a3f329146543e03a01248e4424274263fb18b1fe1cb28a03c12f1bd1fa44317047d3557b74184194280a9, 0x70f3a879e4a137772f2bc21a84d07f5313f784b0bd1ad41e43801d0144d603a05847843c43b7b448d44915f14e35b3550605576024e87d52bc00023440518c01c40b3ad4a100321a84d07f3f784b4084320bd41e41b1a201d01428a2c91f64d6, 0x41645e45e00045e4b447045e00018c40540b23401c37721a0551c001a3f346543e03a48e4424263fb18b1cb03c12f1bd1fa1704287b737700001c2343f743237700001c2340037000596e749f7103ad3ac70b3d47860063c274171e3b170e3ca]
private def c_0_2 : List Nat := [0x1bd1fa4430a90991704ab0887d004e64f32d33848a7d10322894be6900792c354404e00023401c41843e4581c001229149f4a100329d2024b408808153d5412af08800001c2341c00123f303d46550820625353d50f0ae4b40004160ae0ae000, 0x28e4a17d41dd5601961e55a85642800d45d408800040b18c40523401c4a16e779e3773ad3ac70b3d47860063c274171e3b16f73a849f0030551c001a3f329146543e03a03d01248e4424270734263fb18b1fe1cb39b28a2e441841903c12f45e, 0x1b01d0144d62a503a7b905847843c43b4267b440c49144915f14e35b40d41141245d27108846c28917b1941da1af5a82912f55665ac16404e00006f1961b260b29100023418c03a28e5601961e55a85642e91645ad28900023418c40541e03a, 0x7683c072f08800001c40b23418c6e70e149f46d4b100b7103a25243ac70e3ad7000064a10036f84a700876475071e3c23ca74179e70f3be3e13a877877776c05970b3b13d47867942bc74a37737104e21a84d07f3f784b4080bd41e41b4381a2, 0x2444817b34e850136936c4ae02e60632d00040b4264663d21af6f72bc00001c2341221c03fc01443c43b3f821a2be2b147849743234a33938937f6581af0006e746d4b100b7103ac70e3ad7000060037787773dc70f0883a87890880000596f7, 0x3fc17628e03a1a201421a84d07f2be2b13f642548947843244148d45449144938937f24332d4aa21624f18747f4fa0713720224816d029b02552345e00041602202200040b40523421a3ac6ef7be6f770b0c307008b41049947f4fa2172a6179, 0x28520b60c64d25653100001c4403765082c320b69364d2115080006902112af64d4b450800017e22a5bb4b400001622a22a00084e17e17e00000f37637600038e37f69d46500023401c18c40540b6e73ad3ac3d26f77686ef7be41e1221c041b, 0x3b170e3b87273ca74a2bc4a145e2191203f741403d01246642748e44221a18b1fe1cb28a2f12fc1bd18944347d3fb45834533903c12f4654ba4b93995081b639255178611513241f5491d645e0005085316902112af64d65922a50800018c01c, 0x6ef41f4881fd1a41d61011507b85c149459427c53100040501c2344663f721a4141204421893fb03c1b639255178611513241f5491d650800040b40518c01c2346e70e146d4b100b7103ad3ac7000883d270b0036f77686ef3a20067be3a872d, 0x6d00f17549348e03830a06e48d4530e247a3f701d17610311e42644b2771a346044f4201860380001750e21a34213fc41e0e54060e200043f44a0e21894060e200018c01c40523440b3f721a4141204421893fb21942728a4430121fe46f413, 0x23440b3ad3ac0e146d3d270b6ef3a20067be3a872d3b13ca3b874a6f72bc4a10032191203f741401242748e44221a18b1fe1cb28a2f12fc1bd18946f44347d3fb34512f4654ba4b93995087a35311751004210381fd1e34945e131b06e000416, 0x63ad3ac0e146d3d26ef7be3a872d3b86f72bc00306e41e1221c041b3fc17628e03a1a201421a84d07f2be2b13f642548947843244148d45449144938937f24365832d0e24aa18721627624f07147f64037206e0000162260e200040501c18c, 0x74e3dc06e33944328a2be48f38910321942704e00023440b01c18c4053ad6f72b13ac6ef7be41e1221c041b17612528e03a1a201421a84d07f4543f642547824344148d49144932d4aa18721607109b48152329b10300023440b01c18c4053a2, 0x1033bf54911e00013d0041030004a170077942a23381e46d0880004a17107034022334044b184306e00023418c01c49f0060036e70e146d4b100b7007103ac3ad3a270e52404e0883e13d22bc79e78a6f77686ef7be3b83a872772d3ca45e750, 0x3af3b33ca4044b06fe8433a84b17891ec15e8453c055c0a83d941841970b7861a30be0b47984b758912911e57d2262770004011782260007857863e61a300040b40523401c4663f721a4141204421893fb03c4261cb12f3ad11e1250000361d8, 0x44a00040484343f00035d3ed3533066bd4200002777794753b327700018c01c40540b2344a10043b779e79d3f721a4141204421893fb4664261411d83bf03c21942728a4433394580121fe46f2f118b41303d0060033ac1257187a66fc161402, 0x3f721a4141204421893fb03c21942728a4433392f142618b3ac4a100346d4b143f4027187174a403977270e0ed7347c679e4ab2e47cb3dc7782fc3456ae44b00001c18c23440b28a4433ac0064a12334204b143f4024a403970b72d3ec3a870d, 0x4023ca84043f6fe1d513d8453a88210a878972d4283e337f4604ab2e437169a27700072f72083e42a3a544f46d82001e3e439f70545e3d73d37867857c33ac6ef7be3b03a17394600006f67043cf45e00081f81e44f00040b40501c23418c466, 0x1c37f2b12a537144b44b00032b33965544b00015e13d4cc44a00040540b23401c18c06e3ac0880064a10032191203f741401246642748e44241321a18b1fe42628a2f11bd18946f4433fb33903c27744a44b0e13db05f7186fc79d79e4b0429, 0x84d01447844903a49148945444121a43201d4253fc2b11a206e3ac0064a10030e13db05f2634b67187a66fc79d79e4294023ca8404046fe24e0893a87893c044a7b444b72f3e33d972d1a379826546350a07808f4fa50620122617b4dc265000, 0x72d3a13e375527700006e3ac0880064a100327726546d4b143f4027184a403970e0ed79e1bc3c04632bf3bf7cb7783dc2650003ac72f15d6ef3d272d7be3a846300040b40518c01c23427741b12243801b7b940c40d41141245d41e28e3f61c0, 0x2777637644633db3e13b73bd73504e00079d79e3ca46300004e49f0064a106e3ac2652770576e87207187a649e6fc1d439e3d979d79e3ca46d72805f3b81a374227700049f04e26506e3ac0880060033bd3ae3bf79d79e6f73ad6fc3ca6fe3a8, 0x3ac70e3ca70f3a873f4a474a00341e1221c041b3fc28e03a1a201d01421a84d07f28a3f64254894780bd4544914494d624343c43b7b47c414e13e35548f0bb6b62d817961248f00023440528e3f65f35561da48f0007867853b02770004a104e, 0x42705428a5490c71375c15542001845836330003c83cf78a6020008326335570007187193ac6333c76f63e53eb46e7057c35080004161c21c20007a44524b700018a1bf1bf00006d40e40e00023401c40540b18c4a14633b70040066e65ef7a5, 0x40601f1021fe1893fb18b03d18603c1a84541c247d42705428a3d17236027133b87a03c979e6331791d15540db1375c957d20064000084e1d11d10004441bf30b7a41224b70e40123fd21a40601f1021fe1893fb18b03d18603c1a84541c247d, 0x3dd1590004441bf30b7a41224b70e40123fd21a40601f1021fe1894530547133b83dd7a07896330bb1d155414713715959d58f2d51590003396e67a87057134207033cb3dd75264f00055774674974a6ed4441bf30b7a41224b70e40123fd21a, 0x58857d23c64000055776a79779674674974a6ed64015915900015964f3c870e70f3b81590007137153b864f0004441bf30b7a41224b74270e40123fd21a40601f1020542f13ee72d28a4431fe18945346f1a864f3a17543c27c81593c870e789, 0x40601f1021893fb1a818b03d18642603c72072f7cc7b00047467356ed1fe4541c247d42705428a5081c97173a679679776a5571596f800728b3c276276414d1e16405490c71315c154a2931e55cf0070004447a41224b703d1791cc54a153131, 0x71e3e43ac77201e71871715915313154917958857d23c0070004441bf30b7a41224b70e40123fd21a40601f1021fe1893fb18b03d18603c1a84541c247d42705428a55117e1cc5815492000c75c11590004441bf30b7a41224b70e40123fd21a, 0x3a077812655c06f1966231260003ab7186f61883e53eb78678557c6ed00048a7af64000076a01e3ef76923c00072072f7cc4441bf30b7a41224b73fd21a0e401240601f1021893fb18b03d18603c1a84267b06ed7350047460073c028b6f2344, 0x47d46f35d4530136e63d13c672d01e15374e55c1790bb1d55887350e22096690ca20557374e00001e19806f1e562317a2055bb74e0000160f70f700072f7204a43443c023c7cc03c4260137170c50e77187195573c76ed6607497372051d513d, 0x3fd21a40601f1020542f128a4433391a818b03d18645442615355c06f1961b21e57bd60b57662310e7880001310f74441bf30b7a40d31224b74277200e40123fd21a40601f1020542f128a44333972f7cc1fe1893fb18b03d18603c1a84541c2, 0x7ab7ad7ae64042705428a44346f35d01310b0ca69a60831e17a7bd5e02b630d66978800000f10b10b00072f7203c023c7cc4441bf30b7a44b71220e401201f1023fd21a40613174e7881d874e0000f74441bf30b7a40d31224b74277200e4012, 0x123fd21a40601f1020542f128a4433397cc18b1d81790bb1ad1d51cc6e67353d178854a7a34400eb69a7880000160eb0eb00057354a17a7a30004441bf30b7a41224b70e401201f3fd21a4061021893fb18b03d18603c1a84541c21fe47d7aa, 0x4441bf30b7a41224b70e40123fd21a40601f1020540c70eb1077af7b319917e57717a2055b77b300054a44017a69a2dd57722a25c24469e6393857b300010b0ca6557af00000f10710700074e72f7203c023c4441bf30b7a41224b74270e4, 0x4b710b0ca69d60b33e0f417a7bd58829d21f5b710b00001633e33e0004441bf30b7a41224b74277200e40123fd21a40601f1020542f128a44333955c1100cf0f45cf20227d7cb10b0ca65811000054657317a7cb0000160f40f400000f110110, 0x3f74211c147a46f3fb10101800084e1dc1dc0003b07016f33d03cb7547033d674e00072f7203c023c4441bf30b7a41224b74270e40123fd21a40601f1020542f128a44333974e7887b311006f1961b21e510b54644017a60b10b0004447a4122, 0x1f1020542f111054606f1961b244017a60b1100003d04441bf30b4b77a41220e44270123fd21a40601f10205428a4431fe46f35d1894533fb18b1a803d14714f54e41f42b1841dc1a41fd58d49301822c5f914700006d03601101818944c48e, 0xe44270123fd21a40601f10205428a44333914711054a1371dc54e1100004441bf30b7a41224b74277200e40123fd21a40601f1020542f118b1101790bb1d57a374a7491d07847833b01100004441bf30b7a41224b74277200e40123fd21a406, 0x7200074a43443c023c7cc4441bf30b7a41224b71a80e40123fd21a40618b03d01f1021864261893fb10b7087003c84751f53b33ed46e6e63af3e53d13c674a74955772d74e7067803d53b875279f11016b10b0007203c84441bf30b4b77a4122, 0x4270e40123fd21a40601f1020542f128a4433397cc1893fb18b03d18603c1a84541c21fe47d7aa7ab7ad7ae64046f35d42601312610b1c91c77187195573c716d6ed7497371d513d3a07781c45590cf0f45cf66920227d0ca20557300700072f, 0x44207318b1fe77242628a3071bd39b41841940e44347d7bc0991213550ca0354d605207953a5402aa03500040105205200041607405200001c18c23428a4430350526a10350004010070ca00072f7200074a43443c023c4441bf30b7a41224b7, 0x2aa07400050750e25307400040b01c18c23440504e7630067643c271f4a14633b70045ef7a56fb4a76e63ac70e3ca70f3a873f47376e71e3a13770084a47003bd74a01076249f00377872f0591f670b2773d548f2191203f741401246642748e, 0x6e65ef7a53ac70e3ca70f3a873f3bd74a01074d7000353d227700376221903d0123f721a4141204421894666fb37748e07340e1fe18b1bd47d41841909908a0740ae0784263fb03c7177944d64d30a70cb53a53e2b60ca00001c074202530535, 0x7620032191203f741403d01246648e44221a07318b1fe7724261bd1891fa41841940e47d3fb09908a12103c7171700740780ae0ca4be0cf1530d30a71314d753e0cb0a70004011590cf00040b23440501c4a104e71f7637644633b70040064a7, 0x23401c18c03a0ca2875a50bb55655d1da0cf00023440518c28e68e1b85d655d06f1960bb1ad1796090ca00023440b01c40504e71f4a17637644633b70045ef7a56fb4a76e674d7000353d23bd74a0102777940063ac70e3ca70f3a873f3774a4, 0x4633b70103bd0045ef74a6e671e7a53ac7004a470e0086fb3ca37770f3a873f47376e0353d238970b2773d50a741e1221c03fc28e03a4381a201d01484d07f2be3f64894780bd4914494d643c43b14e13e0cf1291644d30255a05ac2dd008000, 0x3b73a800472d0cf0003ac70e0063ee3a93a876e70f3dc0357540a70008328343ca04b6e403500071f6f60107107183ac0100004a100342940249e84043f5a23af4b184546e4b001000023401c40518c04e71f0064a10034a774d7637647623c2, 0x4aa52302718710b00001c2344053ac41e03a28e3f648d4411c012201448901d4251a26882b036138b17a47f63221610b0004012410f400023401c4051c021a4321220144893fc3d23892be6f72b137f6880d30003ac70e0064a146901e5a270f, 0x596f72b137f3c072f3bd2a537179e10b0357be7546e402602600023440540b01c18c3ac1c012201448945441b43801b7b940c40d41141245d0f484d49c41e03a28e3f648d44121a3a17547784637c810b2832962c066f47f3613690706d549b, 0x3fb03c7a218b10b7c63ae1ee6f71100004011c910b00004e71f4a100302642942a8403b75a24a382446a78a47302600004e71f49f7100a70263bf15d02600023401c04e00870049f7104a471f0cf0d33ac70e1c021a43241e28e3fc00378972d, 0x3fb03c7a245821942728a4430121fe46f18b10b48e1bd03d73f1263ae2e44ab6f72f13391e07731ad1791cc69a55137f37613542864349c08e1374c71470004012401370006ef74a3b812600040501c40b2344a44664263f721a414120442189, 0x12572d1107893ac70e4a43f721a41412044218945821942728a4430121fe46f18b10b4663bd3ae2e44ab79e6f71472f13391e07731ad17969a37664322f26725269c62530014700040501c40b18c23412572d3ac4664263f721a414120442189, 0x3b75a24a382446a78a47300800040501c23418c40b49f04e00801002621942728a4430121204424141fe46f71f7104a40cf0a712578972d1476e83c02f133972f2fc3496ba02600001c40523440b18c00304e71f00849f0100267007100cf0a7, 0x1c2b622c00001c18c2831c70007977963ee15300046a0914734767961470003e470b3ad3a502604e0003443c002600071f3b34756f63bf77547346a49a3ab3e47050083da7371be3b118870b01000049f4a100304e71f00801002642942a840, 0x49a50740e47a0004175075070004055d250700044e49a49a00040b6d649a00018c01c28548f0004961c722c24137740e1b644c47a00041744c44c0004055d444c00018c19340e00044e37737700040568b37700044e24124100040b6d5241000, 0x5d468b68b00040b42668b0004664575d400023542f42f00041a4301bd42f00041a42f41a00040b48e41a00041a5d484d2352350005d441a68b41a00043644968b0003f25d45d400023418b5d40003f949237f47a53000047a1b238537748f22c, 0x39d45739d00023510b10b00043010b10b0004677a27bc0007a31417b30007a37a300042e3fb7a30006ba76000478800068b6d549c0896d67600002356d66d60004306d66d60004676d66d60004017606d600046713d6d50004303f21d86ba000, 0x800837cb55c1e51e94eb7d100084e1e91e900046155c55c00023455c55c00015a7c84d47cb0004671547c800046715a15a00041608308300048049c02103f42869736b45700041a36b36b00039d03f03f00029002102100039d021021000, 0x7d67d60001c17d446f7d60007d47d40003f22137d40001c11c100043041a3f21c11c100068b7bc10b42f7011a370b4576d60807d10847a07d255c7c84d44bd15b1f47d315b0004617d37d30002344217d30003f21f41f40001e51e94eb7d2, 0x34401000001076e71f3b34756f63bf00477573777772f3be1be3b17391887013b904e0911471533c278975e3c853048042f68b6ba7884843397b341842837f15b42015b0007d64204200002904204200007d742042000040b4204200000557d7, 0x43f7d94027947a86eb7057683a472f7da0008196eb6eb00072e71f3c57d90000107d86f66e73b346e3af3d37340100000e146d7773a415b7053ed3d24757d80000083da15b00071f7754743b36f647501076e15b3d24874760063da7053ad39e, 0x4857e37e300040b6b07e30004317e27e200018c7c77e20003f21d77e100018c0bb7e00004311797df0007a316b16b0003f24301f51f50000e13a47dd7de0007783dc7777dd0003a415b7057dc0007477483be7db0004b171e72d7344a73c63af, 0x68b7bc48033948410b42f7e64184194280ba37f4574bd5360805360004bb7e74db5362995360004055365360004670c87e70001c17d447d7e60007273b27db1ad7df7e07e17e27e37e43215f97e50007d63213210004303f24850187e4000, 0x46716416400006d4d54d50007e526d26d0001a626d26d0007e57e50000e57e57e50004224257e50000e50e50004372360e50e50003f40e50e50004330f40f40001a60f40f40003b346e48068b10b4841f516b3397bc7e553649c0b34bd536, 0x4c74f50837e90002154f54f50002344f54f50002351cd7ea0000df4d51647e81677e97d555e7e90002357d57d500028d4230df4d51677e816455e4bb19d0225a67e900040b5a65a600023519d19d00041755e55e0004671671670004671327e8, 0x7bc7eb7b43397ec00028d0df3f97bc0c61067b465231d7eb0001a731d31d0003f41061060002360c60c60003f40c60c600028d4237e94c91677e81647eb55e7d519d4bb5a60227e90007df1d11cc4c74f50837eb0000df4d57e97e87df1d17ea, 0x7ed31d4ab6517ee0002367ed7ed00001c2a57ed0002367e97e900001c29a7e900043a3743740003ed7053ad3b371f7db46e43f76840272f3ab02646a0917963c27273b27807de79f70e53684d3f90f426d49c0b77e937f7ec53600049228d0df, 0x48042f68b10b1f516b2da7f03197bc7f242849c0b34bd5360007f136b3716967f20002907f17f100018c2e47f10007d632a7f00002902da2da00018c2da2da0003b37db46e84d3f90df28d0f43747e926d49c0b73137ee7b47bc1674c97ef000, 0x8248288267f50004018297f400047146d0103ed46e7da3b37db71f7dc5368407354297683447945360003b37db3ed4b17781eb5360083b63c872f1477f36ef70b3b15360003ad3a53447f30003b37db46e3ed7053ad5361473443a572f7ef, 0x1484d08d63f7b94890984b640c45440d25141141245d25826350614100040523440b01c12041446644205318b1d84261891ec1e13fb03c14115e14d5551410003d90597f800070040242a40481e8207f68238247f70004a13c946a78a3c17f6, 0x7124036f57f97fa3c97fb79c3b63cf7207fc00079f7133c93ad7127fb0007127183f181983e83f79f8408413b74036e73c97fa0006e671e3a37f900070283457c4b80001247857864b814171e14100023440b18c01c1411221c041b43801b, 0x1c2344051221c03fc01421a29a2a54894323713136717fc00071983e83f8198408418328346e76f06ee4b83be57c3b86f471279a70d7133f13cf6e83ae3b677979a0007126e77fc3d03d13cd7657033c97fb79a3b67203a33e172d72e3c579a, 0x2db18f2d74947cf35c01831b32f1fd5e17ff00023418c40b01c28a4432e432621b3126117d02027fe00001631231200001621b21b00040501c23440b18c7fc2191204140124274424131fe28a2dc46f44332631c7fd0000163262e46a4326000, 0x1c40518c40b18d2d72795c06710bb3636d380000000f36336300084e18d18d00040501c23440b18c4a14024043c946379e79d42a7f68244a346846d23346979a3ac00600321912041401246642744241305318b1fe28a1891e146f4434587fe, 0xac63f28a2a53f67b948947843209840c45449144937140d26641141245d2588003632dd02280250622624461880300018c40501c4298400bb2dd0225c05061ff24461880200040b18c01c4056c980136328768536300040b6d36c9363801000, 0x2dd02245d2582638025062262446187ff00040501c40b23418c4a14024043c979d79e00342984042a7f68244a346d46805f2334697047f81410061a37413b878579a7868214603a171d7fd7ff41e1221c041b3fc28e03a4381a201b01421a84d, 0x79d79e00342984042a7f68244a346d46805f2334697047f81410061a37413b87867857fd6f73d174c4b576f3dc71d7ff41e1221c041b3fc28e03a4381a201b01421a84d28a2a53f67b94894784320984b640c45449144937140d800411363412, 0x24b5d04ce28720e14c14357a52d00084e1d91d90000034024047f64a13c979e79d42a8244a34684697047f83a54b56f73d13c774c7ff3e380200042a4024047f68244a38037ff72f7203c03d174c7ff00040501c40b18c2348034a14024043c9, 0x4024043c979e79d42a7f68244a346846d23305f00346970449f0887f878678505348945421a3f741b84b43801b7b940c40d41141245d26325841e28e01784d0584784914082b11a24b60987033c17ff4298401410bb0222e34df52d5061d90d2, 0x84a14024043c979e79d42a7f68244a346846d23305f00346970449f0887f878678505301784d05848d4082b14890984b500670342984014179a3a83c17ff3e372d52d3631ad0604df1d95d04f229807851f80300023440b40518c01c0084a1, 0x342984005f4697040887f814178579a3a83c17ff3e372d1a374178621a84d0533f784b43201748905847841e41b4381a201b37f45444148d4917b940c40d41141245d25880327d2a620247f3728016082e980100040523401c21a3f741e28e, 0x40b4056a466831280700040b80561117921f5b780600022680321b5b480500018c40b01c42984027d2020c861157322680321b2055b480400040120080300040b23418c01c40500649f4a10084024043c979e79d42a7f68244a346846d233703, 0x3e372d1a37413b83ac8010551c001a3f343e03a03d01246648e4424273fb45818b1fe4261bd1ec28a2f103c1e146f15e14d47d4433398048061922e555549313f0ee35c41f4881fd12e5eb59446380100001c8062052a98070ee21f573806000, 0x14d4431fd33941f5b413f20555580780800003641e3f721a2390131204421894580540bb17957380700040518c01c40b23400649f4a10084024043c979e79d42a7f68244a346846d23370300342984005f4697040887f814178579a3a83c17ff, 0x49144928e7b902040c4dc40d1d917a1dd4115c84120de45d56c2631291434ce55316380100040102002000041602002000040540b18c23401c0551c001a3f343e03a2db0124664424273fb45818b1fe4944261ec28a2f103c1e146f01831b15e, 0x1c18c40523400649f4a10084024043c979e79d42a7f68244a346846d23370300342984005f4697040887f814178579a3a83c17ff3e372d1a374178680118d27980821a84d0533f784b4080984b601748905847841e41b4381a201b01d2b1454, 0x5531931c600084e1c619300023401c18c40b41e28e4024043c13c918d2d719002011d4dc27f19314d1435ad5b27c519f55311d0005a84bc7c519300018c41e1934401d91dd60b56c1121434ce11d0000de11d67a0de0007427283b080900040b, 0x31345449144928e7b90de40c40d41141245d25826311d1284ce1637c559c2ed19f17855305800040117817800017818e57017800023418c40b41e28e4024043c13c914d1431c612856c19c5b25ad2fa12800056c5661ea56c00040b59c19f56d, 0x580004010c54080004050ee0c865e2210005551c61791c600018c01c40b46603d5555850bb20518e6118051c600001622118e00001c18c40523440b3e32334024043c921a84d0533f784b4084320984b601748905847841e41b43801b01d29a, 0x5f4697040887f814178579a3a83c17ff3e372d1a37417863ac74c4b58016e88094630580551c001a3f343e03a01246648e4424273fb45818b1fe4261bd1ec28a2dc03c1e146f15e14d47d44331c1c613f0c822141f7741a41d65ca27f408594, 0x1a41012f34942f30003ac41e2130541891fe0111ca3f718d46f45342121a3fb12e10117544d41f35d1a44942f343e0001753d01502f35942f300040540b23401c18c00649f4a10084024043c979e79d42a7f68244a346846d233703003429840, 0x48e44241305318b1fe43e42628a2dc1bd1891e41ec46f15e44347d45831c2f35550bb1791cc1d66a461156544641f31e8030d55b52f300001c18c40523440b4141204421893fb0121fe18b48e1bd47d21942728a44346f41313f22141f488408, 0x3a01b01421a84d09c63f29a3f67b94894784324b640c45449144931340d25b0de41141245d2634ce1637c543e59c2ed19f1785530de00018c40240418d0205534bc1dd43e00040501c18c40b2343d179a3ac42984021912041403d012466427, 0x143f83f647849144912818d2d71905b25ad19f7c555305800018c01c40523440b00649f4a10084024043c979e79d42a7f68244a346846d23370300342984005f4697040887f814178579a3a87ff3e372d1a37417862f341e1221c041b3fc28e, 0x4664298401413c10587fe0de00001c23440518c40b0084a14024043c979d79e3c100342984042a7f68244a346d46805f23346970449f0887f81410061a37413b80583d17286e87037ff3e378579a3a80de14d14314842646641e12228e03a01d, 0x7047f81a38027983c17ff3e34298401410587fd6f73d174c78579a3a872d2707861200de05318d2798080530004052344670084a14024043c979e79d42a7f68244a346846d23305f00346970449f0887f8786785120053414442189458219427, 0x4a346d46946805f2337040887037f81a31418027983c10587ff7fd3e36f73d174c05341e1221c03fc28e01421a2a548943252d37180036305300046723418c01c42a0084024047f68244a34a13c979e79d46849f08846d23370305f006003469, 0x40b46723441e1221c041b17603a01b01484d4257b948909840c45440d2434110de41225845d17600001c4671c084d49c1527a24c80de0003d20590880006f76e83ae05800046701c23400849f0064a100342940242a8404043c979d79e7f6824, 0x2804669d3f800001c4194580064a14bc07507936351120853953f2aa3f800025625351d36300046740b40501c18c2343a20e13d175046d2bc14d7a217621912041442748e44218b1cb28a2fc2f11bd1e144307c3453394284652bc00001c18c, 0x5349f7103ac70e0083cf79e7181bc0e17dd0033a23d175046d7b65053b87004a42bc6f846371d0063d27be3a84732191203f741403d01246642748e44221a18b0fe1cb42628a2fc1bd1891e114d7a244347d07c3454184194280be38438e3f8, 0x2bc6f846371d3f841e1221c03fc17628e03a01d01421a84d2be43c43b3f647843209849c49749144938934533d1274d30ce10f6583f800023440546718c28e3f603a12912744d1965f65661da1270005ad6b92e944d00040540b01c18c467234, 0x7a217614272308924e4c75050003ac6ef3b87be7393a83a172d12515d4b500005349f7103ac7184a47000033f80576f73ae3f800040501c23405349f7103ac7180e146d3a270e4a47000080060033d13cf75079e1bc7dd7b63d25053b87be3a8, 0x63f20a17d0e25675b81b819c1800bb17960a7fe00040b4ce0295ae5762e963f00041602902900023401c1c021a4323fc0ce10f65552d00040b18c01c23446741b12201b7b940c40d41141245d01d41e03a4251c001448945424384d49c3bf3d1, 0x54580000007808f4bc7ff00040501c40b23446718c3d13ac71847372e3bf71e41e1221c041b3fc28e03a1a201b01d01421a84d2a53f64257b948947843249c44140c45449144937140d41141245d5057b432b33d44b76209825852d4d31297c5, 0x46701c40500300805349f7107004a40583ac7183cf1bc3f847372e0cf70e79e7dd0060884b57fe3f721a4141204421894580120fe18b48e1bd47d4664267a21cb21903d3bf3d14a114d1e107c4184194280be3843717ff36363c20267d2af2aa, 0x21a84d4257b948949c08940c45440d2434114fa41224e45d8000007624a40583ac7183bf2bf71e7231107fe00000305370049f7103ac7180084a40583cf1bc3f847372e0cf08879e3d170e0067dd4b53bf71e7fe8007627231104b500040b234, 0x50501421a84d2be2a543c43b47843249738937134532b6568010003ac1267fe80000046723440b40580012041446644218b1cb4267c67a27fe0003ac7184a47627fe12680012511071e11000001c18c40b46723441e1221c041b03a01b01d014, 0x40b01c18c46723400800305370049f7104a40583cf79e3d13ac70e7184733f872e0cf4b51108003bf71e80121912041401246642748e44218b0fe1cb42628a2fc2e41bd1e146f7a214d44334907c4ab42838937169b11000001c2341221c03fc, 0x43c43b4257b947843249c24349740c44b40d76241109841245d2584b580100008924e4f74b50003d13bf71e3ac7183f81ee7621ee00040523440b46712041446644218b1cb4261d51e17a213d14d5463f80003ac73f3ee3a873d7be2fc000405, 0x3ac68220a2832962c04ce6d20aa02252080a0003a23a17388080002c238d6822c200040b18c01c46723400305370049f7103ac7180084a40583cf1bc70e79e4690881103d10068003bf2fc1ee41e1221c041b3fc50503a01b01d01421a84d426, 0x45d2580037004a40583fc2a521a4323714781767b433d4ab52d4c828e3f644949148d4418013cf1bc70e79e46908870b1103d100671e2fc0392c27cc7dd7987c53e670d8083b880a1b20664c24ce19420a6af5ce0bb06600040518c01c40b736, 0x44903a49101d8011107181bc0064a172e7cc3a95247987c516e56c19c5b15ad2fa80a0003ac7184690e17b67dd7b600040b23401c46740518c1c084d00809812201d41e03a42549f0537103ac71801448945424349c41b01b7b940c40d411412, 0x8013cf1bc70e79e46908870b1100062a53714ab52d4c80667b67cc80a7983e670d8083be2b22cf21648107139c36941062e25006600023440501c46718c12243b00800305370049f7104a40583cf79e3ac70e43c17141e28e3f61c084d014478, 0x80876c0e17cc80a72f4c83452be3890ce10f65806600018c46723440b01c40500800305370049f7104a40581220141c084d4783ac7181767b433d48945441b01b7b940c40d41141245d25809801d41e03a42524328e3f648d44149c21a4323fc, 0x71e72d7d925000040b18c46723401c41b12201b7b940c40d41141245d01d41e03a42549f0537103ac7181c001448945424384d49c21a4324783fc8010037000084a40583cf1bc70e79e4690881100060981762587b433d0666ef3b87be3a8, 0x24f29b63922517a4b45bf6184ae80a00001c40b1c012201448945484d4783390452257b40de32d00018c01c40540b0583d176245424384d49c28a21a4693ac1266ef72f3b82bc2be38980825032d7504aa21624f47f4fa3720226d26121902bc, 0x19f1cc5ff32400001c40b18c40548945484d47821a0886822082832b66d20bb2dd80a47f2cf48136966f77446c80b24421f50165506722563180a00041606706700063922525265563e31e38f65980b00040b01c40548945421a07039c4aa481, 0x71870e0583cf79e1bc46908880141b3fc1a201d41e03a42548921a43228e3f644148d4914490663d17623c070b0061107983e670d2bc2b13712a537f45424332d6554ab4b231e2bf7dd0e11a349c28a4a13b180a3851b26593242852b66c25ce, 0x41e03a42501448928e3f644148d84d4784914493c070b0061107983e670d2bc3712a537f45424332d65521f2bf7dd0e149c3247363dc7382b22cf21648139c36962e2b200040b23418c01c4051c084d12201447800300805370049f7104a43ac]
private def c_0_3 : List Nat := [0x7dd0e132d65521f2b271e8083b873632447f07038b4aa6822642b680b0660004053ac2cf21648139c36962e32400040b23401c4050031221a205370049f7104a40583fc0083d10667622b11c021a4323ac71870e3cf79e1bc46908880141b01d, 0x3f406624300023440b40501c80149f0537104a43ac0037007180080583cf1bc70e79e46908870b1103d100641e1221c041b3fc28e03a1a201d01421a84d3f642548947843244148d4544914492430667623c02b137f7983e670d2bc2a53712bf, 0x82174c2337f83e34601246f57057fd2bc00046714d2b20002352b12b10004301e12b10007627f68244a13c979d79e00324326471170442942a8404a346882174c7f83e346012470528e2a50003f47fc28e0004690884a370542a3ad6fa264000, 0x6fa3ac3aa7186ef12c3be6f13a874313d1d55491cb12c0008196e362e0001f638934535565a4aa0004677a23d110e1b138441b42876207c48900044037f42809d49c4bc41b0007627f68244a13c979d79e00371170442942a0538404a346d468, 0x3a172c3b07866781236f63cf1230003ac70b46d76739f70d7763a17fc0004643ef6fa6f23ac3aa3e47167186ef70b7176e372a74a39f3b03be70d71e3a83a17706e30006fa3ac71618b7181c93aa3ef12c71e3a272e1d513d5496e30003ef18b, 0x3ad1c971739f7cc4a87c612300072072f7953c028b4606fa3ac0397167181c97177cc3ad4a87c64640003c63ef4643c062e6e383e83f42a3a584044f46d82074c3e470501e12339f6f53d76f67043cf12300001e70546d3ac6ef70b7fc7be3a8, 0x120fe18b48e1bd47d21942728a44305349f7103ac7184664267a21cb8010037000084a40583cf1bc70e79e4690888248221100065515c72c32b60d41a37987cc4aa7b61232b600072f72018b1237953c028b46476c74c44f42a6fa3ac716718, 0x21e2f02815b46293381842115b62b600001c0fe64920646468a29d29d00021303641e3f74240fe01346f3f618b21a4001a803d1864541bd47d20617b5bf4640003ec0b464951925644f00018c40b40501c2344670663f721a4141204421893fb, 0x80300805349f7103ac7180037004a40583f71cb46642648921a1894583fb42728a4437a246f3cf1bc70e79e46908870b3d14a16f87624631e107c6f94184194280be2b61991b61cc17e44f78679429d1f344641f17510016903842d4935ab494, 0x1c40523440b3f721a4141204421893fb0120fe46f4133ac3384211fd1a51d741f49410031b5dd1d700040b41310114049456f2db33800080871d76c3dc0e17362f000046740501c18c23440b0660124140fe12044218b48e1bd47d21903d, 0x1a442100001c18c40b4132831962fd5b84933471d700023418c01c40b4674053f721a4141204421894580120fe18b48e1bd47d3ac7184664267a246f1cb4134a41d771e2fc0397363382832d52fd56f4930c83476670c800040b6b461f0e2338, 0x3fb7184664267a20120fe46f1cb4138011bc70e79e4690881103d10063a82f00c817920242171e42d49310035c41f4944882db1405900c800040b4133ac30a1a449435c31b5dd42d00040540b4423ac7181cb4130397361d76b430f3474935dd, 0x2f000049f0537104a43ac0037007180080583cf1bc70e79e46908870b1100066e44630c870d6f93e63c07980c800046740518c01c40b23406621942728a44300349f0537103ac4a46ef4ab2e40087000583cf6e44633f721a414120442189458, 0x44218945821f2441793fb0120fe46f41348e10035c41f4941fd2db5eb1b117a69a6132dd5810004052343f721a41412044218945821955158117e44f00001c18c4052343f721a4141204421894583fb21942728a4430120fe46f32a0ee21f57d, 0x1893fb0120fe46f46642641348e30a1a42e549441f69a10113f10e59f6e300001c40540b2343f721a4141204421894583fb0120fe46f46642641348e21f58149330a1a42e549441f69a10113f10e59f58100001c40523440b18c3f721a414120, 0x582f13395816e232a0ee57d32a00001c40540b18c2344673f721a4141204421894583fb21942728a4430120fe46f46642641348e6e349310035c41f1fd1d65eb1b117a7c76e262d2e73601236e03456e200001c40540b2343f721a414120442, 0x20633868a28338568728300001c40546723440b18c7387cc3f721a4141204421894583fb21942728a44346613f13241f7401fd1d62e40183384945eb19602b0464c258100001c40523418c3f721a4141204421893fb21942728a4430120fe46f, 0x9e45f15400003641e3f721a2390131204421894580fe18b4701bd45f21347d53f20951718022f5b945f00041609e09e00040b40523446718c01c0124140fe12044218b48e1bd47d0d471e2f03f721a18945821942746603d05858157d57b2e4, 0x79e4690880c87be3a88013b880876c0e17cc7981a30661204424141cb4664267a244f1543d171e2f079473870b3b13f721a1894583fb18b48e1bd21982482232a7621e114d07c4184194280be0ba38428317924420254613f42b24c51c51a20e, 0x1204132194274141922e754920200040546723418c40b3f721a4141204421893fb46642641348e2194273ac13f13241f7401fd1a42e401869a49410e2db59413200040b23440546701c11000649f0537104a43ac0037007180080583cf1bc70e, 0x23418c06621942728a44305349f7103ac7184664267a212044241418b48e1bd1cb3f78010037000084a40583cf1bc70e79e4690881103d10060c83b87be8083a871e76c0e17cc7981a32f044f1544636f82f133913220269a10e41b066000234, 0x4283ac4a41ad3711321541261237e84833453891a31cb7981230002901cb1cb00001c23418c28a4431f630735569f1cb0007a31231230004303f246112312300046723412312300046115415400023454915400046144f13200040540b46701c, 0x8244a13c949d79d79e4690884a31e542a7104a470524348068b4842b133924c69e33e31e5e926400043041a39d48924c00018c1992190000060034a17623c97f679e79d8242a548042f68b2b12b22bc4692647bc0888220531102b607c6fa066, 0x2997745cd2e40004314332b62b60002352b62b60005d42b62b60004678042b600023843329d29d0007d429d29d0003f229d29d0002382380007d623823800042e2382380001a71a62382380004301e81e800043117e2830001b60031cc2197f6, 0x1417057987fd72f2e437f4403f942868b1e80980ad2b24134c226400046715e41300039d0ad0ad0001b61cc2e43f936a43949267332a43d2e400041732a32a0004055c032a0004028434b12831b61cc48068b4847e62b11e82da3392b229d2b6, 0x42e00023542e42e0005d448580642e0007d631c41b00037f4403f942868b2e40980ad2b24134c24140002352e42e40004301ec2e40007f63c08244a13c949d79d79e0060031f026471170442940242a0538408434a34b146805f23306e7f81a3, 0x4b146805f23306e7f81a31417057987fd3c172f7f94142b63f928d36a43949246c42e43d2a35c25c51dd2b60002351dd1dd00032a66f1ad42e00048068b4847e62b12da33941b2b22b642e5e07e031e5dc2b600043143342e42e0007d67a342e, 0x44f07c0d44284895510c80663b81ad37154674a7e82640004338035510002144894890002345c74890004670d40d400046144f44f00023455144f0007a312f12f0002647f63c08244a13c949d79d79e00600371170442940242a0538408434a3, 0x25d25d0002385c75c70001c16495c700043120520500001c2052050007d41c168a5810004693ac3d23ae7dd72f1267fe0e17cc2b60000060034a13c97f679e79d49d8243c02642b64690884a342a7104a470511024379868b12f7e62b11a32b2, 0x600370570b44f11080146a3c07983e63ee1a370d0d44895510c80663b836c80871e76c3b15812055c725d24426722a69e2f52dd30061e06600018c30030000018c2dd2dd00018c2f52f500043122a22a000431267267000431244244000433, 0x2712710001a62712710002644044020033f07103ac4a47182b67050662430660000032644044023f07104a43ac7182b646948068b4847e633924c0662191cc1b62831e569e60c33e31e0c85e906600043117a0c800048033948468b12f4693ac, 0x21948f02d5b57bb7807853ec68a00041602d02d00043a06806800020d22a65f68a0007e520d20d00043720d20d00040127a27a00041d6496490004226a764900041d5e25e20004365e25e20003f55045040002155045040003f432d32d000433, 0x26e0b951e68a0003f551e51e00021551e51e00043326e26e0001a626e26e00046a6e23c06e30007997986a76e20008323a76a70003f937f4a179e84d0bd27149228d0df3cf0f432d49c4d65047b43ad31d6f55e240e0c864927a68a4fe06860c, 0x3c77167a256e7b600046156e56e00023456e56e00046716d7a20002357167160004301f77160004671701700002351fa1fa0004301fa1fa00079e3cf26440440270f0064a184d28d2710bd48a46c68a7183ac1883a76e36e67101be3bb7413c7, 0x1701fa4808047bb69e7c01b642854e0bd49c1134d611300000f11311300029080480400018c3038040000e13df7508030004617fc7fc0002345547fc0007a37c77c70004677177c70004a168b1701fa3cf0063ac1883a76e36e67101be3bb741, 0x7cc7980660004194184a10a40060033c21a37220830ba80680a1cc80b1f04f08060002351e680b00056b5d90d480a0002145d95d90002345d95d900046156b56b00023456b56b0002a32bb5348060004055345340004160a40a400068b7c74a1, 0x7413c726e0b951e11300000626440440206670e79d8323a73cf7907873c00660002644044024a106679e70f3cf68a48068b4847e61fa3391707b67187c724c7fc3ad6e66f57103bb3b96e480373672e3dd47375046a1137803b24574be0bd806, 0x7c500023517d7c50000e570f70f00043656670f00015a2644ca68a0004677c52640004a13c940440284d0bd27124311371870e0f449c5043ad6e67103bb3b98037417cc4737981130004a13c940440284d0bd2712433ac1886e36e67101be3bb, 0x25825800042f28d4233f937f2430df84d0064a13c92710bd4044021133ee6a771870e0f432d49c5044d63ad43c43b7b46e671016e31d3bb3b98035e273672e40e0c83dd47364975046a1901d968a70f7c57c760b8060002351b37c70004337c5, 0x42f2433f984d0034a142940242a8404048437f62580984b18244a346846905f23380c4b67047f87051413137e942e43580d43d50667305e1b67e25c242e00041605e05e00001c18c27d80d00043380c80c0001a626380c0004332582580001a6, 0x46722180f0007d67a30ee80e0004671388060004311c61c60002353f51c61c60004611c61c600049d79d79e4693ad71040242a4044a37f682442e00000306642f3f924349237f80679e79d49d42e7117104694a41bc08870506600079d79e, 0x18c40523401c40b01244203a1fe46f42728a44331c18b48e1bd47d46603c2dc13f0ee22141f42b6a41ff1a42e357249381123103a00035d3ad2dc31c6ad81100046740840800048581081000040b6a48100007d67a380f80f00048580f80f, 0x4a346806e7fd4a18434b123327042984048042f68b7e62b12da2e441b2b24131c680680e80f7e78104082997747e07ff03a0ee5b848a04703a0004160470470003f245f0ee00043103a03a0007a303a03a0003f503a03a0004854617d703a03a, 0x59c2310004175532210000e51281280002351281280004223f41281280004671281280000e511d11d00023511d11d0004223f411d11d00046711d11d00084d0982582b20474ce1630003f416304700000342e71149d79e79d42a4024047f6824, 0x64a179e79d49d42e71170442940242a0531d48404048437f64b18244a346805f23306e7f81a314178579879a7fd3a800d7f93a303a84d3f90df28d2587e980c0984b642316343c43b17111d1284ce26422123119f03a00023519f19f00040b, 0x7878321883e41be77e72b3ec3d53a07807503ba3db73803a0004044020030584a47103f16e63bb6f57650067663c24a13ca3b972b7413dd7503db11d31c7387763b27803ae3d272045f0007187193a031c0004733ab79811d000003123066058, 0x6606600040b46740240446642614d4a13c979e79d42a7f68244a346846d23300342984005f4697047f81412700061a37867853d16f71d47fd2f38090660000060034a112306605803a3c94047657664023c24a46e66f57103bb3f145f70e790, 0x42316343c43b1712f31431282d719043e46626419f22100d00040b5b24660000e543e43e0004225ad43e00018c2d72d700046714314300028d4234ce2642212f319f2312f30002352f32f300041743e2f30007e51231230001a625b123000461, 0x6fc6e73ac3af7033ed7857863ec2f30003b73db71f03a0000060034a17f703a3d123a1f90587f679e79d49d42e82471170442942a0531d48404a346d5a205f2337f81a314178570379879a7fd3c13a800d3a372d06684d0df28d12380c09c4b6, 0x3a175506e0004a10034298404024044a78434b103a49d79d79e5a206e4690586e726506e0004024044a78434b10034298400064a179e79d49d5a21d446905f23306e6e76f62f32653d06fe3a87897f87861a378579836f72d3e33a175506e000, 0x40176736f0004a10e13db7112650000034a142942a8404a346d03a49d5a223306e77906e0004a100342984042a4a346d03a79e79d4696e75a249d6f62f34637642656fe23305f00800606e6f53a87890584557f87861a378579836f71e7f9, 0x5530004a13b70037003ae74a71000484d3f90df28d0f40c145549c7c04234d643c43b7b413e31d7bb4ad0422204c70c61066532200001a61a72202200001a704204200041d4ad4ad0002354ad4ad0004224ad4ad00023645545500001c2c6455, 0x3c475e3ed6e422048042f7e68047bb55341841942808a7c036b59c5b25516364f82446770002384f84f80002386366360001c16366360005215ad43d5b20007d41c16775ad0007d452152100048002103f69859c00068b7bc1701fa49c0bd4be, 0x27149c0bd50467700000d0084a146d26571f5a277577631c0cf7106776a484d0f42710c149c5040cf00068b1fa1707bc7fc6a40004a100d46d26571f5a23b700370000877577631c0cf7101eb70e3f001e00471e3cb6f336f7803ae74a00672d, 0x3b93f07253cb6f58093c27273b278075e3ed81100011d7418090004a46e67107000060033e21eb72d70e3ee3c43f03cb11d6f37967670887807670003f13cd6a43df7670ed79f7a03f07670007417273b076700076e7543d46a40006a484d0f4, 0x8140004a47107000080060034a171f3b73bb6e68127677543c43cc4a872d4733dd70e1886a75577900887ce7807492bd8130003f42bd2bd0000067523d03cb83870e1886a738883672b8120004a47100080064a10e13a40fa7777787671eb70e, 0x4ba4b93683680001f637169c8150000cf70000d0080060034a16774a471081171f8133b73bb48042f5536e64284a78127677543c43d04a872d4733dd70e1886a75577900883c03551f68147ce7263714ab7f169c76700029081481400018c307, 0x18b0bc16d1f74c10bc0002f52fb6cc2fb0007d72fb2fb0007d67a30f60f600042f7e64c04d87c50d84cc5354354d80007d45355350004670d80d800041a37037000041a10910900039d07b07b00042f7e64be5b240881600039d08e08e000832, 0x883c06f77ce77e7807263d50562bd7f177848042f68b1fa8143554ab1708154284b94ba3680bd08e39281607b02105203f6961ad1093704d80f62fb0bc5352fb00048553553500040b6c05350004303f20bc0bc0004670bc0bc00003641e3f7, 0xcf0034a342a7007100881bc7052433700003f24307721bc00000300d00806e7000cf2fb49d7117104a41bc7050880cf0000cf70000d0080060034a17676e76fb7183b73ac1886a70047106e60fa81231c7543c43d03cc4a872d3dd787790, 0x31c07f00022610b84d2710c149c5043700004a140206e4043c92650000cf0034a137007f40205306e4047057f73c905979e79d5a24693d970407f00046d2264a17102653ac1bc5a271884d24327107f0bd50407f000433226226000235226226, 0x84e00f1a91a900018c18d18d00000607f46a3707893ee7964734d840206e4043c107f0007107183ac4d800007f46a1107050cf0034a149d2653707000090583ae3d250872f3700000cf0034a107f49d49f70526570037008846d3db775776, 0x5cd0660003f21d681600046176776700023441f7670007a31751750003f21ca1ca0002354076c00003e346d4024043d174c37048042f48441b33941469753500040240484d3f90df28d7e980c4924b637f1637b431933d6523700001a733d33d, 0x6684d0df28d80c2584b609842316343c43b1711284ce2641782312ed0660004331781780002351781780000063a872d0037fd46d6c04024047f61937f742984018d48042f68b7e62b10661ca41b2b241374c7d31c617580f7e7767299774816, 0x14143e1802fa19c0003f528c62c18000043118014100018c19c12800007f0667104a406600007f0cf0060034a142940242a06e18d1a92658404044a37f779e79d5a242e7041d47f646d05f2337f81a378570314179879a7fd2703a872f3e3535, 0x46a3ee16e68a70f12814143e1802fa1d40004a13c911379045f1130004a13c970000610b7197186a77b679045f1c600049f49d2260064a146d0096c03db77501e77672e31c10b3ab11d84d0df28d2710c13ee49c4234d668a43c43b16e70f128, 0x77e31c3ec83b7808393ba1851130003cd3c73c07cc5578037181c600049d4a43cd6e63bb6fa4a13c970049f0061c684d0df2710c11136a771870e49c3b94d627080311300022672e7363dd7501d46c02700000df43b43c28d42384d47311d49c, 0x23850e2700004a449d1131880066a71856e68324a110b19c0fa8128133a07761c600011349d71f19c81119c0003bb1be6e78091850004a470049f49d0060034a13cd3c96e66f56fa3bb19c1131c645f76676570e3c21887871be08872b809, 0xfa3bb6e68123dd31c72d7543c41850001134a470049f49d2260060034a170e1886a77873e477e1856e61c66e73b70fa7ce81274931c7547763c43cc72d7803d52bd48042f8147f13554ab8154284b94ba36808e3926362442674f827007b07b, 0x907b7181856a779007b0001134a449f49d0064a110b19c1c60fa3bb70e8136e63f001e3cb72d6f36e43c436f78075e3ed22007b0001134a470049f49d4a107b3f018510b19c1c60fa3bb8136e60093cb3e46f378036f00900049d0064a16e7, 0x3f21a51a50007a37d60f80f80001f416a7d32200007a316a16a0007647633ca1c600078077e3ca19c0004733ab11d7993c21850000083b60080007f400473507b7db7683b68404a77054296fa3ad0cf0000067f50cf07f06649d49f2654a4113, 0x7bc45f4d61f450e5350001a52652bd42e3525e550e0007d63523520007d37e41752bd30a3055984d60007d73053050007d730a30a00016a2200f87d31a52652bd5e542e45f0007d635c42e0004852bd2bd00040b4942bd0003f21fd2650007d7, 0x1da1da0002351941940000e554b54b00043654b54b0004671481480000e55525520004365525520006515e23231dd5e87ce00041d5e85e80004365e85e80000163233230001dd1e962c78700041d62c62c0004365f662c00048068b10b2da319, 0x28d7ed3747e93134237ee4b24b37b433a3467bc7ce4ae1c37d562c5fd19431264953500084e1c31c30002354ae4ae00078728d4237ce31255214854b1941da6b95fd1967ce00018c1961960002345fd5fd00041d6b96b90004226b96b9000235, 0x49349300040b4934930007e442e2657e15dd5dd0003ad3f90df28d7ed3747e93134237ee4b24b37b433a3467bc7ce4ae1c37d562c5fd1943126497ce00046d4714b100b76d0087053ad4a77621477647781eb3b170119c3b91c67a05353f90df, 0x3b253500071f7db0107781eb5364754714b146d7684a77641477620087053ad1857f334476d00b5357414767437927a97de79f7ce48068b10b7f17f02da3197bc5dd2bd30a1a54937d37f514059000b0007a31401400007d67a31007f5000485, 0xc88030005d462562500040b6256250004856bd6bd00040b6bd6bd0007967971a37ce0003c004e7f33b16ef7a90000107781eb53647547100b72f5357a93c20913c004e7f33b16ef00b0007a93b104e70b7963ab7a90006ef8097a900075e727, 0x25100075e3b247548068b6ba4843397b38037e410142e3521a52658126bd7672e148f59f66a0cc35200048566a66a00040566a66a0007d72e12e10004858128120004054778120007a37d610110100075e3b24752bd1a53056bd32122a5eb625, 0x4372c72c70004372a12a10003f58188180002154108180004c957102d81700047520d28322a25c3777bd36d38563981300043a36d36d0004317bd7bd00001c7bd7bd00043125c25c00084d0f408d25149c4c78030007e52512510001a6251, 0x72f7a946a0911474737967ce3c275e3ec3b270b3ad35284d3f90df28d0f425108d49249c37f4237ec8036d57e87b431d3398134c98170680b602d4ae37749a8182a12c740e27652f5e240f09a00b0003f540f40f00021540f40f0007e5276276, 0x3c008872f0033b43c871e47272d7903d07dd75e7923e881300062e1470882c700047146d00b15b7dc7054873ad39e34400b0005360107781eb00b71e72d4a73d03c675e3ec3e87010067dd3c879200b0000107781eb53647547146d0cf00b3bf, 0x79281a0007757761eb81300046a76a4735360003ed4755353f949245539337f37753500048048433942053500046d47153647500b2c781346a0914737964723c25353523f949245539337f37700b00043a39339300046d47153647500b2c73d2, 0x3397e849206836d4c90c820d4b436d0004314b44b40000683f937f84d49c0f43bf00425108d36d72f4fa62d7ec3628036397e825d4c936d0003f54fa4fa0002154fa4fa0006f600b0e15363c081377601071e72d3d075e36f3e87010063dc3c8, 0x84d3f90df28d0f449253049c37f4237a75363c081a3bf00425108d72f4fa7ec8036d57e87b433931d36d37748f20d49a81740e4ae5b429727a50749646c7c736d0002362972970000df28d0043f937f3bf2510f484d49c08d4fa7ec8036d57b4, 0x72f7963c035200081a2054fc51160181a0004336016010002385115110002384fc4fc00042f7e652553a77481a00040553a53a0007d452552500041841909949a0004304613f211e11e00046711e11e00046112512500000b6f60e171f475535, 0x3c607b7543c87903dc7927803e801000000b0106f60e135271e72d3d03c675e7543ec3e81eb7010063dc3c87923520006f636d68b7bc48033948410b42f00b0e171f0103bf12578835211e41841942849a3d018537f45781a0a97767704873c2, 0x46d74d0e101000000b0104a774c71e3526f64750e11472c771f3bf36d72f7f381a84d0f425108d49c4fa00b00068b10b7bc11e81a00015b7053ad39e34436d00046e3b33d371f35200000b01053535246e3d371f3b33af71e47272d7f43d0, 0x7f370500836d71f81f6e63ac7fe04e6ef7be7353d53a171a7704733ef4a871a00062e7050083ac6ef74a2774762fc71a71a00082276e3d36f63ad39f71a71a0003e56f63a63ad71a82200081a84d0f425108d49c4fa81f0007d80e13e277881c, 0x6f600b71a5357f381c8283c046a0914737963c275e7543d671a00081c72f71f3bf6e63ad70582600882800000362e6f77053c88260003e348701e7f30004756f662e0102c736d81c71f71a72f3bf0086e67053ad71a00062e6f60104752c7147, 0x4301e01e00003ed46e3af7f407b3b35ef4297943443c87056e674684d3f90df28d0f426d38349c0b744b7ec4c97b416781c00023644b44b0001a744b44b00043a3833830003ac79471879400000b6f671a4a73d07f375e81c3d675471a000, 0x7671a42654937e45f93518280007d63513510007d73f21a41a400000b71a3d771f3b33ed46e3af5ef4297946e63d07543d634474601e48068b10b4841f516b1e03397bc54a14f7672657e45f92bd33e2fe4868280007d72fe2fe0007a314f14f, 0x1861a85491921791d66b061c57d32817a21c83717a0007185e11c98370003fa5577967977183ee39f79500783300012182900000b71a3d771f3b33ed46e3af5ef4297946e63d07543d634474681c48068b10b1f516b1e08283397bc54a70614f, 0x40601f1021893fb18b03d18603c1a84267187174541c21fe47d7aa7ab7ad7ae64042705428a44346f35d4530137273c217a0c70eb10713f6b07af41f0bb2e51fd5c15947b801827c4940eb0006ef3fa0e40123fd21a4061fe18945346f18b03d, 0x3fd21a40601f1021893fb1a818b03d18642603c7b07187176ef3fa1fe4541c247d42705428a4433392f13c07967973ee72d0eb6027133b93dc7897a06331d21795540db1385c957d2000eb0006ef3be6f14441bf30b7a41224b73fd21a0e4012, 0x3c1a84541c21fe47d7aa7ab7ad7ae6405491791cc57d54a21c0f75e00f70003be6f14441bf30b4b77a41223fd21a0e401240601f1021893fb42705428a0130c713f13141f54a1fd1d61e57b85c15cf2950c70004441bf30b7a41224b70e4012, 0x1bf30b7a41224b70e401201f3fd21a4061021893fb18b03d18603c1a84541c21fe47d7aa7ab7ad7ae6404264534271e114d0c75490f719217922257d5732402eb6210c70004441bf30b7a41224b70e401201f3fd21a4061021893fb18b03d186, 0x30b7a41224b73fd21a0e401240601f1021893fb18b03d18603c1a84261fe4530544273ac0397724a47186ef71739f3a646d7777787357b00eb28b6f26f876271e3be7430c77643c27963073e415913154919217962157d2400c700072f720444, 0x72f74a7493be7465ef7a58330073c700700074974a3be74672f3fa8333ef7950070c76ed00700072f7200c73443c03fa4441bf30b7a44b71220e401201f1023fd21a40618b5081c939f3a67777787355573e20eb0c70003fa72f7204441bf, 0x48068b10b4841f516b3397bc0c70e47671757f514f4930385ab0eb0c70007d73040eb0007a30380380001c103803800048503803800023440b0380380003f21e20e40003d054a14f7671a42654937e45f93510c7000431007007000829007007, 0x3b877e0c784d3f90f426d38349c0b77ec4c916716443c43b13e1077e01221317d50070000e513113100043655d1310000e512212200043654712200028d4230f71022d81070000e51021020004225a51020000e50f70f70004225910f70003d0, 0x7f374600772f81c48068b10b4841f516b1e03397bc54a14f7672657e45f92bd0c72fe4860070007d63410c700071a46e00b3d771f3af7f407b3b35ef4293ed7943443c86e63d07543d67807f33e27777057463c63c03ab4a855782874974a007, 0x5ef4297946e63d07543d634448068b4841f516b3391077671757f514f0385ab2bd13814d4861070007d634814d0007d72f71380003d07543d62650e47e45f92bd0c72fe48610700000b71a3d771f3b33ed46e3af5ef4297946e63d07543d6344, 0xc31590ab40f17a1922761bf1c253258a0420f11d61e10003f452d1d60004372c11c20007e52591bf0007e519219200043721619200044e17a17a00040548117a00043a07115900021514d14d00001c47e14d00000b71a3d771f3b33ed46e3af, 0x71818838883674910784d3f90df28d49226d3837ed0b744b3717b41671e13fe1e20c309a1fe20017a53c2162404960070004372b924000043a38c2160004372cf20000044e1fe1fe00040547f1fe00043a0701e200028d4b284d3e23d049714d, 0x4372c02b90001e16e73b36fc46e47172d3d33c47527701eb25a0007e525a2590006fc46e1074713d37527541eb1e10003d77527543e210700084d0f449c7bc4c900b00000b71a3ed3d746e71f3b33af7465ef4297943446e63d08387543d6007, 0x6e30c309b3e540f25a1923d71fe7522cf3d549653b24024000043a38b2cf0001a73f41042c100084d0b73f938326d0077634920df46e43b3fe1671e20c31fe81819200b6fc6e33e51e125925a3d77523d52b96474962c02c000043a3862c0000, 0x84d0b73f938326d28d0df0077635352407b42f10f449c2f74c97ec2400003f52f72f70002155012f70003f946e0077636e76fc3b33af6e37463e544b55725a3c07f372f2f10002c084d0b73f938326d00776349228d46e2c100b4976fc1e114d, 0x7b7763c63e73c87903dc16878024000046e0077635350e13d77da30400026d00776353584d49c0b70f42f78322fe71f3a40e17b22fe0000077636e34735573c02fe46e5353b381c7da72f0e14878132fe0000077637f33d772f71f81c2fe000, 0x7a31501500000077527635353e93c62f11eb6f33ec3e77807903dc2fe0007547703c42f10002352c02c00004304612c02c00004672347932c000046e0077635350df28d2c024016743c7b42f12fe6e46f33b130471f7523af81c3d57f47c272d, 0x7257d83a40e13047783b11eb6f310700024068b7bc46e00776353510b2c03ad48033916b1f54843b33af6eb3047f475207b3c82fe72d4a87f31073d54736f35573c072f1e054a1507d31a52652bd42e4935f82fd0c74861070007d72fd2fd000, 0x46e24048068b4841f516b3391076fc1e16e33e525a3d77523d50c77d37e41751502bd30a4935aa2fe1384860c70007d63472fe0007523d51a52651e32bd42e4935f82fd0c74860c70003f21e31e300024068b46e0077635357bc10b2c010771f, 0x1f30001e10070c76f610775c3ec75e7635353c63c43e70067993c84737807902f13dc2400000070c775c6f61073d53ec75e7635350e146d7dc7781eb13872d3c63c43e70063c87057807907de1e100075c6e43b11380007527d8107000007763, 0x3391757671a44933511f34754846bd48f7bd1012bd2fe3ec75e1506f668b7bc3412f57768135366e41385943c072d2d43c43e74b80063dc3c87903410004863042283410005d430430400040b6233040003f52fe2fe00046142b2fe0003f21f3, 0x75c6f61073d524072d3b11e171f3ec75e7634804843393417d31a52651e32bd42e4930eb6bd6ba3215ea3410000c700775c3ec75e6f67635353d53410e146d7dc7781eb13872d3c63c43e70063c87057807907de3410000070c775c3d5763480, 0x71c7521073b16f671e3d70070000c70077633d571e3b17256e43b33bf6e31eb6f681f4735573c072f7423a46a77702400000c70076f375c3ac1886e61be3b37251e10000077630c76f647575c1073d51e124072d1383418135300c70000070c7, 0x44e38b38b00040569138b00000f39838600023634834800001c2cc3480007f424034134700040182b3410007f424024000040182a24000046a8196eb73b3ac7184737967973ee1e10003ed46e3d779471f8194293af8400c70000070c71e1240, 0x34779977182c82d3a182f6ea83164f3b738c10700038c4803063533983593a638c0004853a63a600040b6c33a600001635935900029039839800018c3083980007d63533530002903063060007d73063060004753f945534839338638b38c000, 0x45345300040b6d845300018c2e82e800018c01c27f27f0004a13da7a079f3ca44400075e3b27277283bf4060006f76e83b43fd00000771e6e63ac0c76f647575e1077d83ad71f7750586f78190034a21e16e97463d84a33e477782576f8273c2, 0x4175085080004055d650800001c2a950100037b3764944812874b700044e49449400040b6dc49400000f37b37b00018c2f92f900047e24137645348128747e00001c18c28728700044e48148100040568e48100027f2e847a45337647e00044e, 0x29e4865354b42ec19b53b19b0005d453b53b00040b62953b0003f27d719b19b00018c2ec2ec0002145355350002345d55350002145325320002345cc53200043118e18e0004312552550003f949038947e1962f94b747a5015084811b852d000]
private def c_0_4 : List Nat := [0x5d451551500043155455400001c20855400084d30451227f07754754900042f7e64fc52555154700039d0770770005d45125120007d63493490002902ff2ff0007d72ff2ff0003b34753bf7203d225518e2050c800448042f7e66ba532483345, 0x46d6ca6012d63045d60002902d62d60005cc76672e1855d50003a40e17515cc00041a10e10e0002385aa5aa0001c16345aa00083241841907d5a500039d05d05d0003bf6ba58a59100046158a58a00023455858a00075c3b17267253bf55d000, 0x5d64405460444fc5116010440004194180440990637664a50f00440004670f00f00006e66f53b46e842f05771f0046ba76042836b3ed4757203d23d874c7e65aa5515d65f827f5d60007d41c16745f80003b43ed3066e872005747536b3d27c0, 0x4194280a97c036b59c13804442027f40e66a53243d8196e93be7280994dc0637740440007d45390630006f56e63ed3b40574757203d27757761eb1386e830642f71f0046ba76042836b4803537c059c4194180a968b7b33d874c46d7bc10b18e, 0x3b33ed7db6f702103f05d5d556571f0577f14ab3716965d60003ed68b2b12b253956500068b16b1f54205390004614204200002345654200006e66f53b40573ed4757203d27757761eb3d874c46d6e848035330610b42f7e671f0046ba760418, 0x4405aa60146d48338925c6d451562502d60200084d6ba68b7b33bf7205914ee5d606f46d60200043106f06f00084d42f42868b76649a23a6f56e63fd4044026017c54fc05d5a50775aa71810e5d50445d60046ba75b4ee25d0805155d6000480, 0x42838968b7b36ba7e64803fd3ad39e6fa0040914752ff3495491cb25c5547995150800ae6d607760253a5402a962900001c2a92a90002a92aa46a2a90004055405400003b355d40649a84d3bf6f60575123d06e842f42836b12547572060240e, 0x1073b171c72b0073fd6f64754067d83ad1853c271f7750060910043bf7203d239e4447866fa3b752d48042f68b7e66ba78819b7b342849a3896294833455491cb25c5547995150800ae6d60776020635402a960200000771f3bf72042f6f6788, 0x77176f3c21070006ff7543a16740003ac3ad70a6340000076023fd6297d871f7753b30043bf4754067201853d244415b76e3b777e3c27913ca6330006f66e73b362900075c75d3ed6020003ec1076023ed3523b346d7776e771f7dc3520003ec, 0x5404740000917963c235200000710735271f7524743b33d04061070001070077524746333d04740007546336330003d675e75f3ed6330007d86f646e3d73d347135200000735260263371e6e61073d60c76f64756347d80586f76741e13d83e4, 0x6eb7db00469100042f7e65aa5f855168e00006f7c546d06f00000740655d71f0043bf72046d4443b74633d06f63fd3ad39e6fa15b4753d21851073ec7803ca78f3e73c276c09177052d78848319b41841949a0a954925c5545150630ae501, 0x1204421893f721a3fb18b4701bd0fe42c03c0114267757763fa1eb3fa0008197327181d81031c93fa0003fa1c97175461c900046712912900077577631c6c300081e0020020000163333330002356b06b00004614306b06b00004672347c66b0, 0x69162e7bc2647187046f66c31886e23b72e43e11be12979f7a07265593ca1d976603c2b215e0003f203c03c00046d81903623941e0131204421893f721a3fb18b4701bd0fe42c03c0114263fa0e115e1ec6ec1d810355503c00003623941e013, 0x3863597c00194982397bb0c465b3fc28842700e01500006d00e00e00001541500e39130334f6a000e0002cc35938665b0c400048c23918a7b530b28f1214522370c40e30e00540190190008194a20026eb3bf7203d27293e446d6ba68b7b3, 0x60c12110e18a1b10007a318a18a00023518a18a00043018a18a0004671c918a00041a4301b11210002830e05bd0e30004310e00e000001c20b0e000001c18c2880190002340150150007c00194982397bb3593860152852c66a03fc308427015, 0x84e19e19e0008194a200242f6eb6ba6917604287c04800030154194188047bb62e33368b7b31b100e3a611c3b74be79f7a00be1b100041a11c11c00029000e00e00018c00e00e0008194a20028044807bb62e18e00333368b0192ec0e3625, 0x3bf48062e3397204a20023d26ba68b7b36911b17187046f66c31883b73e11be79f7a07263ca7662b22b15461b10008194a20028044807bb00362e3334a46eb6ba69142f76042836b7c059c1b119e1ba00e1b100084e00f1ba1ba00018c19e19e, 0x18e6ba68b7b369142f7e615e1b110b7187046f66c31886e23b73e11be7d579f7a07261c93ca0d87661ec2b220323715e0003f52372370004615852370004332032030002141ec1ec0002345d11ec0004611c91c900023455f1c90008194a46eb, 0x7287017902830181fd1e336f5fe0180007036f53cc1fd0003f20180180002130362390fe46f01341e12044235c0184771fd0d941f0180003f21df1df0007d73f21951b10007a37d60f20f20008194a20024a46eb3bf48062e3397203d27293e4, 0x2880007d41c16791b100001c2ae15e0008194a46eb3bf48062e33972018e0033336ba68b7b36914a200242f7e67bb8043d27293e415e3ed3d96f57036c37757760f210b7bc7601eb5462374286e91b11df4401d92030157c03be3b960c1c91ec, 0x994fc2265514e64dc08027f4e92191b628360c2ae00048062e3396eb7db3bf8196e93be72810b69168b7bc6b00186f53b175d7013ca3b942f6ba76042836b7b318e0033337e65aa5515f815e1b13861ba7a05b603f6d628808328f0007d452b, 0x81918a0f26f510b6913bf7bc6b042f76042836b01862e18e0033334803397e62b210e76576675b5aa5515f815e2ae6e93b17013b93ca1b13861ba7a05b603f6d62880832ae0008322ae2ae0006eb7db6ba6918194a200262e42f7e641841907d, 0x8197e66e928f3be3b144037b72875d7012ae0993b93ca2c65514fc30302103f07769951239825f7a046d26001800043326026000043125f25f0002383033030001c163830300000362e4801b101915e4dc02103f6992c60006eb7db6ba68b7b3, 0x6f25c7425151be0801886d602103f0770184ee01800068b6f67bc42f7e640e4405aa69768e6010180cb46d58f25c2dd6250180004670cb0cb0006f510b6916eb7db3bf68b7bc6b042f6ba76042836b01841941848062e33905772018e003333, 0x80328f00046710310300000771f3bf72047546d3d20187857863ec01800000740655d71f0043bf72046d4443b74633d06f63fd3ad39e6fa15b4753d275018547477e3ca7913c279652d48042f68b6ba78848319b3457b342849a36b3895491cb, 0x77639328f43c43b7b414e15f7bb31d2ae34f35c40e39154b6c00440000e539139100043656039100040b5a935c00028d4232c619030830b40e34f0000e530b30b00042259530b0004175613080002351972c60003f90c61066532ae0007bc103, 0x28d4232c619030844040e0c86054150000df43b43c74d77615f34f35c40e39154b6c034f0006f61853523d03ad71f39e4446fa3b746352d3fa0007857863ec39300001800740655d3d071f3bf7206f63fd3ad4751070443d23f90df28d45574d, 0x6f610b42f7e64806e80c820518e53229e66a4153210805dc4e603f41500040553e4150006f61853523d03ad71f0043f90df0f428f43c43b14e3fa74d77634f15f10641535c2e841f12b1297997983c234f0003f412b12b00040b5ae41f000, 0x77f75e1fd53e00046d84d42f7e647442868b4194183bf4527206e86013b36f640655d7bc12505736b3d049a4775aa4fc27f4400215705d60cb52b00077577601e0a906347700043320947400045274d4520004a70576e87206fb3e339e74c452, 0x10b36b7a77757763948047bb0151eb6365617a07012830e025e4bb2602fe08314f4ca5910fb0db1df5bd5850004670db0db0007a37d60fb0fb00059c05d56100041a3943940003bf6f61250576f57037757763bb1eb53e36f6f377d3cb55f000, 0x7a311f11f00040511f11f0005d445945900040b4594590007d45285280002384ff4ff00071981983e83f8406f66e73af7143b77a077b3f15950007033bf6f53d07283ba3cb00446d3af82c34124007b7826ba68b7b342f7e64806e86017bc057, 0x4ff0e05284085ae25e26a7300e645b2441012e647956f27c5850004854794790004054794790007d72e62e60005d445b45b00040b45b45b0003f20e60e60004802fe45911f2f227b5a95ae0005d45a95a900040b6145a90007d72f22f20007d6, 0x1fd70171236f7bc10b36b7a777a3948047bb2606365612836d60810834ca4eb14a1dc5915850007a314a14a00052b7033bb6f500484d55f3af78242f42868b7b37e64194183bf72046d6013d03cb7283be3ba5855957125a58133d975f7850b4, 0x5a940e27f5ca20380d2a243d60456f36e36c40867624000000f36e36e00001c2a22a20002902dc2dc0007d72dc2dc00000446d84d52b55f3af82c34124007b78242f4286ba68b7b34804183bf4526e86016f57033bb5857263be1be3b9728188, 0x6014fc5aa05d52b00000755d4066f671f1074753fd3bf72001834f78849a4194186ba0443933d000474d7764150a92405113410003bf4526e800446d60106f84d42f68b7e67b36ba42847452b55f3af78282c34124007b5853ad4a42dc819313, 0x3b719c68b6ba78846319b7b341949a54906f25c5150800b06d60774ee4f01d901800000740655d3d071f3bf7206f63fd3ad00447510701804439334f42f6ba78842849a34139e3894836fa41554952b06f25c51508009e4ee01800040e44060b, 0x883413b734f78079f3dc3fa0003da00872034f00077f78f3dc3410004730b019b0003ef7987993ee0b000062e4a70586e63ad0440004756f671f1070073fd0043bf40655d3ad7201853d03520183d53e201e3d878577039e44415b3fa4836fa, 0x1cb5150004804ab7f137569c41500041a37537500010701871e72d6f619b2f11eb71f0073fa75e3ec3e86027010064157913b77a03da3bd7203fa0003ca7546333dc47276e4150001071eb6f619b1534750073d03c46026fd0063ec3e73ad6eb, 0x5150006f610b42f48001847571f10700771e72d19b2f11531eb3fa7f474607b08834f5153dc79f7013ec3e73417905538143554281f64157204833453891cb41500019b15310b42f4807807a03e87917925538143554281f6415720483345389, 0x23555f55f0004301d555f0008268194a200262e68b48033951552b54972f3c055f1e10045490007a355f55f0004614303f255f55f0004672347b055f0008268194a200268b3d23d96c301e10b7bc73111e5490003b551552b0004807bb8046bd, 0x2345d354900021452b52b0002345c452b0008194a200200362e68b42f4808267bb8045496e83bf52b3b56eb74633318e6f61bc12f55f6257602830e042858519e0195bd12f0008194a20024808260030158047bb68b00e3a61ba11c7fc585000, 0x3c43e875e53a0000076f647501804441553a4150006f610b42f7e601847571f1070073d53e26336023d06e66340586f712f8190034a21e17463d840e27f4a355f77852b82576077482749a54953a3471e505282c4e909e53a000214549549000, 0x24a00050b2606015d630336e5fe0002385d65d60001c162f5d600023850b50b0001073ae0085d15d33dc7017903e75d30007807923e85d30007f14804ab8143558155d100041a39d0730730000073c33e76025c40007913dc70178f3e75ae000, 0x6380006f64750070583ad6e672d19b10b42f7e668b1073dc79f7013ec3e775e3417903cc1701fa3ea3935fe43524a24453358d2b77742bb6145c562f0001f31697676140007a31691690003f558d58d00046158d58d0007d453353300043124a, 0x69000043121021000001c21021000041a39b39b0003d042f7e64b94ba38068c64a2052067626d40004332062060003f564a64a00021468c68c00077d77f3ca6790002351f21f20004301f21f200043317f17f00023517f17f0003cb77d77e3f1, 0x6385fe43524a24453358d2b77742bb1105c539b0006f778575d17f1f27832191b61102206346f570363811000042f7e67850d475d75f6796d419c3f139b1101100006d806611082446a11000048039835960e6a02100f86906d80001c17d4690, 0x22f22f0006a11b837638f67950b25d60130363125567900042f7e64357df62f5335b92b777450167367900043121f62f0004808143551f66a15fe00072d6f64750070583ad6e653a19b10b42f7e668b62f7a07917921701fa3ea3937803ec602, 0x18300042f7e62102a23031ec5511ad6706d80001c17d467067000033034c6bd6bd0006f64750070583ad6e672d42f7e604467922f33034c66a38f36c60f21024a1b15d65516790006a048f66a65b15e66a0007d634c34c0007d6330330000431, 0x3ad6e672d19b48010707336b4184190a95d374974a08a39b0153863593983935fe6796383f13ec3e734139b00075c6386380006f64750070583ad6e672d42f7e60446791282e82873006bd6d81b15be55118330367900043118318300084e183, 0x3f220820800021303641e3f74240fe01346f3f618b21a4001a803d1864541bd47d18945868164120820946d20800049c1ad0616bd0003f206106100039d0c20c200053a6f619b1073f138c7916383dc3e778f38c0007f407b6f6475007058, 0x2090002385025020003f563d63d00023847d47d0001c164147d0003761b82081d520962f5015b920900021467f2090003f21d51d500021303641e3f74240fe01346f3f618b21a4001a803d1864541bd47d1894581791ad1d56816417342091d5, 0x3861ba11c42834c34c00039d7b734c0006f642f4286bd49c4750070583ad6e672d48004420935522f33034c66a38f64443524a64160f2872090003f56446440002096a181428764165c2a220900021468664100037620943547d63d601255502, 0x3935fe74474267908a0c20007a079f3dc20900010772d6f619b4750070583ad6e653a5ae10b42f7f407b39b4285530c27a079f3dc0c200042f4b91074ba38a4286f64750070583ad6e672d48035939800838c0c220934c0c200068b7bc10b42f, 0x78c4153dc3e770141500078c78b3dc41500043339b39b0001a624e39b0000186f671f41546d01e7768135360c27310c20006f672d19b42f4804751070070583ad6e653a5ae5c40c20063b755f7604184194280a936b5d320901538635939838c, 0x61d6c07d50c830856714367f0004175675670003f528c61d61d00018c2e22e20003ad28d42384d49c0df2c131d43c43b67915f4ae1902d827a5e841f1d11294bb4db7e767f00041d6796790004226ac6790001a735b35b0007bc6d54c766a000, 0x1aa4ae0c818e30869710c68600046710c10c0002351aa1aa0004011aa1aa0000c24750071073e20187310586f60df28d71f0f484d49c39b08966a7b431d43b43c15f1eb72d71e53a19b5ae3b741500638c0083ad46d23a04467f19e2e22ec5e8, 0x86f64750070583ad46d1eb19b5ae23a0c228d42384d49c0f40df04471f39b0893b741566a43c43b7b415f31d35b67f46c6866794ae1902d85e841f1d11dc1434ef35c0254150002154ef4ef0002344ef4ef00028d42319e2e22ec5e861d6c0, 0x13e67f6ac0426dc7e06ea0f71906ed0000e56ea6ea0004225a36ea0006d86866c06dc00041d6d86d80004365de6d800073146d4c77df4bb6866c06ac0000e568668600043655a6860003f90c610665467f0000181073e272d71e53a00638c731, 0x28c6b16b100041d7307300004226b373000028d42318325524a5526c04ae71759b7e02ec61d71a0000e559b59b00042259b59b00041d7177170004365f17170003f41741740003ad3e273146d28d42384d49c0f40df2c131d35b43c43b15f, 0xc228d42384d49c0f40df3f904471f34838600838c41574974a6ed4b24b37b43463277bc17471a4ca0876b17176c02c655273019e1dc80d5724ef4db06402527a24146c7c708700043a06406400028d4237df7e073019059b2ec61d6b118e6b1, 0x4234ca14830819417b57038c00043317b17b00023517b17b00073146d28d42384d6dc6860426c02c66ac6ea0c680d4db17400084d49c2711301704ca1300003f41301300006f64750071073e20187310583ad46d1eb72d19b71e53a5ae00623a, 0x6a31902d841f16414356471a00041756456400041d6a36a30004226a36a30000df28d7b443b43c46d68a73142371f17441513e74a73e4ab6d86c07d54ae56738c1296b10000df28d7b468a42374973d4ab6d86c07d54ae56738c12941500028d, 0x31d6b11ad7df7e01cc7e271a1336a36040424ab1067496ac13e0870000df43b43c6f672d19b71e28d4231906ea13e6e473d3d02d875e41f1331435641330000c24750070586f60df28d7b431d3ad01872d19b71e53a23a42374a73e3ae4ab393, 0x27173449c68a3ad5c423a3f904471f1ad7df7e01cc7e271a1336a36040424ab1067494c713e1330001071eb0183e272d6f619b71e53a5ae5c400723a0c284d49c0f428d0df3f947504471f46d7310583ad0872093b72710bd68a13043c43b7b4, 0x2710bd68a13043c43b7b431d13341541f13e74a73e4ab6d86c07d54ae38c5671290870006dc68632331e6c01e51e95e441f0000c24750070181073e20873fa7460586f60df28d0f472d71e53a00634f2091eb19b5ae84d0bd1307b431d43b43c, 0x84d1423bf38c7460893fa00006d4d238c0003f41421420003f40d30d30000877540186f61070073d06023d572d19b2f11330000c228d4236f684d49c0f40df0184751070073e21eb71e72d23a53a5c419b0065ae0873fa74673405834f3ad209, 0x57e58025556a00028d42300362e5641dc19e18354a5674ae56a0003f528c61a56700041756a5640003f41364d20002360c40c400001c0c40c40000c820544c37721937b41538b01941f00044e41541500040b6db4150007bc3fa3fa0008190df, 0x4665af3005af00023021018361a6866860002102300df28d7b43ae4557bb62e7485bd2553b52195775af2ec68600040b5af5af00022a0e361a0004312302300000162302300003f97c00df28d7b47bb4550030c443b62e81938c4d213956a283, 0x7b43c282514e0157988277157a04733473a83b782c41f56a2641295af58455606f19130857340e0180002351911910001315561d95560000e55565560004365565560000df43b43c13e5af5af0003f90df28d7b401543b4237e8139686504032, 0xb7496ed7b408700016700b00b00084d2710bd4fe04400071f1070076f64750180440c284d3f90df28d0f449c42308775477613371e6e63d53ac6346027010586f76e80d33ca8190034a21e16e97463e47c04553fa7787714a339b08943c43b, 0x7d633b33b0002144484480002344484480004803ec02103f4d650e6340008328341330000b349c4bd0c20001077541eb71f0183b300763372d3e93ed75f3e85ae46e3af7f407b7466f784d3f90df28d26d0f40b749c04420934838634f00874a, 0x76727c0e452153943d0cb5c26db00068b16b6e63ed1a52652bd45b76721e14f4f85392440c858b6b10003f558b58b00046158b58b00068b16b1f542f7e63ed3d075f3ec23a50e7d37e44484d61752bd76730a27c0e449353933b0cb5b4686000, 0x24600071f0183b33ed46e3af5ef4297946e64a77460076f71073d083863375475f72d4721eb3ec3e979670608742f68b1f516b10b7bc0c24184194285d374974a08a8361336346866b14d66db0870001f542f7e66e623a3ed7d37e44481752bd, 0x1f516b10b7bc0c24184194280a924608108a4bd74a02103f4ab7f22460001f542f7e63ed3ec75f23a46e2467d32651e34465390cb53529f2b753324600021444644600023444644600068b16b3ed3ec75f46e1751502fe5390c858b25d24650b, 0x71f0183b33ed46e3af5ef4297946e64a77f407b7460076f71070876023ec3d575f72d3e93c42f11eb6e45ae24684d3f90df28d26d0f40b749c00b0447b420934838634f0086ed74a0870003d57343ed46e5ef4297946e67466f748042f68b, 0x2584cf6330003f41521520000186293d772d5160003ed8197946e63b37db29f0001233d109c24625a00084d0b34560872460003f508708700021551608700010700771f0183ed46e3b33af5ef4297946e608731c7543d06023d525a72d3e9018, 0x7204030006b13d071983e83f81984084140383270170a3ca3ed3af71470270b6f03c93b27a079b7f93b63cf7206db0008326b13ec70a7853ed6b100070c7863ed6b10003d33d775068600084d09825824663400084d3c71526e2718402404098, 0x60060000019a2de5fb7e26db0002345fb5fb00023519a19a0006b16be2ec6c400028c6be6be00028c6c46b10004d800d0090090003d071983e83f8198408414038326b16db3ec70270c3ca3ed3af7127fa70d6f06ee3c979c3be79f7f93b63cf, 0x567363b63237511eb6c473832034d19c7803d53403ba6db1902f96793400006bb6bf2e86db00041d6bf6bf0004226bf6bf00028c6bb6bb0001a734d34d00032362f28d4236c419a6db5fb6dc6c40007f474907b3b64ab1dc3236006dc000234, 0x2be2be0000133892be6822be0003f528c6264030001a73313310002362c92c900001c2c92c900084d3ed3e94560b30df28d7b400b51625a4b34b23f93713e546a4236f763440476576676268640233a4036c37947183956e61886e23b31be009, 0x4234563ed62665566465d44040855127a5fb57119a62600076245684d0b30df28d7b400b4233ed20527f40362619a6005fb1dc62600046e28d4233f971b7233d32f63b36c32be6bb3436260000163433430002362be2be00044e2be2be00001c, 0x1f62c937165734d28d4b34b283231a3ac45684d0b30df7b400b3ed25a3c73316f76343a57620093b662665d1ae2051ae00028d42365d27f40364919a2de4ae1ae1ae00000f84e5e069a1ae1ae0006554405b75fb7ea65d0007620df28d7b4167, 0x2465160001a70450450001a61a72252250006f763434034d0004047657664021857183400004ab3313310003f946a6e23552c91f66573310003e93e584d0b345628d0df3ed7b416700b5166336343404041ae4027181ae0007ed3f93e546a6e2, 0x25a3e53f93717ed1ae33134d51676265d71842942a8406643af2a528e6c41ae0003ae3b67056c400081e75774c47501e3d766400084d09825862665d00084d49c0f446e26d0b34fb6260007ed3f937137f49251651600084d4ab65533d225045, 0x4233f96552be62f46d4c77c80225a456f19070d00040b5a45a40007e874974a13e70c00084d3ed46b01825a7946fa3e563465d6e37187020003ed6dc74974a3be6e61233d109c2466ed00046e0070180577203e33d34716dc00084d3ed46b018, 0x4aa34d0000df2c143b43c84d25a7946fa6e628d4230b34563f934d71833d3c737f4920f449c72f2f77ec31d4c970c70d1ad0604bb4c74ae43571a64940e34d0007df62f5b771a00043a06006000028d42370d80d43556f7e24ae5e270d00028d, 0x6d200040b6d26d20003ba1ad37317a73e2a78185ce6c080b1ea4f55e80500500002351ea1ea0004175ce5ce0004055ce5ce0004372a72a70007e573e73e00043721773e00043a37337300084d25a7946fa3e546a3f934d6e26e38132c9720490, 0x4b24b37b416700b7186c36337191886e231a6f77207657661be00938949044433a7363da1eb7383b219c7803d576c0502be80d4352a76d27e244717a1905e21ac75c05000044e75c75c00040b6c975c00041744744700040544744700044e6d2, 0x1ae05040242a40463465d3c772f31a7b433d6337054827330500003f97e931334d37f49231965263300039e74c01e3e334d0003e584d0b345616763331a00084d3ed46b01825a29f1ae3e93e528d4230b34560df3f97946e66fa6ed3b370234d, 0x1537803b879001a28a3f930739728a00043a3973970003f97ed3712cb30700044e2cb2cb0004056852cb0002364372cb28a00001c23440b18c1c03f342728a44301a3073557cf01a00075d6e43b11ae00028d0df84d3ed3e546a46b01825a29f, 0xc840e4407e25112913f34355544275b84430004310e24270007df7e06083f300043129129100018c29129100048002103f6963970000073ed75f10746e0183d33d747146d7dc7781eb0576f73ad1ae6e471e72d7346eb3e93c45c43af008743, 0x6091115747e772a14325358c6652d94430002902d92d90005d466566500040b6216650003f558c58c00046158c58c00043325325300041a11111100048565265200040566565200001c29229200017b4434fc5116fa23b44300043123b23b000, 0x44040e0c81d929170f57400049c46e0b368b1f516b10b7bc4bd16b00049a3d084d42f4287e668b4804194186e771f10b7bc3ad36b1855d50e13a405746d7787777f14ab3713e20a93974434bc0cb5470635251c75545512926fa18e652435604, 0x183d33d74713ed46d7dc7780070576f73ad1073ec75f28a3d018571e3523b33b17db4437410b349c3e776c16b3f90df28d26d0f47ef37100b6fa43c43b7b415f14e58c0c61067ee28a00028d4234c916457454b3914ae19630b43e2e858c000, 0x75f7273b258c0007e52692690000183d746e3d34710073ed6f710746d7dc7781eb28a7017de6020573ad3d035271e3b37db4430080b349c16b7803f90df28d26d0f47ef3b237100b6fa74343c43b7b43e815f14e76c58c0c61067ee44300046e, 0x3b36ed72e6781af46d72a0003f41af1af0007183443ac77200042963384070567805346d3da72a00005084d0b34563ed0070181076dc4433d33d775f46d4717dc0f449c2697551eb6856eb72d0083e82095ae0447020000073ed3b358c685000, 0x10f79c0003f410f10f0000e55a85a80004225a85a80003cf3c920979b0007183ed3b36ee28e3b170b7950003e37777783e279300083246d7b239e7053da05377d0007187725575163c072f77a00033d84d3ed25a29f2c105072a7947726e6516, 0x4298403af67872e46d77d7937787776ee71e15f3be3b179574370b72f3a546a15379614c16e72a0003c179b3d128d42379c19670f7d519d1da00d3912f914c15246614c00014c14820914c0003f414c14c00028d4233f943e19d2e970f5a8291, 0x2582b24cf05000084d3ed70225a05040468640272e7943b36e605000005084d3ed25a51663440468640272e7943b36e651600084d3ed25a29f05072a40476268640251672e7946ed3af51600084d3ed25a29f0df2c143b43c05025865d72a77a, 0x77a00068b7bc10b54a72a0000504803ed3ac8326e63b36ed3d346d77d7b26fa48334533948446570200041a46546500072e7cc3e56e26ed00041a38438400005068b2b22b11671f50b30984c351600084d0df28d4560b37025167b4167050098, 0x2800029032632600048532632600018c40b3263260000501f568b1672b12b272a5653d142f51642870229f7184298403af6ee3ed70b7050533b63b171e77a3d77953c772f05300001e3d83da70579500029f3ed6e671e7943d742972e8403af, 0x48056568b2b21672b11f54c304602842f5164283843d129f3ed3e546b3c746a6e27a57053cf7337af3da3b672f7b000049d8240667af00068b42f7a47187bc10b4574bd7a50004802da3133196977a400039d04604600029002802800039d028, 0x53f7b00007d453f53f00005056542f5164283843d168b2b22b11671f54803ed4c30280467b077a3b37b772e8323d37b246d7b848334569d77a00041a38e7b80003847a570570b3cf3b178a7b57b70006ef3b68196e97b500078a7af78a000050, 0x77a41941834d66472f2bc3c73a57cc67846a1533d746d7777780ae79b0a97b07b77c53230ae0006ad6630197c50004856636630004056636630004856ad6ad00040b6ad6ad00081065e80d7b700048565e65e00040565e65e00042f7e6292299, 0x3893451cb5160003ed0534044027943d16866e66ed3b30ae00005068b1671f542f4802b15652b23d151642838470272a7180530ae3394847a40530000505653d129f42f5164287021f568b1672b12b272a7184298403af0532da48031932642a, 0x71810049330a2bd45b21d10000043121d21d00021b21e71921d0007a37d61001000003f510010000046110010000010021d42b10000005068b1671f542f7e63ed5390c81dc58b68e5aa20c15e2265515c553900043320c20c0004805d1720483, 0x5f853540820c4c902103f69742b0002261005e03216dd5dc1ad32100042f7e60c81d91dc29168e5aa15e10021d3233436dd5ee1ad42b00042f7e633318e68e5aa15e55110066321d6541bb1bb00043041a1bb1bb0002265515b621d000480319, 0x3550095164284b94ba3680b33805391451bb42b27f2ec40e68e5f853532125525240820c57a4c914b0215650090005d456556500040b6195650004312522520006e629f3ed6f705068b1671f542f7e64804284b94ba3680b338042b3215aa205, 0x2557bd5d904a1ba19e48a60727a53900041604a04a0003f542b42b00046158e42b0006f36e43b132100076523a5d56e63b329f0003ed05340440279405068b1671f542f7e64807180ae6f776523a76629f7626866e68133b372e3e546a6e2814, 0x47c81757148a6d730504a1a55f97e404a00042f7e627a48a6d704a1a57e44485f927c3b26e547c00006d47c2c500042f7e655132158e27a4951a44467671497013b12c57362b83d509f53f2b800042f81757149548f0eb70658e00042f7e6551, 0x4670d00d00003f00be2883510002bd30a4931a53ec3515f93050007e442e2658127670cc0cc0001d91dc2b82c50002142b82b80002345db2b800072e6e641810b00d68b7bc40440242f7e60c820525525272a5f814555142b0db53920c2b82c5, 0x29f3d13440ae24c3c86866e63394847a53b332145772e7cc3e53e911d18578e46a7990ba04a68e5aa15e5015512c572a1450cc2bd30a4934597f57673057013517803b27383d60a075053f6012b70d047c5c51821ea4c400900023851747c000, 0x500007a315104a0003ed05042f00900728a0181076dc6026f73d33d746b46d4b14714437dc3ad16b76468577842843f6eb47272d1eb4027967065d300900005068b1671f542f7e64803ed0534044027940097bc10b16b00d2c041841942836b, 0x28a00042f7e64800093af3b569184000474a74942908a7088047bb59c5b25514f86362441f50006f37013cb18200068b7bc10b0a07577626f50ae3ad01044f2c716b00068b2b12b272a0ae0004a70530a000068b04a05072a0530003f24301e4, 0x68b04a0504203e90003d33a47777783d43d70001f268b1670093ad6f505342f10b7bc0c242836b4194184803941f571f3d346d28a29f8047bb0572f41f50004802c07c12f40002902c02c00007d72f42c00003ae3b56eb7db29f00081e70842a, 0x93ad6f53d070318242f1f268b16710b7bc0c242836b41941848075f0b44bd02103f3d73e971f4433af3e519b4a84430000096f53d070318248071f6a43af69100444347274a74974e44300029044344300041a44344300018c4e7443000, 0x6eb4710000093ad6f53d070318242f1f268b16710b7bc0c24284194184804433d13ce2c033c37f7a50b47804713d33a47937da0cf3ba3af7274430000097036f53ce3d13cb71f46b3af00447272d7903c64710003cc3de75446b0007d633c33c, 0x71f0043ad69118242f4803ce2c033c37f4577a50b408109f78046b7343d74354f850b60109f00042f7e65215337743d70000093ad7036f53d33a43d746d79349f7803cc75f7da0cf3ba3af7270cf0007036f53ce47149f00049f3da7203b63bc, 0x2c033c37f7088047bb69e44300042f1f268b16710b7bc0c24284194180093ad6f57031820531f54436e40cf71f7523af69100409f4e772d4a801e3e23dd46b3e549f7707803e679079651609f00019b2f13d475f3cc3c47807913f14e7000053, 0x3d01757f57d30382651e32bd5e131b0380007d631b31b0008194a20020020004808047bb2f42f400042f1f268b16710b7bc0c242844f3944800096f505344371f3d346d28a29f8047bb0572f44430000096f53944803af3b56918406e8429]
private def c_0_5 : List Nat := [0x3f24857ba5210003bf3be7412f40001f268b16744f3944802c033c37f2f40020385173af7350380004803754ab7f169a51700003876803800048033c2c042f7e66ef73572f3c672d3be7276f13d00387675178167e7154038000461531517, 0x7780a952410b42f7e64804ab7f10082097136777dd7913a872d76c3be2f45210ba53327f40e52b29929553f2f40007e333b18e49353142d7df5330007d642d42d0003f248542d42d0005d453153100040b61c5310007d6521521000290521521, 0x2345c953300042f7e62f452b0cb5210004612f42f400023454d2f400009f4433a23d352410b68b7bc1f216744f3d942f0c24284194184800386fd6e83d03b56ff2f40030027db73c01572d3e47133a87dd7920380006fd3d06ff7276e8777, 0x42f7e620c2c45c753f25355447c2c400044f42f7e63ae76800870020952155154d2f414857f7fc1835210003f557f57f00046158357f00017b1dc53954e14854d0003f553953900046157f53900042f7e65211dc54e5330db521000214533533, 0x2b12b272a0380003d34b143f4021f268b16710b7bc0c241941809f44f3d97777780a94433a252446d42f4283947e600903875071e81a7db5210576ef72f37f3be3c074346a1537960ba2c45812052a95c753f26855447c038000433268268000, 0x48046d4b143f40252154d72e3e53eb46a76d4823893452ff4a25836e84ab7f137169b52100048037f33948469d58300046d4803af3b56e873537f3394843893452ff69d54d00052472e3af81a73452100009f44368b1671f23d33a2038053750, 0x41603e03e0007d72d52d500029003003000039d0300300004803893452ff5835d30004844808047bb7c15c900010b68b7bc44f6fd6e83b571f72e54d7662b12b272a58e0004733eb7987993c254d00044310b68b7bc1f216744f42f0c2428, 0x34330f5e45e01dc5db0007d630f30f00010b68b7bc1f216744f4866020530ae72f3eb7cc67881a7236190004804ab7f16ae60200042f1961c72f62d548a03e5e01dc5e43236a27f17e080d5cf5db0002145cf5cf0002345cf5cf00040103e03e, 0x17200000f3872130003f203d03d00041e0363f721a4001a818b03d2134240130fe46f3f61864261893fb62357615103d00039d04d04d00042f1f268b16710b7bc0c242844f3945c901e81e42a7005d30024844803395214437c10304bd5db619, 0x7a03c63eb34e6770db4a840029917200048540040000040566e40000042f48020515e60b4e42130be69071517205b7673874a610117200042f4800c81dc60b03d54e21358115e6903f017271576738705b1014a63f60002344883870007a3172, 0x5dc4ab72f3eb7cc30234e80046f7a067748800048546f46f00040b6c646f00029030230200042f1f268b16710b7bc0c242837f48448033944f04d4bd48a0206973945c981e42a7003c84434194187e600954e1725815b405371f3af3b580072f, 0x5512055b41720004801dc19e1d15975dc62f4ab5886ef13931f7674931a431f0003f558858800046158858800042f1f268b16710b7bc0c242837f48448033944f04d4bd48a0206973945c981e42a7003c80024434197e60092863f617219e1d1, 0x3858e37f48448033944f5db04d4bd52133f48a02069701e3945c981e42a7003434270f63c87137065d30024197e600948831f1720c83f660c20c17200010b68b7bc1f216748044f04d4bd42f48a0204843390c242837f3947e617220c57160c, 0x42837f4433944194187e600960c20c3f605358115e4e40be71505b4a67e410142e1a50e64a522d06b6da05b00010b42f7e671f5123b580072f7a03eb3c00930db46a5405c52993f600039d09309300009f44330f42f1f268b16710b7bc0c2428, 0x248433937f5214437e60090f633f42734330f48a0206971721c72f92f659731f05b0c82055b455157120c58105371f3b580072f7a03eb3c034e6770db46a40029906b00068b7bc16710b1f248044f04d4bd42f48a0205975210523c84840c2, 0x15e4ab6906ef1544a014a3b980672305b00048442f1f268b16710b7bc0c242837f44f39460c05b22b05b00043322b22b0000c82055ba17200010b68b7bc1f216748009f44f03858e5db04d4bd42f0c24283945c901e81e42a7003c87137065d3, 0x20f20f00048522d22d00018c40b01c4ac22d0004801f268b16709f03858e33906b01e52148442f10b7bc0c242844f3945c90025d36191961c71724432d581e42a7002f95db3c871337f7e60095936ca59760c20c25d05b1dc1ba1d15ba5e90cb, 0xc242809f44f39403858e5c900248448033937f5214437e600901e5d381e42a7003c87135db06b6191961c72f917205b2f648a22b5c705371f3b580072f7a03eb3c030234e67746a22d46f20f23031f05b0005d431f31f00040b62b31f000433, 0x4612f02f000042f7e66ae7e080d30233f77434e00021433f33f0002345c133f00048530230200040566730200022d72f71e7cc81a22d00010b68b7bc44f05371f3b581a72f72d3c622d0004804ab7f137169a06b00042f1f268b16710b7bc, 0x7446f107922b47c07900042f7e625220e60c53f22b28448a22b00043120e20e00001c20e20e00006f25d47460c1724880002902f82f800068b7bc10b48605371e81a34e62f2f080e6012023f634e0005d43f63f600040b61f3f6000461202202, 0x22b30425222b0001f268b16742f10b7bc0c242837f48033948444f3945c900206b22d5214194187e604d4bd05234234e4832f85363c048807919b72e67881a74a74008a07850b22b4357df62f22f20f1415b90790005d451822b00005272d3be, 0x7750304bd0524434194187e600922b3e53a979874079972d0ba3af47c71f25220e0537335c753f71320920c2452bb3b934248808422b0007d45414880005d450c3420004332452450005210521f268b16710b7bc0c272e67881a74071e078053, 0x7c10302f84bd34e0523455363c022b25d47422748a2866597bd5015c705371f3af7403e50785400380004332272270001f268b16709f03858e05b42f10b7bc0c242837f48033948444f3945c900206b22d5216ef0797c12f834e3455363c0776, 0x6e34875173e572f55702622b0007036f50790b475f7801fd09f00075d77e3cb0790000091f268b16716b0383ac4438323d33a47b205b00042f1f268b16710b7bc0c24287e648000909f44f39403852158e37f3394845c900205b06b6ef22d079, 0x6f526916b0102c70c200084d2580984fb16b0004a705b0c200084d12309c4fb05b00000942f68b1f210b1677bc0c241841942816b0383ac5a56f54434bd0531f505b22b03800022b81322b0003ac71f3af69184042948000949f09f37f339484, 0x4365e611500083212d40f1921fe1f528d4234ae1ab1156a30f722d70c0f70001a732b22d0001921fe2e22dd22b60622d11577e1150007e527322d0003f528c62a22b0002151f51f50002344091f500003884d49c0b30f44560090c2757762, 0x52a27c0004372ce2ce00041d3423420004226aa34200044e32b32b00040b49b32b0007a834f01e77572d4e72f800070383212d8134c949f0f72731cc6d812222d70c0f70007036f511531e6d81ad7df7e01d17e24f54e909627300041d115115, 0x53636f72d15f7804e73f00c038344b3c07904fe7ec74974a74026f24a2604c913e1645860c00007e526f26f0007036f51820c340f19215932b17a71f0045ef4297087467f407b2732191cc6d822d31e74974a3427cd3b013378027c3f00c02ce, 0xc30f71822f827c4ae0c026f34e78075f3cc0c000028d42384d49c0f43f91688171060c62ce3717ee34e00074974a3b02ce00071f0047463f944b74974a7c23b046b78026f0004a00c340f0f484d49c2f771f0047467f407b3f946d01e775776, 0x3cc3f027c2746f463734e1ac03227339a1ac0002191b628360e39a0003f534e34e00021551b34e0007e527427400043a39a27c00043a39c26f0002150f70f700023440a0f70000f484d49c2f731d71f0045ef4297087036f57467f407b28d423, 0x3f91ac83212d8134c90bf7803cc46b75f7c244b0bf00026f40f3f916811677e0790bf3cb3834fe6472550bf0000045ef4297087036f52f77467f407b3f91821ac1682ce4c97ed22d3711060c66511ac0007034a073e17a26f2766f528d423780, 0x3ac4a47132730000153c87086e83ad1ac0001a73540c000071f3af0045ef4297467f407b0380df28d45684d0b300b7b443b43c49c0f40097942f76f570331d0c08180f70bf7a834f2f88131820bf00073e17a2767036f571f0047467f407b, 0x73f01e7f33a13e572f7543c03527522f873e27617a26f3541fe6322b90c84965071b212600043a3693540007523a175401e3ac27c8180c315940f17a19229b1fe5232cf0274962411c72f800043729b29b00028c3f545c27c00019b3a8791274, 0x6e836931d2ae01e7757764ad15f0426ac0bf0008404297083ae3d27203690003f937f3394926592f80000090383f90df28d45684d0b300b7b471f3af7f407b0045ef4290bf3b51ac74a74949c0f43ac3ad2736e864f12637f4927a004427472d, 0x49b0004365fa49b00028c3f561245c0003f97ed4ab3716554430003f97c04552f840a0006e86fd7663b554d72e1260000380df28d45684d0b300b7b443b43c42349c0f43f900971f3af0047465ef4290bf0c03b574974a13e1267087c04552f8, 0x7f73c80453f937f49200244342365580d4352a262d45c4fa7e249b1052f81b746c6e127a3af52772e7cc0833e578e1050002351b71b700028d0d74c910546c6e129e1050004671051050004011051050002360d70d70003f40d70d700041d49b, 0x28d4237232f82de2de00041d50c50c0004226bc50c0001ad80d4354fa0601b72f840e4ac00041d2f82f80004226af2f800041d1b71b70004365ec1b70000090384560f484d0b349c0bf05b6f53ac2693ad4fb0981260df28d00b7b40c040a, 0x1050003f51051050002151a77c41050000380df28d45684d0b300b7b40bf49c0f44fb0453f900905b6f53ac2693ad09812637f4920c040a0024431051ad4ac5b740e50c2de81f06072e7cc3e509246a4f21d90920002154f24f20002344f24f2, 0x4226c24ac0000380df28d45684d0b300b7b40090f449c0bf05b6f52690c03ad3ac4233f94fb09804512637f49240a0027f74433c809262f1054fa72e7cc3e574078e02208345c5044ae1832de0920002152de2de0002344ed2de000431105, 0xdf28d00b7b42690c00922584232250c849b19a3ac12640a0027f750c2ec3f937f2054433c82554fe4ed7136ef4044027060841f51ce1b781f3be72e7cc74a3e508378e1ce0006f53ac7136ef62f3234fa4ac4a03b90837234ed00041d4ac4ac, 0x380df28d45684d0b300b7b442349c0f43f90090bf05b6f53ac2693ad0c00922250c820525849b12619a37f40a50c0027f72ec4433c82555674ae1ce4e84fa7df0920002154e84e80002344e84e80000090380f484d49c4560b30bf05b6f53ad, 0x2733b737b3ca7153a15184737913c27962e837649451b00046d46a76b0563c279851800044e5125120004056825120003f54fd4fd0002154fd4fd00075781e3c86e83b681981b81d4ed00040a0581ce0006f571e3bf0bf15d0003f415d0bf000, 0x4332562560006e884d49c0f44fb51b09452a50418351b00028d4234fd5210944ae2de52a0003f528c61552100027f4b143f40246d3f93717ed28d42384d49c0f46f70584fd7000253b62ec76576675123a71b7503d83894903e36f551267c, 0x18118100028d4230c825649b4fe19a0324ac52a0001a61a72292290001a704804800028d42344d19670f62c1da44d00041d0e544d44d00042244d44d00028d42384d49c0f451b0c82564fe0940324ea5674ae51b0002154ea4ea0002344ea4ea, 0xb300b7b443b43c49c0f40096f571e15d7503ac2693ad5247db16b0c03d977877715f1ce7067004ed3d47132097077dd04479127476c51b3397686ef72f3b93c079616e44d04834322952a4fb79c08f1964d04c4181044000433181181000235, 0x52a0003ac2598180c315909b40f17a19229b52352a0003ac73e27625917a26f3546322590000c040a4d00000384560f484d0b349c04405b0c20923d34b143f4020097942f70cf7031821ce0000c20923d34b143f40279346d0380df28d45684d, 0x270870034f2693ad27351b3d97dd7a051b0000384560f484d0b349c04405b0c20923d34b143f40279346d0df28d00b7b43f900937f3394921af7787771eb1ce4d00027087064433ad3d46ef73572f7073c652a3af72d7273be1ce0003d052a, 0x2f70cf07903800051b0c20921ce0573d34b143f4027930380df28d45684d0b300b7b43f93ac2693ad5243d93b53ae0036e97db74873c01572d64f3e42733a87dd7925400000441ce23a0384560f484d0b349c05b0c20923d34b143f40246d009, 0x78f6a751b0003cb3dd7522750006e27920cf3e56a73dd76e1ce0007927906a70cf00084d0920c134e0c20007e50920920001a62750920003af0043d379373404400000903884d4560f40b349c0c20923d346d04405b1ce05751b54070349f29f, 0x3d946d6c367881942984054d0000097036f584d0b345603825a6e73af0046918404290446c349f0c21ce72d5402f131c75276e4725410003e50b05400000090386e73af6918404290446c349f7187036f546b1ce27551b3e53ef4a81ce000791, 0x7e52422420007185db3b97125c100003800970354129f5c13e53eb5406e274072f7183af3d23d95db6ee01e7123b972d54100049e3f14a05db00029f0097036f503854d72f7203e43d17c355758e4a071849e5c10006fc7123cb58e0000383d2, 0x4ef7df5220000c307e40f52224f0835095220003f55095090002155095090007e524f24f00052252715e52200040240484d0988193d10587287e925981815907e17a5222b45e60004372b42b40003d073e24225917a38225900043a382382000, 0x46d3d35220003e546a5400385413ac71840240484d8194298403af6e70982586ee0b345628d0df3f93ae7c04550887f801e72d3be6f05c178d3c97af5e674c52231a4d07b44d00008194298403f90583137e952281827624240f63108b440509, 0x1ff1ff0007e520120100043720120100081928e3ae7056c42435270000385413ac7188194298403af6e740240428d0df3e546a4d063431a3c77b452272f28e7056c42434d00004024040388194298403af6e763433d84d25a42a633705482733, 0x31361200065131e3255e43250001a73253250002260f46e700d7725e662e3f945543d32a1ad1d15ec3137053cf3485c85fa0004175c85c80004055c85c800044e5ec5ec0004056715ec00043121b21b0002011ff3445e60004311ff1ff00001c, 0x4233f945e6127051ad36c3134db61902061200028b76281e75774c00701e12461c00044e61961900040b6cd61900028b0f477242a6645fa62e4298404553933af22600700d43d1ad1cc1d16126150000f477221b5e662e2263f970445e325705, 0x5e45e75c835b35b0002345e75e70001a704c04c0002154ec4ec0002344ec4ec00062e0f422665132531e7125e432379e00d1c632500028d4231ad36c4db5b302005c31e69861f00043a05c05c0000f477242a62e42984061c84d0895e622628d, 0x42a6645fa08943d48f45521b5e622628d4233f900739300d3af45e7053136154db5b302031e3236196a91b619e35b4ec00062e0f477242984021b42a5e628b2263f984d08961c45548f43d6123af46e6f53ac61f32505c3137054ec80104c348, 0x22628d42384d45548f0e043d5fa0894ec6f55e735b19f1d14db0205b361231e19f00032319e6a961200028d4234a124319f18422b19f00043318418400023518418400028d4231b61cc4db5b302005c31e6985e700062e0f477242984084d28b, 0x6154e80896e700d2a25c85b64de05161c0001a705105100005c5fa6f500761500028d4230203f931305c5df33d5e26a21945fa0002345df5df00000d35b6e74ec0004a100d3b776476379d79e3ca35b00028b0f477242a66462e42984021b5e6, 0x28c6a561f0004175c65c60004055c65c600042984028d4233f95b52191b61cc65331361c61f02005c6e66f562900d3236616a901961c00084d61f4db32a08961f00084d7ed4e80896e700d2a23235b661f0003f931342984084d5b37ed80d, 0x76471279e3ca2f300019e1ba1d16cc5b336c80d69662300061c62361c00028d42384d31e6231b61cc5b37ed80d2a25c85b60514de02061569667636e62300031e28d4233f984d5c55c62a234804c5b34dd1ad7e00206513136c461f7057bb623, 0x1942f30002362cc2cc00044e2cc2cc00001c4052cc2cc0003862cc67a2cc00042a66422a62e4298402262f31b635b19e1ba18360e2f300062e42a66431e42984021b0f422628d42384d5c63af04c46e4dd6f502005c3ac6234a145000d3b72f3, 0x75c67636c5df00028b0f477242a66421b19f5e62262f35b51b628360e2f300019f28b0f477242a66421b7625e662e22628d4233f984d22a31e2f36e700d19e1ba1831d160e32a1b67c07ed80d5c622b04c3cf4dd2cc02031305c5df33d5e26a2, 0x21b8406644ec61c19e1ba1831d15df2f32192dd5c65b532204c5b34dd7ed2a202061569667636c19f0001a732232200028b0f477242a66421b76219f5e66e728d42384d62e22619e1ba1831d132a7ed80d2a22f32195c65b504c31e4dd0205fa, 0x45a45a00040567a45a00028d42371840240416b0203f970545a3863483cf19a48f5df71219e0334e403300044e5df5df00040b6ce5df0003f528c61845a0004372a62a60003f528c45a2f300028d4230f484d62e22628b5e677219f76242942a, 0x2d7e84cf25a0000385413ac7184028194298404d06784b143f3af72e79346d6ee6e740428d42384d0b345625a63471e2bc19f3be16b6f007e05c02081873e27617a40f2f326f1fe2a603339e7e97787775ec79b36e5df45a01903300044e, 0x40719356625a0000093ac28a46d8133d316600028d42384d0b34563f90385413ac7188194294028404043af6e72580984d067846d4b143f5270337c008854d46a72f72019f16b05c02063160610f2dd3014cf25a1671665a60330003f4166166, 0x65f5b40d71d94cf4d01480c00000e54d04d00002354d04d000043656c4d000084d09825828d4233f916b05c0206316051182ec2e84cf3011484070000e53013010004225b13010003f41181180000e525a25a00023525a25a00043625a25a000, 0x7e080d0224db40700043a37237200043123f23f00003300242984042a81e46d6783e554078d0097033eb79979846a3d377677501e84d4024040982587f70b345628d0df3f90383d131a75743c43b7b449237f33916e15f0c025a40720121b, 0x54d36e37b62d6057df27f40e4df23f0005df0192ec45a52143954d0003be6f06e784d40240409825842984028d4233f922620123f24227c8180c315907e40f17a19224f1fe3724075417e23764ea60a3132d775c23f00060863b1942824dc541, 0x1fe4073725412596fd52328e2b472808b00043a3812590003be00281873e27625917a40f75672826f08b3d47ed1fe6f352f2b308b0004372b32b30003be6f06e784d40240409825828d42323f16b07e05c02081873e27617a40f26f08b1fe2a6, 0x31a3c773346a7b470552228e72f0330000330386e77f700228d42384d0b34560097186ee42940242a84040481e25809846d3d367801e7757763e554025046a3be5c16f070378d3c90c023f74c08b0c315907e40f17a32b05b19227624f29b226, 0x68b4024042b22b142a81e4804203d17337577053394840c023f0003847a40c000003368b0381667184024040024298403af6e72b22b11671f20b30984c308b0000380df28d03300216671842940242a84040481e3af46d6e708b3d36786343e5, 0x68b4024046e72b22b142984042f7e638118f2db27954a0e912e80f59f3810007a312e12e00001c18c2792790007d72db2db0003f27d718f18f0004803265930e93810007a37d60e90e90004802dc41b31369831a0004803d17574847c124f000, 0x6ee5c17033be6e77f77184024042b142a81e00248004d03024f31a6e86fd7f03c238145674c2f249342e7f533b2bd7671a58165eb0300006e84024046e73c968b2b22b148027f2ec4563260e921b53956525645600018f27952b4560007f16f0, 0x71824f6ee3be6f068b4024046e72b22b142f4802980e941b21b31231b54a2f02bd1ca6c019330a7d34934591757678165ee30d22848a47c02557059425422800040130d30d0007c57b732329800042f7e604d77453f24f00001c29804d000, 0x71842940242a84040481e3af46d6e76ee3d36782b17f72b201e7757763e554025046a5c170378d3c908b4184194280a923f3943eb7987990ba0304c309424f22818f2da54a0e930d65e4ab3236e86630462af5b403000042f7e62a229e48830d, 0x1d161233f2da24f0007d632823f0000386e703003368b1671f20093ac08b1666f57f804a0503d142022800072e3e546a0386e703003368b1671f20093ac8136ed6f50883e916600046a5573e508b00003368b1671f242f7e6480038009002166, 0x42a48239e3940003d379338100067872e7933280000386e703003368b1671f271e25072d3d17b13e91537f830d0006ee7184803be5c16f070324f7b765e18f2da43d4895b57bb24f0004804ab31e32323f49330a2bd7e41ca5b55e443d48f, 0x2b108839442072f3c73280000386e703003368b1671f200924f3ac08b6f57033d13cd3e90582987f80882da6c324f0000386e703003368b1671f20097184294028404042b12b224f30d3283e546a38101e0884203d13c76f539472f7fd6c424f, 0x23f81080d5cf5b834532800003342f7e64080386e703068b1671f248000972e3e546a1667186ee40227904d4043262b12b254a19332846d01e7746c030d3be5c16f07031ca7d37e41752bd76730a8164935cd23f80d81016600068b4024042b2, 0x4c84df2060b300001630c0160000386e703003368b1671f200924f1663d338146d30d3283ac08b6f57f804a0503d142016600042f7e64086e768b4807186ee4022792923be5c14043266f07032b12b254a1c31ca7d37e41752bd76730a816493, 0x39401e73374c7054848045930b300003368b1670386e72287184024042b12b21f20090304803190583d16f50e954a21b4298406ee42f7e63d338146d30d0161c31be3be2f013331b1ca7d31757678165e95f00464c30b30804194ee4bf0757e7, 0x4a068b1fa16656b1730007a31731660003e93d10b30000380668196ec0660000386e72287184024040b34500667f682406600003368b0386e72287184024042b22b10301671f24800091663190586c43d16f50e954a18f0b372e7cc3e572f46a, 0x3046d39e72f3aa3a503345078903800043d36c36e2a267603300036c43d45100982c34707b36e2a267603000000903803368b1f21670300663af0440045ef7464297186c33ac08b49f0886f57030b31731ce72d5402f131c75276e472009000, 0x6e708b08900a0003f508b08b00021551008b0003f936a4393ad4024048194298403ac72f7203aa23c37f4923c87690447fb7a01246ee3b87396f03a106600044e04404400040567504400082400c00c00000c82100c0003f936a4393ad819371, 0x49e00a03082577577682734782c0097847833d400a0003f981937142a3a572f39e46d03082082382482536e2a282745a34749e3e182c82d78e82f83103000042a81e82082300c3ad40240481942984084d46a00a0663a37693aa1533c10b926e, 0x46a7847836f63c17967973e61ca00000916778218f00000946e16700046d82582734782c82d00982f47578478336f45e7a66f68313d178e7573c00380002a63721fe0300008194353f937142a3ad43936a03881e82046d82300c36e2a245a, 0x2c60002c619646d2660003f524f24f00021550d24f00028c3f56202280007e51f21f20001a62661f20007e710846c10800046710810800046a84d0f449c7fe4734fa72e1530603a272d1ce00040240442a81e82082303818f7847831ca36f038, 0x3280004b184530d0008194353f937142984084d2c66e73e31f20ac08924f30c0008193ac3f937100a6e803843d6ef03043580d40240442984028d42384d0983d171e3e31f27930ac22824f26619005e45c46c22619f20121b28461c4924e21dc, 0x84d3c12580982e95096100f419f13708b3c055771840243f4b160150661b02938100043313713700030c01e3ac3f981937100a6e803843580d4026e76f60c70094b030d43f19f32845c0332790c700081942984039b84d0893f931305c6c44fa, 0x4353f937140240442984084d46a1ce1081533c10b926e3ef6e708b0891080008194298403f937143500a1ce46a28d1083ac6ef03080d40240484d72d30c0c73c172e38108910800028d4233813e510214338100084d2580984cb3e50000312d8, 0x7052c91f63c73cf32e38100044e32e32e00040569432e0001083ac3f981937100a6ef0306e842984040230c7fe6fc0c747271e72d28b3d06fe3a838132e0c700000628b3c63c87907923b83810006e771f0e13a24b171e43f28b30c00000a819, 0x4027fe14771f43f0e14b10c70003f98193714024044298403ac43500a0c74a100607f8241ce7f66fc45049e7894633a86fe00a0003ac3f981937100a6ef0306e836e2a20381080c73d171e38146d01e0e12c60c70006e842a8193f948208872f, 0x18f00984d81942984008939b46a2c64b680c24f3d97ce0b926e50a2c600084d81942984008939b6e83ac6ef40228d4234b179343f19f28b3284fa71e0205c145c77b2e249e5df2c60000064a13ac6fc45049e7894633a86fe108000819429840, 0x936e4b02c63e90b926e4f108b46d3eb70570b78615b7787773d42c600018f46a3f93716e81ad84d0b926e08b23c3eb70545615b19f4fa05250a48806f4f10002154884880002344f14880000587053c845600079679776a47630d43f3e9000, 0x3c837f4923c020971349e46850d7923a872d3721fe19220040f17a0c335481804424227945c5df2e22420001eb7127143dc50d00042a81946d48208877877770b7863d44f10003f98193716e80074298404023ac84d46a0c76e76f610839b089, 0x24a1a96352420003ac3f98193716e80382c642984042a84d6e76f639b0890094f182c3478278254a32424b680c7f824f4563e328b74c24200042a2c66f60093ac3f98193716e80384f182c3478278254a34298406e739b36e6ef74d01e775776, 0x6200020527f15e61d6762dd4550e04035100003f92c634d37f4920442c60003f93832b50442c60004372362b52b50002c624207f8242420002c63f98193716e81ad4298404023ac84d36e03836c2420f449c7fe71f30c0e10604f14fa4e8245, 0x72f3a339e46d82c34707b36e2c64525100440620644404df06200072f84d8194298406e708940240428d4230df0444404ef5bf0250621936c046c4f25ca08f5222847987995a83ee09070f3fe1440620002365225220003f40d2522000416062, 0x8406f66e73af3d08325953ca7127fa3b777b52f00048824f06f52300072f84d76923c1f20ac24f5220003a339e76951000046a84d3aa1530b926e08b2c60008192423ad6f618f36c00984d4298406e708939b3ac6fc3f936a43900a3711ad3a5, 0xda0da0008191ad3f93714298402423ad6e739b84d0890622c65105233ac6fc6f61674020094b052230d43f76452f72f43900a3a17397785403e93eb27754d0520aa52040f1920aa0006ef73739e54d00084d4b680c24f54000071981983e83f, 0xaa56c7967974760620006f600984d0b93eb78578656c7787773d456c00072d84d8194298406e708940240428d4233f90524db4ae1c37d54e10da2ad4c170f04451f10326410f02556656c00040b5965660002362ad2ad0002360da0da0003f4, 0x46a3c17f684d09825828d4238467ce30d45543f67619f0192104f76070202420008194392012794fa45c05c2e22dd6cc0aa00000a3f98193711ad42984040284d2423ad43936a6e76f639b0890091674b006246a2c651072f72052230d43f523, 0x50903836c36e4298402c66ef1ce3721be1fe13320017a35424200945e4517054552420008191ad3f937152306240240446a3c11535223ac7f684d09825850903836c36e00a3ad36a24200945e7a64517fb7a048f7dd61905218d4db2c6000404, 0x982583f98193713ac5090382425102c676976a3e32420003d23da7052c60003f98193710624024047f636e3ac84d09825850903836c0aa3d11ad5232c624271e0764fa4e82262420003f981937106240240446a3c11535223ac7f684d098258, 0x24200006240240446a3c115384d09825800a3f98193711ad42984028d42324208906002205e72e72d46c1f27933a23e30ac2283722662844516101942804e21f200022620132a45100028d4234ae27932a37200006240240446a3c11537f684d, 0x3c18194298401f239b72e7f624a15336e84d09825800a3f93711ad3ac28d0df06005e72d46c3a23e345172003836c24463505c1a932a4082992424c85101521da7b471a33d05e0004357df4b05100004174b04b00004055d04b00000980cb4c8, 0xac76981e36c2444886350f445105e0003f98193711ad36a05c1a94e848800005e06240240446a3c18194298401f239b72e7f624a36e00a3f93711ad3ac84d3a23e30ac7934517204880386c036c24432a63543905c4e80ac00006240240446a, 0x2106075100001f24883f98193713ac4396e803836c0aa24a2446350aa00048806200a8191ad28d42322620121b00d4db5b336e0203236546990191f20004a17af3c90ac00006200a8191ad40240442984042a46a7f63c136e1531f239b24a05e, 0x59536c81e46d0526c04f007807a78d07a00051045a5db49e81942984067659318f03847550977b24a2456355950008191ad4db59459400028d42302051084d49c3f98193711ad42984032a39b50903836c5936765940000e048f606593000019, 0x3ac28d4230aa5944ae51007a4f036c59367607a00040240484d0982584f781942984028d42318f0384754ef78219424561316b02d4f00004881f228d4233ac00a40240406225884d0980aa5944ae51005e1933f98193711ad42a49c45a49e5db, 0x50434838182101e4603e359400051059367643945c24a24463559400081e18f7847837a636f4f00003ad1f26e871e3a201e7cc48272f48800084d0f449c0aa1f200084d3d109c1234fd0aa0001f248840240484d06209825800a3f98193711ad, 0x3f55135130002155135130004024040ac3d103871e82101e4603e35950004024040ac42a81981e39408872f3a53817053483810008193ac42a4f036c42984040240406205e0ac36e07a08328d4230220603f937159436a05c0aa45c71e24a, 0x40240481942984042a3ac3f984d1ad37100a06205e0ac36e07a0890604884516ee37259438146d5956e872043936a3a37f951072d2507b145a4b680c3e15967fb7a06f03b800a00025884d0983ac71e72d3d13a85137433e17a07fb3b8596, 0x4024040ac84d09825800a81942984028d0df4b680c16305e7b45ec3190624352a26542d73233a30003193f936a81928d42307a80d6962d71903816b222f2d70003f528c6223810003f943936a31965107a0001a734a06200084d39b08950605e, 0x2051f5094b515e19f3a30004334b54b50001a64b54b500077677540240484d09825881942984049e5db79b59439b08950959600077577620972e59478d0b059400072e71f7757763c13cf3e27657668423d074c5940003a572f3f936a4393ad, 0xef2b24cb5b10001a70ef0ef0005a66fa4a45a600028d4233f984d62e4293138404ec19e1ba1d134d72028e7ed0895b34db3230206995a60003f936a4393ad4024040ac84d09825846d00a81942984028d4233a359645a2a20195ec5df39b089, 0x1d15b139a5d05b332a5e65a600084d62f0425095e600028d4233f984d80d43543d2a261d1945c65b55c222e04c2800874dd46c7c005a6765d000040105a05a00041605a05a0001a61a722e22e00025884d09828d0df7ed5b332a62f4ab0427b4]
private def c_0_6 : List Nat := [0x7036f55d05ef0006f67043cd5d00000df2c143b43c5b124646e78578654f1685b10000e554f54f00043654f54f0005b13b53ae8196ec5b10007206e83d93d231977577631c5b10003f40ea0ea00062e05884d5a623a4a700d09825819e1ba183, 0x61800028d42308760e02d61500045548f0e039360e1145fa0004671141140004175505f000062e19f0580f428d84d2265a621b7186fb7194a400d3956fa19e1ba1830ea09c12339a5b15ef5c62c820d48f08760e0685a60002364372c82c8000, 0x7a079f17159b0204d310c6206a033769e6591944f462275f3d02b475d4470b51fb1f51fb00026c0b68186220007e526c26c0002154f44f40002344f44f40001a733733700028d4232dd02d4e919461d6086186200003f93743718196eb7183ac, 0x1f91fb0153ae7a079f7201713d215859b46d0050206011903e44d378e1431372d85781580003f41581580006fb00d19e1ba18339a84d6fa09c12328d7197183955b15ef2c15f05fa7041f95d00df43b43c23a4233f962e39311461522a2440c4, 0x84d3ae7203d246d0056c36013e44b63d96e21637045d013743c43b1f93e11807a079f2d817159b1fb0002260f45a61ff6fb00d19e1ba18339a2016fa12384d09c19f23a71971828d55146c62e0580c64230df3f93952c15b143c43b7045d05f0, 0xd12384d09c49770424646e78578654f16849700028d4973cd1f967959b3597a079f1714970006fb84d6fa09c0df2b24d305a6995df0fc3cd59b05a0001a70fc0fc0002260f45a61ff6fb00d18319e19f2016fa23a71862e0580c628d4230df, 0x23a09c12300d19e1ba1831d139a1581fb05a0204d310c2b243c43b49770424646e78578654f16805a00039a00d12384d09c23a28d4233cd7033932465f011461522a2446206a03233375dc69e1944970006fa23a6fb0df05a43c43b49705a000, 0x84021b20122628d4233f984d19f05a4ec05836e36a15880d2a25c85b60513234de69602005a0003f93ac0f471881919f05836a05a21b20122684d6515ec0423252195e715800062e19f05828d4230f40df84d2265a65512011ff0c646c6fa6fb, 0x2a266f31305c0587056c445561c3d16e732508919417b4e83f32460004173253250004055c33250003ac71881984d5c85b649e0514a14de37b36e33332305c6dd2460007188194298404a107b00d7a63476e782c3af1fb0003ac0f4718819429, 0x40240484d0982588194298402b213d24600043313d13d0001a613d13d00046713d13d00024e08913d4cb13d0003ac2260f405a71840243f4b11fb1ba24605a0002260f42013ac71821b05a24640240481942984028d4233f984d37b38636e15e, 0x16305e7b45ec31906280d4352a22d775c32318d5b624e0001ba3f938636a4393ad00a42a8193ac7757765962094f005a24e5ec80d4352a26045c818d24e00040240484d09825881942984028d0df3f939b08924662d5097b438363333d24e000, 0x1871870003ac7184024046e72588193f962d4352445ec6314397c070540a0000f484d2580980de3af0003f40de0de0007bb40a3a300001e3e32d70004024040ac84d09825846d00a81942984028d0df3f93ad43936a3a572f3a31ba24e4b680c, 0x7b42463af0844970004024043ac7fb6e80386ef84d09825800a81942984028d42340a05c1a93542de17a32b03473e29b4075410840008194298404357df24a3724e856708408340f7a027618727c0340340003f518718700021518718700018c, 0x4e840a5671a92795c20840002262015c24e80000df28d3ac6e80388194563a37b42464024043af4553f937f3c83d108422620121b61c0840003ac24e6ef6e85951be1333be4024040ac0383d181928d0df3f93861ba05a7050592d774c37f3a3, 0x19040a00000a81928d4233f943936a5ec80d43560422819024e0004024043ac0ac24e6ef6e83d10385958211be3be13349708474c01e4603e30840003ac6e803800a40240481928d0df3f93c837f4924563a34557b43af24608419e1831dc39a, 0x7203ac6ee40240484d09825800a81940a4604974e86f064f3cf7127143b84e800000a81942984028d42327929b17a35475c0222e250660724a4e80005ec32a1a949700081942984028d4231917df22845c19046000028d42380d43545c228, 0x3f937f3ac0384024048194557c061c6731dc05c4dc12400046d08440240446a3c176a0e13ac8194298401537691246ee3e380c84d4b67f600a3f924e40a4604e83723861ba7fb4ec24a5672e275c05c1a92de03403400028d42352245c0224ec, 0xa28d4233f937f49204432505c7e240708400081942984028d4237e080d2dd4075b35e702032331e6125e406600046d4024043ac84d09808446a7f63c115379679776a7690e13e37203d103422620121b19f3c81247051a306617c034000492, 0x49e5db77b4ec00046d74d4a774c5403e324e00003446d8194298403ac84d2260f420121b1fb6e76f608918f06617c45219f17c0008194298400f46e739b20122600a08417c17c0007e232520527f61d17c0008194298400f46e739b201226, 0x3417c3ad7fe0e171f03400017c03446d00a8194298403f984d6e76f639b08900918f82c34707b32824e0444392796e845c3c837f2e262d56725517c0006f60091674ec8194298406e739b04437b44045a51015e18d32504400062d044205044, 0x76c14c1291434c824e0003f41761760003ad6e83ac6ef8194298407fe0f442a03481e00a40228d4233f90c771f30c3940880e13a23be72f7be5242c91f67432cb3a880d43576c45c17c2d80c700044e17c17c00040b6d317c00081942984046d, 0x12400042a81e4024043942c67f617600042a03481e4024048194298400df84d0f449c3ad7fe6e80c71f217643c43b24e0e17cc72e72f3c139446a0c700040484d0982586e83ac6ef4b143f2a52c672f7787773c715f3e271e1be3be1337433a8, 0x25800a81942984028d4233f940a4604e849737238621329224e32805c75c0222e254056724a24e00030c4c826432800084d4b680c4ce30c0003f90ce10f67c24e0002360ce0ce0003f40ce0ce0006e80c742a03481e81922620121b19f124456, 0x42361c1ba19e18337239a80d4355b545c22a04c02016b16b00000a81919e1831d137249760729b35417a37200000a81905c5ec32880d32800028d42302084d49c60475c2513280006e80340c76e717672f7cc80c84d4b642a81e802402404098, 0x2103480835043150002351d21d20000166e83d140240481928d4234352a245c5c82d12d87876bf33d3154b331500018c2d12d100042a03481e0c76e76e840240417684d0983d172f80212424e77877779b7040093c73ac4f17ce45550d81928d, 0x28d42316b4ae1a975c5ec80d16b0000c740240484d6e70986e83d142a03481e17672f8021247cc24e79371e3283ac77877779b7040094f146a50d3c76ee3be7433a81675c177b16b31516b0006e781942984028d42340731532a1d27df5c84fa, 0x84d0c76e70983ac6ee42a03481e00a8193f96e83d117672f3c78027cc12424e77877779379b71e70450d5c10091674f17ce7c016b27929b17a35475c2e22dd5df6063861ba28322e56731523012400041d3153150004365ff3150000c700a819, 0x8063280003f411a11a00021338563524e00040240481942984084d2580984b516b0000c703400a40240481928d4233f96e725812443936a16b39e5ec72f80d4353a53c775c46a2d12d822817c23b37a62d12400081939e28e72016b000402404, 0x28d42332860423b19f22824f43f0294b124f00003439e72f3a546a7203f936a43981942984012439b0c742a81e00a4024043ac28d4230202d12d822825c23b16b0076f610804400925f4ec7122cc1c67a024e6d111a37a62d6cf2532ed57a575, 0x8942a81e28d4230df4070660203193727b40256d54bf06600044e37237200040b6cb37200024f03439e72f3a572043984d81942984012408942a81e40240422621b19f0660847f632800003439e7203f936a84d81942984012408939b00a402, 0x42362d66f2582ad0076f61080092e24ec0664ae1c37d55df5cd4e11ba2ba0b937a06600041737a37a0004055da37a00001c2ba2ba00003439e72f3a50c740240400a81942984012439b3f936a32862d25810872043924f80d66f0ce17b7e084d, 0x161ba37c4601fe31e3236b14974ac2cd2cd0004372cd2cd0007c02dd61a6064970002345f246000065132331e6a940a0003f937f49266f2ad00032881924f80d7e003439e72f3a546a7203f936a43984d42984012408939b0c700a40240428d, 0x6600006600a4393f936a03439e72081924f80d2ad32842984012439b84d0897e052372f3a546a3aa0c73ac28d4230076f66fc1080094ec7122cd40707656c7967974760660003f92cc8192e242a81e2dd80d7e039e28d4234ae1c340a5df319, 0x52310f33d40a3c70520763e501677877713e79b6f17047120091394f123146a1531271270000e512712700023512712700043612712700012442a03481e00a81928d4230df3f943936a39e72f24f80d2dd32806624680216b7b42e202031940a, 0x19f4fa0201270076f66fc7640094ec4637122cc2e21c67055677a018423021049712700028d42384d81942984012408939b0666e800a80d2ad19f4fa02028b42a03481e2dd7e03ac6ef0c74024040df3f92582462bc17662d43c43b7b42e272f, 0x23146a15312914c13900042a81e8194298404023f90076f60098464ec30d43f35b2e25df3861ba70556723021049724f00081942984028d42312705c1a940712700081980d0666e884d42984012408939b0c742a03481e00a3ac28d4233f92ad, 0x17662d43b77877710f15f02a3915a819424f00084d81942984012408939b0661272014fa05c2797e06e83ac6ef0c742a03481e00a4024040df3f924f25824617600d62d43c43b72f5232e210f3c70520763e577877715f79b7047120091394f1, 0x2924fa05c1391c34e00520764b143f28b71e5c13be6f107e14d81827640f2f324f0076f66fc7640094ec4f177b71246346a2e32c60787d55df72f7774e11ba0a50da4c14c68060760004024b143f28b81942984039b40428d4230df3f9258246, 0x760344fa22620119f0844927e20984dc0340000760666e881942984012439b03440240428d42384d02045c23b19f43f0844b125809805205e0340000666e83ac6ef84d81942984012408939b0c742a03481e00a40228d4237e080d127201279, 0x3ae81e82018f4f046d82300c4757847833b603878236f7137a04a06f646825809880c4b64fd51316305e43c43b4511711687ea1d107600c0000e50760760004365690760007058262433b606600000a40240481942984084d12439b0890666e8, 0x82407e00000c3ad03481928e0df28d0767b42466f61670094ec18f42984039b3f936a4397ed00a4023ac42322605a15840745a43f7e24b13251fb15e07a0000348193ad28e7ed00a07a22d0760008190347ed40240442984042a3ac0df84d066, 0x7a4c707e0440844a776465171e7f952f0e83a114d7780c326440f1922765203b05870a580c26001e25c42724e65600c0007e50a50a500043720a0a500081928d4233230844db4ae6042dd2e26b10840008194298401cc1d260008400006e108, 0x1678194298406e739b40240428d42365121b6040447e02dd4a707a1b750c19408400076476333a07a0008190347ed00a4298403ac28d0df3f984d00c3ad43936a28e39b0893bf0764b24b37b42466d50086f66fc00916718f3b578578677c350, 0x84d00c49c03481928d0df5276c42460767b407600028d42300c02005c84d49c8190347ed00a4298400086e76f607e39b3bf00916718f3b54ec6c47857864390764b24b33500843230a560421b05a45a69901905a0002dd2e26b10a50006f618f, 0x3bf0bf05a0000e179375003400040240405a00a00c00a0007f60ac00c00040240484d05a09825828d42300c02005c49c8190347ed00a42984042a3ac3b67fb07681e4f046d7a005246880c05e28e5ec75c2010222e250656724a00a00005a, 0x3a30bf0004923f937f28d4230043bf05a81f6f57ec31d1678034753a33937e805c4ae5e20c840e0840ac00016747584d49c0f428d4237e807606802d60c69e22a0840004c94bd2830760006f516747584d49c0f428d42364981740e20d4b405c, 0x3e61087840091240007817823ec1080003ac00a7184a41f200370000c07f0580340bf82472e46a47307f0000f43d176232d28d0df0bf7b428f0c76e60e80bf0003f45050e800028f6e67233ad7fe0c70007623f90ac6e67233ad7fe44b002826, 0x48282514e0151398272733473ca82c7a07157923b73a83c256a79812a4735af5561911581022e812a0000e51581580004225a01580007787777503e21390003ac00a7184a41f203407f46a09147372e1537960bf05a1246e873b6c4127000706, 0x2012f819124e00041d2012010004365f32010007667651581fb0007db72e1e14733e47987993c21580001273ac00a7184a41f203476207f84d49c0f428d4230df3f90bf05a6e87667656f705871e7233b53e44a26e93fa01e0894a343c43b7b4, 0x3ac00a7184a41f203412a72e19b1277620f43f94a28267db7467324557c03e44881fb49237f32d3a324e65934b12a00028d4b34b24233f94557c03ae3d26596e974833e32724e24f2661c75fd5ba1d924e00028c6c124f00028d4231282e8, 0x1273ac00a7184a41f20347620bf3c072e47379879912424f0001273ac00a7184a41f276207f0f43f912a0586c445649237f32d3c03a34557c065931e34b2ad7e080d24f5b71d912a00024e1282e824f69a1ad2ad0002345f424f00028c6b824e, 0x72339b2ad43c43b7b414e16822d2bc2250454b522d0002bc4401b72cd7ea2bc0000e52cd2cd0004365632cd0003f93713ac00a7180f44430e22052bc0004310e20e200043a0e20e200062d3616e06390e20e200084d0890f449c66a2ad00012a, 0x3f528c62436a0000e535b35b0004225ac35b00040e27f2e86555b771a3767e060a69c22f32800084d3ac00a71849c0f44a42250454fd2bc00024f76576600a4a46e83ac71812a70618f78436f1084750021f276284d49c0f428d0df05a15d, 0x40e2ec27f32849b65932319a37b6a03e50003f900a4a46e83717ed3ac71836f28d4230df2c14ab43c43b14e16832835b3e519a0c82cd2cd00000a4a46e87ed3ac7180f428d42352135b19019a36a2cd06f5544274405b83aa3e50003f31ad3aa, 0x71a17f80b8171184ae3e530e7383b00410410003ac3241fe1e226f40f18717a04129b5200410007e532432400043a43732432400044e3243240002345e33e50002345f711800028d4233f90d71183e550c19a2f67bd36a6bb4270d700028d423, 0xe17771270003f94903893456580d700007f3ac00a7184a41f284d49c0f428d4230df3f976203412712a00218f70647578410836f4ed27370524f6e87667657ed3713ca71522d2be1392bc2cd4b24b37b43507bc0d74d502d50c40e27f32849b, 0x8872f46a0917cc3c72e905a4b51057961b774a16e7e013e10222d0000aa6ef2a53b63ae70512a0003ac00a7180f44a404125884d49c0984fd0df28d0de7b433d07f3f949237f3c87053a300270678444336f6ef2ce0d73b07fe72f7397cc3d4, 0x390e171e74c52476c3be2c608879679773977716e15f14c22d0003ac00a7184a41f222d01e74c22d0003f900a6f20df28d0412583ac7180f44a484d49c0984fd0de7b407f70b01562e7012b67157a03c92744231946c412a33d43b43c1f22c6, 0x7787773c77fe15f3e279b71e3413be6f17433a816e76c14c2a500036f3b02ce2c67397fe72f3d47cc7770e124f00000a6f207f4a462e6c43ac7180f484d49c12a0df28d0412580984fd0de7b443b43c1f23f970170b2b60157a07153c927422d, 0x22d24f2a50e128d4231940df0de7b433d1f23f92c672f7cc05a10571e1b71ad7e07df1cc45c0e24ae19010f4bc4e922826409e06f4c20e200000a1276f207f4a462e6c43ac7180f484d49c12a0df0412580984fd0de43b43c1f246d2c672f735, 0x2a52c624f72f77877704e3c715f3e246a09115379614c16e22d00000a0091276f207f4a462e6c43ac7180f484d49c12a0412580984fd1f222d24f2a50e10e201e74c0e20003ac00a7180094a407f0f404125884d49c0984fd1276f262e12a6c4, 0x33d43b43c1f20e12a52c672f7cc05a4b51052f874a80d2dd13e2bc4d330e26430e00057724425c58430e0003f910f1d636c69e60c22a2bc00001e74c2a500000a1276f207f4a462e6c43ac7180f484d49c12a0df0412580984fd0de43b43c46d, 0x62e6f212a6c40e222d0e130e2a570c2c672f3c77cc05a4b510571e2f87e080d2dd1b72bc32446a0887be2fc3a17700e20007c81641da63f55906f3240000e200a0091276f207f4a462e6c43ac7180f484d49c12a0412580984fd0df28d0de7b4, 0x22d0003ac6ef3e404e78624f04e0000666c43a362e12a0000e20df28d0412583ac00a7180f44a484d49c0984fd0de7b407f1f22c67a72d73a374c1270003ac00a7180f44a404125884d49c0984fd0df28d0de7b433d43b43c07f1f2423009127, 0x7e01020003ac00a7180f44a404125884d49c0984fd0df28d0de7b433d1f271e3a27cc1052f87e01b71311da1310003ac00a7180f44a404125884d49c0984fd12707f0df28d0de7b412a72f3c76ef43b43c1f271e81f3be72e7390e177715f14c, 0x984fd0de7b407f12712a72f3c704e7ce1023a307f00000a3ac6f862e7180f44a404125884d49c0984fd12707f0df28d0de7b412a72f3c76ef33d43b43c1f242346a09115379600535216e6f922d3a23a17cc71d05a10513e1311942e91b7102, 0x2f70df28d46e00b7b431d2690024233f96262250c82052551235e24fe6e64ae3b36490de2ec37f7ec6164d519a4e32862a146c1141aa63536e06c65567932300b00043a06c06c0007655d50de0000e20df28d0412583ac00a7180f44a484d49c, 0xb70003c00e176c3c849284d49c0f428d4234c814357479c2662f94e270f04819d44d32c33307f0b700028c6c707f00071846a0914731247960410003ac00a71884d0410980e207f00b78200b00047565d4044026f27f784d0b73ed26d0f449c, 0xe200000a7006f23c82733f937f4923ac71870618f78436f10847500b84d49c0f44a428d4236ef2ce57c3b07fe13372771f80852a0e171e5243b97431243a87963c072f1af4903892c17bc0474b24b33500b70c818e65849b34319a50c4ac2ec, 0x24f00084d49c0f462f0424f71140003333c83f937f4923c032c1271312913aa5ca5541c722d07f24f19e14111407f0003f528c62824f0001282875b922d0002ec2e807f1310001dc1d91141270002346031140003f42bf10200000a4a46e80b7, 0x26d0b700084d49c0f40c818e71a6554c704226d00024f3ac00a7180df28d7b47bc6f200200b84d49c0f44a43f94fd4c80b77ed3717681d61142690003ac00a04171870618f78436f7006f200200b84d49c0f44a418e4fd0b71027ed76807f114, 0x24f3ac7180df28d7b47bc18f7847064b24b335036f10847500200b84d49c0f44a442371a0b76e86f734f4ea2735044ae56719e2e203256f7a04a04d281717f35a3150b700000a6f22692053ac7180df28d7b47bc00200b3f937f0b7371768142, 0xb74ab24f6fd4fd0c818e20525225571a4ea4433285b75044ae3767e05676a260a2f90322876ae7a06573452693ca2862a171f6a405a4720b70006ff7553a12a10001a73172860001a73102690003f976844b24f00000a6f27002692552050c8, 0x26900040567e2690000b73ac00a71870618f78436f7006f200200b84d49c0f44a428d42376676534f4fd2730c82553ca4ea5047a04ae0325670e20003ac00a04171870618f78436f7006f200200b84d49c0f44a428d4233f90e20087ed371273, 0x410e23c03f937f4920b771870618f78436f00200b84d49c0f44a42bc3716ef2ce72f57c3b04b548713372703452a2bc00000a6f23f90e237f4923ac04171870618f78436f70000200b84d49c0f42694b51142ce65510224f07f2bc00044e269, 0x2ce0e13717686a430e52a15d2fc0007e530e30e00043743a30e30e00044e30e30e00040562d36168863920a30e00000a6f200200b3ac7180f44a428d42384d08902276845c2fc0002bf2691ad2f70004172bf2bf0004055cb2bf00000a6f23ac, 0x6a00000a7006f20e23c83f937f18f7843ac70600284d71849c0f44a425518424a2de4f762d0833712ce3100003ac00a7186f20410e23c07003c87921247984734a47153f937f4920b718f78447570600200b84d49c0f456725524a4f72fc71b, 0x60e63136e3102696571140670004013643100007987991242fc00000a6f23ac0410e23c07003c849270610884d71849c0f44a428d4237a07157921247984732fc4ae2d84dc67727a29b46c17a35431050418006a26849463539006a00041606a, 0x2733f937f4923ac04171870618f78436f00200b4a406a0672552f780011437110224f65507f0670003ac00a6f20410e23c02fc7003c83f937f49270610800200b84d71849c0f44a428d4235674ae4dc27a46c2d818022f20e2522684fb02d067, 0x49237f3c00677ed6ef2ce72f57c3b07fe48713372703452a06700000a7006f20e23c82733f937f49200200b84d3ac71849c0f44a428d4230df2bc0c818e2552f706771a5040327a080037124f6557b40420ef7bc4c706700000a7006f20e23c8, 0x71849c0f44a428d42376871f6ef03957c3b013372752a03471e02508f0b70302692f70601d94f206a00080d03006a0300001ad7e006a0b700044e06a06a00040b6d006a0003ac00a04171870618f78436f6f200200b84d49c0f44a43f90b70e2, 0x2913aa1b85cd1020003ac00a04171870618f78436f7006f200200b4a428d0df3f949206a0e237110224f7b47bc1422bc7ed26d65507f06a00084d49c0f462f0424c72bc0002ce7fe0e20003ac00a6f20413c02fc49206718f78470600200b84d, 0x5544273155b862d62f30e00043a3613150003ac00a71818f47515d3a205a3f90024a406a6e83710676f200b0f428d42302527f72330e39b30e0006f76e83ac7552a126d7777ca3100003ae3b57847833d426d0003f949038967c20550127f680, 0x71870618f78436f00b70000234f2734a46fd0411084756f23d03ca2cd15d7157783a12cd0003ac00a71870618f78436f00b70000206a34f4a42736fd05a3103ca7154753d015d3a17783a23f96e83717ed0f428d42330e5212913aa19036a241, 0x7e00ef0003ac00a04171870618f78436f6f200200b4a43f906a6e87ed3711020ef71f0e17787773d406a0003ac00a71805a3f90024a406a6e83717ed6f200b84d49c0f428d0df31030e0c818e20571a2cd6557b40420ef7bc4c70ef00000a3ac, 0x70678436f00b7000026f23f937f34f4a42736fd3a26743ca7153a16e83717ed04137644028d4237784903895186804732875014535072661020003f900200a4a46f206a37f6e83717ed3ac04137644000b71871f0390e152430728750117c2bf, 0x2860004536d160d19b7e02e214122f2016a132331000043729629600030e5071b260d68020e20a0007e543317d17d00023543717d17d00041717d17d00040520a17d5d217d00028d4232661c750730e00018f47506706a0643ac00a7180ef15d, 0x4a46fd4750670640ef15d3a26743ca7a06e837184d49c0f428d4232862e203260450424a2860003ac00a71870618f78436f00b7000026f23f906a37f34f2734a46fd4750670640ef15d3a26743ca7a004137637b0f45672302716a1654494286, 0x4a42736fd6743ca7157a005a6e83717ed04137637b84d49c28d42320a2ba2963103152864ae6775bf2747e07df1d160a2de22f0323176a132320a00041d3173170004226b63170003ac00a71870618f78436f00b7000026f23f906a37f34f273, 0x640ef15d3a230e10217d7000023f937f34f2734a46fd6743ca7a005a84d49c0f428d0df36a18e2552cd5047b40942867232ad0002ad39b28600000b3ac00a71870618f78436f6f206a4404750670640ef15d3a230e10217d7000023f937f34f, 0x19067727432e8222fc4a805628636a7b45544274ab3556660670003f900200a4a46f206a37f6e83717ed3ac04171870618f78436f20a2872ad4903892cd20a00068067c3762cd0003ac00a0416f220a2e800b71870618f78436f06a440475067, 0x2f20a00021928360c10200046d7310e101e0ef0007db3bf06a00000b3ac00a7180f44a428d4230df3f90026f218f70070647578410836f04106706a37f37b3760646e86fd34f7ed2730ef15d3a26743ca7a071510220a20550115e27f5214ae, 0x7a07157926773a13c238b77879821319047347e2ad00000a4a406749205800315e3f96f77c045528d42327f3ac7180f42055214ae84d49c4fd6fd2b306409a3d01fe10240f6ff75526f27618717a32b29b2d44dd5c536a1ba19e18325c60e648, 0x4926e805800306a0ef2c620a20a00000a4a40674920586e806a1e100315e27f3ac7180f420552120a71e2ad5541c736a20a00006700a4a46f73e40580033f97c045528d4234ae3ac6fd6e800b84d71849c0df3a22a171f3b53fa7b40152733ca, 0x42328c2642cd17828c00000a4a43ac71800b20a0100672c770524362e05806614736d72f04e0ce0074a784d49c0f428d4232647c807635b02d2cd00057635c06f4272c128c4607e028c00028c6b528c00035535965c2ad0000673ac00a7184a4, 0x2433f938634836d06672f2c91f62ad7b47bc4d30257646f84b24b333a0070f471e3a271f1052f87e02dd1b750c17b33e28c46026628c00084d3ac00a71849c4a40f420a62e00b0100672c70663a271f10505836d7052437b57be3a17780ce28d, 0x7620070ce2433867b534872f7be2c91f62ad4b24b37b433a7bc4d302528c81f3be71f7398080e15247777433463a86b976c2662f51c762c50c1da34b5bc0ce00020a00b4a776228d42384d3ac00a71849c0df4a406762e0580ce1470102c7705, 0x4966053152d40003ac00a7183a20ce00b0f43f928b3830c84966053152d400062e3c046a28c4732cd00073c1e128f28c00046d0100e13c053620a00006700b84d3ac00a71849c4a428d4230df3f920a62e0101476f82c74a776405836d705066, 0x71e0343be6f17277433a876c31007a32f37f2de0302f71da31000028d4b34b20ce0675ba50c1da2de34b35679631000041d2de2de0004365fc2de0001c73ac00a7187bc4a46e80ce00b0f428d4233f93a271f30e7fe7351902d40c717b57010f, 0x2d40b70b700000a4a46e800b3ac7180b771f7c205a0b700028d4b34b272f00a4a46e83ac6ef0ce00b7183f90e17357787777fe3463103c628b38372d3c00b70302694601ce62f0b70003ac00a7180e152428d4b34b200b4a46e80076ef0ce3f9, 0x2912de03000000a4a46e83f937f3ac6ef0ce06700b84d71849c0f471f53024105a1057fe0091b23857c27f474a27731507b4556733c829664f5073a129b0c87544473aa1db2011db00028d4232663ac00a7184a46e872f0df7b42cd0672f51c7, 0x2dd50c33e34b46022d1b269f03000028d4b34b23ac00a7180390e16b97787773461db0003ac00a71800b4a46e872f20a0b70df28d7b42cd4b34b26ef0ce4233f937f3c046a0914731537963561db0390e172d77877781f0303462f76bf0c819d, 0x80d43562c22806f10500000b00a4a46e80070ce84d3ac71849c0f471f05a1057fe15d1b77357e07df17d2280b70003ac00a7184a46e872f0df28d7b42cd4b34b200b20a00706784d49c0f43f90b70301474a707a1f61db71f05a1052f87e080d, 0x35615303040e3f937f0df7b42cd0ce00b0f44230390e172d77877781f3462f76bf80d4352d845c10f0000303ac00a7184a46e872f0df28d7b42cd7bc4b34b200b0070ce84d49c4233f94a707a7620251944d310f0b70390e115d7787772f7346, 0xce84d49c0f44233f910537f3c040e46a09147315379635610f71f05a7fe7c27f474a07b3c82ec27364f3a175452a3520c70b77522e93333dd15d0b700041d15d15d0004226c515d0003ac00a7184a46e872f1053c009128d4b24b346a473796, 0x79680d43572d35645c1ce2a62de2d815d1fe1b917c03000041715d15d00040544515d00019440e1394a710f0000ce00b3ac00a7184a428d42371f30e05a7fe19440e7234a71050000303ac00a7184a46e872f0df28d7b42cd4b34b200b20a6ef, 0x70545624303000006700b3ac00a7184a43f91472c72c91f67052433863482ad0b70003ac00a71800b4a46e872f20a6ef0ce0f428d4230df3f94b24b37b42cd0300b72661c71050390e17355247787777fe34610f5ba07a37f3c02f746a091153, 0x10541f2090ed10500010575410500075e3ad3ac1053d481978370b3ae1050003ad3ac75e0a73d470178370b3dc3e40157927153a81050002733ac6e94a471f74803964f3b872d7923a80b700006700b3ac00a7184a46e872f20a0300b73a3826, 0x362e3f97c04550ce00b12a0156fd2730b73b537737b44044c1e51053a22a15073ca2ba7a038b3b71050000673f900a4a40300667c045500b0ce3ae06a1e13e40030150b73b53773ac12a6fd62e84d71849c0f472d47271e76f0643d04fd755, 0x15d00000a4a40670300663ae62e00300b06a1e13e484d3ac71849c0df28d1057b43fa0b73c86fd71f03971e3d06ff4b20e17784b37773460f44400642594fd4ea1fe18e2001184471c510f00006700a4a40300663ae06a1e13e43ac7180ef746, 0x4230c97302661187173331d265b61a1b70c900084d0f904c4c91b70001a70f90f900003006700a4a40663ae84d3ac71849c0df28d1057b43fa7bc06a7460ce00b4231910222bf38c0c90c90002360c90c90003f40c90c90006f76fd3e4472798, 0x1d92915fd32c34b65903000000a4a43ac0300670663ae06a1e162e00300b3e484d71849c0df28d1057b43fa0b73c871f03915d0e13f97c04550ce10f3770094a20ef4a382582734782e8308314b27784b37773463483866e97483277bc7460f4, 0x7184a40d33d27dc0d300001036d3d21050000030ef2c60ce0006f70583d20ef0c90000ce06700b84d3ac00a71849c4a428d4230df3f90300664557c03ae62e00306a1e10ef3e41054b24b37b43fa71f0b70e13c877877775134610f0c91940c8, 0x3d27dc00a00003006700b3ac00a7184a428d0df0c90ce1057f30d310f72d46d7b40e13a30a74560a700000a4a43ac7180670300ce0c900b7f372d71e3c60d346d0e171f0a72866c44563c874a6ef27364f2b63a879210f00003006700b3ac00a, 0x78f0d300075f7543d410f00071f3bb3bf75276e3d072875f3ba3e67910d300019b4e775276e3c30a70007bc84d49c0f43d112309c23a4c82b20670003b43ae6eb05a00006a6eb03000028d42300b0003ac00a71800b0670300a705a71f0e146d, 0x1302ce7b41c54ab7ed34565615b0003bf3716eb1c500079178f3e61b90000186f570307971f7053bb0d34733ab10f11853e0090d30007987991a31180004733ab11d7993e610f00001870371f3bb3bf6f50790d310f1fd3d07807917263e63b9, 0x3f938949084d49c0f400a28d0df3ec6f506712309c7b44b53456912ce1141c57ed65628b00071000d1131db0002433da1ce0003f93894900f400a28d0df84d15b7dc70571f0187036f54a04a74870790a70d372d6eb46b27578010f1b90c13b7, 0x2a60004903f94aa2c929b00049000a28d0df3f929677e75d0793f06f56e678028f3bf3bb3b23b97b47917283523c27424aa2c929600015b49000a28d0df3f928b75f7801fd3f03cc6e628f3bf3bb3b13ba7b478f7263523c27444aa2c9296000, 0x2d400043a38d2cd00072e3f938949084d49c0f400a28d0df6fa6e628f0042513bf3b27b47284443523b72a64811b83765081e937a15e0d72250454b52bf00029b72e3b73f938949084d49c0f428d42328720e5013812e34b71800d72550454b5, 0x1560003d63d016a1567d31a52bd5a742e2f24931560007a31561560003e33d03d275f3d675484d3f94901232cd09c2d41e22f81fe2b32cd00075f3d61e20c31fe81820026c5380870a12f80003d075f40f1871922761590b61fe08725925c645]
private def c_0_7 : List Nat := [0x75f19c2bf0003d275d77e00a72e2967036f739e71015b84d49c0f428d0df2bf06712309c1567b44b500447272d79676e3e829b7707923dc2bf0003d03e301e3d275f23a3d62cd75448068b2b12ff34904a1564201e51f47e42bd5f530a33b493, 0xca1291434c80ca0004310ca0ca0000e50ca0ca00044e4360ca0ca00000a3f91c57ed6562cd00072e3f938949084d49c0f400a28d0df4443523d06fa6e628f0042513bf7b43b72a64811b83765081e937a15e0d72250454b52a60003d275d2bf, 0x74978074a3b843b43c70329b0ca28720e7903e772d3d50a105b24426b4f738140f2f30230ca0007e526b26b0006f77537f975d3e73ec0b572d75f40f0a11921875371592b417a0a100072e84d49c0f44b500400a69174974a74013e3b87903e7, 0x6910041146e60677b43452cd74974a3b879f1f90ca78f15372d3d50a105b28324426b4f44f740f2f319402361d0ca00084d49c72e3d215b6f739e00a2967102bf28b75f2a67652580f40984b54903f93896911140df28d0046e60677b43452cd, 0x28b00084d49c6f73ab4736e23400982580f44b578e11d00a10f75f7801851fd1ae6e66eb2503d50a105b2832444f44f71dd0834f50a10003d26f739e15b3f938949084d49c0f400a28d4230df72e2967107032bf28b75f7802a67652580984b5, 0x2362a80ca0003d26f70ca3ab4736e211d19b15b49000a73f2bf0a10a10006e675d2a64721562bf0007036f51822a60003d215b84d6f70ca3ab4736e234009825849049c0f400a7404b50a175d18575f72828b7036f51822960003b26e6250156, 0x49038915b1ce70539e1db3a40a13d134437f6e649232d7ec0d76584b24b37b40c715228f72e47311d46a7993560e80a100000a28d42334312713154b30b4ae0e80003d13af0347cc28f0c76e60e80c70003f92960a13bf0ca3742be0a1000437, 0x2a61740001eb3ee3c35ae79175d1fd3d475f1740000df28d00a6e60677b431d43b43c3d123a84d09c1236eb49c0f44237200570a177601e46d15f2500e85e674974a13e1747e06ea6a319015b00084d25809c4b50e80000f400a28d0df3f93d2, 0x3a47762a800084d49c0f400a6e66eb3d10aa23a15b00c3ae3b61742960a13a477615b0001746e63d17557783d00e175d1ce72d3d57031fd3cd3dd7801b910f29600019b3c47701ce0006e63d12091eb3e21f972d19b17478f3dc7807913d43e8, 0x42332313112730b54b4ae2cd00084d49c0f428d0df3f92580983af7b44ab33d1d64c80c61067ee2bf0007780e17207553bf3b472e4733ab1856e21ae1ae00084d49c0f43d10aa2a87207557783bf3d00e172e7384733ab3be6e26e42a80000a1, 0x7780e100a6f584d49c0f428d0df1ae2d472f0c77cc7b416b33d6fa0ac0ac0000f400a28d0df3f93bf0ca37406a72e7387cc47311d3be79946a6e26e41852bf40476140237f49232d7ec4436554b24b37b43561521db3c82cd2d400000a28d, 0x2583e21eb72f3ab7a946a09115379614c16e12a0000a125800c15b0663e21eb28d0df3fd3af43c43b7b415f12a72f3c77a946a09115379614c16e0ac0002a80660a146d7760e106600000a6f57780e10ac3fd0c70663b406600081f72f7cc0c7, 0x41d0e53103100001a74363103100005f65600f33100001eb5ae3e82f800028d0df3f90c61067bc7ee7b42d400084d4270485132a80003c91f90de6e63b700414c0000ac15b3f912a0ca37406a2bf12a0000df3af43c15b06643b15f0ac0a1, 0x2b243c43b15f14e75f3154733ab76d0ac00084d09825846d00a6f53e249c0f42f876c31532e3150001291434c832e00025828d42331519d32470f06f31500028d4232e919d36a70f26632400000c28d42343e26670f1da2f9391310466148315, 0x42357431543e26602932f31500021532f32f0002344f332f0003001282e870f4031b22a831500024426725c63963e3762a800015b0661eb00a6f532184d49c0f40df3f90e103446d00c2580980a10ac12a72037406a3b43b620914c2a82d44c8, 0x31040e1c00003f40d20d200023401c1c021a4323fc0d21126580d200084d09825800a6f515b3fd0ac0661eb3213e249c0f428d0df3f90a17203bf37406a3b472e2d447319b11d4c846a76c2b243c43b7b415f1443156fa3137e97ee31500028d, 0x6f56e674c3103fd1521c01c00000e100a0676e628f72e3101522b23403100000e100a0676e628f72e7bc84d49c0f41c03402580984c83100000677bc0f400a28d4233f937f49232d0d21c054b0c840e5706b91901c000000a28d4234ae6c030b, 0x79200916c3c475935b0c818e6594b41b735c00084d49c0f400a28d4234c857e02528317854f35b0003f416c16c00046d0e18130182a636f7757a77800091fd31035400075e7543d431000046d0e177677528d4b34b23460df7b48132d700a067, 0x77677520984d49c0f42b538335c37700916c3644c835b0967591301fd3c479135c0000c818e3613640007bc84d49c0f43f94557c04b43776591b736100020a00a46d0e10186f53f93832b58132a636f0107bc84d49c0f47057134557c0469377, 0x6f50107bc77677534653684d49c0f436d37b4403760644c84bc18e2522556c04b438d5ba6351ad7df3621aa63e46c4743900002345ed38d0003f97c04557bc36437735b16c36d0003f900a3547c045519b46d0e18130182a636f6f57030107bc, 0x28f6eb3543ae8130182a636f2d772d6f52867bc77677520984d49c0f435c0587243902074c835b09416c13053e35c0007e52072070004372072070000df28d7b40a146d0e11c071f28600a28f6eb3ae7240584b24b374974a3273f97c0455018, 0x2661ea6c07304be54f0762dd2e206c17e04c6a023019900043117e17e00018c17e17e00019917e57917e0006f51fd3c47923e500000a6eb0186f528d4232b520727f7240cb46c10c3aa7172667c724139000000a0df28d7b40a146d0e11c071f, 0xbd27a12241559713512200000a6eb28d4237175077e028473024e0003e428d4b24b30df7b40e171f28600a28f6eb3ae74974a3273f97c04550187bc84d49c0f437716c1997171ad7e07df3aa7e22e836124e32c19900000a6eb70328d42384d, 0x3544553ae74974a3273e435c3903e531000916c7591481220c818e2554b45801220000e10df28d7b471f28f28600a6eb3ae4b24b374974a3273903f97c00186f57bc84d49c42314819937b44006410c46c24e2661ea6c07304be4dc7e02dd2e2, 0x3547bb46d0e15363e40103a33f97c045501871f0df2c143b43c2d728d4236eb72d0c93ae3e531d7284ad2ae2bc13e7267424721990000a146d0e17767752098135362d70f400a28d0df4b24b37b43467bc1c001071f01828f2862a66eb72d36f, 0x18e3334f70250640941024ca2101835bd37700000a6f523a84d49c0f428d42335c18e4f702506410261d1152dd4ae34235c00023a84d49c0f428d42324e4f702506469e61d2dd35c0000c82052557bd4b46594ca21937b03260e24e00000a0a1, 0x4055d824e0001220a146d0e177677520981384d49c0f400a28d4233f901071f0183546f52a64557c03a37bb23a1993bf08d00425181f31d2ae80380635c8196e93be72837724e4f702506409b69e61d8182df2762f319900084d49c0f428d423, 0x3f300084d49c0f428d44010c5bb46c24210c00000a28d42321934237710c46c0cb27a65f37700065910227f3770002df35c38b37b65910227f2df00001921015e39a65937b35c00024e15e6595bb4402df00024e38b1ba24e00041724e24e000, 0xaf00074974a3be2df0003a310c0580c96e806a10c0003a37bb3f97c045500a31d2ae14c10c1232057bd6f565935c16737b38b10c00084d49c0f400a2df1676f509c23a4c837710c6596de3f310c00084d49c0f400a28d6f511523a1aa24246c, 0x25a0001e77443e67907423b91e70003be3ba7427923e61e700023a4c814862e28d4234ae6c025a70f6f81283d043e7286f92fa1c85720f724a08c4f71c80003d123a84d09c1234c81482831f01cc05b70f4d01ea6c01824be1e70831f54f20af, 0x62e74c3ae3d10aa12309c1f931d2ae1c872d25019b16b5e66f84ad4721675ae3413e810c0003d123a0f484d09c12349c4c81481f90aa62e0e12df4b572e7d947311d79916e0af1c85e025a1dd1c800000a1155521673211821e777f3d03ba728, 0x2dd14143e3812fa24a5720af0000a146d0e172e19b77577615f8135362d700a16732114e72828b77f3ba4d01f012824e30101916b0001227bb0a146d0e15363e43f97c04551990df2c143c77577643b15f2098132d784d49c0f400a28d42310c, 0x2503ae19b5e64ad1675ae3e83ee3410af0000a146d0e15363e43f97c04550af3ae06a0af0000f484d49c4fd2ae4c800a14c0a146d0e177577615f8135362d728d4232df4b572e7320de47319b11d14879916e16b6f50af1154ae6c034270f300, 0x1c843e1282e870f36a06f1c800028d42326602970f32f1d91c800084d49c0f40044b516b0003f93b47201c00af01510c0001990df1222c143b43c0a146d0e17767752098132d784d49c0f400a28d4237bb10c33d2250454fd31d14c0af6eb72d, 0x25a43e3001282e870f4d04031ea6c02484be4f70860860007e524824800028d4232661905ce6967e025a00031d2d40f428d4233f97ee36224e43e2662fa19070f5721411b824a26063e24e0003933001282e870f4036c080b20d22a5b524e000, 0x25809831546d10c16b72e0862644c82b243c43b15f08600015b0661eb00a6f53213fd18511d19b3e231574c0ac53646d84d09825800c49c0f428d0df3f975f3b27283bf0ca37406a3b62d42094c82b214843b7b414431d4ab1c824e297512362, 0x32114e28d7b40043e275076284d49c0f43f98037e857e20d28322a1ea2093483590c461a0681dc0763916c006800000a6f516714c8065641dc1ea3911ea00000a3915e26c024e00084d22504516b1440000ac00a6f515b06684d49c0f40df00c, 0x15b0661eb00a6f53213e228d0df3fd0860de76276675028f43c43b7b414e15f31d14424e0c84400680c40680003f910628d4237eb27f5a86971900c400000a6f515b3fd0864044021db0de3bf7200a110c3930df28f43c06643b15f7661eb, 0x4737cc79911d3f937f7ec7db49200a6f53e284d49c0f428d4230df2c131d3a344343c43b3932df72f15f16e0845e24ae6c005c70c70d0861ad05c00041755b08600072e47346a19b84d49c28d4230c81d940e70f3aa2666c00844bb5a4022084, 0xa6f515b0663e228d0df84d0842580983af12a16b7b446d74c33d05c05c0000680ac15b0663e20f400a28d0df3f94047620bf75040237f49232d72e7db7cc1db7ec47311d7993c846a05c4b24b37b412235615272f2cd0ca37465508400072e, 0x3ab76c46a7991c816e0840003f90153ae0af72006800015b0ac06805c0847620bf72e7db47346a0c40883a30591c005c0007054562430c400005c0680ac00a6f515b0663e228d0df84d00c2580983af12a16b7b474c7323a34560840000680ac, 0x46d0ac10c46a15332e12246643e2f908400028d42319d32470f06f12200084d49c0f428d4230af76d32e10c1b812219e1834665722d810c00041756d12200030728746617c2e210c0003f92c91f63070af0004733ab76d0ac00072e7d947311d, 0x1907a700912384d09c16b7db3d123a00c0f449c0aa1eb00a3f93743b62d42091f92fa14857259b24a1824f736f08275f77f1fd12a00012384d09c16b7db0df06743c43b15f3d123a00c0f449c0aa3e23f97203743b62d42094c81f91480840e1, 0x80d0825124f436244062d0840000df05c06743c0f484d49c0aa15b12309c16b0660843a472e11d43b4733ab79916e7d93d128d7b423a00c7db0680a17a753646d15f3e242326602970f1d91f04f44c212a2df0804f74ee7df12a00046d28d423, 0x36f1480794d012a00005c3d10df28d0677b423a00c15b12384d09c16b7db0680f449c0aa31d43c06643b15f3e200a3f90840a13a446d5367a772e7d947311d3ab79916e12a43e3001282e870f40306f6c080b0e024422a5b54f761b115297060, 0x3e270f80b6c016b7db23a1eb84d49c0f428d42312a1944f41444f74e67df12a00000a0820802a684036f42975f6f83d01440003e270f6c028d42326606f16b7db23a1eb84d49c0f400a40357624422a4f761b1150223212df3d03b675f209, 0x10c00016b7db23a28d42312219b1537d91282870e10573a40ca3070af4b012a76d3aa2e912200043a37812a00023a3e212a46d76c0a112212200016b23a3e228d4230e172e4733ab46a11830012870f06f26680b12a0a151336a09e1944f412a, 0x1802300600002df28d42306002219f0600003f961d60861037f19f19f00028d42351332f25d1944031c000012384d09c16b7db0df06743c43b15f3d123a00c0f449c0aa3e23f972e0e10573a446d3743b62d42094c81f914846610c2f915343e, 0x28d0677b423a00c15b12384d09c16b7db0680f449c0aa31d43c06643b15f3e21eb42312210c47319b3ab46a76c43e1182660291902f670f1f01411c00a10601944f41444f74ee7df06000016b7db84d49c0f440324422a4f76100602e23b66a9, 0xe816b6913ae3b647275f3d67030793cd3de3cb1b91220000e13a477710c00046d7770a106000084d49c0f40df15b05c3d10aa06712309c23a43c43b16b7db06032e46a08472e0e10573a476d0af05c00011d3ab16e79908400008405c3d10df, 0xe17787773d419f0003ac3ad8267056f72437b53b63da3b072f7397cc3d40e177719f0006e771f14415b0000e17dc7787773d41440003d123a84d49c0f40e84a80e80003d105c0f484d49c0aa10c7750a17533d075572023a00c12300a72e76e, 0x7750a17533d07550df28d0677b423a00c06875f00a1223ab4736e219b0e819f2a63d67203b678e1187997771231c009e0a405b1d42830e02101834e405b00000a6c01e955224300028d4232660292f61c01ea00015b3ec19f6f51f210f72e3a4, 0x47319b0e80f484d49c0aa0df06743c43b0843ab6e246a3d105c10c7750a17533d075577772023a00c28d7b412300a4233f90683713b675f1182d478e19f4c81482a60793d61ea24305b30002d43e3017cb03205b0003d105c0f484d49c0aa10c, 0x3ab1853b14c83b646a6e279975f7012b278e3d63b943c43b7b414c14824316e0846fa1c87c80aa1c009e0a47cb06600028d42321902d4f45641dd0aa0003f93137e97ee08400005c84d49c0f400a3d10aa10c7750a172005b6eb06a05b000122, 0x72e2bf2d476f47340476246a79940237f49232d1db4436553b64b24b37b43561522cd0e80000bf16b2580aa00000a05b6e60666f516705c84d49c0f428d0df3f93fd10c7750a17207537773b43bf37406a3930de72e7362d400c25847319b11d, 0xa105b09809c6f56e60663fd7200de3bf05b00000a6e66f50bf7cc72e73672f4733b13b40e86e270b06600005c0600e17750a100a05b6f56e60660aa7cc72e73672f4733b13b40e86e270b05b00010c00a6e60f428d0df3f93bf0ca37406a7cc, 0x1c50256eb2913aa0587ed3ae77e75f0a710f6a43e672d09146b0ab1c27921b94e02c91f61300426577b43550aa00005b00a0186f54a771f28d0df28f3bf7b472081f72f3a35303c03ab0097ce0660003c178d0b005c00000a84d05c0600e1775, 0x982c34707b75209a40f1bf49f7033cb71f28d0df3f91c524f29f7ed7b477e78614210f2bc7ce07f07f00049265507f07f00000a05b0186f575209a40f18715917a1bf70309606477549f3cb79f3d075471f0f428d4230df3f984d7207663bf, 0x9606449f3cb79f3d083875428d0df07f0ab7c272f73746a0911c23ab0bf49676e7ce7011b23a33e65077b47591da1dd36d08f0e81484c607f0003f41460e80001883888360bf00048702672f0ab00005b00a0186f54a70aa0647ec060775530, 0x3a33ab7ce07f00005b00a0186f54a77750aa53000984630d43f40206082c34707b49f7037523cb6eb07f6c445671372f12207f0003ed3eb7085573e412200000a6eb05b0186f54a77750aa53000984630d43f4022b575209a40f18715917a703, 0x7ce3e63474553a375907b4b24b37b435636d3641481140aa3610f13fe1e20c31fe19258224a2004f753c08107f00000a6eb28d4231941da3aa2010aa00077505b00a0186f54a771f28d0df0aa53000984630d43f40207f28f3bf7b40ab81f72f, 0x2c91f60315084811b20aa00077001e28d4231c71c22ba17a15921654345303103100000a7750666eb07f05b01849f6f57037523cb79f3d08380604a771f84d49c0f428d0df3f972072f7372b55303837ec3c63c03ab0bf00946a09176e70182c, 0x7f1c57ed3ae2d477e00676f47246b7927803e600600000a0186f57037523cb77549f77e79f3d04a771f84d49c0f43f93ab76e3c347246b7803e61b90060910bd2714a93c02c91f668a1304ca0aa7660316801481d91b230800600001e3f9091, 0x6391870272ea7df3174df0240270004172b00aa00080d43522807f00000a6eb3aa10220154f7d503100005b00a0186f54a77037527753d03cb49f8380666eb0060c47133ae0bf73700600000a7750666eb05b01849f6f57037523cb06071f3f9, 0x72072f46a09123c2b55303833a33eb3c67c24b24b37b47963e23567bc28636416c7787397f474932707b03140e2ec30e36117d33307f02736e1ad20119d7d53170762dd04c6a00270003e275400a6eb30e17d0aa2b91fe1e226f2cf40f32b241, 0x1eb2a63d431078600903100000a0186f570371f0f428d0df3f984d01e2753e246b49f79f77e77878010f3e61b97967900bd03a2c91f61302ce7b41c57ed4ab35565703100000a6eb00605b0186f54a771f84d49c0f428d4230df3f97c03ae059, 0x90157a702700005b71f0063bf06672072f20a00600000605b00a0186f54a76eb0270c403107f72d3e27707713ab00600005b00a0186f54a77033f919b2f11eb2a63d44e77867c32b538300935447a07f00000a6eb0186f503172d19b2f13c4, 0x7f46d00982c34707b05b1990154b300a6eb3ae71f0df7b42867494b274a32716c7bc7763460186f57c323a4a720739035b0660007bc84d49c0f422a1b70310000060a177677500a05b0188132a63d470371f28d0df3f928f3bb7b45a253e199, 0x3e406653e3103f13e500600000a0276eb0060a17752d772d07f3ae3f97c045546d05b0186f54a771f28d0df00982c34707b1993863487c30154b24b37b428674974a32703165b3330666594405bb38d1cc06600028d3f90060a17752d702772d, 0xed0af7927907de0660000060e106046d0a17781eb4b105b84d49c0f400a28d0df7036f549f2a64a74a03d443f53e75e4020c10923cc5047808111307b43a37200686eb06a02700005b00a0187030060a12d77765367758132a63d402772d07f, 0x43c43b7b414815f0846fa81107f39154b08f1e91e57d50684f50b10aa0000e508f08f00043608f08f00046728908f00084d49c0f40c81da1dd4c806808f07f0002150680680002344f60680001eb0e179300a6e66eb72d5c453a0081535ae209, 0xf428d4230df43c43b15f14e08f0c807f4c809407f0001eb5ae2f83ee3410b10000060e146d0a105b02700772006077800a05a6f70ac0663bf7db1eb1384063520af76d0082093d03f93742d439375179384d49c0f428d4230df0bd2711304ca, 0xa177872000a05a6f70ac0664061eb1384b333a3460aa0b13523d079342362c2661e56db5fb34b07f0000060e106046d0a177802705b00700a72005a6f70ac0aa0b10663bf7db1eb1384063520af76d0082093d03f93742d439375179384d49c, 0xa28d4234ae1c319362c5fd19431264908f0000060e146d0a105b02700772006077800a05a6f70ac0663bf7db1eb1384063520af76d3f93740ca75128d42307f0c81941da4403aa2694b050107f00028d07f2c14b205b0270070060e106046d, 0x60e106046d0a17781eb79305b00a28d4233f902700772075105a6f70ac0661383bf7db3744063d03520af76d0aa0b107f6fa0844b24b307a34608f0bf62c5e22663126bf6bb2e902700000a28d4231941da6b92662d15fd6493120bf000, 0x3c672d28f07a70e33349f07f0660914b24b33eb79635636428c34646a0f442380d43508f65b1ba0aa0e306f36e6312de36619d17c03100036e2136390aa0004372a408f0007136ef3b907f0003cb3b972507a00000946e7823e429f3d272f066, 0x912b53833a33eb3c64b24b37b479672d3467bc28f16c28c3643560312f740e2911022de54f7d500600005b00a0271676f54a73f90090060e146d0a17780601eb2a63d47867c045529f7203832b50df28d3a37b40316594b143f40270379372f, 0x40f0e028323a0067043c900c84d09c12324402772661d50902302300040f1e23f96183b663a79f7a03b841c7183137e962d5c622602700000a28d0df3f905b0060e179346d0600a17781eb0270091676f52a64a73d47867c029f06672072f46a, 0xca0270310870820b540f52e19206000020549227f4030310003ec75f3d016747584d09c1236f723a00a28d42328326b40f1e20b51fe4f420019417a38202362e6eb02702300000675d3b172661828324826b40f1e20b563a4f44400270002f3, 0x4f424826b40f1e20c31fe63a0f72001b017a0a10003b13d00820b540f19218752e1592b417a0aa0003ec75f3d03b17260ca84d09c12323a28d4232831cc4030871940820b54df40f2b418717a1590a100000600a78675f0093d05ef75d3b1726, 0x79f7a02ef22b24a0a13b841c7183137e966f06000040f1921fe1f584d71c6e474152e1eb3d526108977063973435f1b44b666f32f4e22970a10003ec16747584d09c1230600a162e0600003ec75f3d084d09c1230063b17266180ca0a10aa087, 0x2d2002b452e40f1874030420890242ef73d22b2e90a160a69c22f0420001a624d0a100000a28d42339384d09c1233ec75f3c402308702d0606eb0b540f18715917a2b427627c23a4031943e73c51674750067043c93d000c6f73f96183b67ed, 0x72d0600b50870270236fa02300075d39300b40f18719226b27615908c52e08727c17a02d28240306000000a16747505a00c0303b605b7043c97a079f3ca75d3933f93717ed84d09825800b3bf71e72d3c43e706072c02312a38208717a32b0b5, 0x84d49038953808c0486b14b36563200a10001a77a108c0001a61a72320600001a626204200044e02702700040b49902700016747505b7043c900c00a0303b64a005c5577a018879f04b05805a7ed83284d0982583ca75d04274128e3a73e772c, 0x6f71702300000a16747505a75f3ec75d75500c0303b605b7043c94a079f7a039383284d09825800b0df1e20c30271fe14d8182002b326c08702d4032ee22b0420601830a146d4b616343b17112d55259b4ae04200071d3f900a0303717ed28d, 0x75f3b202300016747505b7043c900c00a0303b64a005c79f05a3933f937184d09825800b02371d75575f3b23ec71e72d75d3e87700421f540f1871922760b61fe27c08725924417f22a4f41941de3aa6084f50242e22dd0510a66b15060624ab, 0x18f7847835ef36f04200000c00a0303b618816747505a05b7043c97a079f04b0230243ca75d71c3d502300016747538875f3b23ec3d66e675d75515602400000c00a0303b616747505b7043c97a018879f04b05a8320233a071c72b3ca472388, 0x2301846b12c143c43b12d1680aa0af1480204ae4bc0b50000e50af0af0004225990af00028d4232312214ae0aa00000b24a24408702e40322b2ed02f00002f27640f2f302e02e00027c81802f02f00075f7801fd0a60007036f53cd0a100028a, 0xb00a28d0b62c13953421154ae0bf00070400a7036f50790a604283200b28d84d04c02e0b52830b62c13953421154ae0b500083200b00a0df43c43b12d1680af54f4ae0b600000a7036f50790a602e84d70404c4a083200b0df4031942ed22b, 0x4a00b50872834f41dd4f508350924402f81902f00000639b2446ec02f00083284d09825800c00b00a28d0303b60236f57030420a14a03ae05805b0a607970402f0b508728322e4f41940bf2dd0c31153955b10ea0230002264ae6100c3000832, 0x1cd1d117156901200040125038e38946d39f48c48e6c90373f701221a42405501701200040135d38946d47b11284d1a14780174915a32d20370001a847b0fd84d03b01447803735d4910140007267414720b50007040097857862ce00a042703, 0x11238973146d0125a31ad19755a01200040148c49801425038e48e35d71e38946d39f6e73d173141e47b0fd11210484d1a101d43c43b4780170124914495a33621976e86f755a3d93ae7045d070978478347549e3e183f1687827797a079f840, 0x1425038e45448e35d12041e47b84d4784490fd4381a143401b7b940c40d41141245d1863fc4412d001d10411238946d39f7310120bb27d55a1c41b35485c046c0c501200048c49801425038e48e35d12041e47b84d4784491a10174910fd01d, 0x7820370004412d021a71e72d7b129a29c7185de03b13e74147271c31c0550ff4a50701b440903b0003ee21a4a607139c41047f4a52172ca31466b0550007b17433883c403b00071e6e73d172d7b16e80b529a13e71883518803700040148c498, 0x40138973148c49801425038e48e12047b0fd4341a127d0bb01245435d41e84d47844943801b7b940c40d41141245d18601748d01d4253fc4412d010443b43c34a71e46d39f6e73d11c41b35c046c2930c50374ab03b6f73d91363ae5504751e6, 0x7283c401b00040101238946d48c49801425038e45448e1200fd43847b1a143401b7b940c40d41141245d26371e39f6e701d01742525b35d84d4784914b610443b43c1a209c41e34a3d172d7b17310bb0375f14ab21f0b550613e022001001000, 0x46d25071e73139f38e6e748e3d135d34a12041e47b0fd10484d1a101d43c43b47801749144901200101b10a4ab6b31972d25f16c93626f73d91363ae7045d070947549e3e183f7827797a079f8401cd1d117156900100071e72d7b10b513e743, 0x3d40170001be5c11880140006e73cd84d09c3d11234b680c5130df28d23a1637b40623e33f95577416a77437913ba72d0b50016187ed4ab08c2970127df71732a6c001200063912a30763e20e0120003890013e301e00100040148c498014389, 0x46d81380c4b616305e7b47470123593c13c546a6e272d01d1f62c965c01200000a3937030143cd7857863d16f723a84d09c12328d0df46d01780c4b65131637b43551183c101b7266e43bf06a01201d0003cb3d071251b3883ba01b000776775, 0x1d59b19e5522267d54ca06807801d00000b00a0204ae2d84ca55213719e18001d00002372000a0420a105b7040123d23d981301200000a0a104205b7040097036f50236e872018884d09825800c28d0df3f978578657c2ce02f3483da3863e0, 0x3e11634a079f7a043c43b7b405c04b17112d7bb5577267493e405e74278e74701d0274ae2d855219e1d11ba18318065b14120e2a24b001d00000b00a59b2e219e01961a5bd55265b21922636e6196132e92ee17c02736502700000a84d051060, 0x70401d3e13da81301200001d01216747505b7043c902318884d09825800a4a079f7a005c04b7267493ca38875f0243b20b539b08950901d00001216747505b7043c902372018883284d09825800c00b00a28d0df3f97c02c83d246d81380c4b6, 0xdf3f976500c16747505a0066f775d6183b16eb3b67ed79f7a004b1887183137e95272467b44ab31965102300000a3f901d0420a105b7188190583137e92cc01d00016747505b7187048193b67203da3e159601d00000c02372001216747505b, 0x2f0374184194280be37136b39703b5515d650224a0550006eb2886702a203b00068b10b7bc07c0370004804ab7f168b2b22b142f7184292da31984081002755f6d54280980894bf02f00029002702700041a02702700018c36702700000a28d, 0x3ac6fd02f3ad0550007650230553ac0683216fd7463ad02f02300076568b2b22b142f4803ac6fd4a43ad41b8197fd02755f6d54280980894bf06800076502368b2b22b142f7e648016747500c05a6f775d3b16eb3b67f14ab4a079f7a004b188, 0xa0303716f528d0df05505b0677087b40840550003f900a0303717ed28d0df70400918f29f78678557c1887187e928e3132467b44ab31965105500076500c02305500a7034a03b63bc6eb02300005506a7466eb06805500076500c3b64a0703, 0xe053508c15e08c00040554208c00010b0426f568b2b25280710e043d05358b1cc0840530003f246408400048007042e7f54797670d63870710008124930d51a47670700004804ab2da3197f206700000a6f50300551f205870418f0550003f9, 0x4804ab7f168b2b22b142f7e610b0377bc41841942809f37106736b3974bc09436f10f05308c5510094ff7ce2830e05165351187ff0ca08c0002af2aa09c0ca00040554509c00076568b2b22b103775d04242f7e600c57c1886f80535514ff283, 0x39775f7806e64bc3cc09403b5515025d624a0230007650233c905508c06a7460300680550007650233c905508c3ac6fd02f3ad08c00076500c3b60233c90550420583ae75d0a657c18808c02f08c00076500c3b60423ae0a675d0580233c9055, 0x7187047128194293cb3f00588406e402301472039e2d772d3c57913c40557803d97d939b0895090550007287263b005500076500c0233c905516747570405b48042f68b7e62b110b2b27bc0372f44283ad36b05a03075d3b67f14ab3713ec3b1, 0xa01201d05516747505b7187047a670a5db79f7a03ec05c06805a75f3ca6e402301200071881942984016747505870a84d72039e2d746d46880c4b605e6ee3b13b871e72d7437283c406800000c01201d84d09825800a6f57030420a12a605b, 0x47505b45e7043c97a079f6e684d09825800b28d0df71870a8194293b18406ee3bf39b0892466ef7b47e933d3196337377dd3dc3d554077601d06f6014274b562c02019464901d00039b00b84d05e0520294b522822640701d00084d09825800c, 0x28e3bf02900000a0123d16f516747505b7043c945e4a005c01d5573f93133a572f39e34d46d81337002900000a0123d16f516747505b7043c945e4a005c01d55728d0df84d0593d22d746d81374c80c4b63a31637b402300000a0123d16f5167, 0x4e348f0d520d60c2cb38f06800001c2c30d50001b61020a500000a6f516747500b65562f31e0a57e26085e22ec4ae67908c0000123f900a02934437f49233d4430680003ac0263c755705500000a0123d16f516747505b45e6e6819023705029, 0x30c46d49038965832c13112729139104700084d2290484ce0480000230123f900a02934437f49201d0553d16f516747505b7043c945e4a005c5578327a079f6e684d09825800c28d6187ed3bf0684b24b339535a08c32c1311270a53aa4df082, 0xdf43b43c00a6f516700b3aa6b92661902f662c0481da70c55e08c00040b59a04800001201d02905572f00a3d16e62df3f934437f4926f516747505b7043c945e4a005c5577a079f84d09825800c28d0df4b24b37b435a2b213d72e3e3047048, 0x4a005c7a079f6e684d09825800c00b0df0233930682df72f0472c133d43c43b0d712d17146d8132d780c4b606205e0d230c14308c1942e92ec62c59b2666c080b0205784e91370d60230000824f70d671a0d60007e50d60d60004372040d6000, 0x7a079f3ca02900072f72005502300023a3d101d00000a3f984d2580980123d16e601d1881be02934405549237f02374774506a72f04733d0d746d81380c4b605e01200001201d00a0293446e33f937f4920558323d16f516747505b7043c945e, 0x4d90e500000362e3da0d779f7a04927657663ca0d600076576606844481308c0003e375006806800040405e4020680000e17183ac72676602904775b05e0003d06e66f53b43ed7204757043d246d6c32333e179f7a03ca0470002333d37043e1, 0xa6eb7db6f51677043bb6913b74044027190df2c143b71843c12d1881be84d08903000200362e00b3e13e30620684b679f7a04923a31af1710d23930e57e80f16b91902f60480e500000a6f516700b2ec40e59b62c4ae80b5f00f100006d]
private def c_0_8 : List Nat := [0xe522504513d0d600000b00a0e54ae6796492ec0e500000a5e85e21dc0e500062e3f901201d00a6f503040440200205b7186eb1881be0237db6911677043b708c37f33d0d60d600000a6eb7db6916f51677043b74044027180d646d8130e50d6, 0x16747500b00a0204ae5e819e1d11ba1831dc39a4e64e908208200084d00413d0f40001a70f30f300000a01201d6f516740440228d0df84d62e0030026910306eb05b7db7187191881be0237043b73bb08c3c80d679f7a04b24b33957b435a152, 0xb926e51e0fd00076576633a0f700028d71971839500a6e66f53f97100826790192ec30b0f737f37b3fd67f08200000a6792ec30b2e26f51674753f90f76186c46c81060f700000b00a3f96792e219e2ec5e830b2260c360562f10661f0f7000, 0x3a779235a79f3db79375009200000a6e684d3bb0c10924a00fd72e3df3db7500820000df28d7b44b34b200a01201d6f516747505b7044044027187626e60d684d2253370450f30f40820c13f10924a00f70556e30fd72e3df3db75004500084d, 0xf300000a01201d6e64044026f516747505b7181881be7043bf0040233b708c09200004528d01240440200a01d6f516747505b7197183954b34b26e61881be70476284d0556e345e0827100e50510600fd0920043b779f7a035a08200072e741, 0x3f98132be0fd0003f900a0303717ed3e30f70f700043743a2360f70f700044e0f70f70004052c20f700000a01240440201d6e66f50823fd1db28d4b34b20d60f33b679f7a035a0f400000a01201d6e64044026f516747505b7181881be02308c, 0x4f0003f416f0ff00032300a6f516770406084d0510df28d7b40fc40440276576604739371971839576200b6187ed0297b23db81372e3430f746a3286bb64919002900084d0b97a226e4d10f700061840440271800a6f50f70fd750029029000, 0x7500290007367383a00600003b23ba78004f00008209200a01240440201d6e66f53fd1db0450df28d7b416747505b7181881be7040d63f984d0fc0510600f402902306881372e4903893430f746a6e21f62c90ff65a22f04f4d10290001a704f, 0xd66f54044027657663fd1db0f30823b60e500079f7a03ca08200079375005f0003f14a03df3db75004500000a01201d6e64044026f516747505b7181881be70471976228d3950450827657663fd0471db3930920290e53f14a004f0603df05f, 0x71843b12d7047620d600b3f904505f3db0e571049237f33d3a345e44339379f7a00231710623e30f170c0f44ae5520f71d10fc0004175480f700000a59b0f32e20f400040b5920f300000a6f516700b0f16b91902f60480f100000a01201d6e6, 0x43b12d00b00a4ae55219e1d11ba1831e939a0f75f070c7e87ed10a71b5ce26e2d81641907c85545781120006187ed33110a00001240440200a01d6f516747505b7180d63ae3d202310400001240440200a01d6f516747505b7190df0292c143c, 0x59b0f42e219e0192ec2f930b11404819a48f02d4c50bd0510e55bd33d33e31e6ae02d0000df0292c143b43c00a01201d6e64044026f516747505b7181881be0d670c7e86187ed4ab7213ca76633d1d611400072e4044027188137190df2c143c, 0x5b7180fc8130233451043937190df2c143c43b12d7047620d611259b0f419e0192ec2f970c5526b922633758061a0480000df0292c143c43b17100a01201d6e64044026f516747505b7187191881be0fc0603ba81312d7047620d600b84d112, 0x1d6f540440216747505b7180fc81310439302d6e67191881be0603ba7360df0292c143c43b12d7040d600b3f92df0233da38979f77e2713d575004880615a0511ad1916d20f31900480000f70866c005100002901240440200a01d6f5167475, 0x7180fc8131043937196e61881be06072e0df0292c143c43b12d7047620d684d3ba02d0483b66187ed10a79f0fd0b926e0bd2717b251e3c776576614e05111259b30b2ec02d0000df43c00b00a15a13a0517df7e07e20f354b4ae05100000a012, 0x40200a01d6f516747505b7187620d60fc81310402d0c471005102d00011300d05100001240440200a01d6f516747505b7180fc8131046e67191881be0603b270402d7800483da02302d0003b63bd6ec04800000a01201d6f540440216747505b, 0x23456202d00042f7e602900084d3f90df00a01240440201d6f51676e676247505b7187197040292c143c43b12d02d3bf00439b0893bb0920233b771049237f33d3a345e0d739379f7a046d8132d717180c4b60620f10d270c4cc012000012404, 0xf12b80f30002351f10f100084d4194187a04a079f5020be0e500042f7e62261005512885b32a20d600068b42f0d27b811142805b0ad05b00043041a1b50d200068b2e441302d0920000ad05b08600068b2b12b20984c205b00046102d02d000, 0x4a3d101d02d05c0862d75574280f35d178e0f40003bf3c900c3ac0303b64a005c55768b2b24804ab2b142f0580922e441305b0864285a55d10f31cc1d11d543d2a25d90f300079f4194180be4a042f7e668b55513c0d60e521018335180a299, 0x1130004055291120000e510423018321022a0e30e300060125d10410a0005d450010400009e0804c00fd00068b4132e44b60f70fc00068b55f6d50894c00f70003ac70339316746d8130e170401268b4132332e447542f0303bd3bf7a06e6050, 0x47518802942f0233e12d779f7a004b7490fc55f6d54184194285a50be0fd10a0e355128811215e29e2b75ca1232b10e30001233d123a1230000e14044027183ac7b874c6f505e3841131142051230001c17d46871140002381131130001c1646, 0x4701bd0fe42c4261893f721a3fb6fb3446fa1e41515580f40003ac70316746d8130e170401268b4132332e41883930f40230e33e12d774c79f7a005004a04b0fd7490e300068b55f6d55550fd0003ac70316746d8130e170401268b4132332e4, 0x33942f58369d4280650894bf12300041a0650650003ac70316747518801268b42f46d8132e42334130e17040e305a0233e179f7a004b7490fc55f6d54280f47c05c905e2b12b20fd0e30003f20f40f40007183ac03623901341e12044201118b, 0x4851301300004056621300003f564e12a00001268b42f4807490fd2b210e04a08c05f3394840fc1274281270004807b848334569d12700001268b2b23ac42f4806e66fa3bf6ba0047b35910234833451233894280980894bf123000012484480, 0xed79f1887a004b01268b1273bf6e604a3d101d13805b1270003ac0304804ab7f142f7e616747505a3930583b648334569b37136e36c1ad3681312101360d443d22c4205b81e513800021469213600042f7e612a3030e022a100551130131000, 0x3e32c63a47040ed79f7a004b05e6fa34405004a01d0fd05b74913805e0000e33da3e33ac7031674752c63a47040ed79f1887a004b01248034548342f1270502b140e6e605f3bf0040fc05e42833946505e0003da3e33ac7031674752c63a4704, 0x6d50f413a3d133948446505f69d4282b20650ad0894d713c00001268b72658a3ca2b276613a0003ac70301268b3bf6e604a3d11381270003f24301ef05e0003ac01268b05e0233bf6e605004a3d102d02d0000e33ac70316747518801268b3da, 0x6d50f413a3d133948446505f69d4282b20650894bf02d0000120502b105f13d0007a316213c00001202d2e413c0502b105f02d0000e383201202d2e47b23da05e3ac7031674752c63a47040ed79f1887a004b4803451b219668b42f12774955f, 0x2942f3893852134283680377041313c918321005c1365570d422c0d50b30651f03552b806500048506506500040566c0650000e33ac70316747518883201268b42f48002d13c4131117b23da4832c63453a47040ed79f7a004b13d12774955f, 0x1ad10958a02d00002903b5515025d624a03b00079f7a03b813e0004804ab7f137169b13c00068b55f6d518a13a0003da01268b2b23ac7031671887041273c979f7a004b74955f6d558a1270003ac7031674753d23930124803452c63da68b2b2, 0x47505805a1eb0653bf1ae3a481348334512706500048512712700040b6b41270006e672d2961ce3a40650000e31233d101268b2b202d3ac70316747542f4803da4832c63450651277bc10b03713a4285a569100436b4bc13c74974a13e09403b, 0x13800042f7e621024a35155114e27a2d648a69b6092271510005d414e14e00040b61114e00048081348334512712700000c3ac0303b61677043c94a068b2b22b183246d7b213805b14d00072e7703bf6e672d3c41460003ac0304804ab7f1167, 0x3b61eb42f68b2b12b20657043c94a005c55714614d0922e44131380860f34286e25d106500000c3ac0303b61677043c979f4a068b2b24804ab7f12b142f7e647505812705b13846d2e44130864184194285a50be3711510e510055165e2882a2, 0x3c97040374184285a537104b02400001268b2b27bc10b29636b4bc75303b09509479f04b0003ac16747505a3d118883279f7a004b0653d00247554723a072b0240003ac16747505a01275d71c3ec3d506575f0650003ac16747505a39300c030, 0x1883ac6e61be68b7b30046ba3bf02942f76576608c3b77047bc10b7881854285a549a5573894bb1cb0800836e24e91f017f1c902d0d81842102b804b0005d451a02d0000e33ac70316747501268b42f2b21233d102d0230303b605a3bf6c4024, 0x3394847423a77920957043b779f0f34284b94ba36809d0893994bf10e14b69d38513118321025580a0a502400039d09d09d0004803454833895830f300001248034548368b42f10b24c78869d4283890950001674753d23934803452c64833da, 0x2b80240000124803453ac7031674752c64833d23da6e602942f3390f309569d3683852135aa68e13110055115e23065404b0000e33ac70316747518883201202968b42f48002401d7626e63bf6ba0047b31be0233da3d24832c634539304b055, 0x1b148f0e038660c0822c57c03b73553934000d43337a54570806d604b00001242f4803ac1887031674750e30240502b11216e66fa3bf0041be40e0c81dc0233da4832c634504b76576608c3b77047881854285a549a5573895471d91cb15e501, 0x68e5f820325518e5510cc3033860823b70e302145756f2ec2e153b04b00068b6d65020830e30000e04b40cc0000cc2bd4791a50cd7d308c00001236b3ad70316747510b02968b42f4802b112140e0c81dc3407660a55aa68e35255115e5015c5, 0x78881a3393c84844283a409545736b7767756d62090830e35aa68e55115e2880e30000292551310e35f85510e300020520676213100001268b0247187bc02942f6e83ad7f97036fa6ba0047b332178816747542836b04b13a2b210e76608c532, 0x2c60027570e372355f76042813c38904b0002d701210b68b7bc42f2b12b20372f44285d30e300002471801268b42f04b0e33ad1257fe71e7233a22d72b12b20377952c64287575d304b00002471801268b42f10b24c0294806e66fa6ba0047b3, 0x2a149a16c13a0c87e216e24516200023851416e00001202968b10e08c16316b29e16c0007d41c167d16b0007d453d1630004611ee16200018f78315f00018f7841520004613f815100002471801242f48004b3bf6e67f971e3a22ff3492d7795, 0x76271e02968b75a1626c48268047c05c96fd2a116f13a10e08c58116b29e16200001212140e0c860c16c24516f00023816c16c0001c163c16c0000126e671815175a3ad7fe42f55f76042837541941876271e3a201e00215215f7f11620b46fd, 0x5c97c016f0007186e671e3a201e3ad01202968b42f4807fe15155f7621397604283751621674756c44a28261e14a38043537c08255c98276fd2a134782c16f13a10e08c16b20329e16c65918e1620007186e63ad7fe01242f55f760428375151, 0x293a60f831e22a44f13269a5771cc55180d08417d0001674750eb21949330542e0eb00016747510b68b7bc6e63ad2f471e3a201e0294808043530887c03ea46a7ff07402804669e17c0004312384330740740007d407407400045616f171000, 0x1268b42f10b7bc1627232b16e63ad2b22f424c03742841941874671e3a20294801674756c472f6ef74a3c708a1716f817c70570b7be3cf3863983593d53a15fe76e77046a1533520ba0740280460eb17d1ad1091540eb00016747510b68b7bc, 0x8a0122b168b2b22f43c742f42871e01e6e60294807057be2773cf3863983593a10095fe77046a7961530ba07402809717c39a17d44f1812532687c816429102d4c409e0970005d451d17d00002921024a09c27020f17c00039d097097000718, 0x6e671e3ad3a21627237462b12b20372f442824c0eb07415215f7572ce33948451707400001242f4284194187232b168b2b22f474671e01e0294806c472f6ef73574a3c708a0978040887bb7c046a1537ff07402804669e0740004196c46ef418, 0x3936d609713a2b10c803413968e5aa5367d115e55179f7a035104b00001268b42f10b72024c4803394844576d60803c84284194187bc2b20341395367d179f7a00be7d255c7c87a54d41b617f10214b02d25509700001271810b68b7bc42f480, 0x4352a24f81b155109e0004803b64ab7f13974bc03b09479f7a00be03b00013a00474668b1ad10918a09700001202471810b68b7bc02942f48004b0741253bf6ba0047b378881a7036fa72072f4184194281674753394843c816f24c02636b457, 0x34538913e1f90eb69b2e22dd80d6705515d624a24453b02400002931e62f3235d655167043d2a20eb0eb0004850eb0eb00040566d0eb00008a70316701d01248046d7762d77750a972d3c50b13c913e38639835909e03f02169909e0000293d7, 0x507031676eb0247187041883c905c72e04b14d3b60927a013804b00072e7203e33e10b513e83504b00001202968b42f4800247187bc10b04b05004a3d101d13a2f40370047463ad41841942870336b16747509703b72074974a05709e3da483, 0x1242f68b6e604a01d05003742841941810b7bc6eb3d170316747505802402948003b72005700172e2507d93c13ab11d05c2ff3492d71563d846a79973f6e21a31f96f80eb69b7e080d18a5327e820658b2a80010006e601d3d101268b04a, 0x68b42f7036e66eb16747505004a3d101d05804b03700142836b0010006eb6e63d170316747505801d01268b04a05002402942f0374280011ad37118a72005772e2507d93c13ab11d1563d846a79973f6e21a36f87e87e772a5321f05011ec001, 0x18f15215f6f247510804127336f03b01d03472376671e72e3ca4737152fc8085d13b04b94ba39238004b13108c15e5392f45511dc53304b00071e02958129e16b04b1ad04b0007d604b04b0003f248542104b00001268b2b12b22f403b000012, 0x1981380000c81dc1d92917fc0eb15a0eb0004610eb0eb0002345680eb0000294bc0c81dc4c87fc5510db53309e0003ac7184a404b3d171e3a201e72e7cc4732fc6c42c672f04b00001268b3ac7187bc1bc4a402942f4806e86fd0583b64ab7f1, 0x3a272e4733a976d78d82c00913803b1fb1380003e43ac71847376d7997980124807bb80468b7bc1bc4a442f24c3394843c816f69e27367764f4281b63853b83a109d49c77f3e66f33c209e1450eb5e031b30f2bd69d1a51385f51380007d73f2, 0x5c71b20c854914d00021468914b00010b68b7bc0292f40c81dc5397fc5510db53313800001268b0013ac4a41bc7187bc13871e05004a3d12f400100002400104b1e13ac7180ef4a24a38258273470024a48263e40ce7486e962e01268b7bc1bc, 0x5e04e931b0692bd77f30a1a52db3e64937d37f511659806900041a0690690004a43ac01210b68b7bc0240017db02942f6e86fd05803b3fd3b615215f6f210804101d03476636f72e0824732fc5d10564b94ba75138039213808c5812b720c14b, 0x15215f04136f3c00f372f15600001268b42f10b14d24c3d14a43ac7bc0240017db4807620343394843c872e7cc7052734732fc79879978e6c41718047bb2b66772df4284ba69e71509d1b60690c81dc3aa7fc15480611600049c3ac10b68b7bc, 0x3b11020000297ce17d1b61022c413158110200010b68b7bc02944f7e80d41544897df55117c17d0003f517c17c00046157d17c0004803e47053863983595fe1620004613f243012c12c00046723412c12c00040112c12c00048033948417106b, 0x20933219713f80e7e776719881629933f1020004851981980004056681980007a313f13f00010b68b7bc1541807df1862530831971970005d450f1970004331861860005d43631860003f28071800004807c08047bb69e17f0002df6ef70b102, 0x3f721a1894580540bb1ad1791d862160a5751190110003be6f12df02913f7e776726581644833f19719700042f7e629929553f1970002902eb16200042f4287db6c42c672f1624186ef3be7394190c70e17770a976c2df10b02948010201517f, 0x240017db42f3ac4a414d3d124c1162b12b207c4184194281566f26c46ef2df3be6f180874c2c672f0c77393c712c0e177776c79b0a97ff1021621971547df01117c1370130003f201101100003623901341e12044201118b4701bd0fe42c426, 0x6c43d124c3443394841714564284b94ba8047bb09d49c69e03603472e0c747319b7952c646a76c77677538f38a0541130bb2520fe0002380bb0bb0001c164b0bb00042f7e66014744fc11413105400068b0982b12b24bc03600001210b68b7bc, 0x1160007031674757db0292df03347c4742606015020835342037e74c710200002914125220e3aa5aa1ec55120380d0336080330003e201242f07309d4b94ba38a3960541130bb25205400001370316747501210b68b7bc0240017db42f4803fd, 0x69d21336003312021025512c68e50114d0007d41c169312c0003f565012000048448033906b0f372f1190000de01d7623c80347cc72e47378e79946a19b11d01242f68b10b24c4844803394577bc7db3e27500544184194280ba0a936b10206b, 0x4757db1167757360883be1187226e51194b94ba39614d1797f069a36e36c1891993f62f51961c769e33e22a17260c11600024518b12a19900043324b18b00025c25f12a1890002901791790007d72e717900042f4ba70316747548072f483345, 0x4807f180d2e672f2bd34519a69d30238521322c2ba13619d0007d632919a0004804832f51961c772f1797f069a36c69e33e22a17260c14d00001d03472e7030de7624736e33211853c87cc78e79946a19b11d01268b42f10b24c484480339167, 0x1d7620340de3394843c872e7cc24c47346a6e378e32118511671d7763b208811975914d19d1892df7f069a19936e36c24a24412a1160004311991990005d448533819900019969a6cf62f3852133f618918900036e36c1891993f61990007db, 0x7cc09346a3a40e110c77879b2090940ca18668e09300001242f68b7bc10b1162b22b107c42824c4803397db48406b4573d136b41941811972f46d3a42d772e77653677547311d19b05c0a97990ba10210200070316747501210b7db68b42f480, 0x10c3b41797f03b63715d11ae20939339746a55709179614c4bc7ff3210943c20ca18675f10222028358b14d00042f7e64205350d41020000120fe42f68b7bc10b0240010131162b22b107c42836b0294803d124c3394843c84574bc1023c7026, 0x1242f68b7bc10b2b22b107c42836b1674750294800573a40e110c3b41797f03b63711ae0ac76d2093933971eb7ff14c4bc32109449a0ca18675f10222028358b18900001242f68b7bc10b2b22b107c42836b1674757db0294803ab72e0573a4, 0x2948011005a7c08047bb2df7285613b24bc09419d7df7e11cc1d17d37e45f94be14018e19f57b19d0002265514de0db19f00002968b53218a7e719d00016747548039375f10210f3b21cc1f41107287e418e7f05eb11000028311058b110000, 0x42f68b7bc10b0240010130fe1162b22b107c4287037db02909314d18972e47319b05c46a6e232118519d2062af50127f1a137b1a212c09300041a3791a200001268b2b22b11674753aa0a518a0ae1341a10007a313413400016747510b68b7bc, 0x68b2b22b11674754801802f249342e7f533b2bd7671a53871a816a13414072a5eb1cc16a00001268b2b22b116747518a7df1cc2370ae3b416a75f16a0004804ab80e62f2371a800016747518013472a21928357718000068b18a180180000012, 0x7e41017e159f0130004800cc5e05bb03f48f0d54bc53b0940191b41b40007d45441b400025616747510b68b7bc42f48080e13472a2191cc2831f053b19e0193982b820e1af0940324bc48a03f1b05dc1b30004332221b000023851c1af000012, 0x5327e70930001881be7260653b43b67800650000240017db01202968b7bc10b0137031674750fe1162b12b207c4184190936fa34414d18972e7d947311d05c46a7996e20ba14c32118516a2062561b318a7e01cc0ae0f81b433b4932182f22bd, 0x59e30a1160000120292060010137183ac7030241677043c905c7191881be7413a77433b272e68b2b22b17db0650fe75f0820483e17200fe0003b21674757183ac48005a0477bb2df0931cc7e17d37e41752bd5f92fe30a2234930fe00002958a, 0x59d15c0001b37e080d5b71b30000cc69a1ad36e36c5b74352a266512830028760e2b819e1b300001238416a37612018a00041a37e16a00011616a1a52652bd42e19a5ea1160007d37e41751402bd30a2e659e16a0007e07e17d37e41751402bd, 0x6b71b70002df7db0292bd10119a5b72037e780d6651b53001645ab1640004311b51b50003f51b51b50004615891b50003933b21674752191cc1f015c1a52bd1015ab1341641c91b400072f70568b7d37e41402bd1c92e616412958f58d2d615c, 0x11608218a1b34ab72f0dd3e305b16f08811436846d7745f80dd0003931674750cc3b272e7db1b415c7df7e01d17e16657d37e44481282875f92b80f80dd58d0dd0000cc72e7db1641a52e67e415c5f912831e34b1b715c0004851b71b700040b, 0x1674755731341407d31a55ab3006651b722f15c00080e62f19a1a82bd7724842e65730fe0000240137183ac7031677043c905c7190011881be7413a774355772e01268b2b22b14757db02942f4802060fe3d17723394843c80556e32552527a0, 0x5b72bd5011011ec5ab7d51345465dc4080c533f48a03f40703f0004670c50c50004010c50c50000c50e75b30c50001674757db01215c7df24a4355b750115e19822f34b18a0a569a36e36c69e80448f3005d913619e37160f1ec1b81640003b2, 0x7c017f16a16415c7df24a0d650203f00041879f7a04190be2e27e06a00d62300e51640000137183ac7031677043c90120010247db1881be2b168b2b205c7197413a77431160820dd0fe3b255702942f4807720556e31647f12e17e080d2e62df, 0x930d61401160e50e64592720d60001a42814461160000137183ac7031677043c979f7a00120010247db68b2b205c7191881be7413a77430dd0fe3b255772e2b147542f48011608203f05875f8047bb08805946d2e44130864184194285a50be, 0x3c905c7191881be7413a77430dd0fe72e03f16477248403f0003ac7033b21677043c905c55701268b2b22b147548006508275f7bb08805946d2e44130865a50d61cc7e17e45f916400041879f7a04190be7031674753b208275f05a2df05858a, 0x5ab03f0001343b22657e176758a1693b43b619c75f15c0007031674753b208275f05a2df02932c0d615c58a0937e72aa1980d60007db7df7e015c15c0007db0d62e87e01b70d60007723391640000120010247db01368b2b27183ac703167704, 0x243c905c72e03f3cf0483e172003f0000120010247db01368b2b27183ac7031677043c905c7191881be7413a77430dd0fe3b255772e2b147548003f16406508275f8040880593e446d6e22e44130865a50d66fa33b4932182f22bd7e410115c, 0x68b1704753ac7db0291272e22e17e080d30222c2ba80a1b62836146d457907325505905900042f7e641841907d0994fc2265514db11208005900003f01d0137183ac7031677040011881be3cf0487200683da6c30480000137183ac703167704, 0x4800592df1797f01270590004833ac7031881be0603b219c7361677040821fa68b1704757db05802905962f19a2bd30a2e64934593f67f525f23d55476714e1f302180a5022a30bd0830a45340590004803451881be0603b219c1677040821fa, 0x590231797f002a0734b94ba3683801bb06580a56b15e0f80d468e7bd02a0001674751b628361464a58d2550650003d51674753ac4185a549a0652831f361476758d7f525f25524a49351119902a02a00002980a56b15e0d45355470c8065000, 0x1fa04772e7167a256e05900005f23304700004803f01d0137183ac70376576608202a05f23302a0000120137183ac70316770403f7650487660821fa68b17004775b4750240017db05801d7621881be71902942f4806c37360603b219c3d5750, 0x480120240137183ac70316770403f01d02a0557626e305979f7a00017db42f6c372e7160654b94ba3683990681a207d30312013707d0000291832102b81b129907d0000290685513035aa2550680005f81b115e06800037f11906500068b170, 0x556e30597a079f07d05f06807317137f16f5a506b2df0233e37b80991136010e524a0bd39310a0800010005d44f90bd0000290c81312551140e57742261005b409900001268b4132e43ac42f4284b94ba36809d4b639906812110e4c2068000, 0x3cc02a0003ac16747505a1888321be3bf04f0600240001888323ac0010123d13c86e66f54a01be16747516f04f0132338130600f33bf02301300083246d7b20f30130000124800240017db0137183ac70316747570403f01d76204802a339484, 0x72d1463c503f0003ac03001251b0cf3c15d146a0550006f51fd7553de31c72d75372b3c304800018807957c01268b04a0505a53ac7bc10b29610f4bc75372b3cb49a47251b7553de03f0003ac8134714a016747505a0246e60791f93ec77f75f, 0x1d3d20a60792ce3c172e55f6d558a05500046a6e21cb04800003013c03f0008133ac01202303002a6f501d03f3bf72e3c146a6e251602a00002302a3ac8134710300423ae0a61886f507957c05801d0a101207303f0480553cb71c31c3dd755, 0x2a48334538903f0480551674753d205972e55705f1cb01d6e61be04f7424623a702a0001673ac4714a00122b13c91230793ec77f75f3cc05f0003933ac8134714a01888323c14af01d7246e63b71be04f06005900047101268b6f504205004a, 0x34503f0577040481673c106855703f0003ac0426f54711884803e37b84833453d203f1cb0a607905f57c72606800018857c05974247205f00018857c7426a741c7923ba0590008327b209205500001d0476f50470001888323ac012480813471, 0x49342e7f52bd7672e63876d11401ad58a07d0003d030a2f22bd5a710107d0000681ad7e069c06800002958a0937e72a90ee06800039d04904900080e1a858a01125204800046a5573c10470003ac01268b4804714a00472b12b23c90557b8483, 0x3cb3d038804807d02c4c206809009978b0930940dd02c0000292af2a90cf0d67740dd0007d41c168d0d600040552c0cf0001ad7e069c09900029002c02c00039d02c02c00072d8145d10487261f64803550734181cb0494c206809072b31c07d, 0x4f80850850005d450307d0007df1cc1d120843d2a25d90680002ce7260fd01b0b503c0003ac6f501d04702a03f46d0e15ef00901205068b04a0553d978618878557c7b83e30a12e44130735a54184803c10b06e272d8143551f603c5d12ce726, 0x1c01c00043101c01c00018c01c0ee01c00028520b5790ee00042f7e64a056b1480fb0db42061a0c858b0e50004803ac0304ab0425a58327413a77910852444354ff0dd22610032c5dc0850002900dd0dd0004857d00dd00041947d26060107d, 0x69a0610000f837b68c64a2050fe00042f7e613612a0f80f80004332110f800042f0e536805d0730ee4184190b405d00042f7e64ff5285510ee00042f05d36805d00042f7e66365ad5510e500017349d42f7e623a0e51dc19e1834200cb14a535, 0x5ef00978678518857c03c0303b64a04184190b46f70425a502968b72d3e538806855508513501c1b62830614ff58b43d22655108406100042f4807057034a06f50e505d71810b36b4280f849c7887605530616eb2ce49d7f14ab0fe37b33c2c0, 0x454a03c902c00000101302a03f46d0e102c1672337044a03f101300001200101302a03f46d2e40e168b4130731888323ac6f50a15ef05004a01d0090553e37b83d978678557c04702c03c0303715d10613bf7413a77917433ba02c0003ac6f5, 0x4500001242f0134281888323ac00116747503c8130457045d03f16e60241be3bb0230603d204f0240003ac01268b7bc10b49c0450366e678872e4736e30de3fd0450003d103623a04500016747583202c0e146d7b22c63a403c0007045d03f1, 0x4a00983d10423688320297db72e0607363c16e20450237f10480e007163601c58b2265511cc08443d0230006f70420290fe5ad28324440855153514e2060214c80480008147db8133ac04248034505604812780d2e63022bd22c42e5ad812294, 0x600006eb0420294800454ab7f108e4bf1ad7df3975d65b255106000074958a55f0450003ac0246f53d101268b04a0500237b35910230003ac0240a101268b6f504a42f01342805001d0377040090478130667864b94ba78539218857c00149f, 0xe007158b58d2560610000a101268b6f504a42f42805001d0377040097864b94ba7853923d16f70980420290fe5ad04828322a4085512dd53559c2062420480006eb6f70426f568b4800601096d513574901c4ab7f108e1cc2833974e6636226, 0x1268b4132e404806000068b04a0503d14c223a0980480003ac0240a101268b6f504a42f01342805001d0377040090980473d10423684ba4b918800102981349f0664a06f778678557c3920236eb0600480e00616360fb0db551100663023000, 0x101268b42f4803ac0134284b94ba0246f50420a105004a3d101d0377040090230550ad3d96f778678539206046d49f34504815701c1e828305d58b22c18e17201300001d0983d101268b04a05002904806f1e54ce0b3206071535048000, 0x75f7861fd00977f05300010f2ce72e13a0240006f53d101210b68b7bc05004a2f401c42f01d03742836b4194180420294800303713ae4ab7f13b63970a609f10f05372e5513bf5d64ff2440230000420570e13a410c0303ae3b67780a63d401c, 0x72d7997400ba0115516015ad47c0d543d14153f1ec2bb0854de0110003f21d308500072d0420296360e02675ad47c77426053f4ca2872a980601109301100004202909713a2df74674974a08a36946d77677501e0a95b23d75514355d6068000, 0x46d39f7757763e271e74c3bc3c86e806800001201371810b68b7bc00102942f4806f50420a12a605004a3d101d2f403741841942836b01c0237200240531ac8047bb7c04a05614bc0940683d272e7d973246d77653677501e3c13ab11d0a9, 0x14b0c81b25490560000410013f07183bf07471e0563dd2fc79247312476e0fe00001271810b68b7bc03b01d6f76e800206a1fb2c60740f80004a013809700001271810b68b7bc03b01d6f76e80010683b63bc3da4ed0741fb085000401068068, 0x1371810b68b7bc03b6e86f701d05615f6c41fb06a0740c90560000137180114a401210b68b7bc03b6f71260850014a06772733f077f6fd76609708c10e01d75a6e802942f36f0f80580410fe72e4732fc5d10564b94ba75139258120c2b75c7, 0x7f142804169a3c06bd2fc72e4730690003c84a40012733f071501201371810b4a067770568b42f24c4844803393d17bc00206a8047bb16f1e171e0ef0ce69e4284ba3e43a13dd0741b649c09d79277876f72e09e0691450eb0690000114a4012, 0x13d0113a24a401210b68b7bc42f3d124c03471e2b207c1257db4281560970000114a40137180010563d13c806907f08504b7cc0020ce72f05600071e4a40137187fe0747230e308500001371801268b42f10b24c4844803394a40691566c44ab]
private def c_0_9 : List Nat := [0x4754713d251604f7424623c209e00001268b7b312110e5910970003b93b170105600001116747501201371810b68b7bc3fd03b6f76fd0580c901d76607403415803b00001201371810b68b7bc0114a405609703b01d0340110000560137180e1, 0xc918519d1104a001509700002920627f1800c900000413a09e0003ad6e605632101242f3407660de3523bf78841841942849a36b09709e46d01e0c90970007767750c90a90c90000290c91315aa5116010c90000295f84777740c9000720167, 0x2b277803005a3b617409e18914d03b00001371803b3ad0111674750010973cd1823ec77f3cc75f05a7207283d23d83ba77677572d3c50b109700001371803b3ad01116747501210b68b7bc00142f4806e63210566e90972b12b207c42809e72e, 0x4bb7d10c900001268b42f10b24c7bc2b12b207c09e4287cc06b72f09e00016701210b68b7bc0e13a410c03479313d7780ac2b207c1a13c909e4bc4180b174109476c09018609700001116747501371801268b03b3ad0975cc0e13a410c0572b1, 0x68b42f10b24c0013c84a06e63210566e970548033945709704f39316747509e1390c97380de09e0000de7360de00001242f68b10b24c4803394844573d172e7cc80947319b72f46a79906b0544280de00010b68b7bc3bf0047b372f0265366ba, 0x3ee0ba47c26025d02d02d00001242f68b10b24c4803394844573d16e602972e7cc73680973847319b3e246a79976c0544184194280a90ba36b06b2df03347c06f47460153f5aa5011725f831122769748a27a0c900001371801103b3d1012484, 0x19b72f46a7993d246d77605402d00001300101103b3d16e60566e93213c84a071801268b42f10b24c4844803391674757bc70539304f45709709e0c90953bf7883bb6ba0047b346d77653677501e4184194284bb0260a936b083080742744033, 0x68b42f0137187bc10b01116747503b3d13c802d4a470516f42849c03603406907f08571e7cc3d872f01100000103b3c84a001371801268b42f10b24c4844803393d10111674756e63210566e902d05a16f07f42845778809772e7cc736809473, 0x3ac4a41bc7180586c47bc3d16ef7622b12b207c4184194280133a20e171e74c5241253be07f3b92df2c67436f17393cf01578f7773a80ba0a91a376c19717d1541cc01300001162e6f24a40583d16c43ac7182a52c60c707404b013000001012, 0x1d0473e33cd01268b42f71c72b01b3c33c16e276c5d14132e442808603300001162e6f201334405801268b6fa04a0500017200550923b63ae7186f81827787773d00233d429602d02d00005775f3b402d0000116f262e00101268b42f480, 0x5802d3a47181880016fa3cd7043d903c05300978557c71901d01205b68b04a42f4804ab7f13b63bf4a003331c0364284b94ba0ad39206046d48334504869b15736e0b328312a58b25603300004762e01203f5d174b6e21fd3c17917413a7036, 0x42803f74b31c72b3a778c4194180b45a505074904a0fd02903b0b304b07105d5285352444085512062af0bd2375d90360831834ca03600041a11704b00071862e6f23440581b62831cc05d0f406103603b0007a313b03600001162e6f2013344, 0x3372601b3c53c16e276c4132e408642803603b3593865fe01b00029003b03b0007d730903b00000101162e6f201334405802d3a47186fa1883cd7043d903c05300978557c0337263d03883ba01d01b3c171901242f68b3e33c576c4132e4086, 0x5b68b4800ad06046d48334504869b1571ad0b31e81f00365ee3300360003f27d70360360005e96ae19503600068b7490b56d504503300001162e6f201334405802d3a47181880016fa3cd7043d903c05300978557c01d0473e301268b42f480, 0x39201d0500290b30715351362af02d00001162e6f20133440580016fa3cd01d01268b04a05042f48002d3e33a471870418804703c0093d905378557c01b72d3c50334ab7f13b603642803f5d13e574b31c71c72b47201b0000093d978501d012, 0x4714284b94ba07903770400916778639202d2831e51f01cc05d0d522c43d5cd02a00001162e01b8136f20136fa01d0470880013cd01268b04a05042f34402a4280377040097864714a00790290b302d0711ba5355d92af02d00001242f4ba4b9, 0x2831f01cc0e50d543d1ec02d0003ad1674750124803b23ba75f77f01514c4a00240000010110136fa02a18271801b62e6f234405801268b04a0503ec02402302300001b01162e6f20133440580016fa3cd01d01268b04a05042f04781302a088, 0x1b02a7186f81827bc10b0373cb3d041841942836b02375f8047bb0157c03ae5617207284bc3d246d00577677501e3e40a97904723c30902df02402d0a00338124930702185ad2bd7747e453f7e12ab0930010003d042e33b2bd5f91a5033000, 0x2b142f0136987c042809803770401b04b4c301300039d0b801b0000124803192da68b4024042b22b142f3131a94285e00370056ad5e40110130003f27d71a00110007d633600500001202968b42f48000101162e6f20136fa34405004a01d058, 0x5d402302300040b61702300001268b4024042b22b181942984042f4807036f50a10423d18047bb3ae0587202da31939e2d70131b61cc69858a3136d54283680377046ee3d90142500130000124808193d10583192da7bb80468b4024042b2, 0x1200116747528302468b4024042b22b181905802d3d16e602d00081916747505802a1cc02968b02d7bc40845e33f5332a202d0008191674751cc2834298400295467e713433f1ff27957102d00019e1ba18339a02a00022618d10b023024, 0x6980377c042803b00001248035330616747568b4024042b22b142f2da3190360336980377c04280360001674750010124801b602d2da31903669802d00001268b4024042b22b142f4802da31931303342803703600048503303300040b6ab033, 0x4816a36e62d6ca6042060287e080d0cc4df1b002248a0480003035102301835bd04800040240401303b21b03601230616747505a68b2b22b181942f7c036c42803c03724402303f0003f563003c00001248035330616747568b2b22b142f033, 0x58f7df1d102856f4bc21b5a55e05e46ef3217133353b18165e503f0000018190131674750360583d16e605a01230648035302d40240468b03b21b03f6062440487bc0ae17c13403b0000018196062445930124024042b142984002942f7045db, 0x1a903f03321b0230e024404840804a5c248a2062806107e080d33f03b00046704a04a0004010e704a00054a17c13404800000103b1a98190131674750360583d16e605a01230648035302d68b4024042b22b142f7bc0370ae428134015154202, 0x16747568b42f03f04a5b543d33f7df55f1d10485e47bc32365e03f00003e02048a04a0000294fc52520603f00001242f48009802804642817f3840280000018190131674750360583d16e605a01230648035302d68b4024042b22b102942f03b, 0x2c00082f82d02d00001268b0014024042b22b181942984002942f48001316747505a30635302d0360583d103b18d27902803f21b5b50e043d33f55f1d15e435923032353365e0197bc0370ae53b4bc7fc4280d417002011c7c06d90130006e6, 0x1242f4024040984288194808047bb0287c005831a0280003ac01268b0014024042b22b181942984042a18f15215f4751080384f081e82001736f46d82309241302c1ca7042e48253e10fd05c8277fb7a06ee79a3473b802d7438313a878d, 0x480004337ae03f0000018190124807bb3ae03b1cc02a33f43d2a266153335903b0000018190583ae0124807bb0133ac4024042b14298405b55e043d33f55f1d15e43593233347fb65e7a02b603b00068b15215f81e01746d4132e40524c202d, 0x47c25305b00005205505a00046d2a505205505600068b4132e44c20550004803394846a605400043101f01f0007d401f01f00082901f01f0002350500500004677aa05000023504f04f0004677ab04f00004804f0480004337ad04f0004337ac, 0x607cc7fe55f6d503333f4bf16743d0895b54281b628338429d01f00007800117681901242a4024042b168b2b202d0583d13ac6ef42984005a79377877771e79b1be13305b0754193ff03712e2986b006000002905b55406353f2aa05b000511, 0x81942984042f01f3ad2dc0360330094ec7c529832355f6d55b34bf43d0895b54281b656101f00000181901242a4024042b168b2b202d3ae4807bb80401342984002942f05803b3d148a64002003f04804f05001f05405617608872f46a3c7153, 0x7fb7a003c39936c51067603c00043d59303b36c03b00021467203b00020628017803600001248000142a4024042b168b2b202d7bb80442f01f18d10b1a90336987c01b604b4284c301b01f00001248000142a4024042b168b2b202d7bb804013, 0xe90291a903603b4283847c059367303b00001202900140240468b2b201301f0e942f03e48a0361a981942a2b102d48041b0583d104a21b3ae80407303b03c16701b16303b0000120018191a903b42f4ba4b910b0583ac40240402345e7a6244, 0x7e014e01f00002933f1547e703f00081901242a4024042b168b2b202d0583d13ae42f41841942816f05617608872f46a3c77cc07815305a79377877705b0a903c00001242f01f03e48a00181942a4024042b168b2b202d01348041b05804a21b, 0x68b8043ae03c24402460657104b03c00002920668b42f17c6d57e714e51f02248a1b003b5b703c0004670ec03b0001ad7df7e060402d00001301268b0014024042b22b181942984042a42f48002d3ae01f41b0e921b04a03b6b003c03703f7df, 0x2d10b42984042a68b48015215f03881e01709346d4133266c00fd0480008194bc22618d1a902d4c810b3ac40240442a48041b03c18f15215f03881e1ca0176e846d3121930920554ab6c05ee04903c00081922618d1a902d10b402404429840, 0x1746d0924130556c008604a10411220c04f00039d0a304a00068b42f4808047bb6980337c01b604b4284c301b0480003ac40240402968b42f4804bc22618d10b1a94c820603c0488047bb6980337c01b604b4284c301b03c00081922618d1a9, 0x5000000140240401202901f2b104f4dc20668b2b201303c7bc3ac42a18f15215f10803881e01746d0924130552e408604a11220c0d44cf04a0000130120014024042b168b2b201f03c0e97bc3ac42a02922618d1a904818f15215f10803881e, 0x7bc0e904f4dc20604a8047bb3ae0500091674ec05443543d2a27e75b56612371b628302a3593d165353316e31301b42801f00005433f5b32dc3237c505400055f1cc1d165e5e43230540008194298400331302da43d33f55f1cc1d165e5e4323, 0x68b4024042b22b142984042f0587203ad31939e2d703304846d3d91a93137747767754b94ba38a03c6ee72e2503eb3c13be74479846a0b039604d0d604a00068b55f6d554603c00001301268b0014024042b22b181942984002942f48001f03c, 0x520003d101268b42f3c73c172f0b03d22d776c74c2e441316f0864280500003d18193ae40240401202942f7cc72e72f3c13d22d746a7990b079846d7767752a504d77416f4b94ba39638a0d604f0002790120294080288193ae4807bb8043ac, 0x48005510b1a97d504802d5cd41b4357e717c05600001268b4024042b22b18194298407ff05453f7df7e014e0374184190a90550000295465cf7e70540002791ff02940840240481942984068b7742e44130550524bc4c81a920602d5ca5557e7, 0x2b142984004f05005246d7933d208829271e72f77877746a15329905606f1961b21c31e54bc03e1ad7df7e060903e00002942f4805467e780e1983325e05b703e05a48a03e00020628057005a0000288193ae01268b4024042b22b1429840029, 0x1f3e374c02800017639e01f00001268b0014024042b22b181942984002942f48001302c8043ae02801f4081ff27903e15155f6d503c4bf1a908904842841b7c017c60624401300004a3d12791ff0120294080288193ae4807bb68b4024042b2, 0x2992791ff8194298401a97d502d5cd5557e70500004670f504f0001c36c046d04a0002791ff40881942984043580d7e756f04800029277446d03e0003d101300140240401268b42f48001f02846d3394843c84142e44137050867a442802c000, 0x42f48010b1a902d04a5ca0500364ab7f13b648a5b870531902f81077d0fd04f03600004a8191ff2791a902d01202903e40868b4024042b22b142984042f5cf5ca20603657048a27f01f46d2d774c3d158a03b5b804f05046a04d1935cd050000, 0x545b820605a01f04948a46d04322704f4ce0520004160430430000120018194298404024042b168b2b202940803603c27901342f4804ab7f13b670531981006703742805000001202900104803e2791ff40801368b4024042b22b1819429840, 0x42f4803198100373ad42831302d5dc05204d05705e0d23d124c1145aa20605600001268b4024042b22b103741941802904803e48072e3023c10b011d3ab46a72f79904d0493490ba53f04d00001268b4024042b22b181942984002942f4805ca, 0x2b22b10374283860294080362f424c4803593983c83d105081942984003c03e2791ff71e74c3da00f72f0c71143c75fe0e120646a15377877711329906f05500f00000f35e00f0000128194298404024042b168b2b202940803c04803e2791ff, 0x7773d45467867e800f00001230273301601600001248001300103605005670535939868b4024042b22b10294082f481942984003c04803e27942f81003742838669900f0553027cc34972f05b0007930e105500001370501242f68b001402404, 0x2b168b2b202940803603c04803e2791ff0130562f470505b01600f14e05e24a0160000012791ff0123cf39856505e0000011ff01201303602940868b4024042b22b12f47053c842a3d16641322798194298400e105546d77d00f3da70b02d778, 0x4024042b168b2b202940803603c2791ff42f01662f56f14e03b80e03748a42805a00f3ad3136e602d3d10930160000500120018194298404024042b168b2b202940803603c0132f470500f7337cc3da72f00f000050012001819429840402404, 0x7e054642984003c0481ff42f0373ad42831302d3d124c6e65aa80e2060225dc4df04602200002248a1b00405b70220004160400400002791ff01202940868b4024042b22b181942984042f09305705a04d48a03b02d000050012001819429840, 0x4024042b102940868b2b28197e054642984003c04803e0133d102d72f5cf3c73a57cc2e47ce77877700979b7040220008194298400297e72791ff40840240448034d7f933948480e5705b720602d0000124803194024042b102940868b2b2819, 0x45e00981942984003c72e7cc3c111802d0000120014024042b102940868b2b20368190167e054605042984003c04803e2791ff42f48031902272009301f20605a46d48a03b5dc05204306f2e44c830207704f4ce022000001036050016022012, 0x81435546f01600001301268b0014024042b22b181942984002940803e04803603c0500167e00222f470500f3d13c845e0091677867856f53ac6ee27702d0285cf7392e43d477700f00002200f01268b0014024042b22b10294080362f4013705, 0x10c7ff41841942846d7782090a93135f82060ca5aa09423b51102d0003c73d100f01301268b0014024042b22b181942984042a42f4803cf3c83983596640167ce0097040374283860222da31931369902800010b68b7bc17d03f1cc022000480, 0x3300000f01301268b0014024042b22b181942984048072f3c70287052da3193a546a5577ce03800902d3c97a079f7de7dd2e44130fd7b731e03313048f02d0000137053d100f01268b0014024042b22b102942f7047bc10b03724c0e10553ad, 0x4024048190124803b67052da31902d32602f3bf3ac6e603600001268b4024042b22b181942f06703742802d00001301268b0014024042b22b181942984042f48002c02d3b67052da31903377d02f06703742802c00068b4800e12e44133260fd, 0x6d522660113703c1af12926424a5860430004024040478133a539472f0400000124800013192da02c3d100f40240481942f01f34d77677533948479b0c029842803b03e00081942984001268b6d555f4024042b22b109d0894bf03b000013001, 0xf01368b4024042b22b181942984042f72f3c77cc3a546a7ce1537977960097047a65db7a079f7dd03b4184194280ba0be3843130430241af25326863102336c2dd62d69662f02300081923018321024a61a5b665402436e2dd60402400068b, 0x3302f8130240000133d102c03602370502873372f3da0230003d103602c01268b0014024042b22b181942984042f4800237bc10b03703c4287cc72f34d3394840c00230003d103603e72f02302802300000102c3d10360400380124803192da, 0x4024042b22b18194298407f902c72e3c111879979800902f7043ad6f53213c272875f3b202c00040472e3c13c959478e3f102f00068b6d559102c00068b55f6d558a02800046d0124800010130236f73192da68b4024042b22b181942984002d, 0xb572d13e7287433c400f00002958a2377ea20610202f00002c00101f8132d70124800130236f73192da00f40240481972e25002f3c12987997983ad03375f0533d032102c0003ad10f6f32a63c23b272803300000101f8130130236f701268b, 0xf72002d32655f6d502742809808e4bf0010000130236f700140240401f2d702400f3a546a7693c115300f00000101f2d70124800130236f73192da00f68b4024042b22b181942984002902802c0572987b75db3c93e162f77c05c02f80f7f9, 0x10036f645007e16770300300000106e82446a40240407b7f44a114747384378a4b103a00300001200100300c7f700d40401d10b4027627187194d87110517b605800100001268b42f4800018194294028404042b12b20130236f72da319, 0x7605d142800c00000300147346a3a900a3ac81a7fe72d6c462e8260ce12f3e44847997986fd2a13c200d0000390e152400c00000300c00300070000c00610b2fb78a49d00d7af3a978900c00071049d00d00000100307b7f44a16e77113b700c, 0x13707617c13501300002900f29920f33f0127df0130002380120120001c16430120007d41c168400f0000010034806c462e82612f8047bb3b540e27f2ec3a623033353b0cc00d00000100a42f4a43ac3a947346a00c71f4a800d7fe55f0022fc, 0x240004a43ac6fd00a0291bc13a08c52b5497740230000c87e216e24501f00048034548338969b01d0000030014a400a81a00c68b7bc42f4801bc3ac46a0411e114709115379600d05845633948416f5154284b94ba6bd49c01b396013435012, 0x52b7fc55118357f0230000010030021524a415f0e200827300a7f14804ab01710818f75801800c68b7bc42f1bc3ac55f7604184194280b43715d10656fd6743d049a3ca7157913a112476e01d77801f13a0230241e97677fc14901f0003f21ed, 0x7580181bc4a43ac0733715d141841901d0650b42a16fd3d049a3ca7237157913a112477876e02344040e0c87e206b3aa16e43532c26825d02822d02c02d0005d402c02c00040b62702c0007d60280280004851d70280000030820292f408c148, 0x25d02822d02c02800000100300a42f4286bd72d7f10084804ab0293394841e03c002f69a7df37b37601226820f0330362100330002146950360002380330330001c164d0330007d677302f00000100200827300a7f14804ab15215f01710818f, 0x72334548302369b40e0c81d91b202c3aa32c5ee02800048048334560202c00000115215f39227301710818f75800200a4801bc4a43ac3d03ca3807237157913a112477876e02802333948469a02800000101840e0c87e269a3aa5c743532c268, 0x8141282870360360002140360360002345d703600000126d3107700353a803500071527402d00000100a0021524a415f0e27f10084804ab01710818f75801881a00c68b7bc42f1bc3ac72d01f73f02d4284b94ba6bd3920336fd6743d0380028, 0x4a415f0e200827300a7f14804ab01718f75881a00c42f1bc3ac3ca6a43c34727236743394844871e03c002f2fc0651ad4b94ba69a39937603603725325512002f00000148630442703700000a2d51961c76a20360370990360007d6316037000, 0x7dd0130000034a400a81a00c48001f00d6e87fe7460282c608872f70581435539835946f01f0000010034a474d01e3c872d27302d4680280000014a400a81a00c00218f15215f0e200827370502802d0357527c902f01f01f000001003002152, 0x4723d07417273b80360000010033c834f02800000100371f03971e4a70e100c4a43ac0028260ce3e40b73c86fd4723d078f6ff7dd27401f00000100a42f4804a481a01301f0390e172d46d7347fe55f00d7600024284ab0087f137127302d01d, 0x7e27fc7d37e42f41491402bd30a2db59003e00000a42d4937f50387675ee03a03b0003f21f803a0007d63570380001be3be1337433a803600000171f0e146d03900c4a43ac71e4a701f02827302d0366fd6e47683b86f17433a801f00000171e, 0x6c401a4ab12427302d18f7587437dd3ca7683454836ff03e1ad42d03b4931e97f50387670400dd03a2872a22b801a00029004004000048504004000018c40b7cf0400000010033ac6ef6c418f75800a7f14804ab7b56e469b1b203b7df1d17e1, 0x7db00a4801bc4a43ac6e47b56ef7412736c44ab7f112418f7587917437683ca6ff01f30a42d2bd7e17e401f00000a4803ac49342e7f52bd7672db38759014001f00000100371f0e146d00c00a68b7bc4801bc4a43ac01f7db0366e46ef7417b5, 0x3e0007f17e015403b0000014803394847e303a0003d93d278303800000171f0e146d6f22c710547670b15b77877734178600903400000300171f68b7bc4806c44ab0087f118f7587686fd3d003402340e0c87e353132c4350dd023000003001, 0x282730382f080e23f5511548121d18167fc5337670dc01a00000100371f0e146d7db0287056e83c072f0380881084803392df3be72768b7bc02903a7e080d03b03e03f65213f49329915e76742e7e81ec2c53874790f10cd72a0380007d72e5, 0x3a7e080d03b03f65280629915e7fc12c1ba01300072d42f2f080e1371540bb81623e01f01f0003f501f01f00041a46101f01f00023448b01f00000100371f0e146d03900c00a68b7bc0291bc4a43ac01a72d76c7db01f3be7277430236e8034, 0x2440130000017f14804ab04032c22f7e366540e27f43571a01f0000010033ac00a4a41bc48042f68b0297bc00c01371f0390e146d01a46a04173c1470911537962c64566c405802833973577877716f6ef2732093dc4284b94ba71539638a01f, 0x2e87e318e32c5310dd43501f0000550e147319b76c03b0000014a76fa03400018f7084750230000010030137031674750180071070060e105505748046d0304ab7f13ae6c47dc0ac7780b172d3bf55d58c3d03526fa01f3002e87e318e531625, 0x4797672ac3870d61501c75540d157604600000105703b0e146d7dc7ce72f3c00430000016f553e51563815b04000000100303403076871f01f5570413ae6c403f2a601c03f0000017ce00971f05515372d55d58c35203f0000014804ab7f101f, 0x4934595317f52545906652d904600000171f05503b15372d0075572a609173c6f50064844803390e146d10b3521fd6e44b804662f23f49330a1a403e2bd45b5310c82055e10cc21e4ff03e00000172d48448033903a80d03e65249320542e7f5, 0x3401371f0e105546d03b03f0570073394843c80400090430663d216f46a73c55709115379677877772f4284b94ba2a672d49c01b38a3963e607f03e7277593be04603a80d2e66522bd2aa5dd19831803a0000013be6e462f19a80e2bd30a2e6, 0x40121c0500007d41c168104d00000364412024a04700038f37669e0460004617bf0400000010e146d03e3c072f7dc3d203e00000105500700642f5570911537962a672d3e678853e42800916f04303e00000300102300668b7bc10b02942f480, 0x6bd3e575904603d26720e0ee64143d03d0000010036eb0076f572f04077642f4b97754ba38a46d7f33c848448033904764437b62f69a03d03d0006eb6f502942f7e080d20804d2447740d04744ff0845b303d05028448a03d000433050050000, 0x702968b18113720f0764ff00f1352830e024425c80d56f4dd7bd7e204661b5882785e01b20f63185bc00f0003f56420460000030010076f53c800648448033910b42f3c072f0407f38133542a616f8047bb51501742800949c78801b6eb72d, 0xf0000030010076f53c800668b7bc10b42f48003e03d46a5570911537965362a64873e653e0097ce16f7bb4284b94ba49c78801b3966eb72d6bd27571300f0127df2444350ee22c0465cf1b200f00021468304600000172d6eb72f484480339, 0x42801203e4730460e105573403e0000016f504672d46b27578077e1b90460000016f53e52f10463ee3c37917523f01eb7013d431078600904600079076e3cb3f01eb6f37803d40460004a87997983ee03e00055f76001200000f47303b46a03d, 0x55779603e0577200185363d22a60533e603e00000146a4737961530910300083ae3bf6e672d0790553e601805303e00000103a02300603401300700f0303ae00d3bf03e0263ab5570917967ce2a60093e653e00f0000010033c835400742f065, 0x7df05020863d43d18e7bd0510004301d005000000364424a43531f64128704d0001372674ff0470000010570186f501718207981349f0170000010570180536e872042f48001710f2ce4713454830120d34280463891cb01700000146a091473, 0xd505a0007997983ee0560000010030570187203d27768132a67753d453e01e3e40064807bb42f3980154284b94ba49c78801201b38a6eb72d7400476bd19b04d1b838f37605105263d24a43531f1ec28704d0000c820518e53265943d052000, 0x72d0566eb0064807bb0186f523a6e868b05205a05b36b10905c0520006eb02905c43543d5d65ad55105c0006eb0291ec6700d55510e562d24405c0000291c90d81431ec23743505b0000013e405701800642f42849c01b6bd63d2444350ee1ec, 0x3e472d0566eb00642f1ad7df55f74905a42864449c01b0470520006eb0577203d277577601e46d0064807bb6e842f3760521ad7df55f74905a4b94ba05138a05100007336b4184195d60a908a60150b05a00000137638f1b83e40577203d201e, 0x10577203d277577681301e46d3e40064807bb8040186e868b7bc10b6eb72d3e57280560510520470737c05614184190a905b08a4bb3d710943505a0470006e474247205b0003e400642f42849c01b6bd0476442444350ee6410d5047000, 0x7423d02447280523ba0ba79200e0000037c03e44803be3b90817447900ba0522832670564eb42b0111ba0fb00e00e0000294800e02675ad47c77425e53f2fe0d911f0560000e56360d56011ec47c1410520007033e57283ba3be7927423ee051, 0x1105a0ba05605200e0000036366010230e50d50834182a602968b05247c2a343d14109c2b86e916502a0814bd0520007907423b905a0007927443ba0110004a00834800237bb8046e87c05613e40512a67203d246d6f502918b20300e6e46e9, 0x1c11d04601700000135479011d3f07801443ec04601100000101302303a00f03e00668b7bc10b42f4800340577206e80180173d28047bb3e446d01e8137767752a63d453e04d4a00476ba7b30040517884184194280a97c036b5616d600e1b5, 0xe0300083ae00d3bf6e60790115d13ab4280120170e105573400e0000016e60180a705372d46b2751b90170000016e60793540117927993cc47375f1443ec0460110000016e60790110173ee3e672d77f05546b0110000036e60790091671a3, 0xc00f0130110166e805800d1e101a0170000030013ce3c80682c701600000100e00c4a40132733f002d79171572d3a10393dd75475276e3c20110000030014807056f78263980083593c814710501672f00f00000101302300642f03a00f03e, 0x3ac04100c10818f4753394843c002c2fc0657dd4284b94ba0e101239203303502f75201100000e3ac00a01300215215f6f204136f01a02812501100e00000300e00a68b7bc00c1bc4a43ac01300f01711e7db6c405807f01601300000e00a4a4, 0x6f200215f15236f02800e0234a400a1bc6777a027342f48000c3ac0e20116fd0820130390e17347dd01234548342813c7b80110000013ac6fd6746a447201300000102315f1524a40e26f200236f02800e00a1bc6774a07a070527342f480, 0x300215215f6f202336f3ac00a4a41bc00c02804168b0292737bc01111e71f01f0576ef3c02fc0382f080e23f5511548121d18167fc5337670dc0020000010233ac04100c4a400a6f215f15200201171f01f0396ef72d57c3b01337433a8011, 0x4377e0093d475e7801fd01100000300171f0e146d03b0557db00200610b00e3ac4a46c42c66ef2df77877703676c00c1470286772090110000036c42c672f05800602948008835504e70502217d39835934c2990f102a39a5be21000c000001, 0x4a03b70133d201e81353677572d2a60473e43103e50130007030790a62ce01300000100200600e0113bb1253bf70301800705701100000100200610b42f00e71f7db0e103b46d01103403f0280570076f57034a007a6775533a410c42877816f, 0x2830cb0e554922c01a0003f24301fc01700000100810b42f4800073394847034a055342837f06b0160000030016e600610b42f0130073c87034a00fa3b755303d74974a42846a53616f4737c255746b74e7800130000016e60577200187033f1, 0x86c40167030181070e10553a47780ed20901300000300100601623a0083ae3546c44804ab7f168b7bc10b42f0174a01660fa0795530184184194280a609f37136b01d3974be09401a44040e7e206b2440f20ee0610160000294e94bc1e51b6, 0x1c00067713e01a0000030010134a401100200668b7bc10b02942f00e6c43bd62e8267460ef0ce12f2736773b501240e48427f2ec7a042852b7dd5857740e134333301601700048501601600040566901600000300101100200e0346eb6e6013, 0x1530e146d00608801f7dc05772f3c601700000300101100200610b02942f48000e0133ac4a40177fe6e86ef74674a00701a3983593c834c7647634a714710576272f5fe8143554284b94ba6a16bd38038f01c20616c5c724401300016b58143d, 0x75115d6a01b638538f01f01d0f214f7670e452b5bb29922c01c0020000032c601d2f413744002214b55401d0003f564c0220000032c602950115e0cb01c01d2f422c5511dc5c501f0000582f453962e0c801d00021468f01c0000014a771f03b, 0x5357e20130000010026f618f7183ac29f12200e72f0110000010026f618f3d26c33d900e00000300100e00200648068b02910b7bc01101371f0e105503b46d72d71e1534a70176eb7477483ac4a401a2c68263983593c834c8047bb0153e46fd, 0x10030026f600918f7183ac0303ae7857861677030084a04804ab6c46f523a0296e70733714184195a50b40134ff0ee22655110043d0710155b30941d105019f4c50130004055260150000010027183ac0307f16f618f3ae6fb2830e0244, 0x918f7183ac0303ae7867850153681676fb01a6362830e053568c44001a00000300142f0027180133686f600918f3ac0303ae7857866c40291676f56fb5511005ad0170e007118e0f258b01a0004850170170004056600170004b94ba392015, 0x7183ac6f61676f518800972000e78578657c7263d07286e768b2ce6d555f6e86fb01a07101c14f7672650e44485322a001c00058a58b0c801c00000142f0026f61677183ac05d0150734184195a50b40ee01a00001301a01300000142f0026f6, 0xcb6fb20568b18f0090306c43ae78678558b04b07105d01c0000010026f618f01372000e01c2830e001d5350130000010026fb0c87181886f600978578657c68b3ac1676f56e72ce7266d53d00e472876717514f0e623724701d000001013002]
private def c_0_10 : List Nat := [0x1677036f518f2830e001f5d91df01f00000168b6f618f6e728324442057313501f0000034805bd5d935901d00000101c6e80027183ac6f61676f523a0290cb6fb20568b00978678558b04b07105d01c0000010030027183ac6f61676f523a029, 0x4670720130000010026f618f7183ac01329f00e72000e0000010030027183ac6f61676f523a0290130cb6fb27f15e20568b48018f0091886e778678501c57c28322a0e001d1ba1dc42004b13565b0453590307f101f0130000010027183ac6f6, 0x7857862ce6d555f0136c34801641676f52c02050371965592647033c84a015a1c72f918f2f515e18857c73731c7542830e05d91dc01c1507d30e626526a7674591552d359701c0000295cf20357b05422601c000235013013000430013013000, 0x265577a27160137541fd6c37393c87057034a06f52c048016418f2050372f52f91961c75595cf15a26401c01a07143d2a057759773a4481502d96a71a55b001c0000010030027197187b26fb00e6e368b3ac72f0265577a27166e76f6009011, 0x6c36fb00e3c80117052c048016418800978578657c70318f14a1507d31a52651e32bd0cc42e01a4930705ea58d19a25f25572d3042fd01d0000010030026f61677183ac18800901178578657c73731c6e72ce55f7197b268b6d56fb00e6e372f, 0x7197b272f7370263c631c5577397167a20136c301c01d01f0c82550cc01a07122c58d01615a4270fd5886c020303c5bf40801c00000168b01302942f0371961c75595cf01604f20348a57327e01f0000030010027183ac6f61676f531c7543d0, 0x6fb00e3c80117056f600978678518f4801640c80cc01a25542f7183ac1676f53450400f322c5ba01512a0d237b65801d0000030010026e768b6f60090117857862ce6d555f6fb00e3c87057183ac1677034a06e36f52c048016402918857c18f, 0xfc0220fd4184195a51df4400b40a54eb2265a907d2d62605760230000830a44c002200000100301c0026f60090117857862ce6fb00e3c87057183ac1677034a048016418f6e70c82550cc01a07158d01d46d6c315a2e40fd01f000001003002, 0x78618f6e70f711169d4400cc5ba01a22c02c00023502802800043002802800046702802800055746a16d1f70b94c102800000300101c0027183ac6f61677036fb00e3c84a06e70090117857862ce3b768b6d555f7056f52c018f46d6c32e4413, 0x1c7f36e768b6f60090117857862ce6d555f3c87183ac1676f52c048016402942f70301f0233450400f34834280890ad0280261e76eb02c06f29150b44020371a01f0000010030026fb00e3c80117057183ac6f61676f52c048016468b009785, 0x18f1673ac0cc4ff2265511005b402d0000030010026fb00e01c7f36e768b6f60090117857862ce6d555f3c87183ac1676f52c048016402942f7033450400f34834280890ad02802c02606f2911e750b4406eb20371a02c0000030010026fb00e, 0x30010027183ac6f61677036f501f14a0090117857862ce6fb00e3c87052c048016468b42f18f6e702c46d6c30fc42837f0a502d1df56b04b07101a65922a01f0000030010026f60090117854197864180b47185a56fb00e3c8705480164029, 0xfc0ad02846d0261e705f6eb72d71c3e531c74f0cb01f25c24450b01f0000010030026fb00e3c80117057183ac6f61676f52c000978578618f01a48f07157701f00000101c0026f60090117857862ce6fb6e701f0c801d02d46d6c30fc01d000, 0x3b768b6d555f6f52c002942f18f01f4184194285a50b437f0f30a546d0232e441314a0220cf4085514d407d0711835d901d0000030010026fb01d20500e01c7f36e768b6f60090117857862ce6d555f3c802971818857c3ac1677036f518f089, 0x12a43d22655137b01f01f0005bf66f1ad01f0000010027183ac01c0306f61676f500e2c04801646fb6e737f51701d00000100e0026fb01c01d6c348701c0000010030026fb01d15e20501c7183ac6f616770300e3c84a06e70090117857862ce, 0x2f52f91961c702337b44002c0165e915e1ad7df1d10505d95d643d55167001600000333e3436a002c00060c69e22a02300000100342f0026f600901178678501d0157183683ac01c0306fb00e3c870548016402918f1670c82052550cc01a636, 0x2310936e48f02802d01a13630026701921031f01c00023502d02d00043002d02d00046702d02d00016d1f70b94c102d0000010030026c342f6f600901178678501d0157183684803ac01c0304ab6e73bf6fb00e3c81676f52c016402918f037, 0x26fb01c44037b42f6f600901178678501d01500e3c870548016418f01a1360cc15e01a0000010030027183ac6f61677036e76fb00e3c84a001f0160fa01c42f01d42808e0090117867850154800304ab7f17056e36f52c016468b18f3aa69a, 0xe0646fb3f937f18f0e048f84d0114030872ec04c01501600060e6a02300150000010030026f60090117857867183ac16770318f6fb6e742f02900e3c84a070501d36801501f0160fa01c37b01a0e063612a55110023021066300e000001003, 0x10030026f618f0e048f7183ac1677034a000e00b0df3f984d0090117857866f56fb71937f06444023a01601a18e22b19e2ec03234e04c6be2c143c43b12d1680af0204ae4bc4be1480160007e525701a0000010030027183ac6f61676f5, 0x22c02c1e55ba02800043d1cc5b702800000100e28d0026f60090117857864b24b335001f00000100e00b0110027183ac6f61676f523a08702501d0000010030027183ac6f61677034a000e00b84d0116f56fb01a18e22b2ec03269e34e04c01c, 0x300e84d0026f600901178578618f1676fb71848f0e001601c60c2ec01504c01d01f2c11640b60280160000030010026f618f0e048f01601c60c00e84d6fb2ec01504c01d6e732240e0110310097857867183ac1677030286eb06a1e7026729, 0x27183ac6f61677034a000e00b0df3f984d0090117857866f518f6fb6e771949238365922e04c01f22b0c22c118343c43b0b612d1680aa0af0204ae0284431cc2ce0898064bb02c00000100e0df84d0027183ac6e769108980638c028000001, 0x7866fb71969e6be4402c143c43b12d1680af0204ae4be02c14802f00041754c02c00000100301600e0026f600901178578618f16771802c02f0bf01528301500000100e84d0110027183ac6f61677036f522e04c22b01a40301d02f000001003, 0x4e40230000010030027183ac6f61677034a000e00b3f96f518f6fb01519e2ec03202f38302369e01c22e0150000010027183ac6f61677034a000e84d0116f502f22e04c40334e01a02f0000010027183ac6f61676f523a00e00b0df009011785, 0x7194926e33834e365940e0c822e01f2c143c43b12d1680aa54f4cf2264c907802f4432dd2ce0c339b0300000010027183ac6f61677034a000e0df84d0090117857866e76916eb06a0898061e70260e802f02f00006d4da02f00000319e019032, 0xe00b0df0026f60090117857861677183ac71943c43b12d1680aa54f14817803500023003318461a0340007e50330330004372120330000010027183ac6f616770300e84d01100978578602e18f2194f50c16f509600b4a00230df3f96fb6e7, 0x7bd5fb2c143c43b12d16854f2261784ae14857203400000100300e00b0027183ac6f61677034a018f21900901178578602e02370528d84d6f56fb7194f50960c103023a4f440e0c808722e0340352c13951152ae2261784ae148572030000001, 0x2264ae1aa57246c0db03000000100301600e0026f60090117857867183ac1677036f518f6fb01521902e0301831dc0344924e30cc09634e01500000100e00b0027183ac6f61677034a00230df0090117857866f56fb71923a4f409602534e22e, 0xe00b0df0090117857866f518f6fb71919e1831dc02a0302c116443c43b0b623a12d16854f2264ae57202e1484f45660250300000010030026f618f02a18319e6fb0153330160117057183ac1677034a000e00b28d71939501f1152ae65b6df, 0x84d0350190235bd04c0350000030010027183ac6f61676f523a0306fb01533318e7034a000e84d0110344f50960c14f408740e22e0356002c103500000100e84d0026f600901178578602e04c6a00340000030010150027183ac6f61677034a0, 0x3ac69174900801600000100300e0110026f618f6fb01601533303003416401f60065b2190196b10150000010030026fb01533318e00e0116f618f0352192834032ec01d0340340000010030300026fb0153330167183ac6f61677034a000e00b, 0x100300e0df28d0027183ac6f61677c37034716c346d80c6e701639b84d4b60890307b43f13483f96eb06a7290342c91f62ad0350001881be84d6e27426a77443ba79126e0b908b03400046744a0300000010027181886f600901178578657c, 0x38c5c80c603900034b33e65a0380003ec6f570349f81902672015b2ce4a03b749d7054a728a0370590097186e91443b052d7440380370003e657c11d1887180380007867856eb0596e93b92777907441a30370004a70260ab059144718026000, 0x1922b340f09a5090c818e4ef5bb1cf0390003ec70308f15b2ce49f4a03b749d70528a6f50e048f0d522c43d81902672003703919e18322b0370003f938981970349f4a03b784d08928a28d4230df1f64aa0387b428f6d57187193953420204ae, 0x1d972061d37a49019115e0390390005cd5ca1d90390003ec49f7057031e70373a50370003ec70349f1e72c90376f54a728a15b0260390370003f972038949084d2ce08939b28d0df1f64aa0387b428f71818857c7263d07282a744717a26f1fe, 0x1914964e00a203d0004cd4c680603c00084d0b926e83200a6f570328d4230df03209650903a4cd6d580643c43b16812d54f2314ae03a00028d4230e812b0ff1784cb22180603a0004a70c844040e29149d1dc78578600a28d4237ce0262c9037, 0x7d51153950ea2c154f43c43b16803a00084d0b926e00a70349f4a06f54a703c0da4e515e08f03d03c00084d0b926e00a49f7050097857867034a028d4230df4f503d03c0e812b0ff17843c43b54f16803d00029128d4233f984d72061d490389, 0x30d43f4027036e73bb58e12278578649f49d2510043bf28d4230c840e1dc4402910390a503a46a6e32c90371d972061d4901915cd03700000a62949f7056f60097857867034a06f56e73bb58e83249d25100484d08d3bf28d0df03a4f504c03c, 0xa503a46a6e32c91f672049038929b0385fb6003330380000066f600a6296f54a700984630d43f4027036e73bb58e1220a503a03a0003f937f0645090390007857861881be7ce0267263cb3d051b7283ba0260000066f600900a6296f54a7846, 0x3bb58e1881be8327b273754031c7547393d009b81873e27617a26f37363a03d00084d0b926e25108d1030ff4cd03c00028d42323a50902503a0000066e73bf84d08d25100a6296f54a70390376f600984630d43f4027033bb58e12249f49d3f9, 0x4f509603900000a0066296f54a76f600984630d43f40270349f4a06e73bb58e83249d25100484d08d3bf28d0df03903827f2ec03a6e326e0b903c43c43b7b412d3390d703d0aa8064cd4cb0e80380006e73bf84d08d25100a6296f54a7039703, 0x58f0400008320df43c43b12d28d7b44a720518e3f93830e80d702c7b26c054015a3080410003f949038934565a0400001a735803f00069e3856584273432286000d703e0003f91b61e569e37f7206be4903455ba03d00084d21948f5bb04c4e3, 0xa28d42358022654f21917e0af0320204be0400004a720518e0066f600984630d43f40200a1223f97bd22c03e37f7205fb29b2c103f46a04026e03e0008320df43c43b12d28d7b44a74233f94cd11a0da0407200e804102c0aa4ae2e32ec, 0x12278578649f4a025100428d4230df0400412264ae5722e356f6d543c43b16804000072d00662900a70349f4a06f503801a0374a718e2050cc0406e73bb58e8323bf6f628d2212c10ff03c0f939546a6e376c1151f07201e570f490413507041, 0x4027036e73bb58e12249f4a083249d25100484d08d3bf28d4230df03818e20501a0cc03922b2e32f92ec03234e04c0b203d03e6d580643c43b04012d03800072d03700a0066296f54a703818e2050cc70301a6f600984630d43f4026e73bb58e, 0x5bb0260000066f600978600a6297036f56e73bb58e1881be25184d08d3bf28d4233f972023a7264ef4903893d006402509a72840f2761bf18727c61d1592e017a4032a725c4e060b64502b02b00072d0370066f600a6296f54a700984630d43f, 0x1e70260003ed3b570872f3d202b00000a72d0066296f54a76f600984630d43f40270349f4a06e73bb58e83249d0043bf28d0df1227867850370260381ba19e1831e91d239a02b2b56e303c43c43b7b416812d03f33954f0cc7d522b2de48f33e, 0x4134b64c002b00042f7e64746e76ba68b7b34803bf7206e800460106f4a42dc41b8194025a940440e27f5915ca20380d56f4082640174c00f007748a4f702502b00000a72d0066296f54a76f60098467036e73bf49f30d43f40202602b786785, 0x2055ba31122701703748a27a03800046d42f7e647448006f4a76e73bf6e823a02b17b20618e5ba0493112274e201748a02527a03702b00048503703700040b6a80370006e70042400893bf4526f63b306f46d68b7b36ba02b6f57033bb58e813, 0x626f63d914126725202203a30040302b00028d4236bf2de2660220006f66e73b36f57033bb58e8134a73bf00446d06f60180c48068b7b36ba41355c3d902b2c03397c37054a02600385a902102207d0894b64c002100042f7e647448006f0c8, 0x307b435554006283243b43c12d6f60093d97867851684230af4ae19054f6bf2832e80314030c81bf32540f2f31e227b1fe0380000df28d84d72d0066e708d00a6297036f53bb58e02681300402125146d4b60307b47693bf0343554a73c0540, 0x78516812d0620343c035523a7263cb3d07283ba51b02b50a0b203821930054f0224ae1d94f406402509a3721f540f1ab1921fe00400072d00600a6297036f56e73bb58e1881be3bf0267694a784d08d2510343c07260df28d81300402146d4b6, 0x901178578657c3ac1677036f518f0153f17c34716c30350087207263e33cb0043c374278f3ef00400072d00600a28d4230df84d6e76f66293bf08d0042510097036f53bb4a758e8321881be02646d7698130214b65400303d943c43b7b4786, 0x12d1680aa0af0264ae46c32527a02600046711b02600000100e0026f60090117857861677180bf0b601f2c10220000010031ba00e3f93860027183ac6f616770306c00901178578618f21902e4f502100043a37d01500000100e0027181886f6, 0x27183ac6f61677036f518f6fb00438601502102228301c60c2ec22b2300262c101f6b10040000030010027183ac6f616770300e3f90043864a001102118f0222836fb6f501501c60c2ec22b27140e0311ba00b28d0df00978578671943c43b, 0x34e4f518301d0000010026f618f0041b602248f6fb18e7bd03100000100e0027181886f600901178578657c6e76d514274902b0000010030026f618f0041b602248f00e7183ac1677032300331835bd0260000c482601c00000100300e3f9011, 0x901178578602e48f3f97036f56fb7050c25df10617834e5720960874fb4926e33830784e302f1dc36c2dd6007e233332343565503300000100300e0026f600901178578618f0041b602202e48f7183ac1677036f56fb40e27f01d4e33c8096, 0x57b57214823a6e302f0780380001a62490340000010027183ac01f6f616718f0041b600e28d71939511502202100b6e701d03301603539b2dd0c303300000100301d01f02600e00b0027183ac6f616718f0041b628d7193951154ae226022021, 0x1677183ac6e77193957b401f1152264ae02660702b1060310330380342dd56f01f00000100e0026e76f603303400b7183ac01f16718f0041b628d7193951154ae0220212260266070df7b43f984d0117036f56fb6918260350896d51064a038c, 0x74901624f4a023a1480260000010026f618f0041b60222dd36c16700e7183ac7190df2c143c43b12d00901178578616854f02e48f00b6f56fb7e20c327f4e35bb02516423a02b0000010026f618f00e6fb01101c0041b602202100b28d0df3f9, 0x16854f4ae22618857c7036f56fb6e702622e01d57e0c339b24a74901657224f4a023a14801d00000100e00b0026f616718f0041b67183ac7190df01f2c143c43b12d00901178578616854f4ae22618857c7036f56fb6e702657202b03439b57e, 0x6f600901178578618f0041b602202e48f00b7183ac1677036f56fb6e736c2dd01d2070c801a18e0314e30cc32209606434e69a7c302523a01a0000030010026f618f0041b60222dd00e00b1677183ac7190df01f2c143c43b12d009011785786, 0x6e302f07801a0000010027183ac01a69100e00b6f616718f0041b67190df01f2c143c43b12d00901178578616854f4ae2266e739b7036eb3bb2310220210354a080656f19128d5df1aa46c27e6f56fb2070c818e0315b732201d00000100e002, 0x2101a19e0190234e44a00967c30160354f439b36c2dd7e20040000010026f618f0041b602202100e00b0df0090117857867183ac1677036f56fb6e771901f2c143c43b16812d54f2264ae01a6916eb03539b3bb4a023102880601d57b14823a, 0xa0e100601804201f0000010180180000032ec01d00001101684301a0000114040160000024020110000030042e200e0000028190040000020040020000030017186e76f66fb3ac00916718f6f570301178678500e00b0041b602248f02e, 0x330000030046c403100001a4b101f0210091670223f90190250260285c845a22602b02e02f00000200100304402e00000400336e02b0000023130280000027e902600000319e02500000301901900000158e0230000024ec0220000016f6021, 0x5803d00000400345603c00003455f03a0000346d503900000339802f00001a4b184d00a01f02100916718f84602270384502381302f01c0310333d903503854001c00003408903800003439b0350000340048400340000024290340000016e7, 0x443504700002f02900e0190250435330440460440000021a904600002f00e01902504453302b22604560404400000218d04500021467b04400004004140856f0430000022790410000021ff0400000340fc03f00000400317103e000004, 0x81377677502320904404704904b04c04d04e0320a448a04f22604504a0504ee05100d00001617b0510000015a905000000204a04a00068b03903a0291540c504f00001609404e00023851904d00000424404c00000462f04b00000300424a049, 0x1201200000171f05200001c02948001d01902500d03203c03718e04f05021d00d00000333304f00000103703700000231903c0000022da03200001a4b102118f00984684516702201c68b03303903a02f42f01d00d03c03d03e42803803f01b, 0x1c42f68b02f00d0e110b7bc05201203a03942804370515405603115f05936f00d00005881e05900000242a0580000040560560003b53ae78405600002948003203c58f0f20530546a244004b5b40430430000027a40540000160cb053000034, 0x8453ac03e3397126ef42804405a03f01b04704904b04c7a001e71e01404d04e16e0512055b701b00003405a05a00023505a05a00043005a05a0004670a805a00068b0e110b7bc05211e01c71e03101e0590560000346b001c00001a4b101d00e, 0x1b00001a4b100d01b00a01f6e66f501d00d00000162901d00000d01a4b101b01d0e13ad0186f501b00048001b03c03202901d01902503718e04f05021d01d00002f68b42f48000d01a4b170505603302103a03900916718f3b58460226f503d, 0x32c605e00000239e05d0000032f905c00004d68b03903a04405b74c2e44133e355c05b00000174d05b0000011c605a00000152f05600000249e04e00004404c00a0066e66f501d04d00005866404c0000014a704400000176301e000001764, 0x2900640640007d748506406400040b16106400000334306300000400332306200000223b0610000110013e90600000023a505f00068b03903a15417c05e05e00000205e05e00043105e05e00084e17705e00000204804800005d05e05d000, 0x7106100000d04404c03305b05d72f72005c0211676f500984604d68b03903a01b01e02f08204e02948000e01955c4130d02645cf04704805e03203c05f56f66346a06006113706206371661e5ee1623320640480000010640640007d6064064, 0xd0440211676f504c00984604d68b03303903a02948000e03c05f5b346a0602997167a25b95a133216206406000000d0333bf05b04404c0481e504d2e404a05d72f02100984601b01e02f08268b01902515a26454e11e05f0603eb7867855d9, 0x4c3bf06146d05d72f7787770630653eb0680610007977960660680000014760660000040880650007867853d40630000333bf00d04d68b03903a02f02904404c01902505b05c05d72072f04806f04a2e406158804704b060154533408061000, 0x2f3eb7050697780132a505c04c01902572004806f04a1e50245d976706b06c06058804b0190007a316006c00000443d06b00000202702700068b03903a0380bc06a00000234d06900000d04d02f04404c05f3e470506500002100903300d044, 0x1676f501e01b05606171e3a13ac00904d68b03303903a02f42f48006546a0687167a23eb70503c0697780132a506a42802773901927702401300000254d02400000d04404d03303a06546a68b0687a20397160211676f501e01b05606171e3a1, 0x34742802504802d05b03102701300002703c02700004d04482c03f3472a502502d04804a0000038250480000584a302d00000382702500046d77805d02400004d68b03903a42f48004404c7167a21c903103c02742803802d01900000d044021, 0x50e04a00000200406704800000110702d0000010070070000044ab0270000012c702500000114701900000101001000000d01b01e04d02f08242f48004404c03302104e0091676f50563ac71205a06171e3a101379206679801906802482c04a, 0x6e66f53bf00702d1ae1eb04a0667433be5dd2bd30a1a54937d37f514059000d00000d04401304d02f01004c0257053ad6f502d05d0076e61ae1eb01b01e08210b42f01906572f0484285531673bf18548003c03268b7bc8093413b145f4d61f4, 0x4b100e01905f72f02705504471e17903c03268b7bc7770241eb10b3be5dd2bd30a1a54937d37f514059001000000100400800800001143f00e00000e00d01b01e04404c04d48068b02f01310b7bc01001902505d06570572f03203c1853ad027, 0x3400400c00c0000330520e146d0590244b100e02505d77706300900668b7bc05504471e1eb10b42f48001901e01b03b03203c05f3ad72f6f50080480824285530107430668093413b145f4d61f450e0080000330520e146d05900648005d, 0x6b66300e7055337bb00f5b501000000302a00f00000335900e0000030042a200c00000668b7bc01c03115215f05936f0080000520330e105503b46d4b105905d00e0060247770440190251eb71e00803103d7056ef00f0077c300c03676c006, 0x1d02100902218f3bf68b03903a02948015440833f00c06b66300e7055337bb00f5b500f00000221b01300000d01022604510b0210091670226ad56501101000000323001100000668b03903a02948000802100916718f02203115440833f00c, 0x70302300f00000d00601300f04510b02100916718f02203156504905e0e96e670302301400000600d68b81a3bf02101d6ef00901402270300f0130e905e11e04904556500f00000600d81a01d02100902200f2260455656ad01100f00000681a, 0x3d04401a03e4b184542881303f00800000d01000f3ac01304510b02100916718f0226f503d5650442c001405001300000325501400000668b01400f7bc01c03115215f05936f00f00000601400f68b03903a02100916718f0220311540e96e6, 0xf04700c04402304f0195dc7e201900000300401901900036e36c6900190000016fc01300000600d00803248003c0211670090226ad06203a6f57030440050375dc40e01000000480d00f00000642f01000f3ac01300802100916718f8466f5, 0x1b628339a5c737c0170000161dd02400001628001e00001620601d00000101701700000600d01000803248003c0211670090226ad06203a04f0645dc40e01c00000d0060103ac02118f03a00803248003c1670090226ad0620115650405b306b, 0x2957305310d5c20a502400002401e5c55730a510d01e00001619401e00001633401d00000600d48000803203c0211670090226ad00e0103ac01301c01b08201971218f03a0620115650405b306b00c02942f0640175dc01d01e1160244955c5, 0x4a548a30a1a42bd45b76722401e0242815c21b639a58137c00c00000d00668b03902118f00803216700902248003c6ad01156504003a0625b300c04700f06b0103ac01300e01c01b08201701d42f7123354a548a4931a476730a2bd45b22401e, 0x2dd01000000431e00e00000200e00200043143300e00e00023580500e00001800705700700000600d48000803c03268b03903a42f02100916718f0226ad01106200e5650405b300c04700f06b0103ac01371201901c01b08201733501d812493, 0x3ad4280480280076f570304404200205144040e60504305404000f01000500e69902b00200000300440a00e00000600d00800c3ad42f0124280480070426f568b7bc48003c03203903a0295460530f25dc00204b06200e56f6a9010002000004, 0x900f00c02201000000e16700f00000e00900900000c02100e00000800201f00c0000074b100800000501a00700000204d00500000d48000803203c00222610b0210091670226ad56501100200000600d48000803c03268b03942f00c0127bc, 0x18f00e00001301001200c02301500000200b00b00001001101201300c01700500d0022260450465df02b00301502e62d02601456701400000338600300000200603501700000f00a70301300000f00a6f501200000200a00a0000023f9011000, 0x43c00700000600743b0180000020df00700000900601701900701800801a00600003403001a0000070180084b601800001800603801900000284d01800000700200880c00900001500781300700000900700884500700000900e84600900000e, 0x901500304102019000400a20727f61b00200000132500a00003400440700400000700601300f00a00e01000c00200d0112310164a07c300303d5df02800300001614801600000102c01500001801500701912d007000015832019000006007, 0x300400c00700200600100100000156600100000400300300000801400b01700a00200904102019000461b00400000200540e00200000205100a00000700600800b01400c012002005017]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5 ++ c_0_6 ++ c_0_7 ++ c_0_8 ++ c_0_9 ++ c_0_10
set_option maxRecDepth 400000 in
private theorem chk_0 : checkSymLeaf 480904 1624864 autsM_0 autsA_0 autsB_0 specs_0 [] 12 12 4095 63 5573 96 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1624864 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
