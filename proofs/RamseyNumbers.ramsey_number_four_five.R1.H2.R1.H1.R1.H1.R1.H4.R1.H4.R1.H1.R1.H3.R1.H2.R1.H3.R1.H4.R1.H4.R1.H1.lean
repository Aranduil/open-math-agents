import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 850592) = true := by decide
private def ptags_0 : List Nat := [0x630630004b0630001b0630007904b, 0x6c0630003c063000650630004d063, 0xc01b28b0c01728b0c00f28b00078063, 0x496710005d4710004d471000494710, 0x4d871000498710005d6710004d6710, 0x4dc7100049c7100049a710005d8710, 0x4e0710004a07100049e710005dc710, 0x5a471000564710005e2710005e0710, 0x5e871000568710005a671000526710, 0x5d4810004d481000494810005ea710, 0x4d881000498810004d681000496810, 0x4dc8100049c810005da810005d8810, 0x4e0810004a0810004de8100049e810, 0x564810005e2810005e0810005a0810, 0x568810005a681000526810005a4810, 0x4d491000494910005ea810005e8810, 0x5d8910004d8910004d6910005d4910, 0x5dc910004dc910005da910004da910, 0x564910005e2910004e0910004de910, 0x568910005a691000526910005a4910, 0x4daa100049aa10005ea910005e8910, 0x5a6a10004dea100049ea10005daa10, 0x5a4b10004e0b10004dcb100049cb10, 0x4e0c10004a0c10005dec10005a6b10, 0x59cd10005a6c10005a4c10005e0c10, 0x5dee10005a6d10005a4d10005dcd10, 0x5a6f10005a4f10005a6e10005a4e10, 0x5a9310005ab210005a7010005a5010, 0x456618004d461800454618005eb410, 0x59861800558618004d861800458618, 0x4dc6180045c618004da6180045a618, 0x4606180059e6180045e6180059c618, 0x5a461800564618005e2618004e0618, 0x5a861800568618005a661800526618, 0x454818005ea618005aa618005e8618, 0x4588180045681800554818004d4818, 0x45c8180045a81800558818004d8818, 0x5e2818004608180045e818004dc818, 0x5a681800526818005a481800564818, 0x5ea818005aa818005a881800568818, 0x45691800554918004d491800454918, 0x558918004d891800458918004d6918, 0x4dc9180045c918004da9180045a918, 0x55e918004de9180045e9180055c918, 0x564918005e2918004e091800460918, 0x568918005a691800526918005a4918, 0x5ea918005aa918005e8918005a8918, 0x5aaa18005a6a180045ea180045aa18, 0x4e0b1800460b180055cb180045cb18, 0x45ec18005aab18005a6b1800560b18, 0x5a6c18004e0c1800460c180055ec18, 0x460d18004dcd180045cd18005aac18, 0x5aae18005a6e180045ee18005a6d18, 0x5a9318005ab218005a7018005a6f18, 0x49452000454520005eb418005ab418, 0x458520005165200045652000514520, 0x49a5200045a5200051852000498520, 0x4605200049e5200045c5200051a520, 0x5a6520005a452000564520005e2520, 0x494720005aa520005a852000568520, 0x5d87200049872000496720005d4720, 0x49e7200049c720005da7200049a720, 0x5a472000564720005e2720004a0720, 0x5a872000568720005a672000526720, 0x454920005ea720005aa720005e8720, 0x558920004589200055692000456920, 0x4609200045e9200045c9200045a920, 0x5a492000564920005e292000560920, 0x5a892000568920005a692000526920, 0x45aa20005ea920005aa920005e8920, 0x51ea200045ea200051aa200049aa20, 0x5e8a2000568a2000564a20005e2a20, 0x5e2b2000460b200049cb200045cb20, 0x45ec20005e8b2000568b2000564b20, 0x5e2c20004a0c2000460c20005dec20, 0x45cd20005e8c2000568c2000564c20, 0x5e2d20004a0d2000460d200049cd20, 0x564e20005e2e200045ee20005e8d20, 0x564f20005e2f20005e8e2000568e20, 0x5ab420005a9320005ab220005e3020, 0x5146280049462800454628005eb420, 0x498628004586280051662800456628, 0x45c6280049a6280045a62800518628, 0x4606280049e6280045e6280051c628, 0x5a462800564628005e2628004a0628, 0x5a862800568628005a662800526628, 0x49482800454828005ea628005aa628, 0x458828005968280045682800594828, 0x45a828005988280051882800498828, 0x4608280049c8280045c8280049a828, 0x526828005a482800564828005e2828, 0x5e8828005a882800568828005a6828, 0x49aa280045aa28005ea828005aa828, 0x45cb28005a8a28005a4a280051aa28, 0x5a4b2800460b280051cb280049cb28, 0x45ec28005a8b2800568b2800526b28, 0x5a4c2800520c28004a0c2800460c28, 0x460d280049cd280045cd28005a8c28, 0x5a8e28005a4e280045ee28005a4d28, 0x5a9028005a5028005a8f28005a4f28, 0x5eb428005ab428005a9328005ab228, 0x496730005d4730004d473000494730, 0x4d87300049873000596730004d6730, 0x5da730004da730005d873000598730, 0x4a0730004de730004dc7300049c730, 0x564730005e2730005a0730004e0730, 0x568730005a673000526730005a4730, 0x5ea730005aa730005e8730005a8730, 0x55aa30004daa300049aa300045aa30, 0x4dea300049ea300045ea30005daa30, 0x5a8a3000564a30005e2a30005dea30, 0x59cb300045cb30005eaa30005e8a30, 0x5a8b3000564b30005e2b3000460b30, 0x5dec300059ec300045ec30005eab30, 0x5e2c30004e0c30004a0c3000460c30, 0x5eac30005e8c30005a8c3000564c30, 0x4e0d30004a0d30004dcd300049cd30, 0x5ead30005e8d3000564d30005e2d30, 0x5a8e3000564e30005e2e300045ee30, 0x5e8f3000564f30005e2f30005eae30, 0x5a903000565030005e3030005eaf30, 0x5ab430005a9330005ab230005eb030, 0x59aa38004daa380049aa38005eb430, 0x5a4a38005dea380049ea38005daa38, 0x5dcb38004dcb380049cb38005a6a38, 0x5a6b38005a4b38005a0b38004e0b38, 0x5a0c38004e0c38004a0c380059ec38, 0x49cd38005a6c38005a4c38005e0c38, 0x4dee38005a6d38005a4d38005dcd38, 0x5a6f38005a4f38005a6e38005a4e38, 0x5a9338005ab238005a7038005a5038, 0x49aa400045aa40005eb438005ab438, 0x4dea400049ea40005daa40004daa40, 0x5aaa40005e8a4000526a40005e2a40, 0x51cb40004dcb400045cb40005eaa40, 0x526b40005e2b40004e0b4000460b40, 0x45ec40005eab40005aab40005e8b40, 0x460c40005dec400055ec400051ec40, 0x5e8c4000526c40005e2c40004a0c40, 0x49cd400045cd40005eac40005aac40, 0x4e0d40004a0d400051cd40004dcd40, 0x5ead40005e8d40005e2d40005e0d40, 0x526e40005e2e400055ee400045ee40, 0x5eaf40005e2f40005aae40005e8e40, 0x5ab440005a9340005ab240005e3040, 0x55aa48004daa480045aa48005eb440, 0x5e2a480055ea48004dea48005daa48, 0x460b480045cb48005eaa4800526a48, 0x568b4800526b48005e2b48004e0b48, 0x5e0c48004e0c4800460c480045ec48, 0x568c4800526c4800564c48005e2c48, 0x460d480051cd480045cd48005eac48, 0x568d4800526d48005e2d48004e0d48, 0x5e2e48004dee480045ee48005ead48, 0x5e2f48005eae4800568e4800526e48, 0x527048005e304800526f4800564f48, 0x5ab448005a9348005ab248005eb048, 0x5a4d5000564d50005e2d50005eb448, 0x5a8d5000568d50005a6d5000526d50, 0x5e2f50005ead50005aad50005e8d50, 0x5a6f5000526f50005a4f5000564f50, 0x5aaf50005e8f50005a8f5000568f50, 0x5ab450005a9350005ab250005eaf50, 0x5a4e5800564e58005e2e58005eb450, 0x5a8e5800568e58005a6e5800526e58, 0x5e3058005eae58005aae58005e8e58, 0x5a705800527058005a505800565058, 0x5ab058005e9058005a905800569058, 0x5ab458005a9358005ab258005eb058, 0x5a4f6000564f60005e2f60005eb458, 0x5a8f6000568f60005a6f6000526f60, 0x5e3060005eaf60005aaf60005e8f60, 0x5a706000527060005a506000565060, 0x5ab060005e9060005a906000569060, 0x5ab460005a9360005ab260005eb060, 0x5a4e6800564e68005e2e68005eb460, 0x5a8e6800568e68005a6e6800526e68, 0x5e3068005eae68005aae68005e8e68, 0x5a706800527068005a506800565068, 0x5ab068005e9068005a906800569068, 0x5ab468005a9368005ab268005eb068, 0x5a4f7000564f70005e2f70005eb468, 0x5a8f7000568f70005a6f7000526f70, 0x5ab270005eaf70005aaf70005e8f70, 0x5ab278005eb470005ab470005a9370, 0x5ab280005eb478005ab478005a9378, 0x8906201005eb480005ab480005a9380, 0xa9062010a1062010990620109106201, 0x9146201089462010b9062010b106201, 0xb1462010a9462010a14620109946201, 0xa44620109c46201094462010b946201, 0xbc862010a4862010b4462010ac46201, 0x9188201089882010bd862010bcc6201, 0xb1882010a9882010a18820109988201, 0xbc882010b448201094482010b988201, 0xa44a2010944a2010bd882010bcc8201, 0xbcca2010bc8a2010b44a2010ac4a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbc8c20109c8c2010b44c2010ac4c201, 0xace22010a4a220109ca22010bd8c201, 0xacc83010bc883010a48830109c88301, 0xa1ca301091ca3010bd883010bcc8301, 0xa48a3010b9ca3010b1ca3010a9ca301, 0xbd8a3010bcca3010acca3010bc8a301, 0xbd8e3010acce3010bc8e3010a48e301, 0xbce43010ace23010a4a230109ca2301, 0xaa0c4010a20c40109a0c4010920c401, 0xa48c40109c8c4010ba0c4010b20c401, 0xbd8c4010bccc4010accc4010bc8c401, 0xacd04010bc904010a49040109c90401, 0x8a4e5010bce44010bd904010bcd0401, 0xb24e5010aa4e5010a24e5010924e501, 0xacce5010bc8e5010a48e5010ba4e501, 0xac525010a4525010bd8e5010bcce501, 0xacd25010bc925010a4925010b452501, 0xa4a250109ca25010bd925010bcd2501, 0x925060108a506010bce45010ace2501, 0xb2506010aa506010a25060109a50601, 0xa49060109c906010b4506010ba50601, 0xbd906010bcd06010acd06010bc90601, 0x9c926010b4526010ac526010a452601, 0xbcd26010acd26010bc926010a492601, 0xace26010a4a260109ca26010bd92601, 0xb2507010aa507010a2507010bce4601, 0xbc907010a49070109c907010ba50701, 0xa4527010bd907010bcd07010acd0701, 0xa49270109c927010b4527010ac52701, 0x9ca27010bd927010acd27010bc92701, 0xa4528010bce47010ace27010a4a2701, 0xa49280109c928010b4528010ac52801, 0xbd928010bcd28010acd28010bc92801, 0xbce48010ace28010a4a280109ca2801, 0xbce49010ace29010a4a290109ca2901, 0x6ac8311082883110728831105a88311, 0x628a31105a8a3110838831107308311, 0x730a31107aca3110828a3110728a311, 0xa314311073143110a2d43110838a311, 0xa3583110a3d63110a4143110a394311, 0xa41e3110a41c3110a3da3110a398311, 0x62cc4110828c4110628c41105a8c411, 0xb2d4411083cc4110838c4110730c411, 0xac144110ab944110b3144110ab14411, 0xab984110ab584110b3564110b316411, 0xaad4511062d45110b41c4110b398411, 0xab945110b3145110ab1451107314511, 0xab165110b4145110ac145110b394511, 0xb3585110ab585110abd65110ab56511, 0xac1c5110abda5110b3985110ab98511, 0xa2d4611062d46110ac1e5110b41c511, 0xab146110a314611073146110aad4611, 0xa4146110ab946110a39461108394611, 0x7b566110ab1661106b166110ac14611, 0xa3586110abd66110a3d66110a356611, 0xa41c6110a3da6110ab986110a398611, 0xbad44190b2d4419062d44190a41e611, 0x83944190bb144190b31441907314419, 0xbc144190b4144190bb944190b394419, 0xbb564190b3564190bb164190b316419, 0xbb984190b3984190b3584190bbd6419, 0x5a8e5190b41e4190bc1c4190b41c419, 0x6ace5190828e5190728e5190628e519, 0x62d45190838e5190730e51906b0e519, 0xbb945190bb14519073145190bad4519, 0xbbd65190bb565190bb165190bc14519, 0xa2d47190bc1e5190bc1c5190bb98519, 0xb3147190a314719073147190b2d4719, 0xb4147190a4147190b3947190a394719, 0xa3987190b3587190a3587190a316719, 0xb41c7190a41c7190a3da7190b398719, 0x72906210629062105a906210a41e719, 0x7ad062106ad0621062d062108290621, 0x7b506210b3106210731062106b10621, 0xb2d4621062d4621083d062108390621, 0xb394621083946210b31462107314621, 0xb3986210b3586210b3566210b414621, 0x9ad4821062d48210b41e6210b41c621, 0x83948210b314821073148210b2d4821, 0xb41482109c148210b39482109b94821, 0xb3588210b3d68210b3568210b316821, 0x629272905a927290b41c8210b398821, 0x6ad2729062d27290829272907292729, 0xab14729073147290aad472908392729, 0xab567290ab167290ac147290ab94729, 0xac1e7290ac1c7290ab987290ab58729, 0x73149290bad49290b2d4929062d4929, 0xbb94929083949290bb149290b314929, 0xb31692906b169290bc149290b414929, 0xb3589290bbd69290bb569290bb16929, 0xb41c9290b3da9290bb989290b398929, 0x72928310629283105a928310bc1c929, 0x7ad283106ad2831062d283108292831, 0x839283107b528310731283106b12831, 0xaad48310a2d4831062d4831083d2831, 0x83948310ab148310a31483107314831, 0xac148310a4148310ab948310a394831, 0xab168310a3168310931683106b16831, 0xabd68310a3d68310ab568310a356831, 0xab988310a3988310ab588310a358831, 0x62d49310ac1c8310abda8310a3da831, 0xb314931093149310b2d4931092d4931, 0x94149310b3949310939493108394931, 0x93569310b316931093169310b414931, 0x93589310b3d6931093d69310b356931, 0xb3da9310b398931093989310b358931, 0x5a928390b41e9310941e9310941c931, 0x62d2839082928390729283906292839, 0xa2d48390731283906b1283907ad2839, 0x83948390ab148390a3148390aad4839, 0x6b168390ac148390a4148390ab94839, 0xa3d68390ab568390a3568390ab16839, 0xab988390a3988390ab588390a358839, 0xa2d49390ac1e8390abda8390a3da839, 0xa3949390b3149390a3149390b2d4939, 0xa3569390b4149390a4149390b394939, 0xb3989390a3989390a3589390b356939, 0xa41e9390b41c9390a41c9390a3da939, 0xb314941073149410b2d4941062d4941, 0xb4149410b3949410939494108394941, 0xb3d694107b569410b31694106b16941, 0x390820b41c9410b3989410b358941, 0x59082000510820004908200041082, 0x5b882000538820006908200061082, 0x6c082000540820004c08200063882, 0x421020003a1020006e0820005c882, 0x621020005a102000521020004a102, 0x639020005b902000539020006a102, 0x5c9020006c102000541020004c102, 0x4b202000432020003b2020006e102, 0x6b202000632020005b20200053202, 0x63a020005ba0200053a0200043a02, 0x5ca020006c202000542020004c202, 0x63b020005bb0200053b020006e202, 0x6e3020005cb020006c30200054302, 0x4190a0006cc02000543820004c382, 0x6190a0005990a0005190a0004990a, 0x6c10a0005410a0004c10a0006990a, 0x4298a0006e10a0006c90a0005c90a, 0x6a98a0006298a0005a98a0005298a, 0x5418a0006398a0005b98a0005398a, 0x6e18a0006c98a0005c98a0006c18a, 0x4c28a00063a8a0005ba8a00053a8a, 0x6ca8a0005ca8a0006c28a0005428a, 0x5cb8a0005438a0004c38a0006e28a, 0x639920005b992000539920006cc0a, 0x5c9920006c192000541920004c192, 0x5ba1200053a120006e1920006c992, 0x6c212000542120004c21200063a12, 0x4c3920006e2120006ca120005ca12, 0x53a9a0006cc120005cb9200054392, 0x6c29a0005429a00063a9a0005ba9a, 0x4c39a0006e29a0006ca9a0005ca9a, 0x4bb220006cc1a0005cb9a0005439a, 0x4c32200063b220005bb2200053b22, 0x6cb220005cb220006c32200054322, 0x5cba2000543a20004c3a20006e322, 0x5bb2a00053b2a0004bb2a0006cc22, 0x6c32a0005432a0004c32a00063b2a, 0x4c3aa0006e32a0006cb2a0005cb2a, 0x4c3b20006cc2a0005cbaa000543aa, 0x40006cc320005cbb2000543b2, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0x13c000001240000011400000094, 0x17c00000174000001640000014c, 0x1c4000001ac000001a400000194, 0x33400000204000001f4000001dc, 0x5740000056c0000056400000554, 0x894000007740000059c00000594, 0x9a400000994000008b4000008a4, 0x9cc000009c4000009b4000009ac, 0xa1c00000a0c000009fc000009e4, 0xa5c00000a5400000a4400000a2c, 0xab400000a8400000a7400000a6c, 0xbcc00000bc400000bb400000abc, 0xc1c00000c0400000bec00000bd4, 0xce400000cdc00000cd400000c2c, 0xd1400000d0c00000cfc00000cec, 0xd7c00000d6400000d4400000d2c, 0xdec00000de400000dd400000d84, 0xe2400000e0c00000e0400000df4, 0xe6c00000e6400000e5c00000e3c, 0xf0400000efc00000ef400000e7c, 0xf3400000f2c00000f1c00000f0c, 0xf8400000f7c00000f6400000f4c, 0xfbc00000fac00000fa400000f9c, 0x10140000100400000ffc00000ff4, 0x10340000102c000010240000101c, 0x105c000010540000104c00001044, 0x107c000010740000106c00001064, 0x10b4000010ac0000109400001084, 0x111c000011140000110c00001104, 0x113c000011340000112c00001124, 0x1164000011540000114c00001144]
private def c_0_0 : List Nat := [0x5e0bdc77dfb000bc584084c52002f531e63f8983810f5e0c1c5a2f41d6bc58408ac50001af359bdd7eca95fb0003a6f716967d7b8005ea63ec78273a30a18997d2fd16989c003a174413b13000516a2a9b6250018669ad35, 0xc58002f531e63f8993907021ebb5820b4c52503153505f040842368134d181d24468ae147f62b0003bd7bb29046409a737e7005bf15000bd4c798fe260e17daf584ec4ee8ed05ecbf17b5392750a17eafde285dac105a629, 0x17a98fdfbc56c7b130b45e01c539070bd78b5bf023042ca5c9333c5c2717c2fe2da644b8da0bdad7d89b3cbdc568ad0000e21c3162422e2e818a972c5c000388700749131634e2ded657c3151345a5d062d00008c10b85, 0x5db8aef531e63f899390706d0e031762f5e0c1f1408a5f18c0005ea5f4c7c3883c600cf0f41e66e2c704162f0017ef15dea63cc7f132720e02d1780712b4da1c062e0740f19e62c35ed3994993328c54ad0006ccdf8d6e2e, 0x3cec1dbe3500e25518031c104568003086e63ada80fc726090d3b1d6e6003182f45db8aef531e63f89939070074911a46286103ada82f81fc3f04f38566283714000c578c12233c5db7a98f31f0e18bd78628114be314000, 0xc5ce8ef531e63e1c2f5af45f5682f65ed6f8d419531216ece04c082bdccf9ab0fa6f8001b31e86e479dbf158322551abb4f6fa838a9082656df0005fbbd4c798fe260e17ad3962b2b4bb57a2fabd98a1b337e042dccf462e, 0x63f7edbf0216cc56b131e8c5cd9db937cbdc561abe28700908b8b4f41c08dc9b071f63fda30ff0017a98f31fc4c1c2f58b55e2bf8885a0b4368af6628b496a2d2da7c50002d4aedc50001a832a16b7b80015abf6d98f4372, 0x6cec1c3882363ad3dc49716e6c4dac952358000f49ac63ad3dbf8712e2bc17c0d7358002f531e63e1c184021c4cc11be0833d26b18eb7f0e290978346280df000367484d189f940200d1583dee2da08cb8b546f8002f531e, 0x2203adb43505f09107e09e6fecc5069ac0017eef531e63f898385eb6fc0847fb08358bb57a2fa220dcef60ff0017a98f31f0e03fd8d5fb6fcd98ad6263582d7142f861ed60c89ac0017a98f31f0e0c69840216d0df09f1ac, 0x3597a98f31f0e0c207f95abf6da316a446fedcda716f6a0be0810d75e0dcc0015a1feda1223676fe6b2f531e63e0eafde260e008506a0ebdce29c9b862de6a01eb576085a5b9b136e6002f531e63e1c1840ff2b589976af4, 0x69c3b010a0e6c4e18b4b73000d9d8383c6e4000f30846cebe12283c740c1c4ce2a698000d615abd4c798fe260e02d578af8220c10f31546e4c3f1430a0017a98f31fc4c1c18431ab7c6b1b9e28220d32dd5bd6156f0d6000, 0x616dfdb9b67614003131afbdce00ace2d5eedcc000706160e922245078d297bafd2dd7b1a70fa042e198580063cc7c1d070698c109f3726e6d417c1af1aedfd7803c6980018f93e6e4c781d0eb61e565a79af700910b7b48, 0x662d30005ea614be97a2ed3583fcad3a3bf6c798fe260e0dfdb39af3d0799b8b0b220bc4450b76702098e0715e0bdc7530b0000e8383507003acac96f5e2d384562c5eec2c001ac1fe56afddea63cc7c385eb614d31788d7, 0xbbb770ad000bd57d98f31f0e18987fdf75f4bfb138b5728e581d09a73a3fc005ea63cc7f135eb2b43fc1d1ac614bb57a2fab417b185a4448a0f1d016a69ebdc4eb4c2204f9c037235e3fc000705e2d28450fa60ee187d821, 0x622c2800300104c7185000b4978ed2da6358002eb31f63d77aeb8ff074e75cf83c2b42657a2fa2d5682d0da2bc176188de2b4978ed2da62b4002eb31f63c0e9cf83c73b77aeb8ff5fabded05e0bb1764b55e2bb4c3ef1ddb, 0x16aca5d202309cd3985800bacc798f870624c3cc8b61324c44ad39e2d6c28aa1566083ad788d765208da732809c1405cb777006bd85800bacc798f870bbd75c7faed5e8bead05a1b45782ec5e2358c4875b082a8c28c8871, 0x63ec2d8531e0e0bf86bafd0e2cdcad39e134bcd760ff610da18e8b516e549d231521c3ad8634c000c28ad39ebacc798f870bbd75c7fda0b4368af05d8bc46b187b122d664588b610e264985b086d0c7475882618c08870d7, 0xe0569cf30a616bf84d31c6d4c584215a0017598fb0b614c78382fe1aebf438af35d8c71899521d2c258e000bacc2d762f3b576b2d6daeb5ec7d8531e0e0bf86bafd0e23fda6084608c70d39526a2c54870eb61cc70005d6, 0xb876fdb4b8134e0dc005d6b860781bb8103c0017d15a1fe260598826d2c0c005bf606c598f31f0e0c69858845e8be8aa5a1b44c4ad1afa0016fd8f31f0e0c698b3035f0bf8aa5a1b44c3ed1b0b0016a97d30a0017598f31f, 0x21c145bf03a07ad292237f6dc7a0453755e043d8e0005e8bb59c3001b0c597fb16000ce0430d82a879838b071d4bdd8584b6a06a58b00016e2edbbb0b000cc5990240960000f04b06e002eb5b9b540781b8982d2be40f000, 0xe212d8b0866fac6d7a2ed5f482da6191622bdda7952114cad8382421eca1ba15809cdd5a6000614c0d803381b0bfc25a0b5da3f038b1610cdf58dda05e8be87fb122a4cac1231c6bc2ddd227269eddc7508a5e0d3000071, 0x18bc57c0eb01800185303600ce06c2ff0e212d8b0866fac6ed02f45dabe9a636a624d40a90b7656dd1b28244e40e9943773d02299daf05ee0300600010c6457b88a60ec2c7db8069e5ac87b646d400185303600ce06c2ff, 0x2a43a59f2ed001681762ec0005687faed5e8c2ad0303670c001bb1e63e1c43800c6104f875af060ebe1890d90963f1a80b72202edd210e0a29c99f1e96ea6a0a9b4f0180001e9696fccac122720003fd853036000dd7a2ed, 0x1ae1c57baf0656d78120b56b6e907504e608df9a76292a65b88b3675fe0000631e63e1c17c0d70e2bf6d02f75e0c497d15a1fe43828a7267c549958246fcd381d16e692e804d34a27cc104236822c449cd2f4000be8ad169, 0x6000017cb1f65609038af463c1c0062f05ee644779936c58a58434e2acc10ac84e6e8ddc87aff000bb18f31f0e00317c3121aebb58a8715e8bf581af4000c798f870624be8ad2f45fe5a4a93695e80017a00c63cc7c382f8, 0x2dee81b10991d6c104195460ed9db41162b40018f31f0e00317f8d75e2be5958240e2bd027051748d745a192650c018208360ed9ca009913ad1980000324ca1d20b40e24f87591060ed48418871f8e00b6b9b7340f52136c, 0x1d8268b6b45018000ab1af6eebb4002f45d8c798f870018be87faed2b4c0ed5dac5fd6b46bdae5fb6bc38b135fec39860eb2b4000870fa6a2bfc002ec5dabd18f31f0e0030ad2f96561c4122ff1aebc5802726fcd381d192, 0x3d6e81b800b556e2f501e06e43859af203c0000606f1fe0007f80cb556e00f0376064397900c0000307fb1e63e1c1762f42b56e979b0fb76c0cc8b116c21c4c92f26044387d0d765208d9434e1721382838f5dac21b40eb, 0x71ac09990d816ac05c784e35ebb58416b2da3ac76345602001b43802acbb5bbb4f2b2bb4002ec21cc10002f665008d8180001807d8000003cbcd798005d83e97f8005d96ed7d00003cbb17600003cc417a00003cc48ad000, 0x6d0550d6b75620001b23983520f1b43852dac400000c098c3c000ff2b4d80c8b6106ebe97faf40e2bcd80303046d3828358608c05b3b0c078e0d808000180e186000702c044c30abb02098e9e62acdf58080003d75d85000, 0xa01c4273a321cbc85d31265064cc935c6260001082371cc48002ec1d2c40000ff06e569b02f45f464438aff6c2c0594b4f61e141a73a2608e05880bb5e2c088b0a067822d8eb763ccc040019169ec3dc685071e8318816b, 0x104da17f0b75dc000060710de14189afb7469cd7a9921d8c157715616cda19402369edfcb8850000bb00f5c2628bd474b092a4d8ee031a62f704432fe5ea0017601e21cbc984b0d1663b17dafe6285498d31710cbec002ec, 0x60a000062ee0a01c4379921d8d3810823666ca4c88ef6b41318937f2e2bd4ab159684bec0001e634c75b415216ebe57f0825ea000062ec03c1403886f5f6bd5d11921d8131a730561abb9d18232ac3a5a7b7f634c757c971, 0x18bb038b05098e88872f21660e01c000070cdc1c00003c03037afe1b02199b0846eadd1b21e816e0e31533c0700000630569cdf8c98ee2b00f0b7b296ce07cd79e6718e01a011060a000108236aaca5bf9720785c5c3e2e, 0x10ccd9bd084070000062ec03c1c43781f6a2e047496961375ca95d8634bf99b8d810ccd9bd08403e0000f00c0e21bc282ee5f60e18d31d21c548c8b55652cb81081f69cdf9c603a0785bc2639a5ea07c003626be54887000, 0x797604c5f23a4d3882b5f6aed75acb5a3a4002ec03c1317cb096d23eaea5e3b5f78ad75ad1d36aed60e900007aea898bc1778748005d83a4a9309098001765a3070cded0da2078001765a3071686d10380000797f0d8, 0x1f4bb87480003d6b17700003d6ac7d0005d96b4378005d96b82800003d75011800018bb00f0710de07c11b1a63a130d3af9b5e20ad75abb5b6b00f80001807c3886f078130748505f6d88c88eb2a8ca411b4e1dc561a0023, 0xbcd8018a316bd0c5d8db0f618e55890000197a58d8000198098b80003d8058b00003d79d8a0005d97f9898005d9795890005d9789868005d97e98280003d7797d80003d7d97a80003d7ad790005fe3a411daf608142ea86f, 0xbda2618a5f062ec6d8f30f63ec31c236d6006a594b872e207c0037f6cec00d7b53708e1cb5b1f000032f9b1e00007af931b000bb2f8b17000bb2f7b14000bd47d2ee0de142d7db0b636c97ddf9bc2c1586dfcbc97f589313, 0x6640000f31a6340007f84c5f23698908263ec758f800098be4413091d2d45820bc5eb7dc4c31f618e11b6b00352d3dc397163e0017f3361aec480001e5fcbf8000711fe07d8430e078c417c8e96a2c11792f562420af65f7, 0x74dbdc31ab61a001992fb35977ef030d3580017f2fd1b2c499a80003cbf57e800b46c698cb320782297f3200000798cb19000079900380003fc3881f63f68d8d038664bf99a8d703e00199349664001765a2692001765a1, 0x6980000f8380e0c819ab0d114c1cd6082130cf988349692000450d91ae505913496ce2f087b5b6ec551a480014027db4851608bcaf62ff70f8b81d36f70c6ada48001141317c8826123a5a8b04178e8db384e14027dc3e2e, 0x1b235c0f8380e0c819a9ac114c1d86b4967021985b4c2d29c99585109c091aeb28324c340001f0701c19ab2069854995b2d04869caa328046562eab586464f9a516f2d6db1a6000282c119db9c2ded600037d67c5518832d, 0x104c25ac0006205499f34c00007c1c07064035c6cb0d610d248732865808475b2227e401a5b10202e1daab862dac34001921dcc8875b6221cc419f10e00007c1c070640cd4d6169130cad7ca72048144273286ba649a4800, 0x2dee81ce099224d20819166fedc40036967cc11b5000b4f6a1b180003e0e01087066ac81ac35f6be001afb556be001958827263b1af9566745b5c39a96fad7c0035f048c757c8826be00195b861045b5b835f0000917c8e9, 0x67e4588935c67e000288b66badc40001f0701c186af1640d31afb35358ccad25a565064cc90ee21cd8875da96c608eeab6a104cadb8b4b68e5adb9368224d708b3071067a5a010e000560aa3406e4000c93046ba139bf03a, 0x3d2c1c7790369e438000da5f2cbdb8b7e69c5bd9fb3f000d88759911b4cbd958380e0cd4773726e0da0d3823baacfdb9b071067a591b3b6080e84eb7a690cfc0035d738449bd00022cd3dae103224d2db98006807a442b07, 0x7a144270b8748d747633f5da5b5b2b9a2ac5c52137969ed14d813e60e438000b8220451a5b3b10ec1c7790369ecfc0001f0701c186af1640d31af90e1b4be595b3f3243b1a705109c2e1b4ba47360e8b6b9c220451a5b3b, 0x69807c0001f21cbdc1c0705e03bd841595e264cc8b35640d88ab30d110cb1940846b0df59588221c00186b6669c0e810b586dce1922b0d000139bbb652260e99db0d00007c1c070640cd4d630d5e2438b4898692be53932b, 0x22cd098100067e79da4b3f000560aa34e6fa6b9a48006d0de4b59ae68cd38b7b3f000be5958715ec21c5c30669c4059b8001b436581302000bf986b2c0003646c33761a0007f81f0e2c548700003e0e03832066a6b087169, 0xb94dc6e6b726f4df1c0800019741be00001973dbd0005d9739b900003d731b88005d9721af80003d711a480065b7459b800602c40872f61feca5a7b0f1b4365810b8656cdd7c2f10a4d69a72ff2023add239260ccfcd5112, 0x174831a738d000ccad19ac6203fcc8b62702e0c410e963ad4c4c1566fadbcd496d70ee0c00191620ccad19ac7022604136a6d2bc8295ec6febfd861716a6db5c3b70352e0c00332b466b18832b66ebfda4823b8d755afdc9, 0x41a5adc3b53000e45a72ff174d45c6800604c0180b1021cbd87fb1504ae35c9b830003fd80b1021cbd996302706be18a8d91b0ccdc6aff0477558235e172d3880b061106b8d53086d4de08903e648dfc8b302000d4595b56, 0x1042619f3090003fd81b2c600c0412a0e5f2c25a9082112c69bd954112001995a36986b0b4b0e000c047fb605e864438b6161c3b075b4b6040007fb016204397b32c66568cd6302600e0da98e904ac040032b6a6261c6b84, 0x1126b184af9656c0d9bb536fe0f99f1a7692e26e335fb93729b8dcd6e4de9be089000c3c2935b6a6000c8b2969e365878b80a4c99d20eb6964fc8930667ec0c000ff606cb199301112d45958b3174bd5abdf7b46c2444800, 0x713719afdc9b94dc6e6b726f4df2e95d3bdc3f9846296942204f36c604000448ff62a568872f6658ccad1b01358c259582566ed4dbf83e67c69da4b89b8cd7ee4dca6e3735b937a6f8c08003011fec080faf6658cc9875a3, 0x6241c42631a078224000ff1125697c30162a4397b32c1b0ccad19ac612c959c30261e149d235e17244984629110dd5808006043fc44af82b44397b0d81b2c5596332b46c04d630965609599b3864adfd8603e67cd1cd3b49, 0x66568cd60ff5f2c7d84882130ca474b1d600e4caa3846fa5acd5b870e2000448ff2b464cc9361098000448ff3280f18715a6c26481e0001febcd7f30d5f8c483884c6340f01e00003cbf17e0001fe2257c15a602c3986af6, 0x1fe560aa3061dcbc47488a602cac12b4f61edd5b2113618cf074800098ccad19ac6122084c1416dacf1863010003fc4483c098438ac3061dcbc4c93622a81c4c9b32b46ca59702510ccadbe8821d20001e089324d88c984c, 0xb466b01e0891fe64cc93620e23a584302652c0012b2b104261c23702d61c40003c098438448ee60cbbcc93621d664c6d087656cbc1288569ec045c05268ccfd86116678c080009b13adb9808000e20f0449926c464c2610e, 0xe2c557c04c66568cd6309104261b53696e0bc97a852bd97b6fc2ff628c15ab5f0bf8c5efeb1b626c7affb161d2c09c23a0c08c007e09c666c847f0e9000c304d37f600834813936623f86c324604000066031d200026332, 0x6040f8b730334ed2411dc6baad7ee4dca6e3735b937a60ac11a38fc6a0441cc0b9228bbd81000656d79cc8b5220c8da3101228df98280067cda97fdd5046c0c0003c1fec55bfb0f0a4d4db235e2a64599e3020003fd8403c, 0x6fe149828000783fd8aaf86bcd445d8256fec14000ff5f035c6c83c62ac0012b316ac835800001fec201e07162abe074b2b04aca58130c6fec3c293a46bc2dc891166483a40003c1fe1c58ab2b04abe026332b466b087089, 0x783fc38b156180f98930069e5b82610e5f0365778ed1d2229995a33584fd81342612208f3b696cc455810000783fc38b155f0cc8265a36103a5803056180f84fb126e0d3c413021d200187852732c48003000783fd8ab05, 0x112c19b30ed222d09898003cc7a1b6305000c0db6b567086a5810000783fc38b156180f9890e95f0cc8265a321c2246c8d7114c004faef69e5b98134a60a20995b3834e219c4b0b608d7980000606da5ab115c5cc1400089, 0x3a41e0ff0e2c559904cb46c301f30060420995b1204aca41f0001d2c304496e60a0f07f87162a0f9892f8656c0d898863cece1b6084624000748ff0e2be01e04c21c225bbb131106b977b7e1da445a13130000f02610e, 0x700f0000ff078130870255f8bf9868250000f0448ff0e2be18a8e907cc01958256fec3c293a46bc9d05bb2f670211bab762aa7a0d736e6fc5b01280007c3a41e0ff0e2c5426332b466b0410986d2c0c293566fed9cd7b00, 0xc004e9726ccd3c5c172000d21bf89b170d998000069ac9da90b409a839b434f6fe5c48700001813426800668224113931d2000060201120001f01f0a41c400025098568c99916c01480001e6221300003c0e00f800025, 0x170d39bf1702e00004e89973cc300013e1d6c1c43b061dcc09a7352228081c039d076c0800089200d49810001b4365931921d8d0da5b252ac4f87588560c438b920e69c450103682dae7487000018080100000400e5c0020, 0x3cc608700061c07d7e30d5fc3fd881526985a4748e9000bf17eb351b2369930e921c5c10730f27cc1c43b0627ec94b90e90003686cb26682c8c41b0c60ed9dcf8ef22c0edaa380044c3c000da1b2c998134164620d86367, 0x76d19b709d0a0000060390720006d32b60c43ad7affb60c9ad893f696c9475db765a548b8300b656ceda152000c18a013f1fec318130041cc000000cb6a5c00000cb6c5480001f61cbf186afe1febf474b1921c21c74800, 0xded318832665421cd7b061f44fd929722a4000a014164c3e80003c04acd4382fc5fac64870870de0007481f1f4bf17730d0debf8280ff5fa3699595210ec6583daf34ebfd931401de4f9a5b411d8d8997b732a8215b4039, 0x6ac1444c62e70c0e8108000780958704c328d817a1910e0568a900007809579afd66a140382fc61a36995330112c419306f6985a4a93071f44089f3066466b58637f1682e1c606f0000f012af35facd4382fc1b414186b30, 0xe01480fb155f02206caf70425c1780ed6760f46c332b46d79b48826702105ab753280001e0700a407d8aaf80a22e5af1720000f03805203ec557c32869c1445cb5e2e00001e06f2a41c02901f62accad19ac6b0085a8b2b, 0x66568c6c8d8110bc17b8ed6760f4b7172328cad9c30310869da03757223ec87b7f07a0001e0253281bca90212e01c02901f5f03657b8885e03b59d96e62a0f5995a3358c2441117606dfdb3b5635e650000250781bca9172, 0xa407d8ab32b466b13930334ed25c8b88b8cdf1afb72b93736e53713280001283c0e01480faf81aebdc379520425c1780ed108c54753406727a0f396a6cedb81d37e0a29d1af1720000f01286f2a4084b80700a407d8aaf8, 0x6702183795265acad8ab32b466b02884e3285a5b2b77074228d83055eedfcb5169000da5bc16916ed78b48000781c02901f62a1453a35e3280001e0210de5483805203ec557c17266e65028b5e6b62d4b900007854995870, 0x422084c3036d2d5828e2e074dbdc31ab0420001e03d0421bca90700a407d8aaf866568cd632b2e4ce1988862d2df93903a606ce9b29a716ee21a835e4166a5823926463f8ca021000bb18e1940000f0128700a407d7c172, 0xc8d911015fec108ab885fc0001e1692e42ec5b9946ba451bf16c736e6922aee000bc58408a3280002684f7485c8000255e0bdc769690000f02682211213dc583d0000f810b080740001e06f2a4cc838052b4607cd6315, 0x66a549803025e0bdc8b13e204dfc122ef1b02e599a0c69cdf8b7170000cac121702dcd19bf16a0a2c301200065ad6c5ab0c0003646baef64412c7e3020000941eb352a4caca0100228bc183b4e1b235d9c3315dc3f17f300, 0x2e4e8459b0c0000941e2fd664bc0295a33582084c3096d450577821c4cc205a910644c3000025078bf4a93325e0d7859af25ead66f65f7b4769184da5282d8d77870042c209f322b52c0800193322bd9b001f6000001283d, 0x2d8225782f65f0365870000dec0db7b86356bec0003c21c1bca92fb35977cad0b36bc5c8ad00004a0858c90e3d04380003c0e0134279725f8e8459b0c0000957bb00604c0800302618be19503d6040001283c5fac302684f, 0x7adeb0e0001bc870822b4261b52fb5e4e89875ec6377b58bb14be0bec0000cbe8c38000250780843795267cc0dab62e5f6c39be9e6352c1dc9df52820890633160cbe0442fb000094379526ac084f39ab60cd55c9941, 0x2222d8272ef09c001c0020076d19b709d620000748da65636428332b47692d29ac64c5007793e696c8ed48ec6c6cbdb9b49046216e35d56bf726e5371b9adc9bd089040e01a303b13adb98780006ec3987b0e000bb2de30f, 0x6cf8b85c0ec0003a46d32b0a0ccad19ac61ebfc8194169208dc95c6baa089afb04b93729b8dcd6e4de9be172622cbd9c192ba3748c8b4f1702d1a75d3354c405a0007000ec10085620d959d36e09c274b8b9869e43d88800, 0x35c27dbf3672263b00005066568cd60e903e3646d32b1f4c185a2f11de4f8762ff206d2411b4fb8d7545c11722cd7ee4dca6e3735b937a6f8cdd9f8b40004f8778d91b43e995b4b6463b1b132f6e621580b462d6265b4380, 0x66568cd60e903e2d177af628264cc93621d86a980b2b1042619f0b400050489b4f6b883888b4b1f6e45989a71aecf87d098602000a09406cc5bda533d130914aa0fa6cedd46b90f6466a8001412805619eb442de209958fa, 0x2e2278d736768cd3887a756b66a80001f326bd8749916c43bc28332b466b0a0b096563e996b371d8cf4ab0846fa69da4823b8d755afdc9b94dc6e6b726f4df0760002823bcb896d13cd9db71132acd99bf34435c3b000050, 0x5ee64c77af61d8c18d5082130c25b4b6a22e2e97936769d7b0b8aff70ecf4d68ec00007c76306326bd8c885066568cd60e9656cdcd52ff69208ee35d56bf726e5371b9adc9bd37c354001958ef32664593088610cf5a2039, 0x176225058526ff68c5009f104da9b83a33549cd3980004a4381086f5f66a84c1ac098bd0c99aa0000f012afb0de438410216d2da981af2b7d7b1870ec2b27a17bb66178369a7af635e5bdc39aa000141995a335807d838b4, 0x66a1497c3322a568d398d7176cc4503567268313980007835c5db362a49cdab15a140c697904d09e2cdd0a7300054841303130280d63950a42cd790a00000f1af1725e4000128d766c0848708a2b4bbd83b0928256800332, 0x1d81417b2ef116cc8775a33286b186098612da48a9aa6d00e41dba01160001e3024e6d40ad0700442257e393664549af0b3178d64505a314000012a736a0c099aaf82a435cad35e6d02f04fb7f41a82d9895a0000958130c, 0x6962d5ad1122ae555bb912000914b53462e0001bfb67206c8da08b52a66a1a695a0002084c3031780001283d66a149902f82a46b18a9701162084c0da1b02e5b52f07444589f0b5746c84890a00000f012b02140c002601f, 0xa2001392f62e0839bfb4f48a55db3272000df998a456fee68d416c6ead70ab970000095780d767036583b225fcc8c8a10169cbb8ad00004a5009f1125ee3646bb222240009f14022cc0ca915a0485c1832ef6c4e05968b9, 0x27c9c9b3824048000128245ee3646bb220480001216a60cbbda31ae1725b9a70240007a4d834069e54d3900004abc18395a1766c08837f69e5a8a9b642b400012952606449783071763646bb3816e568883a44e445028aef, 0x5ecd99bfb4f2dc5680002560cbbcf49ae1b22e583b7e69cbdc8b16e6ce568002fc61a2f00003c2e413427b0474214400025140ca99a852640548d63156ac2f0289a769208ee35d56bf726e5371b9adc9bd37c66e5688b140, 0x140ca8120702e4134278517422f0a90b36ac569819125debd8a01142d2c1c5d8d72e0839bfb4f48a55db3024000094ad0bc2a4be46c0d964acbd782f727e458893065e855caab772240001295a28045178307176364f49b0, 0x13cdfda32421660001e0221120ec1cb821400001e0251163697e952664bdd781933223bdb00ecb4607cac882358d103814113000177b0610e7a0f4af05ee3bd8433d6880e41d971740261959036fe45dbc9720e00001283c, 0x27c409a3244486e15a28fe0960006c8d75fcbbc7e04b096000128a066a5497cb2b4842699c0d8138bf89f0fc69012c9faef1340001288b1b4bf5783322a4261a835e1662e97ab593557ded1b686125048b8a0610be08113e, 0x94120b30961bc109526602e86c8885e0c18a002400009410aef5ec500b4b071142e800025166d41b40a066abe0a932b6bc12c4d14027ebc19289f138d2025800202bfd82115710268000251342819a9525f2cac25af0, 0x65622c412fd1b4208000250421bca904c5e864d980b960c3b5783071143f0000250427a0443075de3b45c80067ac20500b50003605c84b3542219c0b5096000420b56ea2d4000b967ac204f03909ae60258000e20e81203a, 0x1b03657814164a5a4a932f670bdc420fe41a82da9391016209a080b000095995a3358bc0a0b252d254997af7666830d5b4e6fa9d4888826fee8da4b91b8cd7ee4dca6e3735b937c66e02cb53391fc0017600b016000129a7, 0x22e0001e0251d8458000255ee448000255e040c000711fcbd0c9902000094260fe0003f85e03e17800012b351fc0004589801622000024096d40058b504202c0030d2a409059b506bc2d47e088016c180580004ac35995a3, 0x2ae000438892e4e001003b2aade4d834f170d99a716f2aa000439e66d8dacb789d2acd39a435d2225540003a1102f0a932b66402c6c9022064488b5a32b2644779ac67ae048b89e2e2d10d81e96fed988993e0000941e070, 0x5eed89aeb261d807c453686f25bc1d89f3607a5a7b6622244da40380006441c04c66a3b17bb201d207cca1ac1d61c0a00ee27ebd9a58da6564057fb9169c55c8a81f0006446c9555e23b875b4e170451a79a8416ce5c016b, 0x4a0f1839691ae2299c2ee6bcda0c901f2de0ec4fb5d6fcd208895a0000f17b2ef2d2bf0a908b0705c88ab301ae2ed91b3816ee9088194610ddc43038000094c901f6c44540002507822d7e152656bbd7b35e6006487704c, 0x1d2cad7f89a202be9c88372ae141c08370000f0ab9570000f0a90e95e63a40003c0a014000024654be05a83d0de2cca933007a0001d13e5de2205e1526560e0b51012dc0001d0bc2a422177af62d235d968382b4504b5000, 0x326cc05cb061dabc18388a13a0000588a2b24484c80007a2608105022c3a438b32b466b08b8fa206c00ac88706e1c40003d1303a47d10306ec989fb4b1d6d8996883220da0b6b4813a265b60370004508837522000081898, 0x1f80858336609ac1c761412803e86bb3864621985b50172d9db710f2d8dd4d4b8c418835aa04d0009144fb4a17200012b66042c18d509d5ee1bca932b3cc229bab301dc5bd78b2609a4057fb807222242680004a08437952, 0x442257fb902200001282110c3619d3655debd8880ba16e444b489f114e0183e2e2822e45b800042bbd7b1692202284336e2200001e06f2a422d958215ecbbd980fa2b03b8c934809ac982709a6ba440000250786a84eaf7, 0x44bd0d60da612cc07d3261d8bc0801af2b2d39a78b80440001283c0de548a0af060e36995b30702bfc4d1012b207dc89551b40001e1691b4cad980ee22ac98110895fee40110000781bca9021116bbd7b32b6603b88ab26, 0x5fe26880af603ee44b9020700500b78b7000560f336c2800001e0251303f07606f2a4084871ac0e0c989fb4b6743acab3621d60001e0b70de54810910044c18429ad674d94271aa69ccc0ac1000000f0129100de54887021, 0x65426c4c0fc3583b0381e82b2369b32f764c2d85c1146b8bb4b68700000f010aef5ec5a44586f2a43ad980ee22ac981d8517004000008a10c27185b801d60001283c0de5488702116e401950981f8cacd60ec0e03ac6d381, 0x740f48105022c3a5995a335845c3891213021c1b87006e000108fc60c264110701b41c00032627ec943800004a0f05b86f2a40843811004426d8362e3d02145b3774e89d459b5e1f83b0110000780945b86f2a443810900, 0x1364fcb49400001c01d2ef27e00043b3d2280001e1722200004d8b31700881eb2f324368000b62a42e000070074bf05b0000e022c598000e00e97b09b00021d788990001c0428870000e97b2ef0483b84280006e4f838000, 0x78094260ec6d05bda21b03d2d3db327509800012b072e400012b192e0000aa957b465b4000b666455c000b8166cacab00016621ca00521f84085ab3d09e5540003b654d405d84f13ee682780007813c278000780ec1d800, 0x28021c4e0b716ac205a04f2043b80003a2dc4f977af62d22145e15216ac219e84c09e5c85a0b40000f05a0b40005a41f02467a13c5a84c00022d95b001dc6481f32f07c0008930807c269a2326360361a7af61761301f000, 0xb8c2dda48eb108208aa3316863f4053540140017600a01400106a0b6625500003a178548440d85debd8b48d765a4384304b104df442000042798d49546a0ca81204b108bbd7b3382d22198584b000500598d76703b877000, 0x17021ca00b3015719a4aff104c99a20d710cce00500016c5583803a28026c9f8b810e028ca0fd16acf42604f0704097fdc6692028001401143687e80016621c5b1401701c04d93f2e05c87d1411da35c773231fcce196b3d, 0x34e000d380a6e464c0000a326028001a72da6aae69a700069c0f37134e000d381e03c0000f5cb03c000d39aa2db728d38002aa5b45b1ac354000d395516d724d380001469cd3800326d7cd38005d971cc98002aa2d8ab16d]
private def c_0_1 : List Nat := [0x4e6000c98b3170cdcc980032669dbe193000912b92bbae2ad15959c4e40015d2bcae2910001e63d0835210ee3cc00043b4a4840005988764c8340015627e268f40002dc2646d1102286bc1dba03cc000d382035e000c9b7a, 0x50144d715675e757eaf2d44fb5ed542aab36bd40060a5e6bd00060bc1abcc00605c0d821780005db4c1592ee001672ced305d2bb4001a732650059a741b412c6bb7d6702193a00010e0785ab086889cd3a0000a2de5c5304, 0x2d2d246bdc56702d05b8820005b53a0872800283815616664cd39de384bc5841942dc35c259724a49b17f4ba1d4bf0000ea1f643da78ea0018770e2fb00187f102fa0018669baf800157eaf27b5ee00178244ae4aeeb8a8d, 0xa1cbcce1297abf57a95ad44f386aa3d7c550aab1159b5f47797dafc1124f9930da0a24909db3d0400edd021f47f0f17e8005d84ec9d8005d8490920002aa9d0b694016635c5a0821d6ce09f0000742205e13e2a4bbd7b082, 0x183d39244ae4aeeb8aeec0abc29186a0d362ac6af351cb5aafd5ea90b557b8000181a4348000781a83500007818c318005e0bd302a44ae4aed7aaf75fabd4002742da2cc439a7354be1225725775c689d045c4b814b567, 0x5eebc4b70ee03e9493634a43e8fe460230000e829152110cad7fb8104607eea80b608bbd7b1412025680f80004a07c0f80034e64c4da72a46912b92bbc1f5c5772f5a24b88448635ee4f81e8713086317eaf7000095eeafd, 0x60abfdb62733d228000244abf5c95dd5e5aab52b8d7b550aaacdaf50009129a852516bb800516ae4aec290004e85b45b00a10e6ab07a44ae4aeeb8a725dd48f02af05e957eaf2d45aabd681d1252951ea82a855470acd9de, 0x67a0ed93051040e8038a1f2bd432a805c548bdd8080034e2cc4393f2aa2249f3260e249c6f50caa0171522f760000012bd85ee0000605c0b8001760de1bc000438a067a3f45000028021c5989b2ac650770a009e0e59316f, 0x51740e89300602a2980000a2741149b0100069d3a16d2aa2249f03d22c28038b00602c08e1145a195402e1c35eec00000b334e21d3a16d3542249f0da67a0ed93051040e80ef23f2770f18100016669c439aa2aa2249f0da, 0x180149819f1a6ea0183309a90c240027f4ed57d848004998152930660c003029c243ec158300037485643305000500598701aece0662bb84ec0c001a7326912b92bbae22249f03d30818f02af05e957eaf2d45aabd5402f8, 0x4e400122272ae4aeeb8823b22aa180023001662ccae56000012257257783c11aee5e0c017a309abf5797ad13500b0d7c51251608c000b634e078439402da6a93a00a5e24f905b92418912b92bbae27f80f8ee6945b94628a, 0x5b53a1cc61a0018630db22c3acf2e9b3aac987d47538a6a9f30c000b316556161e001752e8b3ac380030c600aa172590b34b96c7aea61b48d6c2daad4c3400282509465868004e56455559a600b9186000569672cf2e8, 0x62c0013a16d354028e622a4b321d8a80028021c3813f1362e0c99941fa280a984c0d61b97918f31ac4d8a00004af89898000781b8370000181ac35800aad55552b12000b99572e4aab592ab2a54ef41188800538a6a9f310, 0x1aec8da78fb6300009f9402aa0285999334e5b53a538a0367987b10a8f5cce65644ef41297e05624a098a1721f45058b16e1ae2d191d0e4b2948258ea3852d98b8001664fc439aa2da9d0051411f43b9a516e42a6e926315, 0x9688105a0940e3a8f39ae17235a1ab646e835457096af35ea784df4ca94519cfb4660009f8872aa9d0b68b3280c64b93671f45045c8d716820b173381d6c680019334e280a99a869ec640009b27e500599a71f450476913, 0x8d8659d5655cd5359e61ec42a3d01a70c469f3175794fd19b126369de912bfad55ad48b170014eea32ae6360009f9552da26c5999334e9d0ab14010e1c0051aa16cc50b90fa282c60b70d71682089f32363413717338, 0x558b969fd9b504c50b931763b51952d0e62d4ba97a8d63c0013babfa44c740056aad6a458b800b3aaca9c501b3cc3d88547046c32b9aa6622c5d562e5b375e6bd2826289dcb9522a5ec595fac7a5ac7188800ad75a970b1c, 0x34e9d0ab14010e1c0051aa16cb918a1721f45058c16e1ae3b85a08227cc8c26e2e4b2ce1a504b416825038ea3ce6b85c8d64550d5ba0ae12d3c26fa514c28791a4f943c002ceab2a7d4e280d9e61ec42a38236195cd532e6, 0x3745c8ca0fd098cf41c03b072475d025142a984002742da6a8e612c4550dd288005d84b0960005d84748e800b3d6755930f62151c11b0cae6a9a80d38a7cc458f21eaaac498da7763b4118babc4680009f9552da26c59993, 0x44e8139a1543e6e8e14362b400190d0ea5aa3991000c0b42590800a774113db20000c798fa774f74698f000a274895c31f000afd61d6b63c002bbd785aac4800261a5d4bd46b110006a83803a10e26c9f8b82809d0b6b16, 0x16c0e83859eb3aac987b10a8ec6c11b0cae6a996ad4863caf2823204ef48697519586a12c156d5b4c898b1723283f42615a070c5800152656ccb02aff13450480851248475a4af2723714c908904168dc0b2f7006b0ad03b, 0x4b2949a52204552298b00034e21ca01935c06507e8a02a622434b3d09e62d943290001b4c7b2765000012be064e0000606d0da002cf5044ef4428cabf50960ab6ada648c8946b25000a6d48d21648000a00871702cc9f89b, 0x1ae3b85a08227cc8f1734a24a8590fc5164a0005993f2aa9d0b680a10e6a811b0cb3aacab9aa6b3767987b10a8e7318db1262d51592abc62ec755fd1aa336098fa8b51ac8687322384ca4b90fa282c60b70ee1682089f62e, 0x57f46a8cb1f516a368732e000a957c2845e0ca97a52dafcb693cd6aa06a3d5e56d65800302e0651d8230560cc1cca80013f2805553a16d1666a843d9eb3ac4187d475f0a1287321a3d4ba97b225b55a9949721f45058c11f, 0x65cc58000236196755957354d66ecf30f62151d88af8508c5b07b2ea8ab558f548578ccd9552d5b55b6b52bf65c0029752f4f6ccc000236195cd532a5a90cb95e333a5f4714250e4c2cb8002774ff466872846660018bb1d, 0x16669d3a1560e167aceab261ec42a38236195cd533165c8c510f172ac28cc7d318a8a35c5a13e09ace104a0735c35a1a8d5af35e96a8d500008eceab2ae6c457c234b3cc3d88547618a9b07d9b62ca12872a5a8ac9596312, 0x43cc6ebcb2554b40e9d2791aa0017c316a1cc940028bab2a1119d9ba78aa14151a62c0014227aaf28cc002e5b3687a9d56262eb618eabfa356094332243c000051aa2da9d16ab33a918152921f3852290f00027e500aa89b, 0xa72a3ec128654b5153cd1aa42af160d6d628002882ac5cb46acda865b0c89430005f15628728443c000b6a741664fc0508735408eceab2ae6c457c59e61ec42a3b0c54c7306aae6558b96cdb142e43e8a096e1dc965a522a, 0xc5ccd59b242442cde450d50006a915337000029293360000292cb350005545a3340004fca0b330004fc598fa65c002b0d734f2af6b132c0009d0b69c264a00011b0cb3aacab9aa6b3cc4187d476223550f2f84698730d510, 0x66ec9586b3566d2292100035487d1a000c0ac8697e25442002ced9e61808d5957361ec3553310a8e8d188af81ab8729ce1aa208798a5416375715e2ae64b46aaba835169e59654557f609913292e4cb999b182dc3b99a13e, 0x3cc08eb9b115f0c315359ec1e88521548ab34390f28451766e90d2e5c8a0978510a034697a2bc558c416ab1baf2a3d60d6d442002a2d7d6495b55fa93636c400032561acdd1a24261e4b09243a4840003803a070c3c00234, 0x136554ab27427e2cca01a703ca8c7d0d7282c8c7db92168c60269ae670208758bf3e2ced9e00010e500598701aece07733d16e3ac631f8848cec00314578c714853ea7ea8d9c800628a4a9f541544c500056aadab818a000, 0xe02e04da7427e500050b610e6507eb3d0767a4262f22ded98c935d222ce81cb4514020d9c110168225511c3a96cf8828a489501c3d33e000bb082905000554ab27434e21cd50b61692e4d007a9d23ca03c3a11ecf80016d, 0xabad040028ba915cd4259bab0b914133ca214068d172578ab19fb106800016ab1baf2cf99f8002da5013a0870741c09f89b1706a9699cc3283f4261e967a0e17903b0724b09a9922dee81aeb6645498d9f33e00069caa8b3, 0x2ded4c0014009ed48000b3670d440009b27e2e03804c69c0001e05d0ba0001e0580b0000d388969a0013a1d8698000c9953696000a00836920013a1e968e000ab274360d1800087280651a1800a3540f0d2a3682d080061c, 0x10e0785c09b27e268a096e2e40f5788da1406a0f499267ae49ae83b2ded69b333a222d6c001a7330666aeb5a000559ac0156b20005c0b35f2d600003c09c138000b86bad5c001932f85f00009b30ad580009b324d540009b, 0x6a6df9aab572bcd7db00ae17cd84212536c6d9400070074ec9b1800078108210001711fdb080016c2f85f00016c028570ae0002cc5c4206c00005b1aa11ed7c00155354578af00027e55880b5c00069cf91f2000558d3a74, 0xa90cdd86aa2a834129db3c514b54b9510afad0c7e8a068cd1da4b4b698a415fb4d0b01748a33469cd46c1b52076d4d06b556ac5f1b33575ee139acb488d68e1ad9f293b1b9b298a314000aa98a31400187b5c2dc0f46d114, 0x228d39b2b516a40eda9b556acd9db33576d2139ac8616751a1b51962a2daca8800074fb1b5800326544a880004af59b50006b01843080004af49b48003265d9b380003ce49b28003cca2da12bc61983d782f4c0a08eb9aa6, 0xc40030caf8a054730daa351abee85a210007986a823ae6c457c22167348d45951a5c90b0295100088411d73622be1862a61ab676cf60f517486972f05e8d02cbb4257862a80d3e514cf0b93431fa281a3347692d2da6858, 0xadab814b58da76b5963d486de001712e1adadb8002ba516d02aeaa367942cb928a6863f45034b69a1882c1146a4c45b3b696da00145aba5455059e1726863f45034b69a1882e9146a4c44be2f7680000c998462200006062, 0x5470faba1aac3307823442dc195530a5f895b80003cd81595242a2a569950003ccdc58796e2b4264ad00016c26c9f8b32b45680000a4e86a8b6b066e20015d61f442c31b6d236dd605b7b70000dbd4955da82a89b7800, 0x2da9d0ed37b0006a91db7a0006a90ab780009d0b69ba6ee00011b0cc1ecab02a8ba42dcd402a66ecdd800515a0ca3971d826ec002aca8455166db9800c32be281511a3986d46afb6e4dc80050b648dc800535a614bf12b71, 0x61983c118d52a2aeb0fb706e2ca9b9376a47439b72806eede2c0d21ab2a3554522b36b816d58d6f4df187b807043540016d0149d1c13820009a0ed4887040000524c700000f337b6f4de1bb91d26f0e1be0005d84dc9b800, 0x46c3307d9e1aaba5b8b2a6ecae95e57367298691af8516d09bb00061983ecf0d55d2dc578151046ca9b7d236eca9930af86daa2cc5342a035595ba82b2edd8005736e0db5b937600187eb9b70000bd30660e2a2000f359e, 0x6e4e0c002f8a0ca2d53548ab28794229bb3740d722aca8ab2d6ad7970a001c1aba5795cd53261ab2be10f28b53740dc20005d348e872804c3522acd736e1509542ba6e4a6ecdd566dcb956d2fba8b5b70d27d5c14a9c1800, 0xaaca194ca1e0014ee8227f50c001c1b725f141945aa6a43522acb7343ca12cda82a214068d286532af18853b5aa878002804c35cdb82ba6e6dc9b900061983c11d9e1aaba5b8b2a6ece0c6a800706e11c2a804c35cdb8373, 0xab3659423720003558660f046ca90f59c6e4be28350e54d522acb7350966ecb2825a34058da9943c00140261a91566b9aa8575559432996e40018660f5e05457a023654355c1d9d43c8780021ea1ca0130d48ab35cd542ba, 0x559555c4800a7151154536a9940d6aabbac8b4ea3b86a434995b2cf59765ecfb886ed5b545292a46e1800296b12e1dc400058eb7d5f2d6aeae1c00385582e180056eadab8dc2800a2540d71a91b10e1000522a26ac5bb000, 0x46d05c4a9b714a9aaca8450566dc4800a6b89545d035794129b61a6834f6b9b705f6e193c547550ab2aab8a00087a9a8d561d4c145d36c34d06972ebc4ac3011d9c6e4a9a8353dae6dc15d3765f6a19c229d70c9e2a3aa8, 0x1866853890007986ab0e61983c11a1ea6b47a986255174ba9b2ebc34e2401a4251d5cdb8589adcae97dae1a0944e8929d71751d632c2ac887800282559555c5800c0f82401af40060010f5351aac3a9828ba6d86a9730c, 0x6acd9db33576d2139ac8616751a1b59963140013a1e53ca0030cd1957587d10a210008786ab0e61808e9ad1ea60a2e975365d6d02cba8450566da0000516a996b573b135b95d340524e35a0000712dc2a0e1e54986a85b8d, 0xa06a50c500061983c118d561c879a02f0654544c5523672dbd5d0d50008791082361983da032a1aac3945b6d3155cda1501a7ca995e28a546cf1c5972b2ed0c7e8a068cd1da4b4b3caadda6858228d39b2b516a40eda9b55, 0xa454114b2cd0003555da72a466298660fa60bc17a1e5640a5910d134f2a357c1e50015f90f2cdb3a8840057eaf8b250f0001aaaed39523314c3307d305e0bd29d1e5549676822eb51b4d0f2800afb4e964aa4a7679400512, 0x3283f59e83b072e80261106f20e2c6d1f3b48ec9bb7687ca349650671e0003815516621c9f9403549d0b69411f4c605a0d76702088062e1723f47734a47676a5438e000be30d28a68343951b8d000a357c27b4f35f9a0000, 0xad7575482cd0007986aabb4e548cc530cc1f4c1781515e808d952ba3cab3546d0661aa999bd486814e94a2a4546e369dd5d5214adbdac771c5c9a1b4771e18c353903ca0001d3f57200001d09b27e2e0380872805b4d558c, 0x3cc3553930cc1e08e985235e0ca8a89e5a1ca0130b776f156555221b36aa2b637a6f8c3dc03823ca0016c2aab368840030cc1e355395305e0bd011b2aa46aecc51e559b4ea9fb40521442b5ae2c334893ca213ca0014a2a3, 0x442e58002bba215ad70d8ab1ab5aacaaa50566dca0003ca3555db0cc1e08d5d38f728e56acaaa55166dc780054ca02833950007946aabba6b895c9a8ba0940e9729d7280029ad2fc4ae4c0032aa6b89545d04a06a95c7800, 0x10e1c09f89b2aa2e0c99941fa1302c0b45e4e64bb39a00021c5b0b307a409933815e21c4c5ae00d2e61cc80004af51cc0003ca3555db0c046e51cb2a6a0ca029ab935174da89503a5d86970aeb682a6e8f5885ace5000559, 0x51f4894ca9db3ae7c001e63ca3558660f046e5195535a3d89401a8b484a3a9b56c7345c997318736cd09f39c6a282dceb9e17ed95819ff728000ab27435ce78001a73e0e74001a741682c0009b09ae70001401aee6c00140, 0x72960dcfb2aa6ae4c01a8b51d4bac4aeb71e0006aa7271ee52c19e561808dcfad672b6269ab935d6a2e9739f000e3cf28d5577522acaaab3756141501a3544145a8c5f14d53b27dafb4e9cfb1b57f48964d9db38a6dcf800, 0x3acd343191473ed49a9ba194ae8c0035805ce840003a7e8e7c0030c1aa9c95db8f31540d51d83549571ca60f046bae9732a72b52168d3b574d09ca00068546b0cb42001625472d6b2f561553940007946aa7261983c11b8f, 0xa7408c001e671e7946aa72576c3307823a2540d523946e2bc1953955e8d0aa42ba6034ed432d55f141abeb0d66ee8cb932e630cd09f0c073882cff39e6cac0cf8a7200069cff1fe000500600c00007996aabb6863f450347, 0x1fa281a39cd69a4519a34e6a4d4d069106aad988eb5749a79658272618000051074e40017610720e00043c463ca001522a5a863540051e5e1828a8809c1e024000231aaaecf2b8f4e4a2f0caf8a6b86d3095aa7ad053eaa3, 0x388f59ba3d8928f75af9217c0f88000b380cf80002ec242484000b3818f74000a71233d1ec00010e5005cbd60005005dbd400069cc98ea7a4000c98b334e12dd2000166c8dca000280351c78002da9d04132a000ddd45b43, 0xa1aa2f0d51459aa514858ba3eac54d3716eede1861727c4cb9bd16e700e09f60003cd419bc377a86a8da08d5a1b86aaed1452147dbb294b17570b932e666c60b739b1dccd19513e71ee518d39cc5ce01a8ba47a44b5ea1e7, 0x3547311512c87d080001e66f6de99bb0d66afd647407000029343f500008e835431aaa8d433417d9448c556f5c6fd5be535a6d869f60003ccde9bbb786f8c3dc03826f8002c158361cfd4001e604750d51d5d6823568328d, 0x2da50a850002aa5b4a614c0002d8b687b0f60025b0439d33c27ccfb0002d8b68729f20001d3e79e00001d0707693a40003c08610c000b601429a5b0001662e197c7f00021e1fc3f000799bd37b80ec3c9bc2080e0013a16d, 0x1b45ca1fb550b0441a383b6a71fdabb6609ccea7dd83b412fc8543f0000288510a000bb08510a00021e265a00001eca653e92d5debc41cb060005b1aa1195e00015535456ebb8005f01ce8541ca7c000598b883907000155, 0x1b7690002ec1b636c0000a209688002ec208410000b3805008000b60142ac5580001493d2780001208e7f4812cd20400155354598b3000280c2ed08002aa45a7d8003cc08e8a2615f0a2c04c0766ec358796e6664b01e899, 0x9fd69cb341cb4942abbc37b4c0005b1aa12969c0010a15700a1f5a42cd072d30002aa382d28005d83807000041acd07ecfb0474517c39b6a22fc435a11dd81404c8121493c55c02b4569238c1c2f1204001552f05e000155, 0xa290fe9ab93516c3a975895d6e4c001e604745004c0766ec3530af851744a1f9e866a835cdb346a23f45f972630e7240da5b4c5343dc1cb4942abbc3787e0004d94d29a00106823a28be1cdb5117ecd0430fdb423b804da6, 0x4e85005c13f13621c1d070354730ca0fd098cf41c03b0724b1d05a94556a800155166078438b56102d19327367a0ec1cba02696a2d48003545b51b1d587b6a0002ec2684d0005355174db0d2786834f151c3f00002603823, 0x13e0001d2ef5ec5a4440246a02eda7b7f13a27d9e82400145a8babdb580009f95513621cd38b33265b4d500aa2c3e8a0b182dc3b85a04d4b2d28259e7b56df6d5800a6b4da8b27a4f07311557cafe7553123691b6ac0016d, 0x4e8af5a8504a30a2ad70004e85ca9ad43a0b4f312dabb58af5a85ad00026cd38702aa2cc4393f2806a8051722823e98c0b422c35d918fb0498b85c8ee694134b722a4b227ebead53ae8de53350000028d516d4c48d8eac8d, 0x2584d1d022a46d0f6d700010e5549f80a3549d0b69401665c98c0fa16835d9c0821d78b8a08ee694c68b7535a6d869a0e1db5aa8c632a2a0f40ed75066e0a191592e67945149290b1b6293423b3b50fa4712115101ad6800, 0xabb6c00053561b4eb12c3f5175f68918ab54c06d6dafb60000a00870e02e09f89b2db4e15d54da6b50e82d3c57a9ea8b5abaf85c8ca0fd0996b8883793ab6bc001401704fc4d8870741c0d51941fa280261cd67a0e01d839, 0x5169ea895b25c36aada58db6ab02da0004e8d42da800c14bcd5f524590ae707d90b66abeacdb40016cd72ae6b356cc0058fb32bad72590b66002bf57c5a56c8002f8546d06aee1a5214aed8800a7408ed8505a60bb551a9a, 0x141aa154354740e9d27db68002da5b8a0cfb13ed037d80016a8237276dadba7dafcbe13cdb80007999bb0db545c99716e66a27edb8004e827c4f800a246296253cb6c00004823a74fb186c077276c1782615f16c682d3c, 0x1dccd09f39cc5ccd6dd3a43896ed1bc8d25af4a4ec5c08cd901495e1caf642300004af65ec80027e26c728e500003014829000d602304600021e2e45c0009d0ebdbb0002ccab0705fd6e80009b27e3b6dc8004fa9e57c5b8, 0x1cad5cae84e7b32599d1b308c00043c4b7b2000ab0b81364fc598871dcbc41d8fa07a6499309a6ba5bc80b7e222d203895d430f40ae80004af41e800027e4d4728003cd6dd6ad7e5a74f15254aa76cdd86b2eb72c60b739b, 0x6a40ec1cb5341ad54be366258d5cae84e92cd159d1b3b06f66d0131896000f35b4b6ecdd86ad5afcb4e9e5b8a2540cc5342582a9151d14a23574231726863f450347692d342c05c228cd1a73516a40eda9a0d6aa5f1b312c, 0xa7402603b3761aa915198a6854ee81341abb4530d43f4c34ae2597265cccd8c16e736cd1ca39c66ad4496da617e5343dc1cb4942abbc3729a000f326104662a8a27a01301d9bb0d6863f450347692d342c05c228cd1a7351, 0xa73505a0d5da2986a1fa61a5712cb932e666c60b739b1dccd1ca31a66a995d212d7a4f527eb644613fa2e90a29a00043c5d8ba00011becb696dc2357da755f8a6d05a790fd3d2615f0534001e6046fb2da5b7afd4482357d, 0x4c2a369852f61cfb0002f8a6a984a6800046fb2da5b708d4eabe94d89741545c3f5f09842300029a08df6046a74026da40754740945d14b616c530c4b00079811becb696dc2357da7402603b3729ab4a9e2a4546629a1502, 0x897591875b0b20118002afab2a117259bb600028180980ea98c52a4546e4ea0aafb20c395cd89b4c00282d1431560c00046a7a53404c07a90a9811a8ba0b451f6524b6312e9d30e4f367aa7a9c7d8002c8db3896000a6a8b, 0x314a8ed355db696d00029e535676da00001312ec8d89600df1722f8b34a12d3000a6b45a8c28b87e002b03937d8002af5b25a6e4c0000904611aa453d54d01ca6beca2540ec1da6a789eaa7d7f5230fd6958d4c2b0292393, 0x476d2dc44bb22c0172590b796f6aee15c2ca8e86617b7cdf30c5895816f40050ca9b5313edbe000a8aa32d4a74a8da0d0da08a2f0d2b1a2947d485bd000a3546534b780018759e538ba6aed9d5356e00004600c08e81d83, 0x5c8b62cd529509704002f0013522df5bf5f09eabfdb25a4bcf07d916008cd725c0000025be280b1312edf80061d679662e9aff675655be000024042be4ed49225db361d566cf5905d2b9ec780800183f08e1408c01ab8809, 0x6f963403000b22c017259a51769ae158e00011811e0f00d6f682dc1010a2d3e548b7d7030caf8c374eac8a87682c02c7a9bb8563803000c32b616d529b84000235165e008ec1d120134f1c9af3c1e022df5c0b22b8580282, 0x6836f4002f0047416dc046c1ebd28a006013582d92d35855f5692c0abf6355eb7ca0d6d000023a2802625d91a68c01be2e45b166ac6ada08c0000482308cfb21faf05e783c0353cb696e225d91600b92cd58ea294d16c2da, 0x23e5b9cd8ee668ca89f394634e7317335748f49ea1e742d3d1b2374b8491ed2cfd90059523800326594b280010f14ee100027e47c8f8006863f45034769a451a71bb6a4d4c883556ccd5d26a5b961704002f8b1b4ad4961a, 0x5c0a5ac6a92a1af898624700145282dc1ab150954be2a8af8800376a456755adc4000a1a89a96b86002b6540521704001e604745282806012be28330d66f01d5eb6fb7aa417050ca26d02beac04ef5fae09729f6cb999b18, 0xafab49f100048ea2f0ce1b6820257c37c518bc011db8b1d83d402f4a909f6beb0cb875bca6d60abeb494600000c08d5ed6fb82a4ae258d5c0c30002f000c02411d05a296e02360f5e96d1cad4848e98546b7c4fb706e1dc4, 0x686e70b931851800043b08b1c00186b4d27c0f5068da9f6d54f412c0a2450503576a66edb31e54b768a5828c00008d23d35517416985b848e00003009046bc123a8b5f0a32a1d3c29aaf53e3e25e69db07dbeb1c91c0055f, 0x474512380601341a9a40757ac359bab7b7adbe90a905c143289a8c68ee78b95b565cccd8c277736cd09f3946fce90ee20b7a4916543644600be533f6340d666d2300009d0ab1a034000012bf67ec0000602f05e0014658e, 0x6cad45a903b072d4d06b2e6aa62db311d6ae1392db45691119112fd90524c0a24f6b76d631c46000554b6945b6a0001e0140280005c482904000c9887519118001841c25222328c00064cc598b00079adc53008d6d1cad48, 0xa616d130b7808ce56a4023a2891c03009b86dbd430d554542e2317265cccd8c16e7363b99a32a27ce518d62e7008ac8f3d4b853d13936f000799be2a2abaa4ac6a96b82de1bbe056863f45034668ed25a5b4d0d24519a34e, 0x7b171ee43e01bc486e4bddb9569c3dc3eb960004d949b94000598b883d724001551bc378000b62da6a93a6050e823d82dc80000285b0b320a292035c70004fc975c600026cb65c500150a234630015beb729288c000f35b8, 0xb88000aa8871683f4b90eea8714d9e5cb000d06aee1a521636952e1b8a00121b2a07a369a9914486000035c54871fc8a0fd1b4e90b916e73621ad0b33631719c05ba738f4ae5b74486000f35b44c2de004b7cc0a01811a2b, 0x69a451a73666a44412e355960d5c205ccb9e118002a30bad8ee6dceb9e0005b16d0e97380003a7c9734000b6014286e60000781002000065c4f99a318c5ce6d99b9465401ae35c148e08c6aaa252d42eaedc488c47915dcb, 0xabb42d51a300016e123809047452982306f811b0ce1b682a8d4950bb1aa40230003cd6e298046b68e56a460504745123806012df1bbb784c3705b7c6348771551b0c5249fec6a90aad42d40d46b885c9a18fd140d1d8c9cd, 0x6863f450347692759a68580ba4519a34e6a2d481d8396a6835aab66258d5c273d968ace898da00f66fca653eb9b6d00016d37e6fc00247460a8adc00601208dbe30cadf6fd5ed4850cdbc00243520c300058da54b8521800, 0xa094ed3f2f80476fec71146681602e3520760e5a9a0d9f6d54be5c46d8d989605163275a3fb572ba1392dbd968acea5e9314916824387b2994f8ae80017026c9f87007d7100008716b6fc0030d01301d7c605046a8d9e172, 0x66f52295ad5afb6d2ac541508aa6a295d68ee78b94fb65cccd8c16e7363b99a394634df99aa65748711e93d448b2067eca06c8600b295e6bf20db00ae2ba000aa980300000ae8fd7385c98c15d0007999bb0d01301d512bd, 0x525635be50657b41289a964ca00178046b7091c030090468c15136f5f14195ed04a769f8aeb0c80f58179e0fb22c0172284b34574001e608c91d182a200cdbe832bda094ed3f2f85e1816dc00904769b07af4ac0e5603b0d, 0x69e9d4269ad65a3fa120c799a572354662f7740000872802e05989b5d4ba6999941fa2803685816acf4418ee09ecb4389902ecdaae20005ad01ea455f58f6d00013f25f20c000b85e5204005b24f4dbc00619c34d054539a, 0xae8aac190005740c953cba4d892acbcad5086ea8edd50000941e4a47e60c819000ba755153dd4000a9151d57ba60015ea2c39f746455244b2c1a8bdd200141289a97ba20005c09b10e2cc381401aece07733d16e3acb7154, 0xa6150d8254200281370c3d86ab9d5aabaa392950ba6ca914ae06a8344a90e08574a7d4f60aba80caeb1b63bd2b6cba4c50947419000afb756ba2d255751aeb000aecc0172575b34b96ba2d5accaa954573baa002ea832, 0xa513de75904142421ff8a10009150b9bd51b21a4a24c52f49e81000ab557547252ae6dc28161ec340c945aa1575452ebd8ab16b8419000a29475701bd51b49e56a4cbae0028128bae6a3aa0a97a26a368eaa1a654d1592a1, 0x576aea9fd1252a7d8000252a436045b2b3f0c1c6bb2321ee30fbd5d3e9569473a24a540a8eabb574330ffd71a7f4054ae1986085850d8c4d635275908a476014f1f64ad3b850800a2948d5a1080003621808b13834c4a8ac, 0x1b040010aef5ec5a4453071162746b95469e44c269ad282c8c87b8c3ef8b8b63543f156aaea8e174271a510e0de3f0d621f7445484330b1d8d792919a352dd1be8a13ed4528eceba4c930dd21590c284002e15c763275800, 0x5b2aac1355776431c508000180981300051d44a90d26566ad70359ea458214be0ac1975b07610c267d80038951756aaea8e43e94a80d0ba6ca914add4c0d44a90a84c10a7d4f60ab2f7591f9de4d9230760000780945b822, 0x2d22283795210cc2c458fc22cd78b909d20035caa34f226134a0b2321e2e84e34ac5c915d11ad7186a5beb742d8d50fc19a3ef574d655a43ecad7c8120647d1473896c8285459f117e3b1456153ecb8d4aa3db195169d4d1, 0x6163f08b35e174271a52457446a5beb743346b2ad21f656be4090323e8a39c4a8b3e22fd45501a174d952295c0d4ee89429c109f915abbc1559ab04a058e9fca4875b1906c4a8db9b8ffc798950004385b82204236177af6, 0x3ec001470d8a3aaec661ffa74a56c5c303ecb8069d8c3ec000840eca656714c1f600145291ab21d80005b8221b0400458215ec275779691ae5504517269e44f1716c6a87e0269ad282c8c87b8c3ef57450dd121c1bca9086, 0x138d28870fc35887dd1086616459af2523346a5ba37d48a0c850dd112a7d983d289b93ae8158ba3ab815d8cc3ff632180d3064002935289d737000606c1182abea77a76a929d2bba3a93982b07001404fb28d49d4da569ba, 0x25545d36a4ca2971d2712a0006c51da5137275a79b174e5702bb1987fec64301a62540006f2a40886c08b6562dc800215ec275779691ae5504517269e44f1716c6a87e0269ad282c8c87b8c3ef574fa55a51cbe4090ba, 0x158000108221b0bbd7b1691145c84589d16e4006b95469e44ca0b2321ee888706f1f86b15e12ead2ffc3a89014d22853000ba34895ab07000e2545d5aabaa3971a9558b63281d0b5822869ca78577598fb000af95f5608a1, 0x2278b8b63543f0134d694164643dc61f77122fcf886f2a4caeae9f45160caad28e12b81b0460a3ed0a690d12174271a510e1f86b10fba210cc2c8b35e4a4668d4b74b1834c564e4208c1d4550b54829aa0d3b576b516ad66]
private def c_0_2 : List Nat := [0x3f156aaea8e7121bca932b3e80c84ae06c118285d09c6944387e1ac43ee884330b22cd792919a5167c45f9f6a250a4562974d63527210414d5069dabb5a8b56b30210002dc110d820022c10af613abbcb48d72a8228b934f, 0x1d6551a7a7521e137173a235a5b05cb316a812d049f06fad919db414a47090fdd0ba55bc10ae30420028a56f51c086933060420005b8221b040010aef5ec5a4451721162746b95469e44c269ad282c8c87b8c3ef8b8b6354, 0x1ea22c002740de1bc001e9548a89114a19ac714ccd5d0de0015b821b120c80013f1702d84d94010e1c059d145d4ba699a8b53d40e9159eb3ea6aadd0bc35710b81721f45047696e1ae3b9918fe670cb59eb4a3582dc430bf, 0xde001a18fd2280eda74816aad5c503496a2d1da9b6609cce987b5c68cd95ec86f12a1bc001561ec254001e66863f48a03b69d205aab57140d25a8b476a6d982733a072d1587b5c68cd9561b4c4715f437bd911622c001a7, 0x9990dccb06f0006a85b16d2aa2e059e0542a56c4607428b06446000074fc456000c0a6c8e9dcf9375e0530001fa45111343076d3a40b556ae281a4b5168ed4db304e674c3dae3466cb8670d3410baa8c379b233f7366b35b, 0x6863f5a7481228d4d87b471418670d3410de395ec9b23a6299b583606c001ac03606c000f30fd228889a183b69d205aab57140d25a8b476a6d982733a072d1587b5c68cd970ce1a6821755186f7428d4533d9158465ad88c, 0x5154195ec83a0944eda52406567690b0d66e22c1b57e06c001a3b431fad3a409146a6d998cd214d4a8ab003b6aad5c503496a21399d11061ecd30ce1a682a8c1b54c142396c6bd93b61ea5f86f96c0d8000878141bc001e6, 0xb7091c03009046bc0aee19c34d059e1724cb69b07af46df5801b2616f95bc1b0003cc11adc00900c57523e19c34d059e1724cb69811af0c1ebd1b7d6072b521a18fd2280eda74816aad5c503496a2d1da9b6609cd2187858, 0x5e783c04548b7d5fd56d915a5665722330100000302306d50d5ed3ca0a0270ca8a4f09e9b7d7fb6f45d780085e783c2300048e01804db808c0da9ad36a5cdc712ab55d745e82513544a5ac4c07a7ae22cbd565040d800046, 0x4c301db7d245e76df07dbe8960180024708d4d80302306d50d5ed3c010be03d276b64f896980600002523846a6cdf011836a79416a1806a916fae02ad50164521d995b01e80024708d4d97802306d4f282d4300c0253d36f, 0x2da9d0ea83600079b02806012a38ad5154854917802301158179e0f8976cd8757bb3d64174ae7b1e020001e6c0a01804a8e2b5455215245e16fa25e0f5e8e4ed92bd5a6f880400001208d23836a874169e046a6cbc00314d, 0xafa0140000800c0168007a00800002003c1e00c001e600c02411e052b4a3a8aa420101e9f656057b6c9f12d3010000f323464a0d82307a61ecd845c8b0f400005262116000f304606c8d1929242690ec3d0003548d823000, 0xa6a01811a8bc4a016b3242b5801400008a6aa2e9b0044f49e2bf8050007980300901000d475350460103d242adf45402d3c14d4c1b8a8bc4b4b8c55c356a0100000861d67a97ae951b4b8530000114d5b7db2a60bb569aca, 0x538ab2a3823000c6ea357b51208c0053dacb5fd5dab44ef44a81808b10a9548d4e0120028950352a0200028e9b801800321008a8d52d5c00a00302d07008000f302300c0200180400b4c28c5be485598018003cc01004003, 0x708c6ea361caf6b6d6bd995f8d358113e0468345300027e49c118000074d69b61aacd4f54c00900c08d3bd6356567d5a2e96e15ba90afb58387aa6291012002b353da2a08d52d03576adab9b70add485592fb58367f0f545, 0x5655ceb1abba754fd4d54763cc6d4ba8fad82e800003acd4f69ad36c340154c00601229a81abb56d5cdb856eacb485592fb58367f0f545538ab2a380900000cf356663f4f51a325530a96822ba578ae2b9d6cac74495a31d, 0x54b4115d573ac6ad2cf8d8ad8afd8dd47af6a68768ba00079952a3464b456b628757f5196bd995f8d358113e0468347680051ca569458b5c03600056663f4f45d59f5695ceb2aba4f3746a2d3aa2aab143d7b174002b353d, 0x1ea000b6a743bc3b40028da2b59801321ab6a886c2ba6415169d28555954abdad61b00028ad66ac746d3bb1ba8d5ed40ae75ad6646c000c0b81f04802c140080053d174c86842a254b56c5d0000075998f809a7b4d54c0ba, 0x51d4a275d8b5c163082547524a4093d736e0aeb0f2a1c34360002bb5694fecfab224e000019e6a7a8d192a985b0b698059b1da3d47b279acaad2cfae86525c99716e66c3fa46104000029360fe0015169d2ac1ec000d523f, 0x27e554b69401362cd3a15634e0783828e5f0af00428ba5147a75a98b174d1702b8569632cfb292e43e8a0b181ae2d0410cd6461359c1001f66b869a057250c0ff9450015cea0aba20800001809174a368ad66a7b4d46c298, 0x530dc2cfafb71787aa3a9c17400001d66a7b4d4048ba51b4546c2a552a57551b21a8ea614731ba5162d6c17056567e992b4c349ddb85445f602400563a369dcb80000074569ed5c5304115a145b3f4ed59563a369dcae800, 0xae758d5dab459567d4c0a654b40e9fa8b544c845300001358d692caa7b4d684546ab989590805546a3542d3aa36b3940d9314c0029ed35acc02545e25a6d8685d57357740c042a514d42004800006ae95950454b40c022bb, 0xa6a5c284625a3a015468d800000c04d3da6a2995d2b21b167d4c170a114eeae6255a0b51690056435fd5199fa8b655428a600181683a834f3514cf80054a010aea8b2e0002adb21544574002b45995946c0000060269ed35, 0x3640029aa8b4f54dabfa7835200001d3d14c3614c009a6a6a69b19f4f49e2bf99f00000d4c505a28018cfd88b3eb096557f33e00145d05a2947546d0433f67d652e853558e9154458ca9ea31a9000b314e57fa9cb48cf800, 0xa254855b1f400141a9ad36c34d0404a9ca86ad2b9b70adcae97db2450ce18f800057d370e280000a1e8cf800b655f5698a600000e9e80914c3614c19f1aa6a682d14a3aa8950296a44a34031b2aff53169809000b2960586, 0x9952958da28b81290004a54168a29a52557532800a2a91d59286a815b147a52000ae95e56248e0029a87a2e14211a80000602564535a6d868cfb4138a7c0fb1f000167ec41f4a283b2b9abba07449489f6000a4970d43, 0x16812c1c0d75fc3f4b90ea6c8ce0410eb6318b8b01612c55c57a00016626c4eaf300026c9f8dd54200043c5152e0009f92650a000f304606c3b47aa6561e4d09dc404ca000f30f51da1181b08b1fd23d328005d148929252, 0x10c5c9b2b1850af490620ac5cdd10b22052ea857e1ef60f3b5870af1160003843561c000ab1ed60e000ab1ef3de000f320d27ccd07e9726318b922a0b5e71a267af45f8000b6a742805583803a10e2ccd39aa2aa64c4db26, 0x140d19a3b576a676db2b6649a94d8f197373385ad9f39773953388b0009d0dc9b90009d0ab19732e000f7cb3214c78000878907bc0013f24048000287538a1974a8d4fa7a045a0d7363b99a32a27cd46dd0fd74882cff0d6, 0xcf80095914553ea8d46a94acfd86116c7e82d14538a42ae88b00000c04ac83e14553ea8d46a94ac359fa6ab828a52821091ea1573adca194e28fa89531542d7ab2996cd08b61e5b99992007a2646d1726aad3488114, 0xbb09e93d0005b53a1e2652000d52414ce00001a982e152929000a28b3084573ac8ae8f9800594b00d95b2598b0ac21b200000d602ca59167cd92e957d616759b2000024531f0116af8015289d61eac5d065c0a36939f0, 0x53ea8eacaa8aad66d7daaa6e0e240061cab4d054c38800079801a67652a1eba0ed1ead78b932e2dc9bc7f4916e20000526f4de000b6a742802e09f89b10e0e8381aa3bc788ca0fd098cf41c03b0724f49dba04828fe2135e, 0x51ac7d3ed45a74a0d5e59250cb5d5059571200001d9f51ac7d3ed1fb09869c4389ad8ae94329fb0aa44aed451eca6141adbab36555029f00000dc42b6a74a7d51d5955155acdafb554dc14f800006e21c3ae3b0aada9d56b, 0x636ae95e342ab2b9eba0ed1ead78b932e2dc9bc7f49172600001a8d0129f4f81b2a51451692caa6b6c96659f6e2a7dc4a982e1421c600051ac7dc4d59636a3ea0556550e240028d63ee2551aa4ab151941ad7b26a79c4800, 0x6cc952570a3080f9dda0758140009f9554e85b45994034ed60c9887514a8cb91161f45058c1262dc35c770b4104c8d8d33869412c430eb1d44785da4e1138b9b23744411441415c7891c8213f100079801ac84ceca543546, 0x25042c665c791807c0000a21642c002ec21642c002ec2504a0000b603e07c0009b2fa5f40009b2fc5f80013f4e821c4d8b82801c01d16d16d869a0abba06a8d4538d7e26507e8a00987a4ddb190c6cf4e1af2220648b7b5d, 0x8fe07eacaaab250d41e8993126347f8ff000b49720ff0d6199ef8ff0000303306600064cc698d00064cc4989000aed6993e19834505a026ca830ffc2e86a0003842e85c000d3a02404000f35065135d4768f56050f04c81f, 0x8913d48544b00021e2b44800144a90ab6880001edb9b86ad45ed800574b481e871132c44c48630ce5f9ed80004af6cbf00007819c33800006b2acfe1a710b49295b2ae75015daa2ae340e89321526c7e0517e2bd6d46f17d, 0x1a894001a701a0340000c01a034001932e85d00000c0560ac000033cc916cfa6f4ceca68a31fada4792744b9b4242172b6a42a46a28f65b2896c9281b2b5d5505591fc782489e00009d0f01e00002d8d509012000108231, 0xc5cd91229e02cb054b28003cc914f45145744792744b9b42417a02b85d0555b174a428f09cc4844a235d6415000d60142250004fc9c9390008966d2102cb33e369978a325cb28002aa5b4a3c510002417a02b82a5d234369, 0xb3eb22d92d34a5419c65367263fd5d0527b7101c296507a1c44cb113121883397e1fe000019e6a296c9edaba59567f0d3885a494969a672dce6c773346544f8f426f6a36e9798fd74882cff2021a25c9b2b4f630f490639c, 0x1426c8f9d04a769dcf9800a29100f02913e140c762bbae67cc00291a8a3d96cd47538a82c9595502b6d8f9f000000da0b88c38a9493e1e6e0780002d55835f8d9000a0d454028062ca00001809a6a7c1652d2365452941f3, 0x8fef10f43332dcd5cb903d132369a39be2280eda9b669361390cb483e60013a1be37c000f330f41ae6c7733427d6e87eba469a5ca7dbd223cd914ba25718e4dea859788000060590b200043bc4726000c995c7180028a440, 0x286dae781c97aa000b69c9392000c9943286000c998f31e001552aeb2af10000033cc5969ad36c35452205281fe024291f370aaed5a503602a18f02a5548a4d90d47b0eaa9742eab2567ec22a865299ea040a2bc378bc17d, 0x3cd4518fab8488af2201e8666d70b717207a1c44c8da140d19a3b496aa63c3186d220450edb656a2d5c1db536cc13934b3a6908b5eaa2501c10029cce9666720ab9f7aa0013a1b582a000060530a60001e00e01c00001b6a, 0x7a44e5061ffc5cdd122a3c8d489446a128db3a58382c0870ba650aa7aa0001e02c058000384278da00001c488ac37669c6a2d11a8001553545a0b400027e26cc98dd1b94d86e80034e3c22b00034e8250480028033625800, 0x74882c43172b42d95a7b187a4479061ff49d8b9ba23c1551227b90a154000f322511a84a36ce960e0b021c2e9942a8550003cd4515c2bc8814da9ab1f7aac3d06b9b1dccd19513e896d46dd2f31fae9105a0910c5c9b2b18, 0x711872ae00664a8d2cfd38b115b18e9b2afcf545503d41a265970da9f6d54f435c248451a334737d1fdab83b6a6d95b304e674d2116a1986d2487899c99c2a8001561e23c4005145785b9cd8ee668ca89f44b6a36e9798fd, 0x63d5faa31970e6b6d6bce5b263dcf9a9a401550690cf408d08678000e10c9a100016c3486900010f0050000034e800f980034e3dc7b80000679a945141fe0269ad36881868b29f3574af15c573a06ad1e2547546d095229e, 0xb0e33c000ffa28ae15d573568f12a3abc1554a2ea809a6a6ca9d2a3548a7aae0cfa0d454a28cf0000f67db471b4451a9b6641a7a1aab574d22844c83b8fe1399d11035ed1526b466ca281a6b5ca28a349031f5c75b0edabf, 0x28a9f546920afb4e98faa354876d5fd5c63d518f99244a4c951a30289f659391283713c61e24f4753cd020000075754d59f712d78f98005755ce9ad06a2b46ca2970a94b558ed7d28a0028a2baae6ad15c2bcad95ad718cf, 0x4089f5469204255f69d31f546a90edabfab8c78f9c15248c951a49d8766704acd919e000f30da2294504c83b65c834f403d6aad5e3fcfb68ed4db304e6908b59d535154934501101feae15d573568f12a3a445794a2ea809, 0x546a90e255c9288d0f9d5d938a6994d9f408000d521d3e60013a1bd37a000f30ffa28ae15d573568f12a3abc1554a2ea809a6a0f50689965c36a7db553d0d7088114140d19a3c7f6ae0eda9b656cc9342733a6908b467945, 0x568f12a38cf668ca89f0fd2e4c631724542c8128351528ab590ed6bb2c8e9418cf000a5562d45474000f30034ceca5bd37b43ac3d37bf5920874001e6006dedbd2676524f49bc4143a000f30031fa5c98c39c4faa34ded3a, 0xa74c7d80aa5548a7d47abfa8f502aed7e550acaab2876e2b6ecfa0400164d65a9ba8ab6c0056b5656151d2e953e0013ed9f53edc51d000a0d4559128eba25c2ae3405474e9020003cc2aa945141ff75404d35574af15c573, 0x6544f99b5ba1fae9129172630f49ce62e6c86f50b49290c0ad9134271200012be8684001ac0416440004d8fd39c5c826b184a40011d25247400146b1f4fb5f55fd9f6e2949c4a52000ab15459353e0028a2044faa1946d7d, 0x65c36a7db556227a090062220450503473b71fdab9af076d4db324d09cc79a299782b285093a11585f9e20e430f311e5a4f4e52085600004af2de580032661cc3800326390720006b0558093c40007991a32551a5b9cdb34, 0xae6ac94fd4715941a8add143aa39a05322e1570c3d4915400302aa554742284a8a30e0028a2bbae6ac93ea86afa8e85629ca3e7830d0ac00079a8a28d63eafd4328f4faaeeb9573538a92a155a64a8d2e8b8907a1c506899, 0x54b51c7b20400051546a3a63eba5702e2b0a51400506a2a8754759f2e0c86ae29c28a00004ae85655cd5dab4158c7ec3a8d680b868351bafb4eab5aa563a5169d8cf000b817156b1580007f809a6b452940aa19e8115dab6, 0xa3f8690229c682e206c58651c8e800003b3f611c429240800293ae05c562ca28001543fc04d3519e515020cf0008118fae05c562d0200000600946b40a0d456bea989d767e9958b5698693bae0ae6dc17dd8c57587a9da92, 0x7ad55abc7f9f6d1da9b6609cd15a30a00d2cb838ae086c8950939978eef4ba1317890eceb1a08d84c40002578ef1c0009b2fe5fc0053aa8aaa555d57712000f328d668ca89f0fd2e4c61ce62e37a9150b49468000001d35, 0xabb476e1e1ac3cdc1c497f2621ccba4b64e46809880010eff8d00001323688a03b41a7a01eb556af1fe7db476a6d982733a68cd945011069a1c4cbc1528738dccc6602867029bc47dc5d0001e6132834f411035e3688a03b, 0x76d4db2d946ccb612684e674d2098d0139aa9ea31746988e141c3b93a255124dd95268cba000354891120002e8f56a3974000b31685797aa0014e2a0aae5d0000991b44501da0d3d00f5aab578ff3eda3b536cc1399d290, 0xa3aa34a28091ff4f2e1a7dafb462ead35474b8148522541420ba59f5a2875b8a98a8d55ae0aa72e8000019e6a3aa3570522540a42e1a7d5395754c325468d001ea0d132cb86d4fb6aa7a1ae1202484505034668f1fdabb02, 0x3a6749130570000e9fc22600079801a26424e861b1b87d015de412a266f642b8005d84a89500004af21e400007815c2b800074fddf40006b90ee4e89544d376549a344c0014929c547636a2ad643aa0ecb3d500000c550cf, 0x9f6490350a039ac082bd57b36a9c2b8003ccd004c8da2280ed9720d3d00f5aab578ff3eda3b536cc139a433a2206bda2b466ca280369206b8ba146a7da78a0ea2a9e0aed311c43b93a255124dd95268c2b800afb5faa3057, 0x5d0a6970a92a454870f29653cdc1c48cf000ba54e521c39879712946e1489c4aa019e0014b2a0a44254001e61543feea809a6a33e9e518a3a9f546dc328a5d17429aa44b8171296a10f56aeb25468a39a056cb1a0f506899, 0x946d99121a309c96d31b3a3a21de289d29042acd18001662e2109d20005b45b1400ec1dc000760ee1d6b907600122a5ea4f3a3238e88003548e4d18005c0b8ab658da42a9cba1740014168a29e5255570e17400033ecfd88, 0x2cb70c0280653033d6ad7e468c94c52bca305147fdd5a8caacba5225d0ba91d593a42a4153a94a715ccd1a0d6684f87e972630e73175bb48a8de510cf0007a19996e2e40f44c8da140d1da4b553164408a1df6a2d5c1db53, 0x502a5aa31d1000a69482042e8000550573154d69b61a2ca3feea809b865155e09519ed04fa29c5465d2912e847567d482d1a8151953aabaaa33c000095c08eac6a9a5acb1ea0556a8ca9cba000006798048aa0af4d69b61a, 0x26cac204000798b93431fa281a3b4937cd348a34e6a2d481db536aad9a49b5709c865a41f4000a514f5213be0014929cb1074c0027f314d04fa29c5465d0e8ae0b0ea8143546502aaeaa9d100162ac6d845acba2ab587, 0x6e0aee8c2265035191ca2b5d57091288d424e84f6ba1000558d38871e07b4f74539bc84cf68000e0049d08000742205e1525f2cadd9424024045a08120000f0088110009cad2cf48eae317500028031d1c800aa955554a26, 0x6dcae8b280000679a9a857a6d868b28aa1ff7540498a19e74402806530c951a1d33be7d1973336305b9cdb3427ce518d39cc5c939d23d223cf51cf2046c8e870e0cf0007989f20b6ca915cdb516543b8b2a7fa6b4db0d61e, 0xad95015fa8f63633c00003a28b20762a8601651328cf00000c048575903fe9ad3633e7170d3413ecba54e521a0b51d5a573adc5947632453f40c550001fe2a82b8cfa0b51e202e15c45955a2aab0eba2c25925b015c00573, 0xabaa694823a1fe00001ac819f67d5929aae67449387a54aa8eae0cf000a715a104a845c03d0cf00000c550090aeb207fd14a50afa8a88b51ac7d1a8cfa8e744762bab3ea194e2a2aba22c00573a80ad14d59f3a20028a0cf, 0xade2a800003a6a15d45d36c3402712a35682b22a1c4063eb8c45d6e714a4455000576ad1c208b00000c048575902a8458ffa0ac843d50651a5158fabe5c15b2c32b20ae0000188b1540242bac8a6a33e8ea8d28a8d55f1d3, 0x5394d42be25516cf0b9343140d2c2c34d1fa451a95366ce3fecfa1dadee691d127000ba03698f6d43fc00526a4e33c678005c4b8eb78cf00000e9a8575174db0d625012b211ab4115433d9e29c2e567ee22e8a43489712e3, 0x4eb8b85c90e1f86b1a502808334662894151098208000780700e0001705584d8872802cc5b0701aece07733d16e3ac4e9542dcd3d3ae2e2d8d50f88bf1fa5c97f10f10ccb4269ad66212dba3a28562c461ce6024100fb000, 0x6a87c45fd034562199684d35acc425b7d1fa5c97f10f7444387e1ac134d29712e1a2748ac62b551d4558352e531620fb01c3f6104093b6186104000701362cc4395627ed605b140a265b84d0d76703b99e8b71d6274aa34f, 0x823500480034e8146a00010e2cc4d8702803b99e89d1aece05b8eb2a85b9a7a75c5c5b1aa04d35b40c5f9f1083486148d4a274895a8410004fcab0b813621ca00b30e00e85b0d76703b99e8b71d6274aa16e69e9d71716c, 0x1f84f81e871132d9c2c0ff20800145a0bb7ee75b28da4187fdcdb036a22fc7e0003cc15e9a8aa6df75545d36c3589404d6019e49da0e1cc3c36192a3451cdc28ad6f31477c4adc344ce256ad7ea8caad53d6ca7068d0693e, 0xbaa0269e54763e41142282b362e8458fc6bc4f8b932e0120029a857c4a2a9b7809a78c7d45c405c74d88261aae75b85d2917142e800057a6a2a9b7a8ba6d86b12809208a8e81abbae6db45d00900000f0d3883c04115a59f, 0xc3510004e255dcc7d582e30ae2aaa38ba00940d212bc576d054e58820843aa2927000ab56cd9621c00161d64582410001e6548a8e843414842e800535352dbedb8aa000a1141300b36a982b8000074d42ba8bc4b4d85536f, 0x102101b587e0002cc5c4233ec000019502f668c3f1e06c0310620000741c1de1e00002d8b687e0fc0001d3f9346000aa97b2f6000aa96d2a0540005451ecab6ac96c000aed5e104a8a3d95690eab2a708200000679a9ad36, 0x34e81c3f000007869a0a9c5a7542a3ae207a8344c8da9f6d54c69e80a23943706b228281a3b193b71fdab83b6a6d98272634d4ce86207e346704ea204972814370000144150280010f129020002da704e08000fc6dcfb4b3, 0x208000019e6880c7d71ab0c3401281a42578aed5b341a08412c6d8851ea70b62c3ac8b4ea3d505596deaaae4aeaa983739b6684f9a88fd4161f86b1726cac610620a7398b9875bb48a8dc3f896954310000b63542584b000, 0x666c614295eb6a5e0b739b1dccd1ca31a874cd5273a423d6964549e52e93dc6474208000f3005484310000033cc49e9ad36c3510004dac63eac0622936022ea842bc570ae921341116c5c8231ba8d5655788b000b0d8ea47, 0x3cccdd86ab0880a8d48b21a8e909c6d5954ca26bad46b6ea4ec6407b10ad16656daff8895d6215f6411a18fd140d1da49be69a4519a34e6a2d481db5365cd55b34966ae1390cb48346000f32a3642909c6b3761a5c9f8b2e, 0x500438701704fc4dd38a88a9d5d54da6b50e82d3c57a9ea89503a2d5f149d46b565c8ca0fd0996b8883793b07600027f4ef542bfad0598e12c39d400000c62341546e35581a3a8e9fd3bad4aff589662b2b3e68c00003, 0x3e2ced31800a70aea9b2a3a9940d6aabd88cb1690d2656aafa9157e514b2e8a5875248e800538a88a9d5d54da6b4db0d3413b0a8ea65035aaaf6a3296a28a0903d6f3b00029ad14c4ab5562d21a4cb3d5f021aeb65d6b207, 0x7246b8fc62e1728dd159ed848234513d85a10188292e000a8cfc4e05a00009f9402aa26c5999334e1c00f15654740d5ed36a6b896912b5a42b16b7a92b1ae68b91161f45058c0d7168c8c26b380963ecf38bf6fa091c91ae, 0x2da2d85c1aa2aa2903a47d9145816c8001441ce581580004fcaa99334e26c0f15628021c380b30154d69b61a682a8e81abda0cb56a35071f45058c12e1ae3b85a0c76461359c34a1fa12c7d8ea3ce5605bb0b6fad91ba024, 0x5aaaf6a35064c7460971723283f45004c39a1759e8833500e1791106f20ec1cb38724404c916f3d2e81aeb7e22296d9d3484445616cbb236a03cec0000741c1ac424764d68140550ad24cdb9b57e06d40000c0ac1580000a, 0x22c0f8c935d222ce81cb454e67a4389a86a8cbc28d05a6b4db0d3410baa8e83d181e0039463e40e8ec8ac1cc0ed0791d00010e500d38b303c26c5c13f0741c0ab358a9b5129c535a6d869a0aba54e762d7aa347541ea6503, 0xa0d2c0e61b50002e0381401365545995627e21d8433d0762d19310116a13cb7b7e22c0f8c935d222ce9978511445627199c4c60000f09b2aa5589f9a710e64c1d0702802d8b68b816612d8433d0762d19310116a13cb7b7e, 0x4448e9319b50e8f92498400512c2831cc0500000f0b828026caa95627e64c599a710e0e83816d096c219e83b168c98808b509e5bdbf11607c649ae9116749ccf4871350d50288397414169ad36c34d042eaa3a30ec8da840, 0x1728dd15ca63981d4a4c1e050000c994010e2ccaa8701365580f1a71704fc5b03a6b05b69ad36c34d0682aa3a0741e8c04b16ac219e8b40ba13c1d8390e2c987d1163245bc1f3a0202145399a8376d75aa37e3d24452db48, 0x9a79dbe9cc0ea51ea1c1e18e6d40013f2aa69c3814010e5b45b09b1702ccec54da894e29ad36c34d0682d14a30a8d4954ca06b569da96adb44c140a02e44587d14163035c770b418ec8c26b386943ecf38b7048df7171d7, 0xa42b7d67d970420840013f2805544d8b334e1c00f1d8a6a0a312d17a095369b61a682280b91161f45058c0d7168c8c26b381f679c5f824724df4f89ad36ad42a18d56766d40009b27e2d8b69551702cca00a02e43e85a318, 0x3545b4aa8b303c21c9f8b56102d193273398cf41d8397408a8962a352d532819353ae0ca90d2e561626d429c143620190002805545981e10e2d5840b464c9cd9e84f22cb14eed268984dceb800a9b50c6aa96a995bd62a07, 0xaf8b549aad379751c170280bb0f5e79b31b8ef8170000781501400034e64caa887166078d516d3b1536a2535a6d869a0828c4aa0a89d04a2e6d4258b5610cf45a03b072c99d02730424b1151cc0654f13d57c2696a010800, 0x3262ccd382e1fa12cb9350630df4269e705c000aa94010e2ccc98b5610cf45a06209ec98c212c05c0b8000b80e05545995628026c4393f6b064d8433d0762d42796f168c9880b7e22c0f8c935d222ce81cb457403ead4d7d, 0x646ce06641e80c3842780032669d8c2542e4280a99a869e0f800286a25486932bb56ca754dd9e0655f55f2c8add625615644feb1a89832000b5569d64064000b6a742806a8439cc6a00b8ca0fd454cf41d8397400b80009b, 0x4c412c754b836a000a00874e80e9ac1941407a4dd8627e8f9c2a935000b4d62ac4af83b0842edb10b20508000142d8a007027e9d0438b81364145203e09e5c8ca0fd0987a59eaf26cc5bc2a00027e5005c0b33263e8a08d7, 0x36a7555f07528f0783a0c111f084ebac8b10420c603d2dc3b84d26269522d1b021000bb6975303ae75c002b256d588eb8004e84fca01552da2d8050b332669e9c05457741aa6d7d3aa4d4b90fa2824982796e1ae2d191874, 0x2ac028439aa57c7543a94783c1d06088f8426301e96e1dc2693134a9168d8170004e8554b68b61702cc4d93f2ac028439aaa6b4db0d341a71512a69d8042aa02902ea0ca19c32a3a8e0c948a9370b44ec628aa1215050d7d, 0x57740d51d125234594538da1275d432c85276315f5882100b8e635026a0b8002741664fcb68b601421cd52ba57740dc6a863ab4482a02e26a5c87d14124c13cb70ee0e823d3134a9168d8170004e8554b68b61702cc4d93f, 0x1fa2802603f67a520e18750760e63ec1e74095447a3f9180fc001400e02e09f89b4e821c1d512a06ae980a8a3283f45004c3d26ec3133d386441f3cae0760e41f84072e0fc0000c07e0fc0016d4e95f4eaabaa6b4db0d341, 0x3554d69b61a682aee81aa3a24a468b021574c054538d05d425430a1a8eaa954300b367795305407e5c87d14124c13cb70ee0e823d3634a9188fc170004e85003813f13621cc996d1702cc050b6354a98ef61a68340d51994, 0xa2ca4e05513a44ae14ea99a5c0fe91d89590ac0279e2bab51d42282b36779af1721f45058c16e1ae2d191b1a4e29b0258ea9840fc0027a4f16cabfac809e00162547554b61572dcaf2b6ec903f0009d05993f2da2d805087, 0x1ae2d191a594c412c754bc07e00010d35a6d869a0abba2540d48aa305d5896aac507f4eea32aea8eb4d6257c0a9622c4ab405c001642cfa5c150002742da4fca01550142ccc99a7a6b4db0d34157740e8929158b6356aaa3, 0x46766a9e2a65755c4da8002da9d017535a6d869a0821c3b87eb0b70ae00febead35aa731a82bc57144a81aa3a8ec6d49d2271afc49a800a76c6d5e547a06a8c2a0004e85b49f9402aa0285999334e730eadaa2e43e8a096e, 0xc34d05518c667940e8c1cf2921d60f03f0005b53a535a6d869a0821c3a0bb0fb70ac35c0e603fafab556985454551d9f35026aaf157512a075d4daa91526a9a87523a615a9f8ad856148aca29905c000dab1636a0015ea84, 0x5acb794d5972ec0004d93f0e02e0439403266507e84c5e4280a9d35c4a160bb3d02920005993f2aa26d3a02e0425c87d318168136d683fa874169e1cfb564d40015527e5013a09b2da2d85c0b31f435d9c0b46301369ad36, 0x5264d4002d3576ab70fd45ad4c0561521a46ad89a8000434d69b61a6820b89a976a874169e6254f56b2be5aa05c000439403294d95185d54540ca4d14524a42c6d8a57d5f6be2d558ab4e9dd46a42af55aacf597756c3d9f, 0x5126ed0cd9a92d0dcbb0dc1e1515299d50e866212ce11443c0001551364fc5c0870e06a85b14034e6507e84c5e4649ae9101682258cc9295c23c5184084aeac081d500003008010000aa556b702ec0028251351e4d689503, 0x2ec0001d07017026c439402aa4fc59a7435464cb68b634e3f45a0fa328cf41d9e9098bc8b7b66324d7488b48072d15d00a0106ce0880381120babfd48a7b4d69b61a6820870ed504f4b4e82d0ea1291c291cc2588a953135, 0x106ce29ad36c34d070e8763aaa8c2eaa2a065268c1cc28edc20f25b14b1f4528002da9d29ad43a0a730e8625a2e7540001e136559ac03a32740d5ed0455ae4a9b1850a4bdd530150bd66635a816b45d9f914f33000012bda, 0x140130a99a83d2cf41c2f20760e4c916f740d75b31116743c15185d54540ca492f3302968a518524a411558db148eced13787c294000701364fc4394016c9d0b69551662e0ca0fd67a0ecf484c5e45bdb31926ba4459d0a0, 0x25e00151d45a06b0497d2156c4bc00619546a8949545a46b053ca8aa254115e92f000028d52742db4528c292520966c6d8a4d08eced48e1e0000a019334e21c1d0701362e09f9aa4e85b417548a7a0869ad36c34d04ca0fd]
private def c_0_3 : List Nat := [0x22c881f8ca00e907c71c0820b1ca7895c172001760e31c60004d8872da5009f8b32aa9d18c0fa16835d9c0821d78b8a08ee694134b7535a6d86b0eaa3544cf2819cf57a8b156d3ba8a3c15de1f25f5b6b52c352148691ab6, 0xa7b522bf8a52e43e8a096e1ae3b99c34a25f5413d2d31a341684d7d48e1489a9cc4b28a85cd03a8aab41080034e9d04394027e5b45b0b82aa2cc051932e4c618d0fa2dd4392714116835d9c0821d78b85c84b6463a9b20bb, 0xb10a8d9bb0d043584bd95eb6a378be82e5990ea3fd504e44b2dbc8a41b5d4520d654c4a0528b91a42ec000b38122e4000b31710885280016c028520a400026cbd02e0004fca00b310e9d0b680a3554d69b61a6820870e82e, 0x61acdc6238d682a8d48b213467518da93b1901ec6d88c48ad2b6aba55c2ec82e215f6411a18fd140d1da49be69a4519a34e6a2d481db5365cd55b34966ae1390cb481760031162320a000f3003a6b4db0d34152202558407, 0xfe25a5506e0009fd3bd48afeab6a2ac35835b49400000622c93d35a6d86a20009176af15d9040a54a1580c480ee35a0aa35235b6c429350d4eea82775995fc5d800578aedb710400000cf308b24f4d69b61a8800268b2b0, 0x18901da0d2d2515903729cb1043960d450dc000019e6a06af2202bb18841296928a77591582b60085b160ad3adb636c4547aa0a3d565b7aaaa06baaa60dce6d9a13e6a23f50587e1ac5c9b2b18418829ce62e61d6ed22a37, 0x7398b8dea4542d25c9380055aa0eac596538438000033ccaf15dd72560a2eb253b4f2576a2a4255aa0cb6558b2ca705d800006799582420045c203d04a48a34458000060269ad368818689388b17740d5e2bb20814a942b0, 0x26a0005b0c31860002b05e1601780002578a2c0003580bc178001e6632d1dae2e4251301200b0946d6ee74d825e0680d00034e0680d0000180680d0000741c1db92f000500580b00009d0f09280007999a32a27c3f4b9318, 0xa9f5fcaeaa0544256a429caab4a2cfc071d94b68092707a1c50689965c36a7db5531e7a2419200a217436914140d1d8c9d68fed5c1db536cc1393234844406aca85e6264d4a48af9806340d00032653ca4800006780978c3, 0x50eb4963599aff53433acc386a3ecfcae1d86ccdcd107d01789a800a50514870004f29f6bfd64aa0b485d800a6a024370bb578aeeb92b651606a8716c4fab52a801a00000cf300966ec355853551643aa2a796409ed6aad4, 0x4715f61eabfb0cba15906d267441e461a44a0382ab414a3384a1b5b0231a1f7359266001ac0550aa000019e661acdd469271323688a03b41a7a01eb556af1fe7db476a6d982733a49a2802892065d41045ab0517522a82a6, 0x2920009aab2a2140547935000adacfd1f598a3ea3d0153e4d4000033ccaf15dd7261acdd469271323688a03b65c834f403d6aad5e3fcfb68ed4db304e690144d7b4549ad19b28a069a48241b560e2c7c45ab05164d6dbb4c, 0x6b6114002bc5775cadbd7d41a7a01eb556af3eda30a0132d3428b561b41c68230d5d0b28c786da8eab2ba2a6293558e1cae08b054a78006cb2ba5c99728611670c68022d65f70450000f0228450002643883d5c863435b13, 0x906cba8231f116ac145933ac84d422d48aa0a9943867599666cf85e564b2a9c1c395c6ccdcbe808a00001a0d3d00f5aab579f6d185009969a145ab0da0e2c7d5e2bbae4c355861a68253ecfd86598b80edb1e32f05670845, 0x548a8ea081a00079a9a8090dcaf15dd721160699bb0d516a3493d0407a369524fb228d1da9b6607c2ec8740708a0f8000033ccaf15dd7261acdd469271323688a03b41a7a01eb556af1fe7db476a6d982733a49a28028920, 0x5204cc000030354d43728b0134119053a546e36a0d5d568a6acfd1f560a4287d2d43a4cc0000307d40022a980bc001225725775c69a2b456567c2280000679958242a4800a0383e0014d43728b012af15dd721160681f50e, 0x26a0000186e266a340d009a6aa915153f574aca8bab011767eaea9c1160000181aa6a1b9458090bc4cd522a05455769fa9c56567d5850f43b4b54b292b0e4cc000030354d43728b0124cd222ba56149203d2859b3ae9fd6b, 0xb3e4d523a794fb53c99800594afea3b1b26a0015a539658b315fd476364cc000033cc06837009a6a4cd46b1f11741284244574ac1211355462eaaee1a535442cfab4658afea32d755f65045800a754fd3ca7d53553ecfa9c, 0x2e05c0000c02e05c0028ba1ca358f933574aca8258651e4cc0028ba1ca358f93329ea3c9ad04b3ead1962bfa8cc6d57d5926600146b1f51f4109aa474f29f6bf935001636b5a9129e00145d0e51ac7da0e1aa20a3e82133, 0x63cd159d1972861ce092001ee54c000033cd01d9bb0d560a358fa8b574ac893b01b0c0f50689965c369704fb6aa7a09612069a1888a0a068cd1cedc7f6ae2c01db536cb29dc822501cd9ad38174a213a1533a0e64d4001a7, 0x6aa7a090051228281a39db8fed5cd783b6a729db35a72cc9342731e68ace8cb9430e7049000f72d8002a331b55f564ae80051aa2c93b0107a8344c8da9f6d54f41200a2450503473b71fdab9af076d4e53b66b4e5992684e, 0x462464ca13300021e2d19400079801809a6aa2c874075605b9cd8ee668ca89f1e86a36e9798fd416358b93656304e10562e48a85a355a72cc5e8528e82fa000aa8e81d0001760e81d000059c0e2f40014583d41a2646d4fb, 0x1775195d28fa7e068000033cc0269a86e51622e8728d21d01d9bb0d560c7c0d133aba4d456538a0253d5f9535705754996c2dce6c773346544f8bedba5e63f505d9fb105c9652096304e142d50c5d6dd22a164415fa35297, 0x484d06aee1a534a428f85e00079804d350dca2c45b210341792128d48945c0d0001174d43728ba1ca340d244a2e06800003a6a1b94588ba1ca348731f034025584072674e93ca7daa15fea42d459cb2943d9fb0d64d5a2d7, 0x6024372b0a6a17a9b61a0354168a0c468274e03cdc0340002f01a0134d68c5acc4a1b8000030340269aa8ba0b4528c2b00bca341f52480f3aec5a905c1576c62920bc000019e601206a8c2b0a294169a90e12b01e841d3, 0x44cb5553d46116001472d6a7aaf9b7dd50dc00004d35b2ea114159b0bc00004d26a4e51571d89034000019e6a6a0242f536c341b95801ac4a15c5554717401121341538cf2cf9726863f45034b69a1608a3526ce3fc04800, 0xa6a6a5b787a12a0029b05e0354d70d0090081bac4841352dbd1ab41678a48b958d734104005030094d69b61a01362445d13a44ad690ae1add635cd17265ccf09f3411a81042080052cb828256cb1aaf149566c39879b8389, 0x20941289d6ea42b799229db2a25400503716aed7db700f4002aa61c0dc000f35360bc06a9ae1a012105522a3a09421a086e64a8d2c498a578256b307abaa3b47a8232e4cb8b73361fd230208006863f58133404683411800, 0xa06e295d81a000798d4d356de1181b5364f037e1d93441a4f87e5732caae81903200026c9f8df1be0014130026600020d360bc06a9ae1a01351e9e284504c00372d6b121e84ad125c2596c68fc7344f8b932e0f40015e2bb, 0x16635d9c0b41043acaa392418a8d9d87a000a114159b0bc000f30034ceca5af0ed1ea5c99716e4de3fa4884100000e9aa982e142019000a6b4db0d0090341782087a352dbd3c2354caaf810d06a86d06c4933aa657ada832, 0x74d69b61a012ac02b8aaa8e2ea81abda0944d4b58980eb8e930aa00000e9b53503413c1953d5917542085ea8f869c40fc07b3ec67a1dadea49cd58d19e001cd93e6a2e745f87aa78dcc7e5731f80003801e2da9d0aa940, 0x29e0017827a6de9db0557f6f8b013c24326a000f33781f80029ae2551633c6780019e2aad60cf00000e9ad36c342a80d38809e0ca9eac8baa1047e03d0e2265b38580bd51d51d0319e2e95e3566d22a8000620c75cc5d000, 0x352d18d98003506a4e19af0005c99713e69a6a4000a02e4cb89f34d350000d191d23a0010693e69a68c0017d328d4ccc0003284f9a69940002cc5c3303280008a0da27cd34be8005b0c00b600014cb00a9800c334a6952e1, 0x3566ac0058e3b4000eb9da3ae000ec3573b4000ec20d27cd34ec000014c10ec000328d54eb8003aadf8eb0003a8754ea8003aa758ea800372830eb000346d70ea800366d94ea000366750d980037282cea00027c264dc800, 0x47443c878002e4d0d1d0003668c5a7a370008c51ba310008d838a370004f9a6a3600076979a3100081dba226000e92c7207000785ca200000cccb93433c2000ee9e03ba000ef39b3c00004c9de0006a4d43493ba000dc9da, 0x4d00011ba624c4001312684c4000ef3d44d0000ec1104c4000cc1d640a8fe21d0348090c001a3906900002374a88fc002266748ec0022644c000be83b44c000d59d73ae0009f9113ae000eb9d43567750022646e43cd5800, 0x33075a828cfc0a90d362714e629d49a9f0f29b0000b62da1e43c8000741c1dc29f000a31cfa93000a0946000352d1d410005026ac538a7000775a8a810006ac21a730006ad2da710009893626c0009a25ba6c0003689f34d, 0x586b383c867000a31f42ce0000e8383ba586001409ab15e2bc001ab0921240003c092124001ab4dc9b80029f55eafd608000069415f800014941280004c4abd578004d130d578004c4a7d4f8004d12ed4f8004e8720e4000, 0x62012700016c5b4400800008e892925000a04688d1000778688d10008dcf01e000072d271e0000c3d9997268672c001e04002bc0053c598b4e828cf2b49daa45436ef814cc11d0ce6bceb1d74769b0e41cb5829b8248af, 0x14a460000032f6b64000b317107d6b8000064c8990005d84c8990005d84c0980002aa38c718005d84608c0003c2b516a0001670216a0003cd7216180057e93e58c8849c9b137166b4e2956080000654137000006ca536000, 0xa8d668338af3c0344929185db44a90ab30ce0016daed5da000ed1dc5da0016dadb0008dc981dd4004c887adb00081dba93200072d3a930000bc30537c4ec3f1bb95ac0ab0561ad423038c981325af0e2239785b369d2726c, 0x2dac158c8006272518b000686c4c001e648ac3c00304440c1800304608000ef32a608000e5b805ee0011d3185e6001f63e257abc800619c364d40050519e56a9e13529eb81601534ed522bfd4d500b08b652ca234813f289, 0xc680d00002d8680d00008dc87b3e00000ce0b3b000bcceb30f5ee3f1bbe052986fd8b31963aafd2795b8ee5a137489660000019682d0000d516d2aa56cad8002b636ca14362b60011d28563a000f33196320013a1aa, 0x2d03a0c14892f4d792c25800072d2c258000989af35e000d6a3e35e000d69ad0001362e08ab5a000784bd17a00064cc118200000c740e80006ac238470000f023847000751032060006e50320600081e593500002d8670ce, 0x930db51497a6f04ac680006eade1bc00010f165bc0001dc265ba8005b68a5148005048a514800504a0800375504a08001dd400dd51b90f6ea00103b646ea000019e64cedb4003b182ed81b580034e06db000001806c0d800, 0x2c2584001932c2584002374b0960001cb4ba9600050519f8157b95a0cea2c9ab415e675a9e27c4ed52143d4560cddc7e2f0c14df146b30582c66dab3b15ecfb0cd43230340670d1afeb0294d1fa20d410310a08e961b5966, 0x3b0cc1980001711f9980001be57adac364ba000d5a534a6001799d6a0a33d7b95a0cea2c9ab41a789f146d434c23f1bbaf0c0a9db055486f8a1ea2b06660b058cdb51a0c76822bd4b15c678b5e2c2340002db2c258400282, 0xa90df0cc11d50e75aa2a534ba1d047d7f585636962e00ce000ca18911e0013b15ac0acc1af2460e81d0001943cc1d03a0004e81d03a000204141995a33581d047b050e80000524648c001982d7152d780000a16c2a454800, 0x352de1bc0004e8741bc0003cc8b998000a0944d4b30500062956d45547575a0b0c48cbc800619c3491800226312624000d06906240032e27cd3468000a7941467e055e0569bb8fca8698433a8d4f8a2c9ab415e49db050d0, 0x21e0011b9303ba8009910f21e000be9942d65ac001932d65ac0017d47c8f8002374b49680014a2c8df5be800330758eb98957acc1bc37d6fa001464a56fa000aa9aa2c8590001552da528a5000356935268003285fcbf800, 0x8725ac001a30064f49e8005e1829be15a4ed4f6a40fc6ef814cc1d63ae6257928d50ec16a2abd660de151aa42feb36aeb41a1aa412324da3edf643b760e89691f24f2604c80028c2604c00010f9ec4c00010f21e000b590f, 0x16c6a8498930002d85e8bd00068c7a0f40005587a0f40007612d25a00021c4d8b82dc0f4c935d5e21082e55d4b4000cc17f2bd6d500200000a324fa0000064c709dd000a308790f00043cee90f000899a29dd000db53613d, 0xe8000ad276a7a9855ed71330758eb90f6ee3f08e989660de21b9dd1e8b5c5e8930f22a5d2c8d01eb360c3802ee1e4001942ee5dc0009b2ee5dc0037d46d0a1c000069adf40023759ab3400140150b34003582ac03c07800, 0x3b0e11c3000171215c20000062c52d00016c028588b100000c4b8970002d8d509712e0003dda792a6200000330c618001553106180015530c5d40009b2ea1e4006052b49da9eabd330758eb989660de10007440a2912d079, 0x6b20b2000460c30a50006ee3f08e96b0ce4c8ad276a7a9857860a6f9814cc1d63ae43cc4abd660de0c557186e775000740f25d4a516430c620528974b4939c34894bd73246acd1870603a00000630c618000149792f000, 0xb6dceb9d0006cd4139d73a001ba9ed73a0016daea5d4001312825d4ba80035a6eaba9750004744788f0006088adcb8004744b9c5800474cf19e000502e29c50003bc319c50003a8c31860003727e1860003cc11823000, 0x6905611105673373ca1856000799ae22501c0a02b49b999054dbb5b7e0158002d5c32bcc57b0c714cf1c59d6a3144d87b973c04797539d742e89d938b000a05d93b2000c1046bb2000755d13a20001c2123a2000dd6e13a1, 0x5ec5a46bb3119a35683d03024ad4638c5a5d50e15bb653006c0e59f0240001d2ef5ec5a55e2ba19aed2b9c270283340018ab86af15180407a8344cb2e1b53edaa9e80a21748a0a068cd1ce6c7f6ae0eda9b656cc1392db3a, 0x27c9bda8dba1fae91059726cac61e95c625c83317364a989151581b44a235080123da06c00334748e6da88862dd6e87e9727a4dd09f20b6ca832d08eea6c0269adc29f1159910a202406c000700240480003aa6b4db0d2ef, 0x21c8769ad36c34e2004d23546a4ac6a905c148975d2103755aa2555082b016e576036000019e60654f564009a464390ed35a6d869c4292b1ab82912d1afcbad4818a00370d5e56eb82a8d33b2954f5182b16e7363b99a32a, 0x6e01b97d895aaa31c00004a974215205600000c5510e01348e9ad36c34ac1c403243b4f56401ba0a15ac6ae1a25485678c5a8eb687b095036002d92c218a00001d3d590b8289abaae6e5820dd514cb002b0000060ca9eac8, 0x4af2f8e080031570d518d5a44ad690ac55b9514f680058eb794b5461aa00291d6cb0d635bb2e1a2431d4908b52cd070e0d5a09752cbada116000f323464a3b47a8232e4cb8b73361fd2306a8005c344a82d47576aa16d2ac, 0xb743f5d220b10c5c98c3d2c5cd91ba245440705061c70fe53a5f213982200a81f60fe00005256426000b695529c538004a406284d0649442065e66a0c00069c08210000095f9a0c0000301883100000edadce38372660c51, 0x41a265970da9f6d54f435c0d6451a33476991fdab83b6a6d95b304e674d2116a38746670404d97d00583f80034e0580b0000180580b0002da718400003cc00d6b2ba578c5d55596b375015737b2dce6d9a32a27d12dfab51, 0x6863f48a03b668cb9a734d6a4d55ab8a0692d45a3b536cc139a433a41ad71a33656988e1d1be833805a6c98c00014c32b9878e374a80006b0194328001366304c8003ccb595e503574c5d5559ba7b44962a470a8b243f83d, 0x58a91d6e2ae578d0c7e8a068ed25a5b4d1741ac8a33469cd45a903b072d4d06b2e6aa264c6b6626ed5c273456908b4a818c100e8dcf9c62960e4000a0696d1cc61c7318001f41c629671c0019329652c000257be718001e6, 0x4161f9e939e3ce881b2b743827fc218803933045910d4ae9409b4c83eac385709691810c0000331889220c3c26c4d8002ec26c4d8001aa4506300054097c10d39150b8f0e9e022442132421800014954a80005acaaacdd13, 0xa24aeeb9b70550beeab043000798018aa01348c00d35a6d8680d88b00d4f5a090e5ad65cf6d056f6dea89d22578aea81d1262f5016e2aab376594d87f5320e4b932e666c614296e736cd19513e896e518d39cc5cfd5a8ba4, 0x3db4143fd73577448562dcae80e4b932e7370d5a883900148e9eb41b2e7b68287f7b6bedb807f00148ecbd563daaa28287f000b5aba5755ce1f80001b15443800809a474d69b61abaa158458065ad4f5a0d973db41421ae2, 0x18eae95dac258d5901c8005c34483fac2acc31d5d296a0820000565aff8895dafaa0abed4961e0fe0015f53d00a018218000122aa9184318b6341c80500c0e40001b0122a8875b25a62996907eb2e00691d35a6d86a9eb41, 0x4b6f665eda54bf20897000b27661549c100165eab2d826c0029eaba579706893964ca22ea3ad8600434002c0589588458005c2a4a895055782000001b15443804d23a6b4db0d0390875b2c358d6ecb868908033ed0549505, 0x682202b753da4406c86d43b0770551a9056adda909364ca4b9600a1a9828400521a6b4db0d34101348c4056e21b50d51dc1b074f41b1c154f66954d4525c5c9a18fd140d1ce6b4d228cd1a73526a683488355316d989a357, 0xb844b80016d4e8500ab07007421caa8b334e64d930b40960e06bafe1fa5c87536467020875b18c5c3b9a52172b94d886800a7b416a3aba578b62a0503a24a6d6e5935321516aac948e150000aa01348c1cae0a274d69b61a, 0x73c79cee245456319b2b646e84b8fc08d01a5701f8941bcf800080091d0fa5b1217c05700016605f1a5cc00d01a000850ab11af762b1971291144680016c5b43a8940001c0599aa16d090468a27b13460609411a000868dd, 0x10f03c63000014234468005d843046800078128250002aa6041f8003cc02455523072b8291513314ad690abca6b4db0d341546284a98561015b88700165cccedcb18b8ce6c773346544f9ca31a7398b9a8ba4416351e93d4, 0xc76b431fa281a3b4969a1a48a33469cd45a903b6a683488355316d989db5709c96d9d0b249e2ac6308114a0fcbd8b11020005c47d162000018b110330c40800014998630000072081fb840942c846bb118c34859000, 0x5f51105400006800d18034000048aaa460e570522a2606e9ad36c34d044058814254c2a2900024d8008001420245552307254c2b5d55c144e9ad36c34d044056e0376229110e3157055ab76a42004b90815b0b72c9801, 0x140280002682b0280001d401c20c001a30ec1d80009b2ac4fc4394016c5b4aa8b8166268b72f11b4cf41d83d324d748096f6fc4459d1412e428041b380ec51e0f076000756660c6000750cc8b20007990c8a1000340fa080, 0x51973c6d0004c4348690004d12c0690003506a4dd8c60016328353dbaaaf96a9644ec11ab75467166602e9d63ae9c4c481a0a82c823000330758eba3b31341b0ca8a1002868c0b2b9d6d463076106281b18b2000a05311ab, 0x3404400061917a440379471ca562a686f00069cf515800068c728e50008d9bec2f28e0011b06f0de000ea11022000134263220001408770ee000d48770ee000ea19c21c000cc1d63ae8ec500d21b44306d00035610086000, 0x9fa664001cb3cc27c4f800626fd8c08005b60bc178005040bc17800354868bd800474e38ae0006272a0ac0005b651ca38004e873ca3800515866ae998480318eb1d74e28ec878da21cc343bd18ac01bc883808ac1bc00236, 0xa261bd79b0c28ee29769d661ee5cac15c4645eec696c05f5d8c0a736b227ccc99c991352a68a9212418d0016750118001ab0846800023720c4180023a20c4180000a212424002ec212424001b39aa6700026233266400375, 0x19f4629a9983acc355e8daada9c44f8003526f83a0000cf8157815a6ee3f08ea76c155229eb7c5009849916b0e95c982a8d51262956d99295866e2a92b1b621482b308d48437800abab1170ae2b18a528598a2081195ed6d, 0xe827c028c433ec94590daacc20151a94c394870f3705676216107faff5b16007f00000d4c0da0007991a0b200062a9b0cfa314d4cc1d6b8aa495185db1a0117009fadc9c4590da20cd7c3b09f000650be95f20c00151804, 0x4c4528a50006fb38ca50003526a0e6932001636c356c524b09bb29658d5389200034649090000346480830000de33e8c0673141fd8281b57a0681c99f5c0a42b3522580ad6bfd215a6a52a607f0001be9b2460ce62867d18, 0x2201cc490005021cc398004d0794ce0000cea358290619f4d4cc1d63ae43d1d9895c0a416057fa70b08990a03323ce1d11012424800140124248001a71e63cc001983ac75d1da8da58a2d268d229457ccc8003a8658af800, 0x1a4528af9240009a1ec9c6000a409b55d50ea8ea29c100068c9a1340001fd4686f19f4629aa351246ee8417037c000f3242376001468320cec14830cfa314d4cc1d63ae8ec6c56664a2c890124520b004953859a9c89919c, 0x1f23e40000311a2340023639e73c0008780673c002366fb0b0e68000063286500016c328650003464b0e3000006ac0df00037c19c3fa8d60a660eb06fa6a93467d1801275c87a3ba7b704b20364fa4d0991c124871879a72, 0x9b85154686f00033e8c2be80f4f46c28e2480003787f51a418921453b81fc000cfa300269a9983ac75c87a3b37cc34e319c0e657c880ca39a73c468e81f367ec301c0d262dd8b861567700019431662c001d4038070001a7, 0xabb50151b76a755155aadcb0a7a80040743a0241ca902a77542b2d651c4d82b00043adecf29983ac75cc4a8d0e8284f4294008a3a9ea7f58a1faa2d975b81f80028c9327a0001e66f4794004dc28aa343f8000de33c3f924, 0x5b4ddae9ade3d400181287ae81fc000cfa30024378670ff01c3f0561aaa386c07e0008769ea7d3835f46ad975aca1eba0d50014f5828d5a447a9511ed546d052351fa20dd86a800a755155aadc5cd616a32c93da00291305, 0x28a418ee1983ad4d52686760a33e8c0090de0c8490d84fac9459120afa1fecb931a7551572d9b5b1636c356c524dd8f6a960fe00141aabaae7b400305546a90f52e05204c56c522a03651589310008d898931001636c356c, 0x5b565d3613d3321ccdc1cf3da96885aaf216001341ed3da00043c4e3da0013419933200043c49332000991060fc33e8c009a6a660eb1d721e8ec33a925476369d2e03822489e8a033273c798ca2204c4002374b82480007e, 0x682a4151246b1ae268f8c5217755b88ed2767a8f68731406713907f00033e8c009a6a660eb1d721e8ecf69cf2543e4ce1cd2be7b4000cfa30025270ca3da440951ed00000c9512a00068c9d93b000660eb1d747756141d74, 0x216001464930fe0003f0cfa300243786760a1fcc501b57a0681c8055c0a40a9b25164482915d5604ad6cbd215282800d0005b0b72aa8a000051433b050fc33e8c009a6a1bccc1d63ae8ec831dc0ff4f6e0c634fa4c898d5d, 0x262001be4ebb1627c0015a5c0a403f55d52474ec637c0fe001481360fc000379983ac75cc486701233e8c07e034a343a0a1a6c6284fa4600a3106d3251641fd51a94c3987a90b7056762062dd521765ecb2da034000d4823, 0x57aab6b959956611a908460004c8a993200027ec69dc000db53606f9124ec001cb0069bc378000ce1bc0d3771f8474b587f5004c8a98c5b1a27c0d000ac1755309320005683f89fb1b61898a92b2f5616d07f00074d4d55d, 0x57a62ab8d3a5167a8b09ed3e81e4fc20b02c2a484c145a83780b0004c482d058006b5201058006b4f70fc0004c47d0fa0006b51d4fa0005b67b4f68005040acf68004c47a8f50006eb3d0f50004c2a00ad60551aa24c52f2, 0x2c001ba93226400043c58264001310a9152001bacf8152000ad0466f93aec587900053ec6dc552411800280034ddc7e2f727656b028673b8b8148132b195753b37c546c31c553da9b62130ac008c0580b000a7ac1696258, 0x262000dcad02620016d9bd0fe0000d0676ee3f17b93b02c1fc0b000034ddc7e2f727656833a8002ca4aaeb41520a889aa460f227ec351051aa1d459316ecc16ccaa7b355196d2c6aec9da9ea583d4585149f4152a8446932, 0x25c630de8a92d07e00026237a6f40035a8f26f400003426630001e16ea4b897000a6c33e8c009a6a2be6e4072481588f0041b0a380200048cbcda0aa32620115f8a92c26317500400077ae598c00000cc6161000750ea931, 0x9b884cfc00042679509800396e090980019f461068d8420c94594861b0000e5b36420000f31cb62a83400016034bcceb06732e1fe9b18a48c010fc397416830020003cc8b1060006e11197de1e41600067d180122bcf52ea, 0x2c026cb8cfa3006833a0d1b01f90d292b1b6290987e0015200b0090ced06ac2465b54da92d8d51aaf86aa1a000a05311ab43286400304432864003757b08640001a02c0106c0cfa30835799d60cf4d8c52463f0d05cbc46, 0xce7e14694542718d0cb05a7a9f404d3515e1f9439c1a8b636b62a354871069a1aab88891235f2428a03f0003c2f81140003c2f75120003bcd01110004744b50d00050234c698003bc34c698005b6710e20003b4710e2000, 0x16c320640003c22e45c800820ead839a0444888001d59d08880013f23847000219aba9194851f43200001b88432000e5a493f000189c9c1b0001409ab144288001cb6441f80001a0081f89d8040000680b0cf0083628c20d, 0x2c514048673836346a9241900000b01a008780a286760a1fa9a8a219f461799d661e2bdb6a6c37c8741901b1b170631d3d4faac50d1643f0dc50ca92546c31c558da8b4eaa495372f754973a12388886f0b94503205c800, 0x6a9179c0000768e0124000dd62e11c0004fc8d11a0000a8af3ab1e00018202a0540001e02a054000e59e61e0354001e666e1580014560a6295e801086158218000cea8d4901628ac1467d18a74af46400108615864000, 0x19010d3ed3d61a1595e8d5a7e4690d0c800005867d18034010f00b919019c21a7da7b5215329228b01ec696ca6a9e6bfac0aecb8151a87aa215986b8a0fc289799d661e2bc973a11e046a4911c248700e091a000c4e4d1c1, 0xb9d928b21b54914398a55b5b954d9a1da4709248c3804818111c00072c7f1c00002c992a1040ac08920003cc3d48e00002d4d53ea79aff5996011a000515482a2b1b421470d500019d518b9034010f030502c33e8c0af, 0x24048001de472354000b902c068021e028a19d82d3514433e8c2f33ac2bd492a3190356ada8e377118925363141e8e03978ace8464000475718e00003bc1e83d000b1a05867d183760269a8672355148e283b2f66d6c124, 0x1cc0004d9622c400067d1815e4ba4921912874a0c1784440016ddca432000c552156a4900001a00878033a96a44a900b0cfa306eca2a8e60a1fa9a8a25e675857d6e2494d8c5012380e5e2b3a1024000ea9d4024048001de, 0x3c005a9a812a105c0090001720580d0043c051433b05a6a28867d185e675987a8e64a2c8ddb16548a894b0d5a44049708d324888a9d53f234ac6c301200033e8c2f33ac701110902c4890e90e6444000aa8e61cc001760e6, 0x19004aaeb41520a892355ca3f441588d56763608d0330240016d83306600141033066000060330660018991a23400012bed234001799d661e2e58b0291aa0016d82905200141029052001898b917200012be51720000d004, 0x42c0480001619f4600d2f33acc3c578670087818294502465c3fd3631410c62005072918e028e5c0321058d472e03497004000b6c0680d0006cd18a8201a034001b39a2350001b91a832000067034010f03050fcbcceb30f, 0x23ce2abc9d672eba9d0bb221a099d136325c5c0150139a8098001a702604c0000c02604c001d43d65c00008778c4b8002db04c0980028204c09800304422434001a9102204001e121a3540030404e09c0003c04e09c00304, 0x1020014a2e15ceb76c6a90ab64701359a102628822ad55318c13000506a1f0cd3710200170addb1aa414a55b2395756e2e75c563020d24b1074d43a80a1662a9a90455b18e9edc1552994a9d60002205451e04febcc57b0c, 0x1880140332516484105b975d44b9399f49148644080031433e8c00960a06c21abd072b8148522248a505059704c204218003cc0151a325a8ab12b319fbaa3b47a8812e4cb8b73361fd230408006863f5a3b4d22928da9353, 0xf541db18f03403f42b0fe5d532097359008000e5b351fc001233416182bc8f1e05e675987d3d1409fd838fd5455007f1623da4507e8006b4f4c8a0005d5350970131fc000d9cd71fa000f32121400029b24619f461799d6, 0x53aa6eca8670007156b57508c002acd5655010c0053648cd040218a5244115e2bba4c14ab6ae052c11943407a7a068001e644a05800067034bcc579d602d4d467d18008049d90271ab4d8c52460867808f081682a8d8638a, 0x578aed46904a4c14833c071026fa9081aa6c919a0d59a903f53fd642280016d596648b2c7b0fd0015b6c6ae010200146804209486932bb57806a9b2466834d712d3d6e15cd3fa865f759021a8908d5b961547558aa16d555]
private def c_0_4 : List Nat := [0xb4a4b8108004626ce3712e0006e4ff1240008988a1140002cc439a74e85b4d50825e2c98288207407311512c8744500028d0354d802104578aee930520cf01c409142395416157fac89dc338004ff6dd53289aea47000004, 0x51a19e890042cab8a81d16a6c919a0d358145c2a019f0c426434aba38a730002315fa714001941322640019462267c003137e25c0005125c2b8ac6503a2d5429eac461a15a03d8d58022d238211be0b8af5b52290e8920c8, 0x330624eb03606c001409ab09c0d80028951a3f033d125c2b8ac6503a2d4d71281aa120113f91ca8c118b2d8d39837caf5b503e0d80f80006c2807e535c4a0246f95eb6ab661d9342127806ac8b37aafc1b00050207c0f800, 0x68206a84867a2d40e890214fe07eacb1b06c2bcf00d523c5c18e8467265796c84e37a280b286f0b6aaacb01f0000f02d85b000d69eb8a00003f29ae25012c342b1143c03547f1bd914afc270005b61182300013651823000, 0x2dc35c5a078498ce0665724b28aa43878000b84ee0042a751cb62805eae5930965238001799d615f4d712d36a129188f34160c118272051aa0013104e09c001bacf209c001baa9708c001468041f82840b5350138969b246, 0xae4984022e02a75b6a3dd51faa00688003c007d4680431540e892e11aa7708e276aa14f5622c011691ebf9240f04d0689460f0000eac2e28c000ea134268000dca03268000ef1e60f01e0002742da500aa8b30146a90a9ba, 0xa849fd3b5641a219c000043140683cabc57635570069316c50e28620f2000ca3561aa0000fa8d0087803c104578aec33d21ae4ddd3093ba7b5093fa7650d59068a9252d5b43c000ae4984020d13b8316a3dd51faa0068800, 0x13340d5f5b7b1a1a4e61c51be57adac511c037c001942fa38070000136554700e00003a4c9362308614b1d7187438070000132b89708042387713b069aa07144599f1fa001468780f21d00fd726dd4868906723a984b5d3d, 0x429fc6f8e038a1a6c6ac5032196be92e268438a5a930ca000d414b2960011897e268001ac156032064001988a23808e0e0000a324b11c000650be9631c00000228d0f01e433abb0c74487ed35c4b42410a86a2cb8970d8c, 0xc3291945378128d059096517494c870df1e220d2ece9b9228ae70fd03e001310fd1fa001344ae1fa000d18f11e2000eacce1be000bea2d0ce001468780f2660eb1d74761d00f8040ceaec31d125c2b884c8fda6b8968b509, 0x57e58c0026229652c0026896a52c001a81b8370001a7336370000033921e4001983ac75d1d83657891033d121884706f96521c1e0001931b81940028d00807c3c1980e80d8eb1d74761e432abc57491033d03a254687011c, 0x54a75e1b10f0ca3c43c05250d4ec6227717558ccf963924240b80a2218eb03a000330758eba3b90cafca59702fc612cf970000750d29840006a0bf17e00069cd217e000988b8170000df6739700002503c8dc82228a4314b, 0x750508a10006e4ff8a1000b6c40080000a09c6080000a340f95aa6b89402874420781798b264b4d92300409d218c5197578aec98b14c3f8730f07800007d4695aa6b894028da164c969b0090086603a12006c200eb0a1, 0x19a3100c0003a8754668cd000778668cd0001c0668cd0004c4028060a406062018000db8408181a6060001d43aa0600c0000e00600c000075449dac29576062b70180000f00c018000284989310007549893100077981931, 0x768e70a0000aec6618aa253a4b1ae15b3620500600c0001408cc198000ef0cc19800002a101b4af15d24419a62a894e918858d70d735b3620500602e00001e0600c0001311632c6001ad4722c6000ef44b19a0000c244, 0xc4da101f0000114681f2b54d404e25a6c0152300664a3683a0af3c04790807802c201d901832e5c0290c40c059440b70a2549869afb1406170f4ac0b49ca5b3bd7fa484030000781682d0000741c1da985000b6c500a0, 0xf01e0001cb3cc1e03c0004e8028d516dba41e0002f33acc3c033771f8182892e15c4bb4ee0743820bc300006261d03a00004afac3a0001f8ddd799d661e018022bc57628289d7203e169702613da27eb6060000c4e4b85a, 0x589ce6581800072dfa81400004c0a573026000ea014028000030042b40140c325164840cb832a0744a8b30154a310668b92cb3a5e20a10589ce64005000c101602c000018ad0325e6758022bc0f145e898395c00c8002db, 0x61e2bc022e15c441176d22a2740e8b02119ac180dce903015a03db76b3634a982ca8e65e2b3072d8b603a2a6b280bc9b05943c705c990d0653500280034e3c8190003ab1b4160000084128b00628a0041c9650267940a0c8, 0xabb8550050000180214500b4495e0a0a2f44d700180726142b4071fd63503047034086659976b207c028003aa084108000e10a4108006080680d0000780c00d0003bce3c0c00000b4d923341035424031450134d5799d6, 0xa40c00000628a014078040614495e5135c00601c82180e81ac683000001003030a6c918a280501e4c43f0165e6759878af5c2b888216531540c62407a12d06c6b061901386a20501a11832830000bb85503000001802060, 0x18ad26113e7729ed7318e9d862880000a04180300007785f8300000180200501e0583f131060569bb93b0c09869e965ae75093b521a24ae83d0d1a275fad92e058eb56a39dc1ecb684a805000912b906000001018244, 0x80e2000000500c01182d135c0b880c14fb174aa20512060ec8512465762000d83918901d06b41b1b6190308132e06c0032115ebcc40a4f21411c2709517334054b601f2969d508100000cf98b9000c110d89500075672081, 0x3cc85c0680000c01002a440c144d5dae2a24014000055e6759878af00c0100dabc57462a81d1215946970aeda59630183b2144c84400c81023510e00d09c1950284600a001799d661e20ccb8743820bc4080000c772c6839, 0x5c4b82c58185e67580280d0fe0186601b40d63603dd14260669e9f80ca9f44aa7317e254001d59d42fc001564022540003a0e0ee4328000082b0922ba030b89700060c145c661dc036818270003aa06c0d8000e10c00d800, 0xaea8e28ba08491799d601a1fe03dd142750a9e8bb3f0e1e9d55908caa150d9b18ea0c688f260e434230003ab3b486800356928790003a834468800372820688003c2bf0638005e67598331d08c1180004e0082b0922ba, 0x426a84e914c1cc59a1c018000b897058b03001403004158ae89230509c2568e046b1a8183a81b104240230003bc49c410004741d43a80028026c9f8b32aa5593a16d16c1c07d0b4630134d70d76702088019d0ea94a18075, 0xaa0194b62d808c9f4fc02f54d66c6a2831e4c1c868460006e4fc846000bcceb30f1a607ec61c1b4e07c001de3b41f40f8005e67580280d0fe018022e05c4062c5846578aec50060a38209060902c55cc921ed03e03c3f0c7, 0xfa001189b38d2138001e647a1180000600a1fd799d601a0600f804a263355d2bcad6118640a103606c0000400c06289aba5795ac640cd488bcceb00501a1fd87b39ae69858685629a834a2988516cb00db21580d64ddd47, 0x82ff45292118606c0f80046c06c0d80010efec0d8000060fc0c00035050c0680000c011799d661e0143f80d03144d220cd03e06d70aedb194b0e096608d6346408105e1383a2a10fc834e9451b4a1f61b805000554d5160, 0xcb8970d2c5160108251357422c02869488264cc1d63ae8ec3995f84d04806d01520c840fb59376ecea827d0ab05549b0d03e0000210400cb8a89aba11751cb62e1a58a2d9080520c1a52258c1322e8b2bb04436940c2d6, 0xa1a41b00400cb8a89867488b86c609920c07c230160e81fc8508117474a28da577c07c001be61a719df35982c06052b864b4204001a30fe1fc0013f2741fc000d078e1d00003f174ec228da586e118001e63469441f800, 0x132410cc1d63ae8ec3488bc4807cc551aa8e9183fadc2d8b60408950e657c06c1203e001d84511c02080b095000a327808200001003513488ae98fd2200a18c5d1be188a989b5945f6a671095d20ac4840800352e683f800, 0x47607e8831cb1a200f2b7b43a2548328b17631e1f45121d0580f800b4a4aa0b19949c9b862417b3e31c638003a87ec638003526a0f18c4000660eb1d74761ccaf80d8242ec001a326e2540000400cb8a89a44574b8696005, 0x5b8b871252c48c1fc408810006a0668cd00069cd08cd000264639c6b4a749d801918e001712e1b18660eb1d721e31ec68691eeea46380012a065d48c70000141b00400cb8a89867488ae98fd225c34b2c6099208660eb1d7, 0x14b1147407339e31c0000400cb8a89a44574b869610400a660eb1d721e8ec0f8c70c62e98e30d38c3347b88120d115fe87303e000020065c544d2200517498440d361020000210400cb8a89aba00a18d8e08b67351d6c16c, 0x5c34b1458053307592690600944d220ca3ae8ec3bacd06c19d8f90f0d23347b8747820589548739e1cc688000080197151348807c65005330758eba3b0eeae98fae1a596304c90421e18c5d0816386f8e340720ca2c668f7, 0x61c118230007991a3251ea3b552823a085c95732e666c625233427d8b9eb023000010032e2a2691065005330758eba3b0eeb341b06763eb869658c20c935458d1b1a795bd8950330f83a12a02c73e438731a2000032e2, 0xb3eec40e0e0000664a588d1a8000cc1d63ae8ed3626e18905ecf9841a2000029983ac75d1d81f0ee010032e2a269115d2e1b18410878c71a2200c5503a341a4458cd1ef51d233c12d8b60e3165554884372805ac08c008c7, 0xcb8a89867574b8696099208660eb1d747607c3b8c71c02045d81f0006628d0bb1044700b0bb0000144c8065c54880251348807c650c71a2ae98fae1a58660eb1d721e8ec8324d5163503995f17673ce6d101d04f47c869, 0xf23124759f318612328230000141b00400cb8a89867488ae970d2cb182648208031540e8d08111751d2316c5b02ec63b782caaa91086e500b5811801002000cc08223805863800330758eba3b2be034270bb0000141b004, 0x1021b84580046cdf612881000b8970d8c03e2aed387b00a0d802006a2619d222ba63f48a96099330758eba3b00241926a8b0463503995f17731a80d1002ca4034b210e81b89081b0020005b0c10dc000cc1d63ae8ed3626e, 0x5c4b86c601f15769c0283600801a89867488306c68950321d00b4529e69c860800002b8970d8c03e2aed380506c010035130ce910cc1d63ae43c7b8b602d14a79a721820011b39916c0029b08b51622c00501a20a40f9321, 0x3e2aed387b00a0d802006a2619d222baa58410cc1d63ae43d1d8732beddc4580d182418400f716c31c0b10c2cb3cc6fa7221d0f84580034679a100c7000010032e2a2691170d2cb18014cc1d61829348608016c30400001, 0x24746e801000019712e1a596300f87bb4e2ac458e0002014cc1d63ae43c76d8d0d23dc3a0010002540c8741da000032e25c34b2c601f0f769c5588b1c001289a4400a3045b1061003040001621922070000002b8970d8c, 0xe6351270d10f769c11823000014c580628a2548508b330758eb90f1ef4d4008045c144d5e5125169355d00939e9386a0bba02a409132103630c5d80011a3a09eb86116000cc1d63ae43c8e8dd03e000029983ac75c878c1, 0x1b4054832118273c6181b1020c83a0002542ee2944f2f6304000031762ec002ec2462ec000360ce9106a07931121c232cd08c0029a8010080197051357944945805330759268360ce9129118b28a024eb90f4763dc850bb, 0x1c03786e8003b0380700000e00e8c980a1700e0960e120f1f4700004d08106e8001a0f2c68800578aeab58c1000018a2809a6a0140f801330758eb90f4760d8022e00d262e89abc57491033d1249aa2c1187401e05823073, 0x1c01cc6a0fd676374001cf12e93a208e0000340580b00000140314512adecf287403e660eb1d721e0100b43801b4da8851f57467c3137660b4128bdd164301e9ea7d0ab0555f2c770f5f49a55908623c720f635e3451f8dd, 0xa306e8dd0000e9f50dd0014d5458aa154000030040021d060d1728b4d4400dd51620000005330758030040021d060d0428b45c4058d80f7469ea7d60b44dc3d591ec8fc5d53549a255bd9e501207ceba3b1bac845812a, 0x3ae8ec908bb1c073ca607c194ec0700006423507233b1c8001908e41fa814720006423507233b1c8001340e41c800043c441c800055321a6a07ccc1d63ae8ee9503901ac341f8161ba1f0df9854862887e8e1000a043e07c, 0xa7a9d80300460b44d701dc13e316b6547baab6954280b3607c0000503e004cc1d63ae43d1d83600c0129a80928a1d060b05a0944e8b88047c1a8553211c2934720732be0368851f33e1887001b18673ce68f901a000cc1d6, 0x58d5fc4786626807c0000100a0180200d2b407d30a440c0c1689abb0c6b80565123b867c3a55018ab0963080afe4d03300d000554b98800009d93ed5e0e8000ad0010094f53b01f574306b9d402a6a42eab9650007c0015a, 0x5b4ec8e00008c5b48c5000650c689f00001a89ae003e5140207480f6340080518ab09635b7aff5904786657618c9a56b33e20000244a2e1d00000100a0180215a03e9852206060b44d5d8635c02b2891dc33e1d2a82c2, 0x1c0d64708f11ca20c7224d144374c287c0d4000d40e51ca000d39951ca001189b38d0384000c502c154700e11cab54688e00015f470ace1da384001a96983b4002315183847080035071c708001c03864a8e00006a0db8e1, 0xae6aec70000160316d28b0000c8592dce10020440800346d6c4000000a0d80351347cb800f8040e82a982b2128a0269a80d002660eb1d7476c342b1c680e6eec686a10151ea82de5b56decd2a6b36aa03589f1594406aaac, 0x1ca48155302af40a0001e64463940000400d44c350e000a660eb1d721e8ec0fd3560a1d0550095c00e48324d1c857c0699f1c23cc5d0b058c396bf0d10cc156bf8e30003449a0e31a2000142d31a24d0478e3afa394000ac, 0x20c934720732be204580e033e3846e0e3a8eaa1800280aa9f60a8f6526fb91faa5576396a1011050000ea011022001310e51ca001bece11ca0029e85554a9e47b0550000da9ed651ca48155302af4154000360aa0a29ed65, 0xa242b03498b16c4192680f02c08c2704619a1cc3530d38c31de0da76b2ff662acd002000cc1d63ae8ec5d5730aa2522890e8221a80028c7201540000603e0103a0aa0134d406805330758eba3b60b41289b215c01a85d039, 0x7620700359f01a001ac15603a018002bc1aa71402800002be0318621741819c83e37d43a9228b80f3ae9358b5e1828a9d472d8b6142395b360100000400c014cc0363ac75d1d80101a07e9a80928a1d055028578ae8338c1, 0x50000ca028050000c9b280500015e2baae208e8300253160975d1557160691ceb046001582b9b0408c001d59b607c0007b0f96300e80000a660eb1d747667eb8c510301546680d0f61f2c60160001946500d01a001b5c17, 0x1a0029a01f08d67c270670380700003a0e0eec338003aa138270000e10cc27000328118230001366402300032863c0f80006c19d5d2f800b449459983ac75d1d81d0aade2b990e03f69c11d34568ae2cf82803a00118828, 0xa000df407a48074000054895c4e299f02c00002af8a24a2c0b1c5574034668556f141ab9d1503808e9a2b85680a2cf80d00087547534c0a0240e000488be002d12516660eb1d74760743280d0ee3282a81c37c08e8ab7b, 0x5c4265b99c55acb740cd9925caa079d476de9f8320d10080029204503901e830230000057c506a2a0340e28e5178171281607203400605a00058004ebb1603400004002be17006931601406ae1b180580ed06a2a0200e28b, 0x86d50657a6fab4028000b857158c00a00002804b1762970804000014068015f00740b0605760129258d1b4b86ded12a1ca2c020000020140681d0c0aeeb899f488058021983ac75c87af843aa3811a8ba07448c5301, 0x5c163001004002be014039a0d475928b219ea2d7860a2a74f2eaa9208ca40859dfb2eb61425540500014850b5141fc2300000b62d7058c002af689d6807c0e682a925215741c80000b62c008cf514bc28660a52054e9e039, 0x3b01a4348001711cc348003b0194328001711e03280053961d502b96401900053453967ec3ae80aa001470daa4813800506a3b45467a8ec0a11800004002be002d8b5c163014567a24a2e8ed0507ca494855d05000002d8b, 0x2941a83e0004e8558cf06a0014142aa1d4d8a8c0e8163307581b2f8b074e9268640a8cc1bc2b9401488630d4296a855f8690a8000cc1d65f09341b5136403182a0d4296a855f8650d22aedac1c90c1a82a00028023835000, 0x1b54902a00005001000af80a81f286290a7854d6027aafeaf8b25240a80003fa8a0f80000082803a62c021983ac75d1dd05a30a42aed0c5241542a2bd4815b689a7118c1f0ce16b0ef5e088054000660eb1d721f68a2b0d2, 0x4fc8cd440ac0005f50c08e00001067af0002be14582808ca2a89abd0fe62a9e081000be13d28a4f148abe57f5738295f5240fe000008280081180e81609cbe29252bb7b4f28284f0f80000184f09e0001400103a0582a28e, 0x3ac75d1d8735ad664f2849b343194face18e3443413075a2ac248006b01a03400046e9b46880046e92c638003524a063000330758eba3b1826e14face0921240016d36230400438b4968834c862bc2d8005ceb6ad7858000, 0x64ca40b00009884c8990009a25e8990008dd3208f000650be0660000d8470015f0a2e950990b0010678280f8254f2b7b08c0740b04e33075a9e27a6deb115f548a9f5fd6e88f0cd515298ac1602d82484900030685198, 0xa81f04a9e56f60740b04e3307581b2f819ea2c40d0ca554428fb7611c124c52a20cca515ed72a769c53f56057d5201354511e2661c5a4b441a64424f04c000cc1d63ae8ec3995fa143044c86a0ee2c2088990006a0580b0, 0x5c01f1bd85443a0740b04ea0b4d14b04948cd054e17460b4ed3bac7a9a1a400036330af5983780a81500028c94e150000010500102301d02c1382a07c43a09a82d34092919a08555240980050ca3ea682480005000402046, 0x7a9d0da20a8000dca09050002c5d3ca0a9e9b7a8b57d4aabfa7804c00000af806c0101404603a058270265c0b891f07c6f68742a5720d2a2e95512a42a2959b056e54f1c3a7a4f15fc020000020101404604cb881b23e, 0x2be1702e204d62d0e80d03a058270045e6759878af60aaf52c3ec87f5c4c52be43404945d48a68b7d6b049b3491941b41b32a72cf82856215034a290f82044785400069cf708f0006ce698810006ce6f87c00079913869, 0x5c0b8ac580d03a058272f843a0994b0540f8af6b953b58f52156881a554852328a4eeace9a54d2e815000320b7951424b8d1020002a0015f0b817102652d62d0e80d03a058273ec314afade548092b7dc6d46a749ec3e000, 0x2f60bcc0b594e73209720511f0e9d088c132000f308c1180004d93f1c423c00004002be145b3c1020029e50509e13c00001a48be295dbda794142787c0000057c2e05c4036c581d02c1382a524a576f69e50509e15000001, 0x152a7032587a98ae550513a769dc2780000800454da2b984c8580bb152000f08b016000059bfc16000000d2437c0586d246682be027881a301514958c008c303e0c85e6759878afb06af55b94741944eb952123cbb4ac166, 0x9200000d0c092a402480000a0e6b387c00013d0e9be00a0e6b38640000057c52437c0586d07c09f4314853ca0a54d6027a2c95fc27800003490df0161b41f00206f6da151799d65f0919a084f5216c5c52921034604c812, 0x3ad50e828cfc0a51c3553a28cc18538911522fc521095a82a4002621522a4003759f42a40028112224400304122244001b9404264002f33acaf4a3a0c2b8204001d40aa154001b93e2154000540034169a04948cd042aa92, 0x1261a5148911522d8160bf182319370c71a21a4002313671c06880034e7e86380034e3e06300032639c608004744f05f8006272ac5b0006ea2a45480010f16c5480057cbcceb30f2b81a8548b612624c001b39b42d8002f3, 0x6ebd842915324c982c32f5fe26880851044de5aeb916d06c0f49d00405bc1db4f6a8d99b61114a870da433a96e8b8544960e4659da4ce02a054000817d8afaa42d6a24b76ccaf33ad40d835713caded878afae54ec92a99, 0x6565a97f33165ace042aba57aa2e8189d16e2184504b1083ac4e30b2e4550448ea24c4b5a7b926c8dd13a9f1c5c8822c82b44ef24080429893f1250100000e95ea8ba060f4388e913040828112656be48b332b466b08b8fa, 0x2a4cad77af62d235d9c01041c4041c02013a2dda78eb4ea6b4268100000e977af62d235c4288817854995b312d4bf8080206103ec261720200001d0855ecbbc5e15216ac201204c20445810000074bbd7b1691ae2205e152, 0x400018221402a000d520f020002d81b5b355180580b0007980580b000ae80a8bc02008005b0a205760d600b0000e8440bc2a4cac0800b1b24088191222c564c88ef22ecf5c089e2e2d10d81e96fed98898200000e8440bc, 0x721268928b0160003204f0a8011799d661e2bc00af802c1f02704919ea2c2a83010262a81becae344adb53c57c9eaa454fafeb596eb065802653c2d2b3347e863761581a6d800bb355180801524a080548c6016000d9cde, 0x3c209012000166ffc1200047447c1100096c2424502000001002d8b5c1630698c80160057c440a681541802102a002b3d6857804000004002be02a00ba3a0342328b0aa0c064005b180846980b0000057c0640160741f005, 0x1460e40000b00b62d70010008322c60d30ea00800d06420c94590201b40557c28ba68c7c112f33ac048125a54e44a815c8a06e0e0b0a4e8720e0002db0700e00009b2880e0001e106e0dc000b38080dc000b317106c15800, 0x618e2808010000754080100001c21681000002c00af800b62d70010b180e0df03e02aa2e872905255740280000b62d70002016011799d6002be2830da420c9459015024a2e9a00963e0e01ccf990c0e0002370720e400140, 0x682a8c0580048818289abb5c7448028005f0a380e60502d894550040000057c0040160140828b0aa0c09886003b41a8a80dae6a39702bac0b44f128010000140580400208d0ed1537c0583004e57633050d0eb7b6c54855d, 0x200540e0386c6064398dd02a00131038070001becec070000a00c20380011b81502a000a00ad02a0011b01002000043c0b020001345a001a00292004a0c07402dac5e0fb2b8d12a06af971b01a90dd96b5322669183fd47, 0x3300d84a858480170eb08e01a75cf423b0e61ddb18100dc02c005240094180eaf800a02d5ed72a2741171d215660569e0266e49e947b87aff4313c00500000571b7b548a8aaeb3c3302542c2400ba758069d74e21a91d877, 0x76000e582604c001ac04404c0013101502a001bacfe02a0015ea8a5c74a947d3b4fd4f005af30aa0c0a38153ace8987a0c6bf7380e00b000c4e5001c0006e40a81500069cfb8150000055ea8a5c74a947d3b4fd4f0f2b7b, 0x57aa2a862f8c4a0740b1e56f6b8e9528fa769fa9e00b02a6601b0954805fceb08e01a75cf423b0e74283b81c0201b8058001662e20c81c0000055e9e55e6050e21473acc3d060150380981483b02a0018983b07600012bef, 0x3940ec0029aa789e96557f05a00000af8c4a0128301d3caded5ed72016204cc03612a900eb08e01a75d3886a4761dc080ab0700640a8258a53ced100b00079812825000d60168250003400a815000095e601500000402506, 0x72000009983ac75c878953cadec1d9c804a0e495c4107a0d5e13c30d00940017d06a0d40026807a0f40008789a0f4001a32520e400001330758eba3b0ee1a8080ab07a096748390e7220128008a437ed115f9100f4001a8, 0x1a00000abea9144971d03c4adeccc03612a160eb08e3ae43c1280d3ba4ac1ea4e4dc310bf0390dc33821044032118063e67a34280600001817c06000462c9c230004626ce378440000b8baad70840011b03907200043c0d, 0x6f61182482512e3981cd0aaef6921c02500098824849000dd67f84900096846837073690230000034900a2be0094180e8160dc3382100d04a96846837073690220001662e20e83900098812825000d6a42025000b64c32d7, 0x3cadec05becae344a81abe5c60b406014060110129681d06096c98609812427ab14b4afc280e6ae40de3d8a7b490680580000614028000014980280006ea13c2780010f178278005e6759879684dc2d8260000034900a1e5, 0x2a064224d015657c24c9849c0940037d46d0d0248004c4110220006fb3bc22000002050cc1d63ae8ed7c03d8a89381dda41040e4398250005a1370e8882050000550604c40600000201545532a48012862f8c4b4180e816, 0x4760501289702a0f41d8820e74281c804000004cc1d63ae43c4a88d1f24ac0a819088124558150000057c00ba480128301d0c0030cc1d63ae43d1d80506c2383185812aaee892e35154cab8ab2489894f2b7b04a2347c92b, 0xa4530058cd0f6054970820d402c00281a7c054001a935076c058002aa014028002af68c6d942872014000010094501180400000692004a0c074f2b7b5f001545625a6402d220605775c6892b25c6030cc0950b018ceb1d7, 0x887696d1537c180061983ac75d1da4457744a81b015154ad3636d06c2382913d00b5c4cf8630b059ad38157a22080b86a0ef0580c800002be00221da5b454df060018660eb1d74769115dd12a06c054552bae267c31858, 0xc2064000010088768a9bea5a9b1b6af8488180292bb0195c6895033300d8cf93d6027584700551475e95a3b21e02c0cc9803a57c730f79a119c1280b000558fe82500000cf301d03a0013a16d35478920c4103a00000af8, 0xf6018000012c8428731983ac75d1da1da5abe02c51537c0582726c6da1ccafd0a02b69c370ce9200352d3ae8260180300027a9b1b681900a5ac32da203200000d03a244f696af80b00da8aa6caee23832b01b44de1df882, 0x48ca2827b416021942edcc6c6018001946ce13c002360981300008780a130002620921240026897e124001983ac75d1d8150775debc41c0880014649b0760000090a1cc660eb1d74760110ed2d01633e8a9be7d80640a806, 0xa5a02c67a6c6da1300e94c0f6110220000020110ed2d01633d3636d2cd69c2204c000004cc1d63ae43d1d80443b4b57c05801633e8a9be02c1393636d1cc4289080657aadd20572a429c42207b0dc124350770701307bd2b, 0xa241440e83d2cd69d748150321302858700c0000080443b454222b7a24baccc1d63ae8ec1b52d01633d3636d2981ec0a8190981429158711c144b5c89b44144001ab4e0144001ab4d2140002374d41300000100c0109ea1d, 0x3a000eace2088000f0c0207a001799d6a155ded20059302ed0e0b02b77380e800b4e2ae480190000057c52d060138a607b37f072bbda400a2ec5815b6be054000010088769680b19f4553619827a758eba3b00c11175ab7, 0x14823e09c8a04a29e08804000dd62e83d00013a85577b480164c0bb2f62c0addce05800000d03a240100306f5f0876968300aabcc058cfa2a6f80b04e4d8db40e8198380b8731660380f40a0c3b4504c1282c08896053d72, 0x2c001799d628e8324a8150001815a2bbb3f5c55900b00000404d36a46a28678aa0e8018000015f0011b6a6c43b4b68a9be02c138058cf00cbcc2a8300de7580a81903aaf4a3a0cae40b20e1781cc5980e01407a30dafdce, 0x2b45016014000004020065eeddc7e13bb1202cad6057d944a81a7602c074128a52f45e02108d17b1882a80f26aeb9d5b410b60b00028104a094001de1ac094001d403a074001b941407400001b1367ec42916835749a82d, 0x15605130d3dade9da2002da06af15dab670aa1ab9d42364acacfd313e16c9660140000b64a8948a3724e902e05a0004802cb927481702d0007857a02c000004030046ee3f17bc882150e2d201415781560ac327762405d6f, 0x1f8ddd7bac10285ee4333bb4e5989dd8915f636c402f04a294b40e89125e80283d2143ddf4c6101e108001ab0940f400001b12bcceb56f8800b6b75885680b8003044780b4000010080197b8fc6ef81560ac3277624ad488, 0x90cafd02a4f2b71dcb426e912068000010080197bb771f84eec4af33acc3c578142cc0b93080ba281081681aa24af4a3a0c90e1681328a0886069508f0941300a00010ef34260004744e0250006b4f782200000201b02804, 0x10ef242900040f2b42880035695c270004744e4260000020197bb771f84eec4af33acc3e20512a435bd5e94741810930d7290e16853844834108001de1801100009b3061080026205c0b8003759ee0b80000400c3f1bbe05, 0xc0a2e5370050841315fb5fb12bcceb15a0175bc133eca069d806b0602c2f5a0ae903a4d42905501a000ea8520a40003842b0a40009d80b15ecf9799d657a51d06572a2721d4504404c13853851b3f0694d02911e14813000, 0x5ee4ec0a14c0f66fc0d0b901a4280b48949c9b85280d0009684697a02c00000806c0a0117b8142986fc0d15e1725ec3db771f84ee7a82e4b42355f8a52f49b89080501a6300c47101a00000a5a00cbddbb8fc276234bd0a5, 0x34000020061f8ddc1304212e93a4484c0004285580d0080187e37723a5ac0d0a5870598210002142ac0680400c3f1bb91d2d7814a61bf14a068b40e82f71500d0002d09ba448260005a1370e88720500000400c3f1bbe05]
private def c_0_5 : List Nat := [0x42101a008019bb8fc01a4740a16bb1256b0284c11b0e45c8350a8efc0784c00121a620800a8001c34b12981300001a008019bb8fc01a4740a16bc0aafd60b862981080000401a0188eb772141312d08d03410a23a6e, 0x8406ae61983ac75d1dd89c0a5ec5cc381cc22dc304c74e03c860545d26102d85b0007566905b00089a2b8540000f436d9f098000a607b14a1080000400cddc7e00d23a050b5e050341082633b6325ee4414c0f62952701a, 0x1cc485dfb8614b0d80790cb4e1b84005f3d0e8948d8db114447bab409c0e2b78490d40d4002268a017c00006035730023771f80348e8142d78152733b08416e1b1211770e2005a70b60000080d0080187e37723a5ac0a24e, 0x20000ea1a2070000020066ee3f00691d0285ac2d83512e969c314c2cd2601a800008019bb8fc01a4740a16b0840d4458e62cd0e01a800002034020061f8ddc8e96b0281082d81ab98660eb1d721f624ad60587311c5c835, 0xa460240000400c035be004000004020061f8ddc0691d2d76240a01ab980d45590a021621748210842961c16601a000cc09749c0ec10800002660eb1d74760187e37723a5aec485008f10289185ade900078100421dc1c445, 0x2010048105ee3f2d38ab05c08c000040120407e37712e96927489042000020090203f1bb81a5ee4ec0d000008024080fc6ee474b581a000004068045f14b5458100000040200943adf17c28ba2808c068000034d404a8b, 0x330474eb01449a084170420760013102e05c0013431e05c000008040120428a52303402d3080d5ee0841182e06a398529d203008c000040120417b82e0429840d00d2f489095035000010048101f8dde5b09412121c17000, 0x85624ad605a281401700b1cc42890dcc4c2295c306e31806c2d9d133e0b8001d890416c002683de140000040120407e3771cc59a1c04e0000040681ab120ec0201051b67e99ae80920000081a008024080fc6ee03545823, 0x5d222e602e0000040202e2ee0340d009020ddc7e11d028108cc1d63ae8ec2495a0764d5a0d89c0b69c5586e8703989088b70c131d380f826610284988202e6dac3605c000ea1f50a00000080d034010048106ee3f08e814, 0x74c13023d86a2205d5a0500b75bc2f8f402e000b58a512e9692738691242ae63fd0be0011b37d86216c0028119614000231098130001941fe1300024e4b425c3d81903200002009020ddc7e11d0280680684209c296d38ab, 0x17606cbb81902e530dfb8686c428bd84c08e0e1d341201e05c002268aa1300000105c064020090437300811d2b40ec9ab4101a06ac4849539814618fc12eddd2743917606cbba5a028a342749870c5ec85436b6a2020800f, 0x92094ad03b26ad054e0fc6eea37029bf0845a1370e804c360bd2bf5d0c66c3306094c7e89d6fa78af53e53a03200000804012040ad03b26ad040681ab121254e0fc6ef814cc11d3ac050eba3b05c25d2d24e1860861cdcc, 0x2a06df625e2305d45ec64756044068003727b00d8000020640b8af67cbcceb0040120417b80d035624248255d20ef0c8fc6eea340b03d215221a802f09419e9602d02c000008175e675987823008024082f715e0340d589, 0x197800900001804806000010048106ee3f00baf701a1eed38ab9100100000102e08c02009020bdc0681ab121241281d2b40ec9ab415383f1bbe05032b056181604c294731662f0138bd0359116905d80b8c55be9e00f, 0x2c00003002b996897b81502c2ec08b25b9c2c00a80000d732d12f78729393603702c000035ccb44bddb689702a0540000206e2ec08b25b9c2c00a80077b0d8080110000081482a16557408000008008010000120130500d, 0xa480e40401a0375a46512a04806c00002176aec500608864a80d80000400406804420369799d607c1e2b484500ec240d00000c0085d8e8b996897bd0616030c1c817032000068040026fab48075ea1040b8000040199288c, 0x2a04abb81603606a8301706e30c5801c1bc0480000600401000dccb44bdc6d0b2a480dc0401a03b5a4302bb034000035ccb44bdc650240576940e80000c0080200102a05abbaf75f0bcceb012b99688740bb77a0400c8da, 0x254280a8da0323a01c80c376074090000080057c56908a1814580c01800003001004055928da5eebe2e65a20340dd45d1408a6ec0e819000018015ccb44bde8301902e0dc618b00383780a80000c0097baf8b99689799d6, 0x64a2c80601503342abbc86032000030020020480c95a1b4030ddaf8164c95080af0561f628da50310e8120391bc30dd5bc48bf1582ad32a363b00c800004018ad2f8164c95083b29f32180c8001280800a80000c0097bdcc, 0xa194ca91d0e534074000022bcd7c0e01b000008008120334180b80c0343f82b30d5f02bd06bb202d2b1028a4160070af2d98740e6d28ca758d6608c560ab43299523a1ca680b00000d42abba0d034000010060245686d210, 0x96c2504848703a0000080401a01ab48075eaa000d00000c0080c812a0c05c0601a02d3e40d81db9d6d40e0160000180100102d3e409019a0c05c0601a1fc15986af815f229028a48742c00e5a55b20e4653ac6b30462b055, 0x33452919631d87441480000c0040b0fc024ddc9d81915ecfacf823c3291818341a4658d4e02600081e5a023000786e38210000180b0fc024ddc9d87d8a20624398c91225dd703304167c10000608080100000780d010000, 0x24059bb8fc03a9840caf33acc3c57b3bb9d6d6e487d8a36940c02090e8a01098c177224130330520c0226190b40a9742b1a814409292205a0b82c82000021de702e0008c5e802d0008c5b502a000018008161f8049bb93b, 0x3a98457b3e586c66560290209c81804405a8a30c9250a20a40000602cddc090af67d8649a8515f60d000002148086e4da505e000012bf3192b238c5105c000030026ee3f00ea611725858cc92149146e482600001801001, 0x6ee3f00ea61032098174890f20bd61b19958041f1a73a840a47801000001800820032059308126ee3f00e82f04c0ba44879958c64083e34e6dc01a5422760a6cf830a4658d4e0290000180b377024064100261f80ba44879, 0x320800815e632085395a51bc04457b3e75804e08c5604c1e6490293da04c0020795e0a40000200c2bc100166ee3f0080de0220480ea610325798c821b4aeb009c118acafd6cb3e91208c4b83375c0980000600408009016, 0x8ac0c263d23052098001da37269814800004018008166ee048100102bcc655f8fc9245864481303a9840c8214e569457b3e052868f68c551a112918ec04d4c4130005b6098130003b479013000004018090166ee3f00ea61, 0x64cb382e0008dc1682d00072d3582d000018008166ef452918ec140ba28d11a0440880000115f8662b0308c51828a5230520a4001b93f80a4000060040040981202c0800815e632afdbb8fc1bc04457c922c322413619, 0x86c8140880000c0080080402c3f009377276065799d661e2bd9f26103a080080de2bcb6408b1957e086d2a720260983cc892c20a4118330441118b02a5d0a66c4d406ecb8c16d8b8ef3cc17010000b6c1702e000a081702e, 0x1f8075308196761e40880a2bcd7c165c90320000300202c068085a4024ddc7e01d4c20645c96102202ae75b58a372409800474028050001664fc4380a2da9d0d51411f43b9a516e86e41e43a4ca0c7090fc9201400001486, 0x8c62bf172586788200001f628c870320000115eb6b2180b0000180680600000c0407e0275f004c0000f106be0078000fc4317c012000018090166ee3f00d010b4804c0cc399122340800000c0080b01a02169009377, 0x401ad200a1bc57ada95b032000030020200489d80c02c07506819912cec3c8110142c9af82cb92028000060040400913b018075068b92c204405325b9d146e48190000180108d57e058c60198e3690104396761e656016, 0x4e518079d40ae6286a1aa250cc58e028d23d46808800004018068190200489d80c02c0750680f5e6759878af64aceee75b5a0d4f644dc905f17cb0c51b4a081145430655015d0430b4a0144a7faea080001da37266810000, 0x360440000202003c092f33acc3c57b3e2760310681d02c064100111642e4af35f9120be2f80ab921e43eda54500caae851a80c308f5430b4ae805000004064080122760300ea0d01ebcceb30f15e0464321004341a9eda5, 0x396d61d0f316003eaed0ca706803d0532320640c80010ef280c8005b60580b0003b46f00b0004740380700003c5004d93f2aa64c599a71f42d025b1809a79c6b9416463a9ba0fb724038204c501c000030029f3429bb8b2, 0x1c000e581e03c001ac04803c001ad3e103a000c997903600006806026029bbaf86de05a830170193e40800f48c15da0d470f40580000201a0180980a6eebe1b78160214180b80c0ac3f8070af61a044094f140b42a7c8a4, 0x6ee04007812a0c05c060fe0ad3c55f8a4038b641cc6201c0941459f01c0000100600204c053775f0042830170181587f00e15ec34088129e2816854f9148072dac3a1e603d5fad98c54929181902d4ca883600371dc0e81e, 0xb6c10020000a081882000081e5d01e0005b4db01d000bb08d81b000008030130154280800f0240386d4f96ee03008a1064a054dd82b03011a3103904a0a2cf819000008950bb0fb1461d016000018010130140467cd0a, 0xa0cddc7e11d2d6030000af0140280000601a0040133e02004807813014dde854f95f0044070da420c94064c402a6ede202b0fb146d281802d3c41243a0723781909749c30c0cd236df7540d81d3005422101e12c081d780a, 0xba2af4492bc0335a40c0180007600c8190002e23b01900004c03073af00580b80012e9692748902c000ec01502a0005c47a02a0000900a47604c000113ae048000103ac0440000a3300400000a06c0380000200c0286d017, 0x8544048000040180980e0140100095a5f0160900c374af1145808164c94adc102bf0d8475d15795a4654187f56940c80000c0080980e022028020012b4be1458080b02c9929202b630d2d0155b205dd5bc482057c0b08e, 0x11d0d8afba254a5fe9dd3c03c0815d821a82680040004c4084108004d12e41080046e920100003526d00f00001a024052bd5797569e01b0b85fc01d0bc2a0740001d00600c00003c2600c00003c2407400003c2006c00009, 0x300000500433e189d60ca5755a00c80000c0080515eb6a378ad8d55761808a0ca174eb00c000004028035b52bc379bb8fc23b0d8070000040340300e0260286195a64a2c8902f80b0a2db780803168ae63a57880640edd1, 0x7f44a80c80000c3f2bb81c0300005101702e0000100a00c0212d0de2bd6d56c95b01cbe00a818b980540000201a02861858516dbc0c53c2fe199b1d5d0ba06000006004010af5b51bc56c0c512a06b8ec6019523469a0a46, 0x23a05a1cdcc17606402800004028030c349c25c0b81803a2ec0281c6ee4761c8050000080300a002034020176de16061819a0c07027d0ab494301fba50b95a52255faa15a16381d000008050061869384bb770344761c8ca, 0x23b0d80c800015041d1177030000ec0b102e0000300a01c4740d2611f8ddcad0767f50dc480160000180500223a3f1bbb5fb9d0d80a80001b756d90a65a4b4ebad745ceb9acb8080000280300212e9380401500abe1bb8fc, 0x20814078003b0d840800000c04401012026040052f86ee3f08e8142b44d5a080e0349870c8150ec05ad2a722557240b89034094dd280f0302000c8b9872150c24132ee47285852566bee8ce1f01e000050062b6071bb8fc, 0x20538c009fb3755808afb6e0aaaa1aa30baa8aa281250cb56e7546b924bc0980500050064813000a30090120000e9f90120000f0360110006500801000026cc7010000018050025f0a01bb8fc23a0500715a3ec2f85700f, 0xbca12cb59b5c81ac4fd9a0114f1542f5a35406882bc5775ccddd48ab0e0c07521558c4004000352cfc0700001574e858660b8a88040080008c4bb0080000040300a00548ec48055f04d4ad01a4c2039a0d3d010a02cb80f, 0x100000600500a0000080da4762402a8b6de0200700f0215d802800508c02cd2e40200000300f72a03c00002014c945912060403c000040035a40700e00001122060ad0aed71d1201c0000080200c02806d2300adbd45d97, 0x100680800c0300280a00f756bb26129a0f98000ea1c0412334153967c3681f5d00440380046c524088000100100680601801403dd54c20f8a680ea1d4ca8629a02000006b6f0215d80700001a014065b214cb296659f, 0x5d0a6aaed0ca028c14e0ec51b4cd458090000300280600800404d9fa64ba54e261a62d06a1135210a2c0580000601406246c2ad054d29cb3e0240000400e03c0380000800406005ad202c0200001200c0180000e0240d809, 0x158642f50e4c35cd5a2aab2c0240000800a0280380600802405d47a780343681f5d0046cdaaaa335cd42261a1c02800008018014030040174f2cfd32568986b980d0000200280c00f51e9e2b2551650058000020140480b, 0x20000180200d46c010000060180653200e000048062b40180000348d8540380300003002804c38a694e59f00e0000400200a03003d3ca8e02eb9ab455565802000012008021bb00400004006008014060070134f2a380b, 0x600800d2100200001005008a780100000400c04a950060000300ca4800c0000100600a8580200001c0280453400800001004a2c0080000cbe00100000e004010ec]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5
private theorem chk_0 : checkSymLeaf 480904 850592 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 3251 89 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 850592 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
