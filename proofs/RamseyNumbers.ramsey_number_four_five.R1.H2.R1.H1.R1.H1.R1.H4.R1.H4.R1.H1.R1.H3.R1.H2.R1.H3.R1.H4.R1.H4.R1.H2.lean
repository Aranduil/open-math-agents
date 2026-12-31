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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[1,0,2,5,6,3,4],[1,0,2,5,6,4,3],[1,0,2,6,5,3,4],[1,0,2,6,5,4,3]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 1218480) = true := by decide
private def ptags_0 : List Nat := [0x5d24b0006e14b0003714b0003d04b, 0x5d6710005d4710005547100007624b, 0x5a27100051c7100055871000518710, 0x5267100056471000524710005e2710, 0x5ec710005e6710005a671000566710, 0x5e28100051c810005d881000554810, 0x566810005268100056481000524810, 0x518910005ec810005e6810005a6810, 0x5269100056491000524910005e2910, 0x5ec910005e6910005a691000566910, 0x5e6a1000566a1000564a100059aa10, 0x524b10005e0b1000520b10004dcb10, 0x5a6b1000566b1000526b1000564b10, 0x564c1000524c1000520c10005e6b10, 0x5e6c10005a6c1000566c1000526c10, 0x526d1000564d1000524d10004dcd10, 0x526e1000524e10005e6d1000566d10, 0x524f10005e6e10005a6e1000566e10, 0x569310005692100056701000565010, 0x5e2618005a261800494618005ed310, 0x566618005266180056461800524618, 0x5ec61800568618005e6618005a6618, 0x49881800496818005d481800494818, 0x5e2818005a28180059c818005d8818, 0x566818005268180056481800524818, 0x5ec81800568818005e6818005a6818, 0x596918005569180059491800554918, 0x51a918005d89180055891800518918, 0x5de9180055c9180051c918005da918, 0x56491800524918005e2918005a2918, 0x5e6918005a69180056691800526918, 0x49ea180049aa18005ec91800568918, 0x59cb180055cb18005eca1800564a18, 0x524c18005e0c1800564b1800524b18, 0x564d1800524d18005e6c1800564c18, 0x524f1800526e1800564e1800524e18, 0x569218005ed1180056501800525018, 0x45652000454520005ed31800569318, 0x524520005e2520005a252000458520, 0x5a6520005665200052652000564520, 0x4567200055472000568520005e6520, 0x524720005e2720005a272000458720, 0x568720005667200052672000564720, 0x5169200059492000554920005ec720, 0x518920004589200059692000556920, 0x5e2920005a29200051c92000598920, 0x566920005269200056492000524920, 0x45cb2000568920005e6920005a6920, 0x5e2b20005a2b2000460b200055cb20, 0x5a2e20005e2c20005a2c2000568b20, 0x56932000569220005ed12000568e20, 0x5a262800458628004d462800494628, 0x5266280056462800524628005e2628, 0x568628005e6628005a662800566628, 0x5968280049682800494828005ec628, 0x524828005e2828005a2828005d6828, 0x5a6828005668280052682800564828, 0x49aa28005ec82800568828005e6828, 0x566a2800564a28005e2a280049ea28, 0x5a2b2800460b280045cb28005e6a28, 0x526b2800564b2800524b28005e2b28, 0x5e2c28005a2c2800520c2800566b28, 0x566c2800526c2800564c2800524c28, 0x564d2800524d28005e6c28005a6c28, 0x5a2e280045ee2800566d2800526d28, 0x526e2800564e2800524e28005e2e28, 0x5e2f28005e6e28005a6e2800566e28, 0x525028005a302800526f2800524f28, 0x569228005ed1280056702800565028, 0x45873000456730005ed32800569328, 0x524730005e2730005a273000460730, 0x5a6730005667300052673000564730, 0x5daa30005ec73000568730005e6730, 0x566a3000564a30005e2a300055ea30, 0x5a2b3000520b30004dcb300045cb30, 0x526b3000564b3000524b30005e2b30, 0x5e2c30005a2c30005a6b3000566b30, 0x566c3000526c3000564c3000524c30, 0x524d30004dcd30005e6c30005a6c30, 0x5a6d3000566d3000526d3000564d30, 0x526e3000524e30005a2e30005e6d30, 0x524f30005e6e30005a6e3000566e30, 0x52703000565030005e3030005a3030, 0x56933000569230005ed13000567030, 0x460b380045cb38005e2a38005ed330, 0x5e2c38005a2c38005e2b38005a2b38, 0x5a3038005e2f38005e2e38005a2e38, 0x5ed3380056933800569238005ed138, 0x564b4000524b40005eca4000564a40, 0x564d4000524d4000524c4000520c40, 0x56504000524f4000564e4000524e40, 0x5ed3400056934000569240005ed140, 0x5e6a4800566a48005daa480059aa48, 0x5a6b4800566b4800526b4800520b48, 0x5e2c4800520c48005dec480051ec48, 0x5e6c48005a6c4800566c4800526c48, 0x526e48005e6d4800566d4800526d48, 0x5ed14800527048005a6e4800566e48, 0x5e2d50005ed3480056934800569248, 0x5ecd50005e6d5000566d5000564d50, 0x5e6f5000566f5000564f50005e2f50, 0x56935000569250005ed150005ecf50, 0x524e58005e2e58005a2e58005ed350, 0x5a6e5800566e5800526e5800564e58, 0x5a3058005ece5800568e58005e6e58, 0x5270580056505800525058005e3058, 0x569058005e7058005a705800567058, 0x5ed3580056935800569258005ed158, 0x564f6000524f60005e2f60005a2f60, 0x5e6f60005a6f6000566f6000526f60, 0x5e3060005a3060005ecf6000568f60, 0x567060005270600056506000525060, 0x5ed06000569060005e7060005a7060, 0x5ed3600056936000569260005ed160, 0x564e6800524e68005e2e68005a2e68, 0x5e6e68005a6e6800566e6800526e68, 0x5e3068005a3068005ece6800568e68, 0x567068005270680056506800525068, 0x5ed06800569068005e7068005a7068, 0x5ed3680056936800569268005ed168, 0x564f7000524f70005e2f70005a2f70, 0x5e6f70005a6f7000566f7000526f70, 0x569270005ed170005ecf7000568f70, 0x569278005ed178005ed37000569370, 0x569280005ed180005ed37800569378, 0x910620108906201005ed38000569380, 0xb1062010a9062010a10620109906201, 0x994620109146201089462010b906201, 0xb9462010b1462010a9462010a146201, 0xac462010a44620109c4620109446201, 0xb5462010bd062010b5062010b486201, 0xa18820109988201091882010bd46201, 0xb4882010b9882010b1882010a988201, 0xb5482010bd082010b5082010bc88201, 0xa44a20109c4a2010944a2010bd48201, 0xb50a2010bc8a2010b48a2010ac4a201, 0x944c2010bd4a2010b54a2010bd0a201, 0xb48c2010ac4c2010a44c20109c4c201, 0xb54c2010bd0c2010b50c2010bc8c201, 0xb48830109c8830109ca22010bd4c201, 0xb5483010bd083010b5083010bc88301, 0xa1ca301099ca301091ca3010bd48301, 0x944a3010b9ca3010b1ca3010a9ca301, 0xb50a3010bc8a3010b48a30109c8a301, 0x944e3010bd4a3010b54a3010bd0a301, 0x9c8e3010ac4e3010a44e30109c4e301, 0xbd0e3010b50e3010bc8e3010b48e301, 0x920c40109ca23010bd4e3010b54e301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbc8c4010b48c40109c8c4010ba0c401, 0xbd4c4010b54c4010bd0c4010b50c401, 0xb5104010bc904010b49040109c90401, 0x8a4e5010bd504010b5504010bd10401, 0xaa4e5010a24e50109a4e5010924e501, 0x9c8e50109c4e5010ba4e5010b24e501, 0xbd0e5010b50e5010bc8e5010b48e501, 0xa45250109c525010bd4e5010b54e501, 0xbc925010b49250109c925010ac52501, 0xbd525010b5525010bd125010b512501, 0x9a506010925060108a5060109ca2501, 0xba506010b2506010aa506010a250601, 0xb49060109c906010ac5060109450601, 0xbd506010b5506010bd106010bc90601, 0xac526010a45260109c5260109452601, 0xb5126010bc926010b49260109c92601, 0x9ca26010bd526010b5526010bd12601, 0xa25070109a507010925070108a50701, 0x9c907010ba507010b2507010aa50701, 0xbd107010b5107010bc907010b490701, 0xb49270109c927010bd507010b550701, 0xb5527010bd127010b5127010bc92701, 0x9c528010945280109ca27010bd52701, 0xb51280109c928010ac528010a452801, 0x8b9431109ca290109ca28010b552801, 0xb3145110b2d45110941c41108c14311, 0xbb165110b3165110b4145110b394511, 0xbb985110b3985110a3585110bb56511, 0xa3946110ab146110a3146110a2d4611, 0xabd66110a3566110ab166110a414611, 0xac1c6110ab986110ab586110a358611, 0x9b144190a2d441909ad4419062d4419, 0x62ce51909b9841909c1441909b94419, 0xab145190a3145190a2d4519062d4519, 0xab1651906b165190a4145190a394519, 0xa3585190abd65190ab565190a356519, 0xac1c5190b3985190ab985190ab58519, 0xb4146210839462109b147190ac1e519, 0x9b148210bb986210bb166210b316621, 0xbb167290b3167290b3947290b314729, 0xa2d49290bc1c7290b3987290b3d6729, 0xab169290a394929083949290a314929, 0xab589290a3589290bd569290ab56929, 0xbd1c9290ac1c9290abda9290ab98929, 0xa3948310ab148310a2d483107292831, 0xab568310a3568310ab168310a414831, 0xac1c8310ab988310ab588310abd6831, 0xbb1693106b169310b3149310b2d4931, 0x93da9310bb989310b3989310bb56931, 0x9c1c83909c1483909b148390bc9c931, 0x49082000410820003908208ad4941, 0x69082000610820005908200051082, 0x5b882000538820004b88200043882, 0x658820006d0820006508200064082, 0x521020004a102000421020003a102, 0x439020006a102000621020005a102, 0x641020005b902000539020004b902, 0x3b202000659020006d10200065102, 0x5b202000532020004b20200043202, 0x4ba0200043a020006b20200063202, 0x65202000642020005ba0200053a02, 0x4bb0200043b0200065a020006d202, 0x65302000643020005bb0200053b02, 0x4190a0004c38200065b020006d302, 0x6990a0006190a0005990a0004990a, 0x6c10a0006410a0004c10a0005b90a, 0x4a98a0004298a0006d90a0006590a, 0x6a98a0006298a0005a98a0005298a, 0x6418a0004c18a0005b98a0004b98a, 0x6598a0006d18a0006518a0006c18a, 0x53a8a0004ba8a00043a8a0006d98a, 0x6c28a0006428a0004c28a0005ba8a, 0x6da8a00065a8a0006d28a0006528a, 0x5b992000539920004b9920004c38a, 0x6d1920006c192000641920004c192, 0x4ba1200043a120006d99200065992, 0x6c212000642120004c2120005ba12, 0x4ba9a0004c3920006da1200065a12, 0x6429a0004c29a0005ba9a00053a9a, 0x65a9a0006d29a0006529a0006c29a, 0x4bb2200043b220004c39a0006da9a, 0x6c322000643220004c3220005bb22, 0x4bb2a0004c3a20006db2200065b22, 0x6432a0004c32a0005bb2a00053b2a, 0x65b2a0006d32a0006532a0006c32a, 0x40004c3b20004c3aa0006db2a, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0xc4000000bc000000b4000000a4, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x33400000204000001f4000001dc, 0x5740000056c0000056400000554, 0x5a40000059c0000059400000584, 0x5dc000005d4000005bc000005ac, 0x60c000005fc000005ec000005e4, 0x784000007740000062c0000061c, 0x894000007bc000007ac00000794, 0x994000008b4000008a40000089c, 0xab400000aa4000009ac000009a4, 0xaec00000adc00000ac400000abc, 0xcd400000bcc00000bc400000bb4, 0xd1400000cfc00000cec00000cdc, 0xd7c00000d6400000d4400000d2c, 0xdb400000da400000d9400000d84, 0xde400000dd400000dcc00000dbc, 0xe2400000e0c00000df400000dec, 0xe6c00000e6400000e5c00000e3c, 0xf0400000efc00000ef400000e7c, 0xf4c00000f3400000f1c00000f0c, 0xf9c00000f8400000f7c00000f64, 0xfbc00000fb400000fac00000fa4, 0xffc00000ff400000fd400000fc4, 0x10240000101c0000101400001004, 0x10440000103c000010340000102c, 0x10740000105c000010540000104c, 0x11140000110c0000110400001084, 0x1214000011340000112c0000111c, 0x123c000012340000122c00001224, 0x14340000125c0000124c00001244, 0x14540000144c000014440000143c, 0x14840000147c0000146c00001464, 0x155c000015540000154c00001494, 0x176c000017640000157400001564, 0x1794000017840000177c]
private def c_0_0 : List Nat := [0x365160004558650da1bb586ae6422b80032ecd99b0008a8cc19032f33d158004328671540043233266400197672ce40019764315000197660cc00043232d0e0001976546600043832e661a99970010e0cb997000d4e27b53, 0x74c78e2f1c939ed122d8007126f9cdc5e000690dd9d36af1740019769ad34003a874474e2e00035ec80d737988716620b3665a71dbe1c971268a2d1ac37eea1a61d38b6000cbb3f8b4002204428b2000cac3232a001ac364, 0x87668a1eb308c4000da1926b7180d743a8c2000cbc398c00019cc5733315a19357320d90dc43866d161d51958a8cc1ae9a235ccc5adb698b717c001af6406e1b01c835cde621c59882634c945b364e3a2e1ac8b4d34d145d, 0x3671799b46473ecf8f59c0715195989d88cd17800379887165b0367370635cac66000e55c71b28ca000f29cf6c1190001ae35ede621c598826b22d3a634478e2f1c9688794e7b608c6000d71af6f310e2cba83246d230340, 0x1a0604d8a74d4034001fd4261400c0007eafb00681853e034000b80ec084fe821000eb1e81f78d000198b4637c7adce467000694de4578c6000d7b23332c82193573206b9adb7988716620b738c46b231c5a74c688f19f0, 0x8d4f42358537eb1a40000d40f1ac0000d44f1a8003e37a25402a3f580ef423480001a8220380001a899fa80001a819f180001a895e880001a085e800009613117021000ef60380d01a0023402101a034003bd7a0f45f1bec, 0x969a8533c13f68443e054500198322a44c69880d8b81bc895e5bc3792f14fb8007d8fb5f82467dcfc5d60767e4eb5f9bae7e8ebc300505091c00009312c93e3780001a8763700001a86e368008d0eb5d746c000f45f1c69, 0x11a05315d4991bd192303ee7dc0046f8e05751c0cb1388d8ffa3e3eeeb1d68a675c7f00623c75f1c5d83b47647dc003af1bc4692a4710009f48a9164e487407a3c0007fde646f47d1c0aea3c49eef5df3bf40e44cfbbc0, 0x75a931f93ae7e6ebdfa3ef15a2dc4d01802880c2785f5067dc003ef09e17d2a3ef0007f1192307defbc0023c7582a125c722bafbdf780047892d1c15d028271f6a464088f9f71138e40012495d2c0ab9d60004989285423c, 0x1b11c00021f03203d15a231b11c0004687d8fb5f82468e0fb9f8bad498fc9d73f375efd056bef3f8050fea04136fb00004f0be951f78008d0eb5d73af15a2dc4d01802880c2785f5062b4004683eefb1f6bf048d1c1f73f1, 0x53ea91e40b879495468c7145c13026a2343e45238800032f352fbce138f3e388008d0298fe00c7cef98aebad0c0f95d729f548f9238850234ec12abb2136ed5db3b71962711a25b4dc1494486254d1c0142771721e14a27b, 0xa4a612c2572a31cc0022e42a136390008d0eb5fbbae764ec2388008d0fb0531fc0188c8aea4c3ee8e2383be77e81de03c18e2085042270a4a602a2060241351b91544626c6ba138e00023400c2ba2988d3c34a8f14b6bc7, 0x3f80311915d4987dd1c2070428223991a4a91d50ca1109a07d0329f54898c3e0542dea023b0001443323a04d03e81907a550ad1d4002134463463a00004282239c741971cc0022743214826a9840c1523a0008e412d04227, 0x3f80311915d3ee8e2383b47ed1c5df3bf40f1d9e0021136f050426a1710493f415234f0e0b3c582ef260c3cb83306e0e3ce4ae1492d8a24461341422e52d0743c3ce000271e7bcd45c87c26bce000f35e73cd0011a1f60a6, 0x75af59d704b0c0a7c3b3d7762f65d9bda76af71db3b7138f750d00c0011a0061fe2ba299fb3f87eefe42811a0ec9514faab2e007c258125360905d98a4569454b9500960010da2e22a2790ea510963511584b0011a1f60a6, 0x4442686b2123ee002342383eefb05315d4980304989677a81cff20604282025a1223489c292982408dc8a8d6444030004680241351b91544626d09c741ae89d4c052096002343ec2ba930531f74707f11900c79cf48ff3d4, 0x46232d0c09a4d22dc3da8e50a001040543ee8191b81351a0023402144e822378960a48194c2242a07dd1b91f77aa144d26916ea354782250a001092180b0289290191cca2542aa52daa140022222688d3901377a00234115, 0x4d51c0000240449d9f60008d003125a3812cf392623314ef38004684d28883d91422a2894027643c860320b778ef25593cb0f0f31e70008d02686821277a002342070428212300c4968e113a8549829cfea3351aa602924f, 0x79c81c10a8577a889232384991d8538a23fa84546a8d0011a12623314f1d80046850aef51c2070428888a21e22a03134a4677cefde03c1786f15043ce40c8ddf629c0371c54018b79c002382ab23604d09c710011a05389b, 0xbe955db2a31bea346589c4b887936a3f8e28d4292225103600ca2a50a00234212194085153ce4e203e388001443612e3ce000edd18a8d00003125a3848c81c10a8577a9a51111422a879468960fc8191bc717d8a1400468, 0x11a15bab316e5bd2f262196eb80046814e7f5d7bb0236ec92abb403e37ddaa9e76c0a1468cb1388d51fa781721e14aa7c79ceb40046801892d1c285126eb5263ae75eec1de84f7649a509075194fc5fca337e0fe08dbb5, 0x4968e12647614e7f426a2e75b1b1df3bf40e819e0021782821d722744a151d68008d029cfe84d236f0d2abc503ea795187b032eba38a110a8a00b7a6216ef1de4ab27961e1e63ae00032c662314b083d2e8520aa5bd45c71, 0x8de4508abec22634534a2704c360292764b2890110b751efb00009646e1350fbec538aa80d8260fca01351217d800109a191451d111a2722614938a9823e35d1bc710011a04dc704461f88a115554fb10fbae0011a14280c, 0x1383492c3ad0004508aa7d50a0023400c496a15f82467e2fc83abf34d2a79fa0de48c0014280c4968e1d6c6f12625903a06042135043ae4271c5f647444689c898524d29c54c0261ae47d332850011a02c0930428204b206, 0x8d003125a3848cf48ff3d31271b1ea24c8ecf5853bad53c1d5fcbd77f0ec5ecbb37b4ed5ee3b651a2710d3dd0180023428543a084ff0937a4f4c539fd7a8f582fbf67f0fddfc84f236f612abda03ef6d153ad434f75d6800, 0x8d11b1d7a3848c92d2601875c2685b8ad4d29300046c75efbcfe0144743406f25475c0023446c75e3284dbef3f88100a23a1a03792a24c000140302844960013529f1be9180000d8d11b1d7bb0764ed1fa3f07e6fc91c000, 0xa91e00046801a931e93d301892df64712db1d94f4770ea2dd0220b4747f08b21b0200993324b0011a006a9e0ea2dd1d1fc4a81350d9161ac9050789e8ee0023411a14c9523b00053ea108dc710011a1198ca7de8c9f6000, 0x8f51e80000d8f4084fd20144c2786a2518f400006a1d44ea146aa1c480895400750489e63d00001b1a1e93d32ba29e3ba338ee0000680c3fa8110582143a83513c781423946aa518f20000682144e8753ea1b1a60414c237, 0x54a2b1dc80001a8750c8e3158a963c80001a0313ea663f4041dd8008d0035263d27a692e363b1766ed5db00c0c11e63ba6a8f49f4fd0218f0875271fb2bc275253b7772000069fa4028984e0d276eee5de3bb3f40008b0e5, 0x3f22823d80001a9e920a1c176158121f98f600006a851a88751302144c0008b2515002811909e1769ea3c8008d0035263d27a692e363b1766ed5db00c772a7d4215d14ea783a8b7464950fe15144a134132807771e40e263, 0x9aa1505a1d042eb0004684a8a0c5ba9f0011a006a4c7a4f4e3600c496ec5d9bb576cee42f96d53ea10aec7b4fa7e810c7843a7ed2689d2bceddd624b0011a006bd27a65751d0e422d1e490a9b44c9e920a1c8f615812232, 0x4641341326615404100a2b1383488f2564020023400d436f49e9a6a14e060268134149981082443a9e942c780000350da3a406900092854cc874130254f6ee40046801a931e93d3496fd9fbc710a046ca726a53e39d01a40, 0x7580023400d498f49e9a4b7ecfde38a011261d427a9f75839d3524114eeb519a010011a006a1b7a4f4d348a64241340920b4cc0841221d4f2a15d600001b1a12621b4faf49e9a4b7ecfde3880c758ee63c0e78eca785b9fc, 0x1ae35516a0b0011a0069162e0f49e9a3a4069005301f50a8c90e89e0429446b8d4456ee40046801af49e9c712e09a8ae8a703007dd620a042875d6a3a75a00006a0a0431e46b22c1aaeb40046801af49e98a712690519bad, 0x1a031263d27a692dfb3f78e280505c7653ea78278b74748c88b0d64d51e45381803c8b90789e1549e90e0bb04403953a010011a006a01498f49e9a4b7ecfde3897075a459dc8930ea13d348a642407c0c20b14208528a1d, 0x4168ed25bd27a6468533b17d0ecdf4bb576c89d46c7a15032d1e2a246a9883120b0000340627d436134fe1fa0420410ea2746e34c2aa9844e002363af4703446fa5549600234201310a783b0b83fb1dd1c3ae15a82c00468, 0x7d2459daa1b76c09dddaa20000351980c47897d18aa2158939530624780011aa630c4a880000d466030540cb478a891aa630c48f00000d8d05b40f8e77ec9a5fb8a6234849138008d0035008761708ccfe9888d80314fa9e, 0x4021d95124147682c5c1fd3111b02f96d4aaeb48dbed7dceb86f0ad4d2eb40046801aebdd8bd250aecde9a1d76a085db20a3f41353ea2544ceb40046801a82d008761707f4c446c496f49e9a274aa8f08d95d762fa134bb3, 0x3f49d01121d00082d472b744c9d0c4a755203550d80001a9cd0da0a41600006a0a50a8753a82541400006a744380910500001b1a1008761707f505aa2476905d6bf6470fdde93ac50af4d0e91b0429550501f4020023400d, 0x44af7607a263f49d0111fa0000340620a51c8990e2400203914daa20000352aa017e2fc08d8504789cc0046801a805fcbf87e2fc20440a81703206c0e8d8f4905bd47acf5decbb17b4ecdee3b576c86d0522e44af7607a26, 0x43aebdd83b276aed8061fa0311d9398601befb11da4175ca344d0a81389b4fd00001a805fcbf88d85b539baf3f482cfd0008d003500bf17e11b1d7bd27a8f59ecbda7b8fe5fc3b1766ed5db05f81102a05c0c81b0395122e, 0x9cd513ac000035dfaa2000035df2730007ea35a1d000034062010000363400c8d8805f8bf97e0fe10ebaf760ec9dabb63f43285389b7de8c9128a84dc271200d01bc950fd00076e8c11280001b1a100bf97f0fc5f846c, 0x35f43e80011ba3c47044609e3c8008d026e3c0008d11c05c477000034fd2070427fa3a04d77a889f88007b31a9123dc7d80002914f80efd5e83dc0000351222400003502bd9000035173bb0011a1e0bb90011a1e03ad, 0x4369d0c52904ea355050004fcfa23da0a7d6faa3d1507eaa3de802480eadc2a02249e891ee20a0009f9f420a7d6fa94846a8f4f415bc6b7ea08deca240a31e80020a4368280029851d1e8a7bf551e0923d8005211a812c7a, 0x8d1066058008d1036040001bc341f52547d60023409a7d40023440b7ac002344167a800006c087a400006c124fc001053d74c89d53200041686d3a2750011a1ea274000035eb21b000035e920b000829e8c698d8ebd05a26, 0x8f5058000cb46a255001f913c99c550a84911e8000d12368ee0e0008d029a0c8008d0328650003f4fbd12a3a2349645c8cb824255001f913c99c550a84910580009412a921240007de8d20900001b0720700001b03a06800, 0x11b23dc7c75e9fa09beb4849a42fc768f6002363af760ec9da3eb48424c4da431a237d2ac7c0011a05389b8e08ec3f09b0009323b87649690e3d8008eca7a3d0008d8ec1d93b576cfacfd4161950651d09351b0712d0b9, 0x8388d537a5513a37d36c7e01c1dd1027a0511fc000df0c08fe3f0008d8ec1d93b576cfad34c7a2350642fa258f91f52c8b98f800134a942351f40046c760ec9dabb68f417df5a69832894fd0578f70486c09d4f28f83bc7c, 0x8325b52da4644a2e9412960500623c23b0a08b5e801a443081448d247ca24003eb3f51f02b94f8f63623fa03474468aec194ae91a0902813a0611f4788228853800e8220023dc6c760ec9dabb67d67e84dbef1260620ca8d, 0x7a51b209c098290293abd47acfadd8417818eca0c40876b02e06bb683503e0741e82105a08a8909efbc4985f51632946c1c8f40612aa5c174a5c1422c7a00691042051034a3f0280011b1d83b276aed9f5a034751d88d15d, 0x7760a1052884e6a89d6bb9784f0de2bc77aefe9e63fc7f0ff9fdc008029fa0abd482f06205c1b81d07411019562ff40000d7fefec004687fafe0004687f6f300000d40af310280001afe1eb80001a7f944000776829eba7e, 0x81d0460f28909e24c2fa8b838069fea890011a9febfd0008b426a2c41813dfe8004149f9dd8284e6a21513ad772f09e1bc578ef25ebc15796fe9ea20579905dfe4187f102dff41b7f703a0041d802ff6358770c2ac414000, 0x41d011ff8000ee2510528984107a073d680eeb011bad772f0de2bc7562ad95916f5120010527e8270520d3d481705e0c3d60001dc4a0284149f9e9061562a05e3bc5786ee5d6bac829029ea3d682f0320c4088170360d410, 0x41501dd63ad772f0de2bc77aeac5fd061798ad9fe01c7f0ac9ff3fb80100a01bff0a30045d25f8020012f8ca4bc8500ea5f0008552f81e4be0010525380298cb847654aa848ec010000a1050ca4689884d81d8faef600800, 0x758815d6bb9786f15e3bc9796edc0020a4fc25144c018d904e3dbb0764ed5db3b7770eea043bc13a34e0940a1941412e2890008d63c0a74770280046814e29c000284150102681843f1e20400077a87a020005121dc4a028, 0x13a04e3da714902a4548000508293f4137d6ee8653ef4068ea3b11a0240752da9b8f8099dd0004149fa09beb5120a00c04d40624e0e2354b89542b8df03d1f92d23b17227009bb8536ee8003eb4f262e38a7a1beee00020a, 0x8d904dd83eb764ed5db0a944a32a0cbba4742a40046f462ee8003ef44a8940020a4fca25dbc137d60a1dd0ba152329f79fc4748fa3b01213a0754da7b04c2a40020a4fcede09beb05006026a037de24e0cc1c4aa37e3f23b, 0x45c000069fa40e0850400c4309882686245ca8407225000034fd207042820062584bcee829062422a5d528782bc57c5627854e968c50d24f429800468134299348b7134001053d2152f0a04bb9758eb4548004149f944bb7, 0x3f47f9df3bf780f05e13c378af1de43ca40a26a3ba3a4d2621234712365b46fa1314c978530008d0034fd1fe77cefde03c1784f0de2bc71351dde43ca44a32d1723379e259e6a068081352f00001a7e86589d466fc44b206, 0x1bca7c258008d0034fd1fe77cefde03c1784f0de2bc7790f290289a8ee81c10a0814c5763b11a48c5b5091884aa8f0258960ac1f1192405011d432263096000069fa40e085041fe0188180804b03a9e54d8240960023400d, 0x816189ff41b840ad9fdc0e83c97c0d864800ac51bc0217238e01a527e2ffe0291c8f029e0326e152001fa0a6478a65e13f27729cd513ad14c00006bf0478002343f314c0023400d3f47f9df3bf780f05e13c378af1c258d0, 0x34fd20612c15519a0f1988180046e3f4eb1d6bb9784fc63bc79152add2f0008dc7e9d63ad772eedf63c27e31de3c8a956e8f0002640508293f0a93f480425c6b020f5c534157a0fe9dbbd480ef320b8787f9061593f8, 0x7851d94f2070428223b89a53e3411d25f8de93ddd2330f615465a804c41912f8008d0034fd1fe77cefde03c17851d94f8d04751dca721353c6223889a09681c10a080188950301e09aad8312a52bc2b136a6045c0650a25f, 0x466888000d60aa8dd448008dc7e9d63ad772809e125e050f8d2fc778e89cc0fc714aa1903e41c4bc000fd3ac75aee5e10281351ddf1a558381584b28041e8c8320cc4c61900046e77a889398008d0034fd1fe77cefde03c1, 0x8dc7e900a1d4780392f20a8d51a4082ae8ee2691104d4467f509a195128c94c8cb4608880000d8e6a64000968de8ddee0d7530a240025e4151b90ea01478038fd469020ab84d4778d4809091fc44486144a980a4eea378cb, 0x871103bd51200006a1c438000c59884bc9cc000a956e9780024c0ec8f00046e4048884a89449f1b1d7a7347813414238498fac3b1881709a525814476888004681702e00046e4048884a89449f1b1d7a238e91e11e000, 0x2a03614022204af3000150420fd50e8d5542ef08a0a23f62544a23d5420010e28909aa8910bbc0003463c213544000a82107ea8886a8284011b42a4073f69311c23c1449cc5c3eb41aa2534a4b028a65508004769a83b299, 0x455110251a8f3cc58264f88485b8bd414f4928c711cafbc00264414f49e1409772eb1d6bd20011a05b8b700088812a687a08753da96506458a79221c8f353e204524a1d4e07c1521843b24f79e0011102504e9f1e6800, 0x48a00110a0443aa0c0ebf25288adfa9893141f42829b80e0451c9152289d9f9000506075e63f04bca014d87623c14c0924f554144c4a927e40001298a0f888a3522d7de4502823d80e251f800022a889e83ef454a50133ef, 0x11a1e9bd30008742991e4423510229f7e69a89096045a84d420111941a12da4d7e8580002010fa25133a9c47a348702504fe2e9fa000408621f9076424a212289a7e6001f1a4f510eb1d6bb9784916350117a091d0e894, 0x7f0fe9fda804a22f1fe0001c418d1ebfb00014c6a23d7f4000700d24a0fe0000d42a299916a842400440e17054afcc0014f2a03614c29144453811a295220012f22143af314029b0a6580a8a131709a853bd348a82d26160, 0xcc9145d00014e46d09a020011a94c01c0a2349298ba4f02e800189174ff14e1f80468d9fd11c530958660bc500ffc8ac6e40425527bfe4b03292ba3009e2e80027d47a25603bfe4b0329302300caffc000d10a08fdff000, 0x4a6fcd3b27717ead0720ba000fcdfe3f3000ff0700d24feff0003fa7f838940251178ff00027647a2f031a517f8000308514fefcc0021f42afcde82234222751180044285c4e3f30009a92f2047e62e90114e7a6a1105a4c, 0x12b1c1228ba0008850221d4bc5805d29f03a848652134468f14c81812680c722664fa48469298174001443ac7d4269d6a037731bc32bc20a29154c150446000b025e442875488ba3102e109a17446538a8c6a530070118d2, 0x44613409a2a77a9a8902734d288c0022b17454490aad4549ccb0223000044092ac2c0001020ba456fd4a7050454a21d63ad772f088da6a2c02e8003f24e6580002214088745d02544436142c6a4228b4280a229d01d0bbf0, 0x758fc0002a25109900c0b85680010ea73414fd45c2134aaa442682703ca014d8532a004c8f46a4b80455a1134969a522c19240849488007ea87429a0a5108703b28544c939343f4568001054697a292d0e46d44ca44003f5, 0x541faa1d46e8f48fa231a2a894881352aab43b8254ec88c00291568fc9488004e6fc8140b87e09563d01f1ce9a60c91a424fc80027309a09d2f0b87e09563d1701cea014da69241065093f2000f4de13d2416ee525bad, 0xaa9cd4fa8403effc0005612c8f1d63ad772f0a3ba5503ea7e3b0d0474ff8003f5456a89020567e600150950420fd46abbc50a450512230a8fcdfe04d4568102b223000fd5153bd406155fe00054444e3c04d46a80c4b3f3, 0x5009e43301c17e98d1f00012814603a9844854411a92806000140b84267f43b2888d23460100043a8105d0280ec2e1443ac7c71a509a1775a2542b09677283de10cc1348d2008007fe341f5a9f14c07e3ba558000011d269, 0x1a4891490238060011f21d4e61d9440d12271a5fa84d80680e37c02000fd50ea888d300c8984d49ef65100950a701d4c0231a49de0080043a9ce00c02568829fa8b84267f50b87651044e01a4f8de8f84a8560f89088a407, 0x476255f1a38498fadd718815a9a5d880047c9cdf420a7eb0045c4028d892df4a0b76287142bd376700d113b576ca3602bd18da899468004e613413c0580a00134a0383217d0b21219654531280039014002854444586ca7d, 0x758eb5dcbc2444f410ec6f1288e40889a424539d9a553100793e29b04aed4000d02349a5d9800444f410e8287628f1d63e375a2544b3b9484f09f50d077a8d14f81f8e29543e05650083c318cc4c2ec400028444f410ea43, 0x43a9f011a931a4f89082957c22705f87d7c09711c91d7c0001d8a884c8a6505bd379aed9ed00002646d4da5503ced8004687b4ed4002227a0875d884d77a80de6a5e76a90c4a89449e8e02f84f53eec4003b109aef501893, 0xca9995195f2be0015b29b5000688f8555168480fbda0000a14446d22c9a51d075762001113d043aec505a884c8871e9a757b0ed5eda992ba46d2abda7771b5eebde7c01d8c42434d31e84a81f3f227850216140001113d0, 0x50281113d043a44c68a4b134955f18df12a8e52124a8f4ecc0fa122be001dd80f12c928143d043a6203daa97b408c3b86352ea0555922494000143bb140889e821d2ba46d2abb122692c4d0df4e29a51d3e30f6f6872863, 0x50af4c5c2222be135152128329a48b27d1a48a149023310000500282bef4de120b77292dd6bac2be000143bb140889e815f4391b53abb122cf623b11a832ed5093db03ef7638a5531035d3da0f046279492101a457c0015f, 0xa05c23b532eb1f1bad12a1584b07c77283d403c20c626930a34198a3400289454848650a050a4506c3bd43c9dd16296046878002733103453221c170a15112684f657c0891604e9992500047c9cd4694e1a282d3221c, 0x5420006a9507eaa8511bbb050802368547f8fcdff3e04763463c4004aafc23b01f446001ff0148004852541c49891d5700f7c0000a721d4e69290f04d0502e0503da438a15250004e65394181f09aa348d81414c9a5f5bda, 0x4189353307c0f2a55d700023e04926a4d00088de805480ea846a95009a8302a89675cf853311f026939d70005288a8123e10001d43da5e75c00111bd01aa0a10046d0a901e3624c4788e1d7a73170835f5a4b4d28ec56bae, 0x446a85d723723e04100a4d1288f48a0d34ce1f54e8671c29493fa50172354000d575c8dc8faa1446f4203a4d41824d06a4e026934002237a101c6abae46ea8426a4d41a24d2680054288de80d52a0152039fa75c8342b096, 0x52813539a2b556485268002a0355113d043a47d3407d5020952f3f57782504aa10138381179f815408d59a4d454a7c0ea4e0005406aa227a0fd4a712052aaa939a4d00088a350d529ea6111800444a62350d51c2000a80d5, 0x43a2544a24f4900a1001f913c8712623c17057cfea48000355113d043a2504a950420fd5de24d46e9204f22f1387fc07a6804a1f54da817f6920000d5444f40a83f57788744a09542047d3407d49c8d91e89e45e2a126a2a, 0x43a8a83ca37400580b000017a1ed1a24e0003552423923e541113d04209352721c8da279268001aa9211c91f444eec07aae050541e83f57e71dcafa4e0008e5113bb01eab9e82377c627a3da1c49a000a80d5444f41083f5, 0x5420945e2115420014b14e52e2f813a135420006aa4847247ca82227a0841faa1d198935de09e46e9981287949c150a722b52aa45e6a4d0005414a1600a88dd0011f542ab02a0007c2049508000a81e6039fa0a80014a3d0, 0x17c09c0c4020007e90ec077a1004003d37a4f0905bb914ceb5f5bac4f693139bfb000875f0a988d41446902546c7fd1ea8223803c3ca68538399f10007ea53ca82987c2001d70bb048841d70005285394a8be04e84dd7000, 0x52ea220126b0010052694f4d68891cbd0022489de29c55438071280798f3dfd91a1c00011b86350e38030a6c3fe03c70000536a1c3c8e0538380000d877899d3cbd0020488fdc0713e9985e2ac8049e9569132ba9ad35800, 0x7c4ecd493ef0ef008000bd04c859f10007f71ee012644f84593da420eaf3c0026b420fd45da9455a53915a6b000fd426827454a54a72ad000875f12a14d615d358004d636150a6b0008891c825022fed1b8791c0a58a73b3, 0x48888700d80ae99d3c9fa020a2089bbd4f4904268be0f88651b89f1c0001d72a149a875de26b0ae362014033141e5e7a4f79e001de09e4204551c9221a83814e0e25002f413216806001110257f6f420089e79e84144051, 0x75c000130b7424eb8000e0446f4012be152ca84a8bae4f6365e6a7c4422f935a1713c9ac000e0446f410ea980a2eb90e3cf75e1e63624f75c0013ca1c2268853d02779e0008aa6b75c0014b8be04e84d50800542eb9e7bd0, 0x2408e000028438fad3ca7349c931f1c02000a05290bb79e0001421d75c14d003e31a8a250e24c4709cc5f3eb03092d34a990288e00024d8d4f410ebf50a6eba34a008d8351d7a1c75c00126c6a7a0fd5050254d6a85d7151, 0x4b2a5d1b8d802099d2c8004e62f54aa5929c964003ae49a8e0128e05425460123800062c1321216e829323d21a246d35402000f410ebae49aeed1c3cf4202ec6625303419cb7ab68043984f2394011b407a4e7d6a814a269, 0x7a0f3d00aa10ce1e4121fb40027d508001a6354a7a364ca14854c010eea05508e60c25bd5b2515402a9083d00207ee03bd113e9f5f5a4c4f29ccb780050299c732a1000f41110241c09cc5e826430848fe0cc13e2f0a707b, 0x22a8f4558001a627c5e29d156475360ab000354a7a804a2f3c7316e56c5bd0ebe1420871de0677d63305d8284f293939be34985b8000d54a2a00b78d329ef415080e7767fd0d05280f0212623c04e834b780001a8690d000, 0x7e49a50187c476050b700047088926a1113e5ba36a00050331398bd0f69311940712a5bc0024d470844663ae156381f116e000f412cc6a156934558007a08881246a446a61e78d30365b8559fb0a48d8ff91d01ca753387a, 0x4aa8ec0f81453c050000d1838f685304b4b2000fea3853e8f40fa551a3071ed0a60968e00020377a8f40014e1a0fc934a034760511c0002dcf46350ab7c25bc0024d75c8e11121113e2f0b72008da5bd4b14e1a01554ba2d, 0x50931d640775a255dca5f7851c52c81f544809352380005b85f07c3fa09c143d114c2b400238028ef534a59784299f82a17728ed2abad246eb1090ad14c001e10a67725b5d6a9f75813d50800766269092590007f52cbf2, 0x2dc888b78e00508e1003e313e7e9089fb0aef3cfca4c4782f85316f000454143bb416871e98198f49d5ec3b57b6f7469a874fe390fca793f2001dd8220f2840fc8bb3f2000b78e04448e14446d3f427c4a9fb470000568e0, 0x4eaf61dabdb7ba349ef1155108e407bdf7f09400d0be3142f14e2532442f80027b22c90d3e07617c0007002817ceb1f1bad15aee5e147a4b31c40faa24049a8568001c00a12623c17c2985f0002def40b73d17ea9acfc800, 0x17c000b716f7a0874fc8e015aeec1420b8da871e989e22a9d5083d876af6dee8d217c15cfd81a50494c5e0ad000a1d3f9220467ec001224e69ee3d0e424400238a7c1ca4880016f7a07e4700ad8da8704f2107760a105bd3, 0xce9f1e816e7a22f84f0a142e57c5f000444f410ec6d40044c4a87b4842f8003d043a5b81298a178eec118be12a19d000e00ce0010828113c389288e0000f410e8574a619c0d29c4fea688e0670000a0568bd49c8d1f1875, 0x7c6eb43c87b7729e9e11135451c51d01f8ec380000ad4e6889e821d17c87070028498f8c4a8790f69e92111317c001113d04389cc128264f8880898e0000889e80ad17a19d340be04cf88089fc13c8dc3d8be0002b539a22, 0x4d45b9e88e07a00a05f0bd416a2236bd33f41d44f91b14e8d108a5a0ae380000ad2dcf44703d00502f53996f416a2236bb17a61d450c768e27f00c01f2de0001427349844df1c070f62552016f0000a139a1d438a25263ac, 0x17a9ccb73bb050f4470115228a150024c0f6eb11ebad772f0a38c772de25603a4e7a019c6621042e3600fa824c0398338004028751900e1549b0b78000502b45ea732de9e85d8e0498f8c3d879464380000ad4e65bd3d0bb, 0x1c8075102187a02ac000aa4c607872a19442f40558001c6071110aa000a01288670f600056a730ce2ac133e21761ed0e2204f444c338000ce2b45e826156f886621804a7f03d8bb17c4551b8aa022a714e8e60f60005f0ad, 0x32a360be7a4fb85ba4c478ebc530be000035f68be0000a234bd14991b456a264382f4004697a31b1d7c6d15a8990e0bb000f41112851c31a9118d51a61ede8a1a0362a855a814a40885fa6553a474568001542ac65262, 0x2261350216f3f2facfda001bcfa92a15d0249190c238000861472661ac8600007c49e8dc6b2987b8a4235025430002343e540000006be43f6002343e63f200006be72de0013a20b134f5a0716e0011b13a20b75f070280e0, 0x400379f5254430624fe46f0fc1614f120530a39ee02745aa40128580005bcfcbeb3f68006f3ea4a844c26a3853c099472b72a284c53989520541faa8f02008900bd90ee6240018951e5408f22d4ce04411a7243e450c4800, 0x75e5bc000a956e62d052647a4ecd4902804e9f934aa82261610241382a1f127bd482f06205c1b81d0750f92052c6294a2aa2381600011d0a434d1c920000379f5254226fac2c23b40804c13a6651c3582c0002de7e5f59fb, 0x17d1b1d7bb0764ed20c89a0b0978652134ab075dd96f03cf4012189458a55dc3cc316000c498b04ca4d4b94f52a8a812189000a594918929e1354a22a0486240029229ea5115824312001151fa8d8eed140513fe349de21c, 0xbe0005f16e438f4105bd34c87e8fe20c1942de0c89453c8252496d01c9553387d5584751646a29c5b40000d7aa5b80046c17cebd05bd34e82f80016e09e8f4fe20b17c9d05f0004242f93a0e02dc82c4d18b1525b800212]
private def c_0_1 : List Nat := [0x53c040098e74e017c0005f2dafdc5f16e50a871e81fa1a68b10884f13a27d060951288bcfd800434f74fc8008324690918b000035fb16d0002f8b7285438f4105bd34c85b42f87553d1e8aec6a53234d3ea1a22c9dd3c822, 0x3f6fa1fabe91a4fe93ea3f7a245948c052da001113d0140929f91fb000889e80940a290dfaa914945b4000be2dc82de9a644367e942a1c7a017cb6bf77b0ed5ed98b3f234cfda2c8da53827bfd45a7f1018951942dd1ba55, 0x3f0fd51514e1b2001113d01a48414a89c0fa7e11c80f3f00011120b7a69f50d00f0468e53c07d22caad3895d2de0002fa227a02f8b72644d09f00791d2de8254b8751b29ec6c800444f410e20b7a6990fd0b80ec7f4b6a31, 0x1411e87385f0001446911c46c7e00005f444f405f16e416f4d321fa1b2145faa2a8e253827a2b3f83285b8a08f489c6c80017c5b82fa227a087105bd31b28d8693f545462c27a491b20005f16e0be889e821c3f4364b78d2, 0x4d239d0f2040ea0005f16e416f4d321fc4063285b8181411e8738d900017cfd3f54208a8a72955261dc5c8d91720012c0ca4ae8c0278d90002f8b720b7a6990fd05f444f410e16d1b27e1faa2a8e253827a2b3f880c650b7, 0x29c13cfe20c1942502ba58492968540570002f8b705f1c299105bd3436f61dabdb3f28891621129c13c4e9fc4b03286c8000be2f8b71fa4382e43aa981a814c8f2371260005f16e438a1505bd34c862e388d91261d427c7a, 0x3fe9a00e01a0460955985700094d413f43fe001110d91aa3640005f17c5b905bd34c8a603dc712e0a7e3d04f16e7f0498000be2f8b720b7a699049bd0444386388d91aa15d4f9700f615c000d917c5b905bd30be384c59fa, 0x3171e8fda692e0a14722554391b48d827036999520100260005f16e4c815c3b0b83fa7e86cbd0438a14fdbf544c14e36a3702204d34299522620098000be2f8b71fa0ae24c6cbd04382e43aa851a814ca82248da8dc08a39, 0x9efa2353e91aa1803dbd13fa07827800416f4d3228853257453a757a0889428187b046c2681f76aeee36a9f8f4f6c27a733f28e93d0d60441ed07a931c627c69a5309e0005f16e416991e985f0ae9cc5c0763fa04d4c07b, 0x14c954688b9000ebc49c6c14c001e80e10ea24c003d044501e353ec0a434d27a3612a039008750009311e273170298300008148d04b05f0002f53520b5111b5e981314f1c4af84f22a8702b8007a088905a884c8f4d4c8a7, 0xf42038935441340f8287c697c4a8d9000f41110b91b282d3228522cf4d3a8ad8e2f605f27376a135f92797b6eeca70d70447e507a921a627d088ad000a2009a0b7a688a36a7d09a2f870c6a1a6364004715682f800478, 0x1aa8b4a70501aea7d06c6d1ce2551b8100249bc56800416f4d1104d03f1b5d88e58ec1ee350d5310001e80d91c282de99701cb1ea3b46d04c06d332a3020390002221c31a86a8d30f69f4728e10011e06fbd71b292dfc8d9, 0x75aee5debc24d262c7200012a18203bd077683c29bfc7e6365ff3e0476384000280c0eb1d6bb978426a3bbe315aa88898d143a9544a81f8ec8e9ff8960f683d1a8631989806c8007a0888568d91c862070a884c8a143d9fa, 0x43afd5f08514468140e25350cf29e41888e0268fe21677432c3a8000f604d443ac75aee5398e4414a605c3d10eafd5f0a1d0a288d02a4f03818d29a8250c8f9e501e790984c40cb134ee9181f9000f11e318800004d443ac, 0x26a203aa3d3f2eb1d6bb97851c43d98803cf8c4b02813483d0e9fc12885a050cc3f80010e8135107e5d63ad7721d5e147047aedd27c6f7742684ac0a196858fe000544809351880007e43d813510eb1d6bb9414a61e8875, 0x4267e40e9fc4000014b25e536a004d11f424ab0091fc000141443ac75aee5e111b7c6a342b07c0cca00fc8008387f518a5809a1443abfc2e000009a88758eb5dc87b3f21d5e14712e06200f0287c67f12f8957a101c3a800, 0x2e000130a6003e3840009a8ee2542f8cb1c2ebc533f58d814e34875530134289fd8de8c02f8001342542f8cb1991dc304077a0385de0a22e02591ea4209a44c680ba4003840027c4e6a0dfda227a08744aa430f89785c0a0, 0xf8c5e828776f401140752a255e725f4648cc340220002f42b828498eb1d6bb97851dcafc714d45744d11b7c6eed3d1707a008a03a7852625469a5f482800342321a60014ba5c17e8000009a8ee8754485f8003843d863, 0x5328708d84f4aa050000224e6390140b80c0051f1bfe0f61992a9f90af0040a000758eb5dcbc28e2f8cfc87c0c815c000287769a85e857498eb1f1bad772f088dc771351c4af8d32289e01121d12a17e03a100463614b822, 0x1700883e2130c81583307b0280005d81405082d443d35328086980043a885020224d415d05c6d7a6809133d117a0001423c7591a5d6a02772f082b8004080a03b0b88d284cfc8220000a0110b84e67ec72014416a2142bd3, 0x8daec5e98138322b50e01f0f683c728e21422785f0e10280001101451004c56a1c17682de9bb18ed1b46b8d45228ae3881f03e0000a0bb050364300751c88f5f18b70aa848110001760a00a20417af40698570c09a9f1c07, 0x7f69a10100f4dc1980021a43ea883200044482814264152979328254d003e0204d54487c2b8000281ec3a81d15a135de2a250a82d113d30391ea3b0be54a098728114cc104000140820880001407407c000bb02808905a88, 0x5108882bbd30302f86506629c9500e8e70f8a6c5082617635c0c00046e14cb00bb0000940ea9b1420000a2220220493887c0008aca80d252ea4d148230cc0002b84d0c8f75ed86654482de9a7576af602b8000c8889e80ba, 0x505d0be000050268bd000f410e8fe0f81ec3a8411422ec728e2414a61f0bf553ea30fc2a354848c3e0000280705d8000280745080022c35c6a3f5456060332c30f80000a0470cc0000a04115a1350ebbc544ad142a0b, 0x27400009bac75aee51e8e47842804d92300004dd63ad7721d46abe147a391e10a013639c000757d4359090d6000fd4ef8be4569f0a713a4e6b354b13f1b2001e807b0ea2f45f27c1a69cc6c00002834c698000380755a8d3, 0x22a4203e0d81a83645e8132bea20b000002857caf8000ea359101151a848dfaa2a456538af8001ce1d409a1d79a97891bf50a629922a1613448c003af14cfd5f0c6c49e91428c77134a609d0cb4b896ca88a600095d2c151, 0x44244e3c0f820a7f50b8a612c23c452e7412001e821d04477d9c9998ac580b821c4147e45ea2122c3fa3c2c23fa85c810a612c2552116000004d4407543af85fa85348a2984d2163f20000a3bc2e0000113d06726662b330, 0x3fa85d0509614c834003d04128740c3e17ea22942a7d1a4a611205346e23c8f2684727fd060231760695988a00005012a0c0000500888f000061050bd43a44e3c0f820a7f50b8a612c23c452e71140010e970438828fc8bd, 0x4e69a873a021ce00009a88758eb5dcbd03f2f08722734d446c918e72289e03202352e39c000140c8190000644341360206400005091923000828fc9f9000f404501341aa20331131f04156188a00004d441134071e10eaa2, 0x11439c5e8be40848c2a20a7c2fd51e2821761ec298a648a85e3b88a0002f5069884e634dd99fc0f61502a0000a8a582a0000287f0fe0007a4f08303b9758eb506800510991428764f848c003d0026a21d63ad7727e4723c2, 0x9a09d162952a232c003d0036a05290ab0208046581380e2544a24f1560000e81254632c00024036f411126622a38c558cc17e32d4129d1aa2b03aa5615a0748ea70546ab8ae8ab000ce61c336333159983d003e874b0209, 0x8886ac6a0268b0724072a29cc3ea970fa00055bd04441ec6ac6a196134568124088b4a71210a033135273198000660ba7a004203a015541f46600052cab08f8cc000f411107b536354120cb45a53a01294196001110d5, 0xec9cd4b94e8041d8003d24c8829d9a960ec0003a84117a810662884c813c2807650813c0007517a1ec50a0d3111e9398cc0011a911be115632c000140fa2ac003d04442ac3d8d58d432c082011988b07207d2a29cd4a87d, 0x17a2f87180019688869a0950a834660d55041d9088e68ee2685121642e38470800196888278d51a62f47222c4e65454b8d300032d1104f1aa1d869a0d45a620a727352c34c0020b510f4c098bd15a8094c8d30009781420a, 0x128224462e442c0000a04441e00065a112422f40c20445a2f8280ab09f01d0491e0acfd1048000285810480046e998298250f47ea0396000032c09875458a2203a3d0aa8dd2789440287473121000050080e60001d42084f, 0x68d18ce9b8e3bee34eb1e373919c45222196384718d54124547e1022e083d0b0bd07804c7222c5109cc6820d8e0b0c82a6a4f48610d08a0000501221a000051db2180000501e03c0008888a8d51968b46ba040a015a03a4f, 0x14c9150bc771c20019cc326ae6421c336333159a9c548aed922c195370eaa2fc616ee6be2f3603b2229a608a000ce4ccb57864641b21958a915e2b1b8870cda2c3aa6a717e30b778bc6bdb01d967ccc0d11ae6b6da62db40, 0x75f1e00946c42685c6b8a65302542f85148e911ec80f024000708cb7a07e45ebe143a82889c783fa84d0b8a612c1591d07b0242ed3328241804800014024048000cb7a07e45ebf57c2875052214082f9411231768f03d853, 0x7a604c5e818404a642f800196f410ebe17ea0494421c50a17c6a07b5302ec2896d3f03494116f46c048000cb7a087142bf57c28753e8d253089029a3711e479342393fe830118bb034acc2f800196f40fc8bd7ea87470a0a, 0x2e039c5e85417c150003d02e0348708411b01040002203ef40a813827eb347080050a354660d20010c9ab9906c5195cac5d32b17865800380764530bb000ea5d419514c0002f8121982580005f0248344a80002482d44264, 0x2417c4b3d003e5c0208d80463463c0d45228414aa001b0000118180263914427341a3448998b52e9c50608f4cc08c003d02e0a148a0640a834548a9741808d3b0230000482f896044f40b80e70a82f46a1151b2360003d0, 0x4e69be388e61b2a6d0d1822fcbfc510000280786c80012c17c090954443543b0d3412408558d445a8095118829c9c139a2c1cd1e850a9b434608c02ff1440004b01212a17d110d54225c08a8a24124843b0bd8ee85c3b000, 0x3d30ea301927546c9c8ba574ee4cea8e3000e75cf1eb1b0001abb3933315a1c0a26987085d8a2000d5d9cc3866c6662b45466118c5db3e39a32c510a20000484a85f12c361110d50ec2ac69a091a84087e0a217a3906b18b, 0x6611519c99e8650e219b262465b4da3876b6670b68006e4e8cce1be70e5b4001ad86a48c003308a86788f00035e6b9b9102001151981e03b238ce799e3dac81ce9c01c60022a3306a6cbce41b63807099cc3866cd106c1a2, 0x1028245f29222a2ac2890b4dc3ac1e0003f51ade840738e3f044866216000cbadb0cc0008e0514021440022217a0f0330131c88b090a884e63408a8fc41b1c1619702169a93d2184340f0003308a8670b780067c71ce41b6, 0xf2ab515951804a503c80012c0482f8957a05c06a1152101f0738bd3108ac5f27329c4d0a39225287f0c218062c13c002220783546604f438a141e0004440f11694e4580610205051101d068cc3108082b27349ea584a078, 0x67cd321d11e3da73e31c606e45b4b7b9e70e0f1e801f2e013c2a01804644cc58d20ac9c51b88f0780000a0560ac0006aa4847247d113d043a5403ca6653618c2b22b5140782b0004903542b0d7486158000d5444f410e950, 0x6730c8c8063000d81aa9b509e00045339864d5cc843866c6662b3538a8cc01e35d344cc5c49cf688cf8cd9c9384765cf45e3ea760cac6574e648f89020780002f895024259abb39870cd8ccc566a7151980a236d18471902, 0xc60019037988716620b6009ed9cf8b3066c795a233e0f8701a018d0c61e4513956b07c8cdba873c7d8318003ba641c7339362705d40a2000d9dbcc438b2cc4c6863704e283c9eb320d05c49c10f8000cbb3a0f2000e4466, 0x71835c0035336d185b03aa1446c86600038f1519819e0f8cf9a21a838066dd3b9e3d2288001a5356d303e0000782299cc326ae640ccc566a70e22a3306ba688d79ae662e2431b608cc6e0c93733ced119f19b384e79d39f5, 0x10e0ccb3e69879631ba974e76c660006bae08d79ae0c632c001df3bcd9c31800114ce6193573210e19b1998ad1519803c0c63306bb3e69847865b603ca6e08fb93078000dc1bc74eea4ed91f000700e13a932a6e0d945c, 0xf8ddd9f195380ea4660006730c9ab990078e004543866c6662b454660330cab773446bcd745e6b6d9ce592128e694fb34c198001cf39c37c51c0019b3d0e7c908008646421c3953a2779cb0cc380ea4d29f6678e74e48cc, 0x49e8bc0989c0ae15c000140ae15c0001212a17cef09410a22c90ae21fe22c000140a8484002390aeef4c5c044da03c2a0000be254090960ec5c02a01804644cc58d20ac9c51b88f0460004533933315a1c454198d80d791e, 0x80e93c4a0811121e0332921d61453706500017cb7065000258093d01a62ac29a018023983d25e53697c328530000482f8651428f4328000242590e9700ec08c6a1151e88404f08b0ae5b4c10000be259fe3f317a5b400012, 0x1986da30b60204e3c8f0a287472da21958c066db9b88304f40558d3444541048d41f814c328131c88b06b18b80e93d39951128204448780cca4c758514da228000960be0484a8652a08246a22217a06116a0231053870273, 0x3426c1b139535e67ccc43832a7e1cf39d3e66ada61f90006a4e1c5a3ca78db9ba334e7e0001e0660e00ef9cd72acf9979d938075dd40a232a330001976a02880005f0242544b339864d5cc803c700228ccc566a70e22a330, 0x39acf8ec9d769ae9a3199574e0f0001e06b07e4dcb307007a4e6b3e65e764e01d773a28a1c34469a7adcf1a5356c98fc8003c0d61a98cc38e7199032f6fe684e7b883f2634e6340386758ec45a3ca78dd19f900071d97b20, 0x3330e19311e67d150d4432320d60d59fc700d362b1c0688d4d983a974e6da309e971e360ef1d36cc7f4001993f2765d3ba632a7f00008a35e6b9bc8cb00065e11b271140019cc326ae6421c3363331519803c70032c451f9, 0x364635d3b663d274c6c0d7000ce61c199078c9a2a11e67c6a1a6c56196d74e0344864d5cc8353660d61c01ab3f87f4cab7736d184ffb8f3c4779cf3663d274dd31fc00022a11b6f7546bd943713247fc003396ae0f065b5d, 0x8aa2ee1a8d7000ce4ccc550782ee1a83c0006b4d842364c2ec0033933315a1c35707832d9335d23ccf8fe1c21ae2ec7183c000ce4ccc38078c988f33e8ac7f0e1454350d3465b5d380d119435766cd4d980d736d184ffb8f, 0x5263ac28a6d42e000db192746858000d73fa2ec1e456390d61a9b303807045134133482e2644a6887b4e839e41a0022a16f34ce7dce1d04160001e454846c98fe11e350cf8fe8001c708c5134d3767f00042363c38c00199, 0x2108005e81808c6205f2c44e63dd3da18000050230460002580905f7a05c0118d442039073a731a31e14aa004000002f81212a25a2b3534441d86a8ab1a614d048d41f8194098e4458358c5c0749e9cca88941022243c066, 0x35cfe8bb079158e43246b0d4d9833e3da734e821888263221c446f65be229474300004a8120becc19f1ed1760f22b1c86b0741cf1cd8a90ea300d73fad4d9b34c348289a09f47385bdae2166c485de801f0825c011915, 0x11e860720e74549cd510d127251a38a951b2a6cc217f62e8600009502417cb802322a2f40c0463102f9622731ee9ed0c00032e004008001ae7f45d83c8ac721ac3538a8cc106b3e4307b4e81ae73d130d644a69a288d220d, 0x39a0f0e40bd030621158be4e6538a0a7b52c3f49c2c459a0f41e8000280f41e8000be2584a8121760f22b1c86b0834ed33e3a035cfeb53661131ae44a002cd9a6217348f400fb4143a5c0118d422a4210816d13c15c4a239, 0x6b11519820d3b4cf8e69d04306b8b7c3a7111810bbd003e874b80231a84550816d13c15c4a23911e0f4720e74549cd510d12731c54a8421b2b354d93b3085fd8b83d0000502104200017c4a81212ccc0b80232104546a1d0, 0x6a7150a88d07664b09ca2b4849cc5e89b8e2a55002581b249d4d83a2fe0a98a2141604ec4d800672cd89c13b000538631335dc4e00046818c318000140740e8001380741081d00032eb18210000be254090961760f22b1c8, 0x176f410e9700463508aa102da2782b8942428e44e09b4542f40c2023102f939a7b528a59f50f01fa1dd2b91d55055caaaf41360002f89512c049e81700464550e8d42da8404f0571288e44792113835c009fd079158e40bb, 0x34c6a1cd141000630683961e0000cbc23881142289ae6c50e8c6c391a00001e4563902ec6b80113685dae16f7103404d80066d1599c8b03dcd04e09bb6983400033e73e704f5b411600004b0120be2559b0d73fa0f22b1c8, 0x4300022044364a834000d7079151983538ac2ece41fd07ad78d11ae7151322509b682668f734407a000d21c169826c000d73fa2ec1e456390c91ac3538a80f44dc411e110cdb36023c5059f0a23820f40016f23c504a0800, 0x4390b8ddb41144ea0f59a63b6e71c01d4442000451996727f0a096f34ccf6118cb65064d0f36f440000451ae1c708e12c27332860c93668510a50da1c3770b90f0008570b10e000682288f09a674886c0018d31c648c9b8f, 0x84e71dab18e6c013db29938510a5b89c94387861739223eccdc51943a3168edba87527cc8f80019638db8ba83628840019984632d9408a6727f0a0a206c4884c7365440000b78e367232db89b16c471611c2584e22a14429, 0x7247851400069e898dda27000d4d9c19944c0011019984632d940e31147f0dd9a669e884c9a1e3fe878001996827f0719c584632d943626e2884d89c36eed78d19b023e89110800640d54c722400108dbc88a35cca071c25, 0x3f8878d33ab37e6a1123564507f0000e38470961388a332de5aa9ae6c4d98c9c28852dbd0e42e450ce4b79bb68286cf59b47108a0000e3114718dca288b4288ce1bb70ee20f5a2800038c451a644e6490dba3376764ebb32, 0x64cca378462000c783c8a86bcd622f6c0dd0dbc62460000c79946c08bc000796b063c1e454660d78d11af35ccc5c53606ce748c99b731ae511480007a35c1e45941a7f0b7b4368e6690f000440666118cb65038c451c5, 0x6b88c21d460462195b03d003e5c0119151e80e9000bd0300d0c42c017c9cc7ba7b2160000a034068000090967a05c0118d40564a01d03a0000501582b000259110761aa2ac698534123507e0ec0ca04e03a4f12820485865, 0x3e0e8b80234004547a0bd0300d0c42c017c9cc7ba7b03e000cd1ad664d7114a30000714e438b4520001e1c50f20f5ac18f1af1505110b35c5061d22f6c1181bc1932160004a8120be0f41e1c51aed05148a20f2d60c7c54, 0xca0001e33638a0f4328cb650881bc9b003ed700f800078cd8e287907a35e2a1ad6b063c859a4382eada6b3c34c7d11834e03e6bd17b606ce64cdb98d752e50ee0650002540905f0787143c83d6b063e2a35e462195b03d0, 0x1a614d048d41d809603a4f128204448784021987d0644ca0383000002417c3002504a0013216e4bcf481420a0263802682645aecd4b02504a0010f01f078cd8e287907a35e2a1fc35ad6032941144d34d210b000c81aa98f, 0x2dc0008aa227a0fbcb73e17f65389107b1a88ad5696e000455113d05040703d8d42a28ad4b8272dc001923586bc194e30f48a8380000960be254093d02e008c6a20017a060c422b17c9cca729617c0004b0124441d86a8ab, 0x708502113b186002340c3084001e81c626c0e0210380002580905f12af40b802322a350b6a1013c15d0e89447223c9129b2dc1dc5f1ad38a2f40c03404c809d9a7b5243dc8eac0550028aaaf40140000a02604c0000a16e, 0x389880e0004b896ca711d0002584a85f0240f62a03c66c7143ca1e03e6b5ac06535f0ea3010b6b8d78300be250f40b802322a8746a16d4202782b89447223c9089c1c00ac6b9225365b83b80a1c839d152731a31e096293, 0xf41de40a4684740e0d54721500889c46e2e0722144e6622388a01be394342b64c4068088007a01ec26aa231084c5d27329c48a3d27b1bcad83401a1702e0002635642e05c0001bcfa92a0de0000363907b0001ec3a81d, 0x84b09db33628510a4c921c6dd0ba17c3003e0004b05f02425485a1e03e0f19b1c50f20f62a1ad6b0d70329af874d7a300607a0874b80231a84550816d13c15c4a23911e30d0625e5371dc4d0e2022a045f81c00005008811, 0x8a1144d743a8c109213456332cc0cf35531c735bdc28852872170a06d8668d2341170000e79d36822800003d43c42c0e0cb65007cc72180a8dc40e00084709613b25862635cb4288528721742f8601500042364b0c465b28, 0x8a26ba1d46017064dd50b8001158ccb3938acda11c408a1145149b48a8cc05c3844367105d19b3c4d91d29ca34cde86198f170000cbb5118600211c408a1145a10ba3222e80019c7386f8d339e74e7a45d0008a8cda11c40, 0x332c8d991ad246669b243423a1949b000216678ce39f23a000cbb452160019032f33d168d41a6746394001ae8751805c1c671664d9032f33c79a2d1a8386699a61bc73ce94f40de0011522b1996728a4e29b466d08e20450, 0x2a08402b0234189794dc7713438808a8117e044000b838ce2d149366b4d6d8f9af35a48e1d460324dd0d93aa326cbd0f4328664d8001a033c8010f00032ed2100000170719c5c454526ba2243a8b3106301921bcea8d90e5, 0x6f0861ab364318e588f16f078f40158be43a5c0119821a4934a82480ac4a01d0f46f684090a3970c4d82b89c11e0449100a53639073a2a2dc9cc68c782581dd498384281089c00a0002582f81212af40b80be1a49211c88f, 0x154028001975f22a8000967a034c559504120e0550380000485514e458a2c508aa000050550aa000a311681e1540000a0aa0700004b0950be04a2a01c84710220c4335c0f61d46035a35c91c34462d80a08a2354691d0191, 0x8686ba1d460014638c7b6d0140004b03d1ae072119238686b62a44088310cd743a8c08c4b7b6023c504511a4354e80c8b78430d58052220ec1806a8ab1a614c1c3864120946a0fc1d901d27894102804330e60dca6d0d173, 0x242542f98e014db0f036d6c464dab16f0791522001c324ea81e8607a02f90e9701a4934a82480ac0e90812126c15c793801161e5c899111600114c45710e0ccd83d00108e20c440380022a0d707a07211c4088248cd6c43, 0x7181805d3d03b8609c020c00111dcb20c0000f19b0e23680005134d3763880000a078d55b019336eddc5f8002de6640503c8a8cc0c73566d8d88f01936da22d9b1c5700735cf99b7106d1d521b376765d5b4d34c22c00096, 0x222444000943e824888a1b222000cbade436000ccc5417e504da4401440281e3303266490c3aa71ed59b6060174f40e21dc304e005d0003331505f9413691000e16f23ce7e248a20140f1981c588c832240d031a64dab36c, 0x1a41592695042015d0e8110464893408f5365b83b8494708d8a4a9247462424800028624c48000290091d0003e8124a5a36470000cbac946c0004b0124441d86a8d30a609603a4f0f04444a0644ca804072340002048a0eb, 0x3a00054ab74c80a1051f429c1412a212524eb12781d29e49ca5bad528ee41218a784875e1bc578ead9590612c25b11e01d00065d84a3c0002540905f4e6098c427c1ac524752bb4740000a0352920004a896024f40b80be, 0x34a6add0050000664511ef85c7cc61b9c7520742480012c0484a85f3326d2200a20151511a3d00562f808a1d2e008c6924d2a09202b1284d04887a21024223c2b89c5365b83b849474391d9a7b17a0603d9897d51dc0ea04, 0x186e707804a03ae78491d1224e000e8008806e8c89946eeea8c9112000ea5d11a51240004b3a0744129110761aa2ac698534120946a0ec22501d278921282050d84a000259e802b17c128a812829a8d82500002812825000, 0x72d0a50e04903a6dcf9092094710d58047346f80200002425868440186e71d38f0468e45e80be43a5c0118d249a5412405621c3d10805710a2417184a00022cb78bf23ce7ccd83c333150a09b48800701e8ba6c402998050, 0x940022a1be4680f45f03a092000329af875181c332f33863e2d37d34c6a0c6b6232464dd183d0011000503c8a87103cb581e07710c36c03a000ccc541162fca09b484909a2001c1445bc8f39f0140f0cd83d4182e9bb8d0, 0x2b4bc8370000be2544b0127a05c05f15042034924121138159268570229a09000f41c03c00096333150a09b43191000e11e88a0f5bd9827a02ac69853070888a820904a350760fc80e93c4a0814021987306e536868b98aa, 0x24223c2ba9b10a5b8bb07701e1b89b03a00017db680a6d874a200e00dc3a8742435fcbf5710710dc0004a8120be6640503c0dc9cc5d2b42e8ecd3daa8404c44ab9175e83dc3700002809c5d0000be2553e2a9226414ae952, 0x3680100e8c3074de0781126b0010000960242542f8048a822c5f941332288da01d1868c62016f23ce7d98192430ea9c7b566da644c63a774a7a424b9e094181e80be022874b8023304349269504901589403a4d0489bda10, 0x92e00e89db744248dd9a5682e78f500400063dcb1dd092000cc80a6520f0c9992754dccd883a0000f0e287933202994b5846263c0e992754dccd881d0000281e3776c46c4c6b8c6d07740e8003320281e4541162fca08a2, 0xe200006ab90dc0004b01212a17cf63d043a5c0118d422a840b689e0ae25046921092418250001286f8489105d01240038e745170dd9a5682e78f501d0006640503c66001194c4c894cd8da1c50f20741d3776c46c4c6b68, 0x21840c7386e4f81241322b2e81c9d992d622c0cba81d000051e686e0002544b0120bef40b80be1a41592695042015d2447b046044ccb025d220037071030a88898f11da0bd5d82f0000484b0be490f40b80d202290d3e074, 0x15150021ae653132251b4078cd8e2b8035e1e41d06372a651b01d7204e09ac1ac660689bfb680c0f40158be022874b80231a4934a82480ac4a1341222028409088f0aea6cb718103a6c5d41bb678eaccd84a220244a382f, 0x8000cc80a079150021af35cca62644a66c6d0e283a3581e40e98f0ca8bdb03a936ed8dd41dc0080001e199015150021ae6531322533638a1e41d1b435ecc1c006372a651b01d739a074e59d5734074000960be25409199, 0x9158e435301515198460874688d7331681130d61c0894d359f00166cd18ddc578c666c0e8496e6e98f184a0000f198195362e9c17849000794f1baa05e000a3b8803a000054546606640232c3446b9a03298986b2251b4, 0x74c2000033039a741c00740010e19b03c8a80122b1c801515d981a20c06b1a69bb35c1c5c519b688125b9ba63c61c40045435d0e19b4560140f1981ac380d359f1bb092dcdd31e30e2001cf19b678d10dd9ee73a1800003c, 0x69acf0fa9c1336e2845902324244d8ba80e20021c19969ad31d11f5122000db1b775022c0045435ecc0d143866c0f00245639002a2b8603581c44038a03a1c40043866c0f1a69bb009158e400a8aecc0cdb440e8d80db9e5, 0x17e0000233e23c1281e456390d4c052166eed88db98d6c01d06639c6d05bc4f000870cd81e0048ac720054570c01f231b4c69acf0e099b71422db01d73b4e0048800870cd81e0048ac72005457094d4e2a3303441c631b4c, 0x100e280e96f092dcdbb9920920003883c009158e400a8ae1283c9f43eaead9f1a523c279ab0bf3b6d8dc019013c0021c336332c81a99b717e6c4c93aa17e000ccb2036ed80ef9953910e1933367006c4491d867c738e838a, 0x32a2fcd89b72821f1d53a7738648532347a02f90e970046349269504901587a21024215c86885120b8c400000780122b1c801515e1c091092d119f19b380e28248000780122b1c801515e1c09113cd34d287166c129a991e, 0x320db0248000780122b3300927b59f08038070445c3866c72005457094d4da69a514c648f4baa74c6c44880012c0484a85f0091581e3300927b59f1c139002a2bc3868866cf607166c1283cb538a8d58c69d1700641b1b68, 0x31ae58388000920122b03c6607b59f1c11447b058454344128e435301475dc01e03b4db1ce18d34cda0388000241281e0048ac7203c80a8a8cc21c4570e2124f69ec688cf8cd9c1710200e008b42e2f8489a86c075dc0041, 0x35c6b2263738946499b3a8376705a60790000122b03c36e1c4251c86a602a2a37736c649af38a6e666cb79a670ae5dd21bb0f20002484a009159a980a079151981a23da7b19f39f382289a09f53501c5b01b7116d8dab1c9, 0x6a7150d79ae358409b044c3251299b080116cf9a21d71b0e00ed08b0000f0023538991299b456100ea0d8ba2092d043884a390029981ee39a73dcf3806d0750c6b8e116000dd9c16982000004a009159a980a079150db879, 0x12c1c42503c009158e4353014cc03c88b122cf88f3600e8735c53803c0db0c6b682dee210b8be1c21e40008b0f21c42503c009158e4353015150e09f5350d80ebb803c0769b60d831a82db40910001e43884a0780122b1c8, 0x6a7158e404a0921c43c8a23687061244167d09a2191e35c105b01b76ee6d9af356714634cdb9685001000012008d4c248793691062196f8a86ba2b03c1447059f071094720053300e8735c538870085cf00be6d810420800]
private def c_0_2 : List Nat := [0x8000ccb5331b0c9b1b7774c640c91f1700e3cef8490001062a11e03ecf8d403c00838e11c5610032c051b774cddcf883a00001065c2365038d1003a03edc4c705403e000020cb8460281e00264c7f0208000140f22a004, 0x38ed8dd33a43207a5c8b8a3c4d10d0c6473a8d1e80be0225c0118d24d04887d90811ea6cb71842fac04050006611501e00a00908c718cb6507142091e03ed4e2b1fd67cd10404573506ac1d1ff362125d33776ac7a4e00d8, 0x37aeac1e0008b4e9cf9b4d880860c699267ce3dc89ed3a0e281d0003e07a5d538a36238dc299b03e0000245a38e72051199870d4da698d324ea80519536238d969a5336e9dc51e901400009095008288ccb533250e21945a, 0x4441d86a8ab0821249b93059407c0001406412400014072104000960242542f804330f405f170046349269504901587a2102420f02b83c000d64cc356644889e821d1282207cae010b10d94c4131acb5b41c968274da69a8, 0xac3d1081210ae214388740003e4e30885c01c40000412c71d110761aa2ac2084926e4c16504a000ea9d01923a6d4dc618e0740000209639071daf356644028e0c5a03e0e8ca9ef330ea9d0992376d4e2033431cd81c603c, 0x6ac721af45a0147040fb630741d10c18d324cf9c79ed3c0e29c89e270a200ddc238490ba134288541e4050008510b43c80012c0484a85f00871d913566a71022c99931c389069986c0cd0253d017c874b80231a4934a8248, 0x54007c0000439071daf356644028df81f6c00e9a9c408b21d0cca0d67ae8ccc1fc3c8475c519b0140022cc4b41a69a2a08a37b1359a44e0e8000c699271e0e80000431cd4d9f18d324739d1b8a37a741bf81f000010e3b22, 0x26a22c4f2b117e3300005f12a2fc3dc7717e000092141c82dc5f80038c5984889e0006b8b1b0a122001e803738cb28458000242542f8960ec0e1110d504b01c29a4f1288047329b43412d0701f5631dc4d13a0f200007019, 0x1c46a03a34f7566ec1e000008258093533326622ca0d6aae2dbd1c60788883b0d515634c298494220949840749e1e04a2011982743226501c0f00001212c0103b03844435412c070a693c4a2011cca6d0d04b56c18855879, 0x6a664a1c32f66a714d8b5e754684f338a1c2000050d03330e19a83c875180c93aa1ca6c5b98e00010e0cc9c838acd46a0000080281e355330cb01d1926acea8e338b88a6c5b981c1c46a0d33a31a0001aab53880664cc03c, 0x342d8dba9e0372e09c51ce1c00000200a6aa0f0684321a915c7008a206d8dba9903727c1c132271e634680000090e0cc87c65e6859a8d41c26c4ca9c6372ea9d3b883867907810300066597b208706843e39e1e000191199, 0x38ce2e229b175464a2cb298887f0680000083821d4601a00288199931cd58e338b88a438c9459653110fe103000665b1b733f91122cc411c4699d1ba43b243800353324dcc729030000106800a114660cc8d48aec8197903, 0x1a915c709a12062287807c386e9c7080000867a2d1a8386d31cf39d3e640c001984006787000033264d960d0000010050e0875180818d06a6c819799233ceaa2d1b1350e2dd19bd014000021031c10ea300d0014664c7356, 0x1aa2f83b03804b01c29a4f1288047329b43412d5b0621561e4970cc13c0c1588bf0600004b01212a17c022227a02f90e97049a541240564204842b8f210a1c42b8003c0775cb10e000010051f236e7c59032f3cc79c70438, 0x63e6bcd8328324dd1b71b21e4001b9b63640cbccf0e08b473cd41a6748eacdd9d36f42780009600804a1d46039071dab18d21cdfc2b8d504a2fa038764222ac6985326e93c4a0784020c04e8644ca0383880002425802057, 0x36466591b3825ad54c73668510a50e42e378e95d39a61bc0010f1b06c90d41ec3425a0005c1c6452cc991a2671714e301121146688f4508a31489000068c42cf61ed70c478000b838c4da1d0f235c448004237168a5ad35b, 0x6c24d9abb236eb0ca1c19032ae45bb07c74ae9cea8de000228d81a02464b59943326c000cbb2b25a0005c1c6452899c59b9332c8c90192326379d508a3646b5bb0f20004da118b838c3c8d732884b09dc5a29372379d50e5, 0x6c4d98c907c1cae78f3112000725978b839eddcf09e7718378000b838c6e514a261e4c81978de32518090112870229b093623cd5dba9956ec6843e3a7386d00f238773873ce49d572c2e0000f265ec805c1c64526e46f08a, 0x6410e1b137732ad903e3a9387169d39e3722e94eb071000010051f11a0d4c70b636eb0ea301926e61c59032f13c798cf4328703522b9908b4685c510322470c0500035d0ea3032023b158e332f6a67b8e79c91bcdf5ac18d, 0x114d4cc69de680dacd387c73834000323333158e332f6a70c9ab9908701c5c39ee39ee21be8de170479b118d13c000451998ac719903538701c45c1b96b0dfdb0b750f872cef43f32b16a1f1d5878e96301920e2000ccc56, 0x33ec81b01b51c2001aeb6237240c001971150ca19923332cb9909ed3ca378c80e1378715c3b5b3dc73dce39e34ed74dc9c76c4df4eb0de000d61bfb8831a685c132038e3840008a246d5db51c586e735c44366c06846f000, 0x32b171ba9f81bc000ccb2f39edf4f732033f0e19ac32320341cac6532a725ba91e6783786800032e22a19433246659908de67ed1470b5738b0ddc443633637800199864cb8c80e1378715c39eb39e725ce3963e8635cf103, 0x3ca78dd18d00003844510332ae99ba9a4206000453a76ec6948180032e229a832a348384001998ac719979cf6fac80cfb538702e0680de31a7788f3406c270cfc45a3c20bc680001710e0ccb358accbd90432320e56329b2, 0x3e634000323333158e335b65ec81a9c326ae6421c08a13c67c68387240d00783586d6378ef98d6fa278001a73866a62d34d206794f1ba3240000ccb2f64067c4545638d0c8c84383dc341c43580f8e78d39c3353169a6903, 0x6ba71c4f0d0000c8e193573210e0ccb2065f158e335b13c6786845a70e70c8909e0006662b1c6870cd5904323206b8ce45a3866a1a61121a02e0de3777526546800035d0ea3032f640d4dac37f342635b11921ca799cf39d, 0x878a0c5528e000d84352820006b8bb22447c00323672cc86f1ad36108c4542584ede4d732823ed55123566c4d98e31933723ca142263fee20e49923c2671bf3928b4754ebba3224001993233463780000a1a002800004, 0x34053d97b86114d84c796f6fa42ce597500048ccd4556645bc0032328ecbd9922629a53c001af875180a6b5631c635be94d000e2e229af875180cc941868680d814d0380f48eb588b06687937129a001aa35c31a3c9b114d, 0x240286bb322eacedab224340cbd0c45944c834c10571aa0945f4070ec844558d30a61249824f1982503c09d4021913280e312002200d71145bd9e1a41c2d3c3a1820000108f8d7664718dc8b844ce2e22b5c6b0c900e065, 0x6c064cc50006bcde0bb176000d65b89b22ec0000218938ed58050d767664d0c18e304d80250d20000484a80438e129e80be0225c0118d24d048847a9b2dc5d8250002ec6bcbb00022a3d0bb18a2ec0007d97d5f862800096, 0x31ad7c8fb5e86b0d19904a3145bccb1a339edf82b8d504a2fa038764222ac6985326e93c180940f0275008644ca03818000008cf9cf9bf339168d18006c0e58dc391318439a23903ce658000cb6ad08d94326332448c7176, 0x346cf9cf9bf357168709963d8e64ec0d20006fcd50a23560000208a2de35ce3b3b6a66348fc35868cc89b1963be73db5b616fc6d5d518a1c2d361742431909a16c2a346000021bf37ae8cc500012c010091c76ac35d9db53, 0x1e9a047aa00c25c090950420271070bf24e52de3ab22c25b11e14b000dd9d099132c000718d7880cb4cd341348d35a5874312000d69b01767f1bc8bb000010050d766447e1ac3431271d9db566bc349a999231a0c04516f, 0x7a0874088232e04893408f5365b83b95024a8e0b61250002542f8122d89cdd9a922d80002f8124f8c646896c000048c912724c4958c319306494000960be2540923417c3552447b758eb5dcbc378af410e85649e08c08922, 0x3ca0e8efb6b3a0e791a3d017c0441121d2e008c6a9504901589fa6824442090c7b49e23c7c888536b98b707211ac04bc94b05449494acb0685b0738d61d4af4110000280b4b600002417c4a8964680a85f0d54911ec2b24f, 0x7171141a32f3f863e2237d8b31041eb613968008599a0680006b947340d85001cb39adf41a00012c254020120be0286b8d21770d61a356644d78e29c845238d1218943063597b3528e681003413da690d51c470aeacde996, 0x6f0089bb8e032a088001e83dc35ca09476830d0451a4354e80c89e26780880000401435c690bb86b0d0111c638e6e45c38b6b8d6222865068e219738603851cd01d01c4229b0b416fa754d21aa756028000d71770d61a065, 0xec2ac2093741e5116793f000029bc3583744940000a6c4c811219965847c000d0014d88e40d4448cb0690001ae0e99934a6b0890e40bb000088053556c07a1bc0340741c80011f1760e80000a1a0ddcdb8340007b8051a1, 0x14d88f70220e477ce71d0176ddc6911f38ec88c735331adfc01195726e44d98020000104b022014d88f707239c7405d8d223e71d9118e6a6635bf8d06ee494cc2006824fc6a857005130cdc4a70a20001000008258e38be, 0x74cc9a0b7886a78a1a371348e8858194740704d51d86aa1c80039f3d6cc9978b01600000200273e7ac050d06ee088cdb7824a6e8cab5e648661a3a0038c71c3903d0e4001c335a33c1c80000a6ee34071b7136208800004, 0x1a4761aa925000e89d01aa3ea288690000080e80100a144d04cd1ea708ea0e29c36bc2ec000040e40080536265ecf8e39bf8b4288f61c11a0cc86f1ab3d6de1af17670a6e0d91a46c0e88ec0b00000080536273e7ac390d7, 0x24a00002072014d88ca0bb6ee088cc32c3d46e8f798e400d05c636033812994c4c31b129beb6838c74daf33c3362ec000040742ece39c86bc2ec0000432800805125322789c233c3768845d8bb000029b1371176691d13a0, 0x36677514b7e3680004519834860c0008a1c2669cc179000029b10bb6f00e8cc32c31c5b01a04a6c02ec0000a6f00e81119b658661bb872004d888f83c708634d8b961250a09290b23a389afb683b678ceeb932d800212426, 0x31aceda31c688311621c4437c0000208a014de1b137d72ce3ce31b3850d79b0925364cf0df10375076cdf00032edc1951a437c000023321a0029b11c7644d78c73600946acc1179730634c1b9671eea0da1db36c001b0b6b, 0x3d6de0ca1ea36ce10df1df31e639b5c608741c800004014de1990d06c4d80df43a29f180e335e2ec6c9c63aa1a50a0e01b38ba496260a275112ced98d724da4ee9be0006688ec28849098e000000834005362114608df1cc, 0x1761c9bc03a330cb0c716c068129b00720002ec58072868008053621bc0e9bb822330cb0f51f23de66cc7341718d821404a24ae119e45d0e400005435648ddcdd0de0002c0394341a037a1a8bb0001c80100a6c42ed990de, 0xe46fce084a69ad80d29d814c2c0001c711515491b5d390d79ab322332d4cc6c38864cf9a21bf337169a6b8a3a240cf636a3d2e20c8377366655c8872000010010723330e06bb2f688340111c739066daf002000029b10b0, 0x6fae20ef1cc6d4e28ee8710e2000020d71a03522b80a6ee654111996a70e00136238e0d19138a31a2c0f69ce8b4d81c7b960941f1d49db176da8d99dd6fe2c00036174e76c5d80000835c1a0d01a915c11438332029b133e, 0xe30e8cf4608b4634edb7d366e4c873680ae3545f00e0ec8444e8ab0924c0660640000485f02580e1d829a4f128804698780c89940700e0000106b8d0014dde1c199160cd4d8b8c7546546a457044c803e3a9004d885d9b3, 0x1aeddcca8d01a915c114383322c19007c752cbda9b6287467a3045a31a76cfa37d74a6cdc990e6d015c6a8be01c1d90889d156124980cc0e20000209601435dbb9951a03522b822870664583200f8ea59a9b165ed4db13aa, 0x4029b119987035c68377044350cac57160c8197b350f86c5d486439ce280e9c38b4e9c1781d000010050d76ee654680d48ae08a1c199160c803e3a965ed4db10640e22ecf2c5a3867d1913a531a6cdbe8640000104b00a, 0xe200805362875180c722465e51ce719e1a0dde2d1ba386e2858000008029b11df03a009bc03a1a0ddccc32c23e639a9b2f31a380e719e3ce73e2d0646d070c72b8a38a8a5c2b35366785c9b8d3181c40019769219000004, 0x4e78ef81d114660d69a025adada09da306e89a61911bc000053623be074c74606590e81d12d6d663c58000014d88ef81d3b01c45808a330d84d692d6d663c328bb340801a09e5306349a61910e2000c79d867c2ec00004, 0x2431ed2790d10a241718480000484b00a1aa0945f00e80e1d90889d15634c298380921e49820949e5204f8945989750084b090188730bf5368695896b1ca1200019735e4c21d36261b0e4c69636a83940000a6c4739a018e, 0x73cc80ef81d1bc120cf1478b4800683770446a0f39ba3de141d038d6b075024000008258090950be1c40e802014d88e734031c891a998d1bc678a3a001a0ddcf39cf3747bdb438a754718242227a02f90e9700469202b0f4, 0x6aa074053621a0088cc32c1c00f0cf18d6fae58281c96d015c6a8be01c1d90889d156124980cc0e200085c2824a1400001d004029b1071160c81979ce73c121bc03a6ee0887009234a785cc8480000083880a6c42c1979ce, 0x74de038b2f03a121aa941868651b1183354eac6919169a1d0de9f46fad38c68850000102435503a029b107107451cd037825a801a09ed3066a9a53ab10a6f4fa37d744634c88740e200096b4d322659d01e510a0004b048, 0x2cc5a5878de0000281d3780e2cbc0e8486aa5061a19411421451341334e7dc20901a4e31d542824a3788588500001024002014d88f61e36c272cedb7d73c718de35e1bc0000201d144029bc1ef364ea1af1c31200000200a, 0x682668e039f0a10a2261ec24b12ca69c61bc889e80be43a5c1240562431ed278f920c22046ae61bc0004b012008718f60d504a2f8074070ec8444e8ab1a614c1c0490f24c104a4f26a50c4f894116974258bf0c49790d2b1, 0x1ca5d82a1c63f853c2a000008669a09a4354eada69a637a8c07280003a121aa9418680281d3781bc64442c3a8c01c5b138423acf048054348380000960242542f80410a0281d3780e2cbc0e8486aa5061a1946e2349c61a4, 0x144d04d41bd392e69c210b3d8715c5022000011a69a837aeac2b80012c1200e854658029b10d0078635be9986aa15c6a8be01c8443b09d156124661300920000207165e121aa81d014d881d1416f10d042c3a8c0378c88e0, 0x4442ae009218f693cb80f920c22046ae606000114b7e0780000202238e0740100a6c4340cc034390129c536039c2c19f1bf3822881a0000080740100a6c4121aa8710a8340111986580f0c6b7d72c71824b688991282b9d3, 0x3700761ac346c4129b0030348cf0c8ba07447601800012c2542f812008088e3b22014d881a03a6f0d78dc04a6c02c1a998d3900c0ef9762de075990021446fd9f1ce39ee141e0903666f5d038d378141ce13f1aa54124056, 0x38ec88053620680e9af1c8304634bb16f6f06e00139671e142141b424a76ce8b2d73c6f001000008088e380a0680e8bb35e3905bdbc1b803b0d61a362678645d03a21a4761b0048000010111c70140d01d1766bc720b7b78, 0x38e27811000008028df9f503a3c01100033315597b2024667c4f35d03a000010cb014000050020040000236203a088e3b220680e9af1c8060608c68481c26fc011df160dadb0b3e3c068c1e1b30040000203003a12070822, 0x66273818000014010ef82225adac1818f3c0d4db518d1ae691a91c3176cc4e70220000280236125adacc79e06d40f06b9a43666f5a0b900606fc32b2f3400c00033e74679c1800000877c1d1986d46646a02267c738e7b89, 0xca71c24000008cbd9f1bf078000021df6c26646bb6a3c07e5bf9b337ae44caba43b2cf9d19ce3d0e281a000008088efb610606646bb536d4634fcb3139ccbd9f1bf060000020223be660c183a648dacc7b5331ad48e18bb, 0x712e78f5848000010050023f2781a9b8a66266cc6b4465adfce79e53426cdc4baa448d7c3008036269dd2034000664e71e967c760ec8a6060000ef8220600d0cc183074d059236b31e0f0e70480440000203a648740d038a, 0x69a7621c198144704b78497321280039f0681240019d3d914485c408a00d0001993300e896b6b31e0c00000a00877db08228b4384ccc381aeda8f036b34a0c01a0d409273dc49c713c0880000465ecf9a21c73b012024800, 0x7471cd012d6d619440000014008111df6a6150cc03a6d67402bc418861c4ec3ab34e2000000a732e78cd16f388d0438800698d34fa9da73c15c000223bf0e06bb4c69ada8fa9d939ee742a000014008ef8300440f197b3e, 0x38ce2e2284a000010051df0440c1a984a39c15040198074dace838a0ae718e3c41716d72224450440000202210021597b3e38e720e11d8090e6440000008664c7198662d01a51c33b05e44280000877c4019931c66198b4a, 0x334eada603437a15c2500065d08e1c4508a314a29b8b7067accd3886467202b8000086601d02209471c2a1c8664e04e784a000d61c51d00a8000050020086601d3536406810034139a6a9b5bab69874220c4388869c38b8a, 0x120e7440000008780113823f270c81890000279c4885000028020d7870da9ab9cd1a86ee2d10b8aee74cd9c37142000000200812a1c0d7698d34fa9d737eda9901cf3b267dce84a00002801004330128f699f8b4801901bf, 0x1a8e29c11d00940006b9cf3dcd5dc50d4176000021c7044660c183a682150e79c87022c00004a640200cc183340d0440000014010254381aecd63188039e7b9b535773c7346a45a71470c40000870cd46b84a1002146a1bb, 0x2460b21a0de0000104b1c717c1d8558411a04dc9f2ce1a00000a0401a00004b01212a0106a95049088855a390225c01188f244a6cb717d198000021c71760019032f0942005800000467c400000081281108038e2c05db89, 0xe4000758ed6a63940008a38e8886aa7352e8b62a872246d74e417f6bc6841ab8a594614953170e4000e3b226acd746f1236a71561a0eb31acc95e19a00ebc4ac32d84909a1439639ccf9cf9bf3d9168700003323b191abc, 0xfc0003a87d26e0e4e3bd044604d443bd4443551623d0aa914c5a4f1c89cca8c0752e1e1498514da8b54201e1288040829b2c01c8191305941c8001c76448883a8d5458545168723306c0d5b5e25a7207f0e526caf19f02c, 0x8eca943f0004140a1f89fa8d62a425aaf56e091588197a09e813a1f432274760004022a50504b55e990fd3b78d60a15b8245620653f4157a905e0c40b83703a0fc21844578543d080e1886547814f1c11923b54c1f83447a, 0x33a3b229b83710668ad1055e43b40016626ac1c7600032eb685400015282825aaf4c87e9dbc6b050adc122b10329fa0abd482f06205c1b81d07e10a01020f42038625641e91bc221505783f3f1466454761161a29012a868, 0x1de6f5a788120a1ac4210d22c5cc2232f10800006ab822c000cbaf821a000cbad320a002340a514a00234099132000a733b66e31899aee1e8000454543f51ade84070a418a201521d5106284438a4218798a809c16440b31, 0x56ef4203a0a096abd323b70c4ac83d2377e2091588190fc1ee0201b41c149298bc4a27dd0a8274f4395dea148328b0a7295238aa47688a08515101c714661a15289914a3199919a216cf0709a45e201c51abc06c0e55f005, 0x15212d5782856e091588190fc1ed0a3d04c8ede03a0e0a48b21ab24866228960427e2ef60201b0c4ac9298bc4a28040807a46e7de0c94e42a09d4aa7a238aa5af0ed1e9150422ee2664d49b80500a000fd46b050804080a9, 0x238aa40d86256494c5e2510201e91b9f74f5065dea7980880df8b5e1da3d07280565a66999341348d34422ee16ac50361771466f5d59bf66ad54c78050007ea35bd080ed719a0f31022a05180026a4ddc5884000828fd46b, 0xa4188728811085cc868a31b628c0045431ad88dcb612ce4f1860a30007ea35bd080e218798a8108000fd46b15282825aaf050adc122b10321f83da14114109e826476f01d070524584b22a4356490cdac21504e804a7295, 0xfc83829253178945008100f48dc3d9f742a09d3d22c29ca55dea79808851f8c541144b02100538c71dae38b88b1122cc410ca5e09c33233468085b9f6887b0c7b7d146d1802800115150e31c7717116224593f51ade8407, 0xca878a735c71711451c2323ae181e99c670800631333d65085aaef07a002340c816a0021ab2486610a221388b2cca2099a34042dcf99c1460021ab24866d60141fa8d6828258a956e0915881b55e991dbbd080e18959019, 0x1f8224728aa0cc1a42d00086ac9219b584140a1f89fa8d6804080a956ef420384b55e1895907a46e091588652645e0d7c3a6bd18072a1e65e5cc1e9c61f42259c86610216a2044241acd8b193863a1081e80086ac9219b58, 0xc4ac9298bc4a20403d2373ee9ea0221477afc42d1ae35ede4960428871662093b0724dd7706638c6687a32d1ca2242d0008323184c8a55e2af003889000cc9a09a4382d35d59bd0cc001921fa8d6f4203c3a6bd180e397e, 0x4f30110a2037e2c921980507a169ae1ae25d0e9af46038e5f87e0e56722a89c86915c5cd8a0b20d85e1690050010d592433152adc141fa8d682825aaf048ac40c87e42a09d072017a0991dbc070a41ed1614e52a4715481b, 0x366655d510c2b6bd40d80038e660d81ab25a014e40fe26cced9f0e5058af00280086a8cc141fa8d6828258a956e0915881b55e991dbbd080e189590190fc83829253178945008100f48dc3d9f742a09d3d22c29ca5638bbd, 0x35270a2d34d0907a4e8ba83a7195be0050008883a8d54580b4cfacf712518140003903f95f82700032e2a92338f15c0d9a133ee280d80019715491c572ac6661c07c35e71d9f34437e6a62d34d2066d4cdb8a3d87a5c43a9, 0x7271de801380e8886aa2c446a211e85549e25100a1148a62ca8a2d1c89cd4201e096ad8312a515897d4b87852614554bbd4da040b04700e46bc7a8cb00b0c8ccc388aa48c0d9c804ed5c1a9906c8daccab75050cf9a21bf, 0x334e7c1a01b00032ce407d26e0e4e3b5367c6fce145a3447b1cf81b0360000dc38330cc8cd01b001168f60c37a08886ab4d1c240e2a84f3d248dab990280764531d859c101b59561e266d79b9c2b04459b81b0001d43e937, 0xf0a4c28aa977a914c5a6d45aa100f04b56c1880db31712379a9b3e1d6204df8288b510e20b44334509ad82d2cc05d8783d00004de82220ea355162881268f42abe307271d6782d000450d7084050000659c803666591b32, 0x52e1e1498514da251008102c08b598b891bc7b8a335305a3ac408440501922644a21666991b5732073db04663ce649b982d00032de82220ea3543ea231c89cd1615152e04e03a8847a15527894402040b00fe3904dc1c9c7, 0x3f412d2f9fe77cefde03c1784f0de2bc97968163b207042820062554268950301e09aad958062048ac952ab10f05780ca654288b8060001967203a87d26e0e4e3bd044604d443bd4443551623d0aa914c5a4f1c89cca8c07, 0x961a12fab103e9163800c422ef4c58785261453689d13e4540681905020c470af6b6b48de8210801115f8a85b2b5817087574e702380c0011a0610440011a0600400011a04c02100065d7d81900065d6e80d0011a00694e, 0x56c189008106470ca1c34c0183ac6d0cd66ec1d638ec2b0174b28076b6c6c430f32a8b60038006470e1a61ed216f403ea23026a211ec32105169110751aa8b0a8a2d1c89cd4201e80e155278944020414da9730a580848cb, 0x31693c722732a301d4b878526145368946a601c91c55664ceccd0eb10242c1444a89801c003533db16865bd00fa88c09c074441d46aa2c5108f42aa4f12812c722732a2a103425f562a5c3c2930a2aa5dea453169b51681e, 0xf41110751aa1f5118e44e68b0a8a9702701d4423d0aa93c4a2010205808aa7a1fc7214206800a4dc1c9c709697d58a2d77a32c1e82d3db168df8073323799d8050007b465bd00fa88c09a8877a8883a8d54588f42aa45, 0x3220c572d204231454005000f405681380e8883a8d54581f511a8847a15527b53102ef63c3f0316391398d152e1e1498514da3ac4a201020a9c1200546619c8a1605528440db3e35e3d4bb9bf1504362d08315c3256a807, 0xe3c47980300e001ababf5e6020a9b645ec6e0e7b6000e001a98ad026a223c3d080e8883a8d54581f511a3d0aa93c4a0e44e63454b8784020414985154e09002a330ceef5f818b4da450b02111d62040399f3da424c280d, 0x3161d46aa2c47a155278e44e634603a970f0a4c28a6d552251008102c00e4701c787a0163033b8770ca1c45566e48cac35732001c0db3e1ea6fcd4abf8b4d341a9038b0d91b59e932a7462e46500a00009a8833e7b48490b, 0x66448ccd43400e37997b203400200033b38ce2c8f1581d454978807000f41110ad0ea3543ea231c89cc09a881a2a5e03a2c47a15527894402040b02a277a71c1c8053323799d8050002b5e82220fa88c09a8877aa8a3c3f0, 0x128804081600f0a4c28aa977b1e1f818b4da0140eb236640209199a0130d0038e55e2548859ed3d8e7c028007a0888568751aa1f5118e44e604d440d152f01d1623d0aa93c4a2010205803c2930a2aa63c3f0316a89deb23, 0x7a0888568751aa1f5118e44e604d440d152f01d1623d0aa93c4a201020580028f81fce2c0e9c6646cc8cd38400e681c0b5539e0140038470a680e735500e001e822215a1d46a87d446391398135103454bc074588f42aa4f, 0xa2a9c1221177b1e1f818b4da274b02a21720786fab60c4c8cd814128e4ca1a32f1ca0b15e01629e7189a88b2ec8510c0b764aac448808000d59b10b801000065c23650c811200700e002118cb650d59b11c71e48a003800, 0x50028050002b402c23196ca0039c70e4d5993199224638bb360326014000cb00e0222a94113cd7403800196020450070642b409a881c63e211b287a101d110751aa8b03ea2347a155278e44e63454b87812880408293, 0x4a2f8684074441d9b08d30a60e0daa0949e4244a2011cca6cc2807330800cd03421615cd998a00e0000200a1982f83b03804b01c29a4f1288047329b43488807114044340e3c381ae42db51e0704dace400533660182007, 0x36660dd01963ae0200000a00401024c2871c649989c71700200000a00808803999060660e683a8b4800969d733473cc790b0a0d91ac440328645d03aa71c60cc9352386e05be1c500e00005002008088251ed33f169900cc, 0x4f85d0bd2fa6043a40980012c0086a82517c03a038762283ac29a4f12820442010000028cc16f334d04c1b4d3ae025d580c00071514b3637a0240000a008664cc03a25a63db21946b00c01144024a645d50082de66914b41, 0x7a02f808a1d2e008d269504901593410124484090c7b49e23c8308d536330b71811681b56b8b6026b98e1b9e03604c001b23287a9d53a832406c0009612a0482f804444045e80232e04893408f5365b8bd8be4904847c0f6, 0x1a8601ada7a366015b904835209000004004029979c76a6d1024c4166310c0801e000028010960242542f80400e088cc8303300e89698f6c8d60ca008018125cf90b678d19969cb306384de45838ada5a0baa30464808222, 0x280145a6627b1b09e9002d359b8d78c6da8f01d96d6298cd9a77380b40000a0080080381365e3305f22203c1d81c02580e14d278944023994da1a044341b09b501c450e3b3e078d4e2644a69a3846bb6a3c0dadc11a5, 0x8c667e2b8d833670dc445a2060bcfc1b105e001a6b4e6987d417000014010cc23002671812000014cdccc33b1c4669a098369c7d0fabab0260000202200e04da983c65ecf8e38cc17c3411101e04804016c38144cece0807, 0x3d26cdd4b7332a090000041ae666193556c013db0b7520618cca9b7078d5cf319072a0d40000a00435cccc326b6d506a457336e20e61ec705168c803c6c667daab6036e0c80000a0080086b99938c71c4f38b6aacbc6a1bb, 0x800a1c1833300e8968d517c096038760a693c4300e1e62508a3616d613cf498c354e59d59a7744645d49dc06a400462e1072001be3943620d40000a0040122644a0486646b82e05ecc59bc630640d4cf83c67d168819a9, 0x281e32f69a7221c16f330134000040047461c1833da6601d12d318e581e84009e7a4d538e756644d3ba908e0021c1980744b5bb1963220f1c61940800021c1980744b4c61d1306770fb3ab3aa658f4b8e06a0f400096, 0x3ccd84ef46570414800096008009cb0d517c096038760a693c4300e1e62508a1bf8b440c279e936a6a5c63a9364e088008c3a2b8429000014cc61c1986760e8cd12d400d04f698307211db235832272026b553286a9d0039, 0x34e480cdb9c0a400005004004cc4ce83966e04ccc8d705d18c29055078cfa2d10309e7a4d48a6072000010041ae7b4cfc5a6c013cf337514c79cfa39b0aa0000500200835e319998646ee2e81d6aee58c805267c67db004f, 0x65d8305a0000100505233004ccd1c6400d28f61ed70c1480000233214997b3133e1480000a0080e4e31c7717115aa81c0a4660b799a1c4d04e198369c15400004004028e39c67166646b82e65e27a3199f1a86ec6c457]
private def c_0_3 : List Nat := [0x1d4b44af86304cb615415704c002340a40c6002340970ba0004b05f12a04a1c1980744b5110be4911ec2b24f7a0874088232e04893408f5365b83b80f540184909500bab702c85a09c49949a2b1741640009619c3682d05d, 0x404a88c427355055caaaf404c0000a02c0580000a0630cc001e81af0664c42e86300065d6285d000048271265268ac5d04e0000484b05f014255110be4911ec2b24f7a0874088232e04893408f5365b83b80f5be1fd6e05d, 0x2203d0e970046541240561989a0912102431ed27b5511e4c54daa02dc1dc5a06d0a50e0cc03a2de66896a00682d28f61ed3066a997b867567187c9a737a658f4ba2322d91d498c388e59bd0591b616c130e85b81383302c, 0x17ef1d5904e0000484a85f12c88808bd004648807a6811ea80b80be490484a82101388380d02c8ee2689d01a0002582f8950248885f2488f6eb1d6bb9786f1408bc75640b00000412c0082f812014254038240aa889e80be, 0x12a17c4b00200e041113d017c5c0a824819884090b551380689386609c0a80a8bf0580540005f12a0484b0020208885f2488f6eb1d6bb9786f15e821d0ac93c0882324403d3408f540184989702425410809c0cc16815164, 0x8e262d1e8e43301a84145746a3507c016158215adabf546618a30ee60a19c2f0160000484b05f12a011110be4911ec2b24f242f40b821d38c3e4442e60ce0004a8120145608c38a336bb8211988ae16c000140660cc00012, 0x4911ec2b24f02208c9100f4d023d500612a0169979705365b83b9214202703da151ce358c5a2a4287ec68c7155216d7531a02c0e8cd8dd2ac661c50d41f0bcc0b0000140480b16f0847149c0160000484a89601417c969fb, 0x8f4ecd3d85b0425bcaa8dc38a55c7baf400c0000905f0144b4cc4571a84d1abaed3200a410b696d6b047f8210002542f80a0251c139bb31940e8cd85b330e286a1345da16c0046818816c000960242540505f7a08745f0d5, 0x12c010010120142542f82602b132250077a02f80880f43a5c0118d52a09202b0cc4d04880d2102431ed27b5511e49c4e033262a6d500662dc184150060562d0368bf65ecd41619f2c21680b0ca8f11c053a140dc9cc2c22b, 0x70251008e65368693d1988ae3507c1586aebccc817122eda5b5b152780840005f12a02a3c47014e905398584f2059c519b0426622b8160000284a85f2de554e29571eebd01080012a17e380160deb500b0008d031c0b000, 0x2b1322532f66a67c0b07b42a391160d63168505d27a5520a41d19b2ac661c50d41f056179816000258050122a2084b78422587149c0290002582f80a12a04896a221aa096038761a614d278781568440709d0f214554914, 0x1a68247a83804b01c29a4f1288047329b4340388a1803109e85e94922609c1380012c0080900a0be254030761a60981c2221aa0960385349e251008e6536868070eb4123d48a17721a5cd088ae13a2fc558790a22043c09f, 0x12c0280100400c1d8698260708886a82580e14d278944023994da1a01c3ad048f52285dc8697302b132250070741f0cd99804ee28cf83267c0f0d4c5a69a40cf49b3752dccca8270000084b00412a0482f83a0ec105110d5, 0xa35cb799a136d040b00012c0102f8950244b4030760708886a82580e14d278944023994da1a04c0387591421a2ad0889d0f21446987802a6622b8d4300d5cc427a5526405e8051a244caeb691c8e241098d392df002800, 0xc412c3c8ab04c054038bf562059aab6009ed9c9bb6131a4f0b3b0e2cc085bab5b36e0580000a1ae8c01080012c008050060ec0e1110d504b01c29a4f1288047329b434098070eb22834d048158991287a97721a5cc0b027, 0xa693c4a2011cca6c0382602a058149774123d41380500a0004b0044443550880e13a1e43b0ab6aa13db384126ed84c693c07cb3814800024258020060ec0e1110d504b01c29a4f1288047329b43484469a0913e0384ea5d, 0x1c3ad0480702a058148f52285dc868ae09607d58a5f13e2752e881899128cc19900acbd9a99f04eb501938a8ae66c0280012a04813999864350be35b8e2170b12f0064002340b304e0004b00200c1d86983844435412c07, 0x2580100a04c0562644a00e019110761aa34c2983804a03904a4f80e450758944023994da1a02c0a47a97721a014b98d7334d04c19aa6980140001212c008050060ec34d110d54220981c02580e14d278944023994da1a, 0x14011a9c408b26659e32d41b1107098388a6f5a7806000010050056a71022c99941b110cc16f334625a08e288a60cdeb4b00a0000100401401c13015899128029c638ee2c10b5b6aa714cc4573320bd97b4d33e70c78005, 0xc0562644a21609c6613f052000050020927b41380000a0180381502c0700fc386626601303a02a000050020084b492c2872c124cfb6009e799b0b763bc645c7026000010e31c77171140f80001400885b460927b40b000, 0xf401b9c659e0dc0001212c2542fbd017c874b80231aa9202b1088f693c3388d0b60000209638c8d0de8be296354a802a034108938420000502104200018ca0b5d0840022bb8a3420f80000a1ae690d034106400005005, 0x2b1322533c65a01c14b550646623190b04ee7a2a81638c0f86a04273816d110761aa2ac6985307083c1280e42251104a4f80e2744f8940f2974259350c4171678bf040ac4b316961e080000960082f83b0ab41e5101b85c, 0xc0562644a21609d9e007052d5419198040684f745710a350100000140100100500c0562644a67801c14b550646621932d8c642c1381673c081aa35b452635c438a396d85b51b93f0641ca9950400000509602401002806, 0x8664cc03a6b86f5a0b583a418c339b374ae90f5067000d85bb1cb3d4d7dd41920ce000011993300e8969a90bc648f1b616ec76cf53940c6001d2ba3328178000043326601d12d09e8bdbb042000dadb49cb05200005005, 0x3326601d12d682718deb810c68600dba90c60000219968271ce1975036ea4350000086f1ac35c3a4750e339670263434800008664c1b413300e8709c56b0d70e91c637a19cea39631a0d4c93a46e87a83400071c0d41a800, 0x4e081cfb443326607083a25a0a4210630ced84f1b74328ea8d935c7147180280000872daa39621c718ea38a73c714edb810ce000cc9836826601d0293a4384340690c618c001993300e8968670d418dc0b5431a18c00004, 0x646e78d21ac1440540035864863c10000014010011ae8871662090b344cb59e1af6aad80279c77146f0dc39e74e6b00a800014008029ae8871662090b3446bda23201984fc038000080280380500c0562644a216cf196816, 0x12810d2ea010962fc310e60169790d2b12d2c3cb2b1c62046405800014008cc9ae887166209af376714713586b8c90101ac0ca8bdb037436f18831800664d04dd8420000280101535d10e2cc4121668996b3c332080e29bc, 0x14008029ae887166209af216cf19681600e6640a8423dce7c31b232466921a0a235802daa865040d900d8680000084b00412a048029ac34471c661bf04a2f80721180e8883b09d15634c298380821e49b94341293d6789f, 0x536868bf8e44f22f40c0fd208b100684611ce6836800004028021eb3346b8d7b556b4c811202038c18dbe1c96c66e9b218f3a8d0836000008008d71af8646646bc57640350e3b576b70f4c843b6c8da6301956e716c35000, 0xdc729be18d6d04382880000417c4a95d714689001042b2bdc37000014008020120be1a0029ae88716451341358668f5b526461b0e38cc37e720128be01cd71c54074441d88a0eb37a6886985307010504a4f128205008e6, 0x40cdd1237c3a6d8cdd3640ca729a10510000080500402417c4a86d348c8cdd9f30d0014d74438b3104e38cc390cdc128be01c845ac4074441d88a09d15634c298380f293c288940f08047329b4345fc722795500608795c, 0x35c084e306a887164e2b7c0dad90dd06e24666a1a341328764813943241bc0000235cd8db99d98c41b8003550ca728ed3420da00010b5b452d70108000040280206800a6ba21c598826bc369a43e6c8cdd8516aad69901c6, 0xa6ba21c5935ed6d14b5a71071c6643d7140945f00e87668a03a220ec452301070a63ad27894102238068680000080200a00a6ba21c598821a03505169a6b1a702137aeacdf86f2dec8c28800008028011af640d5410224, 0x33244a1ea008771811238238adf0e4b633c26e8493a53241dc0000a008008029ac0a266c1d1ae887166209af69ceacdfb556b4c811206e38c66489072374715be06d72a648c99020ea001c13330ca1c80000a0080082883a, 0x8144cd8680ea6f43a80001401001005358144cd9ae8871643a9a5738e78d107738e3321e82517c03a1dc074441d88a46020e14c75a4f1282044700d0ea000020020140142899b73c689a103a35d10e2c9af6b4c80329c6, 0x5368681b8bf5625a4b330f0860000207a17c1d855a114440384e87926a50c2183706e0004b0950be048021c61aa541240564442ae009218f693cb80f911a220832e60f40004b234296f405f02a1aa5400d1274701dc0000a, 0x73e02dad22438c6f5c11d26c67a9d4ba5324014000020140480205100a6ba21c5988266c341c687b0ee300758b4d34d11a573c1ddce07a04a2f80721180e8883b09d15634c298380f250d04a4f26a27c4a25d40212c310e6, 0x981300000a33610c0000436a02c000960080484a80538e3406a95049088855a390225c01188f2023ec9129b6005b8c08070000280100400a6bcd74438b31042883a08642d9e32d02c01cd11a5332448210e238a6b1cf1ee, 0x2e1c07b315169a687d10ce7043b9e3da7a59f0a63b22180000234e21c001ec108218000820f42100007f1040003f0be0fe0003b07e000028d287d000010d987b0001a008075000144340000988882880009813000014, 0x6b61edb9baa314654f0c5a72ae24f488600002c21822864641c10d46a61d44308a078128e788b70e2180000233a22c00043864641c10d4871169a687d11221dce1ec3c6e25d53a53926c9be08a000e78f69e967c298ec889, 0x10c8c8382100cf81e04d11b168f48a63a7195be091000008d488d0000283e07c0000102788c000088580bb00e218430000446621936a320e086a08665e228250860000280e88a000660114326d4641c10d46d6d8405886, 0x3e2e8cfa07712e000cc4326d4641b08866a62ec0589731ae3dcb07b392dfdaa0d4712e1c45897000d84058bb3310e04308c864da8c836b0f810da9b821a8245cf389392e31be1e18ca6c8c909374a21c4b8006e6dd4f8093, 0x7181f04c1e136424dd28870f8001cb38c31b161be09a000c81978803310e19a82f13cd30e288d8ae2604c8000143c04c00010c6621c4326a6da9b0990118dac2187c12ecd59788073c235a602f714351c49c972c63632992, 0x2ec499c871515c21893000d5dc49c9126000431986a6c81978801320f83e0d431ad5dc4b963921f00032065e200cc43866b0c81f0d4702e24c81c98ca1f0f89e76ea1f000353324c81978803300f86a389870cd44309a, 0x72a7981e04d206268001988702019f03c69a2443e9c28ae2440008007916a1c34d2067a59f08d176245c08a63822440007c12e218cc4386a6635cb0933a31681e0983b6201a6360118799ba995752dd83e899000010df898, 0x136d301f00073c234519d5746e94dc0a40011683b9cb73828c000bb870cf81e08d69a26c240d83822780000a8c626c000bb330d804637532a6ddbb38908679dc503c09a40c26800176662190916c0231ba99536ee04c8382, 0x74678c4b8003e81dc3b80039628dce1d5126000251983dc1f0269a1640d80461b76ea218000d78ae3502687c00001042b8938e134001988710c9a988612e1f05d89913424dcb37c09a2781f0d4702e24c81eb8ca648521c2, 0x14668430006a66621943807c42d9e32d68809c4d84a10ce784c87773828dc79923c6d85ba90332a278edb957146406a38107c000cc1e56ea40cf389e09ae286a0a3000010e189e000e7849b613ca1dc4609711a2640039c, 0x1520002f87e12a048908a90002943f8a500029c5380010429c5380012c920538000a20385300014a1442880012c354528001ae27851a00148000050023d67b8248a300035c139ed10c26597b3e6827044f0000145bc4c800, 0x73466c241bf0de120000120082f83b0ab4228880709d0f24d4e303804b01c29a4f1288047329b43434d0489f4ba188258372862fd589692ccc3c1b8000146b45500001435cd2341152000530a914c000538a9152000528a9, 0x40104b00a17c8451100e13a1d81c0d341227d2e96606e6b0d79c66622ac3c93504b01c29a4f0c4c3c0bacf0820d9aab20448b40cc94c756e68f71d0664d0421382348e15be19b140d91b19ba02e0000100a0086b198b9f, 0xc42c0844a8980180000a3367ad003891af15c6a04b000008051ae8871662081721666cf586a40005c000120082585f0761568451100e13a1e49a9c60700960385349e251008e6536868258370905102e01717eac40b800, 0xf21d8559c626acc40b80606ecf40844c894170f5b897360d81e39a3326fccc1aa6aa0c0eb8170000104b0be0ec2ac9fa0f288b3c1b0627567d4a62d006c000dd98366a66431000678cb5cf9ee712e6cdd85c0000299884b, 0x37672e1919073ada8d60a0000010010be0ec0e012c070a693c4a2011cca6d0d0d34128880711438e70da00eb1020a1ad1af1ea5dc869730787b8d0b5c4522149b062000d4e2034b66866513836000028020be4228880709d, 0x898d522518d1407acf733c65a171a21cb3322b114912646e04919a43a50d1b5b6435806c56800014008f5c4c8947b9a21996a8635ae382074748cc3633587a9d4ba53242b00000a004d51c4a296b8e081d19b678cb42e042, 0xc4cc475881051131aa44a31a2b4501eb678cb4d29bc6b80a00004b2162b4000020142f812c070ec14d278944440380b8360c4cc4568eb10212c1410b8871040b8000140099881717c096038760a693c4a22201c3ac40828, 0x9c85a0087005c000040040285f22202e0a0e30360c47acf739f0780dccc806216d3cd744a8980180000400405c1b02838c2f91139b73a0dcd60060c4000f99f67560d80000201405c5f02580e1d829a4f12888807036, 0x3d87b496b9b078e68cc9bf3306a832b556d675c0e8000080080500614605ccd81d400d04d11ec3da6601e39a37e6a9aa8303ae018000020140105f2228646646bc570d4d4c1e0d433e075ab80338e640080396d60886801d, 0x2e04892423911ea6cb712135c084e307a1f2120841846020e40000a00866c25a0038e35e2b8851a80a00000a004010518173360750043233235e2b86a078350cfb57006640ceb6470e654f11e86eaea8d9803000008021a2, 0x88880896e682e74ccc380f86b0e183c09442c841a1308d55808fb090001ccbab3ea0e40000a00800ccd8280f8d041b03933060dd59bf354c81aa8303ae0a00005f12a0484b00a0040100299b0060186aa2202254055823, 0x96121a7b9f00cc8ccc1c535e6b8d6063898d00d2c4a2161e9ad0ac38e1880000a3486ed91848000254090960060186aa22022540558232449211c88f5365c014039152134241bb0960a00000470a718e3b8b09600001005, 0x10a0000200233212042b556c013cc9994750dd9d49b735c1a43480004063c0db6410a000021ee07871ce1b550ca081b201b0f80004b0021aa888a81280561983d000008d01989c30c60000100a0080a0f703c33200cf5839, 0x60a0f59ee07212dcf83c332121a786207448e1a0632500ac3d07c0d26b04298e04063c0403038a42cc0901052c00188f819e2fd3e0580ba468018008ab0d1399282e8c482e8007a06b8978310ba0c4000046c013cca376, 0xb04402e8000b0160000122e0160000480b01200007e11e1600003914a9a0240000720e40007e0220e40000a4600a00000437a0180001212a0144b05f004028030d52a09211101a15684090a390225c01189c11e4894d96e, 0x1640005029b142000500a1140000590a1142000578b21640004a8128f42c8002731582f4578001402bc5000015e364578001589cc310af0000484a85f3102b00007c1402800001212b1c4500004e61883e00002439031000, 0x7320a1148756b01202e9ca1422d5cb0b631a61da601c03f115be05d0001605a0b616c0001c96e16c0005a05816a2d4000a50722d45a8002dc420c230316a000118b3168000590511662cc0004c4122cc000b2164000260d3, 0xfe208330660000083f0960cc198000a05402800008224e300000581382f0000a50342e80007e01e2e40007f4202e0000b80fe1fc000962a02e00000a8862dc0044f8822d4000a607c290250a91aecc9000aa6a600cfa006, 0x1091140f00016e1742e8000151102e8000d00780f00007c35da0b3209ccbd9f1c109c0005303e1522905512d6a61282eb4d16a6585b88c0ea2e05c8ba0902f0600a00cc1381516117e3082700014a0b0610000fc0a815000, 0x1544b46b8326c278c4bba57547d4c88e169a0c80003e1aed4dcf0777380c8430996822a5d588d382c801900007cd4c2583216a2dc2e87588a21019000678d10191cd6c00c80003e148138431ee096d11cf81e0782d62d05d, 0x640000100a06813800320176129c53601186e1bb04a0000f85535313ce783bb9c06412db0b761261385d9b87140c80032f160df42704e0001381b84e0001441b8370001f82d84e00079405b2f096001a983e13ce783bb9c, 0x152278fb1c4698e285a81f0ba0780003e1ae0781905b154d4c431a06401285d89e09d1688586604c15c111cf7020d4f31923141280000a0a01980033e0787d85105b0000f86b8aa0651690003c3402188584a09ce702b806, 0x4022a07306b536868b990d01c0000f44f16a03c5b810000258090950be00808222034f405f01101e0ad0e970046541240562504bd3403124484090c7b49e23c4e2a017e184161612c81680780007c35c0f032094801a0b32, 0x28cc998057101a7b4b3480ac0000a25a66407c4c894038428200600680633c056000051993302a4cd1a469f1322532d2160e89682031e0a4de39c0340000107a04a2f8074074441d88a0eb1a614c1c20949e3d44a081, 0xc0380002c020078cc9981544b40708531e0c010364018cf1968311523840d8033e80380000a3480c40001003c664cc0aa0560b0548e110c7d00307465a42c078276b8e78de02c0000400f199330cf1a68060e80a00782c, 0x69a0c4140000640e05519901c0405b8b58b206c019f400c0a19e32d1521a4140008650d01c00001448c1900002006c5d81e6b40b00000438c0780000235e06c0000235c0400001e3326600802c01d164c11890ba38a22803, 0x176cf196b820fa108e93633d46c4dbba9754648140003320a19180e0202dc5a81b144d34711f365a30c21831040d604622f74e0c40000e0202dc5ab2d0420780d9c8448195be3643a66e9b18310006640701016e2d4140a2, 0x3d8800361bf390179ac19245eea414800004010051990066b0e19f5330eac1d1a41524b5a799a01f1322510b65a09c0d38a378e702f0293c619db080f0006640701016e2d62c81b050c8c188033e8024033546b8d68c6843, 0x374df036b9372a6ccc99020560000200a01e6640182b02a0a5d59bf0de5bd9182900000805003056054d780f3320a5a099a6461b0e40206c064cdbba80520000100a00800c159ae8871640a9af01e6641b1a4738d09cf323, 0x684e78f60344000c4e39bf390178c93a93288bdb038231c03c000040140e91235a0ca719c11c56f8725b19e1374249d2992062000050040046641483a3306b994c438826bc8900f006cf1d59bf6aa891ad1d70dc718391c5, 0x33e124cd20003a03c00002008028cc80f8c00a4cc03a0c600c1003004475dd59830342a5a919d33470dce0270a06f1be01a000008021af35d0ee1e9c638ed68148000140080219900603c1483a224660d79ae6520acd2b9c, 0x2a000011a2056000cc80e0202dc5ac5a40042c0488603a000ccb23050038080b716b1640d80f034024033336a8d68c68bb7048bcc7b603266ddd4b63750770048000046b00d000004028cc80f8c018c149980744b40d085, 0x620c4000056020c400058168420140000b02d00e81d0000107d81d0001449f8150000381601016f164cc82803a0adc5015646025148a2388e783bb9c0600240008406e0c00002c714664080b716a2a80a886152d343881a, 0x120b22c84365ad102e1ee0ee1341903200002830032000038080b716ad340d8096400b1918a2390388e09f3714cb59f0430a8d80461e874e0c4000861520a00000e0360259002c02a1200e8281420c45b18402a00052839, 0x580405b8b502b1685690b034261c539e6987203e8286461a80a8000120381601016e2d40a83c688d34140320620c03535b086351c5015000038080b716b165a68310d41f41939e7381dc1900001c0405b8b569a0c43507d, 0x640c8001975900c80007e0620c40001408a0c4000820600c00009628a0c0000250600940002c49e0c0000530580b00007f2da0b00001a04a094000a704a094000a504a0940005f12b1ec128000a20940d00001c06c04b20, 0x680d0000340dc0d00009901c1b8000d03ac1b0001680c8190000d04241900014c0940480e02a0ae2d03c0202de2ca1d1702e45d0480600c45e0c01400c83082a17e308b516106c0a80007f06c0d8001976100d80007f, 0x8a1241c0000f89a82480002417c688450000484a91b070000530250120380a82b8b40f0080b78b20a81903606e0e01f00d0540002100d01a000210420002cc210420001a08a8420000684a03e0000684703800006840837, 0x280005783914a9ec1c8000240600c0000902840a80901c0ae2d03c06006d9001016e2d4858986980a1919c84000e0228490941381800012c4e4270000f81282500000ac5c25000092618248000c41240007f45411400038, 0x13e0e4000300620c40000412c4dc188001560c00005103a0740004c4220740000e0360259001016e2d40a82b2171684c34c050c8ce42000780c40e8300300e40a045092050000b42141240003b588114000bd0760000a03b, 0xb8068000b20f01700003023816c0004c0f21680006813a15c0000a088110000b20a8150000021621500002c5a40b0000b215c14c000420320640001a09c138000b20e61380001a09212400002106124000b40720e400068, 0xec2884c0760002622d098000128a6012038080b716a06d900150571684c34c03a0e41e0328b20d81f03701a124272011cc2850d0190a60b02205c2160c02f2eb0600000900a252178000302560c0000021821700001a, 0x8b20d81f03701a124272011cc2850d0190a60b0220540ae1682d8310347cc858280d4c8ce40300761301c0515d81703001a0002560c8600002bd5405c000048a5051000048a704c0000ec2603b0001f02604c0000158a04c, 0x6467210001808c104228420300005a0fd0840002104108200057a7908200002041076001ac03b0704901804406000002b1308800018172060000560bd060000128a6012038080b716a06d900150571684c34c03a0e41e032, 0x16e2d40a82b2171684c34c0501a9919c80c80f22c81d0640d81883707c0e406a01092138730a14340642982c0a80681805e0300e02500d0000941f2011cc2850d00e0360259003b02a0ae2d03c0640405b8b5216261a6028, 0x38080b716a05415c5a2160242180304201804800054038080b716a0541590b01206d9045a130d301400d0fae700335b7108a404800054038080b716a0541590b8b41a810806028e700680d0002981280e03602590010, 0x2425402bab33ec80e39ed8c00a46b83a3482a400b3b6a4668e40340a0099c40221200d4f33a3366d84680d52a09202b22215700490c7b47293c089700463e447888202489802e55361c0b70010000341480d0000263000d, 0x635c548a4400d38101ed0807a5d4ba23c40140000d33115c018000140080200f078d4c01c600c60a4cf9ed640190e39bf756004cc43802ccde31b9c33a090110076c2da8da990746e08d98d46b6004000020142582f804, 0x1e000068098b44b5ac35c00635c510e169b13c0e18c32c07e22b31676df1c59ec3da7a4051c1016e6869087322ea4070000080280500009e63ce732067c6fce08a20140000480d0c6004518063e805c1088b70e8a5ac1ca, 0x1a8cbd9b9981443845a9960102dcf48856f46a8c63ab6c821cf13a20200000480d8b40799882725a03d9d89969acdcccb5720612cc807b8b0ea8080000120162d00e45203c0b1eb132135c39ec01c00004c3816acec2e81f, 0x1f8010330220004101002000001096262040000680aa0380000901a4b402c5a01c079988a304e7b0080031ae0a0520a2026d1c10196048214f49aa75621dd4ba23c40140000901a014070108b4079989ed04e4b4e41c5, 0x89e2d4079981443845b85d3886580fb58662630ee0273da290f4835010028e880e72c8745c0b9174120080110242f0500140c20545f8c20045a00c00a0001fd85818000008b20020001f81f8150001fd658140002089e812, 0x67286b828148801a0b4e0400704280e72c07e22a1d1702e45d0480200441eb7c178280090610280545f8c20045a00c00300002406805014059a68e10506644d81901400004b3566e2ec0c8000122981280d8b401496c38, 0x72c0501a8040000345d01202a0500a00014a1640b800008220020000b0028050000083e405000012004030060000245a8b70ba07d9888b01e8a5c40050000245302501a4b40280a0c6004518063e805c1088b65ce1d14b58, 0x8702d4cc05d03ecc4028068b40104f0030000945300901a2d42e81f66200c028068b44b61c0e132c7a4f68271442dccc00f89e0204280e3548745c0b90900400880a7560105e0a010e05dd1002322309b23a917e630ee047, 0x100000200d330014000031540100000901a4b4018160082ec0f0210a4195903556d6d60cc80c0060000480d00605896b3166e04c6bc5738a229ab9906c9160ca9b86eaea8f807b04222dc39c97191941100400003404803, 0x2755c136a3200040000c6a60680000586406400016012cc40b8000260140500d0182ec178b002c0000980400a03c4d8150000300480805c04c0000c0100640780000a6640600001400c218030000200481601400002c38, 0x6b622dc3b9c39221c0389a72c779b080b118e30401b2078ea62d1e90020000280402e03c0680c01005805009002715ad88b70ed5c4502239e01c1e33e05a01c0001900a0340201601206805017006e20459ec048d522d022, 0x36000030010f60040000532a04c00015016ea40580000e0180b9e90160000301301a40c0300001021c0400001005401b9c010000038173d8020000068b401c0000100c018000050060100500d01e0300a81700271445357, 0xc2078000a61780740000702e7440b0000340240500d01c03800001036e3c0a80000c2300300002ce080280002a0180180700a0304480300006402990032000023630380000781c36403c00001036ea80e00000e0180604b, 0x400c0100001a0880180000400c010000340280480d04800c0000200200400001036dc80080001002c0980f0380640180500c054070160200450e8b81722e82401403a048500bf03c308011680300080000d03006000025, 0x20080180100000c0b80a008030068910060000180c65e00c0000702e7b401800]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 480904 1218480 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1996 85 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1218480 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
