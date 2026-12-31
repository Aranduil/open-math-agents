import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[3,1,5,0,6,2,4]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 628384) = true := by decide
private def ptags_0 : List Nat := [0x755630005b563000572630002f063, 0x5d8710005d67100059671000514710, 0x5e471000564710005e271000520710, 0x5ea71000568710005a671000526710, 0x564810005e28100051a810005d6810, 0x568810005a681000526810005e4810, 0x564910005e2910004d6910005ea810, 0x568910005a691000526910005e4910, 0x51cb1000568a1000526a10005ea910, 0x526c1000564c1000568b1000526b10, 0x568d1000526d1000564d1000568c10, 0x564f1000568e1000526e1000564e10, 0x5270100056501000568f1000526f10, 0x5a261800458618005eb21000569010, 0x526618005e461800564618005e2618, 0x496818005ea61800568618005a6618, 0x564818005e2818005a281800458818, 0x568818005a681800526818005e4818, 0x45c918004d6918004d4918005ea818, 0x564918005e2918005a291800460918, 0x568918005a691800526918005e4918, 0x526a1800564a18005e2a18005ea918, 0x526b1800564b18005e2b1800568a18, 0x568c1800526c18005e2c1800568b18, 0x568d1800526d1800564d18005e2d18, 0x5e2f1800568e1800526e18005e2e18, 0x5e301800568f1800526f1800564f18, 0x4d6520005eb2180056901800527018, 0x5e2520005a25200049a52000498520, 0x5a652000526520005e452000564520, 0x458720004967200045472000568520, 0x5a2720004607200045e7200049a720, 0x5a672000526720005e4720005e2720, 0x46092000458920005ea72000568720, 0x5e492000564920005e2920005a2920, 0x5ea92000568920005a692000526920, 0x526a2000564a20005e2a20005a2a20, 0x5a6b2000526b20005a2b20005a6a20, 0x564c20005a2c2000460c2000568b20, 0x526d2000564d20005a2d2000526c20, 0x526e20005e2e20005a2e2000568d20, 0x526f2000564f20005a2f2000568e20, 0x52702000565020005a3020005a6f20, 0x55c628004d6628005eb22000569020, 0x5e462800564628005e2628005a2628, 0x5ea62800568628005a662800526628, 0x5e482800564828005e2828005a2828, 0x5d8a2800568828005a682800526828, 0x564b2800568a28005e4a2800564a28, 0x5e4e28005e4d28005e4c28005e4b28, 0x5e502800565028005e4f2800564f28, 0x5e2730005a2730005d6730005eb228, 0x5a673000526730005e473000564730, 0x526a30005a2a30005ea73000568730, 0x526c30005a2c3000526b30005a2b30, 0x526e30005a2e3000526d30005a2d30, 0x527030005a303000526f30005a2f30, 0x5e2a38005a2a3800496a38005eb230, 0x5e2b38005a2b3800568a38005e4a38, 0x5e2c38005a2c3800568b38005e4b38, 0x568d38005e2d38005a2d3800568c38, 0x5e4e38005e2e38005a2e38004a0e38, 0x568f38005e2f38005a2f3800568e38, 0x5eb23800569038005e3038005a3038, 0x5e2a40005a2a4000518a4000498a40, 0x5a2b400059ab4000526a40005e4a40, 0x5a6b4000526b40005e4b40005e2b40, 0x5e2c40005a2c4000520c4000460c40, 0x5e2d40005a2d4000526c40005e4c40, 0x5a2e4000520e4000526d40005e4d40, 0x5a2f4000526e40005e4e40005e2e40, 0x5a6f4000526f40005e4f40005e2f40, 0x527040005e5040005e3040005a3040, 0x5e4a48005e2a48005a2a48005eb240, 0x5e2b48005a2b480049cb480045cb48, 0x5e4c48005e2c48005a2c48005e4b48, 0x5e4d48005e2d48005a2d48004a0d48, 0x5a2e48004a0e4800460e480045ee48, 0x5e2f48005a2f48005e4e48005e2e48, 0x5a2b50005eb248005e3048005a3048, 0x526b50005e4b5000564b50005e2b50, 0x5a2c50005eab5000568b50005a6b50, 0x526c50005e4c5000564c50005e2c50, 0x5eb250005eac5000568c50005a6c50, 0x5e4d5800564d58005e2d58005a2d58, 0x5ead5800568d58005a6d5800526d58, 0x5e4e5800564e58005e2e58005a2e58, 0x5eae5800568e58005a6e5800526e58, 0x564f60005e2f60005a2f60005eb258, 0x568f60005a6f6000526f60005e4f60, 0x565060005e3060005a3060005eaf60, 0x569060005a706000527060005e5060, 0x5e2f68005a2f68005eb260005eb060, 0x5a6f6800526f68005e4f6800564f68, 0x5e3068005a3068005eaf6800568f68, 0x5a706800527068005e506800565068, 0x5a2f70005eb268005eb06800569068, 0x526f70005e4f7000564f70005e2f70, 0x5a3070005eaf7000568f70005a6f70, 0x527070005e507000565070005e3070, 0x5eb270005eb07000569070005a7070, 0x910620108906201005eb280005eb278, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620108946201, 0x9c46201094462010b9462010b146201, 0xbcc62010b4862010ac462010a446201, 0x9988201091882010b5462010bd06201, 0xb9882010b1882010a9882010a188201, 0xb5482010bd082010bcc82010b488201, 0xa44a20109c4a2010944a2010bd88201, 0xb50a2010bcca2010b48a2010ac4a201, 0x944c2010bd8a2010b54a2010bd0a201, 0xb48c2010ac4c2010a44c20109c4c201, 0x9ca22010b54c2010bd0c2010bccc201, 0xb4883010bda82010ace22010a4a2201, 0xbd883010b5483010bd083010bcc8301, 0xa9ca3010a1ca301099ca301091ca301, 0xbcca3010b48a3010b9ca3010b1ca301, 0xbd8a3010b54a3010bd0a3010b50a301, 0x9c8e3010ac4e3010a44e3010944e301, 0xbd0e3010bcce3010b48e3010a48e301, 0xa4a230109ca23010bd8e3010b54e301, 0x920c4010bda83010b5243010ace2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xaccc4010b48c40109c8c4010ba0c401, 0xb54c4010bd0c4010b50c4010bccc401, 0xb4904010a49040109c904010bd8c401, 0xb5504010bd104010bcd04010acd0401, 0x924e5010bda84010b5244010bd90401, 0xb24e5010aa4e5010a24e50109a4e501, 0xacce5010b48e5010a48e5010ba4e501, 0xbd8e5010b54e5010bd0e5010bcce501, 0xa4925010ac525010a45250109c52501, 0xbd125010bcd25010acd25010b492501, 0xa4a250109ca25010bd925010b552501, 0x8a506010bda85010b5245010ace2501, 0xaa506010a25060109a5060109250601, 0xa450601094506010ba506010b250601, 0xb5506010bcd06010acd06010ac50601, 0xa45260109c52601094526010bd90601, 0xacd26010b49260109c926010ac52601, 0xb5526010bd126010b5126010bcd2601, 0xace26010a4a260109ca26010bd92601, 0x925070108a507010bda86010b524601, 0xb2507010aa507010a25070109a50701, 0xa49070109c907010a4507010ba50701, 0xb5107010bcd07010acd07010b490701, 0xa49270109c927010b5507010bd10701, 0xb5127010bcd27010acd27010b492701, 0x9ca27010bd927010b5527010bd12701, 0xbda87010b5247010ace27010a4a2701, 0x9c928010ac528010a45280109c52801, 0xbcd28010acd28010b4928010a492801, 0xbd928010b5528010bd128010b512801, 0xb5248010ace28010a4a280109ca2801, 0xace29010a4a290109ca29010bda8801, 0x728831106a883110bda89010b524901, 0x82c831107ac83110828831107a88311, 0x728c4110bb58311083c831106b08311, 0xab544110735441107acc4110828c411, 0xbc144110ac144110bbd44110abd4411, 0xbc1e4110bb9a4110bb584110ac16411, 0x83d44190bb9441908bd661108b16511, 0x730e519062ce5190728e5190b398419, 0xb5185190bbd45190bb945190734e519, 0xb398719083d47190bb9471907354719, 0x7ad0621062d062107a9062107290621, 0x73506210731062106b10621082d0621, 0xbc166210bb166210bb94621083d0621, 0xbc148210ab948210bb9862107358621, 0xbc1e8210bb988210ab988210bc16821, 0xab16729083d47290ab94729062d2729, 0x83d4831062d28310ac1e7290ab9a729, 0x829283907a928390729283906a92839, 0x6b12839082d283907ad2839062d2839, 0x9b16839083d28390735283907312839, 0xb394939073549390ac168390ab16839, 0xb41e9390b3989390bc169390b414939, 0xab949410ab54941073549410bc1e939, 0xab169410bc14941083d49410bb94941, 0xac169410abd69410a3d69410bb16941, 0xab989410bb589410ab589410bc16941, 0xac1e9410bb9a9410ab9a9410bb98941, 0x4a182000421820003a1820bc1e941, 0x6a182000621820005a18200052182, 0x5b982000539820004b98200043982, 0x6c9820005c982000641820004c182, 0x4c2020006e182000659820006d182, 0x652020006ca020005ca0200064202, 0x3b2820006e20200065a020006d202, 0x5b282000532820004b28200043282, 0x4ba8200043a820006b28200063282, 0x642820004c2820005ba8200053a82, 0x6d282000652820006ca820005ca82, 0x643020004c3020006e28200065a82, 0x6d302000653020006cb020005cb02, 0x543820004c3820006e30200065b02, 0x4b90a0004390a0006e5020005cb82, 0x6410a0004c10a0005b90a0005390a, 0x6d10a0006510a0006c90a0005c90a, 0x4328a0003b28a0006e10a0006590a, 0x6328a0005b28a0005328a0004b28a, 0x53a8a0004ba8a00043a8a0006b28a, 0x6428a0005428a0004c28a0005ba8a, 0x6d28a0006528a0006ca8a0005ca8a, 0x5430a0004c30a0006e28a00065a8a, 0x6530a0006cb0a0005cb0a0006430a, 0x4c38a0006e30a00065b0a0006d30a, 0x6e50a0006540a0005cb8a0005438a, 0x521920004a192000421920003a192, 0x439920006a192000621920005a192, 0x4c1920005b992000539920004b992, 0x6c9920005c9920006419200054192, 0x6e192000659920006d19200065192, 0x6ca120005ca12000642120004c212, 0x6e21200065a120006d21200065212, 0x654120005cb92000543920004c392, 0x53a1a0004ba1a00043a1a0006e512, 0x6421a0005421a0004c21a0005ba1a, 0x6d21a0006521a0006ca1a0005ca1a, 0x5439a0004c39a0006e21a00065a1a, 0x5cba20006e51a0006541a0005cb9a, 0x53b2a00043b2a0006e52200065422, 0x6432a0005432a0004c32a0005bb2a, 0x6d32a0006532a0006cb2a0005cb2a, 0x543aa0004c3aa0006e32a00065b2a, 0x5cbb20006e52a0006542a0005cbaa, 0xc000000040006e53200065432, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x7940000078400000774000005fc, 0x894000007bc000007ac000007a4, 0x8bc000008ac000008a40000089c, 0x8f4000008ec000008dc000008c4, 0x994000009140000090c00000904, 0x9e4000009cc000009b4000009a4, 0xacc00000abc00000ab4000009f4, 0xb1400000b0400000af400000adc, 0xbc400000bb400000b3400000b2c, 0xc0400000bec00000bd400000bcc, 0xcd400000c2c00000c1c00000c14, 0xcfc00000cec00000ce400000cdc, 0xd4400000d2c00000d1400000d0c, 0xdd400000d8400000d7c00000d64, 0xe0c00000df400000dec00000de4, 0xe5400000e4c00000e3c00000e24, 0xe7c00000e6c00000e6400000e5c, 0xf0c00000f0400000efc00000ef4, 0xf6400000f4c00000f3400000f1c, 0xf9c00000f8c00000f8400000f7c, 0xfd400000fcc00000fac00000fa4, 0x100c0000100400000ffc00000ff4, 0x102c000010240000101c00001014, 0x10540000104c0000104400001034, 0x110400001084000010740000105c, 0x112c00001124000011140000110c, 0x1164000011540000113c00001134, 0x11a400001194000011840000116c, 0x132400001214000011c4000011bc, 0x13440000133c000013340000132c, 0x13640000135c000013540000134c, 0x13940000138c000013740000136c, 0x13b4000013ac000013a40000139c, 0x13d4000013cc000013c4000013bc, 0x14440000143c000013e4000013dc, 0x14640000145c000014540000144c, 0x14840000147c000014740000146c, 0x15540000154c000014ac0000149c, 0x15740000156c000015640000155c, 0x15940000158c000015840000157c, 0x1654000015d4000015c4000015ac, 0x16740000166c000016640000165c, 0x17640000169c0000169400001684, 0x17840000177c000017740000176c, 0x17ac0000179c000017940000178c, 0x17cc000017c4000017bc000017b4, 0x17dc]
private def c_0_0 : List Nat := [0x86b151be9862eada63b80081adf5be80086515db347600107a104216ccd980043085b0c00040d81f049bdc136f60023ac738b91aa3a8005f11ca39c748d11d4002f88e51ce33c7400103591c7300119232c720010357c2f8, 0x6e6dd0c0b7c2f25ddc4c3500103639c2c8610ca1a4355f8e323bb8870f1e0c53682f25ddbac7800103639c2c8610ca1a4356f0da4c41796d11e0004738590c206c3289f14a2b4768690d4c34776d2dcdba17f2f2df23b800, 0x2ba5597047c000c55899508f6000c615967f1e80045631b071b347600103639c2c89f0c2294328ed15a2b0008c8c058080070ee24cac790011d61aaf88c853a3c00081b1cdbdc2c89f0c22943286915a1ac768f0639b497d, 0x3d01bce70743ac204ef00d1aa969cd80071e06c0d80001465c0d800014f0009800756eb1e63f001404c4088a0e882405000774e6cce1b007204c0000a036028003cc7b602809a45014001c733f2dcc399dc7b8e450233ae3, 0x3d4eb0002034042b9d580007ce6dc7b90722e48e706f0727a81c22d736000053ab7faff82104345a8b40004e09e8e5d5800014e3dc83917247ace70380e875840bd27d2f4df404e114f990d2257c82e4e70000140f8cc997, 0x29c7bf17fafc9ff0803aa0e02122c0909b136925798000051be71e70cd71a0394eb1f8bcc7e40e0401d5758000050397e2ff5f93fe086f00f88904e08e00fbcc000899228d07800001c86f71e13c44a394329c81c054, 0x7a4eb00000a7e2e6c0000a3947280000a3867380000a340729cd9ae386eace739c73a65dcf07373e6f9d03a1100e8d0408903ee953826e74e141d49a375465c0000a35ceace19a071e1cdd61ce7982250c8544e49c49f9ce, 0x7ae038679f002e9040fa1911e9c93893f4ba001f31ce3942c4e39f017205dff26b4d29742212503e7a1e02380a84fd38a5d000029febe60001cc403d77b6001078854b6970803d7000e6dd63f247ef51ebbd67aaf300000a, 0x394f6df13e07bef8deb8b138e7c00b8b97b89ad34bde088494f39e87800f0f6a2211a07d38a3827e71c0000a7b8f70001ce35c728679c73e00380ba4103e8e047a724e24fdf1800014f8ded80039c6b8d01ca798f6d2e9be, 0x4e49c49f9c700006ccba5d39c6b8e51c7740f85cfbe073cf7dce3de7b8e74df3d701c9692c1007b69152588a02e804e38000862e8eb3db0002c45c9f073a001ce39d7380000539d73a0000539c7380000d9974ba738d71a0, 0x7a4001c7b90722e49c9b953c21bcf59e40704012da597bc7840000a71ee41c8b92726e54f09ea2000e0f225c072f79e93d309c13d1c9e1000e3dcb8800847c1ef00003683c4000e4b49740001b32e6b92e9c70e62250c88f, 0x14700e000001c6bc678d4474f800020c4942f45aa42464079ef8000367ac6a9de3c8204800d64b67e467a3a16a3501e9d27a4000051a534a0000d9a038e0f8e507337c9746a9e13d0f4837a5d00006c6a9de3c82008025b, 0x14f90f20004ba680e383e32e728f41a50de0e8f5bd240e140f200d4181dc5a9f24640793881f0a66d0e68ae3680000d9a038e0f8f403a4ba1bde92070a0884221a5394778f2081338f7df020f4b6030e00d01627e4f2000, 0x366d1c8391724974f939d79a728cba0f01c65c0001b368e41c8b92726e552e997394969063970ee2d5ce9ed37c83c0b8cf3e065c001af3360e1e6800036e41c8b92726e54f23977a2f94f93d079ef38f9000014f34f9000, 0x1007f0e604271e001249e2084f3c00043174689e7000014724e4800036e41c8b923e4784da3ce73a76c1c0423e07840001b720e45c91f20e6200edbcc07010844a2579c0012da5c2006d0001a038e0f8da1971aa784cb800, 0x808fe9fdc0527eff1e8224814051c7c0b71e0020638f71e000054087a0001e7bf07f2f3c003f77f0f3c0001b720e45c91f23c203c6a9c93320d80588579c6a4f78390287c51324011423028b9b7cce3cf080071efc9ff3cf, 0x7c2085ef80007c121123e100006dc83917247c9e73d1780f7c0001b720e45c91f201e354e4836016f39c7bd144c0e4591a271e0000d88a09e671e88000367c81b3ce720e45c939b7ccf31f9bff780fd200bf5804fda01bcf, 0x72a785c79b47bef31cc08019ee65cebde3b60f8fc39a15c7e4e80393c2001cd1cc7340000db8f720e45c91f27be964803db48a228279f13ac2c9ef800036e3cda1e1720e45c939372a7c8400cf73af78edbdf020f6d26a45, 0x72a7e43a0813acf48000e51acf48eb03e1647a51d03c72a0000d9f0172e71cf39f3b6e4c3a0813ac1bcf41cc07c2b8fc3930007e4e803f0de68cf39e87540f11e3a1746e95d33a8726000051a33460000db903e4e45c9393, 0x1ac7a423be37d20f1110534328cc9fbe20007a0d28514428cc2285349a92c0c00e4c6f901000b4a0fa40000a390f90002454122e9f18000361d040a091142313726f7be7a0d286f0407a50c8537c40001f0523d2f7c0001b, 0x3387a1f4bf27d2000ce1b0076fc80000e02e92df88000ee2d4d61ed02ef880001b1006bcf81973c2f49f12023e6394fc874102fc03b8b53587b40bbd2000834073e43760d9f8000036354f08807267c05c9af7c47e41f8e5, 0x200204fc8d0478678070174827482983c4327a119bf233c001199c00388cc001f8756f90cf03c3d0fc8f9bf71168650b05333c00110a5002823d123f700006cfc3ab10a6bcf83e37e01d05d1f91648f1f8be433c0d82383c, 0xe82e81e83c3a0804f40b90de76dc98000366786788032e78408100102671019b01ac8f05a8d43a40f41e1e834a1bdf900f3b673ce03f717207100a2408a0612423300006c401973c27c0d78b9726f48fc3ab10af89f4810, 0x6ce0a3c0e8228eb22f0a2941ef81e34af7c0000a3827040001b7c666ced9cf172eadf4bf70e82b8eb3f03f81dc229ed49a2f5f48003a07c428845480fdc001a33980d8571b07d20001f03a3d0f480001b16a351069d2, 0x7506780001b32e7844019e19e8cdf1b934788e86a8d11caf49f4bf73467a01b1b01148bc461e9118000298524a02309fa1917299cfe0141180011e23a1ca705f19977be80cd81f53e20d8108771747250b1d603c145283f7, 0x7260011e23a1aa3452ca3300006ccb9e1738e79cf88c36803c6a9c934a0d80599e45e6c0ce1b30de214f49ef0780511e2491a02c85ca101180000d8741027590486f0a2228f4a6f4dc149178003ceea81e23c742e8dd2ba6, 0xe8119b93016724e000f1a2919148184660000d9973c2e71cf39f118e8119b937d202cd188c00006ccb9e1738e79cf88c740e89d23a516ae4c05900392f90e03e301e228ef3f2078084f4be142c9080f3e90009652c0d3, 0x788f19e43c9796fdcd280f7f0fdc0001b06cfe13524202808114a161ca078d81bb0e8fe00001b0309ad148161ca6ecd80747f00001e1e77e48bdfb800014f19e3000392f9007a464840580c26b7d2001f21c903c0810b246, 0x45e0000dbfb3601d040a0d7f8000680b241afec0001b32e785ce39e73e231198b57d20d9fbbf036803c699a53a40f1fb800036200679af7f26c0680b27e0fc00001b0e8205f83f900006df48363c2e71cf39f46604d103c3, 0x4dc9bc0f1c800006d1023c474394d807410222904a2f00006cf0b9c73ce7d19be93e86d1f823c474fe0729cb360fe4fa000036e71cf39f46603c6a9a5478e85d1bfc45e6cc428833e87d00001b0e820517a09754229d4ba7, 0x45efc0d80d0164fe0da21001e354398b13667e0429f400006c400cf36a80cf83e27f00000db9c73ce7dd0ba30e8204eb209114f99d3c0075300601403809019e81c80a268dd53f0001024e49c8390000051c8390002039c8, 0x466fdcfa036020725f21a37d203cf68747e0825cabdf11800005900392700078d14520613524d24ae540001b738e79cfa3301e6d0402030ee7b4fa8bd4d49092682003c1151a3953da0000dbf732e785ce39e73e231199f4, 0x30059359f400006dce39e73e230ea20732e1d0f08b541834cf686f3ac7604083c3bc784001e73d00f0f6800036784d106f0aa7a10483e1028f1d01e100006c1b02134682440ba04788e81d1e100006ccb9e1738e79cf88c, 0x46468cf403607c6c0ce23c0aae80590d04127d00001b3a881c378503380d8109c97c80813926f11280ce8246484035060773ea73429a5349e8c869232000f90e481802c9ad230003a82d4f6a0c0de34cce036392f9123242, 0x6d191f477c230ea2074841d0f09a2778f382abbb44c0e5df8000368c9df1b03380fc378557c6909de0397769080000a776eec0001b7387b5cf23c73ee8068242000029dfa3200006c461d440e65cf939c73ce7cf09f4, 0x464ef9de3bb7be341e00437d27e4e80387be0000d87310083df48000368c9df3bc776969e604e11266dce80e3aaf7c0001b32e23103bbf0420d8e48204e47d1f1be4464ef8f0881778eb12d3bb7a61384499b73a038ea9e1, 0x7c8f8c102723c2f7dce1a373c141cfa6f112fa5d03f7118001ce8d041e7e467bf700006cf088c3a865ddf8363e881c10be4392081393df3461bc2826f112741f19c07a48f05aa0c01a940691f13f22e81e9d87d20000dbe3, 0x7768f1de0b53da7d1dfbda07a7a4e90440de34defa483383481b1c07d2000698d44b8f7c001cf3a01bded0003607c40cbbf00006c3a08141a34c6a25c3e80003cbab3c2000053da32e0000d99711881cea1f477e0d8109c9, 0x3b00f1fe0000361d1d039d798e7c4539e7380e0e79dc0920e5133fc00006c460b73c27e1193be7d2e7467bf80e8205083f90002305ba037ee1e4f79f819eefc590d0420fe00007916e6b9fb8000362305b9e13de2fcfc1ae, 0x358684073fc00006d193be1182dcf09ae3de7e1fcbfc77ef7dd039f73ce701c0393a0f7c0001b4b4eed1e3bc3dae4def9df0de348ce1c006cf7c0001b7f2968460b73c27e0f7a3277c1d1fe3bb478ef05a9ed1a677c379de, 0x3e80000da3277c2305bbbb39c8f118bbc16a7b41e9f43d26912105006c9bd371c903c7d00000a3486900001b0e68c9df197758969fe3bb7b28f1de3d81a8f59043d5112f51fe8000361cdd03cc73e225cf20873835042038, 0x73eff8e723c4622d4f6bff80afc81b021392081378503d214c23a174c82ea028003808b80e40500006c3a081420ffc003a3742ff80022c17e9b1369254840000dbdf0e62305bbfd1007550408974a7d01c3a3738e85cf39f, 0x7787b603800036969d6073464ef8cbbbb7b28f1de3d81a677deb1de0def541e3d439a224422088100000d873740f31cf88973c821ce084084684071ca7c80d8d940700006c460b73e8909ef8731007550408974a109ce39e, 0x74402c803a4392701f1ba501e228ef3f2078084f4a247c2065269de00006ddda3c7787b4fa00003665c460b77be1ccfa24280aeb203874810f31e9bd97a8f61eabd632e0000d88a11286a04000036969193be80eeed1e408, 0x7c6f6c27a6d4967acf18467760000dbac1182ddfc8800e67550408974aff9cfb9e7380e0212424840000d997464ef8460b77767391e3bc16a779f488036803c699a53a40f1d60000368c9df3bb778e71cf39f3e88f0e7393, 0x16e65dd6242740f31cfb9e7386b0f0b9d35c7e1c78384b2ef08019700006dd039f73ce71e6073112821dd842342ef080258726038421ac3580000dbe37b613c451f13b82c9de000036f3044ba073ee79ce2257f80e12c100, 0x77e698d60004e00792f25f02c11134a5e000eb0281a6776000051a634c0001b1c948c0812f3ac000fbc0ab9300068dd538f00034059210420000053ed4840000d9973e4e71cf39f740fc0460b73c2fe0fc0b13580000d88c, 0x3fefc81d8794847ac1e9f84702252f00006c084e4a660409080001b32e7c9ce39e73e790460b7740ff9f81ac0e6201040897cce9df3c00752fa200bea804fae01bec80890a033ee7a0721081b03e2e3dc99c97c8eed1225e, 0x4d4978001a63be8cd19800036e40f939172465d0f8ba1647c43a1ac00006dc83917247c839b9d32e0000d88c16e65dde9f23587391023c3e88a45a8bf4d44940a044392f90e01e90789783a08a42e9980f08c00006c5fbbf, 0x170394591d44743541e1d34bc0000db9c73ce7c460741148610fa09102e81d13a44bc2e5d33a871e97cef9de2003552c9de0001bced03e0a8891f08444d897c0001b740ef519a5e3e87a01f25e0001bced03e0a88a5f0844, 0x172805dd8000362312f21f7481cc5ca06430e75008d54be90c10bf2338e9822ba80007011081c74c0000da1f0e62e501a014be801c9885744839d2000020358d83a20008012188f7260000c92537a9b00c25f0002305d1f1, 0x7a80f11e3d53920d8de9b0164ea0003d401e81829020468f540019f3a603dea000036ea0461d477687dde07317280d00b934bef4c0001b11887d0c073172e7500a3c4be0f1121da27e08422bf2442ef00001b1743350f073, 0x6c4621f0e62e5cea0147897c1e22433e081e98000de2301f03a3b47005d0b23e2ea0001a33d00f8fa19e7406780001b118698f4ba83467b41b1b04bc87c39b9d4788e872a5e00006d193be4bc2c8fa25e000231d43d3, 0x6c4621f3b41cc1f39d39cef00001b0de67046036750ef1e9a1f3b01cc5cb9d3e08f05b3a800006c5d1f11647005a21e0e62e500bd300006cce036118ef05d1f11648f0e003c1687ad0f03d0e62e4f83bc000ef1e9bbc, 0x1642c4fca21000698e519e118878669c74ba6f81f3d23a67a06aa070a0884220bc4d68040b9c700006dce39e73e231193be4bc6783799c750729de0ba776f4ce3a5d07c804cf9d317235406a0f37cfc40b80c48e9282219e, 0x4688e00f99f000768f406f38e000d31c74427381f19f3d067c0001b34c1bcce1c70e6728cf08c07cf48cf9d31aa035190b24ba70113a0102a67c000b217089d0604417c9ad2e8000361ccf89f9162701138154640000d873, 0x44e891149ef04007058a064287cc428753a87cc0001b11887c3999f33cef4d19f406c2c4da9bd3e089d358be02e6ed190000280613522700006dce39e73e230e51a633e87c399c707c739d00b13f26bc681d64121bc2a9ed, 0x73ce7d191f3392f912326a4288d0e0229478111df9e90760f0ed1f300006d0f8737402c4f81f935e05c6826b41c06406a4b468001f21c97e46c0ce1b5380115d00d04028380b80d4968500001b43e1cd018367e4670de86f, 0x7e46d4debcb44ef2535bc84642c4f801717c6ed1a000026f19e1bc44640000d9f311887c39a0333e679ce39e73e725f22464d48511a1c07a4394f49f177e115359d03ac11c0839348686010a1400006c4621f0e667ccf39c, 0x414000100214ca8d429a330002d05e1f145e000592213607c50f036178919351f300006cef19f33ce71cf39f11887c399f346868cf41ed06c0f8da9bd46689d17a6b1627c00b8be3767b40001b11887c399de33e6790a036, 0x790f24e98367966c1f90e53e874c0001b118678cf9f3392f90d1a463809a9f922f43c1cd050e50768a51e1d0088064f4a4207a0f11c1d37a814c06a523a6001f926a3e2efcfc8454d68a4e83d23d211c1ea33486e546aa0a, 0x6c461ac33c1d10f873172e74ef1bd3da97c0c26d33c0000d88c3586783a21f1721cd001ed756f8d0c0867267b400200120891218861aa838f68003926f41b1bd000698e71c707c7780001b118778cf3bd33e7b4f9a32, 0x1ca7581d9a33ce7a113a6b4481181022333c0000d88c358e70e9b9e73e6791023f7e0ff8cfba73e6ea50fb8f0e62c50a1f906c340ce2093902300001b738e79cfba1746f99d3c0075300601403809019e81c80a268dd51c8, 0x73a7c100a5f40067ce4224486e9007a0633c000de820042860e40004766f50f9b01ca8f1120b60406ed0322302c03442a4a33e000de88c33c8a11da460300d9149b01ca6780001b37a6b1ce39e73e87c463a01628f91e8d0, 0x73a8f8f81af1a005ceb20e4d6125259fe106678001ac34c7284623b33e7387283a3607c4d19e702a6f4230483841482a2633840010322301a119252471a27080026a4d82e4de800014708cf80003687c39a031186f4cf0b9, 0x3667c450904609c00f1de0009b4f81a639c71c7283a0908acf3a0007a2b8e61d300006ccfa3b4508813588a030898e70e53900000db9c73ce7c39ba073afc0e10000366b1ce39e73e87c3988c406678e51a638e709d00b1, 0x3da0000d88c35887ccf1c233e1cce99ed1722f914016394f90dd8363a6000f826d02c729f21c106c2d8dd9ed00006c461ac43e678e119f4761cce40b93e09b4e98184007b5f21c106c2d8dd9d300067cef2184c8078f6800, 0x33c708cf9d34509ac0b1c700006cf99ac43e678e1073118801d59de7c6860433933a6000f99d343e6b0929c737a71c0025f34c71c241c700074c461ac43e678e119f1728a0f68164d69a4929f3000729f201806c9acdd8be, 0x729f20363e00f5003ab3e81dcd920a0002b8f09cc3b61bcfa00047c8b0729f3000f90e50180289b0e98000361cc5b1f038e0000db907226b00001b35887c3999e3847ccf81c7394f90e083616c6eccf00038e230d621f, 0x15c11cfd014452890483e3102348ee89000006dc91ac3487044619f47672839a0e47c395050204628e044a0e00006d1823611282800392358690e088c33e8ece39d33e6829071c700006df21ca07a754400d44b496005a0e, 0x4a402c07a481200000d9ca7c80d8dd99f3f46911d9a244890c7280b360960fa08139e8243788a3d08c1380524280001001c4460605ea4a01603d281fa00006d071c77246b0d208c476729f203647c7d87283b0ee7e0d91f4, 0x7e0229d29ed00006ce53e406c23039997162708fb1b20ee71c001ca7c80d8dd9a233c230cf9c71202e5141ed12000107392358690e088c33e729f2036376688cf09007a7546a1fa4280600a1ee4461dcd91f439e1bcf4052, 0x73ee79ce1f20727702104e44a6ec0001b33c729f20363446ec481c73da7d1d03cc73ee79ce1f279c0e5e8a2612000067bff4206c0fa000036678e53e406c6ec481c73442311f039738e79cfba07fc840680804127d83b9b2, 0x19e840fa00033c230e38cf3aaffc1c1f70ee7d41e9cd3d279c379ed00006dd03cc73ee79ce1f20707702184f44c71c0001b1202311f23d376840680803ac7c0d783907605c071e73d09042901f46c6ec0001b1188f9d03cc, 0x9ad3492538e000cf08c3767b4fa1c719e755ff8383ee83cec1e93ce1bcdd8004107541e8533ea889028471066d12624e41e2fd078000366ecfa3a073ee79ce039070770fa0000367b4fa3a073ee79ce039070770f6800, 0x1a403ccda5003e4fd391ed000938079b4384000e719f4508a40c1bb00006c3988c33e8ed1f1f01ca2e4e7229450060cb800036240cf08c3761cccb8b1384e74f81f635ee711f01773c71cff39f0eee81fd8d001c20d2e0b1, 0x67d07818448800102373bc084d82100009b136a2324a0811220f0000613626d24a7d80001b16265c3988c33e8ec4819e1ca7391e0b63762e4f69f40007b40c26c4da494f68001ca891000203c27086a2053a48350603d, 0x10ce4d0b0000909b136925420000cf9f6400ead0607716c7d4ef20946e219c9a0c00067cfb2003c28411da0c42888d1b8163bc888d803604268d3383a03e7a4cd8534180000f02042c850002003847846a20d418219d120c, 0x6cfa08c1202c439b92358678cba0c34c8ece703a3d08410b1b0400eacd199f37a0591023703a900062223ac154de80044402c689a0448121110003346803c9a000090d038bf4440000f0544c68800020075677904a37, 0x3ba0f4411cc104000101a639c0e82a1e837a0000d99f44c7c44523003c9c13713f32e000460b133e240fa0731728a00b1c73907c4398000367d0589970e6e48d608c476240cf20c34c7381d1a33d08410b1b037a7c40a873, 0x3e14ccd8510006c1df82106c891219a31a203dd12503ac1442880003665d1f19f476209182371142080001b03c6f53808a8108251a881104064f49df07a218e78820000e80c9ce0320001d06f4486880c81900006c409e7, 0x1a42180019f4768f8cb8823601440f1bd10c064f38d146a0f4d09d502e0392081900068cf381503a98023817342344001a63d2efd3184702e684430000366c0cb99f47688d1823702c144d31ce07468cf381503a9c530089, 0x37a9c1120183dc110f48863460d80a1bf02e9040680e4b89206904400006c72bf2076758ee01007a7511c0791127e0430001ca8900c086346fc81d8443ac348082484a40342200006c050d11bf09205cff2411060392e248, 0x4626f40c80003634840a594b0034688000368ec0c8e539c67c222234600580c2243de218d1bf2076084eb21a1a404044a4a3c2034ea2500a01100001b06c070dfa7111207d019e1482f5c070860008ec0c8e5478738cf81e, 0x8a000fb0364c668c0b0454d8114001ce4487d843000032110cfa3b1ca7391e20f3ec058f9a243de7086a0204948c0431a37e40ec081d6104000cfa3b10434472a0939c778fb1ef0880000d99f476064728441a282445230, 0x2001100008c33e8ec0c81e37a219318e502c65d140ba0880004619e1202c5c923b33e6b039819088208cb9b00a2078de88608a758689a63ece89218190000e8d19e802a8411026c02c3440004534c0e8249a34c60540b26c, 0x4b8144000360426e93926403e1440008c33e0645d22838e05822800036230cfa3b0321d0221a639c0e8729a332e6c00a8ba4d871c0b04400006c4619f4760643a1f63e67082222302c9ac5d1f14027f872880108ff52c24b, 0x33e144f72230e605cd09ba08e0d8f3bf20a20000d81e43c7c4729fe4821dc06a1449a1e4692594162006a1f80e60000d88c4760643a0453e23951e1ce16867c0b01844808028bf234679ce89d70163481ea4a4146bc0680e, 0x8a0000d8190e82311d844394f90d21c141c0d90199c7e46c05a0e53a26ec058d2174915008b943c75c1e9f80f281cea0550880000d88c4760643a04408a7c4729bb0a22e4220000362311d8190e8114f88e54787385a044, 0x47ce71cf39f74033cea9f739268c0b06f4469a80f125178879059ba02e9312700d200814f187707a7d42a8000360643a0441646c0229f117471c4623e738e79cfba019e885df836392918e126a02e2f0dd051000729f2036, 0xe8231ce39e73e110592217408f8d81f13ee33c5d1c708a144d305502a9a80b1a508c120f386f39a1cc0b9bc37c2f4669d241620c0625c08800124a4e0186d0f18830e60000d85134c0643a0441646c0229f117471d1088c, 0x7662080007303220839800014ec0410000e806c39baf0e60003981b75c1d0000190e61cc0000a75a1cc0004478415400044782144000190881100000a33a110000190880640001b0e8110f91ac174e48f88b20880000d819, 0xaa000ce9a4348001c919e346070d20004268c4599a3000e49dd1c33722cccf0000886b0ce800036fd868800032f285d0000881d1fa8b9000111e38b200006dfa0b100006c3a3b4120000220747e62300001978a21000073, 0x1122c80004409c1380008c162740451e64a20304600008810858800488988450154022300007403620045000088f44420000362284100008813c278000261442ab9b1042104609078c2c5db0b2172edc5d0d1796f3cd23fa, 0x2a8b90084f162740dc8000326b0db0000146e4d60000e8340d30000361d040881000138591d034a000689c033c6900019d33c678000191743440000a36c2e8000130a21542788c1720004108403a230270b23a02300001b, 0x37e0002203837c0000601d02a900de80034c6e4e49bd372000d3081376690278213a06f0de80034c04ce00511ca2c4431bc000344dd1c033c68c109bb000064d19a30001cdd89ba00004c2888106c0300e9b639c811200b3, 0x88f74ee0000e833c6780008810c218000327005d0b43900005c9a43726fce1800114040109bb37e00068a561646e8d19c0376000409b93e26f4e49bb372000409b93f26ec279d037c138d21bf77e6ec0001048608010a72, 0x33099c589c30006c0ee9e6020124f2998000774f88493a07acdd8543be778cc13f1168dc1f1ef35cefc248000a8140ef1df0009c5378b209c740ef0007c810c378494d669d27017092000f888a3a07e4218cf7b8770ee800, 0x19a81c07a5c4aa2280f1b14a6038d880037477c591e7000111e69df0002e4dd08209e69512a4419e70c000b9392f90689c038677cd181e27e9bc5c800380345371a327e77c000b934804c2888209e210109a5386758e43bf, 0x17606006a09490698691c03e4000d89e87c8724079b41147b8d30107446d44301701c904f9000114345f22094a62d0f49ee0001d1f01e9000f90e4bbf36090c0800f4b89544501e3f294d1a8d43d000068be439220504876, 0x7347bc4588b0006e91820c0001d1cca0b0001d1cc1f2000065cb1e8000064ceb9433a00068be43926c4f41f203c9c8fa01f38068c270b23366c4001ba3e6138591d03e8000220393e6000d89e81a2f90e49f240e90d290cd, 0xa2824691ed1142c8e125b4de2c4079e534e140280003ec708e1000390824409c01ca8f0e49b1040860098514e4f90d799b09c2c5379ed1167b4001c90409c8fa01333a700e40513d03950c1f247882c5aa0c44613859018, 0x34e0005a9f546a1dc4720311c0000ca121a4000ee9e509222c001c9362081393e40a007cd39c03908250b8811a422d27a5001a140001ba34c7cc271ee3cc69c001c93620813905037477c59050000724d88204e404ce01c8, 0x1a47b44708e000065089ed000f90e4a534aa034e40007c87240f27203e79c099a40a2140e42264aa10c069e30a6798cd88a0a600040be4392079390d1362141132373600404584e0a6eb06904311c69cec0cd3900000ca1d, 0x14c4108e0006e85c85509214c000d10a6124db1a419a6e904a171026991a8504348e45b049000138591dd3f27545b050000141131c9362081391c81026c047010086eb0271dd3ca124248003926c41005046e9c8cc04e, 0x38677ce801716271cd88003386c0219f37b8770d60000a62e4410d0348000681f11a00002207303206c3a3b1072341e03b2338759da04576a348e48ba19a2d0d602140e03d26a5c02c201f024b1a00000c83676e6b0668d2, 0x1542a8001ac08a7a4218b13a07b4001b138e7200b99b3d200024bdc3b8790e4073120ed5db9e538e138df22547211cd31f33c68252b8d2168228d41e93900003a3c03ca00039bb20e6000223e53900005c9ba10811427882, 0x17a848000ae0ea7d4f08791142c8d9a0f4ac6d007a11000670d81f317280cd98b20409c9078000e8111ef20e0000650da0c00014c39bb51207d8000194387d4000b9386238d20d91c67b4550965487b80001b12c2580001b, 0x9014911a1200022868bb73ec8ec0985133a7a0f920b3ea8f9070e57347e108a0e0000d85719c3607cc5c8130a210d2285542269d092070163591e22416a050cf81801e921088003386c0f98130a210c5ca0f11e1dd331fe, 0x3e482cfab9a3f0844fc0000a672868bb73ec7d5060b533e04c2899d3d07c90588a41c3505b1fa3a6844f0b9a432138e98001a2edcfb19f026145090b13a6800e980008a345db9f64762e4eb9cf7e41bc1d0813507acf7a53, 0x14c68bb73ec7d5060b547667c5c88a1649c90420e16c7391f0e53a6000298d176e7d8faa0c16a8eccf8130a2728e99c21627545b23e1ca7e10720a384000fd02041c000450b24ac03cda1fa000345db9f6026144ce9e8, 0x16a8eccf8130a2674f41f24162e4ea99b73475c072117e40ece79ef1027ac24253446079088000a6830fc0b61a2edcfb1f516a67c0985116213843215038828001d31a2edcfb1f54182d51d8130a28f8f80e5162738fc1f8, 0x24a844001f8384345db9f63ea8305aa3b33e2e41b20a1ca6c11b88103c94c6a00d4b8828000d106c830fc0b63a6709db9f63ea2d51d99f172828ea99b3ae844073f246e2040f253414000688364187e05b1d3384edcfb1f5, 0x1ac7451e03b16a8ec1d8000927942aa684022c8fc0001a2edcfb0b932e7091a9c133e8dc0f1d30008f11d0e538400068bb73ec04c289f54182d51d9c23a67e05b20a36c738f08e533465c1d1d7162801088bf32e00136200, 0x760d8409d14e495c0f1a9396148eb83b00078c0704535075c000531a2edcfb0b932e7091a9c109c2c80f99b3a20001b19c3607cc0985117210cfc0b134e1541da073a883c378773ae7f85f03b0007cc5c8130a210d2280b, 0xe633cdf0903c4ed4060d23cc824279970000ed1304916e6d8d38363602050487640423df108f0006c5392023f84950026711e23c000190a41480000a370148000d13eaedcfb013172144cb9c14787091aa2608674c5b9b6, 0x1ca7445b9b634e0d85a9c23ca698d62093a623c000761782d0f61d300067d1e9a619e95ce88000a41251323911e67ce31ad32e0d80a9a037023c0006f0748ecf61ba0e633cdf0903cced4061a97726e0003b876e6a4001ba, 0x39c1441b21333e2d4e8800414848d1043426000d2245102804f28130a22c4cda0341e8290ba1103e23539212000804ff0174220000c9b741e000051b736e001061a719a8280003b3ca698f9a093a074ce88000761482488f, 0x2e684d68000a62c8452571021482499f35a794d31ac4720d80a99736c6803c9b835c6800005209266c0f88f3a28991c9dd4ae84c6799f3a200104a5741433c5aa3c426000409ac3da7740a80c49277400052092744099c2, 0x3f62fc2a1aa02e8a9238d30a8000d81f106c6e0db1ae39c890dd0730a8241dabb70ea774270b234a730378540009c93881d3ba0001b1b602a1141f23e37065c098b933e8ec28a374402cc0b20c35a6e00004502a9b0588be]
private def c_0_1 : List Nat := [0x4889a0df08a08667c5fa3c47423ccf1cb06c150000b507a828ec0bf00014c0f052092744450b24ae910409a00a8698e10b534e2dce70363966b0d98173fc2342a0000762042904944c6c01b0150186d92d8b77ee6b8cc875, 0xa61504784936c8381020701603c40a5c4a60386a1af01c0001b19c3607cc5c8130a210d22a0701635807a240280612400b0008290b8bf0000ec24a35384794d31f641274c691ac11e0002983b0920782905439013858a25, 0xa403866a1f4122d840a3e47a050d30b341c738d980007614c2a08f17e1245a85201c3350fa09102050450b21a8910d60be0189052d8d335e000299a448a204450b24109103c0be3fc350000bf11e2d8f80be3da9900a000, 0xec2485435e6cc280cd36c0381b19f38c794d61d301c0002988f17e824409a04060503ba1a09c694281f433604cdc0510861400021108a6c8dc0000a60ec450b2340821070b647c8f4d319e3400001d85335e150478bf, 0x19a6d810a0701e6d0450cf3be740f80177e22c4e3854000124dd08409e20868be4392698dc88a37e821221b619a1505f1d840a11c0688b368150001f17c8724e3a41162034459b40a8000298b93ec6902788437a348eb050, 0x366864e59d13e80002984e3a2000ea8cf026674289e87347c9059cb0000ec3b1b30000ec669af00014d071a000083c458b616c000229c51160002980e172208279a50a07242a01e01c000248d17c8724dd08209e2102a1d6, 0x1161405a9b044c148409a0040824d7a077a80f0d404338e76ced8000a66c440a09414125ee1c83b81cc483b576e3483b0cd178730fe26a3d22f85e9d93b6118379a83b60011f1ee46e038e504516c718d81a0040205049af, 0x10223904a454aa9c9051af3d26cce89fe27a4acdb1fc40466ce63e20a403cea06f41c3f475ac64220003a0eb1d60003a0fd1fa000e81e6102838000532564ac0005327a4f4000531647f80003b1787a40000e394f9107845, 0x19e138000ae09c2b80004e1646e82a84e0007c10704e37c154270001147c06799d0aa7a0271f215c82c570003d6741cd0ae40073d080ae0007b4f81b10926b00aa6c06c6d822bdc38e720ee01632e149ed1e132e000fa1db, 0x32e1409f9a6392720eb1b635e74c000533f47200005309e65c0008111c825228cf19e0001d9d319e000fa1db4227c4d804e1147f9391dd4e2950f713f4706ec6a8ae0006c4f69970929c82704309c0005704e7b8228ee1f0, 0x71061e3b4566025321615a8f4de63e16a6b4595910ae3dc000570cf3c22b8001e101c729f220f08a6c8281ac1a880c3b88d0a40501021f0166bcf080015c74c271a43ca8053901327a4ac28908242b54f08003fc9c9388b9, 0x420de5089605e4624af3283dc001bcc564225d9b595567e579b52110006319f95e5c0554ab377422000af95d5e484000342680cecb0a00001158c63792beb89791572ba7c1a017b2a6dd0fa0006ecddcc19f00006163c966, 0x428599c116e71c5bcc034a428001c238b2dce08b397869485000473318e39c316e308e09001662ce62580b2c298b80aa9783e0d5ca7211426000b717061a844001858f259980b88298654c3c763dccb1969463e8e38b7200, 0x4380021647331abf99495c2c250d0b21729c5317821171ce10c621a6f286c001882d0c150d0008c8c510b800858c690b0005fd1ee32215708e2cb73822ced7ca721142a0017f47b8c8599c116e71c5bdaf94e2d0c150a800, 0x54878071db47c7185b1a0040864e59d114600122a093d27b0d79b64141252aa374e4744ff19b398808fe3e20a40bc1180f4fe81cea0a10380e8f7a610308780001b1242480001b14628c0041c3085ccb134a43a0023546b, 0x236104000194cc0613201f36ef890300f1a69290f000088104208000762d0d6000088194328000a66946a00001c729f220f08a6c8281ac1a880c3b88d0a40501021f0166bc0a0008c8204470a312433d0484935e6ccdb036, 0x700002992724e00029939444000298844420005c9ba10811427882386228dc9df3a005df88b138e880000144e4744ff0d433680c27065370848f2a264029983b89d14804ce1052430a34289af358104db23b1c03710f29f, 0x35c1d4429fb084000da10001e758db0cd0720005c9ba09e208420453926942a01e3bc4fc688cd1686d9df9984ce6f81c1f90700000c874036110400ba7c8109ee1e44d6919eebe502e11d3503811271117a0817c7601ca2d, 0x3742102782134a958079b40840005c9ba09e208420453926942a01e3bc4fc688383ac698dc9f11146fcdda084886d01c9b607c2cc92a2407000006a4702c05c5f26a40a2c40f1eb35488c1f0424480f8001b624a121118d5, 0x61add63846e146050209c3440884cb9a40a0888939ed08a350ef1c90708212a13f25a108d59bb36c1207a0f91d420044ac335c494851311aab511191702cad8e39040820001d83e1120001d8751000001d8390900005ca20, 0x2bad050d943292b7d78954290d6020966314c0dc4b2781d04451c132f65f5ba841000649c6b8e32c28c001ee8e663509a15328de50a2e0652581a115d68286d7f47b286bc4a42df8e51a50e464708e2d9616e32487638b0b, 0x6c6cc6780e3b68f8e30b63400810c9cb3a22d80038b7146548b8002f25d5c4100000648beafb648598c54137122ea070f40002ea0841117400206c121740020ec1f166000f747331a84d0a3295fd1ed70215328581bcb42, 0x4ec0a04e34879500a720264c49e8512384856e998000204470cf412915051af3d26ccdb0b64aa9c91b9d13fc4c49e99b398808fe3e20a403cea06f41c3e87eac92760003a0fa1f40002993b26200047049102824d79b6, 0x1c238c002178c91eca81456223840013b028660451fe3a69c938a44410950f88b90a04fce48383906ecd59b61006b86aa3e446298551c71640000c8be02c6dc550000a622859244238484530aa1c6385508a600006c530a6, 0x5c4bd8a6945694d7d8e0f4654c08b20410011907a17b164b9dc59572f2cd47a0008c8e39c31702e6cf9739571e8000f747331abf99484129885ca1b4068319109a14328581bc95d6d508459b755ce3d19397920045c5933e, 0x1049d9946f06623214c8386a98316671659cc49786946d0002ec3406a8003736ea60cd0000838b78cc000838d989d8003dc104ad3291c61040018d8ec63dbd8e30007ba3998d5fcca5098412991910b9432a0d05a00e3, 0x3b6001bd9988c9071a296a71abf4b716738c72c002fa64a510e3000858500a4322388001bd9988c85320e345644cd8b396a5f4e34b71bf000dee0e13b328da5bc198282571a0b4064857609b68174554abc0e6e6cb4801b7, 0x8c8530ab9fb81d04609a195f25b8a837f2cc5e582a1b00104d02b7e8308640041382b05d02800200cb4fd800684d00a99ee000104cc4728cf071a293b31edecb59946f1190e21bf39676caf3322cc625c59e4000bd9af94e, 0x331190a61664485e60741160b04ca82f944a000bc977712890000413686de0e13b328da5bc1988c8530f715e436cd0b32fa2dce34b7b5f29c5a182a1b0001060e13b328da4f7378436575b421b000dec20c1c276651b4998, 0x6485720e3456f65acca3696f0662321572aad08e21cb3b66fdc6b7f322598e31e400055cc09b737e000aa97f6746dc00041838d149d98f6f65acca3693686dcdf9e4436dd1b9a2566855caab42368001bd8418384ecca369, 0x39719cf21665f45b90db8d2de601a51cb000ded9632681d044b72193c80002093b31e6d0c3b242b9071a2b7b2d6651b4b78331190f23686e8574a9b4238872ceda1b38c598c4b8a396000b719171a86c0004127663cda187, 0xa6498e58000824ecca378331190a641c31e6d0c3af93966a8a821b2cce29bf9892ce845af9b40001049d98f36861d7cc1c331190a61cb354540ca3785f4c14b721b71adfcb79686be86c0004127663cca378331190a6472, 0x3368081b02a7c4148078293a81bc311eb4f61810a80081a6500a21b1147f8e9a724e2911042543e26c0cb85024e4fc9d045392720dd8481124948291a5988940001409c690f2a014e404ce593127a1448191c242b390d800, 0x7c4148078293a81bc311eb4f6180148003681060e13b328da5bc1988c8531a2afa2dce38c896f42a76da535f30f1e4c014e60658cd51a06e6c14b438a44a204470cf16c82522a550929c91ba0a35e7a4d99d13fc6d8fe1cc, 0x340dcc14814436228ff1d34e49c5222084a87c4d81970a049c9f93a08a7241c1c83766acdb048100224d7125234355662232082a8e3829000204470cf16c82522a550929c91ba0a35e7a4d99d13fc6d8fe1cc3368081b02a, 0x1070cc345340525720410001049d9946f0854b30290c0624b3b5f052001c5b8a30e180000290826623214c29c8441480042a598da0418384ecca3696f06623214c68ae39c2187710e2a0696331259cedb4a6be5e0a71aa, 0x6c08a00047b8c8526161ee2bad05931e42a65b8bea1661a539138000c45cd80c3229886e3dc442928940021b8590ba18a1b0011161821b0000a5721a00c45ce39b012f85eca61b442a001c730e3206d00042c8610c90e862, 0x2d65a17f22544a000149662ced28bc2156dcb80d014c2e6c050a80005259db034a2f0104b337a42a895b9b7544e532322178ccb9d80afb2a0604b72fc45319cae957674854001ee2bad04a99436688a0b4a16452000c2963, 0x2d6589b022a0010b0f715d68254d0b16829e8697e14c2e25c10bb3d28686800029340db9723756e6d8020b7a44e532322178ccb9d80afb3025b9c0b2545257633a29000d2814b6042a188b9c738f30c9c4b8743661a2235f, 0x6988c0000296c11e5c4b87428619af9722d05c580a2c2985ad8334c45a8bc001862eab89a494f45a001c647745800014b6042ade8209a06e6dd57236e45286915b8970e5d51580081a8551422a164e39c116e456000c218d, 0x2accf19f23328c8d000156420cf919800858d08f715b69eb88a7a320010b2322175ce540a5ae8698c5cf71432ac555a22310010b014ae45ee8c17d325298516322e72aad05a21612a8859a6172460000b718071ce34bf16d, 0x5c4bd8c631161e6051b0006f68b0cb22c000618c538a7105891780044a8551a1628f2e25c3a142d6ded161964560010a8296c0d2912a2b45f0351a16b2c685112800052dea162304625317d16e300e39c69962dad318ba32, 0x2ba55da123a000608cb34971a5c11c80044a85414b7a2c51e5c4b874288bd1616a470be9803062dd190a438d5ec5f8a73746928911cb266645551780028251d963422aa8e40014c29b19173a364700010bb162a11917c198, 0x5ee54121000324604b834947a002162385f45b8b7b8d71c8e4bf34c6e88e91ea17482529a7a3a00085d1fb276845e8bc955610cd1a0943482000ac1576825097e17a2f2cd11f80029cd250b17928cc991e8005c4bc8bcb26, 0x622c3cc924800119173a17858be982c7b2dc5bdc6b101465f920b4c69e529238008585318294e42c518adb4148c002160296f48e8c5242298be8b716f64c28cafb4267c55921000052dea322175cebecb723d5f4904a6ae8, 0x4e2911042543e26c0cb8502784f89f845392720dd8481124948f1235b84780005327c4f8000532784f00042c42e904a534f48200014a2b6968be1647342a8952138981d045bd24642e91ca6af72a0bf12418e30086523800, 0xb2199592961ea328000741ce92c0001423c80c271a442479522a014e404c7f0fb3a272c9885133640c8e1b856e1dd0c20635e328660ea5649240003b1983300003b194328000741f63ec000741fc3f8000141147f8e9a72, 0x3f8730cda027c41481602301e81cea01c0de0e9309eb030164321ef4e6284160006f4bdd79a49102238678b64129152a8494e48dd051af3d26cc650cc3a27f8db1fc39866d013e20a403d039d40381bd2020e3d63e9259d7, 0x482538a33496788fcac156626c0d990ca0580508f04e348915390921fc3ec6a0680ac1b14b8680001103606c0001102b056000110340680001d0740920002044709219e2d904a454aa125392374146bcf49b33a27f8db1ec, 0x2880c271a442479522a264029c8099c2124744989cb0a266c8191c370adc3b8fa0a4860ea9af3582f8db23b43c328001961949241606c0008950a829456d2d17c2c8e6909c4a47470be98296e2dee35c72392fcc9da6374, 0x2de5b9c6b8e2fcdd117b4c32d0b239b8960ac9d20a466e28fd89b030d8c1816014194228ff1d34e49c5222084a87c4d81970a049c9f13f08a7241c1c83766acdb0481d46bc400893ac6b8918fe1aaae11190415471c36000, 0x2e85cdb906800018a398cc2f90bdb94312e70c8740008381b216c7331a5f0b5b4b1980021642e0d800112a15052de8342e36e453517afa8585b8b7b8d71c5f9ba06c4746299315f2aad08340000521a1b922542ab8ca6afa, 0x7045311c15d8f319233467683036074112c454d0ca1631c5a5c0a2b000e38b72fa2985351c2174905408f00042a0a4310e82e71ce3c97b704e38b70e800085414ae36e4534d02fa1d05b8b7b8e1ea0010a8290d03a10a479, 0x4343d4000296f4855128681ea3a0d03736eab91a5b6e4568e51d2e644e5250d068000530a6a3842e920a823a0005bd17afa64a5a8a62382bb0b10d217682c98a99433248599a3812d28e40037b7186591780023c5bd7d325, 0x6eadb914ae44348a40040d712e1d1622c0001a014b7a650bf47a94c29a516323605f05ae1623444ad09b9b752a68ac00341680574a29565c0894000295f45b9c1b8d32ce14c51686925e5ba1832eab91a5b038f6540a4af2, 0x42e904004736587920741182d0511c80022ee0dc2a3d468000b716f7068b0000680528ad16234696d80d016f2d4be92114c29ac250baf72a08ac0022c4560a5bd16b4688a4d03736eadb97223946800014b606f48d0d0373, 0x71445d1796548c5ae1634c62e5d9722492e2d3d0b1534560017e24729ed3d248002ea54d93a47000dedbe99648c000b338a7160a5bd34b6c0680bb3744590611a24145e5a9178006e90b1a62392aad08ab95f69eb88a514e, 0x82d051230000d0e29c58296f48c5a5b603405d91922c482bea0c231000530a6b0746400216117714e2c14965698c5cbb2e44649252337569e8c4ab14f298ccd9aa10462002399532facb609c0e822918000680528acb338b, 0x2a0dcdba979712bf2074112c65f594c1364850d25800492be8d52f3368601230004561a014b7a7168c523163602531249aa5e66d187180462000a4c7b492001c538b052de9a5b602ec8c9163745f48d20c16a81adee07c12, 0x452000340296f48ad1896623c8a5262fa2985351c2175ee628a830923c000b716f71c93000166052de925b4b6c06810a47981a5a97e91e29abccda11e00059814a4629892dc14792c692c004645f0b9d0b9662dce3988180, 0x9421cc3a4a000225c3b4a00022bc5849e0021944949c00126c2c88e9340044588c9340023145693622c524620021645349a00126a2b8591111580049b0b22224d00114621a4d0008ae164504620022fc4f4560021645e, 0x4630c52697b8ab0ca19a4e650bf527c0e8230d912c5986f1692845b4a29492b97c5c8d2ca596d826be5128008e65ed7eb28052e19c71742dcb91a5a00296594ab1455d31092b8004a50fe20a520010f2202520010f21ea51, 0x864930ba2fa7165992c800290be23d96a2f8bccda2570001a014b7a23c8948f00044a95e39c2f2f6331942fd71c5b9001455f4960b34187148e5128002ac57570258001176301518c2ca0bda5700107014c2c4521b222473, 0x8f65a9799b42d63d5178680000a5bd06823cb8da53724b25350a2414585bcb30f5428000d02fa2cd061c5b8a4825d920800052479b937a0d0b8da5259340535262145f459a0c38a4825d90a00029a0a52bc2c0d91ce1897c, 0x52de87ab606945ad24b0e48c92cb7215354601c18f50001a22b16a1ea854b12fa8f2c00b724c60c521c6af132c541888f50001a22b16a052de97e9488f6bccda16b1ea8bc7a800052de83411e5c6d29b914d4b2850a42f8, 0x6f4bdca6af3368b907a91e2dce34bf36c6e8d196f9963410b12130564e5291fb4f4280017d2412ce478000688ac0a5bd0f523c534b523a5ee3d4000f529885c3413b8ac0a5bd360694d68b594b5fc92d1430123c00034456, 0x3145a1a4af24348b0002141ea1a014b7a340478b716f498e34cb17e5bed19b6150296bf12116745e478000f5052de9722f729a4790a16f42800014b7a1eab917b94d23c5b979868368e34bf3462da850b3a2f42800034029, 0x42d058a34146582ea0722f0000a48f3726968507ac2c0d0de8b724c71a658b6b46434c9913b6e5e054119af268457d0d0008f719117a272bab89a115f44e000a315d6848bc000f50d00a5bd22c2a053d7834f434868002fc, 0x42a000aa95d340db90d0004283d6160682760a5bd11e6e4868b7afa2cc59e0c38a22e8e5179f466ad092c11e0000a48f34b4283d61637a434be8b3167830e288ba344728bdc2b7444ebc851a1a0011ee3242c8e6540a730b, 0xd115814b7a428478a62384751910bae72de00607411432854b318a64ae050d19232cd059e94323c0008f14c8c88510b9505d00a5bd23a2de53571ae71eb0b1192fb42a8f592b81434d04a1b346885e8ab34b6e65a4a9a16, 0x2dd1e5001662f0625963015c05107a80081b1ce1942c8603a0000296f41a09d8f5166478742250d000210b6c23c000340296f43d61611e6c0d29ad17269e859af95f68254d6fb746e652d182e42cc8fd931921ea0007ac2c, 0x198e1a3c9742c6d2d1380022e8d1c1b853e028cb834944a000c61596508540041c0d0188c24738646310dc4485e331c72132dd1e500166658e2180995298cb5081464280020e06844a188b9c738646310dc4485e331c7213, 0xd85f0b7231862d2dc6c558645b527b178b316e2d214001070340e83180a47aa1442aca17ea252cc89c364448629361943349d0da1ba5045e5f1a5a302dce34b6b178783d4002fa64a5151800071c5b97d20028a8bc0042f, 0x65ab80a31552f0844f83571ea0007ac1c0d03a0c602942aca17ea142cce288bb8b706e14b74184728950015e28ab80aa9566e0dd8bb0f50003a06619685f0c50cc32175039128008381a07418c5faca10a82944e8bd18229, 0x35c07c0008f01c7d8e89fe3ce07c5fa353486c40f8000787accb84917e3485aa1817e000072213609c8409e74aa07c47a531a623c000688383a0c60f50c46121921b8890bc6638e4265ba3ca002cc59cc4b88602cb0ca94c, 0x39866d013e20a403cea06f074838f59d70380f11e01f00007ce53e441e1144585016a6c01e052102f51049af3a881c0e0204e2744f59ea0de0700000e11e07d391dd4e270d1008e3487241c13f4a87b4211ab3766d86a880, 0x3a06f8e019e020efc10a430200000f83a406138d22123ca89900a664e4708e899b370274500770a4860d79ac36c8ec6f0dc43c4588929e0780000f8140740004088e19e2d904a454aa9c91ba0a35e7a4d99d13fc6d8f61fc, 0x76a6a4e4be409270d1008209e210e69a50a88200f25401a748f18be0f0030060001020401b00c03a6d90224002a2ecf8a014d66985899e3a08b82780c0002046881034c700cf0213466f0279d0020000688813e27e4e3843, 0x28063cae33903a0007a9a02fcdd0080150000e80f83c1147f8e9a724e2911042543e26c05c9970a04fc229c9070720dd8280566acdb048100ee4449ae0184946aa3e3ee88cdf0aa3d67f42f86313a2813c8100006e839890, 0x8d0bb18946a2985adaa08f0010b0398625fa22c0041c3185eda516a0e60021616b6966360e1986cc500c795c6720f00040d8a8df4109006e60840040d6fae30bc97f6f80840042c86abf18896b2f2d2c8b98d0c4661b31c4, 0x1ea041b9b7503a7b81080085913e2901d0425ada598d838661b34648ca63e33c6871a51a3503c388c30a81b76a8bb0a601d0010b0b5b4b31a662324658ce0f045afd6cc504c795c5dece4479782ac5fd9283c0010b232941, 0x4225385b000298554dfb426ae519088900001a1c4b2d2cc59cc4b01658530a32e04225e1ab9f02ae084000f5052e39c699602ab91a5821078dd1b814c4930b1a11ee69e5397122c2bec980a8008c8b9c1e00071ce340a996, 0x2985ae324665ced2e339a02aa2fc003238c5176300bb0010b0340292cc59cc4b01298bce3da49282c885b0002dc3d41482116cbe8a646442eb9d809682f2d257418a2a0bd4108000d0598b3989602cb0a62e02f0240f8357, 0x36c120403b9112668d700c24a3551f1f74466f8551eb3fa1902f89d1409e40a0002f11c8a0c6738833cdf9505dc33c002e95d45e06780084508c5f8002dc3d4341848c60861615916c2ec5f8b60010b07a8298f2be992b82, 0x280d3cf70210003d4340292dc2d8cc41e68a4ee32420298be8b3167312de1b3af32f1090a48bf6e833c108903c86398695029cba9ab82c028328451fe3a69c938a44410950f89b017265c2813f08a7241c1c83760a0159ab, 0x68a1a00a18471ce361a44a2db0d98bc388789401400002a3d434029020681b9b756dcd2caf041650610c4b89200084000f502a5b80a325650bf4b3117716e29c2970042040c0b7502a0007a829078dd0a61765c8d2e3da49, 0x1ea085ba0150280a02f8140003d4163750420f0a637402aca0ab3770be5b97d166716e28bb015000e39c697e0be0007a821078531ba0150d07c0c1828650578ab2e00580007a82107853014ae46969261644449a1b218c73, 0x2a524cc2f83180400042c68b1ccc60150000507a8683400401e37429860c0a8282ccbe8c896f301091ab82129c6321a810000e2dc51760500000a821848644c4afa02a0020f13b8402fc1080030863231c731771700a800, 0x3540b0a4868000681aa02c0000523a02c1d01900a0002aadd1b40212bb090320000590363182c0003a206c738b82ec16000028be2324742880a4004788ea0400a31d0280023a4355f1190a30140000a4340f50280417234b, 0x3311ca320108e6dee1ac6729c5198e86468edcdba8d22fa3480031d2bcc859f16a322e306900002a632068bb8c633c0032b13a59c5b0006802404e800684c78b0890000050b50290000a40a4738b83a23a8100d0050002e6, 0x66a538a03092cc000679988e519e3213b02a0846999138c6246e0641ea448300285c853000177310da0890002925058f0f5000662321c6276681bab54292104b59aa0c0510c433b6d0570abb1b63a5c86e000848d1c69800, 0x2a33c6916a3311c89d8108ce531ba3732aa3d4b7378328d70b5afe2c71e4bbb8830c595a931b2f056cb314c00033ccc4728ce0400a8d2298dcdba1558c84ecc89c63125dc8b9662ae519b495b5f86399b96e0011900831d, 0x1147f8e9a724e2911042543e26c0cb8502784fc968453920e0e41bb3566d8240801126b89290a1aab4d1191d15471c8e8002925acb1afe3460019632d2d06780013b2dcd09a03782c2240c896b67663c0034268056cb7000, 0x57e1dc7d052430754d79ac17c6d91da1e1f40008e9792f445c5911d00007c1d16166a2c88ea0309c691091e548a89900a720267087d9d127a4c42899b242470dc2bf0ee3f4292183aa6bcd60be36c8ed0f11d00007c1d161, 0x214b508e80007407cb09836e8474c12fc2f245c7d08a3fc74d392714888212a1f136065c2813e27e4b4229c93906ec2408924a48c852d41fc0000f83a406138d22123ca915132014e404ce10fe3a24f4988513364848e1b8, 0x3582f8db23b43c2c80001f074228ff1d34e49c5222084a87c45c85027e7241c1c83766acdb08035c3551f22314c2a8e38a60000e80f9611f4228ff1d34e49c5222084a87c4d81970a04f89f92d08a724e41bb09022492923, 0x19e348c796a3311909d9912bcd10ae161642538cf40e822864d1b4b1fcda4c72fc2d045c7e8fd000474590fd0000e80f8b214c80c271a442479522a264029c8099c21f67449e9310a266c9091c370afc3b8fd0a4860ea9af, 0xe65a8679576e8cc0a98cf000cd9a233564455cb2b7463854c67800020054679988c83487f3473223f4e30dc3120540001002a33c6914c31e4eccc0641fa34dbc021328dd1ae1492d668d7f4796585dc7f000298d0408015, 0x1520000d8911220000f83a09c690f2a014e404c9e9cb0a248481acf1b80003015c2d033c678005f90b21ab0919e500cc2151a4371948cf0010b0a03156045146e0dc0008a0b194d63c3700018d2d6609a58d2000ca1a2335, 0x2d46623213b02a040d03736ead50a48412d668cd52fe3291e4a21873b6d7cf738829c5c8b4b1b19e370451fe3a6245392714888212a1f136065c2813f08a7241c1c83760c4111ab36c1204008935ca04928d515288cfe8aa, 0x5e63f4000dc6c0c787195a400370001492d6bf90033b2b4bdd721402a85d9980dc0000540819868a4ee3216a6942a43218038c5e067977224dd0698211520000838b22ee28303602d65950033b636598b08cf00007c1d345, 0x3a2350cd8650ac6e03ba18190309470fe0000ec610c20000ec640c80000e80f88a3fc74d392714888212a1f136065c2822224e4fc229c93906ecdb04835e224eb11a20a3dc492b61fc0003a0f71ee002321446f4d80ae949, 0x246000ab33528c8409180002a5a9a5464300718bc0a90205ddba0dc2885587e8e323ac39bc9492bac897815a2a0bc8fa18a66a474004641c66518735f29c5a17e2e22fac2c7f11d0000e80f8fe406138d221248a9c87b892, 0x2925acd19aa5fcb923c9443dd0c221c3449b0da254384a03f4b2972710d7cc41946f233c0031b8783f40046402a5a9a50a9300718bc11d716e2891b601fa59467b5a19e000e317822e38c303792468019d95a246000a2123, 0x2ccc6c7e96e8750c0c6c0e8228a05938b5fcca4c514364e63a09af931e0021c43486c6340015d434d1c1e1802891ed87166000d29af91d2bec759095d2acd1ca60006f4de4ca11d0005a85481502119067b47340dcdbab54, 0x6943d0d531b684800c03736ea54cc7800352bf8b4b0265a539739552aedd4d500049253ca23026025a0d4800020530b916b6948a17f32949253d742f6322510a28f41e80018db422c26440016a2985c9ad16b694474ca15f, 0x20054b514c6942a4b597231e59a1d0fd878c70ab0ae68e568aeb7a2cc000080152d4530b916b19ed2854c3031b03a08a28164e2d7f3292d053cad2e85f8de8b331b286b94bec135f25980001002a2a46798f2d4530b916b, 0x654590c780030a62d9692300038ca718061a5b10cb0b17503891b0e174000c014e62a48c7f1683e8cb4918006f4d70ae9660002a40a8102d4d28679666c038cc782c300800aa83c2891ed870cf00007c7195a644784c7800, 0x5c62e80042c682041b1b442c26785333366a5a05900014c2c87d0a6000054080a919f0b1b0b6369ac60b9155078dd0a214e2cc38c5d36f6ee7c0aea106e2651781235fcca4a198f81d044590282d0bf0b64136482a40032d, 0x210b1b0b456c6d358c3412e42c8ab0ba19e3e99619e2d0585c4afc2ee5c1b7b3d31038dae0b2000041b1c0e8223e8b411714c3e8000106c6d8582afc2e05b19341b4328160d4191f4000083636c2538a521719e000ab145, 0x6be6a88e9b32e2000b534a300be8ab002310cb233c723311ed8716b1c6d80d9800688c85a19613540007d17129c5c40001062b1ca33b41658678b41615f8d10b833d2e20b0481562e2002322e7602b99801771f400054815, 0x2240000a8b22d4d28548100d06017d4182f05c6074114326cdc50022acd11a19aa2c25a19a8020001a17d34a2f103a08c184326cdc51776e8008c41126f4371140e38f6bf801000829058d98000202c8340152d4d2854971, 0x22503a0880202ad28081804322e992c18366e28bb83c6e85c5afb1d23a628c40d3042371141bc37eced8f16b1b8000b01476c0bf8b59bf000bf17417d378000b414e5f8c24be9965d0800a0171000d11a1b33354584b4335, 0x5a1af91d314448000021645a85481502103a088a6224371a3b736ea0b0b59a32c6ca57f38b2e25a1af91d3143700017128ac24a395064ec10bec132e2000cc1ee2b4de8c433164a54ca3990378ce0b88001522c8b50a6, 0x2d66f0003746e65dcd98001b82c8b50a902a449964672e31c8b88001520545916a224371c419566845d96326694660b895a2ead81ba3732d65fcbc3822e20000a8b22d44488b8dc602d2854b755d0600bc14e64a6a8ab171, 0x4cc9c8098f01d87449e92b0a266c90908370aec3b8940fe818e02a8106b008113d000c39541063800000d8740fe1fc000741d83b0000741e03c00001f3c2c78b59bf000e24b534a682cb1969616886cca9b753002e900090, 0x3546621818d874e25a51b3310d1cc00ba63a3f4df95a28ed817213d1147f8e9a724e2911042543e26c0cb8502687009f845392720dd8481124948a9115ac60c9e8000a64bce000007407cb581037e80c271a442479522a01, 0x1645a8010dc2e2e24de4308cf1ca33198604634a743a6be6a88e93d64ce20c932737e6801616b15c568a3ae4004000b534a2f02e9c58fd37e594ad36037e0001d01f02a2c8b50a90200086e17137919e39466604539af91d, 0x864055aa3726ee38cc2955652d04ae002000008740738581b218c3214d03a088cf020d8db097c2e8ca5c5afe2d0bf0b64135f2c90a18150000400140d8e6be21ac2c8c91c8a70bb8cf18ca331d0c851034002000054080a9, 0x2c25719f37a6b8514c830d152000b31553287c1b88ae00107059802020d2c719852b4e18c217343a479bbb182b8555a08a90003a0010102e4d850e96b2c6e180a80002000a0e0b31d0630bd87323d0b0363616c6c6218972]
private def c_0_2 : List Nat := [0x654bf0c33468424f4000106b80085499e2cc3700034267c5785480002a2a40a8001522c85db291520007441c2f838da58bb001070ba1856962c8000e88382cc010101525f0a917471ce18b81842e68757191e63033c57341, 0x37e2fdbb1562f0cf98e38928e5a188b012905123d93d000554080d384a576132e185053a14ae28546fc003468426f00015c2870856f9710000409e96a1205846e13d00063d951472c8bf0b5000696040c88dc2b0584a3ae2, 0x6503700000233ccb0b097767edd8ab1bf0000404842117e34c6e1bf33ccb0a99882eeb897094e1b80000809032856c6e0dc0011e5a0b40654554cab852f0dd9bb9763880000138e2e0ca57f38627a5c5a0b402d4554de194, 0x5c26fc0000271c7b90016e5c45fcc814e5c273000172004e38b801037ecad001912feca5bb1692f0e14df800004e38b813d2acdd8aab2c37e5a1c49bf000cfd9f16127a0000138e2e00409ec793882406e1bf2aadd8ab178, 0x2dd085b58e8000875c3163164370000e82d62ec660008382cc0101586486d15a298bb0bc6638e2e0370dfb416807117f149352054000dc2e46f00138e2e00409e9bf17e34e12c26398558af2e36942e8a424962a6d0a7427, 0x28c5e9811493526fc0001f0746a4ff0d427072c271973ca8040985123040d669a900014c9c1380000e80fa724e22e4e1a203481409f9ed4a87241c1c837674c510913566d8401ae1aa8f86f8d75446a40001b1442880015f, 0x3906c0e25687300004908a0d80b1b60a42f5060cd412664d31ce33e2dccc8000920d8db04502c1485ea0c19a898219d808c664f5bf733e8f8df199000d8c66432860d018e9616522410041c1663a1adb49320b85b837a, 0x10c1d80b05217a830d38cd0ec0004310624847d078bd3ea2d0cf9e53e62f0ce1ec0ec1d8001c1476730cf80020c4908fa0934c67c0b1ca41e7045e9cc43087d1d82017c394430860004189211f0a467c5e9cc34e8f05b99f, 0x4466f8551eb3fa1a83705812a2b05428c10c0000f83a3a27f86a19b406138cb9b8424795132014cc1dc099c20a4860289af3580f4db23b43c1d80011f248418cc87644c10cd120a17a1480b1c53507302323e3d60f41e800, 0x656e3a0e0b337ecb234c728cc2184ab5b692640bd37012a000b718a842dac4a80003e0e97eb85604509898764e49c45c9c3440884cb9a40a04fcf6a084a8114e48383906ece99ab36c120403b9112668d700c24a3551f1f7, 0x10c62ccab5b5fe640a10b462a1d93927138688110997348141111c027e7b50425408a7241c1c83766acdb048100224d71252343556c2232202a8e38bc001085b58b40000097e8106c71b10e0cc1b90ca1834063a58594a00, 0x1783a1ad9905c22d0a306062a1d93927138688110997348141111c027e7b50425408a7241c1c83766acdb048100224d71252343556c2232202a8e38bc00007c1d0106c71b10e0cc2c2ca4010dc8650c1c741c166cb234c66, 0x14c9910200007c1d464020d8d3927138688110997348141111c027e7b50425408a7241c1c8376244511ab36c1204008935c4948d0d554eb611190217a0000f83a12a041b1802198372194306802410032b63ae3a0e0b3, 0x8382cd95a002fe254bc3763e1085a496e1780001d01f020d8e3621c0043306e432860d004820063ae3a0e0b35fa2545e4648e45223494c1d0519adb493207c05a0bd3fc3509c1cb204138cb9e540204c2891820644d65095, 0x654d04aa8106c6008741325c251124afe8f2594de1876f4bccaf1896503a00000202028caeb5b264001a0955020d8c011c45fc924a22e11c25759f35b2be3a0001552fecb0bbc797042f40001002ad8c010cc1b90ca1838e, 0x56c6fc0001f074744ff0d433680c27197370848f2a264029984b8771587082921835e6b0db23b1c88786d124216a74858002f0625b79a8000558af36f33e000a20106c60097f3128f26559694662a520a615e312ca0cc800, 0x35c3551181638e334eb0f32664515a9140001d0798f300007c1d2724e270d101973481409393f3da8212a1c9070720dd9ab36c6bc401d635c2486aa2315471c821bf37e0001d85309e208281c90846d8669d63484647b939, 0x8386663d99f6506a23cb822169c9389bf386880cb9a40a049c9fb4b3da8212a1c9070720dd9ab36c6bc401d635c2486a914446410551c73320001d853348210228503920391008209e6952a1b14e24fcdd84236c0e0d5875, 0x30ce1dc4178314dd8d40bf1a64c80001002ad8c010dc8643a2180e8000d04aa8158382cc010106543a0cc95d264d6dae15f328cfa109566ec3a00015502b07059810332d6dae194842daccc80003e0e8aaae1288009c7015, 0x23043d6c9c100014c9712e00007c1d41c4e49c45c9c34406902813f3da950e48383906ece989e14426cd59b61006b86aa3e1ba37c6daa53320000d89b1360000d89e13c0000138e0204ca108b46ec648ab13d264000adb2d, 0xe80f81002ad8c660bc1d00086e432860e3a0e0b3264d6da49f02ac5e19fc797045857f1906425c5b837a3327f86a10225c704271973ca915008131e03cc2891321eaf07400007407cff0d42704b8271973ca80409851, 0x70cbf46e432860e380ac1c166041bd0b423a180c38bc2e05a1c2860000ca9a9b5f290bfe3db155d8508bd32d1780020e0b30040400ab63198e386e4328602f05e8e8650bf4ab1456ecddcf842117ed25ab9941a695ccf815, 0x2bc7040003a03f070598b4682571bd3702bc6a8cc9fe1a8408971c109c65cf2a4540204c780f30a244c87abc264000ae9906586223cb821d0000010cc1b90ca1801002ad1d942fd70c578a2c790c0574c432c0c0000010cc, 0x25c1443285621e44cccad73820007986152a664000440c2184000cc5fcca60e0b3020055a380271c372194301d02d170b897045a1a99f026442ca23004926fda59662b0664e0932000c75909c1328d6daf95e382001ae360, 0x8382cc991896f45c5a0944492714b814e2d0bf099000074b84a247b6c7070b336f298474a42f6382228ff2724e2950cb85044449c9f9c93906ecdb0ea35eb10eb0f738a0001d01f838138d21e548a805390131ee2486a102, 0x6a85c4c4b822169c9389c344065cd205024e4fcf6a084a87241c1c83766acdb1af100758d70921aa4511190415471c8a0005c25123dc1c020de8e29bf2e053885b0d2e2000662fe6520400ab47004e386e4328603a170860, 0x8080bc8f6c48e2800004331c701002ad1c6e4328603a1709148382cc5a0608f2625bd1877104c88e944178c48b8a492e2000b814e2d0bf09900003e0e80801568e3300138e1b90ca180e85c21817f13265851124c7b, 0x17c88d051d8038450000b93744e49784f104880e18b121e798d30f01ee7c55e9192280023621c0043306e432860e380801568f070598601d0b845a1148f2625bd11d30eca9c415c67e4c8b8c698e4bfce2945624bd8a8060, 0x120585948b4312254b816970a18000002198372194300c10705981002ad1dc72003202d0b72e1680d08b0b29120cadbd1877104c9af9140ec2f124b121680000f83a4e42e4e1a2044265cd20502287b50404539271ce9816, 0x6f2de974c7b1fc2d00000271c041a38b46a6604549576585e5c4b853122a40000271c041a3970152254c4b2b8f2e2594afe2d051d963012ae511758b4000009c296822e254000021983721943071c0400ab470c0d01a132b, 0x710538b21bc6a0618baae225e00219430198d1e0e3533022d1c492f1680021943019907196afc2aed05961612a6508c43295bf1bdbd0bc30e8717fc698e44bc0046c8da2f00035368e400bcb2c602e20ab99563abf874144, 0x3091ed868ca3207f9bd1bf152000010cc1b84bdc48600c0000010cc71c0400a8dc0c10ca180a91685c1a3c1c166cb57e14e42ec04a1150294621952fe5ea6f0c38600000400a802198e386e0608650c0548b48382ccb4301, 0x19ebf0b43612c8e20c2311858c61a68ba0c04f6322e768255466000288515a093d0c000001010838055a38608581b1b0b6363033e189728642c85db54652bf9c338e3085ccb82e31525149eb3e682560aeae223a0540001f, 0x682c98c830d174d119f161198000083636c25c867c2c630055a6b45004e38b80955f85a0b23883083318ab0d2fedd097b4127a559bb9f06de5517119065262dae0cc0005988598537ebf897800020d8c0138e2e02540ab45, 0x36c8ed0f0aa3aa3d877abd2e20003a0ef1de0003a0f61ec0008e992272000c097d6e84bc0038e71a65867800004041b0b631985c0b638d198000083636c25c80ab4519838dae0cf858c61a680212abf0b4164710611bd166, 0x7407cb8a724e22e4e1a203481409f9ed410950e48383906ece98a21366acdb08035c3551f2231be36c551c723043d4f97100007c1d1d13fc3509c12e33680c27197370848f2a264029983b8133841490c05135e6b08c10f, 0x444af48c80007407cd4c6432c744ff0d427072ccda0309c65cdc2123ca915008490ee2b0098f70a48610305135e460819b656c0d81987a00aa10de0000e806c3d07a000d5dbaa152b31e8c21786431e57f14128eba0d3000, 0x20d0100090292c48d49bc4e49c4e1a2044265cd20503804fcf6a084a8114e49c83766d8241af112758888f02326f0001a4442114281c901c880471971a8950d8a7127e6ec211b60706ac401ae1aa88c0b1c735e7588c8f7, 0xa210cfc0554cc7fc1000b3f46d446a6402e83c5a8813ea3342a800092204219ad3442040026d1022f90f8810009b5228b117c204d09ff02e1dc229b21020004681e3642340001f0740086797002a4bda498e2764e4cb0cc, 0x43ce68f78aa1567547b043206154218000a61542a8000e849873ab60aa0000f8365fabb8c21788f2e1dc483014ea20218000920d8ce1b03e604c2884348a7082a8187440fd219d40402dc5c218040000248363386c0f9813, 0x4406c44204501c208279a54e24fcdda543861090403907c4d08aaca11a000488d7206a644080003e0e8cb1d13fc3509c19b406138cb9b8424795132014cc1243b81333a708292180a27a0d79ac2307c8db23b4160cc0c020, 0x290d5c4880003e0ea398cf4e49c45c9c344065cd205027e7b5042543920e0e41bb3a6288d59b61fe6bc401d635c3551f2231be2a8e3918102bf58918437e49c4910417adc16288d1222340005326c24400053076690281c9, 0x4e49c4e1a2032e6902813f3da950e48383906ecd59b61d43fc7e1af1002ac5aaaf33430ced06e0b21ad4b86b0000ec648b50000ec658ab0000086797002a4bda498e2764e4c937532c331741bc086235ba0bd308ca17e956, 0x65258cb2aff1560000f83a00433cb801525ed24c713b272dd4cb156650610bc0bd8f2e1dc4b00078e08a232c0d6744ff0d433680c27197370848f2a260921dc4a0ac3841490c1af3586d91d8330463607227d0660000f83a, 0x433cb801525ed249c8cc31c4ecb8b576ea658488ab3782dcab31267ec84a38910002440a80219e4bdba970199190de1486ae558d532128c2dc0009100433cb801525ed249c8cc31c4ecb8b5732c04019b40684240b0942, 0x2ef1b84680003e0e8010cf2e005497b4931c6589c93b1985c62b1a6122d18c9375020ba021a724e2234e1a2032e6902813f6807b5042543920e0e41bb1206acdb1493806bc40312352758d70f01aa4651191015471c21800, 0x6ea648c71392771bcb8b578ac6984884311a0cda03424006445594265258d0baff8f2518ca978658218198001985c40101011a5245595667ec84a388d0006458f0ab0011ca320cc02a0097f31235248cc29468f31a59621c, 0xcc010cf2e0054468912ac8004317f5d0dd0f70860000cc010cf198041a0342400240a116142ebe59494632a58d9638910c5e0430006ae7c0c0891000cfd9cb212c2234001396be10c0000219e5c06601502065897b49, 0x10cd1db9b750d07b8c083c288d045588d2bc4e5af8860000cc010cf1985c49c8ab28ac497b30c2a02ac000cc004ca19f9621d0de5bd15c156000cc00219e5c06601510c5c49cb49302dd0f81ee2acca0bc16270ee24ba886, 0x44065cd20503804fcf6a084a87241c1c83766acdb1af100758d70f01aa4651191015471c5b800066dec010cf2e03300819810c5ac690e3692d709c971156579a009010c00191339642584558003300cc010cf2e03300a810, 0x680d08481612d65259db1200a4ecb7378692640c0b6800a0001d01f293190d48b73a27f86a13839666d0184e32e6e1091e548a8042487715804c7b852430818289af23040cdb2b606c0d40287a5080140001f0749c9389c3, 0x3025d5ba0050002346617127601401086290bf4b10336f633c0a8106ce34dbc021328dd1ae0bd2d60140000219e5c0080910860143d15e2acd1c46800066dec010cf2e0330468ab2d61e800086066dec010cf2e03300a810, 0x2a02e0000cc004520a4b1211a001c3b892ea218000336f6008679701980540808611a5217eb0c2c40149cae3692bd8c09506e8c48b582c2f0e1dc497500a000468cc004218a42fd2c433cb80152e24ec0298970ee24c3349, 0x3561d4d70d5446058fe8b919a7586b23e37c7acfbbb9018160110944e80e40001f074744ff0d433680c271970b4178dc21248a1dc760f043030c62a8f0b40001d8c518a0001d8c61860002205e0bc0002205a0b400186312, 0x32e3513893f376950e18424101204492536c0e0d588035c355118163fa2e4d79d61ac8f8df1eb772030fb9986ce5245206605cbb01c83e00014c1d9a40a0725101b109e038411de27e6ecd2a543861090403907c494db038, 0x700cb88e0a0724211b635e758781a44406c51084501c3513893f376950e1a0809022492838356200d70d5446058fe8b91ac8f8df1eb772030fb83e232b91b71491481981747b072038001a40a0725101b14421140708e, 0x2ca51594b1d28e0f80001f0740cdbd8cc0200541616b00433cc0b743060159cb3f87816939271386881109973481401713f3da8212a045392444e41bb1121201700007865c47050392108db1af3ac3c0e000e6e0da08c82e, 0x6f2de8c382e000c759bb3b2c21680019868a5201f00002a00867970272d24c0b742ea10c660058600cdbd8100581a0b588d330c08c6c3a1700b8a2b1d1fa54cb2c3f5fc0f8170000040cdbd8cc2d62e0679700209461f339, 0x19810c1740e82258a09b8005c0000a80219e5c09cb49302dd00835b198016180336f621817388884c90c436831b0e92925105c000010cf2e04e5a4815302dd0431f0020d6c218336f633017178650bf4ab03e1a4e182d190, 0x5dcb88c0311624659c69922ff1b9b446f11c001744648cb19dbaaee5c50d57e3090ea5e1b338960a63a0741128904d973312c21d4002ee2b4ba1ba9412f0bddc49840ea0000a16b0b4000af1566ce10c000336f600867970, 0x6d023c004351161d588b733065f5c6981078238ad1988ca23e3388e000e35863115c8db9b81433246419bb395ec578470005dcb8a164355d0dd63246528319e3421c0ea238e3178614bf48b98b3145dd7bb683181d400375, 0x1eb1923914062519c2d14663c1d44580086a22d8887511c608c1b8e6e86043a80011d0d4458756230b04795a1a4b91c71816e8dc0be992618bd8a1959672238002fd331192329418cebbd892e42f0658c99c671ade0c8181, 0x8485e0108912e20cc0000219e5c0170331980540808f826c91c01623082443d1980863198eb1e2c21e8000143463180008e11e23c0001482223c0008e11c0000a40e11c000010cf2e00b8028cc02a0404887a2b210ccc31d, 0xf40086797005c014660152e26609dc648e519c48989712718c3190692da0c0805000014170cc2e26623946702a0f89d80219e5c0083476b6190ca0f56b8c482d0910001e8010cf2e00b8198cc02a041c3b88700624d9b47, 0x68e22c0000200ae148b8955fa0b819b2802a1e821843000009942fd3305009d80512ae148b8cc02a041a13401205b86334965654cd987a000d5cf8179066000660152e20f8170001980540102e1165c40283e5fa01400033, 0x1172168cb000055ba8cc020d09a00902c2169949952c65a63c8912f0235ab8c900001466015004041c2afd65045c4a82e06610cac88b684d004805a70c654b1c793667b9a498b1226a4a4843000bfd74142122000af156, 0x2f0504000cc02a5c493136000050d31260003302d0022b2660a0149624464000d749a3f0000d71ae0006b8d700035c7e42f1ae0022e4441f80022e4301ce0006b0d71ac0022e4431ae0006b0d60003586b0000d832e228d6, 0x2e05847a8f500010c64c728ce040660f58c84d98f00228c1d5711606b86a4c493b65c6187a8008c80140101063acf8a71400ea5c00004300a330010100b44649eb1b2e44d8cc0c62824d8000cc0b4055ba94911abf9abc79, 0x4cf8abb446865849b000086054083743e0218c497868e3d40004300a05401010192358738fc26cc787a9985d0610ac97d2b51299f2506b8584a38fd312d0d971462c8c057ab493143240001431a5f4000100863249b31e, 0x1192391468ce464000050040409b198192d099f170232c786480026c662390c91980540818d6e85e4abc67680241960c61920009b0c9086054081752a6085970d3312634000c90866107a97926c565a132c2ae4d800005, 0x2b64ed6f9712a6d5cc68000860146601502032593afc31ad00481612841690bb2928c538b1c79658624d9b478487b8bc0216ae5c46480000abf19384302a0408c998308565c498968e4d8a33015ce5dcc6800688d0cb0936, 0x3766acdb048100224d712522a35565a232082a8e390400119180ae72aa5e5ba991000662320cc02a040a20640d0638000c900a05593afc31a51a322e72aa55dba98d00063402afc64e3246601026cd04af08b28485ca735b, 0x308644a3010198510341551eab89ba3154205c40116806650445b22156581a585f2fc4105580003e0e9abc64692510ab32867ec84c21782c11e4e33066e042d39271386881109973481409393427e7b50425408a7241c1c8, 0x32a054c8946288c56390cc0201a0aaa108df1ba35c681eadd0028026225c44597860c52409b226965842fb1c6725a88217e0a20001d01f37e7f86a138396138cb9e548a804098921ee1448c10356c04c000151926342198e, 0xa24d84595e31a10c028026220b8a2b155e4501a095b276611961680660b80018d19210c66015020638c2171322518a206862a5547aae2156e20ca9860a2d5cb23593125798331c29258591051000634218c931c61055b88, 0x71c2f4108000203240100505ccf84598d086330c21712b2cb0cf0330a2000c68c90863300805126c22c171983085c4acb2c2d00cc1700005c0406485126c22caf0cc8c8464a73416b6508adadf27654cb8b5705c000080c9, 0x710d29719952911ed7f2f31c60b80000519805401010086324c682e67c57845b47042638aa9842e20f07ab5729c5a17138830c591ac8210000406480200a0b99f15e68f090660150a26609db780431c8ca3748ced702d0c6, 0x7c1d04e09c000028cc02a040170516ea1a0a24645ce644abb2705c0002195d00a054011556e80f0cfb3e650518d42e210c14400015020d1dad955078510a72f2086000108051980080811d2ba57da3b2767c2e8c5156, 0x6ea680160683dc2182d0d61cee387e17d8949407e97263a530ab88d0785197e1755fee20a5ae416e5683b33b232000820760ec0007a9040003241d2721ea000280c90002ac5b8b70007f82708b156000289a411600024851, 0x894e221b164870c6d2843c2a4000c118171c5a80002e02a0401e14128c5398e9600000541e37404201466002020bd97e2e22ea7b8433882d0449ad948310c55bd0e32b4e399db1e0ec2dca080005c084028cc02a00808373, 0x2c007580977448e25a49682320000e95728cb880e80000a33001010684c74db94e71cb882d01d63c5480e8000eb0d61644349b0c0a9158306dcdba16a5f8cf8bc97a28045ccc3152b4564a2b3a2fee10b5b6029a5898ec34, 0x2d65ac000ab2d65ac0003a4a85ac001682d45a8000ab4105a8001601145a00004e116580000ab2a45480003a4e2548000144544640002100a0540802e232474afb4263ac9c6b0e72d03f0beb88894940b20fd05c0008c82e, 0x346000271fe1ea68800051386684000ab58e67c00193090678001933260002899732600055a563240002881f08410800051380634000512584b0000532584b000038356624000510700e0001522fc5f80005127e5f800168, 0x2143b06aad45726d48710e0000e9119b50006988510a000698929b10006b4d81b000064ceb1b0000688d69ad000325229ad000684d41a800064cd3089350000459a6000684d31a1000688d19a634c0000fa0134c000ff0f5, 0x42472c001a338a7140001f406714000d03b86f0000d009c7f87a8d000007c680d00006889b9370003241d26626e000109726b4474028cc392f90a91682d45acbf1892586342119236c3c47c99e35e200cf9a83606b89b9b1, 0x361d03f07e0000e864a183a0000d0908210000d091c238000d19a23706e00001f3706e0001042564ac001042624c4001ce33666c001a333666c001043a2738000d0398708e1000398138ff0f53980000f9f1398000d11a3, 0x21c4dcde1c535a72ce119b2624adee0ec370470840ac0eeae8291d00fc6bcd61d136c75c921da21c000d09da3b4000d11043b47680003a192878ed0001a08eceb800344744e880003eab0e88000706b0d60003986b0d6000, 0x26e6f0e29ad396708cd931256f70761b823842056077574148e807e35e6b0e89b63ae490ed07e0000b8108051980540101023a57da131d64ecf99d095232589c7228320ca57f3472b45c0dbb606e853cb92e86365d4a1af9, 0x6521f8b0b40636568b93600fc0006600512a46410962450ca40138e020d099f33a2b4d80b931b0fc725f21682d45acbf1892586342119236c3c4cf1af1006a0d81ae362428760d55726d4880164d61f8001a622044000329, 0x1522a4001842c4d288e00004201466015004041c2afd65045ca28682aa559b79f0314dc48700005c084028cc02a0080810e0fcc75ad94c692588abb8522edd0ba95365c621bd0e330ae18788000420146601012a464b1228, 0x84028cc004040170f121c4702191d2ba57da3b3e2ac0b80002e1983c4871190425891432902a0402195d6f456854c645ce3d0aa82c0860000a0f41e80007884305c33087119042589142fe0205300138e00a510a71db, 0x298500b913d6380740002e0866383d01d2f0074000a905c6623218e276055c4b8730cda40e8866e80740002e31c1e8cc464276084028cc02a0406316263c0b1b034a2985e0ae14e65cc6d7e16415200010815694b8c1f043, 0x1160008704e1161380003a3a6438000141a43480011d3143d0004728cc3c4000293310ac1f4725fb1a4b1064058dcdba96710c2a40001d00a0099f13605c000108051980540101005c660c701d6e6dd4161ee0b452446b12, 0x2384b0e49682d45acbf04221c6480e19e10a6d4d40163627f48700008a4b09600003e6c89600038a22c8701c2380008c84e03807000119232000288b9232000c990e21c0000f9cd21c000e288b1160002708b1160000f9f7, 0x11482122078162760f582b09200015863140124158000441604a273092000248b937413c413e43926942a01e3bc4fcdb1a740e1dc07a0603c000871c5116725f216a2d60708e00d3a44b0001600f04700010e3366e087000, 0x920008712c12811c0012c21c05c1580034205c0b80034c05c0b8000a205c0b80009271c5c9ba1081144104f34a05cef88a4101e1061a719a758ec1bd08e724f582b02e0005c9ba1081144104f34a230e48d103c334eb1b9, 0x30230f783f118000e60b107e0fc000b11ea2c40001f1a82c4001a339e2300012c21c21045000392148e5877108000d1b9a104000d08b10f00009610e0ee18c0004f3e413c0007472e13c000d0092124000493d01240019d, 0x15834400479712e1c5d8e3696682353206831a5961362a91c8788f467cb95ba3001a450c158475c46f0249cb7b813c31878416740411af36c2e41b0301a229c6a02b00007d410d4000228118d1000228460b90001089b9ce, 0x1a225c693e42d45ac128d41ea42ce901c262530c706d0b89e0128003267acc700039c530a60002326f8a600009c8f8988002584384190b0004388e0f50002281a0d400022812825000410858d20004b08709712e0008712c, 0xf043c89abc3a03bcd79ac3aa6d8eb8be33a6940012c114768ce8003422f85f00034244c8980034243c87800208408810002084b8970001561ac35800622bd89c897000e24170bb1c60ada5b5e434645ba1c60be0942e000, 0x8d42a4b882970ee263c85c71ccfdc12fe04ad0634b2c27a50e390f134a3a1af3792b8170003131e8694ae2f129a6c9ac96434a001afb5b29a6c800313052d2dae15429ab95718976181acde1ad396708cd92e204f7079863, 0x82001b282971d1a8549712c4bfa3c96734a3a1a38bd2f0dd8571a5000d94dbc6a1525c4149b92aa598573563e0dbe3b1546e228d7f1c415c001a0b2c2a85ddab1b9000d01a116136e001af3792b861d951a50005885b02e, 0x1c000e29cb38466cdc077128290291d035e6b0db1d705a08c6c0e04f80b4000cc0200541605a0d0dd5b981d00a00a3247229319d891ee0c0180000021980400a82c0b4e380e8213304ec20c648e4318469948cecb1af932, 0x224540a78e1710bc5af96323acd0c838205a725f21522d05acbf00e11a648880ea1f24b4990162404309a9940080001d2d23280002993526a000d090c218000d092024000055ac4264000d31c725a0002892d11a0002880e, 0x33008015058168341a068e08402802622c48ed95023abc4169c97c85a0b597e312038211922206d89688002c6b8da8d505a000208021980400a82c0b4e38341a068edd5b981d042015a09ee27a54d2394564ec4402312, 0x1980400a82c0b41a1bab7303a08402802264bf0ba91265e4f4a99456744c80002d1980400a82c0b41a00e94e3545158eb3b28e4c80001d8ce3c4208cc0200541605a042015bd11d2b4d7d9494e240bf0900002d262daf920, 0x35a72ce119b25c4adee0f037043c84077572148e80eb35e6b0ea9b63ae2a8ed135000684550aa0003302d0022c458dc3132000104010cc0200541605a71c1a0d034703a012338f105a480c81325c85699db4428a0100002d, 0x1981a1a380e26e714e59c23366e03b894148148e81af3586d8eb9da1b03808311b5320380001002a0b0d00cc392f90b416b2fc62407042324440db12d100058d71b51aa038000ab2284500014526a7b8ca00026e738de1c5, 0x63a51d949638f21040002e03a084028cc02a041b9b75058168208600084c83419442ebfc072476f4d045b93500800002802622c48a8194000104080151981a0163756e60b80e8213285148a1ee6f519c070f10d000008015, 0x3e0e93927138688110997348140e013427e7b50425408a724e41bb0902249291122ab58228008f25fcbbb3b710584b2b1b3540002d38e292540a3ae55feced9497f8f25d8cab7770a5e0ca0000b4c4571afd62453cab178, 0x3a054ca2fe8f26a9ba03c29c120bc38522e1e8ca912290bfca13416364d48a2e40a0114228005c8bf8bd0500000846634a09052024000042d281701d19805408374078ddcf814e2ec245a0b1b26a1142400015611422800, 0x3302d01d00a054080455f812194afe2c2525a0b1b330ba0ad14b0f4b957fa2d08a0002814b5bebfcba87a00001422afc0200086602105c1042d38e02a6a8cab882240f8a091d314120000100043300282105c1042d38e, 0x2ea104000100043300282105c1042d38e03a054228ba2ac9258734a086bf8bf9486e8ddcf836f2ecdc4c83885e66285bb2726a245a0841000040010cc00a0841704102a115a131d1ce500b91981fa5f4240450000521d048, 0x63c115a131d2e01f8cc0450000418f01d042014660022c2d0633c723301f8ad3606f4d2cb115870a45da498a08a0001702100a3300a802020169c704118c58c9919870cca57f34a2ac5e03f32563a5fcb09476e8cb97e2e8, 0x2987883487a0d2000c987a0f40001d87a0f40006695018215d4987a0005dcf836f692628240000820b81080519800808045174559a52e3086520b147b70a45c4a8481c6615c3045000de9ae34b314621a4b062f412000010, 0x5fccd071b7a6b81a49b9bc38a6b4e59c23364b895bdc1d86e0879080ee2915c8523a01e8d79ac0f86d8eb91b3b4120001a20f81f00001f5561f00001b0e81f03d00032a724b416b2fc6242119236c678400b535c6686a931, 0x725f21682d45acbf1890d21f82119236c678401a835c6c46a9b5262058448914d625487896536254001a62122580004e12a2540001f546254001191b2244001191b62240016012c1f8001601361a40034a090e2196195, 0x1f4d29718432911ed89b0062a53824327284d044a9bc25c4adee10f210258ad37a6b81e82180026e6f0e29ad396708cd92e256f70761b821e4203b8a4572148e807a35e6b03e1b63ae46ced07a0006884b09600032568896, 0x37043c3b8450a4740779af358754db1d715476822800378f70d692b1d84215c8450000406602103a0b802041086c7822c678e4660ad3606f4d70240040001e84a848000241a08450001142082e03a084028cc02a0405d156, 0x5c02d44d800378f70d694d174b8cd01022263cd5e0b50005c4149b7174559719481211ec71b0e71c5fc693766825504d8008f6bcc480003310adb3c720c91a43d0001ded94780480011704a93739c6f0e29cb38466c973dc]
private def c_0_3 : List Nat := [0x3b2118f00180407bc1b1bc7b812427a0b1046b4dbb475c05357e9672c4e1dc4c7906029dc10ac2483485ab410120d4b08ed5840240001f5102d4000c903e080100001621bc378000748181d0002e26f1ee10f25c6dc4db47, 0x70c1e8001c2396714cd9b80ee148e81af36c6b0eb9da6ca114db90c35a7389b8aa3aa12014c6a0f426da5b561c6e38048bd2c4615c30090000a5c71cb38a66cdc0773a06bc1d05236c03cea06f1064dce11ac3ae768e70aa, 0x39c2a8ec8463c06b4ea848030080f79bc7b812427a0b104d948782908a574863412a858476ac1138d4450373176e386e0e8090000e11cb38a66cdc0770a4740d79b635875ced1371403788b2a0140000148e371c3a0b1185, 0x2c4615c307a0002c432865000708e59c53366e03b8523a06bcdb1ac3ae769b29bc7b843c9bc6a08a6dc5211b2bb1a6391980f4d2c3e048090000e11cb38a66cdc0770a4740d79b635875ced1372363805203a01e75037883, 0x2aa72ce299b3701dce81af074148db00f3a81bc419373846b0eb9da39c2a8ec8463c06b47c0c805238c32b8e1a41e99518770cbf9c11676a80b0308f3168a443e35031e55ca3ae20c20001d8c70f8000588610c200071829, 0x2fc648b5be42d4108cf1a8362624db08035c354da8164d64c4898480f8a784f0002323743e0002c027824000232030060006ca0a4229b7012578243796f4d208e95c68255430c2b07cda5b9afd2ae7ecb10090006dcae341, 0x2905148eae08f66d063800340dd5ab1573f62d00018310cd50b3886000724b417e3245adf216a084678d41b13126d8401ae1aa6d40b26b21e4c444869052dcc5d89e71cb8dbb14828ac4d8ab002ce2d1a814a140000e4968, 0x2ce2b9bb1552eecb0430006ca114dbc6a1525c4048a010c31dbab4116655210b4b2b82180036508a6de350a92e2024e49682fc648b5be42d4108cf1a8362624db08035c354da8164d643c988890d20a45a0bb10c27971b71, 0x5fa520a2c7b050b99700b3176278da11e5fcde8c395c6540a00036508a6dc148865fa514a43008d42a4b8956140d59bb1f06de0a0dcb71146628afb27050000aa9776582800036508a6de350a92e22185d1565c65218047b, 0x326a486080009c3042700003ea98608000282b85700034c488570000282784f0000a24f84f000076304430006ca114dbc6a1525c4049c92d05f8c916b7c85a82119e3506c4c49b61006b86a9b502c9ac879311121a414886, 0x2d65f8c4869084648db19e35e201dc9a835c668061b11aa6d44593102c53044a6b3fa638f10a92e20a0b107a5fade9a594828a95e3db1362a240d00860ae6d05215d0cc5584f0ae09cd0460961214234582d46e260804800, 0xd86117e886000050c606c000331b1066000138ab15569cdd9a40b38422fcaec240ae00215b4509c0001404e0500002745009c0022e44f09c000140280000a0140000d832e28828000d94229b78d40a4049c97c8548b416a, 0x432e2cb617964e2c0000142f62b80008f6ca114db80963215c2706610c5157015e2bade5bd34823a38cc2b715fc55e3da1613c3f8522e970ce2cc19796a8c9cb796c432290001a31482900001f194290000ab37e278002e3, 0x14831c53173340dd5a6b4e69659c71985704e397f0d230227870c7b2882900001414c298000a46ca114db80963215c270b05fa51570258182579bd0c700038cc2b861820004784e0ccd94571a06ead35a734b2ae5bcc2a16, 0xa07e04e0cd171b2c4869c006320a42aac61a132b2ae518b397769eb888b96e2bebf184b796bc5b0a686c02638dc6b0e2fe04c003731682900036508a6dc048286323f02b8a4890dcc5a009000d94229b7012c642b84e, 0x5fa0f84b00012a4acde12e7b843c8409612a00004b2009c04c5234e16815cd034b1c6615948ca00019a2e34216855c638b4000d25710c718e000a514642e31c0045c68404c2716e2bede5af06c1826105a0001762c9948a4, 0x5c6dc49c94864e2423d98b1c6bf8320002be519710cb0000a44b15563cd01a11571965897e94829aba18994212c000aab422ae0a5959672eebf58094828cba065800052681b9b7569655c4b10064e604678960000a4b107a, 0xa236c6d8000a64cc6d8000522edc70d261d1ec668d900068ce08cd000024320a4176ca4cab886ca32a15971640d59a417a2ba629b6b712ac258003650123284a829640259ab3486e80f0d01830be32da11560c8574a2171, 0x6e2575bcb7a1babd0a28d9392f90b416a2d65f8c48db1b8108c91b633c200d41ae3623786aada36a44c0b12d1b2000d311a1bc002158046ca5106c9c92d05acbf0db1b8108c91b61d46bcd80f31eeb0c6e8000a28886e000, 0xde5bd34823a61cabae2654518a12171b2000020090c82905db298f2d946502971d0acb889532ae204b0bd1e8365aa1675fa520a2aec8f625800004012190520bb652655c40962f2d946502971c2545ec2b2e2c81b6ae2, 0x12c806502912a192158bb1485c594b8e8f22598f340684800b38d9320bf4af94829abc98994212c000020090c82905db298f2d946542b2e225414b2012ccb46c95d2be3745d14568ebf4b38960005752c2e06e2554f80dd, 0x3121081a19236c678403b93506b8061b11aa6d44593102c530fe98e1583b03680c000f90e48220b02513b0ec000381712f62ae54da89722cae20c42f23643a80014628485c700000501998c8fc18f120abb4e14800002365, 0x52169948762e26621583e292c483b000656d09a01b70ecde5bd0d930ec659646a0b51a59ea008e43c57f80c284c543b000656d09a01b71d4c659646a0b462234b3d4011c87880c5e4c4ca10760001d8e4be42d05a8b597e, 0x5fa305a794d166c54751a9296304004215be3a80005a2c6ca4520006841d8520280ccc647e1722bf121a7b482ae1d8000762dc4ed95b426811a81485a2e2e390011d27257d964691e91c878afc018509898a4000d08db8a4, 0x1006a0d71b11aa6d49881611224535910210a6c3480036ed01a107611e29033319630304638e02aed20f834e2e62b97e94d5e43e0b6c137001d80038e4006407c0002dc4ec3b3426801998cb182e4380afb796901b0c2157, 0x3506c0d719a362304780d536a4c40b14c1229acc71081f219ccfa981f40dd598370004641b8370001101b83700014c948fa000698888c100119e340890001da2e0690fc0009a9c97c85a0b516b2fc6243487e084648db19e, 0x16000d11002000000faa8200000683a61f40000f80b0160000a10d1f20002988710e0000d88710e0000a09a1340000d89a134000d1a8d1220005885e0bc000b91596bf170e4be42d05a8b597e3126342119236c678d7880, 0x13421d5c8f901625083100296b9411ae805427cc18592b429194aff2ca02c0001f50e164000590469d011800378f707c937396714cd9b80ee148e81af36c060d61d70407bc058fa39c12427a0b1041698aa4962624c80101, 0x400cf595b2c018080003642e51723505a1131c8789982b2d75a535f2a20dc9b9ce378124e29ad396708cd85e256f70278f0370421058771040e8291d035e6b0619b63ae060078360400bced1d43de2a8529d55283ac33891, 0x844dcde1cb030f703b83a1062152510605e57c639576be7b9aa83707add089902594060001042700f4001a12300dc001bc7b84dcdbb190b42910033d656cb01782f0003241e82f0006bc400793127401180036ec642d0a4, 0xa20e41c8003261e43c80003ea2c3c8000a613026000088130260000761c4388002c0288338000763102c8000701641c0003983942c8003261482900003e670290000a24c01780004669cdb0770301480c000684011b2172, 0x2d4678d41b11aa6d40b26b6c8304a902f0a40e0d59b635e6c1a03420b2660db9726bed24338373dcaa96c0711b81303c839296b7c95008632168523295fe594040001dc091568f0010064040000322140c800014a2442800, 0x324200d728033c354d41b52626c40b0120321f135aa006e048001191be06400084008080cc34203057c4600836c6b8cd1af07e5a0b516b2fc470c90191aa1609898e298020001933b00640008c35c6681f9682fc648b59ca, 0x1a000041c5116725f216a2d60708e00d3a402000340684010100e0330d90b9084010d75a41576aeba00913737872ce119b07a409ee07706e44ce82ca35e6b0831b63ae76804000108f90b416a2d65f8c481e08419c24022, 0x3ae230ed10601a06065c2b3dc55dba008000438e58773a06bc1d08436c03cea34239c4dce119b35875ced0aa3b2174ea88c132098de3dc680381b235d69055c6396e2761b01e8371ec035888cf0dc0d456a7801a00082055, 0x10f90b416a2d65f82111c106648e919e0386a0da931362059358186bad20ab8176aedd615812010001a115f196d7cf71576aadd02407c85644c1b867032a800c00021c25004084008081a1137396708cd8773a06bcd61b6, 0x3205d7e9842f0cac0b80034205c0b8002c0464408170002288712c2d620cb511c3a40709894c31cf90dbb190b42910032967a0d05606d2ca048090007c8725c3b880621a85427a02400087340684010100e06c85c842094, 0x21c4b0453642e4f90b416a2d65f82111c106648e919e0386a0da93136205935812030d75a40170240009610e1145a0bf1922d6f90b504233c6a0d88832387480e1b502c9ac98b42680380abb156ae31d7596e2767d01b867, 0x33672c3b9d035e6d8d61d73b42a8ea9bc7b8d08069ee2aed21aab742bf0ac81016226d7c1e8371ecaf8068000e83c80b000258d01a10e062a6f1ee3646ae32c63aeb6ba034b70162767d17e9842f0cac0680034240c0b000, 0x50be016000614ba2e4024000140fc003120008006331a63500d0002289610e36e011b21720100489b9cb38466c3b9d035e6b0db1d73b40358c85a1488019eb2b6582b0920e41503888faa10100008712c1147389b9c2, 0x5e80c2e22be62d7a818001190bd2e25d062cba2f56586280c0001144b0871c233672c3b9d035e6d8d61d73b44dcdb85a1488018832b6022b0920e41503888faa102e000cc00102ed39a7957002000093291c605972017, 0x6245158ab13010cb4b4819010000cab881e8d24bc97a3e0bb0ab019000509a08d92be3740400012c0103f3642e402cdbb40684022322171e2660a114b01a004520176042dc0c2e400200232473030c217f17c5d00f0bc818, 0x84678d41b15c8cb5680330a00e4ab2d66ea36c1c80034241c1c8000b612c202d0070000b009805e0008c8ab0a80980005a5fc5957fb2a7105c8cc0f1620c580694562ac38a10d265a2dc19af54b0090001980b4bf814971, 0x5380c40012c21c2282d2fe8f2595c40a85feca8b91987c85a01316a2d65f8c481e0846345b82f06247041992100748cf19a0386a0989b1182530c71e20d40e13b81a0725098a8940441613a81a000228b417e3245adf216a, 0x720f00d8ac570c388301b0000500d81b00014c0d81b00006c4401b0000503f83c0006881c83900007d548390004389608a38466ce58773a06bcdb1ac3ae768de3dc26e4901c30e6245141c00002868490838000438380af, 0x1866d8eb9da1c447c0d94262a2506c10653406c0008a25843800afe8f22a0e59c20ee740d61d71c466cd79b63b44309b91f0620e8079d40de20ce70aa3b2118f01d5378f702484f41620996ab00640187307b4fc3699e838, 0x140000528a014000e60ce062000cc0960b4bf8009722cae21952ff0360a4b8b1228ac54a132d1e8d24bc97a3e0bb0ab01b0002289610e12c1697f4792cae20542ff6545c8008040480689b9ad396708cd8f00ee740d79ac, 0x6bad20af0a05c002800033032558af2e00100008712c1142582d2fe8f2004020086c8090b9165036069c432a26e738d69cb38466cb08f00eecb41d1d035e6b0618c536c75c078323b4389580aa0627540500600c0006800a, 0x41a679428f035001c088c157201c001a6022044001ad1363c00d800654bfca181a0011e4b3b471d0de5bd11d30ebd97f9500140004b05a0020117f0068c91c8069440140a4a431200c0023cb642e4595c432a010cb470210, 0x5a00280010e258229249452926602d0292e2e397e8ba014ca40d0972a051ca78b842ebc59694445a619a0b2c692570bcb7a6a23a1adb6e2cee085601b7c8148a91682d45acbf18903c108c682f0d60d04691c106648d7880, 0x20100314949201db217229685d7f9442cad05949610144dce71ad396708cd8f00ee0e8e808335e6b0618c536c75ced00f154751581d90de3b4231e000c000451612e4f90a91682d45acbf04231a234c919e3506c46090a, 0xb4018521635fc924a28116c852d0b944682028030000360280500021c4b0451612e44dce71ad396708cd8f00ee0e8e808335e6b0db1d701e768ea0aa0de764231e018631476ab0036000149625fa0440010e2582284b05a, 0xc0000246a0020a59f9b71525c5941a571c58a3c96768e2f4bc356006dd8a417603400c0000412c0062e00b0d20040000112c0100306663215cb9216036b80af15d690474abb49002000a294442ec58a581b0000044b004, 0x2f07c1bb37137257c9cb3e0480000082967e6ddc73282c401235387712e0812b418d2cb09e9432a91c8788f4626b95a8b762c86c97b30c0d66f0d69cb38466c971027b83cc3187821e44d5e1d01de6bcd61d536c75c5f19d, 0x1146a019000114678188000a24e817800114108030000091a80082967e6dc5497171cca0b10e80060185eb472cee25c10256583d0bcb6d00600014801650589c733f36e3a0018048d42a4b89a56ac018b382468e01800328, 0x3400e5c482b2aa645ba1c60be0940180016c59dae166310cb01c800052005940048d4cfcdb9a51525c401b486bcde48e8612b8f90a91682d45acbf00605e279a09928f651018a17064540199b11bcb300180034c41419800, 0x6bc0e4018000b859cb10b605d1a854971052e399f9a50063a1a38bd04800c0046a1525c401b486bcde48e8612b8548023410571ed0b9440060002892805600028927008000148040031a9941620062ec5b0a92e238da5b5e, 0x13a5341e0000525885b0030090ac0a8b31765c404b8e640ca412c792ce598120395c625ca803c1d461c018008565417f89e19a0f0001452911ec1c800624c38a2824000190080430580100016216c0ba350a92e2170018e3, 0x5c569a5b5e0784d99e34367c5521e1395cadd0c0b495c45281f8002885744803c000254228090000a401b285fa5201e03f0080545d809640e3812025006000dbb406842740814d640c547003f0000a401afd290ca01cc7b, 0x1581b4760340006f0249cb7b813c31878416740411af36c2e41b03006a29c5a8300002281a835000c78b3c79664100000030120ba350891e20a5941621ac3f03144a1ce660b897d4a00fda233f1c6d781e03f00066194062, 0x2b0108000cf678cf86595806a00192b87712640b233c63a32cac034000660ad3282cec95c3b898f2c00a68755ee51ca833e61833ccb0d1060f90b516b0d63d4859d20380d09898e2980700012c21c0d01a000392e11c1034, 0x1c0240000300800c003650200541081d05cd800209d63d19cad47233001000029006358738fc0120b99446a2c418844c4a1e31c8cc03f2e25f5280402b4d2daf1a00383f5ae0342f00d42133e146dc4c09f00060009b0cb, 0x8de86c5e4444380d40000b006024db85a6c80340801b2c69257f03400000c049b70b43c405b64014041a0963288bf92480b000168053416545957f2492965110b8100003c639015082b98169450160000581d08319c900f1, 0x366dd4d01ee2a67edbb81b6909600580002a0840e841682cb1bab7322454d9680500000c0485a36e02c1a00202a0140e84171cd06348605cc5841a94505a008004643311cd9f3421c2c58a2aec5c0b98be2fe61c5d0c8432, 0x2eed21aa9882acd09000e02be601a4af271c0323221760452cbd2ed0160000185a0170ac0ab8e042d09000e005a0323221760452c0b81816eb9005800684b81758f82aed20168000061680d825492c38108000281cc0a800, 0x2e4595c432a016036391985fe52c06142684cb4041456241b1af8f40040000180900429002b640b4ca4b280b01b1c97f94b3303c5c417262ac08101456241b1af8f4018000018090042902d32900ad90b2b2a7105ca3c80b, 0x523d00b0000510a8090000081731f006d90b932100a168041988564ec631495fd1e4b2b886546ccad9536920200005a0d8ca19f98436e029951655fc924a594442e0200035d6be57c0280000616804802148ca402b64, 0x2ae5d5ba00b000169248903680240000205200c2d1988560f8a4b120100000185a0040b98fc6a6c85c9908050111a2390f133002c04b480c455c93002000518b919819657cabb5f01202c311842b4dd1810502ea52d7f80b, 0x67e358738890c43f2390f1894660b895a2fade804a500150f1a183c0383f405000052ca0b105a67ee3a391982e23c4b900a686ce4a200b018cf89c92f692028001462bebd8d900c0003c63919064a59cc431d71051865b02, 0x29ac09a822d0180002d02971c02ca22495e6c385b8d2016000b105a8c802d7f4792ced1c69b592aad45738bf16602c002178c85c42d02971c924a8097604534c8b471a6d645995517ed44058000040a59416205d1a80185a, 0x2e20309b33e272ca0b100a65a0b83b0152d23a1a4b48302054004792d259dad81500000c010296505882d33f0140b83b01071c5c40595d690de9bc8bd2b8031952fe30e030000102929240d1982e2de8ae34128885d7a150, 0x42e0380380c0000080417100616814b8e05cca19f9620141d80800c26cd0c06b2c67ccb6390f102abf92481a28605c740182ce535c109761834435830014001a3b5917a8b5a8818000de9bc95c02e0000185a0040a5c7008, 0xd00240000229000c050696820305205a6531e5961880105c4149455c0c5404b132ee558a11f0246dc404800006008050690105c41485a36e584062fe62458ca2b2d0325a4060000060080506936e020b8a4907250c5d011, 0x71c0743f02500e090038001142a80600011403c058000140200185a0040a5c700903a1f8108252ba090058395fa02400003004028348082e20a42d34101829194b2c8f262004afd5c659cbc347012000050020060243f041, 0xb4c480687e0821a00680000602001171012de85b9370141a43d007658708cd9cb0c6740d79b635875cce85a68205d94c7923e3880682971c0901c0d11c8a840680021c4b05400d00002001171012de83d0030141a42d029, 0x6008010000b4008041710141a404b7a6f24743d0b70ca4dcde1ad396708cd85e7b83c07b8630f00e8e810b35e6b0641b63aea400599d3a8030379d908c78003b4102eca4c380d2923017f9501d2ab80100001400814803, 0x22044000c95b60440000201a03804a1669e31c5995b1d40400000e004020068ca2e48580d857420bada415701e0000106601c0000100a010c64068000051700500000413804800004330040000063f0038000040a001800, 0xc05c0c0d41ea42cc91af03274906a830943ec7fa7603406c0080002806c0d8000a606c0d8000881340d800156b200d00025808c0c8001140880c0000a24f00b8002584380f015000024de03d204f701b913022044001a2, 0x40346517242c004a5afe00ad39a7957002000038098900480280001c0200100d01401c048ca2e485800a1728c03c3f1b768080002b290d8e38688102ae7c1a434e2be3e2241745e4610c2847022f90b40262d45acbf015, 0x50c054000092a03f97b47b29a048000090d8611940110000240400201a2d0aa813008040aea175c0540a6a3610c920530b0020000aa95d288b800800001c0080400d00a5c85a35e43403c0000201a859a795700a00007008, 0x240000a43600a000018050060006ba1b00a0000400201a0240700100a5c8020131685540782c6e6681ba9855fc04008b7923a0490b9448f6278de049396f70278630f082ce808235e6d85c83604e0a84f89c02a0100001f, 0x4e2700a8050006d85c8130281f5588130000ec390140004b0508130002c4cc8120002c42b00500000c048078910cc02c3749c04a268116e204c57328006000470130260000a0130260020843989c610b9b710260000a44c, 0x16674ea2ae0181bc749d93c0118058000100080680901c55d0b0b42aa85ca247b5d22789b9bc0926b4e59c233619402bdc09e3dc490630f082c0903a3a0208859af358320db1d71720d80599d3a8030379d908c7800982a, 0x22d0591555fc00cae81068e00c0000701112008b5e6f24740180500600002950016f90a91682d45acbf00605e0acc90310646c46f033598014000092a04dcde1ad396708cdbdc1ee18c3c03a3a042cd79ac190308db1d7, 0x100080480701403400803690d3859c48022011a52e33e0dd88f37117e5b8aec241a6b80a680100000804007006d3a2400115c5cd9400400001c0100e01a0040244802200cb92162ae31caf91d0060000380800403402448, 0x20080180f00200000802010d380100000e0040180e1771200b16d11eb920994b5f20040000101238c01800]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 946323 628384 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 2062 81 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 628384 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
