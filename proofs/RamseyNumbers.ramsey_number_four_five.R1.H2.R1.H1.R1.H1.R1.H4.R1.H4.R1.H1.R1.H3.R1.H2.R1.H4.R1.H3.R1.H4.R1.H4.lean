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
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 480904) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,2,1,4,3,6,5],[0,2,4,1,3,6,5],[0,3,1,4,2,6,5],[0,3,4,1,2,6,5],[0,4,2,3,1,5,6],[0,4,3,2,1,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 636064) = true := by decide
private def ptags_0 : List Nat := [0xc01b28b0c01728b1001718b0007a063, 0x564710005e2710005a2710004dc710, 0x4dc810005ea71000526710005e4710, 0x5e481000564810005e2810005a2810, 0x5ea810005a8810005a681000526810, 0x564910005e2910004dc91000514910, 0x5a8910005a691000526910005e4910, 0x526c1000526b1000526a10005ea910, 0x5a9310005eb21000526f1000526d10, 0x5e2618005a26180045861800454618, 0x5a661800526618005e461800564618, 0x5e2818005a2818005ea618005a8618, 0x5a8818005a68180052681800564818, 0x5e2918005a29180045c91800454918, 0x5a691800526918005e491800564918, 0x458a1800456a18005ea918005a8918, 0x526b1800564b1800526a1800564a18, 0x526d1800564d1800526c1800564c18, 0x56501800526f1800564f1800564e18, 0x5a25200055a520005a9318005eb218, 0x526520005e452000564520005e2520, 0x4da720005ea520005a8520005a6520, 0x5a6720005e2720005a27200051a720, 0x51a92000458920005ea720005a8720, 0x5e2920005a29200055c9200049c920, 0x5a692000526920005e492000564920, 0x5a2b20005a2a20005ea920005a8920, 0x5a6e20005a2e20005a2d20005a2c20, 0x5a9320005eb220005a3020005a2f20, 0x5e2628005a26280055a62800498628, 0x5a662800526628005e462800564628, 0x5e2828005a2828005ea628005a8628, 0x5a682800526828005e482800564828, 0x564b2800564a28005ea828005a8828, 0x564f2800564e2800564d2800564c28, 0x4da730005a9328005eb22800565028, 0x5e2730005a27300049c7300051a730, 0x5a2a3000458a30005e473000564730, 0x5a2e30005a2d30005a2c30005a2b30, 0x5eb230005a3030005a2f30005a6e30, 0x5e2b38005e2a3800456a38005a9330, 0x5e2e38005ead38005e2d38005e2c38, 0x5a9338005eb238005e3038005e2f38, 0x5e2b40005a2b40005e2a40005a2a40, 0x5e2d40005a2d40005e2c40005a2c40, 0x5a6e40005e2e40005a2e40005ead40, 0x5e3040005a3040005e2f40005a2f40, 0x5e2b48005e2a48005a9340005eb240, 0x5e2e48005ead48005e2d48005e2c48, 0x5a9348005eb248005e3048005e2f48, 0x526b5000564b50005e2b50005a2b50, 0x5e2c50005a2c50005eab50005a8b50, 0x5a9350005eb250005eac50005a8c50, 0x5a6d5800526d5800564d58005a2d58, 0x5e4e5800564e58005e2e58005ead58, 0x5a2f60005a9358005eb25800526e58, 0x5e3060005a3060005e4f60005e2f60, 0x5e2f68005a2f68005a9360005eb260, 0x5a6f6800526f68005e4f6800564f68, 0x5e506800565068005e3068005a3068, 0x5a2f70005a9368005eb268005a7068, 0x5a307000526f70005e4f70005e2f70, 0x5eb27000527070005e5070005e3070, 0x5eb280005a9378005eb278005a9370, 0xb9062010b1062010910620108906201, 0xb9462010b1462010a94620108946201, 0xac462010a44620109c4620109446201, 0xa988201091882010b5462010b486201, 0xbcc82010b4882010b9882010b188201, 0x944a2010bd882010b5482010bd08201, 0xb48a2010ac4a2010a44a20109c4a201, 0xac4c2010944c2010bd8a2010b54a201, 0xb54c2010bd0c2010bccc2010b48c201, 0xad222010ace22010a4a220109ca2201, 0xb5483010bd083010bcc83010b488301, 0xb9ca3010b1ca3010a9ca301099ca301, 0xbd0a3010bcca3010b48a3010ac4a301, 0xac4e3010a44e30109c4e3010b54a301, 0xbd8e3010b54e3010acce3010b48e301, 0xad223010ace23010a4a230109ca2301, 0xb20c4010aa0c4010a20c4010920c401, 0xbd0c4010bccc4010b48c4010ba0c401, 0xb49040109c904010bd8c4010b54c401, 0xbd104010ad104010bcd04010acd0401, 0x9a4e50108a4e5010bd904010b550401, 0xb54e5010ba4e5010b24e5010a24e501, 0xac525010a45250109c525010bd8e501, 0xbcd25010acd25010b49250109c92501, 0x9ca25010bd925010b5525010bd12501, 0x8a506010ad225010ace25010a4a2501, 0xb2506010aa506010a25060109a50601, 0xac526010bd906010ad106010ba50601, 0xacd26010b4926010a49260109c92601, 0xb5526010bd126010ad126010bcd2601, 0xace26010a4a260109ca26010bd92601, 0xa2507010925070108a507010ad22601, 0xa49070109c907010ba507010b250701, 0xbd107010ad107010acd07010b490701, 0xb5527010b4927010bd907010b550701, 0xad227010ace27010a4a270109ca2701, 0xbcd28010acd28010b4928010ac52801, 0x9ca28010bd928010b5528010bd12801, 0x9ca29010ad228010ace28010a4a2801, 0x73483110ad229010ace29010a4a2901, 0xb3d43110b354311073543110734a311, 0x935461108b9a5110b3d63110b316311, 0xbbd45190734e5190730e5190bb94419, 0xbb9a5190bb985190bbd65190bb16519, 0x6a906210b3587190b3167190bc1e519, 0x6b10621082d062107ad062107290621, 0xbb94621083d06210735062107310621, 0x731283106b1283106a9283107354821, 0x9354931073549310935483107354831, 0x7a928390729283906a9283907358931, 0x6b1283907ad2839062d283908292839, 0xb3989390b3589390b39493907312839, 0x6a18200062182000421820003a182, 0x6e1820006d1820006c98200064182, 0x65a020006d2020006ca0200064202, 0x632820005b282000432820006e202, 0x642820004c28200043a820006b282, 0x4c3020006e28200065a820006ca82, 0x6e30200065b020006cb0200064302, 0x6410a0004390a000543820004c382, 0x4328a0003b28a0006e10a0006590a, 0x6b28a0006328a0005b28a0005328a, 0x65a8a0006428a0005ba8a00043a8a, 0x5438a0004c38a00065b0a0006e28a, 0x621920003a1920005d38a0005cb8a, 0x6599200064192000539920006a192, 0x543920004c3920006e2120006e192, 0x6e21a0005ba1a0005d3920005cb92, 0x5d39a0005cb9a0005439a0004c39a, 0x5d3a20005cba2000543a20004c3a2, 0x5cbaa000543aa0004c3aa0005bb2a, 0x240000000c000000040005d3aa, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xc4000000bc000000a400000094, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x1dc000001d4000001cc000001c4, 0x5540000033400000204000001f4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x6840000067c00000674000005fc, 0x6d4000006c4000006bc0000069c, 0x7240000071c000006fc000006e4, 0x8a40000089c0000089400000774, 0x90c000008ec000008dc000008c4, 0xac400000ab40000099400000914, 0xbc400000bb400000aec00000adc, 0xc0400000bec00000bd400000bcc, 0xcdc00000cd400000c2c00000c1c, 0xd0c00000cfc00000cec00000ce4, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xf3400000f1c00000f0c00000efc, 0xf9c00000f8400000f6400000f4c, 0x100400000ffc00000ff400000fa4, 0x1104000010240000101c00001014, 0x112c00001124000011140000110c, 0x1164000011540000113c00001134, 0x121400001194000011840000116c, 0x126c000012540000123c00001224, 0x1324000012a4000012940000127c, 0x1374000013640000134c00001334, 0x13bc000013b4000013a400001394, 0x14440000143c000013e4000013d4, 0x1474000014640000145c00001454, 0x1584000015640000154c0000147c, 0x177c0000176c000017640000158c, 0x19a40000199c0000199400001874, 0x1cc400001cbc00001cb4000019b4, 0x1ddc00001dd400001dcc00001ccc]
private def c_0_0 : List Nat := [0xa061e87e205724594a4795248956499597088e25962279662896a298aa5b40a2b9722c1e658000931dd59b5c009fe8749526b56d60019c6741ab540087e20b500042104146d300243b46d20021e406d1, 0x87e208845155d30b5c6a0c0285bc2f1fd2f169494b04d0f9324a59e67c6632173588790f8009fe88a2680a061e87e201cc6a6799f322588845188a2489e288a6d75b02f1fd294bc5a1a8009fe88a2680, 0x9a2695bc0055d300e0c80027fa228987a80a0682a0e84a1686b5a1f8805b0fa4591e48926238964b89e4c8a24e1a8668a502960c70615746c8e0f80014c6655c660024f4606a0021e9fe80a045ba2289, 0x8f23e9ce769de799ea7b9f27d8fe7e96d0c0e431645910027e0600f6465b001098fe5a0010740c5096400140774464f0022208d25498248900049d2809222002d1b4c284483e144383216d16c3099e6a, 0x8fc394fd4013a540027fa215391652416589521e87e20a265591e569225788e2592e279322893a291a9028a8188ad1b4822c1e62c0027f499256799f06a3f00191a45910027f406318ca338d2368e23a, 0x64411669980c5910019b66431644009aed19ce889d1685fa8a416318ca8b8ce8c8d28d8da8e8e28f8f2908fa5a6452549a3f092d50e6544fd401944e4b1071417e0027f4062c409254982444c5a1412f, 0x9500f66d9a0ca540026b416d1092599584e5013e645910013d4fd91958008f26b416d14292708ed38fa5403d9b6683295400661990ca54001404f84d8f8009ad05b450949526092596453f5004e8f000, 0x21e9126b9fed30c0280e16d954000fa54950009110587a5294c5b19157950009ae6c6466db46735fa759de6e9be709e2719ca3c0026bb45058f2556452808ed39513d4fc4d644009ae556450b4a23c, 0x91a6c6466d5fa5432256251452f6575289309d038882302c1449589048bd0026b8f17e9b1919b6d19164691e4892a4c9346a18c5a55981210be5999b6648195c00669982f4bd002555bd089502844a56, 0x3d254982441c3709c834440f002d1916579624623c5a558830026b9b1919b4235be5695e5896c0f66d9a20c0f0026b9b1919b6565be5895d986648396c005996423a58001675948e95c009aed18f245, 0x25859b000609572026b0009309c774be5c0023f8f02396c009fd2849d9e67c1a8f00003e856440003e835f80003c2f2f4009ac0f03c009b2d15f9919b63c9164691e4892a4c9346a2f6579608e23d1b, 0xf200800014e62011620001446447a3f0766f0000f9ae6b002d1142594be2216a6e495260926e0026e2b190638089b8006358f0226e0000f9b26d0021e87e208865c4445a1412f0be6b2514544810, 0xb445a6218f62000495260911e41ed10763f18d56169886358f2ae70321099bc00b445a91a459b850495260905c2b190638ab9ae6f620804c2709c5096200003c309c400479300744d8fcc88f93f13a70, 0xb450914480514781e91f424004952609107b451e9be6b58c0b18e3fb55884e80a64272424394fd4013909002d163e72424394e9401393a0005bb50bd8858925272516720000f9c27200030051049c000, 0x1905360a298a8828ad418b62e8bd7f0616218c374a62a0017a5ee6f9c800599671ee6f0025d47c7a448538a5026200003e579608f911054611f44c8e1e85346d62514829c192544654e800495260911c, 0x4ea579608fb46459182345d8816c6457a2a608182199645c00579620622a0021e976d48864591a5e97e23896278a08e622721e9120fa2a6200087ad48865d2391b95e5823e4591a5e97e23896278a05b, 0x88e2589a2c0f97056865060c750d494991f55c811682406a705b595259850bc8541d3a0000f95e5823e444142f510270dd3a45d2046d162387e15d5e515120408653196195170000f911050dc2f51027, 0x911204165294e1e87e2088e2589a278a13a4a4528ac5b19866002444161e94a5350d499c05a18d6c55885159508ac0087a29408185e0630dd294a4005f17d9bc7b5908e91119285204165294e1e87e20, 0x2180003e4441654548304222444d189c1965441d149635996723c860000f911050bd4409c3745e221f925498241f80095e5823e44b450508d8857a2a198181f99644886191971f8005f17d1ed649bca1, 0x4800538306699820529001500c19b664814600059964239605683845c005916523c860000f911050dc2f510271fa545483042224218230411b4594c64852065645956323c7e002444611f2192046c79, 0x5841c0480019ca05e97b1ed3a0017c5f47b19c00911054651706c13000125996723c120000f21a444162442030950124696109013465144608419d940480003c86911050c08f2151945d186541219d29, 0x9113123d350dd62021254982402000060085797f20808000736095715c514b90659967912454c48f919070dd565885a44c180215e5fc8204c0003e441f9038910595256421120e0305481258c134e91a, 0x15c5141953572454c64787e20a0a89922839268488e25a1627a1a288a502062870200016c5e4e28104c000205b1798f642469993899cac916684ee690de6a559811fc080018255c1315c514b90659967, 0x9324d1a88e06c281e904518530480091224b45121917906e6f48d770701b001225d41b06c0004a579608f9107e40e24b4505620674e93244864020295e97b1ec13000084b008000730227fa028804d57, 0xfa80a061e31d274a0249b2458b11b91c65921109264b97a4c9824e9846a9887998e6599013001274a02440505430394f53e1390740c5004c00912d19164691e484147e40e2404a579608f4bc1392893, 0x4164591a80a0a83a1285a1ad68b2479224992e4c9386a0f9124101b0c0525482f4b02e5f17d524a106c009c8a05f17d9bc1b002444161e9165294e479224992e4c9386a46c134807947c130027f8f013, 0x55d4561496070009110587a5294ca01e5454496659c1423d070bd51169582540b615572081b0000f912d19164641412a003ea0a83a1285a1ad68b01306e2408d038fc2f19552546700480003c12912d1, 0x49824b45074710991505918bd91c5a6064818e490f81c479880b80003e44892d1916460485a91e484142f60437a0249a0a4ba0e4ca124ea146aa1ad68b01308e3f47c1d1941b5f17d199439be579c081, 0x9205a0c1170685356d610e03800037b4450416459185a91e480c1175916615918044854a5811a0530005023c5595d67596544a4112118118e495a15b0c0695403000243910500dc0095e5823c2f00125, 0x9150591a4716a48178304b5665900a23a5445c1a60155044854a5811a030002d140d07142459185a178554f12a16c5e00133599642385e00037b4450416540e12b4d05615c000ded1141059524591a47, 0x4452414079474300012549824b442e1402f915059503815e464113091c5a0700b9213b0c10d19c94924636058c075791a161069755807c0b8001f485159421a00047c295f17d0ac670002441d03b4450, 0x4445018d56170ac4a990638512ad301700003e3a1a8005ed7d0a4690013f5004e19c008c6320c000b52215be2493e592f4275116c18e800fa81a097ea1191a1ad696cc79b42e471210c027001274a024, 0x1e83a191735282a0e8009ad792507a0000e08c10025285fc195dc3d069631e5751e4005e5771f01a580790005016863558730000f0380e002d2b4e6609e240c2598cc6713a344f5368d6371a6390b46a, 0x1390a4f52a4cc0396c39b55284982300c005140e09e249644e4f50a19c801cd4a0b47944c691dc3a24d1c0f56a0d00302d164745200c0003a245618900c14458030003a1dc935583a002d11cd11892d3, 0x941e1590d000b4ad300e6609e240c2598cc6713a344f6358dc698e42d1a91118d790d0790a4030017c5f5202841d5e07900173065254992109034000031445b4c003002d3514800393009e2496467, 0x1800b4ad317003966240380d01c06628030000699806002d2b4c030b5115100d890030000f0340d002d21385cb4c501687355a7f96c3d09d9d19d3d0e42d0005c00c2d0d17b5f4a000c001dc930d034, 0x4d4b02a0d14651242170524d42a0000f1fc5c0000f0f43d0003d8e83d0023d8ec3d0002d0619f6783b0b4006719d0ec2d0013d4fc4d0a000495260900e002309765503400892309767f038170a16d, 0x9e22038280b44e0a8670211202000b4a6e09c308ce341926b0205b1363796a390f4080005c2817c5f42b19c005e97b0ac5c002d20180d9b8270c2338d00e8d6368e03d1aa5a9004d9042a448640202a, 0x1445bb5c0d002d200c0709d3e500692857c5e82902000b4806b4e669fc0705e6b01c00b48038fad409e2199a7f0365c1cc0644406002d200c089644e0a2d409cbd886669fe5c1cd4400c00b48030180d, 0x149165441401000514804484e0f02c4d12b51d715a4540a43357574075164740444d4c04004002d29ac5b01ad301e241cd119640309d3e0e8340383c0b17505c005152a4ac804cd341500e0025c8c2d1, 0x2d201c270c2338d006b4e2400c048d5370211114063558ac1758d63d2b2ac649ac04002d201ad301e249640309d3e500734440893c3a0d00d05d450392b2003c0b0044d16951c190e4540cd134715f, 0x960830bc634bc3e9241c4e9120380000c120340000c04414080000601003920060000701ad291c0600006b4a4601c0000c04914060000391004002d200c06b4c0709d404f90b0125b0e6d549d2508c03, 0xb46459181216a4792105a0249a0a83a1285a1ad604c238fd1f4341d1943906d3b1980b95d5702c0003c130a80003e630a00003e6009c0000c080525405c0000c08038140024487a4591a479201216a57, 0x49925048530e2570740004c185581b00007036d2168180000b036d218c130000601ed2020030100d05e80926829797e09e849859198a860a2d69922c0a80b0b912062655c0a002c0003e448901c41c86, 0x50570b8000a8044a02d0002a011270b00009c030a02a000129102e08c280001d0510809c0006c1405c030741d000129101d09c2349d280e01d00012910270e1194505509c0004a444551a1582700244, 0xa83d0f84d0104e138004805c0a44e0002a0c0344384d000300101d0d05e0f80009c180c0340e83c0f400435390243c0000b020143203a00033020bd0d00004c186043300027012240c0000b02d0341b, 0x340415009018005598108c090425049d3962e5106439505790a4685841a5d1601f0090005305d4515000138070e89414c0006c0321851000061380b9340600006b4807930060004e02c06928060002e, 0xa669b17400a629aa705c002b8ae85b0021a86cff15c008721d3fc56002927cebb08c27002acadeb908c000a80400d1b064000182a0f44d0c01004000491210a410000060b44d0e8271443414c1404c18, 0x1904121dac10400b28d319000a61d309cf8780f4aec2316c571588c128fe175e97544ca746439065130003e8ee81465001eb7b1f819064000ce179fe804df19000802023785e001001308d6c44c0005c, 0x3f6a2a8c77000691a8fc1cc001a46a1244900217860fd1a800856163f469000300d02c0b43e0ba11849d508448b146619c00b084c0784268c66002c23504c00027a61d33e1e03d05615cfe1288c132ca, 0x1f400064511343d0501d1e47a3788810dae1ec008060235c7a002007fcd71e4003d05615ce91e000a4abd7cebc08c770004d0f451064140745c1a46a12473a788ba7c7711cf2229b011c0085213a82a1, 0xd030105d319c471dcf878078852131202119ac53d057158fe1f87f7b1f83287e001e93c1d5846123cc7f0001d144191343d0504174c6711c773e1e03d057158feab07d76205328f97e07e000e4341e1, 0x4140e91e48924c8250121686355a541547c51c4a0002e0f82d0b0340c0191443d1341d0504174c6711c773e1e03d05615c781288c3fa1484c2112066b147b7b47e10400074510644d0f4140b83e0b42c, 0x7b1f83287e000f9369f81f000785f83287b0021484cf31e000846123cc6800023aecd519c670029239ced7dc670004a050550b42c5816106866000100341b0cc68154000404e00c4a12800912d191646, 0x1c49e20e922109f1c9bb2140003cbb2100003cb920c00104681e0e93c87b329d479cda1585c2029da5cfa208001fe93a548000292a52961fc00104681e0e93caac78056a4a931f695816971f05ca74fa, 0x791e7190820007f77acab2c7f001de7d2cab34cb1fc00b480d0404e0cc411e0681ece91f882215fd1b09921c8aa487f866974007e000330404eb480d2109f1c9b72280003caf21c000cc1013ad203456, 0xb29dc764fc23c00150070e80b1988d290c072c8e0000f2c08d000f53d85ca748c0000f2e87e002ac1ec7ea60272147d1ec003e4ee814850007bab0411a0783c87e1fc8215e921f6053e87ca745c1f800, 0x198070e833036d213810104671a0783caaca48e11f8c52a6053d48c2388f1b09921c8a78071279b622800104671a0783ca0511c8fab0957c8e023c0010468791fbb3893b4095000d61720fa74db24c00, 0x25a05369f21b09921db71ec0002c6601c3a04c18340a5305d4310a874096000f8a4ac0b04950007b2284119c681e0f2ab04723ddd814d023c001729d3f0f685e1886a1b3dc8f00057158e9238001500b, 0xf2dc870000f2c87c002d20341013833104671edd11dc681e0f2ab2051f0f53688e7808427c7238df21b09921db71b000b480d0404e0cc4119c681e0f2ab2beafc7b2288e7808f1dc952109f1c8e3, 0x385f829042078001500b1988d301ca108001980b01c3a1502d0b02e0f8340c07b104671a0783c9d1ab06c1f0a53048a750647b9ed07842239e23a61c8742212da40780002c66150070e8c421ca87348a, 0x7808d002ca32c8a002017fc6c3ce12850d61ec00846133586c002c57b467001e17e0647b4427fe0137864002c2b0cccb10420029209c77004010005402c6601c3a106ac19c7b744771b0e41f0a53041e, 0x9c0009e983e4ee7509900244b44129164616a479224918d811bc93271ba2540003cb624c0003cb323c0007841190671087b7fe012288d23c27216bb3905b19000a607b7fe017549323c00106923b4e7, 0x26063515811b48f6d08a0000f2b86d00244b44129164616a479224918d811b465269b81940003cb119400b480d0cc03138101901e1047b7fe01a60271b88f26ced2348a378957a6bb7e1d91945b264d0, 0x43a4a9324d0243c1f485829e1310a3090bf7380900244b44121b925498249164691e481686b2282948124924942609b18d456046d23db409000912d10486b1b925498249164691e481692147c9b92494, 0x208e9799fa338d67f40e024007fe0037c0e002d203433040031386601c3a1901e106981b88f26ebb2545b1947d0260a2a009002444140e958284a012b46459185a91e4892463320949501c5588651624, 0x28cbf1b5c91940003cbc0f00009c42105e7759e53b0280000db484e0403310409234781a08009c42b16cc070ef7addf2109f1c8e920871278836ec1c00297779f4b2acd32c1c0001e104091a078239e7, 0xa02710ac51903c338651c4827f0e907000036d2138100cc841c49e20c721c4000404eb480d27c726ec72000411e0687a5fe3bc65000540e80702c667e1fd0f0aa31865759e53b03c0003a01c6602c54, 0x780102441070ed7805615cfe070000b42c0f82e0d03007801024411a0781ec8e10ac5790fe8721d7e82212cd603a0007c446981c00027078410248d1a0780700e37cd6808090001c10409234681e0f2, 0x234681e07b3c842b142278c09790ec758090003a01c6602c54078410708d1ec4219c01024a93147e28cbf1b5c8024001041c234681e0f22001e00409232053842208800ab0fea5ce23bdef7d8d608800, 0x10ac6158001cc4b12c0012ea412c000241e80ccf1a20412c00072c510800026d20343c104001306bb15ed0f000078090cc270a00003cad09c000780913810260220001c19c1e000091301c000410781c, 0xa4877172a5a9a031cea733ea881068a76a93eaaa1feab1940007042104100a03313822b480d02456079d412c57749d63d8f586a1b3ae12aec2316df933ec737204258d87c8640006f24c9c6d4570001c, 0x1e6c71ac670001e0245633ec8aceb4b26b539ab68186b1ac003f8ea750f58721d3ac6b0001e024cf75e06344670001e024783c48e7dcc93607b19400264f919464001d412c64784993e46512c000241e, 0x138330a010104090785612dd675057191e13d467176bba742316cf633df981096b1cdc361f208c00104100a03313822b480d070090785675064784f57a85712dd61dc65810cfab2adabaafac2b1ac867, 0x12c0007809324d81ec560001e3287b178dd12c000241c1081e751d612c23a605c80c73a74cf3f20485e183cdd7158fa785ea3d8f13ede33b0f77ddf533423000420707f7a29719480158000700db4822, 0x49526080200004235ad07c6cf3485d00200808d6158001ec0e158df1b2020380001c3a2a05c1700002c66150283108771c5c0001e02423a605c80cd0826051a29d3f2178604b7c8c9038561ec6c37e02, 0x1e024cf83a0d3981f0000702c66036d20884e0cc280404100c3d134170e82a0241e0b42c018040b83e0d03008cbf28c4b15c5c84205090d01a078ab07b0385607c44175f03960e83420119a503800, 0x6b4240000e84a143c823000540383a01c6602c1e0a2ac0045ba62bb2140f298c23a1e128cbf718010000f2d00f0003a01c6602c090782328cbf038cf07c20396051729880c0e0001e024cf82e0c39820, 0x741400424810571a86922c4781c491cc89115af050001e87936c430000e1a0783c82400009078cf004240c0010000e846133c8300001e024191444d0f414074cf004230801f11489ab07a1e48810cde, 0x394140000e15033b480d0404e088410a0010529803c578106e26db400400036d20884e0cc28040410780903801090230c20415c691a843325f2052087c4d905000104100a03313822b480d144191343d, 0x7801340450002403e031100008041040280cc4e08ad2034570900007c14810200000f0901f0000db4822138330a01010414a600f15e0403c001500eb480d0404e088410a00f1b89b6d00f0000107c20, 0x90201a45d0000107c14820010005c004e50040011c1407e07170000902003c4711c00110070043a2945b00044150011f057000441980b004c11580003c300c0001181c115da12c00090201cc4600044, 0x9c0012c203f42700244b44129164616a479224918d811303cb15ed09c986d0120003008c2e0f848120000c02d0b023084210000f08c23000240803d1344919400174511781922c64000240806a17800, 0x19828158570780b0204611441074200345305c231542e0f8270b44a0880611c42120211705112c2c1945b190126cca7630c36f9bf0d5a91c1470ad48165550ec15551a868875015aa0f00009c45119db, 0x11c061383e020330804b08c1714c100b8660040e034571581d19441114461101e024030483c100266a5bf1c0c351c2b27548704602e1760090f708520c54d04800040091380307c140d03a0601303801, 0x1542d0b01251c2b5203c73090165545541a0f00005c530380119823060131543a0b8080f84e0b42c018191443d135470ad4830c606316a5d9552ac320080a43d83148315343c0004d0f4510642210828, 0x371402f9150595038919bc4c0940bc000804b03453118451046507417078081101f050181203416c230c0551282e0f8120f0741c1486a4406cc91161555503b0f0000f82e14c171585716c3008c4a, 0x5c94b0a45244029000220700d14c20040461141d05c65084410a01e0204412c1f050181203416c230b42c1543c0487406c705209d6a5a06f440031b35a491069550300013ad206c2d0b00d0bdda1c01b, 0x610110440005c531542e0b42c0e81804c3d134080f84e06451019470ad6a55432028292ad8b60c390c576534021490f0a40005c530f82e1542c0b41804c3d134191442a5540a51c2b5a832631860e481, 0x17c11000930d9c0044000300e150012d40c0005305c2e0f84a0c05615c5b03866060130e82d1442a00419190650844812c2c0480c51c290ed5402890730c3630ab044766ada10140c001105ac522054b, 0x3801198191781404c1f060060c056088441385c1441e02c0809c2d16c64120650844b0b0290ed5451c9d04593534c31486273d0f241c570c261d435055aa6880501400516716f02525da912493045b9, 0x12c200cc0c0f44d0f8010383a0181307c14060480d05b174441380815c5651c290ac9d0ec115500a014be2e16e61c022aca743d8b6cc61099c0008000404108046114570f44d14c170ced20f82e1280c, 0x485b0d0480601407db305400044440201e100120001005c1d19441114466a411000020344b08070040000144b040202740600002118201141c1042206c05000100bad202c1714c451181e1044a0b42c, 0x1519801038c30380006c130618c0540006815034232440d0000205c535200d000020347400800068555541a000060b02d0681a00006128330b42c0301b5a5542f80a61c06000150e80e004a706c00, 0xfc080005e1743008c4303800028330804b2e00d0000a06c0c6180a0001a0b02d0280a0000d0140e1749201400054130618b0380003447038150884202dc4034000440802c1e0d40b000151343d0e415, 0xccbe014000142112065041a001000014040846400c0f091a700c000142c0184b058050000502c0d01c2871c050000801c1e038a201c00020340485b06009051b20200003809078c9024000440e0201e, 0x3010010081913c01000050080c53c020000a]
private def chunks_0 : List Nat := c_0_0
private theorem chk_0 : checkSymLeaf 946323 636064 autsM_0 autsA_0 autsB_0 specs_0 [] 10 10 1023 63 498 70 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 636064 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,6,5]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 241568) = true := by decide
private def ptags_1 : List Nat := [0x5e4710005a471000564710005e2710, 0x5a2810005a8710005e671000566710, 0x566810005e4810005a481000564810, 0x564910005a881000568810005e6810, 0x56691000526910005e4910005a4910, 0x569310005a891000568910005e6910, 0x5a461800564618005e2618005a2618, 0x5e66180056661800526618005e4618, 0x564818005e2818005a2818005a8618, 0x5e681800526818005e4818005a4818, 0x564918005e2918005a2918005a8818, 0x5e691800566918005e4918005a4918, 0x5e2520005a252000569318005a8918, 0x566520005e4520005a452000564520, 0x5a2720005a852000568520005e6520, 0x5e4720005a472000564720005e2720, 0x5e2920005a2920005e672000566720, 0x566920005e4920005a492000564920, 0x569320005a892000568920005e6920, 0x5a462800564628005e2628005a2628, 0x5e66280056662800526628005e4628, 0x5e2828005a2828005a862800568628, 0x526828005e4828005a482800564828, 0x569328005a8828005e682800566828, 0x5a473000564730005e2730005a2730, 0x5a8730005e673000566730005e4730, 0x569348005693400056933800569330, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010994620109146201, 0xa44620109c46201094462010b946201, 0x91882010bd862010b5462010ac46201, 0xbd882010b4c82010b9882010b188201, 0xac4a2010a44a20109c4a2010944a201, 0xbd0a2010b4ca2010a48a20109c8a201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xbd0c2010b4cc2010ac4c2010a44c201, 0xa4a220109ca22010bd8c2010bd4c201, 0xbd483010bd0830109c883010bdaa201, 0xa1ca301099ca301091ca3010bd88301, 0xbd0a30109c8a3010b9ca3010b1ca301, 0x9c4e3010944e3010bd8a3010bd4a301, 0xb4ce30109c8e3010ac4e3010a44e301, 0x9ca23010bd8e3010bd4e3010bd0e301, 0x9a0c4010920c4010bdaa3010a4a2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd8c4010bd4c4010bd0c4010b4cc401, 0xbd904010bd104010b4d040109c90401, 0xaa4e5010924e50108a4e5010bdaa401, 0xb4ce5010ac4e5010ba4e5010b24e501, 0x9c525010bd8e5010bd4e5010bd0e501, 0xbd525010bd125010b4d25010ac52501, 0xbdaa5010a4a250109ca25010bd92501, 0xa25060109a506010925060108a50601, 0x94506010ba506010b2506010aa50601, 0xb5506010bd1060109c906010ac50601, 0x9c52601094526010bd906010bd50601, 0xbd126010b4d260109c926010ac52601, 0x9ca26010bd926010bd526010b552601, 0x925070108a507010bdaa6010a4a2601, 0xb2507010aa507010a25070109a50701, 0x9c9070109c50701094507010ba50701, 0xb5507010bd107010b4d07010a490701, 0x9c52701094527010bd907010bd50701, 0xbd527010b55270109c927010ac52701, 0xbdaa7010a4a270109ca27010bd92701, 0x9c928010ac5280109c5280109452801, 0x9ca28010bd528010b5528010b4d2801, 0xa4a290109ca29010bdaa8010a4a2801, 0x240000000c000000040bdaa901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xc4000000bc000000a400000094, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x55400000334000001d4000001c4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x7940000078400000774000005fc, 0x894000007bc000007ac000007a4, 0x8c4000008b4000008a40000089c, 0x9140000090c000008ec000008dc, 0x9a4000009940000092c0000091c, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xe7c00000e6c00000e6400000e5c, 0xefc00000ef4]
private def c_1_0 : List Nat := [0x1f80ce481109a15aa0100e8c07638060e000bb810ce9f300e0a86f46062f00032bb2848f10010e77700196103f0199103330050a2c920125d30188b000c6ec769a62c008b4ccda6d, 0x4f950a4d44616831123d88ce000653f4b77b000fa66c4bc916f400a13b1dad634a4812ddbc82ce626118816179001a5bafd895dcce9f2a149a8d32bde401421f4cddaec34a4af108, 0xa10f8e09747a60ca18842487e645ba041e077905c26e734ad494c41a8e9144a005092e7547a293e1b0c2491400328755c9f000fa8533763b4d29238312f4456b025bb7bbb810ce73, 0x6928000ec769a4d2008b12881081fd0a90709980dd8ed39204426856a80a45645860f94911bf5ea0923b5914004ba60307000129823fa1420caec76a3cd2925b025ac102340c9400, 0x2a145a547455116aae0d87d604a0007440b05a8028d454500194a22794c3a20519280116a112881081fa292469999912e985ba041e077905c26e750329444f0e9d42e00368d0a851, 0xa22a8f832582b9d2e70a2b8006d218b4631457000db1632c20c942a1929247001a0479369ad1c668a3c5116aa22a14516183e2443ca35710c5a318a12800e9670515c0036d0a864a, 0x19a28f14412ac5601e57000040979a7c006d0bc58cb08321295cf21e204066e0da7c940036d0a87369ad1d15445506d62b0193c8006da12422d43491c03003408f26d35a38cd1478, 0x36928d21759a02849204b75d9168bc6233359b0f210fc338f444acbbccc006d251a42eb34050924096ead93e1076bb22ce0052055d353a4d8443c50c20b43dbcde16c0036d0a8747, 0x6ead952e33908666228bbf225183402c4719422b66a3d9b05c007458896245805898f3330000c14fc71800dab62505d014234a49669f0838dda43999d066c51e1a15203109e15200, 0xa10713c51283509e926cb7444b1108a522d80b0580017a1128389e28941a88e2782d24d9780415200a13b4d22149365ba106b30c17332d88cf24a001b685160b92900b3769a52409, 0x582f42548713c51283511c4f2ca49e010093962a2a5888452316c2a40142769a4429204b59b8223a2c4f857168398af9342a4014254c482ced3488524d96e84044d6998580017, 0x3a93ca2506a05800810bd082ca918bb4d29204b59661072ab4551523849081600085627c16839e8f9342b400160bd08389e28941a88e2796524f008049cb15152c4423148b601c31, 0x1839d4000a48895200369e4e651500d1a4b91ca800017a152124315ba10367da48890800a12482f484f1449e886a168af11a48a56284000713c512813da831005090216479c03892, 0x50070629e28b60f2e3a488d531260025e01008b962a4418800394258ad4429048861c6005b3c0160905449b0000804425155b0028484380582f485b829e01008c5424a00eaa560b5, 0x421e4e6541a348e83754acd405b0b002843134a491eed760582f48102116ea025025acdc5688d08008930012d65984022478aa80000a54b5820b0088ba2a84001b42c17a15210870, 0x2c1e440265830001420ba3cd2926c2b4e8ec6b37020112c454f22e102c180007650a9031a4a1047193c9cca8d21b96d66ad001b63084001b62e31001b42f42a405862ec479a524d8, 0xb1c82315500756a9e582c520300c35dce9113941f2a1341a000163905e84ec479a524d86028014d608045cb15221cc402b172c140003691088000bd091e6949361d8ad3a30012dd, 0x6c28290f0080462a6818d2509198dcd63ae38fc81ce1d15a79cacd279a00079399448e9e90b9c006d9b38c00170b1ca84706c1d0d0c034000f2731a300006d1a0d001423805de010, 0x588ca300036d122e0036a29140050058e417a11c1b06804829ceb78b9e5645161a78201b6c9a00017a10753c51283509ed96e88d6ab0480a028d78b800120a8939c00170b1ca8470, 0x4895c0a00005e85480dac838685030ca24f529a0014238520202d8ab6824a9601d140000e06cee7d27aa586da169a00017a150c2ca03424a301b0eac82c004f13cee88a3a2a2eb0, 0x1e8f4006d1e0f000160b9a140e074b0ca250531a00142491c020e521c54244439ba4001734282849238059c01072ba486e0001b486430030de05104a99c05a7000284923807140f0, 0xa439e24ae2d1d0f0a9340002c17a150cd09e289e49718279c1a8a07804024d025800120b2d4494000511e53d42a4249d2707802417122d29952b1538a4783d5fb1496438a12c006d, 0x50a86928c2b4004b0b509d88f348812468083948715170ad606800508d29225bb0408f768582ed6619a016ad132c0d0000b05e844b763b51e69493a5acc33402cb679258001342, 0x1e3518a4f21b955c00368cc6600a11c29031a488d09199ab8c78bf02b81b30f278ad9abf0002418f87000189032790dcabf001a02e4b0ea78a2b5100c5568433c658c2b72b349eae, 0xb80285480b85896680ea78a2ad382b9e0095fb509ed96eb816aa7480f028c58990c2c000488dcf123c2a5c00019968e912a488d7e003405c961d4f1442d42380415c905f9d14e33, 0x7ebecd4bf0005c2ce3aecaa6a4b275a4d0ae5a86abc795159cca04b2a00803f4e86444b73280066431fb147e009349d6a0036da15c0036ca0d00036ca496000b49669530d138c4a2, 0x5fb80ce4e2dcd5cf1271a4cb5383c4e4322a40b147867001b66e93003c186163ca89b0a03129a0c1933819266700058e8a72718944e0000583474582c54e4e101898c308135c5027, 0xa0ad0006d9e1fc00a03f82c4cbf39b01a4392a17968540002c4c795f800121073c4a1e25090b8fe7f001c186f033a80ce005002cb67913280000973c484a5a3c2800070780258616, 0x33842b8162a2d1c0e9313da0d07aa4a8d44b809a1d8b5ad556b302ac55ca80036d5a040036d6dd800513185ce90005a6a7471868c4a2700002c4e9ab8d27389cce8ff3d9f94680b3, 0x485944c60d04960201835c50e789238b4200041a0e6a83802655c0b2d1c103312898c1a5aac16268100c096d79589e5b1197cc262b4003daa95d53d56bd027655eb558acc0c0070, 0x5999c013f4295000170b1c0405471caa6a4b271a16a1a3ca8808200005ce02001058c508018f0c2812a0002c7033840a89e5a025e707310809c5b9a9d21e930d04a70739c9104000, 0x87add02a201a60f40f03ba43afb6b09a300026985970f00058c4200b869444e9aa2127389cce8ff3d2a144cf0f0c9855e51002056ee759a00150f000d46ec173800784362bd06c5a, 0x289d09d0f101f502b78c32e10570ec441e5f3e3246429352b03a000b194c5188405ca2742743d6e816328814983d03dd21d1289900fb1f1a982ac220c2261d00058ca620b944e84e, 0x1d197082b96a220f2f9f19232149a95829000742e163141aa95d955a496ae342d43555af30205670355eca97ac572b2ecad18800170b194c4513a1383a331e32c3a000b194c417, 0xb380c4a2100696a6825caa1e3c40adc0e0a782d1d2070005dc06210059441a5a9a0972a1e43d6e810ea60f40f03be5f626038002ee00e8802ca2658689a333ea056e2961a79d220, 0x238740007772f1d64423ce5aab31106d641d0001e32348d2e238587b478340003844e83441360247d8a8b02e00b1020100003cd2c4342c2e02c000b05c0e4e9a9d1c651038003a17, 0xe80014f00885c621d424220a1a838b82535579cd26a9224e291390d0000ef018a1035350eb8c5cdb7588cc349a40740031424d5c6931e4e03a61a446e92a98ea75651f164822b21, 0x780443a291a161701d0001de13571a4e70208abac2061492b4d2290001d3cf00920888479cacd5a1072b349e200001d3cf0844158b070915d05352211d26b39c14272ee5693c20cd, 0x9c081b61a1108ce4af1e0740163b2d92cc0f1e10e0a1a00204e4190780014f008820341db1bda211107938682943b14be080001d70822f034247682bac4e6158d909c0003820340a, 0x1a2e1040b2c3c1ed1088848bc0d0d1ed1628138cd36c141930a20003a78101d2d969eab83c11069753a5d8441d0001c10f00e8d170822c049ed108886960b11387400079a9d1c693, 0x713d624fe5c18489488dcee951d3fd323f3ea6c80a94e1bd3e4350102b4121d00058101d28cd4e8e30d088e4781e2bc46f51730de05a040000f650d59888b84102c24f00d0000e16, 0xe88e6ae304349a65e303e1101066b10c43c5f10472c1208015ef41518800070b1d03a239ab8c105b05b0da4d3410e4bc605f220781057bd19a2a2f8000e169ab8d27383a0c50808, 0x30d22374a8ec7e40299dd30ff4d9f53a814fa0d4242ad10041d4cd2788000169ab8c78f03a19453211b9a8e2290001d049d090aa2a71000405845389a80011151c8ca002fbc02c74, 0xb2d9ac7649ab8d27389d1fe7a540d021e8fe0896de01a0005a6ae349ce0e8080e88cbef0208815ef4310b6733b3fcfa814159ab420cd7293c3a0003bc02d3571a4e707418a1078b7, 0x16a743a00b086acb6318d92cc84afc6abb1c8f068006db006800070b020343428ae1045805d8decf08844422f46d138c217b202000080b4d4e8e30ed8ec81a1e1856e1a00058e81d, 0x4bae1044e2d836204e0001d70239c880c4af1113800704923c9e410001c2c083825c68b8411601b102db0d3c260d1f4582485bcdb3070d8751f0e100955e290001c78bc308800043, 0x9cce8887f6dcf4a8372dacc52ee7593cc643444201e700193800640c94142290001c2c08380a66a7442a21c641270dd004f7718432505082000070b020528538220833571a4e7074, 0x202c349a9d1c6314213a911b8b5263b088f8f240376934d0a393000d06886220430100a19122e62905000161a4d5c63c1bc86446e9180e4881320dc00071a05a6ae349ce0e808, 0x401d41a581f4418226198fd5ec5850b427141c8000f08412e016b36b0f824c182918720003a0970201e4591ec105acdac45094106e0003a09701671cd4b01a5a9a0972a47b701618, 0x25960d01a5a8e400071c85104b80405a111631bb9763e1f82c044e6934d10601f8002c582686a21115097838a35889c9c00429b89a1c508fc00070a20970080b0606f081ca5d3085, 0x1c28b81c96c10161fc222c637714052a13a070b0b15844222271f8000e390a2e01016323b9784f318f18ef295160961a342d47e000385170080b0e47e64772f0c63c7938e5535, 0x12a853a331f800080d4b8f8001647a006818384d50a8849b9e70679c8e400080b0d07b35718d00007042e1b6341e91184140001c2c080a2e0725b1f86166d61bc207cc11b1198a08, 0x410202c0438060727442a20824f14bb83000038606882040580897030507c581fbdcc83c5e0e40007040d104040b0611e39100fc3000038502c081a2087c044b819f4580d440f426, 0x9058e8886c040f115668a87e000385a6ae349ce0303441051dcbc1c82de0127590e733b3fcf8a84f66a202039001c10a88278e400070c0d10414040592e8503034b6f8148000e34, 0x410502c5e06a187600038e42c740c0d10414059393cd269870bc60880fc46564eae876390001c68820c05016f0090e42d35719d0a03f27ba8209210065424e0001c68820c05016f0, 0x40000e181a20828163a0a41639782cc243b1fa79a4d3351822acd231945200038a472344105016b30c3c02c74043e220de0308d0c4e440fc2036669c47e000394c6abb270000e34, 0x5885d163360a0c98080001c2c290a16034181a209869e041781a893b02c2e2888a2c4e334db05064c040000e184f30c2c290a160343441022202605a5ce0063ebc4482c0ac56161d, 0xb0f066c5458442c000382178c14e8e838d4251342c0004299a22d0a00011530a288f201008000f6ab1494462b6d85000070b05068820c0a4b01a0416de110889781a973b0a04e9b, 0x780482cb1538c87aa53ea706a1059ba89e16000200ef03d8a144745a9a096970b0f60f2a55240581f7505800287805066162badd3a1c16ace2a6a0b00010f0143da226b13a91365c, 0x59ab4484f7714032a61380010076a220a0335e090000822b046c466887c00e39ac660618000200ed08aba8224f599a48c0f0780010a26308c5776ba85c0008038352e0b3d8a1443e, 0xf800db6e0c0000e0806a5c16160b8f9e0180903c206a162ccee4f77070a07e688442c000401c2c31420352e0bae3c024c607840303d0f89d662812268ec4f1c2ec300003821e01f, 0x4048091351054607b1b0001029220d024ff898f42aa23d8c06800040a488973d05626e91e81a0c34000208975b5db2db761e862de1fb88a52e1589ba48e6e14800257214800db70, 0x4136c891489924f2303784d189436014aa5970814000846b113ea002aac0a000401d04444ba60e08d4a93d00478a44c2638000200e165c36c88291a0d92e7a0ac4dd23d034002c00, 0x3821b6820291c12b3220e49e8d6a04018cd85c48ae39000207512049651a0900020145a470e8000803a09b6443cc522649360c0de0578358724f31b100a0003b852a0c1c8001007, 0x200e164136c88380291c12b31c8ecd7111f3507e5071014000846b502057668fc0007041e49e5d771d8a03047338223e0001c10db4111c12b322386244f46b5020cd8595c7600, 0x5cbc8cc51000209cd44734482111dbc0760003a3d66d6349a9d44e0001c10823c91071751c9d160bf17425e0d61d95c7c4a000cd6e501f00010076a2389e0377284383b005d84639, 0x5f4561a48150000ebc7590ca6008c8cc9a575b9480008533445416000200e163ca080a28253187ae39a9443423028001007411298c3d71cd4f2b5582a0d0262112e544e1d94066ee, 0x780010211e3e844a62b084000760a7444be2626d7421108000e08008aad76cb6862de1fb8b187adb05812e57307dd02027078001001630c508050b14a6ae31e94ca0674eb04442a, 0x71a5c7a062988032fa509681e000382002c66d8141f63b286a2164b34d4161671a5cb43d033e8400f000200e0163014556bb60f41e974c1c00cf109b3dd11410bb978eb2a9184880, 0xb5db2da18b787ee37223acc443f27bb92a5008285ca6111000022b1cdd44200038040a0f14ae02e194b82c24047803c0015033c432000382002056db181e231cd8c3510bad926a0b, 0x5506000010401c1e7941061b6c6118f434e39a83c0001038201e823c814883810daeea09b65dada18b787ee37223af566491138a1a5008a383000008200e0f3c884700941112eb76, 0x9909c000104016200f3a089a8571f0880008038043ec62093c08ea493c02022000200e016336c1e745a9a096053ca08a23d950604c3b88138ae3e0f80002745a9a0972a53ac62c32, 0x120a840a67d0943e00038cc9abc1500002704790448240001c02080fb19b60f3a2d4d04b02ca84e0b4b9c082063eb41e2a81789c0001079d16a6825caa592e02c425f30988891e4e, 0x3b184e3d0f894446959b5976ea2287c0008008143f106309c7a0f3a2d4d04b1508256d468a865b2f9814c8731608d5661c3d4c84a000380410c6138f43edb079d00a0b4b9e80c26, 0x87c1e05110f488a21211c5cbd599e960b1248c9aef13e841ca4f333104800008203e222201618f06b4522c6c653949e240001c02080f83c0a821204a18f00a810f6a2180880008, 0x95cb44a3d2228a5f0a248c0deb00a89870090a8000e08008903e0f3a01570821508016cb4b8644a0003820021f079d16a6825816202495cb65e44410a840cb0ca5c2404780900008, 0xa8940ab84102c0a000087c880f028d06c05000040e081ea883e440a8901e05048e89426182c626d7868443c96473b4a00500004e07a479f5241b1280010011207c1e745a9a09605, 0x200a0700825b6c6058f408f083a789cf275248200f0000488291a0d812000083ce8b53412c3e05954b25c09223be5e05000040e0f3a2d4d04b02ca84ab84108816090001c1e24, 0x970541e790dc5880b3793b92a640607e605798a86641c0600220dd889ac3e0000bf03e28061ec18005ebe8841f000140207a1b8e6b474545e0ec34f2a84c4e0d8b1d41b003565e15, 0xa8853cb08b060603d89c208e0359a58c815000200a0110afd3cb0588c065133e8413e15000041143630f5c735a3a2a2e0c5fac0300c000041007630f5c735a1d1d15175a9a0972c, 0x51ac2956ca58f5a6ca3007c000503820887961c4e2916248c0d86f72b102694461542a000281c100f3c83088151730e27148b124606c37b9588134a230aa0c000200a07079e41844, 0x50280007060f6106101a581e000c5b01c00038040a08a403cf20c6d912d6d50a8b93d160f8c1c80ea55b2963d6634cc0ca06000020758860641e1e9f528df7e8381c0000814116b, 0x4a230140207c0404000401d1a952a8280001028208975b58253c0a51ac0636cbb2107a0f01235326001b4d96520180002080281d3c093c912d6308991c1c0f012652a110198de8b3, 0xae80c342304d781400188590852048000a0142ad44a689512c0600008200e0c0136d8c3d71d765535259a16a31af06908232905804000281c1044049e4062e61c4e2849181b0de13, 0x69d50a981885c34840c81846527882428138a024000203a0818000101d700a000040a080125d307505110183d74c4e281301000020a225ac0403b6030000503820020242b6d8c3d, 0x2830060862a85960461a785a0b0000c0b3f04800060c0502c0c000480c0600010940c031000c000a010040a0c042141225153512e0d4c32c320678b202660678180005008301497, 0xa498008234430d3c1d0804a2a0f000041a0b3a038660b0001c04050303006015e30d3c1227070e4b6089f62a2c07000060c0245a100d0002402021002c553549ce2733a9e9fc1200, 0x1b9901a0003814060c0081814020482c78bca430d3c0e095249c230e2741a00028300c0300d201ac34f04aa44ea882c6349a5212320fa7d329d4d05800140102808060c3a349a617, 0x20153c050002c180309030000402b0c160004028060c008181a09038118c17092d5ac6825ca81716323c9dc040003403350680012e306800120b0682400020083006071e2f01a04, 0x78040401000080e055e07006020003010020680c160a048113a720d84454d1018001c0606014024e008001c02068a81c0007034660f00020180305815a211169e01c00]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 946323 241568 autsM_0 autsA_0 autsB_1 specs_1 [] 9 9 511 63 382 37 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 241568 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_0 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1284016) = true := by decide
private def ptags_2 : List Nat := [0x5e47100056471000524710005e2710, 0x5e6710005a67100056671000526710, 0x56481000524810005e2810005a2810, 0x5a68100056681000526810005e4810, 0x5e2910005a2910005ec810005e6810, 0x526910005e49100056491000524910, 0x5ed110005e6910005a691000566910, 0x5a2618005ed3100056931000569210, 0x5e46180056461800524618005e2618, 0x5e6618005a66180056661800526618, 0x5e481800524818005e2818005a2818, 0x5e6818005a68180056681800526818, 0x56491800524918005e2918005a2918, 0x5a69180056691800526918005e4918, 0x56931800569218005ed118005e6918, 0x524520005e2520005a2520005ed318, 0x5a2720005e6520005e452000564520, 0x5e2920005a2920005e4720005e2720, 0x5ed12000568920005e492000524920, 0x5e2628005a26280056932000569220, 0x526628005e46280056462800524628, 0x568628005e6628005a662800566628, 0x56482800524828005e2828005a2828, 0x568828005e6828005a6828005e4828, 0x56932800569228005ed128005ec828, 0x524730005e2730005a2730005ed328, 0x56673000526730005e473000564730, 0x569230005ed130005e6730005a6730, 0x569338005ed138005ed33000569330, 0x5ed148005ed340005ed140005ed338, 0x8906201005ed3480056934800569248, 0xb9062010b1062010a90620109106201, 0xa146201099462010914620108946201, 0x94462010b9462010b1462010a946201, 0xb4862010ac462010a44620109c46201, 0x9188201089882010b5462010b506201, 0xb1882010a9882010a18820109988201, 0xbd082010b5082010b4882010b988201, 0x9c4a2010944a2010bd482010b548201, 0xb50a2010b48a2010ac4a2010a44a201, 0x944c2010bd4a2010b54a2010bd0a201, 0xb48c2010ac4c2010a44c20109c4c201, 0xbd4c2010b54c2010bd0c2010b50c201, 0xbd083010b5083010b48830109ca2201, 0x99ca301091ca3010bd483010b548301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd4a3010bd0a3010b50a3010b48a301, 0xb50e3010b48e30109c8e3010944e301, 0x9ca23010bd4e3010b54e3010bd0e301, 0xaa0c4010a20c40109a0c4010920c401, 0xbd0c4010b48c4010ba0c4010b20c401, 0xbd104010b5104010b4904010bd4c401, 0xa24e50109a4e5010924e5010bd50401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xb54e5010bd0e5010b50e5010b48e501, 0x9c925010ac525010a4525010bd4e501, 0xbd525010b5525010bd125010b492501, 0x9a506010925060108a5060109ca2501, 0xba506010b2506010aa506010a250601, 0xac506010a45060109c5060109450601, 0x94526010bd506010b49060109c90601, 0x9c926010ac526010a45260109c52601, 0xb5526010bd126010b5126010b492601, 0x925070108a5070109ca26010bd52601, 0xb2507010aa507010a25070109a50701, 0x9c9070109c50701094507010ba50701, 0x9c927010bd507010bd107010b490701, 0xbd527010b5527010bd127010b492701, 0xa45280109c528010945280109ca2701, 0xbd128010b49280109c928010ac52801, 0x9ca290109ca28010bd528010b552801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x9c00000094000000840000006c, 0x12400000114000000c4000000b4, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1d4000001cc000001b4000001a4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x774000005e4000005d4000005bc, 0x9a4000009940000089c00000894, 0x9e4000009cc000009b4000009ac, 0xa4400000a2c00000a1c000009fc, 0xadc00000ac400000ab400000a54, 0xbcc00000bc400000bb400000aec, 0xc1400000c0400000bec00000bd4, 0xcf400000cec00000ce400000cd4, 0xd2c00000d1400000d0c00000cfc, 0xd8400000d7c00000d6400000d44, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xe7c00000e7400000e6c00000e64, 0xf1c00000f0c00000efc00000ef4, 0xf8400000f6400000f4c00000f34, 0xfbc00000fac00000fa400000f9c]
private def c_2_0 : List Nat := [0x2937801710ae1400f538bdf08796f144a8e56f000f27a8e1e40169523d0f2167b29ce384005a5eafe52e10e0f753865ea00b4a95eaf65306308008e9f30600389c1fd82004b25b81, 0x9f60c543a65133131c3dbe8cc4f5be280035252bb1200c3beccf880035e0a5ac3800b43f65618006728085713e001989e205bcf401839dcfa7adf005a640de7b298f3857bb7d36a4, 0xc5926e2adc607d524f102df1600088203101c600120c506e2c00804a8871400b4e0eeb76b55ae7edf9f61b118a5c21ce645651da087b8e05d5a11044071000b4daad775bb4fdbf88, 0xb9802d2ad0f0610b1c119f492c7073a2026c42802d3838f47dbd88baddad56b9fb7e7d86c5b5d718d152b520ca2547036185562c0171c285f14aa1f8850f8d004fb067322e2994cc, 0x33969948500149aa69b4daad775bb60e3d1f6f4fdbf2191c964cad42a4ae67d5f1240d1cc79ec36e351988fa00c761f1408c78007e456be38007d5f124811c420d97c0093dd09373, 0x5a6d56bbaddb071e8fb7a7edf90c8e4b263ee35052756a4ae64934c70f61b87b855473310857049005a6d56bc1c7a3ede9fb7eeb76291f6e3854285f14aa1f8850e7d0063b0ee4, 0xbb60e3d1f6f4fdbf2191c964c7d24e3b0f8a33b29982a3f209660424800472759134fc003eda6d56bbaddb071e8fb7a7edf90c8e4b26c6ab50423939243c183f4709a331a9296049, 0x410027b839f619283e221310d8a650a474b83f0101b093f0015aa84f878a2a03f002d36ab5e0e3d1f6f4fdbf3d9f620f38b24bf71aad3e87d52ab0f12400aa56078fa00b4daad775, 0x8fb7a7edf9ecfaeb763f2ad581f56dc42f87761cc087606c24fc0024da6d56bc1c7a3ede9fb7e7b75bb4fb0c7e412b43f8a439331c3ac4c70327b7e1f801710b3f42f8a439307589, 0xf22cfc00984ce624a005a70775b547a3f6bbb37a7edf9e924fc7042ab550900fe2b1c4a8e3e4f649004fb0d71416290e4cc70eb12850005f0eec39810ec0d84a080169b55af071e, 0x7c9c048de7d378001b0c2a9bc0043a007ebe00586c0a9005a7075f40cb25b5d974d65e4a7a9f8e2f753e110aadb8858fc00b48643d1c45058448842802d2f6531e5ef85442915a23, 0x9188ca4bc91801faab0cc8c016924a07067e54d8ac121c7254ce506bc840169c192502be441f95362b00d5bd1c879ee42003313dad0f00470f6f9b4ab510de122b1f87d42b78007b, 0xc72b6421f44582592d974bc95356b99c10ec08c06362c9193d3f27484c4b0e48a970b0003c865f6e251160b0007eb343241514c400bc7e9e5f6e228c9c0023292f178004a2a07c9f, 0x3f581032c96cba5e4a9aaa6c48856c84b01b8e44c6a1148328ce505c160003f22ae12000b4ab6421fc1924fd6040cb25b2e9792a6a5828189d89f2e8463658005a70649409f95362, 0x2c002d249b860edf6ab5db2dd6d24802d38324a06592d3f4b9536097d8895639ad926d37b2d9ace58b8dca7168ba4871d275f254586782924000d024164e000b8d57d21005a70649, 0x5a34db0f738899eca6458603aad38801b26ec21e4d4f671360a2d800364f2f671151b2007bb90aad90061cb462762ddac7e7f1b8aed93f00168d31c364006a29b64fc00b4dd6ec49, 0x99802d383bab4db12c96cba5f35c396894f538a548b329a4c40176153600169c1bb0fd1e8f88640d3005a7072c96cba5e7e7fcc265359a1f80105761cccee67a9f8e27e005a4dcd9, 0xc39da624a02424e7329a4fc0169c1dd5ccffbbdf2f778bd5e67c00698b2d38399b99ff1bc7044ee95121bde533005a7077569b62592d974be6b872d4c494080fbd5b2b41e9fd0c3e, 0x69b62592d974be66889c2f5cd37254d97a00b4dd5a6d899a230e769883409095e9cd7a00b4dd5a6d8164cd12ad184fe3700c3cc409330034c5980b4e0eead8964b65d2fbfdf67d35, 0x2e40511235a09da6003fa187c5c005a706bd5f5d5ccffaeddabea9b1d92cb66b3b4d5a1f08c6db09f2e96cb6002e1e5c5142d96c00e48a970b800278f928d800036d0d3005a70775, 0x2dab510355f2e0221b04404e200b49610249c185e42be620f4509526624b6003f1249200b4e0d7abe2dcd70e762d127032e97929ea716cb4c1a04849ce65342480306be5687c2208, 0x9b4de7d7d24dfa71213f002d25840927067638c70fcbd06af8722c621c40076389fa39692c204938356a20362c5f2f401692c204931c8b9ecfc00b4e0cb081c0cba5f35253d4b449, 0x3d86e383548328a0675c12401692c1f910ff7320493835f0d638de3dc3cf600b49610249c19c4fc885eaf86a2c891c40169389f95a5840924221b89af40169c19610381974bdcc4a, 0x9a929ea712dbd0e0235322c3a7b005a7065840e065d2f24cd494ad44290e27011a99161e38802d3832c207032e979266a4a522b5eea73ca15ec71001c6d2584092706e67f9f95a88, 0x3896de879380994c8b0e9240071b4e0cb081c0cba5e499a929eaf7539e43af645094f200b4e0cb081c0cba5e499a929ea712dbd0f6f7539e43af645088f600b4e0cb081c0cba5e49, 0x95a2c46d534accb0a37206cb60095a04f853c316000fec105430e81703a06ef34b48a44a25000924a3c392345a25001c7192c92800583d9258849005a7065840e065d2f24cd494f5, 0x63bbc2a4b2d9a5a50c290154611044281c000e9a404715a948c8e03480146dd021c4012b409f0b43f6896c012bc12983a8b7f08d88a540929d20e773a0b652599a405036a1809400, 0x4ad027c908561cfb370b8012b4589912813e0b8c43f5107d2a575a1b00edc03802568b13225027c5187d443e4a159686c043745c0095e094c1d45bf94a23620f09437740b81ce9, 0x5331044fe1da25027c031ad6c0e19b9c18f0133cc1a2c5f0380049391b9f3873c09800d4810acc0e7750581c0095e094c1d458384cc44488c76072aad00ab5318b9c0e70c02dd207, 0x409f188227f0396854134842c337eb88ae0e0012656075387514a662089fc0e5a15112e7063a8330c131c8aef9509e24e260001e56a7063c03a813e619e6a106898012b03a9c3a8a, 0x258ac7e5a680b800a16d810560028acdc003322d84c009581d4e1d452981c257f0894a3c07bb9d03613145666801c096c6007802568a11350d0b32c285c41b130025607538754c8a, 0x3b1c0f00124900e004ac0ea70ea294c0e128f1fca51103dd4f00c8584c2e59c32005803284100d8581c012b03a9c3aa64503878257f0894a0f750642c26740b5e0c8409f0d0d4, 0x48c6e124e169119e2d004ad143c459f10381974bc0f305091c2c177eb5cce47004acf881c0cba5e0798400180d7999db70b6bae0e8398611c00493c0dc003e220b9ac33001248e2e, 0x849105a00110f1882b001c2567c40e065d2f03cc1142262094788b169a006d4158d8a0621fba1b4ca181cd862500312568a3e207032e9781e60b323940c43f2c33540956507c1a12, 0x908d1fa2f004ac4a1d458ad6a683824cf881c0cba5e07983105abb1eafc88af571345a00958943a8b15ad4d0b3621c1267c40e065d2f03cc0a0621f96158ba650f41ab08d9345ece, 0x258ac012b3e207032e9781e607012875162b5a9a05a2f120d958890faae1e377ebb0680d80094003d1217174ac278f99212653b01c36004acf881c0cba5e07982f97690283281b00, 0x1ce1c6000653b01c3e004ad027c5f2a84834000940f2b409f0563b458745a1f5f2a8482b00361402d00096567c40e065d2f03cc108b50e8091623498bc487d0faae1e37c73edfacc, 0x3e0ad12340ea2c463b5a8d8042f15802562b44894f881c0cba5e07980cd1492168ec6830482c89a471f03424ce1a000a0675c11c012b3e207032e9781e60241f034611b414022c04, 0xb9d21825004ad14921e1356234004acf881c0cba5e07980cd7c9023b307c0d17a285a3c092c99c4d17802567c40af80f81974be60471f0343a8b1e2d405000a85df62f0001e5681, 0x3cc066c41eab84a1d458f15e4d2024d66b9380089e62601cdae371cbe8d21515802567c40e065d2f03cc0662515b105e3d570d03a8b1e2d574af011889ab35fa4ce6526ba8dba39, 0x128cd143c45ac856b38014504928d934eece178000604618ac00c412cacf881c0cba5e07980cc7aae15a28683c3814516b35c80c9e62611cdae371cbf04c1613002567c40e065d2f, 0x4acf881c0cba5e079803d2abe128904c0012cacf881c0cba5e07983104cbe238f81a2f0ea2c7834010118225002ce00510a85df634004acf881132f80f81974be60471f03520c4, 0x40af85e8a1da2c562f004acf8815f0103a0245b04762f004acf881c0cba5e079803c66be4a9bca0676b8dc4ccb7cc85883d17875169a1e1355e26004acf8815f0f514981e135622f, 0x120f85834802046004448463716c386c4a00128be567c120f85881c0cba5e07984871c9518209131b088d0012b3e207032e9781e60335f11c7c0d17c01051b3bb26126617802567c, 0x38b0de3e06a07032e97cc21e373313d6e251c0f44ef8741de120401228788b158ac00020ac38040013096567c40e065d2f03cc01e334a32424ca2819dae370bbe45800128be567c, 0x2b2705800248c45600a4d223a66104116e2e2b1fd381f13000e41703c763d1f9061d044f1001222b736894012b3e207032e9781e6026128b0de3e068adce894104636070009a567c, 0x399d62234004763d1f2fa72405a9ed56a554180c40049a98c0001717844ee832fb5c0909399d6222f0005c0f1b789d84b49a4098587336ad210024ea98a82f00476082e159fd6e1f, 0xa44217eb79297a4ce5944aa52250005c14ec379c9fc0a00096ac0a050002e078e8bc631b789d84e25a489859481a1b489083f8083e9d53270a8250001c227718b5c0834848c40004, 0x476ad57ac564cf5c134f2b73b13800935a130009350128002e0a790941400129dced1b128000f1d7641408341299e8f069e0a676b72c89400c58ec7a3f44903f9db22a49b85324, 0x37be46e2e15c14fec91a09cce095bcf0b33b048000f1d0b8281b2776416a2251382c182c33d3e8f3ca453a774aa6d305e0a00126962f005114ca7c10b000160646818000a82e300b, 0x1e3b1e8fc82889c528283aa74f15418009d2754c54050000f1d8f47c14e7068f8134490515fd22a4d18e524a43e64a37170ae4d2782b2da434952fe5328048000f1d0539c1a3e, 0x3747a3f20051781708058020a345b81e3a3e020be3d1f90510fe1f4e294ac0a3732417082f0d800078ec7a3f20a2025a50d298b8567f5f87c489c52af014a70e8bc011d170acfe25, 0x3d128b46828d0162915c10160003c747d05020d05f4404afd6e361741016a50f8e03aa74708c1600a22991a221c0000f1d1f0923d1f90510e40b7294d78a77e05816008281e3a3e, 0xa24763d1f905269145a3024fe86224121a76020f9705332b940a00248c8060003d128b46059d81b17823ac683102c20042c0185a200200510daa5028b02c0688014001502c380a00, 0x4f2c53b03000935e0280012078ed128b460607c4a020185c0a298245c680606ae0a63e010000f1d8f47e40e50607e8949a40d0887f158e804b80b995c2060001c181f128082e03, 0x6f9101704a08568616178f842675c058000d3b1de362f0000812078e8e840eb4a0a6ad5d02aa40c336f91016d6a085686165c09c7c0d3bc6c58003094c7c1600126841500126800b, 0xbcf1ae319dc6cb4090001c04161b0d03e1c04c747d051085d705029a71c265048003e1c8ec11ac121f08458b828195383600474ce279e166762c0000812078e8b0b87f434ea9348, 0x10246e2b1284c08121f414682c5b8080007048943e1315c745c3701324de3e068c63616020d212040035f0f494e520ca665b85800490984c000203c742c1c1b0d0120d17bae2e66, 0x7d6082c00350917e1300094341074404dc12000080f1dc511679529d8c17d5410d547c7607800080203e290145155181a000101e3a0e01a0012000101e3b3aa251f140f020000f1d, 0x6b9d8ee3f8dd24bb48a1b7c2a0ba083c000203c763d1f07c828a0ca4d1a90293b114e63e402dc24137f1b850165a17818000101e3b1e8fc82934822a001872370a202b40507430a7, 0x3b029ca422eb38120003c74130506930080ba2d18ecc96b8fc04432fb18e40a0eab13c550500008078e825af05068fe93486f9301e0ba085686422eb3816000203004078ee281d05, 0x14a3070bc0f29c08001d04c080003c74040404830144539e290095820e85c1364bf8e4020001004078ec7a3f3ca94ec61205f55043551f0a81400048100f1d82b5c1a4c1f82e8b46, 0x33d1e618356cf2772f97607141f042a2226a02000054447a915a049001d10090f22d4e230200005444429114a611024011e8f81c0002a22b5488f40ced36279e14ce6044387c4b04, 0x4f98c82a04c8781600012b408950432823010d87f0625054ed373c39c11ac6105b90c69d7163014000126d5a193d279c463058004a5c6c081aceb399da0e0a0051c020100008086f, 0xa448292040000808ca4a80706ad0507e8a09038968d203b4ee093c398040002522b510090f22d4e230480004044ae0d5a1f0520702d89727e5f3019a5816a20f0b52e40050000496, 0x261c0800248100800240c828800200002049cd1c8a0100010038307116615c9e4ec7f2fadcb84d81acd5c1087108a9d804000080383229315a1f0425a2246040000344478248a07, 0x2005000ca28268c031541418000581004014aa03146f40a20a0246b8dc6af906000020802008144c07415ae3f4d908ba9667040ed1b058000802568280004c1820000195ce67556, 0x194c1c1b0787830a77de080e0004008080903c8136a453274a20f0003014080102c080d048968b4603c8136a40194d947675c102301741b41c00060283e0d0000570d70180c000b, 0x220cdac813080c1200038081a0804810de94540cca68101808000a0602402040681e0ad70897637873b2044b0475998020002008100d03a6d3ed80480010020602808a40481e409b, 0x240603000240981048001202044b8120001024112f048000207980240002024ec04000082278020002c0e04008dc04ca04c3ccc816b410066100800160d0401004ca008dd28eb, 0x401025740200048040a010000410a9008000204040180200018080e08c300800030101ca007]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 946323 1284016 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 314 37 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1284016 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 784032) = true := by decide
private def ptags_3 : List Nat := [0x5a671000526710005e471000564710, 0x5ea710005aa71000568710005e6710, 0x526810005e481000564810005e2810, 0x5ea810005aa81000568810005e6810, 0x526910005e491000564910005e2910, 0x5ea91000568910005e6910005a6910, 0x5a2618005ab410005a9310005eb210, 0x526618005e461800564618005e2618, 0x5e2818005ea61800568618005e6618, 0x5ea818005e681800526818005e4818, 0x5e491800564918005e2918005a2918, 0x568918005e6918005a691800526918, 0x5ab418005a9318005eb218005ea918, 0x5e452000564520005e2520005a2520, 0x5aa52000568520005e652000526520, 0x564720005e2720005a2720005ea520, 0x5e2920005a2920005e6720005e4720, 0x5a692000526920005e492000564920, 0x5eb220005aa92000568920005e6920, 0x564628005e2628005ab420005a9320, 0x568628005e662800526628005e4628, 0x564828005e2828005a2828005ea628, 0x5e6828005a682800526828005e4828, 0x5a9328005eb228005ea828005aa828, 0x564730005e2730005a2730005ab428, 0x5e6730005a673000526730005e4730, 0x5eb230005ea730005aa73000568730, 0x5a9338005eb238005ab430005a9330, 0x5ab440005a9340005eb240005ab438, 0x8906201005ab448005a9348005eb248, 0xb9062010a9062010990620109106201, 0xa946201099462010914620108946201, 0xbd862010ac46201094462010b946201, 0xb1882010a9882010918820108988201, 0xbd082010b4882010ac482010b988201, 0xac4a2010a44a2010944a2010bd88201, 0x944c2010bd8a2010bd0a2010b48a201, 0xbd8c2010bd0c2010b48c2010ac4c201, 0xac483010ace22010a4a220109ca2201, 0xbd083010acc83010b48830109c88301, 0xa9ca301099ca301091ca3010bd88301, 0xbd0a3010acca3010b48a3010b9ca301, 0x9c8e3010ac4e3010944e3010bd8a301, 0xbd0e3010acce3010b48e3010a48e301, 0xace23010a4a230109ca23010bd8e301, 0xb20c4010aa0c40109a0c4010920c401, 0xbd0c4010accc4010b48c4010ba0c401, 0xa49040109c904010ac504010bd8c401, 0xace24010bd904010bd104010acd0401, 0xaa4e50109a4e5010924e50108a4e501, 0xb48e50109c8e5010ba4e5010b24e501, 0xac52501094525010bd0e5010acce501, 0xacd25010b4925010a49250109c92501, 0xa4a250109ca25010bd925010bd12501, 0xaa5060109a50601092506010ace2501, 0xb49060109c906010ac506010ba50601, 0x9c926010ac52601094526010acd0601, 0xbd126010acd26010b4926010a492601, 0xace26010a4a260109ca26010bd92601, 0xaa5070109a507010925070108a50701, 0xac50701094507010ba507010b250701, 0xbd107010acd07010b49070109c90701, 0xb4927010a49270109c9270109452701, 0x9ca27010bd927010bd127010acd2701, 0x9c928010ac528010ace27010a4a2701, 0xa4a280109ca28010bd128010acd2801, 0xace29010a4a290109ca29010ace2801, 0x34000000240000000c00000004, 0x840000006c0000005c00000044, 0xc4000000bc000000a400000094, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x55400000334000001d4000001c4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x674000005e4000005dc000005d4, 0x6c4000006bc0000069c00000684, 0x7ac000007940000078400000774, 0x8a40000089c00000894000007bc, 0x90c000008ec000008dc000008c4, 0x9ac000009a40000099400000914, 0xac400000abc00000ab400000aa4, 0xbc400000bb400000aec00000adc, 0xdd400000cdc00000cd400000bcc, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef4]
private def c_3_0 : List Nat := [0x3e2243f6600590550d8754d9f0fa9440481d5cd940119aa0aac800b0d8ac600869e2c400a357ec16100466513904ae49e1d31a96c000a7c6412243e02401279451aa8361f911955f, 0x128602d13ad0555316800f8a0068b4fe2d000c460a018000b8a46c8c4ae7ca7834309b530002354088008a4c18a906f64b2ad1062f0c34512216db904f66598cd4c3c2db0c7800, 0x523649eeb4a99844b053001a2db29a9800f0229305b092bca0fa243e061209b1b8591d04058b40045261714c3768b5caf4fa90b616d230b4c96303e2841a2e3f8b40027188a96830, 0xaa0a85a00533b274856f14c42d75a4f6773c9d0003a4f3ea98004c5c914f81808a6c2ca669344a6e4363b09ed84816876c22d0006e5152241c84f75a54cc225834800db5314c6e51, 0x44a994ea700425bc5c1395446a753800ae243ece8005a3e224ca687518c3b1e3c1f6351b8ec72320001015325a003c0983c3e060229b028b54a2d003c0982d5c96862a41b9567519, 0x3ea867600261005ad39cd1812dd7918da600200b5e0452646594f2539f1bc0d8495cfaa12c8de08900ca6806147f34c00d767b60c0d3258a542a10026d32196f00275092e09cfe0d, 0x32b6928ea7582cda7c730f14e213bb5546529d801bc0d068009840815808ab99d98cca94753ac046d3e398787725c1986736180098b9815808af21e1f14ade0b31ca6e436145d84f, 0x4836402534737cb2d3002dcc87c5388cf6014ca69281a0ea3526783e8d51a007b834f8891388d5ec30010098f069bde056061834f8891e29e76ca1e00080f069bdd864c815808a63, 0x682c32df4817daed81c949793b002dd866f3234d12de06bbe12c10b328af3b05865be902fb5db039292f1a6004d23834142ca59d0df36cec00b761990de8d6f035df090b328ae55, 0x69c656e640e235bc0d84ac4ae554836402534737cb21c002dd4aca11858f7050c2c400b744b781ac10e295941682860627b0e001120d84b78aea73eced34940d258d41c588700089, 0x5a0bc42db86800d8f053954f8a406c24ae8d483645612299f9be5958800fb0d94caa69359b4ae588d9c4de5d3098ac51d3346800b2516d2c4008d47250a28d0002c32da4a9b11a00, 0x2baf97c001d17182d3002dda7190e3c1628906c25833b2bcf1205f6bb6072545e07000de0c06534030bbfa780052b2862183dcec00f0362c54aca119d61a27182d1c41d588021224, 0x220a8f06400270464917b10f4440b42cec147325cdc9f000f038415f29594464e0c4649f248bd88b222092061c004161427152c93e004fc28882a4e270004917a7d3e001c34dae36, 0x7c53c00c43e154d85363b51b3199e13cf6eb11199613d00154d8a611a51487b00b10001c1e105e44632294709f320013e49620d888cf4f80214d1220e9889f002dd3831781913f0a, 0xa7801bcb736169e4a59d858461d781ed680110a09c82ca7800de5a31c08b4005bae4d8c43e53de46f2d00a049431b1000b75cb10f8de2a9b02d3d723a9b6750993de09a481bc0c0c, 0xb01046c4465070003c5b870c8b9363129e7c119eeca1d3c1f6351b5a470431d8f18de42f720b0ea82780043800119b128ea7580442a45795232666759400b73653d28020ca94f623, 0x321316e1c1c2f98ca223374aa6b7829056780013038641c2f98cf223190015f262dc38a56511938311908de03c220a8f0640042a1649179d9587a7e058086a4c0f0001c93ca28d54, 0x311bb5f5ba28249a0d05dd06e4c0340a087ba28015f3da28563f952aa014a94816974c40d34494e45002beb7361ade0be091ed368a118fd030002b1000994d250c7008080d7c00, 0x7710d36f07a1dce60d5c204e6001389448b25c001bb06361cdcab8371cc006b34b75360d01a5d3600afd887f01802dd888a781a5360501a5d14004db780c974d802be8a4da64248a, 0xb000d86872058009b08b782c11001f1122f1508d689b0042aa8f93c224d8637122800de0b1e00146b01cc001c2657cc878b10fce644233e4c800afd887f002130602705ba29f2fc, 0x759b8cce67d9dcee0036046a8e23c298f8b8002dc2ca5b226c227885be51276363f1cce23126c00a5b22de142a452e5120d9dc1536003608dc8b410a28008a08be82cb944825bc05, 0x82a6d70004dae5120906a6c0075861ac0ca5160a966b21989c4cae7c1c53600359b0ea556a170a6ea27ca120a63e378269a03031f006002dd8cee4d97cb2b9362e1f4e429b51b24f, 0x66b9400c46fbc962b1003780adf001b0d6f265024aaa73e03612574836432534737cb2c4002dcee755c046a903b11e0f889160bcd8b2870761f3e4a4428145a0d1285433b800eaf0, 0x742f08e09003a57a4861800eeb736311867c11a90aaca55aac00f4343a8c61d55aac01005798c42ea7a0016e77621b0e6b18030de4be31865d4eb3d88c44e554154a6cd61800a454, 0x6f0700aca2b82520194d238b2ee7a91407057f05056000e1900a37633608a3b6e2f0a809001cceeab5ca24120d6f425df0502b2a78573da40bec6510ac0a005bae5120906b05866e, 0xd051d0476e1b8d2224b2b43c1e00190e6895c835de786f071ea0b4d051d0f702915f67134bf1c24b36af48e0032224e6b9068700a2b3c4148a31633b94a591d800c88939ae41b09, 0xf024567877c148b3c632006e0900078c88939ae41b096f0700adf7bbbdea083c02d00094d0dcae1a0a32d22d530024006439825200900190e6896f2e41a1c1db7deeef7a9e0169a, 0x32014e61e791e05b0522cf18c374820062a527945d69534889601e00424121c32014e61e652c4aedc469143c000e1900a733c4148b3c633b86e5940294621e00070c80539ae5120d, 0x32014e61e06bc8f02b633e86e2d1dcf1208018a949e5175a54d22258078010a6e350d8e429a95142a1d80038640291570dc15800c8730e4243cef7a9e194f22b82cb28e0f000121c, 0x3608c22b4870761ee2880b1a0a21b8b400643e0700a4518b19683715202164a0ba308e00791903c7c048700a2b633ea1437168a8768a18ad042e1725996633132b9f07116800121c, 0x7218c3b665505800dc781ac3c0004870c80539878f82d53b28222b634286e3b188c21a1100190e61e3e0b54eca048bc8edc1184569031204400640f1f0121c029cec4f2168bc8edc, 0x1114d503000070c805048443c45399f02c2b16858002d763a8d82d001a042fa5628c3e53759b4a4e66a9d85a00b118c3b1e3ec6a371d8e0ac00643e0700a09088788a470b0845eec, 0x57870005529b3438009ca14f8811b0fcfb48a3858013920994f89401044001c321cc0a09088788ac61b859bcdf803e8c678168c12a080cbdd340d060520c09001b188ea75a919ae5, 0x18c57490b0002263a358a552927a04b4df8004400099c8442cdf0e078d8784a82030fd0880272de6f870d89508020329a074182e147e87801396faf9d4eb0ca54d6e50e2a04420, 0x369485a6f012bd24234a82836da7024c245d640440016101a042a315baca46d9ca50a685560c968af871ae1e9588020148f7ab80365b498b4001610084d0650fab05600763a8d820, 0x3bdaa456b2a45c3451a80a4395b0b80061303348a0004a90f65e1bb5522611b800e6b9449c81a101441d06241d802be3fb10c00100811bc5a00048442d39101a042a3298ad28eb, 0x8826c4df449307f2a80ca4e03640905ba72143cdec7b07959260f001108cf9208005c4139c646e00088245a3039ae5123b3903420de83bbdea7837809341a0a3a06e2e2b979202e, 0xe8aa1f0b883412017052685c00390a1dc2c1709164211789db62800586a10713ad03b5117002c20f04b29e410449f14d3a144f8413f10ad02200b09c8bc0d0841d2057080006e2e, 0x88084d8d0563acaa54333388a00b0d8cea2c3ec6964825546c422f93470410c8ec7e4b219211400c6771605c2e005845c37108bdc88a0fb9d0431052005c005a2c864370058ec30e, 0x75999602211002c2de07824329a01839f00300584220f048a05c2c3a916a0471bacc422f250cdb6fd57098e0f814000ea2117b9db69b250003b5123802c62c3a9161c1d1543c40e3, 0x529f0f0228743c8b3827ca6692a9acae6d2c9bcba61312514c0c8e998a000db2897dc8756439c0c060035db25f25000411029b5db25f22802c20907a94207d27880a6c701a55066c, 0x2f17120f55b048a667642600e0400586c6282603c12ca529108c9c20c2d8cee1742864313b160922f643f0f4ac1e0f808e3441880800b083c12285ca247610528a00163b08441e28, 0x58e1f0e0380012015ca2420010013070012327c0200b1d846c386b8e9b08e0203c12f208178b8905b004a4c87425c2e010058ec20f048a008381b3191cd86b918c03a79330e410, 0x16440440711002c2113c005a21529881cea6278604487508a00055360a05c85713a9d6533739886880a9fdbc2f3e054004f53239207c0c8b800d17214c5000b0a9840451081c6e12, 0x780406363eca6684a03caa6a3a299166cb69c1726ef22200400010900cf8030058422010203c12103c088be0629b1db2d40193cea95404f446406900c0161089e0022809a38fc4f, 0xa5d4c3b55a554a7d10abd02b141acd0ab543add10086c71a54eb0bae05d341100585294502002c761078054aca2211aab5d85c28922f1b9eaad57af052b09aacd72b55b01802c363, 0x58ec2220483c02a5018ec223710880fb1a8dc723b1e8fc85942f6d9d458e7412cc47261320c150892c905000b083c02ca528446e2f86428ea220058ec209078054a031db285407, 0x6db904e1f598cc4c9e611389abb04802c761221e0f82a1b8bc0600b1d84120f00b294a031d844fb1a1bc6c422f8e081b71d8f47e422214391141f73a09663193099060a844964801, 0x823bce40b6fc254a592ba381e00b1d84887d8d46e391d049f0300a5c83608ef3937e12a52b824016100d8c14204a9b1d66d732e8860a0013e3ca5318280161008c46e830c2251421, 0x584223b5ca260a0d088006e8a10b9c2200b1d8488091501cf81807ae4231027a94c6df168240163b0804f80f5cca654115298dbe957d1b0048608802c2902a97d0ea108802c20d, 0x1910120a1501cf80f5c84430a52514c0ce70a81801616fbf5f46f0c002c31027a94c6df168440001b1d84fb1a8dc723a113e3781eb9050650c9a0d22c6a4348b24a23e528b5be0a, 0x19c71129e8e8848635103263c3e018000361b1818ea03221f1bc1343268348b2182414a56f8b5dec71f3c5925b0180014515c8280161068420a0a00006c36345a39223504802c761, 0xb1d840675021f1023694b15a12b2fcb25b2f9823a6732020000361019d6195d178b13a372481ebc890ecfa20e3a01b28204a151286040058c036122018062a1b8b0fb1a412ce3613, 0x7021bef702002c203021e2190a3a80c0163b080ebb550242a1606178dead57af562b35aadd71329a0a0100163b0c2ebb553e2046c7d62b3eaf5e2fd6120d0ac85eb49aadd700c00, 0x7b9d01400b0835be0205bd40c00b080c08060682e0f3a6537c04f502000076102065e4dd0b37c40951088cd6af030000203b0b78f2864d0c83e1a6ea2c1a255fc1c9a249d30106ca, 0x783dc2e0c830180163b080406df168fc08de06bbc0c864d068288b04828e4597bb54de0802939400e54b58684b40370a0050058ec23530a401c00b18045a3e77afdea48269bde2c0, 0x1d8402040129494f206840320b482d57e5f1d3607205709b0a8bc02800a6525e0140003b0811be2d02b74c6060c8092a1c360080001b080dbe2d02b74c6046f219346c32a543c08, 0x420a4d4ff030021307390140002449f024040000c080252bc80a0200584200d02c240a00b08040763013c808a56f15cfb2903caa572c029e535150d45117131f3fc872d88c480a00, 0x8c45a2e08000100481020000803650180004030100003b1d846d29950fc0cf203002c601b080806041b4a6543f250e8fa5c02afd6d3a39164a6d36c0f4a4907425c2e1b68321b898, 0x6e80c000a010188402000240c2d05000040618024000701224040003020082b0b3aa2021038dc0e00b180ac20403004fb2903ca87e89158588eea88baea02134449471329451b115, 0x768040009b0d280800018106e030001406041380c0001018140a0001022c74d010000208a7008000200d8c100401d8412248d0de36278e2fe3a258f48105269148e4b24008000e03, 0x201810034c008000209]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 946323 784032 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 278 39 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 784032 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 1544096) = true := by decide
private def ptags_4 : List Nat := [0x5e4710005a471000564710005e2710, 0x5e871000568710005e671000566710, 0x5e4810005a481000564810005e2810, 0x5e291000568810005e681000566810, 0x526910005e4910005a491000564910, 0x5e931000569310005ed21000566910, 0x5a461800564618005e2618005a2618, 0x5e66180056661800526618005e4618, 0x5e2818005a2818005e861800568618, 0x526818005e4818005a481800564818, 0x564918005e2918005a291800566818, 0x5ed11800566918005e4918005a4918, 0x5a2520005e931800569318005ed218, 0x5a2720005e452000564520005e2520, 0x566720005e472000564720005e2720, 0x5e4920005e2920005a292000568720, 0x5ed120005e892000568920005e6920, 0x5a462800564628005e2628005a2628, 0x568628005e662800566628005e4628, 0x564828005e2828005a2828005e8628, 0x5e682800526828005e4828005a4828, 0x5e932800569328005ed228005ed128, 0x5a473000564730005e2730005a2730, 0x5ed1300056873000566730005e4730, 0x5ed138005e933000569330005ed230, 0x569340005ed240005ed140005e9338, 0x569348005ed248005ed148005e9340, 0xb1062010910620108906201005e9348, 0xb1462010a946201089462010b906201, 0xa44620109c46201094462010b946201, 0xb18820109188201089882010ac46201, 0xb4ca2010ac4a2010944a2010b988201, 0x944c2010bd4a2010b54a2010b50a201, 0xb4cc2010ac4c2010a44c20109c4c201, 0x9ca22010bd4c2010b54c2010b50c201, 0xb5483010b5083010b4c83010a4a2201, 0xb1ca3010a1ca301091ca3010bd48301, 0x944e3010bd4a3010b54a3010b9ca301, 0xb50e3010ac4e3010a44e30109c4e301, 0xa4a230109ca23010bd4e3010b54e301, 0xaa0c4010a20c40109a0c4010920c401, 0xbd504010a4904010ba0c4010b20c401, 0xb24e5010aa4e50109a4e5010924e501, 0xbd4e5010a48e50109c8e5010ba4e501, 0x9ca25010bd525010b5525010ac52501, 0xaa506010925060108a506010a4a2501, 0x94526010bd506010ba506010b250601, 0xb5526010ac526010a45260109c52601, 0x92507010a4a260109ca26010bd52601, 0xba507010b2507010aa5070109a50701, 0xb5107010b4d07010a49070109c90701, 0x9ca27010bd527010ac527010bd50701, 0x9c928010ac52801094528010a4a2701, 0xa4a280109ca28010bd528010a492801, 0xc000000040a4a290109ca2901, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1cc000001b4000001a40000019c, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x8a4000008940000077400000664, 0x90c000008ec000008dc000008c4, 0x9ac000009a40000099400000914, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xaec00000adc00000ac400000ab4, 0xcf400000cec00000cd400000bb4, 0xd4400000d2c00000d1400000cfc, 0xdd400000d8400000d7c00000d64, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xe9400000e8c00000e7c00000e6c, 0xefc00000ef4]
private def c_4_0 : List Nat := [0x3faccaa50002311a189d0015ac827ce400da6c9b25079783c9a4d379bd04af5780025137393a5d47975bb1dcbc5f86d3ea0193c000ed783b9dc00462342814003da6f380036cdd37, 0x954da572e964b42800944dce4e9753add8d96d1b4d8f02802970c669b5804f227aa5dcb323af0a0006cb68da6c944dd6ec46900a72ce28174727d28002740454b1018d60b028a082, 0x3216a65330b29924662783268a167045a494410648e8a5e000684852b4800c15991d9c00364e570045e000e27d0d2e000351cab4d8009bbe1f6fa2800251379aca5b2da0a4c0a12f, 0x380c5724e4a1ac069201801ce6b08a2d06473580180b2239ac00452ca506200180c4600018a7d403318800d46b6cb68da6a004a2532a7e1426b369bcae592d974bc2931364e578b8, 0x4a26b3694caa6edc6e85007076f420a1097f429ff0b80c32050d270457eb12380c00873f91c9c00944d66d29954ddb8dd0a3f0a0df70389c6bc3504d703522100eae4728c034e6, 0x3449de6f47a8505825698b000030a4a0ec8c4685cf22c69895aed8341a00121901000014944de52dc6eca8073a35b79703536100ea6f1700c012801a311a1794ca8fc507e2109c6b, 0x9b80ce4e9753add8ef789a0008c4685c8000944dc067274ba9d6ec0a3b5dcf28f47c812291c924b263449c587908829a62c0000e5137393a5d4eb763b9e4ed8f47c812291c924b26, 0x3a8d4a600630b17eb69400ce417039dd0a622f2f8d628629b672d6321999628001a450d6499b4a6aa1400058be5b4a006720a28cd7396b190cccc35800262e219c4d600162d9e528, 0x1427d40332984ce2751a94c0128019ca6e6c6b1c418530031858bf5b4a0067214218be6242814a7396b1acc866660a0002c5b4a006729cb58c86634b2cd6009400ce4149b84c5c71, 0x299c4fa222980008066494c00c6162fcd0b69400ce4149b808a6284fa8124331917c266c35a452e3623a8450009c93d745a24b098663358025003394dce2751a97c0128019c82937, 0x3ba143e62432f81ea3104e4c8072f81010ca0380060334ea700e070004c86713e880400094100500a162fc06140b834f086312f5445309904e27d111040068162da5003394dcd939, 0xa001d072371c4ea35078008a5918ab05a080021c36216181c0128018b00e794382036c26198806009400c0e794fa806408000525040038440e0094100d02c5b00ce4145f8a01441, 0x600487c7c1000006e8371c9d2ea75bb1da1404058f8891f085801f003a0ee9f371c9d2ea75bb00eed04052741f038002c1845224421f003a0dc7274ba9d6ec7683c5c6c3e9688cad, 0x3e910d89047265363c0f801d0774f81cf0170c0510e1b6130cc407003a0ee9f039002e1f43084502c0b03c5c226081c00e8391b8e8701a0b000e837080601c07b082663608a00003, 0x433b428080b2240e00741dc0e790b9013e6e0f85826211608982c0141803e00163a0e46e31088687c228718422002c9024c11000062d1f1c04200741dcf2173c27ce46e078c05c22, 0x741c8dd3a0b084581f0c0f186850e080f834402c8941f003a0dc21393a5d4eb763b4107c1a0e1583c003a0dc7274ba9d6ec43225da080f801d06e393a5d4eb7627cee073c9002e1f, 0x3a0dc1f0bce82c21160f050221e85c001f03ba01e14170ccf03d43b042e634285c00e83121584170d9e47a0003ba0e46e0f83c2830170cd861d3eb04886c0da411e9a4d8f43e00, 0x117818546481400e80b9d80ea01983c266e60880c21e003a02e7603a80660f098c8f272370790ac202b0440610280030160f955024c26aad7402028301cc9028015a970211d241f, 0x393a5d4eb7601c2ea03b0cc640f09815da6c488615a970216924ba1b03142ce028008cba0613daed83486000e80b9d80ea01983c2616191e4e4054330c30850f07caa802512d56ba, 0x1cab59e5b4911cacb2090a8e0070000db61e1a9b0eb191246a391b0f801ef0e3607800c1038602f050380006166d862210f283f5ff008111cacb23a0a82e0056b38089203801d06e, 0x32819a280040d0f806000a0945757995a0c904039100e002d16a571400006c10386d74056dae03c1f8843ca0397eab5ff008111cacb24b0b4440001b0574056d81d70440f07e210f, 0xd1195a7502169a0d1328200005030680e46569d4085a68344ca060000db6f78843ca05a7eab5fe49804080e0002b0444060c05e0a06002e8440c0b01d82056dab566ce020a01cae, 0x15065587c1c05c00391bb21425207001b6080c0d570080000c10ba6db71badf702b41c6c709917066638587c2a3802000036dc3a1f1988c6a251b89c7228248a9d62c048bc601c00, 0x6d8407f3a5c060003f15840e2100000c0adb030fc26b80300006056d81810f78843ca0fd7fc0205030bab4b4395d2e0180450c100c0001b6c10f78843ca0fd7fc020456072e02c74, 0x151c02400142d16ab32c088010642100fc4e048000a060c08a750e8e8040c0000825900100061b6b80f1003e35881f8ff0f0711c92c111001b6b80f2b4ea390d3e574f80f87c0003, 0x1104984c33118d82120000c0c056db71bade0484840c13eb388e162b2c8e82a090000c056db71bade0498492205991c4000018180adb6e375bc09834421e441cab492566091d6412, 0x3c8513ea01908000060c3a0ed3a0a0480003831e87e069d1c4562e3b0180003831e87e050884ce22b171e53ea019018000302b6db8dd0337812121f8ac2671028000adb6e3740cde, 0x78513ea01984800066dae03e1e1abe1f212201f8fe0e2392516120000db6065c0783e357c3e4a0fd7fc000a110bc08fe0723a2c24000181824131036d703f030002413028440ce8, 0xc0c050904db6019d04410163fbe050f9283f5ff00818508e8a0c920e8010036c033a043e1f21756810b5045d28418140043a3a01008002405744e822163c8f13ea01904c0012, 0x99e80c551a2b4f870020712424004e5900c6bb60d222000040b069d0442c1e4384c0c7f39a083655492b40820004190e133d1388e821a120f81e003098662098000306029002212, 0x6e375bc7f1401800018321c2605079e4369f500cc0a0000c180c059d0442c1e100a0440410b41a26502800480102c1a74110b078f404322495821108000205834e822160f0805087, 0x5b8753ea0198800035231f42400018fcd8110000e6edc6eb78106a1fae02c053a2b032b93e08c711c8cc6e3406000d08a7c0280003063d0490e050304db84e6eb78020000c18f405, 0x9b819d2ea3cbadd82143878261b0b27d400f19878000176844401616014423011a9818b76211c088a11164d4ac108008c5a4a88c00054108400010883c602c18848fa5a569a9720b, 0x3e014007f1405000039b878e4f83fbe4a0217ebfe01030a11c2e165c22c7e07038011419241d02e000080d6e14350fd701606298c07c5c8e0a2ac0a0002e140f85000872704c4200, 0x3b834004f6bb60d21e0005136110b8c03a2c3e8582e0007a7808170027d403219a781e040a000033703aa4280674ba8f2eb760150e130da7d403203801da200b0100a22352b0b238, 0x8180e020a4dc2e1b0e03c3a7d1f8d574c15689c76156a1a41ad553a90840d000545e770a80002060380829370b86c2c0416088601c3525580b9130799a0d6a0545e770e0001a29, 0x4c0b04c0b00005881405854f8380a8000203622a416513e2b07c150000d72a51f050000c0789d3ea01983400019b819d2ea75bb00e02028501ac261adc2663052ec1827078140003, 0x2d16a580f0026e0b02be1f20d0e030a47d030e55a1c00005881c00005520d00299740605800063f0300002039b8180ac40682c2ea65d0fc0a003018584c33185c0001620502a0b, 0x15830013705810280602000ce666bb60d2060001c38029b82c0af87c9c80c7d0b01018012e03890280f2c008003a2b0400e000056e010001872ad0f1581c5c4a2b040060000c5420, 0x6eb788c180f81000e87b3de0d0e0588c340300009d0f67bc180608010000610018026e07029c9f0f90205c2815030081801070299a020016984c331838005d640312a490f0300003, 0x4a15806009c0042801000040c0100008073705804e4f804be4305a64004000201cdc16409d011d2ea3c9d81eeb0ebb002843dbb44a460896906a8668d8740d0080004039b82e74dc, 0x38000c013e81c00010b8040005014e80c00023a00a009c37008040000e70dd6f010080001ce004010c064630e9d0483e04003dc0603004e00202393e0127e9d3e570182c86472ad, 0x7680400010104c020000818041b010000802029d80400040100a7903000100600a2c02000280880080002007387600c000801ce1d608000100a0875020000402ba410000380e7011, 0x1c0601]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 480904 1544096 autsM_0 autsA_1 autsB_4 specs_4 [] 9 9 511 63 225 39 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1544096 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_1 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,1,3,2,5,4,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 506784) = true := by decide
private def ptags_5 : List Nat := [0x5e4710005a471000564710005e2710, 0x564810005e2810005e8710005e6710, 0x5e8810005e6810005e4810005a4810, 0x5e6910005e4910005a491000564910, 0x569310005e8910005a891000568910, 0x564618005e2618005e9310005a9310, 0x5e8618005e6618005e4618005a4618, 0x5e4818005a481800564818005e2818, 0x5a491800564918005e2918005e8818, 0x569318005e8918005e6918005e4918, 0x564520005e2520005e9318005a9318, 0x568520005e6520005e4520005a4520, 0x5e4720005e2720005e8520005a8520, 0x5a492000564920005e292000526720, 0x5a462800564628005e2628005e4920, 0x564828005e2828005e8628005e4628, 0x5e8828005e6828005e4828005a4828, 0x564730005e2730005e932800569328, 0x5e8730005e6730005e4730005a4730, 0x5e9338005e9330005a933000569330, 0x5e9348005a934800569348005e9340, 0xb9062010b1062010a90620108906201, 0xac462010a4462010b94620108946201, 0xb9882010b1882010a9882010b446201, 0xb44a2010ac4a2010a44a20109c4a201, 0xa44c20109c4c2010bd8a2010bd4a201, 0xbd8c2010bd4c2010b44c2010ac4c201, 0x9c883010b5622010a4a220109ca2201, 0xb1ca3010a9ca301091ca3010a488301, 0x9c8e3010bd8a3010bd4a3010b9ca301, 0x9ca23010bd8e3010bd4e3010a48e301, 0x920c4010bdaa3010b5623010a4a2301, 0xbdaa4010a49040109c904010ba0c401, 0xba4e5010aa4e5010924e50108a4e501, 0xac52501094525010a48e50109c8e501, 0x9ca25010bd925010bd525010b452501, 0x925060108a506010b5625010a4a2501, 0xac526010a45260109c526010ba50601, 0xa4a260109ca26010bd926010bd52601, 0xaa50701092507010bdaa6010b562601, 0xbd907010a49070109c907010ba50701, 0xbd927010bd527010a49270109c92701, 0xbdaa7010b5627010a4a270109ca2701, 0xa4a280109ca28010a49280109c92801, 0xa4a290109ca29010bdaa8010b562801, 0xc000000040bdaa9010b562901, 0x540000003c0000003400000024, 0xbc000000a4000000840000006c, 0x13c0000012400000114000000c4, 0x33400000174000001640000014c, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5ec000005dc000005d4000005bc, 0x62c0000061c00000604000005fc, 0x9940000089c0000089400000774, 0xabc00000ab4000009ac000009a4, 0xbb400000aec00000adc00000ac4, 0xde400000dd400000bcc00000bc4, 0xe3c00000e2400000e0c00000df4, 0xef400000e7c00000e6c00000e5c, 0xefc]
private def c_5_0 : List Nat := [0x30ea8e4006e0f04020da7e400c96d6e006d6e14156f6d00c2d9dcc807174775c900b7e46081070700b7c9e4d93a3f81c80055c9e7dc3336882bb700b7c85555, 0x3d909146f50047a9aa50f400c9f26af300696d6aac036a006d6a6f4902ac6a006d02486969009b9c4ff2006ec9e76f020da7e7006e030ea8e700c96e040fe46f, 0x6d0a513f7600afb051510090914653005253768a894545003b9d193c7776008e76235300a6a5525200545253b65200d9054b670500d9064c680600551a585a2b, 0xdeca53ddcc3d42cd80cecfd5d1d4d27700d9f26d1af50f75a13d76534500f4d9f26d1af50605520f453d3e8a3e00c86d860f5376a13a3e466889164b673e00c8, 0x1f08b21f00c83a426d9d40b209416440006d92634108b29d003e45772575c86d8a0f584500556d36ce89250f5a2bca85cdcc8a00b3b45489005588a1c83a6d59, 0xe89389ee25ed5aec2b5985e9ebea4500556d8a950a205a2b4290914641003e45869f413e0041f21a3d75410040751720c21e41001f6d09b2081e5c1e006d5d6f, 0x5d85517e7f1d5d0019249a85001823995d003e076def5d0a605c5c00553e95815d89365d003e076def95810f5c5d005507414595205a2b429091465c00556d36, 0x5c9f240f60452400565c9f3e07ef577e2e805d8a454500552b9091467e00885a2557005533a9aa5056005c9f3e076d5d8023b60e24385724000d233756230095, 0x2536b3b45445006d0a511d2159883f2100216d0a511d25ae27135b21006d0a511d210c5b2100550460333e49ab02486b3e00550460339e6c4803ab3e003e076d, 0x4a21c83d6a533a19004a1a7521002407181900556d3e199e4818ac737a033b6c2195812536458b1800556d3e4919ac747b02483c6b2195812536458b19002b88, 0x201f0309a41a00240718608034577e2e34002445074e60414500556d4d696a046033ab49036c4e009b9c4d4e9e4d00f5f21e5a58407e45002017c21e1e002419, 0x24451f94f5071818002434f5f2801f5817c2591a3a1f0024b71a7e2e1f0021f21a1a00551a1f47cacb1a00556d1a4704c75ac617c5c3c41f006d7588171a2594, 0x3d1f80180007171700017c7d2a0700c90101001901948018246d04230fb6a70e026f0100182401074e6d410a810100191824f21e1f1a75dc010100403a531f00, 0x200055b81e000118721af23d5a750605797829287f1a00016e1872f477750f1f3d58802e1a000172190055c9e4184af217475acb3aca1800e4e7f3175a58397e, 0x227c7d2a28006e0f0f0001c91a17181579504c78681b1467150001c91a17181c2a68784b67141500c914156f1400c9cd250055cc2400c9dd2300c9ca210055b9, 0x1a17f23d15880f28071e20bade23212425d029d32ad54f1b973440274145352700017145000179410001704000017834006ed42a0055d1290055365828280001, 0xc96a0600f215193d5a75060552050018191a07171ef2203dbade2123242515880f28d029d32ad527479614264f34401c4145351500c9684f00c96747001819, 0xe6f21418471d1ba14a4b34050015071706e6f24f181c1da14a4c411a00c9e5180022b3b454060005065a7504f405006e040400153a1f53943d0600f205064a05, 0x1c1d511f006e0a1c0005071e20154d17badb191d958118060f1a3b1b8c0d1500c9631b00056b980d1a006e0d0d0055361800c94e1700c9da1500150507171a06, 0x2306951d514288265623006e3e2600052360070d2618958e1d425123000560b58c0e226c663c26006e0e0e000560651b222300552b220005071f95060f1f0007, 0x6e0334000528486b2b006e022800051f6007233b9e6b3c282b06951d513436b123006e0936006e083400050d0e99b5182b0005602766222800c9642700050760, 0xa00200c96f09006e0303000309a40300c9f03d0055333300051f6007363a21e0e1183d95e31d3a0055e23d00c9df3a0055cb3600051f2319262bac34496c2300, 0x10005151f600318ce3a2125241d0001bf010001c00800051f603a33020795881d42510300051f607e192307881806393d80f11d03090d0202006e0202000208, 0x84030001055a750456811c9f0f19020d090e9a8f3c020001055a750456811c9f0f19998e3b020005071e20151f60233a3302c1031806393d08f101bebd1dbbbc, 0x8c2ad2cf290600050222608176040005027e53608176030001055a75041956811c9f0f0280030e3809840d2c8e020005015a750456811c02809f0f19b68f372d, 0xb60e092706803b3c876c28070600c90707006d0a0762160c6183a34382a23507006d0a444683a3610b82a235070002050e27213624252e38605f84e43c2cd54d, 0x244308308006ed7070002059542513f21362425060d091b0e072e37605e84e43b2dd54d8d2acfd2290600050242513f1b803b6b07e4070005029542513f99, 0xac346c5f0aa7090e06000c11ae0e00024431830a00020506954294d8079f17513f21362425cecf29d22ad6263b9e3c4927aca8282b5e080912ae0c0800c96209, 0x24214074308582e2f820100030206420f0c13ae0800c9610700050295067e536076060002059542513f2136242506949fd8172607cecf29d22ad608921b3c28, 0xce0200020425020007022402000236070004210200010618010001058101000302040506420109460708600f100bad0100040302010944422e32830800040103, 0x60102033b010002054d02000401071b8c0d0100020601071a060007060f060001068907000102]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 946323 506784 autsM_0 autsA_0 autsB_5 specs_5 [] 8 8 255 63 209 38 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 506784 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_0 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,5,2,3,4,1,6],[0,5,3,2,4,1,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 1542944) = true := by decide
private def ptags_6 : List Nat := [0x5ed250005e4b50005e2b5000078063, 0x5e2f6000569358005ed25800569350, 0x5e2f6800569360005ed260005e3060, 0x5e2f7000569368005ed268005e3068, 0x5ed278005e9370005ed270005e3070, 0x543820004c3820006b28200569378, 0x4c38a0006b28a0003b28a0005c382, 0x6538a00064b8a0005c38a0005438a, 0x543920004c3920006a19200065b8a, 0x65b920006539200064b920005c392, 0x64b9a0005c39a0005439a0004c39a, 0x653a200064ba200065b9a0006539a, 0x64baa0005c3aa000543aa0004c3aa, 0x110400000ff400065baa000653aa, 0x1324000011340000112c00001114, 0x147c00001474000014540000143c, 0x187400001684000016740000165c]
private def c_6_0 : List Nat := [0x70e47ba76497b026040011a8c78e1a014aa563c78058b570f4600089342c509008d225162c0264ea059a00dc0810069e417b09f437e06001, 0x6ad8a8300c59332a0800104040163608100061810200082c4080801c3a78386000c30904141802e60c850a00fa0421c48012351010200091, 0x8e81000211c82000c08220040050688180040c1800a187050010786001118500080b8084020002311030800088342c50300041032808034, 0x80419302001015e0400202c0200040c902000833b0400101]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 946323 1542944 autsM_0 autsA_0 autsB_6 specs_6 [] 7 7 127 63 37 11 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1542944 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_0 hmB_6 chk_6

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H4 := by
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
