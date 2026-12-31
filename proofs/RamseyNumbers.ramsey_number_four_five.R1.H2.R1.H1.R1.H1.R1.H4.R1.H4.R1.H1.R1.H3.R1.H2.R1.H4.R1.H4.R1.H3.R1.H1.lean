import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[1,0,2,3,4,6,5],[1,0,3,2,4,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 1624864) = true := by decide
private def ptags_0 : List Nat := [0x4b0630002b063000270630000f063, 0x1001718b1404e08b000780630002e063, 0x1c02b18b1c01b18b1c01718b1002d18b, 0xc02d28b0c02728b0c01728b1c04e18b, 0x1001738b1c02d28b1c01728b1c00f28b, 0x1400f48b1804e38b1802d38b1001b38b, 0x496710005d4710004947101404e48b, 0x49a710004d871000498710005d6710, 0x5dc7100051c7100049c710005da710, 0x4a0710005de710004de7100049e710, 0x526710005a4710005e2710004e0710, 0x5ec710005aa7100056871000566710, 0x396810005d48100051481000494810, 0x498810005d68100059681000496810, 0x59a8100049a81000598810004d8810, 0x5dc8100059c8100049c810005da810, 0x4e0810004a0810005de8100059e810, 0x526810005a4810005e2810005a0810, 0x5ec810005aa8100056881000566810, 0x5d6910004969100055491000514910, 0x5de910005dc9100055c91000558910, 0x5e291000560910004e0910004a0910, 0x5689100056691000526910005a4910, 0x516a1000496a10005ec910005aa910, 0x526a10005a4a1000498a1000556a10, 0x49cb100059ab100049ab1000568a10, 0x568b1000526b10005a4b100059cb10, 0x59ec100049ec10005ecb10005aab10, 0x5a4c10004e0c10004a0c10005dec10, 0x49ed10005aac1000566c1000526c10, 0x4a0d10005ded100051ed10004ded10, 0x5e0d10005a0d1000520d10004e0d10, 0x5aad1000568d1000526d10005a4d10, 0x55ee10004dee100049ee10005ecd10, 0x5e0e10005a0e10004e0e10004a0e10, 0x5aae1000566e1000526e10005a4e10, 0x5aaf1000526f10005a4f10005ece10, 0x56701000527010005a5010005ecf10, 0x5ed51000569310005ed010005ab010, 0x4d661800496618005d461800494618, 0x4d86180049861800458618005d6618, 0x51c6180049c618005da6180049a618, 0x4a0618005de6180051e6180049e618, 0x5a4618005e261800520618004e0618, 0x5aa618005686180056661800526618, 0x494818002d4818005ec618005ea618, 0x456818005d48180055481800514818, 0x498818005d68180055681800496818, 0x49a8180055881800518818004d8818, 0x59e8180055e8180049e8180055c818, 0x5a4818005e2818005a081800560818, 0x5aa818005688180056681800526818, 0x5d49180051491800494918005ec818, 0x458918005d69180059691800516918, 0x5da9180059a91800598918004d8918, 0x51e9180049e9180059c918004dc918, 0x4a091800460918005de9180059e918, 0x5e2918005e0918005a091800520918, 0x5689180056691800526918005a4918, 0x496a18005ec918005ea918005aa918, 0x5a4a18005d8a1800498a1800516a18, 0x49ab18005aaa1800568a1800526a18, 0x59cb180051cb180049cb18005dab18, 0x568b1800566b1800526b18005a4b18, 0x51ec180049ec18005ecb18005aab18, 0x5a0c1800560c18004a0c18005dec18, 0x49ed18005ecc1800526c18005a4c18, 0x5a0d18004e0d18004a0d18004ded18, 0x5aad1800526d18005a4d18005e0d18, 0x55ee18004dee180049ee18005ecd18, 0x4e0e18004a0e1800460e180059ee18, 0x526e18005a4e18005a0e1800560e18, 0x5a4f18005ece18005aae1800566e18, 0x5aaf1800568f1800566f1800526f18, 0x56701800527018005a5018005ecf18, 0x569318005ed018005ab01800569018, 0x4565200049452000454520005ed518, 0x45a520004985200045852000496520, 0x45e5200049c5200045c5200049a520, 0x5e2520004605200059e5200049e520, 0x5685200056652000526520005a4520, 0x454720005ec520005ea520005aa520, 0x496720004567200055472000494720, 0x558720004987200045872000556720, 0x49c7200045c7200049a7200045a720, 0x5e2720004607200049e7200045e720, 0x5687200056672000526720005a4720, 0x454920005ec720005ea720005aa720, 0x496920004569200051492000494920, 0x4589200059692000516920004d6920, 0x45c920004da9200049a9200045a920, 0x59e920004de9200049e9200045e920, 0x526920005a4920005e292000460920, 0x5ec920005aa9200056892000566920, 0x498a2000458a2000496a2000456a20, 0x49ab2000568a20005a4a2000518a20, 0x55cb200049cb200045cb20004dab20, 0x45ec2000568b2000566b20005a4b20, 0x5a4c20004a0c2000460c200049ec20, 0x45ed20005aac2000568c2000566c20, 0x4e0d20004a0d2000460d200049ed20, 0x49ee200045ee20005aad20005a4d20, 0x460e200059ee200055ee200051ee20, 0x5aae2000566e20005a4e20004a0e20, 0x567020005a5020005aaf20005a4f20, 0x5ed52000569320005ab02000569020, 0x456628005546280049462800454628, 0x45a628004586280055662800496628, 0x45e6280049c6280045c6280049a628, 0x5a4628005e2628004606280049e628, 0x5aa628005686280056662800526628, 0x49482800454828005ec628005ea628, 0x4d68280049682800456828004d4828, 0x4da8280045a8280045882800596828, 0x45e8280049c8280045c8280051a828, 0x59e8280051e828004de8280049e828, 0x526828005a4828005e282800460828, 0x5ea828005aa8280056882800566828, 0x556a2800496a2800456a28005ec828, 0x5a4a2800518a2800498a2800458a28, 0x49ab280045ab28005aaa2800568a28, 0x5a4b280049cb280045cb280059ab28, 0x49ec280045ec28005aab2800568b28, 0x566c28005a4c2800460c28004dec28, 0x460d280051ed280049ed280045ed28, 0x568d28005a4d28004e0d28004a0d28, 0x4dee280049ee280045ee28005aad28, 0x5a4e28004a0e2800460e280055ee28, 0x5aaf28005a4f28005aae2800566e28, 0x569328005ab02800567028005a5028, 0x4567300049473000454730005ed528, 0x45873000516730004d673000496730, 0x45c7300051a7300049a7300045a730, 0x4de7300049e7300045e7300049c730, 0x5a4730005e2730004607300051e730, 0x5aa730005687300056673000526730, 0x496a3000456a30005ec730005ea730, 0x518a3000498a3000458a30005d6a30, 0x49ab30005eaa3000568a30005e2a30, 0x49cb300045cb300051ab30004dab30, 0x526b30005e2b300055cb300051cb30, 0x49ec300045ec30005eab3000568b30, 0x5eac3000568c30005e2c3000460c30, 0x5ded30004ded300049ed300045ed30, 0x560d30004e0d30004a0d3000460d30, 0x49ee300045ee30005a4d30005e2d30, 0x560e3000460e300055ee30004dee30, 0x5e2f30005eae3000566e30005e2e30, 0x5e3030005eaf3000568f3000566f30, 0x456a38005ed5300056933000567030, 0x498a3800458a38005d6a3800496a38, 0x5eaa3800568a38005e2a3800518a38, 0x51cb380049cb380045cb380049ab38, 0x49ec380045ec38005eab38005e2b38, 0x5e2c38004a0c3800460c380055ec38, 0x5ded380049ed380045ed38005eac38, 0x5e2d38004e0d38004a0d3800460d38, 0x51ee38004dee380049ee380045ee38, 0x5e2f3800566e38005e2e3800460e38, 0x56933800567038005e3038005eaf38, 0x516a4000496a4000456a40005ed538, 0x558a4000458a40005d6a4000596a40, 0x5eaa4000568a4000526a40005e2a40, 0x5dab400051ab400049ab40005eca40, 0x5e2b400059cb400049cb400045cb40, 0x45ec40005ecb40005eab4000526b40, 0x4a0c4000460c400059ec400055ec40, 0x45ed4000526c40005e2c4000560c40, 0x526d40005e2d4000460d400059ed40, 0x55ee400045ee40005ecd40005ead40, 0x5e2e40005a0e4000460e400059ee40, 0x5eae4000568e4000566e4000526e40, 0x566f4000526f40005e2f40005ece40, 0x527040005e3040005ecf40005eaf40, 0x456a48005ed5400056934000567040, 0x458a48005d6a4800596a4800516a48, 0x5e2a4800558a4800518a4800498a48, 0x5eca48005eaa4800568a4800526a48, 0x5dcb48004dcb480045cb480049ab48, 0x5eab4800568b4800526b48005e2b48, 0x460c480049ec480045ec48005ecb48, 0x5eac4800526c48005e2c4800560c48, 0x460d48005ded480059ed480045ed48, 0x5e2d48005a0d4800560d48004e0d48, 0x45ee48005ecd48005ead4800526d48, 0x526e48005e2e4800460e480059ee48, 0x5e2f48005ece48005eae4800566e48, 0x5e3048005ecf4800566f4800526f48, 0x5ed548005693480056704800527048, 0x568b5000526b50005a4b50005e2b50, 0x5e2c50005ecb50005eab50005aab50, 0x5aac5000568c5000526c50005a4c50, 0x5ed55000569350005ecc50005eac50, 0x566d5800526d58005a4d58005e2d58, 0x5ecd58005ead58005aad5800568d58, 0x566e5800526e58005a4e58005e2e58, 0x569358005ece58005aae5800568e58, 0x526f60005a4f60005e2f60005ed558, 0x5eaf60005aaf6000568f6000566f60, 0x527060005a5060005e3060005ecf60, 0x5eb060005ab0600056906000567060, 0x5e2f68005ed56000569360005ed060, 0x568f6800566f6800526f68005a4f68, 0x5e3068005ecf68005eaf68005aaf68, 0x5690680056706800527068005a5068, 0x569368005ed068005eb068005ab068, 0x526f70005a4f70005e2f70005ed568, 0x5eaf70005aaf7000568f7000566f70, 0x527070005a5070005e3070005ecf70, 0x5eb070005ab0700056907000567070, 0x569378005ed57000569370005ed070, 0x8906201005ed58000569380005ed578, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620108946201, 0xa44620109c462010b9462010b146201, 0xbd062010bcc62010b4462010ac46201, 0xb1882010a9882010a18820109988201, 0x9c4a2010bd082010bcc82010b988201, 0xbcca2010b44a2010ac4a2010a44a201, 0xac4c2010a44c20109c4c2010bd0a201, 0x9ca22010bd0c2010bccc2010b44c201, 0xb5222010b4e22010aca22010a4a2201, 0xbc883010a48830109c883010bce4201, 0xbd083010b5083010bcc83010b4c8301, 0xa9ca3010a1ca301099ca301091ca301, 0xb4ca3010bc8a3010b9ca3010b1ca301, 0xac4e3010bd0a3010b50a3010bcca301, 0xb4ce3010bc8e3010ac8e3010b44e301, 0x9ca23010bd0e3010b50e3010bcce301, 0xb5223010b4e23010aca23010a4a2301, 0xa20c4010920c4010bd243010bce4301, 0xb4cc4010ba0c4010b20c4010aa0c401, 0xac904010bd0c4010b50c4010bccc401, 0xb5104010bcd04010b4d04010bc90401, 0x9a4e5010bd244010bce44010bd10401, 0xba4e5010b24e5010aa4e5010a24e501, 0xb50e5010bcce5010b4ce5010ac8e501, 0xac925010b4525010ac525010bd0e501, 0xb5125010bcd25010b4d25010bc92501, 0xaca25010a4a250109ca25010bd12501, 0xbd245010bce45010b5225010b4e2501, 0xaa506010a25060109a5060109250601, 0x9c906010b4506010ba506010b250601, 0xbcd06010b4d06010bc906010ac90601, 0xb4526010ac526010bd106010b510601, 0xbcd26010b4d26010bc926010ac92601, 0xa4a260109ca26010bd126010b512601, 0xbce46010b5226010b4e26010aca2601, 0xa25070109a50701092507010bd24601, 0xb4507010ba507010b2507010aa50701, 0xbcd07010b4d07010bc907010ac90701, 0xac9270109c927010bd107010b510701, 0x9ca27010b5127010b4d27010bc92701, 0xb5227010b4e27010aca27010a4a2701, 0xb4528010ac528010bd247010bce4701, 0xbc928010ac928010a49280109c92801, 0xbd128010b5128010bcd28010b4d2801, 0xb4e28010aca28010a4a280109ca2801, 0x9ca29010bd248010bce48010b522801, 0xb5229010b4e29010aca29010a4a2901, 0x728831106a883110bd249010bce4901, 0x7ac8311062c83110828831107a88311, 0x73483110730831106b08311082c8311, 0x7a8a3110728a31106a8a311083c8311, 0x82ca31107aca311062ca3110828a311, 0x83ca3110734a3110730a31106b0a311, 0x8b1631108bd431108b5431107354311, 0x8b9a31108b583110735831108bd6311, 0x828c41107a8c4110728c41106a8c411, 0x6b0c411082cc41107acc411062cc411, 0xbb5441107354411083cc4110734c411, 0xbc144110bbd4411083d44110bb94411, 0x73584110bc16411083d64110bb16411, 0xbc1e4110bb9a4110bb984110bb58411, 0xbb545110b3545110ab5451107354511, 0xbb945110b3945110ab9451109b94511, 0xbbd45110b3d45110abd4511083d4511, 0xab165110bc145110b4145110ac14511, 0xabd6511083d65110bb165110b316511, 0xbc165110ac165110bbd65110b3d6511, 0xbb585110b3585110ab5851107358511, 0xab9a5110bb985110b3985110ab98511, 0xbc1e5110ac1e5110bb9a5110b39a511, 0xab9461109b946110b3546110ab54611, 0xb3d46110abd461109bd46110b394611, 0xab166110b4146110ac146110a414611, 0xb3d66110abd6611083d66110b316611, 0x9b58611073586110b4166110ac16611, 0xab986110b3586110ab586110a358611, 0xa41e6110b39a6110ab9a6110b398611, 0xab54419073544190b41e6110ac1e611, 0xb3944190ab944190bb544190b354419, 0xb3d44190abd4419083d44190bb94419, 0xbc144190b4144190ac144190bbd4419, 0x83d64190bb164190b3164190ab16419, 0xac164190bbd64190b3d64190abd6419, 0xab58419073584190bc164190b416419, 0xb3984190ab984190bb584190b358419, 0xac1e4190b39a4190ab9a4190bb98419, 0x7a8e5190728e51906a8e5190bc1e419, 0x82ce51907ace519062ce5190828e519, 0x83ce5190734e5190730e51906b0e519, 0xbb9451909b9451909b5451907354519, 0x9b165190bc145190bbd4519083d4519, 0xbc165190bbd6519083d65190bb16519, 0xbc1e5190bb985190bb5851907358519, 0xab9471909b947190b3547190ab54719, 0xb3d47190abd471909bd47190b394719, 0xab1671909b167190b41471909c14719, 0xb3d67190abd6719083d67190b316719, 0xab987190b3587190ab587190ac16719, 0xb39a7190ab9a7190a39a7190b398719, 0x7a906210729062106a906210ac1e719, 0x82d062107ad0621062d062108290621, 0x83d0621073506210731062106b10621, 0xb3946210bb546210b35462107354621, 0xbbd46210b3d4621083d46210bb94621, 0xbb166210b3166210bc146210b414621, 0xb4166210bbd66210b3d6621083d6621, 0xbb586210b358621073586210bc16621, 0xb41e6210b39a6210bb986210b398621, 0x9b948210ab54821073548210bc1e621, 0x9bd4821083d48210bb948210ab94821, 0xbc148210ac1482109c148210abd4821, 0x83d68210bb168210ab1682109b16821, 0xab58821073588210ac168210abd6821, 0xa41e8210bb9a8210ab9a8210bb98821, 0x729272906a927290bc1e8210ac1e821, 0x7ad2729062d27290829272907a92729, 0x73527290731272906b12729082d2729, 0xbb547290b35472907354729083d2729, 0xb3d4729083d47290bb947290b394729, 0xb3167290bc147290b4147290bbd4729, 0xb4167290b3d6729083d67290bb16729, 0xbb587290b358729073587290bc16729, 0xb41e7290bb9a7290bb987290b398729, 0xab5492909b54929073549290bc1e729, 0x9bd4929083d49290bb949290ab94929, 0xbc149290ac149290a4149290abd4929, 0xabd6929083d69290bb169290ab16929, 0xbc169290ac169290a41692909c16929, 0xbb989290ab989290ab5892907358929, 0x6a928310bc1e9290ac1e9290ab9a929, 0x62d28310829283107a9283107292831, 0x731283106b12831082d283107ad2831, 0xb39483107354831083d283107352831, 0xb3168310b4148310b3d4831083d4831, 0x73588310b4168310b3d6831083d6831, 0x939a8310b3988310b35883109358831, 0xb3549310ab54931073549310b41e831, 0x83d49310bb949310b3949310ab94931, 0xb4149310ac149310b3d49310abd4931, 0xbb169310b3169310ab169310bc14931, 0xac169310b3d69310abd6931083d6931, 0xab58931073589310bc169310b416931, 0xbb989310b3989310ab989310b358931, 0xb41e9310ac1e9310b39a9310ab9a931, 0x7a928390729283906a928390bc1e931, 0x82d283907ad2839062d283908292839, 0x83d2839073528390731283906b12839, 0xab948390b3548390ab5483907354839, 0xabd4839083d48390bb948390b394839, 0xb4148390ac148390bbd48390b3d4839, 0xbb168390b3168390ab168390bc14839, 0xac168390b3d68390abd6839083d6839, 0xb3588390ab58839073588390b416839, 0xbb988390b3988390ab988390bb58839, 0xb41e8390ac1e8390bb9a8390ab9a839, 0xb3949390b354939073549390bc1e839, 0xb3169390b4149390b3d4939083d4939, 0xb358939073589390b416939083d6939, 0xa41e9390b39a9390939a9390b398939, 0x83d6941083d4941073549410b41e939, 0x4a1820003a1820a49e94107358941, 0x4b9820006a182000621820005a182, 0x64982000639820005b98200053982, 0x64a020006d182000651820006c982, 0x3b2820006d202000652020006ca02, 0x632820005b282000532820004b282, 0x5ba8200053a820004ba820006b282, 0x652820006ca8200064a8200063a82, 0x653020006cb0200064b020006d282, 0x5c382000543820004c3820006d302, 0x5390a0004b90a0006538200064b82, 0x5410a0004c10a0006390a0005b90a, 0x6c90a0006490a0006c10a0005c10a, 0x4328a0003b28a0006d10a0006510a, 0x6328a0005b28a0005328a0004b28a, 0x5ba8a00053a8a0004ba8a0006b28a, 0x64a8a0006c28a0005c28a00063a8a, 0x5c30a0006d28a0006528a0006ca8a, 0x6530a0006cb0a00064b0a0006c30a, 0x5c38a0005438a0004c38a0006d30a, 0x6d40a0006cc0a0006538a00064b8a, 0x521920004a192000421920003a192, 0x4b9920006a192000621920005a192, 0x4c192000639920005b99200053992, 0x649920006c1920005c19200054192, 0x4c2120006d192000651920006c992, 0x6ca1200064a120006c2120005c212, 0x543920004c3920006d21200065212, 0x6cc120006539200064b920005c392, 0x5ba1a00053a1a0004ba1a0006d412, 0x5c21a0005421a0004c21a00063a1a, 0x6d21a0006ca1a00064a1a0006c21a, 0x64b9a0005c39a0005439a0004c39a, 0x4c3a20006d41a0006cc1a0006539a, 0x653a200064ba20005c3a2000543a2, 0x5c32a0005432a0006d4220006cc22, 0x6532a0006cb2a00064b2a0006c32a, 0x5c3aa000543aa0004c3aa0006d32a, 0x6d42a0006cc2a000653aa00064baa, 0x6d4320006cc32000653b200064bb2, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0xb40000009c0000009400000084, 0xf4000000e4000000cc000000c4, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1bc000001b4000001ac000001a4, 0x1dc000001d4000001cc000001c4, 0x5540000033400000204000001f4, 0x594000005740000056c00000564, 0x5d4000005bc000005a40000059c, 0x7940000078400000774000005e4, 0x89c00000894000007bc000007ac, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xa6c00000a5c00000a5400000a44, 0xac400000ab400000a8400000a74, 0xbc400000bb400000aec00000adc, 0xc1400000c0400000bec00000bd4, 0xce400000cd400000c2c00000c1c, 0xd0c00000cfc00000cf400000cec, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe2400000e0c00000df400000dec, 0xe6c00000e6400000e5c00000e3c, 0xef400000e9400000e8400000e7c, 0x101400000ffc00000ff400000efc, 0x1044000010340000102c00001024, 0x10740000105c000010540000104c, 0x10b4000010ac0000109400001084, 0x1124000011140000110c00001104, 0x11440000113c000011340000112c, 0x116c000011640000115c00001154, 0x1224000012140000119400001184, 0x13340000132c000013240000122c, 0x135c00001354000013440000133c, 0x138c000013740000136c00001364, 0x13b4000013a40000139c00001394, 0x13dc000013d4000013c4000013bc, 0x143c000013fc000013ec000013e4, 0x14640000145c0000145400001444, 0x14ac0000149c000014840000146c, 0x14d4000014cc000014c4000014b4, 0x154c000014f4000014ec000014e4, 0x15940000157c0000156c00001554, 0x15dc000015c4000015bc000015ac, 0x16540000161c00001614000015f4, 0x16740000166c000016640000165c, 0x16cc000016bc000016a40000168c, 0x176c00001764000016e4000016d4, 0x178c000017840000177c00001774, 0x188c0000187c0000187400001794, 0x18bc000018ac000018a400001894, 0x199c0000198c000018d4000018c4, 0x19cc000019bc000019a4]
private def c_0_0 : List Nat := [0xd36ed80040f820bcf3c3d47a6edddb1bc6ec0033ab506ea001ba3756ec26dba000819036072f3780001aa36515eefc003be77ef01043be0017eba1dfb001d0afd5fa0017eafddfc6077e800744c4588c00624c4588d8a622, 0x73e500ac3867f2fe9403ae71c4c5c521d7a0f80671d5370e21c08007c2f48dc0cf3ace29c50003a432dad38681d7f000030098165f340e00086cdb8af70d034006d9db59fb6d82b08ef9a060006eede02d3b7000dd74ce9c, 0x5adcdac1bb6fe001c42f3574f95e438602ced54037b6fe0b84e36d6f6000dc3526b05140a143740dfc001317203a8593570b4d84ba37f6f6505bd800786f100b388000dd5cf9586e8fe5fd3ea50011df2bc9702e0400381, 0xdb103e082f36eda75db679cf59f33ebb7819036fe39f280561c3381056ebdf304781502de72ba790f95c41b86f6ecd4021e76a05498b921d42cdab05a6c45d1d037a282054001b86fe271a93582885140aba202a001b605a, 0x7b02c5ed3a32ecdfc003786ee26c9835276e5d5ed3a1162dec003c87ca6f11037a764878adba1440000dd143742de8001462b0e19bb000196f29cf8ef2f0d4cbc0001d39f9a99730b400367edcdbbb4368b75ced9ddba6d7, 0x78ceddd682c7d687140b8e0b4001b23786ee26dac3527c2e8cd3ba6090755e3bb77580b1f6a1c502e39c08006f0ddc4d9306a4bd1bdbd8162f69d19766f6001ba0596f0ddc4db997344c1ac35273edf15d9736c88817a37b, 0xd16dfc006cf6e9b5f6e6d0da3b740a8596eede04d85a76cdadb569d6e2dc0de015000dd02cb786ee26dbae76cef9e206e79cf59f33e85a2f0e65cd1306a4d61bb39f6f8dfce917370cd91bda207022c5f03a134eea15d1d6, 0xdd02c8e96bcf1c006c7d8cf18006cf6e9b5f6c375d8ad5743687d87a2346e896fee042cc0f820f51c56d9db40adf3047db6e6c583977303a9cd800728e547538a000dddbc381136e04003706bad79b88b47020034568c, 0x7303a9e7000d9f03e083b75e6dd1fe3fb08f016032ba73600367815dacdd76e6d0da3b77696d5da7b500a800d9edd1baed702ad5743687737a21e36c6d13b21bfec9d1bb2b47e92d97a4f666cdd9cf1e07c107f8edc23815, 0x78000342e98d45aa5dfb967360000ab8a72a5c9cb000280561d83950019d74bb5071400367bc002ae29ca3c702a001ca39572c4c1ca000d9edd5aae86d0fa2344c0f820bcdc539bd1adfdea3d379c2c1ee2567b6e2800397, 0x825045af8ea7f80000abb070c3a1ca80002ba15aab502e4e55a800002a271ea6a9d76160153fb000dddbc09b7a8001c51587a6001c569a7a4000236997a00002335578000354ebb736f00150460000a8233e70540000a858, 0x736f51ba04b3b0ff1fe0007f9041fe0007140544e40f092de5aa4102e50400009c092d7c6738405ef99f685905d04a08b601d50400040c75c17600c035e703c0002f7dafad4040c0002715d04a6c033dc202f7ccfac2c82d, 0x7d2f942e2f36d300504017d1805c003fb736f51ba68c7ccfb42c85d825045f28ea05cd83460007f6e6dea37405e0adc23aed164c201b600b9a30000590bafc3458007f6e6dea3740b2176094117ca3a9b039305d890003fb, 0x736f51ba35fc48028239d975e0bc15be90140000ab957ceff1fdb5fc48e6db43d46e8f25f302f056f95c7bf97e2fe80bc036e46f9ed3c270875005401014001e0bc2410f68003727b4875b90007f6e6dea3e605eff1ba02b, 0x2e11cecbe975e0ac0500002b045fdb9b7a8175b4b956e8f25f3401056fe9b91be78205cea00b80605c003737b0875b90007ceff1fdb9b7a989098017412765c23e605ed7c003fb736f51ed3af7080bc0b80072af9dfe3fb, 0x736e59db1722b0f9da83957a8dd34f69fd41a84050cb15e05c23c09810764a3b9e370f85f03d60b2f9815bf97f4875af800782f08ea1d90010160340757405c003e772afedcdbd46e8ff00509b6c0d7dccb9105af942e85b, 0x784d51aab6077cf51ba3c973c164a0c12822eacba3730006e12bbdd6e40000a8e86c0001e83d2780f4c053952b0825ed35f000119b5158000055c53fb7365c9a815872cf9dafea7d5032c0500a000029df00a000e280abfb, 0x75626ca0b6e73c6e4dc3dc6e600205c0a3a8da4003fb736d55aa3bfd4faa065b6077cd95ea3746d2f084db6e6ccdc9efb734ac11c25c0074af21ce859024171d682e43afa5f902b024001c5015024048003fb736da44db66, 0x790e742c85b2eceb016a1d7d2fcc15b8f000fedaa39b6aad81dfea7d5032df3b657a8dd1b48476e6e3defbde372dcc0022216ce15c78007f6e6daabbf77cdcca13aa6cc5044db9e6de6e0dcbdb6e6001fdb9b6aaefddf367, 0xf51b5b6a412ed8000127f6dbddfb73cf0e3c0038aceedcc0038acecdbc003fb6cad51cdbd46e8d55df3bf6c1a9f540cb024dcdb43c1136dc9b3b6f7bce3de4b9e0b2506094117545d0090004acfedcdbd46e811c25c00, 0x8cdddbc048090001cfbca7b0f28000157145c9ec00008ce51af0b07840002336f6e6ed8a0058cf0f04003bf054161db09c6d4825ed0580019d73b677cf30373d39fcf67482c00002ba17516bb77e1601502a000e28a0140, 0xd25a480036480c8890e3e17c00274900035056746e8f000ea9d59a7d1a0000ab8ad63a300038ad739d400015715ab31200002bae2038007f0fde02c06000119bbb78059014000466e8ff0000b679434465c09810121f8800, 0xd30001e1bc4411a5c000467f8f509835d6dedcda93d2d55ade03699d5701f3c624cebab75d6aed5fac3466b2d1fa49ca9d236ef2b4900008cff1e96997a84c1aeeb780f9d75d36f6e79e3556abc49ab7576afd61a3359353, 0x75fa6dbdbb44410155dbeb7647574d80008cf5098358d24d75e0b956c9a610dbd36a4511d19bb410d4c04e97370f29d7bb26f7015e41d6576fb74d800438a05c769a000f85f0009012000233d46badbdb9b586e19e0de36b, 0x370daf3c6794379e9e567b196e2dcce9cd38000233d4261a4b4db5d6a4d634c1a828af05ed35972b034583cad34ebdda17780a881d92bb3aafaf4e00008cf5098358d24d75e0e9772af4da93646a7a610dbca0122c0dc69a, 0x6c6e41d73b11d85df479757e6fca02810000a04adb90720001c5010020001e10b07e2e69cce98d300002369c784f05cabd37a84c34db526b1a634d14541086dd7bb27945de02a203acaedf6e98000119e13c172adbdb9bc4, 0x438fd5fa405010000233c26dedcdea3c172af4f4c3536b26e1df3c3789a5f3c6796b086f3d3cacf632dc3810700509bf3a1010d8dc839280a571d70eb2eefc804000438a05d8b90000119ea35877cd65a99306fc041d18b3, 0xd3c00023686d0fa740038ad11a200038ad13a24000467a8021c8363784d4f4c15dd1fa69fb69c000119ea36a6b0e5898e8d6a6d64ae959282ec74d0006a6d64a2e98000119ea1317e2d75e10004aef81f0a5672000004406, 0x2603b1debd86fc69cbabe3090ea0683bc438f110e000010e410e1d3438001e6eac438ed1fbc05438000dc39079bab0003897583af5080008cf4b4cec0d3da7f45689d11a775eebc36e749e56a0000055c56bed3e001c56bf, 0x77adf5fb6b1199ae1e6bc81605d9b23a07440c1fc3f743adf4002bb81502d5d6b8000ff0a1ba63aaf23509761d2ea1f3048057ac400412822bcf5080008cf50043906c6fd347b536b04c5c3281444eb9f0be01dba84dcb8b, 0x72cda9bb000714dd9bb00008cf50043906c6dc1e968a7e9a6744e8fd10d4f4ebf1d40e190e2226faf29f0be0d24e2dcd1b9288eb358ba8090759d33c82ea870002bb198f37588006b4fedb1b86732e25041436fcf60d415e, 0x3a4e9a048486fa001c5b80289aec000467a8021c83636e0da9ac3ae7223b475976794f8f58848807ae40021b36e2d9c3391000119ea008720d8d0e376701a6dccb82722df8a1a81444eb9e5175d62f8dd40486fa00023376, 0x7c1ae5c00b1704df8a19b96b0eb9d88ec282ef1be80008cf50043906c6dd8d3b7e162e6b5c945d76511de1d82ecf235c8002b2574b99777e1af8000467a8021c836380a871bb3706fa69cae37ed36e6b5cebb76c6dde56b1, 0x372fc4003536b2574d468fd1aec4a0b7d000119ea008720d8e02a1c6fba6b4c1317e2d750e00008d0150e3d4010e41b1b76d1adf5a9b592ba564a0945762df4000467a8021c836380a871bb68d6fbaf8ae9597f2889e53e1, 0x8da71ccbd4010e41b1b7d6b0da90e6b1d343b1e43ae19ea0604b863a5ae4003ad7c86e42438981074b4d0004446ddc33f1000574d468f75da35fabb11dae44a0be17c0fc5bf1a72eae01dd0ec372eb5d88001623adc1bba, 0x74cf20ba94600011b4e21c7a8021c83636e0da9ac37d762fc5e56b9d36e69c9eb1502eb8768eb802121d43e42ecec400046010f51c8370d38da9f8be07c2f29b1b7d438e6758e9ad72e0dc99b9502e25d71402ece035c800, 0xcfb9ff40681160f255d8cc7d2dd4003e1d02f81e1bc4373a040000c5e9a840600002a03006000733ac5eabc81d276200b893aaf9000046010f81f0bca7a8e41b1bb1d31a710e3837346e4a26b1700f60a31a8776ea0241d6, 0x7a8021c8363763a634e21c6e0fc5e53e17c051858b99d63a69dbbe41d8031aea8172ba81e080c000119dbe987a83b0bb35d019004243a8351a3ca2e8d6ea0300035971cfd9babd46d6d773b677cf19e606e7a73f9ece967c, 0x438001ca0b0438f75c821c000e5342b55160e45f03e1162870000467a8021c8363d300320337076c6dd04bc1794ebdae9d81daf20a300008cf50043906c7a71d880cd32ed9e93866ec88b5dbe17c02c5c4b7e28603000046, 0x7cc3a476a1c6ea0005a0b07aa870000467a8025b500c80c021c8370723035af146000118064067a8021c83636e1a61e137628c871c36bb436025bf389286024000467a8d8db8355d0cd7b43e88d13a29a86bb438df9c4943, 0x78c03000015d88024000467a8021c837001901b616c1012da9ac69ed3e519e5353729af5d40cbd780200039a7324c1d400008cf50043906c6032030096d4e5b46b58794f85f03756bcd4dac941782f0de21b96a6001c86b1, 0x6f4ec9bd80028656dd93c2000118043647a8f29ca3b1196ea1a935828a6a1ccb9a7cae39bde8f75edec00046010dc40bebcd87af404e9f018519df3536d674dd880081102424353001a7b6414628c000236c1d845180038a, 0x576f24bb9a8d1baf9ac1456d6e69cce920b4de1bbba37a2511e30487683a9f1c0578c000a294475a0b0ae3f02b2fadd91d578c000233ca728ec465b9a733a49e0b86010d91ea3a86a4d60a29a86f6a05d7bc22eee85e421e, 0x7f6f0de2697020d61c0142742df8dc8b26c6df5c915c75c5d8bbbd9020000233ca010d91ea39476232dd439a732d49ac1a828ba35bdabb793af9e30b1742f3ca1848764fb602b7b000118043647a8f29ca3b1196ea1a937b, 0x15efc4000466f6021b8b646a8fedaf3596deec5e0b7302050746e7e6c6d4b3ee7c6fada9e31d73a6f9008000d1ae91f200078ce245913079ee2c241bb7a2f1800208374e2de78b3090f45e3000cf59e5be80070c021b2354, 0xd72000233d46a4d8c043d9166e020369c782df9c4b8b285ae4003d96c6d4b4d2567caf5c75e9c00011b4d3b77aefc90f69b000f65f9a1fd34000043642b3a05fd3f980ba6000159502fa74080008c021b8bd4262345aebca, 0xd0da1daeb816bda235fe8975fa29bfb50d1da474a6957c9b05b20b4160f3761000d2c5076080002ba474880002ba3b4700008ce51e38ed7ffafc000467a8d8c0469b7cb019a93c170cf0de23d3d72edc763d77002c8a137e, 0x7a6e25deba1700509d200008ce1b62bb6d8c001d83e73a5b1400046010d91ea35dd723436115dd1efa7620007f811823b946bc3335c80008c021e4bf16c8f51a90d0750331d269875e5075cec2d30000233fc7a805dca355, 0x734e650de92d8e000233b1d8c021b21a8d1af65e4b717a9ae340c0675efcde0a1b28a50602bbd6b0f0df91b974269cbab807902cf6380008c021ecbc97e2dc5b23d46c6d492b0b31a0ea066017749b1b40c06d85a71e0a1b, 0x7b2f25b8b647a9ae36140675efcde0945283015c33c3788fc90d9b974269cbab807902cdac6c200057747be9d8400023008792fc5b23d47486a346ec76bbae468017d85b1b40ba4000119d2008792fc5b8bb1d8db1c6637b, 0x75ef04a294170cd61e1bc44366e5d19a72ecdfb493a4001a485a3c81a033a00e92000f25eb8d0164f234900008ce91ec008792fc5b8ec4d84331bdb9a733b1f4921b748000236c672bb1c001b70b1a65e96c600011b46808, 0x71250f4080008d046093b77e200023697010d91ea145282d8da93c63ae331f23a4000118043716c8f25f8e98351a37623a42bba3dfb3c170c86de537b5763334095d00011804698748eddebbc9d88d90d468d7e2dc5ea406, 0x6f40000436475e5dcd43cad30e8761405764de9e42bb3aafadbd000794ed0a23a34acf215d9d67dbb08000086c8ebcbb943784ec9f2c05576ed1f69d6d300002315d1d2fc57a0087a9a05b1bc61a0331ffe92001aec9837e, 0xefd0de7e748f2b4c04c7ace78dc6c2000ff02ce98000f610db650bce933f00006086df339f098e9000046782e55e98086e286dd8bca196040aeb7b6dedcdb23d4748dadbee7ccfb9fb493526f5af9b5800010d90a2b7a, 0x6dedcf64800d859e36400077cf01afb8f2b0f6b613db7b86e3626c2000f7def256d88000233707b8001ee3db7ba959ed800780d7dc79587b4825cabd07a4daddf3bfcfce9361698283046093aa75604f6100071405409813, 0xda6001c66d1da4001fbbf8501b44006ce05fb3f680007f9a2f678007f80af670007bcf7c58ecd000119aeecc000d5365131d97b28003977304c36580008db2b6500071ed51b2bbf16adc36500008cf1de380008ce05c0800, 0x792175ba059025a99aa6a37bef2def256d4a6e5e46a4da8d59b336c162749ae3980943bdd4c048225d3518007f6e6dea05d4acf20dcb74136d7058b8205a875d768b3ac0adf6ed4000e2b526a4000e2b52ea50002c0dc385, 0x7ccfb47782e730e15b3ea66d8db4a1172001a15adb556d8ecb536d50006dcdf3df6dc2c7530007f6e6dea208284eb9dc3aa05e505c2ea5000049fdb9b7a8d99b6142410eadd73b801e0bdc2ea4000e280780f000fedcdbd4, 0x2e400024b66575a15aab5b7a833825c097da5c8173843aadb0e9209752ec8ad172001a15ea0496f212df3059574fb5adb666cad71b395adaa754b94128223a8b90007140560840f092270b90e86cad9b42b556b6339c202f, 0x7a83382582f057025c21d56d874904ba9d1700ddd1742e4001c50150939db3b8af1d19e3516a76d0f53541d50960bc65bae7ce175113c98200000a8496ccd95aa3795745c8578e8d45a9dea6a809632df33a9808164ba411, 0x7cd00417a2275db14eb360806f39bc800014049fdb656a8e6dea374792e782c85dd46efd0d9b77603bf5209b6cfa95d982d7caeb8151d679ef476a172000124b909c6efaa41502a0001255d3796a8d95b3172821a15aab5b, 0x3a8ec1dd1be74c001fdb656a82d92bb9b7a8dd1e402a6f216606142d4ae99d3000790fedcdbd46e8165eac1005f031c29d6370ee2060007f6e6dea37475da2c15b854126e1e1c10000fedb2a577900aa0435416c049cdbd4, 0x6a8e6dea1724ae2d9d3367136d9a083c86f20a82540c81e820b900013695dfdb9b7a81742e403094e74bac013a8ee9b61be820001fdb654aed51cdbd46e8e982ebe605e0ad113f97f4569b305b8020a9ce9442ece12018ee, 0xd9c038001d56d903dfdb5281e000671d56ad03c0038a01c038000466b6d6c0002a7f6e9cba36775212a06000702f6c2f2f4d94d95aa6cc1dee5dcc6cd4aef2025ed070ade4df379001b31ca6d2da65c9e2379000fec05365, 0x728f6de3b79823048073ce02e2c2063cb01c001fe0478180033c6c9702e51edea1823049e70b0d88f79efbdc790fee0604bd9474b51b6d136d99ad974162eac0700e000fedb61b9788e0c1721d708039ce84b81ef25f5ecf, 0xd55a880067780c57f45800010d933b800d84e5b3b0000110420800008cdc608000d859e364b81728f6de380e7b0501cb379773b39fc3f779603800678d92e5369bde7be875e58007b0501cb3b07edb4540b790019e364b81, 0xd53af36a390da7af00039e350d4b66bcf1646e9c4ed4000338eab89d9a001ec6a16c6f54d46d373daf00039a7323ab5480070fad3540007f9acf5380008dabf530007f6029ad6a0d4a000578cb795a9000046d79a8c00046, 0xd8de69a8dabb580c819000f636bbd27a050362b5a2bc0c1fb3f77f00640c800014ddb6b800744f64bb6d6000e81eb975daa001fe6d4da80002c85e801b50003d8761a2f673e6d79af0003d8d9da6368ea1823049d73e5, 0x7d5a4415e9475fa576095e000118246c677ee541821b75ef48a0e99710e20003fc08c95c23b776f0dc75cec672a86d10bf62b2fe1fb82cdae001fe3ca4aed91cf15edac11caf0007f81657a400dac0036aa567b2e88bb15e, 0x1a26db61b77bef792b00d000fedaa360728e6db3b5c022035b338205a0340038a02a04408800792f5c25bc87ca87817bf27d4000233fc79495f6215e3505df46bc9dae05e0540b090e21ca355d0da1f44689d14dfd0de8e, 0xdb0000233ca4afb115d3e5442f9dec6c76aa044dbbc970c3bdcc39719af780004644295f6235536ee185ab5d7f6035b6bb505c044003fb736dd1ea04702e12c093656a8f21ffbe54ae16417a217d5b15b069a79c345b4ba5, 0xc499d756ebad5dabf5868cd66e1cad37e164d61a9144717b65d38cd7a302c23b87000132073c90bd04a088eadb2001c3030756e01d16d9732e1ca0baf0b217a094111d4e1c006b4d6a5075b3af0b3b64000cf7004c457b98, 0x7f8579e52577bd02b6d0476c86a36be8ddb40002315e7bcf292bec4792e79e79a84ada35d3ebe34efadb121e7caeb8256d83ac515aebb47b40b1c3b77db40012b3bf71edd057a5781a6ddc36aad6e0c110eab80efe1fbbf6, 0xe25dd8eb1d6000233ca4afb10af6da817b5de4b9e7a26a12b68d752f3cb9ebe34efb5b0a1f7caeb8151d52886f4a2bb2058de36db570bc2ce094116ba3a857b89288001b3b6d289b6c003fc4ae11db21a8dafa376b800, 0x4aedc5ea0b515ed774300008c511e5257d89b69aae86d0e6df44689d1486dc33eedb887c153e57dc001b1b5216bb70000464afb11c78afd8db1da9221166eb9c59bbdb4000af40ed43b5c003fc81d0380005e0980c1f315e, 0x4aee79e4944d88bd1f3ea1436164b9bd27a9a18243aa757a65a93cf8046dc593b7712ef4a13ee000ff0233ca4aee79e4944d88f45d4a5679efb97a3e7d430110d8592e6edde93d4d0ceab4cb5236e2cdddb8b284eec00046, 0x3acf8cad3f87060ac67bd46a4e0c003fc08c95de7ec4436885fb3e575c758dd3ad2b4fadc102b164f51a93ad000119ddbee7bce9de525779e513623ecd8e878ad3557186ddc600070c2d76e3b57185c9c60007f8119ddbca, 0x442511ef3e575cf3ceb1ba706db5abbfb19ed49c1800058129ab352164e0c0014479495f623bb7dcf79e7a56706d89c63e5442879f6362001b6025352718001fe046776fb9ef3a7288f292bec471886d10bad7ecf95d7174, 0x2a02c05800410ebb6b82c6d3030af80008cff0a23ca4afb11e4b9e6c4f61f3a1b44257de93f87efa64dbc050b3a85f2bae706f452b1bb79f03c2482c6a4d5c5982c000119e5257d88d89ec3e7436f4b4c9b773c57dfbbf8, 0x6c4000afb732be001b795f001b0805819000e59bcbd8280ec345eceda3a8b456c0d13a7b4469fd3baf755ea3c49a9356ea56b5abb536b0d19a9f546bc8181335c3cada9001f2bafd58064a23527503acafb8b77a02c05800, 0x779005e7222000e9d2bb9d74ceb5d30007f6db1b36ca286e101795b05c5c8069750bafc9d68007f6db5da82e05c001fdeca136d9db6edb74c035c205d0b60bc16bf274c000233d474e003622577180036168970600361688, 0x161b2f663fb05ed95fb38c2e4888df3bc79c1260085c054d9dce97609200023049092001ea09c7d4d952bbc8096f9a0082f092eb8eabba6d882424800728f6de48b0d97b31c0be6d9c0bdfb1727f6d9511384d2ee99b902a, 0x33b20afe9d6c4e0cdf1d5000503451be001b0807678d92e04df1406f3b3b6938d7cc4c44e35a2800036100ecf1b25c0849d722735c6cad99b48df1be001b3817be937c001fd84c7b8f2b62257138001c0b947b6f99e4ece, 0x774e35de3557b9b11f1800d0ad75aa8b4722dc1aa80008c86f63b866aa6ddde0006b4e18183bb001b2f663ba001b336593171a001fa3f67eaa01c08002bede764379000755113726f2001dfb95060dc8006a00b088800676, 0x7a0875e93f97a602400046d86e6800008728e69b013116cf29eb0d1d30f9b6735571cfa940a1d7f2e38003fa7eaf4df50007f8f9dfdb907ba0ac183f97f4875403e07ecd5763b55000d95aa0b67ce001cd399162e68001d5, 0x18001e56b181cf99eb05e16c000043c0d3ba2344e8a72ce45aabe7794dd5fdecc0180012b3dd2622d804bc0d3bb33443fbd12d97453500120012b38e16cf2b588087bad8065bd6d46e6874ebd012f9b4f80cd9cd54a33ea, 0x2d8061467930335c3cd28c0034c1777aa5180036373ae9c25bc9d30175ea8b6000d91cf40cd70f34060004acf7404009019a95b1b76d40d69c30307eefe10e809000959eeb8e01802404355444f9dc30b6778fddfc21d, 0x794030048b6098d40583636aaf25e41772ee00204c08574d54006c23a4d40000b22b4e8dc00b316c001d0b7e1642c8001d5ceef29b284c7f6e79dd009160030003e17c0024048004ac024060b6351a34a315d2e65ddea809, 0x2ee000eaece6f25ddfded005ed95bb049054e3815000d846ddc7000d85a7744689d1402dfdb65436f24b939174cdb41504a80300de702a000dd6063e96ec002066b86ea000eab79729b39c0ecc71aeeb653bb060fe9fcbe3, 0x8daddbc8003aa0aa0817774ee05a9a81436de5e5396196e35a98002ba041cb0007025ddbcb6b0b4eb9f8af46f20036105a0b40002305a0b4001d3b946bdb31e38ed7e0de4000466bcd78003fa7f3015a980002eec5a9eb9, 0xd32da9b43d27b4824de1ba72ad850dba473e1642f04c825045cf174282eadb40006dcdc33c36a6d06e9b700008ce1dc380008ce3db23706c6f236339506086dfc3f7daa875ecba22ec874000cb6a8131d88007f9ac9cd000, 0xcebae8659d270ce2c180b37f0fddd195a1d0001cfb6f6e79e73d3bf0b19ec740cbbf8179c5c128222ccba3a31d00000abbf6e0825d23b070c3a07400002aefdd78307b503762b9f1d0749c3370000e3db7b736dcdddba3be, 0x6eedd02c67b72a32efe3a40bd04a08974746e00598ea6b0d5807858000e3db7b736dcefdb43774106e9b09436a43a05aa5737b035c338b7880c1108b37f0fdcad3ab738e8807ed870aebdf28ed01e001dfb7473e3a35bc07, 0xdb2ea466bcf81411c7400071edbdb9b6e77eda1bbb7473e1302c6b71d101dd1e75d7432ce95fc70ce00180b37ccd602f00f825045ab0ea0b00035bc07cebae8659d270c0c1fc3f72b43a00039f71edbdb9b6e77eda33ce7a, 0x6ae569b4ba06fce24a382b0001180780f000e3db7b736dcefdb43776e8d842c0af4af034dbb86d55adc18221d5701dfc3f77ed8933a95ad5bae9d5b80d5dabf5868cd663a1ab39901fad1d7384d6a3b059eb67b216407800, 0x445a8b55e24d5babb536b0d18e6b53ea872aefdb93b1818fe1fbbaf79502a05eb874bab1c421d70e03c1580700e001fe00700e000233fc058de023c0a816f7b6b6b8500fa415baf288f292bbd75e616decb52db9a7059b51, 0x60e39e5047000119db1d2060000eac102ee020aebc96bc01c07ea472c0ac006c281a03c006c200e01c0037980f9d75d6a4445a8b55e24d5babb536b0d18e6b53ea800f9de0315d2b2d64e9eb87c801c0037980f9d75d6a4, 0xa9d3e772eed4f47b630561634317871a0a8001d505411c15ba7ceed4f47b526c6161d5baa6f8e18742810b00002cb591d0bd075942716ef4760e8000021d73e578c75c74000d243b5d7059000567676770b000208177, 0x2ea000151752ea003613cb2ea000153f32ba000151d52b2fc9b31752b40002e85b7e4564001d5d9451c0041001c161ba89c1d6e31cebc8d9057c7638d0b85d8a1144000755b3942000755aa0ec000755b28eb0000a9f3058, 0xd85a78ad000281b00a0000d9003a081442ea5e0af9bd0b0575048ec1d651dbab8471ae314039d790568a2000054ebcde80001d0404e0582f0003643db01d040af8586ea270760eb28ee35c63c873a568a215d2eaa034bb84, 0x77faf4e91d3d4675d0eb516a650000222d50efdb93e6d3017a08c12d53ad75b3aa7565d1a9800d85a8b68eab7ed89353eadd19abb586a66a2002063757fe874000afd48f2b3d84c7d075c0005ed31a84e9800d84df4e9000, 0x7a287dab800576569ab0002b4d4de8aba2b4001e7beb43cd4c0025643ef3df6aba2b4000a0358166e49c9931280000ddbb5768824a0000054754df406280e0df336200fa74038000547574c00e37c501c195a6c5a7f4e95f, 0x7f0501e9a216caf2859b921684c5ab3a86b2330263e46c9a6cb98ed7fe2cc0021f166e4898ba8169b10a039e792d4dab8e9090d65ac80043efe12b21b7a79f9d0c118245d1acb586a4515e13590002cdc0392262d64003ed, 0xbc131e4945000d95aa3bf16bb305a800443b1dde0b5d985000025643efe059bfb014d940938f44295f621b7760ed4b90115e9a69ebaf31660010fbf84ac501e9a21794d95d08b3d98d61a936b784130a29bc73c2cc0021f, 0x6f05a385168000eaa204ae32c001d5166fedef814280131e502c0002cf68ec4280f85d18b573c0b1e4b536ae1234c14582304809baa74287898b6f444dcddc9413b2ec9be814cf6d60658b2028003663ce1644c498800, 0x5432c98800772ee0ec02c196000eabfb058f71e46a1d30ebdd22097600b0001d57f60b350e9875ef990489c1682d416000d842d45a80071a2d7648afd48df5e567b098fa05a8006b4e19d20b4000fedf282c1962d1a902c, 0x2ea87f660b4d7e880001d51682d00038dd4887c003fb3b23add3b5028a5d5d821b3b2001ec1456a834477bc928a000eabe73b2000153853b0000ea9b873c505d53ab0266e0001403b05d0a00003aaeacec0003aaea8a0000, 0x15b300a21c02200368bfb014049b2a214afb10089b72e40b80500074f0300bbfb024e3db2a21023b157a69a5e6f5dac811000fedcdbd405e879f93590007542f0ef6a8d5c0069878e5dc2d353001a75b138337c05da81d9, 0x806f38a3000d30175eab59000e40dd3cf4ae0020817774fa91c6a210000a91022000005f3dc0c7d08800002a3ae75c001d5444870001d577e6dc0069d6c4e0cdf220818161a9b57d4204408800054044088003aae51e43e5, 0x7caeb9d694603002c00365436ec3656cc6a8e50b93c46da0b9da89b70895c0c6d374db3a0784ad9f00601bce0300004dbc90bbb3df2ece81e129e7beb7a20600c0001603bde4a57001b2b6609b6d903c2525728cf9dacc01, 0x290460917416600140ed11ded95e515e5e8020080146ac331ff8140003a74c0101de000233b7094000ea81803000074c111de179aa018000e1910b957601600580b001b0b4ee88d13a2805e7e0bcbd1c338d2e4db41709b, 0x43875c2600b7519f9ac02c0580001502c058000eab8f0300000895fd90748039b743875d1004c0162d02d67e031048af0110000a8a315e0007540721b6cafec2567e5e6f21f282c16ad63548b316451800281166e8f688ef, 0xceee7826354000fedac3523ae881113894aea04003586a450d2b8003aadf9110007f9b65100003abaeceb800054757698b0772f39110b000001d0d8eb0565c8b90003aae90b9000d85b145a000022e50af818d90748039b7, 0x1b7035a000d65ac80000db7dac800dbc01803000c16d5b81f0500dc1803000dfdbff81356001b8732303000c0f9d9d60007574095a0000a85b0b6000755aabca6a0569d71d6d9a2d9f58b6000fb5da1d63ac00075bca, 0xbf45f8bf000bf43d07a0007f820440800cb1965b73700019b73732a6dc0032ae56caece1b4800c45855b0b680017e97b361000ff0318630017e8318630019b73734c6b40037f715e2e0178c005001bf802805000d65ad359, 0xddee2000006684e1c0000663cdf80035abdadf2f8df0608df4005edc22bd5be0000c6de5bc800825044a03686adc0db4b70102dc9bc8007ad04609372d49aa4581121e8e78bf195826dc8003940184487a17e32b04db9000, 0x7320000333072c0033766d00ad59bef036fcdc1c9393000cdf17b87692e433033c7240037db88de2da5c7ef7c94e40006f2debbcdc7800710e3dc4000df7bf1c7800710e2000388710001c438fdfae20006fbddce3c006fb, 0x1b08031b636c0036100627eebc0038a27e4fc005fa13a2740002a7d6ea40002a7dae8c001d5700e00001d5746e7c0037e724e700066ccd59ada639a000d6b3766d00ae4f0ae1462b845bf399724dc1c9800df6e59c3e2f, 0x7740000321a434000a4149702e04005fa2925240038a29052000015714580b0000bf44cc99800bd704c5d09d7630c6ad23e76c73a723b7001b09db3b60004f09eb9a76c001c513c278001d79b63a3395d8800d84018e89d1, 0x164000151d516a2d4001d51642c8001d574295c005eb7f6d550f807436f29cfb80440889c4a5716c33db1ba3286eb8adba976e4ccb038177764ddea19a4250c006c236a6d1cd3bd00001d0d1b6774eec001d62957f691160]
private def c_0_1 : List Nat := [0xce99cd78b4ebd6448ca94302695c592221d475dac3ae16c338ae3a97462d6098ba13aec618d5a47c73ddb4e4026000679cf71673c003aebd601c999607022d5ded934346d9dd0b500156a909b643164c5a8006c6d48590b5, 0x756513b7000018b8ba1000e280a9712e20032d65b6dc75c006f260cc3aed143001bbb780b200017b4c1d343a01dd821b825044af355772f58dc1d86f37c6f666ecdabb5ad005734fed0fea9160e78a03696e020598b9c, 0x79a00003239472001e53af36c745e3a249caf25463cb0007567b3c90017e9122240007567ebc70017c6fde23df62cb81b56c2a50f3766dbb57818736ec9fbd19e6f6deef18001a625cedde10007f81a835000742399dbbbf, 0x3526a4006c237e6fc000ba13b392198427aa00361138270001c513827000218c1313af4c006fb314648ce4fe79c0000319c338001c519c33800003192324001c51923240000318a314001c518a3140000324b49600003241, 0x3b0de6f8dfbc47bec597036ad854a19d7280e78c28fd6b58518adec7279bb36aed00af2af59d678ce7042bcb77e442ad3bd220002f5efb7f687ec99b6472f3525d5a76cf39db9107a64e1eac1e37e6a672433084440006c2, 0xd523f4a00b073c6177d8b228675dcb3bf0d4e4f3766d5dae685b3632b4eb9e15eb2204ccb038177764dde8a9ab5485d782778f08dec0130006b4d66227b0003611ac358000e9e9843a17a08c127ac6e1fdb5543faa4580b6, 0xc28f747e98576ef7800315c4b8998a3dd0019d339b4e7b60033766d00adf9ce3996e0440003fc0be17c005fa0be17c0005ed30ee4e9a1d82304803bb0436f58dc1d87f6579aaa1f6f37b1ad013e06d5b0a61562b7c6fde23, 0xab4ef5db593472f85dbcc4314f61f3be986c1c5f50003aafa5f480026a6b67c3e90004d4d6c357ce000950aece8f84005eb266581c0bbbb26ef50cd217c0000153b2764000881a625cf6def356e06da5b83317be001ad615, 0x7279bb36aed00a501f510113e4005f615c42d5b81b696e0cc739af17c0f2ead3bd39d5b880000bd7a60e9a1d0bcec003c128225790dbca7f6d550fbd6d522c140b8019ee8dcfdfbc46ee4dc0b66c6569d71403b0efdf03cb, 0x2a58cb180026a4d3113ea001b089a134000e289a1340017e8bd17a000d6af5e0fd3074d0e85e76001e094112bc86de53fb6aa87deb6a9160a05dc9b816cd8cd3b8019ee8cad3ae2b6ea5d939f3b0de6f8dfbc4604c2fdec, 0x6c6569d739e280400c297a7d4534c3615c3ed58b1f0327eda5b8331ce8bc5f6554b14745123ee200000eabee7dc001e54f69ca0cdf700036c86a92bec001b080313f27e0009f97127e000ab971a4a5c40038a2ae55c0038a, 0x6adc0db4b706639d178be030d569de9ceb275b90d3e17b027e5a100000ebcdb1d1792619119860013a2b116330c001ad60f0bcec003a1b794fef4c1d343b04a0895e6aa87deb6a9160a0409bb9370761bcdf1bf788ef60b6, 0x1d19f03e100190f2264564cf800035abd675b07e983a68742f3b000f04a0895e436f29fdb5543ef5b548b0502ee4dc0b66c669dc00cf746569d715b752ec9cf9d86f37c6fde23bd99bb36aed2804017d3dd62aa59335f7, 0x7f6d550f95a75c571d1debc1f7ef1180776086ca68f01fe27c5f3f05f98219060a30ef2ead3bd39f5b87f8003ab261f8000bf43c0780007f687c03bb0436eddf514d2c7311f658a3a2fb91214d000ff0310620017e831062, 0x9626fcd4d6a1d40000381a414f8ab50312ae001fe031062002fd031062001fe01a034002fd01a034002fd0f21e40000315729a001fdb5543e569d715c7477af0780776086de50ff5f4a59f8186174276ad3bd39f5a87f800, 0x662c18891951039d339af116a3a856d9377a2a50c55a75e745f70ff13a82a580ea0017e8d50ff001046092f1bf788fa2be10c4fedaaa1f2b4eb8753802b8e8c03bb0436f5b548b0280ee47fbaf29a62aad41a77a73c79157, 0x1fa615df8b5797569debb6b268e4c33de988629ec3e97cf0d8388130004a856e7330c0010ebb000e86de53fb6aa87deb412823aa45828119cea4a039e6c6de6f65f1bf788def910cdd9b576b5a00ae68ad3b96adc0db4b70, 0x17e3102f81d400181e646b2ca4098b5000fef4c1d343a179d8007825044af35543e86de53d6d522c140bb93702d9b195a73c500ec005cdb9b9ad2ed6f37b2f8b93bf788c0985f220f7f07deb20095d110ce7523ab0abdd, 0xdae4c5eb1b829696106265c2261cd52b737ea09ef3ee7e6001d79b69d0fb80002aa64f78001873548755b8000556b10e80000c9f8d500000cadcc380071452ca580065ec588062f688ce9c8186000cbd8b62f682ceb30100, 0xdae130b940ecfd04a0895e6aad41fda1f7adaa4582812626e05b3632b4ebb981867e6df0c39aa7e8709413f556eebcdb14a415395fb0000554e1fa800d84708e10000556d5fa00000e86de50eb0985ca0767e825044af355, 0x1d4be18ae21800001aabf65189815bbf8001bedcb387bb6fd8005eb3ad7f6fde23c1e01d0dbca1d6130b940ecfd04a0895e6aad41830b56637b194b9a1d4fd9fbe266282d400622c4ac19fb8003ad7daf65fd00e86c75bca, 0x1bed9433ac5f024003fc12c25800399134df992f3000b809acb033464aa03c080001a87e98583301c006fb7bac357ab05bb7010003693ad7f6f65f67f100200b2f804df1eec03000e5997e118040032d65b665004005f8, 0x2bcd550fea9160d51a86d72626e0ec140c233d997b280274c800369cb596e00e73bd387cd192a12cca98a407c4cd5a4c7039ec003983596d303708e7060b03f2d65bcd3b9999498001b8607c0f001b937140f000c5a04c0d, 0xc1e01d0d8eb795b5c2617281d9fa094112bcd55a83fb43ef5b548b05024c4dc0b66c6569d73543b05005ab6980701204611a659d3109a32542598a407c4bcc1ab40de062d40036900e86c75bca81d9fa08c127acfec26172, 0xe86c75bca81d9fa08c127acfec261722bcd550fea9160d51a86d72626e0ec140811846994f6650e6809b3b68300f31661ca0d118461f810002ed674c42d0d7c403bc594184d32000d2f30e6269500c005eb3ad7f6fde23, 0x6293d80060fbd675afec0416b782ed0074363ade56d70985ca0767e825044af3556a0fed0fbd6d522c1409313702d9b195a75d022f65f67f100308c01664d059439a67793f30b4481000307deb3ad7f6020b5bc176afde23, 0xcb19659c5540017aceb5fdbf788f078074363ade56d70985ca0767e825044af3556a0fed0fbd6d522c1409313702d9b195a75dbec59408de450e7b7306add1781be16b303581b7ca70fe204000686cc58fe2ea7000312e26, 0x1bb6ebdd7000f8002e336b2c7d81e0b0019732ee5e6957f000007436f287584c2e503b3f412822579aab50686c0f3235967604eda800aa9768eb5f6b157e0754005f0c558962d5ff829bf327c676b000658cb2ccac5000, 0x3646c8001d59f195400168c87913250009365a32198ac893051cbd886f914006c2c8991000558b206cb22000d844db218007144d89b000714054b416800063084c9bc66000eac9b936002ebdfbc47bedb4dfc61cc1aed624, 0xe28c11820008b117d91c8a00317ddabf788de50eb098d55a83fb43ed8cad354d5250003e240d43f4c2b15624c3b16e62cc2ba31f633c8a28c61e4acaa89116591ae46c90a03dab24e61c0628624ccb0381a40c48006c2, 0xd537ef11f457c2f58518b0794d297462d187916b62825239594a0c30017ef11c12822501eb0077d3954bd18030458ca5d069d44fec228e496b51603e29cb66505e560017e905a0b000055602c00000196a2d40000556a2d4, 0x9532a4001d5a05408001e43cd5672b800d84798f300000e86de50eb0985ca0767e825044af3556a0c7d81e646b2c5c09e5600104a08ae8bf788fa2be11d6fedaaa1fd52f29a83d6146427250c3186002094111d6fedaaa1f, 0x6a0a045b1d8280fa72a9822c652e814a927f6112591ecb8b5123ad2b2764c000155a4b48000074363ade540ecfd046093d67f6130b915e6aa87f548b06a8d436b931370760a039a0266844912483b970003fc124248001d5, 0x825046dae61cc4ba2fe3d67f6130b915e6aa87f548b0b2797ac9800794d4003a945eb5b32ea87c88b516059941557ebda4bcbc003611c6cba002dadfc00e86c75bcadaf03b3f411824f59fd84c2e4579aaa1fd522c0989b8, 0x6a8502c9a3935e8432f489a6852d32c9b17c3e2b6ce808468e7de643221e037c1ab26001fe06f0de001fe0780f0000eacfb9f600015534a680011c237735978006c235e6bc005fbc4783e7b7457c395803a1b1d6f2a0767e, 0xc8a30f2b657b265f0b464331453b25558a688e5131ca4c5396cf287186003611ca394001c514e29c002fd17c2f8002fde23c1f3dba2be1cac01d0d8eb795b5e0767e823049eb3fb0985c8af35543faa458131370d41408b6, 0x19d339d8a6240005addabd783e045acb6b7f201e0b00e86c75bca81d9fa091d6bc10472cae1aa8da6fedfbc46130b915e6aad41fda1f7adaa458281dae4c4dc0b66c6568ec14030e6a9a489a6fcc4a7b7457c398b30ae8, 0xbe57f6fdd93c46c0cd189680f82f35626e61d17a6be1e9dd1f2b331a7178335b2ae9396705800e957f3358003ad7f6fde23b26be18a625e61d17a6be1e9d95998de0bc4cab35000e9eda72b000be98697c60b0017eba5d93, 0x2817af079d6bfb7ef118b5bb578204369cb355170dacb6b00c61b123464a84b65c6b382f354076f93d85a800bf8fed9d095cd598b30ae8cd40032b48977b1acfa9feab39a8006c200c7f8ff00049690ac8e5600183ef59d6, 0x5126fe5fe6a0000aad4da900075705e0b0013f65109fc160013294b76f6d4002944cb022d98000556ce04000c4b899838c300001d0dbca1d6130b940ecfd04a0895e6aad41fda1f7adaa458281dae4c4dc0b66c6569aa1d8, 0x2e503b3f412822579aab507f687deb6a9160a04989b816cd8cad3ae6a8760a01a325425a038c36f8d355aa7dcd79ac00007436f2ad9e6a81070941537b52ef50556acd600015537a6e00003a1b79452d2c5b5c176a4781b6, 0xce0d333a800bbf7ef11e59cb001d0d8eb7f6f2b6bc0ecfd046093d60985c8af35543faa458131370d41408b66c6d50ec1406259aef65f669a6889458a6f99a461b4c0d43f4c2e6f83024b36000bf788c03a1b1d6f2b6b84c, 0xd0fcef9f2f75ee0039df3cd0e001a69a22519d60e892d0c002aa5d93ad8b7265dfbf788f2ce586d37b2fb34d3444a18dd8abf0bff3a892cec30f10681c8ac1d8cd6fc32a5342800c1381d87e810001a87e9858319d80066f, 0x1cef9ee8900001d0dbca1d6130b940ecfd04a0895e6aad4009df26b2d3370ee3cc7b96c56e6d0c002aa5d9c5b932efdfbc479672c369cada14d192a12d01c61f457c2c7f43688698c66fa6815ffa14005f2c30bdf44000, 0x436f287584c2e503b3f412822579aa987c5b77efde23cb196570bfbdaef590fea91604c4dc3505022d9b1b543b0503316615d1a174334d3444a18de751259d861e8a632c9af9e095eac1f0ce6c001a0703aff61fcfb44e8a, 0xe60c727b601d0c002ed007436f287584c2e503b3f412822579aab50bbf7ef11e6c67f00c09dec61cd65a1e88dc3b8da66e5cc7b9ac566c001552ed5d93ad9b342decd0cd0f3600069acef3ae85001553265d93ad9b1c3807, 0xcd4001b4dfc720cf5a25d9cc15508a19623e67b4d881839a70003fc11ba6c00331bb4d0efe6f28062caecd54d3200370e65d1e00311dfbbfabdf139d6c44c16efdde673a300065acb6ce3458006b2d0f70e0cceac3a06c09, 0x5022d9b1b543b050009dec6b3a1b79403ca1a2dcb68c65da3cd192a12d01f4466a6577834e000d10d31acb9e3b001d0dbca3acbdf12f30931a6747e74ce69f15931681ba719d62f65d77ad9e6a81070941537b52ef50556a, 0xcd9bec5969c69a68894675d3c249cb2a3d189d33b611bdac1712af7bfaa252f5a3cd8000155a3b460019dc03de59432de5a671a780066cdf62caed0074363adfdbcadaf03b3f411824f58261722bcd550fea91604c4dc350, 0xd373a892c5b7658d9d6bfb792fde23ceda7f4531964d7cf04b0161ee6712b7cd40002f36415ffa7c0033fd0b9434e00000e86c75bfb795b5e0767e823049eb04c2e4579aaa1fd522c0989b86a0a045b3636a8760a05da, 0x6c6568a06a2d4606f525443607c6ae6a513ba880042082a4cf52800d846c0d80001fe4ceae43347ba9000007b2c8453755c1fe276585443e3a8c006c23e27c4002a038f5107f933aef3911eea2001b08e39c7000e65bf6a1, 0x503b5c989b816cd8cad140e60d5b81ea1c237b5be305bfb7fb2d65b3acb1570ea2067a8ea20ff2675de19a3dd44000d81f1aefa944eea300001d0dbca1d6130b940ecfd04a0895e6aad41fda1f7adaa458281dae4c4dc0b6, 0x76cef68281900075682ea800075656cad000ebdd094d34754def1dbd4e002fd1db3b6001a6e75636c5f1b6a6000e6750ab7c04c9752000c458973b6a3000da403a1b7943ac2617281d9fa094112bcd55a83fb43ef5b548b0, 0xd52760a0007d4f2b75512a15801682a2444d62356af16359a757000b056216a6ad00001eb5d0555485355d050000aad2eab0003adfda1f00f2b4950acd500650b247a0a3fc4ecb0d54002b5d6855541400006554aa800019, 0xbc8c3d6733dbcd7a6f9a894bda9353641d5dabf3a2f1d60868db23979a92ea9bce3b6f629116058560b58d73536a6685a990000194da9b000aa95450bd62002c43d844954ce8bb1abe58358000dfd80b578006a83adfda1f, 0xd5c001acdecd11895a673081ba8747c98663a90000b5cd801d0dbca1d6130b940ecfd04a0895e6aad41fda1f7adaa458281dae4c4dc0b66c6569aa1d8280d34d132d2519d5948926d3bef4e6a0d4588b51e765ef3db135fd, 0x71465ccb8002ce35a0ceb6001acd93eb5000cf98d641d66001b4b56e07cc24c6b1c1bac800369df6c1586c01c5f9a5bf6b100175c595fd5ef7f9acee1dc78333aee528703594409d5dcc2ffc015fd9d323b25d6000306ee6, 0x8079435b800bfa75aecdde5ef75c2635566268c9509680f88b46627e60c354a2650dd03750e2fd64a79366b5c6cc7f5b59a2d0b51692a8b377513aaaab76aa00002ab776ec000c7540aa25699732145d54000714640c8000, 0xd6fae97be6ac4ba87986bb0017919ee2dbb2c6580affc90c7f20e8ad74001a6ab54fb6a7580006b37b2ebdfd5eeaa19cea4662fdf70f30ceace98b62f55000345b39d48002feaf73ad7b2ef6a4d60cc5546b7550001b4e86, 0xbb5a21ce6e6cc6d11ce000df78a71480000e86c759727941320767e825044af3556a0a6409b59bd82d7366d77f687deb6a9160a04989b816cd8cad3ae6a8760a05fb51297b11eb0cebb85989a3254259b4ea480fa21a65f4, 0x6a99b14c813551020e1282a6fac0da20aad5afc006c23686d000390c98cf75e800674d037de4c32c001acee1dc7b959cea422865aed881674e72fe390ce99cf5e344cc04500011f33da6e0e6bc0017b1c3b49c52e4312660, 0xdcbb99a66635e37d0409952257b19b95a75d79730af758baf1fbebf4b098b581bfa994b4ff2f10000aa96d2d00001d0d8eb795b5c2617281d9fa094112bcd55a83fb43ef5b548b05024c4dc0b66c6569d70b54faad4a01d8, 0xbf788d83688699b9afa6635e2cf5a262dbb2c717fe425e20005a8074363ade540ecfd04a089402e5b5c9884c7ac6e0ec3fb2bcd550fea9160d51a828116cd8f36299026aa35db59dc39d48a196bb6ca2fde2360da235eee3, 0xd522c1aa3505022d736299026aa35db5916cd8f70e7522865aedb285e2da48a00016a01d0d8eb2e4f282640ecfd04a0895e6aad414c8136b3b873a940dae4c5eb1b83b0fed0fea9160d51408b66c79b1546bb22865b71ee5, 0x2e503b3f412822579aab507f687deb6a9160a05aa6d72626e0ec14016b9b14c813bd8aa35d914662da77dbf65e37b6edb2816a0036f33a6857b57880000e5c90dbca1d703b3f412822578a06d7262131eb1b83b0fedaaa1f, 0x2806889469cd4c24b506a2c45a8f3b2f7d5f79350b4567b99d4c8006d22d403a1b1d6f282617281d9fa094112bcd55a83fb43ef5b548b0502d536b931370760a034d0277b15432869f96b2dbdbcd6450000074363ade504c, 0x985c8af35543faa458131370d41408b66c6d50ec1400277b15434f34c4bb5b896bf77b711c07d119a9a66babe8aa0006756d22d403a1b1d6fede56d781d9fa08c127ac130b915e6aa87f548b02626e1a828116cd8daa1d8, 0xcd4001bf31de618095400016a4514ce7569b7b1a7b317b645000007436f287584c2e503b3f412822579aab5065204ef6359663b854c80016ba908a299bd8aa1a7bdb2280008a6a416a01d0d8eb7f6f2b6bc0ecfd046093d6, 0x711bc5b4b8fc4b8997bde1dee30d87e4bcc6001fb36969ad6af6359d33b8771e0cdcae72edb2e66f766ed40361da21a66e6cc7629ce0005129790eea0000bdf2fdf6c40d3b4e0007ef89b2fe6b00197f3030fcbe00376e4c, 0x6d3aeaecb36aa976d94b0670ee6b31ab24f8962d89c21792d05e000bf788da7dec2bfb2003a1c72a6a8e967b01ef28c3b48bb6cbeed658cb300d9db0e73430d5927c4b16c4e10bc969ae8005d770f76dcb336bbdadc006fb, 0xe871ca9aa3a59ec07bca30e5c82d1b765ecdaed658cb376601b3b61ce6861ab24f8962d05b15de709f8c12773045eb3f50986e35d00000c38c7180002a38c71800d6f7ef11b4fbd857f64007438e54d51d2cf603de5187, 0x5041680039cbd6d3ef66b77ecda4afec800e871ca9aa3a59ec07bca30e5c82d1b717838f5d5db70ed0712663bb496194b9a5649f2d05b15de709f8c12773045eb3f50986e02d0007ece72f58bc1c7adefde2369f7b0afec8, 0x69f7b1fb369bb6d06ed329734e1f12663d6e57f641d200e87007e7b72af28c39aa4f8ac82d5a737ea0ad8a0c296fba978bc36939c2d000d844f05e0002bfb2003a1c72a6a807bca3a59ecc3b9cbd7adc2d20a290961d8db1, 0x7ac6e0a03dbdc7830c39aa69fb95835ec65eaa317b41674d22ebe6acd7a7357333d41784eb05a1c66fd413f4296961061d27dc7480069d6c4e0cdf3944366a8063de2827480000743a828a4258762fd6d89c21c6001ce5eb, 0x3aaf91f20006ecfe9fca806ec001fe695cf6001dce7b772001fe694cf6001fe693772001ce6917380000ae90738000c61090e90690e0007f81d03a000532e6803a1b7943ac2617281d9fa094112bcd555927c6b22d76b931, 0x3acb16a2bf40b47fd2c13e0b4002edb87c4998f4eb627066f8a5b502ea831ca37fd1ce71dce7bbd8fd9b4b41bb4ca5cd2b27f286cd527c0194bdef13e36939c9f0002eae1805a216eb03068b767c876130e963ef4b1fc800, 0x2644c8005453667febcd4c44cb52c73f90017ef119bf50ea0944de13acb16a29b3af28911356c27c002fde2300e86de50eb0985ca0767e825044af3556a0fed0fbd6d522c140ed72626e05b3632b461cd56a01c7784dfa82, 0x6a499579aae6ccee8007f2048d49322b05d2bc8f23626cc53cc5378000eacef2e8000eac8e2b0003611dd264000993be780f4099bd26be049d5e8d2b0d8da936b7b5b29049bc72bb11d267ed31046091747540480038a, 0x2da1000002a0480900004004965ed2853122fc412000c5375f17ddb5f877400007436f287584c2e503b3f412822579aab507f687deb6a9160a076b9313702d9b195a3acb14de25eb30b48ee9bc000776a29b3af3639131dd, 0x1e507e570207c43001d9cba2e080003fc0760ec003fc04008000648c921d5df00008cdddaf80008cde1048007f8198330003abbedb4e29bf9070bd93b14509e801b1144000234302f6000eaca62da001c517b0a6001c5015, 0x73d7ef11b067cc03916365794048bd1739f0bd712e26cbe0835a03b06074c2f0cb040000bbbf1060bd34bbb8060000df3e86a2e0f4eb62076000eadfc33dbedb4dd7bf788e8022c2826c5c291f14419840c35412d7ddf062, 0x6a0a045b3632b48709f1bcbc2978eebae04966169040040288d49329c955f2f1b3b1c0800035507742ce8ab97bcea53f8a2000ebca69a67bc0ec00629bae14cb68a30400800002a040080001d5c5375d7e053a01bedb4a46, 0x1b08ed02400175c03b90532e68e9331bd98a48034acd42d7121724363ade540edaf9f89884c7ad04a089b83b0501fd95e6aa87f548b06a844840995bf9af34e61e666cbd3e2b25d17ef11e6be8af85a75f862d8e59085a, 0x3114901000016ad3afc5ec00e86c75bcadae130b940ecfd04a0895e6aad41fda1f7adaa4582812626e05b3632b4eb9aa16057ab006003b14432cb8188b366f80073000e52d063c7caa8e4c4000714620658000484caa70c0, 0x102f59fda1fd522c1aa14032bb5c989b83b04485ab505022d9b195a75d7f2ebe297218935e5fb62c40335e9cc46d2974745c3d9a9f0b4e666873105f8c72c842d13e3797852f2f50405815eac037c300e103b144ed865970, 0x2257f335ebc378001bf2fcbda4f80008132a44b983e0c44871836af180001a7b31d1e1680029973474998dec65e0819d62f62cc77986afc44c18100003a4cc6f632f532e6803a1b7943ac2617281d9fa094112bcd555927c, 0xaa0ef45100019665e1dc440c4918005f669d7e0ed345cc37935e1dd0018b6ecb215ff903456423b4002fb34ebf0bc6f6ddbbcacd99e34539790b16aff3a4002f5b45bb2ccef05e167272c00649c90c60df000c44c1840995, 0x5022d9b195a6727753d2acd56d2c48a90b2e5b06f41c520001c50152d85b0000eb7f6d8daabca2c0b01230a257aa62a83d83c961a3465e275582832905200036113a274001c513a274003611cc57a001d70071446a4edce4, 0xb3cf6108586ac891c488002d837a0e35100008003a1b7943ac2617281d9fa094112bcd55fbaf7bfa2d48a2997359c337940dae4c5eb1b83b0fed0fea9160d506013e3a4a252f2b7c237db11306c4cb3a7b2ed10265489350, 0xe86c75bca81d9fa094112805cb6b931098f58dc1d87f6579aaa1fd522c1aa0c0bfa4fb11306c4cb3a7b299ce19bd76b9a1026548911416ad41408b66c6568e92894bca4317a7a559aac48b51b2e58160246144af54c550, 0x30e6a9833f4384a09faab775e6d9051489ca288000b5532e69ac8200b401d0d8eb79503b3f412822500b96d7262131eb1b83b0fecaf35543faa4583541819bf3808132a449fbaf7bfa4f8de1be438244488007eebdefb020, 0x6a20039871570a003987146a2000de2465200039873148c000de1bc0006f0de00037891b999bc001cc380246001cc37f9bc0002445aa99734d641005a00e86de50eb0985ca0767e825044af355dae4c5eb1b8bf6df1f9e23, 0xe40f4b8dbdae3377999b09ca79519e3f300001b8d3da000f49ed3d200001b8ebda00001b8e3d20000aad7bd0000c198ae167800019cb05bbce780037e70fa8717dde66ccd800351e2ce14003516a2001a8b51000d45c2f01, 0x2b4cdb08b0d528995cf62f4d8a79e061e7a0d390e6207e7c79e971b7b5c66ef333ca6cf1a2e54612fe4600007f3524da1faafb515122cab0cfe4006c23f47e8000ff3b75f5dea47aa15e5653f9000055652ca000e6b0b722, 0xe86c75bca81d9fa08c12532080488a2bfb7f8eb2f758a3001000018175c6000052001d0d8eb79503b3f412822500b96d7262131eb1b83b0fecaf35543faa458354180e15cd3590b59c337aede46204ca9126a0a045b363, 0xdc00075bfb43ef29a80a276d542adbea7b0745f70a200001e568a9d51619f63d814400010369e60d5b81c0dd4801d0d8eb79503b3f411824f59fd84c2e4579aaa1fd522c1aa6d72626e0ec140124684926a21220008a0b5, 0x16a01d0dbca1d6130b940ecfd04a0895e6aad41fda1f7adaa458281dae4c4dc0b66c6569aa1d8281cc1ab6a1e06f6e06b7cc237f586a944cae797be5acb78bf5932a4d8a7b37891bd9860d312e12c1b98aeb6b34b50512d2, 0x2e503b3f412822579aab5065eca009bf9000a65fca9900001b95bf900001b9529900001b93a1c0006f3931bc0006f0de0003786f0001bc439c04de000e61c950e000e61c90de00037828860000e61cc851000040da77d914, 0xc02a252f3dd56f239d794d077a80ed8c9989238003541d6fed0fbb715923a82a2491c000eac8e91c0037f602c8f918c2b269fb8058ac8e0017f6ff2fe860000d0924ced0700034f34c4b9edc0712cfe800007436f287584c, 0x1889f0005040da77d8c037887394729533cb3968b500e86c75bfb795b5e0767e823049eb04c2e4579aaa1fd522c0989b86a0a045b3636a8760a03f9812ceb2d65bca230d870fd30afeaf609563b07323647e5ec9a1872e, 0x2626e0ec14094d7b0491a1249a8d7bdf668b7919dc0394c003110b500e86c75bfb795b5e0767e823049eb04c2e4579aaa1fd522c0989b86a0a045b3636a8760a034f34c4b9a3bdb12d01f2e6256b2bde07de468b99f734a6, 0xbb2da45ac8e94d9c337cef72d3f708bdd61980712e025eec8efb3456437932034ba0a001cb73000aca308bddc02c9f23e4664d3f40065acb6caa7780016a01d0d8eb79503b3f411824f59fd84c2e4579aaa1fd522c1aa6d7, 0x3702d9b195a3b1299cd670cdebb677b965469d2f6e116198957bdfd51297acb0db483524da1f1afb2b84ea410005a4091a99c490520800dbcb651eadc4835f12080002ab716e00002ab656c800714054b49690001b8106a4, 0x51297acc54500001d0d8eb79503b3f411824f59fd84c2e4579aaa1fd522c1aa350dae4c4dc1d8280e68098953424933b0130001b8106a4bb2da48a007436f287584c2e503b3f412822579aab507f687deb6a9160a076b931, 0x40da77d8b500e86c75bfb795b5e0767e823049eb04c2e4579aaa1fd522c0989b86a0a045b3636a8760a02417f396b2d8c302703604b3abb7532f634f34c4b9edc0712c904002b24f82558ee46c8f0c2a28401c39daa6000, 0x580081b4c0dd42f6f7d9142b4eb8a0643197aaaa618e73ee01100d315488b5415b435344c7000a9af62c3582cbd530000eb7f6d8da2de469700cd0122c80c8603e43a9af62c3582cbd01c004a914740ac123080e00037622, 0xbcd904c754d77a91f2f5503b755f55d2d3946380027a2a740aab80071454ca9800b0cf6112550178af67254d00001d0d8eb794130b940ecfd04a0895e6aad41fda1f7adaa458281dae4c4dc1d816b7d89735416cd8cd35fd, 0x16a081b4d05d42f6d2086ec45a92ecefb22801d0dbca1d6130b940ecfd04a0895e6aad41fda1f7adaa458281dae4c4dc0b66c6569aa1d89ed89b12e1459cbde06dfd94c4f944a5e2c0b033866f37cbb603df668ec7ef234a, 0xdc75afedfbc47bed20813e612399d5db31c00010369df61bb1118e7ed7b5fce5acb776c61b3a0261b80006ec44083525d96d3414c724194d5e73818e00063810369a0ba84376a4bb329b08e6f6193bebc80081a04d20800, 0xbfad56d09ca554aba96ba902456e8750e0017de87289a1c001912ffbf1799a1d050019a73834e81f99f734a60009e9565a191c0032d65b186fe4007306f9a8520800040da5fce5acb663861f306ad0378198e000081b4bf9, 0x4f7987205e468667af65f6676c8737e36c5abb557407581658b48db3ba45000074318425572ae00047f4dc1b55c001ed9d63b001d87e62c8541716b45bec69897347a1c9e50a27b752339574d1ad02753d80000c9e53c800, 0x4f79008a000040da40386e3ad7f4c72417f29d10dbca1d6130b940ecfd04a0895e6aaa8c429149ed851ace25c4cb3afde23df7a905aed76a0fed0fbd6d522c1409313702d9b195a75cd50ec140d424f9edded518982474a6, 0xcd33bf37892838080000206d21b8eb5fd31c9077dea416a01d0d8eb795b5c2617281d9fa094112bcd55a83fb43ef5b548b05024c4dc0b66c6569d73549ed89b12bf95469d08a3969faf83016017b77b58fa8c4c17da47321, 0x287bc9c7e20c4bbdd87b45c598b682914000a8d3a5a30dc0005a8074363ade56d70985ca0767e825044af3556a0fed0fbd6d522c1409313702d9b195a75cd50ec140040da4371d6bfb7ef1198e228feaf63f8bed845a730c, 0x2286393dbf8228001fc7306ad03781bf8001851fcb287f0001871ddca09ec0040361c774006fb16450f7933b73503604f30c04c74c7000df62c8eb5e0becccda75ecbfb7ef11bdbbb4d5520dedcd2a313006ed3d9be77b2a, 0x7adaa4582812626e05b3632b4ebafe403cc398b16ae86439172b657c10a5132d6f3a2ae5faba94ff06c003f862f00f03e2d64301c005fa31d4e2f66105ecfe00033b652c5f1718e00075afb34e80178199decbfb7ef11dda, 0x50056d3fba3d40ae8e8aaaa10f7899848000e40eb5f669d7e2fe9d86aa01dd481119cae5d18e32b89e5c04cb1ec120002ba09004408800bcb791a0c8e000082ed0b500e86c75bcadae130b940ecfd04a0895e6aad41fda1f, 0x3ad7820884c2e457b6bb556a0fed0fbd6d522c1409313702d9b195a75c2d736114cb2b85b4df669d7e199decbfb7ef11bdbbb4d50ec140c4030d83f306f9d15a0be180ee693e2b262d06ccf11f55c769a2b9091ca3130048, 0x683987312e8cac04d590950d4d3afc400280a013fba31eca2c67b802feed20da60414f26b5993338aaa834e33926caac8f6000875ef1d1836002fde2335276e2e0bc369391da000054ed07b00000e86c75bca81d9fa09020, 0x7680009a9ad3873a0e48007f80a01400076cef67c97f00001d0d8eb795b5e0767e7ad046093fb0985c8af35543faa458131370d41408b66c6569d70b50419b08a3693ad782fb333091892ed5fdbf788ceee595c2f6d875ec]
private def c_0_2 : List Nat := [0x223395cba37a28892f9a47686fe0dc7b2fe91e2e5913c884e688f60000aa95cd10003adfdbd8c8b1720dc1b000f29db3bd03306e0d8009d87315ae14836003611cc3980009e1cc9d8730005a7ad6890bfc378b80a0e4be2, 0x3ad7f6fde23090775870074363ade540ecfd04a089407acfec261722bcd550fea9160d50c286ac497836bb505024c4dc0b66c6569d70b5cd84532cae16d37d9a75f8800ccef63db3b0255a0813cc39893e2b25d19587b3a9, 0xde581c5965960f8279f2ffd123d8001d6bfb7ef11820bc19b05a8074363ade56d70985ca0767e825044af3556a0fed0fbd6d522c1409313702d9b195a75cd50ec140bd97d9a7114cb21207b6696559bc4941c090000105da, 0x7adaa4582812626e05b3632b4eb9aa1d828075afede0bf788c241a625cd1da1bfa12d7f32e0f6beea3130114cb22c8376f2cb6120001d6bef7f19c0c3c5adf17ab2367587f30e6260fa2b04b26228002fe333c5b94190b23, 0xcfd046093d60985c8af35543faa458131370d41408b66c6d50ec14034c4bb4cb47686259b4e50cb9a2f463287f57b708b05c4abdefea894bc1b8bf80016af6c105da00e86c75bcadae130b940ecfd04a0895e6aad41fda1f, 0x806e42f2ef7676a252f39a0dd96461b7c4f8ac9da1d1554ae5d495b4ff421ef1330dc001c85f6bfad54038e34349e53fd6b752274674cb7680005906e71efe717f306f8c58370000902d5ed820bb401d0d8eb7f6f2b6bc0e, 0xa175aecb93313a72a57bb400001ce8aaab2e9e50a3deaba6a53f8002ff7b024020bb42d403a1b1d6f2b6b84c2e503b3f412822579aab507f687deb6a9160a04989b816cd8cad3ae6a8760a05fdbc17d999dd968ad2cd0122, 0x1c600003a0a29096ebbbfa8366c4791b24295125b1de922002fd1de3bc000eacf1836000eac917f4002f6020bb401d0d8eb79503b3f411824f59fd84c2e4579aaa1fd522c36b93137050144a5ea8ab942027f1c65350d279, 0xd522c14092216cd8daa1a06978979873b58a120ad140bf6df3a2a7c565035f0b69cb1966aa2ae5c2ed2488e337ea1d415443635dd12227ad838c005fa44e89c005ec00f661728404fe38ca6a1a4f342eb5d97266274e54af, 0xdcbdf12f302ff87af6020bb42d5a2b4b806e419db9a6b238eef8b281b8465366f60b3bf29b8fdee38c0017fbd8082ed403676e68372f7c3c2d5a2b902e401d0d8eb79503b6be7e262131eb4128226e0ec15e6aad41fda1f, 0xe47c839106e001bcb28bb40017f6f81d65ca000372f7c4ad5b9817fc3d7b024020bb42d471dd9aa8ccf7d8b2e07c1206a7fc23c2182ac5cb5a7b8670de23c3c7180058ab956280000dc2d7280000dc296280000dc1d3f800, 0x2ff7b01066cbb42d403a1b1d6f2a0767e823049eb3fb0985c8af35543faa458354dae4c4dc1d82801b97be25e60a41c28e3c47a3313dfb528996ebae5bbec35acc0d165c65da62f94da79ed19e4d8a7b37f1b7a13bde92ae, 0x370760a00482ff7b0376241c62c95739a3424904969eceda3024000c482c9acaaec44c38ee943bb3a2d9461194cc4f316616799bc4941c55c003980b281b84582b15627a79da61661cab8005daaa977eecdfb3bb88c71800, 0x81d9fa094112bcd54d518716ad3f503f6cb196461bfbdaef590fea91604c4dc3505022d9b1b5456e6fd4103b7bcfd0db14b4193a0370000419b2ed0b500e86c75bca81d9fa08c127acfec261722bcd550fea9160d536b931, 0xc457ef985dfd425fc000480401bafeddf5efa8712f300dc0005a84869e01cd521b7943ac2617281d9fa094112bcd54c3820dae4c5eb1b8d40fdb2c6591861b9051484b0fd1411c2762fd43700004012003a1b7943ac26172, 0x7acfed0fea9160d50c2ed72626e0ec0fd6a0a045b3632b4ebb98645caea5132bee9684b1111a7348e7dc04e819e92d1cba3b2392ac825f42755d605c24260030460a61f0700034ebf17e5a7bf5000e1c59396768ab800623, 0xd84018f71ee00075afb00741497dd1a8b5755ade7a4b4876464880016a082ed0482fe775872aeaa98b5a78e33ad7d990b87cc2c9331007436f287584c2e503b3f412822579aa9aa30f77f503f55ff0732c6595c2da574140, 0xcfd04a0895e6aa61eed6d76a0fed0fbd6d522c1409313702d9b195a75cc38eee62cc2ba157658cb3552ef8e35c38b7501d66497d990bf55fe84e48ab7bff80183a130006a8c3ea070ed415b9bf7bc7f8f7546ab0b015b800, 0x71f966aa6585d193192000defbe1a56f9df4ba00041282250040b7256e00208c127ac3adfda1fd522c1aa1402fc3d031bca098e69bc9a124824a0aa130001bb122130dc000243870405fc5ab4f00e6a90dbca1d6130b940e, 0x38c002cd52338c7180037e70eb5173590922000032e65cc0000aae65cc0032c5dfcb2ce1825de6f2002fd2fd5fa00324e48c0ac99b90001d6f28260580bda60e9807262f5a09411370760163551681b831efb710da778ab7, 0x7f687f548b06a8500bf4f14968e60d96caf76415f2d4b393c4004e574357ece2be9e20009d1b283689f255029960039837e70ef28c3b50b38b51734cbab06bf2ec91ac08be48800e60b50039b23cd244e3210996003611c6, 0x6a0b286b2bea0a4e8e51e67f574a5a11a07a312150c400011a1542a0000188d11a000c357dd46a0a00037361c4401d32a1b7943ac2617281d9fa094112bcd554a730d4388efded7262f58dc1d80c6da55bb796fce1cd5187, 0x5c8370074379f9e50eb09903a094112bcd55b0e22354a5132c9157cb2b986a1dae4c5eb1b83b018db4ab7cb196570e23bf6de5c3b7ec5efed0fea9160d50a017e6a13c47fa0b7c4312829fe188001b4b61c477ef110f4, 0x354a5132c91594d41fda1fd522c1408b66c6569aa17ec477edbcdde5f2dca65afdc5c3d0b3abea8c3febda4b30e8be7419c7f448aac9393630c41e821c5a3108d3e2380a212e0c40000aadc25c0017e92e1c00017e8e011a, 0x6a0a045b3632b4a5132c9159459d5f4cba8c3febda4b4288be7419c7f448aac9b12730c4108c4b84310000074363ade53870dcd87117306fd8bf50b6981db5f3f131825044a004c2e4579aabd637076031ab7aa99632cae1, 0x3b0579aaea16d2adf2c65918989f1430718800003e7e4363ade540e0985ca094112bcd576b9317ac6e0ec06e0c6d8711730d42da55bb7ec477eeaa5de5f2dc97ee2ecb196570b7970f8bcd51877f687f548b06a8500bf0f4, 0xaf756125ad4b03438002e45a532eac508000055722e400188efde220c6f287584cc4f8a3089676d32455bcf1000bdeee65960f24400356e61c0e069670001b9b0e22e6018cb90074363ade540edaf9f89884c7ad04a089b8, 0x6e4c35fda1fd522c1aa1402fcd41652be9974155f0000dcd8403a1bcfc3ade540e0985ca094112bcd576b9317ac6e0ec0c49e2c57117305f77b58b3725649f132a9461afed0fea9160d50a017e6a03fcef508b36b295f4cb, 0x370761b0cf15f77b711265528c358af307f687f548b06a8500bf3504f8ac98b37257d66d722d2a106bf2ed90ac08bc62000a1c1b9b08074379f875bca81c130b9412822579aaed7262f58dc1d81893c58ae22e60beef6b16, 0xa68fa9ec505b625550b4e7a1c001c51552aa0000394d4353a2828004d499ed8cf10000193526a0009b1bf29e57cf4207000604c76f6abe000ce9c3b0dc22578000c40dc01d0de7e1d6f2a0704c2e504a0895e6abb5c98bd6, 0x3f56793ca75a6d5ec0000742053ac85022d95ec005fac46bdba2e25c4cc1d7b000e7792324afeaf200193e48c92c9aa30002bdcc075bfb6c6d5003e2ea1cf410814ead88be8116c274682c8d593634ac00007cbaa6d4c4f1, 0x2428a11139f34f60400007168995e5294e60d42bdd8142053ab04e62c75ec0015ee6001ecd2ca2c7606ac1afc8739ac08003fc728f31fab3c9e53ad36b02000af007168995e5294e60d41ec22faf67196559035f560ff1ca, 0x4caa53983507f687f548b05022d9b195a0dc501aa17e4263d0318c42bd03b17b056d2adf2cd54cb0b8695afda8cf86bce49c918b57b2d7bf6de6f2b4abcf5ef2ea9b53155a789b1b188e51bd6d7b08bce32caab04e9fd41b, 0xa1c000af5e5c5b84398359168501e5007c939216bd7bcbaa6d4c556b666c53e15542d632f9ded472cf5a7cec60668e9580000e995e5294e6143a95bd04d9438000071d6f28260580bda60e99317ad04a089b83b00b1aa8b4, 0xa1da8606e8f3464a84b416a1c00192581e603ade504c0b017b4c1d300e4c5eb4128226e0ec02c6aa2d037213188d41fda1fd522c1408b66c6569aa063280da55be59aa996170d0e5fb519f0af6bf6de6ef1d6a56c59bf5ed, 0xc7d7658250899677a5e5a300068c9509682d638004032455eec080033da6e0a57b001a8606e11a56003980eb7941302c05ed3074c039317ad04a089b83b00b1aa8b40dc84d920c4280fed0fea9160d50bf3591e818ec0e10, 0xbaec99a162dbcb79da55a5000c9075bca0981602f6983a601c98bd6825044dc1d8058d545a06e42618f9850ea56da55b9407f687f548f4160d50bf58e62461cd5359dc2d3d81e754f8ac8735a05c8dfaaa15e6a047abdc03, 0x6079d55927c134df8d5187cb15532c95e6a0a045b3632b4eba0b0e6b4010285da3c5cbf6a33e1af38b57b5fb6f377ad2de5516cf5d1e182b8a012fc917018691012799c49c00006b4b694005fa670f85f02f663dd0f24649, 0x5c8628ce37ec18579a85a3c5cbf48463e95229c7d5909366bdf5163a9c420000eb7941302c05ed3074c039317ad04a089b83b00b1aa8b40dc84dac9407f687f548631e82c1aa17e6483130858edc3cc28752b6d2add8934f, 0x19632cbe1c7cbdafdb797f506c53a20001cc075bca0981602f6983a601c98bd6825044dc1d8058d545a06e42618e8752b6d2adca03fb43faa47a0b06a85f9920c4c2163989187354d6770b4f6079d53e2b224ee86d02d2, 0xe4c5eb4128226e0ec02c6aa2d037063427cc28752b6d2add9215e188fed0fea9160d41408b6280d50bf3591e9842c76e162461cd537e69e26981e754f8ac893baf742672d02e45a4422108ff44077a846446088e63b09a, 0x1bc47c8cccbcc5567451b1272c9ac8e09496c1c93a7c12b0549e3b62e03fc9ec347930c440080000ebdd094da524f4006c22784f0004158404f09eb9a2780030ce7065449c001a124824a0a9080003ade504c0b017b4c1d3, 0x4cf7244d000c959544a8001d6f28260580bda60e9807262f5a09411370760163551681b909b242bdcc28752b0c6da55bd54280fed0fea91e82c1aa3505025f97ee2eb03764eb304bcb8b71789a2119632cae11882d9b195a, 0x5c35519215e188d41fda1fd522c1408b66c6568a03542fc3d17ee2eb03765820807f45b09d5599786c4ef591a1131d178951462000073000e255f5163296a02c22d412a0004d5343dc49ea7a80001b08f61eb73449c0026a, 0x64cb5efde2d6f3795a55e712a29c90a2234e67dcfa20450892c85845942000034abcefe8b613a33f2f2ac2223be4c1c5895000f287584c0b1a602f4123a601c98bd68226e0ec02c6aa2d037213e6143a958636d2adf2c659, 0x3b00b1aa8b40dc84f9850e100c59bf61110000075bca0981602f6983a601c98bd6825044dc1d8058d545a06e427cc28752b0c6da55be58aa99659215e7f687f548b06a0a045b363280d50bf0f4100f8703579c939231f2f6, 0x5b8002a855b3b67d2252d700001b611f43e80016a228b3aa00000065b88a0000eb7941302c05ed3074c039317ad04a089b83b00b1aa8b40dc18d5bea43be001f06025fa254000eb7941302c05ed3074c039317ad04a089b8, 0x3a601c98bd6370760163551681b909b241882004ab16280fed0fea9160d50318f42fcd65bf68fb1d84084670cdebb73aded608a7936625c4cb3a7b6226a0a045b3632b4adcefb699dea8d3a085500b5cda586b2a891e6c6d, 0x3ade504c0b017b4c1d300e4c5eb4128226e0ec02c6aa2d0372136483104009562cdfaf6b0253c9b0a03fb43faa4583542fc3d0319dfaa98b859146af6fe7792a50000a93a146b70a94a30007943ac26058d3017a08c12, 0xc6da55be59cb030d528001d6f28260580bda60e9807262f5a09411370760163551681b909b241882004ae26c4a501fda1fd522c1aa17e6a0a047a06362c9b1bf29e27d7b5823025b9247170b2b037655294623efe779146, 0x44f97a36d95360b511452675c000163557f38bf792e123f5edc58004f4ab2ddae1001037509f43607c6a855b7b0b5173228b0c91f2f58b5b8000400eb7941302c05ed3074c039317ad04a089b83b00b1aa8b40dc84d920c4, 0x7f687f548b05022d9b195a280d50bf3591e818c596a181ba3ef6d8e60984084675ce19bcdf2ed5fae2d51a744b8a00ef8855aeeb86d9b43e27e8f5d9db2b4e8b424baaeb5c006c23d67ac001691b704c6d8001d6fed1c9af, 0x996adcefcef4e82146dc4aa4c3fd6a46d79a8f6b30db0007631738b75c9d3793f99960008fd7b75c0001553b716000a30eb7941302c05ed3074c039317ad04a089b83b00b1aa8b40dc84d920c410025712e2659d3db11350, 0x1d6f28260580bc74f4c007262f5a09411370760163556a02d0372137f687f548b05022d9b195a648310404f6c4b8996709554b034a03540c63d0bf359d43a3ec76102119d738146cde6f976adc5fb7b5820b25af9754da98, 0x8226e0ec02c6aad405a06e426fed0fea9160a045b3632b4c90620809ed897132ce12aa96069406a818c7a17e6b3a8747d8ec204233ae7028d9bcdf2ed5b97b58262256e77e778858943fcedc6daa0f351e819b2ae8442800, 0xc5d605d75d9de5a2d519df1340755b9b457b656d03cd5375c81600000f542ad93d7d4f61f39b60e50dd5b8007f81c8390005a8b99141dfaa0f62c324747b62cef8003f47aeaa9df0003ade504c0b0178e9e9800e4c5eb412, 0x981634c05e3a704a089317ac500dc1d8058d55a821f169aa4370b00c63d109b54502d64bf0b66c6569920c410188a7b625c4cb384a94654a2cb50c0da57a3ef6d8e60984084675ce19bcdf2ed5fab706da6a42053933885, 0x754068e80003b0bc02c16636c000852899dc15a211605cc598307942d8001d57782cc0002a3ab04203221778dec23b86056e9f46baa756d8da90e81662c00014400e214001440bc2000004771c0b02f00000ef2875bfb, 0x43603dc680b05cec1ba85d1dc035c239d0140b40002a014028001d501a034003fb6ca12dd33ad1363a1b682d01a0340005b7ae26db6b67d945db6dbd97082c4dc82d7040b4000466b83a00039570ce3510b751d0f941702e, 0xce6c80a3000bb58b97e94000005e0610826236c57b8d262000af8afd900b057800d842bc57800d922bf3c0af0000a9f4131000061fd94716c3ac2c00e71c86c059080000ab690b6001ced7f0b100051040085d2e2d8160db, 0x58dedfde77056884581763426e09412a95a6e4001d50206e000046010d91aeb526b1af9b5c062ec0002f00769a86c5980f016568173b0442dd5fd8940ba3b84b1bd01ae7405384d2e81102c6c2be001c339571a56800674, 0x1e02cad02e760885ba8990ba3b8319bd01ae7405384d2e81d409e054a002fd1e03c0000492038a2a04006fb16474f819df6acd0f114f6bb4d8509800de58a8ef800c29c0dab1d3000d34af82c3739dc581a3372000038eb, 0x5dabb4002745c0a8eceaed0000556b2d6000055702e00018567b34dc28b70001d5028b5c001d50b2b380002a80cadc0014410af83509b9427036f6b04bd6a941637bcee884581a33426e09212a95aa940014410a2010d8b3, 0xc278e984afe0007597be126adc0db4b29cb19659c5debb37ef11f457c2c5cc762e6979873134a6b0002fbb5468900299355001238e5b54000ea1e35ec7be75af5b520000aa7ee772ef0420302b16086d36173794fc54f2d6, 0x8ee18dc2ce5aef21b1bca2eeac95a8055b985350b611fa614a1bddbb4b953db0ed178a951a745c0bb719b525fcb1144a5eb2cad400015588b10006225b8d86ed27bd16cbb0a3dd61ce69a0e62cc2d579daf76b18219e2fe, 0x8ee18bbac4a8ae08002b782088459bca1600af3b9737e211dc317730e6a9aeda06ce000032f06ba0000aaf05e0000b3e225d8bbdad3686a4d70000155d8bb000167c45bec5902b1619dcb9bf15e8e9d10976750ade080b3, 0x5b8d847e9852877693db0ed178a976b2ec28b95eeb82c66bf9e35ec7be75af5bad00059f116fb16503604b28674ed2edb8275776afeb0e5ef895d6800604ea9d5800e6180b113617540015bc104422cde50b00579dcb9bf1, 0x70c6e1672d76c6f28bbab56b8eb53e27d7340156e614d42d847e985286f76ed2e56a4c3b4f62a5469d1702edc66bf9622894bd6595a8002cf88b7d8b274e0ad108b02ecea33b9737e2ade080b308ee18dc2ce5aed8db3bad, 0xc41be376a513aeb8003a7056884581767519dcb9bf156f0405984770c6e1672d75fd21a341b275a001c3b13683845ae0006be8272c659104d48001d5d24bf800167c45bec593a7056884581767519dcb9bf156f04059847, 0x7342a5b4a3e00b9dcb9bca060ef5afa096c23f6efdda1c7892fdb0e3bad733166111ceb4f23ae7c38fba2b7e27cc49a69f5c2930ad612a7ac00058677342ade082211666e00482b74e5d9d40a92e6f28183bd010c5f2f483, 0x4924e5e7a57022338d3ba37a2e25c025f150721fd4af3383fe493c99c441dbf28898f5c8d79c800198b30b4a8240019d98ec5d816a34110007564abe8000da6efb297ca001b8352aa8ade082211666e00482b74e2c0bb3a8, 0xbbc3d0bf2f93acfa2f734d65583ef7c11390c3713e28922720001d6bcb9dc5817e442ade080b33700add39767503d004b9a1528f802bca2e6fc57a04770cb396bbc8576d8c1835f01082609662c5a2398048675a6c925a14, 0x112224000466f0ddf9d86498e001fe08610c001ab7056e09fdc3b0de1384562b41c5cbf55f70cc0cf58005fcc9aced44000160e6b3bb70342d4b2c659aa8ade082211666e00482b74e5d9d40a96d2f5b11e22bf775dbcbe5, 0x122a5b4a3e00a5cdf884770cb396bbca060ef57f35f0108259d98e4918b9f0f0ce1d51a43af6823c4316886bf7c4b52b79bbdc4e63be8bca226f734d63a2398832a77d79e412f835f83a3158a3eb7df0f46b69f044003fc, 0x576d8c183bd1d85df11e27bf6b354a265bdd32e07249d4b8f92be5e0c46361c18d00009c2a042b3732c0001559ab3400658cb272061b9a6e0a21eb6771605f910ab78202ccdc02b74e5d9d40f46adc153ff0958a685a9554, 0x5aef28183bd6be021048f42fcf5a08c12cc5986ece2d11c7598230090ceb5f468a272c9b04b0731bc332f4830c41bf5298d00198510ab78202ccdc02b74e2c0bb3a81e8e6b3b9a10122a402bca2e6fc57a04770cb396bbc8, 0x820884599b8012e691f005cb3961a937039030dab7055109ff84ac531b77dd75fbe1988cc6800cb1964e40c36adc15cd3705109ff84ac51619dcd0b52aa8ade082211666e00482b74e5d9d40a96d28f8029737e211dc32ce, 0x11d10b8656f0405994d4346a9e3c11000e9c15a211605d9d46772e6fc55bc1016611dc31b859cb5db1b4f34c4b9f81a60005dce8ab7820884599b80122c015e772e6f28183ea7b0709f73ae00188b0ab06390001b4ab7, 0xcdd9b711893bf77c6f80f42fcbe582158c1ec3313e280d7171f53d875c69a08c3843069dcfb8043233dd1a18000ade08221166f28158b0cee5cdf8af474e5d9d404770c6e1672d7790aed2ba22430339d4a180000aaa0438, 0xcd3f5e9d080019dc5802b2e6ade08221166f28181412665fa29cfd000825afe74ce625d0c800734ade08221166f28158b0cee5cdf8af474e5d9d404770c6e1672d7790aedb1809060ef4a0afe6be824891956527218335a, 0x5289957d5d7be3772ce30d1e85f9b71f64f3795f83b2712cf202a732604726f1f60002c015e772e6ade08221166f28181392826e004ba72ecea0f245d0be199e99332fd14e8700056f041108b337002415ba71605d9d405f, 0x5289957d5d7ac5670ff30d7b09e5355dba6f4e938270000e69b4e771600acb9ab782088459bca06050423ba72ecea0dc2fe7e2e18bbb5f412449949c86b59bb36e10126cc50cbdbce77af07c6b3acebce8d0ec47876fdacd, 0x1600af3b9737940c1de94108ee9cbb3a85fcfc5c31776be825cd00547c634891956527210c35acdd9b708093662441c9a197b77af07c6b75eeba2ed08c47876fdafabe23d0bf3f01cc7d93818d0007b8e89b6c47876fdacd, 0xc457ef985d746e57923a70618b8d9c9f6c4f8a2ef2f7609772f2b0761f777162ffc5b630b44fe30467f2aa57444f61060a096628000361c4588efddd72bdcc2ede2f5f67d93800062cdfb089f6000da6082b74422ccdc009, 0x74e5d9d404770c6e1672d7790aedb1808b185a27f18232e67f2aa574448d0673d1a18a2d1a000cee2c1b499556f040c6a166b2e9c15a212ecea0b9bf116611dc31b859cb5db18097940c1deaf447c2a770b31bd9841b0e23, 0xbb985af2b0761f777162ffc5acf73334546890939bd84188b6922571ac67e59bfa230358003a7056884581767519dcb9bf156f0405984770c6e1672d78fb1e0392730018b57bf303ecade08221166f28158b0cee5cdf8af4, 0xceac0c2d0001419dc5836932aade0818d42ce9c15a212ecea0b9bf116611dc31b859cb5db18097940c1de9776be826f66101e85f9b0a70c4788b0630c5c6ce6fdf303ed85f13e28bbd75d1be06564ce9762f70d6c5182247, 0x432bb181c7d67a868db5f2a5317c7a0e63b70868700066ed3f17b03cead026f0006b28855bc101666e1e50b00579dcb9bf174e5d9d417766ace581e2fceace9592ecbaee0af0b2bbe43d0bf15866a001a7bdb4e60019885a, 0x579dcb9bca0606c598e0c458e9cbb3a86b2f6d81b3dbe43d0ca912a1d4c83353b0002c015e772e6ade08221166f281841383c4ce99000c18d65d382b4422c0bb3a8cee5cdf8ab78202cc23b86370b396bafe7940c332bdb, 0x7940c0a08095e83b3246086214eec61687d34dcc45408ba1ee09c820c54dc002096bf8971306ba8000198e0c56f041108b3370025163a70562c0bb3a8cee5cdf884770cb396bd3b0be18a3c53b000ade082211666e0048b0, 0x606d029bde5608a31306b04c000198b593ed37b32bdb606d0339e746954df21320a6e0033b8b0662d64fb4de7b6c0d9edf22fc8855bc101666e015ba72ecea07a6656818bd9c9737e2b8d7613dc18c18ca91208ee19672d7, 0x61f79eac0006d2cc5acb3a32d93181cde7b753800221056e9c58176750ade080b337044b3b9956627d8eb3354c18b5300003ac7d998b5956f041108b37940ac586772e6fc57a3a72ecea023b86370b396bbc857737b32bdb, 0x266581c0d21ab6000fb3696b21693055b4c0001b4a21056e9c58176750ade080b337044b3b9956627599ae0c60cd65e51737e25dd592eca9d8bd9be747b79cd81d58c84d12f2b047057f6ad8005fec69905f4c3590304304, 0x166f28181413700247650e826f603dc5da1c002f2e405eec670c5720002c015e772e6fc5ac85a5d8ade08221166f28bbab2662655d39767506e08900906011d9cb35c5f5e59d5d770556cac09d1e45d0b69b1c8731a63000, 0x27b041108b37945dd5960c60c655d39767506e0890475fc0241835f010826ef54ebb2e0b17cdece886739d72688cf721688c30c69900f42fcbdd8861ac901ad7ed0e0c51e5ec2248bef24db5720019dc5802b2e6ade08221, 0x74e5d9d42b78202ccdc1122e6f28181410123b07a17e8261983dc3e8ba32df4d7b000da598e0c60d9dc581954420add3976750ade080b3370449acb03ae4cd57be08c30c659a8006d2cc5acb0356e2c015e772e6fc42d2ec, 0x66a000fb306cee2c0caa21056e9cbb3a856f040599b822411d7f0092e6f281857998f5eec0bd38266c4780f28944c8edcc17a60033b8b00565cd5bc104422cde50302823b03307b8bb14cedd810007d9836771606551082b, 0xa7639ac6335580cd40033536d52e2f9db66a002bfc7d448cd400369662d64fb26098d7659acde432980001f64c0da598a7366aadc5802bcee5cdf8b590b4bb09ec104422cde5177565830185dea9d765c162fab6f4ef2d37, 0x662d642d31698d53b17b37ce68673a02b1619dcb9bf15c6adc23a2170d04059bca2eeac97a3a72ecea0dc2ce5aef215de0c60c982d9bf75ef3daa0273606bb09eafe0120c2ef5d9ae4e0aadde5688cf7216886403d3243f0, 0x60783183195442e9cbb3a856f040599b822411dc32ce5aebd0765e5688cf7215e7d10c817f8f4c9143a9d862b19208b407b8fb1f4006771600acb9ab782088459bca060504dc0090be18a2ebe78fa00182382bfaf4c00369, 0x7ef5027b54e5ef8bd9be74ce6cd5e9de568990af3c7d5ff8b53000056f041108b37945ddac85a5642c015e772e6fc5763d3bcacc539b03c18c1a3eb3d2fda223e800662d642d316c5ecdf39e740562c33b9737e2b8e63273, 0x674e0b442f7c0376ef2b4c638ce59eb0fbe9767212ff1400037f0010020005802bcee5cdf898d6d2d64500d60b4bb15bc104422cde5177564cc70630642cbd1d397675011dc31b859cb5de42bb0120c1dea374c0c5ad9cc6, 0x62d8bd9d5d770556cac09d2e8f2521174000ade08221166f28bbab2c520059d382bb6980003037b6358002b78206350b3596d288459bca1600af3b9737e25dc500d66638318305a564bb139b034c1cc31480112afde7b626, 0x1605d910ba856f040599b85fd9dcb9bca060fc57a6227ef5027b2f78b8f4efe9db5915259a800412d7f3866f12698000677160da4caa21056e9cbb3a856f040599b8224d64049737940c1f8977564d3597aef27ad9c6b260, 0x98c0015bc1042c884599b80122c015e772e6f28183bd7e211dc3177e60b354a26546ea62923ea7b1582731689820033aa6056f041108b37942c015e772e6fc423b862eed9ef6e11780cd566a944cb66d9a80070411c15ba7, 0xb8b304005d7002e1dbf62f673778eb304bfb3780041056e884599b80122c015e772e6f28183bd6d26350b0a06525d19ae754c011dd3976750bf9f8af470cf0260e227ef5027b2f78b876e635fd608b22a4cc1000b112f521, 0x70c6e1672d77900244e8ba9cb524002b7820884599b80122c015e772e6f28181771fe6fe72d3b000ca59885a4e6d3581d370010415ba211666e0048b00579dcb9bca060ef4c6a161405d1f884770d307089aa6bb3796225e, 0x74e0ad108b02ecea33b9737e2ade080b308ee18dc2ce5aed8c04bca060ef65f4bc22e888d3b9f7002aabd800442ade080b33702c33bdfc7219319e66033cd2c8cbfaae4000158b0cee5cdf8af474e884bb3a856f04059847, 0xbb3989a2e1ebecc407a45caf679ec080056f041108b33700245802bcee5cde503077a6350b13d2ee280ba4c1bda61c23b86354fc5aed2936d56e9db696539bf3819574e5d9d41123ad524ac4be6735c9c39febcb5eeb9000, 0xa526d8bb98727ada594e6fce19d530359a6ee9cbb3a85fd7eeade2360d4eeb95eb8a531ec0af1690e433533c67392ef0b38690002082b74422ccdc0091600af3b9737940c1de84774e5d9d42fe8a417e63debbb77959cb3c, 0x5aef215d977010cd660ded354d7694b48bae00523b8754e7f91bb7e53176cdf339bbc75afede51e85f97eb3caf75cf310ff33d06d9a800820add108b33700245802bcee5cde503077a11dc318d42c280ba4c1bda6a9f8b5d, 0x266fa07a68c3b63c261c23af730c000370a0076ce57b0006d8564b8ae400371b03dcad2260800dccd3b73ee9dd0d2000369140ca6082b74422ccdc0091600af3b9737940c1de98d42c5d337e707e2bd1d397675011dc32ce, 0x1180025c3af3eb0743e08c3fe7ba13d551bc230003fc0f81f0002b708e885c35ed3545de080b379461c158b0cee5cdf8af474e5d9d41b859cb5de42bb0120c1de808bb730e5f09d1e9a32b5b0617560661800bdad75c30ec, 0x3700245802bcee5cde503077a858ba675ce19be60b355b438420260a6e655d397675044823afe70c3b0bbded30e6aab94c35e37f2ebe29720df96933c37d92f3008c654679a591f20d9aa51b392f862af0be8a7752663c52, 0x7e2bd1d397675011dc31b859cb5de42bb2eeb1144a5ed416647a17e7432c29daf0000ade08221166f285802bcee5cdf884770c5dcc3cde588a252f0de4fc000030de1bc0017827eb323780018d6b2da450329820add108b3, 0x2ee022eb80148e579722ac46eb4ab258bc44fdea029e458bdcdf47ebfabf43947983a000158b0cee5cdf8af474e884bb3a856f0405984770c6e1672d77905ddbe2f09ec74707cc8192bc0002b782088459bca0562c33b973, 0xade08221166f28158b0cee5cdf8af474e5d9d404770c6e1672d7790aecbba944cafd1fa000554a6eb2427000da450329820add108b33700245802bcee5cde503077a6350b174cea2313f611780d673866f982cd56d537, 0x5b438737e704c0d669b84774e5d9d42fe2eebc2eb80183a91d722375a562cd8c277e988aa04f6947170f3e62cc2cf17800008e0add38b02ec885d42b78202ccdc2fecee5cde50307e3889fbd409ecbde2e5fd3b6b22a14a3, 0x7c4fd14a41dadef6139000dfcb3532a9438d07400047056e9c58176442ea15bc101666e17f009cee5cde5030c455027b1c98b8fd000369140ca6082b74422ccdc0091600af3b9737940c1de98d42c5d33a88c4fd845e0335, 0x1180010c8285b40015baf029ada450329820884599b80122c015e772e6f28183bd31a858ba6751189fb08bc06b39c337cc166ab69305377e2bd1d397675011dc32ce5aef215d97701175c00a475c89e51bad24d509ee5a72]
private def c_0_3 : List Nat := [0x66a3866088c4355c8460006d228194c1056e884599b80122c015e772e6f28183bd31a858ba6751189fb08bc066a384202607e2bd1d397675011dc32ce5aef217f2f029b2b5395fb6f988ea04f6c1f17064bea393109f12da, 0xcb19655bc1031a859aca211666e0048b00579dcb9bca060ef5d3976750282b90a9ce19bd951c9001b8771b03ce19bf72b481400015bc1031a859acb694422ccdc0091600af3b9737940c1deba72ecea0503292e99d73866f, 0x780fd00035f41398b3088e7800015bc104422cde50b00579dcb9bf108ee18bbacd528996cdb35000adc9eba7056884581767519dcb9bf18202cc23b86370b396b8097940c0eb4c7bbd1b6ad89d7e0bc0003797049c80008c, 0x4422c0bb3a8cee5cdf8ab78202cc23b86370b396bb5f412996da988c4f82078321904ef8310732f905a0e8006ce11c15ba71605d910ba856f040599b85fd9dcb9bca060fc57a62166b89968b61aa176b121e4626775873ad, 0x27a231a9658cb35517a3a72ecea023b8659cb5de42bb6c6d7c04209187cc11bb1683b4d9f53d83846214dd6c9cc630c7bbe904620007301600af3b97356f041108b37940c023b862eefa8e1514b6232d32988310001d382b, 0x120c1ded546a4e9cbb3a86242b1b4a425e17dec55721524f4db658cb211dc32ce5af85b07bf460e621b08fd30b76b123b762677587247781218c400056f040c6a164422cde51775642c015e772e6fc576367370024183bd, 0x5e17dec55f9310632f5dd968ae42f2b3a310001b382b1619dcb9bf15e8e9d10976750ade080b308ee18dc2ce5aef21e52f8c42f754b26659b66cc6000118ade0818d42c88459bca2ee725590b00579dcb9bf15d8d9d391b8, 0x1e80ac77bca06107a099397e8000bf55bbbebc0002b7820884599b80122c015e772e6f28180ff266f24e4800118d4aaa2b78206350b3694422ccdc0091600af3b9737940c1debf174e5d9d4177392ac9763676242b121272, 0x1522aa0f04d0637582680027ada5d40b3bbd7aeecd5b68af25c80ff13a8299d3f0a5f0488711d3ea7fe5c91d0009c9b3b526d37dd7bcc7c3cfd20ec27000d9eef8e370475afbc1d0000a8eae771605f910c06820ef00837b, 0x56f040c6a164422cde51775642c015e772e6fc5763671189cafcb69624e9cbb3a80606e004bbd5e04f4c43c913afc0871c96a55517a04770cb396bbc8576d8d0491d31983c960c944469dcfb8019ee8d2fda7a434be581f5, 0xbdb845bcaf5c4430deeb61c1f76b124a662677587247654f0337c8647c2a800188118ade0818d42cda5108b33700245802bcee5cde503077afc5d39767505dd592ec27ad9d39312392bc1e489d7e043895427b1413426800, 0x9700030f60960f2e0000ff13b2fa51800ce19bd9511d0005dd5bc104422cde51871600af3b9737e211dc3379588a252f0de19e00046352cb1966aa18d6b2da5d382b4422c0bb3a8cee5cdf8ab78202cc23b86370b396b809, 0x82088459bca30e0ac586772e6fc57a3a72ecea023b86370b396bbc85760c0a08082666fe9dbb13470e2b5cb898600311b616d2ca72c659670bd9f0b1731d8ba01dd9c5a759825f36557d57fe095f0c1f03b19c1ed3d90cb8, 0x57602261cbea923d0a446e034f885c4e5ad668e61800bf42e05c000cb39608e8cf6a5551b4e771600acb9ab782088459bca060504dc3a72ecea023d2f97c7d47a5daa60ced4440370eeb5e05490000aa985300017ecbbab7, 0x3700245802bcee5cde503077ae9cbb3a808e620268a015433c8ea3e15328e61dd7bbe91dc38f42fd06df419709a00023a21056e9c581767519dcb9ab78202cde503037002467ca3cb39608e97730ed49f8af470cb396bbc8, 0x6c3892ed247626775874867802a8004104420add38b02ecea15b8b33700273b9737940c1de98d42c1373a8a96b3b86b936947c230238cf98728eebddf48ee1c7a17e836fa0cb8aa0002332c65956f040c6a166b2da5108b3, 0x69ad49d397675011dc31b859cb5eed5ec6877f201bc048f21a518003110e0e89880000aae018800013446352cb1966aa18d6d2e9c15a211605d9d46772e6fc55bc1016611dc31b859cb5c04e7547c2aaf6e116f2bd7110c3, 0x7940ac586772e6fc57a3a72ecea023b86370b396bbc8576024183bd2825dc268aa564d357613d6ce9c9783123104a9f809d1e8f2651a4209a000462b78206350b221166f28bb8aa5642c015e772e6fc57636762555026996, 0x3700245802bcee5cde503077afc5d39767505dc5511dbda2a5bccc895ab112f1d10814857853b1540015bc104422ccdc0091600af3b9737940c1f8ba72ecea0bbab25d89c9783c97e027455000118ade0818d42cda5108b3, 0xbf8464002b708e885c304d354231a9658cb3550c6b6974e0ac581767519dcb9bf18202ccdc2ce5ae0248ededc228f9bcaf5c4430db0e24bb491d899dd61d219e04a3000adc23a2170c134d541043453446658cb26350b0b3, 0xc1f821a2b21c5a4a00062266b8a313b07a920011082b74e2c0bb3a856f040599b8012274045fb41588e58224232bd9b0bf47c217d7ea270c51e6618001600af3b97356f041108b37940c0dc047bb57b1a0919978fe89d13b, 0x1195532ce586a4134a6a1a354c485512a21d28d592ec4e4bc0e4bc984e276c55f998775c00ddfbbcce98b3f43ac632f2d49448d842fc7e2500a6583a94be045d18110008855bc101666e015ba71605d861e10c40cd494307, 0x82088459bca0562c33b9737e2bd1d397675011dc31b859cb5de42bb0115a355a0a09a0032de5ade99437b2e80520015bc104422cde502b1619dcb9bf15e8e9cbb3a808ee18dc2ce5aef215d809060ef4bbb5f010da4c6a16, 0x5caf7414a481542a8000aabb78bd7e0aa000ade08221166f28158b0cee5cdf8af474e5d9d404770c6e1672d7790aecbb8084f4ab026a8715484136573c6f8cc55000118ab13d59e5c25a16b0da9362a8000155ce230002b7, 0xab7350a186c23f4c2ea44f62a9ad66ecdb7c4ebdecc2901176bc237d7af199d6bc8cf320e9f6318b70431015400008ab52ceb710c622d489ec5867730a88415ba72ecea15bc101666e07eb6100ae6b7d8b2012cbda6e14, 0x7e2ade080b308ee18dc2ce5aef28181410123b2fe9d65ef31dfbdffd4820a1846dc8e3fd13b1d64f14e410710e2000233786ef96f2d08210400008ab52cf889d382b4422c0bb3a8cee5cdf8ab78202cc23b86370b396bb63, 0x7056a56cae41c35d87f89d960630002a34e8b82cb1280017b5fb0aa0000477dc1056e884599b80122c015e772e6f28183bd7e25dcb3ab515485a06a3d812ca17633abb6eac38ab27041c4003e074e0ad108b02ecea33b973, 0x1bef3b8b00565cd5bc104422cde50302826e004bf174e5d9d404770c5dd44a5e318a9d505671fe27663530960384c600008e885c32b74bc5de080b3794a245802bcee5cdf8ac4df6bd1d39767506e1672d7790aec04830, 0x8202cde50110e22a9622894bc4a37d8b25e8e9cbb3a8370b396bbc8576631cd00531b7b1c998c000a24c6e9e31a0012f2fcc5e9e9566ab31a00008871155bee082b74422ccdc0091600af3b9737940c1dea1647a91cc618c, 0x544001cd703be0d59ad6857f2ca7172180009e95608cb2e634000110e22ab7dab782088459bca1600af3b9737e211dc3177bf690711ac45129789418c6c22549f62f4f4ab046597318000bbab708e885c30b00579dcb9bf1, 0x7c4640cba0b9daa48000110e22ab50e115f62c015e772e6fc5643042fc6337d8b256f041108b379411dc317731b8bdda2d653cc090c21647a91d1bbce5ceaa953d0bb30101bb800df75c2b22a2540b99725d35ce000032a2, 0xad8a381c0007f80e01c0000221c4556a1c2211d10b866ee9697d8b00579dcb9bf1590c10bf18cdf62c95bc10166f297a3a72ecea0dc2ce5aef215d8092eeb593629e604f414a6227f3bc90c23d48e8dde72e7554a9d4950b, 0x1600af3b9737e2b237dba74425d9d42b78202cc23b86370b396b8096be8251ea4746f57505a247c40e17ebbea8d1e01c00056f041108b37940ac586772e6fc57a3a72ecea023b86370b396bbc8576d7c042098f2ef81c570, 0x221c4556a1c22bed10ab78202ccdc02b74e2c0bb3a81e9bec59009cee5cde503077afc423b861d85dc04377036a4b17b0d558233113dda80fe779038734da054a4847c6874f329d4a1e04348707000008871155a8708afb, 0xf021a43a9200011c15ba71605d910ba856f040599b85fd9dcb9bca0609833ac5c8a476d47000023bec596f2442ade080b33700add38b02ecea07a009cee5cde503077a021cd3681529211f1a1d3cca75287810d21d1f000, 0x6b28f523a37d1ef39473f8c93921df29264d1e0c81974493b54900056f041108b337002415ba71605d9d40a90e2a4a56e10254a4800011df62cb7941056e884599b80122c015e772e6f28183bd74e5d9d4008153a7994ea5, 0x7a09693301d4cb889fca8e47c2a50b2379615b08d20d7c40e0002b782088459bca0221c4550ec0700cf50e115f6c133b8b02fc6e015ba72ecea07a6fb1645cdf884770cb396b809060ef5afa09c5ec37113dda80fe77923e, 0xbff88b12b5986050f23e5acb647770b1763f7b11f000070f81d52fd07000008871154c1110ab78202ccdc02b74e2c0bb3a81e8f2b3b9737e2bd023b8659cb5de42bb0120c1de8ec2ee02350e115f60e019a865249b14f302, 0x1ff129fa000bfa759bbd466f17c6f6359d1fa6745e367840034f5da653a931b378000ddd8bb770017c6f635963fa3dbb8007359c337e759dea4b12acd528994af62f5ac9b14f59a5ce0018ae16286a48005fd5efcc1f0005, 0x7c0f8000ff13b2c23f00000f6eeb9a1484e0015bc104422ccdc009056e9c581767505dc23b86cee5cdf8bca023bec59071070632feaf747da8708ae715331ceb2ce5ae0c1deafebe37b1aca3dd1fa649568b105322369f4, 0x53c9b350dfd5ef84573bc27e9a7970bb43ad76994ea4bb2208048a998e0c1de80842c8f51bc6d84e3fc4ec7e39404105be2020000151d505701910c10778dec77bf15e8e9c23b860202c0bb059028f206283e83e040003fc, 0x70c2c015e772e6fc6080b37940477d8b20e2bdd1f6a1c22b9dfa69ebb4ca7525d97855e5bc010be0d618cb3dc7e04000011df62c95bc104422cde502b1619dcb9bf15e8e9cbb3a808ee18dc2ce5aef215d9770e26301c23e, 0x1176994ea4052920eb4c7cb62090c3155a3c0dab622be0d61a6613bb2cf71fb198619040a62f5595cf2ee5a5fcd7cd823f8c4f3c1c814001765e42bb5ac9b14f58284e89157c6d7a28b80a0003180e2fe9d62eeadc23a21, 0x784e9cbb3a815331d672d7060ef6f835867b8fd8c8148db2087f89d0df0800a000023bec590713180e11f17756e11d10b861600af3b9737e304059bcabfabdf50e115cefd34f3c25e8e9cbb3a8370b396bbc85760240865e, 0x47da8708ae7152f09fa69ebb4ca7520820200a72f2480288f6368ff13b0803788690a040002b7820884599b80120477d8b20e26301c23e02197afe9d62ee11dc30b00579dcb9bf1794bdf50e115cefd34f5da653a92ec882, 0x5e802312e02a80bdd1bdfd8f2b2112577072001afa0977c1883928e8a21bc1c0006c2c30a1a7bbb40500018c0e20477d8b274e0ad108b02ecea33b9737e2ade080b308ee18dc2ce5ae025e503077a5dc04038bfa7597bcc7, 0x74e5d9d42b71666e1672d7012f28183bd5fcbd00a625a80bdefeb04590256bba371fe892a21f40700e63c2fda8c0e0000118208f40807172d84582e221600af3b9737e2b80c60aa74e884bb3a856e2cc23b86370b396b809, 0x2fcb217d895a808dc1c83e4491e57ed460720037dd761185b2814ed2d190ca7138a4c0f8004787b08922c576c86230b650207200038811020e59ace8f8208f708b057bb88823a2170cbb45802bcee5cdf8ae03182ab7d8b2, 0x61c77589bc00b27581c800df6d8ca0c701fe89e2748427472a814eb26e540c793871616400011df704123a3d0e2041cb61160af7711047442e19768b00579dcb9bf15c0add3a0aa74e5d9d40b3370b396bafe012f2818008, 0x12d86fedda3acc38eeb137811c07f89d89c7fa2b42125454000010070ce408efb82091d1e87172d84582e2208e885c32ed56e9d0bb8b3794a8cc63a70562c0bb3a8cee5cdf89b859cb5d7f0090600e6fedda5ef31ebce25, 0x155bee080b3370025e503077ae9cbb3a86be825aca3d48fa3c1c339072ef8310722a1896a02f7bfa3d0bf304590255472371521bc1f4201fe0e0003a7056884581767519dcb9bf156f0405984770c6e1672d77940c0a0afe, 0x790aeca0afe0108e18bc797b08904fc5907d08f2e9de36147ea225a672cae59e2e4b97619fa6910f2111700006606c9418f000ef83106fd4a0e400071022041cb61160af7711047442e19768b00579dcb9bf15c0add3a18c, 0x9086be2c4653ce8fc002096be2c015e772e6ade08221166f28181b8012ef40884770c04176838734e9cbb3a8152fc5672d76c61c5cb61160af770a35a34463312af7bfa3d01c8aa590c10bf5eea80017112e04e85dd51af4, 0x7e2ade080b308ee18dc2ce5aed8c1c071022041cb61160af770a35a34463312af7bfa3d004bca060ef5cd0a92ee3b0552c831fa9504b5f5da0e6f754000b88b7d8b25fc8bb24e4864c77c4323f67b7637bb2b71f8d917000, 0x7bb851ad1a2012e6854aed3182ab7d8b27940c1de9415fc3b0bbb5f01082712d405ef7f6f70f4608b201c98fd4a8b8d9248de5bd0efef6470c5e3cbd88b27791fb3d10f13843800bb1bdd1f8001619ddd382b4425d9d4173, 0x8618e99a319c2776987313cc39895bc101666e004a380562c33b9737e2b4402ba72ecea1672d76c6bd125a49d5a95d189a773e6880067774e0ad108b02ecea0b9bf156f0405984770c6e1672d76c60e038811020e5b08b05, 0x735851ad0876c2c300a5fdbb531ebcb5861c77589a386eed3195e62cc2f0334e38688c67399a2908540390100000477d8b20201c5cb61160b888438147ba0e30a35a734631b0dfd6b0d3334847442e1976d796eec3195e38, 0x28820042bca1d60b1fde772ee0ac5815a2e6a252f3f131ab101c00010a510162213700240837bd512b456011000e9f3bc1056e0ac23a211605d8b98b370cea1f89b8012b396b811df62c83898c020bb5cb61160b889ee838, 0x3a77c202150000201d79407c1a86f6bfbaf3bec591df6b3298df5e93488886712c9907e95e9eb3e343019c1510d1863287868b8db2933310e0004014410a0b05802bcee5cdf88eb7f6568bbbcadf60e144a5ec5e4a038800, 0x9fc21c000802885dd1082b7f62c0bb2b5bb59dcbf15075eaeca03e0d43846f6afb2e60c00857910fc0dab6259ed502f71becd2695c013025a889c4cc82b67b5d4c58568fa9ec1c49ce21c005da280f8350ded609846f5887, 0xc67807a42025a000428802898baed1407c1a855f146df6c99e50eb058dedfda096bf9dc15a211605d95a95a0ea5ccd09b8bdafc4182ce5fc3b4049241e8c11642d76c6f2008baf742670c918a0e221ea58ffafe92de6a39, 0x83f3144482221871257e36d16660a4ae091f0d029225aab6256a052000756241c4000ff011022000755d31a5000e5dcc10a214003611a2344001c8945344001cbb9819a6300040a8163346680037a80c9212d2a0000159bd, 0x3db6251723341b88829000055729170002882177dae6451648f6a113da000155cf3da002fd1612c200040085289bec591df01ee508b3e0d437b708a1b1668840595a05c17406b7534b031f23767603b9fdbaf36c7f8f71f4, 0x462002fd2593da00042880288501f06a1c2376af6afb60886cad0b344202c1705d37aec07737501e035ce80a709a5cf01a5818f9031b767f6e537d8b23beafc6a42022c14a360281135060fa762746ca0a1492c32c5e28ac, 0x554ab39a2ac0004288028803d0dbb0166884d139872ef8350e110165681705d01b031babe46ec4c4773fbdf62c8efbaf742534ce1923151b2910892930ec3e636d16c1585aa348b88b12e269c47b47f20b45d265e2964, 0x470922912e6a4165ce50df00052505c334900010ba167348e00008010a5110d80b166885bb40c6eaf90ab0287600b87715a01e17406b9d014e134b9a5728156a3d221be5249e09e86685af85ee5dc945eb8df000ff02a855, 0x6ec4c5ca6fb16477d188df36c744ff1ee3e8926af89e44b0827e58922cb3528e22b3259105bc52c800042a794d52d928800df6b99145424920004014410b7b459a2143602e063757c8dd89895a7f71b0145412ac9d86fbc5, 0x55565c29000df67f8fa24951c000a225c36c74534a5c00157e729604d20004046ca440a12e00010b7ef11a5b3db3512c800100214a23e0d437b7088b344286c05c0c6eaf90ad02e0ba6f5d80ee01e035ce80a709a5ca09a5, 0xa400042944100501f06a1c2376af6afb60886cad0b344202c1705d37aec07737501e035ce80a709a5cf00636ec4c5fd946df62c8efb26344a35cbb9821414918964808bd514e25c4c3f92ca5c5cca3a360280af506d5a76, 0x10051122a1b7603504f16446200151ae0ab85900016781b8896e36110e000a2085100503175da7c1a84a32beaf2a9443a1b16603c0595a05cec110b946eb0302e8ee1246f406b9d014e134ba032a0630291678138896e361, 0xbdbbec591d351cb12f733d47f7612e10d22ca9636028a829d9342af21a000154dd55e0037d9fe3e92e552800100214a242048a03dca21b7617b77d8b22c88a6f733d47f76086a5c22c37cff1f4972a38006f4dec97000085, 0x29968a4ccfc2a25f112ce25dc001c51512a2000a20851000b0078db71afed0d80b6ed1b2a08285ce001c70074346d92a541568000032544a8001d794da82a94000854d09ba6a5a23daa380014410a2021000f72ee510dbb0, 0x51c0004014410a0b0078db71a86c05b7505c17406b9d015030c639872ef90de94134aec0773fb6ec4c750dedc238db16e22c4d3d9fce255469157b8fe462435472a5568b9d02aee9a8538e0499b445e8a8d0721a000429ed, 0x7425340d83399148acc8ac1fe326bf8c90002144014464c14994ea4c6cc5dd56a110f846f6afb60851b7d93105836c31a1b01ee340582e760e520605d37a540f018c214a3486b0d60aa5166a33c5e8e9472ee000b594f560, 0x5469157031775421f08ded60abef136255ee8fd87e6255823126d65192000a2085100c9829329d498d98bbaad4221ef6b0428cbb9d3e77056884581762b45ccd08ec1666e1d43f1794b38768092483d1642d7023a95e43af, 0x40a25a2db8b0010c19334d67f01058bf6beede1905f95f1885c4800bee72e47378000bb8e9c0d67e003986015dc0004008505a5101600f1b6e350d80b05c174dea03818e51d8092263bec590c92a0cef4f18c55dbc8efa5c, 0x2cecfe7b3890d47a0a1ac4452e44a338bbecc81cfc0074d7adc8800d3da2ef262d68ae98000851005110dbb048ab8197d7873e000400852880b41600f1b6e350d80b05c174deb7534aec12a35dd4360002b8b6b3b85c8800, 0x4837ef1180f1b6e340582e0ba6f501b7534afec496fb165a79fc86a3d117a022ee5f98bc4624daf4ef000329de57699db9f0002004294405a326185fbc460b0078db71a86c0582e0ba6f501b7534aec0496fb1642c59334d, 0x283178b62e6b0086925c659e05222f00005571e3280005a510429bd2835e925a1484f120a4c5e0000aae24480013d6c03a184e0019dc037e8001c7007436ec00582e5e88a56257879e0004282d100510160aa45286dd82c4, 0x37a80c64c30722e7dde46d72d9cefb20512d1b06480010a200a202c1930c1c88aa45286dd82c401e36dc680b6ea696063e405c175bb6fb162c99de39648ab80a361179f0135262d7e97922f34537383e3680005a510429bd, 0x71200042b91df62c9cfbca512978389285f9a7b45ba6e61806f262d808d2b08e21bccd357c5eb74c002f6b89712002f4ee681ed6402ea1beeb117e0717220004294405a2037d8b2162c98160921b686c07b8d0160b9fd85d, 0xe60256410002ce21f110956c31b4003f6733a85d5ba6000200a208519288459bca1600af3b9737e2e9cad177860e24c3bf6588a252f0de7120004014410a2c464a211662c015e772e6fc618391640e9cad17764ce25623a6, 0x14f216192270a400042a7a118ac2cfab000021551efb164ced2e23f61f98975a7a55930d758005c09d2cfcc3000e25d346dc222a97defb165a79fc8526532b4001d594728c0017e59125651800df62c994ef20a4cee42000, 0x10051042c84df6e25d31461928845982b74e2c0bb3a83704933b9a18da044ce611154bec7a1737e328cbf0ed2b4b396bbc8012f287635f4121d4bb808162c9b1362595a9d1702a331f05575852d498b71b31756104843414, 0x6c2be5b90c900188861b610ea001bcaf17ac01002000bae00c0233a6857b40200028820042efb192e9f3b977056884581762b45cc599b8750fc5e52ce1dab5de42bb712e9a368aac22bee4105261ac154a265c5f03829000, 0x641881eb0001005104282b74e2c0bb2211666e076ba8cee5cdf895a59cb5de43ca162dcb0326652cbe166ab0beee25906204cc001891a3254fc1c480010051042a21166f285802bcee5cdf8ba72b45ddae98735567158000, 0x308000168852895532ce587c2bdafddde192de4bf0f47d02cc04bca1d81d59362d163795a55e75f0f59ae9873552120a85f946fa8c214b2c6fb1105854486100041886c27e5180004f212420000a810ad04840002c6fbb89, 0xa4da594e58cb2c9aaa62d7e97683ab56510501f0af6bf6011bc8b1bcad2af3ddec5ce9f3b977056884580102ec568b99a12fc2ccdc3a87e2b38920f45aefa1b1b4d5dec7464a66e18b14c260f68b7a77340f6b3c1784a7f, 0x76626c479422fb291eb15203f368020003ab119eb0008a14b811266000201fde2d8249992eb6c11f1411013a4ba00040384c5ad2af3a08402ed69725d9b54f8a9643948974000852a6089102660007561ea2000051042880, 0x100c98588526d2ca6aa658cb2a2316e327e9768a062e7c2bdafdb79009795a55e7309048160921b618d0d80f71a02c173b06ece51fdb75818174773e437a034a82033c0e75cbb982151500511363ae112e9494cc4e900b6c, 0x7ec011a50523acbdeecdebbffa920697dbe074d9dc043bf87d8bb33c7014800140c5d9218e97d000d280f8aa8dad35fb378bfabff16b3fd49011aa8520002aa36bf6e7607efcc8ebeed100f800bcd79da081f0005104282d, 0x4b8ceeed63f65ec5d8ee370a40000fefb1642aa36b9f69afd802052308de2fbdfd5fecfe022f8c430059797d676d073105200059da69d65ef7aeffc0dbe074e02608c3ec75a2dd9d48ccf1c184001bec590aa8dae7cb3b4d, 0x62ba2a6e800629cfa630006fd0f402cad0010f7193166fc4faf6dde88cc121e800bfb778eb446000c9dfab166fc4faf6dde6030f400646c8ec99fa800bef7e6c5378000fd6fb5f769ed5400004df62c85546d73e14b15ef7, 0x288bfceb02c436ec098b615f388f07dfb6457e6f532abdc94286542000d75764e2a18000c3ab2acd38800369652a22aa004bb4cedfa62dbb27597fe896aade1c3e62cc32b66ee0f69ac6afacad00131a6ecdd00192304317, 0x8b86c493c630a400104b5faf789f1406ba88000428802880b41600f1b6e350d80b05c174dea03818fedca092008da594d54cb1966568633c1151a697d682cedfa662cc38b6ecb003acbff453784a8542a118ca8400042880, 0xa84ca5d3e772ee0ad108b00205d9a9554cb19654415a2e6684a097e1d82ccdc3a80eafc5e52ce5fc024920f4e60b5df434d2facedfa34178176716e62cc2759802ff6f1a29ae9aab4a61db0af99095123dc1545e6b031486, 0x760d76afac4ace0030461b60f570002fa98d822a58002882141688005803c6db8d43602c1705d37afed915f869e9cc4b2058d9508005fb6d2ca72ce580eb2e1be4b8000cecc75da7c2bda56800100214a202d008149b4cad, 0x5c174dea03818e50491310a4da594b79bf788f2ce58aa8012ed3f4bb38b4eb3015ffa26a154bc1ec6af558abed7a77340f6b35717a8c30d47a1c5e73ace630920fd85b5080004685b0b40035030ea24ba80705886d2a229, 0x10a0b429369652de6fde23cb3962aa4b8bb5509fa3a7cee0ad108b02ec33eece2d2b45ccd09411666e1d437c6258457fa5e7e2bf876924186c5408ad1347a9efc3224fc00067a7e19e0004014410a0b41600f1b6e350d80b, 0x95b88eaa00469a5f5fa341bb38b731304602bff2468962f3774560f6457e1a7a73a840b0490db0901a807b8d0160b82e9bd4067a1c5cdd00051042a7374f9dc15a211605d8d09853462ccdc3a82484b87ec9ca84000a2080, 0xc9f374004adc22c15860c395a00198337ce39c9994ad0005f77d8b20a401315ef771e9719de3f62f922a3302c6d76b5227e000148023696539632cb79bf72b53f17d9bad073097d000214a208005ada594e59cb0149bcdfb, 0x2b45ccd08b3370ea1f8ace5fc3b4049245acb456b81175ee86a9bd8b116091cd72000d873a673802c32ed313ad6c39a2661ade00189b0ecc55ac00667dcccf607ae56b3570001d66097f6a5800d49bec59029ca0cbe56b4a, 0x7c86f4a0a033d15ddcc18c1eaa794bd7f8464108b5812d854e66d843802d40002ab9b6100002a99b334004a89205f2c08001ae286b057f001cedcbb981ea3d4001241fb08ebb80010a20016944c22c55d3e7705688458176, 0xe60d34b3ae5b10c5ac60006d375ea5b79bbd61317b3a7357c194b5ab100019cd54b080004014405a214be80462f91b50a7e0a4bf2fe984c22bdf03efbadf5c85a9310582486d86a016569ca82e760dd91d375818e502ead6, 0x49a852df59e42253a74d1b000230b651ba36000ead1ba360002f00779486dd86fb2d2546cedd529c230b65be9d4852c9000e7702e0528a514003985d7b198454a30db1d8bd6b29eac164000305b08bd6ef1d66097f6c7000, 0x4a49ae9d26b00001938a520002020640b0bafec98e07c8d08c1b560cbaa6d2936d1d0820668c298030800080288fec4d85c6d8f64dd2527af5b574a4bb1e9480005e00fbede521b1668e9d82215ac4c553a9854164a8dd64, 0xbd79a59eb5816b873115721224c4160921b602cad39505cec1bb23a466dd6063940ba3b96b2cdb20f90d29bd01b02e0518c51546d01b9d5484908100a708309f51e538a79ab065d5369ae8b5ab324526838910002177da79, 0x4e2ba51ca37ada89450cf08465e8be1049324100058fa025a17480033860e8b271001847040b56203080034d67e2d40008010a5101697d008ca75263662f91b50e2d4fdbec292fcbfb52d7b984c0f84586315cb7571a2b32, 0xae56b935267b68b9ce89040002158a9ed2993028917cae40019fdda60cc3352369cb596c89cc9918546600006275aceeb0ecc248247ccc2a6cfc0002d2880118be465366f5019411245f750a7edf6149de667bfad15ac298, 0x180004014405a214beb1516a0118be46d43bed86e22adf96dca27e0a402cad38605cec35cbfb74e1747708c02fae0758920d4dd8de80d7c869526a033d0e76bb80a72ee60c62977797f6a5d5c1ead15995ebcd2cf482358, 0x208000a20851000b5ca0912fa01194ea4c6cc5f236a14fd8b5a55e6df61498ab0cc5ec371156f16a4110d9720400e006353412e9dafa211605d9af5fdab8684a0bf10c8bf87692468ab4408baf74268ea99db3cf15a27889, 0x372d8dd7ba129ba9c825534b470cedd9c8ac6a006000412d7c21e74ce625cd40007f810c218000544108200008cf8b423c502f01804364351a35b8bd46def05b9b86436dedbd36a7719e741e7ad059f08267d2080034067f, 0x6a6b11f8820000200a208505a010bea7e653a9316e3662f91b50891184d2af36fb0a4c558600c16b8bc0c39501ec34b90206f60e311353412d7f3ba211605d9b5dfda97572b7bf10c8684a09b868abd168ace2497ad6b811, 0x72e20c003fb736f51ec9bb7080bf4d02f000cb59dddac5caf97ee49c90c815f000e60f8002e017ead6593b1fd1f025af000100fec4ca078d83080008574f9dc158b07c65cc38bf158819000080288215ca80f2e4081bd871, 0x7f6251d7c6c325becce69734ae68dce73ce97b708f036ad8885932d57dbc8efef4ade5018bef6c4b89845af747ed133164f49ace21cde0c7020c319e0640509b68e8e820bd041f8e7ebcf44d431a6b10b1414d4b7b891917, 0xa7c40d3b1df22e001fe01c038000a22f74424c6063751a249205c0a25aa56fedb45887b445d221a6000df9a9abe22c000852882010dbb05c0914058b3442dda063757c85681705d37ad687700f01ae7405384408d3552956, 0x4726bd0823a1a645d8be49c90c808b80010a510407036ad89b12a451668850d80b818dd5f215a05c174debb01dc03c06b9d014e134b9416ec4c4e9b5a128e531139adf62c9cbb983183f895aa39b33aca601c55872a4d42d, 0x44202cad02e0ba03498bb01dd031bab176374624ca9e3b2764000170319272410a3b302e0529f3b200040085289c0dab626c4a9150d95a1668840582e0ba6f4e9b5a7603b9ba80f01ae7405384409a5dbb094729889cd4fe, 0x743031f2697282dd898b947346e739e744e77b708f036ad888592455c020c0a625c4c45d258d372ee60c60fe256a8e6c94c0390b4ecc9a20677f42e2e6538d8fc2d653c8eab1883001927243263f00004014410a03d0d8b3, 0x2f4532785b44969aa72dae50e0300028452a59205117000b11449641a6000401313a2116360940002144014443602c59a212b4fec1705d37a74dad3b01dcdd40780d73a029c220469a251d7c6c08aa95af18a325becce14d]
private def c_0_4 : List Nat := [0xdf614802636c5ac5da5646bcda844880cc0ebdd885fd16b7edbe623c4cfe4100642620b0490db090f8d14a450160b9d83fbd72dd9ba85d1dcb11f21a537a0362f141406e740538418583cdcee16b220c4a0d381645e8b271, 0xa96bdeec848cb6245c38b5785846ae60762ad159960fcd2c6848800674d02f80b50017f57ba7e2fa0132de2f64efd703ea1309846ae31568accb07e69634244006fb165a320158e029894240001000b4a2085653a913f17d, 0x2f453041cf0496929274f2740558c0cb39183c0418002889f8bee0f67a6e733e74dc2ae1acd1610676400546646c7f07e74ce6c6e00b5a650d674798400021440144436ec04624daf42d400329d489f8beefb164148025fd, 0x5803df182e0bbae5babe40a48a4d2bb058917afde231b63b806b9d014e10dea03282fedca09226203194ea44fc2c9cb32f8056380a24512830a02625c4c34f0798461f02e0518c373a7ef311724845770dd94e2765acbea, 0xb1038afc75620c000852885f42900c12220f3b82b4422c0b98b37e2b1038afc64efd406000100214a202c01ef8c3700b6ea6941705d760030beefb0a48a5620b51078bd7e3277ea20c0008005a5104297ddf61b805b76, 0xf6f70e0f6b2cf6f7091000214a208005a148beba68db8457db7c7f221c9882c12436d0d80f452915c680b05cec1ca0d3d72174c615010e00042944cee0ad108b02e62cdf888310e001d35fbc46d8441ded2ce21c4a883, 0xbdc4adace8f2be8111e4a12f4810002c71a92591e00033862e5420400051042880436ec00582e478b614f56337200191345cd37a492984000200a208505a0b0078db71a86c0582e0ba6f501b94124ca75263662e40c8690d, 0x2a0631cc3976ea035cebe437a50498b2910e148beba68db8457dc82d48c12eca7e008613079b9d4d9210220400051042a7e01ee5dcc1847285f77d85220681102000100214a200f730e5d0dbb00160b87760f634cf734e67, 0x282034d2bb00c64c5948872fae9a36e115f720b52304bb29fb7dd8e48ab8118aa3c453db12e26840bdc7f116122434c2204c1e5906f95f44aebcdb1d1a1f3f0bd0df0000b44014410a0b007a1b017ae5ca0921b6e341705d, 0x1000b4a20522fae9a36e115f720994efb2620b0490db43603dc680b05cec1ca6b90ba540c60df7f2c3519acd5298bd4723a1be000168851005101621b01614807eb97282486db8d05c174a818c51ae61cb9bd3c080dbabe4, 0x59c3b4049241e8b216bbc85764360a8862bf3db12bf95eebb448e48022c5c3799c82829e42c3244e03000085904e9a36e11df6c1532b0d5298be0715f000215d346dc22bee416fb0360ccc798d7f38bd32a9481c43400085, 0x31e0460a99c10c1be0a0a790b0c91388700176716b04d3e434003294fc5f66eb3b0180300014410a20194ea44fc5f77d852008031d346d609846ecafb10e37c043a7cee5dc15a211605d8ad1733425f8760b3370ea1f8bca, 0x2ca6bed759a0ff2002887f0007b8ff53e1be000eaba51220004014410aca40665a2fb00986052b1d8957bcf665ee580263462e9fb7d8871be244043a7cee5dc15a211605d8ad1733425f8760b3370ea1f8bca0124907a2c8, 0x5ee21efe93e0401904902c7c61b80582e0ba6f77db76452ec16237534bae498a451a62462f2031b63b806b9d014e10613fb1285045ac0a8173db1127e3b29c4bd14c9e16d0d924b428938a6a6a9ca37debba0a7ca1e3605b, 0x34a2d4100002882013f329019968bec0261814ac7625c4cc3d7b804c68c5f2332f10f7f49f0200c84c41606e45291405bb01a7ae56240b0ff7988b87f0000b4428802885f59480ccb4e59978520098d18be46804c32c7625, 0x74f9dcbb82b4422c0ad1731669e9f8bca118a8d564c3018000429441000b77d9310582490d80f7c69152680b05cec1ca6b90bab8046150318a8d565650c8000a208010bbeefe93e0700810da297c61900582e760dd42eac4, 0x6eab88d2bcf12200042944cee0ad108b02e62cdf887158821c0046dc236397de25c4cc3c3f800653a900633b7e99400600010051042a7e6520332d17d804c302958ec4b89987af70098d18be4665fa937d90d0ff98810064, 0x7c86d803b4d56d7ad72bdb5d82b1e28e47d953ca63b6a2a45c0002a9a4434002bf589cc119a39b203080002d10a6f4a0efbaf082d13cc01285f0a8cff16a000155c3128000400852884f84382c1b61b807a4571a02c173b0, 0xc3dcc0958ad4739d1eb8ac0b6f31b616458963308acd467640b20003ac1790d95a16688405b7501e0b82e80d73a02af695f69aad8e0d0db50558b200000e86c2f21a36c9529995f0019d0738ac78a39c000e71c99d073800, 0xaf27646e88c6b976ac7b06618dde77e6f1ba000c224bc5ec31bcdda79ab82b59dd61d62d324cccc23746e800bf4b04ec800baf7ef11b61c48610002f7bd803c5985e43602c68b9872e56910b7534a4c41705d099031ca625, 0x99031ca208374db5dabd70b8f64570e7ce99a6328ac2c8b115fbc5308c554b8c2c447a0355527d883c6ebe000a00700bf520c2c98d8746ee8111f66f1f2c3092c8d9266406e80008d0b10200030892f08abf5887591ca8e, 0xba035ce80a709a5dcb9d834a4c42640c7298446eb6c0b6f5c56e73c3c2b1e28e48caafc61551c447a026000c228685985e43602c6880f1ea434db1d6bd8761d802e1dc56910b750ba035ce80a709a5ca0b9872e695bb131, 0x15cf6426000bd8178038b343602c170ee2b4885ba80f0ba035ce80a709a5c68b9872f031f23767283512a2c4bfb52d0d10d22e130b0bc51599d33992b0980010d0b30bc86c058d101e3d4869b65ef7b1d802e1dc56910b75, 0x15cf645700000e2cd10931c45a339823361b8bd1ca8e184000038b34421790d80b818dd5f20d13b00b87715a01e17406b9d014e134b941730695bb2977283512a3155f6afcdb21abd830b111e8098524f693fa4b25c738e5, 0x36c01d0d05e4362cc07a54016568172211a8e51bac0c1a2a5c2e8ee262dd9f21a53b0e5dcc00d098e7405384d2e3086ecc026658658bc51599d33992b098000a48dd1ba0000d2213d07b49fd2515d25a0b0991ba000738e5, 0x3243080002d10a028de9412925f2662792a6434834a70476351dbd974458811800100fed610512ba0bdeb36d04608c0014405a21407b9444a3fd05a271853023d17a2f81ca1a8c200085cda8a9960308002fb57eb12a5dd7, 0x21a3901180010a20016944626cfe479c033854c6ec971be778d78e4a8f635698e50001780393a2a74f86e80005a214051bd3d0c4d5f8233b2cfcf69c038c08c0002d10a51007b9872e028de941729bec5a84c18408e774f5, 0x582486d86e0d403d22b8d0160b9d8394d72dd9ba85d1dcb89f21a537a035019e873ae2ebbb977303d490023474b5ac68230000b44014410a02c07eb9318a5dcc3970146f4a0b947600b989efb184f14118e52933313cc65, 0x7e2b397f009248b5c0899c346648c58c236492e271331ff0ee3b87dccf0cc3c8230011c2812271840004008505a510beefb164cef7969e0a49f9573f4ca0010061df62f8e19c64f0ffa3308e461237f57be07adf52ef1131, 0xfe08da6c0d3a6b9585b085f98201180010a200a202d2fbbec5969e0a49f99daaede4fd32800401877d8be3867193c3fe8cc8d84448dfda96bdf03b13ade08c043a76bf9dc15a21160040bb3c098e568b99a11666e1d42ed, 0x653a91b4e35c557671b46d6958471fafbc120332d3f9430c1daceb281facf575eb642030004adb1d76312af70180000205201808eed140c5d921810040000313f17ddf62c829004676fd34f2aede477f28317c8d8e19c64f, 0xd3f791a502300001324be06fcbf2a580c7cb76afeb29d49a1d7be35bb38d824546c82d2b1ff41e80c4411b4d81ab94060006958ff2d023cd2d1a00e0fccec6411800d66caaf5e6764208c00004c92f817e54b6fcc0b17641, 0x58bc3311e04bf6be248e0fc06c84060001878518aaf8c421480063d69798b30b4a046000026497c0df8065ed69ac758b62ec82ca752369c6c07e369673a6f7411dd93acbe2475f7c42d1006000046c46f5e2168c08c001d6, 0x5296683c80010a5104002d0080318be472620b0490db43603d1d23371a02c173b0729ae42eacd2a06314a28e046000023e0c92df80633b7e97f0efe2a0462c994d54cb1966ecc3d3acc06fbded6f1629a68526adc153ff09, 0x5cec1ca6b90bab34dea033d15dcc629451c39400080288215d3e772ee0ad108b02b45cc59a6c4cafc5e52d15aca794a59a0fa0004014410a01006317c8fa331382374f9dcbb82b4422c0ad1731669b132bf1794b456b29e, 0x86a588003fc03c0780014410a45d6556442965ecf25b2ba0000aabc22e000429441ce58e8a9563136ca7320c1ce00042944ac0832d959a4d039c0008528820016b610080318be470fa4c4160921b61b83500f4748cdc680b, 0x71a02c173b0728fef5cb766ea174772d67c86f406a033d0e76bb80a72ee60c6120226a795b0e7504a44ae9622c948cf74600514e47380010b9a9312619be5900008010a5100200c62f91d3514e4d0078e05a73a34e4a5a0c, 0xa23310e112c0002c015e772e6fc5b82efbdadf1bc95d0005104282d100da594e58cb37640200c62f91d8b62d602759bc34dbef6282918ec5cd07316615f183d90e81bb6c3c3c8e56c2f958966a2620b0490db0dc1a807a3a, 0xcee5cdf88ec2b4e85aebc736d2c6978ac4fa09deda198d66d4002b78208285802bcee5cd108b37940c0dc0091fe5de911d17dd6654117d000d5b9852be06588002222b669269bb720c4c0000802603389638076e69dd798b, 0x2eeade08221166f28c38b00579dcb9bf16bb664dfa82a44fb90780022e2c015e772e6fc566963822ade08221166f28181b8012e9cbb3a81fe2750517d6ba6d7089b50010442382b74e2c0bb221750ade080b3370bf967009, 0x472f250c0001600af3b97356f041108b37940c1db1b5bf788fa2be122efc56696382258b980102ef8449f35d30e83ca42172e14a6be155472e6b2a9892e0001b482bcee100b837072784183170001040bbbb17dca090b800, 0x6e0939b48fc00189f14314478d6525616c2f831a6b31c2093800329dc384198a4a000e6994b5ac2183d98a734780001553d4760005802bcee5cd5bc104422cde503076cfc5d38472b45dcfb2b24f8bb065e557044f5b3d5b, 0x12040bb995224c18b6a3b1b526c4fbc79f261ccbce84782f86d00033c680b68a3c939231eb262da0024d96d13ef1e7cb37337840b68003aa3bc778003384eb11e27c0d7ed7ba271477f64dcb62fcbf67923b32e66c7e703, 0x4426e004b7b02054cb61823384e8b1356e0a9ff84ac5734da79823935e842939685ac3f06d70c6e028cd0c9b9f227c6d000274038039532d949cce0eb7f60b0581764426e076b7b1defc42f15a59cb5de4363ceef2818141, 0x6be02104e5545827e41c9b0723c81c8000599dc75bfb056ded1085e2b42c0bb007370b396bb63340f28b9830282024a996c3044e8b1369e6149cb42d6caafa50622f4594d24335c7803f00002ccee2c1e502b2e60c0a0807, 0x1605d8039b859cb5db18097959dcb98302ee54cb6182734da798352aa8dc0a01a131cc5c921a01f84df2e927072df96b611b3cd0548bc02db39a4322c072000c119ce6092d17ce89cca6cb68007940ac586772e60c1bda21, 0x20d7d049532d8608ce13a734da79803932a449833296b59bb36e107be24c88331bd686644a1a36d1addb1f224f10a9385f0ccb529943e1e83f01c800266ee87e0002c4d5b82a7fe12b17860da1d6fec1602b6f68842f15a, 0x5c624d9899bb175db899a0824055602ac1b15cc2f862cbb1640a80008d0ac6c00002a3600a800b23564d899b0007568016d000589ab7054ffc2562f0c1d6fec1602b6f68842f15a1605d8039b859cb5db1afe7959dcb9830, 0xe1bc3f8903929c9b32abe945e8b11209fc6726c818156a5551b8140342638d016d90cd05e00150007564f96d000e69bd9031e4f2815af4790aec75bfb6c79dc58173060504bbb5f010824b613a32ac199496dcdd9b708339, 0x600bfd4f62c5c2d2af281500049c314258b040c83c921b4000030390720019c333cb37dd9cb42bb60e4000da1d6fec1602b6f68842f15a1605d8039b859cb5db1afe012f2b3b973060608b1356e0a9ff84ac5734da79870c, 0x412d7f3b97705688458176020decb9af43700c004ace5fcb5db1bc857605711e27c517ed7bc916281aefedeebb8654893291e85f9b735acdd776f860f126c101cc7b2b06b117ae38b866ddb1f23414a010c131b5815b926d, 0xe69b4b29cdb9b9ad0eb2f00b003a21370dec890b0cee65786606c4789f1437ebf6bdd8a5fdbb97c307e051e85f9b730460122eeedf75fec871633cc798fc8f9070005b0ce13a1d6fede539a2c4da7980070bc0b0a995a, 0x89f2f433340001e50eb2f00b0158b0cee5cc181f276c69904e276bf8a035af7126fedbdbf1442178ad17600e6e1672d76c63b57f0090200217fe2c679795c388cc3b7dd90e3f23f00ec8e5645b2292b87c34904c6d19b, 0x58a41d7eb9a6539b5afa09cdc24dad3fb2ec3b42f15a59cb5de42fe012f2818010478d8711e27c517ed7b86bbb97c23db6e6086b117ddd2b00e62e2e376c7c89399bc5b55a2c0c52d0b58315323400841ed02aaf67c46021, 0x7b1f1162249da0840005f0cd4c81e800734589b4b290420f598a73042001ad039c217c1b0d9307a0f40074cc440f4005ecc20be41c8002c4da4759780582c33b99500e884dc37b2240acb9bf102a5fa45f306adc153ff09, 0x4971acf903d8f88b1124fe9da5f010800734589b4b29cda3acbc02c6be827370936b401d109b86f64485867732a0acb9bf102afec2f15a2ecb396bafe012f28180100105f810debc1e0e57c9106629390cc8936c92e359f2, 0xbe1887917c82e0f4007302c4d5b82a7fe12b14759780582c015e772e6fc40a907734da594e6d6be827370936b401d109b86f6448cabfb0bc568bb2ce5aebf804bca060040040215cb7b2fd91066388deda1960d224db239, 0x1d65e0160b00579dcb9bf102a589ab7054ffc2562bfb6f68842f15a2ec01cdc2ce5ae0240835f010825cd369e6065594b5acdd9b4499070422747a4745cb7b2fd91066388deda1960c17c1ec898f892d164ed02a000bd0f0, 0xe60ade08221166f281817776c6d4b8218042ebcdb1d142ef1dc0a0f0420005802bcee5cd5bc104422cde503076d88fa2be12c4da423ba72ecea0dc2fe6be825cd1a16e0d6b3766d02ac1849dfcc20fe0882734331ac10800, 0x82088459bca1d80427204286d0cc2f99b0017ef118b070241cb8000cee2c01597356f041108b37940c0a0bf174e5d9d41b82665fa913de6baefc730f096241c00010820ebcdb4f918a0008bdfb1600af3b9737e2b34b1c11, 0x20e002fde2356f041108b37943b00820a2913902143686617cda80056f041108b33700245802bcee5cdf8ba72ecea0083a16bb3e5891b61592c4d2000bf788d5bc104422cde50ec0205dccda829ce10a1b4330be680002b7, 0x7c20867d8c52e06807f89d414898becb1348399833de20ebf543a82ad8084005fbc47045b48b00579dcb9ab782088459bca0606e004bf174e5d9d40109f6314da9073363fc4ed22962691d0b5d1cd3e7080ac69aca5ede64, 0x160040bb15d2b45ccc28b3370ea1363f1794b38768fd53cb5db1bc82584c106021b0c11c000b00579dcb9bf159a58e089626d3cc15bc104422cde53a72ec6e076ba808e569672d7790aec18141012040bb808bf645f11f45, 0x62cd35b4b29cb196717378b14d04295db08f8271087d1ca08f4604700020042944018da4c73176538b9a0e61cc58b6ecb01bb79632c804c8ec58eb37869b7dec5052624be187e0f643a043cb617ca39473ba7cee5dc15a21, 0x8e001a680c62e013112dcc28d858562ec74ceda0b3861398b30de0c26d619e04700001006317c8ec59a6dd9cd58b4eb301bee11c5901f8da59ce9c8e73f8896e3dd5f09ef10e4168807c0062dbb2c04eb5f70080318be47, 0x71a02c173b0729ae5bb3750ba3b966be437a034a0a033d0e76bbb8b014e5dcc18c24044d4a2b62c96c89f9564d09be8a8520f2418794970f2001c51790f2000154db0a40000200c62f91d8b01f08e07c000472ceda6aa329, 0xc5cd058918e08f9a9a6b150f2e9f3b82b4422c0081766a4f00ae95a2e62ccdc3a87e2b38768095a2b5ec322f4592183c8002882001688562ad35b0ae501859db498e62eca717341cc398b2ce5808e4c4160921b61a80980f, 0x6538b9a0e61cc4c4823e2dbb207da68046c21e60e60a61f87d90e0fb58314160921b61a80980f71a02c1705d37a80cf438b0f2000a208574f9dc15a211605d8c28b337068dd410176e4a86280010a200a200c62e59db4b29, 0xbab35f21bd01a540a0a033c0e5dcc18c24044d4a2b61ca39c6c0f12021a611beaa2a624c8ca51ce000404503fd1443e07285c4040014410a2010dbb01c42aeb08e7000e50818f21b0394000852882001680c2ceda4c7317, 0x4cafc5e52ce5fc3b4049241e8b454a2d7b0d32d179ac82b21878d500c0294d88da0c000166a6527e3c4001441002141680c2ceda4c73176538b9a0e61cc59672c34d2620b0490db0c686c07a3371a02c173b0728fef5cb75, 0x200a208505a07c063172ceda594e2e6838bcc7661cc4c4b2ce5808f764eb62dcd4d34026470f388f465fb608be6f75f76f183d9533264383a0e0e7412e9f3b977056884580102ecd49e015d2b45ccd097e1d82ccdc3a8, 0x2128df518230116622137202002493d51e2000429444422ccdc009056e9c58176750368bd0e7c168e4738003aa39c738009453e04f8e70002c33b97e2f814ebcdfd1b40032ce582ba30c52800bb275afbb783b4be307879, 0x69a11d8968c80f83c75379c8ee9f3b977056884580102ecd49e00a52b45ccd08ec1666e1d43f1794b3876809248b5de42c451268c950e79243c44e85f0c55788084214a000a208505a884599b80120add38b02ecea33b941, 0x3b6e2c9601c4d14d43000081805dd88070be0729b14d4353961a04525800016bfb0c218a2dbea1ce3c4c5107000756218f1000756208e70005104288060859db4b29cb39600618e62f8b9a0e61cc401304b0fc5f63b0fb32, 0x2141694410011f355d903ed340200c62f91cb3b6965263b2c659c5cc49a0e62cc38bc3060961e1e5bcb04b1da330fc0766583c750a512c4c4160921b61b807a2971a02c176b96ecdd42ebe437a80d029078a24ccdf9de, 0xba6f5019e871611c0001f69a01023dd93ac183112dcc28d85eee0a62987c52e7480004c62813000214a208005a0b0490db0d404c07b8d0160b82e9bd4067a1c58130000318b80414b906f234414a0019db41cc5985a20a5, 0xc8f035b4b29cb19654433ac5fa30238c3b1d77dacee12620b0490db0dc25807a50452e340582ed72dd9ba85d7c86f501a0520f144999bf3b70cdc59562581800008528820016b59dc2c546282c12436c6206a01ee340582e, 0x675552ec81f69a11d822f90f3824238002882004281f02601006317c8f035b4b29510ceb17d54bb2759a6e8c08f8243c86074f9dc158b014a568b9a7c7e2f4d7784700001cbba215642cde50a50002001688528801006317, 0xba6f5019e871641c0014410ac10300eb058dedfde77056884581763465f8dc12e7e03d0300002882144021b16603c0595a05cec110b750ba3b84b06337a035ce80a709a5cf1205502180000130080318be4781ada594a88, 0x2f4180000859552949d153c8653a5b107000644c05150c00000f8130080318be4781ada594a886758beaa5d9cb3960c7359dc2d3423e0f0c177f461071ec4502380010a5104002d6b3b86a102c12436c6206a01ee340582e, 0x7b08b2a83ad3e4180001441002141680c008c5f23c0d6d263994a8867598731659cb1551a69310582486d8c40d403dc680b05cec1ca6b96ea174773e437a034a0a033d15ddcbb9831844c902975641825510732e3ca8ac8d, 0xcee0ac580a52b45cd3e3f1a92bbc9700010a200a202d69b83c0200c62f91e06b69652a219d62f31d98731554bb275b16e8cbecc8740c1c0c0e9f3b82b4422c0081766a4f00ad1731666e1d43f159cbf8768095deb456bd86, 0x288200168470180118be47027035b498e652a219d661cc5552ec9d6c5b9672c01f69b83c303040eb7ddbc3213b5071b092e2620b0490db18803d2823371a02c173b0729ae42eaec59a540c62b25295843000028820042ba7, 0x2880318be2e6777f00263ac1204f08ded609766aa338165bcb4f64eb1c1ff12e625ee191d3e772ee0ad108b02b45cc59bf1794bac0f8000080318be4769a07c09c0d6d2ca6aa288bb2ce823860b58c117ce090f204c00085, 0xc5e08000013bda0318b804c1207d94ea4bb3940eb304a96cedbe641bc98958781f00004ef680c62e0131763a6777f00f8b2cb0de461b7c03e0000f80c62f8b99d804c7404f08ded73fa7b2858e671896f02f703e00040085, 0x2882004282d018c5f1733bde42c9893a7cee0ad108b02ecd49e015a2e6684599b8750fc5671245ae045b1baf742534ce1933163f21dc440c411c00013c237b40fafb30801006317c8eca586369d482caece2dd3c75980820, 0x1b61a83700f7c602c173b0729ae5bb3750ba3b9f21bd01a80cf439daeee2c05397730632fb38422648144d8acd219173a684de14a6f9062063c93c4bd76a784320002880b4ff1ee3ea1825ccc51e419000133352ec430000, 0x3acc077962f165a31890470582486d86a0dc19007b8d0160b82e9bd4067a1c5df6bf1628238002882141688004007cc200c62f8b99de50de42c989013c237b57db13c5b76580e2fd1875af054bcc39880263ac8e4c416092, 0x72836dc686e0160b82e9bd4067a2bbb97730481d80ee6ea035ce80a708695713767f6e7eb7ae78d89a1372751301926e36c1b26e9eb87f0000aae6064000214a208005a07c09e11018c5c1062e626ceef6afb30976716e50, 0x6899a5965eb3a6c843fbaf40cdb04d8980b6508e23d7332624c84a79fe2903f80005a510428800400318b804c7411d9c638027846f681f5f7780eb62e676c4f30e626899a5965eb642c56aa1d305803cc20b2d3da304906a, 0xce02600002d2882144002c01e07c09e11bdabec063170418b8c2047aa82cb4f68c1241a9ca0db71a1b80582e0ba6f5019e8aeee5d9db13cc3989cc1207603b9ba80d73a029c26b97c8504d2bfb48a0131d338bc075b1c315, 0x6ea174773e437a035019e873b5ddc580a72ee60c60f5240a5c3fe67130cf2f8669632cd0522e78d89a0140d93db3026610d2f854c834a70fe002da5ae536364003af3a27f8f71f4a2c9aca65b4148001acc0dccfb999e40f, 0x316308d924b89c4cc7fc3b8671dc3d07ecd204c0014405a20042813c237b40fafb30808023d54164e7c06317c5da7b4656f00991c48e3a671780eb638676c4f30e6262a4c4160921b61a83700f71a02c173b0728fef5cb76, 0x13a080001d59e807c000851005101680c62e01009dedc2207cc22fb0418bb1d33b62611eaa338165781cfe9e3ada32b787f412021d3e77056884580102ecf026395a2e6684599b8750bb5f8ace5fc024922d7022670d1992, 0x939055d78fc0fc0004014410a0b5d382b4422c0bb3a8cee5cdf88b32b46e1672d76c604cbbbca30ed74920093543b0d0804018c5f23ea119e041b4b29aa9765bf4a39081bc100da1f905dd790693811c0014410a2cc0fbe8, 0x36249e31847000200a2085056e9c581764422ccdc0ed7519dcb9bf12b4b396bbc86c604cbbbca30ed74920093543b0d08100080318be47d42da594d54bb2df9b09851fa11c2fd7b2db2103f49b1b4f560a8470000b4830f2, 0x10a51016ba7056884581767519dcb9bf1166568dc2ce5ae04cbbbca30ed74920095fc6a87614134201006317c8fa85b4b29510e1cc73c019ed480837ec5f552ec847c45a32a22f92fc3d01034d9091ee0aa2f35818a4345c, 0x201fc48820148244004157aa2900008028821416ba7056884581767519dcb9bf1166568dc2ce5aed8ca09332fc3f2259f51220002f8622021fc00080288215108b37942c015e772e6fc5d395a2ee99566a945601f800080, 0x2ecea0dc124012568d50ec34201006317c8fa85b4b29510e1cc73c019ed4808554bb39631d047c1230d8387ec4e246420202f45b67d89f08e0004014410a0add38b02ec884599b81daea33b9737e2569672d7790025e50ec, 0x78033da9010aa9764100022665f8a50fc2c07faccc681747ca5f00200075401002000e68920026d2f95948f42fcde64a8020017a2ebb42e06cc1ab62f004c7801000100510428132ee88459bca30e2c015e772e6fc5aeba7, 0x1861fc2380005a5109997e1f8eecbfddf75e5e8b04f9af8890100002882141688008fb85ac82b74e2c0bb2211666e076ba8cee5cdf895a59cb5de43630265dde51876ba49004afe3546840200c62f91f50b69652a21c398e, 0xbb39631d18e74f9dcbb82b4422c0081766a4f00ad1733423b0599b87506a9f8bca59c3b4049246ba61d6bb6379000977c8404029023e23c457ec3f627c5124401000288215108b337002415ba71605d9d4010cee17e51985, 0x1005104282c01e86c058db71a0b82e80dd72dd5f23b06ba3b9bb3944a84c6ecb977306308992030eada765663383896dcaa0405483184e0342502380005ba961989d040000a208510004c0200c62f91f50b69652a21c3d54, 0x40b0078db71a86c0582e0ba6f50180dd72dd5f2013760d7477376728950491310080318be47d42da594d54bb2490a85df0401380d07f8ca328488940010300b9d108b0a0488002881380d08b8cb489a792f75f2b03f800, 0x5ad340102c01e36dc6a1b016dd41705d01ae74051bd407ae5f2376728ec009a5412401006317c8edfb50b69652a21c3e2f31d98731658aa98e8239a224825205c0a0405353caa455a06a795bd8fc9bc100001005104282d, 0x29a9e5354f208e630c3ab69d82500008005a214a200205886c05b7501e36dc682e0ba035ce804018c5f23813d42da594d54bb28af5cb947602489898e510e1f30e626fc688a840b81577d56a0ab4d6f143847000200a2085, 0x4a84c40200c62f91dbf6a16d2ca544387c5e63b30e62cb15531d3977306308992030eada7656675e6716dad3954548322683814bed39e037f77c520001005104280205803d0d80bd7204d2a1310080318be47d42da594a88, 0x1a4001a792f9584040014410a2010dbb06ba02c170ee01ee352a3876fc670c50d9536a1c3f8fc8668ac3f8003ab4287e0003ab4646c8001005104282d0040b0078db71a86c0582e0ba6f50180dd72dd5f2013760d7477376, 0x5ad340102c43602dba80f1b6e341705d01ae74dea03d72f9009bb06ba3b9bb3944a82489880c008c5f23ea16d263994a8870f98731554bb2081e28941486889215081702aefaad0ff3c9051018ca138696a5040002fd0d2, 0xc8e04f50b6931cca544387cc398aaa5d9cb18e9bf1a22a102e055df548ab43f99c3154686c95250f6f47e21445738c3f800100214a25df436ec1ae80b05c3b92a1d62036b27ae0f456829aac65454b19ec87f00020042944, 0x1a53a8792100a44340009200f0803181a96085802ea16d2ca537e58cb2290898d20000aa650a4000f59100621280004002d2882140102c01e36dc6a1b016dd41705d01ae74056b97c86f4a09a56ece51d809226203002317, 0x3568286952f1e49a02910d0000b44014410a01006317c8e04f50b69652a200102c01e36dc6a1b016dd41705d01ae740539731ce1f30e627304832c63a227551d80eed72f91bb19c95454a6fa143146f501b9426338cdfa87, 0xa5e4340002d100214a2004018c5f23813d42da40102c01e86c05eb96eaf91bb329cb0e5f1d398227550c728870f987311201b6e341705d01aec07719c954548c53af318e740538437a80dfdb942637671737eace2501f90d, 0x4d16c4e10b79662dc000802882141680205803dcb80c008c5f23813d42da4c7329510e1f30e627304832c63a22636dc6a1b0160b82e9bd4060375cb757c8ec077376125552ec9d675e6725515221b7f4319e01ca149341c0, 0x9341fc0002d100510428130044c41600f43602f5c98c30ee5c0600462f91f50b6931cca544387cc3989cc120cb18e8898db71add41705d01ae74051bd406f90a0bb01dcdd849554bb275afe8030c6360729072a537c29262, 0x4a0d3407b8d43602c1705d37a80f5cb757c850406bb01dcdd9ca1310180118be47027a85b498e652a21c3e61cc5552ece58c741fdcbb9831844c9018756c43685d1d69e2defd9bfc46348780f220e548c005293a53ad62f9, 0x31ce1f30e62cb15531d3977306308992030eada6fd0b2a46fc838d21e4434000802882141680205803d0d80bd72dd5f20db71a0b82e9bd282034d2bb01dce5009a54124540808479ea3600008005a510428021b60b0100ab, 0xcb18e8102501561fca6a794d4361cbb9821a44c905fd9be18ca90e520e0800002d100214a2004018c5f23813d42da594a880fe9e4a68021b60b0100ab01ee350d80b6ea0b82e80d73a028dea03d72f90a0bb01dcdd9ca131, 0x2a0e5dcc18c226480c3ab69d8940558e520e54a6f8524f29a05bda70fe00016880288215a680205803c6db8d43602dba82e0ba035ce80ad72f90de9417603b9bb0920180118be47027a85b498e652a21c3e61cc5552ec9d6, 0x730630c3ab69d82ac690f21e126a0c06a16e0004002d2882140102c01e86c05eb96eaf91bb02029236dc682e0ba035ce80a37a505d80ee72804d2a09226203002317c8fa85b498e652a21c3e61cc5552ec9d6cb18eafe863]
private def c_0_5 : List Nat := [0x34a04dd835d1dce512a0920080318be47d42da594a880fe5805b9242a040632d804f29a8238470000b4400852880081600f43602f5cb757c80803fdfbc465e80617c26636dc682e0ba6f5019416ece5009a541244c58bb97, 0x1244c40200c62f91dbf6a16d2ca544387c5f552ec9d6c5a0809994908eebca6d2fa449a13796009c58561dfd78a190a82381b86302950c1ca080000802880b44280205803d0d80bd72dd5f2376040525a68db71a0b82e80d, 0x9cae844580010a200a6baf7f71502701aa441fc0014410a0b44002c01e36dc6a1b0160b82e9bd7f611efe8633c1150320009bcde4238001000b4a20850040b0078db71a86c0582e0ba6f501eb96eaf9009bb06badd9ca254, 0x548ab68d0d92a4a6d43dbd4283603fac745757c3f80005a4ccd5ce31b00004008505a5106d82c436ec00582e1dc03dc6b750ba035ce80a709ae5f235d6ecfed2a13130f59c3f93335622c5b84e1a4000eac3f16e000df88b, 0x5104288005886c05b7601fae46db8d7f64c5c39ca1a559e2a52e0344040040b814ab46900010051042ea1bb2758320db05886dd800b05c3b807b8d6ea17406b9d014e135cbe46badd92a13170eda5bf19c31434a05c0a, 0x7f6ec098b876d2df88090d817029525bd2a49be8d13a2d84b963d204b74fade65d20200040454a62068970002882144002c01e36dc6a1b016dd41705d01ae74053b01dcdd9fd93134559dcbb988a844c9001a9bf4c53790d, 0x37a80c324b801bae5babe4760d74773767f6e509898e70f98731658c7468ab3b977311508992009c06a55522a624e4a91ee4d12d4520f221a000a2085101a86ec9d60c80b0078db71a86c05b7505c17406b9d015ae5f2376, 0x282034d2b946fd02e0518c1b2a909217ca353d4c012f9392487814a000214a22142a6e1dbf26930eaa94dce31b25f0980002882144002d0080318be47027a85b4b2951054d3cd54bb27580109205803c6db8d43602c1705d, 0x6d263994a8870f9873110d817028a52ad2940004014410a0b40200c62f91c09ea16d2ca6aa5d93ac0084902c01e36dc6a1b0160b82e9bd40608032131510951d835dd72dd5f263acb0639c3e62cc21fc982872a77ef11cb8, 0xd72f91bb3fb31ca21c3e61cc59631d1012a6434a540b81434915a0a5497ce2a12ea3413937a7727347cac95d2da5ac970003aad98b6800054fc8ae800054564ac800100510428200040b007a1b017ae40600462f91c09ea1, 0xaa9764eb658c758b9bf0200c97ee5c6230fe4b8999ab3b66fe7a8604d24c155987536116de45b4d04b01000010a5104002d02601006317c8fa85b4b29aa9764eb0021240b0078db71a86c0582e0ba6f5018200c8dd406b9d, 0x510e1f30e62cb18ea05c0a31834952124a346727aa6925e2443f8001002141694400436c1621b76002c170ee01ee35ba85d01ae740538437a80f5cbe428269409b5d6ec950491310180118be47d42da4c7329510e1f30e62, 0x510e1f179333573b85307f345236528f20fe0004014410a0b40113102601006317c8fa85b4b29aa9764eb09205803c6db8d43602c1705d37a80c321bf6ea035cebb01dc029c21abd72f9099cb8040644a09a56bae512a18e, 0x652a21c3e61cc5962aa63a0fe404a990d817028692a4a341fc0008005a51042804018c5f23813d42da594d54bb27580109205803c6db8d43602c1705d37a80c324b8d72dd5f2020322625d80ee01ae7405384282695ca37e, 0x424d3c97bc59c224486a6a4d367943891000b4cecd7c21a0004014410a0b007a1b017ae5babe46ec524b0520202000168802882140200c62f91c09ea16d20081600f43602f5cb757c8080c88db71a0b82e9bd4060344918e, 0x62f91c09ea16d2ca6aa658c740081600f43602f5cc0b814a91ba98e510e1f316611a436dc682e0ba035ce80a7c8080c8d1a2a76f4b619c728248c6150bbe4903fb4d6ec558dea03282695d835d1dc95098b7ec5f3ba7aa40, 0xb44294410001006317c8e04f50b690040b007a1b017ae5babe40406446db8d05c17406b9d728248c7329510e1f30e62aa97672c63a817028c60d25485428d5df2745b0a99011228ad0552e21a000168802882140200c, 0xfe434f013335777c48cee37e61d5b240ad20080002d10051042804018c5f23813d42da40102c01e86c05eb96eaf9010191312dd8ab0db71a0b82e9bd406505ca3b0124ca72c63a21a689cbb98227294818f28412c00d10d, 0x9184e0b49519927029e5265ac1200065acb644c1000065e122f68130005104008505a01006317c8e04f50b7e6d2ca6aa288bb2e1f178022620b06da1b01e951c680b05cec35cb750ba3b9f21a537a034a0b9d014e1010191, 0x5c17406b9d0146f501eb97c8505d80ee6ece50491382a33240d14984045a484b92741fc0014405a2144002c01ee61cb8db71a86c05b7505c17406b9d0146f75cbe47603b9bb369d42503521e026677af21d65ee3d409820, 0x1e3d723940652121cc0db71a86c0582e0ba6f501b76124da6582764dd337818fb6ad0b7116250d42440002d1005104282c01e009fa00c62e01320b4abc83d4eb140652e5dcc020d48e41b48b205391c240db71a86c05b75, 0x1ee5dcc020d48c5c02641694e41b48b205236dc6a1b016dd41705d01ae74056b97c86f4a0bb01dcdd9ca5e43ac3d43fc8c29332448916207336c09530fe0004002d288214013f4018c5c026416957917be3fe83a1fa002c, 0x3da2447d8000553544880005a200a208505803d0d80bd72dd5f20db71a0b82e9bd2825f0bd49a0fe0000200c62f91c013f4280ca5b4ea1c82d29c865acb61fe36875c22c3411e2f04600016880288214060027e85019482c, 0x10a0b0078db71a86c05b7505c17406b9d0146f501b76728ec0491310080318be47004fd0a03296d3a8752641694689cbb9809008d97c0260aa99865edc4582712af71fd79031b0451a8c6101030fe3ee83da22a208c001c0, 0x7605896680b846fa8f29c53cd062b0156cbaa6d35dc121a0004014410a0b4060027e850194b69d480118be47d420b0078db71a86c0582e0bae50496b9046630a86416957917b81337a80f113f90d47a2bb8480000b440144, 0x90d58b396261bacb81acd4678bd9f359474b5a8de8fb0640886836ac19754d92c7d452e91cf10460004014410a0b007a1b01636dc682e0ba0375cb757c8ec07737693afb8ab2e7258000a208005a217509676adc0dace8f, 0xd4259cb130dbda9954a58ec5e1f54f26c7a0120000802880b442804018c5c013f4c82d2b1ff41c8e50194b69d42e43521310582486da1b01ee340582e760e535cb766ea175f21a537a80c1198c248542f26875efd0009b11, 0xcee5cdf88ec342568bb808d422caa06257f2bdd97de447f7b4bf0f4590970c7c1510c1bc3e9af90b1e51807d0000b45867728319a2c9e70fa0004014410a88459bca056e9c581763703b5d46772e6fc4ad2ce5aef215d977, 0x5ee04c14cc74422ccdc0091619dca080810c1bc494663651c642a2721a000169441619dca08083bc6be27c853642480008010a5100631700991c013f4280ca5b4e41694e4011848c4488415ba71605d9d40b337049004bca, 0x750bf8049240918883e9856c23f6f21d65ef31c098291044360c06825913e2513a3644e0d8439004000169331ff0cc960007f81a03400005a214a200c004fd0a0329d48c5c02641694e41b48b2c8fa8411848c441f5b0de4, 0x2ee0223a0ff89f14cfddfc3946c8fd35acdd9b6f8dfbc46f7ef59d6bc8cf0fe662bccec93d40509ae8d458040005104008505a01006317c8e009fa140c82ca5a5369d48e40596a1046e9f3b82b4422c008176342504599b8, 0x288214405ec056e9c58176442ea0599b85fcd299e5d9c5b9bafa60e5f00322e66963902409800733a8592f30c02fd4060001000b4a20850057b1108b37940add38b02ec6e076ba8cee5cdf895a59cb5de42bb6c6024a0810, 0x2e6fc4a0b5f4127ecf3c5d308c18ff369d4916dc889702608dac9106b475d0cc5c61831409800288214405e60057b015ba71605d910ba81666e17f6e181fb9f746e9c1c08d9eb458b97ad7c02300176716e9fa8cc7c11800, 0x56e9c581763703b5d46772e6fc4ad2ce5aef215db635fc50504e62bcce1d3d03809b7dd788326b4f7dd19cb80a2e9d94bf3f84aa35a19046000a20851000b6fedfbc4600af95e4bb57b015ba71605d910ba81666e17f677, 0x460004294405b31efedfbc4617d108b3370024581770277f01193a3946c8998ff37f38c0980000531ef95e4bb57b011b4a6799b9acee1663a93280230000b4a20851017f0d91773947fa63dfdbf788ef95e4bd888459bca, 0x28821416dfc98f7f6fde230be00af95e44422cde502b74e2c0bb1b81daea33b9737e2569672d7790aec049410205dc041db1fe6feb5023ad08535581a7c4318e6c238ba3f411800288216fe221166f28bbaac54f98b3733c, 0x62a434b120409a0036110d21a0021141726c4340002d2882151082b74e2c0bb3a81666e33b9418471747e87d000214a202d0be884599b80120add38b02ecea008008004fa9ec4368f83f58362a0c46260bbe714613400080, 0x5765dc0104d57a7343e84d0000a83e87d0019b7371cf7daffa0284a758face707d0000b44014410a1342f82b74e2c0bb2211666e076ba8cee5cdf895a59cb5de43635fc5040145d0fa6147eb0618e319b4e2a8b841031103, 0x57caf25dabd888459bca056e9c581763703b5d46772e6fc4ad2ce5aef215d941020022fe02309a55e96a7acc50499e66e6b3b8598ea4ca008c0014410a0b440221166f2815ba71605d8dc0ed7519dcb9bf12b4b396bbc8, 0x3086147eb0619c9d61b3693ae8888835a7beed89430c2df7acb03bf797568638001005104282d4422cde502b74e2c0bb1b81daea33b9737e2569672d7790aec048102ee0207f9bfad43180002d1005104281398f7f6fde23, 0x59cb5de42bb2ae3b13d275b520cc555db650410000101619dc0447c86c614670001000b442944bf788c015ec4422cde502b74e2c0bb1b81daea33b9737e2569672d7790aedb18095fc040bb808ad56a5122764ef1f1d4bef, 0x288214402211666e004cc7bfb7ef118020be339120c6be40add38b02ecea0ad010cee610c2b064f528db4ddb836458822ed9799b8df03d07a0004014410bbec5802bcee5cc0800898f7f5108b3794e9cbb1b81daea1f895a, 0x46000400852880b41181398f7f6fde230be00af95e4bb488459bca056e9c581763703b5d46772e6fc4ad2ce5aef215d8091d85040817701055c6352d18e0cc18be24ec98caa215a60ed81ec08505855ac904494da409800, 0x166568dc2ce5aed8d7f010220d69efe0f62a3150cc6b9126d83e80010a51016a211666e0048b0cee504080088f9175ec03d0005104282d10088459bca056e9c581763703b5d46772e6fc4ad2ce5aef215d977004af4e687d, 0x7942c015e772e6fc5d39767506e0ad1776be824015ecbb401263dfdbe57ef1185f02608c1e9851fac19b4b910fad6452ee11544a8d1a5e10eb1144c195da25e77e6930e37802000100214a23a7056884581767519dcb9bf1, 0x63186d9eaf8c1e28800006e6a4900010424841000006e7249000006e70410003692c42a82458e5fac0b1b8de000f84a074749431c63800e90da463800145cd051000144288000a2144001230a2e0228800080288215108b3, 0x6ac28b81b696e06548906682641000085288a41b0c8214400b082211666e015ba71605d9d40f4cee5f9ac8a5dc231fa2dfbbae5786f331c5c5039d546209cdf9b124aa99632cb79c5b0f6ef5ed34d5e724e48b4a1faf9de5, 0x4331ae449b6248002a5dde6f375dcd003be04900a803000da6aa12465abedad5ec6b2cc770924000da6aa32dc20d6998b59dc24900035f41389f1406b0d6000a20854422ccdc02b74e2c0bb3a81e99dcbf0026c20f6a005f, 0x25c000a2104c477eeebe22e6000b0803d0d61f9869246b2297708debdacc6c762ec5ec0894000100214a262207a1ac3f6106ad88efda211666e015ba71605d9d40f4cee5f8b9bf12b4b396bafe020d6b81b696e000d989a6, 0x208000a25d7e60009ac92e14a9c0af6e181f8b8240deb08cc6ef1d66097cf7312f0739a09800069d842f6361c477eceb03960977307de5656cc99eb44bbb8b7162ff072001a6348bd783c1c92f000bf6a3361c0ac54fb606, 0xcd00e40014410ad8711356c477ecc22211666e015ba71605d9d40f4cee5fb81b696e000cca91202a5618600300051042a211666e015ba71605d9d40f4cee5f801104c4788afdb56bae4a0987036d2dc001995224054ac30c, 0x4422cde502b74e2c0bb1b81daea33b9737e2569672d7790aeca08102ee020011846c388f115fbe6000dac92e4e057b70c0fc5c122c2369bbccc4eb3040737cd3e2ec310d9d0d48aaea4a0978005b46a1f1128001b9897839, 0x67a6fb07e1a5f05280008010a2c015e772e6fc5d395a4f8bb1b3936001c0db813000051042c820040f6a00de4422ccdc02b74e2c0bb3a81e99dcbf24a32a449ac9240be19a09924000da77dc6d1bc3780002d10051042904, 0xcee5cdf8ba72b58b8a53022a056636a7c5d89c8a5000c22df2c75d7c5e578ac800d4233ca800028821717140a8d20b082211666e015ba71605d9d40f4cee5f8d33f0d42dfaaa658cb3936bce2db4abd8af5e5bf77789b5f3, 0x12bf9e50ec020d7c042093d652b114f6a811f1ec2248b139219bbe066df9f816b000da09835625e000a20854420add38b02ecea0599b8cee0088212fc200f6a0356248501f09306b3b84951a32944100008010b2085802b, 0xc507d8f592ebbcbdc64c666097943130f2590560fe6222c4b00010404600b171407c04bdac92edc25ac97800c20500b5b5a6e084cb5800100214a202dc202c33b9a34420add39767502ccdc12ac5c502a33e07c2ed87a17e, 0x25468db48de7f3bedd346dc4550171a745da065f847c4968e5e6ac84480f81f00000800896003258000a208505a011b0e22e6188efd98425e2c0823b64422ccdc02b74e5d9d40f4cee5f8049410209c0fd339618578b1627, 0x2880b5108b37940add38b02ec6e076ba8cee5cdf895a59cb5de42bb012040bb8084cab354a3ecadcf60b5800742d74733f01cc0004002d28821770a211666e015ba71605d9d40f4cee5f8049737e2568080080058424124a, 0x6085ac730e6000d7d04b90cc02389600010051042ba7056884581767519dcb9bf1166568dc2ce5ae040010042fc3d08202325e4b30848207cd65ad66ecdada0880de6629cd0cdeb912c107316b02ae433033c00800040085, 0x672b8d865fbe60378af162c4f8a2ef12e662655e02f76080e444de59142391ca4249779f20a345fe0f800080288215108b33700add38b02ecea07a6772fc5cdf895a59cb5c080056b4da0018151bd8403f3314e6866f5c89, 0x51042e224420add38b02ecea0599b8ceefe4148fd30a2243441925e000597302ce588246a1482c15e1104000214a2004258884599b80122c015e772e6fc40835f0108240117e2084bc118e66b3b860783e6c29c311e22, 0x6d2315db02377e864098c69128e5ddbcd496f3a1f01300051042802bd888415ba71605d9d40b33719ddacee125468d98b69d482c88212f2de5bc0016f66eca30896f000201d395a5daf740635e81a2a98662510ebdefe96f, 0xbf788c09b562ce057a2f056d2c35f0a7f662f0384f1358bc4b86f0f0080004008505a510010042580faed16f6b4884599b81600add39767519dcb9bf12b4b396bb63bd97c6fde237bf7af0791000a0430a9c87ba3f43e985, 0x3d831809dfc3f647e5ccc51e404c0008010a5139823960c88459bca056e9c581763703b5d46772e6fc4ad2ce5aef215d8090205dc04015496a50b5d6e5ccb516fa2cb1604c0014410a884598020084b01f5ecbb45bef8b93, 0x8b64328403e0005104288005a0add38b02ec885d40b3370bf8fd1f28d00540008010a51016802bd8011d382b4422c0bb3a8cee5cdf88b32b46e1672d75fc04198912dc29cdacb5abe2442fda19c47d1644be136d1ac119f2, 0x35f4089600010051042a211666e00482b74e2c0bb3a85fc0081f46875a798ff2428b64b02f83e000ade082211666e00482b74e2c0bb3a89fb05a1a09d258000a208505a884599b80120add38b02ecea0011393ea6c4f2428, 0x264c1a95dfaa8d66fdc3ddc388fa292a346d0df0dfc806c7caf3c002a0f83912c8d06c4f248335e89c51c6e0be0f6110fd0260004008505a511d382b4422c0bb3a8cee5cdf88b32b46e1672d70125049d1b290c6c631937, 0xcb396345326c12c1f57618b14ca98cdeac1ebe0240005fa4bb1f6106860f800356e61bef81c6da56120af0aa60ac0b1781500004f7d9040260004008505a510015ec6adcc0022211666e00482b74e2c0bb3a85fd9dc04369, 0x2b58bec203e259841b0e23bf7778eb304073796f98a54f8bb19ae27c50c3f3119e23efe8960002882140af301bc884599b8056e9c581767503d33b97e662d0f2c65980798b30dd9c5ac10d33890fc121b0e27c50c1c96000, 0x91600c0001302a0100112e006dc07312404600c0008028821798221166f285802bcee5cdf8ba72b45dc013592bdb860792c4d87d96b29e4cab354a59a25c0004014410a055108b33700add38b02ecea07a6772fdcc0b9bf1, 0x7519dcb9810010008bf3686c2d6708540dc20f63e12a346ed811bd844827e19cf29c8868db031968f8906813000510428044420add38b02ecea0599b8cee00b980132fc3d06f0150077f0c219e23f841a1ee16b2dc0ca912, 0x288214020020277b1acee16877f001e224422cde502b74e2c0bb1b81daea33b9737e2569672d7790aec048ec02002313625a80bdc1ec7c0468923a56a066bc6f2e6261e3980002d10a51001e224422ccdc009056e9c58176, 0x2ecea33b973020020edbd82de339f105f4911d25889d2de002081773865acb780076cef4b5ce72d60015e9cd7345ac0008005a510428b076c0af3b97374e568081774346a8e643a2504c0001440205dcdb1d139849000080, 0x59cb5de42bb012040043b62484c0b7cb42d63391220d8e95a9f1031062000a208505a884599b80122c015e772e60400416b0be8923a16b001040bb81c7c45ac1a96b000ff01a835000214a202d160ed9108b337002415ba7, 0xdcdb9e98097dd05553e6e919d9a5122ae6ba61c67b872d73b00fdd97760c4003f6bb75519c96b0005104282d4422ccdc0091619dca08100111d2298ff2600004014410a0b5108b37940add38b02ec6e076ba8cee5cdf895a, 0x26131c2f84dbe5067736e712fba374eeabe983b34eeb55cd3f760e3c1ebe01880005a20042944bf888459bca056e9c581763703b5d46772e6fc4ad2ce5aef215db63012504081776be0210483126131c2fdfdbe506463157, 0x7e2569672d7790aec048ec0205dc0444219c670c52248e95a819a878373a9560ce0002011096f9881340008528800809dec00788802221056e9c581767502ccdc6776be825acee181ed0c951a3bf900c730fd30a0c4118a5, 0x6b57c4883937bf85707deb3083f43e98561cc55db02318aefc63219912868db24b7768e42691e19c17e3a43e7aa8291219c31548a73c14caab01e003453d59046003000200a20854422cde502b74e2c0bb1b81daea33b973, 0xbf4a0c18800100214a202d4422ccdc0097943b1d395a0200741bcb49cef6009800cdd9b449804000200168852880add38b02ec884599b81daea33b9737e2569672d7790d8c04bca1d8040bb80800401001e220277b018805, 0x10051042dec1619dcd1a21056e9cbb3a81666e0953b7938825af8937943b4b9bf12b4b396bbc8576d8c048ec02002009c1912f9a42a034b0c4991115b34eea55d044a3804c0014405af61124b4ad4835f10310874501a000, 0x5a884599b8012f28760b00579dcb981006e0d67dbe27b00725a0350002001694410a884599b8056e9c581767503f504b5f0097b33b9a32484a9db3ca2e6fc47615a0205dddbad162a04d0d1ccd504a20c81d06f32c09800, 0xb5282c218007f8094128001000b4a2085412d7c49804bd82c33b9a324888415ba72ecea0599b8254ed9e50ed2e6fc4ad2ce5aef215d8090205dc040fd0266a8c3b4f26d4501ac1912e0d3754fbdd6c577660f02600042944, 0x2e6fc4ad2ce5aef215db631d8d7d04897cd21503e844752ff60284a0ad740220005772102b3fd574e8e8e15c0fa000df9c1bfa13400080288215108b37940add38b02ec6e076ba8cee5cdf895a59cb5de42bb0120400456a, 0x7e2569672d7790aec049410205dc040f013f5ba7c8bd17c869f1025086a11d1c05764ea426cb10fa97c066996d22f8000804423b1d395a08812a5f87d0012c61081b0940004014410a88459bca056e9c581763703b5d4677, 0x10a0add38b02ec884599b81daea33b9737e2569672d7790f280834f26dbb27de0f52c3140008005a51042802006825af893008d677082381fb9b73ee802786afa5ec1619dcd19244420add39767502ccdc12a76cf2876973, 0x18a0d10d1aa2507301a000288214405ec1619dcd1a21056e9cbb3a81666e0952096be011e50ed2e6fc4ad2ce5aef215d8091d8040bb808adc315dbe6952815013e255ef7f46338297e276b50bad32da5fcb2818a00040144, 0x7b0830c3cb481086813ea80260004014410a88459bca1d8e9cad03776e6a89b03506a0004002d28821504b5f0097b0586773464911082b74e5d9d40b33704a9db3ca1da5cdf895a59cb5de42bb012040bb80883225f756eb, 0x988c55af40d5360651ca4b79b5c01a0001000b4a2085004825af8030097b0586776b3b84d19244420add39767502ccdc12a046eda07bca1da5cdf895a59cb5de42bb0123b00817701024f736e7dd004c5f034a800d6b7514, 0x2b4b396bbc85760240817701004ef96883acbdc7ee996d20d01a9360198658a8130005104282dbd82cde53b762ad7a06819bda8694356a1fe27658a0b4b4f8a5a1c306a0004288005a510c23b6166f2a73d147b061d552a2, 0x9e40c50d0440620021241926a0d4000802880b4428b02f4fa9108b37940af3b97374e568bb9aa30f2d28594c062f881a00010051042802412d7c01804bd82c33bb59dc268c92221056e9cbb3a81666e0950237943b4b9bf1, 0x2e6f89108b37943b1f807d0660a20b0340000b44014410a825afe77160617440932f4fa9108b37940add39763703b5d41737e2569672d7790aec048ec0205dc040349880dd4a035c4a25d7be69bfa150138c67052fc4ed6a, 0xd1024f0d5f4008d6607ee62f4faaf66e13464911082b74e5d9d40b33704a811bb67943b4b9bf12b4b396bbc8576d8ca09770623c05ebe204a10ca6284746ffa0295c764ea5c004d1aa0d0d535da4a0c40014410a2c015e77, 0xdc268c92221056e9cbb3a81666e09502376cf28769737e2569672d7790aec048102ee020099857d45e818d6e44827eb54f24352d0a594cc4af897b91a1717f54481f97e4d809800100510168850059dc5801330a00d04b5f, 0xc457ef98015bae7ac6f1fa2bc7c83c03187a0d23086f77c0d40000310cf001a0006b3552c224a4e00c400002412d7c018046b3b86f6013c4788afddd7bfa410eb369d3204c0014410a0b440002412d7c01804bd82c33bb59, 0x9a002fe65f686110000020260d5b0e10412d7c018046b3b8421b4325d7f021800288214098356c200904b5f006011acc821bc92b708b0cef840d1a21056e9cbb3a81666e09502318e5282180005a04c012096be00c02623, 0x949683ed6e50d39285a0b350f880c80010a51016a211666e00482b74e2c0bb3a87b027e5a07d000200a208505a88459bca056e9c581763703b5d46772e6fc4ad2ce5aef215d809020020ed8ff9c8a188d56e7c427d06cb4, 0x205dc0d8ff09b392959f6c22a26c401b000201108ec74e56a58c1f03606c00662cc2c3c250001000b4a20852482c1db221166f2815ba72ec6e076ba8cee5cdf895a59cb5de42bb0123b00800870ece978819c2286826cb1, 0xc4d894221fa0320d025116036fc25e1361fe07c0980010051042b61904884599b8056e9c581767503d33b97e412d7c023ca2e6fc47615a0205dd6415003686b540548da09d8b545b1006c0014410a0b4a82211666e004bca, 0x3704aa0797e1e9209f83a66fccdf2c6591864b0a50c704600001610dc37f37db436d3935250190005104288005a00904b5f006011acee14422ccdc009056e9c581767500433bbb604604cbf0f406ad870812a34649249043, 0x14411000002c20825af803008d6607ee1bb608f446e606ada421d84d32928eb5dacb1795a1c03cc58fb168f663e12011800b090f421800154ca01a800288216ed802412d7c018046b3b8458677c2068d1082b74e5d9d40b3, 0xaa99656243d1865642a04204f51422000288214012096be00c0235903384207ee14422cde50ec5e376c1183508761021369bda929a7e58cb230c3f0446864ba01e62cc38fb4ce2d63e12011800004825af803008502ed606, 0xf092b792b56878baed3021e8b21d362f31e136641fe3eb1a42680021845a1484d000110012096be00c0235903205482015000200a208504600904b5f006011aca21166f285802bcee5cdf88ec74e568bbb6919e929bce58, 0x1666e095013012568081b63fc7b8fa6a833055465c1422c3e853c32a051f90825aa753593c87d0005104288005a0d0012096be00c02359032110590234420add38b02ecea0599b8dc3840950137959dcb9bf11d8504ad177, 0x1666e0950137945cdf88ec2b45dec72ed5469d0c7e229ed89b128876bcbdc255fd2fc3d03ecc822d0509d16c2a66600dcc354e06c0008005a51042e1106811011802412d7c018046b2067708b0cef840d1a21056e9cbb3a8, 0x2e6fc5d395a2eea8e6184d0002000ae255ee00b080449ec03011a096be00c020b00579dcb9bf174e56826bf9650bb40d8875917f40d80028820042e1106811011802412d7c018046b2067708b0cef840d1a21056e9cbb3a8, 0x4f40e2fe84d7f21e1256f268621a9c62e605519df07d90ef3754198196642220150002004282d288e9c15a211605d9d46772e6fc45995a370b396b8095fc504d92308d31e0f21af8b01f400080288215108b37942c015e77, 0xbda2c8a1e8b25e9ec0494101021f1bdfd7841be638928cc6ca38c8544e06c0008010a510012096be00c02359dc288459bca1600af3b9737e2e9cad0102ee023081a303208c220b202b88a7b625a80031af2f7037034462ac, 0x3210ec0d800100214169444422ccdc009056e9c58176750bfb3b9410111c47fc4a89e4e0d813a87208c0002d10a510012096be00c020154e17b1108b33700add38b02ecea0c2104c443f5acee1cee68c9518576ec55af40d, 0xd432111f2894bcb12cc81b000214a202d02a61059002412d7c018044e041311143d160a5acee14420add38b02ecea0599b8bd84ab3b9a325e9ec411851fa504083b762ad7a06ded036bf2a5dfd98e08cd924b89faa099998, 0x6358e80e8001963acbc0072aa100160b00579dcb9bf12eefec2f15a795becc852b32e1401b81db36a814c2a7a2e074000802882140a98416400904b5f006011108b37942c015e772e6fc4763a72b45dd3801b354d74c3bf6, 0xdf9841a344cd2076380590463fcd80379a206c0002d10a5116a2e606e54d0a0c20b390ca71b0a4c0dc005cbb9c7001b80005a51238059448f36c2ea808008c0014405a6c925c4ed504cced9de03a640201978b10eea807a, 0x2a61009802412d7c018046b303f70ba7056884581767519dcb9bf1166568dc2ce5ae02476afe794504081770360d5cb3285dab8151a74c2221cacad162abed8654bbfb88af65dad32bde63d79346d79a19dd6275af57377, 0x100510429844422cde502b74e2c0bb1b81daea33b9737e2569672d7790aeca08102ee0218633160d7b0c4622c0c4b10d279e60bf6baa6a554a6edd823000da6f6e115f6c32f66993ad7c849ee6cd36280e80010021416944, 0x7e23b1d395a03a1502102767408f2c6594e55241a3611c6074000802882141693d4422cde502b74e2c0bb1b81daea33b9737e2569672d7790aec048100119632caf0a92d86f612a7120d04ed6a068001460ba7e00d00002d, 0x2e6fc4763a72b45ddafa09b08074d535d30ee1c67c8404675af9893dcdb9c1cdf5dd0cc5a7d8ac1dba97c6ebc1fbb00e8006d377aecdfb82588d8736160d7681180010051042a096be01021b6930888459bca1600af3b973, 0x4575f80a800308579c3b3a0eb846ed313026000c2270c5f76989b876758440200010a510012096be88459803008d6770c0f026054c201b6d2075385ec663552efc3dc5ebc41c003000200a20856d2611108b37942c015e77, 0xaae3027000200a202d10a05401b59dc200af609605803d0d80bd72dd5f20db71a0b82e9bd282695fdd7e2c013a7981b76c5549e81d0007562001b000214401440060b10d80b6ea03c6db8d05c17406b9d34aec0012c4, 0xcb3962f65dfbe5b9b73b2ab15ba2fa60edd4be37581d69f83f760370000b44294410000afa00305803c6db8d43602c1705d37ad6770dec40a259ba80d73add9fdbb0cd2bb12801503a6a50522a2bf15c2706504f2201281d, 0x7604c40135d4a80e5955f35d8942ca4e212c814c612a1e90841c80010a200a20030589510dbb06bad6607802cd1839a7b07c1fabb13eec59a8cf75eea0737cd76250b0a0e4006e7dd00e4005e9dcc0e0001d6004dc1acc0f, 0xe03df1bfb28e86c05b757600b97a00d73a029c269737ba6d00450088000a208505a2001600f1b6e350d80b05c174debfb12c8162b8420002004294405a1d40182c01e36dc6a1b0160b82e9bd3c018dacee16ea6975cb94]
private def c_0_6 : List Nat := [0x6d67708420597b52821b760bb2079d60701120180f017ae5babe41b6e341705d37a504069a56ecfec988028aeebcdb1d13fc7d4f701ba09650e6450292554cb9915a8b981fd21a35554b0ac65baff9feaa409a0001638e, 0xba6f4a09a572800aca3a10ab411e28cb32282e188a685506879054000214a202d10000c6d82c436ec00582e1dc03dc6b750ba035ce80a708695fd80236c7f8fa9eeb291416a2e6115555b62dd374f5c280002880b440085, 0x26000155d10b2000429441008e43e0db05886dd800b05c3b807b8d6ea17406b9d014e10d2eb97f61556a3c54851fec688a5badb1eb9ba0aa000168802882140182c01e86c05eb96eaf91bb1496b3b84393690f836dc682e, 0xba035ce9bd34bae5f23767f6ec0c200402608ceb0370c6781823615f23243ade5c465017ef30bf60e2c5039bf37b576250084134140720a14cca49c00a892c2a85904a55537a758668a9ec85c58cdb6a39fa3d94eb341f3, 0x404f080036e0d67708370c60b0078db71a86c0582e0ba6f4f0304084d3c0ce59cb030caf1d6bcbcc207d5487a0f822403cc58b4240390005104288005a009b835981fb86aa43dcb3961b480305886c05b7501e36dc682e, 0x1ae7405384d72f91bb3fb7284c4eb0370c6781825e50849501ce2e28151b1f649c918b41f397730630851134ba52533201091430fdb6c7677ce28d3104c0980021b0bc858da250a621200012a1e90841f00005a20042944, 0x4e6d6af5819000da401370cb15532cb59dc204f08019186578135debb3a66fdc12c46bd9fc3e10260004294405a200013706b204c0ce59cb030caf7300060b0078db71a86c0582e0ba6f770e1040a25aaa43d6d2ec077375, 0xe91901c800c5f76d7e037000200a208505a0b0078db71a86c0582e0ba6f5ca1ef0e8426128310019bb36ab304c00009b6900406583623bf609af65f1662d6770819000da4015de062d6af802600004db4802c2092998b59, 0x28c140005e1bc6ce0268002882144002db08064eb5fdbf788c09b690057b198ee16b2723a2be160c8f0880050060b0078db71a86c0582e0ba6f4fb8817f6bd57e0390918eca3607c72c20240006dcc271ce0a28c120001ef, 0xa893446055318194f78740ea1200002d1005104282c01e36dc6a1b0160b82e9bd3ee205ca1122170943a800c0f824a3065000a79565640aa001c864b6781500014410a2001682c01e36dc6a1b0160b82e9bd7f60e71de07, 0x5c17406eb96eaf91d80ee314626560500002004294405a064eb5fdbf788c09b690057b198ee16b2723a2be160c8f08866e00b7c80182c01e36dc6a1b0160b82e9bd3ee2075cbb02636101b848bc2135b73085f01411d2d6, 0x5803d0d80bd72dd5f20db71a0b82e9bd282dd87dc9aa66fa8a59634d548c3e8001005104282d05803d0d80bd72dd5f20db71a0b82e9bd282e50ef6433dc49e5e8f01e530a4d3ea0f40004014410a00c1600f43602c6db8d, 0x1e86c05eb96eaf90998136d200af6331dc2d64886747319cdcb92bbe59b8928811b6e341705d37a505bb394928ed8c89569842087c01a8262280002a9a02080014410a0b007b940fa3c07c41e84a1883e80028820016885, 0xdc2d64029c8e8af86f966e05803dcc39724a4433a6732561e97e21b760b59ad2731b6e340582e0ba6f4fb881d72dd5f214101a3b9ca07d3b62287849a98452cb1bb627f2b03e8001005101688503275afedfbc4676c0182c, 0x1ee6339b97256064eb5f2cdc496fedfbc46723a2be16b49cd0d80bd72dd5f20db71a0b82e9bd282035d80ee6ece503e8f21152f5db4ac928e84a69492c14883e80010051016885006064eb5fdbf788c09b6960c00af6331, 0x6ec03f5cb757c8559b4991004064eb5f20277b198ee16b39b9cc39724a722fedfbc46c1840b941049600d38112504c7c0930000aa6c092000fa8f41aec2b3a0e108a000200a202d10a04db4802bd8cc770b592219d00182c, 0x5803dcc67372e4ac0c9d6be59b892dfdbf788ce47457c2c191e35a4e636d0dbb00160b87738d6ea17406b9d014e135cbe437a505bb3942621f5d79b63a222a563b62ac24c780f29352cca587d000200a20850060b10d80b, 0x6b4064eb5fdbf788ce47457c37cb3700305803dcc39724a4433a6732561403eb27c5a86c05eb9318bf1d82d6474dd46db8d05c17406b9d2620def0aea49edb82a85412e0004014405a21409b690057b198ee16b24433a003, 0x391d15f0910ce79d33735a00a9cef900305803c6db8d43602dba82e0ba035ce80ad72f91d80ee6ec4c5cbb9831849495a9e0a01f59389754d460c89529596dca6a689c21f40008028821424002bd804db4b314e7b85ac805, 0x50e305ad89b0b6db5eb82f376b3e40d8348090d11d690b6000428802880b10d80b2627281fc6113e0004014410a0b41600f1b6e350d80b05c174de9ef0e81d44b8001005104284803275afedfbc4604db4802bd8cc770b59, 0xb44288028806409b693ad7f6fde2360c00af6331dc2d651e2f822051802afc0060b10dbb05ac8eb399c87279baf900f1b6e340582e0ba6f4fb8811dcdd406b9d014e10d2bfb262dbaf1854c58cf2f25e513e93446564, 0xce90295c02672844802afc5ac8e82466ebe436dc682e0ba6f4fb8811dcdd406b9d014e10d2be46ecfec98c251e416eec33cbcd79da5923cd45904fa4d119591438c16b626db6a0805e7a65d2cf27e4cc5105b000756880a2, 0x6ed79af3b4b2479a8b209f1552a8b1acf322f668ea353153dc5c000055720550002745b0a9d2713e000a208010a0b40c8136d275afedfbc46c18015ec663b85aca3c5f000ce47457c225c8867305803d0d80bd72ec0d140b, 0x2240157e2d64741233735a4e77c86db8d05c17406b757c83b9bb3fb0b60785c3116799ab16de4bcb7604f8762472a8b69913294742d80005a200a20850060b0078db71a86c05b7505c17406b9d015ae5f21bd282695d80ee, 0x7603b9ba80d73a029c26b97c8dd9fdb940de0783145183c1cc7936c3e136a521520e60004014410a06409b693ad7f6fde2360c00af6331dc2d651e2f8006723a2be112e4433982c01e86c05eb976068a05e74814ae013394, 0x1e86c05eb96eaf906db8d05c174de94101a694c8980a3b3dca6a333588329c8760005104282d10004db4802bd8cc770b5900a064eb5fdbf788ce47457c249cf76433bc120886730060b0078db71a86c0582e0ba6f4fb881, 0x6b20151d0193ad7f6fde23391d15f0910ce79d1c9b5a60c9cc078db71a86c0582e0ba6f4fb8816edae5ca3b034444a05c0a04cae04be070ca16cef6433dc49c398768344147941e0352ba5826f0b6000168852882000182c, 0x131b44b14c125197fe2d6218ff2034b0ca000240193ad7f6fde23026da4015ec663b85ac9c8e8af858323c22001401afc0fa25c2db1498d827449465ff8b58863fbcad2c2d8001005104282d0060b009b690057b198ee1, 0xce600c1600f43602f5cbb034502f3a40a570099ca1120b61200c9d6bfb7ef119c8e8af858323c6b49cc6db8d05c174de9f71023b9ba80d73a029c23e46ec4c61281e96a54937a61b7e5350d51d1146269aca459a1469187d, 0x1b6e350d80b05c174de9f703275afedfbc4600af6331dc2d64e47457c2e508903160c4411e0480b619703e73d72ec0d140bce90295c0266b40153987dc867b8d78730ed0682400028821416880026da4015ec663b85ac910, 0x17ae5d81a28179d2052b804c449ad2731b6e341705d37a7dc4080d6eaf91bb0254de55a8eba129a16e0f41526616c000802882141621b016dd81700f1b6e349881a09d2bacc9bf0b60001688010a51001b690262041600f, 0x900004008505a5106d82c436ec00582e1dc03dc6b750ba035ce80a709ae5f21312666ac458730000b60f41326619400080288214168193ad7f6fde23026da4015ec663b85ac9c8e8af840182c01ee50240f220644339a1b, 0x10a0b40c9d6bfb7ef118136d200af6331dc2d64e47457c244339e746b49cc0182c01e36dc6a1b0160b82e9bd3ee205ba80d73a02b5cbe46ece51d81a222502e05026570120818f20b76fca6a1aa3aed8c886503413839cb0, 0xba6f4f787a0ca0004014405a21409b690057b198ee16b24433a00305803c24398ce6e5c958193ad7cb371256b49cefea1b017ae5babe41b6e341705d37a50406bb01dcdd849c949584cca496075ee84a6d220b600040144, 0xe8af8424397730494958500b63c0790650e652c0e49a0ec1d02400082f0889a876000200a208505a00c1600f43602f5cb757c836dc682e0ba6f4a0b76004248ab26893d2c9f5073000200a208505a0b0078db71a86c0582e, 0xa0001ab7057c3c33a2ac5bf7c26eba7f0ec0007a0631027dc8941e0b60004014410a0b40c9d6026da40182c01e86c05eb96eaf906db8d05c174de9416ece50015ecbfb7c998dfbdc29cf11b5960c015ad66e2207233a673, 0xce79d095a4a6b2da03b0651e03c8280732961400002d1005104280305803db4b941b6e350d80b05c174de8130907802db9773000b08331032c11fd8633ee20626337ce79d095a4a6b2d6939c82d72dd5f21415fa1407949a, 0x5c174de8483c004cfb8810c61420f0f8004d85253596d016f5cb757c8dd8bd14b278248128730000b44014410a00c243619040b007b6972836dc6a1b0160b82e9bd0267802db9773000b08331032c11fd8633ee20626337, 0x28cbff16b10c0f80d7e873000200a202d10ada40182c01ee506db8d43602c1705d37a04c241e00b618cfb881d72dd5f21416ec009b085083c3e039c9e76c55a580923da1400008028821416b690060b007b941b6e350d80b, 0xcdd9b5b0e1069f7ad82337bb6e1da4b90cc0cf03b00005a200a208503275b11dfbbb975f1104860800c1600f1b6e35fd86343602c1705d37ada4099f7102782265840058412524e662cddacb0dcdd9b51e36ebcb7759e62c, 0x73a029c21e2818f91ca69d6c4e0dbf817d1ce71dce7bd2cdd831b047351503d0250f4001d802e5e86f5c32216eb031f23766b59bb36b9a72ae35fddd7be37c1c38633c0759825e58a94c59e149cc4219104502741e80035a, 0xbcacf33139a6fe02dbac0c6ec0b80bbe45e9a38de80d738e75dc80acf6e134b1e20f4ed8fdc5010c0885bd2e2921d8003b00160b97a1bd6b4df5ab7036e19b7370056fce4af6076c477eef839570ce35fd947442dd45b00d, 0x14c372b287a000d171fde56961d80038672a885c6bfb1d651c5b07601ce302480d6eae74248003aa1242480072ae19c6bfb28e2db4eb627079b73737d00adf9ab7036e0e4af62210c6e51d8076c477eeebb876b57c1821d6, 0x6d204c40850c477ee150f2032c106db8d7f686c0582e0ba6f4fb9e08981cd8661d0b6e5dcc627c503f97cdd7d726315358401add5f23b01dcdda4ebb6322558c4d1a8344f49d0728923c4348690005104288005886dd80db, 0x6b583efb876c5abff1633cbcb8fd58dd749aec04607a8543cb1104972ee607f7306ea035ce80a7c83b9bb5655b61a5f514b30535e758254de5593416ab7b2c9e2a793dc8e1245330fa0004014405a2140182c01ee5024063, 0x1dcdd8013ea29658cc113f9af468ab181a08e812188a0000b4a208510000c1600f72812031b6902620428623bf6065820db71afed0d80b05c174de9f73c11335c85b318a98eb002cdb9b839b0cc4f77314307bbb6117eaf9, 0x78a4e8a9a12a50124000802880b4428136d21400c84860800c1600f1b6e35fd86343602c1705d37a7dc409e08981cd8661d66275afbb940b6e5dcc627c503f97ce23bf7772ebe22d72631535846ea035ce80a7c8504d2bb0, 0x43612736e6e5fb88efd80f1b6e35fd8630160b82e9bd6d204cfb8813c113186627bb98a183ddd72816dcbb981fd75f5c98c54d61006b757c8ec0773760ed8b57fe2c6798fef2ab149a2303d07d48022a4e869322b6cb751a, 0x1dc4c6fb8496438b5a2de5696ba927aac0f50a87906929660a6a2e9420124000802882140182c01e86c058db71a0b82e80dd72dd5f23b01dd2664e9890d2000168802882140c84860875afb8500e6be40135ac1f8880182c, 0x4044e8d95010ec000168802882140c8480a01cd7c8026b583d7e80305803db4b941b6e350d80b05c174de8133c016dcbb98608fec319f710313186627c503fb11dfbbaf88b986b9318a9ac21d66ea035ce80a7c8504d2bb0, 0x70edfaf284a6798b17fe2d0ec1f4a5a6293a1a46fbb61e52f60f1110920004014410a009ad00305803c6db8d43602dba82e0ba035ce80a7603b9bb4d49ae3941287d000ec00582e5e86f403e23bf775f11730420538e0266, 0x2882144002d090bf428623bf60658200305803c6db8d7f618d0d80b05c174deb690267dc409e08981cd866273ad77314307bbae502db977303f97cdd7c45cc2c23b01dcdd406b9d014e135cbe4282695bb0026b59bb36849, 0x200a208568a1139802c01ee5c6db8d43602dba82e0ba035ce80a7603b834cd4932988c52af940470348002882144060f1b60b10dbb00160b87700f71add42e80d73a029c23fb7283c8834a075f2f6109fd11314034800, 0xba6f5b48133ee204f044c0e6c33139d6bb98a183ddd72816dcbb981fcbe6ebe22e61611d80ee6ea035ce80a709ae5f214134add97e8496b257821ee181f7942503861f8b17fe2d0ec1a5f514ba6b350f71271e441a5e849, 0xb66300cb047f618cfb881898759d813100414311e22bf7cc2ebddc0e6be586627c50c1eee8491938151d1f65acbff3766dc58cf2f2a4d118154248002882144002d0a188efd819090c100182c01e36dc6bfb0c686c0582e, 0x3c0c102dc4c72ee62c2049218141ac843494324c2306618bf481af1c4f8a1d55e5094c3c22116bcf9097fa5d2925f1334a827404c0066ecda4942800005a200429440060b007a1b017ae5b4b941b6e341705d37a04c241e0, 0x51212400013df62cb793f80900037d8355e376c1a80010a200a202c436ec098a3a5aca7ab18190002141694410000c1600f1b6e350d80b6ea0b82e80d73a02b5cbe437a505d80ee6ecfedca0026d204c409f703275824063, 0x10b03f70813df600c1600f43602f5cb757c836dc682e0ba6f4a0b760057b34cb1f687a2eec8691eb604a9aaf99a700398000717caf233d68b7ac3480010a200a202c43602dba80f1b6e341705d01ae75d8131456b1ea5d5d, 0x7604c52688c55812522ae05475942480010051042b59dc204f7d95ec441200183505803d0d80bd7263126bb01184c5560490fafe5380490005104280305803dca103dc204f7d8b20057b34ce8b0524583987d0000b440144, 0x7684580e87374d1b5382fd7578470823a5ad4e1fcacd46760c0e8001005104280305803d0d80bd72631cc3970260d5acc0fdc24c4011d660952c1c5ecbe559e9c1258020740e800100214a200305803d0d80bd7263009efb, 0x43602f5c98c730e5c098356b3b846db8d6ea0b82e80d73a029bb0025fabed46e10c4d8947f04a0fe3edfc343c5da9283da22a21f40008010a5100182c01ee508181306ad6770efb16436dc6a1b016dd4d282e0baec00162f, 0x824261a2120cd2496f96881ea228a49c091f370a987d000200a20850060b007b9872e04f7d8db71a86c05b7505c17406b9d015ae5f23b01dd3026617c2a729c45000bb5a91865d9c4a1a57b869000200a2085c4400c1600f, 0x71a0b82e80d73aec09881d48a1f515d4b1a61f4000802882140981d72cca308b057babbb1100305803d0d80bd7263098aa372840dcc3976b303f70efb1b6e35ba82e0ba035ce80a7c8ec0773760041f6f66990d2d0f31661, 0x20686c05eb9318e61cb8136ea36dc682e0ba035cebe437a50498802c2189b12b1f6bc3f8251b922cd0c45c9a95060c458002882144002c43602dbb64329d4f848a631160004008528800c1600f43602f5c98c0260d5ba8db, 0x6197b0a03cf6bcd0eb59dd07f52efe9b9cc24807a89391e4ccbe41f7ac18849800100214a202d027bec0182c01e36dc6a1b016dd41705d01ae74053b01dcdd8a9ccc0347020f8dd3bc24c0002d10051042e220060b007b94, 0xcc35d0900f50de2a45ac8f57e130be17ab0b05c508480002004294405a1240e81372cca308b05c44f740182c01e86c05eb93184c551bb05c09143eb9872e0d5acee1df6dd46db8d05c17406b9d34af90773fb00472845b61, 0x2600c1604903a91407a1b017ae4c6131547bedd82e0aca5b275990324b9173359dc2e599461160b88824394206e61cb8351b6e35ba82e0ba035ce80a34af90773767f6009b0b0c0d57b0a03cf12cc7da1d6b3bb52efe9c4, 0x3a000168802882142481d026e599461160af740182c01e86c05eb93184c551bb05c0915ca1036b3b877db757c836dc682e0ba6f4a0802aca5b2759382a212308626c4ac7daf04a22cd0e54168c8653a9304800020042944, 0x260d5acee1df636dc6b7505c17406b9d014695f23b01dcdd8988020920743ea4572cca1702a3c22c15eee22126120d9214116d85865ec280f3daf343ad6776a5dfd373984900f5998524e048f1ba5b321e5d35f67e74951, 0x5886c05b763da98ed0caf4a49b8fdd2f0920004288028804df052bdf62c8ef8356b3b840182c43602dba80f1b6e341705d01ae74988025f77b1a1dda662c331bea43738d8240001005104280305803d0d80bd72631cc397, 0x5c17406b9d014ec0773767f64c72ea9b530130a718a197350e21ed4c6096d0da74a41a0000802882141682c01e86c05eb96eaf906db8d05c174de94101aec0774997d45e8c1ca88280e8344220980004014410a0b409803, 0xc918bcac83864042b113ddc4d897348fe24b7c8319e051a8c4249f89a81a10807d0920004294402703750efb0060b0078db71afeeb1d702d06ca74c1f324640431c40fa0004014410a04e06ea10060b0078db71a86c05b75, 0x3887c4430680f00825cc8b266124001d588e1a00008005a5104280305803dca013df62c80e9df22cf8295c0dd4286c05eb9318e61cb8356b303f708db71add41705d01ae74051bd7603b8988020918404b205686066bce49, 0x5a00c1600f72804f7d8b203a77c8b3e081ba850d80bd72631cc39706ad67708db71a0b82e9bd6ea695f23fb7604c4010495c05a5142d9c5e8e96b29eae13a4d924b42891f2194e31432e5b5b6b2827c79a524dc25902d29, 0x5a2004280305886dd862f5ac8e80993138fa877d80f017ae5babe41b6e341705d37a504d2bfba7e4e8d91fb9d51b32194e10d498b4d030d00f01e000bd98413808b0005104280305803dcc3977284301007d000200a2085, 0x1ee61cb813df62c90d80bd72dd5f20db71a0b82e9bd282035d80ee00478099dec785a65a1e2ed480824848c27454ca8cb7126000a208510000c1621b016dd8078db71afee3654104a1a000085027bed292790780f000144, 0x31485275049000200a208505a00c1600f72804f7d8b203a77c8b3e081ba850d80bd726301ab59dc236dc682e0ba6f49880209271d51e2f06ea7aa587d11625902b430781a0f59fa98a3cc49cb90780004014405a2140182c, 0x28800c1600f1b6e350d80b05c174deb59dc200845a0512cf8317a3a02703750efb262a89500490d05353ccec96e32ccb9b29d4124000802882140182c7c18bd1d013df62c8efb59dc203d0d80bd72dd5f21313f47329f99d, 0x10a5101680305803dca013df62c80e9df22cf8206ea143602f5c98c06ad67708db71a0b82e9bd2620081e24579a6c108a3dc5e0dc3e88b53d52c4b205092298341eb3f5314798939720f0000854d49e6db0a60000b440085, 0x6861240c969450b6674e4329c6286589f3892ac12b31b415c50d0a9acc1240002d2882004280305803c6db8d43602c1705d37ad67708021168144b01306a0dea5e2f81ba877d9b04234fd3c8683d73147989397212400080, 0x51a8c60f8860451b1db1eb3894f8c5192420132748380000b44014410a04f7d8032620f153aaa3940b007b94164074ef9167c103750a1b017ae4c6359dc2dd5f20db71a0b82e9bd282dd9fdbb00058bc3e88b474b594f096, 0xdf600c9883c3940b007b94164074ef9167c14ae06ea143602f5c98c730e5c1ab5981fb846db8d05c174deb757c8dd9fdbb000412522ae060a1200ce227bb89b08625af27e324e481fc25902b43070c808566924b7c8319e0, 0x1ee5009efb164074ef9167c103750a1b017ae4c60356b3b846db8d05c174debb02620081e1ca5540e0e3aa3c5e0dc3e88ba96259028491ea2ec4f0d41e77f6629e03d69243455f4340e0000939721240002d10051042813, 0x5c174de9417f64c72e83a0984e8fdcab8d84e03c46409800016813d43bee62a513e41a02600010a200a202c436ec098ac4452a26ae84900021440144027bec0182c436ec04624d2628e96b0550780004002d2882140182c, 0x12c815a1e376629c3136251fc1302aa109a898d3086803a000154e00d00004014410a0b007a1b01636dc682e0ba0375cb757c8ec0775642d13aa4c9830aa000a208505a20317013d43bec0182c01e86c05eb96eaf906db8d, 0x3a915702a3aca0740008005a5104280305803c0ea1b017ae4c63e00700f324e4821404c1aefb49a4c5563b0118126bcdfd3f14acaf3ddc44e50591df22d035cc3976b3b846db8d6ea0b82e80d73a028de8ee6ec0083e88b, 0x980004014410a0b41600f1b6e350d80b05c174de9023d01aa12049000200a208505a00c1600f1b6e350d80b05c174deb9400418cf02fbc202590283e0700004008528804f7d80305803d0d80bd72ec09898c070934462ac, 0x42891c2557e686b90204489e652424800100214a202d0260d40182c5ef7f514a1b760b10015ec6b3b877d80f017ae5babe41b6e341705d37a504d284c1185b17204aafcd0cda2169e156c2a80010a200a221b760b1114d76, 0xdcc155fccefe6059f58838001bc998b43bb41540008005a214a201306ad6770efb0060b007a1b017ae5babe41b6e341705d37a504d2b76728ec00124572cca17061160b8881c5ec12c81495049c4d8957bdfd5888a42aa4d, 0x1b6e341705d37a504d2931848fa8e1419ac0e84ce98a537406b124b0d00004014410a0b41600f1b6e350d80b05c174deb943d01a87ec240700000104911604c1ab5981fb841c162a573d80635e01800009efb1640081c688, 0x64c41621b76004f7d95ec5eb591d162466b36b029bcbb46f5096701e02f5cb757c8dd86db8d7f6fa8f3078a0b1aae08224ce9ba9d078001b08f18780002144002d28800c160132c48cd0dbb059bcc37d80f017ae5babe4, 0x728ec0988026b3b840e9a209222c4b20525403138055d160a5a1dda07188f115fbe6059cb115e59a8cf50bc22058bd1d2d6a361a01b067ac19754d8780fa52e91cf103a000a2085a0b7050b1559ce1f40002d28820042f30, 0x37a7a07737501ae7405384d72f91bb086a72ebcdb2079d96fcab09300051042efb43494935279accb51735cb10c000428802880b10d80b262744228ca0701140008005a51042813df62c80182c01e36dc6a1b0160b82e9bd, 0x7bb844558e2df62c8a19d75c021af886a71a0b82e9bd3d0fec98c601337ac0ad33b5a6fc4980005a200a20850060b10dbb0026074017036ad8577d8b26d1888a19d75c036c02ea16b474deee111c42aef600f71a02c1705d, 0x160b87700f71add42e80d73a029c21bdd72f91bb1a28170295984510c24dd7a07a3b6fcab0860000b4a208510004c0ef036ad8880182c43602dbb002cda03f5cbb034502b3740b567855b45ec08a24cf68051b7a85ad1d3, 0x75e815039eece99ce2d12b0de07a5642da6a558781ed1041400014410a00c1600f004074433977301400e8001005104280305886dd801303a00b81b56c2bbec59368c4450cebae01b601750b5a3a6f77088e21577b336e6e, 0x5fec6316e086201400014405a20042802cdb9b80182c01e86c05eb931801409931e06d5b0aefb164da3111433aea8d22bb05c0064df5ec0d436dc682e0ba6f4f435a3a6f7750b9872e0747737501ae74053847c8dd9fdb94, 0x6bd3d8f506d8c02180008505a5104000305803d0d80bd7263009efb16436dc682e0ba6f5fdbb026200802b5acdd9b781ea13a6d5b116156d0f74f406a2877b0eba455c0a8c0c8508c0266f59d678cce53dde46797997c60a, 0x5803c6db8d43602dba82e0ba035ce80a7603b8010929a899c5480010a200a202c436ec098acd466a50aca8e47424c0002d2882144000305803c6db8d43602c1705d37ad6770a0512c04dd80ee6ea035ce80a708fecb152b, 0x60b007b9773004c2803574c2197da1b017ae4c646d90424f136251fcf7711359dc20777d8b26eaf906db8d05c174de94101aec077376005bc9fc3316878b981546c93920850a929927a4c8cb1520004014410a1400e803, 0x3add5f20db71a0b82e9bd282dd8988020c6781d346d51a2197dc8212788b136251fc2a5fca31157278bd14c82a24812892000200a202d10a1400e80305803d0d80bd72dd5f2376004ed8aacb01247b45580005a200a2085, 0x5803dca68b7689eeec91bd6b8d8399061560018abddd11261a60a9000200429440261401a80305803d0d80bd72631d8131bd783d8254b5f559f08aec4a00540a8001005104282d0261401a80305803d0d80bd72631cc397, 0x43602f5c98c0a004c1a886005bec59359dc215454b5e81a24f110db71a0b82e9bd40a25a07b9872eec098afc474b594f03ca977f57beaec4aa5cf406aaff09095e69156915518195c00640014410a141acee1027bec59003, 0xd169ec148f53ac1a86db8d05c174de9e840a2580eb947610906b8fa15620a66a7516a0004014410a0b007a1b01636dc682e0ba0375cb757c8ec0773762927b64b13f156000efe37686c32ed03c0002004282d28800c1600f, 0x7280088310f1145264a48d3202d40014410a7582808602a06409efb164d677085507800c1600f729a2c148b520c46c398730000b44014410a04f7d8b20a0d67708550060b007a1b017ae4c603510c0080a8a96bd03449e22, 0x5c174de9e840a25a07b9872e075ba80d73a029d80ee61805034b2c6875aceeb13c759849031a8618e05ac241ae2ac414cc4ea0640002d100510428506b3b840182c01ee5c0e81343602f5cb757c836dc682e0ba6f4a0b76, 0xa02180a81306a00c1600f1b6e350d80b6ea695d80026997c839a455c0c300cbcf032000168802882140182c01e0080ab4cbe43d4eb050027bec59359dc2154430a96bd03733819078c7d0d80bd726301a893c441a86db8d, 0x10c2a5af40d126065fce2548abdefea291a6054000802882140182c01e86c05eb93181400983510c0080aefb164d6770855152d7a06893c4503c0ce69079769864010e77a773019000d0eb5b13cc2261a203c00020042944, 0xd6607813005a21a449894cfe594019000200429440261401a80305803d0d80bd726337d8b27604c40ab5d72da852a56747cbb1284e202a0004008528804f7d8b20a0d677085502a0d40182c01e86c05eb9318ec098802, 0x6bd03607ca669199d8600305803d0d80bd726301a893c4405199bb05c091498aa3090c7f1c32173000af91d60d2c4da1e6172f5ac901dd1ea1a86db8d05c174de9e840a259ba80d73a028773767290908308a3807b66a03c, 0x10051042850124055a788600636c1e0f9027bec59359dc21540cb0c05803c0140f62ad7a06ca66917c87a81d43602f5cb757c8e341705d37a5064a48d3200f00002d1005104289202a14009b4f10dbec59359dc21540cb15, 0x2882140182c01e008490506b303c0ab4f02621b7d8b2dc21540cb156bd03653348be43d4eb21b017ae4c6035127889cc39703a36dc6b7505c17406b9d014f91d80ee6ec1a5a1d6b3bac4f30920078526660824ea0f00002d, 0x3ac3d41e68b040120a4c949186400a80010051042813df62c828359dc22482a80305803dcbb980780834580281e055a7886032c55af40d94cd22f90f53ac0746db8d43602dba82e0ba035ce80a7603ba648824dc12000080, 0x5f784006393032000098020a00d40adecc20e9a36afbc220540002d100510428506b303f7080305803dcc39703a04f7d8b243602f5cb757c836dc682e0ba6f4a080d7603b9bb0021241540ab4f10c0658ab5e81b299a45f2, 0x1000b40182c43602dbb00f027c0dab0020337b1c9adc1b6e35ad1d30da0740ab94c443f61682505c174debb01dcdd406b9d014e10f55f18099b737005d72f91fd9be0df16b219271cf2cca60200000540980274d1b6f6e11, 0xbef7919e69fc5ad16df94d4a49aa8e8483134061aa32090000b6153b961200014410021409f036ad88801019bd8e4d6e11002a00c6d82c436ec00582e1dc03dc6b750ba035ce80a7086f5ca3db13281c95038078000a2085, 0x6ec7b407eb96eaf90a63b000a0816b23a03200af8afcbd8e4d6e0db71ad68e986d03a055ca0fd85a0977d8b228675d7024508a0b82e9bd1dc035ce80a7087a8881a28170281366dcdc504d286f21a42c7958d99ece4eb27b, 0x37af91bb39400ad6b3766de06099c9df13a6d596e1ea0db888229431fa75e16ae004a0817e2d60797aedf9d629a9493527978d476e5b3976c2313dcb3bca1219e636a8da7c0280005a200a2085027c0dab6220060b10d80b, 0x700a711e226877ef981672c457966a33bb5a848162f7848e96b51b0d00d833d600f0a6c3e94b9e2718010001005104282d004066f600305803d0d80bd72ec00a9a281502c0e813df62c86d82e1dce35ba85d01ae7405384, 0x28205400085288e5007813026000a237b05804c00315c4f8a18a00c000009cd0050004c4bb8030002001694410a0080193105836d0d80f71a02c173b0728174de813df62c80a9a20337b002b590920337092a0aa25902e8b]
private def c_0_7 : List Nat := [0x2ec1ac52afe59cfc4ad0b31da4d96ba7c7903401002597f17c8311b0f82243942e04c000a200336c746ba825000510018050206b09a1c275d04673c381780800014400a00c623571680740002d3c00540c80005a16f3b8b0, 0x2b42cc76ad73bc9f1e40201a1160128728be0740000228801442880c45cc30b67581ada711dfbbae5798b62fd198a313c910326f4748f4225621975de3ad79587de7c84bff16b3dbd2d1706331094dc9a680874e88458010, 0x28801401a504a943010000004200a202d00a21711623bf775caf00cc2d9d79840d62d62317b2ebbc75af2e28c4ec3ef3e425ff8b59ede968b831b4c91663a31b934d0326f47481d010e9d108b00205d8358a55fcb39f8826, 0xc5a129b92fdc180b06d8c40c620407b8d16802c17397731b2dfdc0c096dd97a0cd7c9ab00694173a029c20760400962b8890511269993a2928801280000401416880c477ef1173081ac5ac45d72bd830ff8df8a008812800, 0x10021402ba7cee0ac580a52b45cd3e3f166abb01280005a04c0e9d804b9dc5814103a0000980200a00c4282d28820314623bf788b9800cc2d9d606e27922da40e9d83ef75caf316c5fa30f032eb11778eb5e561f79f212ff, 0x6ba952ca02600000c0288028800809885c440330b67503a0946d82c01f88efddd718802e06297318408af73062d8bf460f4384e345a02e5e8034773765d818e06b6969b8304b07c0510a82c90e74215e5a4a029609800144, 0x75e814db1d13fd410e6197a483f131149a5c0980000305a0140108510004ca262201985b3a81d04a0b007e23bf775c6200b818a5cc615ee60c5b17e8c1680b97a1bd3c036dc684b34abb1fda500c7036c434dc1809a2b83e, 0x50aa454b8264ce9d6de5a6cba5246e8fc04c0000102d28800c02885101888e1623bf775c06616cea074128c4016a5d4895ee60c5b17e8c50b0301600f1b6e3425be41680b97a1bd282780d2b7659abb12840db10d3706026, 0xa4c370b54b578a3c851838ac93c9731b6a520e0000ff4172b81c000788f0cea0360004e8a9d2eb7870014800100008428050065131100cc2d9d40e825c477eeeb8c40170301600f1b6e3425be46ec57b98316c5fa3206d88, 0x96f909c82c436dd8a902e0ba6f45798c760e501c730c44601fa8742120f0f7cb584a53ce006682f2b878038001cc3110af728da47c1154099632c86a1860f00000757a4f42f40b8140d89c95254ea606c968c865386597c, 0x8140a5520380180005293100e36d0f9080962bc1621b0bc0b82e80d73a02a063e4760bb1bb25054eac994369b08ceb16d1a2a56f53ca144ea0e18b3277ea0e000038c9392193038000da42f13100e36d0f90881902e05036, 0x570300b8b4436e91b281d0000081680310a20002944c4588efddd72bdcc006616ceac5a06e2f6e56219768c5fb778eb5dc03ac331765904a0b0620634a08cc5a00b05cbb166c0c6ecbd0de9e008900c13561564a9d4c40b, 0x34b030c66224679d737e7059a03311dfbbae5794873070b832a5d8ebd78be77ad6475c8ec190b6057f74caf7c3cd3b103f312e5003a1efbbe2cb7911fd368021302600000c428132882d00ea1b6a60b1f881d0000a8eabe6, 0x40144008503a51016813c44b3406623bf775caf60c7942cc07a1b466885c680b05d03025af4318694de826bb77b74635d4a818cf058912c8141f0260000144288003a5100101305af290d80b05cbd0de80f166e351084b, 0x3ed85ec40480000144294400603311dfbc440d5b4845564f290d8b459b89f1424e92211400002006214a2622bdb85c3f2cd0582d10d8450000140e80328820042a9459bcc0c3a9bbda56449ad651ce9d0815ab3499415000, 0xc4588efddd72bd76f46049436f28162b2bdb85c3f0490005104288000a00c0982d57a2d1c33950165681722181812dfdaf405818cd29bdb0e78020c545646306412d0920000ee2208ab342404500001401622e6188efd962, 0x14019441002140982d0041255e80cc477ef110b470ce540595a05c8860604b5e80b0d2d8708214205c0a31832096d8cce19bd5985900000c01005c477eea5dd7c45cc159617cea24ef5b360a00004294400a00c0100c, 0x5285682d85000000c4294400b88b98298c477eeebaa72bcf290da33b787d82c80010a51002803c45cc02485943616de502c528ac8a8611092000a201300601442f3053086cb93ca058d4d591507e3844aca655ac9b2cd05b, 0x79563859a1bc5e88405b168199c337c0b814acc22800006074a200508aac9763ca0929402480010a01401802288af711dfbbaf88b980494186b2922674ea16559050bdb85c3f2330581240000500400c406225641430bba7, 0xadb5891bb5d51d7b4ac84800000824e1708a1140000300a0080e88528820311dfb08a0d7115d72bd76ec25de3ad771b4abd019832f691d0fd9673f06466202c20e1008a0004294410001401045c4588efddd72bdcc028048, 0xb14be3100450005104000500607442e2259bcc013294090831198eb058fec3f15abda5654f2d64d96681300000a07401944c440994a2cdc477eeeb95ee600a82423951d8bec75ed0fc950160480005100e80300a11711730, 0x4a0115aea54b0a0980002d02600c429441000140e80204d88966aec04b9f80582e5e80301625046603c6db8d096696c3b4dc2dcc206b69c477eeeb95e62d8bf46045ac2a520618c37a064f0584bbc75831d88c1810afbb78, 0x58d84351e81fa1141a848bfabdeffc30c8e42c3a1ef84411400005288075282ec452b12be0480000140636987ac1aaa045000015ac82600188f115fb01809b13e282c5245b4a4e0180000281d2898896682604abb016233, 0x7ea4243b83c08c19840a040b23f41e000cb19646185900011a178460000744014410a0141600fcfc02e06020318951aeb16e6030022849550c970805000180b80849000214a208003a0300980505af833f00b05cbd0de8db, 0xc4aa5434000c4d8954a8670005104288000bcc1061ac3ec26a9a9eb3dd53c3200000a00d4c29bacc16c0001d1005104285005803f3f00b818080c6730c520f1c38460005104280501804df002c01e36dc6c09c5eda6c2632, 0x3baa4d5263eb782993a953b8b468ec96ab3a1ac00387d42dfaaa62f6721a40014403a2140280c05a200fb00b05cbd0de89ab6019cf45353dc1a0340002882000e88500a00c0602d1347d80582e5e86f4f5e5da9f6c0f4626, 0x1a12df21846c2c19c38691bb76b2c65961c77552661cc56746916aa341bc001d5a261b4000802880740600510ad74162545d89402db69cfc02e0602081502c078db71a0b97a00d096f90339846c2c19c3869bb59632cb0e, 0xda39c3381e308d8583387bb58f9870680002140294403a0b44035d058951762500b74adb49f60419f80582e5e86f43586d2d190c378593ef4f197b37c201ac0008503a200a200c6d39f805c0c81502c1600f1b6e34172f4, 0x5803f3f00b818080c62505d8951aed850c81a06062970e0f022849550c970803c000200a201d00a2140635dcfcbb0162504a96143200b8180820540b01e36dc684b7c8dd9fd9f6a56da42d868038530f6a6141af143594e, 0x4a836daee250b2bdc0cdfd0901a1c3e2f0d6cbef6068000cdf17b7e64babc3580071a8877db69308e42fe626c4b98d87e5fc9611461e581021903400072847c8a97b0c8001fdb9b7a8dd2fe66011a1140000503a200a2085, 0xee000a21170e75f0d48760005104282d22f5f111a0a0e41cc005852c645c35bb69f2ebca6d220e4002c29170d7484ab06b001614b19179f351dd786b0000744014410a01409850812da41600fcfc02e060203180b97a1bd, 0x180b73f00b81902a05e58cb2a9317b6905803c6db8d096f91bb3fb0daa446c87a2a64e814c2a8a14b8fc0660f852473e2e2781c0380007f824046e3d0f8000a208505b1188bd8035288d050720f00000199c31436436a91, 0x140e82d02651042880058080280466ba951762500b61a01e1630eeb2a04e2fb0803f3f00b8186306db8d096f90172f437a504d2b76c20cbc948780c67807a07308f3f1061ac45e1c32194ea6a1c00001d28800c42880, 0x9f3e4cb8cb1b21b54884f0002000e803288214062ca2c60b007e7e01636dc682e5e80360604b7c8dd9fda0c3588bc3986d522364a9dbc421592b822c78a13d648e7b3e144a951809e001fe04f09e00042880c8653a9a873, 0x830cc2780010a2000e94400a0f0162505d99f805c0c01e36dc684b7c8dd92a35d0d01daeb95e09e0f0000851005100e80500614204e2fb080f0341636ba0b12a2ec4a01182db69cfc02e0602081502c3b87066f9632caa4, 0x919873163e1a4144148d9a345a065e4329c628399802a53e437a0d78a0f000003288014d481237e13c7e4e432e1440005e0dc02e0613100e36d0f84b7c902e050362660b82e9bd2820b0d2b763526fc7e15332f69a7981a, 0x6c2120593962873bc28000018009b4b06cb19648e8480005100e82d1000144280c05803f3f00b1b6e34172f401a6f60604b7c8dd92a35d5d89401040b81414204b6908c16c1e1846c27a1833870d376b2c659bbec38eeaa4, 0xcde6f8286759820b0078db71b9f80584b34b03398629002257016259ecc7d7be0f3a559d1498c0de1c00038e436951d835d6aeb12c006f000014fb730c053d993e010dc000b16a17333db0160164e1b4000020199bf38184, 0x3a0b73f00b05cbd0deb690b27dc40e255ef7f335854d36800618760c678224877000e42ebdf60ded16f0e4cb081d80001d10000c4294405803c6db8dcfc02c259a581959d1498c0de1bc0001d10009801005006214a2670, 0x18200098058929981125b1f637e9f0f220d2f4f587a000008130852880744002d00b9f80582e5e86f5b48500b27dc4085aceb3db07e255ef9c3379be05803c6db8d7f6bf41cdfdbed610379d2721931a2878000214a2080, 0x21c4183fa5d0f80000e88010a00ca200505a04c0602c01f9f805c0c318e1c6db8d096f90172f437a505bb3fbace1103d1fa3ce7fc9d4c221c4188d87c95190c3d0001005104282c43602dbb42503c1d25a8914c21f000085, 0x6ec0b0078db71afec319e0032e5dcc1251fc1e823ddc66d7948eb3cc597757f87c0ca1f624a660447029f0780000140602d3f479cffcc20fa0000e8802882140980c05803c6db8dcfc02c2582e5e8035ce80a818f9077376, 0xb2c65923a1e000026004015b4850ceb9bf386259ec1657be0f0b41dc3c5fd0de7483b80010a5100e82605a04c0100c10014313625ce19bf3acf6c1eda42c85a0eee1c250700d21e33f00b05cbd0de9f7102bdcdf4c1, 0x37add81600f1b6e35fd9d2bca18cf02fd67998af3e42088500409f7032e5dcc1250fe1e99b2ff0f81943ec494cc088e053e0ca0000980c1e03e20f07f000214a208003a00c09e7e0160b97a1bd8180b007d670de6300c86f, 0x10a0173f00b05cbd0de9f71021ff37e7005803c6db8d096035ce80a34a3b9bb40c7f65148940b814a2a0f2b31e4965335aa3949d6d307c0002140e826004014a202d0260304034f0d2e1f3866f37c1433acc1cfc02c172f4, 0x70e1a4eb5d98259c3379be0a19d660b7605803c6db8d7f61fc3e3977303d43d12583c7bc8707d8929981125ba7c1e80002d10a5104001dcfc02c172f437a7dc4087f37c0b007b977301e89287a0000081694403a04c40003, 0x96f90172f437a504d2b767f6951ae87a0be0683107c8b47af219eea6239d3394b2c61f43d00037a17ac4a33a6a7bc938aaa9eb483e8002881b8d61349f839cc507c0000980114403a0b4098851019f80582e5e86f4fb881, 0xc13d61391700d62506006000018b8806000d3c1e0500da1e0370706d21957b87ac118799087a0000740100c100214a202d00a0f02806d0dc1c0349d6bb2e1d7be0816390b053110ef9c3379be6d39f805c0c05803c6db8d, 0x630bff03e2d6201940003c0a01b4370706d209023b360ca7581200010a5104001d05ad3c1e0500da1e0370776d39f80582e5e86f41600f1b6e34259a5818f912a35d0de1e8f00060480000182d10a510de941352048df824, 0xe419e660bd783ceb5e1b09931a5b10c858218c0650000081303c0a01b5b48780b41b838670cde6fb3ab870d2092f5e0f3ac19437de567979f213185ff82316b10048000011d60a19bf3804788d772f2afd23acf3165dd, 0x799c337e750a01b5b486e37c1c03b8781027dc2d024bf975dc80540decf08ee6008a800328690ec0197bc49c3c17c313450f916b266436721e87398000c000eac450f40004294410007416e7e0160b97a1bd0c678224869, 0xf01519e195224477305e123e67ac248bc985f9a2df60de000a200514a4d81e0001005104281d00488459bca1d8e9cad4844c00900014403a2141300205a2000635d05836f3f00f4a8e340582e7f703025af47c8694de941, 0xcef1ccd4a2413b1485e2bd26d9c3378789f6cf0ca9122f460f3048b23e1d80014410a00b7de6fce01508eb904422ccdc02b74e2c0bb1d60de3defb5e168b6132607000051042802027bedb4b90bf8884599b81619df3866f, 0x19e7d82a11d0de194328002882140101300dbec67b900799d5108b3370d3c3807698e1bc7a5f63961bc0008010a074a200300a00806013df6da5c85d7bf8d74033a72b46a9108b379461c1202b1605d8dc2ce5ae0257f010, 0xabf6413a70568845995a1605d8dc2ce5ae0257f6772820402f8628f66b62e4593d61c00000200c0f02806d0dc195c3e2fb0833f3ae6fce17af079d6bcacf2f3e42630bff0462d6201bc000050040181e675cdf9c37de29, 0x74e568d53ca30e092f29d267979f21318c101d9885d9c5abfc3e000100074010132882141680c00a884599b81e99dc5817eceae9c1595a2ecb396b8095fc040384130cd1ecd6a248b807c5e076000200a208503a04c0602d, 0xf06fac205a0de1f0eb2f798fade39dd9c118970f2274482c590f3004382b21311b056196900600000c4001d0040980994410a014378064422ccdc03c0a01b5b48782242c33b9950b41b832b87c5f6133866f37c33f3ab5d, 0xad140334ebf20d6edd8408776716b215ff07321050000015c85e56740900014410a2000181303a0980100c00ad74033a7056884580102ec5697a0b33706a9e52ce01261d6b8240799c337e750ca141c386d0dd8bdb48cf, 0xbaf7efa2be1c52bb1d382b4422c0081760425697a0b33709f17f2ce0125d16b9ebafa45d6054c0420004008503a04ca2005c5375dd382b4422ccad0b02ec6e1672d75e804111a2604361ac12d204200314b90200d2832800, 0x2a93300d25b0fb130a9132a78084001d58781f4003e43aca286906f0f800001885a12674aa0a2b48a6d2ddba0de0000288001976d78984cc775efdf457c38a4fb0122f414e2605f0c439c368000182144001303a014a202d, 0x10176d7883500d844c25fc6d2f6f31dd7bf7d15f0d38c20d0726865c99983149f67218e6f08b13acbdf0563bc3ec259082105836f3f08101ee340582e7f703025b765e83b9f21bd01a7ddce80a0da1f0d13977303d49048f, 0x1201f32187d2641103e80001817c313d61ce6083e8002eadd5f2376d2c8023386203c1129f1332a88803e00000a01836af7c3e0d6c23330420840000506a01b08df7048d14282f1c99611998210da0000600505a5100e885, 0x2ec568cf2f41666e17f2ce01247d6b8822d190c6d54c7f445c4ed7d042002548821e44cdfd0820012a4790a3979408d98820002140e803026200a234b8060b06de7e01ee340582ed3afee062f46c46f5c1b7fd1ce71dce7b, 0xb0810c36df7048d14218006d275abc823a718403680000a2140e8802880b4098356d2019ede115d81b4eb2f7c3ed3b1082187b766ef579c10d1458b217218c99d5db82408f21538c4ac470832f2801f5d3e7705688458010, 0x288200028855d8e9c52b822b49f02800000a03003611df62c9944098dba2c37143086000028067b78441ab69042d3421d54b08cc4458210000142182100d846ec9963ad7dc1205008600002806c22085a68357b6d02edc12, 0x818bb1623060dd8bd9d6294a08a4368657217f1a0e60cd61f544a821a56c2dd2630fa0004014403a01401aecc5eceb1486d7c802c32b90bf8d073055e564a84695b9b74548aa517a0c14c3e80000a00d4c287abc1b40001d, 0x8180b0078db71a12df23767f6206fdd84c5ece9edb31c20d0735f457c38a56269cc3f8219087d4d45392d81e8cb1903d2de26454a8f87a0000140e8802882140180c00d8442802c01e36dc6e7e01612c172f401ae7405376, 0xc981940000c10a5104001d0260140182100d845760436d35518306eb10b102802ccfc03d282290160ba062f437a1e80c98c564a36af07a0000140614403a0b442880087551b4806c220858306eb101433f00b05cbd0de9f7, 0x3a5104280500604c16b4d05803f3f00b1b6e34172f401a6f425c0c4a0bb044d5e564104c612925a2240000517874286d5e2c022400005674d2f26086000da5c464cde2ba1c787d00003002c096d2c1998e1065f8bd9d065, 0xbecd39a2df8064db47401619a2e65d816001b080b016000076fb34ebf0d157a09b065134dd3d78debc92658006400042944100074168030261433f00b05cbd0dec0c0588a407ac40c6781820895126308f8f483e22400080, 0x3d38c6e8160000b40e88000a00ca2085abca9d5e82c01e36dc6e7e01612c172f401ae76063e437a504d2832742b9aaea4c4293d48083200151ebe1b60640000e81310000d7a1bd40500da3bfb588a24dfc0b8146314511f, 0xc23025ed87a0cb9672c34e643887043070640001681d10a00c02880289026c40501b79f80582e1dc0b007b8d096bd006b9d014e12063e437a504d2b767f68a5282c45d8d1e0189040584044816abca9c1901226509e33a4b, 0x7f612d7a0ee37a035ce80a7081972c6590fa0599d3610d47a011dda3ac77716832bec25903c6002c000060050f401b08c097b61972c6590fa086c45fb6d2167987457c250043016bb38b4eb3040657d88a53802c00002806, 0xc8f919fa8b1c5b792fb34502c0000280c02c1b80361162d8a59d07a87aca0593b461cf8010bab7b6c7daf647c8cfd458e2dbc8c41a2e1f064000a201d10a0141680c1001e8108067b784604d880a00b06de7e01ee340582e, 0xc1e75a005f604210eaa30a30d3db980210000980280c02c01b08dec69b7aceb5f6c1f0006b02162d0f437629164ca0a1c0104200002c090cb6b010800018014036110421e80b31687a1b9d5e29164ca19d3b461c0c845b1d, 0x6da6ecf4c75a72868190000180980b006c2208636b610dd841a68d6bd783ceb304bee0c832b78b14be3108210000300281600d84410b61c20d36f59d66097df07c828db552c204d30cbe3108320000140b006c237b1a6deb, 0x1ee3425af401ae74053840439d0dea057f625962460268770f48f16dae842e54a09a0001681d018200a208500d84710af8bf352c280dbcfc02c170ee05803dc684b5e8035ce80a7080873a1bd40add9fda2912c1b03081c, 0xcc530461828cc672162d622134000852880744000c05a08403611ce98857c314bf352c2802c1b79f84b00f71a02c173fb5e86f5028328c0134f46250640001694403a21440006c238857c5f9a961406de7e0160b87702c, 0x9ed8b4a1b0e8037930fb100c2000028323ac0840336987a136fbe73c3ec1198b1498d76b05689686bfe01e2d0c20000280c04c00a1eb6904205803611b14cc6a7306a6f99026e0ac34c699062dc818218804d0000080b664, 0x658c270d043000015a6b2e117a2d98d54df62ca368550c20001300200a0840b006c220c830843aa9611b4b0a6634dc37664ce78bd9d39068992d96309c340c8000050180c8eb006c221877d8b206a59d944098dace9da301, 0x18050cde21ce51ca54cf2ce5bcb98fe47c8c2c6f95e467a0c800005018058195eb00d84421996bb304810b6904777a7b5fbe8af869c673ce81342680000a01b088160657ada6843aa961030b0ace79d03762f674e41a264b, 0xa00ca201d1002140361102c0cb07b4d5d952d822c40a00b06de7e4a08a50f80b05c12d7a1a5afc134000050640840361181ad78218000040140602102c01b08832bd6d3421dd932d04b9784ddf62c8b3c0d8dba1a7b3e0, 0xa6b4632e8730000141680c10a2003604387a0c80b3af3dd2803d3ea2989aa9a8860013665014c0f40000280c0870f40b032c1e01b089966d2d3410be0c64fd57eb1fce79d189306d10d318cdf4c80d119ee42bb2bfc36000, 0x2c0cb07e1132d0f717b691d83aca39b7442e350d8631024201740c096dd97a3e437a034fb9e0032e743fb977306300512b54c2183994d9b34ccf68730000141680c10a2000186c0870f5b483202d2803d1807d453135073, 0x8f87acd6c591120004001328800c4280200a0300361102c0cb07b4d67b7c9fda1f1b62c33b97e086da5891951666e07a1120120400415a4f808609d0e0f62f23e4334481e8000052880741681310a20006006086c4b3a673, 0x3ad9cccb43dce8d1321558c5acf6f93126081cdfda1f1b62ccdc0190125693e2fd0d98bc1087a0c42243d88a3d66be3e86c00004c018852882000602d2b45c90f8db1605d8599b85fd166311e41140000280c05a0400403d, 0xc905183600000a00ca2085026030eb006086c4b3a67387a0581960fc22659b4b4d68990aac62d67b7c9820737f687c598db3719dc581121e8654bf06c0be19a0986c0002000188502651001005086da40361102c0cb07b4d, 0x8aeebe5001b2f422c0014403a2004281300a00c21b6900d8440b032c1ed35762c40a00b06de7e01e94114a1f0160ba0604b5e8694ded7e0326315928dabc1e80000500d9d33984387a0581960fc22658eb04d048d1036642, 0xb401944100074428dbcfc02c170ee43e12c1600f5e8035ce80a7086f4f03fb0c61a49d0564405802b00000a200fd201a8f521b60560ac0000e885288200061b71d686c7622171a420172f401b03025be428e0c80b006, 0xc220581960f69acf6f934432d04821b695d80b06de7e0c620407a5043e02c173fb81812dbb2f41dcf90de80d3ee7800cb9d0fe111cbb9801598095b841162182b08f110db1052014cc218000807f6cf4478886d91c8dd088, 0x69acf6f919682410db488674f9dc15a21160040bb0a52b4654bf0b33709f1670092243d16bb6311722c9d99a9786a4dfce410c000098852882cd9ec1224246053a222b667e6741b41422c000050060741681310a51040006, 0x2aa830d652410c0003d006c2206412019000214a208003a04c02803086da40361102c0cb07b4d5d8cf6f90865881401667e01e9411480b05d0317a1bd0326315928dabc0640000510a04c0e82d10051001806c220581960f, 0xce79d18906cbb37780caf7c100581960fc22d370c3196d2fdc3d2ec05836f3f25043e02c173fb81812d7a0737c8694de94110c82911d872c645e7d0272aa1cc0001d00a214a2006c220581960f69abb2bf16022f3cec38bc, 0x3700248908d2fc3d20987b0cc0f63e0bc4490cc0c80005a2000e81300a214a23a70568845995a1605d8dc2ce5aebf8036114f99dca08a502c0cb07b4d18d155d79b62491da9820a11a0000181d1000b4a200510a10e1e806, 0x42da40cb31cb39621e81606583c0361132cd369c31f28198731403bb38b74531964d863053070cc000a20850260140601606583c0361132c10e1ee2f6d2d3739e746241b2ecdde0321cc046774422c0084c7432654760b3, 0xc220581960f69a084cb43d032d8411b06bb475826b12686776f937804998b16aff6330700c80000a03021c3d6d201b0881606583da6821032cc72c6590b2199f0d793f1d1716dfbb117dc1258a67b8870c30703200002843, 0x86066c255400d845b4b060dd8bd9d5d70f40581960f0c39d339b9068992d9c5e13ad31d0c88d09a0000802c71c01d0d80b6ea03df1bb005cbd006b9d4a094dcd0210420030a66e6adc0db4d546520840000501810db4806, 0x10006419006c2205b07843b08da6aa3060dd8bd9d061ce99cdc8344c96cb010dd7bf61eb31f457c38a5a6aec09a0b06de7e10287c0582e7f703025af47c8694de9413ee218d4a2389961c2f8622c719073e4304200006005, 0xbae1e810816cee884581952fc2ccdc1121e85600b000018014429441000741682100d84421819b08da6aa3060dd8bd9d01606583c30e74ce6e41a2660bf99f840e9b0160b97a1bd3ee800348160000140181d10a0b4a200c, 0x1005104281d0260180602d006015d382b4422ccad0b02ec6e1672d7012bf9e50ec5e8041eed408f6890d6d7d8e71702003357b3900c800604bf4df0160000180b00600004c4294400a033088436d2066aa58460c1bb17b3a, 0x3a015306750422c33b97e056d864154b2a0b20ac819032000060800265100280203a214030034422ccdc02b74e2c0bb2f42b4b396bbc81a0f2b3b97e6c32098b37e4d8a7b3866fcea982f6816a96b200ca65528f4010800, 0x137b412a7c0cb89713673ce83597b996048129a2642bce0cc2188b91667c9d19c4ae88a5e1c97e02b419800bb38b57f84300004c89195c999ac9119e9160cc0000c2882140281d4422cdb0c8206b0344181906400006002, 0xcea981eed4037c1c23dc734480cc0000c026074a208500c009108b31066e0890b0cee6547a17e6c20cc3f03c7bb9c337a6037c1d81980003a04ca200610a098028804422ccdc1121619dcca958b08e9c1595a2ecb396bb63, 0x10d864147c07a225120bc0c50cc1e800018008030216c39c337a6037c066f68760fcf740c800018015b0c82066c589f033000200a208503a04c01006018e9c15a2116656858176370b396b809020d8419b040a0bd73866f, 0xcee5f8a0ba72b4d86411952240ceeb8210320941e46d4f8ce9eee25c4d502c462f5ef61197824bbc1970830fc8579ca30435ff9217e83d0f704c3108a3d66be3e8190000b4a20850180157ea211666e0048b0cee5f8a0810, 0x10a5104001d05a7580ce7e0160b97a1bd3c018db0b120857dec5345c4183d7c0320000140301d2888cd66a505d8d752a585042000060066c20c9b48190f0164128190000304002d02621403144004015108b33703d0760b0, 0xbb37ee09745088f84a003200000c4288003a0b40280c00c5100c8638da0b010b126c32098b554cb19643eb3ac5f63b3f00b05cbd0de9e0084b35762501b687c259a546761da69d60497ddbc58a065883168796000c80000c, 0x10001a36b690320b128361904c597667e0160b97a1bd3c036d0f84b34afec31acd46761c191f7102cbe265885ea0c8000851000741680500c030a2361904c5a36819cfc02c172f437a78031d54cb19643eb3ac5f638195de, 0x61ecbf0854ebcf90821b3d094113305f75d9140ff4570ac0f40000c05a04c400850060140e9440320b007e7e01703236b6905cbd0de9e06c20c82c815318ac92848262cbb2c42c451a8a6af03300000c4280c00a074a202d, 0x941a0328d60589407704b01e035ce80a708dd81e82211e221b620a4034b8110000040741688528800c02826018201b0832c4abdc198240321a2413168da1646da1f7f6da440e7e0160b97a1bd3c018cfbc4cb081946b626, 0x1dc12c1600f01ae740538434abcd633d7374db2a408f3f51401e80004c0080281d05a03001885288202368191b687dfdb696c20c82c881cfc02c172f437a780319f7067132c2626c4abdc1230f904c5997e10a9d79f21043, 0x7b2db51509b110db2282010440000102603a0b40608528800c028808da0646da1f7f6da5b08320b22073f00b05cbd0de9e00c67dc19c4cb0808aef6255ee0903448262c1946b62661ecbf0854ebcf90821b3d094113302ec, 0xb120c80000c0060744294405a098010051000646de7e0160b87721f0960b007af401ae740538437a780d2bfb0c6d864146d62c941b48320d016712e263ee2057b833898092c232f61e197080d6a9d90af38430457781e82f, 0x60080301d2882140c8db1ae0b050822ce19bc1901643f9f80584b34a0b97a36190560c552100660000608010a00c0100503a51003022cdf9c00c8db43e0b33f00b096694172f46c32081aded0f0d75bf2540eee4966a33, 0x8ebd42380001800c400260040740308505a014a2022ce19bc19016cea2800ce7e0170306da1f096f90172f437a504161a56c3208508d70665a1692d407b3ddf53ecb13615029b4a9e0cc000052888dd1cd8507a00006080, 0x3a200a200601821402b619040c8238220320b007e7e017031b482e5e86f4f007802a63049bddcdee5f3839824a7dc318810ff9d46da1f01a12df20ee6ec530f6c9d1785542052109a000060060640880cb61904e99bf077, 0x40b4098802880180601d00a215b0c8206411c1101905803f3f00b818da4172f437a7803c01531824deee6f72f9c1cc1253ee18c4087f6099d46da1f096035ce80a7c83b9bb14c3da1364e8d42ab33c2680000600816813, 0xc0102d03a200a200600a214060136c3208190470440641600fcfc02e0636905cbd0de9e00f0054c60937bb9bdcbe70730494fb8631021fc0b304cea36d0f84b01ae74053e41dd35caaa6793a244bd0f292615800003, 0x3a200a20030040b40980600a214060470459c33783202cc133a8191b687f3f00b0960b00782e5e8035ce80a37a782063e41dc18db0c826d21e0fb815102e5dcc18c0fe49449bdd09b35c2b2672aa6f848c9d1e65ea49815, 0x1dcfeca136d2cc0bc17800100214a20030040180601d6c389b12bdd0459d737e7003236d0fe7e01612c1600f05cbd006b9d0146947740c9ae134a2c0b814acd4adb20ac000a208500408b37e700320b007b9773049426800]
private def c_0_8 : List Nat := [0x1dd0302b2672aa2a817c9d09a51605c0a566a568a86100000ca201d10a2006de7e0160b87721f0960b007af401ae740538434afec1789b2dadb0b29ba7ae0bc0001d10a510018801b687f3f00b0960b00782e5e8035ce9a5, 0x2c0646da1f0599f80584b34a0b97a3619046f91d2d60c22846bd830c2000018802880080300c00a2140eb6102bbef862c5e109ff82356c4d895eec820459bf381be5ac0c80b6750320b007e7e01636d0f82e5e8034259a5, 0x12d2741f04d07c000018800040300e80510a5101683304411c19361904b58ac85642cb5169168ce19bc0b019cfc02e060db43e12df202e5e86f4a082c34a0f6c2cf77d8fa833000018200428030045100e8060459c337832, 0x3b2f14d693f9e45ea4e84d28b02e052b352b4541f0000062001300200c0300e80510a51016813066088238326c32096b1590ac555eead4cea2800ce7e0160b97a1bd3c00b0078db43e0360604b7c83b831a1a36cfb1173ea, 0x96694172f46c32081f0aa4ce8402b5834660f800003100008a200500c0b44280c03a0cc3084706408b3ae6fce00641600fcfc02c6da1f05cbd00684b34b031f20ee6c32096b2d25a8565eee25c4c1590b1550cc8941f57c, 0x40180288503a08b3ae6fce00641600fcfc02c6da1f05cbd00684b34a3ba063610660f966ad0c4b8982b02f2ab2742694581702959a95a2a0cc0000c03a2000180200a214a200606608b3866f0640580c8db43e0b33f00b, 0x98168050182140e88028800801822cde0673f00b81836d0f82c0966940782e5e8035ce80a6ec0ccf68ee064c133a84037a7805e5211a933c269458159c205ab3bd62801405707c0a0005a0a527441f00001800c40144, 0x459d737e7005803d7a00d34a3ba4e84d28b02e052b352b4541400005a00c0e805288214400060180673f00b6ec0ccf6c0c1b687c25be4298070238320440b97a1bd3c018c160bc0814855a2a50510dd12a0d868f14b081c, 0x5cbd1b0c822b28cd1d2d6b060f80002d1005100601d00c21402819cfc02dbb0333da0c8172f437a7815f828178554205210500000100310a51040006018075b0acdc4d8940ce7e0160b9680db1aedda0621f096f901994c, 0x8196a146c0b8141582b000004030018802882140e8060339f805b7681836d0f84b7c80cca6022cea0b00782e5e8035b0bdd0cf4542b000018200428030040140314403a0a023822ce19bc1901603236d0f82ccfc02c259a5, 0x5cbd006b9d0146f4f01a51dd031b0c82a42a946a4cf09a51605c0a566184e8a9b544aaaa08a64a4070001d5a3c18400003004200a208503a0300e03e0339f805b760667b4193040459d46da1f0960b00782e5e8035ce80a, 0xa00c0aefb0389d53736190499d4c2a75416d82b00001800c02815df6d864105657aa6153aa0038b49722d9baa0700002d0045100601d0062004281c0339f805b760667b40aefb08e0c982022ceb9bf380db43e12c1600f, 0xb44001d018214018052881580aefb0389d5372166c320933819cfc02dbb0333da0b97a1bd3c0a02db1ca5554a89c1b00c7674b42d29d35991c8630000740280c05a054fa1f107c0a1b0ae05b2fe6a79e40c600006085, 0x6ec0ccf682e5e86f4f006338f4a8fd1fe39419acf08c5ccb902554f3ce18c0000305a2004281d018014a2015df60673f00b6ec0ccf681c4dc0b97a1bd3c09d4319c7a544e8e51b25441590b3619045a1692d49d55991c866, 0x7ba0a00ce7e016dda060db43e12df20332980577d8470459c33783202d9d41600f05cbd0069a51dc8e5e6a4bb06f385086193a68826828000200a20850060740280c05a0577d81c4ea9b9b0c824ce0fb136250500673f00b, 0x38858318155ac5a1692d437c16d0d1b647348a7b9d941af140a8002882140180c00ad86410635361580aefb0389d53715542c99c144ec74216d722d9b96054000021000140180c00c5104281d6c320831a9b0ac070aa83e, 0x61cc32ed0190000540100c00d9d737e700902c9494ef618502b5b0e626cf330816000031b081502a0000614410a0140e80205a20001c820320b06de7e43e02c1740c096dd97a3e434a6f4a09e00459c33783202c0cca61ed, 0x5e9c7cd280db01c85cea1a496f352af238caf5dfc9ed5c08b8262cc597900140006a3c5c1100000c05402f307bb805fab27c52f8000dfd812bdc0b6250020032c659654070000020180180a984cdf9d40b048164a48efcef, 0xe618957b8017bb805fab2718008b14be0ce19bf3a8a0c1ec7ce95f669cc86fc028c60ccc8ee31086d17205e469608800005006200429440040540600603ab1312af7bedc64438717b436f3f00f453c6d0f80b05cf4825b76, 0xc52f800b409674da5830e3280c48eb30e63f7b2fb34db1583efc3215ff7ff0004a05000003005004057983ddc02fd593e290450259d059c5f61197865bd9a2139e64698c66fa630c8030d9ee310860880000604c01401015, 0x96bd16321a34a035ecda073a8a8aace4098000a20800160b82380003a51002aec0660f0162544a016c2300002a016ebc0d88d6219d584bb60f8003e0c520880b0280640cc0003c08c0c80000600a0300af307bb805fab27, 0x619768240000060300a81d100014a2085066a6d4c2ec62d0341f36950ec1ae98e3588758233780983ac163fb0205682da7c43568026000006074a208000a21419b1607cbb14da9850f74cb00b301e86d2822143e02c2385b, 0x8e86c38e3066647421e3109a0000ab45c81791a584d0000180282602a0a3983ddc02fd593e29812ce82ce2fb08cbc32e881acd318cdf4c6190061b3dc6210c26000004030030153081333866fcea058240b252477e77b0e, 0x940000e8150040156b056baf7f4eb2f7af20fb3adeb02ccdb12ded2b215800005006a6d4c2c050f74c2b0000045104281503a098032d46bbcc1f00017bb805fab270518957b84ccea282f6e0f63eb116adf669cc86fc04d, 0x50e4f9625d30e2b9114a45abf5d92584a000134110220000140e84a5d8b49f06290440581100002a030028060adcc1f06297bb805fab2704405a04b3a6d2c18719403acc381931263f7b2fb34db1583efc3215ff7ff0004a, 0xc4b8798685bbb2d1729ef70b6001ab29070ac1782719d169fded723e11c6d62bd2e19c7f9085b0005100180502a0cf50835090f281629e10e566fee255ee1580000602a00c0e8052880d77d848066a6d4c3055c18957bdfd, 0x46d6252a0560000980108010a00c0a81d00a5133a8a0cdf9c024033536a60116fb1640d4254ef71e1542b0b34368850f80b08e12d7a1a50b77f543ac406e8a6e9d801189356ca3979b62c250000040180280cdf67597bdeb, 0xb33574a401a4b60fe1909f0cc0001300203a014a208010a101626751403ac163fb0568846795a37097870d990225343180000c511eeb7c0ac1f81605600000c4008503a018a20b301e86d10a1f01611c25af434a035cead0, 0x1611eaf881097031bb2f4434f90de80db327ddce94803496e9e2442a50c42a0000040980280303a5104001510a0cefe93e6d21e02d675cdf9c0e92c4ba6b90318b34368a510a1f01611eaf84b818dd97a21a496f90d2c5e, 0x8e12e062f434b6251ca54b077b44983a2b26303a8220000141301500400c0e94405a21440048094da43c05ac219d737e70066a6d4c65d0457f6fb28727c15b07866720151a291dcd5612f0ac4ba618c5980f4368a510a1f, 0x2c0b1166825ba99f8e12941445349fdad4b012800144006018240330a8bdf128227940b14f07e074088000052b37b41d0000040980181d100214a200600a1202a2f7c4ab34253690f016819e5d0442cc07a1b4668850f80b, 0x29257ecc4ec2aa1180000303a0980a80200a0cd4c29b0900897631681a0f82336950f74d6204ac4b8982caf7048c3c805ecd10cc46b33d6997d02a54e08790811000b08caef08540000140e94400c00c4283362c0f9765d3, 0xb036c51860ac0000ab69bd8cc72c659038c1f0d04a0000540282469ba219eb4c0a986afa196086c3f2104800007440006006510028856ba1318b03e5d8e856682505836f3f25046687c05d61097031bb2947c828809160, 0x9d855431800c4abdc240480000141300c02b7dc1204c62c0fafdc0d6d21206b063be41582d5f9c4189a9bf45aa9769f0b4363f00f048430900000282681ada4250560b583b1001ca6e18c0000581ac3c80658cb2c1c2d000, 0x56884580102ec56968af41666e17f2ce012b5ea686600000c0e88000a214a20226ba1318b03e50ea61760631d60b1fd8102b41b53e20ab3018c0000303a51002885044d742631607ca1d4da985d8e852806d352828afd98, 0x98c581f28781ada54da985d8e84233dd090c1871b120c6582858bc2aa1a5a6dec0682586de7e43e11dfd84e0360d00001d10a00ca235d74383c330dbcfc87c23bfb0ae1380d86900001842880026074a202d006014063a7, 0xab73d43180003a2000188500a51016e7e0170306da1f096f901135d0697b416229588e854da870da858da2b4ab73942300003a014a20226babb02631607c0d0282c40589411486d0680000300c00a0540e8850065101135d, 0x2ba9567a97a9f883834d5e51302d42515b64554230000062001681d04c008428052880541a675140119f00226ba0a1be0c0092c7f3f0475e86f405c0c1b687c25be42820b0d2a1636818c3480010a200a202dbda8a552ab4, 0x7bb83d4da9dc021a40002600c008a201d1000b40a80c00601442834cea089aeb7c7bb83ef6ac4140e84160dbcfc03d14a1f01611c25c0c5e8f90d29bd01a505ce80a08cf80600280938971331f5ef842fb29a69cbcafc3d7, 0x3a2140a9440260d01135d6f811815af474e8845995a1605d8dc2ce5aef20348d0bdaf29448094bc04162675140868db0ac43a124369a913b2c43600003a09801034cea2801135d7c03001431f0921240000600400c1a675, 0x371aa1670091c2868db0ac5af7b1e40491a0a62b50c613b2c4088002882000981d0060144282d044d741a5ed588df1d084674e0ad108b00205d8ad2f41666e12f2ce5aef203486c399aa0aad5ba434ec2300004c00801880, 0x15c1b4784b19240483680005a0324ebea2992d03680003a0081a66fce0089aeba181702830ab30d800013002100214a201d00a00c0a81308c1001a0226badf2f6e75140e85e50eb05804544bfb0100ad108b00205d8ad2f4, 0x7c87100686c344a25cbb9824a1b4374e52f54564e8bf0da0000280302aa6020849bd81b80000200c0140188010a5100e81301804407a1b16688405a1f08ebd00684b34b031f20ee6ec11820034044d75be3ddceae850d1b6, 0x699d41135d6f8f7707ded7421b4a425e70c02cad047443031fd8570d87114486ea161b00000200a200a208503a00c0600608c1001a675044d75be3ddc1f7b737e707420445980f4368a510a1f01611dfd84b0af0317a0ee, 0x6badf03629b0920a312af7bec1a73a8a07c0a71f2046080f7707ded5899c1d0a216c087c1667e7f6421149a508e51d7a2f237a035eb94173a9592abd984e170bd0e89f838050c9d0500000e8060040144294410000c23040, 0xaef914500d73a02ad41490353944f20b82cf1472011000074010150237f57bdd70699bf380226ba0e8df62502c0580001d288200428226ba0d2f6828166e1808a5e0220000282600400ca201d100214168150180181a022, 0x73a0280b4d7299274cb8cb1b20580014410a01408bca43699d3adbc02c0000102602a0140194403a20042813044e85ae834cea282f6811bfa006a5a985377ac0b29e7941845980f4362f0aaa2143e02c23ab4097031bb2f4, 0x2a04ca61ed4c22907910d0e80782901e0005100e8064420b0508d7ac20880000602a00ca201d1002140980c00a045a6984674c5b17b0cbb4c3b30d6b62af285980f4368850f80b08e12e063765e83b9f218c1a4034948fd, 0x5aac8c233a62d8bd865da61d8fb309ddad70372ce58b08da57631570ce540595a08e886063756ec3454baf41dc0b0353e43b0e5dcc00d4a0504f4113240e740502203d6c8aaa67a2a5e8c048d9543c86e9073de0780000c, 0x3080659d2ec62ac5a06e2f6d361186023bb4070eb30ebe58f9a681603c86cb90c45e8b44043a74422c0081766a46e17f2ce0123f56bd864486b5165508dc7ac2f86284442451c830440000180603a2000288501805409944, 0x10a074008336ba08ef6a89cea281f07300338098fe255ef7d9eee01c1ec8593ac4cdf8a50da5e31a1c717e40b08cf0116420500000ab4569c10efc022000064110230320001904c046000a200610a2000e82d02a01406013, 0x479d4503e0e600670131fc4abdefb3ddc1e0cdaededcdee8713001050e19ca80b2b411d10c0c6ea3457a0ee5e40b1f21a53b0e5dcc00d7ae5751494124a3f9cea5543d3d4bd4fc93a838aacd705000003026004054a2003, 0x20cc11e027bb895d0b5dcdf9d4505ed63ebdf07df6050f285980f4368a510a1f01611c25c0c5e8bc8d2be4817028de80d7ae57559867282e752aa1e9ea5ea7e51541c556d90010000181300203a200a202d02a03002885, 0xc4c19c145b242c55533d152f4fa817d9a27e136793ec0500000e8802880304280500603d0d8b344202d0f8475e803425c0c7c8dd8a61eda2a2f0aa840b31484df828000018010260065100e88005a0540600510a067983e0, 0x380000102602a015a64c106ada40e331bd80058b02f65f8bc1780000abc5a0b90cc0cf0178000062000e80600a0301681110a511e50b344286c05c0c81502d59b4c43e12c078475e8035ce80a7c80040caf55888a5eee25, 0x5238838f3d2e36f6b8cc4666794d9e65451e0a2c4ae65bd7541400028804525a44ae00a00008010a00c0102600a074a2006699305e50b343e86c05a2109669423af4002064140356d20719882fbda4f9ae8774a8b3519d89, 0x164c15da4ef686e3c2d81c0002144000204c0180e94400603002815022072eb819bfabdf12b0d7948cd66a90002e15a61d6bd73050d80b1668850f84b01e11d7a00d73b030c640b34ae7a77e2fd32b591d61eb07581a7097, 0xe8af8519af56d2d341400fd3ad89c1b7fd1ce71dce7b43e12df20475e86f4a080d34afeef5dd9121049a287cc806bf219ef6433de8c18005e002f4e0d5ee0a00002600405403001032d326081cbaf7f57be2561a0a2ed5df, 0x6ecce81bd8465f9632caa405e7587548ec1ed14116421a4144148381b358429a821f80880001d00604c03015004014428802880b40880c7942cd10a1b017032050010399be06819d10c581f03765f96605e5854976ac25fb, 0x34ba39ce3b9cf7a5b6087c3de4dcef1af0893dc311837ac0500030d696e433034a05e0000e8060040300a885100014a20110060040e66f62c0fafdf457c2f2919af559a0674434d0501592840d5d82cd10a1b0170320540b, 0x794c91bdb53576885f89b85e8331ff8170000bf17b056d2e2378b8f720d2b25ae8cb175efde23e8af86c2014cc0bd6097307f6e9c0c0451d83aca3881d3ae505b0646c4761cbb98706421bac0c7c805c66b502ea86dbfa33, 0x7217ed7aef169588dc7e4bcc1d15743e1cb00500b85801c01c2f00b436995e53246f79dd108b02ec3bccf1b87e20c004922224b3441168c86538be5237f4790f38f298a03800017820271ee0eb71805c000070bc5690d972, 0x4c205c0a00005a2000e80c00c00c4294479486c058b344287c25c0c7c811d7a1bd28203cc640a816694008190ceb37a2a333844fdf0cfc0628e5f658309a05c0001569ad52f08ea66783c0a00005f8bd82b69825cc2ebb88, 0xad8818b03ebf7035b4b4d7942cd0d8471dc87c05a2109603d7a00d73a029c21bd818631f23767f6bd410f451acf84115fc7200382d64caa9610421f92004481c8d2c0e050eb28a1637af1db216121bc0917a2925f296512, 0x294dc2cddaaa8bd410f456837e46b3e1686c7e018430f38240a00002a008028010399bd8b03e033a201405681b8800a6250b216997b9006ece80a000006074a20850040541300600a04c168800220300c81cd1000737828, 0x308e91c83aac4d740c00000c0440e8032880500ba33054a5166801ac0a382683aac49500c00003a00c0314400aa5166aec564094162334a15840b8000040140a8060180980081979407337828d10c5a0685669a0f9b4dfb, 0x2c05229103b2480700001d0060540980c03206312af7bfa05162289abd5aa720e12f528c0e0000065104000610a07408814002b354a0170303ac163fb0fc5681d26c4cab5acd01800000c0314403a0500ba9459a0051982a, 0x318957bdfd27da843b81f000018a200210004c0602d0060744281500a061eee75c1e06712af7bfa3ac163fb0119dc15a21160040bb260a80568a0af4370bf9670095aef21b1c7b1a0890d6c5c178af40e5ed03ed74d5012, 0xc0b40101d10000c4294402a0300281f0382cd0fa1b0168842580f08ebd006b9d0140640c625028689cbe267303fb37925818f90ec14134a3b9bb6755ef7f5eea1636935c3194c0812741100002a5104281c16688400819, 0xbdaa240e22958803c59a21344e5f133981fd9bc92a1b01687c25c0c7c8760a08475e8034d28eecea281eeb690f012a9b822050af42082a2aa1003182f0000b40649d2f4faa19c230be0a8000050195782049d9c85e814000, 0x7303fb37925818f90ec14134a3b9bb6757ba0041849d2980aa6ba16002000028030180564e97a57a0a820cf305400001805023bed53aa0196640cbd170600000302d1000080e94404c00c4280502a0640c6255ef7f40a01f, 0x970317a0ee72ee61f200d24a3f80fded5888a54482fdf62c8008280448f42a8d39de0040000605a0080e8800060540600510a5101781c03206312af7bfa07ef6a2916687d0d80b44212c078475e8035ce80a028689cbe26, 0x900040001500a074a20030020400a2b25d80640c6255ef7f416068090b1114a89abc070000052880412802c0200000300204c200428052880540181d03206312af7bfb899ee814cdf9d45001c16603d0da2143e02c239a2, 0xa427ea344bc3622a243023000008080100000080e8055d80880001c0040501f01f0000080281462c070000186d2064000020280160681800000811814000004016700040000a80300a0640a018c4abdefe8015640709b050, 0x288214060060300540101000607c110051000b40cb5f0a00941e04860c38ceb02441376ab588e4422ccdc02b74e2c0bb2f42b4b396bbc81a09f052c1db157a8eeb63aa8d48c233a012bf80455e174a2cdfbd17465712fb80, 0x182000e94400607c0981800401442815002884599b8056e9c581765e8569672d77903401283c0a01218327c14b076c55ea6c638deee772822e9459bf712e8ef611980a5712fb4d7532c3078bc076ae68e0280000040981d, 0x12c1968ad7624020d4a0a13a892c334dbd94c0d192a2492fc0400000a0184001303a5104281f020054110024422ccdc02b74e2c0bb2f42b4b396bbc81a00941e050090f74528080465801456a0ccd340400005a08803019, 0x37a0ac0002803abd01500004a11c140000105104281dcfc0940000928800d0f823000020428db0120001681900c0740c08503e510060220200080a81300a201d3e770568845817604a0f02815a5e82ccdc1417ba1213e2ce, 0x4a2144002f04669405000014025c20090000a00e8091dc0240000d0460280500001a0c1ce80d00008c0400b0960c00002a10a08c058800100940780d01a0001794410a03c078000105101602f0000944014401602c0002a, 0xa00c08822afc82813a6744c8a59d27506837e971683647e8e5564a8eb981380000421402825100510018116749d6971b23944ea750340000ac168302820cc00031060f901800001602012b76064000058088180c400030, 0x760001401d01a0181781f006088083dd5a08d94156107400001802020088150150145101781f37ed36bf22904e6101a8350000540c031004d37446bdb0815331a8a02e0d40002f0140400f82a02a0084281c04a2000a144, 0xbf60e80000303e0940101437e0d41d60f0760f0c201e04e0581a8000100601301c2880bc0f8190200881501501405001068c4a164246261acbdc32a296637d999d7ebb01681e00003a5100302f03e00c1101059a8cd41561, 0x10a0bc0314407407402d5e4526a505226b3057caaa6704eb37a2a337c3584391c27421367c94ca4790cf7834b06610138000040f9a6827308100138000040202406808000003025004051eee0f0786100f02702c0f80001f, 0xb068e51303d9eae840b80002a064130554e6c0c1a80003a0e80600500400c0801503e020428800640940881ce8af840b960588ce9488510523f00b800046fec1a00006a09c138000140a81682b0280301803202000c1101f, 0x3e0080283110a200190250220719d160588348148fc06a0000e80c0740bc03010004060118091000201a02d0380ac1514403e0501101506602813960580b37a2a337c35840bb8830803b78d87c98d36aa5841087e41a839, 0x67438eed04e61d8f81a9a99c82f0aa8cb32e4f44a03f0a23601024b62406e7a89602e0001182800c07c0c80c0380140e82f0280940c008004054c233a60d7698763e58838ceb024ad61381a82003cc482134dbd80d40001d, 0xc0c80c03e08c1401d05e050128180100080a82758805c1d84060c38c271bf0400798904269b7b00d8000320a01180c0280144282203802c0801f0600340480203a0bca20180680541980a01009cb02c402e100c2306, 0x81605c00001006014012b201a0000e80303e0640c0060180081880110a200190250500700882a00a0500683302a040050275885800b9bf076100c230667438eed1d6ad6c381263e036058695f4052b186cbd91968aa79801, 0x10a20019025022070c233a60d7698763ecb1965521dd008a9c038380520100005e14a4c5590071b687c8440c8170281b02c4360b82e9bd54e078f0007000ceaedb28b091189882c5649402781e00003418c0a03600006831, 0x5e018a22330400000b0040800780001d2880bc0f80602008815015014008022f55888a5eed7e69a0f3078160000080681403a5101781f02008815015014058022c44535f80200000605c0d818032054060050025100100d, 0x7421369c64c9eb552c20843f28e41cd8300c000133e104c0000f03a019d1413000050098108d60420000f02f0040841080004e009a68280000800e82a00802808022b0e09c0000100a00d5e8240000780e80659a0740001e, 0x10a058178800680701302b05a0201cc4c0c406a3215f0d66bc26d830080000601600a0080080306007c1102403c0180c82102a0cc0c023012050a20800100d01681c04c0ac0e804054028101a90246fced8070c153efe00e, 0x800003818cb001c000070319640700001209c013410180000480b00209d5480a00001c0adda012000020020420703280700006004023056026aa5841087e4020040000800502a0080740a1440480c80f80604407818010, 0x38034050d90080000080c82400400001046024040900040000800200851009007002014030380020000701703601d520070000300a01f06e0480000a0380440600604a0c80b08010a034130040520400000e00e0600207d, 0x1001018200128040160980403406200c0b02b0120703e00100000c09e7b00600001bb900600001b9c00600002803d1c00c00005288dfc0280000ae0c0280000ad880280001fa74028000080532180400004006011]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5 ++ c_0_6 ++ c_0_7 ++ c_0_8
set_option maxRecDepth 400000 in
private theorem chk_0 : checkSymLeaf 946323 1624864 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 3227 99 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1624864 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
