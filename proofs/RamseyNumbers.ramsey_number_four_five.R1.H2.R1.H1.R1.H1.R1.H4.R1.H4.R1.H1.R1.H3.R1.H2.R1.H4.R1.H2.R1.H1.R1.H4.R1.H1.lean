import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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



private def autsM_s : List (List Nat) := [[0,1,2,3,4,5,6,7],[0,2,1,4,3,6,5,7],[1,0,3,2,5,4,7,6],[1,3,0,5,2,7,4,6],[2,0,4,1,6,3,7,5],[2,4,0,6,1,7,3,5],[3,1,5,0,7,2,6,4],[3,5,1,7,0,6,2,4],[4,2,6,0,7,1,5,3],[4,6,2,7,0,5,1,3],[5,3,7,1,6,0,4,2],[5,7,3,6,1,4,0,2],[6,4,7,2,5,0,3,1],[6,7,4,5,2,3,0,1],[7,5,6,3,4,1,2,0],[7,6,5,4,3,2,1,0]]
private def autsA_s : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, false), (31, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1755936) = true := by decide
private def sub_pt_0 : List Nat := [0x5e04b0003e04b0007904b0005d04b, 0x3e24b0007614b0005e14b0007604b, 0x4b0630001b0630007624b0005e24b, 0x780630005c0630003c06300063063, 0x1001b18b000661630006316300033163, 0x1001738b0c01b28b1801718b1002d18b, 0x51671000496710005d471000494710, 0x49a710005d871000498710005d6710, 0x5dc7100051c7100049c710005da710, 0x5a4710005e07100051e7100049e710, 0x4d48100049481000354810005e6710, 0x4d881000498810004d681000496810, 0x4dc8100049c810004da8100049a810, 0x5e681000526810004de8100049e810, 0x516910003969100051491000354910, 0x51c9100051a91000518910003d8910, 0x5e691000526910005209100051e910, 0x5daa100051aa10004daa100049aa10, 0x526a10005dea100051ea100049ea10, 0x51cb10004dcb100049cb10005e6a10, 0x520b10004e0b10004a0b10005dcb10, 0x4dec100049ec10005e6b1000526b10, 0x5e0c10004a0c10005dec100051ec10, 0x51cd100049cd10005e6c1000526c10, 0x5e6d1000526d1000520d10005dcd10, 0x5e6e1000526e100051ee100049ee10, 0x5e701000527010005e6f1000526f10, 0x49461800454618005eb31000569310, 0x556618004966180045661800554618, 0x45a618005586180049861800458618, 0x49c6180045c6180055a6180049a618, 0x55e6180049e6180045e6180055c618, 0x566618005e2618004a061800460618, 0x49481800454818005aa61800568618, 0x496818004568180039681800554818, 0x49a8180045a8180049881800458818, 0x49e8180045e8180049c8180045c818, 0x566818005a4818005e281800460818, 0x556918004569180055491800454918, 0x55a9180045a9180055891800458918, 0x55e9180045e9180055c9180045c918, 0x566918005a4918005e291800460918, 0x49aa180045aa18005aa91800568918, 0x49ea180045ea180055aa18004daa18, 0x49cb180045cb1800566a180055ea18, 0x4a0b1800460b180055cb18004dcb18, 0x49ec180045ec1800566b1800560b18, 0x4e0c18004a0c1800460c180055ec18, 0x49cd180045cd1800566c1800560c18, 0x566e1800566d18004a0d180055cd18, 0x456520005945200051452000454520, 0x598520004585200059652000516520, 0x45c5200059a5200051a5200045a520, 0x51e5200045e5200059c5200051c520, 0x5a052000520520004605200059e520, 0x5aa5200056852000526520005e2520, 0x59472000514720003d472000354720, 0x518720003d87200059672000516720, 0x51c7200059a7200051a72000598720, 0x5a4720005a07200059e7200059c720, 0x5949200051492000454920005ec720, 0x458920005969200051692000456920, 0x51a9200045a9200059892000518920, 0x59c9200051c9200045c9200059a920, 0x4609200059e9200051e9200045e920, 0x45aa20005aa92000566920005e2920, 0x51ea200045ea200059aa200051aa20, 0x59cb200051cb200045cb200059ea20, 0x45ec20005a0b2000520b2000460b20, 0x520c2000460c200059ec200051ec20, 0x5eb3200051cd200045cd20005a0c20, 0x456628005146280049462800454628, 0x498628004586280051662800496628, 0x45c6280051a6280049a6280045a628, 0x49e6280045e6280051c6280049c628, 0x5e2628004a0628004606280051e628, 0x494828004548280056862800526628, 0x4d68280049682800456828004d4828, 0x4da8280049a8280045a82800458828, 0x45e828004dc8280049c8280045c828, 0x4e0828004a082800460828004de828, 0x56882800566828005a4828005e2828, 0x51aa28004daa280049aa280045aa28, 0x51ea280049ea280045ea280059aa28, 0x45cb2800526a28005a4a280059ea28, 0x59cb280051cb28004dcb280049cb28, 0x520b28004e0b28004a0b2800460b28, 0x49ec280045ec2800526b28005a4b28, 0x4a0c2800460c280059ec28004dec28, 0x5a4c28005a0c2800520c28004e0c28, 0x59cd280049cd280045cd2800526c28, 0x5a4e2800526d28005a4d28004a0d28, 0x5a502800526f28005a4f2800526e28, 0x494730003d47300056932800527028, 0x5d67300051673000496730005d4730, 0x51a7300049a730005d873000498730, 0x5dc7300051c7300049c730005da730, 0x5e073000520730004a07300049e730, 0x51aa300049aa30005ec730005a4730, 0x49ea300045ea30005daa300055aa30, 0x568a30005e2a30005dea300051ea30, 0x55cb300049cb300045cb30005eaa30, 0x568b30005e2b3000560b3000520b30, 0x55ec300051ec300049ec30005eab30, 0x5e2c30005e0c30004a0c30005dec30, 0x49cd300045cd30005eac3000568c30, 0x5e2d3000520d30004a0d300051cd30, 0x51ee300045ee30005ead3000568d30, 0x5eae3000568e30005e2e300055ee30, 0x569030005eaf3000568f30005e2f30, 0x51aa380049aa38005eb33000569330, 0x5dea380059ea380049ea38005daa38, 0x51cb380049cb38005eca38005a4a38, 0x5e0b38004a0b38005dcb380059cb38, 0x51ec380049ec38005ecb38005a4b38, 0x5e0c38004a0c38005dec380059ec38, 0x5dcd380049cd38005ecc38005a4c38, 0x5ecd38005a4d38005e0d38004a0d38, 0x5ecf38005a4f38005ece38005a4e38, 0x49aa400045aa40005ed538005a5038, 0x4dea400049ea400045ea40004daa40, 0x460b40004dcb400049cb400045cb40, 0x49ec400045ec4000566b40004e0b40, 0x4e0c40004a0c4000460c40004dec40, 0x4a0d400049cd400045cd4000566c40, 0x5ed54000566f4000566e4000566d40, 0x59aa480055aa480051aa480045aa48, 0x568a480059ea480051ea480045ea48, 0x55cb480051cb480045cb48005aaa48, 0x560b4800520b4800460b480059cb48, 0x45ec48005aab4800568b48005a0b48, 0x460c480059ec480055ec480051ec48, 0x5aac4800568c48005a0c4800560c48, 0x59cd480055cd480051cd480045cd48, 0x568e48005aad4800568d4800460d48, 0x5ab04800569048005aaf48005aae48, 0x526d50005a4d50005e2d50005ed548, 0x5aad5000568d50005e6d5000566d50, 0x5a4f50005e2f50005ecd50005ead50, 0x568f50005e6f5000566f5000526f50, 0x569350005ecf50005eaf50005aaf50, 0x5a4e58005e2e58005ed550005eb350, 0x568e58005e6e5800566e5800526e58, 0x5e3058005ece58005eae58005aae58, 0x5e70580056705800527058005a5058, 0x5ed058005eb058005ab05800569058, 0x5e2f60005ed558005eb35800569358, 0x5e6f6000566f6000526f60005a4f60, 0x5ecf60005eaf60005aaf6000568f60, 0x56706000527060005a5060005e3060, 0x5eb060005ab06000569060005e7060, 0x5ed560005eb36000569360005ed060, 0x566e6800526e68005a4e68005e2e68, 0x5eae68005aae6800568e68005e6e68, 0x527068005a5068005e3068005ece68, 0x5eb06800569068005e706800567068, 0x5ed568005eb36800569368005ed068, 0x566f7000526f70005a4f70005e2f70, 0x5eaf70005aaf7000568f70005e6f70, 0x5ed570005eb37000569370005ecf70, 0x569380005ed578005eb37800569378, 0xb1062010a906201005ed580005eb380, 0xa9882010b9462010b1462010a946201, 0xb5222010aca22010a4a22010b188201, 0xb9ca3010a9ca301099ca3010bc88301, 0x920c4010bd243010bd0a3010bc8a301, 0xbc8c40109c8c4010ba0c40109a0c401, 0xbd244010b5104010b4d040109c90401, 0xa2506010bd125010aa4e50109a4e501, 0xac906010ba506010b2506010aa50601, 0xbd126010b4d26010b5106010b4d0601, 0xb4e27010aa5070109a507010bd24601, 0x5a883110bd249010bd248010bd12801, 0x6ac8311062c83110728831106288311, 0x7b483110730831106b0831107ac8311, 0x828a3110728a3110628a31105a8a311, 0x6b0a31107aca31106aca311062ca311, 0x62d43110838a31107b4a3110730a311, 0xb3943110b314311073143110b2d4311, 0xb35631107b563110b31631106b16311, 0xb3da3110b3983110b3583110b3d6311, 0x62cc4110728c4110628c41105a8c411, 0x7b4c4110730c41106b0c41106acc411, 0xac144110ab944110ab144110aad4411, 0xabd64110ab564110ab1641106b16411, 0xac1c4110abda4110ab984110ab58411, 0xab14511073145110aad4511062d4511, 0x6b165110ac145110ab9451108394511, 0xabd65110ab5651107b565110ab16511, 0xac1c5110abda5110ab985110ab58511, 0xb314611073146110b2d4611062d4611, 0x6b166110b4146110b39461108394611, 0xb3d66110b35661107b566110b316611, 0xb41c6110b3da6110b3986110b358611, 0x73144190bad441909ad4419062d4419, 0x9b94419083944190bb1441909b14419, 0x6b164190bc1441909c144190bb94419, 0xbb5641907b564190bb1641909b16419, 0xbb5841909b584190bbd641909bd6419, 0xbc1c4190bbda4190bb9841909b98419, 0x728e5190628e51905a8e5190bc1e419, 0x7ace51906ace519062ce5190828e519, 0x62d45190838e5190730e51906b0e519, 0xbb945190bb14519073145190bad4519, 0x7b565190bb1651906b165190bc14519, 0xbb985190bb585190bbd65190bb56519, 0x62d47190bc1e5190bc1c5190bbda519, 0x9b14719073147190a2d471909ad4719, 0xa39471909b94719083947190a314719, 0x9b567190a31671909b1671906b16719, 0x9b587190a3d671909bd67190a356719, 0x629062105a9062109b987190a358719, 0x6ad0621062d06210829062107290621, 0x7b506210731062106b1062107ad0621, 0x9b146210731462109ad4621062d4621, 0x6b1662109c1462109b9462108394621, 0x9bd662109b5662107b5662109b16621, 0x62d482109bda62109b9862109b58621, 0xbb14821073148210bad48210aad4821, 0xbc148210ac148210bb9482108394821, 0xbb5682107b568210bb1682106b16821, 0xbbda8210bb988210bb588210bbd6821, 0x72927290629272905a927290bc1c821, 0x7ad272906ad2729062d272908292729, 0xaad4729062d47290731272906b12729, 0xab94729083947290ab1472907314729, 0x7b567290ab1672906b167290ac14729, 0xab987290ab587290abd67290ab56729, 0xbad4929062d49290ac1e7290abda729, 0xbb94929083949290bb1492907314929, 0x7b569290bb1692906b169290bc14929, 0xbb989290bb589290bbd69290bb56929, 0x5a928310bc1e9290bc1c9290bbda929, 0x62d2831082928310729283106292831, 0x731283106b1283107ad283106ad2831, 0xb2d4831062d4831083d283107b52831, 0xb394831083948310b31483107314831, 0x7b568310b31683106b168310b414831, 0xb3988310b3588310b3d68310b356831, 0x731493109ad4931062d49310b41c831, 0x9c1493109b949310839493109b14931, 0x9b5693107b5693109b1693106b16931, 0x9bda93109b9893109b5893109bd6931, 0x72928390629283905a9283909c1c931, 0x6b1283907ad283906ad2839062d2839, 0xaad48390a2d4839062d483907312839, 0x83948390ab148390a31483907314839, 0x6b168390a4148390ab948390a394839, 0xa35683907b568390ab168390a316839, 0xa3988390a3588390a3d68390ab56839, 0x9b149390731493909ad49390ab98839, 0x9b1693906b1693909c1493909b94939, 0x9b9893909b5893909bd693909b56939, 0xbb949410bb14941073149410bad4941, 0xbb569410bb1694106b169410bc14941, 0xbbda9410bb989410bb589410bbd6941, 0x41082000390820bc1e9410bc1c941, 0x61082000590820005108200049082, 0x5b882000538820004b88200069082, 0x5c082000540820004c08200063882, 0x6d08200065082000648820006c082, 0x521020004a102000421020003a102, 0x4b9020006a102000621020005a102, 0x541020004c1020005b90200053902, 0x65102000649020006c1020005c102, 0x4b202000432020003b2020006d102, 0x6b202000632020005b20200053202, 0x63a020005ba0200053a020004ba02, 0x6c2020005c202000542020004c202, 0x4bb020006d2020006520200064a02, 0x543020004c3020005bb0200053b02, 0x6530200064b020006c3020005c302, 0x5c382000543820004c3820006d302, 0x4190a0006d4020006538200064b82, 0x6190a0005990a0005190a0004990a, 0x5c10a0005410a0004c10a0006990a, 0x6d10a0006510a0006490a0006c10a, 0x5a98a0005298a0004a98a0004298a, 0x5398a0004b98a0006a98a0006298a, 0x5c18a0004c18a0006398a0005b98a, 0x6d18a0006518a0006498a0006c18a, 0x4c28a00063a8a0005ba8a0004ba8a, 0x64a8a0006c28a0005c28a0005428a, 0x5438a0004c38a0006d28a0006528a, 0x6d40a0006538a00064b8a0005c38a, 0x639920005b992000539920004b992, 0x6c1920005c192000541920004c192, 0x4ba120006d1920006519200064992, 0x4c21200063a120005ba1200053a12, 0x64a120006c2120005c21200054212, 0x543920004c3920006d21200065212, 0x6d4120006539200064b920005c392, 0x4c29a0005ba9a00053a9a0004ba9a, 0x6529a00064a9a0006c29a0005c29a, 0x5c39a0005439a0004c39a0006d29a, 0x4c3220006d41a0006539a00064b9a, 0x64b220006c3220005c32200054322, 0x543a20004c3a20006d32200065322, 0x6d422000653a200064ba20005c3a2, 0x6c32a00063b2a0005bb2a0004bb2a, 0x543aa0004c3aa0006d32a0006532a, 0x6d42a000653aa00064baa0005c3aa, 0x64bb20005c3b2000543b20004c3b2, 0xc000000040006d432000653b2, 0x67c000006740000003400000024, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xab400000a6c00000a5c00000a54, 0xaec00000adc00000ac400000abc, 0x10140000100400000ffc00000ff4, 0x10340000102c000010240000101c, 0x105c000010540000104c00001044, 0x10840000107c0000107400001064, 0xfd0000031e000000ee0000015d]
private def sub_c_0_0 : List Nat := [0x130e604c298000272cbf981306600009cb2fe604c0000a3a61cd451c001474bf98734d4700098939a61cc300139e72cc498800272cbf97e00147ce551d3494700051d39668a8f00139e734d051c002734e851ca3c3686d, 0x9ca29841883001301474e5106259538830001b660ccd98400260cbf51f33260800983301474cb98200260ce69cf32a6080051d30260cc998200260ce59873226080051f2fe60cc798200261ce598331a608009cf39a62cc1, 0xdb30a60cce5600026114514c628c48f01e2a71458002613a03706e000514531de3bc000a286d9840a01400005339d581450004c2740a60520a40008312ca2c980001062594a0a6001301474c397e4c0a28dd5342580028f, 0x52425c0aa9728c0001429512e519450970000a2614bf51e514534e82601b81498a312a7082aa7070ab95828b510ab4430a8518a4883131537304002902613a04b043088a8d5800005139948290000ac04b08399ea554a800, 0x2e000534c228aa3e5f9309d00a4ef06e31262956a8b5384155383855cac0a32a255e4c8fc28c53c4708e00005130a5fa8f28a29a741300dc0a6604e5106628c4a9c20aa9c1c2ae560a6145a8855b30543a8920c5d94f29b, 0x55cac00ba8b51062556976264a494610653ca64fc015550a5c4b8150012fd47a9a54e414828003bc0a5512af02ea855714702e000534c228a778984e80dca5661cbf55ea888e189314ab545844560a9c991483f0a314f817, 0x984514418f010c218004c397ea446e8f152821800015050a340b800984298a28282613a0ef06e052624c528b55aa200b905070ab9580155262185428c52441898a9902a0026102828a29a741300521ba604e510662882838, 0x540050218445465d86f932524a1d520a8290abc0a00098451414cc052b30cef06e31221950aae03051d55aaf02841d438140013a14808312c0a4ef2a155c51d5797652c0dc0a2a4152050004c09ca25841814264a580a000, 0x1e23c00a29c3142194c09754ca855717606e51d4b2aa55e41d4628710a060000a628b308370295204c2740f01e2a8043189028a306fab0542ab81b83828eac95289720ea980a00014d308a2a902613a04b0290dc778780f1, 0x562060004c214c5141486e5213a0780f15402180a29853825cc52a603010c54ab014e5d86f8dd524a3042132552a901b8140000a03728a510a1d448e01ba001481309d010c222b31520026114514c0a5484e812c20cef06e, 0x10aa585528a1e0a80648cb19511821800984779481309d00a4370a628a051512931e03c550086086111580a85243780c29d53225c98884558a30c510754c060002909d04c0220433726e956084000a40984e808810c1b838, 0x9d04c01c0c900130d47133152000420a726a2a000044052ab8538000880a55088400005c0c04400005c218430013081406e5200a67413028a298ef08312d30e5f8145263c40c2ae070a68c503710cac84baaa544a9883a8c, 0x4164c80011c02aa98988001964184b91c00005c4310600037c7009c1380006e9de544380000dd3bca4c6f80002e0506e8009d04c0268a90002a0548dd8842a0002951964d06e800192329590cb00029e7429006e328000a7, 0x12fe618cf3720008298933a674001760dca30c48002623800b9072ec0006490520a0022940589289a2d14745f1b0a40008b51352a1470012fd478f51ea0007013441451800133194325589340004c470221266000988e0, 0x1e0a2c0001714c51478a8a00130e60123512000dc8d0513238dc8005106e46848f512001438842d2a200020b1062594b287000625050df10a82c0011c1940555520a00005cfc0d01a0000550285147e0001311c037c550aa, 0x53800053145384708001b9248a614c800524a51b0a98000a249229724800246c8b52e97d4b80091b24245a5e52e0014aa8b24849000292516a514da8b000624829ba5280014388452237949000514a2d5029100005e61145, 0x54a000370dd5d8a90002953f0549518005204d01f03e00038098a1453e000702044080011a8a953903e109933a2a74218a85aad3c16a9e0001b46582d05a0006e9de70ca74004c228a744e8800980414c999300111221a34, 0x560001562ad52eabc001065161d9568009cb3003aaac0002114396f2de0004b133740aac001b91d2a755480002e514748e9000a8d11aa753b1f0e8aa80007493029d54e000531453a47480024b28d14a0341353e0f951aa4, 0x12e8500014626504ce14731ea520cea998a427202a351530654f20447ca95b0a9e00104ce145280a8d624a2653ca8d542a753aaa631aab3a2a60b7c4e8f921d57ab05662b196361000418560ac000a54aaab300020c4b337, 0x45911db0800980414cd99b0000a00ab03606002741300ac1580020a3126b4d680012c4cdcfaa500005c8b1160013a1480630c60010518934a69400015428850000283bc0a5481309d0a3443014030a895721406e0e1532b2, 0x20c4b33967200272cc00fc1f8004c39804ac95800524a51b2364000a402c8590013a1480690d2000371765ceb9c001345223f07e000899164a3c9f92c9363e2608f69c8d6c620ac92981c0733689e6ac0d6c2e1800236, 0xf2c024dcc10011322c9470ad2e25aaf70d31a016ba0934ce43f36222cd818a2af936000478909172680049a77322c0049c9369c9dc800196418480900013954708f11e0000a91c772e800006e1babdd7b80020ca2c3c879, 0x414624d9cc500135a6c4c4001148d2a981d2851301c253301624a26546dee60a233f927d5296f982000989fc3f8000d2a988a48513029980b125134638b25bc31a724a48b11991654ae1a5acb81f8b9c348596c84ac3f339, 0x4fd33c002ab7fe4f667000986a389e93d00032499bff7fe00265ccc52f334004e551c2366600020c32c474cb0004c05301d99400272a8f133324000172623d2640007d6f026318298e00145cc23046080043395931663000, 0x97f301474c31984809b34f9a20004214b296000370dd5dcbb8004c23a674c000a638c7180013014c0901200055731e644c95ab3299e4cd99d33e684c70005c255caa2e3340002871085c4b880052a7e0b817000129e544a9, 0x1d33054e19398f349024cf9a7342148409a8bb96f84353c000371765beb7c002912683fe6a0005204d0200400010661525a9a600147a029a40014e4c433b31d1ba3e99f36a6848b704090e31d35dc10c5414b9a2e2a63800, 0x28a770ee0001ba779c8b91000a1d0512d25a0014891522a0000b9311fa3f4001311c086d0d800984514eb9d7000a54fc16e2dc001438842a7304001462651cc7a94833aa662909c80a8d454c4980d04ce129e4c0850d2a98, 0x20ea3042a9654254d1a04c5d9398001d72dca6602c494c0850d2a5154aa610d8fd22ad9096b913b876e344c70fcc659cc9a0f22b5aa4d605aaf66c000986a389b4d6000a498cb190012ce5aa8198e002611453b676c000a6, 0x3af1b26c4199cc8111f03e9ce3a4e89d253113a43aab55eacd8ab326582b54f000524c558a800702e3d0dce7000374ef38f71e0000ace69cc00098029050778418965213a03728d028a4c0c2ae06e2181c2b212eaa9512a6, 0xdc375754ed0001b8bb2dd5ba001481340793b0004e98b13aa36c6c5033ac0045889694a750004e518d0daa593e5ba748009caa3c4dcd80010151a8a98928984e13228d14a398f52906754ca9e9828924fc4a8af18d1696e, 0x1f63ec000df1c02805000024c4edd04f000032d4a93b2760014aa8b24c4980006e2ecb91720004365b952cef0011c8a419b5330151ac078a48513044944d162754598d88bd40c992de18d52ae31fb3b80006e2ecb8d71800, 0x4293607a99b5333ae762dd0873b66b4ee4e527e3f9a55313be4f4594a4459724f054a2807dad062e0c9b983506c24e59ae400139547093126002740a706c0d80006d1960d41a8009d029c190320000a0552d05a00025fa8f, 0x9e200105b49692001488e81d000036cc203c0780028b31662c0028b9845fcbf80052a7e0ae95d000298a29ca9d600041a8a630c60001341c084d098009ab031b980002e4c47b8f70010151aa9e80e2a624a268a51c8a4260, 0x22ac5db107e0ff31e7900020ca2c3f87f0001b6610200400026c40734a3dd4c4494e5014aecd689d042789e13eaebdec1789e20026128b2f05e0001de7b0f60000a73ea7d4000a73c2784003542fe62df001e1d0be5a4cec, 0x9846ecdd8003bc375c23840003de039a5530a6624a726e736202cf29e252c9313b2dd3b5aa3bb9d80b474c5789cc99289158d4c5c5e4f10004185e0bc0000548e3bb776002039a51eea6224a729b13c5938202feae276457, 0x9e600261a8e2733c8000f780e6954c2998929ca4fb739b10158c4eb9e3336793322bb35a2741005eb10190206a8d14c58e85f2d26764f10001b46582f05e001b9cd82964989db549acc9a76b841d13b016b498206ee79000, 0x75735a66cf464d3ace4cf589cb0417cf10013b016c749ea00261145392724003739ad016248e991d3d00f01f89ca941694b9db3d0000a626007c0f80099adce6b2c105b040564f3596a8e7a0000502a965acb0013327932c, 0x9e20006586d0620c4000f89ef3e00013126805c7ccf700029a611451e03c5500f91f523c7c80097ea3c7c0f80008690dc7e9ec0009a0e043486800105312698d30001eea6624a7293edce6c4074266954c4f19341e450354, 0x5baa623f0439f042a76c248353e4ac20572b3e80013140a814001f82b0560002912683ce7c80002e428850001eea6624a7293edce03cf18951fe761a64c0b754c47e9ec10e7c16e3af3b5c095d9ac07e082f9316d516c831, 0x12fc8410800010c798f499f34217b954c881644202000a3e61a022a8e547a000268a44988171e63d2230f300127e77c9e9f83ed52cfd0013ec6949e9f800148a871a4348004bf9863467d8001eea6603c4a8ff3b0d3260, 0x30af8e7f8003c278daa9857c6080bfb0576c0be7f80005005582b05000a2e6118530a000659e33c600203a729fa981b98f75bb3fa7f0004e527d0110893d3be7f4fe00010d0d96e3ae429c0c1a03e56102af972a64c79cfe, 0x93edccaecd689d0427f4ec00d15e75a5122b1aa7f9f5405400c9c9e75e42817afc3ea000140155f8bf000202211400003739ad345b498b3207d5db3553d87d4000cb3d87b00028b320640001766d2da4001e13c73fdaa9d7, 0x52a53ca78007acebcbcd00000298829792f2002039a542727db9cd8714c9c7401f9353fa66cf4582f92764f4000329f23e40001e4483ab9fc000b74fc40400202a3553d01e24a264e4b907ba991533c67d2139fa980d2a98, 0x1f7406759c98c8cd6274109d93f8564cd05eb21640001062599ab350010151aa9e80e981720f734aa6109a9989289a4fb739b02a67a0202fec140fb2699b3f9d5ac23c33b22ba51a000b6274108d46ec5e38466853e80800, 0x516a548f11e00007ce94449ab40a81c7482051a820002f406ce4b01a060026106d03606c004c25165e8bd0003373ae65501a04000e901f6034040002802ac058080080b1251349f4048d54f407152b927d1a5426dce6c49e, 0x9e200202a3553cdcd720f7153125132723ea66d644649d8b76768433ea00261cc0240b20004058928993949f5c83dd1aa9e80e2a54ccf19f484cd2a989fa980faa0259086cebb819e807e824eb4471917e4ec23d3b4fa800, 0x3ec9a668bd777268f0b34a005c816ad489c15e7e8000da15c2b8000502a96a2d4000a54fc1722e40006f8bd17a000370dd5e6bcc004584a69824fc994a31f8b71d771b3e8000dd3bce35c68004be982474f400116a26a53, 0x99a2f6801e176c1e0c03346965c812ad430000036cc204a0940020b696d2c0020a300600004e59801e03c00053c7d62c40546b01d29c4944cb9278ceb9f4890b78635e73b203251970e35301a61eedcccda999b075cbfb05, 0x6962004a3557cc39da5800194f99f300020c32c4a09400037cc4880100001a58251ce6155e2dc0f0d2c0001728a3ac758004a68920325197018cb7a6034c6007401f60a1e1620bd69676c12ad4300001124064a218cb7b26, 0x796d2c0040546aa79b9c4944d01cfac589e266d720f734ca6129cf45333ae6c4fa2de18d1238d5e73b2032519713f645c6005a60075b4b64d3345ed003c2ed83c317668450b95043000025b4b7503410004bf228450000e8, 0xa0c0024cc7e4a34140037380f3c4cd8f734ca627c2534c101624a238348151fa62958f2e4ca515026da254246c93b0862dd9fa0014890c2180010518936c6d8002534c069912263848d2d28cc585534d2e4b27960014a044, 0x131424fba786ab220d8a05696450001893626c4000a73ee7dc00364632202848001be29c4c0980010aa69a5c96542000406831092762032aea8d6eb9599141c002872ae55c0013440680c002515026da123648d08b08a504, 0xa0a8908a41a88c56102a3f326f2e562fc36207dc1114001308a29d936200202a3553d01cfac584a6b907bb7389289a7899b9e8980d3298300576080a98c13f682a24a0ca667c507a112e2274d69d7360e122ca084527fbd8, 0x69f04016bcb0013f48f29c9fe00261cc023b3f400373708602559d946eaade5800986550ec8002e29f833aee300002742900ce19c002e41ef0151aa9e6e7125134073eb1627899b5322a4d32604a6a627c1802bb042304fd, 0x40b2ae4421c081350c02df086f2c001341c08710e0009d68d603bcb47f41555aaf34a561934902faf2c0028b9845f4be80047eaacb84cf9584a0b8b4ba0a00261cc02504a0002356e666c54c1a910709e58431513fd51add, 0x98252e7fd0829cb7668b4f71b3b19302d80c2f630251650080eb97f8d2094c2b078d20001401560ec1c004c329c53800505a0d41e8400046a8da22d070007e14ac4488c54a8300088f11951d050008d5b9cd81ee2a5e5cd2, 0x779f2be50008d5b9a2680f1627899b9d73607b8a99f0f2c74cea8d343102a3fa16aae679707960026c50aa172ae55180a180011baab99c76666b26a16002694ab954870204d4300b7c21d0a001162823739b101c218a8, 0x80b1258ab3c15a2b400294088f25070001c0838fa800052111f81a0000624d01140010151ac4944ca7a03ae41eedce6c1f58b13c67599b532451e5a9855e6958ac7f920260b797d560c9a4d0ad2bb359f2b3c821180dd898, 0x198b900040546b01e24a26530694d347f89a9c856ceb9953b8568005310151ac07892898d31a58fe9ca2c114532abcb7ab09205f5123731306814f9f5848838e10ad53cea8fb9e47b02b4000a73c8790004e551c22d4f000, 0x6e701c4c12455e5f48a1a064ca7cfaa9e848839d51c23ee791ec1f7000a448790f000a402805000005ca28e61cc00202a3580e26224a268a45213021478c6963fc902de18d3917d5e6682653c9000a50223c678c0025fcc3, 0x46a2a6121c270810c544ff546d416b42005ef2c000ad80a8d5b9ae479239854c4944d1fcb78634489c979c1880c14087a633eed98954c55dcb7c219f7000a1d0512a254001492946ccd980044980a89a3fa728b089248235, 0x7e00026019632c0006e9de71ce38001f796a5ca5b4b72e6f94002871085ccb9800504a0e5b1f70010151ac071302b5099a578c2b4000ad80a8d5b9ae479239a03898892898fb9a64c0f2d1249f9f51fa7b16e3aedfc56800, 0x59116a26cf145f3d0d32608b0931393e596d2d6322333b9069c727d4ec5ea67cac89c659f84ed300141b350c1ab4357726715a0010a2138fd4340029150e3546a800696d9a34d0c0012fd478fe8d2000218a89fed416b02f, 0x4989c9f2cb696b191199dc834e393ea762f533e5644e32d444544ff764bf017d110000548e3b276400276980726141a5c69a1cb7e8851100143c79d100012fd478f2a1e000988e043b4380040546adce038a98928985699b, 0x9ab1c9e4a4b89b3b8001a434d079e4800980414d21a400026202a3589289a03b7315b3e2889a534d1363fc903369c8be9a09d7329e4cee5c82b4000ad9f06e602a356e701c4c0a9892899e319b59116a26cf145f3d130458, 0x6a83f68b0002df4528a80055e49152ab01f944e4d48b6a81e68a0009caa3c4fd1300049202a35892898d23c932744a4745a28e8bd15cb6a240005689880a8d454a4b8a4748d04caa22b54e104354f4480002802abea88800, 0x63c0025fcc31a8350001061883100016e2d718e5623ca340014a96b2d600157924556ce28c51900037c700a2a3000041896670ce0000ad80b125132e49ad44a26a4ba2b27e8b16e9e145c0049f55e49152ab093544c3cc9e, 0x2913280e9ca384a9ca5b9a71eca45051200075c1017f6067280014514c4c00a8283940757d01d0004145317e2fc0024faaf2491363fa4b34b14a0ca3ea3346952ab0a27278ebce71d274643cd01883518f51a00020d4531e, 0x63d474001a071f328e551d000abc921a6348f263b9f9a26e4e8e51c0002a27ed1aa36cca8e00051ea3a7289b116e928d8009865268d00051e7e4fc80055e4905689880a8d454c4944d27e8d1a63485f9e4d1291c680c98e6, 0x921478bec2a34096d22cca880bc1819c205e7f1bdd1f151448001d72dc4928f9a62fce3dc0a1ba3e0009222a46c708b722354a7f1e797d843240d2d1f0008f11f48aa3c00125c5255e4920ca3ea33474749d190f340620d4, 0x266e85d080014144e3bd1d00101624a2646a2b67751213116a26a2f342691e4a0e91c8ad07cb6a2e00098a0f41e000829a13420015792415a26202a3589289a8bd122de18d1227273547226ab049744e2948b0f3474d2c06, 0x44c2b677512a2e92e2921424826054c6c4a893507c968d12ce5c20e25a1f97d3392965ba8fcf03840b688d200008d454a269341e68eba175252e6b02da3eba8e12fa00037437015050ba97d24b5d40015229d03f47c00096, 0xa4906d15a2f467116918004989412a48ea480013aa794fb2aa918005204d01f83f0004c05302104200031a244e4bd41f41880c8f2910000dc3757aaf5001064a596f5492641f22d8950611e5210010151abc93266914bc49, 0x6c311a09cd52bc66e929b99e4b60688f6742f1507d23000a449a0f61ec002604bf51d30c928d1274d58688000dc37578d250002114395e2bc002741300bc178002545071f126c9496b48e918002e525a4a3e5a4749000523, 0x5ee6952f03578d1387a82d530e808b49a6aace43fd26001166265248b112d29524001165394620acc0ccdcd581903513b61a480022cc4c0420824f9479160fc31c62a481592552392c9354bc798f86912f85e80f12d139ad, 0x5ae824d1e1a52ec19cc4682664c3fcc428d4a9d54da14724e958009caa3c518a30010260da37a540000a91c760ec00022c6c3086948008a113925528000a202eaf5a4e002742900ba174004728991652697242898129490, 0x4e45bd2541244904ca352c0bd49d7ac183728f0282e55cc46e9600052246c8d8000dc5d9732e60001b8bb2e55ca0026524d3b74a0d002d41ef4e960008b25ca26147a4892a312722debdc1a99da4d1c926c90a4f01694224, 0x9ca2cc598004968f62a4894794c4004e551e276980001c04c500a0100005cfc0ce19c0000a91c76eedc00297a5d23a47a88a5e0014a9f82d14b80006d1960ac15800984514e09c100041865888a5a00105189328650001d2, 0x6454d00028b20c1cc3980033892c3a4742f4575915330006246f8740e80010518933867000288a5f3c8921b988b108e0bb76a63987b8ce644de9d40f34034c1c22b549617a2a5314930be050b321cc329900097e43887000, 0x3394da38d373374c8004608c29d29b8000e65e9915360014be791b9a674d29ac7124466c3932d6448d8733724bf01e99800192a29b937200020c4b32d65a00272cc00e41c80020a50e488910008e91c0cdd350001ccbd15d, 0x8be9ce9c000106a298b3160013a1480550aa00237c714931bc0052f9e4490dcc53a671d2384eb240a79911360012fe6028e986330901366a64800002d2ba2315ed3300032c8308c118001444458847069953389914d11922, 0x3834b4545398a74d69a5340014ba97cf22486e4159c1a5a2a09119ca6d1c4cd87265ac895ea360ab01c03a5f1ccc5a26a2aa70781dd9ae0f249a2c24f17b1a19a160a720014a9602c00008298935c6b8000cb3c078000460, 0xa5b114e082ba5ca2299136a68491912bd9d63982acec65b4e69d4558c317d161904546383230760a15e9c8009d04c032064000414c718e0014be791243c088cc5bbba74000921b96b2efe64539000a50223bf77e0014452e, 0xb89c2bda76000420a72704e0004e814e0b817000a5d10815d2d1514ca9c82d26e2315ed39000a546593726e00054442a5b114e082ba5ca2299136a5f3c8921b98de4814f539644af6264ca446cb630a2aa7200054442, 0x8e31c0004708df1bc00405a5f3c8921b988b108e0d3d0e6231dbb53a787247bba86f54c079a0161ae105d53d00037c5d0ba000a4986b0d0014be79124a774f29b32276e7269e800a5f3c8921212baede9e000516a5490921, 0x14be7912437310815c453834b45452ea730169ec6f2414f9912bd9941563a5390011be3829ea7d4f80052f9e4490dcbb76a71c46753e00101697cf22486e622c42382d4c7b8e6750dea980f3402c35c20ba8e200039074, 0x644af66547465b1442a81c9d88da02a884be17a0cc07a7e8f0ce4c890b061dfd3a316749ab1097cf278e98fb7d0f16a053067f4e80010619624aa0000194fa1f4000194f9df3800522424848000dc5d96f53f000a400e01c, 0x8de7829d47053d36045bb631626e02d3e53f4a22847449226c0052fa606e622a88a6524227a9f0bd1415aa49990efc4d8000e422c4580051ea3a7289b116ea0458002486e697cf28de48221445a73121119e0056706968a8, 0x9b022d4fd4283301d1d47100111500a36a82e52a100082f0151dc2c83695522438a820009015d8e74f80041780b114af0554923da76a0146ce511dc2c83695522438a740004b133728e5000539a5f3c8924420574b454448, 0x6a74fa25406a753607bc73a7a000460737514c15acc8212de80daf93286320cc075b42d99faca386090304aca74001480600c0002611c33860006f8b616c0010518c318000dc924a5f3c83988c6a70160bd3da754fa38c73, 0x19a26c0032257a06e990001374e697cf22486e62102b88a706968a80e6231a9c715114ca4825f0bc74a9e8cd1ecea2982b5990de80d8e55f2d069d47a3c062ddb47100082da0b41000a44728e5000a45438cd19a0003988c, 0x10625997d43001116211c12bd02a02d39a746915632357c5f42ec90a740006695d2424dc903b71d23e1bdba81e73b15a53a00133238abea72002740a70611c400442057114e0d2d1506e49252f9e426e38d3226e485a9d3e, 0x899518004172ad116211c1a885769d4735c84849bd309994f9db8e97d83cd00ab453a13d302ee57e9fe8c2aba8a0027404f09e000148447d8fb0000842ac558001a455950d91abe46c5f64805d34b0160bc1980e8eaa2000, 0x383510aed3a8e6b9090937a8b4e69f3b71f03a5bd8f3402ad14e8564be97a2a5450005769d4735c9116211c182e55aa2abea8f5140032365c07c0f5439208d81f546476aac50d1885f51c004e551e2845080089ac59150e9, 0x88b108e0b2355b32c904f76f63cd00b0a53a30aa38002fa078e8abe76f32ea28009ab00e018002ba4849bc458847069d4735c9512a2c05a734f9db8f81d2c8dbd8f3402c294e8c2a740006f8c21840014930a61400222c42, 0x1690be5427ea92000830b4168002984cc11752000545646ab66588b240edc7d5470004c40b8fa1f4000ae92126f116211c1a7500d4bc1c5c951591d4755b32caf1209eedec79a01568a742b25f4bd1529d000806b920e297, 0x57c0780fc51a872411b05d07d0160b956476cb9558b3a310bea380088b108e09372425769d5498150166c54752f5129c9207503e29d000a745749093788b108e095e8e751d4bd44a90c8d5f01fa872411b05d82e559970b3, 0x52f072a554b55a5f591d4b0011be0a9d99acb21721209eeea2690f41e68055a41e9d897e3a2ab46f52c004cb8e2afaa5000a751be6b2c888b108e0cd8a8f5254baad996481d44f7a8e002a2548a920029d46f88b108e0b23, 0x52cf59e800524a51ad35a0011bd6415e0ad13d7c85da9c00237ae480af04af0f38e8ad02b54d0001114a3c17820029d44588470591abe03c07e28d439208d82e83e80b05cab23b65caac50d1885f53000547a75116211c1, 0x4e09c0028f40d538004c32b2564004e517c2f8000a88854b41589ba751bd6454ba994c26b445383512663a824151e241e0446ed8c5d4da9d1d228cec0bcbe6a68008deb217254e6b5321bd8e98984ca75c5067a30aa7000, 0x1e807a16c2617c566a737d58009ea7a3685f01d7627e4fe97e45550000055762ec0004c014ce85200a0ef08312c1b9468145260615703710c0e159097554a89531075182154b2a12d2979762ec00020c4b331a9e000980a6, 0x994cf46129d54807aa2800a755423a46f59152ea65309ad116211c1a89331d437b1e95140f42d84c4c9200be2b353d1b42f80ebb13f27f4bf22aa2800a751bd6454ba994c26b445884706a24cc75151d724ec28cad26437b, 0x26e2102b88a706968a8a751bd722c89ad52ea254ca61331d454da8b0160b95e2ad1d2a0a4a0ac8ed1b2dd9903d1cac2685f461200be2b2cea9d0001062599d33a001532a3d3a8deb9222c423835423a5451e68055a056, 0x57d4c2a9000aa013c2ac74a6406dc209c474dea17aee1e63516fd51000af574ced0e89244e47411952ea632303f242a683eaa00004b13373753400530998ea2a600003c0bd91ba8a6152c00405839116a0a4a0ac8da76d47, 0x44f1922545735c9cd273b692e7811649492e0029908ca6cba42f05d92007aa5b231394c276b7b403548004458847060e40582f512a3d514028daa132d81336237d525d207d91b7ba615440040980a1540dc147066500fbc1, 0x6246f8770ee00054442a5a0ac4dd3aaa34e6229c1a894da9908caa406dc1c97708272a63a857c0f82f01e92125c000a888b10a969c105626e9d551a895480dd321194da9ca0146cdea6c09c9d902a0585681297e25a28, 0x8e0a7a6c05e0bb52e484970011bea9a0146d5526c37a72932aa9800644cb6655540014e6a925f0bca92a98008df5259132c9954c23a54d9d954800544a9222c3babe07c07a48549000c8d4e87713c22c3b8001c037c4f09e, 0xaa932aab4744be27a7654d1360020ac039b155e954f483c805bd39499555c002978068daab0774bc74647d570010791aa3688b5580054a57aba42f01ea541dd1b5550002a22152d05626e9d55188a706a24978df54d5eae9, 0x980414da9b500032499c0280400272a8e12b544004e59802044080051e7f4fe80012c4cdcb396000a38f11e20014bd4baad2fac8e9d0009caa3843c970002a222c42a5a7041589ba755464bc0352f056a5555aaf4c99132c, 0xaae00100cd59acb217252f988d4e7bba86f63d0e94da8f11dd145550014bd4bd4372cab665cf76a7008004d59acb2297a9792f310544f4a55026a1cda01c03d56ccb13c7892015972cea2a79fda9c206a8c0275c6d5d7000, 0xa5ea5e6acc45c8b226b3ae8055566582faaec8c159d288e652ac1d965c286acb7c730f0c1227f5ed0080006e1babd97b000528111e1bc300025899b9873000272cc00f7564004da90520e3bc784cf5600052f52f32c17abe, 0x11627a4127f5012aaad800a5f3d28fa0146cde9ca4ca5d217a02c1791c8ee1625d4889025e55a0014be9932257acb2aa4ca46d1d27605580b5567a05e5495540052f89b5351522213d1de4ea73aaa0011b20115026e4bd3a, 0x65a5f180cebabc000531052f85f0000729b0de9dfb9499492a92d5b000cb5ca4d8ab400297a979ab5566c55aab68daae55d57cab66589e1175540052f52e07817877aba00297a97548a740f55c0014bd4bd2a83750d56ccb, 0xaaa0ae23994abd4aa0dd4372d36a7b89e8ef56e4126844e0fa3fc0200156a9d52f9e9579bdcf7ab617a02c1791d57eaf0004770b12ea444812f2af800ab755196d253369296c3bf1eb56c004f4a754bd4b9d203d56d91554, 0x13cd4d7cba89d957a02b5a4bd43e47b7b1d3580000568a8bb20b84f2acbaeaf0008054bc4dc979aa2a29540983750eadbae13d555cb02b074010020005204d01d03a00120a03a3eab60005409b92f4ea97cd59888051b402, 0x9555800048e91e97aae8009ab5566b2c85c94bd4ba363275727a56003c0beaeb2355a279d437b990ad1ad4ec0ad1d22a44d2ba1751522276f05e3ac5909e55939a525dd1611d5550015727a4d59acb217252f52eaf956ccb, 0x80d0a88711b478c2971855ac2001492946bcd7800130090120004c020a6c8d9000a5ea5e6d560953341c41da9072a8e8b7b99158626a2a4cb276b08003367191db226b4b92b080014c514ed1da0007786eb887100013fa80, 0x7fec3c50d660004185fd65000a448c564000b226b1d9750aae695630010ce5627eac4001492946b8d70005553274ea97a979ab3126588bac28dcd944d4548882447893d274e8a734cadee144179900e93625e184961af429, 0x9914e92f40582ed72b15669a1369c2c75362ee655a6393c7f11516e54aee400562a74a5e97d5d3a2c8e6588bac6c8ab342a4b50a4b8a3970b03ce1d660015894bd2faba74591ccb4749fa084293875912d38587a4f46a565, 0x2434dab0800abaee50a3b9000a5e97d5d3a2c8e65d553274ea6acc46f75841d08b77301a0c56618559e144314b10a90e2ab7ff5a1dc80052a32c9f568001588b8a3970b0399e9c3ace00202c174735980052f52f574e8b7b]
private def sub_c_0_1 : List Nat := [0x686ef0ecccb6581c85d3bfad60000a91c778ef000029686d0c0006d1960ceb50000db308110220000a00ab0660c000c11296495a4002955164a494800786fb4c15670000a4223ed7da0010e4c5478f0e6403a6bd03c87359, 0x3cd5a9a9adb21d5b8000cb3cc798003bc6ae6c46b3241ac0000b9f81ac3580053aa5ea5d9133d240764644cb65d5b4000df1903200041980e8eab600091f23a9d52f52f0a218a57ac30a41d567a1d4610256960c08ab5324, 0x1e95b40052f52e1ca6c08b166efa65cc865c4a0ec8d4a9ad791ba4bac4c04b804e60d5b40006d09c13800297a5ea74e881e80f0669d56bad89feb140ea075b459d69add5ac0053aa5ea5eb74cb65cc786a56e0004829b0d6, 0x2b4c88598baad2d0c111b160cee4002952b4568001de1bae25c480098473ce78008054bd4b89b92f356620a800864eaa82b77301d4e81e3a3562b5cf7ada92a26a2a4451e002000a754be6ac0ea075b5912e4590d6a87bbe, 0x97cc18e795a362e1c0200081d354394d8166faa6403a88e64dad10eaaa9feb127ead30a5add644aec3e1d8b8ad6000830b817000218b5ead355400029088fa9f500003c74a03d6c49292a144318e89652ba43a072f8e7b89, 0x1430080008312ccc198000ab45697230b00020d4530b2b40000b9451c83900052f52e26e4bcd59882a29d4020093d2ae41953a0ace901e91d23eac3b981d40eb5b2267ab226b1d92bac05dbccb65d564644288629652b84e, 0x61600223d2fa553d156a01074a902f40582f5b156800a5ea5d858b3ada8dead1d965cab66588b2413dd56800804c446a56d000c2d1bc348044a0ec93d1a85c19631155b32c50bbc6aeeb07d30b00020d4531162200198398, 0x903580341715dd5c0004e82601a034000ad93d204c1b4775bc004f7add3dc0056e617340b8ca8adc00297c839569fa414f453ee5ab70008632aa6830b9ee00185ccb9055754fb0b0015828739899600297b9672b3d287482, 0x82e9624080085906d2aaad0000426f81000026e4bcd5150010e10e438311d56cf74020ea408040014be40c2882f56e7a05e5492040040983756eb025885556c0056f80b20640800ae0bb240a7e2e219d774810001782ec1b, 0xae800261963ae6002b7d4f14b5c80040582e8eeb88008135692a959adf53c52d70001395478a514a0004b1337335bc00004137356624da9b9378082adac12a6680a8403066154819ee0ac1d447ab6002b00685dd3dc00428, 0x56c352bb8004be1795253f3735d80002b07511eba80000826e4bcd59882a26d4dc9bc04156d60953342add70336902b8d72ae75d0d225f0bcbd8340220a32a9c823f3a4c06ad8001ba779c83900004c02885100150dcb530, 0xada4a0ec93d1a82cc50cf3758d5c7c56d0015eaad57c00026e6ad5ba540124b8a8990806bad7680b05ebc0b3af215abd32daf6002951a45c8764ad0b3a90cb8dccf22415e8002b457ab92bc800aee1a1983111a95e0002bf, 0x364c8d971d203e285be0243b4c1abf0003733c9a9d7d0014a8d255a3368de16402af84a09e8d42e32b0b80d09993ca79b239b07480fb7a9d7329808d0000691de3571a07487c37b1a0002144174b35f00052a3495f11bc02, 0xa983d26435a2bcedcae9328e90402b02b56956c000b3a90cbaa20001a08d8e100413725c54124348ab2a23230565f60fc219209795600000826e4bcd515156e951a4af75b4720d05c8b226b1d9afb00abf530a983d068000, 0x3b2b91644d6afb5106819346c70953d5b64607d5f02baf73201d35a6b257a07c06a063a19f57f00082d9f33e000cbaac8a164607d53d7e6f8f0eb1022362c1abd80015026e6ac97008765722c89ad5f6a20d03268da984cc, 0x65c24450d59b0151a87b956f8f0c7c31646f60602c71a720aeb1022362c1aa300062d5b02b21356f2400f581000b91644d6afa765ad3592bc3e155a378e9518aed46000481d60f8b0000272a8e122244000a81373564b804, 0xa8d56e984cca9958c900f446e3a66444d53ad69152222bd2762a2654bd05ea30009aa765642e492e2a191b2e3a23a450c906b343dcaa1407d0855f02bab6002bf8a81373564b8043b2b91644d6afb5106819346c70aadb23, 0x10160bd6cafe0005409b9ab25c022aca8ccb2a20d4167360390d0384c8cc9a36426979df54d80b05e64237494158b8b0c7093b6560e80560e9a241038756c0020b688d100009b9ab359642e41a064d1b1c20082a2bed7f, 0xab7242a59d157c0aec137a77f40e0824a493152ad8009900e9af4182e3608000a81373564b804559519965441a84a26c0d0384c8cc9a36ab7066bf85d57c0ae109d1b0303ab5d03ab600203d6c494925af474a1f40dbd581, 0xab7521914cca6064ea6b933368de654c8a992295e9e50560e9ffc069a82851cd55b0c001471e53ca001c9d849a5614003957804a2c200057b4caa9583000ab2a309b1a064d1b1c200925e6a8a8658c8c3929e9b1510940d4, 0x2a04dc97008340e123655951aadccc9ab522c182b6454c0c9d869a56101d58880d0606a249472aae0843136470dd6324123618004c807501a0c2396bd55618d87b100008328b0f961c002aca8c340e109b92e2a26a804, 0x81c1752f50353b084e8d880002a04dcd51a064d5654600956e9858592e7091b4cca9160c15d86b116180053081d4dac44cca9160d914c8074d6a0c0f5a9b5311b9e57fe87050c33aaa70cb8b88b100023490eb08d6a64588, 0x8dac49c2a6c06ce48823a207980882001354c9d859908d8e129d4bd05dae08299c8de26a2a4449964e882000a7450c699a55351bd62ad270dc29718535912d35d61f0f441082000419458821040020fc214bd62400405, 0x81d041252498a96180008b6454d8e4d0377cedc0f4d23caf01f5bff30956c0010514c610c2000372a22bfb5c42743de0b0f000ab2a309b1a064d1b1c200925e6a8a8ab74c26654864560c15d8507561ac408282103d24882, 0xb1561a9b1c96b2edc871e56b6ddcd955b000a2864b776ee000e10a86454b8dc82ba68af5accca1cd1362622ab14001565461a07084dc97151354020829e422d91236326c3e4852e78356ec302ba68af5df4ca9d9152ad800, 0x9ab4dac5d0fb195f4463223931308522a6c0c523f9ad0f01e64e49c0007087a90e6f4725dbc4c3ca8a9bbc4d46f6300035921cd6d86559b160004109b1a08d8c9aac61f242970049e46e6a31c292f3545408b64556e6435c, 0x5595184d8d03268d8e100492f354540823733c987c90a5d56e9849cb0c0aec6d8b26d43c410003724d9a9bb71ea399bd136000a7a9d93657aefe761360000ac4dc979aa2a29a072a6b0155e855b1a0024852e9e46e4c99c2, 0x78307e29a8903c8e6981e56812246b4333625c1c45610009fc644ac1ac358000d6ad235800029680d000048e76ea25448001363411b193558c3cdc88238525e6a8a8990d72bb25f0560ea0cc07831272ad800ac29fa4e000, 0x789271f725f8434ba44d0e5012b0d89706f92700040582e8e9f70008330a92fc0578290d08c3b788fb8c33c4000a2e6118630c000148447dcfb800294088f11e20001c0845088009e46e603b8482097d301c9a6d40e02c17, 0x104ab2a309b1a064d1b1c200925e6a8a83733c987d5b9380aeb09363a498297407afe17ac6c4fa654f64e00028c925dfd8d0014d83953557a6702ac0780a97eb08009e5585e249c7dc97e10d2e26d4d8cd99c8e9270001b9, 0xa9007d5f53d0002a0681c246c20a4e2a75595184d99300925e8fa9d83301ebf82ba7a0e9dca3c493062c456b644ee40042103f5fe0ccd580d03ddcd03ad6c89dc80053a07d53cd5b0b4c19657b0e5360940d477f6069e800, 0xb0303e9b1c9b10edcf358100070dc29282e0ef2c400083f01524d668210ca9b50339270c0f3b770a79494170779604004338649fabd800a7b56eb581fa90c8ead800a64af42a8568e95ac002e9a061542b474ab600191383, 0x77297e02d5b057606c2d30658c8e6c01f6f540e083c47dc2080008277297e0bc05150340e1236938a9d5654600826e4bcd50560eac081fb1140d91384a88fb92497185501a14a5ab020020840f49362000417af6c8dc1ccc, 0xe4a7a6c37aa0672417d4b5135180057f78284ec3410788fb9e2000938c3e974908429824e00054f271bd9d19216264e000a6085191c213a32700040e82092924c747720015609b1a064d1b1c200925e6a8a8a8c20a4e2a7, 0xa6d1c629bb7b1a23203bc438f2a2b9b2c6f74c2a300064adf452ca8001308e39c70010ee1ea5878800202c17afef060f8f8a6085109bc4a8d4da79b2265940ce481e8a6a25a05663ce35a544d0386e206b00014e79cf3800, 0x8988a91b1c28e2c06ad856480faa76453b1273e1dcbe4af0ec0045a89a93119a5096d56c00405afef04af2138a7518000d6a8cc89bd4d81ac001dcd46a075180005e0bb2400f546a5cc8dbdd30a8c0002f05d92007ac31c9, 0x53c4d8004079da97aa993626c001722c89ad5f69c92076e3e0aeceb6f6ea23a1329d901d7ca5f4bc07a4849c0013ca9cc3b001356624da9b93780819346c709dcc9c1ac575644d62b34f1dbca8998c8ea347187740c6b000, 0x67b5789b000644dea6c49c0002a04dc97008341560821ac0ae1d99346c70a6ac9c26d4da991c953cedc9b00015026e6ac97008340e1236326ab0410d60572709b0723375855ed528a34d09b0009384dac6c74497329dbabd, 0x4c017a03d5eac24d8002f903763627d5e000a9ea4d83aa6001722c89ac482be8f81d2deea900015026e4b8041a0ab0410d60570ecc9a363853549b49c5c8b226b120afaedc7c37b75022c994074be97a4801e57cbe4614ec, 0x89eaf99181e1ac002bfbc142685202d61b033b6a315e2bb3ae3a58800006e650558e96040058dabd14ce4d6100092924c74abc00164072ad754c000a813725c020d05582086b02b3268d8e14d58764daa949caa6c3e97490, 0xa9a320002e42b25596a84f57ebb9768c80a64d9890810a600149312624001492946be4d8004e80a614c004bf22e45c0008255826c6819346c708024979aa2a06b02b26d016bfbc1a6085109d53b11271724d6a8c57abe95d, 0x5dac49911592bd0199f0e8678e145f182362c9655a7e1d90a9aea5a30d0f0640005223b076000a902d1973120006e4e1b851d207a81aed000d708b8f837305e02d530a63206400019160676d504943200056b9b14f5c224a, 0x5da0ea1dd76a92bb4000c81ad320412ac1a08d8e100413725e6a8a85da0ae1dd76a92bb4003b9af7341892ed00035a64082137356624da9b9378082ac1a064d1b1c200925c5440582f5fdae1b922e3201583a77307ebdcd0, 0x644d747c0005c8b21acb5d0003206b4c810426e6acc49b53726f010558340c9a363840124b8a81f045c29b221174e41583a7735ee683121f0001722c86b414eb615e07497a030530003206b4c81a08d8e100413725e6a8a8, 0x10426e6acc49b53726f010558340c9a363840124b8a85da3e029cf36594c1af82b074ee6bdcd0386c91c443ca81461d605300037cc487d87800279d76b06d7c000536ba45c298005da35a642ac136340c99c292f354540f8, 0x21ed6c954c5952e20c10f800026e6acc410536a458c81ad321560d046c7080249715014e53caa9a06c5c2b247110f2a05184c43e01583a5da14c003b95da8e0e8c4c5da002c4c205da0021dd76b01526c18f80003206b4c8, 0x7734ca9b29ea902dddbac0392d7c2dbc46be0003685b0b600297cf237306603a3d16d2259fb0c4783b176b5f000329f0aed0013945b8b700026e6a8d0326ab06b4c80a66e5aea3661e208e14971500ac1d3b980d0629b359, 0x5a0120fbaf0bc14d7a8820014be7905300026e4bcd59882a0020d03848d8c9aac10536a6e4de02035a640c891614cdccf261ed747c5765ad2400f52e6be88cf058aa69131dda9e6b2398bfbe0008002bb490a5c07ab9cf2, 0x128208005244951893916f33b1322ca4d52e5c8d20f80bd0169422405b4a5d052c9340d44a2c643c0017aada3723e0001311c087864000899164a3d244946763116f4e549926a972e4bdc1ad2b3494b11652980908512194, 0x9acce5e98947880010f2ac0d2a057bb5f0000a4223f2558000640415ee8780029026810420800899165269db2e548dc317f28f4912519d8c4728b7a72995498410c87423f10f490a4f0169422405b4a609ba028d269e9b39, 0x5b840c004c351c4e89d0008e51322ca4d52e76cb935f78840507841204ce43fadc1f6f14921a454a40c0049aa26e81e2cd6248e688100020240881cb72020000b93120640c002912684088100097ea3c80901000e85c00a0, 0x13a235d288d000514df9bf000514e690300037c570ae0011322c9472e476c4146320666cbe19d2453560640d71c8c44100010526631c9e8b276cb952370c5fe261473953282b4ec8e440e7d93a7413594f3806504042087f, 0x9344f19c87e12628dd51cd0002105393c278000641b6502838818008b31326ac038df1ca0685649457981c0c2f81cd00a315a1161c70ae2066fe9b33c150a8c3a88d13a0011b19488e234004e59802343a875000a3d474e5, 0x9ca2ac5580018e6fde23d37e4c899e94b37e002648ac888fc80037a7d452de9800402895f53c400037c638c7000a2864b786f0001e216f93d3ed6e2bc0fcaf0002f76729c83f0a393cb71d08fb7880000b9451dc3b8003a0, 0x93d3ed6e3785ce6fe0922d296792234c415663e6d3223ca5a8d78c3376f10088123627546316d656044002952da5b40010618c318004c23aa75400015238ed1e20009ca30c618009806bcd78009865a8b500098063cc7800, 0x8c440e5a9cd9aca7808b2870028c088008b23ba26147a46e18bf89d3367282b4629d820a5c4b539a0b6340695780457ba72141279d090241e0440049a1052e22645928f48dc319b39415816c680d2a7a5a8ee8c5328bf96f, 0xa46e18bfc4c8b251c08c638e666ce50568c49c8b7a1e7423f0094d81eb26cdb2816c51a08b02d6c0e8157c9a6280440044c8b251c2b46297040e5aaf739a1a416c68024000414b8a46e18bfc4c8b251c4e99b3953282b4ec, 0xa465002b24a60666e6ac6f81b030399212a28c56832c8b02b8a00003f0544a88002ff1322c9478e518a3419b394d926502d5c83d5d020e9344f107ab06fc748a0000986a38a01020007e0b10d900005cfc0d9024000414b8, 0xa471662614770c5fc414b80220486c92d2e72cc8114055e58a650568e51a0cd82d6c8b907aa0ea9883d4bb7e3a2044002af60666e01c6fa6133039ad01213f8b1000a2722c3c8906b03f47e49e1200022cc4c1b2048bf947, 0xa929f8432c400202a3589289856ceea2545d25c524290667c2af248260549a42fd48117d21a4527c4138f6529906387a18b26a8ec80280ea48729e62a1e80029263a500000df18a314000df3121e83d00002275c41000, 0x298e71cd000c99bf1af9f06fc002af99ad58d780012c4cdce98f0002b602a35892898922af9dc1e83a19b590672269488e85f8e4b260f400202c4944c8d456cee2482a6894f8a2e92e292148321e8b103e8fe5be9107a, 0x220440004f84971362d1d203f238b124ca613c65b4b54670697e2cb47a9d83843339c001459060e01c00024b89a1d0ce4648e85bc319c92bacd4c7c9aa263f24587937e7480fc8e60a738eb87400116a269cd498e31f29ce, 0x80b125130a946a2b43d24b8b48bc4c07478c73a7c29819c39a26c8e4994c0fbc6596d2d5932338348f53ea76221066154cf4269192e0b91670915e2242231925ea4539c0025f91122200041a8a640af0000df1722e400017, 0x9f0a5df851f3840756e1d28e4a617244944d1b107a4d41cab24b4689672e09687e1dc2097d31d7148097d000106a298fb1d0008bd2a46c5b80003d0ad1310151ac4944c92e2d44d45e1d1e31ce42851e5b24c457078e7000, 0x13e0b103e833486914998948b51e41863a002029ce8a4b70e947215a520ce87a130f1a7c2985c88d50a4191531251329783cfc0c9d1f3840757d5217154884149f5f4000569ce29067602a358a42603d3c6429078c98a9, 0x429064b103e37f1fcb7d2237e000e747215a520ce87a130f1a7c2985c90151ac5242906454c4944c7496e2faa60c763620f41cc7ca593c2df47e4f979384498b720203b3c0dfa9e37e0029149f93220896b8f652e845031f, 0x130272afb5941ec3e07d9521ec0052d0e0e90e700002e628c500028a298980299d0a40ef06e028a884301855c0dc1c2b212e3c54d18a54c41d462935acb795a8713140003d0ad1310151a8a9892898e7452290675e34f8, 0x640000c5043a201f4bc8706f54c8e18b667ec7c004ac9089f98e800a5f4c0dc8098f921c1f18a0874403e9790e062dbd2de5f532818b00012000924f276cbe800532118b78002f905a138e707b0fa000c490651637c3d87b, 0x89289a294722914b89019d89cf190a5308330851f0093a4b718eb1f07cc804135844926516c6c1b283d0719170c88d1649e9663443f3a167344c0480003b44416bb07c0785c3000414644c880080d0611e35800127e3da72, 0x112602a2646a2605687a37e6e697cf201292e2d44d45e93232cb624051d199dc8348f60cc2a48c5211242488134c0480049716a97c4d498f964fc64338f194cd0d1cc5b8ebb8c290000dfd2f9e46e43d0ad1310151a8a9, 0xcc5c8afcb30cc0026195f2be00081c2a832bdd0f06641c585d0aee2c8844c8bacad0796678660004d10b191000828d816400025899ba32c2001480660cc00056a4f0d2bdca40001085845680045e8ce36098000a54b207a, 0x2de18d3942a48e916590692e6bdca4000832d602ea4e5d9264a587a29000031a72a4e1e80022646a2a4049b92494be792886b101a0c419854670a32454bf1364847f49691df852e2de18d394728112f9db87a1312c8a446c, 0xfcce4632165b8c84ba4bd18c0014a9f82e85d0004bf98636990800106a2990adc00020c4b33b42c00245c96a261fd9ca0c00040cb901225b2cd070415ce3f152a14361574df80051e830d80008b45212fa5e49f1fdac406, 0x37ee3dc538114132994af955e318000438e42a2689629f03a6264082a288e1097d5f3329c61db8d00b5a78f5734ef8fe1bf001168cea5f4bd1fdac4062de18d3942a28c91523cb297c40cdfa1e41ce850608272276c774b3, 0xf48ae324b64788ce1b066000199132351520246322f1311b204446826a0ca3a544572d5269488328f91e48786c9d84c0004c097a48148000522360c618c0022d19d8e431a0cb580babb0b104315052e7fcf89a21ea4f882, 0x37312a814ca602b62970e5842f9d9d8317220017cb00316cec0022f42d2d9262dc0008cd2a4088348f50b0000bc97d521bf0013e41d57618c0002eaec130001132351520243309849716a26a2f0bc97d524192974211eb58, 0x11610800290268108210005201502a0000dc37577aef0007e0b3967000898332240122a51acc11311fd2fc1937f4bd6e45a497020e944a4788fa5649f10526516c6c9e467063276363438b84686f8e18bcb860014be79124, 0x5b916a4ca4b45b1ca36082240e45bd179384bf0210d9084000048a946a19a60a264482623f9bf2494be791b94bf0656e45a4971c89049945b1b11f44a4786702f408a5d085c342b2ce976532455de150212f92c21c107abd, 0x57c21c4444409a000539f13e2001073649d84356eb9d00005c8690d0006e492066796bce653860014be79124372482378660cc0029e1370cc00113235152024334c144927c4c47f8941792f8c637e670a341937249297cf2, 0x9953b0a8b8020676e5c087000bcdc24ca1100002100946b01d2f2264bf1363f96f0c68913945849f1b275386848708644066e666c54ae49ace748a3b799b1c4f8b0109af62650870004c2740a7108a3a728cb20c1351a935, 0x80e97a0325f920bce761358494b94f9d16fc4d4002f346adcccdc074bc97e481c21102a27faa38200b5ec1f175ef58be9350000251a84280e8992fa5e8fe9ca2c24f4490183196f6e7134cdc6c9d4a0c6442438421d79888, 0x50670951b9d03c74575b865060011ac074bd01a0c1352aedce6b0a973ae1975c717acf469689e646e740025e4bf2429729f5d6f4638b9d00097a0c4060a13b12fc7f92111a1219353e7468abd177d33638cc90f6a0c00235, 0x1f810dc33d33850929729f54a108004d689a66dceb3b8e2f58901e19f0e8de98001924cdff3a300049157ab06462b1ce80003c5f59db860008d603a5e44c97e3fa2480d0622696f0c69c89a9576e73597219b9202a676050, 0x72e8080042488096dc3000584af456363000a494a3635060014a0447904d4002356e62a4cdac88b53b53a4c193b421110870008d45480944c10a03b734be97a26c908fe66cb78634489c843ceb26ab90aec108c0a0d71add, 0x83055d01a665dd0a83026f404e1a199c2044df0438006e6868d6a0226b22e2f8f5506b74840432133b62315d215189010006e701d0d1ad26b3607aa835ba80821d10212d8e034182ae80d3342a4dee1911c9d2110e6a7159, 0x971188349732ba55d010008b12411ab7380e2a63fa74a1b1fa4f52e49a88a4c22d0d25ce844462ae7097237b5bb441010000dc3757a15700010a2b22f0128d603a4f8b021d2f373152868d69351eaa0d6e843a2042676c06, 0x666ccc004908ff128d72749d918a86c7e93d4b8e8a024de66d6454d5e80009aa831f69bc000e619cdf90100001210a2b23580e93e2c25e4bf24043c7f4049d0e8c7e10e000048428ac8d603a4f8b09792fa2f8fe8093a46a, 0x8ac8d603a4f8b0dcd2fa5e10ebd10d49045e2a4cd87259116a2a4ec6c66e4923c87e0399e9b8437af20000a637a6f400029088fc5e98003734be790ad62cdc99b02d1791a9e40001062599b3360015359989e6c600041896, 0x7e5358aec5f82078dff0ea5dad1e669e300082da3b47000a44750ea000e044f3456462b1ff0009ac5e4df1bb9a2780f1be33c6002611be37c00203b8464ce284f1bd54afc80037337249297cf26b2480bcb847e200004842, 0x242145646b01d27c586e697d2f0875e86b50d49045e78e312748b466c9a8f59d8a0e298d21d74b94fb813c6000048428ac8d603a4f8b0dcd2fa5e10ebd0d6a1a45ef209acd81eb3b141c068a834a6090945b3ae5c3f1, 0x54a9d24eb05444a724dccd184eee4d021690d2000029690d20002356e62a55f04d0e13457e38438526c000a99f02796b2be3261c14e3f20000242145646b01d27c586e697d2f0875e86b50d22f8b51513a4ec8c44d5e43c8, 0x8ac8d45480980edcd2fa5e49f2422c0875e8868d69e33a25f5e419b994d209a9b90cc3d5f8360796fc4848870000251ac074bc97e481e32fa7440f0428ac93e2c37310ebd0d6a1a3373289acd81eb3b141c061a530484bf2, 0xafa0b5e400026af4cebc7a8f66b5e580099492ccec5376e518169357a717cbfbc8000490dcd2f9e4480f1a8846a2a6bb490a5d021db9c253cc89bd2f4992a71a4000a5a1c1a82f40014be7912437210c544ff6a078c00042, 0x10e92e39120085188ce9e38ac8bd1a8a9012d228837a2f2709754087906f90db480002b5441b9a5c522484218331ec2f3582dc75e9fcc145ae32884b837cde8df00099492e3946233aa2297cf2248f22971487965187ac4f, 0x2ac118200002a471dd3ba0002a4cebcb994490dcd2f9e4481259e35108d5754083274b94e446291240384190bc7495ea3ea902d96533f0452b11e44a212998303f19360002f25f5cafc400179384075e58002486e697cf2, 0x19e0005488733ad21e5cca2486e697cf24971c8900428c478c04d109368a88503677cbe69805e638dda4d49b000a2864b766ec00041a8a638c70000428c48aa2b22f15264d4e2230e117e4b2de458641dd30406c0d800028, 0x24600004a88a5e490dc88733a92e3903628c3d629d7da5d2422785e05ab601b0002486e697cf210e92e3912033a78c04a8846a2a5a44ca79726ebb490a5d021db83653c33d5ed2d92ea701b000980a3a61cbf2464e467b50, 0x266e789c800085159178368b478c04a88a5f3c8921b910e8d454c628e49d115123241022971489210860cc7b0bc749ac22d8dc5191e1be90a98a159674bb2c922aef0a8b619d8e5062189f3862000a4031062000298a29d8, 0xae6490dccf224078dbd51004ebd264a9c04e001910b7580c942d82797c09c004e80b0160001243734be791203c62a56c2f91cc64cbca9c6f41c28832256b520ec0003c6490dca3515217abb2d85f3440731796f46f800096, 0x3734be791202724062d28846a6fa48454a5d4c61524548c7602c02739239a35ac0572c585e1be0014be79124372a78393535800025ed2e2486e697cf22408bc548273846f61222d9712ca58a6a3b722e4eb8c2dc09c0052f, 0x5f883cd84b7360000048428ac21c1b06237c8bc569322486e697cf22404e62d1e35108d454ac0afacd8168a38d71d0ec25faed0668835847a8f116c8996e83ddf18e26aa0d378fd93aae40049062c2f0ec00045e2b499124, 0x9e4490dca351524809c9be572398d84908a94ba98c2a48a91813b4845b0602810f5dcb6c950270012f65c4b29629a8edc8b93ac95c616e69000245c9d3aec94001e35114bc922351521792fd76833441ac37a45a5e4e13be, 0x8ac8bc1b45a0122b54452f9e4490dc8870c44c813c6f01716cae9c93589849c9b026a9be454541f643dab37737c09c0028e3e46f8004c020a6b0d60009ab35c05cd99b402c000870c44c82145645e0da2d1e30122b54452f, 0x4d50ea5ea46360000438090851591783628c6722d02746ad620cc2a4be916483863848aa3149d35888937d081cc339bd383a9b4400f17d7e41880046e49c8b60303600021c2145645e0254403604e6720346e45a09c00042, 0x6c51a2d0cda9aae63127445448e041d153f065c7a3c2dd22a45a61ac0ae4000cd9205191a8e63e522e4eb254545b9c501e3a2ae4beab90002a51acf82c4fc97e5102f2de95c8004446c122c2a47a8f2454ab4c27c8004b2, 0x45e0d8a345a8c51c9154083a2d210a54d9ace78f6b757e4405a40001924cdfebf2000a2864b756ea000539ed3da000998c97f6e78001234e9065c7a3c2dd22a45a61ac0d20000091528d4138629826fe480428ac8b443a2f, 0x2ecb80f900010e0242145645e0d8a345a04e8d4548629828b4dfab96907ca4ec5b4e8fee7c3fd9aca7999b63a611dc310006e47b5babf2202ff40054d9ace78f6b757e4405fd80057202454a3504e18a609bf92021c21456, 0xac87c82a51145418a4cb9a5e00fca68003f05343100004e21c2145645e8d4548098b40d8ce1460c41752f098833398b10431513fe8423c9f1355114299a322e4eb2548b592a696e4e88a8f938f86c150bf50147a0d80006e, 0x444525cfb3713e27c002234d70ce52262572000a322f46a2a42ea5e49c2620cce62c410c544ff47934614a45ac87c82a51145418a4cb9a5e00fc2a00028c8bd1a8a90bc97cdfc199cc588218a89fe8f1ac4f89a30a527245, 0x10e09ccea4b8c51c8a6854a3c8be1524548f2c916c184ef0652c4be70cae645a2a8ff240a309f7267f09ab9a24e27c0028741449c938001513fe8406213ee68a49fc13e001458cb20c1d8473a52920026193312c20d47ce5, 0x1a6b80000173f034c698009f1064b151e07c27c000090851584382706c67525c628e4534a322f46a1528f41985493d22a474b12ca5f22d0d25ce0c3864ee8a95cc7f91627d7226f35a49d7baa507e1500023506c02421456, 0x9cd15e7c41345418952a1b07f49ca680080d24229a2d9711b52694d00021c1b24b8e410a3119d04f15917a35152024a314d0a93e04fa5e42827a8f4088548a922a474b0b82594be45b0613bab991744c3c1350a80015831c, 0x8243f4fe33777e49c7aa8306c000048a946a10a2b08704e0d8cea4b8c51c82a14d0bc97cdf962833398218a89ff3e1ac4139a2939518628af03d9bb9a1ead3d6a82d04e0010d83fa4ecdc0022f46a2a4a685d4bc9384c162, 0x81c5ca372884be0123905453a5fa80d0205aedc43ccd3da3a0a6ba13fe5b89d48b66e000649338007fc00101084f3a8d8f56b24298a378934534000ca7ae21c0047282410c3135a7423d4213bf0a8000989ff08400231472, 0x12a212f85e04f048021c246d1ca2b4624a09391546e9711b62b99d2e476d165898850392699306c1519b89853a3182397ea03409df82d1eaedda79ed214f99418e835ab959b80052011c238004a093a5c46d8248b2c4a4d, 0xa36efc1917e3a5406810f505aeddaa3e499a1e47431441a002364198e5049a43bf1ea811ad04321aa75b217e25ae19d0a0d41a0009a20d41a002c239599f341c30008d91ca09510084d69d08f525a839a40002de1e83d000, 0x241086279095468b29fb379701297939f000a402504a00006c16b837ad3c99b80001297d9b87a41b18d0680004f0491b0094bf0659b87a8ae93a36216510010e147245527cb71d744710a071938c866d068fd4367f293b8f, 0x41447c8f800894f5cdc924a5e14e9712084313d51a2366f1ed6c21b35a3d49abfb0005bc31a725eb4ba10c7b446f5c0020d8a674a0344a04f0491b0094bf0642f0043851ca314592de18d392165ea6e49252f0a74b86cae5, 0x4fd3153335e71e438ebcda916fec00444a0ca8e60c1273e00013c120087091b4720121792fa0d89501a299d273e8a9ebc564a1168cebfb54e10c8fcd16b43d5df9fa07458a7c14c73483400287298530001343f47e800287, 0xabdb22e41ea83aa620f52edf8e8bfd00041453181302002481d1a5c67413c123848da3922a7f6851feb7b3f4a94b78d324e4d5418f57f60002191f298d69528f53f8efdfe80033b1ca0ca9d47c10c8f94c73f229ad4c4]
private def sub_c_0_2 : List Nat := [0x338518e53800372a4004cd55e1a540af72df27a7d8d15ce45a4d8009711ca66aaf8b31300940025a5cd81cb30e44096849a120eb5d5a0f8b6000b94b82e72cc8146825a3640901b05aff4cdac86ea3d5f920f6fd534e9400, 0xb33b80029004c098000118c49ce2c44c8b2a5d26c95a472e0c0c5b9371a297c7299aabc809161dc48254c632debde664ee3367280d82d700d4c7a8ee0004e62a0f50b2dc9784f59dc000b7a605ea1642f40680a89266000, 0x99aabcc09209dc670a34a93944e5ce0260360b47e37e6a6ed96d29f0b31de7c85e80a890f0a2688ef68dd826000329ed3da00147a4123721c6f9bbcf9000abe394cd2405be664ee3367280d82d6a63d5c039c04c3f176ada, 0x1924cdfbbf70004849b95d7413b8004cd8e4abc4596f4e660654ccc9dc3d67d99b8131511305980abd52f4a9001335579ca6c80b43f3b666926a7d800272df8cdcca3953b80019c28c729bf01b952000b7a973a34bd39c72, 0x80a785133f775e2541300097ea3e604c312c20c659061bea3a728c95143809a29152f00e954098370564027f9883c84c91d9b4cbc0788e480db06d0bf1822565f42a6e08008c42512a0004b28a10730e5fb316263686d000, 0x58cd7d7a9206a64e42ccf90bd014f0bd675e5dc130001dc046312738b11322ca9749b25691cb830316e4dc6898e74697c7299aabcb7a1e5ee0987d08b952485724d69dc729b23a893406c3f4ec62ec66660ea5da1657a8c2, 0x1460024d4cd55f1662607e12628dd6890a2645a4f3561f828c000c82064e4cd8990011322ca9749b48e310114e72e0c0c5b9371a2639d1a5f1ca66aaf92b1607702693d18cce14639406c16bfd76cea03f49a278a7c7d20f, 0x4c6d84c9215c8481b211604c002312738991652944b9706da2dc9b8d11ca66aaf1333607a9468c65bd7a8a3336d908b3536060b44c8008c71322cc624e72e22dc9b8d131e66b3614624d6802d6ea459b905e80a89113414, 0x302c0e764638c5335db13c9351322cc0024045874ae4afb52139cb898f26c4cc6862ec656301b1d4bb42caf5185015122263c304e2388738228c004e5176264000118c49ce394cd55e60691c59898a5e97a4d97116e4dc68, 0x99aabe09405458010a45298422fc46ba51dc0009a0e04002fc000268c51ca66aaf02260691c59898b226b303a993b2318a349a2ee0922c008ebc46d89842982480a30008911341388e8b05d80004cabe394d659153291811, 0x8088b08e85e5b43e0dc94b9cce4e231f91dc00248409510176652da6fc3a48e8004c0948a44098b066ca33c62300011324d4e71c8b78bb1e498129148813160cd94678c40c0044b338519e2bc61f949c7c4900bc3c80024d, 0x1ead4c519161dc00041a8a63428c004cd55e044c0d238b3132394624e609aa40a31dd2e22dcc793626634336336c0c16bb69344f19a0260014c2312738e4abe2cc4c49a3b91310393d18c8c44b33851981d4c78af18168fb, 0xa2ccb9770012e263ccd8b31304c8ee23a5dc8e80097131c4cd3099aabe2cd48336b216833693404896902756240bb800b021582a82e8d71cc9087366c048518f57a2e78e911d00133557c59898c0c2b05505d1cea6548, 0x14c08e91d00009a264590229ce752498e718eaf24a97131e66aaf30348d0a260813151131bd4bd05d32a639584754bc1c3a264df650f992d708b1976060b9d43af1ea789ba9e2001335579212f54d8bb8a8762f58f3197, 0x4c336e164dd4d537d0000097131c132af02260691c598989ce7524a49318e3996f3c44763bd2f5ea8001f527635052ab2223c40011257f3282fde0b1a0009ce3bc5480c179124177dd07132c8298888a6dc2c9ba9aa6fa00, 0x8288026241583c65a6919417ef01af800aac889988004931cd254cd55f1662630305ccbc7d20f240d4c7abf22724099780099aabc45ba81ead4c8b37514624d978008b31302b24a6073a8cdcd59af0326ca29400c68004da, 0x8128a51140c23b4be0aa6199d58e6954d2a6002359e264b2e26382655e044c0d2389892597c732425e88ea97a5e745bf35f4c10262a1bd444979c1c1c2a4548002871087e14a9538131351aa268ea88a224462a454800331, 0x4c30b12ea6a97b2f12ca428390511a11d00078992cb898e0995781130348e2cc4c2a53a8a9a6080e8a50035f8589853448223b3566bcd923a0022625d4d52f65e259484cbe31a1a6be0014a044794cbc0044c8b33aa66aaf, 0x4bb2f65e1535092b8f100049a948a942b4588c61095300094926a764f7218a900099b4c15788b1dccd9640ee001164b9056494c0e9219b8c62744e80004c044c0d238992e2639e264ac688ea9fa6100d98c094013120f415, 0x9d426524c933c42ee0a46e2a4995184358428b1b600089916526c094c0db26ac7381a9251652980f1091a36c00113204a608b29354b9721dc264f12619b5581afcc46d8002432768608b294c424690bdaf80049aa5e162ad, 0x88a22c770a99822505853bad6b909037522c548001061602c00036c13b1322ca4d52e5ca4ec5e4e6898774ea13292649c6e4a4549d6a3646104c4c800ad90861aa2c75a0004ec4c8b29354b972812db13049d93d179398ee, 0x88934438099000044c0d238b313157ccd04c474b924d52f4c04eb6c37a265115072a5110a422c81b1162308b1dc89854cc10fe2c197d53ad63ed721206c445813000a0e2762645949aa5e9817299aabe10c0745892606c13, 0x46c026254068a92422999da5c745fdc628b25bc31a724669344ca9d5eae3d51c71022606c33039940b5eb0ee0011893916f8b30480247242894a4a89908647dad4d11eaefdcd1fa132001bdd103f4e04131ca64732a64b83, 0x2145340041253ae3ca8854436150000091dc9782ea8841a09e090043848da3907a8ad1892722a8db1351999d9705c9161dbb1310a0724d3260d82a29d2fac068182d76f334f6be61d0b80a6c9a3fe4740020d04f048021c2, 0x13f0698d300009c04c128e48d8e100441a3b94405d4bc4762bc6349c8aa3644d93e8ccce96e3ae88ec4c4281c64c2a1d129a1500046393e75cb74572fac068182d76f3355849a0f2f90741cc7c67b263902718b9268b60, 0x60a5480025049d1b8a68000131362a2880ba97aa6cf81dd1592745723a34a93a7435c86a4e9356621ce983331a4002a6cf824e34972ada434abc9ab330e6348000738e01cc0002107ef4c8e8004bc17539864a4eb94698ee, 0x372fc47e1096fe63cdebea0742fe9fae500097e3a14d8ac1e8e646441a0012f87a510179398641dd49e7c13c6fc5f8e90e82a4731f208c69344e45c9e2dc730003d205a730461cc000d2560ccd7573f8d648b398000c0923, 0x44511222aa33855d9f551041a0007d8fd93a474003d326a6046900004e0242a1324971d0ae9c91a4836254065cb1592845a8dc475408692e64e4809fe7d46f5e9a1a1f8b9c2a0002687f8ff00001297c2f0272de18d392f5, 0x3733e17ab7e2fc74982a2a2dd11645a225ce000980a603406800054338518690094be17813a0d5ca64d1158d93b1de881fc348d696b4125f86e67c1d24048340002701341e22c42384a8df5576a20b94000270128a53a49d, 0x97c2f2f57e26e5e500098730092925000150a319c04e3488ea0d034121f53caa20335ad28331c834000094be17813b6c4529d0d749d445111e4c45546b69829c2552f28000094be17813bf1372b9d7a9ac24d22db6000, 0xa7e11dac42951095cd5be66b44d88920d000a448911200009e091c246c0252f85e326f26212a83208b18082d76eee8f6be6000828d59ab00009e0900446d1c82a146338024dccf873535a68993793109d41904587b5dd3e3, 0x47817a45c9f92c494d6be35eb4fc23b5885295cd591226cf4c0005433809e22c1232639ac6b5aa20f28000098ac9412f85e0a8518ce02741b16925c128c48d8e14197d48f2881fc7a64d4413251d717e4fc9624a6b5e53e3, 0x4be09e2b2508b492e092368328f11f4ac00870a3920d0bc518ce58da207f268b5a26a395e9a232dc6a13144281ce6a55cc93873e08753f6a20eaa0344350001459a83500002a19c04f6368835a01297d2845a4970491b419, 0x41a6a23149d49639a2d26f3586a00020d7948d804c564a097c2f05428c6711545a35092e651246034ba10a2393f1ed0d9ad26a6a00020d0131592825f0bc150ce0278b492e6541246c708d419379310980aa83500002a009, 0x600c140e2a954efc6bed2e3cab6e35c684a00700005e60a748382a34bf0651619060e126bb098876d6084c8593cfa03291a304b6d6d80097e4688d0000da194328000da12424800339635ad51041a0002a1463380262b250, 0x350191398094be1782a19c04ef280201c8991652a2db606638d658d41b22e3bd1019a49867af00380026501b81d1ad162db00015004a5f7948da0ca3c3846a0322730bc67013a4b3923991ec6f81d2ad51a0d326639e4c1e, 0x8320e9ac01c000414c499532a000ce58da20d416b02b075081f30000386a0320094be150a302731c6b0c0a0d917278669260f4dfde9bd300097c2f21a1f8fc4dccf85eadf893bd32fc74982c24454f4c001fa298e4de9800, 0x5cafa94403a6b0f4c001a801297c2f05433809c323d3038335069932f2656053c983d116214d660aa8d73aa70380009257d5ce001e981c350191398094be1782a14604edb1738d31dcbd49205360b4b9f31932f265572bea, 0x7d13e16d3f11a61ea4f0fb31e92e6545971495008be80014416b03a6b1060878505ccfc40037e40532a2c9477d0000dc9240a6a22973e67cc0000e0094be1782a14633809cc997932af260f44588506580305ab6a8e652a7, 0x7f8fa000028154b496900004e151e9a0d3396340e1a801297c2f1d27ccfa1579a480755a64bf149704a2cbfb4a8a79819c25b6cf16d8003a5165d02549344f008b297f60022d1474a08ae5b3f100074866a5f0bc518ce300, 0x78b3e1e98004971682a14633809e01a97aac64d15d8d41af965b4b39927e4668e63b863dd4d1a53ccb1940bc7a60000e0094be1782a14604ef4d068cd5b6c162612455e5f8d224b1ccb4a01b269354754f3e85b600064933, 0xc60252f85e0a8518ce44273e11553ae5130e45728000da114228004bf168a3bf14a12daab24c7d0000d42db0c72781901c01297c2a14633809e2647e496a222d2507a6692ada4c77711632ccd98864e6d58da21324fcd8b, 0x33864ec6be6084a75519518429364b12671ee84d69f993cb940001c3500252f85e0a8518ce0275b60c831c9f93cf4ce93e849704a394597408d8e14d65ca64ec6be63f21094e951a34e716d80004e92e091c246d1c8101a8, 0x41af965b0cd1cc8cd0b1dc8322fe1207a93e5fc9338c03800013809aad116adb91000b6c0e0090bc15013be849704a2ca3638495172c4273e8b153c967cc62d72800012071f424b8b2950088278247091b1d25b697c2f054, 0x718e44002504568ce5b38c0001501399341a334ce58d0386a004a5f824f2925c5a7d094115c1a7cb2d91e9dc8322fe1207a93e75cb738c5ca000b796e93eb6c001a801297c2a19c04e0716dae589892e2d25072264d15d8d, 0xa8670c9d8d3f883466d10350178a31fe9332e03d16f6b0f8c1d53f3fc0012fc193f8938b9b5818c7f83139c3fc0002a14633809e0946c466f4ddf99388488d164967a6000fe04241ce84b912d970f4c000094bf169c8ae5, 0x28c09cd401c3fc8a93a1230c9115e5193444836458cd2dcdb1bf8fd0380000e1a801297c2f05428c67013adb72292e093d346c708ff419884e7de4a2393e1e9ebb5860231a653ea3fc00004ae571916925a5f46d0640e027, 0x3fa4e49595f28235ea6bf21214c14f3321200025fcc31ae35c0008414e504a0800927246492816d800293c903514c61241917eb9400123a2097a481a88354c6122692202fc1d48a854b7e408673fc000e8d2e7146a000054, 0x8f11ec8a86a994ff0004bd240a0d318482fe152464b10fcfe8003a34b90a37e28200172b7f4bc7ea484243504ac0005404f114c9a0d19a88a4599cb1b04925cd5794070a30094e848cb737f3fd1dd7286407f159b622b, 0x501582144894c32764f26e4d92fa52a561200000e05428c6701380988b049e519344492ec6a0da213246689093b279398642de4acde9fd8ee1ea481fe8322fe124183a34b887b7e706bd67c5301511c5863337acdac4508a, 0x35888998a4b26a9be215131f633551d4d3fb3e2982ba25600176048072e50fe80001209c0e08a4548da0c8544782402ea88384519398641dc1ea93cf893c4f0d6222884a8d54a9d898c152597da9b1467712b0012424527f, 0x9027f8000909150bd309fd0000700492b4bd2404522a3848d82a14633809e2b49d8c46b1111354de334731417d54c63f42a3f520522a468309dcd84b14666c00008a4548d80e05428c670138098328f0482880ba4ae4ec62, 0x8b27f8e8d2e4669360c0991320000e05404e024452364544ad2f1b05ca228002e593c7f84848a85499640ae5001240a319c358888fea3c3fd0be1550d8fc98640d2e2e2aad0a8a178ace157ae5000a3d0aa150008f131c2a, 0x2e88acdad5d8be88217c38608148c88a158ef219c0be0a4000368520a40004b133744880001311c0880d80009d04c03506a0012291bccf85f2ae622629b522c9580011407004a5e8ff24013c4d497048e12360a86723144c, 0xa3c175441c228c672ab44273e88d5429d91717e3e17d60340c16beaa987f09a9250f0ac04c80004e0704544d4970491b4720a867004a5e8ff47a1548148a91d2c4be1324acff1710cf1593bcb24661a93ccb196e96cd826b, 0x9328cd15cb706c0002a01c11513413a4b8248d829419a3c0262b24e13264c1b4994668ae5b836000672c6d1041b1360cd1e5108f12594606c4d493aa513e0ea14a573564489b0360000242a01c11513413a4b8248d829419, 0xa80704544d04e92e092360a50668f00906d1883d4594672652749e93f131441c28e4670c9d8d41a7e6648cd6904f069cf024d4694f2a96586bc4c8000a80704544d04e92e092360a50668f00906c1e96dc9f7a688d27442, 0x8251322ca369d501d3925f4bd1fc290009ab0281b00004e0242a19c03822a26a4b8251c91b0528328f28f23e06d18a2c87a46727e4ca4e133109cfa2c1311a02289fa4e9921426d4af0ea532400380027812605ac0c4f800, 0x34b599dd109d8efc890002ba264921b92242a015c975ad272881120005744c9b9a5e14c67bd6a2042016bea5c23d4890001ba779c589900100e6ac0a8e515a32a7344b03125c5a89a930450004be97a3f85400007013809, 0xbc749f419b9d644a074e42792da6fce09c4448004508d09349e00003901cca8272ba264dc924a5c44a100bf77e3d6762d82240000e15d13214c9240732a44819045040f817c82d2240000e15d132490dcc0732b41c13912, 0x5166a8d50001967bcd80002e219d7b1ab00112c45456278574e4d25132748e88e989a8de43a3809d0d5322f65cc3509e00081d3909e4b69bf3827113c0012780e0090a912c45407a0f3126d4db9bb27e2b05204f12a3fc7e, 0x456735f2b8e3fc0011c264a1ca021457c95895e51cc5482f0e2003a3de0020d23889a66d1bc879585f4d5264a1d315e1d106b4d78871b0000bf20d2383570a218a6d056116513af60a904d81aa36a6a800015238ed4da800, 0xa0f3126d01a056115690ab186c8d9f84338b3444c9c5000514e29c5000bf015845764c16669260f2b10d800003901d1b41a012175441958961481395d3928e29289905a6c0bf2fc3df218ff45a3368dcd54ac35400283a32, 0x1327e4f05480f12e83a3632a22a624da9b7374892880ba4f0d540e8a06c15797d38ab2c4d0aea5ab481902065234cf78e69d6c60ff29e114001450c96e87f80009968ab228d9ef0003806f89a13400203a3632a6c157c1a, 0x9342b09e1123546da884b89a2d68961851eee01011f52240014aa8b2584b0001053126dcd50000129792fc909d609ccd912a20d687ba0241c7d49e00004e025dfd1b1eac999e35a9ac068dd8437c1528890008ac1480e027, 0x8971627882706c66c04a5e4bf2427591215026c15c973c15289e17f376e75c1bb69ac4480038d7c13589e0009e209c1b19b0129792fc909d644957ccd13c526805109acd69bf0f72240027882706c66c04a5e4bf24275ab0, 0x5a5fcdb9efa0133638b2660b360a0912000abc8a3269b0df9071f53de0027882706c66c04a5e4bf2405449770606aa51b776d2695809e6fc3d67635a38a6dc000ca523019f08e338a00157914659361bf20e3ea6dc0001c, 0x560c9a4d078a27361d49b70000722b08a4e512e2c4f104e0d8cd8529d60252f96f22464cbcc4588426d51870706c8dcecd699b40089000039158452728971627882706c66c04a5e4bf240294eb0c65bc8944281c57579b8a, 0xf00b5580c217b522a61b71ea7f98c8e71ce00157ccd6a67f8000296946dc0001c8ac2293944b8b13c41383633614a758094bc97c3196f22522e3015d5e67bc169b799a27861500116df84dc9767a3d6761936b471489000, 0x60a5fe45c600f00b5692e7a983dc89000039158452728971627882706c66c04a5e4bf240294eb0c65bc8901e3a25f5828e79ac576074603161e4d82b0009335d78e700112d2f25f920746ae97d8b13c4cdaf371a5fe45c60, 0x49e2280002706c07004c560a4228b78634e516225cf14be97a75c9033639cdc9240a74b8902f371a4480f20d53c0b6074608d05fcdd9607772699a0bc160cf0290000a74bd738f77a27d5072ac3546d8c2cb841a00297924, 0x150aa00006e2ecb89368008fd09113a41000a78921b90a648056a8811497c2a24f9209c8d6a1aa5d275dd9351a32687ab27668a0c752415b055c2c0ea0000b67646a68e2f12080093b2793911200116a26a501ce0022c44b, 0x77f25ec5d101d40029792404e0d8048521ce66c0e08a4e46b50d46226b3ac7a8eaafab940002706ca78921b90a648004a88038148450ea80f41d1b1954834ba2849005a17936af9034aa2090f777e3a80052fa2132467b22, 0xa5c079ddb055b00c416c5f1d40000e0094be74a03a364829040047f8fc7494080024809c1b1b90a64800485215aa229781c1144487399b5ca1522547f8fd01d2852ea0e8d8cac998a1312090695027266d1571d53b28054c, 0x6b4421728001d409c1b0090a439ccd81c114a064827235a8680f1d12fa4d647cd81eaa0c69aa59f14c16c4ec80c425ad3093261c22128100009c1b0090a439ccd81c1146e49252f0a6a20752814e46b50d1351eb5f520c90, 0x4a090603a4ea0e6564cae5482000750090381484511204e0d87399b5021752f24e80f41d1b19598904a6d4eb46eb964fc99930a09159dc968f95c715d81cc6526c505020020d27690e5f4d83190000d9391ad4344d47aa83, 0x1ce66c0e08a35a9c90d1351eaa0c69c629d6904751125cad6a83c4588426c21d1021301ce125f4bcded40c1da6117d412b0158c64003236793c94f3d6504000ae9c96f4e10992810000240e052114448138361ce66d40a5f, 0xa901e83a3632b312094da9d6264674d66b410e8810877f3607a4f83fcc524d0796a8148002411d409c1b0090a439ccd81c1149c8d6a1a8c44d675cd81eaa0c69b193265e4cac4280e1c12fb3c54a2798c80004e0d804852, 0x12ea9883af15c43306600004e07203a3682465625836012264674d62bad68ff45008744194bbf9342ba6c3e06795280d241000150cdac889b190c785e1eb3b136d253723a80002706c0700485211439ccd9121d49058cc9f, 0x4dab880052f2486e4734ebafa9b4c7cf55e20001381c01215203a368246542949f2dc75c1b4e79f0904734eb6b5136325100bcefc664ec5c40000a8cc198000980299d0a40ef0280dd30e5fa8d028a884301855c0dc1c2b2, 0x12070138360a527cb705489686c752e280e8da09195a0e75cdc9240a6a209047f0bc74978afc764dfc0d0a892f361912f100009c0e0090a901d1b4120a512d0dc9f2dc75c1b2e237249029a882411fe2505e5e2dfc7acec, 0x49c8fe561ab8515f1e1a5794659135b64880430860000a912d0dc0793e5b8ebc4d54b1fc2e92a3a2a5e285302bac65960ae690000ae9c964ec640041a4ce98902a3f90d33e5617d356bf218bc30564aaacbb267133495000, 0x2dd01e25a3632a86e090ea5c4bc4863bfa20d69720e66fe3a80003693e5b82a44b4363aa094d81ead6821d10690748bf10c8353e102b862180001b49f2dc15225a1b1d43d5ad510824178e90cc8353b133a6240b12a2bc64, 0x4be97a78c9003c744be964384ab275cca602ab0004565b6fa8fe2a53ea839561aa36c72e5c2ac001308e59cb00009e2299377f0917e03a2c80010da7235a4d49a80089a39d2fc568969c8860000a409c1b01c01327c2a1d7, 0x326815ad2fc0874408484770d3e04f360574db15d0000f01e645b6c0003a82901c04e8d8e12f1708576073484469ca2fb4a00103a3022369000013843546d6a211935e200180c539d8b88000ea0a40701380926b1622588a, 0x32a9c8d6a275cb049ad45650722d92843a2039c6992a3a27494bc509df4c0aeb2c6322b8950008350911fa674c4175274ac3564aa1457c4a095e5912a00009c1b2ac1ea3a804a5f4bd1364801e3a25f5714eb6951160d424, 0x6c4807501c013116094242c864c713b292e388000369b03d5ad043a20425b012735adb22c44b114cd58a4eb1842f64e50936e388710000bc07a482ba000744e94905580007505204e0d80e0095593607aaba80f12e83a36, 0x4820000481c1d443013c0746d04a758521d634c1b19b1c539d20cf82540007505204e0d80e0092546e49252f0a6a20902ac5743891b1c200956cb213569140df5384a20a8c67c423263880002706c3d57134a9d659000027, 0x38430cd935849018b24ec0b055d7280046c89e122e2000904138360120707510c3369c8d685226a3d541c072548d913a888492429712a00009c1b0090383a88619b4e46b4291351eaa0c2f25f80e89c951b95109b6034ec, 0x61264c3844215a0012080925497a480ea4e51592782706c0708619b35a1489a8f55066e49205315b4b8902e25ca425ad1932f247e22b842c93282c1570b0000dc82706c490299204820249525e9214b8752728ac2b527852, 0x120702c08a8acb6c7506389697a034ec5e73587aae39b097c8619b3fc2b55b90a8e309090214a2a4a80002706c0240e0ea21866c710524369c8d69359b03d5418d31d64a92f0587033e14f89e15a42884c240b000013b5a, 0x11596dc4b8b066c7e8eb2c87d5071aa36ce865c12c2c80009aaa57de49029cca240bccb20003733e1c09350000240e05889697a030ea115158318525b609c1b10c3363887acec5c63f47592a3733e1c092a00009c1b052, 0x4bc97e2c02706c430cd8e283098e144814d84a8b2241418838808c86c91b1720e6404bcdc6a0d3ae0b63012a00066cd511436c2025c4b22589019ccbd976db135bc54188300025f9f0278fab1c41d269b61146acb6a38a41, 0x258000950ea0120702c08a8ac18c292db8971601383621866c710c8354450db0809704b19cb6c78a7e9df9933211086400089716107101190d92362e41cc80979b8d41a75c16c6019000075009038160454560c61496dc4b, 0x9c1b0c81ea0240e0ea21866c2c44b4be148454565b618d71cca30b452764d825497871354934d80dcaa55607ea668c2a002a04dc976f6c28e29aa00135816b8d8c075cc28003546d8404b82586159cb28934db26b354, 0x482c707ac9a6d8b8daa4ca30a3200012a1d40240e058115158318525b712d2fc5804e0d88619b1913607aae39944b1b2185354db0c635a41842e22b4a21b1b06400097e42c85800897160fbd049d404aaeb395ce2f55820c, 0x1900002901c80f12d1485800009c1b01c0121487510c3363882c44b11497e2b2db0c64a8640fd1d6590849359b03d5ad0ad2f26548faaf99a220900520003a80481c0b022a2b0630a4b6e25a5f8b009c1b10c3363227c09e, 0x77f36021a2291712d2f4581fa3a88612a41ad15ff49a1580689e557a723a8002ac5745f6122d82133b22512a0006e67c1351e8ab267c1a4c4430000c217a7f8db9353963a80005203809e090c84543880046289916539cea, 0x6b5441dfcd80860240e2741151583222291712d2f12371b358752e39d91289e1b99f04307a4cf9a0989cacab3223a80012c3fcc509e000934db1aa12c0000240e0524e822813a2a82448dc695d8d10381b4d688a64dad510, 0x93a9bcd61aa001269b63a91f944e4f16400009c21af16b5114c990c00014813836038025152742471160944b11464d1125e8acd6a45c900c810e883bf9b03aa75c549d8b8d798fd9ac4318b1fe1d4000138360a48aa22993, 0x2fa93c0001c04e64cbc9950e026dec33d02c418004e520ca386f8a71960580b00004eefdf51794820026b1fe9b0b00b220c4e61922c44b114b123881e240f448a1f541c8300011d1a4830001fe62cdca6c2c08e259162064, 0x81c7f9060ada209048324f3846f622a2293b278890ee2123f22c44b1144aa1220d70285056800a201481380949e88a4ec9e1dc426034184c680c8dbc37db59cc24cf63d5652780004e0da6b01c01341c4dc077b07c4903d6, 0x80d3b04400015a070290ea1900242c25e04e0d939a2935c4488ea224df1166c1c25e2e12759c98a8c5a9c4ec55f3344f4ed9fc1216112a000070290ea190024ae8ad8a12412f0ad000070290ea190024138369ac6aa7595d, 0x15a4a8454560c8bcc441aa05b4e23420c15a0012f4908a86aa7629e418d8d8b1d81f84902996013d3f99a20c00124286c7ea9b4b9060000381480488a8ac191798c82181612f0279d6e34de888a0e6551135a93d44084a41, 0x3540d56201e0aeca567981100c0840000934db1db114770c081a8350011c4f62cd934db1dc3002286a80016473d33638ac42540002900903822a2b06415b3e0dc8ea0b0978442f38a9536760880003a82c05204e0d80e009, 0x6b44241280004e9068835a320839b210106a000294560c81601383603802412cd8483441ad19531c6416eb02092094004560c8202668c217a0d5679b704a0940025e921150954d89d820157ccd17a0d5678490aecec95000, 0xa2030985106000abcbeb23110001ad51070cdecbe88000016013836038025c24d67b0418f8baf7ac5f41a80015b3e0dc8090b097a4801c0a43a86402706d160454560c82226b15d81d4e23412a9d60941acd89d841a25406, 0xab15d17d60a0d4000090b097a4801c0a43a86410c04e0d8569b99f009539a2935c449111fd4df1162109b9b07081aceb8a93b1018800e0220832ba6001201e54504a000999340780f000096520ba5cd83c078001bdb23, 0x6d8e35a2cd699a279069c56f6418002af249442034549d6c99a3cd615a4f1bdcf81c6001488e315a0024ea833582000010c0121612f05204e64cbc99531d109418700c80d41e3602482201e00006c6e67c32320d3343b83c, 0x5c73b22a4eb20cab15d17d06a549b63195a51a0610bd3966dc12800038148750c80121612f49004a0f013b5aa20efc400644e6b8e764549d7128450369b0430719066c06e67c37b70c6f66920526b2acc890600116288181, 0x6c3d404a5f4bd241720e21cc506aea41a2007222c243260e85fb8415033d011ef9f00c01800014e0c0180009d0d416b0300600013a12371a320000090b09782902706c070750c89200941e35aa20efe6c0804e61922c08a, 0x4e8a8b7445916888180001c40242c25f4bd2402902706c0947aae41cc504182739ec34812800038148138360121612f8255c8388730c84bd2422c08a71a604109bd06abcc18236008e1151c0e05af61eb1f10600002c027, 0x828bd83c0009cc322e35e634c180001c40242c25f4bd2402902706c070128d3060348e8d2e4283a84003c4e6190b7b5a5c712a884ec77e094000f54043a8000d38fc5be2b0801143d4730d21a400139cf61a434800052, 0x6c094cdc545901cc714900a4070e8d2e428d8c754ec061158450804e8449110800001480481c04e0d812ac81c41612fa5e920746972141d466e2a0736c73b0184561148a599ccd88b1084d9c2546dedc1ced0780e9ed080, 0x93b1f8890642debcc860000a6490dc88004e0d812ac80e61480e1ac44434683c458848a951bbb9db268242c220c0012f25f8a8d8d998f59d8abe6689e0611584527435c44a7b3bb9344e961381042348000090b09792f827, 0x77615cc0b6c71ab18731d82f60000e052a706e41383604ab20cd8731c40242c25f4bd241152742465ba22c58114e36340e62c07619b22b3ee4a80008004e0d812ac80121612f05203841a4590c4e85b8452f38ac19083000, 0x224190454682f664cc719088ac151605760e5ec0000903809c1b0520b00943999b590200691060a697d2f4549d8e781692a22422a3449d8fc5bc3253881d5747117b384011e78cfa205ec004902c014c921b97640acf02fc, 0x4bc97c1383604a66e2a01c0a41cd640801a441a760532486e47139e05b038bda22a0f1144d9c2546f3dc25101ccbd1853091843080000903809c1b0520b00943999b590200691060a697d2f4549d8e781692a81c4924849d, 0x5742000d1c25f8348000800121612f25f04e0d81299b8a8b20398e20a4070691b924814c834ec1842798b0e62f664cd51bd68b269b63e07760b4950c2000aa1f51aa00009c1b02559007283c4588470951b842f600004858, 0xea348001931a4149110090b097d2f4901845f55d08004e0d81299b8a8b2039c245f81201d1069d8d8df50532f4eca0702b1a4002458090b0978612ba10009c1b0255901480e106218bc0b71060000242c25f4bd2406117d]
private def sub_c_0_3 : List Nat := [0x8fc97e4817d37214d8b08a358eec1a8311140012fa5e921274890642df1604503517b1a1b63342c0228000090b0978612ba1015752f82706c094cdc545901ce4805203864d110d20088aa4e90c0c93b01ab636d833d69510, 0x14d4908270014bc218a819e070128009fa47e8401c0000241381c06c1482c25e4bf240710250e666d644541003086950788a5ed1517a1cc229b1cec17a430241ac06a0240046f1eab229a99c9d93b56e84317a0029c25e, 0xb0202602c090023187100050e7e0420d21a40014a8cf8385a647c8c2d03480052f19e308004d18de2289093719ad3c5e8008df1ccae88a000a8c2c445100002844c10b0000bd17c06d14530052001142af03600009c91035, 0x19007c9d3267c1334b400044541c95444012709152a38984c87bc07709606759c90613b63a47d15297cfeb3347280e6689e85a986671680002726c40c254000341065dc350910003641a16b906001112229c1100e1276cca, 0x2d0000b4222a0e02622c4681106854a269824c9028989db01e3e8560ab60509a741909a62c1694a2aae372532d8000fc16c2d200111507254024b444588d02054a269824ca76c070ac156c082e8a8e112f9a62f26f63eafc, 0x84697a03c4b4525b00048b0122a51aa2693a5b8645819dab742197b0000251b1c24551324e9122643dd130308b112c2b055b02945c246e5467de2122b2d800004a22a0f110b416c3848a951c4c2643de03b844bd6063e830, 0x2a507c1781e7ac5a0001682d922c04c08835090990f740a5ee11c459ab360dbc074be6a8860560ab150d500091602514c588968c91825f3544302b0558dc6dc002692dc988644cf9d6cce6689e99c6a80016c8104c87b97b, 0x5e6af42416c0004488644b0ac0b92fb7236e000b40533720251b1c24551324e9321ee89818004b020b9c23680866a8000092d05b0d52363848aa2647e93a448990f744c1901816f8960102b055b020ba2a38471a97cd32a3, 0x7764ca4d384b02b0a768482d0000b6222a0e5a0dc85324834404c0888b118990f715289a60c079da15ac082e190dca3ea5f354000b40532486e404c8b2d86aa041321ee5ee11c459aa64e6c3b215125cdba742465b9c6d81, 0x36e0011b4078b513678a334992da5bbe50d255cd500046d01ce10090ac156c0c5a89b3c6adc647088ccd324c8b09c821aa396c6b50d44445ecbcc9b5c9f05b0000092d06e4920532d86b1110d1a0f110951aa3848a951c4c, 0x126a8cdceb70810c542a35bb112080a932633cdbb5939733560c7105f07cec0009f1111d7ba59920e8e5a5eae305cf3d6276260ac3bd91d0d119f5663960020341847320618c2a3cd315d89cb000abcd21a564cb064801e, 0x99b3cc178ab8f2cc96d9fd00105e0841fac470c1781e75ef64f39f100105c02043546d3e0841fac479ce182f03cf64f7800008dcccdc07abae1021aa35ba33e0841f36ec05ac82f39672c004ed5ba10cf600046cdce039c2, 0x8dce6244c1eb36203d5d6027bcf8a2391727e6d4d23faebd069e78c1121d89ad03c831eccac3047bc00417008ebcf3bb1ab269d064ac3875a5e84c941a0020b80489959931c53426e95979fc418002601a734e00245853, 0x46e8ee169f100064cb423680f575b9cd81ea5b0ec44c354708049cb4bc97c2a4533df22895c8950072c004070128e61448148890a152668b09ea591f74567bc003733363d66c407abb5c4e59ef34869629c8aacc72c00417, 0x33684cd2bec6034080f47c41c0020bd664c714e3ca1334afb18081e41a001b99f18883d603a5e4bf14e452034730a240bed48890a1543a3892f9334c58c0b8de19c708e1c2541fd2868300029519650ca1800194f7cfe800, 0x51c7b8f700064250920a4f3ec9bc000a73ec7d8000c9267005278002ecdbd20800986a38a114200114eb34ac8312241d170362df1c450e41a0022644444727d518046e666c7ac07a204290620d41d06023ae35b26b506000, 0x4f471e593894665d25896c0007c62644444727d518043375760ba0d426695073013f80e937a634fd1e597c2f05e6a6693b775879d070004146a4d480034a84e5642985d34d2d4d28755392026f4404a6b43ac49e7b937800, 0x1239f7417afe932154d396c9713ba7994c7600044d8b4e30e59cb00097aadd56396000e12362d002603b73abb3607a96c354762261ec15272e222a3446e124f9f14188392f25f8a72291cc289029112142a97c99a2c460, 0x97c2f5254da6e50600001316a26a0c4be39c2f407a0e8c915be596c771c7581a4a9b4dc9dc000026474234982a51aa2f3eef94f64b6b02771c720c0005a004a362d8925251328a716a26a338da72e471d84988be5b16c, 0x23e11c218a829833dd92f005e1500016c8104c87b8092d07702b20c9d741ccacd59b0a0eaea5e8492405faa80ea6ddd905305eb05418002486dcdb8009aa2a24babd9380695400041912d0705d8feb8941800a4a9b4dca0e, 0x40b01db9d35821360a62dd1520ae22cd13265a000043a20e567c21327909225109298000049682d9020990f73b81582a4231528d4f60540005b2041682643dcee4eb0121590628380edccf655d4bc1526c01a36f09248384, 0x820024af474152dcc7acd880f574334d13261c0f896c506b3e6920585b0be55a7e50600155b954be0ea0bc064de9fa154d34b90e6a7159440b3c001563b30b5418009f02798496c000150330092bc4e20441a2643dcae958, 0x8f9405bdb23a201c268a830002a4020546e6b207acd880e1980495e270576082a3507441692e51e8e5667cd05060027c21327912a031095ca002692059572a90e42f98936a45a2393ab3d6900095736931c9e59e0002a15d, 0x39716a26c8e46693236cb63b08bcb40002d07082a0660125789c4076e73607aac8506b7421d105ca3d267cd072b428d8d0e710a0c000546e6b22039683841980495e2702a40228389914d1521334ac05dbccd05f62551a23, 0xba97a0d195a0e99d7b1ab0692b0d8a6270527c742274125f40d2fc5060006533e92e824000ca7ba328004e814e0d01a0008515f12b95b44153904cbd2b600098a094120004215b2b6000048542bc5a141a4a26513229a2a, 0x141e6acc446d0209923584697a258090a8578334d88345610295d8e93ad1fc509f0aacada832253682e9959586c5c10e82fabf00d2091220d162ccd7642a24bb244120026acd84122fc7a3d0150824004f84528d91ac23, 0x150330092bc4e0b4235a0e8d8cac239ab0220d4d81eab209915d2b08163a23f2b71297144b4be53155cd12d925ca60002d08da0d408012150af15d8e88fd0295826541e6aa358461992f05d1993e15595b4129f8d595b, 0x23e56c0036022cd898b87e0ff2d4ad8008b13a928c6d2b00013a1ae4e718d97a1a2980007a8ce8e6338000090a8578a60568e85760444c8a68d9151cb8b51363248e466930d246d3ef2d917d7f3b084e2c21b35a9c997854, 0x2ac13d7703a2d00000495e4bc694a61588e656cc71ac93a899f73c185544121a5b9a30fc0215b001165290092bc978d294c2b11cc9c3a093456c7e32f44d05df71564c6996154d395890d2dc2994b0fc849b138401268b88, 0x2a8d2d101554120008298936855400295986554aa4a72a80000495e0ad1d0aec4d45504c91c731ea4849c05431c6b093bb09162a0b40a944d1d5739d8a14e1a881fa6b24d4749680009a5314cf9a4765559d800105df73c1, 0x8e85752f1a54c1134a61588e63d66c1212b68aa0996841322d1144544d30597c793f4746970f46f70c0bca1870c5a000131430860002602bc57639a098569a5311d890f4b9048002bc57639a5b4e29ae154bb4088eaa7159, 0x2d122e3b96e5cee3c749fe62c9c8003315ceaad30d602d00000495e0ad1d0aec731eb36090d810a89812f1a589a530ac1688c715d151234a28264ac8b35888a22a2665f1e47ed133a2d81a2915178c5c8a8000a8024af056, 0x444cc4b42f1888b9ce91c2546a74908000124e20c9682bd04d78af10006b11133179311573ce644d3042f32f72a7e97880044c1eabfae20009d091a723a4a0cd63315cf39c6993a6a89c80048b8ee5b973b8f50600091a74, 0x125782a4078329284e1324091cc7a9218b5134a3be8afeb7117d5696c8acb40000125782a0568e857639cd81ea45603c194084862d44d28efa2bfadc45f55a5b22b22a0000495e8e857639d6c2a9064909384e518d7149d, 0x9542a6179b15ba64c21d11710709850006e734a67cd01eab7685043363439c417938544583800013135253735905789c3025cebc667cd05575c454add087441cab0200113697ce98eabc60acda988c08002373b2aad78800, 0x45404a4a6e6b218381a1525a12f0f59a4c28d28544c04e173b39782cf4c9d0823ec28004cf9a0f06a919399b0bd9c51867a0012f0a982e025253739a457a8803a8260126899385e9bd0e33900133e680094948eeb8d60, 0x4c00249c44d494dcc7aac86045760830a672bc667b3d9a0aad8100047e8ee5533d0014bebeb3900134902ad28572ad2da1c854c28000090a85a13044d494dcd640f54bc454af158605349838a961507297cc49d336a3ab02, 0x34ad218125e04e4e02a34a3fcd909915d6e7041851566d0d9000043a20e55b40002acd2c949560004a094ccf252000d2a5e4c11cca64d82b0c59253640007f9ac9938884a838309694000dc8532414fa37b480005a0d2854, 0x24af08a9b03381385422a5a12f1a5604d9074956298562af15b45482645a2288911454d115921c0ab0000502a964ac9000024af0278c656cad8002bcd213008a9b04c8aec748213ad8550b2accf555956000024af168, 0x41200160b26b025a00012455eb0599d813a4c98ab0000a80249c15e04e338454d82ad3e14f83e3fd01d253163a456c923c92c464c0d29d0862a268827000024af08a9b03389c0273fd01d253160a8d21a51620860695395b, 0xa610864257f56e138549e305cce4cc2fb2f21c2b5956000624cc1980000254fc074940fa7c1621535fd04b1689b336980481dcdc99882e9172757816e4120027c29f2c406804c07494558e92a70862a0b44cda60d42ab193, 0x60479dabbac238a7c8e00002a471de91c000d2db34a453ec08000172624014f80051c7a0f4000312668cd0004088e9a5a090015b20ca04330d2cf180004e15004cf853e0fa03d6c83292aaf09c2651cc7a9564134be97288, 0x6c8dbdba1e66c8001c4374150dd0001de7bcdd0004cf90e6c9b780030860a43b6400029cf51ea0005e40d1c2a22d28001328e64718511c0014d4bb99699ec28000533729287a92451078d303724130aa69a5b33490e5e9e8, 0x9a92adc00000a6490dcb396e466dba000510152970532486e4ab0092651cc7a91c6a60b9a5364413066154d34b690d811e76aeeb14fcd494a470001eaabcd910223a908798c13747aa749b2000408555ffb740004a60ca60, 0xa5ca208e4076e69826c0f56e80b8f60a982e79dc027f85534d2dcbda9ce2c8e0006e6024171e83d82a5c5c4d0601223c91d5c6d94d738b000a494a3656ca0006991d5853f88e8004815c65324f6ef351c58007fedde6929f, 0x89b0aa698304b71011549d44498617b8000002603a5e6e63d41382e3d82a60b9e7035360d28544c0e011da7f89b0aa698304b72f6a738b3a2fb28803a6b9100c998e45401217b6593adac8d36b000558138540126e492053, 0x783441bc800514325bcb7900002603a5e6e63d41382e3d82a60b9e70346942a260238559b58e97d80e9c03ff9a533e6838b3046c655a1c85534e17a5b327101d8804722001c2bd9150e2c004074bc7b054c174c00251da7f, 0x4b49f9cdc3aa9c7b92024f9a543a55b91001334549937834401d4c96b93cc74aa364d04e75b9b0002a6b8c17012de53f4a68529012203a870f04c9b790015c4cd8f50a90a92dcbda9c7b9204a649f3526937985e45cc9b59, 0x392530ac14c00026d2f41c82e3d4d2a603375c5a98e97d94401d26f4fc5c617aab9a49bc004cd9e6ccc3819b69ef068839b000dcc7acd880e6952f0544c0470ab0270120b8f60a982e79dc8ccd582ccc17d7152f625bccd3, 0x4dee700013a27722d37800722dcc7acd880e6952f11c2ac09c2a0a9034530c9bc1a200e9ae0e9006d3e9a97a2b0c9a6694c000d3deb17a2b00000202b00600c003731eb362039a54bc9822244583826d51b847369be3a44d, 0x76a001c1bd6150e88000e93a4dc9cf800139579254cd666980e956c8325a1932040bc0bdc8c84386e7400029088fd1c880023809c2a00980edcd304d81eae44a61ec0ad60626b3399adc874b9c37ae0deb0a8298001c53e0, 0x79000239809745604bd3bd79f440ac1938881c08f57954ea7454c4d4bd115dc22a2b0000542a76f6a7626a5e7708aa0983a57b32696c4477a001dac63770c0d6836c7700003203f770ee000029088fcddc00030248c10b03, 0xbaf02734c988af4c0017a790ef5e7bca4c097a26bb845504c1d51159264c3844477a000ef3db794000a61328e63d44e009abc9288e15604e151cf958790c99ce2af37b134a3a607d1164f18eb6304b0ac000013604bd34a, 0x86664e6499777000209c3f982f60003b845504c1d11fa22ee0000272982708e0542ac0252555e264e74ac02e3d4ef5932af7a6e0de50a87ae000a64194080242a0272ac471ce95805c4ca3989c2f2068e134a59304cf1b0a, 0x335134cd00004e5304e11c0a855804a4aabc4c9ce95805c7a9deb2655f1cd2f3b82f2068e134a592c2904c2a9a696ccd4bd3d06d64bd2d8886680009c64cabc0485473a4ca39d5e7062a1e7bb86148261525b486f6151c44, 0x55e6d60cbd3412174b10485c2bc06991c000825b22090005304e1328e63d42a19a3a4025250e962cabce88272ac471ce95805c978dab0a6c8d28da8004130a92da4360479dd63579a4a7e6a4ab36a0000494c494151eba60, 0x7010a5b4cac9a67d9ecbff36334a559560000248e24980e9787b0270aa7b054c17acc069098544c0dcdb59e71d2fb01d380852ffe69cd2a1d2aca600004e150049562385312509c2651cc7ab9d2b00b8cd1d11d27498b44d, 0x334f05a8d102380008f0709e66680050e2e0aacac0000a73359999b73610c8f34f2ac0000491c49301cd2b731ec150a61561d2e7da999b298000a600923892603a5e1ec09c2a9ec15305eb301a426151303737d94401d003, 0x146dd4f699a1292cc4a00051c7accd00005f1c64857f4c0558003734924ca3994c000150048272389242a8f680edccf6260426978d2cd815359a0b94c0a733599ac1ae20be56297b120acab1e76f334cac4ab9a4aac948d4, 0x2b60002a26080f0650213201292a6691c55814cb415e270690adcf84e51648b25449b1b9bacc73344580000999a1508e2ac9b014cab1685905789c0f552f242279a44c057603d6c8335fcada4a2a8811f44f84e51648b254, 0x5e2aad9e890001164484ea4cc7ac0022a88b0d5111d8916760001d999f340ec8001a69bc93b5424e0004a05423855930116afe6d40000999a1508e2ac9b014cb42c81ea98203d6c495578aa3e822c56c8b0006631dd3a112, 0x1215c555c8aa33348c8a6385e4d5113251200002a009239335564d80a6558b415e12845a2a24a80e85225090476ce155c8a9a546131c2f8548892da5893b0fd150940001500491c2bd1512540742912a40c2a3b0240f5a1c, 0x2ad33429aac0133607a9682bcb222540636b1512505680e850481161200026685312811d6eaf9087440bcb7b22c00166b006d82500005401247266aac9b014cab1682bc6d62a24a80e8507a85656e4e16444a24e7668a094, 0x21238db430722c0004811c80d306250a999a14c0494c1eb3602a2ac495578994544c147d521797900bd9334752e4e1640ad37869093b5d68a4d5c78a024e002668530a8471560092ac2426ab73254924b408a1200002a11c, 0x9030a893cce46ea0226c350609851549d2ac00267caaac05609380079edec54116000024a60f51202a48b2490aa578f609000024054ccd0a6024a60f59b01508e2ac89501a6092780e9810a454920158cd82f582b748b1d9, 0x2ac15130454336159254819542a502b073d6002154cf9a00242b23b67b2065534a982769c41d80009f90e12799c8dc938009a53391b9b50002400494c1ea1508e2ac492154af4073d89810a0a90352429711607506101a39, 0x414624dc1b80015362a2133b00008e15680c2400494c0a89810a4543366d4c8c8aac0760c8800012530480544c08508e1568a86d667cd033701a252ac24f0aa17cc49b522cec2ab3227ad31c9d64a5b9c0991000024a611c, 0x1c4002880d21c53460640a11492469000888202880e23d75d84c20949292a2a0e2000026051eda550bd0480081306d1f1ed0011104041ca8f05ebfc057dc60124c2a85e90e1c12255a644ec3c94b8d72531173704d8f5800, 0x4c28f51e25b00400203c2c86e976734c109889215ca507c17153c4a1c8915779f21b696c0029150e36c6d8002601702e0009d0a402604c00051e2d44d4992da5ba2d41200204bc93d62fcf5800a0b118711eb0008d900b94, 0x5c200242488470b34002ad8590e92e2720014a8f6c2f3d60012480928c6704d4c98894b4380d2a202f44046f80602e390cf496726049ebaecf1a24cf8a60b597a01f07c0bdc19c10048923d0ac376ca4b749e8fd43504c19, 0x134b4690bd1010668f8086b08f104a2490a1923d0ac37682d948e52dc5ad9309f16c8f59525b5fc61004000982131539c12f10ad78a5d0490b17f0000500557f2f100082da6a0b000a5c04c441009813945259a9fe17922, 0x78d3e16b2f40100be270020000092494633826a64c44a5b440380bd100f25e34f85acbd00fccd05eb868f80838292c0e89f64c0200007353cec04f800992269e4c440e144124946338f1a7c2d65e80bd4bccd07c07dacc49, 0x49292a2d45339723a0badc3080020cc0799f582680083634391eb823a407e0444c4c522e6d4c4889056132a355aa9004a2a1535b12555b82e5ac004aa9569f804000a2026a64c44a5a1c061080338519248090047ade4d76, 0x8293983d0005010b11ed0e70474a0401f4b68e93f45286e96673438979311434db9bb37e575044f696c0050e704a02161d003e5fabe4e688f0dd519c198ae1da5a599792e4ba25b000298e81d00011320441980e0251556c, 0x8590d2be25b81104ce94e6722179350008329fabe407479315519c1a3ea742617e3a1051a5a474809665db899785d12d80080f0651ed0e5005acb83823a407e262629166121625b55a9013548f91c39e4f87a8ad5b124d7c, 0x320640004354647a09b5e9cc4780001728a3b47680080f0651ed0e5005ac3d4ac98a9f935009309578e93827225509e8d40bcf56668902d0df85b3c854efad9f843151325a8c440e01e8004195001ea5627e80e8f11ed0e, 0x23d39a6084c696171539a32f0bfc3d0000500557faff000414d19a300101c049844949a9a5c17348f24ad9478b48bd15cb64d4002038094946102f3e823d11218a229cc89a09c9d4549a80005e23ca9cdf81923c00036cc2, 0x2b4b915b0009cb3003786f00109e1a1a24ac16c1226a5fe000140156109a80028b344688002fe826a8ce0aa74b60000495b49451e2d22f4572d88f00083301d4050e47a1e8d88ed9593151e27e4d50b21a57c4b702209a5d, 0x21c352734c1098da1caaff99208abb8b32b48fa1625d3461713525b0006914bbc955e7483d41980e96e23ce698213153aff044acd1f42c4ba68c2e26a56600011474386ada883681c8acd78d5a0deacc002d70dead85a326, 0x386df98380056cbfa1b2a3382a9d8100088f0866084c56c9752b43e56c002524a52eaa1035aef56c002742900d61ac0008450e5d4ba80004808a562b30001ea441d282e5ae0cc0798a8f10e34b722691e4a9723c96d59c47, 0x9d125e344e3c20bdfd217a3885c000e042e85c004d63b2b21952af99aea1838004b65ad811b23052b1810004b6acc3d48882ec0854b07982a9cbc9c25e2c0800407013579249d283304dac1c2238a9c218a85473fe194d1, 0x856c200016baff01e041d242e026b6249abcc0a09b9198334850aa760ef21bf2170010203d42b4ba748b5d7f83301e161b247c9fd2db0286cad9c8ce6982132690a154ec1cbc2f1ad4f1296a1742e001bf32d0e6a7a88d81, 0x42e1e8b5d7f012612b61d24b6c09843916631a5a6800662ad8e0aa354ecc4000a9384a9c218a89fed456bd6a662000b587a910749813911433492dc1780e4a4d91966552b266aaf78cea2af1383ccdf9c5bc856d0b0e0a5d, 0x3a4246acbd575816c2d8005fe08998c3e3449582da6a0b60012e9a30b89a99880069a85cb5d7f83301d0e4d21431a58423a4ff14a1bcc154e7047244462325e6486f9a2e4d840002d71a60ca1c42e1eabfc88610cc584000, 0x56c16c002a39830c90b8000f45ae0cc0742e8e82d8090b60003d488604749c8a170001e8b5a1769ac202dc88604749c89a20015fe0cc074749f93fc5286f39a6084c54e704724448420bc2dd7892f325ca93d7ec16c0002f, 0x86cf1a5d9b24ff3057f3c972228583b93a21325968da16e96c0015d392df8d10000f55fe0c9a20b70213527e4b616c0042b86d2b26084c4ff2112b4a19405d435a845de9a8001a20f55fe0c85b4392b13fc8842ea9ce11c1, 0x9f0d412d800aff0660387a0b64c925a5b56d2224723a4fc9fcd200986ef1a7319c03f1d0d105b00092c991d234557804c11382a8d53ab600101c2da4b2641e8b5d7f8330ae0d25d48c748d155e8e913804a3c33895a1643e, 0x888201a84f80b69827a3b28a49c8e0932496724d13c682807c3a30a5d29957dbb15fc0902728071133c9eaff00106a441c15d8dea2a0c65fc0020344a448ad8000c288820237d5e8e8025259eb7935da274524c0a902d82f, 0x17b110402a45d2b59304f40360b67c2fc8a49c8e0932496f1a0a3020e8c2932afb5fc09027280220e2267b5127a1d00028a192da9810004b63080f83e5ff1c8991a25fe0012d8c25fe16c17ae15fe0022480979296c610bd, 0x11f4fe22365f22db6125358e699acd85fe001303c98885317f47d3f888dcd32f9164957f0000173d11245c8c889930a725fc0006144410002624ab65fea903a4f44e402e3940b4968923245c4c21d000449012f252d8c2, 0x3931e5933831586ec5d3075fc00014b4c60e0017fc082646897f00079234a880c217b110402a45d2b593001b05b3e17e1c17065487440656cbf97f952001110e0cf44c0f2443afe5fe892320642a4f924d26f692b12a4152, 0x5e80be3c8ac376ca4699266cabf80055c80f57924d6c8335da8f9a437214da453f5e807d6f536ad75f45b0baa90c318410e1da02198800052d398400003e92a6489a7934422252d0e03085e8804c0bfa7c21313cbd22982f, 0x8894b438002a2096c690744945480fbc91842f4402fe56c0f82da609e8d26264083827f111b8366f22cbd2d51eae69e29255fc000991a26920004d4c98894b438002a2096c690744945480fbc91842017f05b83ccc67c530, 0x5fd3e01f213a7e1d000409a9a4717f00049492c04c733d67ac0045456c92a24a5b0014404d4c98894b4380024b6348610bd100f243a24a2a407d7f4038e6725a4b839f00fa982f456cc98178ba8f22b0ddb070e80004d4c9, 0x4c15d9e4d810ace123a1c12a4eca0441a03f33417a3864cb34951806fd2141f1520001d0049910ac761a60008374aa17d600e80026489a888202880020e95d84c1eb8a8008000021353262252d0e034a880c217a1d12d9eb, 0x59a0013fa809105480042fac03480051017b110404ed80f030690c2698f26bb4f42a402624a7256c84c0323785f5800300080e982bb4520122f6768c200c06c16b84604704752fc03e01800407a202f46140c88820276b4c, 0x27a87c00294088f34910002683810f80600026a64c44a5b440380bd10000a064079da0182a8090e8f26bb2609e89ca290d246e6c8a912291076966cf85e8b5817c4e5c200800576184d2e34b513ca4f5813881d47040fafc, 0xa2864b705c2000f7142762e26b51dd940b34004c228a774ee800185110402a788c2f52fcf44e4348a942a4b9106699b850801a0341848b031c223743e8e62944939298d32c7e8c288d0f80036454a441223b51a5c4351, 0x27e5c5a8c2e1a89140008414e4fc9f8009e90790f80043f07877aad8590e942a869783bc004441003090fa9d03f01e0cb5883ca9de495247c9fd40155828c191e4294ae9165243a4aab3570b211dee247780002e514778ef, 0x6747f4dc42a712fb93f43c30e619c242e958245a8bb11943b5599c360c0be24013158115118494582c16a013000828c39870009144092e675110404a697c9f8c342f710246acb517623b0f71fd3fa00261cc025c4b800129, 0x8523085eb517631a6669ee440d4852987674328599c35831d017ceb891131119870010a8fb03412290563d5130c0000109a99311296870074066880ef1520246108054ef26230bd8710a2b62454bf3d1ae25522e4d897081, 0x152308402a70a8025e4c4617b0aa1d25519497c2f407308926af24a6b0724e58483988aa4eb053583280043a855118610bd8882020bb5c7dc9153f117818e120c42985d2b2c086b2ea909c498630e609c28ca1d0328004ac, 0x39673130a2a93a3280009a99287c0103a8881c296d1002632809800888064778a9012f2465243508a160640794d0e52fc816b89153f1fd22f0bda91ee285544c333a30e24465000762ebccb18700029cf49860011100c8ef, 0x792a9c778090a82a50f8131a46c86525f82f5c4a935c0d0915c44f83b4c180f9863d3579a4aff898994fe2db31e04c0046f81868924c733d200004c44101031c22ffb02994d518600015004c1980f5fcc2249abc929ac1c9, 0x9030a90e4c5556d786a1860000242b24a3369810a44434b240a08ef1520ea229f180d0611cc2d9030aa8ccc51a9608a08009da075518ef00105eb8c4da9a995152148fa328004c90040ea2309a8880668852d0e03085e880, 0xa9a504048a90340e8f8d0830c97a0e35c82e3a522aab70a7da67c2f2b0020a080048a0252519b1431a59c4cd3d2795a89829589fa154d31830e5201175787d8000df182304002af80e6444f3a83d20013021480d0611cc2d, 0x4fed611f0a982ebfa26cf84c28a87749d194002951ed8186180003a1942a43a40984b0320599d4bc84cd2a4a28cf18650001a40ea235101842f4008093223292f4064921560614146f13530a2a218328005109a264530214, 0x8510b640c2a87487262b5e1a843d5589e30cce0598916c666d2234f49e7a08780051e840c30001842f60cc0783d5b2bfb584949261442d4aebfa05c29a6131599b5e0e6a788734f1dc0001d446a203085e8d219506603986, 0x979099a57823280037a64400809800a2026a64c44a5a1c0400bd1840081d01988c04c6541b0122a47719121e84cd2afe495031c21413373ae2622a3f888d52bc59164940100018506c048ee3222f60341883a9251cc0c, 0x3743c1502a1526aa842a961bca6c3e092144e983e00020a298c418800000a6b2c839c43c004441000047721334ae9429b96238ef9c98351dc002034250122a4af2490ab3b477000002024654068308e640c2a439315e1801, 0x2f546ce733362c14c4910e4c2795bb8a200049297cf274b09ab05733d0619beba738e62040ca31253419d0920000543e09200020c4b4c2520778370299d04c0140a628aa347881855c0e14d0145442181bab212ea9883a8c, 0x7927d901a5f4c09c8691523650a9e025c423105e11b83fa0020cc0728d0511f42c55a91e1d1f600106603b581dc002224463822003852d0043ba0cc0783c7b5ac07501247125249abd13605a8145513231aa95c527487b7a, 0x88c70440009238de8e73beb0284c1f4075f35785488cafeb0544245001110404061dc005208091529242aced4820007744488c704401fd6f4e511024100087d302724203491ba200011be061c98a71c924a100010620321f, 0x85534d2e44149e002224463822000491c6f45eac0d5e80f3b4008a90020005121f8881c00124549e7d92fa604e454a154d34b91052280043ef262208077ce5109c1980e8fa162ad48f0e9278008881c00152d14487c3abc9, 0xd404890270ebcfb00081853239132144002220700042880090f3ec7f4008003fb018ab1fd00087c139f649e7d800035004738879378de43c000a243f110400700049052280149f01cfb19d7280040021f4be98139152, 0x3fa0009bcd68de4dc003c93ec0d45ea1f888201d78533fa9046694681901d2fa7253034a7c0f43fa0001a92a888200450ce8947648493c9f03d217808996904000352551104014c2bc3d4ecc4a2124f27c0f485e022659fd, 0x74804a1f0ea2887a92a88820016a862f4c29933a62c6796132060004ccb196300130c4b28f2c6955cca062c60013024f54eaa54cab70bca18000193834452780043e9813905448a000510d2364796693a6482000fe937, 0x4829160cc0728c4c903453abc7a8e928655b09966a043fa001cc2bc27ab34000c9266fe15e00080e4c8a309074af2a7c3c86a0d1c56a8600087c3a8a21ea4aa2208028c4ca29a603a506502206a6b13e3a286a5d32993206, 0x83301ca313289514ce9286012242af3af74a5ea7c3d66a0b50fe80038aab16a00040911038002a5a1d4510f5254004402061a46c91f27f780f0d814f841242530b149162b14300055ab36132060007f50f8757924aa22080, 0xa5ce956a09807cbeeb50349080d0000a225c1d2481560a94ba2a1eb32301c9700014511040070004f24fea5f4c09142a0d22a46ca6942a78097108bc2ade6e09792e9744b8002955164bc97800005112968700027f50fbc9]
private def sub_c_0_4 : List Nat := [0x25e00000c440e14b4010a225c4703a3c925e84d228d2365349e012e0002888e07443e1d5e48f52551104041980e810a32061a46c91f27f482f01d33028e8f0e7c03e098ade732ec03614da4152068e7d9b92f00144092053, 0x40c491579a67272403a2142fb1be0621064c674461ce40c002220803d6e50fea14aba819bd019382ec97e4088340bd1fc904e4818002204201d10300074ae4c299fd00084cd2ba572614cf580006a1ccbc99332ac880992e, 0x50c001563474e400199b263a4914000020e6230e724100002603d5e83261140a3d3830691000001301d254088986111544d3080022212e21e2000139440d06603c1e47d0b156a478748180044425c43c400027281c2969eb, 0x43a874001de2600a674290050a344301855c0dc1c2b212ea980a2a2768e990ea1d0011109720601301eaf24100420110070a5b0783aa4949443c00c54558b89bd2a72f414ce73ca3d4b8800286392f217100048a9c8678ad, 0x8a8560dc9240a74fda42f407d5ac45958001065402a453a0f80f158908560002880bab059080088b44454aec0010783a80980f57a0cc44100068e089888a7f5c9ce607c7f400124a5c7f58e83e0fa5dd0eafbad47f400015, 0x69d0f2a00a89feec5a9000087441a752d39cf64f33520014c99f8b669c00092053a5d4317a484ab35a5a6800ab906603a8047a56004c523db0b156a5d9792f4362852eabbcac0009d04c03606c00106603a3d49292a39b31, 0x9555feae419a3e691989d20a74b9a6b48298bd242530a6d5ada90b60455dd7a0002b122154d3f9555feae41980e026249eda3e690e9053a5cd357a48489d4c01f358449128a319c5323369935216c08abbb64000d497a33f, 0x45a67d7a19f000a494a3675e80010519f33e0020395895522154d3f6c8925252f48a90248e03e662d344554d2b00004c41980f2aa442a9a7e0f9a6d4d9ac765642e43fcc585b32ea5a1c268b3100101db255e492562442a9, 0x9087469732a33e0006944410088004c07abc92a0f37a5025eac0aec6435fd04a264c28aa4e9fd0010783a80980e926af24aad9110401fd552de94097ab031ce8daec6435fc54a092b0899154638b327484a3321a6b237365, 0x8d334a565424722c8a02f400037c590b200026e96a34886b88001891be1c4388004c085248393a5c7f4002060131109710f0022003852d00506603c1ead95783aa20482b88cf8d2364a00fe81a3822610eaf11224f41256a, 0x3907200044c8108a03897aa5f3c8923b7118198dcb50214bd2392498b1175188b11a319cafb340f023dab07800037c588b1001020389243734be793501c88043aa362f4ede818663cb4a9d885e03f564941b28a4f65cc1c3, 0x888a8ddba498a41797a42fac08f245321000d426452a3cb631d8b6034ebd000124a074be791b981080438ae274ad402183e0f114c3c0008101c4921b9a5f3c9713501c8805d2a360f109ab99866fb5bce42558121e0000a6, 0x2f4edc465030cc06e2640888870551d2d0e0d426410a74a0f90832180e24a179e55e8ec52f9a76cad581908f58423c001243734be7935099140c3317a1247957a3b103e6ca62bd995870c49000810d42643a507d14e2610a, 0x8111322989245488d24c8b3553b4261f141a97e38ae09152691cb7685a46861b1e3e2000140aa59c248000028882009710f33f4b4381eb3fa49029bb2382de94087811e002264080f111047a239161e000124a5f3c8dc8d1, 0x160905670000502a968a410001ce8da100001542b4743e2002220700054b4cf88025c43cf59fdaba1d50300148223cf881a383020e4b262faec97e02f03f2404780034c5f64817d001110403939f07f6ae8096f4a0508581, 0x4540c24e88f00000a2252d0e02000092e21e8180499f3d67f6ae87511f1beaf1f19da0642637a88a841674eb1cc6a9688304546e63eb164be0040055d354d8d1525f8991f4730305a20000152d0e11bd0844c44715424a2c, 0x4b8b82b7942286000a19422892e4a100010829ca214400032499bf95c0001d2b860a681800423811069d904c40a14e1238642667c0000292e1be6aa107287ac549fdaba1d447c2381097c733166666e44780059c6a873222, 0x666691e34f86a00bd6b04615311d51c2483484d1eaf5832895670009d0118230008e800437c979aa00aaf1f180f3b40cb8411e55a049a64be9827a19f59cb490314385454956acd28823c0042698936a6e0109bc51000211, 0x14122c3c8ac60a568eb8e671a290000431511be02cff9a323867cc18928d512c478b112d51a2e8491a1099a529ef18cd87266694c9cb36148290000df1c0290520008a492e3a19c80b124a5cc115010e2746f91c33c3ad1b, 0x26410c544ff9a330603c105470920d21334a815d2bc005ebf1608a99d91d11fc3785906e62a5c85453c000431511be02cff9a32383a8cf89252e60c4e8a4b3852407820a8e1221334ae69d2bc605e66c392fc66411854d13, 0xa73cc178ac582cca7616f8aeb38004068493b111c7e2de18d7994b00113a37c8e8a501624843151304a5cff19e1d6688a42643de6c33229e8d512c478c112d51879159090ad21334b3add2b8d05e080ebb0514800237cd8, 0x531094d214b0001987a4cf9a0e5502c1a9112ad11a314c71fa4c25159c0026c13246b11d1294b59c1c4bc322ab53aca580026512e2c4d842669528ace0594b55ed54ab53b0ddceb8aee34b7ace0013a05382c0580003aba5, 0x84884cd2bc65a40005246f8a501624a3544b11ca5ace7293ad2599b6f512ce0c24426695e314b00029237c8e5c8199644d639d5d0d23c65313e16700080a8d623c4944a2922746f91d148990f78c11622594b590b3a7c213, 0x84a6919080014923990924348e59908008df362290f72642922748e5306e590c1a382dedc201e9d756a3a52d0e13b03aac16420026c20572a5c267928b0a4f4383ac9e6c840044729629237c5259ce5275a4b336dea039c1, 0x9567053f0676f6e200f18260cc840014b8a4b48994078df3607bc4714913a473213374d6ad4099d94b4381a49da1d40cb84078cc5d285305eb041e0009f084d5b81f05ef69988002971496913280e3de23c8e6433e109a98, 0xea53e240ac294cc8a780052a528a50008e80066a80211e025ca4091ea51a7620c3d901e02a600980f0478002962922746f91d14a23ad22643de0383c590c867c213531094d203c00019a470f472d33cd24d072a8160d488, 0xde00847aa329e52a0cc07abc6711e58d0133061b43750023c0006f92e10c612a30053550836334c97d304f47642903a9f15820be240ac294cc8a50000021be4b88f08630951c74005355081462ad01e04a5f4c13d211c08, 0x336e909ba4a01292cf59fd81114a2625f8374a8f6ccf9a05126d42a9ee90245a5887cae44780000f04208d5e01201c004740021be4bcd500423c1a8bd21eb90af04328c55803c078126992fa6089ca6190cf800e0023a001, 0x51f2fd468145442180c2ae06e0e15909754c41d462215543c54d0ff3686cdfc36e2003fa558fe00029a611453bca40140299d04c147cbf51a0615703806e0515108656425d532215623c078aa06a2e98800fe1ff2ac7f800, 0x294b82b794211e00070208294001250094088f9cc2bc8695a0800004940252599b74823e0ca3e3db0b12014459a7950e50e1fc3fce952e4baa76158e411e002294891303fc000151fc3f8000a628a4c014ce85207781406e, 0x92e1bc0388f8330a88014a013578f8ced21e7d8c89242000020dc2c4b852800002003356624970de01c47a1046f33e684da5dd3de458519542b02fa3f4c4b40800000da17c2f800821011dca4a01311e6084c11e40215247, 0x9ab3124b86f00e23c8014f36706e16240288b366921ca1c43cda40749492d238ff4bb2965e06b2eabbc7f8004c1224f59b40008deb01b300000800cd598925c3780711e026af1f180f3b4879f6322490a78000040066acc4, 0x33564b86f00e3fca7c198546d004d5e195310478190a914c87ceb70843c004813365291ba3b288efd2054e5c15bca11b40002a4261008330a8a5237288902208065c15bca114f0006ce16437480870a22cd20000001001, 0x3625c1be2080009fa62a1c7866d0000020033564b8071fe53e6206f11e0660cc2a195204da009abc8ec879562bc8e4feb849153ad2fa0d21e000010010df3564b8071fe53e0c8ca98823c0cc4f21e8515652e6f643c00002, 0x4c0901224089789212c00001306d3025f148290001b3336929258097610b07f2403ca510878000040066acc492e1bc0388f3363fc0c94f21e6cd04407494025dfc2c408901669441fe000da0ca410820004ac91498244d0e, 0x982511201e8882b8003006000308cd8f5322d3ca5237288900f454e5c0ae4000431842f4cda1036643e038a43e2960c89b74c0851df2af34ab064549005e49c93800abb0203aceb5826dd933be03c07d09c9036e0020dc2c, 0x34b094478003363087a991572d3e150fe3cc7966780700000800c970df355084c400e66c478ff086a8c5e8c224f066152b939c01aaf1f1148018001b74c0851df2af34a5f560c9064c0bc77bcf0322900019b012291dfa37, 0x426fc2100ef000abcd297d5830820332605e395e5bda1de001d204388f304523bf3cc3fa1514a9028ec52000866290520008630d13f8a4000a8c00cd53361be4b8431842f403002420738168a436e92930214012efddf4c1, 0x92e10c610bd00c00a6aa1033601dd208f05a29004a4a1de3287faaf34c5f560c9064c0bce4b4a79e850dbc538988aa3f9ef9144ae44a8011e000610bd77d3e04f3506b8b06388ff000025250431842f6608a93d83bddf4f8, 0x323025814f405a1d560b2603e49c000431842f5080a41ea645a7c0905a9827a1a64be1d5acac19f007de0b2698272623c08546290000431842f5d236305a9827a1a60eaef87fac19f084e60b508480bd51c201480000086f, 0x10aa586f29b442ac64687611ce95a80f90280000086f92e10c610bd00c00a6aa1011e290bd1276c69827a1a60eac980fac105a269e701a384bf0478001504cc4d4c9a1111260aa388a26800133192fd4998001842f5080f5, 0x48ac980fac105a1d8428f50a8c0842800004269e71c210a0020d40847a1d800075028050000150280500008312d309481de0dc0a674130050298a2a8d1e2061570385340515108606eac84baa620ea30dd0f0540a8549aaa, 0x2a0000a81802a000980280533a14806d52aa340c2ae06e0e15907c0664f96281800000800c970de10c478141842f4034d5420ccc4281b58217abf85b9820f87708500000437c970863085e8029aa8404781466701e0c806, 0x17ab90af2e51c8dec1c0002ba7259303700092925c520660002f41980f5fcd9a4a49653c04c52858975202470b92f25eaef2ea060000010df25e6a80208630847c1980e050429b349443c04aa33da3fa23c34982056bf85e, 0x9548511fc520f80001c19b4209282b4070db3b4a78caae32420d81e3220681b9fd41a1f00021026e2f57215e748b94c8b960da000cda1003e1780c26034c0cc1bc088a41581c4ed29e32ab8bc141b3e07235c07000108137, 0x129282b4075821b43e0009aa66d080380f81755d03710a0252505680e1b4c8ced3fa6dca7c4c8a68aa3f9ef9144acd983800106e953963665120cc2a4808457056f284214000380f802602c1ba54e58a79b399f3427bc19, 0x100e67c15905310044da9171dd311120700026a99b4200e03e08501201e0cc075486cca7c2c77e9010214459a01c0019b4c06992fc058a453d40af95f80b4723a400e01c0024a0ad01d60a6034c5758088500066d08085, 0xdf25da80439ab310460d19b42acf2af4584ec42f1a76acd941903200066dd782d74a4817cad829e3d5dfa4a80e85281bb27083903e0009aa66c03ccd55e1d5d7ba513d06603838366928f280957906c80204031399df807, 0x21514c1948b4465b842a3645111d1a58d8b0bcd188b1063411ab15f0f2cd019000916490dcd2f9e4d4021ba510b3726f010ae6618f437d74e71cc44be87a6e042800a06e941f1e57624a0d94c6386989e838891287042800, 0x7c1d419bb206514d5d0e428c1e43c800505325bd3ce9ac1e4000010df25c011240a6e966a9b92414bc6781500d01d0a3b21c8a05c20320f0000bd52f9e4491db88ca06198dc81b8990203c4d598925e6486f74ad401f0e4, 0x728891399d226518e3d923158d143e0002f47240dd110f200124946012e500c00002a0180086f92f354010073724929785319ee943e03e0f28529701892001c0000200325c3780602a01c3c24b24814dd2cd53734bc6787c, 0x4752104307d330ec41a1e60f80009205374a0f8dc9200314bc3a8cf4203d48e31656e214b182d3305101a18710c00029924372b61a982e10a00003d2f4134ba1080202a1e0920019aa14cdc9200301be4b87542002624c09, 0x2a01c3c124003354299b92400624bd2f0de33c031c10321e43e0ee82904c4c00947a8ea1b48498aec41a1e60f80000086f00d4ba108193821e60c80202a01c3c1249aa14cdc92003125dd2d2f0ea33d0828661e2601f07c, 0x523d5ca37a0125e80dbaf3d4f295630f07c2a57c8290014bc3a9240a66e49021062c7499b82956e17814800a5e1d492053372481083ca0525e9d79ea012a65ca0f50520000b0297ac7a814800052d1814800a5d0860c802, 0xa5e14c67878240e940c02942884dd94531c8a0414800004054038782480066a8533724800c497a5e1bc678068320a5d90e450314cc2288812e50b19524085116682900000437c9700449029ba59aa6e49007800e0540307c, 0x7603903e000420a043c03526e2f4ecae4748644a340982914d729a6194dedc304c03f4057583b0f000140d5d0ea8400c3338a6699098ca3d6471bdd8582807e67cd0098b04272eb0f00000381500c00437c979aa008dc924, 0xea662ac3b13ca25800014604b041688f0001f0721c21fce507ab023cc7966788e000842ae8750f01f00c33334c2189903772807c0d1c25f81e00007c81114c721c1384328f592788e1307a97a036b544300006a4dc5e95d, 0x70c57a8081f0770517584c12c001080788321d84728153a61226409a3e5f80f89606a4dc5eae47484290213c40d3e03c0008981d9080187290507aa0409881a7c08f2142589e19874cf0d3f93f7302580021005ab0580ccd, 0xaa21843000aba1d5080966666994083703e291ca01a384bf052000392a06ae875420259999a64be49c7209733e2900033348ac98bf2fc03e25c0021006a4dc5e9d95c85743e3a4761130c890a8124f12f9a69f114aa337b, 0x9da5e87837b9f03c47ab945a21e000359214d818a36c1e2000d325f79070447447854130a1bc11e000203d5d0ea8404b3338990204301f64c5e9d20f569e3908537b2793e06f00080f5743aa1012cccd2fc5234d40d60b84, 0x86b1b53aa2d96c238000384c31dc892740da0010806d83301c4307c11c06122879826f200c84c00a014002a7552ccd8b2e410c001082144c0e599980906a1b4368004201e203d5d0ea259999a6149132040861bc07c16b26, 0x39291666aaf0eae967c09e6a1066038e447a4c9ca00923d5b21a8010013566207800b3355787574aa5e7c09e3a2d409041980e0e14e8e40302384b01a23c56d523ee89a17802800728b350209600104c1c06d5009fca3c5a, 0xaa0180a91c920b513057680e78c0a80003414c921b9a0e8d66a8071eaa21ba2d40bcb580a8002486e5ae3c1a2001c003d173c748030000a64900100174b41e4b80500000800cd598925c37a1000c054038290f0014aea81, 0x3303900d21d0680d000407a5c0241b0010a60b8461ea57a06854bcaafeab144078000026034184928e6768a93692061502900009404d2e0a44bc1a87302a0169db220340540052e06a1cc12853248024978056440695e856, 0x5e42900047e8984247308e14800004d2f19f44029924068ec87237ab021d43997a2f9578d54074547ae3f44c2123984709600014c921b9628db24d35611c000008090a6492978cfa20e969721406d01e0ca490f0e90bd536, 0x14c921e74768e5d8cacb0f5a46f0000134bc67d100a814c923b21c8deac0d5e82101e769eb152292034183688e615481148002978cfa211bd08009b0214c923b20ea6e45222a1e288c7348b8911564f8921a25802b847, 0x141d1922b12cf95c70a4000298e0096000026978cfa2014c920547648d87237a05301cc255e3920a400009a5e33e880540a6491d90e46f56051b0013d60a44b3af148b79408a989914eb0a2a6e66a86f4818546cd04029, 0x6715c47c80080f41e6ac4b4528d4e101a0126e49205304a30814d2e57b4401b0ae0f22922d19b5f2378784909171e99005e2106b5b28f000014c9252f19e391d952ea201d57c8de559241a285e37707c7800074abe41f0de, 0x4533554f0f0a4a3e626c5a4648ac2d3e52ae3e4001300b41680000905d01e83cd553c3c292a35384068cdd117962640f01f06d2402e83e82f5c6119e790e3a51c3c425361d558f91fd335bb8f90011a54fcd49563f800245, 0xa498812700106603898aec7b404a494951508780001301eaf001a6c41d4ea4a8335b153aa93a2ab14b91c5fd4c01f32c2c42305b0a9748cbabfc28a200e92bb0c8523548380024814c1487875e41c0000905d01e25d07, 0x1aa0020b8760021cc5d3b047a9a89f82261133557baf286000140aa5984fc004cd55ed409f0006fd534e910700002603a49abd066b600120e150c21c95028f409d109102305d0b621e2a41d42824ed0c770874ae3b2148ec, 0x3841d804d5e0341e5248342644704841355912976ad4378309ce03400101e0c8ec3841d804d5e0341e524a4a068a9083cf807cab0770d538a2b6884cd4e4e903983400101eaf0798335b00090f27cc985d0b6286501970d5, 0x8968a45745a66a8c9158d37cac607a8e66f4e384b0960008e91ec351d80001a2360135783ca4a05d41e6aa9e57a009748970eaa5cadc4d8b48c91585a7cb2d5618bc1aa0000480180f5787601a0682329d83400101e0c8ec, 0x66ac6069943001439400ec1dc00166b9899f3407600000400438a100128d4da0961d912eaf0184750d6872807872b185567760d28168960000080087146a6d1148ae28ecd62ca672dd0da4fa271d800000a35a0e024010ec, 0x4eca7c2c91d2d246a8000120b81a5079aaa795e80246c92aaf2493d4354920530534b84b4863ccec5851821bc50d560d5000779f494300000800871420259ca0f51dc022690ec4ff0d51a14382912ca309600000457268, 0x6a1cc128532480b8a1d36004004caa36a0e8d66aaa882e66c4b1e790cec4bb9450000d43981a2f23547c9430000241753b1bc0087c800150af5540015c4378001c2034024170f94955786a87911810c128970293355793e, 0x8941786fd7f6b941d6a1099aa04c470f51be00004d5e2f449124b4804a14d1aab60020d210c79a6c780ddbe01be000bd03504a14e03c4b29f41d14cd5337168525367ac224448001be224448003bcf88a7800a5c0241b17a, 0x1ee002970350e609404a1407c0d9564902f4178a28891be5e4c9995a6c04c970df000026af17a0a649124a4a1be018994731eadd02f00746a980f18df0014b804d5e2f41cc9224969009429d2f3729290a53007cab203454, 0x28a714a7a881120024348447453c0017709cbeca280025c14c04d2f02b4c0dc8731beadc2b39fa5c8501b05206a0959133700325e839430000546fd2fa6085004d2e0a40d4398253720b8a1ab70263dc970001ee3d47b473, 0x13904c4bccd55ee968800217e4f96491c1d20ba252ed7386f0bb8002486e56b52e06c1482985528ab52432882865880031d9089fca180025d4b8048154280d86fd2fa600942912f0e614c921b956e1582ab9f11250c0d2d6, 0xa2010d6a3a55d20f8cc0007653e074b4974ab24011980003540d1c20135783ca4a0e6271d21876fd5348397e03ebf0c400000544004a494953e09f2b507d01a2a0bf0bc0d2bfcc130e00004d5e0f8068e107949292883932, 0xa884f8427019acab517e44017adf9092143398700133557bb22ee00004d5e0f8068e1079492928bba141aa620c399812e1d40a4cd55f00c1c5562b6b51d799623d135f403e5f705c2791e0001e44bccd55eec8cc13e, 0x384026af0794921f03b1240a609461029a5d441d2a141aa0d1d7ad4a0e8d54403e9aafb9854865f6ec6b5076000026af07c0347083ca494944782a0768350211c17712e1cc46188749574ec00234897dd9187596df80f876, 0x92e37c00009abc5e839924492d2012853a5e9282a0290260687c852a600fa0345489407da39bc7c0d164d089000f45cf01f0a40001a87304a490dc809a5c1489781542837c970891ee04c0d2d6a205886f0761e00540001a, 0x4be478149959da2a6119aa4551323e8e60603c0000350e60ae96d6b23c0000a85406a1cc1285324802497813052068e10f98350217e0891be158f88524700fa42c900bd08e422353003c0000532485e40d1c257b3b5d9507, 0x23d0411b50746b02211c971cc832a99dc060c5914848a611817191d25c0000497aabc5f2c081506a1cc12853a5e490c99959da2a6229aa454638243bb9349bd6112e0000541a87304b4bc048f0b025e8be55e8080da288df, 0x8a81780fc2338a8d5ad801ab2c304480004a14e979240121cc1a8150a83c09701a3845e57e08903c37c17056b021542953007d09225347378f81a2c9a02a0000a85406a1cc12853a5e490dc809027604bd17c8df57897029, 0x46b35611d8b1661795d31e38a8dd24c4d4449a4860f00000064bd071be000448250cc5e4149c2810068048df57b578011c91bc378001c2811068bc924034bf02a0150a74bcdc80905c158f8d810aab9dd454c4704401f4cf, 0x5237c6f0893850220d124034bf02a0150a74bcdc80947023267ae77515308803e1e13b5752498a807ce2b5b619564780002f27089201a5f8150298151bc231d403e83502297ae72215311c4cf04a198148df1126e404d07, 0x810378448791cd1bd60089000378449c2811068bc924034bf0330250a74bcdc8091e11beaf08b581522768a407c4411ac230bd2408623f6eec7859d4099e22400009abc1503345a8d68a4b044b8b04e4fa90c00009433179, 0x327114d522a31c120973bb1a72696110c000b8d6c9ae25c00054809abc1503301504a490dc8296b20ac02510809040ee3be2188a5194582180004486604a026b5ced1be654148f000014c9229e580edc730de000068e1179, 0x92c641160496080c8002331e012d820f00004c02584b000414c90f0000026c086602a0949246fabc378780a92190222630146c012080294471222a99045815d820de000026c0d5e02b1bc6f0f015219829d2f2493ac7310c, 0x12655c224a4922e86f2b507d01a2a44a3183180fafa6814024d1e120ac1e3e8eb1bc0014931b20a000015103722a41d30d80ca206f0001121980a8250a649004d811bc72419408898edd6f2364542a402029327111118f0, 0x92924c542c00002a1240a6055d403e21837a97d4c04a224330326f5440099b9012d711ab844922e92dab603f1f49712f000415838eb25c00297b6c934be8860000a80549252fa9814dd40251121981937a005440099b9, 0x91707c563275840801900004a1982a08906404c148de0520004629e8de37800025112150330326f5440921b91bc0a497ad61520e80235c848a20148000a84902981575009444866064de80483e25e178b038446c2fe1212f, 0x1f2000190de0120b89b829a5c0940d1c22f2af43c80506c850448001bc024171370520941901a2f2af47c8051aa850190001bc024171370534b80a825a5e04d910f70040046f88532b41d1a8c200a1d41f08e92034c8405e, 0xa204bd440943a43e64314312800014d2e0120d8448321bc0b80a8530040046fa3646a1e497a881287487cc862865880029715249067a88a20f060f87507c250240458f8250002ac1f321a429b425e000bd1c9386ec1ec9e6, 0x680c8000250120b89b8de052850b12bd1520ca970363934be9808902a14c921b95d93544a02b83f059441c33ccab24842067e1781d58756ed5c7f10e6f93401900004a024171371bc5895e8a90534b81b089064054298c2, 0x2af45482b0f08513014882e79c193577583f8028006de01c19000ad361c038001bc024171370534b80a8252480c802abd15201d444900bc2147bbbea200e861420056014000de0120b89b82904a850b12bd1520c91b004, 0x2401e5bd0320000149205302b4bd738f77500a69749007ca2004a1406d530129b984301e0cd7f494924a78a989ad20c5226a654423c8b66f41f4c5acab02c002f8320000a6970250a6490dc80926e0b86f08900a64ccac44, 0x1eeea10a407492d220cd2e8427481b54c3731e63da880bc9a22531f958998448000be0103c0000f2dea882d66b81782f8000534b80480524814c0ad2f5ce3ddd421406c094dcc905100c8caa36a0e8d5d7b5c9ab07c15d10, 0x4ab722d22631c2257d0313c0f599b9c367653c2f0940004900482900a14c0ad2f5ce3ddd421480e925a424a8334ba109d206c094dcbaf0561e16e45a44c224f03b62fe6b1f049d0f288c3c000248024148050a605697ae7, 0x120a40285302b4bd738f775085203a4969092a0c9d2a5c0daa6025a64d385b094137116bfbd666f56d152880bc398e198e8c7215653000c018000078248024148050a605697ae71eeea10a407492d2125419a5d084e9036, 0x46d41d1abaf9aa4802f82b83f05944420074de8e1b3fa80d5c7f10e6f93403c0000520c8e952e0120149205302b4bd738f77508501b02584301d252496901e0c98601520ae22d7f66f56c2f04831cc00300000641e0c9924, 0xa5eb9c7bd4c0a66e54405e314be4e28550be00014d2e0120149205302b4bd738f77508501b0253720c83019546d41d1a87875f3540392082c17c158320000a4191d2a5c024029240a605697ae71eeea10a036a98094dc995, 0xf3530861b93a417c3c23584301e0ca4a5b9169131bd112f80f005f000ea10a060afe1e03c0006b94420fba84280d83c5660fab501f0780000d9d435c83f4403e83e83071456a4989689e3d20b3761e00048628618000124, 0x238ab014800a6027aab0150004902981500a0a4008df32aebc028000534b80480524814c0ad2f5ce3ddd421406d5301901a2f217e4828807c1817c87b09c0a4000150a60149217975e0a697009a5eb9c7bba84280d8e101a, 0x6a4ddd40f7144ce5a98f422c3a4a24151a41515682900111000aaf99a0a41905f6f532a7597c7503795e82b79efde8082900133414832888005578a22552703a554a04af5e782b0be00000d5a7282881900000ae4c8b054, 0x894425319a96ca1f40026f1a6345ab48b24c1e0002140028d51b0df00401404a9706c1d42f83e5584bdc18740014956089ca36e923788c0be0000aaaf99b41e2208000a02603b846e6646c088ba9ab4553832000abe66829, 0x44f12a3fd660bc1d0000011562ba3b88c000828c18890000086fba59f01e002baf26e0051b3b2428355a80430120b83a1d170741e6ad1b46a17d9903e15c1f6258f9abc1f40035099e795d8929ab26c99c4ac0bd59a0bc06, 0x1120009bba4a362704526d1ec224004cd00a0242a4237491c49b82e5821f4000df00400683cd5a368d51b005012e95d93af9f08509b82e6a0354218743a21e03ed3007056cf2bb17b26c8c14ac1122319aa4a8974941f3da, 0x1d2668df00400683cd5a368d51b0050122241b09466434d8e3143a43dc1bb262d0e91e44710c0d70e19e6086e1494970788334001372baec04a00099a014049d105e5a0449373e2ec01b88900017c9bba4112adc668ce, 0x3a4e931619a000010df0028d91ad079ab46c3a07d99a01404cf8428224668361562b84a48b8962b12541f6671c4e9168112000010df0028d91ad079ab46c3a07d99a0140488919a0d914a221291ed9916e93d274b78cd, 0x46c8d44a1f10fa0bc4483619c0010a260291241e09a511200002abe5b006a7c0e96f61f400005012008008df46d41d1acd5a361d26687d112ef9e08f78e23385e8940867c57c81a6f6b6074874000014049685823342b0ce, 0x120ef86acf84280f81b06080d12989109278240003be6b33e06a8008e20bc670a8012578452e40e80166c09046c8d444c1f7820d815cf807c1e5acaac4e5019918ad1200000495e114b909b87417aebe8804399ae902a1f6, 0x38555d6aabea727c41795d8262fc4858709cbb96baf1a1c3b5c107d00050e422ee09e240000092bc228ec87400a3385432e5c82415f07d0340ac2b1f164674466c161681f4000ce150024af08a5c87649b87400a0be38a97, 0x9a4246acbac0fa000e101a26e024af08a2413e1d40ce150766a05877583fa69518120d2902caa956bc433890000068049f1b02139772d746b4416a3c10ba240000092bc228ec87400a3385432e5c81f68835d9f03a59181a, 0x89a158978003e30116a82b25e0000495e1141506a8059f03e42682f07d14e2795d1f2000af08a5c801211c088e25756c1f11f20009b9207513e06a800012578451d90e8014670a865c4dc3e9209f03a5d4323034af8484cf, 0x26e1f4ff4cd1aa15074cf819c0149915d3d27c57c81a05645a078bf1f2000670a80125784507400a1f42a0d51f2efa8812f57c1341583a00903e0995d0fa000540092bc2297200505e4bcaec088987080222a6462a40fad5, 0x40a240000092bc229721370fa7fa668d50a83a67c0ce150764028f925e53cb11161e8069a54cf5d61387c80000a0e85faa4322588000092bd01a0982746c53c004cd00a026af1f13d2d291b1168262fc97800012578452e4]
private def sub_c_0_5 : List Nat := [0x9f0242880f929e0e85fad52386442b45421e16c3e800a20024af08a9b13357213700a4c8ae9e93e22fd5a40f0563e4000f9012578452e426e1f4ff4cd1aa15074cf819c2a0ec87400a459ca8f403533c482bf076101a54ab, 0x72d51d1bd42fe9824fc4b35a53c000d35840e49a8eba464bc0022206012245ab823a4740036c934ed87c80000a02417056b02e71d11bd120db24d3b619c0019ab181a62400007400a0249b95e114b90670a80fb334ff0d5, 0x2c53127c0050124bd5c048072241251683940c5ea12f00122e4fcda0c65a0b40001ee796691b5758830d3b2f2d000002d08a0e6454e9620014407b8740fa151ac8e919cad01d0a99f0025d789b00904d248f923a4bd5c02a, 0x46c6d6679449a0cf5558fe40b0ae551192d14008c8003d079db696800005c8c919000db24d3ab1400e56caf31a653c005101ef3603a07d0a8d64748ce5693e0a792f6d9269d5839606b647e92f0001507483a1ef3606734a, 0xe801404cd58df00e83c44818201252498e702ce483aa66ea2a62be07d1522501f706e71769bc23a000049199aa53283919000152880f76b23a67c07d0e801404cd819cad01d12f0344c8b114f23a24275b831322a0c8a60, 0x57053c0039a0727f16136c934eeca6000a0f1104011d2334403e87400a025d7ba80573e03c3595ac0f89794cb02399a55790ee1dc0050788820002809706e70e11bd37711a4f9fa31e1597514c00007c0f49025e0008c87d, 0xabc9269b40b80c1dc45afe644a9ec09c924c3c22d0320010222622a24c0008e9190fa1d002809a0f1104007705c379962bd0342a41d0030271141a09e282531378d329ef14928770004949348b24a0001c9fc898eec7336c, 0xac8d9612aa9a07d5f0a988ae4c1d02b54ef26880de013579248baa07018438e861a97ce58340908a8c730528200283c4410000404ccd55e0541956b0e6378953a80640000ad0788820014aaf99a004028091520ea22832, 0x393404ec44d8a80f95f02b0900d18018e0680027c40770885109d8125ec056c0e629e00283805003110400326584a839b23012e4ea6a1f792a9c0fabe153114a0c07708dcd2fd815ff404d50e60605040050788820019001, 0x80f066b62be1742d854b2e6865895db1e0480c8001419f141c028018882001932c2541cd9180929f579248346f5440b40b683284c97c0657c0e81a00065cc30b116800035267cd02c4002838050031104032c2541cc04d81, 0x658c8c6f034727440a0d0129e97a0e0b51d249980c4ca9688e3e03400105e83c44100004028092d0c345a8b5000ab097b0129e000d297d2820020394f4265f41a000a0f1104000100a0241932c2833e01a3c9111240d283e, 0x88a0d266aaf02a0a43b88b1e02d55397d8b28b275112300b402404592c0c8002af99adb24d513756600000053f88a9cd3a34de5f40044c2987f1379257562d40000906492a83c4410015a768a988ae10be4eb00b01cc8801, 0x54892aaf2494121e4de90707d4c15644a658e28fd0de4def483c8002f27080d507888200008050122889511c2ac6441a32c8a907a981bf0b63c000056336ba81a000a0f110400050120c92505680ee11b9ced3233acbe0a9, 0x16c6fd971402c41e4005078882000481a3845e43ca4a068dcc1a0001e05e4e101aa0f11040005013535c9bc90f2bf20401f404df8d1581abc7b03c80000a1e530214a9a1e4001c288b118bc81aa0f1104000100a02603c1e, 0x88b11878179012f252f92a6e73b4f8d810aa8e2252b699f1f6c5d4438a424b482f6cae2a3c97f1e00006f0734922ea252b68fa4b9b649a6caea47e12a0000c81a5078882000d00100a0555f03e6593e004c078335b05d160, 0x5562868c42f0f20000285404e6455629d04e0023788a2ba57a3903400141e22080002014048320340d00aabe07c1e4781606e73b42ab4c064000191c20681e50a41a81157683c441000680080502aaf81f12f65837839cf8, 0xa023c1e2c9fb02c24c633e1d03c0000b4a8933c7800088820000c541153e1099fe61301e0cb2e16c2280044410000555b9e99acb850d1885e2280051000a026220800029282b4075ba2a41d4064bc84cd2c1ca98c8d97501, 0x1a44ba3a0f089a498beccd55e3543c8005c876591b2e19a2ccbe80046e348970005c87640495e26e0d6880050f31d0450f00f2001721d90125789b835a200162208000287de4aa7a981f60444c8a661191b2e3f888d15213, 0xb031362a15d24c470d289807c0184541905e348d914350013978806000b900495e26e0d688005888200008270f2576af4743e301e75add1520ac1d36910f0180b25e34b072a632361a3a00b0000125781a80588820000879, 0x4ec8c4412f0faaf8c604760009c000090ac0c8af406068b909b835a0f1104000100a068bcbcb5aaaf85692f05ebb41380014346217816001440028098882001a9372bc76572016034708bcc450fa2f56aaaf7921342b1f1, 0xa0259701672b3e013c07832881250b662c219e49790fa058005070640d0030053b31104000165c059cacf85c8024af03532285109c5304e575e49f189e3556c02f04e000048322bc0d683c4410000402c068952422a056, 0xa84700aaac02c058000f70fa1d002ba522c2a00d34a57a4ca6c1ec9ab41c0b0000121582ac54b020142a0f75589806709913805400507888200190350680180b2af02a0a43e97900c00283832068019721d906b11040001, 0x720c69dad5592d58542027643a41480000a025782d95e692aa681f40539e0426006400004ba805c0164e91293c3f031ac25b2c0d79c9a1cc929dd9070520003c1259f0f14fcc8b2dd2764f16f04e0000319355e1f666bbe, 0x3f94440b0002321dc1387d00a024fcc8b0533e01949d225278319fa1f8b681f406492155798290013e10d8fd3aed5a4d0315b40f897b2971e278190000ee7e64591904e4768807d0e801404ba81160b8149fc4363f4eb832, 0x7400c5a97708400002abd5920ca2c9514661089c8420007f03139a064000028069aa66c1ad4d01241d3017a80f5781480055f334034d511664c028090fa05a8811975009c1739a0527e5b62c29160e41003f5aac9e4f0e6, 0x4043980f84757a1897e03293b2783196f5e0108002bd0862a28d2b474a3dcfcb9a0c40000b02906aabe668069aa22c0099300a0685483a64400cbb94c0649bc92bbb08e0000b02900d354cd83555f33445801326014210a9, 0xb6e89ce3e837a1080051055f334034d5116004018f72385595a40607400c0051000d3540b19b06aabe6688b00264c028090521095a0a907411c0197a2ef57968c0700600021016052014034d53360d6a6aaf99a22c00993, 0x3e20ba66aaf1173126d19300a41c293a87a2658e6b281781e40d536151469d298f3f21e4000093e264d7dafc28a13dc64840f200004aaf99a7c6c0d3620e1480d1c25f811c000090ab604170069aa0147b854238645cfc54, 0x99a018c9cd500a0581a99b006e9454393b0a470ab1918a85ac0180000d3540b19b06aabe6688b00264c028090060bac084208e0a43c85215122cbb83293b2783196f60adb0bfb27006001110090ad169159f796af9626d81, 0x326abe7c35c52e8ca5a8bc7cb3366a9200f002524c6405263e8e83f58c0a40046455f334900f79b04c8484136d9268849af0520000319306a1f40b00000c0240189ea6101e0c95b49516a26a164572d917a507dc00c002af, 0x96a0a42f3e81cebf20d3b296c0ad3ea768632b0210290006ad3f04200027a9815b8b401915be50068c94baaf99b3567c12046c8d402809846744a3cb60d40a44c957b020a40009ea6056e2d00645600d1aa3684651e5b06a, 0xae691148b114dfc7334a6474c04f15b130000029bd394e0c7308a0000140482e0ad604c7b837386f443000522a1c6c0790009345e2410d400025a3245655df284700027a9815b0068d91aaaf99a018c98058b51351922b, 0x9340c5610860014408c87d0ee09c02b9a9f0d405435923a1d00483e25e2184c18f4942b473383132068e12149db0905f8770002a2884f86b21d002809694c8e9809e07101c8723646a2fdadd1180d062ac82b47355456800, 0x52f12c0287da4a8da044cd46a1aa4b4b898e0c4abac34606d849c136082183ca1a22c0fa3fc180bd598188001c07ec3c80025a1e48130410d4750d8981f6b41bc0310620024ec9e5a018c4c0000fa0143b9169f083c3c1ff, 0x4720a843435862c0e45a620540024fc76394219f3893000a38ef88600101a252270d40026687d00b49625831a604583b8790620000287da4a8da0450708e8d404a9706215e5c05909501a0c239850911214b088095818800, 0x9de0a80000346cabe66806327354028099f027a9812052e0a5250563374941501e03a264148008968a40d5079aa8d51b19500a02557ccd9f14c0900cc52e11c1f01e8b4264cdceb0623784fb530561a87289344e6b60c3b6, 0x1d3441ae00a0000a401a3555f334031939aa0252505633712c1501a04e4bc2ebc10f21dc15000a0e1f40291623209dcd079072bcc138000060252544b452018c9aaf9aa66c3e8740ad3341488b46c0140e86213322c8901f, 0x5c0d8b827214381500005200d1aaaf99a018c98050120a8050318968a62d44d4648ac2d05e7caf043c87706a55c4cd810140001480346c8d55780632601404d5e492d26098bf7821782e9600620000f92f03c174053c1, 0x15a000018bf1274400502946c8d5578063260160c4368520a92bccf9590ca141b2500768343905f65889e82b6a22600000a05200d1b23500d35402c2382e10a1b02a99f2b11b8624c299534c9d126000a3c5a4ea9e65b062, 0x180912be56399d5366909300133557c3505533c70428946300780c00005d0bac401e0000154a3850ceab28c090c49e870ed704300000d8122285d60e0001566c3ccf1b0000949626bc2d400006326014d92803b4d79c8162, 0x150e4c2a0f71be24c054d51160269dae973e1584c000014abc0b02999a018c9cd500a24dd2916150069c35855d2e4e67cd0076bac498000140a401a3646aabe6680632735402809a200085f89313010a1443505533c568b5, 0x6a05dc7480a000bf16b0e91800000189817e0295781646c01404d81a4b579249c98262b400093014abc0b4cd00d3541488b32601404ba515037dc98f70a87447483613006991536b02b604c00055e0581480599a018c9ba5, 0x126980034d59880252f14880d0611cc284851012b4be4882b6268ad0009b938c9d9b488930c1b4b29763e8ad000744749486b8260004238489784980055e05a668069aa0a44580346c64c05093131440010ad180069910a8, 0x4648adf2cb55e42f01f91931e12c001575862708c80022cd241d4131f800001a3517e2b478006326abe8835c0148d84989805333404a490ab59a14a42ac84d87e2f904e2b40020a3323f0004068315987800001400d1aa36, 0x76212c000069aa0141499355e00d1a80aa208d85f8931302b6098ea02d334458ce096be42580055e0581480399a018c984b04e12c0023600a02666d5e4923f04f04b09600004a4949541d57ccd9f14c03c2972b716a3204b, 0x1bf615c9abd99e054f894502a0017e0c03a3440448ad0000295781605200d1accd00c64c0284b74a458650a8558e4c2a04b000029578160068d91accd00c64e6a805a200085f8931302b425b0aa6b4d8cb97a15133dd11e5, 0xd3541488b0068d91a99300a12c0d0ad02b440010bc568b247ba0202a0000319355e00d1aa3601412c0d0ad5f89800b4cd00a02417056b02e72269bd1780002581a014abc0b4cd00d3541488b0068d4c9805012e94650a8, 0x11600d1b235326014188ad03409c239163371685fa2909024d79a601a6d8d718f704e0015781699a01a6a82911600d1b00557ab24218ea5682b40002955f3340319300437dd28980004bd2f0ca8474404c04b00002957ccd, 0x9c2d16282700000c02abe56a10c0a800013604f8806327354018050040046fa36420c981a8940140000319300a02666aaf0068d51b0160140542583104e0b82b581738e88521bd8b400c0009802a0295781699a01a6a829, 0x2c40c4000090ac1540b58100a01a6a80364d361bf03e8a817a7c1930e61d0f882e84705dae21409e10dc181a38b55c178606242d0b813f0520000b009b02014034d5006c9a6c37e9f064c398743e20540d32308762e67cd0, 0x9f064c398740aa7c42b02e07d01a2a44a0bc0a51aab6982e0c18a149e906a0447d47133ec5d44212714b4b6505ee28bf9ad08e0a4004798f697c2380002c014034d5006c9a6c37e9f064c398740135b04cc191742d997140, 0xab6042b006327354018050862a05eb269b0841bf03e80d1505fcc134c17abf8270000242ad810ac018c9cd50060140b3260e73603a37e9f009c1f02980d150e105e64610e60b5c02c0000b009b02014034d5006c9a6c37e, 0x360275405aebc47f0ed7aa12c0000300a09c034d56587659732303405804855b0215a3882faae69226c544446f4d2c8b68a18062047000026c09f100d354018059b00a5971683b33e1bf0310002cc5a4cf0520000b009, 0x12156c09f10ac0b8031939aacb01b8473b30216a32e34a0f86c3950a53481dccf5e20a81500000601413b2338406804855b027c42b02e00c64e6a8316580dcecae4826cb984cf808e14825ccf1e82fc8a9918a843c2d831, 0x9aa00c029d965c10c540bd05400005016013604f880632600c02b266780683e2be15009c0002702c0242ad813e2158170069aa00c02b230340c4154d8052cb8ecb7e07d150e29a4aae05800031a2000c028276467080d016, 0x140242ad8105c0681d40610e3a023800252589a88270620009ed6899e09c0001f25f5341f016000026c09f105c018c9cd50060140501604e1ce6c029054dfa7c015034c8d9f843150c31a796221cb166782201400003193, 0xd3566c1f10520a80b1930068428803165c08c118000120b8398063273550851069e7c41482a9b00282ad810ac00c02ac509e13a6790e6193e2a697e08e300e12a382d09e188b839f3050bb4210e08c1180052008c11800, 0x237d1b04b12e9140d05479c1340003512812c00006327354118021be8401180000d354049f105336005055b02158c980300a0a80b023150134022be65c06815c9ca200e8b40b58263a4b8c1a8648e01180000a0242b00a, 0x86154f88063262a41d04780cd70e5a224547324e847000028028030460242b3332fd6052285409acb0540430aa7c4170063273544bc088340691c3ce99e11d84d8b220c29ad85200008c04d813e21581700632600c02802, 0x3e20281184706ab903e95d19a5f89344d014000268230140242ad813e215803193006015963330865f80f852384a8c2387b5ac13c274319830199f0e808e00004d8100a00c1185648a15026b2c1500b8291c279c0299997e, 0x2bd150d280a76a49a6aae426e00c02b1619b3e026a29506e3e7804d000018c98350fa6966aae40030649082aa30134000063260046fa3609611c000063273541482a00437d0802900010c540bd046000031939aa00c04856, 0x40a28655af10ce0780002900c64c118350fa00c02809646220a083608e000031930460d43e80a9aa00c028092bad2814847646220bf1419201352540746a8d825c08a223a4158cc83e1741480000d1351148b3260d43e809, 0x8e8018c982306a1f66aae426e0280180508e069e5abe5aa078d31a5283240e282f03c0001a80a00d3557219308e0696ad1004600c02abe01257814c74796d28e102a1b1578ec93706d01e2581e05e8d43503e0bae55e8c17, 0x26e5797207d0460a6af47403c008008df46c8405eba47601527582a06d12ce8a2915cd1423ab03480e0258f42113e09e01e00122e3b9d722412c0026f1a6495aa047000698d29410540a8000e38950188482a000024af029, 0x9b440011f92d0e6a7c04b00001a6acd803c64c01805420e4c6f8869f0c8db881aaae134000063260a40f4d50060149602a9b0151962600e8230d2036001269b61647523f4150000862a1a7829000018c9cd500601404835, 0x7340e42680000d3540184700a079994d80140242581f5e1495252498c863c1f84b00001a6a80308e0140f3329b0028c9b290966903a323034af96a85ea20efa7c3536c00bcbfc7964012c000069ab3600f00300a0e0258b3, 0x64637c2580000c64c1480a006015a7ad51be0699184e0005f80f84d09a000034d500611c0281e6653600519301212cd32604be1d02681f646068e12d58474411abbe9db3e10992a0960000f00a00c64c02af95e0b627c3be, 0x1ee0780500632600c02b292fc07e80af95e03981cb7f09a0000319300437dd204b000078031939aa00c028470520d99904b9b01359484e37b44191a101be0d8000063260a42381e9aa00c02b329b012c26b2909d44070a10, 0x862a1d204f0f813c0051a0a41f00048b2dd27a4e96f0a40007b81e014018c980300a0259904d09d22d929d7394080892f05e61780fa490ec2e90134007cad8278001ee078034d598800c02cda3f22cc8739a6193e027000, 0xa4078051930060140491293d27431a265e0bcc2f01f0ec2e9a0076000078050063260144397e03ebe57804810e000032229160780500300aca44508700000c0281e65801a6acc40a5368b50b365c1f4000361ee12c03193, 0x5f07c4a00003c02802af31333d930093000e9018d101140000f00a00c64e6a97e03f4057c8e6035270438000fa00c0281e6594402704e0000780500632600c02a220a4cc8438a80ec48d9497e03ebe5780480ec00003222, 0x8f22299041a4c0228002389588fd32c5a89a9313ca7d96c2280000600a0d87b84b00607827b2c9ab3126d0b309ce4e7c16821064d9708a10c1f405009652c8ce50202fe6ec732f07521781f0934922e84a10510c000e2ab6, 0x404bc179cf80bc0f9248ba128ad98687600000c0281e06c3dc2584f6581d8050069ab31004cda1664399704e7273e0b40876462180d1c2694af87305e07c228d21a691d55c4cad44921380005e04e4a5abb6605f55cb8c48, 0x40c94ddaf34922e84a2b661a0680001e014018c98052fc07c43af95e00e42700006c3dc2581e0140142787d09d22c3b01f10ebc02682009a0002748b06c3dc2584f0fa00c0281e65802804b2964675ce502064a6ec890e6, 0x5e00e40d0000a522c0f00a00a025c50205e69257804f09e002458f7014014eb9ca93c808fd03e80c13c003a03f8ec02700009a0d87bb6c934ea6898529162802581e01400c028096581399181a694af8732020bc0f9c54f8, 0x340000f00a00c8ac2d1f77ca55c1c8000135780f0f71cc0d81ca744374dcc796e06c000031128991651114707200225c584c13c493036000078050063260141b0f709adb24d3a914144c2901a150e90270e609e5f80faf9, 0x3c0699987300d3566c04b89a8882900a326d29dab236522a1b649a748ea42704d0000191105203c02802af002a1200a80003c028034d50060140481a0e666d6085e03ec98bd55e06c0e62d2222f60c24ea7445512e11a60, 0x3261203249d1908a80e84800001a6a8153361f02387d1ee12c0b000034078034d500601626b330e736025d4d9f00541f0169200540001e00a068034d5006cce6c54d9f11351105202c0bdb904d1cce29d11bd02c00002803, 0xd3540a99b034078c980300a3de6c054052851962a50e80fe8b04d00000c028150900695849a6d801a6a99b03c64c502a57523de6c0540528519640715c12c0001e01401911052090bcd3a112090000032220a5354cd81e, 0x9001a6a99b0060546f00503ccc8051930040046f87446c2ba25af334c694dbc7f4280fdcd0160000240a8164940680a80002a120034d53360680f00a0060155836c93412e25c585e6135d4d1307f1fd28c929328ac0d000, 0x967f0190779f00f817b5c8413040d00015010c034d53360546f00a3263fc7784b00000c0a8de00a0799900603544c1fc7f4a324a4ca2b034000018151bc0140f3326d802960806326a967c03e3eb241e382f228d400d000, 0x34889d4bc9f05e081f384d0000780500300a0546f2c10bc0f897b2665810e7c30900c64d0a1a68a6d7072cc168212c0000300a0780a8de02ccb05404309001a6a99b014b04c9c4b8b00682f01f34c981934eb8111311b2a3, 0x9aa66d9949a014b040d0a07353e01f30925ec9a75b4a09b2423f82f09d01d0a44c8a6395ed4c13df228959b3034000352271cad04270000060780a8de00a0296083e25ec99960439f0c24031930bc12e03a350d4d70780e5, 0x46a8d8270f003b26427a3009455c0b00050e5402780001401a6a99b0060780a8de00ab041f12f64d3ada532c0873e1848a80912423f82f09d01d0a4531caf6a609ef9144acd984d00000c0281e02a3780b32c15010c24006, 0x4c0c9a25c079d62811a8ae694d01960c7086c267c13565e72a4b4790ae9340d3040340014599e034000240069aa66c018151bc0140f3326d80296099302ccb02181a5e6281cd4f807cc2497b269d6d298184d0bc0e425c07, 0x2a3780281e664028240160a806825a14322a94504585e68c81fc7f9329440b0000340587b8480060546f00503ccca25c071402b952b2c9f010d8484b0000582a0f709001a6a99b0060546f00503ccc9b600a5821780f839, 0x64c5e81ba4900d16a3222b0b47ddf2cb5586bc83f83f60863ca38540340000f00a0060140a8de582059998398b406a25c074520580000603c0280180502a37960b330731691101f64c1793005424cb44734232f606800003, 0x34001c9b959a40680001e01400c028151bcb04048164955799981f06e068930394c00580000902d5780181e02a3780280a5829299981f64c5e81b806444ed5c7a742240e40000902d5780181e02a3780280a5829299981f, 0x39400c000161a600c030524441f03e8ab00b3540f01a9f0c7000a3546c0280a8de58217a11a6082e0f897b2662837e624da2d425a2d0360c451c1ca2b96d2de5627706c001c82453860e4004c49b45aa8d01a004cb1970b3, 0x125d7100900000c92573adf5c8c354e0e2ef8030008074aa0dc82ac00140000900a01801cd50140780a8de5820586987c0a41f51101a0022ae7c03e46a8d98e31425e179930f08463993003649466e2586a44e39505c9f, 0xe9514448066c0280a0862a00e02502a08c3e2100eb311994da9160580d4f822efdd709ee03c00041a8a61c0680000315c2b225c474948d1dfb5a1ee058000581011080a8000074a8a200672d5d0c356f2840257000a, 0xa722104e0009cd3a26193a1340004840212c0044688a8d02400049492e3903f00000c02d2a2889000f5100040680f0000060fc6d0bea86068dc81a00000c5401c07245c0d13e07e00001ae106d5441c800106a2989836, 0xec000018532486e60d84d3643e5d7b1c0e84697d35737c1d00018931a1d0000030a6490dc84809c7040ad3645044a0d84d36426c15a3444ab7a128f9510c722491a476d982a0000075d029924a6cfdc15ade5ceea07b84f, 0x1bc0b5910779d615000003837354058760680fe3940d02b3660644b4768051404d2251666da319bb19a6f87784b1fd1387700000e0d9b200a1dd4407d0ee000dcd73a18d98c30fe2c4e5c3e800006e5a9283e0ee0026acd7, 0xee00001c1903c0fe25cd50908a08900b0a6150388098366c8923b137c6e43c0ae09a0d2378de05a7996107790cc669702077727cd687400000c0f03f89735424228224138e084b02a0d005c6f00b4daba12409f4c02a074, 0x1a6c703a0000060160dc1903d3540583f02a12e2584d0a81c4048ae0ea1d1cb2b09f034d8e01e0010642a0090e207a6a84809c7042581507e0d09205374a1d1d78732f804deb0f70ee8381f12f0e80026a8569d902a05a34, 0xe8150000f79d89b43a000a5f57e0bd7c8510b00f237ade510c3054000210b281e00000e0d80503c8f93fd602aa6cdb9c4b9aa1502681509012c3880915c8a03a9120e86e49231c234d99444258fe89c02800006e59584f8, 0x26002972608a101e258250a74bc921b93a4db24d0ae140d59d5d300a81f5f010c1d60d4cdd3622402c708c3234c302a00026e37816b3c57a0643e80000698203c4ba5c094dcc4709c8d0ca0bf9aa1520f99b510179df86a, 0x97137c20d734aae84b082104200147a19042000299b90f14b82a37a1eed4c6f02d64eb09060210411e5900200014b93045080e14c921b90f0096979d20e60d4cd97c9aa1519384838204d910f7a5acdd6120c0420823cb20, 0x8d0e65e4494ae0840004e02b01e0f29d49492e980198e46fc2d82000000e019a4897354242282248043b4d902a0d23781304132a75c594620863320002600005cd50ed3666dcdd09c14c921b90f14bd2a0d94628b233157, 0x3723a5bdb231e67ea968708c7345248559da084000033a405427020043114e0a016f74c201c158388de162404b30e0100000061380aaaf99a7491a446382805c1b7b9953e2980788070560ea3707d0b1785255d29752024a, 0xad906603a49abd1b954841270b21724ee2a92689d2e754f39a483160b22d96332e1600840024d52e5c82085413883c9c84100015279124116150002a76675344e054000cda990b00820022244c428980a449034acbc7db65, 0x90e92432c6e0b21243d8210011322ca4d52f5b210c1980f5fdd6a2c492a013b50e88b18e43cac44464cd205e4cd3164ebc32df43c7c35e236104005230226044e9bd89916526a972e4099130a964a88a2222c81b11a60821, 0x90c3e93b1d30cad7215cab5e210c24a5d250585c29670a800098a12092002938595ea6e49235c5b442420800a46044c089d8991652697204c08420a144c0948a449083f05cd2a2c88a888c9c9d93cf053996f4cb326752f7, 0x431891341280a8b11b1488420840001137b1322ca4d52e5c8c0d2313a08514a3546c65683cea44492645c9d93d1ba0996f43c8c05faf709422420c903481502f2f51f06e484ad604200126a973487484497282efb9f6263, 0x97854cbaa840b2150000dd3bce482c80014c7582a00089916526a144c10264809d34b1ca311034e718c8c04a0011322ca4d082980a44098375c42080089916526c218328b20909dad8eb604d7c5010b02080089916526811, 0x4c09a2b02804ff3a930c9d93c5bc2543582e8b0685290bc2357a8f819e424250004682ee94c364781280044c8b2934c0d2308212a10c1980e8b0f6854ac0a0130c9d93c8905dc364781040024d52e76cb942c55a9742a4bd, 0x9b51ce620490011662626049a12a4327652e690b92734cb2a930c9e8bc5bd1b8594682ee94a4928c3ca15a0f0929749c9618821942480050e5703280052e6921ac174583429485e11abd47c0cf2121640044c8b29354b9a4, 0x2cc124000a63a81040001130348e2c8210830260d89d8e518a9526594f2a93b0210000441084189916526981a469802a04a0933a939b254c2d7e6d4d598810400523022604108418991642a04a4c093424b258c498524b5f, 0x60610410c908451ecdd84998936a4f4dc2df37a9381080b4a12002d960e80ea9e1094151ee01000032cfa05400032cf984a00108a3d9bb9214aa53cd08130b61323448111a58441402a8ceab872da125cb2f507c12400287, 0x4d4b8e8b2aa803102482f5884ecb7ba08c7358a337e092001c59bb88e8d05fc121acfdc2480083604532c0989916539cea4951ca954a79a07b420810a5c745c801000106c08a658131322ca739d492a3952a94f48cc099d, 0x44909620a5a02000204c4c8b204539cea4951ca9198133ac0c08214092a5e4842229069602c4e78c4611a02d1eb04d73a01546e58080000229cc10c4c8b20412949542906d32c099d492a3952a94f3429198133ac0e65041, 0x552a9e7915f1a34f90f1399b03d59b5320fc2b0223141f611000294088f3022000af90b61626109200010cb898e044c0d2381204192c626340400041b8120462cc4c4e6996751ed4951ca950108330aa17c8148f3126d49e, 0x17e89e22c428c6a8c2a95e607568390ae5a01240041488f1182a95e402a8d81d5a0e42b9680490012e263b25400980c0c1980f5b124c738293120f4440921113442c55a9c21d04400069235b254c12e263cc10988b64a1bb, 0xa4716592a006351ac2204908800024cd59af3642480098f166264c40933a924c638288d1180bf3291144dc4292a7055182e590b92774d1a372688490d62ed883f049000e52ad4d8158b42c082e64cf5a97cf205c00024a34, 0x5c0b80044c0cb5681749705c0009c2e49dd548f019a9a2dd48586500010c5414e9a28789ccd81eacd8ad0540b2002728af0a80022cc4c88a26e211c15460b89c2e49a35488699a6ea1280044c02074810cb898e09808981, 0x83ef04de02f07cbb4090005c8b2173d52334c8dbac972173442a00072956a6c0f50a8cd8518120240022cd230432e2638110889ce264ea49492639c632df050ca026020749120bf46125530181abc125004773481282c9bb, 0xaff0a2be05e4872c2162f55014b80f4358f7084e0aa33aae24080000891322c8114e73a924c634950511216f8e7578082603a40865c4c704c606918494602fcca20092b1dcd204a0b20b809138590b9181ae7b02bd42f054, 0x4508040a834806042264eb6f43dc3ba0ca831f51281000000e6a8488968a00a8348067480989904132a75b23a4b1ca2c8ae0bc952a081044a2c9838100011300826004204691c590889ce7524a49318e0a16f44804a0cd6c, 0x14bc67d1004a138241c1450044cd8132889000301e00000c29924336ebcdc920a5e33e8802500a8de160ec3cb349d8b7a9d740a263d9a5c048c10600260012ea404b32f009000090138e080507e040088000073542444b]
private def sub_c_0_6 : List Nat := [0x2480140f4d500c5111bc2c026391d901204301624a250260012ea404892f01080000607a6ad2f19f4400314404a8dc764d20a6490cdbaf3caec6161b924001409b7a451409d93d9a5c048c1060026000cd825a5e90003006, 0x1000001d2f19f440128532486e402813896928ce83f75e018a22373cb0b0763b148e3fa6912977e8d00f100080b982f05c0660981725d1b72f4098000dc5d97402e0001b86eaf804c0011aa3486e07800003a5e33e88053, 0xe97aad28804e880532486e4220fe21ceb1605306121240028a192db82200000624413b3005c000018250a6490dc8ec8043f8948276ae04c0000304a14e9792419f4400980180f064ce83f47c3b9d78083cb009d8929, 0x2600001825a5e6e40404a0e2652239780a804ca2240ae601aa7d1016e2f81cb092220200000304a8dc0982ea20110249621b0cc00980000a0fc0805400000c12d2f00301e0c83f47cab4a2013a200b8220492c43619804a, 0x609429d2f2486e51b82e093009985101b02cc70357a604398484900014c921b9252589ab84900000c049b924814c3c025a5f33c059449a048156a40ae601aa7d100962feba8b798911ebccda994146aa48b57e6ec62327, 0x720894e9b8f0a80000180b070511569b300a690cdccf9a00200faf60d01465550147e128000030160e0a22ad366014d24cf9a0020e350272004c00003a5e02000c078320fd1f04955a51004000010024098499aa04404000, 0x54e0cd239d04b32edc4cbc2e8128000030100166780b2893401c19b55a6ce0c813094e40ed0249552ad7b23b0bd5c624a340a889531a6588f31225c9f09092d119d3382e3e843839e04dc0980046e6ce67cda9a106645852, 0x9419401071012e61d24d20ca000018340268de162405c876404005804cc28820117e360598a186e16584b239f05f80f9d2085021a5a484b32f032800068b909b83599aabcff0e09f0164000030268de1624001001603a9d, 0x29cf807d000070540436124f83d8008569760d07200000c0acd50382a07f10e5780a4f287000000d888441221b8000159aa66c3e01c15010c040020288419901615722c0b0000ca0701186500000c0983446e7649b835, 0x17e378394371da1ee7c3820fa5f80f9d298b40a121775ec3a16085067c1f40000302610c540159aa8dc328160dc0161619b0e0804390ed17f0dc0e10e0527947f240062021c117e03e748e83b1085021ee34b4901f65e07d, 0x2c43b42138503e20c004d50220440007d80e1281f84a00000c098431500700acd53368dc3e80180f0643724a496439ad4c188f0dd51a3c8261f4000030260566aa3785866c0e0a80860c43280800a058370fe21c1c014a01, 0x10d020430000940443280800b12c662280bd1304202110c2180022844b18843000006749250990430b11b9b338d33e6839004200001c0582f57c420000070b2be40577e178ca04286e108000038594400120117e1b839437, 0xfe1fc002416081f83f0006d84959908700000c0984a0228de1607d0ca02002d7c1063b2690877273e04180000604c2501146e3f850cd210d4400131110e0000180502612808a378595f0cd87d0ca021bd4ca9d61092555f, 0x70283c44800007356624da9b68de6ec2c9be9003f8005831643f87e112cca4d08a394e3e73a1b07a24c1e8007427fc810930012582bb208f2228002db2dd25a3c8571120002d2540fc1fc2d000a092da5bcb50d25cd61b04, 0x1002000044688a8d026058002af4450000069354bd415381611632c88c0051a08900000e6a9d264d3296085e9d65f01e889114934f106038c8dcd9cd0720180004b898e228003269d65f26507f916148e533271f26850093, 0x10475d2a4590b4000019d20bc04a1623736733e682f6720088110003a4c9a6517c9d6b042f0870b40f43008992c728450804020559604e446704563036f6cc822cf807c34ea3b144682ca031051ca18d0583d0000062232c, 0x7b335578209ab310cd82210808624854858975201449792f43597550a9b25dc9f0c089603c190b692d324f8a601683c29852e6a087565390d98948d898ab1d95ab30400024f9d289692c2d38f2dc1e231cf828cf1830000, 0xae4dbd4f89d6b982f01f07d0181103d804c8c94aaf6cc0880000346901a690a11fd11ce70b23ca50266bd97b47101e8000061280981146e20c0f42c4801f43280800a5c51cc028a512438a5d4212f01026e044000019d2, 0x622cc0b105400000eaa2bd07a000018130940451bc2c0fa194040050443b2880024021b8391621dacc1c28b32fcc8a8102200004c2501146e3f8115100041b8110000061280981146e20c0f0404393487f2343361f432808, 0x22000018130101943e84a0228dc1100905c152011292c416a6c4d265933557bac6af3e011000006128110090261f408a370ca152011622532726500800ae4e7c08603c0b0b8ae90bc07db332355e16800003a215d41e8b3, 0x12150000031500880980800a66d1bc2c05d008949d92c4129960de9b02cdc9b119f0390391708692b0159782e2af80e85e03e1701f366908264d182f496bf4e2a4f0a0150004cd55ed5e7c393759348250009aa0fc08c0c, 0x6541580f85f08400027048382084000030260451bc2c010014108120411253981600000c008ae02215038a100268dccd822010391140bd0280c48901610ecc9cc2154de3fa693a90887940a0000021c4118160b40002a001, 0x6640742916a0280000181133600438854027349d213700a8de160140e42b811021988841200086641483fcdb9bb386718420333900e82d64c17c0f81d00000c0899b0021c42a0139a4e909b8a146e02002c478688d0d8842, 0x5d009960fe2521280b0000861c03701400000c088540268de16240336088040050021c50805a1d83fa6901474912c9b9e549492c220e48109740902097912537012000050008ae02215038a1033604c044d27484dc0b177, 0x46f0b0cd8220100140e0291bc1ee7c01488ea8c0c8721dae08bf01f1800500001c0254400899b17f30603b5a494050000030260451bc2c336088040050a80480a0ec05d0087f0441c81c8b81d9868058bc210024000018ec, 0x2400a880130228dccd8220100143716221c051980161661645eb092f13e22399418c16c0a00000600a8806e21c5887f02e66036059b2c99aabdd63b19f05e0ff4473283181d298a7605800003026044871621fc04801510, 0x7593e2bc856040d5cbc10e88ea60ca0c600a001acb5b21c08000003622cc0b101d00000c09014aea2a0015100260451b80800a76572330166166bcb0957c15a654f80bc07c2dc05892681008bf44b3b225c1349605800003, 0x9d68940926330b278098000608967d16f0c6bcc090000054417210e6581b85401100000e951a60054427c09eb160700e8b36585b17200800000c028080260880899b46e04a880020282a2ba82e02c0746c0b3142cb266aaf, 0x70ef70a101100000c59805a54698cda37004124040e09e82852f8d8697334088139e6982882beaf20bc2b44e8a45740a0000062cc02d2a4be98019a3729466c0e0150461f014b3218722c62434958a8d3f25881108e15449, 0x85897d3003a88ea8c0c8724b102211c241db125e34eb7041180f8e85e0cfa7600800000c0299b46e008248088594aa7a25f4c069a880d8166284488e0697334088139e67640a03aaeb11e1b86e17a5e033b2303e741830ed, 0xac0440000384b106b201100000ccd802a200169523734c9812f811622074870a80380a46f00856815816b5a89d30623aa3764bf01780800000c0151046e0458890e3360740e0291bc016951a66b20543e0232c43f824808, 0x13d204c03a55056624da01e90245aaf13c22d4bd5d3a34bc543ae92ee5a885751b4af6b2d549950f8ddb9c0260026d4dc01c03e6f4e29c003800008288900cd802a200145401c072444148de0f645e7a0119820e9ad2b4, 0xa200086d5511022de6781aa5ea5e0ad43989336b28c101c03e1f42a26f3905f82d3cd0955ea5eaea0644abb300e01c00403a5eabe7a09ea550260dc15337582624da01e90009baf7ee1be7ed1012a3692f0c184b0a8ca00f, 0x92d27c044795b618d7980e0000bc2bbb70fc3780400000f3541f84b81801c000030054400280899e512682408586cc088da16e01d3025f9e82f807039aeb5e42b0518a4bb91fa0183401c00002a204448bb0901c00001944, 0x9c02e0180700b3cc1ed546440ae75c7201f06dfbd7438c8ec4f213249094a784c67efb45081100000e7583f80735402a5f01d50407800007356060480ed364270348071bcd22604bf40e2622345122e2c22e4a68c65b200, 0x1ecd4c098000068d26a84e02a0d005c4b02083912c1b84a174d903e892e591d9b9249430080000060446f03f9ab03010c6f0680569b04e80601c02d7409e49029d7d4283dddbb7a9d60440000307f356060218de0d00ad36, 0x9beab52aa3b8832200a23fadf5cca13835c14048f0100004d10381400000d1a4d502a0d005c6f837094d91a5426979cb1b90a604e860714774d94c813000e954e52d0588d51a44638204d5ed540260003988b77d1be05ade, 0x60fe6ac0c0420541a4038de0169b0114bf504084ca01e0440003f9ab0301081506801dbd0100ee040000039aa1da6c84e02a0d005c036f43dc5104846902ca3010026691062600251f624a2345122e2c4db45c8c66ecb6, 0x4760386542884b24121244025131144584608c6594674ea0380052e4c0851cb0120005f26500f07f3560602100e0140980e1ee038000039d71c8be4d507f0311a04b02a0d00580e837094d923b34a84d2f393a186e407000, 0x3648ec093c38503f850a446bc03d02c8908080c09c4a25f1c484b837ac2386f00e0000a0552d30260026ac0c09002e39c4c4848a22c2304632ca33a7501e0000183f9ab030088710900540580700b328be4eb01f1ca39c1b, 0xf93126d48b0209282b23b9549888949e93abcc3180f000038cd8076b4efc7b81000000c0752a288900cd80700a0280955d01e0000180700b3560180b0680fc0ac0c042044388090ea039bd0101ef028655414bf06e12c90, 0xa835c60bc0585852956a449772f12444c4d722c3fcaea092b518a7885403c0000301c01c02c1ba546cca224001e00615481476042b956eae75d0078000860700801000000c02c1bae297a4842501d4aa6799401e10c0a823, 0x92c02242170362e1c0400000706e1605600a980d300e336901224bc490c042e14a9765d00781003c5c53f06704c0400000300a5280742c4812ee5e41b4c09222626b9170ea1507f95d2b53c01000000c0280f4c097e7a423, 0x6014a500e8589025dc1b4be981224bc49113135c8b0212200443a8541fe575044f60200000300b06d2fa600212221600e4809125e2488989c4a54bb4d6158d319b602774ba25806603d142348b111d17253462a8ce0cad, 0x83697c04449858039202608a49225e26e97a9b24f8339e852a1d42a0229303fc9993c98933cac8b09e80880095f2b93d81100000c0742c4800160da604be022292489791265ea6c4dd3ac1980f00e8d11283c9f457408000, 0x200000180e0108dc694c49b522e67cd001f2aa0d23b892b3d11c479821327b8110000380423799e8fd3144c0200000180f01c0161641b2949013025f011149244bc97a1b0ba8108540464427e86f304262ef01000001805, 0x280025fa8f20804c0000300a0410a2600020380423728890003812ae4e594bd73024000018054c003c03a5e291094094c10220000180e0108dc694c49b522c0094448133e6800f00b574084aa02297d2f01a84a10c264f7, 0x288018cd8054c085008c2572c6945401c028ef80901100106dfbc090a75c5cb4ff0b010e6a99b1ead3c09000006038041b333601c02c2a020980088120862a00e014572e900800008706eb88589ab4a8a22403d0b8170813, 0x4be0cc034aa9568ee24c5229699531a259d65767d00500000c0280e336046ae81000e0211b94448003d1a447024a8c0525f34c704034cf9a07691fb858a54042b0060000440441a8108fc0900000603c0823400e03804237, 0x3e3c5ae3605ed434848080000180180509d356089a40030cd8932d010000028060061a202c494cb1692627996d2cd164474681317700700001401c0900c0000180500e038cd80f0108dca22400208d223811aba0495180a, 0x1c556a6c0710121d40781f06edee3a03e4732240780058ac186c00f00001a4406891c6923780b3926c9c1b0603e038000052ba57a3a00a00000c0280634911e0884e2ba7266a8084028d07108d0083de6c3c10eac9a7c087, 0x1a8afabc577618c440f85e0493e1bf32378cc22c08ba5aa7b0ca17888e04800010289024d2510087569721d95815100880002144021d700200014f4094aa2dc080da6042a0080004aa2dc888360200000180600b069009a4, 0x4c29a645845316c140d000348930e6a7d3eef95c74b796c925273c602c001971b23481cd5f578aef4e40f82f048f198434b6fd2105d040b025c276a0117f0d80a00002051008d6daf42ce049a4a913614f073580c0997575, 0x21cc31889b99f022c0a57507511e0a01a0240026690e6193e0d91a45c814d9713d6a25e19181f57c0687101e4bef19248557094047301a00007ce94f880f0643d23c6b0c18740246880780001f3a4692044248343980b45a, 0x1024d201102051059d4853c0485430221cc327c08b62311e0a508028050001a45c814e66cd853c1cc5990e6193e00d4fd546ec0730ea3a407e1241a02d16930a699166c00a000022040a20b3812692a44d80e75eab6812, 0x2e2c19de48903f3341f008383044270373453626a807000ded91802010002440682a523a0d0070107040500e01e01c0000500603c00b2d02003c004d853c040a20b302204854133604439889b202847e6083a6bcb5c34010, 0x74a3dd4c8851e20fa3ec7e91298c0380000a018018de6723dc730e2728e1000c198554405ca464b953c6d4bc97a5d408800006014e08e409d3540432d020038000010e202461008000018018059101a2471a483401c94827, 0x2403e6800f0004c03081200000c02c1a00e1cc1ab2d004005ca0f7264044572281211f5398070000180280189716129a311634119b0a31ae0440000600a00e471a491054a0d00737214c3300e022cb4010010e2025ca075, 0xc03005002024388024bee507b932418046764f515c1a823890510cc8368750240000180500c01c2f25f8341cc1ab2d00400404b941ee4c9060119d93d4572280d4c084828829a390369ae4e6134d23058ad33c05caa, 0x1e01c2f25f024cb49b8345c8198ae95a8234400a133056afa66aaf1aa048000052bb1d01a1d92641d27c3951e880e558140000180180501e01c2f25f834008008090244dc1a0662ba4ccecc742641d27c3951e880e55812, 0x8c889c0780000a00c0341a00e97c078120281787139483301e880c62aa2d9ac447828a20e0a3c53a5f983024648d10b10271d0c31de4cd02c00001805068198ae9d902136208a97070704440b31aacba6681400001801805, 0x128a10813301627225c588bb3c53080f00000c0280600e178090de01e0080087101284099c030160d07b9323486c9063069d81a01dc147868d00380000c00c0281201e01d2fc1a0280587b9329b083203c4b0173b026c14, 0x701b647c8e37f1687385d4eb2da59a2c88e0ea73133008068004728e69240b00000a00c0301480edce7a0100280000300300a8a07144b0693d0080140000166c09c016dcd1444b8b117678a61024000018051bc00800871, 0x6a4dd720662b54407210a2664f0024f8058decbf01f76eafa6680400000c02802002025ca13326e0500000300a01e2641a1bc03c0901402c042ae8380db2380d45a1ce8053a93396d2cc0236146803c0000600601697d5d, 0x18008710041781f48e78269010000834a200f48803c0000300500400404c8e0e21d4d20530102388547d4ca241b649a7760780000300a3de6a83414405996a280220680000300a051968040680100000300a01a2632d, 0x121c4014cd55e5243acf80700a1b89be05000201c1583c1c5713b175e6581400000b06a260014503dc089469ea09813000006014014530021c60a234194024112c199aabc3ab01070c28f2bbc04c0000301f07c0bc8b022, 0x3e0f8179160500000280301f06803c4c002024020f76044284709203606c0000500601a0d0078980040480f0083dd8110a450044a34144691d03880203406dc197e052c2983068076f0c0d80008e4b1dbb3299a0a400001, 0x9ea06c0000300a03e0d0070083de26001450044a345303c00838c144683280481a0440981401b0ea1b4460900440000180500c01e2641a0028a00100f0083dc089468a61c60a23419413911c7b91608404b022140a04701b, 0x28920eb800400001801c1a00f130078040343dc010010e20240d83526e1985e90a2793e07a144906956a7159ade06c0000300a01e2641a0028a00487100403c020f702251a0a4748a68d06501e04023c7202252e1d44901b, 0xa7202800006006015968345c856a88570288690ec8359a43d1be4f81c84820415d0150454c019a7203c000055015764148e0db16873a7d4eb2d8038000060160d00789803c020f703406d9695a06a4dc335102144f27c0f4, 0x5007681a1d9021362aec827202ccbf32e1ab334078000060140232d068b90ec95aa2002aaeb0b91c1b62d0e74fa9d65b00a0000180280365a0d17215aa207649b835008768d257028803ea60d5afc3920415d01504567019, 0x213540581a0369a426a618980322e9324aae528804b1b50a85c80a000018028030213562d4f149803633255138e528804b1b50a85c81b00000c028060173560c84b7282722584d8b4930fbc660340000180500c02839804, 0x7cb2da5ba790d305d1a4478282c276146233160af22589203c0000600697c050140021c40100400e690ed2698991f4992054ca9cc3238682e84e86a3456c5be23c249d870579b7c0687640780000c0140180400ea000500f, 0x2803c0f2698984c902c4b70c13539cf899f1f51c05e8e81d00500000c014018018b49313e9f77cb2da5bcb51ce9e434c1746911e0a0b09d85188cc4b2bc8962481e000018028030140500080400e97c07c5a9e29313ecb5, 0x4004388090101d5d90e40408162610a024238040006f8f40138200000283300400ea000781403c08134c4c03c0000300300a4ca2584d0165126c16365a008100000060159681003403c0000600a010039a401400800871, 0xec03006cd99b737e6e80800001401806008a00039a40146e42986603c97c0401465a1cc6f010036d4d4480b4d2440d947d6cc9940200000c00c0280a0cc010039a41ee021968731bd5f40400000c3dc0505300801cd21da, 0x20247600d807576690380240000680401500eaecd80700300500000a00c0201401500eae8380182cc0eb30a20765ca00d0000140180a806cb5721d92b500a8800c00001401aad010040a232daf4766884020140026a80b, 0x3b4398750e812e07c0cac158ad10280120000140180a02b3540e0a8004269d31e501a0000280302b3540e0a80863de6c4d2604568f280274caf0d900a00000c0200d014008008091d8049568082893480200000602801004, 0x834a8c1944793c7e80900000a018018040142a00acd536407021b513ca4cdadcf81220c4129da0f4e092f81f6961a0832c50745de23aa30320000180500d3e0020432b40566a81c1500c4118254022fe0d4082ef11e0a424, 0x15010c0c8441347940c80000a00c0200a02b354540120320084d2bc3ca048000050060566a8a80860403715a21c0640000600a00c0200a3480566a87c03808c128a80866c8068102b4439a8b5b3ca2467c1337347e409019, 0x260000180500c690020159aa1f00e02304a2a02180a0243f80c9b26a2d6cf2cf8134c0899b9a0207e40dc1a8105dd0c0ea10f27a4e81f60a18c090000060540e0230f8095cd1f95460ca23c9e3f406c000050060280acd5, 0x2b3543e01c0462a021b021344cc8706e00e1b60d18f3f87e63c007000018018050080566a8a8086048a2255026c080c8f70240000180502b35454043134c081c9110320000280302b354540431bc7a170813222b80ad002, 0x1a001a8ba61fc0340000400c98005000008018e9007000014018040862a00acd50255741c0071bc794050fe21c5680100d5786c8020000060100acd50255741c0073ca070540436a2110d900a00000c028040255741c00a, 0xa0180380a1ee4cc5fc1440212c6100265a1f00f9a46b73e1cd2020f2ec22599c03e0000280a0da63d9ad1d03e0009f30c03c0000180501a4387b86e088008f293302400002803604378f295a0040043880d3641115e0fe, 0xdacba2d06228f33557a7596cea073cf86cc06c00003008014050f7266009720c203d3e08381b99aabdd408b2f54d40f99c80e06c0000500601c050061843dc9980203d3e1012e4654cb81201b58a27c2f01f0b606c00003, 0x728048000070060140200a01a3dd7210e0246c80db51038051968731bc0429786d8b4188a3a7596d2dc73c1745b11cbc53a646d9a66cf87500340000301401002812364034872e41ee794488272660080d81c65a1cc0852f, 0x24e980f4f83fc4f00f81e00007c0087103e0000200500601c055100860480e13706a11cec97d65c5e070c4771eca4ca0c583207c003957ec14c0f00026e0d49252fafa0700000500610e881337284dc0d80000a00c7bae4, 0x9b458e623908607681100000e0180280301b4402181b9a43b26c01206a4dcec81c03ce5448cf83fc4f19532e0480056285e07c08a0a0f02bc2c98a81e0004251a44a80a578110000067649b83501b4402181b9a43b0d94d8, 0x4c299534c9d04a00204a5d3a4008008714206c9d31e57605e83106d4c29943ac8b64b27535b4587c2b012800812748013940021c5084cf2893401c1630eae41229c3046000013941eb024008ae1201b53a04d22533ca24d0, 0x11c0340000300b050854632120940000500213457090046000013940443b269144070ab4110008127480139412c00438a1004512c0c0258e934811822000009ca0960021c4990188e90511a023364f0c128250000943142b, 0xc0280a00d00c042ad9aa0541a0141ee0462584d0471680d24c4f91980880002c4c80880001401c020050060368804302406e6c4d21d86c80f55a002088388e404008c0881826505012a3478618836a610821d42938f, 0x1c0280301401806cd58060d0040153489555681165a03c398de5000609981ba9812d810396e645c0b0b61cc068b442b0a6039eb00d00005c8981a000014018070693540ab2d1bc1ce018f7144b9c258216f6c8e98018, 0xa00c0300a00e034544d58df00c1a008022138d225555acb4078180566c8398de4fea01ca54ca2012c6d373aec5605c08114a2e45b1c197d5de1582401cc20358ba244f187f4f86cc020002ef3e40380700002e7e06e00e, 0x1a2a2ad01206a4dcecc020db168311474eb2d873c17058792ab8d5342ea9aa901024000030030080140380801a2a0d201065a0d49bae43b35e80e54c08f4419717d142e567c13c0543859481100000c0287306acb407000, 0xa5e0200ab2d166076bc1b20db168a3a7596c39e0b9e402cea27c3536cc4380880000c01d579a12d0ee9d54f8202809aa8160000140181101a2a009575aaf442978085c87646a95a55e2cd9701500000c0500400a01808808, 0x80280380801a2a0070111ef3626932d0185689b9d90386ca8804772b3e09e1fe03e5f5970e41c2e3d9484d18a189c83c33b4090162f10080000180501a2a007015022cb46f01100000c0500400a044068a80255d6abd10, 0x26065810f70040000600400e01801809004052a756f5c05080100000e0200325500c0000080a8320300000b0035800080000e02001aad0160000080a070020000010085100380000202c0200001a0100080900200001805, 0x2b400400001008b900080000c004010080160280780100001e880070000180280200e01001808ae001c000431500180300000e01004802006014030392b44440300000401404004006040048000180180380300a02401043, 0x380101200801805]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6
private def subTree_s : CTree := (.leaf 11 11 2047 63 3467 61 sub_pt_0 sub_ch_0)
private theorem chk_s : checkSymTree 480904 1755936 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

private lemma scoreFromPerm_eq_foldC (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin 24)) :
    ∀ (xs : List (Nat × Nat)) (acc : Nat),
      scoreFromPerm G σ acc xs = xs.foldl (fun a pr =>
        2 * a + if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0) acc
  | [], _ => rfl
  | _ :: xs, acc => scoreFromPerm_eq_foldC G σ xs _

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 1755936 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 1755936 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
