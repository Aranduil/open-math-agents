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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, false), (31, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1755936) = true := by decide
private def sub_pt_0 : List Nat := [0x7604b0005e04b0003e04b0005d04b, 0x3e24b0007924b0005d24b0007614b, 0x2b0630001b0630007a24b0007624b, 0x3c06300065063000630630004b063, 0x7c36300063163000780630006c063, 0x5d4710004947101001738b1002718b, 0x5d6710005167100049671000396710, 0x49a7100039a710005d871000498710, 0x51c7100049c710005da7100051a710, 0x5e071000520710004a0710005dc710, 0x396810005d481000494810005a4710, 0x5d8810004988100051681000496810, 0x49c810003dc810005da8100049a810, 0x5de8100049e810005dc8100051c810, 0x354910005ec810005a4810004a0810, 0x416910003969100059491000514910, 0x598910005189100059691000516910, 0x51c9100059a9100051a9100039a910, 0x5a4910005a0910005209100059c910, 0x5daa100051aa100049aa10005ec910, 0x5a4a10005dea100051ea100049ea10, 0x59cb100051cb100049cb10005eca10, 0x5e0b1000520b10004a0b10005dcb10, 0x51ec100049ec10005ecb10005a4b10, 0x5a0c1000520c10004a0c100059ec10, 0x49cd10005ecc10005a4c10005e0c10, 0x5a4d10004a0d10005dcd100051cd10, 0x5ece10005a4e100049ee10005ecd10, 0x5ed010005a5010005ecf10005a4f10, 0x594618004d461800454618005ed510, 0x45861800596618004d661800456618, 0x39a61800598618004d861800498618, 0x45c6180059a618004da6180045a618, 0x45e6180059c618004dc6180049c618, 0x4a061800460618004de6180049e618, 0x566618005a4618005e2618004e0618, 0x514818004548180035481800568618, 0x418818005168180049681800456818, 0x45a818005188180049881800458818, 0x45e8180051c8180045c8180051a818, 0x4a0818004608180051e8180049e818, 0x4549180056881800526818005e2818, 0x516918004569180059491800514918, 0x598918005189180045891800596918, 0x45c9180059a9180051a9180045a918, 0x51e9180045e9180059c9180051c918, 0x5a091800520918004609180059e918, 0x45aa180056891800526918005e2918, 0x59aa180051aa18004daa180049aa18, 0x59ea180051ea18004dea180045ea18, 0x4dcb180045cb1800526a18005a4a18, 0x4e0b1800460b180059cb180051cb18, 0x526b18005a4b18005a0b1800520b18, 0x59ec180051ec18004dec180045ec18, 0x520c18004e0c18004a0c1800460c18, 0x45cd1800526c18005a4c18005a0c18, 0x59cd180051cd18004dcd180049cd18, 0x5a0d1800520d18004e0d1800460d18, 0x4dee180045ee1800526d18005a4d18, 0x5a4f1800526e18005a4e180059ee18, 0x56931800527018005a501800526f18, 0x456520005545200049452000454520, 0x458520004185200055652000496520, 0x49a5200045a5200055852000498520, 0x45e5200049c5200045c5200055a520, 0x560520004a0520004605200049e520, 0x354720005aa5200056852000566520, 0x496720003967200051472000494720, 0x518720004987200041872000516720, 0x49c720003dc7200051a7200049a720, 0x4a07200051e7200049e7200051c720, 0x454920005e67200052672000520720, 0x516920004569200059492000514920, 0x45a920005989200051892000458920, 0x51c9200045c9200059a9200051a920, 0x59e9200051e9200045e9200059c920, 0x5e2920005a09200052092000460920, 0x45aa20005aa9200056892000566920, 0x59aa200055aa200051aa200049aa20, 0x55ea200051ea200049ea200045ea20, 0x5aaa2000568a20005a4a200059ea20, 0x55cb200051cb200049cb200045cb20, 0x520b20004a0b2000460b200059cb20, 0x45ec20005aab2000568b20005a4b20, 0x59ec200055ec200051ec200049ec20, 0x560c2000520c20004a0c2000460c20, 0x5aac2000568c20005a4c20005a0c20, 0x460d200051cd200049cd200045cd20, 0x5a4d20005a0d2000520d20004a0d20, 0x51ee200045ee20005aad2000568d20, 0x5aae2000568e20005a4e200059ee20, 0x5a5020005aaf2000568f20005a4f20, 0x454628005ed520005ab02000569020, 0x458628004966280045662800494628, 0x4da6280049a6280045a62800498628, 0x49e6280045e6280049c6280045c628, 0x5a4628005e2628004a062800460628, 0x456828005548280049482800454828, 0x498828004588280055682800496828, 0x55a8280049a8280045a82800558828, 0x49e8280045e8280049c8280045c828, 0x5e2828004a0828004608280055e828, 0x49aa280045aa28005aa82800526828, 0x49ea280045ea280055aa28004daa28, 0x49cb280045cb2800566a280055ea28, 0x560b28004a0b2800460b280055cb28, 0x55ec280049ec280045ec2800566b28, 0x566c2800560c28004a0c2800460c28, 0x460d280055cd280049cd280045cd28, 0x49ee280045ee2800566d28004a0d28, 0x4947300035473000566e280055ee28, 0x498730004d673000496730004d4730, 0x49c730004da7300049a730004d8730, 0x4a0730004de7300049e730004dc730, 0x45aa30005e673000526730004e0730, 0x59aa300055aa30004daa300049aa30, 0x5a4a30004dea300049ea300045ea30, 0x4dcb300049cb300045cb3000566a30, 0x4e0b30004a0b3000460b300055cb30, 0x5aab3000566b30005a4b30005a0b30, 0x59ec30004dec300049ec300045ec30, 0x560c30004e0c30004a0c3000460c30, 0x49cd300045cd30005a4c30005a0c30, 0x566d30005a4d3000460d30004dcd30, 0x566e30005a4e30004dee300049ee30, 0x49aa38005ed530005a5030005a4f30, 0x49ea38005daa380051aa38004daa38, 0x5e6a3800526a38005dea380051ea38, 0x5dcb380051cb38004dcb380049cb38, 0x5e0b3800520b38004e0b38004a0b38, 0x51ec380049ec38005e6b3800526b38, 0x520c38004e0c38004a0c38005dec38, 0x49cd38005e6c3800526c38005e0c38, 0x4a0d38005dcd380051cd38004dcd38, 0x5e6d3800526d38005e0d3800520d38, 0x526f38005e6e3800526e380051ee38, 0x569338005e703800527038005e6f38, 0x45ea40005daa400055aa400049aa40, 0x5dea400055ea400051ea400049ea40, 0x45cb40005eaa4000568a40005e2a40, 0x4a0b4000460b400055cb400049cb40, 0x5eab4000568b40005e2b4000520b40, 0x55ec400051ec400049ec400045ec40, 0x560c40004a0c4000460c40005dec40, 0x45cd40005eac4000568c40005e2c40, 0x4a0d400055cd400051cd400049cd40, 0x568d40005e2d40005e0d4000520d40, 0x5e2e400051ee400045ee40005ead40, 0x568f40005e2f40005eae4000568e40, 0x569340005eb04000569040005e3040, 0x59aa480051aa480045aa48005eb340, 0x45cb480059ea480051ea480045ea48, 0x520b4800460b480059cb480051cb48, 0x520c4800460c480051ec480045ec48, 0x59cd480051cd480045cd48005a0c48, 0x45ee48005a0d4800520d4800460d48, 0x5a4d50005e2d50005693480051ee48, 0x568d50005e6d5000566d5000526d50, 0x5e2f50005ecd50005ead50005aad50, 0x5e6f5000566f5000526f50005a4f50, 0x5ecf50005eaf50005aaf5000568f50, 0x5e2e58005ed550005eb35000569350, 0x5e6e5800566e5800526e58005a4e58, 0x5ece58005eae58005aae5800568e58, 0x56705800527058005a5058005e3058, 0x5ed058005ab05800569058005e7058, 0x5e2f60005ed558005eb35800569358, 0x5e6f6000566f6000526f60005a4f60, 0x5ecf60005eaf60005aaf6000568f60, 0x56706000527060005a5060005e3060, 0x5eb060005ab06000569060005e7060, 0x5ed560005eb36000569360005ed060, 0x566e6800526e68005a4e68005e2e68, 0x5eae68005aae6800568e68005e6e68, 0x527068005a5068005e3068005ece68, 0x5ab06800569068005e706800567068, 0x5eb36800569368005ed068005eb068, 0x526f70005a4f70005e2f70005ed568, 0x5aaf7000568f70005e6f7000566f70, 0x5ed570005eb37000569370005ecf70, 0x569380005ed578005eb37800569378, 0xa90620109906201005ed580005eb380, 0x99882010b9462010a94620109946201, 0xbc883010b4e220109ca22010a988201, 0xbd0a3010b9ca3010b1ca3010bd08301, 0xba0c4010b20c4010a20c4010bd24301, 0xbd104010b5104010b4d04010bd0c401, 0xbd245010bc925010b24e5010aa4e501, 0xb4d06010ac906010ba5060109a50601, 0xb5126010b4d26010bc926010b510601, 0xb5227010b4e27010b2507010aa50701, 0x5a883110bd249010bd2480109c92801, 0x62c8311082883110728831106288311, 0x730831106b0831107ac831106ac8311, 0x628a31105a8a3110838831107b48311, 0x6aca311062ca3110828a3110728a311, 0x838a3110730a31106b0a31107aca311, 0xab14311073143110aad4311062d4311, 0x6b163110ac143110ab9431108394311, 0xabd63110ab5631107b563110ab16311, 0xac1c3110abda3110ab983110ab58311, 0x828c4110728c4110628c41105a8c411, 0x6b0c41107acc41106acc411062cc411, 0x9ad4411062d441107b4c4110730c411, 0x9c1441109b9441109b1441107314411, 0x9b5641107b5641109b1641106b16411, 0x9c1c41109b9841109b5841109bd6411, 0xa2d451109ad4511062d451109c1e411, 0xa394511083945110a31451107314511, 0x9b1651106b165110a41451109c14511, 0xa35851109b585110a3565110a316511, 0x62d46110a41e5110a39851109b98511, 0xa314611073146110aad46110a2d4611, 0xa4146110a394611083946110ab14611, 0xab166110a31661106b166110ac14611, 0xa3586110abd66110a35661107b56611, 0xbad4419062d44190ab986110a398611, 0xbb94419083944190bb1441907314419, 0x7b564190bb1641906b164190bc14419, 0xbb984190bb584190bbd64190bb56419, 0x5a8e5190bc1e4190bc1c4190bbda419, 0x62ce5190828e5190728e5190628e519, 0x838e5190730e51906b0e51906ace519, 0xbb14519073145190bad4519062d4519, 0x6b165190bc145190bb9451908394519, 0xbbd65190bb5651907b565190bb16519, 0xbc1c5190bbda5190bb985190bb58519, 0x73147190aad4719062d47190bc1e519, 0xac147190ab94719083947190ab14719, 0xab5671907b567190ab1671906b16719, 0xabda7190ab987190ab587190abd6719, 0x629062105a906210ac1e7190ac1c719, 0x6ad0621062d06210829062107290621, 0x83906210731062106b1062107ad0621, 0x73146210bad4621062d4621083d0621, 0xbc146210bb94621083946210bb14621, 0xbb5662107b566210bb1662106b16621, 0xbbda6210bb986210bb586210bbd6621, 0x9ad4821062d48210bc1e6210bc1c621, 0x9b948210839482109b1482107314821, 0x7b5682109b1682106b1682109c14821, 0x9b9882109b5882109bd682109b56821, 0x629272905a9272909c1e82109c1c821, 0x6ad2729062d27290829272907292729, 0x62d47290731272906b1272907ad2729, 0x83947290b314729073147290b2d4729, 0xb31672906b167290b4147290b394729, 0xb3987290b3587290b3d67290b356729, 0x9ad4929062d49290b41c7290b3da729, 0xbb1492909b14929073149290bad4929, 0x9c149290bb9492909b9492908394929, 0xbb1692909b1692906b169290bc14929, 0xbbd692909bd69290bb5692907b56929, 0xbb9892909b989290bb5892909b58929, 0xbc1e92909c1e9290bc1c9290bbda929, 0x8292831072928310629283105a92831, 0x6b1283107ad283106ad2831062d2831, 0x83d28310839283107b5283107312831, 0x73148310b2d48310a2d4831062d4831, 0xb3948310a394831083948310b314831, 0xb3168310a31683106b168310a414831, 0xb3d68310b3568310a35683107b56831, 0xb3988310a3988310b3588310a358831, 0xaad4931062d49310b41c8310b3da831, 0xbb149310ab14931073149310bad4931, 0xac149310bb949310ab9493108394931, 0xbb169310ab1693106b169310bc14931, 0xbb589310ab589310bbd69310bb56931, 0xbbda9310abda9310bb989310ab98931, 0x629283905a928390bc1e9310bc1c931, 0x6ad2839062d28390829283907292839, 0x7b528390731283906b1283907ad2839, 0x73148390b2d4839062d483908392839, 0xb4148390b394839083948390b314839, 0xb35683907b568390b31683906b16839, 0xb3da8390b3988390b3588390b3d6839, 0xaad4939062d49390b41e8390b41c839, 0xac149390ab949390ab1493907314939, 0xabd69390ab569390ab1693906b16939, 0xac1c9390abda9390ab989390ab58939, 0x731494109ad4941062d49410ac1e939, 0x9c1494109b949410839494109b14941, 0x9b5694107b5694109b1694106b16941, 0x9c1c94109b9894109b5894109bd6941, 0x49082000410820003908209c1e941, 0x69082000610820005908200051082, 0x638820005b882000538820004b882, 0x6c0820005c082000540820004c082, 0x3a1020006d0820006508200064882, 0x5a102000521020004a10200042102, 0x539020004b9020006a10200062102, 0x5c102000541020004c1020005b902, 0x3b2020006d1020006510200064902, 0x5b202000532020004b20200043202, 0x53a020004ba020006b20200063202, 0x5c2020004c20200063a020005ba02, 0x4bb020006d2020006520200064a02, 0x4c30200063b020005bb0200053b02, 0x6530200064b020005c30200054302, 0x5c382000543820004c3820006d302, 0x4190a0006d4020006538200064b82, 0x6190a0005990a0005190a0004990a, 0x5c10a0005410a0004c10a0006990a, 0x6d10a0006510a0006490a0006c10a, 0x5298a0004a98a0004298a0003a98a, 0x4b98a0006a98a0006298a0005a98a, 0x5c18a0005418a0004c18a0005398a, 0x6d18a0006518a0006498a0006c18a, 0x6c28a0005c28a0004c28a0004ba8a, 0x4c38a0006d28a0006528a00064a8a, 0x6538a00064b8a0005c38a0005438a, 0x5b992000539920004b9920006d40a, 0x5c192000541920004c19200063992, 0x6d19200065192000649920006c192, 0x63a120005ba1200053a120004ba12, 0x64a120006c2120005c2120004c212, 0x543920004c3920006d21200065212, 0x6d4120006539200064b920005c392, 0x63a9a0005ba9a00053a9a0004ba9a, 0x64a9a0006c29a0005c29a0004c29a, 0x5439a0004c39a0006d29a0006529a, 0x6d41a0006539a00064b9a0005c39a, 0x6c3220005c3220004c3220005bb22, 0x4c3a20006d3220006532200064b22, 0x653a200064ba20005c3a2000543a2, 0x63b2a0005bb2a0004bb2a0006d422, 0x64b2a0006c32a0005c32a0004c32a, 0x543aa0004c3aa0006d32a0006532a, 0x6d42a000653aa00064baa0005c3aa, 0x64bb20005c3b2000543b20004c3b2, 0xc000000040006d432000653b2, 0x67c000006740000003400000024, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xffc00000ff400000aec00000adc, 0x101c000010140000100c00001004, 0x103c000010340000102c00001024, 0x105c000010540000104c00001044, 0x107c000010740000106c00001064, 0x10bc000010a40000108c00001084, 0xee0000015d000010e4000010d4, 0xfe0000031e]
private def sub_c_0_0 : List Nat := [0xaaf4ae9652c00155e95d2b0014c2ac52fa5e002acd57a614c0002d55ad4a2ad8008f12294454a00125007549a8b52c09547024002a4012024002a3547a9552400540a860380053fa835100680ea8d52c06800a8b51aa4d46, 0x11c2380052ca5b55c470a55e42380052ca5b4bcc1998268ba00052ba5cba17913426800296d2fa7d4b40052da574be9ed2d0014baabd2da794b40052daaf4ee97000ab35629d52d0014be9652ea58002abd2ba594b696000, 0x5bd4e45e800ab15696f2de0002f695d2ea702f4000bda594b69b8bd0002f6ac559a6c2f40052da582f69a8bd0002f6abd2fa682f40052ea562f6998bd0014beab8bda642f400559ab14c45e8005d0239718a50014baab8bd, 0xb756c091122002ad2dc4e42fd78ad85b429884ad94e40017dadf0eb4c000029448be9772ed5f2668cd0005f8bc9122240000a6acafc5f80017408e5b6bec00029ab2bed7900017ab796f829052002ad5585beb7c000bd, 0x268bf8e5adc23c47d70ada26abdd789f714c96179ad93086657803a00023aad2fc5bcbed6f8295e4295745305f40ec9a1cb3340e97f2dc23c47d70a725b4b757c1f75b40017e55a5bebc8471ca5b8b6d7187523e24570ada, 0xea0ed76af94b2bc57a0be3eeb656e9092680016f52ca5ebf17908e5be892ad04c26860d6dae30ea72d6e11e23ebb17084d5fe9c976af94b029d78ad817c4256c8a70000a56f2df5f6bf052af211d569742ee5f46681d03b, 0x17eba4489ca0981357f83b4e44dd759340014be96ade5bf5697e2f211c130539985b61357f875076b8ce5adc23c47d7093417e9c96c2eb26e2fc002de5bebf17952fa5a2391255a14e661719cb5b847c8f2e1098b6c26aff, 0x2120001d0bf17e0003ad5a5ae2440003a0ea1d40052fa5ab796f88e5f8bc91255a17e130539985b61357f8755c64788fae15d2728489345dabe484a595b2bc45f075000b796fafc5e54be9688e14e6617191f23cb856d875, 0x1220a4471345ceba8c20a65c4b94478a60001305f84d5ec4d00004d098ba17791f0000e96f2df0981300003a5bebec2684d00029d6fafb0760ec0003a14e29c005301224256ead8120240001095e4bf0e511e0001d6ad2dc, 0x332000c18915e4bf1120f41deb390f39d33000157ab09ec610001831223d07a000214239742e43060009b89014c4288500026c891769370002989a89026c4d80004d098bfc9a80017e478482e95cc5cc530a60000ec3a91f, 0x39600052983122bc97e2241e83cd11d5b334328ffb9433400052983122bc97e2241e9228c2528a523cd11aa9ab66625199a8ed22145c741947fdca1ca00156d42c8b8e95014aa93a8751aa5d17332a066b99a000b4969d22, 0x9643a83b5d4b64002d814e9652c80026c8917cad800145e8c27f4e547d6b8009e73d94ea720012cd5f2bc4ed4225ba8d906a6e414cf4e89600029552720cfb800ab72363b488a80a36a1c83a8ca56a5cb5a2eaf165cc4, 0x5b22409b90b216000c18a6120b648489117f4b2ab9735d023a97d2b9474a2948f391520e6394e549462a5d4601d29ca22da0ee309d59760f2db5c38ff5b6002aba241e85cc470a65f8d9065b9d6d04656d0005b2240b9973, 0xa5955dd7b68108b840052b14cbf1120f4aae5cc4715d2ce465ce8eb1c0dc56e8005beb78848915b88907a2d95f82983ad5a2e62397d9340a92d43b8c21923217039e2b446d9b3266e2170f31616505840010b052b896e000, 0xa50aa65aa7696ea6d5f5295794227b0679e63cd11d5ba4e5102a27499f318a72a44e4a0a815172c2b75b42e11d6334ba1bc73cc01bba20039349ba1a72c20008f934a5f4b0ba1755c45d0004b095d2bd42ae20002fcb988e, 0x588b0d5a4884ed1d14aa939a05d4002f214b22a942a99ec61111d29ab672a4319a96728ce59f796aaf93b25896eb5e74d4b5b7518b080e964584000915b2b796f8a61205cc475573064d05ea241e8bc97e2fb14a47e45184, 0x24a49c934f724c0005f04c4b2bf4260003062449a8be17c000c18915e4bf1120f41947fdca175000294c18915e4bf1120f4a514a479a23914aa6ad9842c33826f2c45865d68450790c9da442b79329d2598ca3fee50b0800, 0x14ba95b9f7fa48ccd00014e240532241e8425790bd11c5cd6e1340764796c075a574b85f259a5b4be4c1759465ad674b3914905ca1bd5c23d49010d5c023d7aa517904987e46f4c11a9f198824e000531355b20ea95d2e, 0xa2049c498a80ec7287a9cb7b5120cb927000240530bd11c5cd6e1340764796c075a574b85f259a5b4bcb5ace1ea4357008f5ea945e41261f91bd3046a7c6620e5800a5829e9697309a2fe9752b75e758cd236757084919ca, 0x98ab2d51d024b0001790a5306244b0d28a523cd11c8a55356e93ca6930038baca33ef2d55f2bca1049e83d46a9745cccacba0449c000a712029a96d2ea5955e97d2b2160ec1484c23f260baca32d6b3a59c8a4829d24cab2, 0x1201d56c03b23d4b96e13417c96447173a5ab66844c7a048d8b72d796ea6e5f4d5505208a73c378c4992a46a5ea98047c6f5c0938ad51f9dab1e4ca54000ac150c929ce9d16b800552a14fbcb54ecaf15f2585613c25f28e, 0x24ea1659ca33ee6625aabe5789da84258a1295262d1753931e81236536b5ca72db4403c5cf1270014ac3ad2ea5a2f92cbc324c542353c64c093a37adb00120a67a745ae002968a796a9d942a414fe9514e1994a8000538a6, 0x17e5ce452414b0220638eb6d0d90b387976ab8c002241e8bf05308ea5d4b6ab8bf2e74b1cf11b6dc1e45589576a78600ba324c9600029ca2e6652a00014a29e968a6120bc97e1831228907a48a2c2906945291e688d54d5b, 0x99f5194480ea29265712e31f0514a6ae45c03257180014c2429752fa564d4c184d5d0b609bc8a4a92628494350345d719231f0515720a97ca5d0c39ca5ca000b98915d0239b42e11985d1bf2e40014b45398311d4ae96557, 0xa514a554a231e658493c7490ca55499f73313768aa5498f35d5f2e5516b8e3b2b09ccb1662aa197f3c54492700060c488a61214be95ad911c5cd6e528a523cd49c8a4a935d72a8b98e6628acdd286a0662d174f0b16a5d06, 0x4ea3aa3a2991a8825cc2e700129a522855cc002add27a96b928bae53332e263ac25ca0014929890154572800a97536a82e4000ab6adaa99ec95263ac257cb8d71800552ab6732e3000b7d7d8742c200052af212260e4555b, 0x5cc03aa32e9576b0a84505a06b0d7500014f4b57e183122295790f40760a69652eaae1309b22426a4d05ece197141e8324152486d618ea9bb20282ae755e84dcd44e0f82b912c5d4b6ffa1c1bc5d2000c18915e4bf1120f4, 0x26b4ac9b224aaf4b697afc2682f4489099712dca7a8d48284dcd44e0f837c5722531f24a2ebdf2889ac7e3bb8bce804a9884065d0de0776e8bb0001845d73817580055b38562abba1140d61aeb00049e452ad5cab8eadd27, 0x1542a6592ef0014b56c0be4b20ec8f52ea560e96fadc2681d6ad08e2e6b65182378debd49584911ecf1701705dc00297557a5a9643a8a624c2b9e1895460da9e415f5da000538a55e43d01dd2c3074b82611f05242c482d9, 0x5e4bf1120f453235104b985e2000538905b21d695d2e4b355e96d2f17c4dc4704d5d125a5c48a48328e59cb751a53d4cc985d93c176aee7871a87e2608de278c8bf7344e09f5aef5e0002abd2e150bbd77800074b709a983, 0x482bba62a7fa2c686352db2466840052fa5a2f92cd2e09aba09b9884611bd302707cafd0d09a10004244887517c9645352e09a2416cd2c17e5cd77c960ef22957cf090653d773c38d456d3049284e510eb3ab5dc000c1891, 0x24653c88c217301e4d080014e42448d2daae2416c8bd2680ec14aef92c1de452af9e149d4925448328e59cba34329a4c0932d8729ff2ee396702229a1000b656e08e2e650864ae05dc002968a717c9669752b5df22957c96, 0x5e248ca79118d4e604aaf300029e972590eb55e96ae811c4dc4852fa572292092615cbb4a2bc813c645b2b821ee3d6531cb0014b4538912134ba958905b22997e04d17e8907a52caaf20d78c8a55f25920ca30eebbcd0aed, 0xa92bad20a5498eb0a5c507a0c86d618ea567415782af5e2684e5af35e8d917b37e31068e353824c027a379a10004dc4852fa563dc7aca65ec0029752daae2f92c8ab12b1a97a000a5d4ac482d914cbf05f2594483d296d57, 0x84e4ad78000aae60cb988ea562417e0a639632c68b68606514b591d5b4b6800173a5f4ad7408e6c83e0a2b7e5c25d0e58005bebec53af25f860c48973a5eba04752ea5b55c5f2595d520e51927914ab572ae30e956e93d46, 0x5d4000848910ee1dc002a952b2f96d000a5a29d1b1a1000bec482d95bcb7c48909a585cc268bfa5d4ac9387491556d71aea96728e419a101d252534a4965294a20545b41dd77af03aceae109230e8000b984d17f4ba95baf, 0x1e8bc97e2361f0baa3ab51038f2de81f942cdf0468dc792b397bcb7736a69094be3f20016c0a70760a45e934486abe0a44a9c47017b8001202997e136448b6053af20760a45e93429c4465bbcb8b690d579f982912a711c0, 0x5dc1519418239128d77cb846d228cd09330d252534a55e09e44217da0ad0df59eb4c04ad350488049112498e3f2c940e2ea3cd2d27205655ebde76ab33f20020fbaa24cba80052d14f4be9591e5f6294848913069643aa24, 0x122b796fadc11c5cd6c9345df49e5c2bb8ee32a59854192bb9701706507d8fc9dbaa2b911b494a92038fc800a58bc0eb23600029c5eadf12260c8f03b23e132ab84d5d14b295d2e26b4b697afb14a4d16f2f5a4f1dc654b3, 0x9645f4635fc0017e0a621c438002d9120510a2000a58758eb000024ff4cd2605ecbe57d17d5fa00297d2c2fa5f4000bf09b09d7d0005d0135f5af90014b93026000155e960765f0002abd2d126bc0000773f27e400183, 0x3fe7fc002f214a84d09800a2f45964beb0009e682d46a9745d412fd5fe002915235a2bf400505a06b0cfc8008ee684092ef3f3291782f85fa00c018005de7591b2fa5dc511302e2006bc0872fe86e6fc018005e4424df9bf, 0x4228440002907712a1380014eb6121a43000bc852a0a4140028ba825fafac005083f32e23baff93151aa5d17332fad7ecff92cb313ecf0966abd099ff8ece446fcbf9e2a357f80012260c6f8df0003d1123917220017e2f2, 0x5ba0016e03a1782f00022426d182300005f82988c919000b644816c2d800295d2e2564ac0048a55e90db409e169129e41268c60003aa59790f200025917d1be25000aaf4b85a0b400155e9689e13c000471736d0da0000a5, 0x5f880d0180014a8210400014abec0e4630002405314e29c002968a7482904002df5bc1502a00094722956a989711dd3c944584a093fcd553482a5ba4354709d08add5151d66b2a15ba002452af9e118c9596c2331816e8bc, 0x735250002fc42c8580039b1683362f36324d1bc0022426d17a2f000306334668001e8891cdb9b000a6a5f2138eeb882a1a19191d52094e51b09e31a08406c00658d173a820000f4448e75ce80030634468800aae32c65800, 0x14b453a500e8002add2702522893aad2c21d0d0a988ef2e15dac2a10b68019f95fe039714a6948b98a2279947295f5add98b3f94d27d97d35557a1341037d4f4d629ca363791942cda24a0e3006000c18e31c60007a224, 0x7d6b1a63ab9584ac694529a0aaa4938f34e93da5f4f03312cd20a93410b3e78cd743ee75062811d688d280001e8891cf22300155c758eb000bf10620c0000a41dc4f43e001790a543e820001831223cc798005e429511927, 0x55e84d54c76a50b95495469babad46a414a93c50fcc71be85d5c2c292941e830ea42e000489831d43a8000a542e85c00012006a22add27a952e1284a693003967ad09e0aa6942e5576b0aa35083f2940004b88ee1d2ada79, 0x438b1075496928bb06fc875ba00009288a8cac4074c74a8b180780f00156d67ad09e122557a137d6b1a63ab8584ac65bd07a0ca350e0ea9e32506fada000bc852a1c438001280120061d14455ba4f52a5349801cb3d684f0, 0x2e11297f8b41e4c919e000a603d192324000b70790f20005cc472e05fe0016c9702e0002ad075678bb000517a2c9fd730005bebec3807000004aa521355e00d44250ab749d494809bab8d0baeb4a931d61507a0cba4fcab5, 0x8de0005ea0b4160022724a31ef7c7e3c825712a27a684940009aa684d00012c8be8e113c0052ba5e3f07e0002160a5efbdf00047c2618f31e00053a4a4940001483b89d1380012b28b12976aed0014aca2945000f2176126, 0x90f25d2520b8def20959452cf1296d8ae4d09944ac4f6dcda9240a02531023800026a2989492900155e968a014000026248490000471736dcdb800557a5a2544a800a5c99532800aaf4b8570ae0014acb3967000bf053114, 0x5b2240a794f00085d280120061d14455ba4f528b0ae35caa4a6eada01ebad6ea414a931e6a2c2a0f419749f956a871620ea9e125978870974b999e12b5db12a43c978e09a132a4a4fe84505c6101e001121368c3184004c7, 0x36e002979a3346000858297c49400011f09865ccb8000520ee28a4a000b195251842e0000900351156ea525042e03e9452955249c79cf648295263abe9cd2d55cac55267de44cf09aefad042cf502e76628eb29e96007800, 0x1e0000954aab600d4400f55b4a294aa924e3cd0bcc757cb6a5ac863eea14ba80300004aadd28a523cc93acf410e7465c985521d144527562afa834de5729524ca4a7d665c75a503466dd2c2da000239743884b0002979b7, 0x2397438d5c600295d2f208410000f33eeb52432da96720d49cb5588af282d074e8ae64cadd000a14baada00088a835035729d24ca22000b115e505a0e9d15cc994440017e2f24447dc002df5f619c33800a4b49a93ad4, 0x2e62fddabb50014be9617f2fe000d19a70ecb8dc089333e0029799f1260029752caaf4b697d3f1262a03b1887fa1d800557a5c2adc6800aaf4b03cb88000db8822e34b069d758001963adb71045c6960d3ae500047cd39a7, 0x8a20005f84d85d0b80008e2e6d91b2000aae31462800aae3546a800aaf4b85b8b700155e9608811000172aeb710e34cfbe25c6fd0cb9ae4ca929e7a018a20005ea014020008f9ae35c0017404d7e8fd00017f208ed5f1000, 0x286fd1d5c613a2ed638000a58744e8800a574b8974610005cc5fbab756000480a628650c00012007269444c7562b16702b9a514a5112d43ee3ce59ada93f5296ea13900b8a93874921144440b71aa315c890e6c8e21c6c2e, 0x24648c00528a5204801c9a51131d58a22966b8a2894333eb94cf8001102dc62b64710e36172e500004801c9a5114a2948f35a949e63ab144520172ae25d6e21c699f8e067c00528a5204801c9a51131d58a22966b8a28be2, 0xa4e1d0cf9235cb1463838812b29d71bf432e9952543b40267c0017f1270b9f2a5d94e0029725d4ba0012c0936fcf9577c70000ba026be57ca000440b718b0b9fa388126dfa2880011cba1bf37e0014ae978f85ca00295d2e, 0xa30fae38490a3ea7628800a2f3e968c700014a2948120072694454a42f31d58a225a8ac2832b993267e8bd187d73e568c90a40a762880002552801c9a51131d58ac59c09055cd28a528896a1f71e72cd6d49f5ba84e402e2, 0x58aaee82a1700004801c9a0e8a22a5528a5285d6a1f71e731e93ab18a282167ab5930e76832b9932929f59971d6b8d281b736e002945295a87dc798120072694454a42f31d58a22966b695849f8a2b115e505a0eac8cfc99, 0xb782704e000b1a63ab142f419624b729cad6838ea0e61d2288d11badb9909670d4bb2288005f61a835000a603d190b21000b706e8dd000dcc821675c6f24cbc510001d52cbc9792000471736e6dcc002df5bc1cc39800, 0x2b25640003a5b24cc99800560a21634c756285e832c496ea6683ab592c9d50e0ea3f2a9a7aa410e619c3a4511aa3ad90c9409c1a909aec644c5e5d16c5da319494a29aa322288005b83206400012231863000a603d191322, 0xe92593acb395b20ca72998a24ccb81592c4bfc47af546ef09e1832492c8627c70256e9dd19d6492000489090fd1c0002fb14e0c8190000ea965e1bc3000b611ba370004781daf55ea0009a2dc11e23c000a62c4588002d9, 0x9bb29c91ae583ef94ba4ae000ca5d182d94e0016f04c05a0b40014e46ee8e2e80026a96d2d8004484da2ec51000b701d0b0160000488db1b60000954a56000e4d28858d31d5880f36e85e832c496ead6838ea54d3d520867, 0x3d11239c738000532fc23646c0009014c5b8b700002400e4d28858d31d5880f36e85e83d06492af256ac4a94ac10e2b54eb219098ea9282c228a5b8e12dd534f548219c3a1702b2bfc47af595c759d3c052572bc0045d, 0x56003d534f5934951524afa4548d654864fd2b641a9696f2f16029298d2c0002a054948a57800025529581b701ea9a7a803934a21634c756285e83d061d4ad50e2c4492af256d1e4eb21909c941b635657b732dc46dce249, 0x9f6ac25bd071d48715acfc54d3d5208730ce1d284b219281a909c864eb2ce56c83578a594cd165ccbb168c982d8bb6904a24fa1a8000dd56285e83509589424004fb9f8664b78d86e7424002dc1b0360000905b25bcb7800, 0x53a2eb6e71149400557a581f28c00001e6dc351705fe23d7a95902552958003934a2124cb098eac50bd065892dd5ad0754d3d52087490cf213a945906a651bbc3a1200009003934a22a51b74932c263ab101e85e832c4, 0xa94ac0339b754d3d520a4996131d58a17a0f41a7e21c5883aa5bcfb2de1a8b81595fe23d7ad09427250585181b114692c839bb35d2da815a32ba48456a3ee20df1fc72e1a8000bd3f87f0000bd2686f8df0004484da2b456, 0x58ab0263d173329240000f9baa4a5c2bb97f41558cc79a06668ba1b97c9254a2cda2d48d6527e90c92400199a2f2fa782945954592480033345d09aa01bf4594a4c336e3aa4a2af4360017e2f24366dc0000f02400e4d288, 0x1e67dc09003934a21634c75621aaa52af54f2d95e50633eae4cc4f1a12000799f75b4a064c2cf5a0b2e434f154f2c0002175d32b800249a514a4fb8f35a8b6a8b9999aea064c2cf5a0b2e434f154e924004dd01ea4a5c249, 0x2400e4d288a941aa7ba5498f4a6940f33ee67d5c9989e267c004e7a0caf2848000d403c090039341d14454a492b1a63cd75632ba945293ee3cd6a4b0a133d96ea0859ead4cc39d9cc3ad5ca239e283120a1f49200294d28, 0x268710e200017a4d2965574483d0e007c734e680006a01e04801c9a5115292a3eb98eb18ccd174a800158cae7d600124a990d404801c9a51152a945293ee3cd6d47455ea9e7ba5498eac684ab933f22678beb51b2612a000, 0xa44a153ecb14920003500f02400e4d07451152924a994a8a5a94beb52f31e3bcb897cb18ccabb580abd09aa0a4342282ce4a4530d3ea1b1d4b34dba759eee6a78c94482acc5721f93f144e226a80a86c0052e4d49a8000bd, 0x98f45e584fa9aeaf149d068e8b1557cb757a00163199a2e95000249a514a56a24900086c3500f02400e4d288a94fae63ac6333315604b85d2a4a405515c9518072499ccaf68b4a45949fa7852359a92400199a42abd50476, 0x51152924a5498eac4cfcae33e00009003934a2124a5498eac50d86aa954a2949f71e6b695e99f5bb1d248acf56aa4e4c5069ae9e6584c533e00294d2802400e4d2884a931d5886aa94abd53d0933e67c00528a523ccfbada, 0x98aabe780705a0cf24c12b28a59d76a7f894b6e43a684ca25627b6e46a2217aa6e3ec8d4001343ec7d8000bf09b0d937000482abd09c4e928920570df8a321d0da4989e9ac001354d6924001354dc86c0006a01e04801c9a, 0x9e0b424c2e646a7d8fb00029ca2263ab142f419625071d46dd78abc56b384398749e01c16833c25659d76c4a90e499342657862551bb6e5ea220fb26e3ec001444c756285e83d06578ad64b2c41d46dd78ce14821cc3a4b7, 0x600039a962e2b503a2b142f41e834e13f2afc751b756a90535cb75e33c15507090ebb176a22000240531712e2000092884a931d589f6a50888fb000024a212a4c756203c3a217a0f41a709f91d46dd5aac45789064b26b, 0x46c8d4001cb71032dd5b682e8408fb222000239743823ec00295d2f20440800476910a34cf800534a664186a00004aa5003934a200786a33f2ce56c833ecb514b52844531d63199a2d315502ca580afe434e69ce9d955476, 0x912b7400199a433993b496922b293ed2257a0016aad495a9ac0048329c1aa3c00393528d5299f51a51275a225de8d63a2a94272590f0ef73637e462f87568d92a00012260c778ef000bf17921e43c00001c9a522bbc3bbab, 0x8eea3d4d2aa9d72f94e2a0a3f4893eabd000b51734f653866662ac057eaf673c76554af4002af5412dd602bfa0f51407484964a728fd224fab98002d695ab5259a8858d20ccca96a43315602bf9ceaaa3b2bd54148966a7d, 0x732b98000f4448e65cc80012260c6a382000bf1792096780016b4ad966a594bc839ad20a6329a4e8b026aaa0594885692dd96b44d5cd081d46ddce2e9000244c18f15ba001790a5442884002d695b2cd6eabd52ca5e41c75, 0x59b319730005ad2b56a2bd560a917328858d20ccccafa4548d4b4c55948856ec7692c9da5ab3c704e655e80057aa91582d695b2cd74ae68ed2dd602bf98d41e80d4501d2114e199a44b2910adda2726d482769072d59e382, 0xa26b366acd6442b494f2dd96a3a8dbb9c960001652b39872b8002e699f33a8a5135670d8002c057f33df58005551da5bac057f41ea280e938b9a89a08518b3c77ae942437dcdb9a000bf1792124240023a4b54ecba400290, 0x1bc002980f4646c8c002de17a08010000a5a29d2aa550012cc01a88522a694dcad52d0d96bd0857344d652b5986e68004b35ad2b55ec78a9524dcd29652ea6a413eb86c9d282d4501d2725850857344d652b5986af4004ae, 0x184002abd2d13827000557a5c2c458800122424410820014368e22173808190b231bc0e17fbeb2b48619dd0a2d4860002d92d45a80055a0eaced9d80017a8610c0005b2568ad0000520ee293eb000bec538380700016e0de, 0x52d2d68eac31d46dd6eb9c7340015ecb3006e6a3c48352c5394ccad92f2b152a55558b5546cf59d7221631443334853ed1ca3aa81652dd9ecba63a4b5a1a19e700705634210c08216227061364710e344ac02430000488c2, 0x93b21174a9c926ab9090df7370d8002bd4d72cd0c06a86d26686aca95d4728a27d58d47d0c0000d4af535acda38b2a1b4360008615e80359ae6944291536b9a884ad564a595f9f98eb2c2a2c9c01d0d8002d24431e241aa0, 0x1d27574b82678e6629000594b1a884525cd1e15029c9d32c0002d0564ae53cd0893a7e4075458a400259c99a1ab2a8e27d5a747e62ac6a290da1b00086ca314548386c00077ac6594b3d044b39872b95ad084e941ea280e, 0x5393a68b000560aaa494b00008615ea6b86cb368e2d298a88659cb0a46b762954a510a8241d0996aba561c76558ac256aaa58942273a748a4001c133c733424002cd5a5316585235ba885652d0a21149734fc8f120ea2aa0, 0x5572dd602bfa0eb98002d052144a3babd57e7e65bcc5564a8a632e600141e822b257a00135abd4310d966ad0a38b29694c58a52ca5600e57f459442e6a2151559504430001694c5442b2a3c4835412c2442e9a12b7691ac6, 0x5bab468ec96a26b414849d99e9da84ccea4c0017e2f244147400524a029f68b8004e8b16845160012ce292bfa0f4113a4520012ce5bd055549d249c87a0f41957ab05673c25c2908a4001444b201d51573436000b9a4cc89, 0x93b33ca227650533a69a0a70549dd808b6d232284b7323749c0008e2e6da5b4800aaf4b04588b0005cc5fbb0760000ba1bc0eedd1729a6348c01a185aa4e0016f05a0b40008f9a4348002979a634c0005e9343786f0002c8, 0x3f00001483b899130002fc14c4448880014c51ca38000988951280009847cc31860015683ab306600003aa59782f04002de17a098130005bc1301c8390015683ab3466800001a914fb46e8b5170a8a224b513a201c168290, 0x6680e4398260b4f059818644a48d729474946481b25061a605778c9760bfcde1107960d8000bd220440002dc1923240052fa58604c08005f629c1b03600047c261923240003829099e51c88b02898bbcfc3cb28e0005e9f8, 0x30c51d1492e32c4b80052fa5a658cb00017c9643ad2ea571c5e512e25c0017404d7da8a40004c45251c002df07412c258005bebec2f05e000a228b517a4c15001a913429f68dd27410b3d460efa2527661cd2288b113b508, 0x2682f4e01c00003a8dbaf1a2c001464b5566ad673d084e84b8000542e200d48a88342afe8b517a4c0da8e52298d4014805ea26b3d4649d2889d99a3300e612c91ae5a364b977b6911633dd830b2e80d80055719e33c002fe, 0x96f315554938eaac121aaf25d44d6829093b2e25f2824e8ae5055089ff09e8b4e241670293195456f7a93af78127501b000268750ea000a5f4b0bb52700042c14bde7bc0016c22b4560009bad832a6540002907713693000, 0x14eb6126a4d0008ad57a1396e351628df9ce82400183122bc97e2241e83514ca0972c350004e69e0ae51580057f45a5baaa560abe43ce6514ae678195000b05564b725c0010c26b96600cd0a885232b61b452a8a03a4e036, 0x1b3149b49285de1dde3bfe6a63f0c317e6831680011f2685f8bf0000ea965e3bc70014ae971282500012c8be8dd14800478560cf0018d41603657bb692461ddd5bb03b50d80052c3b47680022426d1697b800aae3646c800, 0x1d2c82a14486c84e2d31d6442d4772ff2d4bb19d85b24c3f08a44a684648d13f70b60005f3f77ee0009b9a2344000853426840017e0a61208907a1142b6e588a0005b83b8770003064d45a8b50014c07a31d63a00058518, 0x9071e0ca85b90eaaa5bac5a0eac6a2c9c01c16c000368f120d0c4c732aa282dac496eaa9582af9cf3c15c85b0009ac1b48351525a3c21898e654b8b3c7052cc01a090ceac23b4b758a9355c2c1a0eac689d109d751438241, 0x5fb53ea654901d274a219524c689328ae413138c7bdf35a6b133995000ba026bfc4ce0009b9ac358002979ad35a0000f1c064c1dd80a090002957d81e03c002972673440023a0035e8bcdb2077760eaced1950008601b4c7, 0x95a16cb8c834d72cc01cb75552c158184486abe43cb556b3c1682b99ce3a8ca8745daf25e423324cbce2526032a0012c8be8d4bcc0052d4668cc004c78f12dd57cb54391d1584be0a890cc24c500744944cd4aa32ea6627d, 0xd4b15622c199d2b54da9690616c002189660da3c4c725d2b42d99557eb155c2c4a0f33a61cb556351557d1201d1da4e4b22881528bac853d44e7387051219e5e2ed5fe5a8ad33106c0006f0ee644bb4000368f08626392e, 0x4312cc01aaf426ae263a915372b54b47590437d76a7d9fe9d16b99557eae0004d59aca7976800426abc1b06a00616c974ad52d20e3aa8851ea6c6f99557344e8a2081dee6d5c00099f338751b7928654002a557538097000, 0x9ab3593a2dda3a9fe82d4501d27164513573420751b7738ae0002e99051d25a8d798d3553a27f9fcff0005249045102a4755053f93a2d71d46ddfe0d91aedcdce11b1ae000c18d71ae000caa0c8dee71808c87f80001b06a, 0x8b4000471736ccd98002dda3ae721b0005be1843080042437d769954faa093a4fe5700001b218006ae256a9155931c2d92e0b60001b06a5711d25aa1896600cb8a969071d54429151ea6d554eb9112fa412e90ceff13ecc6, 0x4faa0a8dd247f93fc30a745af168751b7738c8e1b11b0d6cf43080090451249cb396b2f95aa1ca26ae6634cf4faa087551ba4835e7f06186d169ce3232361ad9e8d70015683ab3d67a0016f06b0d6002630c81b0655b346f, 0x4faa91984d297016c2e8005beb782e85b0009ac01a1806c1a82dc78a9524d48a8f5372b4b8a9655520a444eb0c29e55fccf06c00241493966ae25ac741ae186634d59ac9d13fd081d46de1b0610012ce49c825712fa5a944, 0x522b0663c83914ab152ad69469ad3c9440ba185c128a92c1ad5251c442b49505099d2318e585d0013da7ba131be350358005d2a8109cc3a389d961aa492d39d6721e1de37dcd8610005113ccb30a81a8a72e954130e8e276, 0x5401740048a00726952a55522e094506ba14a928e2215a54256e8c611548ce58d727afadd49c84300009a0bd3907200052b27a4f40052d14e94c6b8001224244508a00067c3086b54947280a215a4b768486100000c1b49a, 0x672860002df5f61c839000906a5a564c74d72ce84061a389f569cfe0c200241a969581aa59ad27353f93e8610000da51c8a934ab001a9190667d52ad64d6b066385d9652b24ccab2e2a595fa76a101855bab29d686174cc3, 0x4e81c95047446a72dc40cb756da0ba1023ec0d80000393495548c8aa381c93ead354934a90cb81ae16d0c1048c288529a6312aa3ce5b111901c80052fa5a621478004b22fa36a630014b931a530009645f471442002ad075, 0x32d01c98800aaf4b04208400000dd5d273b47583925581c619f2a604a701c97000760174308720014ae971310c20005f84d852174004b30069ac1b48a93528d48ad654aab24199f0bb2dc9706a52c53946cc79593aca2061, 0x509ac002549d61d01b4982892cc2a48329c1aa3c0035de4b8ba0775f11d2462131be4c554c96410e6c5a0ef8bd25d344600504759a2350002997e11d23a0017d8a50500a0000df0e92b553c96410e6c420b48bc9a114981]
private def sub_c_0_1 : List Nat := [0xdb238819eeadb497420cb055c00006d260a22549661524194e0073ad1ab6471033c65bab2e86f15c2c16d24191a80011cba1c1ac10009ac833036ce0a08139d61a0955c00014abec128250014ae9790620c00187377, 0x7caf51e60ae67b26e4e2081dee6d9e80095a81c01a2932c1d098a6088321d01b3d000bf103a070011e1208034a6689f2bcc6465e200b390014be961782f00029652f26847cbb1779bab49918009b13694cad2000b703c078, 0x5b2509f58005debb83b92e7340023a49654ecf4000a75b09492900090653a3c036007260a223554aae177b3d7561c8ed23500120ca70369305123c00346aa955c2ef4a81aa599743781dd7c0788e8bd509a376728a4d31ad, 0x11d4baabbed7062e9c18008f090401aa58b476a3505d30c94cd14628da00001d273b4759f2a604a701d2a9964531a80047848200d52c294a6174459813cab06049868b4002961e53ca0005f84d8430a40003a5b2489fe000, 0x61a096580008f000e371a67069ac5d0cf1b92c1b214496000238b914232c00022426d162388003063706e000aaf4b85d0ba000df9f2b8d8dc000a7478006a955c3eb7f8bfc47af546f1b4ba38334cdf9f2b8d7da00026ae8, 0x90ecf5cd3ed961368a23fc91a1e455b7e8d46987ac294a6981f49a50004dcd28f50014ae978f51560029652eaae1345f8791570843c8006c8eadc44da0012cc2a0360065d0de4b07f8ae1b20cf1969ac833036ce0a081392, 0x6870dc153ed000b782602a05400275a8d9474516839a0006965948329d2cc01cda2402ae3732351e69a14c5a4a68d675a8d9474516825400068d303e946a00295d2e2404800048329c1aa598034a88d567ad051a94a89c97, 0x346699479bc2e81d1f6c2146af39f4828168dd901c3704a0a9a1bed000699478ba4a69adfe02a1690de1ca03842000d31a3702ff0001a651e6f0ba4979441c1f68ba4a69adbb82a40f0ddf6800346a3cde17446af3814207, 0x570d912aaa519ee69110cb960419b39026ec0948cb0d9440a968324050586242540000a41dc48890001bbb81050409b391d92f2b146aad649224384b0000950ba1a59071e2598038dc699c1aa573468df69f65f22d210800, 0x34b2c92a2f85e0bbe4194e9670843a19194667e350f77568da350001204dc7b8f7000be5304297cb49e35000a5f4b4c899100000c970ab8d50a529a607ff198be9967d3084001a596520ca747806d2cc01a542e86f210920, 0x946985672fa5f3440bf2fa0004d530a61000b3d685138d40011485d302e68004297cb49d2a0009071e00194e34b2c92a2ef5f11a9cd2a59602ae98c294a68a42e98134a00001d273b4f942ea53a6200001bab0e476a58000, 0x7441857d00000648d29bab9607692ac008420009bad830e61c001a58ed20e3c4b300695091a53842e6a592a5288be897260a62be8004838f12cc019234a6e6952afa4c14c610af08dc6991ac210001d0c8af9a6200275c6a, 0x2432c8910005f4bbcd2cb78ed1e0019871ef368a54a3760da445d3300000d2aaa5a652127580e8d551651ab659d41283d10a26aca51800006528a2ae177e1d299000a56528a500034b1d801afa30e3de10c293b41c92ac00, 0x2685e4bc80023e130c618c0006965bc769071e2598035f4bbe999209b448891ae529444651b7e05433dc13035d219509af724cc05934702440017d8650ca00001cda5ca529bf36919e48800122240480002d90742989a922, 0x9460023c00354b3d6599223785d0d2cb78ed20c91ae5294445bf38812a33dc12e9426bddea1263185e62102a44cc0e24c120ca734e1b01a0637ce648c5f4002961cc39800084af238670c0013439a734002d844c8980011f, 0x71a25467b825d328d3b3bc0549ac329060ca00154cf52e8c0c14065a667558618c2f3004328008ed1c06fc2b90e754cc4963aa000849d53aa0009b42b856000933011be2c27bd330001d52cbbc77800261aa098eae962d06, 0x262a9d67c9626200256c9a2441dd7c2ef9666f0ba1a596f1da41c78006e344ab827caba4d3213452ce64248c262cf5679d5000488ba0030caae17294a6fcda4678650012cc911bc2e86965bc769071e01b00354abe9b2388, 0x35b21e4e3d44c084230332000bf1082100012cc910655f12c82a0775de6f0ba4838f000d479a64524c63a486916a299cc8703d1bd7d1310015683ab325f4001779222e800cd322951f2b64d0775f12ccde478426ce64248c, 0x12cc910655f12c82a0775de6f0ba1a59071e01b0039352b4ea9317ca48d29a2966484c02bd472c6b46fc8c2620007a22472ce580033c6601080d00500a0016f0bd034068002df074108210004a71d24348b678a29042cf, 0x2760012c8be8d04c400090276194001222e86965bc769071e2598030cabbd7c0779641513c93154b232458df42635251ac4587422839cd00af9591ae53aaed0940050002fc26c2d768000b98bf7687540038d246e5802805, 0x4ed0b4d1bed3ecbe45a005001514085033a24f4e6bb385a002a28100200012abc54d6ddc151272630b529bc50010dd7f33c85a00152a5517433de71279564c556a260d64edd22c4104db5e280011c5cdb6b6d0001d52cbc5, 0x5612ccd31a52e8f15c1c915dc694001740eee0de280051ec8c90478006014c22a596716a14aee4a72c9cd0ab34a00167ad09e0488004838f12cc019a58ed2dc91174378014a21200cb2c8072f88dcc8d72a8f34ce0d52bc5, 0x120298adc5a00000df697478a1de371a685a0000187296076891c297da00001ab85ca529b488b19eec1bf1745700001b47800aac157803308a964d122930480d29441ef2c9f2c6e4a6be1cd1a50004823c00300a61152aaf, 0x5d4000392ea3ca694004b30071e24180556061157aa534aae177bed85a5d0de4918e92182a28a90f1697d01e664a3cd333945201400478006014c22a534aae177bed5f12ccde17485b2b64d2af9060d9f2a536648a599000, 0x6720001b00300aa464d2888d5262939a52e861c7bb3234a00295d2da5e3e0c439f6640029380334cb941b0055232694446a9312cdc1a294a61da594840a8510d11a5378f164daea518cc231c5342684a499a50011d24328c, 0x8610c004b3054ce4de17434a01401a91934a225683617418529b69796bc03bc634152724db30330444fbb4066812a1680026a12825000214d01a000000a00d48c9a51068659872302768cd1867068a578253908688f2c1f, 0x40800259b393785d0d280300aa441542d45241a3436919edd185c6385a00001805522ce4ba42d4532cc151bc34b269442f00ef2124daea35aa323412366118dea21342524e34000796f8e31b3e6604463ab400871a000135, 0x31a6340052fa5a62cc580000a00d48c9a5106859cc2d8d01dd7c49b518bf9de12367200216cb36726f0ba1a500a00d48c9a5112b5c199620cda45d0cf874dd103c634091d585a101b8151c848252144e8a0ef8d000052a04, 0x7711e238002160a5ecbd9000631e5a0440f1d64121015ea41c8513a283be168003064d4578af0000d8018055232694446a930ce47b9a595a6852998c3449a275c93308634003e38c462cc600031862cc6cf53160009bad8, 0x5111aa4c3392892c8c6af09660a87b9a571a94d85b9a8c6178de42d8d0000858297ab0b40003600601548c9a5111aa4c3392892c87b9a5a252b4d0cb331a8a5cd196378be21d42d71add102207904a41ecc4732463400029, 0x6c01548c9a5111aa4c3391ee5125918d5e0e0c831963032cc151a5a252b5cd1bc79718d0230b19f20e41290a28f64c917e75101c964830002989a92c25800103c607242d866d149060016e03a16c2d80003600601548c9a, 0x3d8d59ab84a0940008f3576ae0009a1ec3d8002592f0054a20075458d5448d09bc79718d0230b71128d5ea1b3f273512c02960001e5c99a2745244bd93309a4c917e40ef8dd44753164b10843f9460001d2694d200234003, 0x42124e580001751aa8920a94726689d149129a4cc3e340e62cd6c755e73ad574a3000811480ee904e7503ca30002f48690d0012c2592f0054a20075458d5448d0bcb8c681185ca3710a40382bd90486cfca0744ae4a010cd, 0x2aa5540003600601548c9a5111aa4c51295a686599a56725107bcb201d514c682a5e0e0cc099620d1a2418ba0944357fca39601c15e8ee61a86cfc9b27a07e02500023e6c8d900093344e8a4894d2a30cc3e33170ed79a13, 0x5111aa4c1a16d2418a52c12e861dcfb8834b3acc23392b724db33ad7761fd212f530e0016c2424840016e07f0fe000b98bf75aeb4002d914c240ae15b9ee56c004f69eeab99c8002aaeedb198d34a002abd2d1326340052b, 0x310829022075e7181308360000ec1490ba5b4be21bd53106200029b0bcc76518005b2240ae15c000b7c1d03e07c000472e8700e00000ba0c2da641800294696340009d6610adc936cc3706e0000944817783600601548c9a, 0x1b233c45d123432ce343b02e86f01b3635cadd231a04222c2c1f482520f662399206c0025984a24000c02a9130e22cd0aef19f2b64d2888d4372343b03785d06cc8306c4987e3806ea9050981e8dec3243c7507d248ae4a3, 0x342a464d4ad5111a8252ef24061c678dc1b20d8c302a7aad8d800fc8c6179c030c48219c0f42700a002598360546180198719e22c251205de01548ae5294c2dd8463378dd1ea80000661c02a9195b2694446a094bbc900dc, 0x19400001a91934a22350361f868402b806fab94d33830943701f1218ee572442855d520509a9a72c3700029091257033ca3242001800dc0bc370000fc700c312086703d09c6e00026a2989084a0013acad83600000e59805, 0x6fab94d3383094c001f1218ef204ae2859103700046a06c3f0932ef19461d752af426e6e2f0b616b451ea800006a464d2888d40d87e1263420146e2ef19461d75241426de21d9a64a68a46e0005d0135f4187000244c18ca, 0xa00d48c9a5111a890974342bbc391da334619782e276000001a91934a22351a100a0d8aa8dc2e8485d83e83b4bbccd1865e0b886e0006d2ec045be800050c55c9d24200001a91934a22350361f80146e463414811eab80, 0x706ba8ffb748c682985cbe07ca4244cb30004dcd79af000df4c59bc6e918d0530b0a80aa58285910ac23bc895212c0002ea902abd09ca388a19e580000520ee22c4500037001a91934a22350052e8485d83e86c652a34000, 0x8d468402b636cc48d7294a6fafa0c5cb0966a15752af4273acd69787074cdcb14f5352061383e0cec06580006fa62e31a0a6171f41f1be903005484a3089226998005be0e82204400000d48c9a5111a802c989106bd57ab0, 0x3cabfa422f0a6800177803522685782f83341c8ed53300000d48c9a00a329752ef5111a8d0c98911275542f05f1259cd28c4a6bfa598008d000d48c9a5111a802cb009450dc1c98910698d7b7d960002340dc006a464d288, 0x5188217fd3455e84d20b9b1de21a8a0702d42d9939bc0f0f357a99245d1106e0001224244308600001659943194bbcd0d345f12c43c2f545cef17f123a680016c22e45c00002cb328632977803523269441a17341c9d6a53, 0xd48c9a51068402aef194ec259aea2871c299ae29092c64d8ae31aa32340945ea751cd0724a676a00cb000060c4a094000ef17f1238d000001a91934a223551200a372344b05de329754b32874cd7148496326c2a0c9, 0x8af15c0000352237258483934a314446a00ae0dcd18132c698831866d20386cd459d40426f9d14512b9dd4088c32b80017317eee9dd000a5a8a1140005c5274de2856e92c6318546166180018630ab88c2800a5f4b4c2985, 0x262a3129afea6a0006db69287262442a8a6a0006e003523269750df960a223500530ae0c834ae92c36db4943931221544ae0006146e4b0006a464d2888d4015044ae21c50e2bb9316c2d68a4ae0003d11239372600112136, 0x40915dc98b516d451e2800006a464d2888d4014ba1210e54d40049a8d401401b8378a484c299a0e4769e28001b92c001a91934a22351a100b2ba9ab832e8484cd0723b52b800003523269754b05111a8d080532c41a9ac96, 0x9bca313abc39be90a570004dd0206bc0800155e968a314600001a911b92c002bc509520e4d2888d4604cb1a620cfa1b497430c364070103a2975374081ae618000dc96000d48c9a5111a8d080595ca14ffbc530269a9ab74, 0x8d4372583c509461a57369582528ba18534b21275836308ce4073bb75b5143fc705eabaa6f2424eb37c6e000006a465800509520e4d2888d4684458a31b321275836308ce407545020976041d17d0eb4a507f8e0bd674aea, 0x4671b4c248d34a0024d005570695e287430a5d0c300395c76a14a534c119a570009340155c1a578a1d0c297430c00c2ec0e4a675a14cae0011a890bc500061801c6e706698d280000abbc252b830c00002803342a464d288, 0x8cef35044ae0009645f4678ce0024d07434a015f68ca5f12c43c2f51285d0c3003452658d34667ca9823680000a69465186006fb55c0ab4a894dcd3ed000b8a58aee570000c349a8f001401ab8286694ba0ab5c4f143a4ae, 0x4526b4c300077d194934ae0009645f4658ca0003aa5977cef8001a500afb4652f89621e17a8945c46f15c17430d26a3c0030e91b529be551e68e5712b7808229aa13916904d14628da001eb4443174d4000754b2f01e0000, 0x50a328ffc5672237c584f77da0023c00330ca94c225500b258988614a6f04a1c8891b1d855a8b7cabf9479a50011e002803934618d28ca7da5d17c2e2962ae0de0785ea25236c9b8d544a422084832b909c44870648d13d6, 0xe8efce58009093ae7480e8d4b3aa2d15a293826f2bd5874c8000dc8f000cc32a530895402aa9426fb57784a6c8b94a537e7825d1429ffa6522246c76722038a70dfa8b2da754e056d1b4004784266195480354a610029a5, 0x34a000019864aa014870ab87495129af90003723c00330ca94c246da653d9568053961288714391123455c6e3474d8fb2f916872c0025559eb424350d5aa49d6d43a1754d8000dc8f000cc32a53091b6992556c872ca5145, 0x92c2d877d14396000d29851b91e00198654a014e5aef194251782f55c52c6421d44a848d3012ea624b8001a530a371bf3645ca72c000dc8f000cc32a530895402c6da6472d778ca9166957c1275f3086149da3ac8da07074, 0x47a000a193fa47480a0947009084002d9282504003a58064fc985235f20016c83a2604c0000a627e4fc0013d3a28a1d2a360003723c00330ca94c200525c50e4447634a61646af06fc3d4d310e09494d1abce7d31a8939f6, 0x308014a1c8d30abc1bf3235caa3c251cb4a88d97cc2176a8f4cc838a423e0a3c8000816c0d17698d48a9193c5ba8a9b63b35ea20c020005b820c418005b24f09e0005489ca13a132ec00295d2ca5e3e0bb32b1f000053a3d, 0x4fc3e0001a530a3723c00330ca94c200525c50e46af06fca3d72b238ed2208704a3969511b00407020e915231144fdb72a08e9219458040006127aa9d4e53dd098df72220c00521a3f48168838000694970dc8f000cc32a5, 0x34cf2d024577262d85ad14094000028031b91e0c32a5308694c292e094438a1c8891b1d97837e646b95479a61ea0107c13d4508d9d2a5411094db72357d34ca352a03ec5d85b28ba26010000754b2f18bb00007020e91523, 0x71ae20028035232694404a1b8bbc653b09614ce58ae290926d462085fcf544a5345ea904ea39a0e4688f2c010940002500352201067895710da48314a5825d0c2b9f1b800001a91934a223500471a0149010e28648659b83, 0x7cad9d2e8cb8074ca355453a2aa67014810d44289c9656eaf68327525c000b98bf75e520000902904b80000412ae35c44da3a2e9601c61242000c2c7800661952984008255c6b8800a480a18797cb2351b2e51b800002095, 0x2944b9f2a8545c9757ac0311e5fce8aff7e8522992c628ab8497000308255c6aa954125931b82199375b394528d3ae3551559c5200009119833000478006619529848ed221142f001c370c280419e255c6b8800ab94a512e, 0xab8a46a859172c554bed07cf0577906295368ba1bc4d64b8004780066195298400833dc40051b84b97148491a32d42a2e962bd4ea079756bbca51456ce370000dc30b1e00198654a610020cf12ae35c40055e08a090ae5, 0x4aa0149700e1ae52890ceba6551554a137db381e0aef50a7fe3b39129c37e5b4ea56c35c00003294010678cb28aefdb38745debe0e51210003709700471ae21d59d15f04846bc2e76b1846b8008f000cc32a5308954020cf, 0x34a001429ff1f05200014a28ad9c9700009401002aef1941e57c2e225d2c4ea0945ea37000010908038080000060106789571ae2002c7830ca94c20dc1ae480a1bed7fb236991745f032dfe3e51ae0006e47800661952984, 0x30241a91ba92608d4001354bc8a0001343a47480039b422079ceb225ac1c1251f600012a3c18600a35c01aa51b8520d2a0859e0403a00419695467b88724728de14575672c0039d5aab5a55a4a07c1c1811ca00121a4b2a9, 0xa520d2acf4107da7a83812ae21d5a353a46f1e0c4420c4744d2364d6bfe01ba507a145141054a872c0010a69e9500011f20a414002de0a21440013507a0f40004c4748d80004c134268000384aa0a8e914737900d35a28, 0x71ae200294525688967a089108b97a88f5fe74a7b2720ce7a8ad522a46ca5d1d1d4500691b43d4220009a1ea3d4000c22137371786f8b09ee7480004a30d1e00238d00633c6baa502032c6e3fc7ca72d0882824e954c2074, 0x410e064417d45cbd447aff46aaa509ca8736470b81561bf1c1254f70e019d969560002f48e11c00023d7f9849ea0e27b2720ce7a8ad522a46ca5d1d1d4500691b43d46a0006e00409435e3c00330ca94080cb3093d41c095, 0x1d12a906702408e51272392a08e0004229797080011e3791a89a4a89780003b828950001340fa8d4002dc1a68440004a900011c680319e35e3c18654a040658dc7f8f94c24f54aa255c400534a845b3b6820c5283a2cf, 0x2e84706e0003964717111c0001286e0d78f000cc32a5020010678cb25c8888e1cb2380002500471a00c678d78f061952810196371fe3e500a520d29849ea9544ab8890055890a220e8b3d041f65c2bfc8e3c15aa49dce91c, 0x57035c004dc9b6a643c800a7f1c952ca6ab61280029a53736c028002865125900400000c0280471a33c2547830c35d5298402032c6e1202861e6469745f0ff1f2803000010250d78f000cc32a502032c67b881b84b9d5a22, 0x802498ab00026e6a4a20000074fc0247b0f20149037e7ca2b4908000074fe391781f862c0247b240371bf3e51582b66e11c0000e96e0ad15a000c19351582b0003231b83e9d18dc0004dd6c18a1f4000481371f4370000ca, 0x2f6002ad34b3940005313a2740005f3e73520029f8048f63e94ccd90f31c920805240b89088ad5fefacab5186ea84c0f1c06180aa1b98619c3324f4ed13c8062398a000b70670ce000dfc7a9a47273b5041860003e9918dc, 0x8d148c500026a118230001642762922200060c4e89d00060c9a8b21640008f4133ec0008f35b3960029f8048f61e66c85b21c53c904725c5461baa1303c7018231524d1bcd4cb64ea4ea7104e654728bd9ca00047c9a17b, 0x980c418800212738e7000812d40151ca00000e9f8048f6014350d7238628c50000074fc0247b0f2a666c85b0d4438a78058f012a4d47248248090b231f4510c51ca1b8499e621303d1bcd49cb96c7d93a93a444db582832, 0x9351c9209205c44386b91c242c8c7d2e1a30dd50981e380f0e5ab0c30c49a37a755e738c5684e6382087132a9da4e470aff1c2000488e21c40007d3231b8499e621303d2d53a9ca39d0481935a5c200019031a100c8002de, 0x8026f53239a0020009aa644c80017910937a6f400074930619678f56ecdfc128ae7cc4ade4b0a3ee09a9518a0003d11239430c00001d3f5c51ea5906a5a4fae6daff42248400003a7e0123d8793153602dc7929e0163c04a, 0x32c2105a48780ef993400100000e9f8048f71ca3d06a24253a6da9b8f0df920b231f4128008fc2f0e8c008000074fc0247b2421aa6da9b6fc3e991c728f090400c7a24126a56a9694d261c1c6a1ea6588337f1b34605718a, 0x23800001d3f0091ea3d8058f012a56a9694cb88008e15fe23d7aa3730a5d2392412410a604a643ca1747b00023e3d8708000074fc0247b00b1e02549a240b8870c7a96448656aee6fca588e00194d261c1c6a1eaa3529181, 0x990d14621ec00001d3f5c400470aff11ebd4c29740091ec3c94f00b1e02549a8e49049047a0d52b56923752d29a4c2cf51a94a438f6314175321a28c41a80011c3cb031ff12124d429e1aa73140009a1d72420009a1db, 0x5246282e9a28c5191309bda1c1740003a4c46f4001e5239024c50000074fc0247b5c400470aff11ebd51bad200b1e02549a0d4f143a10e30a5d239241240a5a4c2cf1ec176389e539062a04c0ca144847b000212bc8e498a, 0x71c078008001d50e111213314002abd2c1022040010e53935c9fb6e110355da8f637ce380f30461e3f0bb80023e4d0bb8f600000e9f8048f6b88008e15fe23d7aa375a40163c04a9341a9e287430a5d03cc724824807b52a, 0x2044adbfc071081a80000100603560b6920c1740053fa8351005d450080000180da7f1c9711200091ec02c7848212a4d07929e004c28e15fe23d7a86a21c35de285d9b216d08977018ac66813a6da204ea9be31449857304, 0x1952c42a32f03c75c4a2f53a876dd59d70004d0ef1db00000e9fc798e403552a41002eee1c17715c688c4974452658d6931874de0e49d7000bc9031c900000e9fc7201aa95208010e4e80f29890001308f9892ee0003a3bf, 0xe6e1d715b4fe392419b2005033bb3125dcba3e540c00001cdc3ae2b69fc724833642dc7a002b88c282a7cacbd919770ce07992ba3a305e1ba9de1287517aa0600042c14bd73bc00001cdc9b216e9fc7a002b89b22ef, 0xa7f1c952aef0ba3664d241444a15c8ab088a9481f25200000c06d3f8e4a9400c83934905ba9ad58222c51a2250ae455792293a1d1dec442044ac12c0761a21129000a7f1e468496198821c8222000244680d0000b70690d2, 0xce079c8aaf96a4893ac9d9a132558ac1000819779d70074fe3900d54b26920cdc9b216e3d0010ba3486ca52426079df26265ea143d03e653264bc0705a033989b0893a4081f0002122443d07a0015683ab364c40000180d, 0x98eed17829c2f403006000a5f4b0bd17a000ba026bf25e00027322b5728210fa2b00134264ab15c2001032ef3ae00e9fc7201aa964d2419b93642dc7a0020f8ba3ab7401ea8c47950ab05312af426e441f000a7f1ea3ca85, 0x92d2dd978744f019d0fcb604aa9c1f52a232a4a8700c0015683ab3307c00001d3f8e403552c9a4833726c85b8f4005711d715a8197783e30a0a82eb2f1b219c0f2c16ea8883d17850ae8dc897755e48a4e8745c296d3aa2b, 0x5b2524a48005b2534a68000060369fc7254a1746c8a311600641c9a8f5370022e26ea0798602a0a81aa5895550a0323d94f3ae00001d3f8e403552c9a4833726c85b8f40057100c536a423da858f2baa58a8c55e84c2a49b, 0x29b4623daff50a8463cbbe55e84ca4b965c282887800a7f1ee5ba7829200001d3f8e403552c9a0081d120c7a9b337000ae20ba364eb8fc01853ca6c7b5fea1447a11962bd42a22e602ef5df06703c52557a1f72c43c87800, 0x5eac8cea3254560000180da7f1c8aa8fc24ca94009d7798819778d96d275c00375798bbd030000060369fc722aa49952a410025d0c2be8870bbceb8000074fe3900d54b26920c7a9b33700200121e5d0c2be82aa031d014f, 0x21ebd64b0943b1030ee000212760ec000212770878005bc2f40b81700000e9fc7a9b3372392e221e32a588c95fe534060fc3ae84c0f22b01800001d3f8e403552c9a4833726c85b8f4005712ef1952c5754ae0a86144a33e, 0x54b268061ff02e6f23c9dc7d05551594f29b1ed7f88f422bd5173be740abd09d18292e5970a0a018001803250f48ac00003a7f1e8061ff9631e5711bc02f1c806aa59340103a2419b93642d8015de324392ff3ca535929db, 0x582000064780074fe3d4dc5371ed42c79914a324b295002036391dc2e81746cb667003f0ee0000191e001d3f8f53714dc7b50b1e64528c92ca540080d8e4fa0aab6675b460ee0000073726c85ba7f1e80200101b1c971241, 0x8f203000c725c4906572af4263528c0ae7fd0e0de1dc00000401d3f5c53726cc7a0b60323c29b8f6a16588543b83257f94d5822517a9d43b6c94060003b8bbc0648a8f000e9fc7a9b8a6e3da858f2a3002074002f023392b, 0x5331ee58aaf4265265b8d44f28986fd076147b8a4800a587b8f700023d065850000074fe3c80101b1ca3c48a5192594a872734794d12c15f20005f84d848b0400003a7f1e4020013b91e24528c0e8f023392b3b800001d3f, 0xa7f1e40647891524d750df424ab86a14900000e9fcb15de0316900101b1c971185128bd4ea2f954b2683939a292ba8924297ca3d892000006031690014c8492953ab238490000a626a490920000074fe3900d3ca90406479, 0x121c06d3f8e4ded959ad0c6d0d9b0000080369fc721b34605743f1684adceb2474e09cbeb2b666000853446560017e02704e0000633c53200c06d3f8e4b886a0ae5ee991cd2293786b5e630a000abd098df1a8be400003, 0x1800e9fc792931c806aa595aa4e4b28a90ebe64d20859e0103a2413b8615714b10a8005852b08b4aa90fafa0e0ccd9b1a20868a59598132c4188117d7508a4000030080069fc725c50fc5a12b66c5f5d3b272f06f1e6336, 0x64e770f98002687ccee0000074fd711241952c82a0775de0316900101b1ca56872734794d126458307c0f0f664cf8c7e149000bbc060010060369fc725c51e6588543b8490a4aa595aa4e4b28a90ebe51481e8debe892000, 0xa7eb88920ca9643257f8540eebbd690040020363914954a9563c48a926a314a8744251bdd6d182f0700c39a289e2d095bc83e6111842290b23e59f14900047c7c8f9000c21820594520017d8590b2002768099e0908382f5, 0x60316900da7f1c8930fc58290552bfe95a615cd26483ef8c7b2290004903baef0060369fc72292614f99e5452904c4bfe24c524001240ee32800c9375b1bd148002481dd7780100603439255745000309f3000031c1003, 0x3cade0391f31ec3e55298564aeae450590b8ca1ab1062fad0c2c8005f61702e0002924903b8ca5de00c062d200800406d3f8e48a5d6a4154a6264d4ad30a1d18539a55e6893241f1ecf95463c88944ad608002481dc652ef, 0x4fea0893d1c0e400084af2382704003786f62b44ba089e0aba5ba7944c9d89d949a0c4a1130004b22fa3614900060c4b8970000ee0f05c00000e9fae224832a590c95fe1503baef018b480200101b1c99e382292b068c178, 0xb200053ad847061c000030b336c062d20034fd711241952c82a0c95fe5343b85b64a76d7a9be1ecbbc0200d8e5460bc1e50e47cd52a5530b1e24549330ecf94da905301d02247b0b8210be92144c700e0ced5d282262a4a, 0x3aefa0de12400016400803a7f1c980b0c1f81c800003018b480200101b4fe392e25de4906507796415064aff0b336c2d94d64a3d8df072452eb59324154a6243381e9352b4c28747346893243b7ca61d482f743eabd044f0, 0xb26142e8d95c40a92098770435185b7e56017816c2730e0000180c5a46f806d3f8e4a942c9850ba3657102a48336e3c85b3b6c2d7aa1115a25c68aff8772b4a692645c7fde1b9155e61c00003a7f1c806aa50b200571155, 0x4443444bcdb95b4a97aa9250a7524c8705a0338eb9f30014c07a31a3ae0002c803018b480080da7efa1d514c29d2b69547b45c52d7aaff02a624005571234b09a1095b80540a80014c530a6000006031691be01b4fe392a5, 0x3e66f0888f971d09d7fa111a2000c2803a7eb881500d8e4a942c85d1b21c80f124934030c39893787cca71118f6dd1110d150b2b4688000074fd7147201aa94c282a0b21746c87203c490c49bc934904062d2002d8dd1b82, 0x4c43f0aa86a30e000688030094fe3900d54b2683a05900320d2080c5c4491d03bd2e86f09585d88828c6ca088cd13c79cad4a4e39b19111ec00001d3f8e403552a410b2031692e230a0a82e8d90e419c0f1241a23d8bb989, 0xba365b33801f83d8000d10b20040180da7f1c9f43ad2aa3d80005900200c06d3f8e4905528d11ec84c0f1872e8fa1d01551a20000180d0b200641c9a018b480253f8e4b882e88b146364390549651f25885b50b1eca7a99, 0x74fd710d18f00163dc8a1ec62542cb20a924c06a550081d02c8018e484a37b6675a3645718d2e86f1359066060a0b09f35188226da4a520888003c88944acf9800a7f1e54629592c624000d10b20040180da7f1c87b174, 0x1eca624529044400e9fae200b1ecc4a859641524980d4aa0103a0590031c967a084940a1131262ab16981c5e1b22d1cda2600000e9fae21a31e002c7b9143d8c4a859641502c80101b1c9b33ad1b25d0de26b60641913000, 0x8f63d8c4a859260103a0590031c9b30ae31a37cf9a2200088868803a7f1e002c7b9143d8c4a859260352a8040e816400c729b6a414c226a1a49d25204452d985718d1be7cd0200024d16a5baf75d22b46f91445200068c78, 0x2487040f1870e40a8390000074fe3900d1a27942c8012e8615f43a24aa3d80000c00601006d3f8e43463c48a00a1d23d8f64aa62542c93408cf1c128c52a88893155228f24c68df257128688001a322a3c20451800e9f805]
private def sub_c_0_2 : List Nat := [0x6d2fa0519bc0d4dd41501e6020a8001240060129fc7201a3468c0010b21c9b32a59341d2419e52f017451c071085f5bf85d0001c801d3f8e43468c0590080045a12b6ca49000003a7f1c868978a3016406ae22aa3d9c02a5, 0x1ec00001d3f8e43468c0590183523c9ff50ae443500000601000d3f8e43468c0590e4d992080d54b2683a05d30aef4811785c4c05898170a81c012c4702e0000180d0b20069fc721a34603936654b20e4d1e52f0011710f6, 0x803552c9a0e8174c2bbd2045e00b81e6f6465040679e33c157aa70d52b49100000601000d3f8e43468c0590e4d992080d54b2683a05d30aef4811249065e17137b04a82189c4f0ce3ce5686a55eef8911ff50b114eb854, 0x5441a419e580e3d8e231489e4896806a9da18a85d2a5a81a8002de0c4188000010074fe390d1a301643936648201006aa59341d02e98577a408bc01703cdec8caaf0d52b643aa70d400000803a7f1c868d180b21c9b3241, 0xba615de9022e80a883178018b497101703cdec1286a146c501cd2a298474b8b63776e084b82d9b71e57aada3b72c99285402e00001d3f8e403468d180021643936654b268022410e8174c2bbd2045e00b81e6f682012924, 0x1311a06a00000c06804a7f1c868d180021643936654b2683a1e524920c0b88480e28c2e9852e80a92080c298474b8b63776e08668978f21516d02a00047a0785400000c02001a7f1c868d180b21c9b324101aa964d074, 0x2e1e415000a7e030028050014fc060170000063d80301800143a8696200c00003a7f1c806801008031690591a3460f28726cc90552c9a9061d09205d30a05c424070552b69506a77653888c7b50b1e5df38255e84dcb001, 0x3064d45c0b8000004c3989000bc852a0030e002968a7496530000010064900053f8f20165ccc71a23d891000002a007b000a7f1e42c8059873444ba9c98e344000014ee25c004d95a41c80002a02e53c2e800a7f1c82c800, 0x65280033c89408000ffbeb4000017f9ff000424e99d30012e4978979864c07b42e76a2e0f180021278c980002e62fdd912f0000a9088721720005c46126148c5c00014c4d4978b80002dc5c0b9a462dc002dc0742e45c800, 0x24425e618f600a1745c36e15a2e65aa1355e036642ba3124902cbb51a274c981262ab07db9aef1b2e44688000e40a82dd3f8f24917100502e78d57c8851c34550204170ed4e9930754ca500067912344002a085c74c983aa, 0x856e4203646803aa2a38a2944d67036000af5591f94700000248401d51670232468002835075868c800511a214496722e000e9a021284520016c23244c000930fc79e888002dc0f61ec00527646015020000542de9fc79, 0x4f91a801c9d50400000ab94f72253f8000032e663a764f34896329c4f92113c800002a81402ca90c9e400001508b3644a760009911c1a592d41a5cabe4d60015eab33f34195926400145289a4b4a40028350756692c0022e, 0x9e2c5000489924b4140af961400244498550be4000df55c84966ad20003a90e49459a00000cc15108c962cb998e9da912a0500b2a432760000053b282a44a15402ca96326d3dab19f8b04002fd4e73f27dac550a00000ac6, 0x88b80949ba2603944d499bb5328b54f8fb5458d0000029fc1c27645d1a98a2854e6b1e8351356a9d8000010072758a0000029fd60ab14ed3ee835074eead64349657caf28f2d26149d800001614a1d8a2f9614001682cb, 0x50f4fe491437804acb3c675de9752db333fad1260241427115a200098a53c75516778a3c4aa3766cdb97abb51aa781b1b441f85edc23440004da19b44000220bfa5866c0017e1fd3fa001121368beccc000a75b08bd17800, 0x9e53b2c14ec00000ab14e71a98a2c10000053ca764ff2e160d06a0e8ca709b71d49dd5a9f990d259692be579479854c56341d1a22f95a13c546cc0482abd09acd43e3550eb9c4ec0017e21d43a00000b1a90c6dc01a2f, 0x29d802a88024a463522e4f2a694dcbe9711dd43c88930abd574e897e7e53fa9656547a8a513566b2261b0a0000040246a62803aa2a7c3333ed171f958741a7cab259544d3f8004ec9fd60cb8a0ca6d482b502f44d44279, 0xb64481662cc002980f463ec7c004377fa6f9ad80055eaba7434f000b7d6f06c696002968a745a8b4000016149d802a88024a463522e4f340e832b291345289a875191da4c4c396aabd572ca53eb22744c5a3cafda2000, 0x1c9e6a2a760009d802a884f32e148514a2692d3c8004ec0154422e47144d3ca790000053b28c410d11850055111a98a22d3429e644d1450eacc77c76a08d2d3a47f69ebaa5f1870bce4d77af8184d6dc692360ac7cb3279, 0x4eabaa40af955c15675368778da4a5368000f059a0396d20009e93a6c8d986ab68000238b9b6f6cc000471736e2d90002df5f61542a80092f21d553440000e15eac73f33f15930a000005432879029e40027600aa2235314, 0x3eea24cc4a16e200244498560ab94fabf9f13154ea9b52d3595f800518010092918d4c500754545d41a83a4b56a9fe8a29098cb1e8da79910da1b78000029d8ae2b0a28a41170048d4c50075456143a93f9a145a04a4c344, 0x1a72f1582ae9f09fc0007129abfc7806c1a60016fade5b81b0698e963c1b0002dc1e03c0002df5bc1c438800ab41d59c3380012de62aa2706002a654f700002a8d52aa6df8000015c54fc07caa522a1943d2a8fb2a2408f3, 0x576e0c69ac0778861b893e5fe3c0360d30012e9a7c889789e54dabf000005170048d4c50075456de8e28a28c024a46a4a763f29fd59b4b9872d564524a3cafd43a79932a6c2f2bb5cd559b8d55aa8df9c0523706a74b3338, 0x5cd559b8d556fd5509f0000020123531401d5153fd0445cdbd1c5141dea31041a145a9d81c0109f4b22914f953aad55f8d3910ac0ae34f544baa7d9872cce4d77af8184d6db312331af0c698000021c5432874f32654d85e, 0x56057155c994f6d3e742ea55461dc9aef5f032a2bb5b4c248de1a42480afd601da57e0008f40a5800008f41157e0016c240480000008040251a98a00ea9234dc0282a8a9fe8222e6de8e28a28c522a1d3cc99536aee9551b, 0x52c9fc002ea92cbe49f0000020123531401d526a281245c9d94636f4714513f8d3504e009f488930afd55d519331fe39a7b537409644d29aaa74698000029fd170048d4c50075456de8e28a0ef518820d0a2d0249da44498, 0x28b4572ce43c99159cde8e02c1c9a875cc5d055ba06de00223bd9324b980000145abbd7c3fe1600000248401d5166f4e95662bc000af1602ba7b8ae0013a59dbc331a57db32bf000298af95f000b7d6f0660cc00256482, 0x5fe568330aea273a43796a8e00f9968b01565f586b6f0002957d8180300000080490803aa2cdf45b3a9174f49ee3797f95a0cc2b9b7d139d21bcb547065a2c0be9c46ec5d055ba02fc000be97e45c5f4002df5bc1bc37800, 0x120298b596b0000040248401d5166f9f99d48ba7a4f71bcbfcad06615c5f80c36f496accb234b9bd1c05832c3d8dc4c903461ad4cba17e000b7826034068001d3c05258dc4002d92c8590000012fc61c0c48445d3d27b8de, 0x65a4b0b596a23240de9ceb734bbd7c42273400000b9a6ecc340c39a0000063827c45a2b8ba0ab126d4e110550309764cb931baaad4339264883db796109647533bc132ce68001610e74a9b78005e483d0780023e40c81800, 0x1baa9955987378e765420f41e00000a2d5debe1d4c224f6925d5bad000ba026bf67560001dc107520009a0bd384708001343de7bc002de0d01a0002de17a08c118008e05f8c58040213aa4201245d3d27b8de5fe568330ae, 0x58541805800760eca3c4b94f8aeaa100ba9002c0029c552ab67b3b2000a454aa989b6ec00003a4de9bc0000150e9ed2e49872731d20187342a32332fe4a6a300003a4b89700004d17f0c9d78000022b9d5bd24f726623ba9, 0x3f204009549a9951d3e22da813a9174f49ee3797f95a0cc2b9cd06f0460d03451359c92e75964486cb0bd9ef384eb507a4975ea3223ba90166f00580000326623aa65569bcc3ca88c002cfbd2a016002a73b001731d5d2be, 0x20cecc0008e2e6dc9b900011cba1c638c00047c80100000bec28050000e69d69297640005f84d860eb40017317eed9cd000682cc455a8c000591a5b2c4de0011706f0d144d9624b2c883c000018e05f8c580490803aa2cdf, 0x5b821c438000025f8c580490803aa2cdf3f33a80922e9e93dc6f2ff2b4198574700165f4e21ec41e9be8324b5866de89ce02d490d463b24ee1424b32c1b6aa15e2be2004a5d9d2a7a51a90739d0160005ea0e41c001c6372, 0x31621c4fb6636457d460870002397438913e000c680b10e00000cf49ee3797f95a0cc2b80222e9093a80722da8b37cfc8af8e002c5a8efa261bcb52b265b418f6087586bd67009f55eec93bbc08ce4800580030627c4f800, 0x910be5574968ea9d55f80000344d1700401d5151c4c658f3495ed061d46dcfcb0a45aafd570877764f4bb0a02fcd90c990031e5ed7fc4c11e6f9c48870000ee0bb890002397438b32600297d2d3265f80000401d514fca2e, 0x57ed989495f6761117998b472e2df726333a974c63b60002f9f7b8b0014b51ca390002b8c6af357e0000231401d515175134708ca632c7a48af6830ea36e9e6442a286c571583830cc21ca72bf6765a8afaff6cc37843800, 0x4ea9fdb40870aa21c000048d4c500754545c34e89a38464c294129098cb1e922bda0c3a8dba76706a693cc885450d8ae2b03f21c0d08879f0aba74aea76cf0cc598d47227db317631e4a63091b88021c000011d48b491ae5, 0x27d221584b956b25a432f94fe00000a864ef2225cab027c00069cc750434c0000197331d524afa44a01654861a6000008048d4c50075450248b93b2911a744d852bd5208e1414c6a0c8c963b83a36a693cc88930aac9f277, 0x45a8b95aa1c58944e4b486614af55f2bc5a4a087531aa3d20578cc090490509a8159a2b86ac5173896cfec3827c00000a7f50e9da3508727c0118a00ea8a8b9584b956ab1289c86614af55731a9812068b2900009da35087, 0x3be001b3aef334484ed3ae76c0016f8640c800296a3e47c000be99220711dd09bc6d00016c2564ac0016c8902e45c800488930aad750005a83ccfba7f52000289d143309fc000018d4a4275a7f50e9d84393e008c5007545, 0x6f809e2394648a440df3a404e0002624548a0001483b886518000015d4a19e0a3347c28c0c1bc66819013bb6258519ddb9f24c3f2939213bf179e2c6fa30d259105604e0016f0560ac000853496920009b43178a000849df, 0xa8a9d8438d327d4191c513a28b29644d776c00281cf9a32e02ab37eaab551b40000028b80231401d5151c290932aed7528695144e8a0ef43c8b4092ab2e53ae5ba9752d2066ec82286f04519964669597a88f3debfcb2368, 0x1d516a48871a64fa81d06470b153dd14a272655dac2a54a417528695009db42ca76d46d455564f3556aa37e700a167db832de53de30ba11633db708a16e9b8438000080493f91d6e6229dabba3b4f180022e0091a98a00e, 0x50a00000a7610ea2069ac1a0d40d3dab9932aec0787417428c678dd1d04f9752cf89e4ade494a2b258db50e8000b64b19630000046e8cf1462e94322f262bbc903c1294565b193e000b70740e80000053b00445c04a35314, 0x71e001121368b6f18004fb98a53a6bc365ba2cdb9b338c2ed80003a5b82cc5980014a7ecfd800002a01c7cc529e53a414d74fce3c00001500a18c3ad19ae53888c7650aa7d77cb56d0e09c78001e8891c7b680008909b454, 0x168f540000145ea195815c53f1d26f382514dae5118d286ef9db00011c5cdb5b6b0000053b08751034d60d06a069ed5cc9957603d612c50e848ca538f9432c5042ca45b46e239fb3f8ed968cd729c4465bbc653e2ce3a2f1, 0x2800014ca967aa2289ebbc7828cddb0000029d843a881a6b068327b57326567aea45ea19652081d0b0a81abba5403d62ad19aeeda5ba9952cf5445140778f0519940000240a0140000dcc453b577476845000266475cec60, 0xe8228b79042cf185e49965c699c4425385cfd293bb60013ed7e96f2de000008e871e9d843a881a6b068327b573265615035774a807ac50e8b3d042ca5d546c01a8645f11cfd9fc2813ee62bb69af0d859b338c2228b93d5, 0xa0c9ed5cc9958540d5dd2a1d0e3ca049630ea19db13323a5c8540a90003d09b224a5d55c9a983729160550a81532c8540001e84d91203a5b8e522c0aa15400000c965003a13b08751034d60d06a069ed5cc9957603d612c5, 0x71e3c650cb159e8216519845aba9cebd594511c4208a2866f0b7ba12ce228000011e6b50fb8aa932a19402da5d535e5129351a67e5acc553e3c4000aa5a22a8002f25f860c48a241e888078b9e15400000a7610ea2069ac1, 0x6e65400052b2a050000001a5403c438744ecb3d042ca5d4a1a542d41e67ddeab9d1082a5b996f20859d718ec152000c09967503b0000911d82a4000014ec21d440d35834193dab9932b0a81abba5403d62874152b50799f7, 0xa06aee952c51142a650a861e32a8742ab8ec1914b0640000053b0d35834193dab9933259432ea50061d615035774a807ac510e1d26bad15ba9fa7dcb294520a3aa2d2d6a5d4f4471553781291d2a0bb19d8640c8000a0155, 0x58540d5dd2a01e1d1559728eca594bcd79043285493f20859de4b6732c3ad718aa000dcc440b7774769dac2e2462a4000014ec21d440d35834193dab9932b0a81abba543cc7408a0000053b08751034d60d064f6ae64cac2, 0x57328543187932b0a81abba542a87413323a2a0550000029d843a881a6b04324f950541a81a7b5732655d80f5841d0549042cf185e49965c699c4425385cfd2938e80000053b08751034d60d064f6ae650a860c93e541499, 0x1524123093d668f04259964ce3c4001727aa3a0000014ec21d440d35834193dab9933285432ea30e1927ca82986b0a81abba5403c552d43eea4d6d0a830d35e594a20c2315658a944646c550000029d843a881a6b068327b, 0x56ab041c4fb5faa755108a942b41854ee15400000a874fb240450000029d843a881a6b043a503a0cae53dc99576b0807d2a0c93e54108a154b3d042ea006a1917c470303a0548f120859c9ead43eeefdce9961d6b8c32000, 0x2dc46d99b9c1403ac9fa2044e5506c0c8282d94640005b2550aa0000520ee2822700029d13a20000f009013f8cf25d2493f0000051693d780820000014ec21d440d30c89dd5aab94f7284740000029d843a881a619162277, 0x30631c638000022a86400f0c89d843a881a6ad53bc9657d219622c15a01c15cd07578b4a8f5292dca99b9cf49f03ac6a867560c88380000021913b08751034d5aa7792caf96221c5821d0549678c282258a7ba0e3a95e51e, 0x4383a95e2d2a3d4a5534f49f0ac109acd1aadcdce11b27e000008aa19003c3227610ea2069ab54ef2595f486588b04384a10aaa1d3daf9a0eaf16951ea525b965aa66e725e7a4f818e35433ab01d61c0005301e8c6075800, 0x2374963aa5b3fb0e22b22f282002949322944189fbe25c699c5b93f00149dc41da66c9b85bc616dc4fc000611914a49900014c4d4990c80000053b08751034d608e8a0e2a94106456a9de434961901c09f87000003d5f2c4, 0x57947a952c490cb490e07027ea98ac9702833d27c2ff2dc19d5824142623e5bacd5ea2ba380d5a4b1463aa814b72422b01837843993070000005624c55a43a90e2a62b25c27a4f85feac120a1311eb357a8aea3035628b9c, 0x17433cb708816e9b8b70005005b88db9c2dc001dd36e66cb9540000a544fe94932294418518cf2831845bb6e410002042672fe504001701e4bfc9f8001224244688d000004552820c89d843a881a6ad53bc9657cb0474507, 0x9322a8000014ec190028d35821c2832b54eeafa4b0700000053b06400a34d5ca7b5852643800000221d3b2881a6b04322b54389dd6249690caf8550e850541c752bc5a54aa8f07011a36d0416ea52a9a7c2b0426b3432000, 0x9bab85694c00ceac120a1359b1c0740d594ebac3d0aa000b186a9501d00000086401b4fe390d94ec0146988756a8713bac492d21a3c8e65e2b85694c056084d668e6000244730e60000053b06400a34d60d03a0cae53dabb, 0xceac109b9115c3a228b352548200003a5b24a8950005f8865040005bebec3686d0000053b06400a34d60d3f56a9de4b4b15789ee838e60000043227600a34d60cc15054fc0607929f1c806887154ad53bac41cd21a3ca99, 0x4ec01469ac11554a8735065729ee4ca970072c65917519461e64299411301570df420e45040000022aa95064a7e0303ca7600a34d608e6a0cae53dc9952e00e58cb22ea21e642995c28226e85b19461c36ac598253e3900d, 0x8e421c3a4c0420e44ae36b0f486497af53c2909dabc82cea000052c3c27840008f5fe7bcb232a43200000a084ec1929f80300a34d608aaa5439a832b94f7265752cf9831c8068870e82b87418d3e63a0000010c94fc06079, 0x6423ac7482b0a2bfe2396404a7119b96704a0004387420859e30aec1d812d3396700029d7d82b0560016e0e91d200000a760c94fc018051a6b04735065729ee4caea59e0303ccc85333742dcb1964328c386da073054114f, 0xa5439a832b94f7265752cf04a2f0798a379313c958250000053b064a7e00c028d35822aa950e6a0cae53dc995d4b3c06079990a666e85b9632c86529730e1b562d03982a0a8d94f5c4034438742ea7de852081d0a0033ab0, 0x53e064000032790250000053b0870c94fc0607900a00ca78d35821c055025a54474b88e693141a642d04f61b54ccb19332ca6eae12c65d42d87460a3480600030639c3a0000029d8320051a6b069f80301a21c3a0aa, 0x1dc34d7fb9c236db87c94b15421c438005b83b46980086c19038004024bbd7c0c5262e70992533fa46dad88751e2a8628001405f92c0aa0001d52cbca10e0003838871a254661d75debe1fe874000005168700000042a855, 0x5a42aa4a3c131a482328c5000005178aa0014500201245ca452aaba470c295ed06464af843c745a4096752a510e0024b0ea36e8ba8a06f00945a6ea89971319c1ac7516c524c4885d4191a22a295735c2ac36a321d0629d7, 0x1da4b07c94b000031b90f90002d0740ed0002d45b5141d00001b0040248b952a91972ae862ac21ce314002381cd264738000029ec730000080481b2a55232e55d2552aa49917506a0e8c9290ea36eaf84ba6b04a21e2d46f, 0x9ea3f0aaa59572b04001541a6dcd522b90009654017d3caa095a800018a09410002e62fddca820009d92c97d500000063af4ec000062084b20017404d7f082000514a263bcb38001da52c7cd1425a58c002d90744b496800, 0x24c010090fc2aa58c7c967582ae4bea805047955c8002b849802012582b196512d9d6c507e2cf4b219d6080000803aa28fc0248b837b0a6263543215059e000b596ca28b280000c766b180015c24c0100922e1da3b97f95a, 0x24c4918a28e8ed16a73a4355f398752c336f31560aa32a6bf4a80a911028167a0a774bcced12374a54c00005342b3c000902a654c000f4448e6160800008048aa8f92ce8b95cac71a72e01c150512b4c324d3628a395c800, 0x45c3e4b38ee5feae66328919c54d5815a9791cd4755162803aa2d49614e00a980045d31944a41008048aa95301d516a4b0aa0d41d191f9280e014e0ea36f54454c7353617889b1f89c0c4a980017a44c8980098c01009155, 0x98ab761b28e572b44ad1518eedcc2abeb5403d81f4b5516544002b25a138957ad1000ac95bce45a00010e1b7a10ae400004024554a029c2a02a45b888140b3ddd1da806e94918a9000b70720e4000010091261f8554b1ab5, 0x462815491462960005ea0540a00026231462000008185d6001df465240b840000150cb4c0000150eb440016b233178a980024c0100922e1f8554b18f92ce1bc772ff56a54d592381c9514072e2628adc5483858ebf691d22, 0x8eb2da952785212a18194b00122433ab01f2c50380040248b81c4fb5fa5bcccb731b03c1912ff06840e23aec21a659e0b03000031c62ec00122169ca11de87855073912a9970c748ca56545120296c0e2f2eb8df11dc94bb, 0x166e280000c66ecdc0008e5d0e299b800a107e58c000a28010090362aa58ca88fc24c54e3794b5013e0e014b0000d8a8aca910b464c926a28010091552c654e37ad323259e89b1401d5143822e4822a509c658e8bbd4514b, 0x55e9d171070696e78e051891c625c9aef18915d8392c278ef56e0005b8310620005a3221582b248687c0f2af4e8b883834b730cb09e3be7406257c39373c000f61ef728e600003b838e5000280715461c780066e6c9d589f, 0x7722c0e014b00042c14be077200168ace9109d1710701de8795934b55eac121a1f03cb709345a73c70089b98160bfdc988f312e523a4655147612e4bf854d68213b600123a47989194e4dcf0005a3221582b248687c0f184, 0x86a52c000040240d8aa8fc24c8b8a8963594c5007545296949851400c82a5b9a80110795dd0a90000101b151594c5007545024554b18fc24c8b91c514a2659c8c94b2b916a448555a23998c27471e90557bb673c0d0c91d7, 0x34cdf577bcd7ccbacc49267aecddbda1303cbe9eb80045c21842d135fe5a83783e7ae0009a08510a000063ca7aa0017404d7f4f280017430ae89e48000e048055c65800dfc3bb9e000a08a892c71e0000614b2a20005f84d, 0x6c3647e1a6368e11cf000a5e6d0da000aae39472800008048628a911628c5d0361b25547e12645d4528996759c8798a07071e5f5bdb3742607920b13068e79dfbc9258f5dc78000080486c88b17433d171512fa711ea9ad, 0x7aaa70d33ba7087c4dad1b3e20008f9b536a0009a1f13e2000378ed25acdd89a8203c711bdbd70008b9c786f008048628a91162e81b0d92aa3f2a280e628b294117d388e79ea8ed6f6c4c0f33773c000628a9008048728cf, 0x6e0000b98bf76e7c40000c18a58c0008e2e6dc062800008048b1a821162a4000040240d8aa8c51522e845b8f3e25f54115125a0d80039e45ce3d5ea38a0c3a8fc8366145000201218a2a4458ba19e364aa8fc24cf5d2c951, 0x770ee0001373726e40024155ef21f0000a56580b000057b418fc8ea36e6c9bd3b700058db851873c000968ed45c648be8360092103800ea8a8e11a4e130858db80ae01637c3fcf35ea701213bd5c2480c4c3871e000061f1, 0xa654d4dd7ca0025bc8851cf88000362fa3b496b8f73c8b837992482e9e8c30803c19cbc0040242a483061970a25dbd452c00389231451d1d9f02af9ccad262ccc546b30dc9b25fa99def9e18c2870e1bb8770000b98bf, 0x710dad20c4e784198aeb081d60d177ba75fc788f51477e4fc80003b83afc8001343c47880052b2ba5740005529c2551bb6b5ea904479d489cbfc331ea7d6c99f7800aae38070000019455f68005c52c53ebe800000539be7, 0x7c4fbdc88f57b86f80d2ee0eec95f90002160a5ee3dc0012ddf2cd8a0b392614ca573250408b11383aa28d08996499f389729cb88924b191afa0cf8551ccfb6633e2537450703ef7e42b02136b6089043344e7de002011d6, 0x62849171036610078020120c2fe88ec0a59d26df0189194e45fd00001943e050007f02a175bfa000b185417d37843993bf80000d80201219e395b53f6000c50922e206c8b8c917d482e9e8c1789652702aace936f80c4cb7, 0x9e6ab9f9000470700bcbb776e0024207006c2b80587f5ea909dec64240fc80022e3245f4378360080487692d152529c7b9e482e9e8c3080ce079dc2b2471514b000e248c515bbf27ecfe8b8c0a59d26df0189194e45dc000, 0x3c2de84fbb77747044b96991d31aa8a8976e0016c9692d200000a2d5debe1ffc0f000ee0be804024fc9fd2822a2185fd00045c648be836008048f2b7074e905fd00045c648be836009210075454708d2709846e0fc9dbcf4, 0x594c500754557a7e4d9238a0c6dc7530a0c804aa4b802d4bfc771927705f60787006c544309a276e90602978a30785bd3ba426410b4ae17c262569917726edc0010b052f85f080057a7e4d9238a0c6dc7530a2fa9d8bc518, 0x30222d718b714099d2988885d00d67a67000fe96531445c01007545614190c93b82fb03c093b7302768f2c1015c68932a67354410bf97e127045478956faedc003a580648e08800a5e6a8d50004ed01520c100008b8023fa, 0x5d645c001042feee8bf8005953ad8a0640080380922e116605339b882746d7598939075d8cad10e72ae0a40a15e4655439d4ce000fb8f35a89fea2a3857b4195e414000190dc093a36ddce441300047cdc1b8000010091da, 0x24ee1fd2ca2d4c517f80e81e3baa2a38614af4321f9364ede70a672a22e83097f22eee9b988811000117004594c500754557a8e2831b7614190095497005a97f8ee06c4f4b4cc67c2a248d917aa3492398661bc82d80b90, 0x5ac5848baa504ab4a3a491a2c4fa6ea8934931a41383286a2ddf3243166346616922e000472e870a5a40008845c010092ba4714195f0975229ac43ad19565856b06f71efca70aca2d44f97fb241dc45c0022e3245f437804, 0x5386641c30a58f5169100e5403d89231490d1d145c7698aac15bab49cc45c00004024221489172c32e6422a5110000020125232e663aa50c8040b08000080484429145c1bc1b2ba470af68323257c25e4b26b10e2a968cab, 0x42eb2c0022ea2725a4daf97ceb2d8551e0c8b2c0022e00925a4dc1401ce140022e59c99d8a3e76480016726449639c732ea91299c0029c3320e163d23a44b768eaa01ed21a3a4b151639a84cc69baa24bf80045c0125ccc7, 0x5f21c1f3acb5948e1852bda0c8c8322d236e3aa62d1e51aa3a1b47597e876601a15352042a83e2404f49d2fe71a48db6176140280000ea36eac109ce059a2b86ac517389252da1d3fb1550e80045d4a965ace628f9d258e7, 0xa0140002418146dc0201215d4606a9505c2b4909c878a250d2da1b26287519ae57768740000402450d2dba02625d11998c77648d0e8000c822c518ba0e102879931240975e094120c4f40022e008c9289c96937219c286f, 0x956010093147ce8b9854964c84f4322384654195e8701e324670aaf426875668f1000010093147ce8b9854964c84f6052bd471418750644641bc382b00cf3ae5ba1d642c89668504271d14d0cc1e2528ac9626d43c400001, 0x6e73e06c21073609c0000401d5240922e0c8e028db7eaad552aa93d0008b98a3e757a8e2831b700804807549614e01194964c902878ad1931221a22aa560abd73cbf8e8a26a8cdd8fea68788009563c6442ea55f24478800, 0x1d4c6a8f2d14f31de8b475980a05582139d6b35208ae1ab145ce25b3fb0e01380000341925a77579258b1000628f9c0201245d44c77a4b43c39c732c542f22682d2a5d409d4813e950e748e93d0713ed7e96f6066655129d, 0x464c296902590f3a878aaf426a71f12cd98c2b86aacc58f145ce5244b67f62b162000c51f3a2e4708c80200e1e3052050274c92197caaf96ea6d4d2791e20018a3e70e08b813a64470af58549690d419191620c8b497c9b7, 0x1f2b186411d2fa2a0de10e64ea10004365bb474728e24463e48ea23000398db8ea5a409557a13482f8966c4e98c2b86c2c759885e28b9ca4896cfec5643a00000a8442e00261cce592a3a6296f0008ba8a2bd471418751b7, 0xaab297140a0de010094c551d31a67ac742ea58a74fea4888e692841903b97fbeb66006816c4c190001174c658f4901c06f008048640f9116a08b71dc3d8484d0b8919000002012190474aa9607f033c6cb6a190000728e2, 0x93122078aaa9805b80047464821cb13e76292c4730c85893394747655eab8128c8000c923a0872c4f9e588e69392118a14c45c5bd0e8c859931a80be2542abc128c80008ba3a32410e588a63e762921258c9c1cc5bd0ea1c, 0x446b8c5b96e0002f9fda230004dcdd1ba001451172384653163b50657b458751b7614010090258b4aaa4c2ca59931944cdd8fe82aa8ac170033067d4958c58c0717d15d210b7d1843a002353af3e24b0b65142de00145a9a, 0x2482200201245ca25474dd8ecabd584e612eb110e49b140322052f12dc38872ac63720011751457a8e2832bc1d46dd1900402458a3a5162dd1da62a1d1e2a8d582ca5932e144cdd414b05c68cc19ef187cac6436418dd1b9, 0xceb1e3b52443684d0e8ee5fe88e592bc9625fc0047631225e834ce298a66678ca4fce44575188ac96e7ea845780020243e384a10000557d6cc5118001108b837836008049633081b28740033b51733a3a0974360018a2ca, 0x482010092a51101bc1b2b00cf1d90e8ed1dc3917fb2115d461969b910cced09bd387e6b5133d54a69b634abc0014b936a6d0007101191865a6e4000bd2304600022e22ec50bfaca248b8920804024a94378363732e2632b0, 0x470c295ed06464e014e0ea36e25c78aca578a265c4c656019d63acc7068769221b1da34d09b9c59a46c6cb730c2419ea8f10015466ec7da2caf00011745c4918a17f5648e0368e658a5315e477512a3a6617f0008b91c2ca, 0x1100d8020121a6354b1b3725a62cd6ae177c688900ab7d234c004885a3208a1a8177c62cc6c9466e83069b9c5e20011726b04eb2c000972feb4a4347451686c00025980a34bf80022e2211706f06c010092a52fe039f3d49, 0x1a6001174c658ec28325240e045c78abda0c8ca5c38343625cdb8ea1100da43474496a6412af154434dce20c4cac0d9b8ee198bfdb5b9522034c000ae31ab85818000c81c01b0043165e0d52e11b896132b8d7e899400070]
private def sub_c_0_3 : List Nat := [0x66e5b0813140e81d0004c5598b2550cc6a0140544a1c5cf3753280055eab812a1b0003c48ba2e614af68323212e34d44b1a9ba92e8b0258e8b486980022f4184ba3245caf5850f197131963b83436b2d8a0250c8b4a6a0d3, 0x75e7c4959eb0014b0f58c800045c69be7628b28922e2298010092ba1e28b8378369372c4500c80aa0964e28b8ec86d32ac49cc1d1e39288a42b8221634463b97f8740003c51706f06c010c598d0e8dacb4ae50e800066163, 0x2fc26c2c3dc00000cb94ca9cc01b8d246b25b592f45c04a4ea535747b86cc6a2965f490a089ba9868a16c16cdc9c61062960023514b3e24b0b6514296001302b1190ebd648000029ce424724c0ac4643af4ca001588c8, 0x45c04a4249d5751a8a59ad2de5f4f60b57949b462a5316a000f7527710486614bd16ce19f88b718a0008f9ab16c00235004024820628b516d4505a80018ae306c8c50004b0b6514410000a59ee3e349ca58005d0135f81f1, 0xe825c629631da2d4d13d53026d0a59ad2a2e204a8ce3b821a5c4ce712111c1080676c4a60212044de83a00014abec110220006b4d31692960012c98b2f08a45a8b50002ba8c18d16a8a4628000032e5398032f4204f5804, 0x24964c59ad7aa94d36c6916a0001b00402458d630d910000044036008049171171e21d11c06d1ccae9f394c628315651631da3905a9a27aa6d0a59ad19cc4a3b8440e8000789171108b83783600804869aba7ce5318a2ca, 0xa5e3fc7f800110010090745228b91c54501cc51650801c83b55bab259e0d85751816a965b80d32986b672bd54a63c50238824330a662c716ca6d4d4d570cafc6b1170002446b0d600062cbcc011e200297d2d31c34c00004, 0x3983680445c8e2a280e628b28090745222201b0ae34458c768e47aa698da1ad708c48670448ee1b400004a8a0398a2ca1003b41b01245cd9a7292a1fe27cbc1ad6e0f54d12531e2811c41219842d9c33f116e52c0052b, 0x3b8b88772ff59e1bc1b004710339c4cb898d338f604458e82911cc222e45c004b1964518651850570b5861a4088cdd2c8ed22e0000082b056000020120e8a456788845cac91c54501cc51650801da3908b94b2981b45a86d, 0x2c4000b740a296000440040241d1488800dab3d173e72984918a0b5344f54d31813686b4a89dc10d26c4b917708204a5b892de4848b80098d33963acc53534cb780051c17a3b30f0893990daae1c739ca580010d26cc4a2e, 0x4e45c0022e008491689ab01cf9e0a23857ac2a0552aa0cb48324f8a3c09e62a81959249530270005bc13cc051a09c000014f46ac004b700804948c0a436e163a20a198b04c7000536a693c96f000280b116e00052cb1486, 0x7127ac00036008049b81783ca964a89a231c0008ba2e11001009074522200772ff0da0d95ed066303a9b312920027cbc1ad6e0f54f61a275a5b8000880080483a2911001b51711757b419190ea12e870b716f31c99243496, 0x138eb600b663d8486844c22cab1e664c653645c0009014c594b28000085baa280e1100483a2911006384349b3128b8ee1c45c445c772ff0dab3cd318132c418da1ad13e270409eb410f35beaef3d600070bc9410001c40ce, 0xe8a441b22e614af683232a0a354d51ec5c6ec83209729652c00124936280a594b00001009074522221171172d4bfc7733735abb1ea8ba22e000368040241d148acf1100d9171172dc638f5bd50c268929a6d56a2d4c5978, 0x16a000020120e8a444406d1da4b44006d0001b4020120e8a456788845c45c5751831a9653b1ad3b8f557aa53802484a58b54da531d69eca11308b72c79993194d86d000b612616e0000100908822e2b92c9ada309d86c86d, 0xa102d40003645c914f5ba689c23c8aaff4980005e91522a0001dc1a3d6001662a1a02638004e6970179678360085e8e1c4e72a829e1ae56200c4194cc58652c0023857b41a5c0ea512a6c2f0b522e001619b7998c7e27031, 0x536a6a13cbe55efbcdf3a34a8528ee0a91520000f06759f1da662af5132fa13a0a2960000254501cc50920880243b43a29125ab18728d919e1b50e81e0ce9041b22e970a254705e8ecabe7314b16b39cc74c5588ad1f024c, 0x6c3b97f96a676219969e52a2a08308b50001b5208040241d14888845c3b496a1d58c19c0f0cf1163648b8a92f0f5ca51607ec2a400004024220768745224b5630d90da8740f067482b3c1b22ea8a0389231416aac95b94b, 0x241d14888845c1bc0f0b52962e86cbd56266b45a8000da07909a410080483a2911108b83783643abb1651ad628c4c3800e15d46181d4516062569a3857b419c9c889309d48cb442960003681e4262a4020120e8a451706f, 0x744874000bd4288500044e13941a838ea368000020123cb460bc54501cc516503645ce11729a66d4f54b01a2504f4ce218e000010090ba1caf54d31b4708394000360080487f9b41a6f09ea9233449b63494b0002a436804, 0x64a6243ba6531c00000b9145ea1e22a65001460bc0880e8b3c020125221b5208a9297514073145944917103645c395630ee5fe6384e0e43692e14dc7655f3995ca143f0455e9bd6784688ba1851c2529eaa1d31c000c0996, 0x241d148acf1100d91738871a33dd1c0158c528d10ce7aa950c09dc504a34000880e8b3c020125221b5208a929751407314594b8917178a30639c40cf58c3b8672ff9711de13ab21c8155f5a0a8c6dea5f2b955f32888330, 0xe80d9170ee5feb2544a9b8ecabd65ce65a4931d3be010c9300022e48a932271c3498002662c458742169000564ade662cb000b3e5c4275648288891097d2fe612ed58eb24000040242e86cbd51ca6b4728001521b520804, 0x58c3b9262ff746810ed0867aa184d12534daa0a1dc69388485054631390fd79b1048a82157832995144db886000b6123a08000c51652e20080491719620c6b504282388219eb49b3122180018e0095140731459449036a41, 0x15201009074522221170cf1b23951c2bda0c8c8751b79283940006d4820100907452222117086470af683232a0a45e5c1b719e33a272ec31e6b5ef8860002a436a410080483a29159e2201b22ea8a0398a2ca296639468e5, 0x4a69b61dc018d26f8eca4541063a654513862a40013685e638000e50da2d443067560010090745222211706f06c52ea280e5c44918a2ca58c3b97fa239632c8c48ca72252c0023857b419190ea36f250a58000da2d4432b0, 0xa302a51c30a57b4191929c1aa3a8dbcb75365bd4d4c6910b1d662caa48e7196c36237349b992194e528368002974605706d16a21833ab0152904020120e8a456788845c1bc1b54501c4918a476594a69969c47a70fcd6bd5, 0xa8a8e11a0749c2040095497008ca832bd5225855f09710caf043a895a331a55ac7544b595351a10c0000200ea8a049172914d744d2596158439c430009e93cd570740008b8378360080483a2910da9045a88656019c7294b, 0x35ebb1ea8ba10e00036a2e009210075454708d03a1849c28c95e8100c8b4d6888782902a9551e15ea9813cac972a04b7cc504e00168ad30da8b80248401d5151c2340e9385195050212ad5313d95021c0006d45c0124200e, 0x15200167a2e0081b64200ea8a8e2832bd36e8ca8283674704891ae531e0c59635a25318de80a90008b80206d90803aa2a38a0c25c501621400001386d45c0124200ea8a8e11a074309384440125944b4b54985fe3b86f337, 0xda8b80248401d5151c2343092e6832bd36e3a91950506cdc0f63b27342a45718b2c6de8771005fe2d40022e0081b64200ea8a8e1195053d94195e9b71d53851a010025525c0064152486a8c7f536a6a632c754549269436, 0x31f125050d56ccf0857470246bcc6a80045c01036c8401d5151c232a0a63d1a184a0caf4db8362524021f2ff15c3b8b18d50001b51700490803aa2a38468612832bd36e3a91950506c62d2100b2c6d99bd0ee200bfc05800, 0xda8b80248401d5151c2340e8612832bd36e3aa708701101bc1b0a0972b3c5a9ea2f2bd54600b5d635472c426f518c574704c4bcc9180b000685054421ca00036a2e009210075454708d0c24b959f4195e9b71d48ca82836, 0x2c2b087386d0007e6820270000d9170040db21007545470af683232a0a8d2708ea3081d03308604e21c058a03812e5b81ec152ec9cd18b15c27cb19001dcbfc058000081b64200ea8a8b91c4e14681d03302710e02c05800, 0x26a9c4500002b8aacc487015c111808ab21cc30d788862a15a3ec7e5142200038d10c33d5530ea540981c8871100001a0230de9284380000261c9010e5fd1d5c1086000b785e81d03a00005804a2944d6731401d5152922e, 0x100922ea07419590a916a00000a7b913265610dd718dc8830a9000004960e8008049d98ba14622c6cc840208b53e0a0810504e8906800e88900a00000053e22d8c22812ed1e8003cce893177461d4317123b1c450000, 0x5ea83cf78d5000684ae18987d124570448c68298ab018e8e34432ae1aa001173ab364cdd2c8a016a000060a014000000804024281488b597331d52c840209f050000002280960e8008049172ba16a9dd5f4964c892c548b5, 0xa8ac6074aff4e831168a1e726625170553ae0d0b0870931220090b343e571584b934222170c3f55c4b27c1630cc2806a9b27565e4e120f1aa001581892b8b85574f80cc399a7cb96303a57f804188154598d531ef484e979, 0x1d5158c16706c8b8b1b7015c7b1d90b500031168a2e008b880754547145289ace43ce4cc48553ae0d24c4881ccc6074aff2c21c0090b32b8ac25c9a11102d4c58d55c2848e0cf86e27b00ea0f11000073004a26b398a00e, 0x69e1550f0361d0d989693c8aebe8c48e8000bbc9030125a00005804a2944d6731401d5152903645c2b86f2765fe7b1378e800001005d14a26b398a00ea8ac601b22e16a4b0afb9a6cc7b05727616a0000200ba2944d67314, 0x62803aa2a2e4cec612921e2ce0d8402415b80d0ebb081602b8a080001659c1b3701005f44000001745289ace91059c1b2b01d04b0b1b701405f47400001745289ace9108b80231401d51533ab02ce949754996309d0440b5, 0x45c0d0c93137aa6bcb10000aa02e8a22e00944d6731401d51533c884a40d8af93c69ebe8b08000aa02c02514a26b398a00ea8a94917267630d2d0f16706c9056e0343ae2c17c0c415cc998393c2960002a80401745289ace, 0xaa01289ace62803aa2a2e4cec610f0360244b62b9892c2e68b11ec3449d8b100006c02e8a22e00944d6731401d51533c899d852ca092c43c15496c57312585cd3184a41c0091628cc8f9cc16200002e8a51359d26244167, 0x9101d00231401d515172676309490f16706cac1754f8932ab93a48e312e4d77c57258200b1d183b200005d14a26b3a4c4882ce0100901d3803a244cec2824b0a596215c3653b2802fa6bd7618e00002e44cec297450a092c, 0x29600005d14a26b3a4418e0e80118a00ea8a8b933b184a4878b38369121553a141a3070496c8e31315c96163610b701a14b00002e44d14a26b3a4c4882ce0100916228252c570d92589d94017d35ebb0a080001745289ace, 0x6c0100922e0ce1127c21291cc0d709633168f8963375005f4c91e588f038de18e00084d094f82c400005804a2944d6731401d5152921e2ce0d9174884cec60c70743b3224a5a7403d3e15748e312e4d77c57258200b1d18, 0x2523907a233166b570bd53448b40000ba2944d673140e059c1b0040248b99bb134820d170bbe344481eac6632c88c0000ba2944d673140e08791717d32440e23aff37823dd4a0f00002d68c895a745289ace6281c10f167, 0xa2944d673140e0878b383600804917178a30794e0c8e4464b0b1b084820d170bbe88e6889010d3790017f8a311eb19d497d446000059670080491197d41e8d0a88614460007ca821168d00000ba284b289ace6281c01b004, 0x1013cc400002c452d68ad301745289ace6281c01b18e6068b44008000088ca598e016b4644c995a745289ace6281c10f16706c0100922e100c2120a13068efa473a788e434beaff58c3c89f0f3a542000014b31cb456980b, 0xa26b390f167726bbe2b92c9101b44000462803aa287006cac0331631d02b83fd188e10e17a8af9be26ca580030626c4d80000802e8a51359cc500754504e52d69ad1933224402a6a54a425413d070a7691d2259020000162, 0x117001118005a21b44000401745289ace62803aa28274a41c10f16706c049173935debe22b92c2973b111963482eda1c192344b185188b80052c0006d10002e8a51359cc50380ae31d0e11180031b3de7b0df31c00005d14, 0xa26b398a00ea8a949170e70da20013a1e2ce0d80922331690417b7b71458ca097d3444b0f29512820016f04c05e0bc0000b9d8b442a86d10145289ace6281c10f1670080491721f068648ebb7b5debe0bc1ad7fcbb0d10a3, 0x5ea2bdb31632c22200000401745289ace62803aa287006c2ba8c47015f37d70a4215e00005c992966268a51359cb464400462803aa2a5245c39c368800e059c1b4ec28263981d181aaabda78b516a00005cec932b4402514, 0x9102203a06d3b32600231401d5152922e1ce20013a1e2ce0d8092233169051f3b97153e0b197d3246895512c4954a8a89c815e00005d14a26b3a4cad19100118a00ea8a94813a7445c39cb38362966245a888560198741ea, 0x2c36804a2944d6731401d51413a52110aee9529043c59d68a74911262542aa312e4ca58ca91e2bc0006d10002e8a51359cc510f16745d2642aad1910220ec87415e2b8c751843e2c01a1d711000005d14a26b3a4cad1, 0x5a72a09e8100244f84007043c59c1b2b05573e13faae23ac0c7ca2d41e111bdae13160400000401745289ace62803aa28274a42215d86da54a4057c895d4b4e5413d0202010f16706c8b9cd8aea306362f0a02fa649b88a0, 0x240d800004190048003a780a02c080000084ac0580000802e8a51359cc50075454a409c368885774a9480af912ba969ca827a0e05001053b48e912c80080000200ba2944d6731401d51413a52110aec36d2a5202be44aea, 0x91084c2ca419863da6414c3121c82e82a00a05c5b8b86dc2b468a0437c1ed7aa2206c2b9c8aef194f2e3d1851108dddd87b000480c2974156b88368b97102004400012ae35fe8800007fc7086d000889e7c3b2f089914810, 0xa30614ba4567404801b0001ec2806336e4b04105783815e000ff90515e000150723b6bd4df204a7e492441895c41742c81706c2b9c8aef140329e5c7a30a1b51bbbb06c001710c99632c8650a00014fc9247924425e5aaaf, 0xab22433c6f4263546a8001ab1d5a483d1aa0002a99f53328a3a4b51900f44ba7533b4206884e1aa0008534c1a2002ad348190001b40b55d6318005301e8c585a8000e46f902189a7e4902e8590540141b0ad15ee45ba0ae, 0x1952c82aaee64a3540002a02f4fc9248851c165209890e416d7105d01a810df03624c3f11145615a48177b786003668c0d506c0002ac8993256556c8824c0ad758c66e85d1ff0d588489a064473888b9f68842d63e46a800, 0x1d04109e9412960d80000432252c000042825040014180b0fce21410003b4958f977a564a080015c3668c2c61da4149640527a0000209e2580000208420a0000650c2080000215d1d00007b32560074c56c2e1c200171077, 0x56a314000a62d03840012f3dc3f130a8018a0005751818a7b87e2615001ec00122a7f1e44bcc82980355d4c396a6243902a0b64902e85900a05d20aaf4272214707b06c355c88ae1b34622b1201c2154158509132659c292, 0x5416c9205d00a05c6a87b910314bfa120f6002443912fe37c6280006d4fe3c92212f30c7b4c82980355d4b52481742c82a00a05d5721b9805fe4c296a3c1ec629263c6dac5687b000314f2978260ed45c0e185c9b930861, 0xa545248e0ad504384be98d27a0d80036b2d2314708001204dc7f0c50000a83907b3b6bd502036a7f1e4910979863da6414c96a6249205d00a05e4417f424a7862cd715e8dc5693b2924a05780006d4fe3c92212f2d4c4872, 0xf71c07f1221c27c4560ac000010d19220009659b8ed1fc0003da8015e1ec000044c02bc001ee3e349c3d800a7e0340b8050541642e8722444923c8979912d55d14c06c1ed021db5ea2bd574c02fe8de4c13b52c4a074160, 0x2f259c0000419632c0005d2465840005d5ca5740000428a5140014502e1e4a7945000aba7c4c04362b0930ae6d6335c416325e504bcb3715800002102282001574f8158314bc92f1c29d9b800b158000021d61c2001574c0, 0x10a9cd3b23b24aa839e3000011351d9000a00129a339000274249756eb4bd17b63068c0018b18abcde19613220001b4b91591d25a8972d0001574f8158514ae9612ce7c4629793dcdc0708ac0004985716320a32db8169, 0x4ea8b4001615a66248894e50ada177a290005a1679615e6574c8c7496a25d5f98e0fe1d17a9c0484f3e741114eb1d511800500dc0768e12c67204daf53c6049078277da7b1078000245f013bab3de92683a0f000424be17c, 0x96a25cae96141f16a7c1c845a70088bcf41e000b42cf2c2bccc895d7165163a4b512e0d907a232c632d14a2d484bd40aa2e1d4380615076fa2cccebab41e000020e01c0001b33841fe40013a2e0007fc8010000025e74475, 0x7426745794b7ee92800204710de5238001fce54a08cd2c63340015b8b54627c4e81fc700db8ea2965f4a0b7a40c6c4c297404ee84ce0ab5c48f80011f338670000043626c40052f3626c40000b282965118002d0b3cc8c74, 0x45c9486137d19a000769852e8931d09204a40008292c7fe9300018e0fe928002cf78688e3a4b512e6241b4f804b3a1169c005eacd3a9b71d498a3185e19b462460704945182a8cd0001c19d8576845d055b9f40838523bcf, 0x432000064ef47c001b309f1fe40013a0f0011d25a8972d0b3c1b19141e88c66a803902be2d3701c278ce73aa45c4806680015e3860fa2e0005a16799144683e3a4b512e6241b23e786335212f502a9287f1632965f4910cb, 0x4320006692615c58c82b7006c32e3a4b512e5a167bc3432bd5214f89d0700179b71d4989cac63432000571262c64b082a526e00d865c7496a25cc481541e3a8700e218542283b7d6ea391a5a043813c10ccba47c1102b33b, 0x2be3a8700e218420a74508a0ed8d210e91c84817a9649e0e68f523e230f361c9851c4000ff918230000ff9642c8001b320f02abd5210259d057caf80019a2b89347496a25c1b1631da414960cb4a4864aeb7d18503d078a0, 0x919291f49a24ce0009b9b0360000902ef6c6990001636e04150c8002fa504a5ba71c4000b42cf19a498570e231657de19452c6dc0828cd0005e0bccf32be000668ae24d1d25a8973125a16783643202ca2941786cdc960cb, 0x5e3cc7a5324ac000041682d0000b4256d945a0005de48175989a7e05c2ec795c4eedf29bc05a8ad370005d66256783621c99d7f26b15723252291344f55338004d4fa5358404d6002ad3454d6002ad33f4d400038185, 0x4f6eb1b810e55f1d4cfa7b00002ca9a7655e9ec000e137f0ecb08af8449d8902ef64c8ac3384284e9dc003a3802585388000088c118000a5a8c118000312bae9f8170f31e495ae229ef94871bc0b6e81d522b3b62517a879, 0x9592a55327f0006263143b2406f8dfba08fa6f13e0005de2c1ff2e23789ec000705c46f0551850f28c1759892962b870a778e837d3dbed90e86c1a10e9109f1d616c4ee00012cf156019e46b536825e13e0000e0b88de0aa, 0x8026fc70af373cabd510002964b1779206ec5d0c2ba0520001180e17108128c0ae312bad3bb034f637d3e16115eeed3b12021cabdff4878ea5d0de19f61723d68a8d0852053b800002a1d4349290f1d53fa8a52725946800, 0x14b5220a900052c9651815ca422ac3801661415bd6544034028d935ab19ec2a50512e5a1a205748682483487c2a5f6a49a0e0a00000c1522a4002df0741242480014a8690d000002881100008702aa2b00b2588c057c53, 0x5e737557c638acc2d77a46000810574428706f8df9205dee81dd97428a58488b705e73746fc638eb2ee5b30b4b615634c4515219c6f02737263c18bed620918752f5a0c7bd0d2440007fd37a1a0007fcdc9b9000010548a9, 0x37edd2138770852c6432b865e1e10f2f57da2501a48792ecada206394cd0cd6aab000e2070a3048c4b21d9bf5e69be2b2a255e9d951000240bbc813000329bc000042044080030d60440881000408514b0b708766f8df911, 0x624903be5de02c5a3bd15d1c03ca304e2384143704269100051815c384143a780a02c140001c2e210251815c4b118277050910c28aa056919510af556bbd37b740500013b1851540ad2307040838a2b422798abd583c3, 0x87e54ce23ed25a000c492077c91096aef48c9dca2bbd6ca4b1220005de481ddb6312a9dc0018977c2ba380287409c4de2300210fce29c493e918002f2212714e28005d684ce09620f2074968ae4ec38538acf3dc4bcb092d, 0x2588c23446215cd94b1a1355e911d03fd7106fdbc1782f33d5230005f06f171244000624902ef77c9b8969452c2ef4962306ca2ba384011c29f1b821325a00137244312481df3bb4eeb3d180ae8e0041de8e10164bc96984, 0x4dc00096aeb3132b92353f02e1642e8798f2b88bc3bb383461f29bc1f40b59287a37ede1230003124b657246776b3d1809577a02ca0c648ce2b9b1b6b48884d57ba07fe414e2b7b2f05e67aa4600062496cae28a574b0bbd, 0x2f26c0572711c29d9b800b36000066aae9f05e46298b1c486cb42cf06c864059452d6465d1a047103853b264360b44552d34f2ef02f143609248221b00006c06298b55cbe64c45735e62575a6748c6153726b3600005f3e4, 0x58a8c8a49d94d600167b298c6179339207545d135c81778399104ce8988713380006c6244bcce1cc621101492764a9358004ce6244bc3799c880a493b25499c004815fc399104ce8988713380019aaba7c16859e0d8c58c5, 0x66e50533800360335574f84365a16783615d1c0e4223500dc0578e18020bcc72672ba9ad1e14e96c925f742a0245ec13a3c0000d857cc5706a7d1e5224c69c11e0000089c138000a5c9c1380005b08f11e00006c2bd6224d, 0x69e83c71aa20008807309778513a65115556000ff91522a00233ab8056cc1510004786c06696806c88c7f16343252cbe9221da32ce0a526f0819bec63312bbe07be35c4280b0a704f8000ffa704e00017590d6609c000163, 0x8f0d80cd55d3e10d96806c991bc46361e0bd511412d64659b92c1de9dcc4ad38aea88004965f22aa33a774ee0013e23c3605a1bc46361e11066aae9f00bd3221b59e58c960ef4a4df6078a05446243b8d53bc930df2ab, 0xee328502e21aa932592008c617815b27048d081784484ea88002fc0480900021b56a488828ef2583b64b46755079c380aa94ca44d33d55041843080021279cf38001de4b07696b232aae4b4675f22a95a800312b4e2baab, 0x9f05a0e0aa228a575293786fb18c88aef81e28187c7596c4901784419438e5fc968cf2c50794f5f2880732b689cc7c1127c000334e09b047899c828361964b076a7c55d3e10d96859e99151204244ad529061312f35bac0f, 0x6fa614ba3a1544000d823c24c88c6696806c3b48292c196965402522451c0e0a066fade0c4aef81e28231be35c49c0b0a7c0006c066a1b06c8f1338cb4f8864a2ab54c88f0001b047899c828cd4363bc1b0cb2583b53e2ae, 0x98aa7c001852e8e856480071ae21f19852e82016200006c6c11e1261fc488be94b446335574f82d0a895e16115ea00e0b788c6c3c17c640e0615712066fa625380a057a00167be330b1897f02f312c3e1bc63578000902ef, 0x244af562120592bbdc427c55d3e0b42067267040e9244f2a00d1b0c7ce178280276b4d1cbdaca0006c11e1264463f8a597d06c4895eac4240b257795c19aaba7c21b2d0b3cc4a06382075401a361825d358559871dd4fa9b, 0x1fc52cbe92257ab109029f594f024b070154aa2532912aa8d13e0003608f0932231fc52cbe836244af562120592bbd3e15c19aaba7c21b43cb2975b0c6040bc0ec3f43e1256500019a86d0f2ce3608f0932231fc52cbe836, 0x32039a73a494c026634d27298fb8fc98f24a0029752ba5b55c928998022640026037ac9289a600012e25f8e64c33a124bab75b1a4c817a2f7414c800026eb60c81900006384d15a5fea7c0027c3608f0932232b6334b4036, 0x9c05a00015a1bcbfcad0008ec5a14d9680000965f99f2d00001b16859e3355721b9f06c11e1262b856d3e47053ea00d18af24a642449d94927e6838cd0000e9361f90011a600a4d299414c7bee408640001261f868cc72d1, 0x3801fe2b2f524026dde9a30003340347496a25c1b0af5e626d7aa4a6e0384f181204f380f7a32346000b42cf06cafe8c0af500640002cf4463341b0df8e13e012a803462bd35cb72de5a0cf95a96cdc1248e13210a8c6812, 0x12f158e04f847d3ce72c6f73c6c92909f6fa308d18001fc488b49f171a640000362d12e43dc708e92d44b968000334b44745a71d94dcbe3213d4d195a2d0000b40cd8e8b4e3b29b97c62567a2391b3d4030703469654014b, 0x30a9497f1633611bd3000006c5a0c80fe2445f4a5a2319a58457b8d500a88d19c16f118cd823c6fa81a078a05c49c0d18002fa52cc29747fe8f0001895a7158d80004465a07f14b2fa0d89138d5442bd400cd8e92d4c4ad3, 0x96e1554dc814d60001b1681fc489302c45de88c65963346641678cd312b4dc8c6f9f0094e001d4d867d401c81d60565b22d4d61417aa49292c844ea2d0007fc89a6c00068c1b168320b3c7f1222fa52d118cd544af1f1cf8, 0x7da8793e0002d00d87f1224c0b1177a232965f4902c94d681975b0c05e199169a3320b3e40cb81cc971d5c6936263c13a7c0008b63a2232d03f8a597d06c489302c4240b25778cb2c6641678cd8de704b128039007535b0c, 0x378a6d76a174be2281c52453d3493191047205600af53ce8a9d74a52aa5a0001ff2204400003a4be97c000362d03f89126058848177a2319652cbeac94d681975b026188b4c80cd0cc0bd3e29b8ecb445548978012437c3f, 0x15cbb9c88eb21c6f0220436aeee411a2a0005a5b595d346000668364465a07f14b2fa488c82cf34698065b8858858c902ef5928b63a26b79e81a31aeb6609a9811114f93e11f4f50de08dcd9ba67af024b4a10e02a971476, 0xaae424489345dc509862e00f81f83ecf30f8000732749ca8b40029b9021563a1622df242442cf15c498a29412d88a9b1bbc66103c501858c6461eb3b9088d042b4b43f09d112c4c454000382255c4894004882d85aca0855, 0x25841476c749025882aa2a43294916cb80881f099132000c319887d81e08c911077ac6f1d71e73cb290990000fc575b1a64140fa4d309101e41c001ff1222440011f20e244001332641f80037861f18c3e8005b2238b9d2c, 0x5365bd678362d02b893267196334999427223acb102b28d18d3130f2ba4c80012c20a3b6078ca964508000cd9205a0571264ce4b0828ed0aa8b475cce81e2806109741e4cc000cd2df2414dcf547d3e01b16815c499338cb, 0x6083ae3182b28c5cc000361964b0768ae53728e3b01d0880bc552d3913115264673783be3ebed5124cc0023e06c5a0571264ce32c669328ed2f168a79946a2422489264000b40cd2dea6e481320892e23ba2d26400099189, 0x750a092aa2d94c8b4000a75b095d168001da4149640f140b8900055196575321223121dd1524c30af35a0907046fb4b5bae3ca798079e60004d0f31e60001543baee64c8a80012615c0d865a6459e4cd3cc77902110c4942, 0x2ba5cd68c880aa990912cf258414768eb81e2817148d40079a3a3bc30ad0483a2d7da09437823424f591ca577727aa4baf512841c0012254e9a2523e934c95c001ff4728e4000557d66f1932390004b0828ef2d72590c9e7, 0x53641c0e84405f2e213c6345a4f1b1b3081e354838002d0498570364ce32cd1907088b3c669322ba5cd68c7653607417c278c72e0732046ccf08700273cc0c44133845a001953a4062798000cd2d02b89326706c32cd1932, 0x4ae000b412615c0d9338cb34633568c765372208393225841476c0f5c48b65c0440fa7010ca2a2d71d012a124ae001338ed20a4b2078a01cc31107a2d0005a0930ae06c99c659a3264b3c961051da3350215d2e615568c76, 0x49a3984bcb7902a6cb4000710255d19330005e4bc4f5264000668362d04985726720a4b0659a326441d2b97328a9495137d26650a4090700041cb412615c0d9338cb3464c8768cd0aab452b8eb6fa074179852e8e452612d, 0x6c4cdb5acf786da9e109c04e0c4b43382e61790927904b220b5968000334839324325141b18b266dad67bc26d427013a2506202dd18e14ed4199c4630bd09e2127908862575c811d6310b9800138334839321043a9cd507, 0x43202ca29336d6b3de1ba31c29d8b40e804e5ce5b96f537220b5bed04a579092579280808b321a0e1123ba74278b89dd8702d00017e0a622c458000271d341a838ea4ae000ff95e2bc001191662e60008398b19a4c90c945, 0x4f80029725a4b4001f3cb959e1c0091cc4ed030579d91531a53e0004be1c1300e8250f9c9c4b975a048e62767422bc54c6959e9ac0052b2704e0001739c09800012491a97c001ff1fa3f40011f1fa3f4000cd20e4c8c5836, 0x19a0d8c593224c97d3e4e0464b165cacf04e9ac580709ea3f40aaf5803026091612e85b8f34df8c617a37c278849e4332eb550aa00030c1d662c62bc3746abd571799f0aa0000707cf2e567a7c75a7652d2768c838454c12]
private def sub_c_0_4 : List Nat := [0x2c22bdc69cd60a9da3185e3d8e553cbed9411bd5b4df2d00010238848ec4231abd00041cb40fc19a0d8c593224c97d3e4e0464b165cacf0e13d5d6aa81c29d87680b15e7e63125c9332255315901e8d148aa800041cb40fc, 0x57c992af19a0001b0cd20e62c9916815c01d358e14e2b3c979ee2c201c002766e002d358001f93d4ad0079ec37c0380019a41c9918b06c5a0930fc9ea3f52f8704d69f013ce04ae8c9a5ac5972b3d5417b384af600c09, 0x57e000382e2240af5d51bc57a00015985240bbc813006ecdd00cabd001191de9205500000810500e0d8c22af5611d083968312b4e639c51eca701c52242f22563bed59ce4d778775568b8f98000087ccb40008e92d44b907, 0x20a388c28aa57b220b5bed3890fde6a133131d15e800020414712a80e0614552e2910af55f989378b280b1f4596afc000be7d4b2c001093e87d00052f23f4b09a10926e0580b00026d08d650005502a8c2c5679a84ce2bc8, 0x2127b4f6800388465f692a00001c9442a02409cb997b384bc2289074264a40012a2524a2839280000d938a300204144aa8f1c401cb08af57eaf6321205de4b5d01746ec7108cbed57a000038364e2a3d180952c22bd5f810, 0xeafd541851540ad662dc8e8f20c49c56ecf3577aa8000b3c6fa1387e711f699f9bb1d65b02d4b6c2e0fc56488b70000078540481397b44abc142107426b30000364e28c00800728a4aa1fa1396b128f6c2a7624a15f800, 0x598490552d3160ef4900ab7fd0e1759bc6171f416acc00076413c765987b1f699f4932d966000762e98a794e0632fd9606759800003c7496af21699ed8ecec5d314f0632f99606757e0015e8364e28c00810512aa3d678e2, 0x5d082c742d06243b9c56ecafc002ef24041470b654e25144ab635500001b27146004147acf00eaf494aa8016b321501204eafcbd9c2426bc228c3e49a4a4002a80169c56783651e8c0082bd252254039d904eafc6fa13, 0x20a62c038cd2523f062cf53e684d2f8b00e00da1c391720481699c5254f0118401778585540002b437e7b9f300001c1b0e24e2b3d47a3012a040f9abd252aa20f97457e84cd82cc5d66f12230b8fa0b4948008ad0e0552cc, 0x29e19e40cf7970bb47321798eb80000708ed2dd689ab57f31e578645b80001dc0d57e0001b09551ebacc4974378c2e3e82d57a0017598931601c6692918a3f12f8b00e13d41b4647fc2bcba1bc1e31f54789505ac2c78800, 0x18a3f12f8b00e00d882aa8312bac78a308030245797437864a4fbed38ab38e92a80006481a30d324000c580719a4a4628fc9ea3f40aa5f1601c0c48f1240b8200bbc2c23c4002eb312bd52f80759eaf56e2379ba0b598350, 0x98f30d500f100062c038cd2523f062cf53e697c582131e2e456987087048200bbc2c2b800044271c254e900031601c6692918a3f12f8b00e00d8c4aeb1e24b1184018122bcba1bc32527df6a1e59c7487880031601c66929, 0x2a193a99f8eaad0000f6548192912a8000b3d1bcc78ea190a414800062c038cd2523147e4f51fa0557aa5f1601c01b2133e6aa078c383a4e45329205a619d702cf461112028ed016f010f3ed046805914dd46f2dcd5ab4, 0x5c0e442aa0e2eb12051ae5000ac0338eb5c00029fd402900000398b19a4a4628fc9ea97c7e8701600557a8f18e92d483cf6312b4c3395a8ece4475c6f0aa522049ce824aa263a9b28d18dad0325683c4002b44eb21d5a000, 0x9aaa453940aa373494b2e52b4379e1a6247f18c2d1460aab9c5d08b1e6884d81204bae7e041d1442000382d3312701071b98e31192ea4e4428840000449c9380052d49c938005301e8c6d738000988fd1f80054c32969989, 0x6280009a8410820008f36061400033acf482b4cc49b0723108902e5a3118dcf9cd600d68272f1000ac0ad4905ca00169ab496c67e438ca7db1d8a709731201c1b4f54bf3de6f8f80e052033aa8a8731e8154659ea6d3f54b, 0x12f4093f4c759f1d8a729b97d35403a21482f0caa1760cebcc1b2f4194fb6841891e2bc58a518380b825d05528d18d00b0f4304881b852070c592706f88e1480010a69cc58002de0980dc1b80096d024e7412064d6985041, 0x33efb403a210a43d94e038a44b1d524f10a400003a21482b4d5a4b633f21c653ed8ec5384bd081e20da63d0259ea6d3f3c35e72fa6a95415e19cbb0520e061415a255c4c30a3d18071049271ec820148002d35692d8cfc87, 0x63400257a9c63000169ab496c67e438ca31201c292137231c12092912f4211095a0cefb63b14e9103c41b06f5a0a3a632a42a8b1e63d02070b3d3f4012ec2bd8a24e30a0ae083412fab40003ed9cf3c559221000b4d5a4b6, 0x8682fc0000756825e842d396c67d108670a521c65189426e46381b02411d8a70364824a572ad063131e812cf536c693f4019aa9d18a1549325d956abb28f46d6800096c5384bd0859ea6e00b8d6280ad12b0082518ce1c4c, 0x1b2541b9d232a805000502a0f3e87394055a374acb731ce0012fcdf7cec68004878ea67d680005a71d8c480712ead2844b633e53a438ca0a484cd83912411c110ad09ea97e6f8f82b4aa12d25d754738e88bf0a40005f84d, 0x4b730c7b27ea4862577b911ad1c23b48833eada6bc5159ea6c8b4d6106a7438a419c84a4fb2840405504eb091ce000294b598601d09ad33126c177b911ad1c07b47696c67df6c874fd4080a296634904948e77cf2995d155, 0x81239c0000796a84d4243e9953908b02258b338a785b67039c004d79aca6c450001cefb4294c31ecb4d6827ea492d403a133126c177b911ad1c041a9d114b1d20c99252ab46e9592a8dcc4180002801c294b54266c169ad0, 0xe19c900369ea97cad0de4ba4a5d532946c74631d268224688d0003fe4688d00017a4688d0009863da638e74bef9e7050658a39c004c31ed31e5a807426b4cc49b05dee446b4708ec0d9209292b450073b6e76a8804a9d3, 0xa1045870364106000294c31ecb4d6827ea492d403a133126c177b911ad1c23b0360ce0512d883a46228a70e759ea6c8d2412530057294071a0ddd29d32a072a934630280017910938e540002cf28e0de213068c60dc002cf, 0x1eca710bd221060016998942637cd83915de148002d38ed220c48070a52d661a131ec6c177b918e03596827e0286389488333f35e5fa9b0280027bd245de481f6cf10dea38b62c79711de91a38564adc2aa5c1cc50228b02, 0x776584738005a71d80385220f2204188a98ea6e6aacf3120d920af45e658457bc38de550d81765dee468c0d85ca0dc1c0e749cb3a0843f7da7101b800008b6c738001ecaa15225fa44a704500020e01e7b4be536a3a63c89, 0x6e8488a80000e131d679204bae7ce71d17622fc940bf000b4e4447600e0502908306f3d46f15a20e22a63a9b9aa9ca690384be1c167cb51e26c09025d1ce26d7aa4a234e7ce71d17622fc94140000574b091079e468002f3, 0x4be1c27aacf312378a020c38e574b091086e975e8a632fc5000001406f3d4a01c05a72223b0070a420cad10711531d4dcd54e40e12f87059e19e5a9891e20d93146317f0dc57b8d2a1089cf97d156f98e38003125d03bbe6, 0x38e000038525a71d883c8810622a63a9b9aa0dd394d2a480e12fcf559e19c1b15d2c2bccbf2c45785f8001610e0b4cc4aef4ba3ad318554765197a91002a5f80000702814969c7620f2204188a98ea6e6a8374e534a92038, 0x98ea6e5a9891e33541bcf54be9c81c1402fc74577b918de7005f8370003c40a1402fc0dd2f8709eab4e3b0070a441e4408311531d4dacf0ce6241b1b08de700e3c6328d0dc2a8af71a824a80ab844f98be9d1000ca5311c1, 0x8ec01c454c7536b3c339898de5f8e3a418c73d4a31c00aa2fc1c29d41674506000098bec5283b052eed97a3a039134e8800746f0ce097e000b4e3b29b59e625c88eb8de71c2ac6328c500002d38ec01c0a05220f2204188a, 0x96a3c41b07073e738e99404182fcad4f54834617a4125e209d5ca5a1a6f481b80000eb4e4447610619c8388a98ebbc38140240a6d67cb5312f0d3124113718e7aaf528c9282a8bf070a751b1d1a46e948d8bf0001c0902d3, 0x2a1089cf97d156f981b80000e050291075a72223b08311531d67cb53120d8902ef06e97d20af47871bdc8d182b42fd78a25057049801c38c71241b8009c9421618bf000bbc9003700e050291075a72223b08311531d67867, 0x2f8c99f7055078519a3c632f80012fc2a250969960279c0d2d19150000b4cc49c03d4e457a89b280000c63fd2e82fc0000702814883ad39111d84188a98eb3c339891e20d81b9b08de71de1c634833d52f9c00e10dc57b8d, 0x925115cfa7507a078e74e7a10c51a59e6a30344b231c1fe95c1b8005a6624788079111d80a05296a41c4186711531d678372ba585c5af34833d52f87017ebbca017c8dea7dc8814000b3d2f87017e48169c76536624a81ce, 0x5380e291217912b1df68528945a2768ed0161262d3029240ad3a83d88b39e8401e4d8701a581557ec28e7037000b4cc4ace1de879c9852000bbc90007028ac157cbe20f2d41b2435e8610c48f15e6584213c36011682a82b, 0x7fc700e88001043aa841e69ce3a4b217c000a3d1846430a0ad858bf00041e5a8365e8bcd67a8f716f8cce88e7dc2c4598001642c459d07162000472e870e23800007028abc83cb55606112198906c4817783759e8c2638f6, 0x15605000007028ac157cbe1e290c1b8b30840d85796120f2d57a1845a62fde1c5a2f874e73a759241545aa9b98e3d94e217a445f0002d33a29d64905516ac014d93c6da74c00189a108842944a9e052d593e69da614ba438, 0x598911758360e06157125f14074df32702965f4a092287f01593ac4a30065bc20c000574b0be33a60001bab8156f98be0002fa52e07ab806e0007880706c05121aaf5612f81b8b32c22bc2117c0ee354384642968c1f319a, 0x7a6438558f78e0b417125f96322075a0002abd51dbed92e7101a2a76af290319e56ac830002d84a28ec000368c91a11823a000f98a597d245015624706fa8e0000141e20d8be20c8c91a11820c0003c40a17c00f1d109aaf, 0x3886964b3c07da410f390e1563dccfad09bacf4354a5800b185d2510005d167aaf7422ac7bae29632223b20002abd51bcdd402fb5671a592c410f386a81c8e8000070291d109aaf598bac788364188e0c29744791911d3fe, 0x8e884d57acc5d63c6312cf51e8c1f1bcf2e8ffa382512fae851d10e1563dd5e2d05c52c63b06d02abd51bad8570b811d00000e84d0fa8e97039976cc742eb6000470382e6d5e0008e91c0ba036460b3c03a1355eded1d1c5, 0x1c12223a15ef98be14b2fa505d0a51000f8c3b23a000bec53830060000038148e884d578f106cb3175a0c1da02c57a3a0e0615711d37c66f09128f83f0ee3837f6f6ae19801964e0f8e2a0c0000d9060af0163b403814, 0x2fa715bda2e8e08300017447919dffbd338ab60000070291d157a0c48297c380f106caf17f3e351eaf0000f13a60523a007426f3175a0c0600d957a414be945864709eaa7d948df0e02bc213e64f25f56842221caf6342bc, 0x5ab623ecdd968b6c0d99c08abc468a5b5e80008f3545e20017e01b036001423d231eb6c000013f6b60000df8e13d4f9cf7754378889109baaf0000070291d109aaf1e20d9062414be1c15e1741571a1182d81da02dd0bc0, 0x3e6c4da989e0aaea58a0000082784f00013c3b8423a15fe5a84f00038a4a9e03060000d9182cf30a83090174664bbc038148e884d578f11da02c57ba1780f3cbe9c56f71c06fabc482ef6222eb604125dc867630569a84c7, 0x12abd18a17d282e857a00059e5d0c2a1355ef4d833a12a6fb48c0155eac52383784033751bc7696eb44921ab33cea663ccd0c8ac90a4af7bec500013733c678002137a65d0c2ba155e54df691802a08ca2c058200c27abaa, 0x4263c4b0bcf5deabe04830626065a82eb722c91f7347078cfc0027933c53e5bb24000e849631464ec4c2aaeb06019e22b1b000e7ca2aaf8e1025d624153f3d58d0002965f5d0b140006141b20c2405d1990148e83c403a30, 0x222bbd57ba1258c698db7b046cfdf6a1e34b259a29043ce125d74a129415568ae09111d91d94f5eb2fc0ab3d2e14a4b80003fe5c0b800034b258f395175c1f9a280000e0523a20c240614ba2f4634e7ca2ba1258c501b332, 0x5deabd81019048c698dc8196253e3b4b76486ad3c3eea10cfd2d34b4645c00010a694cfc0000755eb463b2e029f2fd76cb842e9f4732749fec6c0011e6a2c680020c240614ba2f473e5158a03666401c0a4744263c4b0bcf, 0x2e05ec1383c0014bccd9700005d10612030abd1cf96106ccc9778070291d109aaf1e25c02aaeb722c91f70b1078c481806788a0f00017020a01c0a474426830901852e8bd1cf9456283c5bd9c47da7164f836664585e7911, 0x5be1602c000306288238005be0e82383a000298a915200047a0b19b0011c06fc7596c96df742a2f45ec0017b2f409cbd000418480038148e884d578f106c614ba3325e8e7cb0bcf2220f2380df8131d65b2414b697df742a, 0x3651a5f68478ea28924c3f032091a004700057403c7455f31283a9e4b930e40c8929e1625ba6a0c02880013736c180000b125001c33c744b72da62507336a78a92284b80e931c8191211c2c3091441802380023cd7851000, 0x8e8830ae96100e84de79112f6fb858b7a078bbdbea0604f418fc25c8fb2048d2112a40023a2e2962c6c51000418bbc788148e8574b0807426f3c8897b0780d9be8cb6fe52d032eb61819c1812028ad95810952f46c41398f, 0x8e884d57a799029728350746496cdbc945a037ca90000788317792000e0523a2131e20d8a295d2c2f3c8897b40cdf5758cb604c31bf8300ce52c23bee162de8510704b4f00a919b87e87c24847000bc90a99b00011c78814, 0x1e20d947b320e08952fba44825ea00b7a8e09a80001a8c73750a80008e830900070291d109aaf1e20d9e7a8f7790ec382414be6d800047418480038148e884d578364b6b42438aa492ef0a9a30780b390f45e33600058807, 0x8e884d578f106c6d80d46342b1f40d9bc3f09a96f87073e8c04ab7d8e037d5e241818414beb06204f4c2484577219da125b1a2c28bd26a00009c589249629d283a324b7251680df5be0005892808e830900070291d109aaf, 0x2a46d9032eb4d4cc021152000051061521624a02383c24001e3a2131e20da380df3372da83cdf4b80e920cb10e0ef11809560a108db26a037110ef30603280c33abc36c0008f3615780010612008e05175b3004e0f177807, 0x2a496a5885566097003c7455e97d209248ecb8858928078bbd098f140cb80de4b853616cdb26a3aab7cbd37a36c000009879baa66669f88fab7c002d84411393500006cef1990956fa6d800047078830900070291d1098f1, 0x5c44912fcb18ec9042aa5c6606da380df25266d684b69ce67d8c3eda2e8a0c02cf0bd0066338d1b0551b6152000154c04c61b05513eb6c9a832c2b1023000002105b2acfd2174d43006000011f268600c000041848023814, 0x6605481e21355e3c5de19b04f2d271ce4586ad8b2cc3276fb46b2201a615a7fb41370270c99b6000a111299b00054823a0c240050788361549e5de04251efba1517a3000002383c418bbc900070291d1578362502c4a925a, 0x4600b66e99f46efb678af536c7716f80023d06cdb00000e0523a0df8e04a4ad4f46308309004766054909aaf1e20da441b659e8c016cc79bb2d0cfadb336fb56c2148884a4000070291d06fc7025256a7a3180ce83090047, 0x6ccc0c04888ec4a5208309ea97c4d29f0e0ea9de2bd59e8c016c7d9ba67d1bbed5ea6e4ea447902a38948000291d23820c24011d981801be54803a1355e0d894adf7790043819b0852c65c4271cc06a31ccd2520023b2cf, 0x12e213a741cd18c0d4cd5e8001478956fab7c0015208e0f10612000e0523a2131e20da380df25215415aeb902ef0ef28f46019cc00af084ca4ad4f448304222306252001f742a2f4600000148e91c023a0c5de48003aaf, 0x482991372cc02c6f165152000f8dbeaef252001de2fe2403c40014f222e5823800312b4dc89b05de0f00000706c3c40a474426830902ef07811ca912940cb7d75bbc660c30380300ceb8a58af408416c2f46944089666814, 0x30abbd7f30900001cceaaf4260f0ce80006c051c420496abccc5a0c252e2cce99d000e11f70b1418000038420b617a6e9528e841d79cc748290c454f62a40001b01471081003aaf4260f23e8471e21c0c28aa4be4a47e178, 0x55e9e475ae068abd0df47d6900000f06784ed14001524f20d80a38840801ccec74902abd098558ecc261d9be42b1f4a72f41e219d7007030abbd5c25f252b307e178378c999f80000e6763a2af06c051c42043160c0948eb, 0x6ccfc579612a49e403c74902abc2ab4c3169041825f1d61c17797c778d300015290215403c74426abc1b33f15e5840a0e1710811a42ef598912111326f05f1de34a30af99a60002965061fb27032d28004810aa01e3a213, 0x20e22875cc70aa0ae319462a4001a8b4c67e584a927900e0f1682138def0d9f8006986241b33f15e5493c8141c201d20a430613d52f83c9111d83821338020c8388a98f18ca30551d6bbc3bc226a200003aaf5612f9a7000, 0x1609108725f64c3f0aa0002a40d80a0e171081003c7496a41cc4ad333a0f2444762c22bc0f083608c3c4546f3163347e4c75a0ad202a9b1954087c27e49d354bb1541f0000039524f2d30c4b4e0792223b33f426078418ca, 0x1f084c1e1520289e640c760aa55075b91060d14871be6611f58d94e2a8000038144080d9c41521f084d3c83c902154aa4b88ecbbe2b10e8d0cc03816129cb88503098772fd76a742209f66115400019d7030f5de62c66acc, 0x785481b014710810bb2d115450dde4682c253c23cb772cc753c1be06019e5b4c48fb2f222a9e450bad234d24c6c2cce85f648c45060a11fa11c0004c142284002de0be17c0011f3406740047672253d7590e6605d800007, 0x2f83342f8005de0d80a0e100f15975a440beae0382fe15f088be0cd0be0000a20400e0d9984682c2615373e302c3356505f00001c7c213078548aa0475de17e3b45629ebac8733008e0001b0aa2871a02f8002a801c7c213, 0x6371f4d00002a401c7c21307817c1b014710811688aa4f2552343bc2c253dcb31d37c0c033c7d979114de2eb25ac2d9220c19a3f55f8152ec000900f76fac2cc5aeb5985500003602838403aef0be490552f88d0bf857c22, 0x5481b0141c2e21020071f084c1e0470be5da443915a0bac75b0b30a5d0d03301e2480558af5c4ffd380155ea8edf6c97068a9dabca40c6769ab04700001cbb1521f084c1e05f722bac758308ec050b094f29d0ee409be, 0x42f22563bed0be1496721e5de32a2bcb215e2c0598cd0be00003aaf8e890c1b04746005070b88409128b400b15e31459aa20be0001b0147108100395208e90d57ab0322bce3a30f2c26240f20630b1161c055240bbd80047, 0x19a3f00819100061564bff0165d80003608e8c00a0e1710810038705f103c058af7422ac9498b19a2c0a90000be11d678075a60f24447642620c8388a98e3e00004759e01c1b243308abd5847420e62569cc71eca701c522, 0x1c2e21021244bf1d9c8a41322af5beb7830a6fa6e99f46efb57a85402a4396480b2310fc2a00000e3e23a2130be0d823a30028385c42045de549711244bf2c55c0a08ac9042aa442ec645bc1293a62bd3834a7cc54800241, 0x3a4e440a9a037cbd663cdd46e6ae5baca0001c109acf408df5bc1741566f964cdd01654e1fbed2300557aa378ed2dd689ab33cea663ccd11cac8d0214368b28004af6301912f9a0000548038f88e884c2f83608e8c167814, 0x1c2e210200708e8c02f8f88e884ca90540e0b28c58306fade1879741568556480b28254de9bed2300640ab135ea2791bba98ecb44238000a81c0a90071f11d10985f06c11d182cf028385c42ca19a646060109eaaf47ea65, 0x29150c380141c2e21021be8fb54631952a8cb90ed2917010381c196146a76912fd1ac3d17185133ac2c28800a603d1900f400009d1934b434d1cbd152000f9cd5ce01f00000388a3411d02f8007cf381192c50a80001b014, 0x6c05070a044271c1e796115f088903bc64c6242a9461ac0002398e00e90d2087006c05070ad38e884e381a01f131d6796f0a2bdcb08af7790889005100001d2184731cb4e3a1a04823e26396f96f1c27a95a1bc0c0c5836, 0x2900009010e8ac3e00007028a585d09201566307a00000e90c28c76536b3e440474833d4c715a1bc0c0c587006c05070b8840835a3a1896e851855ac90aa02ca096b64cfb4e01187a63580004700e90d20cf531c5681818b, 0x5a6739ba4768c6a6d9f2620aa8a4e9c8207a9d5a4ccfa105010d0d600001d2185191011d20cf531c5681818b0e00d80a0e1408b3c6b4631e8989098df5a03e1de3a165e6c0059412d65b1e99480a20002abed94408c1eb16, 0xbc9e42880059e05102120778585e781c8c64463ab4907a070002fb14acf9e781c038000c4ad3360dd16846367c1541eb4933efb55e1b95cc1bc7a0002e801d2184731c17e63a419ea5686f0303160d80a3884091d25a989, 0x7590880596f00001d20a430a811cc705f98eb3c38036028385020515debe20780b15ee84c60ab0a200003a414861502398e0bf31d67cf52b43781818b0e00d80a0e1710810289741ac84e380df1e8072343cc5d643985ad0, 0x7dab280004700e90d20cf531c5681818b06c05070b8840802c57bac8e07023a4b579e5015a46396c98914a9d000144a580748290c2a04731c17e63acf9ea568c58700288101b16f156f8df30af2de0001b0141c31a0d81c0, 0x7da968b82147a45000004700e90d20cf531c5686f03006c05070b88408b2a382e38e8584c4a626e918d6500008e01d21a419ea638ad0303160d80a3884091c0e047496af3ca02b48c72d9312295c6001d63265d6dd8dc919, 0x53a144a5acf9ea5686f0303161c01b0141c2ef0c4ad39111d94d940758c98b58557da518dcc637a69890994000001d21ad39109042a04731c17e6385125852cb79205deb294ecf53171c0e007f2812d5e9af55688ee844df, 0x40801cc5a414860c0c74f51bc5682a05f98eb3c2894b2805d17c0d64271c06f8f4038bf9f30af03800003a414861502398e0bf31e7a95a06c0507096f240bbca01452c2eb17194000001d20a430a811cc705f98e5bc902ef, 0x8a28213c4881ac0017c1740381c023836028e2102007786eed57a131be480144f78701502faeb21d31d85ad00bc9e46b0000381c0238078e14623a1079e66127b1893805682fc3898e481678e70a20003804706c05070b88, 0x280000903bc313115bb0554de3d00014b2585d03395a9e91ce5d8fc378445bb26f406fb64383407ac58738000381c02383602838403810460358b0af38c4abd098df25a0a21dcf75213d4888671bc6e63acb67da96d0b469, 0x8766f8a04051daa403395a8e72ecde1118889bd01bed90e08c1eabc53a000058ed9ee644b7b0b60406424a1f5200002aaeb3bc5bc0001437c11c6f807426be0ba01c0e00d9c420425852c73cf71f83d088a15616155759de, 0x32285e449de09207a37b029240f53ab0a9ced2d4e8002403597c1740381c023836028385c420400eabd098df53ab3d182bd80add22229037c56a6ecbc46e80cdb29d00011c6f8074264806b2f82e807038036028385c4204, 0x4ead2684203442b28000d65f05d00e07008e0d80a0e140801d4ec627c68c15e8c5322b327aa132b53d94e8001acbe0ba01c06c05070b8840801c9029d8e92d483af331273967a306e931e029be5501907b0ed0173367b522, 0x38a7457c0546052c961611acbe0ba0707108127b8fc7cc5bc7a30b7b81087a00006c0507081c53a2be02a302964b0b08d65f05d03804771081003c7496a41cc4b746ec6fa5d15a9ed2f87e0427ccc2c7a05503d1be4903d, 0x2400d91814b1c26fa5d911778b4d6819f7da0d1a9b1607a50000474974624df4421e8000ba01c0e011c1b0141c201c6b29d2c22be0294b460b29098df1e856a7a0fc7cc480a03bc8846246b00008eb286f8074260d80a0e1, 0x740a74238df9ee3f003aaf06c05070c0c4602c1c4204312badde16179e4450acbf8eb2d98594f4b71d9f7324594000288d60381c1ff1207400d80a0e18188c023a0400eac03395a9ea3f07a0df281109111892c2ef14e800, 0x8188c05838853ab2a3a2f397c624b084288ac002aa9d000a7438051038359ff12006c05070c0c4602c023b8800eabc6faca8851142aad19111d971b0042a67df6cf10685b193aca000444a7cbf5c6000288d60381c1ff120, 0x38144580d6818ff918120740a750981e8df1d25a9075e662569aca5605682fc765692ea63cb637ca6ccf9467da1541a353038000b0807426e801b38897c1098005557e054eda6c974b28000700a20706b3fe2400d80a0e1, 0xa1139c271d168e0f4bd30a1ac00003a138e862483cb503c0709204706c05070b88408ac02fc764bf31d20d1859ea6d7996115ef0e02c6f2b4ad1684ba96c328df19f6e8fb4c2974068519a98550a20002383602838403870, 0x4261467b51897c63883cb58e80780e0144080d97996115e109e1c6f1f83599f1d130a3580000703c84c28cbe08e639798420288127b1617863f00e47496a41e8c03615f1bc6b33e2e8ff8902ef594744002e20ab2c865275, 0x4fab24ef0b30011c28c4f61ac0000e2e208e0d80a0e140801d0981e8e92d48385131d3da8c0d659e8c26381080a6454e0f68de3b4058af07148859a7d240bbe594895929d424d089ce408271f907afb98517a0a200023807, 0x163b4b7be35de9bd48302296125dc99100011cc70510384901b0141c2e210200759e8c0084050162cd578df4beb41111911f0b25f1a905de2cc0004731c1440e2e206c050708078e841e7b18998e6454e0f61660e291120, 0x5a03e21dc765c722171036028e22313bc5de626228556008557a19f51d3c4e880000e11cc72f355e070920511beb407c03602897c140fc8771d9718e17108100599130a5d2313bc628bbcc4c450aac9d80019092ee4c8800, 0x97cf0cc48fc084f4cc898588b0e02a9205dec00c88007a85bde626f3220002398e0a207092036028385c420400e2cd79c3b55e37e3b25f5c60a07e19180a4b0a5bd33a261415be34de2cc0000708e63979aaf038490288df, 0x1f83e1e99d130a0adf326f5def71800421660000399155e0709205108e37d680f806c3580a0e131c2cc57c0546058571388778624654450aac00212f43a20001b0471ac0507098e1662be02a302964b0b08517108123a4f6, 0x2838520c05296144140fc7ccbbc903d3258584ad124910e210226f324f51f698933e54d6747434b2586f9041b72ec8e3672a21f8c88000a20709204706c05070b8840801cc70d616658457c0525852cc8aaf1be97d68028, 0x2b5460338e12c22be02a30322614ba0f47fc37c90140779108c48f40000d82381c00e2cd5825fa3005070a4115f0151814b0a20a07e15a0cee21f32ef3220ad758f488437cdf0e72806440003615e11c0e007166ac12fd18, 0x1e8645f1aef248569111be97437e5d99f7db46033b8825839cc914005639c0004716607003ab04be0d8288144820a0ad2041e8888df4ba1be3f28c0671c2614ba40c7fc500c880003801c59ab04be0d823851028904140fc, 0xcf1d92fa41a300a0ad0fc1e8888df4ba96837d684bb1f0444cfbed322f8c73c0536c3b51b9401e2626220234deaf01e8140003b57782b336cf88125b08a06d850d12f45000001c00e2cd5825f06c11c288144820a07e204, 0x24c0d90228f7461440001415c49803836240bbc0e18b19a11ca2b63266070000ae24cd948292c74e11c002ef0282b89303603832d3237d2ba070002ef2402b89337f6ca5040e00000e0d80a2047103842381c24814459ab0, 0x61703109ab542a06c553ed656b8037a1f0360009610500e334c581424c465f6918402054774dd5eae522e85f8ed2de639ab1ce0000581c00e61157ab08e841cc4cc779aa707b119071489f6a1758f2245980000e334c5814, 0x84a1c0ed4a41e80000a0ae24c0d8c580719a4cdb18e2746b3c5981b6e862575c7461684c16b969bb1f62e8e75ea0540d8003fe43473800028498c580719a389d1acf1664b08280b15c0d899b6303839de69895d6af487474, 0x19a4cdb18e203806dba3cd232fb48c0151dce5033b048c63d15805f98ee4483a13036001689439443d00001b0160505712606c62c038cd266d8c0e1895d643a3a30b56b21e4baa74d03d15e9bc6911f42d81b0004b082c0c, 0x31601c669336c63880e3c3746abc70940312bad85b0d690178210580b73757f47d15439d7019f02afb5ca19232200003a1355e0509318b19a388573767229948c8f40cefb4b606f6445000012c20a02c0a0ae24c0d8c5807, 0xa20505712606c62c038cd266d8c7101b322b3c599b62811d083ad398f2223b05f10606c0001424c62c038cd1c4645678b30a22b81b1336c662575abd8e8c2c16c7d9ba39c0aaf546f1d96e12436c0002881b0282b893036, 0x5fc67c551910001440a0ae24c0d8c580719a4cdb1acf460500c4aeb57b1d185aaf05b1f66e8e702abd51bc765b8490a000031606c0a12600e335d39050a20d8998e215cdd1bb1c5388f21f6aaf42680d32a150cec10a0000, 0x9049d6844cf6963c583b212cc500000e910486878800154b4d7f05100001c6698b0282b8930362661440d940786e8d57a131c2e9cc8b914ca2a969a790ce3c5820420360009601c0282b8c4aeb616649a405e7da16c214dd]
private def sub_c_0_5 : List Nat := [0x60ee209c35a5c4734e52660002b8930f12ccc1ce880026a998db00029e574a28275a5420a6a7502a84585855057226592bf5124e0e73ed74c14854bc8322000ff94d29a0000a0ae24c01e3b39129e84c0f47496a41c75855, 0x520e20df30b8fe138d500026d081480002127c0f80002c2574940ff8d6fc4ca1aa0706a80011f098650ca00000e334c581424c74683a661622084e40274c7acdf0158fe4e5330003fe4e49c80000e334c581415c4981b31c, 0x3d66f80ac7f2724e4000ea4ea584aebcb222854bd1ce3262ddf88466800ac2735b8fe9980001b00e3340e1610a2575e5911280d38a7aaf96b1d15818442a050c594508e4981b4b6988a84db4c54cc0c9a5d07354e98e71f0, 0x17cfccd60002687d4d50000aa0ae2299300006c038cd0385842895d796444a034e29eabc83cb58e8ac10a814316514238ae24c0d8d52c31d5315519ac272c7d83b88250d68bd1937e22dc9c8002c2575e5831696999d3412, 0x3806cb085102801c6698b28a11cae9261c40d9e591142a50157ab069d1d25a90729e6449c81e326c2c65b886ecc3411bed0a4091e43404eb2da622a136c9f931a4e06693c1c5225ea650d51ac3d605819800a60d7cf5800, 0x74e4144a9612ba3880e0ae272f2dbb11138a854a03c85a22a93ca1388a53c33b1d2720001b09559e5740a0ae00e62575c7461684c16cdd222539cb13900006cb081c0282b80385106662575c745fcabc3847614453819800, 0x1c40701b2cf51e8c04a8b398e239d3bc81eca70bd0e138a0e2913cd42e2be44bb458e7e4ecbed4960cc0001424c62c038cd1c40d80d9450668c1d390527261157be08e8714c4b76036000c581b28a0509300719a0d819a30, 0xe0d6e3faee9131140f3080921bde6bed43c4e4002e2964bb8c88001c27b604c1244a2a413939000050933c328b1d03bcb506ce9de40e13db0260907044a281691101660000d80755f1d25a8c231241d58184028498c58cd, 0x2584450a94596a3083b8ca5a6388570363221c1feb5b7111fd692ee88a0798431c0921bc273cd7dad00120b300062c038cd036abc19b4e028499e194f0391d0c495d2c2f2c5992c28a1dc652d396aac0710ae06c4e5d6191, 0x5e885d67cc7272000668fc64c2cc0001b00e334c581c0284981b2af8e862465077066f0ca295d2c2f2c88a158ea2cdd03ac056385a03500860cc00007560abc9ccf03163340d83369c050933c329e0723a1892ba585e58b3, 0x9ba650000331551d83825f5c40ac0d80719a0509313919435e3a4b17542cca794e0cf2e25f8e64e8bb50ba7d9fe4e4000331551d83825f5c40ac0d80719a62c0a126964645683aa166574a794e03c19c21cb897cd00732ed, 0x1ae000038365f09103bc7457084e3423060d110ca00006606c038cd3160700a1260e02a815ae21411d89ca440ef1d258ab83a8bd44a45d5a0650ae96129ef2d7691042e9f6924d253c4e40000719a62c0a126746cc16782d, 0x19a0d87098b2720700d994812b3c19ad39111d8d521320e20e6385f35800019ad08ec0d8038cd1c262c9c81c03665204a3051eb3c4001415c49a221c47da67e6e82d322154c9c820ce53d821aa000d41a00433220006b991, 0x6c01c668e13164e40e01b3290251801424ce80199aa28632a444768e884e221c538927d77481942a38d500006c01c668e13164e40e01b329025181050282b8931ac8e884e221aa25471568c67943114248676106a800007, 0x8e884c0a12619a62c1b0e12720700d99474043975c09460a3d678331c52223b2d03586d97747d05a645a819f0ce10df6b2b43e1bcd6000902a3a514a159c6d8002d000e714e21a593ecf5f69045dd2b0cfc81525374d6000, 0x36cb396e0153b839e4f9b600001cd51898e884d7583619a384c593903806cca4094604141981424c3885739b38a710d2c679dc410249ae644d0c311f5000b4403c744264140a0ae7da3d0e21dc736b70db1eb00001cd5189, 0x57e054ed8e78fa6a80003303601c6698b0380505712606c41470939328e8204acf1ae6a8c490e8e884cd62d13d66da509c559ce6cca00031601c6683303806c1b0e12726500a126741025678d7354624871ac3d6b463a1f5, 0xaa050930e206c35d770705f11f606230812bf9021be15e6b021b450b6d00cfbed6ae0d0d60009106b1a9816068b2df6ace3580029835535800003c744260505712606d2c6408705f1031d0230812bf9c4161084c1033c45, 0xe3347101c8e884cd50555a3221681ac36cbe122078140bd4f5ba7476fb41a32d65610cd60000165ade6bed2307ac0001424c01dd03ac64c1c0b596c0ce10c503ed6ae4601a21f36c0001981c31601c6681b3286a968ad0, 0xee0509300719a388ca0335a7220db07006d031184093eae21023a05a02b9274dd8fd28d7748249c0000a00703c19c21c42326d010aa4e0000509300737cd6e21161426f0cfa80014035cf5bac36c000ca0330360509318b, 0x6c7d5183a78187ad7c0a03ea0000a12606cbfa341611aebb9d1af88fa7d4fa8003280cc0d81424c62c038cd1c40701b1ac312b4c3bc888ecb40db0708188c12714e33ef0e4ba134d0a5a2147140e6b00001c3166b0c481b, 0xb67826ea07815439b7ad63ba9380d800a60d65270000280d93429684b298ed2070000cc0e18b00e3340d994358328d52d1910050930e23ea1c04a2e236cbd4ea1f50000cc0e18b00e3340d994358328d52d1910050930e2, 0xe12c5714c79a8b61100e63f8fa0a3a272720015029c42f488198000380509300706c62c6681b066650d60ca8e86a9098555a32223b1f5488439d03ac64c1c09c894016514b596c0ceb88502f5660fb67891843e8c17a29b, 0xe6263a2af1551d94d870962b897581b35918d9815d67c19e5c0e64e86a8d600000e6263a2af1551d94dacf0e12c5711943547e112a748986b000007426abc0a0aea11329f7ac3354000c4870962b61100e689865000189, 0x9620cc554765c4bac0a0ae272a6cd62e09703993a1aa3ba0003818957028003c7455e97d20ae23782aa3b4b1426bad67a9b3587761385f3c06527f9f844a9d2261ac0001c1711893f8fa0a3d263c0000df463220c94ee800, 0x7d051e6a9fc5daa78a75234e0e8cf081540e6b00003b83081c000075d6050570aa5c06263a2af0e097d20c765c67f1981fc000050570071540ad680eb5c04380f2653f80000a0ae06c811c437d3ea000039898e8abc3825f, 0x220cc0fe00000e6263a2af0e097d20a1340f09cca05f98e9380001415c0d9478956f081c002eb31253c2db303f8000039898e8abc3825f9620cd208aa8ecb8909aeb0360505712659ea6cd61f5618b81a2cb85e83993a4ff, 0x49e00003a1355e050571fc98ea8032217a44938000e67ce774fe000a0e8ca832cd3ba000039898e884d57aeb0360505707015497e58a41066774d64c75b08807344e5c02815c1fc358000039898e8abc554765d67f12701a, 0x282b8930365b0f9c2a0273ba905a5ac548d2de4a14f1d239cb247d0b6ce04132a408e20df3784cc000039898e884d57aeb0282b968a4e4be93d208335c131d6c0e67bf138ee8d34c6000039898e8abc0a1264beae120a46, 0x1e095d579a0912b1ccccfb464ade770276965cc38cc30380d8bd18f0c0e98f12700849b97f28f4e00018f35d7109c00005b0d81b00007131239cb6c7d0b65350c2180007fcb696d000b64b696d00062640cb100f1d109aaf, 0x9dc1b0183073a23a4411e22dacb83600031206cd626396299a638643333ed1902700f1d1505220701c640a130282b89324643095c7806c8fa9c0fc37a0d8000c481b35898e58a6698e1901c0078e8a829148102849923218, 0x15c4981b2fe8d0585c69386d43a40006c31206cd62639620700a0ae06c1c4702df6febf89138d6fa300005571801c4001890366b131cb14cd31c3203800f1d1579a0912a82912c70e26666181415c49813cfb4645cd5bb4b, 0xd8000039898e884d57aeb0282b88613824897e58a4f4824f17044e180000571266d44307fb7a0d8000d60073131d15781b0380505712606c98e58c814cd31d504c30d830074a8f12a2387fb6a2c253d374b70c018000014, 0x1cc2b8933ed59c5ae4fa7421b421b28e31c600283d061d43c00001b358180c4836038b3e342fe2c2e34360078e8abd7581415c904184e061928d190c4902300002cf00e6263a2130282b89306c102270603c27480c10207d, 0x1c72054d85e96ee58df10d2cc3000001424cf0818b38104798868000366b03018906c07167c685fc585c686c1e03012b8e78fa01e3a21355ebac0a0ae5a2312444765c0df471a9b84e4890091777238c001ff1c638c000c4, 0xe1115dd93c1800000a12600e90d57bc30d80000d81c0282b89300706c6263a2af4266b0302cf5fd1a0b0b8d0d8301b510c2e7250300000366b03018906c07167c685fc585c686c04e01e3a21355e050572571cf1f4600f0, 0x9111d841a136ea38de12255fc2003b88300009c0a0ae24c01d208309c0c1d1934b1c6000360270282b8930078e820de1867482c1e7034b46420c0017304e1800d81415c49803a60482f0d09b759280808a91664228283867, 0x29e38c868ca7225000f1c060ecfa4804e22e0000d81c00ebfa40870056b899f2740cf2e0868008ec53cb095d796445684820aa3019f0431c6000ae961680f2d0a8c000009c3001b0380505712600e0d8360c06d4e21c6851, 0xe45d21aaf5611d0b30ca0ef1d4b681e08664c6011700006c0e01415c0d987b3e7102001596d0001800d81415c498038366fadd46581e6fec1d8433e1c41a0271c090a5980001c0c0584aebcb2221440d81415c49803c76, 0x39d008c783162438c0001c0c0584aebcb22206c0a0071941de3a8e32da90d5801e08664c600c00005cd678270c006c0e01415c01c1b47455e84e5bb75928a6c8a916902282838702791a0b3000038180b095d796444a2814, 0x2228566e91022e2817c16d03c19cef2d149c3023a117000070301612baf2c88cdd22006c0a0ae00edf5baa11426d3a5f1070bf31c8b80004e1800d81c0282b803acf106574b0bcb0a318c8b9282cc300fab7542607a5a96d, 0x15c49a22019406fb4e211881ec20768e300009c0d81415c498038361c645c41a8f12ab7db53842e64005016698e41d57a4e2da84c418000c006c0a0ae00f250ef0200cec84b68000c86667d9660001800d81c00e574b0bcb, 0x1188933a3786705bab912f05e43a1ac000dd4ef0c42da00003ab00be4000007022e09c41a571e0591a5860036050930072cd31c838e655e84cef4e00ce9059a8e388481c7180015cdd47192c296f59898191c60010a870, 0x2fc000418f004e1800d81415c4980383622e38d712749632c8652df3eadd43617e4be9047180022e09c41a571e0591a58600360700a0ae24c01c1b0701c6b16639002da84c0f47496aba65f4f666a308212415be7d4d60e3, 0x6ea5b462067358cd63185e9026206507096420c000070282b80d8601063c0bf16d0cedd471acf038574b0bd40a318d9f0c0056bf8d60001c6b3c418f04ae09c3001c02849803a1303d2d4789c09e72e920bc32ba584883cb, 0x5da9f69229e98625e7fa745ae655618e30001800d8367a8489eb20440e20c0a0ae24c089b50cb62607cbd0d374807c0037a62407c0f8001fede989116044082840220001800d81415c4980383604e20d2b8f06965907197e, 0x24c01c1b3d440e8109106c7ac07c588e010227038b13804e909225f046e3520bed60910a2499f08438c8b48199e3100f8005a606d0386c0282b830375194b401b3d4244f58930070e00ad714b24bed0520823786fb41999f, 0x626064bf00042a0681b2300282b893007282c21de8192fcac1a721f0b05f80001424c3881b095460a3d67c7633e8ddf6af50de87c2f9ea9a92e8a39b84b02de0313066c7929117e00090521a5f1c60000a0ae0c006dba883, 0x7acfb4a59221c41bd0f85f98f350a39b832ae212c0b780c4c05ecc38808705e80017a4d0e30bd00131c1b40282ae34983369874884bbe832a0000381415c1800db751061c4718d7248b884e0811c02c41b28f12ac3cbf3d6, 0xd80a0ae24cda84ab887484ecbd1c36f44c00001f0282b83001b6ea20c930071c0270388e32fc2f5e13081d02f40001415c1800db751061c46b9245c4270408b103e498038360d897d20bc37760ad97c630348540c99f, 0x78601d710d74beeec198315e8a6e63a201ccf0a27128438108a483100035c6ab300620000a0ae0c006dba8830384980383603e2f41136a60ee204ab8d2600c4190d36f46de6501a28e35c71b2f7760ac0f8000e0be1fe947, 0x17a2809836a7842701880000e19c180830c006c0a0ae1fee10b69b422b3295c9300002b8930700e2eedb513817a0000d80703e19cb78603bc0c00a0ae6ea20c0e12606c0c4380715f0eec401386d40c4002d10d91d80a126, 0xc001c0f8673bcb441801415cdd4930a0260da8b6cb83685fa5acca55f2223b19f51cfb50fa14260000038c21d48723a34f98e97c1997e000f9c3888e6da3fca480000e07c1801415c1800db751064981b031408e21ea1be, 0x59f18c288c08e80c5578700571d8504b167c53c88067970434731aa03e0004181c06d1a15c0e90e20c40001415c1800db7510601c1b01f0ce5bc18acf51e255039491ae4c0169be1aacc00f800062b3e6e83612a8c14781b, 0x1c63a56fb0c786154ae96122f2c9bebcb8c69d465d086fe138d8b471d2000038e303e84e3a01e0c00700a0ae24c328500d796415504cba062989e182d1d2000ae961220f2c188000c006c0e01415c01dba81f2ba5848bbd4, 0x38574b0bcb22232120a439ea500e00c80000505701b06c575be8cb6fe52c0381f03c84c0e0602c2f2c8bc631905163a2d324c389e41c00a46ea5d3ed7268046400000e07d0990796b1d00f0830c006c0e01415c4981b2e2, 0x1841dc7487020e20c3001c15c0d920a439eb3d8e005f98eb3e3185e86e621c68556d4c989c05f0003a43800703e84c8381e0c006c0a0ae24c0d96fb0c0aa321313c30d89067b05f98f18c2f1460360000381f4271d169860, 0x75833587b840ce6725f2d253617c000ab1ae07c001052589480e00000e0703001f4271d16981b0be574b0917180f2e3181b00006c7480703e84c4181424c0d82fbc359ea3c4a9490be0000a12600e07c0f2134c52d63a01b, 0x1102ae1bb5b452b8871c639741b40a860280ac1a72bf5361545a85f000b4cc481415c01c669c061ee4433b4e326a6c5a860000b3e3a18996a584ae9450365d0c281415c498038365de328614377fad6c88c637103863f01f, 0x6c625234683160c04ab7b40ec3d840190c00000d9450385840a0ae24c01e3a4b520e6256985f98e4025f4f629ea70cccc558734114911110a15b2aef0be0023a2d331206ca281c2c2574ba1850282b89300759e17db2920, 0x9a4a782880003607d779612ba514ba1850282b89300706c20c88a159bad6d1809577a62c1830f1800000d81f5de01c2fa132c2514c281424c0da1ba3040eef4c588300006cba18528a07d8a2ef00e17d0981c2ba05057126, 0x854df31a0c00026ea9b9709d0731aa0be0000d81415c4980394503817d57a130a2d94558f78ece44a71895d62882880000e17d579610365d0c28365de07c30083180445678518d0d6e3b0ca8fc53e3aaed90485d3ed24, 0x55e97e3b0eb5a010c2f99f46f25d7f26852ca9c57ca62628f1529967aa17c0001b1ee01d57c7691084c55ae20da0557a8e31105d0c281415c0d82f860106c69020e16f03345140c0be0011dbed6ae0d0510000b60b57a083, 0x2e86140a0ae24cb80602af69c30a22abf03c701824ba0b63000005100e6115786c8e841d67cc71ec85d4e5221840002f81b1ee050570077223ac0f0c000006c55ae20da0557a8f72406140a0ae00e0d8c4aeb21d1d258ae0, 0xa206c0a0ae24c01c440ab1eeb887186d02abd42f8c00ab2c6590c28ece4509cb520ef0d3aacf46f3402f8000aa1440d97430a0505712600eabd5834e326afc0f1c06092e82d8c200017c0d8ab5c41b40a8071c63dc44051, 0x19a5d88297d18481dbdb0625471169bbd7da0c18221548667c6100003617c0f851028498ba3aa30ae7c03a1303c71ce002d9743080005f5de06cba18506ce20400c00001440d97430a0505712606c17db1b8812ae7c2f800, 0x1da41607cb12840500003600e050930ae036614ba0510bebbc0f8c01848107097625852d1806c8d0eed6998b4820c2444f5608c4c1a3ed33e5ad0abac6f07000380018006c2f81f5de144ba1850282b89300706ce7dd5230, 0x4e088224273bc179168d59cc184110002583b482c0f140380490271e0f08b206c00001cd1a0a6f05754d39641eda9ca91543809c1102f9f13895705f00001dc10cb8f4144000e01e00d8000cd26457cbcaae9f006c0012c, 0xa268c02a9a414a1411161380da91f0ff046e11e692206c000b1a19036051168362583b482c0f14017c1102200001d779631da4149625243206cd1805414de0913e62ba8114d39659f03c6b8a077a1b107b6a72a4550e2d8, 0xe416c3600000e0d8b18145a24b07690581e8640d9a3044a68e01c18ed3e03a4861de17e5355b5550281100000aa44f2a822a21f82f80000e8640d9632583b482c0f1400511683641e35d688554a4bbcc48ca0eec9c4bd06, 0x56a86c3a00000e4b00590581e35c500145a2155778362825143d0cb198144360ca64b21a4b2445f27ac288002e861476a4c06c000039631da4149601481e155710d706c0883d0cb1981442e86c78025192af53a80880002a, 0x6d12e0ce1f8084e11e80b10f80023bc910846261b8c800001c111410164b082c0f140bbc0a2d128a145b5a9a8ec1d2430ef7da460490551aebe9d532503617911a2d97011061000776930c5a6718000177974488f3449000, 0x920a2df2aee90c16cc498820e000038f703f1d875be50aabac2d94620000003cbc7ca3a4000077761ea79d18608990dfa041901f02dcb8278da9e10c4138df4138ab4e8b883e00000eb442a9bf0f4811f2cb48e6bb93a07c, 0xe0783d2133813ce8c3044823343e2b01d24042d82a0f800003bbb0f4c11321bf408401be8d720eb45699438cb2385e9010b63a48080000e09cdf87a311208739f853295d23cb76d4404808001204dc8090100001e44476, 0xe0b881598537e1e9021bc6e835c3bafa2220000381e4266fc3d20419a70279d184c8c103e07030a2a815ae26fa35d7d189194f2e590420542bc8090d0ac3a65a2b04e92e03e0007db3b50f2ce8ae4340033168250480800, 0x98f3fd4d117222000038705c40ac88b2637e1e8c2a041aedd0738155ea6264310e1c62a8393e51c31d95835322afb648a8a9ba178f01179844c0001f84e8b5e264b898c5b9c19170000d037c89728054ea20064c45400007, 0x5ea6fd68c8893090d582ac55503082035260f966e85e97045c9e0277842a48b8002381688f130000479ac11e00001cdf87a4081c0c282b5c4445930d76e8624870e790c0557a9309172c4ec05b6a6780ca056070fb54e28a, 0xf45021b84207e519ffad1400bb81a0156d0fb57a9df476508a000026d098a100000e1f00f326426444c48e790c0548b8560681bdf2c0c75290d68c762800000390e7daa296711790416c2f4dd22e0000390e8eafb473815, 0x5f52188714e32a0000394e2fc159f6a8a59d20a502d129c00003be58fd1fd453ed1e81bcbf00000e16c2c3e58fd1fd450f429c0000386c1c2079099bf0f4810a0174378dd17c0771aebe8a000000e1f00f32624084c889bf, 0x55b398d500000e84c0f07c2226fc3d204280654d52fa64c1dcba37428000003ae20d8384df87a40848055bcb6e81081faf828d089ffad12960d1e6bed92a0910f49f194bc4d53e58fe6a80006c1c2470984254d06a800189, 0x37e1e8a00555d65182105886f2264ca641ba49c1a02388e16000489932fb4072a647d3b5582ce9dc49c003ed9132640790455ab5a85ace943429699277605d65ccb201c038001aaa7e0380700057cb0a835454e6ac6452a9, 0x21c4b24346591c3be4bc874d0fa6331ae32c03c2c0005f035ca000000e6fc3d2040aabaca305b084179f2c379ba48177a64776dd1b40dd60690c7185496e678472f016249c0000150c61d9e2996d0374000074260783e111, 0x1c22be111b800001c3d30415c6fd0232f2406a8d64657fc6243b9746e86d0000070f4810381851aec2cd600031638d9f0ab3540000387c03c84cdf87a408444360e10b0cb40594124ed4cba341316eec901406e8c34c49bc, 0x9a134002e809afe42680078912c8d91b0008f4e3c4b39c00052a0d38e000039df516f14e300000e6fc3d368910a2ce180000e6fc3d2d3550da263a9a37c000039bf0f481090437370dd0ba0ab7fc38cdc00024035ca053f, 0x3680ac572eb370eed21a419ea2682c8e11c6150c718b0aa6fd0217475802e112ef37d218e19c696e678a93474b43a026a7858624c0b3c52d65b25104d0002f9fa89300090d20cf51c61528403204073a8111b46c0e12e893, 0x8437cd01bc98ea6a3b4b751a9e2844df96c73020b0a4340c81044c0f8000a09537a6fb48c05800001cdf87a40884c0f07c0b0c10571b4056bacdc3bb48238c2c8e109add177af886f0885784d00001c0f07a0b0c110987c, 0x8ac5493c04f9c0d1cb812700001cdfa04a1137d0a1707b65480021e47721a442d323600003a410b2810269bf3161e9bc0ae79e2bd21cf5134384c70e30601f1ea174758504a9bd37da6e43e00000f3d42a1895d6cbd7d326, 0x37e62dbc07c494bd63824315c9067a89a0b2f3c578581c238c380302e8c5164bd3236fb4938345d6a309380000e9042ca0409a6fcc587a6f02b9e78af7a69297a89b8e090e7a89a0b038c38054060fb643834518c589383d, 0x9a6fc3d204316905218301c6de02ccf50e02b87089a79e2bc2c07c2402acd83e67a852d7590e1cf19cd514e65b1c1251a95ea6e84dc8851a1f0000074081e8269bf316de01807c8e049dea1895d6be83e00000e8103d04d, 0x9a6fc3d2046f0548c2c427766e8559844be5480000709a6fc3e2040f4de05743b7a8549dd8703746112f9520014601407937400003a0437ef50c487a6f02b89010e24e0a0579842f897d1c0708ca5480053f25649c00007, 0x1c2b885740c0dab800aaf537cabe431c3476739f6b5322a6f8000a247610e439ce00001c964983aeab1a21af068a29761048ea290460f2555002948ba3860009a08c118000260a4148000570eb910b405104337c0000387c, 0x20843c73b9602af946a2f50b51d41a91e54e0d40007c2a43343c8e121cbaca711722e000872eb312500de30d93e538e8800258bac1a1926a6910e180000e1f0a90cd1c4134df9852e9109dd92d312bac3c8ab21c3dc0fbfe, 0xe2b83e15219a1e47090e5d6624901be1c41e982035818e9ca01bc01719ca730d1df21e4ba687d31988b835000658cb80f22e0000387a6081f0a90cd0f2384872eb3126f87104d37e4b0e1bed3a2d4c8bc8634b25a4faaf, 0x15c0d433b4532d030f12f557e73968c88930abd5634490ca2a3a843554d02951300bd3741a800312054ed8e732e7880000737e1e9f2c7f72cb4557c9132e00003aeb3126fc3d2042806f18585b7cb1fdcb2d155f244cb000, 0xbcf949ccdd72c29551d0932c2dc1a8004484da2e196000004528a5000294ff0a50006112f93000001c3e15219a1e470aeb2406f87107a4080d53dbfe020c2c961d13240d4000070f8548668791c24397598937c134dfa04, 0x37e8103d3745def2c7106c08438457c2d84ed15e6ab064c6e6441d47da7ad7aba74766b00000737c1f0269bf0f48101ac426e81c06b83500001ca90cd0f8134df87a312bac3c8350e02a8d62e21af2c4980285c109c41842, 0xc6cacfa80000e6fd0207a6e8bbde582b0e038a3d4756803845784379a0421107790c879f68630687980002b1546143849768818e5334335a18c0000737e1e9023745de0ac552cc8ecf954c9db5ea2516834008679000007, 0x1283297acb190c76cea1d80e46d9d60af8ae4648c3ed358000039bf4081e9ba2ef7960ac711e653205c708af79a7d4ff48740610cf30007dacac11a030008788cc867581dcff00000ebbc158e20210883bc86514fb643834, 0x35ebb1f49a21782ee949b600060c9a8bb17600003be52305a8db21f04eb48740a978e6d8001452bc895e11b60007fcb516a00001c3e0357761c0982e20562a8df15219a388269bf0f4811ba2ef140f2cd632f68a791579e6, 0xe02a815ae22606b0c48793786e8708b3758991b186768a02c5042236c16cedaf51287906a2af90ca29f6c87688a2421c987282881a8008ead00219e400001c058702602a8668e237e1e9f2b9655f218db3ed59c3be4c2ac, 0x15cdac90bbb316cdc9624c81e5d1220a079a460d600000ea6802941016fb57787030a2a9710a08ec461573cd3126f2458a29492994aad4814484001da345094510001c24843904d00001cdf87a4081343e15219a6f81abbb, 0x64c058222cb6723bc5126794956cd7ad45d8fa6948bc28400003aef06a6fc3d3ed09adc1359ac0165045701f1ae501b587081e9314d2673162f413a457845ccaf2575824310a3cd3580000383504afb57787a6e09ac05941, 0xe09cdf87a1ce304fc36a5825cc6080000e0d43d0ae6d6a68a080b5de6fc0f8d7280f343840f49899cc58bd04e915e11732bc4312bac12bc000038350f49ac5736b534015b800b2325ad559411801c0c28aa0571da4c142, 0x25802c82c0f1ae280a0c861defb412918124300610c124206d2c87400001cd62ef06a1e9b826b0165048c96b15caadb5a9a1245080f8d72bcf343823e21c9313398b17a09c60c9f92b281259ae5a2a355dbe99589a060800, 0x59e1d061095242001b5a1928a308000070361642e8fc6d64bc3d07400001c1114128a02d779052580d80a40f5a228028b6b5351d83a189194300f5b44930144001192d715c6000000ebbc110145a251428b6b5351d83a2cf, 0x2d630049488557261758a25586bc07ca45d8b5046d2911a0003993f11aca04680003662dd18350a2000111450a299cc581b242e8ca10c11c20880000706a1ea9f81700a0a82c8721aea65b598d3b71e9ddaf51285080001b, 0xa7e0340b82a0b21c8920d754a6b54c9db5d91e97a8a31743284a1317aaef805af977a8984680003662c712ef460384083a701703c920a026035c46bed230248bb0a279b29aad9898152916a08d00035c9812401638577919, 0x1404c09f90f312301e6bed2302340010f94843c0000726043ca12a55ab2988780000e4c0828ed2a268a532945a91da052af1df218a100054a768d115127e0009318b19a3880685954a6b4d13d51820000381b3163897788d, 0x9621546b822260b3ddeba7128710e292b7db219f003e51e091098d49bad00168240003008c3ed21e000712ef1da4149601481ee9d688a01aeea922092180461f68c100006cc58e25de234769052580d80a40581ee9d688c1, 0xce5ccb797300001d0533c9ba93207c642fadecaf4671951d4300432e6001792022bc001b596328a4fc0018b0360882888d18238977ae2248280980d77545d1220771252c4ea2f521e0911800d0946b5630ba7aa09000007, 0x98e141f3b1c4ae6d800007414cf26e91002abbe3221537eafd718555a2646440ca51719cdb00000ebbcdf880414ff4cd16115e07c6b973317026320cd2bf1c09336b35800003aef7fe5f59e215414f98930ae60868c1801e, 0x79b19caf1b6000bacc99f500001c0faef8c8498d628f678854df94536cf20af4395d6438f599136c0000398921d21a43c755147ac00007414cf26e91002a35c0faef37e2012646424c2b89f9ac51e85557adc36c19cd0350, 0x81ea3c5808d59e38977bcd38b19de40ca55e84c6a4dd94e0b4339e43267f800007316bbcdf8804149323212615c4fc669b67406d800007414bbcdf880499190930ae27effcbe9ac51ecf10a81f36cc100f0673ea790870ca, 0x3feabd581eb922bb90147f94e078860f018881c0036a72a4308600000ef954c82d322808000078ed221459ff00062c0d8240e0be1d001f0441469fa3081e38977bcd3fc4a8ff00000e62c0d8240e0be1d001f0441469fa30, 0x3e7f8c4a078ce71507aaf426e6dcb28b0480016890e5d6625679eb9228095839641a83c0012496e6ae6386433271d52399a4548d6ea0d00062c0d8240e0be1d001f0441469fa8f59e254a4a3036c2c046aef312bac87467, 0x24c7f838185056b885011064acbc6aba39625dcea1e45ea250ff00000ebbd0533c9ba6fc6698b740ef5231745f01dc920a095c0c557ba38ed221131fe00001cc581b044144468c15de0903853f5f02c1478954606d9d040f, 0x167f8a00cd1ae1c204d3f4603b59e21515c49903b506101557584988f284af20700001cc59bf2803346b8708134fd47a3003e8299e4dd42a4987101e0ce7d4f210ea6b114af2015dd27d0380000e8299e4dd42a6fc6698b, 0x679374df926316334711b63fc02ca2baa1248048cbed36c00003aef678854df8cd3165000f8d70e14fe048804606d947a0731232a3a9910ab2090c01e0ce64cdb0000163b457126608c20a784963b2255821800001cc59bf, 0x9306bd562aa7b14a9029fe000090058220a22356781b316bbcc4aeb4881e5d528f12a8c05781f1ae438a4ba783e09cdb1fe90c7ad079ff404a41581f49232617734494092ddb14900001d57a131a8e5a3aa023fc00003a0a, 0x5eaa50d7aac1292917612b8ea2e857aaa79cf2e952051820000394904802c1105111ab3c0d98b1c4bbc0bc7651e255180af560611d3bc850a7159e21536d375820b045c079710d587087cc9c910927517a8948ead0031ace]
private def sub_c_0_6 : List Nat := [0xe524120220a22356781b316bbcff3e55323725382d03c19cc98c136c791e58ca15f2469fae21aeea9df1d4128bd46080000e1444698b036f965386703c0b5678dc532304712ef1610e22b2e21ae355d5486922a2cea498, 0x31606c121852e807dd0024000524120220a206cc5aef1824929f8b051e2bcdb3cb0480000394904802c1105111ab3c0d98b5de30557a131a91da442cc9ba371131b605af2c57d3f8f4b886b8d5754ef6589d4128bd460800, 0x6152317477a5d80592a8727f8000075de0880f8c12e8614120e348290c1853f9ea524c99c01003503eb046f13740d19300001cdf87a408700bcb78326000ba185408cc8a48002e8615d03aa1c61f29fa301c25d860800, 0x32a43a33aee515289f686f41e00177bbb48c81d183bd0170e49511981efb45011840e00003aefa7e05c922998f4329df2af9107fd1346778002d0380000e0897798503e64ddd9fe4614fc0b92453289a3d488194abddf193, 0x485cc57929460b3d77bcb6788566ea2403c19e2216f3bc579009e45dc32a4fa2d000c3d8215d448000112071af4fd1809551eb3ca0193048bbd263ff2e65f5bc21303cc4d8202d9ba83e1c92a38af20b980000ebbcc4aeb, 0x7fe5f589993044dede6a135d6438caa0f5dd2090780000e089038d7a7e64c1228f12a8c0b98ed0162bc94a2d5d64391b33c6f084c0f3c8608c20ca849514bba51173000b3e6e82d4487911b00000e64c112071af4fd47895, 0x90a57c002673170249915f2f2aba7c13200001d57a131a88562137872c624a22cb48e00011207280bbcb98357fa35e9f88060810857a4c0486b1ff97d62683c9522d8cef20c4a1388483c0021e046fb516800048bbca024c, 0x3cd14219895d6439bd84290cc6901a8a2f200003a0a6788566eb0403c10dbd96f0c05786548649c00003ab055e52c0faef3d6f34bca0a67857a6ecbf9e13b544a4b000ac157a432bf1080f17900052d77b046263201a2ee, 0x5de669c68af2f207ca5be64984c88386701057c8380000e4ca7aa4103e57c0f345087108b78d40844398d15f00001ca581f71ac118984220e0d1689437db3b64128a20e0000381f5de52df324c26490d57ab0496938af979, 0x4990241220f296c4c1a3ed20e879bda1338002004000048bbc1120728035e9f97306aff457a4c41e52d89880609024c9a47011218e01896f71080c907000bbccd38d15e5e47481f296f992613220e0698206701093804000, 0x7da52d0533c9ba07c6b96f7cd4fd1820f93ebba2290e9241802186000001d9e1bf5a632a442c047683c0015fa7e05c2e92473f221131790006691815f00001d0f15e7da9150a44920e0017782240e5006bd3f2e60d5fe8af, 0x15e64c1214b7cc2f413a4c010079bd8677da9150a3c28931389e06041eaca5124700001c0faef21c329e6c862bc83c000074988299e4dd42a6fd09aaf296decaf2012f207c6bbe6a7e498402307fa585820300c018000007, 0xc034dbd3df4ae5b47398993e180000d331e09c698005de089038d7a7e500b98357fa2bcc9824296f980406703c930403c28931389e06049c83e490600009150a3c289c4f1594894280001120728035e9faef2e60d4403fd, 0x440203381e5de81ca00d7a7e5cc1abfd15e9304019304852df337b17a09c83a474281810b50741e778b693c6d4180001893f127d0780004481cb980803c19d779401af4fc1abfd15e9301214b6f6200c9be617a09d0a107, 0x202625048bd5605b65c2741cd4225a4e20acfb676ab32e60000385b084179f2cdd50acf0b68003fe3a67685617a00258cb219418000024044bbd039401af4fcb98357fa2bd2600803c180d63ff8845f4c4b7b8ce71404000, 0x32c00003a0737ecf192a1540e000039ac02e1b07d3256f01e90380051e255bc1ac00001c38189962ac17102b06ac9441af47ca1082f4dd272e099e2a314ae64cb0b732c000380601aeb88158aa326090112ef42607997afa, 0x67820c000701aeb88158773a8be97a8942568510a000428f50913d643c80e4384342800003b3c2bc854f23d6244850000070e035d7102b326091038773a8bd44a12b51e254d6236678824000080e035c15824044910cb207, 0x106020380601ae088982e20562a8120ca1292197aaaf0667506a47640ea69f283598ec95100e603416de144999e458cb00000e020380d75c40ac55193048089779ff55eac0cb2063bc8241aa1464a20d7a0420bcf966ea85, 0x5de1de589a592cb2c1f1d45283b411af594cfb482094344b18241a779c3cc1310a07c000853462140009a848090000038701aeb8815bd437e8559f3251aa792588943a8bd4b000040e0d5e13a364a580f385a65016800007, 0x785126679160b40000594121ef582d00000e658418080e01806b8222600ac55193049218d2c9655e0cd7c8d48ecb414d3e5528a9e63ca68154a9100e62d67742d24440c5807abd607c0f800007288f94380d7260b88158aa, 0xc05cc1f05a3121dc9614b40edec1ab252dabd033ab01144046a476032a6a63a201ccf0a24ccf22c020000070101c0300d70444c05002b15464c122ef1060f8c48770b481de43e006a0cc6a47664aa69f281a0b731d100e6, 0x60bbe7b06b8ee84cb78830b617a6e86b000cf91220410020c000073ff1da4448653531c321a05414890bc77912a382d00000e150c4ad38eca6a638641143da914f642e84cef03e00001cc9824044bbc040701540ad710d7, 0x41443c1a83b310be9fe81521c2bc7383729cc4c1b80007702c1d800056bac2aacf28c9e50510f00001e5185b1ecf959e0d441a4040005b0bd3747b00000e1e84008300001c110081c690d2085404864c1f05a5a2be29f870, 0x10000110084860c071a410a8090c983e0b41ad77870a7ebe041b0420284c1bcc726aa911e9c705a06a9303700001df2cdd41acf09a80000e0881219301038d20a4307d218180540b41ad77870a7ebe041b04202b440a2cf, 0x1c6a008044bbc920aa5f00910aa2431606cdb3fe048000038aa5a2350aeb966f053cc581b904e80a182400001c112ef04864c040e348290c18070a7ebe02a03e0b4b44358836084041b8d442b208c41ac6f04381ab32, 0x4be1ac000071a8020b095d044bbc124767ca53c1bb7831606c359600e0615710a00c0f2d1c824000174a2a4677b1091816000001c6a2ef03e35de598921c16a411fc0d6000040225de8548822414062c0d9b60e0be1ff037, 0x37e8290acdd220054500705f051d183bd03e5cd6894357e7900d9d3048000041450447fe3b3c829f1dcfe4c754085c325222e60000382204819c180082c25742e94572ca68a7c7784f2e168a301cc7fc35bc898eef419870, 0x8fe7d016c98322d114508d000b4569c912e60000382204890d581f5308abc041612ba174a2aef37e8299e2159ba0dc880a00e051d183e077a5780fc44312439709e40d6000038082c25742e945044bbc6a02406019cfa86b, 0x3260000381b04490d581f555e5cc041612ba174a2aef0e0be05816003ef2cc490e3d721a48aee11b026138e13c465c2dba75ea645452ce3c9280e188d000fb5a21c3930738c880000e06d582af2e690d7788d460809d3a90, 0x1889d0d639511c4a15c8d378e6d8003b45e05e8d60005de584ae985796911bc01b0ba3860f98990c7d4b9c2729e535481f493064e730e632e65c000071889d1cad0899a6582f1e4688a28cb8005f87e8cb0005a47b512c12, 0x14035c3016030af2d2223975865d679b69713993514f29b31d690a742e295129f844e0900000114e29c000a745829c0000804808921aaf5601acaeb7811ab88500601ae5800daef2c2615e5a3928a911d619759e174708e6, 0x86e8c05380000e0881201e426020b095d0ba515778140c0c203806b03ef2cc490e90d245581ff11b209453ed9441bc52800560078a7ca341a234003bd48c8c21b86b000020b095d28a08977824486abd5806b6f006c46ae2, 0x9544c48b86a17cff40b11c26c2f8001368504d8000be7d82f80001e426584ae85d28abbc2aad114e5000f8d75dcf2c3818921d21970c8e3fe701584b829f1fca685b02ad417a8e174e70cc8ca059c580002fa312f2cc29fe, 0x426020b095d0ba515778a50aab44b00a71cc3109e14003e35d773077961c1a598921c7ae844865c32382d1c017c47077b080d2655a00a500001df6b44930a2c8e0e13e8a408e00074e70c8e00000ea654547f92ed1134293, 0x3c84c041615de294c58e348290d120705f13d67b1c011ac9975c3759e0b5f293550a23400007044091098a54833d871a430a862c0f0082c2574a2aef03ef2c1f10e90c1696888d0292098428a7db2883788d0000881201e, 0x2945ca948be0005f4e2b7b14a000038225de0202e95d2c2091c107a12a51c500370c01546b8e314e078a286b30af2cc4c8648832c713ac6f67144680000e828884dd06e0000382204807846a0a6780de6e82400001c11024, 0x5552d17652a17c188683340be000038225de0202e95d2c2091c107a12a51c500370c01546b8e3248f963b2af14e078a286b30af2cc4c86560911484dd26032c468a564e8b5bd94b43e1242fca694956cf42d45042f82f800, 0xbe535a299414eabc19c7698ea680400000ebbc040247045843d05d12a51c500372ba5146b8221c61acc2bcb48862430055248b8865be58eca4157ab014f2180f3458763d8f20940be06c713ac3ec64cfa4e69309d1561af, 0x24c5d0c280d00a164d113f094f548b98180017c0000724c5d0c2d3f156089b29456c61e84ab9f0480005712620a4b065a526c65141100000ebbc1100828a174ae961048e083d09528e490501301c635c3005506e1acc2bcb, 0x17c00003d5b248fb6052685a9292940dd17c9a66ecbf0ab225448be000fb5704f12d81bceb8be00003c5d8f2a5229c0023c2e8615ea91711b0005280023e4d0c108d0008f0ba185344a95ea917303000358002408f01b088, 0xbe0024bb444d129a129da17c000871891c2480920259187acb58a25f32905280000e4801b0245c41b4441242601ac07af6ab62943f0a71f22f94d20a8ecda15790e3d72953406b000480920be2325ac602ab21d29252ad4, 0x7fa1ac0017430a28c45c0014a0001b17430a958b8c001f222c510002400d807af6ab6b50b8d281f23c83580000e4801b0880484909317430a17c3596327eb3d4d20a2651d9b40e131243852aae17d22cb58a293129252ad4, 0x6eae40e90e5157375b2a01232fb4540000e02b8932eb48cc30558a8000492588e3312dd5c8985561114510001c64c00592006cb88368155ea4909317430a1acd12a5144295630f91c4474f28a88006248712b15e52919835, 0x5ceb382abc810c84c4300015c499338a2a7e1c05444510c91855b7d6fe4884300000e2b8930cb4ce2883838d12a1e9c11f588b1dd2312d10c43855880618dfcde0432451f9a005b10c00003d3f0e049857267088ac06a0a8, 0x7203d7b529ab63c8b90f90720001205f2400d89300b2c61ac719302485d0c29a254a2969540a58c52c710cd3cb0001c886150f20292ce43d2c5c985521cc648f04807200003a1355ee463b488312a5145c9615000093498, 0x74006c0700000e498ba18504841496252044514150720d8d8d08a2b19c15575c9988e3494911801c038001261680909217430a99db29301c6514a0bbb6c62540684a344f548321d048000122e224c480368360be02cb186b, 0x9ea3f42ca7c97209d2bce059ea69052328131d9a5a040f4b44cf114620de42f85e3f0518358009f0a342fcb7534a666005f0000053d2789d017c000072e86143d0958120e4000b14ae2044e404048000ba18524c0e40718b, 0x5f033800315946108b49eea4e334000010074fcd0a8f973300b4a7a46e3165b8be00001d67a9a14a294000072e861604a040f46fd8e9460bc108472f01622940017033809c4300000e5d0c5985036ff8903a018a3f12f854, 0x5f03380000150e61c0c0ce9471de40a9a96ec753d4e84f121e3aa8a08325978a933792a6560d019c0015348e8e723d4921255c37e40c821a83400000124c00e9fa8730e0625ccc04f49ce5bce05323f24096908433693b50, 0x8d29255b4eb510759d791e00000401d3f50e8bcc3818618334ba48107749cb4a9a96e9e8cf4e87dce105911d00000493003a7ea1cae0c58ee178b49eea4e470000010074fd43a2f030338ae0c58ef2482110e61ec5693b32, 0x5fd18a0f98ba4e5a58798c5344725ba7a33d3a1f738416423c000015ea0618a803a7e4708e9a19733013d23796e474000015ea4980198723a62c7e11e9729e939ce023a00000c010074fd43ca3902a6a5ba7a9d09e0b7487, 0x5342963b0a500001cc59850365d1ff1207403f02c8c59ea3f41225f10c5242a03911cb3e048e1818829bca9a72cb445288f3f009d5ca5a1531485280000200e9fa2f42684a7c01d38261c931135fe23d7a8be19c47577af8, 0xd697c2a4f70cc29454cc711c680b84e09bf3796186b00001c1c97430ab3d4d20a9470263b4b772c43c70ad351a84da9c0c4f12181a4b67daa285480000e62c0d97430aff8903a01f81641c94918b3d47e8244be1504308e, 0xe5d0c298b036ff8903a01f83142ccf51fa0901c86b8de0f06a0a55348288a06b0001641c9852e8ff8901494be150474d02e021813ce046463d4219e4b6970010a500062c0d97430aff8903a01f81641c94918b3d47e824, 0x43721e78a430de5cc633680bcbac8734562e2785900000e8294d00501c1ae3b4b772cb4c7b9ab33c525063842c22c5b1bab22884c0f486946c7452a8a08321d3c5081a2081a58a9040000858297ba2a40047596c9e052800, 0x55f194100006c6515b281c17c0001000e0d65d0c295c1643dcb9aaf1fc88d8a0b200001c590202b91690529a00a038358c66d0178c4cb88ef2fc7328a90cabc7f1c8244705bc0b200001c1015c8b48294d2cf2e8615f6825, 0x1564c12098505a4002db4518c000039852e82f89000e156080359a3260905ff0361eeabd582e13123761c4dd03c7011202d0d8068644620aa2bd8bc6421a0d05900000e03835985534828100b217c4807b8366d099cc4a43, 0x5322a10aa2403c19e1c0a207919419cc71ccb60eec4e2982a00000717c3dc59476910a2df28ab040038359a32609049018518c8900f03c6f03e232c9634a3d4bb92b5a02a153d2a8c4bd8d38af4a6f545400000e3de3b3e5, 0xd65d0c283c164c94a295d2c24698a01c6048300ab7b046bd4af3ed93ef004323b2492205f00006007833a6501c0f0359852402ae32a5f1440ce638e65b07762714c1640000382001c1acc28be346480558f726090459476, 0x9ba2f987b152ba5dc2aaeb73e48055ae21c628a5906d8de0565b2f52746298e36d0a02f800007678854df8a801c5d0c283003c19cfa8be55f168b9cbf8ea2d4a7b2524043a1c0be00001c1806703c7d41033c9ba854df80e, 0xd8c546400017c038c29201563dc718c671c62575c651d6abc6300000e2ad7106d02abd4c297424003871bfe1ee2a035a133811be329eb1bb1d65b18a4eb388ce31209cd2d704e618c000038a80400383597430a6fd9e215, 0x1b07086b2e93d6701c02e0d4ce320c07e0fc0021373e5847b99a4b66b1208541ee001cf96195d0252d9c08d2f427218f1ee0000397430a339453ed9e227837b171a20026ecbf0b63380000e0d65d0c2b7871c811992eb, 0x2e8614c4c861a25717012441af954ca8b05b1d65b0a532c3dc709df07e9065725b0962bd064692e063c1383f00016d701245a257036149426038ba18578a702474ee9c82182b0a962eac896499752565569e96505442584b, 0x7e155758a961e810aeb3273e05c7d03f00001c25b687ca0b42d946152000038a817c3186446f0406158a83f096b81b40ce5320fc00007426b44b995c41af941685b28c12c0000718cc54361491502f86446f4260800706b, 0x1fc88d8a03f00001c0706b0402a01f8fe3205a69f817248a647acc0911168100000400383597430a2f81f83003c19dbc38e3ea810ae989164cc99286c07e0001800e30a4805946555e2c8000be1500800706b2e8614630c8, 0x4be044b825a7dc044000074be1527a80f04f380088b20c94a6944c71e6a554d0f98ec29852811000298ab8a6000a995dce1164000678a31460000212e1460000e1852e82a00685954a555630a3116f2445800282c5054000, 0x8b4889bd91a07857900815422f01f683b476b46440c600001dc14dd0f45e8698be4b71d63791a02a8441db894b82f8000071a65e9c14dd0f53425b46f2340550883b7123985f0007dd1a4698b2000574bbb9f14c0000e184, 0x414f3e37c7596c96c0880000e614ba0200f4221c14dd14c0383583f038d944589573e201c6a411642c45f0c64b73425b46f8b4469bd0154223201d8e6076000009fb438e46830034e6320000070f4299cf8a8704b023ac6f, 0x1731e8530e354ac942aaeb1452c50981e06ce80e003b5128c48c44701c001f6ced0a40ec001852e82a0aac6f43ad25ea83d1740d97603600001cc297401c1ac1008807e1e9c101c6ca22c4ab8d100e7c519490229041d8b2, 0x196d8dbe95d0220000898b010038a29416c6dfc658200000200701128a505b193319606dbf8110000200736520a4b065ba76c606caeb7d022000039852e8038358207041e84403f02202ca2b9f59e2566ed3f01a0a82c86c, 0x316c2c2a9f506c19d584b1722c74401261f90067a8542c23f41208e6da3fd300800009c58214529e11e41143100000c4ad372290d5844506c000038d42ba039be98b8ece44a7aeb1d6c2da2a150400000400e02262c10365, 0x542e4251e55132264cc475d43494b918388a2cbabc8504448470000461bd18c47116000039895d6c2c4ad3f0ba49d7110e3788ac4400000e350ae80e040b44551439043d9858805d60800000771ccf10aa0a37e039ba81b, 0x11c00003a312ee0b4072df67cdf41505d7041e944ca788f1bce20a381828c004b63969d427ce26b4734518001c4289bb3d920a3b9d396a144001009b96e90b5088a200001e58cb21c64c0922134625dc0701b5bedf406817, 0x4620384737506c62e58c44a7e804e908e00001d1897705ab3c0721303c23a9f8955bec2dba18b0366fd9e0a224c3f062c6f0a93da3a9cb98e0f44546511c0000f2134625dc072e226038e594b111c2887e2df6fa28c5ca6c, 0x2303319d88e00001c920ae24c99dbf8e354a84ca597d282f211a28b0a52620517112c0002609609800003acf01c06c3a0956e8cf26046f432daca28a300001d1897759e039ba98b03711100b743a41e82c85d1f84bc51000, 0x6ec2380000e6eac300f0a200001c1680e2ee2382ab0b12a0a856a89704b3c514c00e87c637a1261899c220cc9e0258000074625dd6780e116238510a35bedf69f80d02e0a82cb820982b658a899807c644c478de8484b044, 0x12cb80250e31444100d9ad1f83899481e72311557a0077c0ec5a0627aac385d04c0000383a23e6eac300e89600001d1897705a038470555a2c2c4a84ca7e0a82c85d5c4a250022b3a8259700e314406c7e0e2728ef48292a, 0x9de2580000701c0b4bb88811cb3c3d095054174568620e87c51f37524c7009786a0001302ad3f9624901500e05a5dc4408e0940d8822130d4a481dc4841c1880000701c0b4bb88811cb3d8587a12a1329f80d0b217571124, 0x1cc107114579057877b761460000380e6e8cf1be98b88a0da220675608788cb91780480a19548cf2090c036000039be81b316155f688859f2e43a23e146141184458880308cb1c43259c120fd12c0000609601800033866, 0x9bb2090884c00001cae80801cdf40da1955e84c6a02059f3741b02d056c2c1000000e0396782d2ee220473ed0981543537d6e862c0d9bf6782583123006c84c0f0a324c3f062c6f4be1527b47539731c1e88a8ca0d800007, 0x224800400e0c420cc606a5a250e413403c853d8b88e3552dce7865659048190697db288378320014c1ae08e000039c88eb21c7903500001c1c0550e37223ae0090e3c818800007704584ae92001c15575bcb7228281b943, 0x7c6c30f203042a3d9a283200001c08920010038ae82070432c4a96355e84c2603203674dbab0c21c0c0f22151ecd141000000e255c11612ba0449000801c0c90a8f679643a412d11d60c1a283200001c4a8cb0f4e08b095d, 0x1c01847f4671e07ac220ef1c810ddca030c20000380e6eae380da0a9723087e0c54be1503100000e0200737d03686557a130a235167cdd06c0b415b0b098000038200224800400e70432dc68952c614509b7f6ea4897590e, 0x5e1a80015d51ee8c3a80000e189b190c734209b5a9a72cb3c02aeb01cdf58598b0bce8de14271c227535b4f0881a435000ab41d59d06900095c32938734194002571021940006221c0157598901c06dbeb0c4ce4887692c, 0x6182ac350000600be7c23e55ca247486a0014fc571266ea2ac11267720d94a09197da08c183130440003136321819435138102e683280000edad4d3960c4d8c860055d6038138f0696591cd1ef5ea1a902075316909864f8, 0xc4d8c8610e59e015322eb31203838061432195f38274ae3c0738e66965900102274681070b0b4d617a138441e21a5574f851a0080018b04488c1100015c498112eb0d411180b0c156088004779122b8931895d724435301, 0x60f99d3c75086184d2c968ce79c380aa284194001ff1deb45f6ca26561bc3080000e0210cb6b38282801022000038011452ba865be81b0040003136b6c6b3c860025c439d2b8e013899cb198b1d0f080100000edad4d396, 0x6ea1e84a98b036e8c1100000e080a080801c0449000b5d6f348ca1b056515098d46ea62c288e506d37411000022020070200641314792204484c288656eabac1000000e4800400e55e84c288d46fedd5860ed20a4b0c490e, 0x4245880e8256185ac8cab5316dd955b0d2664398ac7551415d3baf13247441900006432c4aa670040080000701062c0d933746008df80200001c0436b0048281900000e080a09450160449000801cbade691904409509062, 0x21c6f11582200001c0400e022080a2822064abd098d409862c0d8512661841000059ea3e6eb0b05a184000071a85040592001cdfdbab0c7ccad4c490e8eb25c21aa70c32582600000e0881014128a02c08920010038011c1, 0xba1641500501a1d1b5a670f42b4769052584bcf29c047c0c8d115180e9541900000a1d0391f11fc6901900000e0201001700aa6419213425300100000454fc9200501ce45baaaf0e80c800007a7e05d4cc7a5c41b02eaeb, 0x3160140b81b1b94fc923910e8ac0fab0b17217428ae20e40a944a3191287d001c42302d023c0508e000038080441b03905d0554fc1000e06438c0f3040f42b65381b3802882a82b9620d81dbbb512b989020186e0c800007, 0x4002023c86312b4dc8847000879670ef73611c0000801d4fc0681700a164360225c4490193916ea62c0d9ad0e83886e2a55607d5858b908e410260ba7aa3b45a30d40012644832000ddd870260980003600801c08819375, 0x986b9c0bd51782ee9484c00001c19011240020071ad09833c5d38e79c8299e2059ba1300001b316414963a710400076b0d6ec12516cf00e8001f6847010031580620ca06c350000640090c9450ca00007375618bac31000, 0x90c7fd0f2ce1df260ebca035eaa9003810caab0820f2a522e9ea8490909408502604c0000381b0413d8b9bed0640449000801ce443a3cd1804350f082432f8118051098574b0aac7972619e0374760557a84c00002007104, 0x702fa45d0a708e001f680808e1a81318b4861891f02f04c00003bed06404490020010038fa97304cb7dbab0c31243a48c86514b3877ca06fe489beac43c83d97a026000080b99f57da0c80880801c06c7104c312438f5c91, 0x4be1527b47539731c1e88a8ca194000260405cc2381e9ec904190112400200730c0aabae3bc912da0ed121c0196389bf84c000099f68320224801000801c8f8e001d43202ca096b23230244498940aad758e790cc30779af, 0x2204b00a86a6ecbd50f23b237219582d38ef2610c2ac35ef55c09a214e1a800007678855051bf30897c2a4f598e1902983816cc445b8a10d500c350002682243500000214c298005f614c2980003662c0f2134e23f062c6f, 0x3c10a51b1563a1954c88e00015568ae01453d87e08900001df686a2ba0790983601cc113201a0b70dcc40af0aab44868a26d0700c5a9a1b81d00000703c84c1b00e6fadd0c581b37e8299e21562a1543292660838851961, 0x54164362a562a4102a9a75252c41483b41c0a40010b052f681480000efb4352044260d8071220e849832b7f1da4b077bf790d128a22d34871d83a00000e84c4492603c0386288e3108299e2150cac543280000e62c0dc01, 0x521d09115d4080d80705b512c11ecc8924d1bc32ab06fec74769447ccfdca421e1120000380ea7e05c150590ba1b09228962ac102a8fc9132657337d5d408cd21445161a83a000ab4d343500003c84c073ed0d41d29f80d, 0x62ac1071055220f65bb0ee0520010981e0521d01b204112288c581b0ca1d44480000e84c0f0290e8488aea0406c0382a8893111dd9e215402ac2413045ccdd98e9268de194378ed288f99fb83d1dec584480000e1550981e, 0xe80000383601c0a5bab8e31606cdf8802ba1d1d182900001dc733c414039ba81b3164987e0c59ea97c2a2651fb31e680240c86655236da4548cb291686c1d00000706c0390981e0521d044b7d6e862c0d9bf67885500865, 0x5d67acde0e7208e05550151182907952919e2e830b158003d888a54100000104f64825cc19011241218c4874460f20058c00e80000381b0413d9208320224800400e0a2574b0bcb37e8299e21506f3740aa54422c541482b, 0x224801000801c11d582e03ff2223b02b5d65adf28827900d9bb11b0a2bd418815062000133ed0405cc2381e0981d0401ff098000038260405cc2381e9ec905f68320224800400e0363883a21e514b3877c98727281561af, 0x62c317582b0aafb419011240879670ef4cedfd5814b6450e6238490a20000384c018fb4190112400800400e31606c710315a22a96994390c879450ef904dd87b2eb62a4cc419bc8fc5350883100001cc581b1c4131f6832, 0x2400200714b282489e437d196e35338314869041f031000490c5b7f282489f19262c690521c8d062000038320400200702609803018b0c056bac28c869dab4ce00475611d9f2829196dfc710e34820f8130000100382600c, 0x510508002000ac00f3b908e000038260640449002001003a431895a60c5bf8ed196f346e8476d082900cdd0620000380801c0c818b7f196df4ae826022480104863123b5e68236eaa68a236b0d40782380004121819011, 0x4d0fa6331170040000380801c0c9bf8cb6fa57476831022480ff802086a69f2b6b0522881580200001de6b682bc10c0000801c0c9bf8cb6fa574089201daf98188ef258098102eb21c7ad864970869a195a037d21bc23917, 0x6402007002244df465a6706210cffa43560504130553eb2240f06f61011c00032010038011226fa32c08920588504130205a22a8b9844618c217586f046b98218000620c808920010039bf8ed2583bdf300215450e4bc87, 0x1c29c418800010008c581b1c40381330d046dd8c486f3240c80882043e0780e9212c7238a28e774605470b94062000038320224800400e5be0c4011226fab11c10cb4ce10cffab048611d860a203c438f22151ed09c01000, 0x62a110000d09512a4799f75a86602200000e0c41000800462c0d8e201c099868236ec62643032022438c91212c651499b047464fc2b14e37e3842f1bc818780384c29627e112a7489810c0000203662c1903108819d35921, 0x9f0025090030000042398703000d43d3f8ef244e0a129ee02a4901d21cc04930fc6185d066b8871ad40f705e00600000987030079098eb922a1c2380000e080c4c8606404487120010b81688aa1e9265450449046f07b083, 0xa100dd9641208c06069bd00140017e0210300019cb4b316314bc21f730e699601e0140000386f912438901bc1ce4540a8e16a0159f28099709507327459f3340480000e3d82128a520d10fa4980120000081808e00c7581d, 0x90cac0af12127e5182f01800001c0118b036388130320224801000801cc34c906f046dd8c490e90c0c4218442e687c018095c4654bf07062a0d9c107a71a4cc418756800290894d0140024481b3172e12a0e62780280a9d0, 0xe8299e2019ba0840000704c0200118b0363880700a5d6dd81182b0aa0c80892061051499b0403050cb69886788540c00000e0080d98b064098040e201c02975b76046c20a293360846415855041288b632268926169973, 0x1c40287690525832c08018062624871eb90c3be4ba687d245e038430040004698101e10c003cd6e8084188004081d40c00000462c0d8e204c0c8089200100380502b5d6dd80c0213a40789096386e515c6ba36e881005000, 0x2b00c4002745c4398620b031ccdc4f9b204c0000380224c62c0d8fc0b2028040c50a82c008a0a6793765c829040000550701f83164681100001c3d38d12b004050002483f062c8d0100000400e0400c80892004c008c581b, 0x8b53e0ae1264e8b8a9f8e69726843834b514a6a3acbf21c178222ef1882c17c18e05e6698e07a08800168c7f911260188c52b7280932e20e14fc2a9d70640d1c438d42226600aff66e90081bbf0880023f8b50ac0c800090, 0x5a24993a0269403b442a7604c000932745a2156444a02b8314131d7046e4cc483192d2197c82600039968c888b53a159c980629d17153f972684380553121123a2f9950aedb4d282404f17f1234a64ec98a4806200168c88]
private def sub_c_0_7 : List Nat := [0x31606c7e0590143167a80816009a3781d00c3ac4780600001c7e0c54be1525ca9a414e58130000043f062cf51fa498c581b0b202804054160044358206e8e390228f8de074328254f92e6740279c128d5b23231009810000, 0x1e97c380fb5d6c2c930263131920292060c4090ec3f3780763780392a3ac2f9010ac23c9a8134142d93920b7bc04c0004322eff9d11200880002191730a5d00701f792bbc3f4000620007690525901413000040bac01126, 0x7da0861db4508404c0002200449813013244699bf80f1f8314d74f50260000380224c098112eb31245dbe8fc18a3ee7aa5f35c1c0078443792565419202602c578ec77e384874019521854981300001dbe80218a3f27a9ae, 0x5a204c0009026e4202600000e0089318b6180c0179909f0a690546f8b4bdc23800044bac0112602662d8637d0604887f0130000897584322e00893013036b7d8637d2ba489bf8fe1da4149601e7cd01de99200fcc01d4119, 0x84a52ca087e750144002445d66269f80d0541643906c25635caaa1d64a250edaf508e00003aeb08645c0112604404c3d0cb71a25423c01036dfca597d282489d42c40fc4182612080e03c810910920542e1591e41ce44ae7, 0xe0244500470000089301308e06c7e0c54be62c5801300091177aeb31210c931d308e145288a01aec942e32820c24407847000490218407c669807ca494c1cd6a5290b8000578407cd094be84000010c8ba041c2f8c57be6, 0x8ebbc18813086008930701540ac500d765017c2029a5320450346f4d93023a96203c328d485c288cf8200000d81702e0000864980bc7634c315f19d30a21019284000003e53073a534a16a05f000bbc219170fc41a0000f, 0x8de289864f803a11c0000706204c011265de1017c0775c4280301d45ea0210346f4d93e0b10e38cb2184a4878eaa28200005de0c4219170044982384074435c2898b036ff820000a7ebbc28a3a15ef98a597d81e14400007, 0x1f88943a0d400021917248195d4106099298328000ab2ca589248de4980594144617d0981e1c60f6251ff0a4571f6cf162c1bc32800016505f305f000100189052fadfc2e0000800c49614b6fe1440000206204c20375, 0x2610c8b80224cdd4238550561442e065a7e1a9d4141446dfc658297ca1cdb420a6793742180003c84c011732b84d487ca30e60023784322e1f88304c2241aa0380f8911189000b1225647949230cb68b9bc04268781286a, 0x96ea6a6380138ee71998b700600000a8300200003ad1312a29f686f932a995680fa54a4e5413e378e045403100001c0112606204c2004331606c7e0c50220202c8549ea6b8079a6014dd10533c9bb2e41481300001c20031, 0x1006c5806b1f8164050205d6314018d40c33d47e8240a8e55cb29a9a10ec8b1616da018000070406240100818a3f02a0060b4bac9318b0373d47e8240b2098580110d604e3781d00684d8b9eb95d21818c7596c294cb25b, 0x2f2ded64b06038000941162cb1441880000e0089329a414e597b806040001c68ad05401800007004498c581b1f8314358081601642a4f50143f4120205d600c6a06100c6fd05215802585b6b002709800180000e62c01126, 0x4498073755d66ec110cb12adfe1d92242af8d929200860000387a9a12e66e8030044982e95d2c2469621ac422bbd2d86290419d2e4b80800000380224c3526803107800db69452ba585bc12937e614ba00e03e070542ef, 0x1a610c0000708e2c46a4d00060089307a080019da17a086f482000000e008930d49a00c40181c0f4100ea97a6f410c238000860182180000e1e86a00224c0f021aef598bacdd99624e2561d94742a35d9284300001c3d003, 0x1c690418070a7e190312ef5f020c0e0ea0e337a7caa00380000380224c10167a9a414e5a1d806080000038d400449a6803108e2c4200430a2170eabb42c21000008138409c2e00000e00d021bf6f01440000300449a1f3d2, 0x5de11c000070600706a0209ba00c011260e14fdf39903bab14202d88700a577820000008934948a22c4200000380800180224c0c29f85432090418000006008931241c71da440fe2d23d41800000e0806a0030812e663cd0, 0x910f9e4b29494cae8098437a438c2e0fe0260000181316276536b7a7aa1700980000e0700112607800c0983004049258c763ff220734963baa52532ba08eb602184016276536b7a7aa1701000026e6cc2e00000449a2b391, 0xe000809c6f24c151f39ab96e5994d3e553335e6047548284ca1a8195d3ed77a280521e80300a85c7840e00000e00c011260380803d006026b610304701c49177876a7eb100980000e0700112607800c201ab58a8ca3b1ff, 0x7caa665ccc70531d40f2130c8be00a143923218542a462748a91a2d590fb41a06f88e0c000007038b4d68d3f0e000809c6f70432c52cb75352e66381e42619248c86548a2e91523644b2116bed0681be2382000001d69d3f, 0x534f954c97f96c84e430ca01cb7c1483e00c32d20b7f8c44892d8b2038000380020271bc019260380801803c3913e0e001c00001c010138df2dc52b3c5a6b440f21363b2448084b28cb3c1e00000eb4d688700051bc01a9a, 0x1cc301480000f1d8ffc88535218bfa13040000038020271bc019260384923b1ff910b414d3e55325fe5b0e303c84e430ca4ea3ac1583605201a3125b8a42c8699441260700000700404e3780324c1c29f81c8ec7fe442d0, 0x4a0790682959ebbd7c014335194540e1482c4e7a8340de9b1d4815002000038130051bc0e1890402a8922eb24ca694ccc08eb2d85281e426658b98295de0c232a410a931ce3864002a91ce52318e004001831860c000003, 0x1950e23ac9290e7000a48f9db3c17706f13c2a18981c00001d45014000be29f8705de00c011261fc0fca597d24407e07be315e04c00007006008930138de070c4aeb040b44920aaa7e0065b8a5704cf0479eb90c5cd453ed, 0x24c00ce98012b9169a0be60933c2788140912fc7b34964a81018000002abc0e0e31aebbc0115c8b400c934653123283bc388eb21c543fe38005276cf00de2798981f000bbc010012b9168019260e0be009aaf48719458189, 0x79874d220360d8640912c40fa07c0001c0c000800c5a55e07c180770f12197a8948eb21c0a01f000008932ef00607cc29d3002abc0e0d70c0b88ae03006c1b0912c47c610a5c0c44e8e10139b106000192b3e4080d800002, 0x7800003b8206c0000180224cf321c1850600000e2ef00200893070026abc0f2438cb0e0c48130000080095c8b418249013194abe4881f0000703001f0aa0700001c1ae281778020031680192603e3f911cf82965f5362c9, 0x8e000098d703e1540e2ef004004ae45a00649871aaf03c0c0c4a448ca614e99a940e0581fcbf1ecc942005107e0000387a08000168855004004ae12606c0f01f05107f0ee1384207e0029835207e00003b3c07c00003a99, 0x1ed0ec1f03000004c070036ea0896f8020025722d4bf84e0f80f8000040062d24305f3e00e000004004ae45a0064997781c03e15409ae21ae0fc7f2239f052cbe82f03ab24181d348881c23b250d8bd0c805e02600020051, 0x7c4f732303e000010018b40700f81e03b3e00e000026038010012b9168019262de11dba8225be07c1803f8eb2d8cb0432502c52db7a3a65e869ba403e0000980e004004ae00324c0d81e30b16a488b98fe55e0fc00042, 0x468038000020025700981c05215644c7724c00c070266fe5f4a5c0537a50415adf24402a312a208e000010012b804c0e0290ab2263baeb0061880715b8b44987f4f82965f4e041037a07c0283f244029ba04300001d0503f, 0x2fa702081bd03e0156783f0bc48a1bb0f07a0d9a48010000080095c026070148559131dc018628b410d57c9101c7001da899760d82380e00001c6e8470000080095c086abcb981301c56c0192604cdfcbe94108e03425155, 0x4464a1249d97da09e6f1ec3c6cb04b8500d122d4601200000a1500e0247081380e00000a1543c78c5e926bab01c00003a9a006000008ae004000011260060062d15c2b604c0e06205215415aeb8ef2264900e4863fa7c14b, 0xb4c4547698e00c09000002008c68593161ed35a8059e00c1f8e115e038ec8129be0952480e0000080098b5009acc68590f6b3c0183f1c22bc071d904e37c4daf502541cf7a1a0240000080231a164c5a8015e9ac7097d, 0x15650c7385f29ccb40d00026a8340d01a000004c68e3486150c700305331c0d02d38ea911ed2608600003be505200000802134a7c179c001c84e430e331a90c2a05a0b22bc0316131c62c0995238c8356781c00001cdf813, 0x652514ae94f65a602635260a22c41d09563c144002de0dc1440021506eca4258000783d82184800001d4581c000004010062c26344d29f05e700070e34861503821331c62c2d4865a2071948420860696783f21e5197d120, 0x1c90cc68e30a80480d05a5a284e43070006072639c70c8a9291523590fb4dc8480a21702f86f0683d223afa5d6120005306c417c000073be170000010040387198d48615001cc70c863952523a44b741c23d078164c584b, 0x6a5159685101e8fd072a6a5021e94bed5a83cccc01a000514a52913b4a082880000462e5bc2b0a205a1517a3e024c0b000002008c698b96f1da15ad302c144a825a3e13782880000507cd49740a20000098e134a7c179c0, 0x36e0e834816000004c68591c22694f82f38003871a430a884cc700305331c451c70c8a911ec86a450f693048170535d2848000424f90480000044d29f05e7000721331c90cc68e30a804a4305a0b20682401608004d06acf, 0x2c58457b2908410e3b2d390c7141d2fa5d6dd9d517408600001120156f981d000002008c68591c22694f82f38003871a430a884cc718b02c00c1483c9a131ce386454812e91523090b754789505a6019492816253dcbcc6, 0x3cac2538e90900000d04d9da10c000073b00680000131a058b14f302c0000080231a164c718b134a7c179c001c38d21854024068be81608658457aef2f8f98608160000044d29f05e7000724342638cc6859316414be8e1, 0xa0d05a817408a000008029e63f0ae0e1a30028be8268022bc26be6240bbc28c090b8b4e4348e378715bb05c000004ae17d5ca7fcde4ed6ec7102e0001540ad8010217a144001852e90242680000258a79d1802ce8d6792f, 0x8df3e00f15c1d258a798fc02d4600523051e0b422c4a0747fc9203a000004011629e74600b0b00905707482d4611be7c01e1f80285f83a894c00ff85f07a72c1e03e41a0e80047590e0502f8000042bcc0128162c15b6845, 0x79004914c6f1f825e5b1cb301388231ec6b4118000010040ea9f9240d805c0697d02c58a79d1804c1223795c9f0080ffc880946246aced27a71005b768941351303a0005f4b10161c212237cf80b8b3c1d03a00000401048, 0x682c597a97405cd4023000002008b10439e74600b03a0ba574b080a802b3cf72b008c7fc552d3607196378fc0be6012dcb60780f90683a000004011629e74600b04307458600acf3dcac07482d03c1751800a2ba516434ed, 0x30a0ad7d1201af07dbb1bc0b8000010012c53ce8c16108605a00acf3dc0782e80a0751bc7e05f0908a4654bf9760ec292899e21200000159e5cc21cf3a312464705508d2fe5d8ce29a53c5a8c9090000be8147db3c4379dc, 0x2c5142e9610150051804890d3c276bc84531be5fcbb5121200000100458a79d182c210c0b40159e7b80f05d460514be82638a1202e1890c4dd97787783e1200000230a5d1debfe2401880000100410cbecf3a30c0e47070, 0x1f93e0358680000068c00b0d42bc3586b00000a00acf014a3cc0128162764fcb6da0c25c358000020342513d0d4000014014a86f434800005218c482689419426b7679abbc340004608c4390650000040103a2c410e79d18, 0x9010c134910b8156378fc08c1146705c000004241620873ce8c4f825f1bc37000002008059620745cc2197d9e74600b2718031bc57cf80d41a400001004120b103a2e610cbecf3a3005a434f09da770e20680d2194b446f, 0x865f679d1802cb3c3701e0d402857a8f0b818a4486b3584a058b6d0b80004b8e69cc1ac0000100402e8c0263121ac7e4a70c40a63fb764542c030062000004010162c53ccbe83a2e602d6786e0d4a3c57d18014078341c5, 0x208bb2378fc96cace734e26966d5a38620000068c016a7e05c3906c0783ea53c7a8de3f25b1cb0c413d9f3502e813c0035a68e5e8310002c40e8b997d9e60580586959e170372300d41700000100402c341c50905881d173, 0xc41703403a8de3f02f87119c0f823055056bae488a9194118000020d215415c918c83281e8473961c40033e6a05d0348000040056786e03c1a0241620745cc2197d02d3ce8c0260ca8c1f680d02e1c83604a0283647d4a7, 0x6ec62575c9191cd05800429712fd3a014968fb42b03a000004010680905881d1730873ce8c01659e1b80f04694eca414c7f9693740a3ed3d8ec49442a0851de5c27408c000008022c53cc2184859e1b80f04f51e05a8c00a, 0x8121201027507738a2924509000168ad3311238de0480000182384190c051f6abc068118000010040e8b14f3a313e135c6f0860000080202c58a79d1804c5f42183a0901a0e285c08c9c60084d8de3f0033e69f04817781e, 0x72675d1681c000004014f31f9460132d31940ec2e00b15e034251554681880000204d014a59927cc0f42e000002008b14f3a3005a008062c29c47e46f09a0781d0260d810857c05296f98902ef08d2fe3aa1596cac12d851, 0x296f98902ef60011c15aeb90c1b82f8140d08b55e048000dd977c6587084c3700000200a79d184e23f026c018ea7d8e586290d238e51bc0d0bbc4a4650c4000010260382be0285c296fb5bb21e0d00029f8172492c40e055, 0x8c000009619e7460313530841181a4bf7daac1674ee08c00003a2b0c4000008029e7461ba2eb044cf85784280a118e1cbf7daac1674ee09a0000080203c0e80b1629e746013271802136378fc2c20182406207805c57c05, 0x53ccb08351f88128c4860be119778b08ca180c282b128cf97a86c0f02be11046000004014860bf23a7996106a3f0098404094601304d30a5d2064652401182aaeb9232c4a301c560218210af3fe719a3cb709c1413c508, 0x808128c01608edd0c29747fc6e1d046f1f91d65b0b24b613400001004120098404080781d1629e74600b16106b1bc2318909a11c1db748eb2d8c29744eb031ff4e248a96e29046000009778ca0ef1d643c224c213400001, 0x378c2c812fa1671bc5905f4b72da718147da8842b2b01d21380000100481027040a31194c282b7c6c2c7e1110d000000802a30bbc580d78ca61415be35f43f02700000404d0201631213577c6279661426800002008c4813, 0x8c078b14f34085754784f0900000080207458a79d1802c0782420408c1364306809c614ba40c5c31bc7e05f16496e5b0147da0d1a9abc07a11800001004058b14f303c1202304d0d04810204e91d21809840a30099ba2eb, 0xd0000008022c53cc7e46f0861180f03aa3005a4304e8ca615f19d3408a3c2784e0000082f826240bbc0e00a460a3e0280b592135ba2eb1101848102d02812474cf12b8138000020260f8c04b64b61340002203807000043, 0x9da1960280b0dc1c577873014dd02384d8ea1200000101a1286c9551f21cc000020861180f1629e6f8ce9a0451e13c3880030a5d20606e000004012d39e74602f9ff1945701d8529e21a0050479772fd448520000a839289, 0x7261543001e0000040104308c0e80b1629e74601346f0901369f8175c44901e07396c02e0286544cfb676c88566148ae4e29cd2c53a04800000857a3080a1340000100458a798fc8de1202184607405a8c02609c62569852, 0x7404801d0000020080b01e03a174391c094e04c2007900a05c6e0e201a3643653f04c84d529b45d8154159060c0111ba1740740000080202c58a79d1804c0e82181e08c12008065460fb676d3f0ba1b02787959c878921b4, 0x1a05c029241b20f01d46f2b49b0aacc0140a9439822282bb021b76232fb6788680740000101e380058c297408810c000010054fc0b83c8f41c82e80503c7000e8161b81e6538400260e935cc003437e430ca6e8614ba3fe, 0x3c03d071c0ab6619688aa2e71de242135301ec240000020087e01603c7001d00a04c364aa8436e81181f8f90f6a942180000e098059416ec4a88cc057da8c010b740f4e3600846000011fe0430000080081603c7001353f, 0x1e0000f1c003a04c1f2150d210c00001004079360fc2b4058e003a0140982180f41c369c937722e120272132e6618260f908c46427bed6d00840780026e6a0278000040580f1c00141ed402cf07e2bdba40140813800002, 0x2c700131852e8ff95f9205a210c2401490d2597ca3b2d6f00260007db3c4379d76045b02400097e3d85ab0029e10c00001004079360151f856a378163800e80500f30a5d1ff2bf24015568949086da00183c97e338a7b00, 0x5a20800b01e3800e8052eb0989b00aaf51f85680e83c16a138901eb21c8e109a1b684494170150000080b01e3800297583c16a0f8c4826090052434965f284d1d96b0f6721e02cf0bc650270000020080f26c02abd4ad46f, 0x1c2b3d388150000080f1c002c9b0078b014003c000010043f00f15a8de058e003a014098079895d61300ac9291324487213204a002480f0000080080f5d6078ad46f02c7001d00a5a20563a84321c0540000200203cc4c6f, 0x1bc05004bed0120000080202c078e003a0140540781830ac2c0ec751ec1846fa5e1c24453582e000dd9ba019032000ba1bc6ecc3585b740320800000100403c1d01e3800740b0b01ae181711240aa8a97d0df426081358ac, 0x5c40541d01e380058078181c40281301d0aa08193120400ff8c2b0d616064c490e05c0f23b00990c37d0daf10ae024000010044902aae203c074e000f02c0981d00a1c40600a82064c800903fe30ac358581921c0b81e476, 0x1c40281301d7fc5d1bb3740981380983f4e2ca5181612d07b90984c00001caf04e00001d7582b0aa5b4c433c42a130000020132c4c4ae202a0e80f1c002c03c0c0e20140980e82064c481ff18561ac2c0c82e00000800924, 0x4260b8000020121c00a83a03c7000b00f030029d017408cdd1de8134609c4170000040541d01e380058078180140265898905c0ac261207405d02337477a04d182710120000102e056026589892480541d01e38005807818, 0x2c078e0026074028078e20300540487005c62575a4625ab845590e7fc37d86b0b3787463a84c0640f00480000ea34260000040240a83a03c7000b00f0303880502603a0b855b766e81380983f07c85538b29460584b41ee, 0x64c918de0705c4054000023120240f1c002c4380a8701560b8580150000080081603c70004859014061858e204cc3487120312b85ff0df3787463a84c0640f01700000322e460df02a0000080903d1bcad4f701e00001001, 0x3800580c0e2014098580ab61ac2c0c8320000080a8090b2078e00160303880502603ac98ba02e160c358581905c0000101e03a701930090b20580c0e20140997125f260081358771c2be9388ac59e0b80001e3800740b015, 0x5c378078155d60ac2c9c002c0600501d240ff8ba1406e811c0984b06400000cf79ec37c170000040040b01e3800242c80a04c0747101802a0b8192e24be4c06bb394d60806f0e10dad418681902a0000102e02a0242c81e, 0x74005400002408061388171f403c0000202c078e00090b203c0a85505607658ae14269ac70a7159e2b25c8540120000100103c024170de01e0557582b0b27000b018014074193a02e81ddba04702612c0e8000020080f009, 0x4d60300000101200a380e202a031230705c46f0c4cb15d6c2c0b0224e2ea96786105a5841e1395ee7b81998403a0001f21502c000008020131c0130df6ecdd01081307e0f90ac75980c2d579f55980301e9cb018000c2974, 0x48c8e56c0e644019e2701e000004010098e09c56785d0f24be2b2af03a000008020131c0078151c4098060400142e69f80d00a1642e9241b24bc3538155e02cd6858018000048010051c00a8e20180892307003a0a070930, 0x98c3600600000402400c70018bbc5801d03cabc982cc3740300000100437e3826b1c205c0283c980078000010051c0060b0248bbc6fa7159e0740f0259802b0cf81d000004010090191c0580605c428177aaf2600cd664c7, 0x9e81984d00e1c690c2a0ab360169e61431ce1300e800004024008df8e0030c598d31d3d03309a01c38d218700a86800905a98eb456780307f2dd7b8a52c20181ab2973e1782097421e519a12789bf422811cc5027f50d399, 0x3a0300f27159e0cc060000044bcf7161066000008090051c00e80f1c4098061201beabd661b05d61e48700a0bf1d56849634ab44920aa065248583fe9594a8100d001800003a9306400000802012030900df8e062cc698e, 0xd84901e0735a12d82c0f8062090503056dac0028024000078060ed0162be9f8592481cc1d0000020306fcf43e60d4000010040306fc709f00954f9f31f8a000ecc003e9840f00001200802acf07e2be1d81d00000401470, 0x69272d0204c0000257582b02c0b6210310000040100903cabc924760532206fad00751c0a08582a65b1e98a07db3c49520104619c26b160b8614ba4426a6bac118000020240147031a098060fc074018b081e55e37e9f817, 0x94c5541180000ea5027800002024010df03cabe3b03c96c0a5680f89111c0130062c20322b2ef4b610d813002b41580b02d7db1095b19b9c8134000010120080f2af8ec0f0148df5a00307e18d8e00ad759f587019c1e831, 0x8a20f23acb64b609c00009002008c4c701601c00f2af01837c2d2d08ecb61f38f807809e5b0435b6b952d9bc7fc09c000010051c11c3fe2e8134000020031c0c68260183f00f2af2487fe3b023098134c4c9634a36c278f9, 0x9a09cfa84c2b419cd00e998e0c4d5cb70791d41eb49396810118000040240083a31a0307e0240461c2380b009a4800316103cabd8001608409e2128f05af707495a04e00000802012079578df04eb463b9a098eb60d5cb7, 0x2491d8ab22204e04d6641f37808c000010040301a8fc31b1c03853f04809dff3e32e809000009004004060351f88880983e2f609c000010040d4c6c70408a3e00824000008048010740795780c1bf1c0c68fc04808c380b0, 0x20f3b907a08892030000020120040f2af01808c01c765a20d4c6acf07f0ecb0c7000a028550245d64905801d1f8134903000bd1dcad0e904c5d0de10290a1581380000e394120000020240103531a0795780c8e008c122e2, 0x15e0782b19261b014be823000fb51f2ce5613b80f00000200804c701be0300f2af06a6347e02300ab3c0183f03a02a3b4b7876b44920aa14a5845802409abac903000bc1063bb452b409d788a88129e1e98e19c7015a9834, 0x5d608c7482745a0c5f681e029244308f65e808c0000c002008048e99e7460c68263241be1fa1f03aac25e8310000040100ca30634132eb61a408711eb8b409c0000c002024010169e7460c68263132180e2eb0b60b613c3b, 0x84408c000020180040480b313218ffcf3a30634132040266e91145a15f3e039823000030008020133ce8c18d04c626432eb03802811b0b408061479228023f1868af7a68b40e000002008060099e66368c0263132180e00a, 0x5df08a0f97d2c2f99d518b0102c018800002031759891ac8d4ad0661cebe811800018004012eb9e66368c01c5de2c06b92404707c139610d8ea8578fc844f98be81c00000992c1f2c209c0000c00200a79d183132180d023, 0x53e5681302e2043f116bd387e52c1600001802401034044626432eb64cea8179452ba09805271604c2c1622d87e0b0000013120d28c0350b20d0000010040317798903746128c8b06a000012ef06235cbe0b03160d000002, 0x35088902ef0440d14f95a04d014171022963f116bd30580000480164c0bc3302805c0d00000c0020240101c046626430340440b0900e784507c4d0de2fa714b082e7cd0fc7e2307460b00000c002024010343132197582c, 0x5d60b8138fc0f2eb138a2e460bbd0fb0209209c0000901609ca597d43ec9c248270000240100b1daee424b0d64ebbd170270d809c0000c313219759c545ac9c1a80000256833326068000060010040240e0233132197582c, 0x30010090026264301c0460b01392021c39cf59271343785782e2e707cdd1ff8b407000009002bac1a18e05c09cdd03504e0000600905c3f00598990cbad02013034f711132737a8b50fbb92960d40000201202c1a8ed, 0x5de088a48a890cbacad01e2b83a40fbd34b2715168676a607800009004098058af03ac09e781f0ac04c33b5003e000060019e60b8ad02c0000040618903809d7598d31d3cc1a0230460000100c002614900ab8cb22cc6827, 0x40600231321975c6548cbbc1615aa305cc1300a3ff1682184802807800001004030c4c865d6070c2827047195232ef0440b28c026014078b99ff8b410c2401403800006001012008c481c04e61411a460583f28c465, 0x5ebd52500e5607fd68a7f03e0ca3f48204476d2881c00000406002038b883818991d4fc0f1208caa7c1789a3d626d7aa4a01c2acc59d3106439758610f8b001100001923a544ab54c07c00001018bacc481e53e0bd7d01e, 0x31aac02a012024000060010040256998d9e66386f066058164c580e3d4bd44dc7596c096600ca0060fdb400679f14c911204b65262cbd642c0880000c002008c4c86038b8a47070a7e078900ab21c7ae3289b3166384d29f, 0x2be04e2996115e1f12c8270002a00e17638a0122311708200002041008000421c56f8104003ed93e6601d0000020300100931b3ccc70de3165841bbcf06a0010233205c000010092402ade6023000088718120440000098e, 0x9e66383302c0b262c0e1490820d5d539f3d4b3d7acdd13622c2fb1607a1080000c0020240118d0b2524544f331c3781618b026069e796115ef4d2c91837ce851804100000406009005218c682c0b262c0e3cc04e2a020a30, 0xb262c0e01309c131cfbd346002e233a122e2600200400001ce484c000025eb3d409c10c00001018024c701f90cb883818d9e6198160593160716a0f33ee0e8cc0272402a17d0427ac139ea20466409c0000c0024805418d, 0x90c010ff98401c7a97a89b9800941fa1e59c3bdc9aef8ab14c57804000004060020132197107031b3ccc7066058164c581c5a207c13a7f2862a17d02e06a10c023cf15ef4ce2a1e7da1082095f2ec010000020120045418d, 0x3d4bd44d8279800fc02000002030022d35c4638c6c7596c3293acde7ce09e5ccc756022813800002030010095c41c0c6cf331c3782c98b038b3c01c7f6d04682008373e480138000180040100931b3ccc70de0cc0b02c81c, 0xb000c000010180701148631cac0ffad131b22c2a0700093cc3302c0b262c2f8a52872dc542fa05c00c1483508731c298645480e291d2233ab75643ed08410441b9f6220b401800018004c6cf331c3783302c5c40100900e, 0x90cb4c23aef798a14c28af150964020000020300480231a164c581c04522c380231500b801a5915ef3cf883f00600006001004024c685903808a4587031608c1703590d3ccc70de058ac00189b5ea929d5013034f3dd60af, 0x5c41b401800002030010090060f81e18d9e66386f059316070022b01c6bdc380122c22bc5402e90cf4c2c043028715f6ba10828c1cf8030000040600900400c1f03c06c6367998e1bc19816059316070071ea5ea26c12814, 0x6e8c2c1f2150340000080c01206c6b5180b33cc910667a8cf81f21503200004802006070902cc8701c0c282b1aef300d8c504c03c7100408001a0f814000c340cb0b008000060010040240e18b31a63a798de00648011bcc, 0x3b67997a8940340000480203804e298e115f08812800004051d541f2c208c0000202800c2000a7541740d0000040240a0030382a0158191c4045e62ef03417436062032000048020380505400305606471011798bbc05122, 0x4b24c0118000020240602b0380680d8d6a30f527983e42a1999f01a0000080482b02800c0e026034045e63d45de0fc1f2150093743100a1724680d0000040240600304c0ac0a01c64c068022ef598f30118250541643906c, 0x580200d00d1b2555c084404a000010090180040e003870bbc13376028e801700a086f50020213eb3b4ad01a0000240100c02800c1581a4085759286c02ca3c1843b84e0185782304c0601a0312b81440c0000020080dd18, 0x40500181c0320603853f05c0680dd18086f527982c07c8d4b4037460eec0c0000320629f87002800dd001a0583f00d0000020080a0030300940dd18046164980af03a0b8f88180000240080203800c0c4385de050133a0, 0x49256a684450d60900000101200a8c18d8770040981d000030008090306140a0030394602ccf30588d40ca307771080d0190000dc1f01a00000406002006060c2d18058b85698d6036050b43bd3fe88d580190000240080c, 0x1800c0a024038060c2c385de0f90a8623ea0fe6e819027024bb8150583f0540390f68c033c4408a13a25025000008008090180600a003032054160fc30a0702e95d2c20900ea2246004c1f4440dc6002702160d129f6ced, 0x20080c0140060640a82c1f80980e185870bbc5453f01a4906c9556ce11111aec09409400002002030048240300500181902a070c2c385de04c1f2158121882a9f52b457012d3f02e49258c8807689810c4404800004802]
private def sub_c_0_8 : List Nat := [0x200c04aef378dd8270210313b4ae95a0407d40c0000280300480109c08537ced3ea5680c000028026213d451e054000032e8050000090040300e003028060c281902a0b01244204a0b9182228881b8579c589400c00009, 0x203010ad32e7238ad02100000c01001012051712f80583f00503f07c8543dae53eac2d8015d0420000618903d2380e0000060080a009018004160fc3790e17781507c8540c14b2451118584e0427d67695a0320000a00c, 0x66041581c512487c058af09314c1f21568018d67498558aa89eca50080000a9200320540000c0040261c4653120640000c0060500100a02a03d232e10ee119ba3bd0268c138815000008050260583f00c81c02a0840a800, 0x15ec0225016296f51b43f700e01c0000728801c00002028098811ff45add9c98e259d168ae048020000060030040240a00102a1c1711bc0562a8050267991580400f1c4010a00600ee7524348b5f4bd4140944e217d67a30, 0x186367982f1340b00983e09602800001018634164f31340bc070e3025218dca1e7da01c00002006098050150e02a815ae2378010902ef02001c078e2040010000030280240100c057218238610e0b88de0aa0220b00e961, 0x240164c686c0ba0140bbd41f455a21006056c000380000603000804316634c74f30582681780e1c690c090700a92182d2d100e028079bc03c4380fa7f5a83ccfb8320746624147e1e8a2402000028025eb3d424403c00001, 0xb2634051f500e04c3605d00aca41986700a000008030040500480c00e04c0253f5c46f1e62ef24005c1e47a0b26349206c0ba0140830090c018ab1f1300cf92d8679a07783580a000004010030280240253f5c46f1e62ef, 0x5de1800c9d4128bd4018000060040a0020120102c98d04d4fd711bc01a365e61205de028fa8052aa57003b6717202c2c0050000040480200605003804a7eb88de3cc5de4802c98d04c0346c955030d9ca080700002400804, 0x14bd4050000060040507f0140000282c0160000380a0cc01c000030023580500000e00c00a350100000280c9e601c000030034600280000606c020000020080a0030094fc068170b2b886c83c31b1e8130050106b471381, 0x45a8798b01100002c0700c01400406814012040020071371d4112fa07af51a4a150220000600e00e02cc4aeb5f4040000050b20140000d240038000140080080480500e02c06001014f30c4aeb916be8381eb03226c06800, 0x60180701200a0240115d244a3ddd87005608d800af02d0ec0180001abbc0900000a0240100800e02c0703600c25408c3b42a06997bbb056018000010140300700b01a0140a0100120100389b0451d6432fa07a044913d6, 0x60000400f45a03c0000801e878088000060400200501e03c0000307c00c00006019218040000060180904700c000010110060000a00401001c070050120400600b00400dea03e42a0699782b7768c22216809c0080000b, 0x10010060341e8010000180580701c0317d0030000200085f0020000880701e00c0200162c008000020140044d80100000c02922006000018100120100a3d4]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8
private def subTree_s : CTree := (.leaf 11 11 2047 63 3907 71 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
