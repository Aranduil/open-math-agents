import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 946323) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,3,6,1,5,4,2],[0,3,6,5,1,4,2],[0,4,6,1,5,3,2],[0,4,6,5,1,3,2],[0,5,2,3,4,1,6],[0,5,2,4,3,1,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 1248032) = true := by decide
private def ptags_0 : List Nat := [0x7c463000580630004c0630001c063, 0x516710004967100045671000454710, 0x518710004987100059671000556710, 0x51a7100049a7100045a71000558710, 0x55c7100051c7100059a7100055a710, 0x55e7100051e7100049e7100045e710, 0x568710005a4710005207100059e710, 0x516810004968100045681000454810, 0x518810004988100059681000556810, 0x49a8100045a8100059881000558810, 0x51c8100049c8100055a8100051a810, 0x5208100049e8100045e8100055c810, 0x45491000568810005a481000560810, 0x496910004569100059491000554910, 0x498910004589100059691000556910, 0x45a910005989100055891000518910, 0x59a9100055a9100051a9100049a910, 0x55e9100051e9100049e9100045e910, 0x45ea1000568910005a49100059e910, 0x45cb1000568a10005a4a100059ea10, 0x460b100059cb100055cb100049cb10, 0x5a4b10005a0b1000560b10004a0b10, 0x51ec100049ec100045ec1000568b10, 0x560c1000520c100059ec100055ec10, 0x51cd100049cd1000568c10005a4c10, 0x49ee1000560d1000520d10004a0d10, 0x569310005ed2100055ee100051ee10, 0x554618005146180049461800454618, 0x45a618004586180045661800594618, 0x5a4618004606180045e6180045c618, 0x45481800568618005e661800566618, 0x594818005548180051481800494818, 0x518818004988180045881800456818, 0x45c8180045a8180059881800558818, 0x45491800526818004608180045e818, 0x594918005549180051491800494918, 0x518918004989180045891800456918, 0x45c9180045a9180059891800558918, 0x45aa1800526918004609180045e918, 0x59aa180055aa180051aa180049aa18, 0x45cb1800568a18005a4a180045ea18, 0x568b1800566b18005a4b1800460b18, 0x568c18005a4c1800460c180045ec18, 0x5ed2180045ee1800460d180045cd18, 0x514520004945200045452000569318, 0x458520004565200059452000554520, 0x598520005585200051852000498520, 0x4605200045e5200045c5200045a520, 0x514720004947200045472000526520, 0x458720004567200059472000554720, 0x598720005587200051872000498720, 0x4607200045e7200045c7200045a720, 0x494920004549200056672000526720, 0x456920005949200055492000514920, 0x558920005189200049892000458920, 0x45e9200045c9200045a92000598920, 0x45aa20005669200052692000460920, 0x45ea200055aa200051aa200049aa20, 0x460b200045cb2000568a20005a4a20, 0x460c200045ec2000568b2000566b20, 0x526d2000460d200045cd20005a4c20, 0x494628004546280045ee2000566d20, 0x458628004566280055462800514628, 0x598628005586280051862800498628, 0x4606280045e6280045c6280045a628, 0x45482800568628005e662800526628, 0x594828005548280051482800494828, 0x518828004988280045882800456828, 0x45c8280045a8280059882800558828, 0x56682800526828004608280045e828, 0x51ea280049ea280045ea280045aa28, 0x45cb2800568a28005a4a280055ea28, 0x460c280049ec280045ec2800460b28, 0x568c28005e6c28005a4c28004a0c28, 0x45ee2800460d280045cd28005ecc28, 0x569328005ed2280056902800526f28, 0x554730005147300049473000454730, 0x498730004587300045673000594730, 0x45a730005987300055873000518730, 0x526730004607300045e7300045c730, 0x49ea300045ea300045aa3000566730, 0x568a30005a4a300055ea300051ea30, 0x460c300045ec3000460b300045cb30, 0x45ee3000460d300045cd30005e6c30, 0x45aa38005693300056903000526f30, 0x59aa380055aa380051aa380049aa38, 0x55ea380051ea380049ea380045ea38, 0x45ec3800460b380045cb380059ea38, 0x59ec380055ec380051ec380049ec38, 0x560c3800520c38004a0c3800460c38, 0x45cd3800566c3800526c38005a0c38, 0x52703800566e380045ee3800460d38, 0x55aa400051aa400049aa400045aa40, 0x51ea400049ea400045ea400059aa40, 0x460b400045cb400059ea400055ea40, 0x55ec400051ec400049ec400045ec40, 0x520c40004a0c4000460c400059ec40, 0x566c4000526c40005a0c4000560c40, 0x45aa480045ee4000460d400045cd40, 0x59aa480055aa480051aa480049aa48, 0x55ea480051ea480049ea480045ea48, 0x45ec4800460b480045cb480059ea48, 0x59ec480055ec480051ec480049ec48, 0x560c4800520c48004a0c4800460c48, 0x45ee4800460d480045cd48005a0c48, 0x5a4f5000568d50005a4d5000526f48, 0x5a4e5800569350005ed25000568f50, 0x5a505800568e58005e6e5800566e58, 0x569358005ed2580056905800527058, 0x5a506000568f6000526f60005a4f60, 0x5ed260005690600056706000527060, 0x527068005a5068005a4e6800569360, 0x5ed27000569368005ed26800569068, 0x5ed28000569378005ed27800569370, 0x9c46201099462010990620100569380, 0xbc4a20109c4a201099882010bc46201, 0xa4a220109ca22010bc4c20109c4c201, 0xbd222010b5222010b4e22010aca2201, 0xac883010a4883010bd622010b562201, 0xa1ca301091ca3010b5483010b508301, 0xac8e3010a48e3010b1ca3010a9ca301, 0xaca23010a4a23010b54e3010b50e301, 0x9a0c4010920c4010b5623010b522301, 0xa4904010b20c4010aa0c4010a20c401, 0x924e5010b5504010b5104010ac90401, 0xa48e5010b24e5010aa4e5010a24e501, 0x9c925010b54e5010b50e5010ac8e501, 0xb5525010b5125010ac925010a492501, 0xa25060109a506010b5625010b522501, 0x9c926010b5506010b5106010aa50601, 0xb5526010b5126010ac926010a492601, 0xaa507010a25070109a5070109250701, 0xb5107010ac907010a4907010b250701, 0xb5127010ac927010a4927010b550701, 0xa4928010b5627010b5227010b552701, 0xb5229010b5528010b5128010ac92801, 0x62c83110728831105a883110b562901, 0x730831106b0831107ac831106ac8311, 0x5a8a311083c83110838831107b48311, 0x7aca31106aca311062ca3110828a311, 0x9ad431107b4a3110730a31106b0a311, 0x839431109b14311073143110bad4311, 0x62cc4110628c41105a8c41109b94311, 0x730c41106b0c41107acc41106acc411, 0x9b144110731441109ad441107b4c411, 0xbad451109ad4511062d451108394411, 0x7b5651109c145110839451109b14511, 0xbad461109ad4611062d461109bd6511, 0x7b566110839461109b1461107314611, 0x94144190839441907314419062d4419, 0x93d641907b564190931641906b16419, 0x93584190a4964190b3d64190abd6419, 0xa398419093984190ab584190a358419, 0xabda4190a3da419093da4190ab98419, 0x941e4190ac1c4190941c4190b3da419, 0x628e51905a8e5190ac1e4190a41e419, 0x6ace519062ce5190828e5190728e519, 0x7b4e5190730e51906b0e51907ace519, 0xabce519083ce5190ab8e5190838e519, 0x6b165190839451907314519062d4519, 0xa3d6519093d651907b5651909316519, 0xab985190ab585190a3585190abd6519, 0x941e5190a41c5190abda5190a3da519, 0x839471907314719062d47190ac1e519, 0x7b567190ab167190a31671906b16719, 0xa3da7190a3587190abd67190a3d6719, 0xac9c7190ac1c7190b3da7190abda719, 0xb41e7190ac1e7190a41e7190941e719, 0x8290621072906210629062105a90621, 0xa2d062107ad062106ad0621062d0621, 0x7b50621093106210731062106b10621, 0xab90621083906210b3506210ab50621, 0x7314621062d46210abd0621083d0621, 0x7b5662106b166210941462108394621, 0xab986210ab586210a3586210abd6621, 0x941e6210abda6210a3da621093da621, 0x62d48210b5606210b41e6210ac1e621, 0x6b1682109c148210839482107314821, 0xab588210a3588210a3d682107b56821, 0xac1c8210b3da8210abda8210a3da821, 0x5a927290b41e8210ac1e8210a41e821, 0x6ad2729062d27290829272907292729, 0x731272906b127290a2d272907ad2729, 0x83d2729083927290a35272907b52729, 0x6b167290839472907314729062d4729, 0x9b567290935672907b5672909316729, 0x935872909bd67290ab567290a356729, 0x92d4929062d49290b3da7290abda729, 0x931692906b169290839492907314929, 0xa35892909b589290a3d692907b56929, 0xab989290a3989290b3589290ab58929, 0xac1c9290a41c9290941c9290a3da929, 0x8292831072928310629283105a92831, 0x6b1283107ad283106ad2831062d2831, 0x83d28310839283107b5283107312831, 0x6b168310839483107314831062d4831, 0xab568310a3568310935683107b56831, 0xabda8310ab588310935883109bd6831, 0x6b169310839493107314931062d4931, 0xa3589310a3d693107b5693109316931, 0xab989310a398931093989310ab58931, 0xa41e9310ac1c9310a3da931093da931, 0x6ad2839062d28390729283905a92839, 0x731283906b1283909ad283907ad2839, 0xa35283909b528390935283907b52839, 0x83d2839083928390b3528390ab52839, 0xaad483909ad4839062d483909c12839, 0x6b1683908394839073148390b2d4839, 0x93d683907b568390a31683909316839, 0x93588390abd68390a3d683909bd6839, 0xa3988390b3588390ab588390a358839, 0x9c1e8390b3da8390abda8390a3da839, 0x9ad49390b41e8390ac1e8390a41e839, 0x7b5693909c149390839493907314939, 0xb41c9390ac1c9390a41c9390941c939, 0xac9a94107b569410839494109ad4941, 0xb41c9410ac1c9410a41c9410941c941, 0x6b88200069082000490820b51c941, 0x541020006b9020006a1020004a102, 0x6ba020004ba020004b20200043202, 0x65302000543020006bb020004bb02, 0x4190a0005c382000543820004c382, 0x5c10a0005410a0005990a0005190a, 0x5a98a0005298a0004a98a0004298a, 0x6518a0005c18a0005418a0006298a, 0x65a8a0006528a0005c28a0005428a, 0x4b9920005c38a0005438a0004c38a, 0x6599200065192000541920006b992, 0x64b920005c392000543920004c392, 0x6db9200065b920006d39200065392, 0x6529a0005c29a0005429a0006ba9a, 0x5c39a0005439a0004c39a00065a9a, 0x65b9a0006d39a0006539a00064b9a, 0x5c3a2000543a20004c3a20006db9a, 0x6bb2a00065ba2000653a200064ba2, 0x65b2a0006532a0005c32a0005432a, 0x64baa0005c3aa000543aa0004c3aa, 0x543b20004c3b200065baa000653aa, 0x65bb2000653b200064bb20005c3b2, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0xa40000009c0000009400000084, 0xcc000000c4000000bc000000b4, 0x33400000114000000f4000000e4, 0x5740000056c0000056400000554, 0x5d4000005bc000005a400000594, 0x9a40000099400000774000005e4, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xadc00000ac400000abc00000ab4, 0xbd400000bc400000bb400000aec, 0xc2c00000c1c00000c0400000bec, 0xde400000dd400000cdc00000cd4, 0xe3c00000e2400000e0c00000df4, 0xffc00000ff400000e6400000e5c, 0x10340000102c0000102400001014, 0x105c000010540000104c00001044, 0x110c000011040000108400001074, 0x11340000112c000011240000111c, 0x12140000114c000011440000113c, 0x123c000012340000122c0000121c, 0x125c000012540000124c00001244, 0x128c000012840000127400001264, 0x14540000144c0000143c00001434, 0x156c0000155c0000154c00001464, 0x166c0000165c0000165400001574, 0x17640000169c0000169400001674, 0x17940000178c0000177c0000176c]
private def c_0_0 : List Nat := [0x7c4f8df201b4368680e1d1000754ec06c780740e91cf3a24188300079e730e68003aa758ea06b3b01b0e61cd3ae2c0f41e7162730001ea3d22c4eb8003aa74cea06c3a8000eb9d53ac1b0eb0003aa764ea8003b2768359d9, 0x3a6fadf8bec7e4fb5f73d23a073dea3d57acf5dec3d925e805011303b4000ec9cd3aeefcec80039a75ddf1d9000735de9d7000f6ce89d2000758ea06b398ef5df3bf20c760eabd37b8f95e93dd7ccf9def3e87befa5f03e1, 0x39ef00e80007a24bce78003a2758ea06b3b0730ed1d377aef9df9063aa1b1e91d039ef51eabd67aef61ec92f4028089812f000ef4ea86c3a6759fa3f57ecfddfc3f97f41291022109674c003f077aef9df9067de754ec06c, 0x39e421108003ae86d1000039e2c90d8003ce8090d00039e3dd010007e680500800402758ea1d80d6804001cd3d4748e9a01000748ecbc33d4000ec9e73d2764001cf7847a4001d93ce7a0ec80039ef04f40003b2740f3800, 0x7fc00e0040280b01001800753098d541d8206adb836f388e9dd41c5388001c4b8a7166d1c4800752ea9d59c57520021342d76c001e93b4350ed4001a88586a0003b476aed8e3bb4001076083b27666a5e90003d4885e1800, 0x714001bb377712001babfc6ee001babfd6ec001fdb686ea001b7c26354dc1c4b68366da0004283666cc0042684edc0003756ecddcd5b6f000ed5db3a9006715b78030006b21736f000e9dd33a838a7140038980c711fe3fd, 0x79cc631a5e2809db80039e2e1d880039e451d60006ea525d58006ea73c7dbaa000dd4393a800100dd33a7000ed0e39c6716e99d61c874c001dbbb8772725d3000778ee9dd9c9716001d93b376271ce3800006ff9b7b89, 0x7a621c13a297a6001edbda686ab09e3d3000fa9ed3d17a0404898bd558f48003f37d4f69e8bd079e9d4393bb5cc44c5eb2c12e10114bbc000fcdf53db7b4f41e78cd2780391488712ec19dd8007e6fa9ed81505c11596bba, 0x7b4f45e993e7ac404898bd482f540732c7a6001edbda7a8f556c13c01c905eb0007e6f3c4b840452f54003f37b6f40668de5b0f50003f379e265e80e07d40781bbdb00cee9ed3d177840c8abd27a63346f2d87a6001f53cf, 0x19a379ea3586583ec9f08704ec1c44915466f58003ea03cfcc1bbdb00cee9ed3d17a0f3c700997a63ec5bbbb7aa2f46f32c10e09d1990322aa9de98007d4f3deab2c10e09d14bd5000fcde78997a0381f501e06ef6c033ba, 0x2268cdde0007acfa80f3f306ef6c033ba7b4f45e7bd7278039209030ec4f9ddbbc1f6904003d67a6fa80f3f306ef6c033ba7b4f45e7bd50ec22583bd21f61c96c27412ef5c003d37d4079f98377b6019dd3da7a2f41e78bd, 0xee920bf37b6f69e8bd079ef545f8cf1c0b65ac0fb16e25c2023347a405de0007e6fa9edbda7a2f41e781e06e019dd3d37ac9045f8cf5b2cb47d8b7112ef1ac0970808cc8091354c904003ea7b6f69e8bcf27803953087, 0x460055de0007d4f69e890322af49e90007b6f45e80bf19e9d5eb0007e6fa9edbda7a2f41e7876112265e90bf19eb65ea8007e6f3d6c27412ef4c003f37d4f6ded3d17a0f3dde07611226596b0719e3ec393d24e8b604bbbc, 0x79eeed2a22f10e25de924c5ea115260007d4f69e890322aab1e90007d4f69e8bcf0e4205dd25449840d2a000482fa9ed3cf7aaf49e9872102ee9ddbbb000f6d3aa3002af4c002417d4f6de8bcf77843440bd37aaf59e9275, 0x4e101ddac94b6225de0007e6f6de8bd017e33c702dd776001f523d54c09d2a0007b6f689e00e47a038002417b6f69e8bd07784f00724c1f62dd1ea4c000fcdedbd17a09305f8cf1c0b65260007b6ef0073da278905f9bea, 0x49836048bbc7aaf5de908704e895260007a4f61e90007e6fa9ed3cf0ec2244cb0a7b0001eb3d37a4f48003f379e25c202257ae001edbda7a2f3c3a1012789d1ea80079efcc48bd01b0905f53da7a24347d80e4a81d080a25, 0x79ef5d12bbb04e96de908913205598a25000905edbd049831ded13601cfcdf53d179e9511e90d10209c203d8778ae1e913e05c115988400008f9130767a4001f9bea7b6f45e80bf19e3811833105cef0002417e6fa9e83cf, 0x7a8100002417e6fa9edbda7a2f41e7a4c18e4d8070400e8405128911028f5de0bf19e3813c3071120380023d4a8a9dde0007d4f6ded3d179e224171154f08f89f254000f6ded3d179e40c3b13e4f08f40000e7e6fa9edbda, 0x7a003866bd117af69e787447afcc6f3bb482fa9263bc47c4344081508a8bd9882744a001edbd001c335e88bd7e6379dda417d4f69e788905c95113072498001edbda7a2f3c7d87226cf55128007a2f405ebf37b62dc638d8, 0x19af445ebf31bceed20bea7b4f3d1e93604e24440b0677821c13800776fcdf53db7b4f3de901505c1159888704e8bc1380001c10112bdb7a0335e88bd7e6379dda417d4f3dea0914e821dec22602a0b822b3147a00112bdb, 0xf68a585a080100003da2861312704000109a0ec1004e699cfba034e09c0041d820e89d21a704e001f9bea7b6f69e8bd079e904070bd19a379dd84044a09c868fb77821d830917a4054170456620380000e080895edbd0, 0x68a847b86d45e0040123d080001f99967a2480909975e48f4003ea7a0f3c77ac44aa209178004448e836a25000fcc1bbcf122f41e88b77b43edf510d01c09db7bd205ca9c2614347434c590400020089019624265d79040, 0x54ec1c70241000101e83d116ef687dbea21a03813b6f7e6f6c2600503a0d194b0100c3dca1a3e1c03a183a2f2fa3bd6223d000004011202bc484afae345e001e83d116ef687dbea21a03813b6f7e6f3c488370803a11281d, 0x1ee1b4a19314825d92a0010048bc9012165234d252251482953fa250001402a24a494001edbda01c09db7931286101e83d116e3edf510d7e69315382e2fa8f80332967434c642c44a8000700e81dec1d6217d498001f9bd0, 0x7d4f44868fb7a02dc2000e04edbdf9a254a85d92093e7768f40332d7780040124a494001e8921240929250007e6f68a5998632ef0000b2210a85dd800602a8469a540008f4203d07a22dded0fb7d4434070276defcdedbcf, 0x80001f53d121af687dbd016e100070276defcd12a542ec9051ea4a45e52d273190768bc003d101c008908012408951e8407a02dded0fb7d443413b6f7e6f6de7a3a1d0308698b26028bc3e3ba7a429052a7f45e001edbda, 0x1d85f16323d000f6de7960152a391780001c09db7bf3322f3c46034080fa9ed3d12064548d307458205128007b6f40638064743ec0000e04edbdf9bea7b6f69e8bd021a3ec5b84047a8952a1764824f9178d33228e996806, 0x2c05f59d3bc00003813b6f7e60d07d99179e230203ea7b6f69e823a44ab640a93e2b28f5838892ec8c1251602face912800002008758a41d82952ba4a00003813b6f7b6564203ea7a2f41e78814def4c8422f002008bd8eb, 0x2008758501d815122a45000fa9e8ad4652421ea00008003813b6f7e6fa9e88343223ed1281e7a8b659691544a001f522503c03813b6f7e60d07d9917b6f69e813e2b2c1cbb2a1778004010eb0a03b02a2457a8001f53db, 0x8942000e04edbdf9bea7b6f69e8bcf03c01980bd403a1f0841762b2cb44ca454eaf54008020a02902a0a54708e0001985dec647e3d5000fa80f3db00c03813b6f080f50acb2d7e6f69e8903482914911985de914003d0, 0x46028454a5544a001e7bea48a2051c22508003813b6f7e6f447da2c142f4c912465de0edec0007d4f45e781d0f8421163d70008e11284001c09db7bf37d4f6ded3d17a0f3d8081d0f8420bb0fb474b511624a2b2f5596a45, 0x6defcdedbd144a4691e81508a1316c8fb1f6001e7bea102100070276defcdedbd0460264508a97b031d1ead947a001ed3d079ef492a8ef7b0001e7bea48a2051c22508003813b6f7b6f69e8bd07b013002ad418ef485f8ef, 0x68a85e90bf4602851c0a97b03ec000010045eccb17c32ed791c00008003813b6f7e6fa9edbda7a2f41e7a3848a205eb8fb002008bd97c44a8e8260057a42fc678e05b2578afb3f1f6000758ec58c8940024547010007027, 0x988b050a3d00200922a3832ca9c819507a6c0dec914470001f9bdb32c5796abd9000b518097b2bc5f0afb3f48a001ed3d10b4939230fc47a000638d85a88e80004001c09db7bf37d4f69e8bd079e3ec6c09106e8e9eb84c, 0x7a8074003d07b6fcc2000e04edbc7d8c21a6f445923a7d4f69e7a381222056a30103a1f0bb24147a52d2731907607400001004290af0a52bea411e8007a0f6df984001c09db78fb18434de88b24743a1f53da79ef5de902e, 0xfcc1bbea03cf6ded01d26cf3c3904001c09db7bd17a8014ac8fb1329d42a11a47094c000993309d577922470001ed0010045242814a0a894c2a00065ab648a8fb000100070276defcdf53db7a03ec610d303a0781b806, 0x79edbda03a4d9e787208003813b6f7e6f45e803411834cc8a2c444469e9ad92b28bc008022923aca50ec56a0dc003db7b40749b3cf0e4100070276defcdf53d103c0dd298341186442a0fb2b258137a8e2102099d01e, 0xe4f449b1594a6469160a17a02fc610377e61151c226002008a48eb2943b15a845000fcde7bd35b22652980006e03813b6f080f69e781d0e4079ebbdb26cfcdf53d17a8b508d3d31322856ca2f002008a497b2945f187854, 0x29465d8d845000fcde83cf06823069a22076000070276de101ed3cf03a1c80f3d77b64d9f9bea7a20dc2a0052b294c8d0451f68e0912465de0ec1b800002008a497b2945f187a3800003813b6f79e1000f3db0a8015ed01d, 0x6e3601d84500a0546795944c28517805000f6de8bd079e1505911a7a628454a224aa0146428e00a001e8bcf0a89bc50bd64ea8989104c0b49182a0007b6f45e83cf184015110a17ac9d5131220b49182a000002008a4996, 0x7b6100070276def44028f70da4c40abea7a09bc6380603af5c263d217e3a11801e002008af0af2be9c548114114cfc0100079ef605481e0008b1110b203a000391364de0540004001c09db7bf37b6f69e83cf03a1c89b01e, 0x800147b86d2864c40a802122204033d47740d0699911f6c1c67976778005250a42dc8f93885017c88c0080079efa8010817e6245ed3db08003813b6f7a20147b86d262054a1bd018e0191ea4105c5d91f24c00c001e7bda, 0x5c001b7c26355076081ab6e4dc5c59c8770ee4e481e001098d541d8206ac02806378e59cc36a6ce6f40700e000da5b31ae01c001c93917266f403000728e55cb9bd00a001ba801004001e7bd07a2f69edbea7e603813b6f, 0x3a8758359da006450ec1d301c0ed6e092076000e79cc3a2750eb06b3b42208a277076001babb5002730e89d43ac1aced0032f609cc498b3b074ccb1a2348d7c1b8006eaed41381e05cff1ff3fd0680020181e802ff1ffbfd, 0x2a0c782a0006ea6582800039e3f02600039e438228006ea73c01bb5002744e61d43ac1aced1d83a60d0070273125ec4411406e0ec871240809e56f89a076001babb50027441a0272be5b5a004000073dba83776a004e61d1, 0x77ef00e89d63a81aced0810e4720e480025e730eb1d40d6744ed3bd77cefc830b81f8439529c8000dd4af9ae00073c9205a000ed4011cc77aef9df9d001c130e89d43ac1aced04576200cec1d304e140d10df348aa9d594e, 0x77a31c5b88112233c700fb458001ba9cf76a004e880e2c0731debbe77ef009f0c73a8758359da3b074c6c0b763c66179b2b21c88c0037539e004e63bd77cefde01d13a8758359da3b074c3b089132c311100039e731debbe, 0x24e49c00426354139b806b0b06cd2404e001076081a781eda80038e83094c004158426f52600037b031250003a8758359d83ab0242ca4100104208a3d000750eb06b3b07560384f47000196b0727c8bc0037539e004e89cc, 0xdd5da8013a8758359d83ab09a081e26e24300e2143ca1f9b880084d074f31e20fe4310ab71000dd59d33e2f69200037583b040d5c228468f6091b46cd098d5370366d9dda801810906141d53a8758359d80d88e027247, 0x72806d0a01c42a7843fb94000dd5da8013a8758359d83ab076083727248485181c3c2e50001d43ac1acec1d53c6071099e40fee480037576a004ea1d60d6760eac1d6e206db921203884c3f90b2f2a29c88000fa424efb72, 0x8146acda36649507a1041349905d299a76e10a0018a404e744ea1d60d676889887244438ec1d584ca3d2417372229840394216e540db7242484c0e397000750eb06b3b07550a215038e540037576a004ea1d60d6760eac1d, 0x6eaed4009d1398750eb06b3b4760e9bbd04e3781a18a10e038ce89277cefde00fc21c2e0eac1d820c35af18e7740cc14a2707c8410293477800107a04266ee8001cf6eaed4009cc77a038e48b724f0760840884508d1ec12, 0x76a004ea1d60d6762082383ab075dd20f49c0701f1f642042de78006eb0760840884508d1ec128146acda36649507a1041349905d299a76e10a1da8013a8758359d83ab099c88a6100e5085b95036dc909213038298001cf, 0x1f82e0ea86c8208e20e9ab81107a1123d82504e11c204826d2053664949320ba536d469e0712772eef0b98a64acf3c2584246689c2ebd00383155fa681507805a1343da93ca98a60007d90810b7a000114a3317a8cc00375, 0x7a20001e04144ef3c0037884c750eb04a31ad797917268206d089f7218ef0001772e4df5cb8006ea73dda8013a2730ea1d60d6768ec1d377a09c6f00e3928b0018eb16eef9dfbc021c0ed981981221c9178a422621c49122, 0x73a699beb780b6f4c0015d2f4851e980039edd60817383a69dcbbb5002744e61d43ac1aced1d83a6ef4138de0686284380e33a2489210e1707561320f438070253bc078879e7a2844e5e8bab7d0c8e75b11790cc84d15816, 0x446299cba2c1d6290528d03ab09a0ec1034e5cde884b31cf4d7928f7a0e440e0804248500dbd1000dd4e7c1d82069dda8013a2730ea1d60d6768ec1d377a09c6f00e068490910b83ab0982598e084bc919a277a0070ae3d3, 0x3a8758359d83ab0750920d038841e827f5e41fc469e47a6001ba9cf01c0d0923b5002744e61d43ac1aced1d83a64381db3033ab7c203bd77cefde019804e5b4af89210ea444887245e4fcc5222006c2ca715024444d3c1c9, 0x83b04025bd3036f50bd1757386a5ce9744208740e04a7ac9fd7908011c795e98004227dc863d6000dd5da80139800c5203414a750eb06b3b07561341d422e550a01c7a09fd7907f120799ea0006eaed4009cc0062901a0a5, 0x3ac1aced1d83a66604887245ee5c138de0686284399d1244907e10e1710411c1d583b022133d3408870253bc078879e7a272f45d5c139c4826a52739d2905d021a05778001babb5002730018a4068294ea1d60d6760eac26, 0x14c66048a2f148294eac1d8206ae0442672ef45de0332f0dfe049b4814d992517a7a60714b84b43a87c250a60007d54b90a0fc9fd4b8003a875909a15036f4c0017a2eae70bd0006ea73dda801398ef5df3bf780744071d4, 0x2f48406b22306484cf88c352e0010a9f318c88c0013418a7b8bd00039edd41a3b500274407124398750eb06b3b4760e990e076cc0ceadf2be1001396d12421d48bbd77cefde013f31488801b0b29c540911134f01c8e4a23, 0x1c490e61d43ac1aced1d83a64381db3033ab7cb695f124ef5df3bf7803f05c0033ab09a0804010e629488723923ac5324861ab15af297066ee86a9ed266e5c191f2428318530003e084861b97000dd5da8013a875a1341d, 0x7b0001ba8c726cae1eb8000689d5ea3d400073dbabb5002744e602715c4acafa7b7a8001ba9cf002731df3bf780744eb1d40d67685f90322aab1e88006ea5f1de0006ea205cb8006ea73c86a9700073dba83404eed4009d1, 0x552f64001cf6eaed4009d1398ef9dfbc004e1d05e8cf27cf5c071d63a81aced0875585f4b00342562b8ec1d312e529ec1c415a5b8c592a2929e4b68d0680cbcbe19d55ec2c6fbd800073dbabb5002744e6027232270ac815, 0x7b0000730c41aacd19a0006ea73dda8013a2730eb1d40d6768ec1d304e25ddf3bf7801d04380e17af45ea0cf2c04f95617d7aef615c0d863cf68cc2736103f1ea00039eef9dfbc001c09c490735aef645c3da00073c808bd, 0x3b074c8703b6606745c1d584d075242c56bccd019bdb7b80c8f9bd87ba001ee1f1186f700041d41a84c6a0c53e2f70000e718a3599abdb000dd5da8013a875a13410668f6c191f018635106b34000f60f93db0003186ba11, 0x2122d8628b542a7e40d8b6000dd5da8013a8758359d83ab098f9a2318c2d80e1fa16c001babb5002750eb42683af6dee0323e6f61ed80039e489ef8006ea361ef00039edd413bb5002731de8031e40d0071d13a8758359da, 0x12e0d0ce924820f6d7910a16c890f88c316684cfc01c448001babb5002744e61d43ac1aced1d83a6ef41380e124a444bad81b021ceac1d1ce3145ab35694ba81f039446890001cf45c8905c223000dd5da8013a875a0e832, 0x3ac1acec033398744ed08121a038e9998124ef60ec10357020f0284039024101b481484111b660960f9252fd81cda97500039edd5da8013aa750eb06b3b00cce60273a2768071d3124a4443bbd170439df3bf7803f03a2a9, 0x7c4a111a92482490001cf6ea4c1da8013aa750eb06b3b084025927068744e63bd77cefde013f04e5b4af80e2487688706c8208e20e9ab47a4cd9432603469d25b4a2e0700942e8363051bdc15034000e7b7576a004ea9d4, 0x3a8758359da3b074dde83404e5b4af80e124a444bad81b0ef9dfbc00e821cce99821c75436410471074d5a1011e7849801a248a4da503934e91dbf9b4034001ba80e76a004e89cc3a8758359da3b074c493bd3ab07608408, 0x4ea2b4570d00b5075122575661f97510a5e4068ae13440a7b8101a7700c5c1c83e446068003b5004754ea1d60d6760259cc3a27694b86c8208e20e9ab810dfd934090406d1212471c645c82a03040000e7b7576a004e89cc, 0x34ed29bd018041029c29a80b6e75bc1a60300020640e0400001a3b5004744e63bd77cefce813f3a8758359da778038ec1d3330675864102f0754198270065b4d709272ea4443bb108a1303a2a91e48894bbd412eb61ef3df, 0x4820e60a37f816da81040d6f70540c00076a008ea9d43ac1acec04b066744e63bd19e038ed1d333024836410471074d5c0844c88c1f0186fec9a049b448e45c829ec40693c719483dc060003b5004750eac1d8210221336a, 0x15a756134100665e00d28f0fcba8852f224e0610801c2488741907d43e78c4801b3ca060003b5004750eb06b3b07550801c84c12846a1f3c62000d9e5248001da8023a2730ea1d60d6768ec1d377af78eac1d8210211e818, 0x3ca200b800042478c3e927000f15e201a0000d1da8023a20382d1cc3a8758359da3b074c2283b6606756f9ae04e5b4533bc124e5d4888712eef5d8bbe77e74026074552f749fa2252ef516c3de33000d85950618f7d3abab, 0x6e27997907f11e7b11200076a008ea1d60d6760eaa102480710e8320fae54f181b3d8001da8023a2730ea1d60d6768ec1d304e25c43c2683a288401b172abc885b94380000400a0120cd8d880076a008ea1d684c49c0da14, 0x24e001da8023a2730ea1d60d6768ec1d304e25c439d584d074f607f24e0712101b3c885c469270006c4f3242000ed4011d1398750eb06b3b4760e982712e21e131270366c4f2927000ed4011d43ac1acec1d52e00720e9c0, 0x446d985803c494775c70e63ba002081df2122cd091f01887b0003b5004750eb06b3b07560e9700388900d9275e4dc90987f2167849380076a008ea1d60d6760ea970038744e61da3a609c4b88783a49c479e413a1f446b32, 0x15c6742d1e83d206a0812751c9553f9dd186f18ed8c4168780ee80076a008e89cc3a8758359da3b074ddebde01c249df3bf3a07a0f481a8208e2131aa83a6ae044226e08f4f63c61ca2cc749f45cf048d9c230706d205235, 0x82504e081ab368d99263704961281fb25854a494980084d0acd32920010a214a4b000dbe131aa00adac031bc448001da8023a2730ea1d60d6768ec1d377a09c0709252225d6c3de10eec422bbe77e7402607455200c56834, 0x6cf0a02c24b25eda1851153165f5548cd17a3c96eaaa2dc580679492049dd8f3101b04351f23c02ca4d089f7064aad8b2921cb0a962929218138270003a2758ea06b3b0730ed1d304e25ddebbe77e4183a41d83d07e1023d, 0x890e89d63a81acec1cc3b474ccc01e33adbc1389710e5f4c13386625b42c000448744eb1d40d6760e61da3a6660493bd1b2dbc139c415a25ddf3bf20c1d04381b83b07a0fc2047b04a09c103566d1b324c84c6a9b81b3, 0x8246ce1184e4826d027a3526493d2807a09c00203c088126d0d586c09e1651a04f000890e89d63a81acec1cc3b474ccc3bd1b2dbc1389777cefc8307410e7102713e2a01615490d19a62d9884e000dbc139c4552aa87910d, 0x354dc11ec1d51c9553f84e3d8f18728b31d27d173c123660e027a354462c45803c3bcd20750323e40e0003b5004744e63bd19e750eb06b3b4ef9df9d03d07a40d1d53b01b20823884c6aa0e9ab811089b823d2b430de325c, 0x5e4160003b5004750eb06b3b07560e87d4248340e08d3c284d7910b09c001da8023a2730ea1d60d6768ec1d377a038492917a809c4bad87bc21dd884577cefce804c0e8aa5efa750062b41a0ae0b47a0f481a8208e0eac26, 0x3b074cea82783b041980923306756f9ae2da4fc5329772eef148b0b44421c4b8747a8eaca82a9618f74bb0183ba0e051858036701b89e65e40704720f0300020ec10146ed4011d43ac1acec1d509c790ef81c41e84847109, 0x14c000e79160f4001ba9cf2401500003b006ed4011cc77aef9df9d03a2750eb06b3b4039d88450981500c0380b2aa80c00039e4082c80039e2f81c00001c0d02d3b5004731debbe77e740261d13a8758359da08aec41d803, 0x82028dda8023a87580d81801c744e606b3b4760e989221a9cddebde0067541a42641ed250a08e07a200e02233cc570ad007012e18ee8006ea700e000032c65dab1c0000608c52c8252001ba89121a000e792a160000e792c, 0x7bc00e0ec108100d2131e6484778e02232b65692080770a8d0003b5004750eb01b398744359da3b074c86bbd7bc038490033ab076084080690985189e3ba070f32423bc7011195b482dfcee80010028108b4b07e7780041d, 0x76038ec1d36606741c0d955453185bbc160298cc0545eaf78948cd12406086a800f4628202e03ab076081dd2e00711a07f42012c47a04380c6c999dd000ed4011d43ac1acec1d503806c0c00e3a2730ed1d312443539bbd, 0x8100d10834a11e0f8e02232b490403b8546a001da8023a87580d81801c744e606b3b4760e989221a9cddebde00707608408069098ef1b1446701208072b4e14ef00076a008e89cc77a09cea1d60d67681a00377cefce8059, 0x1c760e9b3033a0e06caaa298c2dde0b014c6602a2f57bc4a4668920304354007a314101701d583b0400d9dd0665e03f1de3ca0711a23513e7740001801ced4011d1398750eb06b3b4760e989221a9cddebde0067560ec10, 0x3bc070f189d1441f5a43323ca0f046a233809040515d70e81c0000376a008e89cc3a8758359da3b074c1a42683a841098320fa854f208f380c6c3813540e778003b5004744e63bd04e750eb06b3b40d001bbe77e7402c83b, 0x11c0c8e031b4284d437a06468000eebb5004744e63bd04e750eb06b3b40d001bbe77e7402c83b01c760e9b3033a0e06caaa298c2dde0b014c6602a2f57bc4a466892030435402730f4628202e03ab0760840884c0ccbc07e, 0x7782c0531980a8bd5ef12919a2480c10d5009cc3d18a080b80eac1d821022131dd40e8d00e1de0fe7904e8a20fad21991e6078235119c0482028ad95d70e1f40000376a008e89cc3a8758359da3b074c1a42682083cb8212, 0x5ea43539bde19e0d0cebbe77e7402c9e83d2068eac1d8207b19a3c663639459bba5d87d02583c7a088c6295c2680255c83c000ed4011d1398ef4139d43ac1aced034006ef9df9d00b20ec071d83a6cc0ce8381b2aa8a630b, 0x6ce88db329326493d2814d078001da8023a2731de82719a0d0071d43ac1aced1d83a667401bbe77e7402c9d583b0401e033214f6c5b31b4265e81e00076a008e89cc77a09c6680e3a8758359da3b074c490030a82c053198, 0x76cc04901814c6617a90d5002b41a3bd77cefce805933a0e06caaa298c2dde14b0f4628202e019ef79538894e64a4f41e903475436410471098d541d357089b823d0fa9553ea8f07806c6195a7acf192e41236708c039b4, 0x361f4ad3c6144972094134970a211c2000e6d2051b044c88db324a49905d31a5316cda8d3b5c0400fc2ec2a736a481f8003590a05b00078c9b051000588cf86187d00009c01bb50047305805401c744ea1d60d6768ec1d3, 0x3aaf6d9a0330fa0001db3e04e00dda8023982c02a00e3a2750eb06b3b4760e9b30124061400ad77a0d1df3bf3a0164ce8381b2aa8a630b7784a479a733301e85318a080b806788a3d07a40d1d583b040d5c0883d089b823d, 0x314101700cf296150581d584d0417abde21a4a553889078b159f03f0fac0c5103316c8481921418c4d4f783c000310999ed16c001da8023a875a1341d2f484c1921518c4d4f78a2000ed4011d1398ef4138cd3a8758359d8, 0x7e1f56494d29a001de8cf29a5340008177a2447032d6b05d8c632929a000b616d5201f4000f21e63912b83f000ed4011d1398ef4071d43ac1aced1d83a60ed9819806867401bbe77e7402c8381b2aa8a630b0f4299de027, 0x662384d118c63657400001398758ea06b3b4205debbe77e4183914d1844c4aa1595425c4bb34329a001debbe77e004ec1da20c204e987212253594a54322630a194263c534000817f8ff5ff3ff80300c528a477a1f0b8976, 0x3a2758ea06b3b0730ed1d377a23069a572ba000009cc7f8ff5ff3ff80300c528a43ac75035bbd77cefc830723b0768409d3122534af15f2baa403e06d4a8534003bd1844c4aa1595421f0b897607ea996494e29e3d870257, 0x398744eb1d40d6760ed1d3122205debbe77e418393fe7fe5345240118e3ae018a51d8574d53290f85c4bb07d658d0cd11a327c5b9ab31127e508a731b29a000ae9cc3ac750359d13b4ef5df3bf20c30898a576021f0d5000, 0x3b0768e98911028e9949083bc000d61dd358001cf39f74070cee80035809c029b036670dd0b8c384e34de36c7266f4d6000748e94e11b300101cd61b034ee91d29c2358001d13a33846c00040773ee80d39ac000ff1fe801, 0xd6760ed1d3122205debbe77e4183912f18e2dcef1312b23ecc8bd560242084000002731de92f16e7446394d358758ea06b3b0768e9891102ef9df9060e4778c88fb27c581839762face8ef000398ef45b9d118e758ea06b, 0x3b474ddebbe77e4183e06d4a8714001d13ac750359d8398768e9bbd77cefc830920e6209829c1000774d99b0386e85d49be38a6f8001dd3666c0e1ba13826fdc59bf000774d99b0770ee4e09c1000534d6001398744eb1d4, 0x4ac3085f000398290529d13ac750359d83b474c4888177aef9df9060e44bcef27e2402f8d52705a8594af2903bc000979cc77a2913f0be2ba7780012f398758ea06b3a2769debbe77e4187bbbb1ee000e89d63a81acec1cc, 0x3a81acec1da3a624497bbd77cefc8312c2544808114d616408001a2348bd4a680029853d5b908000004e61d13ac750359d83b474c4888177aef9df9060e44bca69ac2106fc529be148720e09c51ee7793f0d01803c05f272, 0x25e760e98a51d8340798e11803c08412920462cc4914592a993c8cf278579a1902000004e60be6de710520273a2758ea06b3b0768e989177aef9df9062049e49e95e2d85b9859a2348d608100017cdbce2027002730e89d6, 0x18e724001cf6ea09dda801398ef5df3bf780404e893c0e80d0071d43ac1aced182314204ec1d31221c8e0b404ec31ce49c5000dd452120000dd4811140002f912001398dbce20a404e758ea06b3a276840bbd77cefc83072, 0x3a2750eb06b3b4204ec1d31220389b96018cc145b8c73303ec9a8001904dd528c6000ed4011d43ac1acec1d584d040ef0a20662d8632120642d8002142b03189aaae18c001da8023a2731de8cf2aa30cad13257a77800375, 0x82809cd18de12f09a0ec1054cf45880c71d68b0a5937558d0995b401123641e96d2d89ed14227084561c137f82c6983180f0826a5acb4142e19419011456851ce819032001c14182b0001ba9cf76a004e63bd77cefde0072, 0x3a6245830de54c31c5bb101f8b5ccc0fb1b2d011614b622225e8897383040ab0106748cd1381770a5dc0b05b6820f4001cf6eaed4009cc3a2750eb06b3b4204071d83a6245debbe77ef00391c11480d0811d541e12d1ec12, 0x6203f16b9981f6d011614b6222245f1c434425c8b0a547b042094140320f5bc958704dfe0b15b02ece970a2901ed057290902e001ba9cf47b049da801398744ea1d60d6769debbe77ef003903401c6089a9c510209cc51d8, 0x3a8758359da3b074dde8271bc0d0c541d8206ae040178126d2053664940656598e2ac83c0c8001883550781900073dbabb5002730e89d43ac1aced3bd77cefde0072068038c113538a2041398a3b074c48b061bca98638b7, 0x3a8758359da006ef9df9d00b20ec071d83a6cc0ce8381b2aa8a630b314ef06f2c83922c02a09203025d401c54ec6603d0a6080b80a59d584d075242c516cc6c0c833148f70193d83e6310000c51ac8405200076a008e89cc]
private def c_0_1 : List Nat := [0x3b422401827160150071d83a62480c2802409d81a08a77a364531d583b042040332f0291482e10fc429449e06d40700803d7a089e04c0a07c0801e80076a008ea1d684d074523dc064f60f98a4000ed4011d1398ef41a027, 0x1126286f2c83924808a276080228531d50d90411c41d3570215ab1b07a05c0cc094826d2052905c2d9927a4a18a54c811792161fd451e134e07165a0f1aa064002053dc358810003da8106a8c5000ed4011cc3a2750eb06b, 0x33a1e8532e0114628eac1d8202d81ea905c2314379482e04080e10b0fe7841e800078311da802398744ea1d60d6768071d83a60ed9819806800ddebbe77e7402c99d0703655514c616ef0a58271601504901812ea0086b07, 0x3a2750eb06b3b4224ec1d304e25c01854160298eac2683b040379700384cd70bd021263c0db917ac2408480083adc906a1311a1fcf210900009c018b00a8039da8023a2730ea1d60d6768ec1d3124061401c52409d8cc034, 0x364d992522b454a6cd786a4c89b87706a001024770ee00009c018b00a8ed4011d1398750eb06b3b4760e989750075436410471074d5c0802f025209b4814d992510940812cc708e50c5c00e3d048e7d898109000ed4011cc, 0x77a724901144ec1e8532e019e0e03623883a6ae0406a038780852e12ae5709a38040a12c47b1f514904da13048e1a8003b5004754ea1d60d6760199cc3a27681a3bc60e2244541d8206ae0421009623d8fb288126d205030, 0x3aa8f60e81c3c04297095c5144c099c1270a5dcad20d724234ef00076a008ea9d43ac1acec06c8208e20e9ab810904da2472660020807e068ed4011cc3a2750eb06b3b4ef0ec1d304e00c58054030a0086b072f075419889, 0xd4520f720509663c47b143bc7b0da40a1dcd992526d4c86c8d7a9b07a0020817876a008ea9d43ac1acec0330061505323d824bd9c290a2eeb850995a3d80020807e2f0ed4011cc3a2750eb06b3b42240185404e2c0531d8, 0x3a8758359da3b074c1a00e6acd54ce86a000ed4011cc3a2750eb06b3b4038ec1d33300d1de0270062c02a09203025d4010d60e225de9c938a4808a0de33a1e8532e019e228c50d90707560ec103570201ea572120ccbc07e, 0x4ce9b53236a0600811503e0c889c18000421076081ab811024da366814929da802482038e89cc3a8758359da3b074c493bd1b200c2a038470754f09091dc7b9660fa07c918848004da990d91af5364240037576a004e89cc, 0x385709a1e057e814850ee48c99c1f36a0400c00041d8206ae04409368d9a0524a76a008ea9d43ac1acec03339800c138b00a8038e89da3a624940120068450c53bd1b2ef16419833a1e8532e019e2281c2102121c0f70ee, 0x66365de2c819f074d5c088126d2053664940c0d39574cea187710a3dc4cc381303c20c00041d82102204c0a76a0092087e3aa750eb06b3b00cc1a027398744ed18a01c74dde8d9778b20cc19d0f400c532e019e1511c030, 0x80b806f27638a2d92b90d60e225641c947b076081780fc0c2093852ee569c934141a1b9e7b12060002083b500473001827160150071d13a8758359da3b074c492802400d0453bd070450c519833a1e8532e016c95c3f1d5, 0x368d9a0524a006150138b076a008ea1d60d6760ea970038559e81f650c4cc9803e000ed4011cc00609c5805401c744ea1d60d6768ec1d31240604ba802400d0453bd070451df3bf3a01641d8d955452cc519833a1e8533bc, 0xde2a0f68ee0c8840ab9792b69b9a60314568a834817000ed4011cc3a2750eb06b3b42241a08a8208e0eac2683a841e817948c9a1371a70628ac849a671ee702f157000e39cd05b212000ab95c4d01900041d8206ae04409, 0x3a60ed9819806867401bbe77e7402c8381b2aa8a630b0f4299de027314101700cf11452c49054160060eac1d8206ae0403c12e379402765904508692038ac1c448c40320f4350b64ae0c00bbba812904da40a096d992503e, 0x6150138b00300ecec1d34e6a00d709766e0c0ceaf3062001ba997060000018540300edda802398ef5df3bf3a0744ea1d60d6768ec1d301ccc04901775006539817000dd49b019000ed4011d1398ef4071d43ac1aced1d8, 0x44831ce436f3885780f15f04e760e989125e3804c9983480f153b372264f8819a35e60f41f00025e744e60a524257d3d83d000ef564aa719a3785e87627c40d832780e80f00003401ced4011cc3a2750eb06b3b405cc1082, 0x7ab5d1799802e001ba83d07a000009cc17c07852a246de09ce89d63a81acec1da3a624440bbd77cefc8307225e31caf9c807cc1c3b13e206ce13d83d33a68c95af307a000009cc3ac75035bbd77cefc830723a2768408be, 0x5b83644919d4ee4805683b07cb7cd716d52205c001cf6ea4841f00076a008e63bd3a209d39a803920c52c83b00073c5e8310000601d80376a008e63bd77cefce81d13a8758359da3b074c1a00e0a805cbe982062435cbba8, 0x3a8758359da3b074c0702732c6884c1a45ae2493b92c254bd42000076a008e61d13a8758359da3b074c018171301400c3bd77cefce800e0a8a5dd52773820ec00018006ed4011d1398750eb06b3b4760e9bbd06803813817, 0x76a008e63bd77cefce81d13a8758359da3b074c1381802e140d10983480ec200190d29dc530b05ea05c003b5004731debbe77e740e89d43ac1aced1d83a6038138920e6bcd8e0640d2000e79010c8001ba9cf76a004e89cc, 0x398ef5df3bf3a0750eb06b3b4760e980e5c80ec188647a210086a734ea2a42000076a008e63bd04e744ea1d60d6768018172d80617203b77cefce8064062f44b71d83a60396bad9330100001cf2260ec003752bc06000003, 0xed4018023a205cb70272d8060e63bd77cefce81d43ac1aced1d83a6038202977541a44383b4ec2a4e0a9421a100003b5006008e88172dc09cb6018398750eb06b3b4039a03432fa1a4003b5006008e88172dc09cb6018, 0x5540edd8af308000049073104c24350003ae625d63081bc68954bb176edbdda817004320e884000000dda802398ef5df3bf3a0744ea1d60d67680702702e4f40c0ce2d85b8203b108a1315518b3121a5a1817000dd4bd869, 0xe4008e89cc3a8758359da3b074cd23bd1be688283be77e74080ab529c5418f10600050ca131e202001ba94a188001ba82e16c00002806378e61cb3b436aec9d99b70e4000e69e73ae20839892754eac2006a0a06886fb08, 0x77e740e8819754b509500039edd4e63bd16e744ea1d60d6768ec1d318434c5923a242000d62246eedd9ff072004744e61d43ac1aced1d83a6ef46fbbe77e740833aa756ad436a0202a4500037502a054001ac448dddbb3fe, 0xb2abcbc0003581c9123776ecff85b0023a26b80c15c2ee00039002398ef5df3bf3a0744ea1d60d6768d62246eedd9ff0b65c69c4440752b6570001cf22c56c0010422cabc8b0002e25d96495a000dd522957000731debbe, 0xd6768ec1d3348688283bd77cefce8114242390698e84364a88097852e950ad1010001c8d62246eedd9ff0023a2730ea1d60d6768ec1d3348688283bd77cefce81141a686c951011d0390908df16cb50ab87c2b45ddde069, 0x398750eb06b3b4760e9bbd1c2450681791e63b0e288a15c8892d9c8000dd45f1c5000008e89cc3a8758359da3b074dde8cf1c05e17017900073c5f97800073c60114000dd4760ec0006b1123776ecff8390023a2730ea1d6, 0x19e4f8acbd74de1f48cad846800039002398ef5df3bf3a0744ea1d60d6768d62246eedd9ff0b638ac783a25b11288953bbc40e000011cc77aef9df9d03a21d89f1de4f67b0001cf20677800072358891bbb767fc2d8011d1, 0xd6769121c53588898625b2ec21c3a09c4688d00037539eff1febfe05c2f8009cc77af45df3bf780744eb1d40d67691a27526c57caf3064f6a40be0c020830898aa4468001ba9cf7f8ff5ff02e17c004e63bd77cefde01d1, 0x348404aa1596b081c00072004731debbe77e740e89d43ac1aced1d83a66b1123776ecff85b050344260d21011d8340798e12285e4e41ec40e0651a3bc314569963290fa230808000e4008e63bd77cefce8207754744ea1d6, 0x3b4760e99ac6eedd9ff0b67bc3b11a2b57561d4a823e2f091558bbc1146a8d500039e455228000e4008e89cc77a724ea1d60d6768ec1d37bc8d5121c54eab644ca3e00073dba8b746a001ba8eb468000390023a2e28281a2, 0x16c7140cbaa5cc9d41d8642562c08c876112264578a1686c293fbbc34672125a4c000dd4009d1398750eb06b3b4760e9bbd618ac47024b00073c8c91900073c9592b0001c8011d1398ef5df3bf3a0890988c22b2750eb06b, 0x3b074cd62246eedd9ff0b67781a558a501a0384d23384c6000d6072448dddbb3fe16c008e89cc3a8758359da3b074dde8e11a0ef9df9d066ec2c9ea500001c8011cc77aef9df9d03a2750eb06b3b4760e99ac448dddbb3fe, 0x3125c59fb0b27a9b8001e77141c85b0c4004744aa1593549313226c0001c8011cc77aef9df9d03a2750eb06b3b4890e29ac2f077922a6354e065d534310e0ed3a2640001c8011cc3a2750eb06b3b4915debbe77e740ef178, 0xd2941370000e46b1123776ecff85b0023a2731de8d03a8758359da3b074c709142f23cc761c531622522a504b62285689c4f6a40b728f0006b0392246eedd9ff0b6004744e61d43ac1aced1d83a6ef4708d077cefce818a, 0x38ab544626f2b86b9490000e4008e89cc3a8758359da3b074dde9ac448dddbb3fe38a3c91a0381ecb544627115a2bd2da8f0001c8011d1398750eb06b3b4760e99ac448dddbb3fe16cef4760d01e63848a26e2f2a3d64bbc, 0x398ef5df3bf3a0744ea1d60d6768d62246eedd9ff0b638aa3d493ac0b2abc452932baca83e26f5206b947800358891bbb767fc2c0390a6004730e28ad15ea09498000e4008e89cc3a8758359da3b074cd62246eedd9ff0b6, 0x3b074c3b0891322bc50b074fe0c04522253600137072004731debbe77e740e89d43ac1aced1ac448dddbb3fe16ca5dde28f44286d012a4524000d62246eedd9ff072004744e61c551e060b616e4de27050a9451e00039002, 0x7fc3c8722c657a000d6072448dddbb3fe16c008e60ae15a9fd570003581c9123776ecff85b0023a2730e2ae34e4060b616e15ca51558000e4008e63bd77cefce83aa448744ea1d60d67694ba351ee6b1bbb767fc1505b03e, 0x7fc2d965aa424234d0db0451e0c1d525459600137072004731debbe77e740e89d43ac1aced1ac448dddbb3fe16c71436a022865094783e0a8ea91aa9b5566b8b6aae52833d58ab8316af5658000e4008e63bd358891bbb76, 0x3b4a5d1a8f70a82d83e2cc35c060ae2cc00089039002398744ea1d60d6768bb1ac2e2ef4bc1d83a638067a976eedd9ff0b607ccb5a18302dab81660005249b839002398ef5df3bf3a0744ea1d60d6768ec1d3358891bbb76, 0xdd4e7801398ef5df3bf780744ea1d60d6769729435625d8c5ac65ca001ba9cf002731debbe77ef00e89d43ac1aced2a456a5d8a824b5ca000e783c5c0000391ac448dddbb3fe004731de8f677cefce83aa3a2750eb06b, 0x652c6c182e70001c8011cc77aef9df9d0448808e89d43ac1aced2213b074c7bb017bcb30002924dc1c8011cc77aef9df9d03a2750eb06b3b4760e99ac448dddbb3fe16cb2cb8976442a3dd5235598b81648301e439172acb, 0x2ba1d57500039e4688d0000e46b1123776ecff8011cc77a3d8bc1d119e2d8ea1d60d676880acb114a49371c551e9d5738af2baba000072004731debbe77e741122023a2750eb06b3b4884ec1d3358dddbb3fe16cb300cbab, 0x27cb095b2ec19658cb413a582bd8001d43ac8650b84a5d800007006270324b32b656c000b22c2584000b493b198b09610003581c9123776ecff85b002398744ea1d60d67696588a5249b9debbe77e7411aa3451e80973ab5, 0x284538c5b035fa000d6072448dddbb3fe16c008e61d13a8758359da5961e8c52924dcef5df3bf3a0760e980600a6f1cc1c5032ea9d5a8f44286c8c91a404b9d9d2b5318644670f24680e07b2f5592b201818b112b7d87275, 0x77cefce81d1448714d62a60e84f12d8cf2f09e18b0000e4008e63bd46aef9df9d0754744ea1d60d67694b9ac0760c4322a661800039002398ef5df3bf3a0744ea1d60d6768ec1d3358891bbb767fc484720d31d0a996495a, 0x3d633000169276331618cc0006b0392246eedd9ff0b6004730e89d43ac1aced2cb314a49373bd77cefce820228650947b1146a5d96231f0001c8011cc77a6b1120e46eedd9ff0f277cefce814229cad58b8000e4008e63bd, 0x3a8758359da448b116417662ec45928003581c9123776ecff85b0023a25b4d71cc3a8758359da5966294926e3b074ddea357bca3d962e7318b0c0000600a6f1cc1682741c8011d43ac1acec1d503832c662140648489c0c9, 0x6ecff85b002398744ea1d60d67696587a114a49debbe77e740662ea1ee9c83e06d542330001ac0e4891bbb767fc2d8011cc3a2750eb06b3b4b2cc52924dcef5df3bf3a06b8b68cc586b119297627cd0c660000e4008e61d1, 0x1185dd5729427c33d3931000c014662c25d84e0649662c2b00660003581c9123776ecff85b002398744ea1d60d67696598a524bd9372fd5d43dd47a9b618c598bb103b075403005378e609d0cc40a0cc660003581c912377, 0xa8a6d8631619a3787931760c0c17908c2ee331a00cc000bd9491ac0e4891bbb767fc2d8011cc3a2750eb06b3b4b2cc52fd77aba9370f751ea6d863161e4ef9df9d01141503d1d83a63798bb06060bc8ae87556ac7ce28cd, 0x30c85108833094874c197e75c5dc00186302ec0c300000c014de3980e400908185300575761662c2eb8bb8002d2591d815d0001c8011d1398750eb06b3b4760e99ac448dddbb3fe16cef5372925966283d2f65faba87ba8f, 0x232a40bba8e5c85f94601c580bb17b0000e4008ea1d600a8496201b5d800161a14588000431123c4b0c00084220781600004207d888a8c00060cbf08321ea30bf0000e4008ea1d60d6760ea80600a6f1cc17703858cb415d, 0xd676880acb314a49debbe77e741d529b618c597e8003581c9123776ecff85b002398744ea1d60d676880acb0f4228c50cc5249b9debbe77e740ec1d500c014de39872c7156488948a96c3a0ad138a983e8197549d54796e, 0x3a2750eb06b3b4760e99ac448dddbb3fe16c064d70181eec18e0272118c58001015249b839002398ef5df3bf3a0744ea1d60d6769122f65faa3d742026180657b00039eeed860003581c9123776ecff85b002398744ea1d6, 0x398750eb06b3b4760e9bbd5ec37880acb314a486688a0f49b98bb166580c0663be77e740ea80600a6f1cc39638a3dd47854536bc8462ab55ca506793e2dca9d2297751cb88bf28c038b01760cc0001c8011cc77aef9df9d0, 0x5925e54d8000e4008e63bd77cefce81ac448dddbb3fe29c541889770001c80122420233090aea19800080a6e0e4008e63bd77cefce81ac448dddbb3fe5ec3c8720cc754ead47ab5404330001ac0e4891bbb767fc2d8011d1, 0xd6769de2973b074ce2a751328896c8304980013224c0e4008e61d13a8758359da358891bbb767fc2d9deaa12e25d9a19ae2eea6d5a8f21ecb24bb8000e4008e89cc3a8758359da3b074cd62246eedd9ff0b677a3cc70914, 0x73c43913504c58001cf5ecbd80013e2065415793f2089ed7b000398ef497a824b62f4978000e4008e89cc3a8758359da3b074cd62246eedd9ff0b66700c0d1b315ea0ed4d8003581c9123776ecff85b002398744ea1d6, 0x3aa018029bc72cc7c0e09412c06d0b09333c6654e8940002590c0960006844b19c5402580009464a2500019a33ea79928000e4008e89cc3a8758359da3b074c4c80600ac7c0da19342258ce2a063e0010b89333c6654eb1f, 0x1b626d368db0001c8011d1398750eb06b3b4ef5df3bf3a07a0f481a01c0185c9254b049400072004744e61d43ac1aced3bd77cefce81e83d20680700633c3692c0da000f192c2580001c8011d1398750eb06b3b4760e9899, 0xe4008e61d13a8758359da448ef4660c2358dddbb3fe16cef1df3bf3a04c4349d83a6691282a4442564aa1aa4c8930d709938aa5c7012f15c9ec4e01866e754361cb00c014de39872c2513ea551b4494ff1fc2507f4cd19f, 0x72c714fe2555408480da142247e8fb8ba250128f81fe172b1000072004744e61d43ac1aced3bd77cefce81e83d206803005378e581910f42806cef9f878c2e8789f2540000390023a8758030055d8b104190f03677cfe000, 0x414c940013b4188300013b2007dc9d8002743fcfb31f0001c8011d43ac1acec1d500c014de39872ca300e2c4066441029f53c022c4da0341c505760000e4008ea1d60d6760ea80600a6f1cc28c038330d51d1398ef5120c2, 0x302d8d71cc3a8758359da0d2ef14b9d53b01b0e5bbd77cefce813118474c03005378e60e2a9b1c0264d219125ec592833712e27158aa4060541108db634bbd7632f63e830253254143f46d80000c014de3983fc7d07f938, 0x6e8ebc268db00073c0e81d0006b112072004744661542b26a9321cc77aef9df9d0262308ea1d60d6769bbb767fc2d9de0694986b80c0db2eca91879143901d42ca791b6000390023a26b1123776ecff8661592a86a93224c, 0x3b4891de8cc1846b1bbb767fc2d8aa15977cefce81313545ddde0693b074cd22505488853224c35c264e2a971c04bc5727b030cdc1809c32236c03005378e58070944aa368929fe5e07d0980073fa8c00e99a33e8e1b99b8, 0x34894158950132714978ae4f6270c88183aa018029bc730e586db1a418cc1462c40380cc882c040a9547f9253fc7e02501b4227dc890db0001c8011d43ac018029bc730c7d0604a64a8287ea0c0001c8011cc3a2750eb06b, 0x3b41a5de2973b074ce2a9b1c0264d219125e9419b8ae15a27158aa45ec8841c0db5e29f84a0db0001c8011cc77aef9df9d0358891bbb767fc2d8e89d43ac1aced0cc2a8564611313545ddde1d83a69914ba4c35ca6c70069, 0x3a0744ea1d60d6768d62246eedd9ff0b6198550ac8c22626a9321777781a5261ae03036cbb2a461e450e40750b29e4660000e4008e89ac448dddbb3fe198564aa1aa4c8731de8c277cefce81312ee9300c0b635c750eb06b, 0x588001de18a622940001ec004744e61d43ac1aced1d83a6dddbb3fe16cef4c588948a5d93d8cf2dc5659fbbc3147e1ef1c960cca4c61f8000731debbe77e7415c0f71c89c95086d3f0000e79041b600039002398ef5df3bf, 0x77abb0bcb25570af55e8001d83cd5c325000008e89cc3a8758359da3b074dde8e81ec5e5630e12f2001bbb767fc2d8011cc3a2750eb06b3b4940ec1d377ac44c49715d8a9c7017960e0c18f800398ef490ac45d8001baa25, 0x6b0392246eedd9ff0b6004731debbe77e740660db3a2750eb06b3b44fc6214f0ee7b0fc25063e1a55ea2152e1f01fa933b074c4c2722b2550b88de662645790ad062715402f1128c98001ac0e4891bbb767fc2d8011cc, 0xd67686214f1b61dcf61f84a0c7c34abd4421f1390c264aa5cb8aac07ea4cec1d3130564aa0de662645791c515e2b54a1c91289546d326060018029bc730e58071fe5e07d0940073fa0751319a33e8e1b99b86e8ebc26807, 0x1c2512a8da00e498918b978cbc12c25c7946e1e5bcc79acad0ba0d03807d0b01d44c668cfa386e8ebc2680700006de71f70646706ead3656001e33c85e0000390023a2731dea24358dddbb3fe16cef9df9d01984fcea1d6, 0x358890393776ecff85b0023a2731debbe77e7406613f18853c3b8db3f0750eb06b3b47b12831f0d2af4b8aac64c8843e2722b2714aa03f15e2b54a1c952ea4cec1d3130379989915e49ed928c23d07a40d1d500c014de396, 0xea2b4579915287240c32600ec69063305180700ea5503e0cc882051fe134fd200036129069f421e01c00112178400f784d0001c8011d43ac018029bc72ca810901b428448fd0ba1fc7b40f80000c014de3965807f00e800, 0x57a1f110a722a8564038e02f0a6c038000e4008e89cc77aef9df9d04486b1bbb767fc2d86613f3a8758359da18853c6d8773d87e12831f0d2af51087c4e44c4611592a85c4ec1d33aa018029bc730e58e2aac1bc0fd98898, 0x192070b1167194251368ac3c8798558ab00083d0b1842fe1284a218192000b496475e250001661929600f80035889039377004dd8eb1d4398745ff06b77aef85b1d83b4efce99d01984fc6214f0ee36cf61f84a0c7d4b869, 0x3aa758ea06b3b012c03005378e5907a0427240000072004730e89d43ac1aced2243585699d0ff00001c390023aa758ea06b3b012c03005378e61cb00e156b900e97e0382b1e9a1358606c6600030a6008888551a2b00001f, 0xe4008e893e00e754eb1d40d67602580600a6f1cb1003085fd94139192598b0bad1fe000f38720047449f2e83ac750359d83aa018029bc7303307fb0e56cb08800332464e8659ee198000ea1d64268541912300001c39002, 0x5904997201d2fc2b00e2137a606d618cc00001c390023aa758ea06b3b012c030050c26f1cb00e1fe8ed1c12641e588b38946e6598c19b841aebc25181422498001d63a81acec1d5066610bfb7312859864923038498001e7, 0x6010000072004744931594dca3c8c91a5ea49800072004745ac0fb2a8a489300039e3ec7d8003ae734f3ba87541c8011d10329d5c50b6188a49752e87569b95a8f25920e0672cb3ac750359d83aa018029bc730b7cb68cc, 0x3b07546481c2c459c650942460ccc298030c844f904a1e28712c183192000ec9e73ae735c53ab7541003900216c7446201903481d362e8596a493718a1141e947a214364648d2025ceba95a9911183c96498b112330c6126, 0x4d86f0010b672ce60ea9d63a87446206b03206974101596a48ec26e3142283d04b51e8850d91a404b9d752b5318644460ce1e40e09328e4aab241818b112b7d3a81f27c325872c22000cc9193a1967b86500003e758ea06b, 0x748f384c26e9ccb200039a79dd53a80323309316200075ce69262a83092a89c4b29d018926000734eb926138964668314e8498001d74de9550d92600075dd88c84e6330001d93ae734f3b8a756ea9d400500c03839007, 0x3ce734399642c4000e91e73ae734720d318486d3797f1384995b8730e43a050a5b194000e69e73ae749c53a8754eac200ca032588662342c85a55a0d318486cbf840000dd51d17f000734e91e7032ea9d406d4044c537969, 0x60c958348730e40085b183334000e7b75398ef45b9d13ac750359da1029bc592252f860c001cd3ce748ebbde2328842038a16c469410761122652822f5881a4c08000e4008e89cc77a7251aa242b26b0aa119234b98b2000, 0x194590cd1542b26a91f13f1b65e0ef0a648a9418f8695d85c43e2ac55c0c53a164000734eb9d23ce9bc3e08c0da5fd6a2a10a01a59530327a668001620e4100652212c8604cd16400075cf39cd7148d1ef04010e25c5689c, 0x67e830001cd138285411fc000748e69d77141c85b040334550ac99f10e2b44e0ae07ef457312b160ab8cf80039a75ce91e77141c85b2745280ec18876112265533d14a0a6d2613f33e000e91e739a75dc51620e42d801040, 0x80328cd119404469599fc7bc6044b8ad15cb603e964000748200ca2c41c8b219f2324988d1542b2b989300039a748f39d740446510b8a618498348730e42d88d3bc3f88313a2e615c2b46793e07eae0930003a4e28b696c, 0x7142d8b21542b24c5062b37bc8d1092b46321d4a80923306752b0fb44a1f034bbc6bc2d800050344c7912800322631ac21200075ce69d23ce56498ab34686a91f2b427e1dc6d8a60ea4f53ca0c00079ceb9cd3a4e285b126, 0x262b503e98c658b601d926000dd4528ca000734e91e7080e286512616c1c9d31640da80898a6f16c000f39d739aacd1a2b40ea3b0b22564ae2a8b200039a75d59bde0f8231513013041a562164000748eb9e739a498200ca, 0x74c3289320c0e61309b94c0fa550612e40760c4582a64ee8489e87d00075c7623456a848001cd3a4e2970a21232c057208c0fa1f4001d73a4101c51641c834c6121b56e5fd0600039a79ce91c574c329c512072e43436a02, 0x47600034bbc67e8bc001d739a7485b38a198ec46c8c8104b5c281262d8b71983ac24c0016b8307141417203b2562c08cb2f5e46309300039a748eb9c521a1c9d88d9190b5c5b00039a75ce91e7080e285b1c521ae5c90072, 0x306604001cf6ea004e89cc77aef9dfbc027c33c3a1d63a81aced087558f5de89d83a625c5b8d85ea8ed123fc138564bb1917faff81718b306ca4c18006ea73c009cc77aef9dfbc03a2758ea06b3b4760e997d330bcd840fc, 0x4a0c7c34ac42e21f1e8aae0629d0508003ae7340138a3349bc720e824227050a5b142000e91d70fa2d82038a2d8550b698133434d6a1c0302000e91e73ae5b4aa38a2d83343e9260e42d8202214364650111a45ec311f181, 0xe6248413081d0000f39d746aa5d0130c142000e69d23ce75c3e8b6080e28930723022848c91a4e87f17309715a2b86793e5b00fd5c3de0fa000e91e739a75cc087d24c1c85b040714284ac8c233e6a91f13f1b677853245, 0x3aee29c4bff802e9d50a541a6140182f2306000e69d23ae101c53897ff005d387d1428d54b85407c5c43e2a61bcc187412121a498c080024c3906125951c320930004aa32148a8e2a8498001cd7142b45727f242000f39cd, 0x15eaacb68d027ea5165afd114940720c94aa324001e739ae29c4bff802e9c3b88a40eb2c930003ce748eb9cd080e29c4bff802e9c3e8a146aa5c2a03e30260c3693124267c4104524c9f890121000748eb9e7674318cf800, 0x3b075402806378e600701a51c325882c503eb088003324658cb413a196b04648003b2748f39cd3ae484391c52621b547040714e25ffc0174e1f45085407cab8a1807004754eb1d40d67602580500c6f1cc39601c8d40d098, 0xc6f1cc00e674c4162ac220007c199232c65a09d0cb58207c001d939a79ce91d7714e25ffc0174e1f42003e0a8a5d1a8a13064c49086d24c9c89fafd1c83c93f898596628390af38aab8b6a9419e22068143004758ea06b, 0xe40080300512848cb316175a0bc001d70729c9c00362d06159e03545a19c2885570c05817a1302c000e7a330aa001391862ba8441d33d7100d8daa2d70c1441b0000a2155b685100075ce907219e008eb1d40d6760ea805, 0xea2bd4a2cb5fa5b8c52501bc3c8722d548ac18c883019207c0b2e22fc2b00e81c426f4c0dac302c000eb9d20e433d39007004754eb1d40d67602580600a184de39872c038558ff4789000b1b72c66001796730883c0b000, 0xa8a5d1a8a12421c8e28162e25d83e2a6622ab86687627ca500b0003b279ce69d23ae484390023ac750359d83aa014031bc7307142038a712ffe00ba70fa2851aa970a80f80d1830da50c98aae24c9c93f96d1a04fc44098, 0x80058e493e5703c86f3897ff005d3b252b2060d701d3222318f15c060eb02a29366e0fc4501d000748e69d70621c8e2b8a030e25ffc0174e6b9ab2d51342982a2933f80fc0e8003ae734e91e7080e29c4bff802e9c3e83e, 0x3ce75d8faa63bc0c53c03600079c3938a712ffe00ba7076624b898a4f0af4ef03500079c958db4f0990178003ce7343b0891329419c030346c780f8003d4748f3872080e289f01d3488940e8003ce748eb9ea39ae28390cf, 0x3e22e4418000e4008ea1d600a018de3984260c8879df3f2f185d8f13e620c00072004750eb00500c6f1cc0070fa06d098833be790878955e21f40000500c6f1cc00742a219619e65e22543e8003ae1c80129b25e38028800, 0xe4008ea9d63a81acec04b00a018de3961b48701910f43c7f46e8ba3e42500000500c6f1cc0073c24457899b340a7c4300000e1c8011d53ac750359d8096014031bc730e583ea804aa20c0da15064448fb9fb0944a05d9fd, 0x9424d0c1e3036250001d93ae749c53897ff005d38300e4644038023aa758ea06b3b012c02806378e61cb1c502c6b8e484003420c19a0410c215402552222505584d1fc7ecff81b094834fc90f1060018cb1c3182ac00007, 0x27682c4a00000e1c8011d53ac750359d8096014031bc72c4e47f1f5108000e907232201c011d53ac750359d8096014031bc72c715c53897ff005d381635c20c0e20f3ea4413eaf11082584a01b42c20c00072004750eb006, 0x342b4c1b00000e1c8011d53ac750359d8096014031bc730254cd9a053e0704b01b42c678cc89353a24c000070e4008ea9d63a81acec04b00c2ad78b2f108250252092703f4fa08400021003872004754eb1d40d676025805, 0x3a479c03872004754eb1d40d67602580500c6f1cc1c57140580c3897ff005d39ae3921001b2970d2ef0289783bc98c533d164a1dd3cae31bc0c472098262c299b99106020c4219b34024d2a8dc1b4b4819a1c0648786e99c, 0x77a6b1123fc17cff5ff02e114268570515ca308698e416496c5ba3a05c001ba9ac448ff1febfe17c004e63bd1d61442880039edd417001398ef5df3bf7801dce89d43ac1aced08a3b074c4d22215c3c87b25b0a2000eb9cd, 0x3920bc1707c1181b41a8773d87e12831f57a1a4170003ae748f51cd35c7253227b11426982035000748f39cd0e4e29c4bff802e9c0b1ae0800d41b18b2ec7e03b88a3900b8bc82e00073dba8013a2730ea1d60d6768ec1d3, 0x3b012c02806378e58880fe4080d4000070e4008ea9d63a81acec04b00a018de39872c66cd00934fa9546e0da24ab48fa1fd06606c940ba41e8700e0323f67c85e02f00075ce91e739a7a9c53897ff005d384002c6b83901f]
private def c_0_2 : List Nat := [0x1382b81fa9054cf446113152e1a5de27b2564506dadd4aea90830e03220e0bb3370600bc55af11080d4fa81c06c9543e88610a0140003500e1c8011d53ac750359d80960149284d3fe7f42503600001c390023aa758ea06b, 0xa000f39ea39a1dc452cb05c000eb9e707c4506da8f00e000e69e70e4e28d210144a1dc6d9ec00c000e69d23ce75cf50070e4008ea9d63a81acec04b00a018de39838ae280b018712ffe00ba735c7242001f05c21c4b8ad, 0x748f51cd3ae79dc5016030e25ffc0174e6b8e48400e4008e280544286c8ca022343dc50bbc45e5640fa8215c9ec8a0db548014001ea3a41c8e2b8a02c061c4bff802e9cd704003a014aa00600eb8c5805405c9c8531fc, 0x712ffe00ba735c724200ae1942a803a597623646401d160151400070007356e277130074001cd3d475ce91e7714e25ffc0174e2a8650ae19a0c4720065009d82a0a11904dd71ab326201c001d73ce735d884c56695436806, 0x7ff005d39ae3921006c8c803a2c1d602f5009d886b9719abcd531a23466299b82f000734e938a030e25ffc0174e6b84b8ad138b6d4815405e000f39cd3d475dd8845098a955bb971c8018170003d4734e91d700ae280b018, 0x35c724200b00700d5400362404dd5ba0c07e1b41a80039a75ce91ea714eb0583897ff005d3a804ece5c6695454c4a4b8b3f06c000e69d23aee280c3897ff005d39ae15a271482561840d4001cd3a475cf50057140580c389, 0x3061f01700006a955d88c81b2b70580545000d4000e41a63090da595aaec42a27d06a000f51d239a75c03b8a02c061c4bff802e9cd71c905e0d53c92015aa012c83105e000e91ea3ae79ce682f00ae280b018712ffe00ba7, 0x6600b8001ea3a479ce69d70a8a5d3caa518c261d8adc06a000e69d23ae79cf50821241cdc5305620318281896600bc001e73a475cf51cd00e015c5016030e25ffc0174e6b8e484005c0bc2a2971429e5719201302b498835, 0x3ae79d10a1b404a901a8003ae7a8f38387581655782e0007a8e69d23cee29c4bff802e9c0b1ae00e0b836a022629c80380039a79cf51d23aee28200163920600282e05e1a5c4bff802e9cd70070e6248410354182ac64050, 0x1540bc7403f0d2688d187d00a001ba9362be579533372f81f4001d73a479ce69ea714e25ffc0174e01c8a0db0f40d4170050b40f80b0185c4134641370da8302880006c9c42680039a79cf51201102603aa7d0d40d8001ea, 0x52eef0d7089132a6c170003cee29c4bff802e9c0294f29c508d118c346c6c0b00039a748f3ba87540653a007000734eb9d23d479dc53897ff005d384002c7240c00500e0f82d1141b61e8170350a230898aa42e21f01b27e, 0x29e5096d82f0a0c649b90105c0bc001d23ce75c0293c02c1916db8a712ffe00ba729e538a131b6340c0709375e6c5c172355fa0bc001d73ce748f51cd714e25ffc0174e014a114f29c309090642781d0391594c85dd26278, 0x981442880039a748f387326e9d8288003a4734f39d700a1d09e06400ee29c4bff802e9ca782e07ea49372cc62ea3d1aafd080000f3b8a712ffe00ba700a53c8082e07e000e69d23ce0580287427819003b8a712ffe00ba7, 0x802e9cb20e443620c1f05452e8d4c1aa50f820822a594fc480288003ce75ce91ea39ae2802874278190039420a2e25ffc0174e5910d8c21a6390bf88335c060e03192ae2483e259240329480830007353a2d421a20c001e7, 0x712ffe00ba729e538a102f1a68480b07205c0fd4926e2eea858b8cf2b4058001d23ce75c0b0050c84f0288831b2b6c0b0003a475c288c8106000eb82f0801446c82f000748f39d73d47340287427819028807284e29c4bff, 0x5460bc001ea7580b8001d7070058001e70b201c001d702c01428bb100a000e91cd3ce75cf50050e84f032007714e25ffc0174e53ca714205c0fc202924dc34d8ba125fac3147805000734f39d23ae7a80287427819003b8a, 0x6a000eb8df138000eb9d219c258001d7228254001d71c2250001d22ca24c001e7188218001e7756214001e73a4064420003ceea84180039a79dd40720007a8c1051000734f5082080000f516407e0000382f05e0000b02e, 0x4ae2e45d00039a2305c80039a2605b80039a2a8590003a475dd88d9190b70580003ae364560003ae748640ab00075c78094000014df1bf358869103c35440fc200510e420c4208510c9cc1ab0f56824c4a09505c2584e2df, 0x37c6fcd621a440f0c1a8941742ec5e09656aa8c430c9142c345b04006a000029ac16c32c5b0003a4330658003d4284508003d41a4648003a40605e0003ce7489e8bb000014d60ab37e250561be05e074580401642dc4e302, 0xa6b0df9be05e0d4508b617432c0ea77158330680b70eac0d090b94aa0bc001e739a1d43a80039a7a8440d0000734900cc0002ec5e09654684864aa10e420d398cb000734f3873174000f394c16c000f39d226e28400005, 0x190760e98277b2b993a1de12e1d1853083303740000e068ed4011d102e594b01cc3a8758359da04e5f444a4526a9d54a03e15c9ec6e0003ae748668da00079ca80cb0007a80f81f000748b00b600079ca7035000869103c3, 0x5f0390003b5004744e61d43ac1aced1d83a609c4b9d584d076082107a00cd3eaf10b028c0da421c2001da8023a8758359d83ab076080a316213c2780076a008e61d13a8758359da01c05cb00dc686e5d4bbbd77cefce8137, 0x903902780083b040d5c088126d1b340a494ed4070023a2730ea1d60d6768ec1d302e5819899808a391a71a75f047c981331c80020ec10357022049b46cd029253b5004730e89d43ac1aced00e08a7541290b0404cdb5130, 0x44c7561304f0380341036a1d611c849a671ee702f04f00083cfa87e2149f47580009eed4011cc77a744ea1d60d6768070823b074c0b96004e25d988997a8114cc2f37bd0760840848288c702260680c0019a43aa384f084b, 0x23883d90133066414969ce49edf8a43185643d47880076a008ea1d684c424d338f7381782f00083b040d5c088126d1b340a494ed4011cc77a744ea1d60d6768070823b074c0b96004e25d988997a8114cc2f37bc905118e0, 0x3ec784478e4000ed4011d101c05cb01d583b041b51a70400942eb4e1ee0020ec10357022049b46cd029253b5004904e63bd7a2ef9df9d03bc038e89d43ac1aced1d83a66607001726e75436238038034f00206d4178d4847, 0x83b040d5c08812904da40a44c88db324a09e3c47b85e1c811c2780083b040d5c088126d1b340a494ed4011cc77a744ea1d60d6768070823b074c228172c0cc4cc2f37bc905118e0132898018a63481797c1a92383913eaf1, 0x1329d5debd433009c4bc2683b04023b7f70a69cd405b6f0decd3062018e757ca9523a2793e8f1000dee0a8e4000ed4011d1398750eb06b3b4760e9bbd01c05cb002712ecc44cbd408a66179bde006298703be77e7403a082, 0x7bc00c531a41c0320ea8e113c0352aa7d6f4be4858b523a159690fe000ed4018a6004744e61d43ac1aced1d83a66900719813205cb041052a780c991c5e23f4003b5004754ea1d60d676025a3d824744070172c0730ed1d3, 0x9e8f6094141c8f78018a6348380570822cb04078bd24560900605f1fad447f1935d2bc48e0fe001076081a7068ed4011cc77aef9df9d03a2750eb06b3b4760e980e02e58013897662265ea1985e60c0ef0747a23cd258db, 0xd20d1de41d8206a423b8045615810b63200001bfae9326471788ff000ed4011d53a8758359d8096370e61d13b40380b960686a5dcb8dd3a609c4bb311329d41a3bd77cefce83bc7a8114cc2f30607783a3d11e692c620db, 0x3aa12d1e8347780c0ef0f34963106d84f8241a4d216566e298700ae84d076080fd1c20507f9a713c9f48038535046dc382207414deb36403615cfa22b08c088003b5004754ea1d60d6760258033a2730ed1d3348265de8e0, 0xe8f4479a4b1b600c531a41047560e84b04407070a107a00cd3e92704400013bb5004731de80377cefce80743a2750eb06b3b40380b9601b8d0dcba973b074c4bb311329d5e88f21ba208568c81fc8a1ea045330bcdef223, 0x41e7d41990a4fabc4922160366c4f2857000ed4011d43ac1acec1d583a385083d00669f4938570000d1da802398ef5df3bf3a0744ea1d60d6768070172c0371a1bbc3b074dcba9704e25d988997a8374229985e60c13a9de, 0x1b60882b8c409e8f6094141c8f78700c83aa1b20823883a6ae0401c1d683cfaa95048428d4a234fabc41c88f816e012ea4a1ce911248d21ea38c8bb331a4001da8023a2730ea1d60d6768ec1d304e25ceac2682015c0e0eb, 0x825050723de3ab09a0ea7d5e265047a964840e40da233c80902704e000ed4011cc3a2750eb06b3b40380b9601b8d0d4bb971ba208229d83a609c4bb3133000cd20994ea2981a3bd7a8bcc183be77e741de1de0e8f4479a4b, 0x26f09a0ec1040849c378a30b0c692101b1c2000693b5004730e89d43ac1aced00e02e5806e34352ee5c6e88208a760e982712ecc4cc0033482653a8a6068ef5ea2f3060ef9df9d07787783a3d11e692c6d8220ae31027a3d, 0x3480d1de8997a8bcc1805747b04a0a0e477cefce813d7bc2b4571651907560ec108103841987e04842911a283c00e409c0b517032069bb6d4d49bf9a91c2001da8023a2730ea1d60d6768ec1d304e25ddebbe77e74007017, 0x1c80d1da8023a2730ea1d60d6768ec1d3060ef5ef00e10405cb29601907560ec108100cc1210a4468a0fa83902702d7fc0c81a6edb53526fe6a47380076a008e61d13a8758359da01c208229d83a605cb002712ecc4cc003, 0x132f506e845330bcc182753bc1d1e88f349636c620030d2690b2b371e4f78530ad104320f41e90347560ec108108f427c12828390110571a413870a551ce83c0622307302e0640d6d4e08ac0e582cf192d0220008f609414, 0x81012cc9a1009e899118f104b0260540c1ee1782780076a008eac1d8210211ea41042139bfc0b6d50320684f00104a0a0e409c0001a3b5004731debbe77e740e89d43ac1aced00e02e5806e343778760e9b9752e09c4bb31, 0x26e75436410471074d5c0847a9041cc1282902d5c8e4494520a980c4a415c0003476a008e61d13a8758359da01c05cb00dc686ef0018693b074c13897662691deb9752e265ea0dd08a66179830044d79ef0e01047560ec10, 0x5e6f79df3bf3a07784c8e010475436410471074d5c0847a6506b05744c88c060d209c6d2050f70bcbe08e2474fa4c0479e10ae0020ec1081102605b791ee348003b5004744e61d43ac1aced1d83a6ef5ef3be77e74007017, 0x1cb059e325a0ae001da8023a2730ea1d60d6768ec1d377a0380b96004e25d988997a8114cc2f37bc3820ec108108f40604e812906052261eebe08f930266348003b5004744e61d43ac1aced1d83a6ef40704502e58198998, 0x18a0d1da802398ef5df3bf3a0744ea1d60d6769de1d83a6e5d4b80e02e58013897662265ea045330bcc181de0e8f4479a4b188f78410c83d07a40d1d583b0211ea0f0ae840fb0d244690410c1282813a05c0c81ada9c1158, 0x3d07a40d1d583b0420423d09e15c19a10204651a71a71c209111a41825050ac38282c395e325a09e001da8023a2731debbe77e7400701726e754ea1d60d676036410471074d5c0847a139904094826d0a415349e38400410, 0x77cefce81e83d2068ac38282c395e325a0ae00013bb5004731de83477cefce80743a2750eb06b3b40380b9601b8d0dcba973b074c4bb311329d5e88f30061a4793bc044b18d23d41ba114cc2f3060d78ef24b188f78410c8, 0x3a6ef44cbd404e25c071985e6f782b9a747b0487042634c3952e0e73506493eb9d236474ca1fe1d60004f0e63b639c003b5004744e63bd01c05c643784b43947200047a13a0941476a008e89cc77a0380b8c83a8758359da, 0x47b0481a3bc06077879a4b1b600c790a6348380568ae0d2755db4261c83adbeb833506481c8216c0d8c1905643e8ac6b83a0d0b4e17b814bc3d4502fe4d49f4598a00010c0dc0f5001076083b5004744e61d43ac1aced1d8, 0x34e281e33c71ca3a46a3c96fade1c19a80720850eb630641590f9ef5a68ac1d06885e9787a8785fcf2c1080083b041da802398744ea1d60d6769cbbbd04eef9df9d00e8f44ec1d352e265ea09701c66179bde8109042b9a7, 0xbe17c0003476a008e63bd77cefce81d13a8758359da778760e9b9752e265ea02712e038cc2f30607783a3d11e692c6d8030d26900b96566e3c9ef0a61c02b4570c83d07a40d1d583b042043b647b09911a2848205209057, 0x603cc7924b188089af2c609e0701080d0bf02520c0a44d0301036a0bc11d078e10664081080004eed4011cc77a0d0799d13a8758359da3b074c4cbd401c1144b9985e6f78700ae1048f60804e0ae0907320f3263c568a2b, 0x686a5dcb8dd10411410a805280c4320997a29656cbde042001da802398744ea1d60d6768070dd08a208018172c0371a1869068ef1cba9777aef9df9d03b074ceac1d821020138970e8cc470099330691ea2755e6779e8bde, 0x3bc17823a0f3ea0cc8e0a42044cc8b92d676c54a084f0000d013bb5004730e89d43ac1aced02131421c6e00e02e594b01d83a643418294670264110001b8ed4011d101c05cb01cc77a321df3bf3a0750eb06b3b4760e9827, 0xd88e13f13322e4c19da882826bd27b230de1a00041d821022049b476a008e63bd77cefce81de3564709991725aced8a9410be0020ec10811026053b50047540b80d040da8ea1d60d67600e1ab368d99251cc77aef9df9d0, 0x10e9d1162b129ee5c7d998132378531207501b11c1ab41e7d4198a420417d4c0a80d02d15f1482a693c2f80076a008ea1d60d6760ea81c3ea83e0ec10811026051ab368d9925241398744ed00e08a209debbe77e7400b937, 0x76a009209d53a8758359d80d88e0d59482a693c3400083b04204409814081b53b5004750eb06b3b07540e03404e730e89da042628019893a60eddea357bcb60d11a36bc6d120bbe77e740070172cacdc9e8ec1b8581731de, 0x34468daf41d82102204c0a77cefce80ec1b80380b9605cc77843a74458ac46d94f72e3ec4c8de14c481d40ca08a2089b8c83aa070068206d413d1485f3263554c2be1502393f8682040a95da8716a13c0041d821022049b4, 0x46a744ea1d60d67680704510409c43bbe77e7400b937190760ea83304a314100686d41791482a576358771f664899c5a9af4fc4cc471305f617c0003404eed4011cc3a2750eb06b3b4084c5003312760e983b77a8d5ef2d8, 0x3a66881a18a01c05cb29a366e4f4cc0991bc8b0903a81948d0760451040ec4396026e7542fa1020412cca18f0d0d494cb233642a047a9e4da9fc098b4454a183036a04017c0041d82102204c0a3566d1b324a76a008e63bd, 0xd6768ec1d3344378531207503280704510405cb296026e755081026a4358c78684d0c8c5408f4fe471431f56d404e0722a0c01e00041d82102204c0a3566d1b324a006ed4011d1398ef5df3bf3a009cea1d60d6768c49d8, 0x6d46acda366494ed4011cc006480e89d43ac1aced00e08a2081383b10eef5df3bf3a005c9b8c85f6a18d78a86489946b0a0001076081a9811026051ab368d992500376a008e89cc77aef9df9d027a0d0ef2b11b609cea1d6, 0x46af796c1a2346d7a0ec10811025df3bf3a00380b96566e4f4760dc2c0b98ef0874e88b1588db29ee5c7d998132298903a8468114411d509e17cc9878066094628681404713f1332607d8f088f09e0020ec1081102605020, 0x4d62d47080076a008ea1d60d6762080a01f22d1022be052374002fb3ea04c5000076a038011d1398750eb06b3b4760e999800629a08193238becfa8130f00001a02776a008e61d13a8758359da042628019893b074c1dbbd, 0x2c08d5731de3b074c43a74458ac46d94f7bce5c7d99813200cc4ad8344594d1b371bc298903a81948d02288226e3211c1d56bc13d1422748c9383c0dd096354c72ba4ce1a0541020660a9689b21c2050fb29923a13c00300, 0x4940381a1d102e594e63bd77cefce81371901b10297a0d0ae86a8b46ae7804d8e23943740010b16a3e8f707800107608408813028d59b46cc929da8024820d0e63bd77cefce80ec1b809ce89d43ac1aced0213140ec07017, 0x2ca68d9ba3410421d3a1201908a00a1605cc299cb8fb330ef9df9d07504dd270785f85ac0e0de44e108760dc3bc8b15894f3646e86e833310d45a2b3934a374003b5004750eb06b3b07540e04b83b042044098146acda366, 0x7bcb60d1165346cdc531207508d02288226e3211c22848c939e80140f0375800dd001075da8023aa750eb06b3b012c27c108109051c1cc3a27680704577a8d5233d0357024da36602e09c0182131274c1dbde5b06881a18a, 0x2eae3c7200076a008e61d13a8758359da01c114410172c104143298238384003b5004754ea1d60d67602584f83b04204241068731debbe77e740760dc04e744ed0213140ec070172c08d5731de3a621d3a22c56236c01989, 0x66e1144103b10eef5df3bf3a04dc6406c4710983c2fc028a1cba2052f41a15d0d51683adaa1412de80c78a3911687d0304a28e8200a00076a008ea1d684d0403f058036850fd10c1e20004d8e23943ac003b500475a13026, 0x29ee5c7d9981323785312075011441137190f400e00d040da8708a81c80518d0d55741a081174216a1c0a00083b04204409814081b53b5004750eb06b3b075425bd00386acda36649409ce61d13b400cc48343140380b965, 0x28bc53f1931aa638472670280006ebb5004754ea1d60d67602584f83b042044098146acda36649400ce89cc77aef9df9d004e768109893a60ed1abde5b06881a18a01c05cb29a366e4f4760dc2c0b98ef0874e88b1588db, 0x26e320f41e9034754ec06c84ca19308c11d4728e7105408c8c199af5607cc3c8e978c7704580076a038011d1398750eb06b3b4760e9bbd7bc8d40b96004e0844383b4e8e5c7d99813200d6c1a21bcb985322c24011441410, 0x3b074cd10343140380b965346cdc9e9981323782288210e8e2132f14fc4cd230e41161f90f1901ae654482691160020ec10811026051ab368d99253b5004730e89d43ac1aced00e08a208138033120ec43bbd77cefce8017, 0x3ea280d781c4547845a8785a0995288600f0001da802398ef5df3bf3a0778ea1d60d6760eac1d40883c3401c3c242c5a91d5643740041d82102204c0a3566d1b324a76a009208033a2731debbe77e740139d43ac1aced189, 0x31405cb29a366eef46f0a6240ef9df9d07503282288207621c6408b0f02a14326116822c0041d82102204c0a3566d1b324a006ed4011d1398ef5df3bf3a04f4531d43ac1aced00e08a2080b9371907611c1d51ba0cc852fb, 0x77cefce80273a8758359da312760e99a2068628070172ca68d9b93d1d8779162b11b653ccc0a67504dd1c11c1f2c692705f0be0020ec10811026051ab368d99253b501c008e89cc3a8758359da3b074ccc027006624d1034, 0x77cefce83a84081a20ec08813028d59b46cc929b540e01c6604c827312688c50172ca68d9b8de14c4806504510421cb00c80f02a02f8a04508a8128603dcd48771a90ba9b5148660be001da80283b04204241006744e63bd, 0x2c009c108870769d1cb8fb33000d6c1a25cc299163be77e741d42340683b0228dc47075427814116da8b9c0e4081a02faf148c40812814000ed4011d43ac1acec1d5820731dea350683b001a343a2768e9a2c1165cd0781c, 0xd81a03784f50c9846090539c13c003b5004744e61d43ac1aced1d83a6264070172c07560ec106d469e0702501a814ca08f53213c0041d82102204c0a3566d1b324a76a0092080e3a2730ea1d60d6768ec1d377af791a817, 0x26e320ea86c470bc499a4609e811918332e61f8d78e40bea1930bd32603047700d394738f72880f217c003b5004750b938e04617c0041d82102204c0a3566d1b324a76a008e61d13a8758359da01c114413bd02e320ea9d8, 0x77a0d07600e3a205cb29603a8758359d83aa094301ee6a43b8d485d4da8a4330790005cc3f10a50c1e00041d82102204c0a3566d1b324a76a0092080e3a2730ea1d60d6768ec1d3330ef51a84510409c1d88777cefce8017, 0x64f51a0c85680d0760273a8758359da3126296325783b042044098146acda366494760e99981321144103b10e8e0ea85f0f0811078680de3e40e0a050c8a83ca430be0020ec10811026051ab368d992536a81ced4011cc, 0x10409c43bbd02e320ec1d583b042040332e81fc129ed4c43b83f80076a00a0ec108109060480e3a2730ea1d60d6768ec1d33301151c1d50d01bd028332e0071e82f12669182784f000ed4011d1398ef5df3bf3a00380b937, 0x100050003b501c008e89cc3a8758359da3b074ccc09908a2081383b10e05cb04102e05cc3c2985e264c3c00076a00a0ec10810904e63bd46a744ea1d60d676807045470f41082460fe1fc003b5004730e89d43ac1aced00e, 0x3a60ed1abde5b06881a18a01c05cb29a366e4f4760dc2c0b98ef0874e88b1588db72e3eccc0de14c481d40ca4681149b8c83ab076081ab81109a049b4814d99250144aeb195a05f09613c3f81c0f02383f2ef0b006d0a371, 0x9ced4070023a2730ea1d60d6768ec1d377af791a8172c009c108870769d1cb8fb33026401ad8344379730a6458114410dc1910407f973084d1914a270b813c0000376a008e89cc77aef9df9d004e750eb06b3b4084c49d8, 0x10e0ed3a3971f66604c8035b06881a1a31bcb985322c2403291a0ec08a208c498a1907561341d82013d6d20f2140ccb98245e2dfdc1227352698b905831ad850ea160ca63c0da2b73a860248490008a1138630b00011e814, 0x44e8f42741282800ddf3bf3a0624d1034314594d1b3727a114b01373ab076080332e6841bf95870410cd4c160b01054caf464423c7c2ef09e0011e81409d049da80e004744e61d43ac1aced1d83a6ef5ef23502e58013821, 0x13209c019a206868cc498a10e05cb01d584d076083620bedf5c11a834e199158464380c90f04473a121e82175e206c4829a0c6001da8023a85c820a1c0be001da80239809ce89d43ac1aced0873b074dde8de01c2080b8c8, 0x5b06881a18a01c05cb29a366e4f4b00874e8e5c7d998132379730a6458480652341d8114411371907560ec1058cad02481c0188a11381309e18c258427a0dfd789930ca0011ec1276a038011d1398750eb06b3b4760e9998, 0xc60ccb984f420dfd8d0d60866a447a6809e001da80e004744e61d43ac1aced1d83a6660138033447560ec10096109e837f5e264c3c00047a0502700376a008e89cc77aef9df9d004e750eb06b3b4084c49d83a60ed1abde, 0xca8f40a04e006ed4011d1398ef5df3bf3a009cea1d60d6768109893b074c1da357bcb60d10343140380b965346cdc9e96010e9d1cb8fb3302646f2e614c8b0900ca4683b02288226e320eac1d8201240e00c45089c09878, 0x4a4780291bd02601145952008001da8023a2730ea1d60d6768ec1d3132ef4138de3ab0746b04332823d3407e000ed4011d1398750eb06b3b4760e989977a09c6f00e10405c641d583a0cc1221044e3582199411e9a031800, 0x3ac1aced1d83a68b0903a81948d4070172c04dcea86c8208e20e9ab700a64022bf16a9182932437ad98768a73940100041d82028dc003476a008e63bd77cefce80db3a20380b9373aa750eb06b3b01b11c1ab0e054c83a4e, 0x66e3b06e3be77e741731de56237853120468114410c84707561341d45089c3f1f64200a8021a923ad19bfb8548c04cc71a8324e1d0e2170a60c80db650882414d0040007d801bb5004744e63bd77cefce813d06809ca79d4, 0x28138070172c021d3a3971f68b06e4100c60100634641e64c020008201941a02776a008e61d13a8758359da042628019893b074c1dbbd46af796c1a234613daf0874e88b0070172c0e5c7da3d028138318c58246604c965, 0x1bc8b041189314370641d50ca13daf0040380a81982444e0a43f3820501050e804000ed4011d101c05cb041068c83cc982a0000d013bb5004730e89d43ac1aced02131400cc49d83a60eddea357bcb60d11a309ed7832a3d, 0x3e22cc2980076a008e61d13a8758359da04e0844383b4e8e5c070172c0b986e1d88200a814ae96fe4702780047a0502741276a008e61d13a8758359da3b074ddebde46a0380b96004e0844383b4e8e5c7d8035b06881a1a3, 0x10e0ed3a3971f6b60228821b8194c6b780fe0002337d0ca105a2231016194000230508c43280047b049da8023a9041bfb823260a020a1c0c60011ec1276a008ea1d60d6760eac1d8200cc14a106fee08258d62380a0209fd, 0x47a052093971f6264c49a22ca68d9b9d584d0402781c02614c3198e6c41991587f4380a0190b443c7c86b84f000ed4011d44387f41411b6fa0a00023d029049da802398744ea1d60d6768ec1d377af791a80e02e58013821, 0x4fe8f609099820811b105f1f2de1c10280cc19515813000ed4011cc04e744ea1d60d6768108873b074dde83b46af796c0de01c2080b8c844e00d1a2742408a0b02e614c0d1df3bf3a03b06e18a3bc8b1588db1940113fa56, 0x4730e89d43ac1aced00e08a09c1083b77a8d4ec1d37bcb60018172c0b98530874e8e5c7d8141bc20864227068628c49a234613daf1d50920703c2342408a0b2b37026ef9df9d026e661d43191d8370ef22c56236c65004, 0x3a2750eb06b3b40844383b77a8d53a12001c05cb02e614c0d1df3bf3a03b06e18a3bc760e9a2c56236c650044fe8f40a04e825051ef3971f66616c0de7501144113719089c27b190260a4ac38282c1057a31d1f0010003b5, 0x3a2758ea06b3b0768e9891102ef4678e065ace0af81300009dda802398744ea1d60d6768018213120d0c503b10e370070172c0760e9bbd47a8d5ef2745b0e5cd19a21f6050270040180902482a6bc010003b500473001827, 0x1c02640a0040000381a3b50047440b9652c0731de8c877cefce81d43ac1aced1d83a609c6f1a34b2ce00990d72eea04c814026000e7814028001de83c54e21c8993e20652d3c0cd278adc0a0006ea04c0980017c078009cc, 0x3a20380b960398ef5df3bf3a0750eb06b3b4760e98271b80844383b0440109aa944e81d84ca97754c1c020001b8ed4011cc04e744ea1d60d6768108870686280708200804c1d8172c0ef4643be77e740ec1d35b0d614bbaa, 0x4ea085e8224ea31c978ef7b296439822000dd4e782717a038009d63a8730e886b77c33cb01d83b4efd2d9d378036063bda4e62e07e3d90440000bbb5004731debbe77e740e89d43ac1aced00e52eea91a8c6042001da802, 0x398744ea1d60d6768c503b01c05cb29603b074d96b3852e674d1ad95e6f7c1e00076a008e61d13a8758359da01c22414029000dd4e7827002730e89d43ac1aced3bd22a5f58b022050000e7b7576a004e63be77ef00e880e, 0x3a8758359da3b074d5498a3120a41805066e0a40001726aed4011cc04e744ea1d60d6769debbe77e7400213c01c3209b8cd55221c108290066241a18a0765b0b29d83a60f04c998348c599bbdf346bcc1480006809dda802, 0x27805cb29373b074c4383b3121241e198348cdcd1b1c5e6ea81e00076a008e61d13a8758359da01c0a4413bd04e01066817190760e9bde21a96424800006ed4011d104e010b61cc77aef9df9d02783340703402e5949b8c8, 0x17a17c001d77a214c001e73a44f02780076a008e63bd3a209c020cd77cefce813c078f44070172c0750eb06b3b4760e9ba87549d56c8990920001a00e76a008e61d13a8758359da052608be84500609c0216c77aef9df9d0, 0x504bd413160443bc5e8824b20880037539e891b782804e7100f001398ef5df3bf780744ea1d60d6768ec1d317e40c9112c4b617c668de17a3cc490731049d179adb26c57caf19732c32152adf2f84112582800073d4025b, 0x398ef4113d404eef9dfbc00e8744ea1d60d6768ec1d312e21ce201e19e3813aadd5ea4d86699732ca983e97b0c6001bab6f04e710009d1398750eb06b3b4760e999629a0a00037539edbc13a24002730e89d43ac1aced3bd, 0x448004e63bd77cefde01d13a8758359da3b074c3b88a1342b8528aa4441945f9220be17c0037539e078009cc77aef9dfbc00ee744ea1d60d6768451d83a626911224154295b782715c4bd410ef17a9643280039edd5b7801, 0x10e17ce201e448760e98654ea4f8b7160558ae0c597d29252985b302f836494865000dd4e7b6f388078009cc77aef9dfbc03a2750eb06b3b4760e99362be579ebaa627c540be17b4f6cdc601161be1940037539edbc1381e, 0x780c06d04f0a214d110650cc001ba9cf6de004e63bd044f5013bbe77ef003a1d13a8758359da3b074c4b88703c8903299733abcc5c10e1f8aa43280039edd5b7801398ef4113d405018c13bbe77ef003a1d13a8758359da, 0x12671042bb516c0d40f8cb1b41cc3b0780520f03e8536229d43f8800007a8e6b970fe000f517d0fa000eb9d23921e0001d746a1d800066448dbc0b8a115609c6d04f56e1cc002016deed41381e4481c84188410c12402029, 0x3c24dda8b603e32c1127814a29d538a000075cbc0a70007a94b8a5000dbc139c410a0d5da8cb03c22c400040fe0f588891140000f5189122000f5250116000eb8f3114000eb831062000eb8de10200100b6f04e07912017, 0x6a21512017156284400040f0adc453b519601c3a893116280570b44f22e05eab1116000f38db17a000eb8e0170000e69ea1682d00008712ec285a00039a2b857000402281b78273880d442a2402e2ac508800081e15b831]
private def c_0_3 : List Nat := [0x4e710428351000103c2b71020c4458a00fa2d010aa50502f85fb37100000f53bc17e001ba9cf03c890e63bd77cefde01d13a8758359da3b074ccb99d5b0bcc9b0fc6382f8001ea48a2d0001ea316280002016de09c0f1c4, 0x4b20a41e03018a14429a220ca0d4001cd3ce1d0628003ae8d0600003ae3c845800402891b7817142078498ab76a2d8139c410a0d465ab303e1d83c0040520f06d07d0a6c453a87f06a00100a246de05c5081e1262adda802, 0x1ef038068dd00105529c171b8000eba231b2002094131b00001f05a256a00678003ce7786580039a434638000cc891b78171422ace22a555432439000402891b78171422adda8273880781aab41163015987210621043049, 0x6deed4011d63a81acec1d50968900b8a104e19855ab71021cc5b07d6626618e0c70620784981f83a365180d20909f17689f1c20011236f76a1f4398023ab076081ab8110880ba3d1b104a11a418146d06ca306cc9286e36a, 0x1c80010082f6de09c0f22402e24c333b516c07c508ab56e2043987d6626618e0c71ba0c4020023ac750359d83ab0760840847b0987080807213a0a40b819035b537f2b0e08d4c1634c275c33845026a00511e5dc02000201, 0x1a40307b8470bc020002016deed4011d53ac750359d806632ce20c944805c508270cc2ad5b88163831c4583103c24c5b01f0d90411c41d3568f42700c4800b5921bd4883903794550839000204626aa0710f41a2bdd07118, 0x3c027837b4d62611d208d21a4000f39cd7a43480020105edbdda87304e199120171562855b88116c1f5988b8388325538cb330c7063a553480784981f06a008eb1d40d67620ec10810021081f623e3e8722418123651840a, 0xe609c3322402e2ac50ab71022d83eb3117071064aa71966618e0c74aa0784981f06a008eb1d40d6760eac1d8200206904b41e7d41991f3c227c3831469c0e424230010001008b8004758ea06b3b0756042103ec0cc8fa0f, 0x5edbdda8023ac750359d83aa0720ec108108f4fa8f923e1211700948302c2740c81ada9bf9a9700a144f848000dbdda8023ac750359d83aa07107a2402e2860ec108108f40682409cc8204c0a6d4080240004020bdb7bb5, 0xc202c1185b41adf47504a34c4797d04a000df54189d1d40021237c84a3480020105edbc023b5004758eaa2402e2da0ec108108f61300948302c27414819035b537f2b0e08d4c1634c275c33845026a00511e5dc27c00201, 0x3ab07608408845098e20510facc45c198348c70638304aacdc6482e54eb7c6583e19e3740404809627c6ca3001a11c6904a6f06987540a6fee14d39a8642e74a30080010301005e6d43a80020105edbdda8023a87580bc26, 0x5edbc398040cc8900b8a103c24c55bb516c09ce22b703e0c4458720a21f4040481229e01e8a7196a01538a5010000f51cd10e1200020105edbc1386644805c558a156e0c44081e126ed45b01f0e60101a8023ac750359d8, 0x6de1cc0222402e2adda82703c9643f93519e1f41e83d0007a8948cf000dbc3980444805c55bb504e7100f09113e33d2c83d26a1f44f80003cdbc1389f3882444508b55e33c001ea31427c001e70c8190001e729e12800201, 0x1d6000eb8ec0c8000ebbde0940010082f448dbc0bbb516c09ce201e0cc1cc040c50941904f8eb19228063051026cc45c0f154e9e0658080007344c8f100079ceb9d218c3180036f04e7100f22407a2284587255e14475800, 0x77cefce800e02e4dc138042783346404956e8d41e3d12c0760e9ad91329d5cb9986380a4be8e05588f60804e018d190782a0b8c6514945084c4c1500039a25c7e8003a479d7b0fb000734650f400075c758eb0008d5ef2d9, 0x26e32024ab746ab64d216c068594cc31c346d598c82908abbc4ca7572e5f4702ac0c2df5bc144046c483080076a008e89cc77aef9df9d001c05c9b9d43ad098d315571e7d0308f863a184003b5004730e89d43ac1aced3bd, 0x78f44b00c8092add1aad9330c660ec10811026051ab368d99250994eae5d8e0292fa3815623d08437209861082df5bc144046c4830800006ed4011d1398750eb06b3b4760e9bbd04e01066bbe77e7409e03c7a20380b960, 0x77cefce800e02e4dc248042783341e3d12c03215ba355b26618e1a30066904c8e00525b0b29d5632d59dd04b0c21542385e6d50381280d420184003b5004744e63bd77cefce800e02e4dcea1d60d6768ec1d304e0106693c, 0x1901255ba355b22653a8ca4f636c018292fa38156150330c711a0ec304755b51a731d0390202501a1743435259c408d90ee56ab44a28fe00107608408055026051ab368d992503404eed4011d1398750eb06b3b4760e9bbd, 0x1d8114411d50d88e07f05e35264d07a040381a0a2ab549e408a01515d6d148291850c9f05405e00107608408813028d59b46cc9281a3b5004731debbe77e740071d102e5941380419a4f01e3d12c0750eb06b3b4760e9937, 0x20a4614327c1503f80006183b0420402a813028d59b46cc929da8024820d0e63bd77cefce800e3a205cb28270083349e03c7a2580ea1d60d6768ec1d326e32024ab746ab644ca751949ec6d92b72e00c1497d1c0ab0a8234, 0x23e414998fe00107608408813028d59b46cc929da8024820d01380e3a205cb29cc77a01066bbe77e7409e03c7a2580ea1d60d6768ec1d326e32024ab746ab644ca751949ec95b970525f4702ac08a208ea86c35254526b45, 0x368d9925241398744ed00377aef9df9d006809c020cd2780f0070292fa74de88172c04dc642b746ab64702ac3042651a0ec4ea3297b3ac2ca9ec6d950330c70d20450d88e15aa4f204500128fe59a3b95dabc31e6bcfb2fb, 0x3a8758359da3b074c9b8c8092add1aad91329d46527b25600c900292fa381560451045b0ea86c4083f9dd145520b3437a861f24cc828c139c30400049054810343b5004750eb06b3b07550781c0bc1860ec10811026051ab, 0x54001da802398744ea1d60d67680702908a20813bbd77cefce80042783340b9371907560e9f601a04543abb0e03f80041d821020154098146acda3664940d01380e76a008e88172ca731de80419aef9df9d02780f1e8960, 0x8335df3bf3a04f01e3d101c05cb01371901255ba355b22647005e4521860ec108100aa04c0a3566d1b324a0685953a8ca4f636c958032400a4beaac2a08d0760451047546084b326b346a8ee4aead4472861fc47c98133, 0x49c3e5dd145512a403785e000ed4011d1398ef5df3bf3a00380b93709209c0213c3a8758359da3b074c6683c7a2580642b746ab64cc31c132382080610bc8a41518e02083c1500076a008e89cc3a8758359da3b074dde827, 0x828350b832086879ce99563410c003b5004744e63bd04e010669d43ac1aced00e0522080b8c805489cec20f0208101a16577cefce813c078f44b01d326e1255ba355b22653a8ca4f64ac019202fa381560452d90411c246, 0x28ac642f00076a008e89cc77a09c020cd3a8758359da01c0a4410171900a913bbe77e7400193c0785f4ec1d37a25809b84956e8d56c8e0558540cc31c3487560ec108108f61320f4080700805e483049bfb82352514d300f, 0x38840fb3d005a47c308fa648a184d9886ba184001ca3963447111841c184003b5004730e89d43ac1aced3bd77cefce800e02e4dc138042783346404956e8d41e3d12c0760e9ad91329d5cb8292fa38156198820dfd89993, 0x268ab55d9882d6d15971a50ce0020ec1081102401bb50047441396c398ef46680e06805cb29d54207d81691f6b6780338a84d019c0041d8206adb33b5004754ea1d60d6760259cc3a276807045104ef5df3bf3a005c9b86c, 0x44eef9df9d026e1249e1d3078f44b02b746ab64cc31c08417a04c0a3566d1b324a4709052704548c754258034682653a9204500d0b28ca4f64acbe8e0558608762f6346e5ca81a42d86a4c984728ad59159ed1dc18433811, 0x2c0750eb06b3b4760e99371901255ba355b22653a8ca4f636c018292fa381561824683b17b19863868ca81a43ab0740893455ac9c1689b00107608408086ed4011d43ac1acec1d1398ef41380419a7680702910405c6402a, 0xceb34774098146acda3664948e120a4e08a918ea84b0068d04ca752408a01a1651949ec95aac3043b17b1a372e540d216c6ac185a89b2136841ad82d0c20001a3b5004731debbe77e740071d102e5941380419a4f01e3d1, 0x4ae2394311f3ec07008b5136426c16ace55a5181500064e9ac3809b0010760840876a008e89cc77aef9df9d001c05c9b8270084f0668c8092adc219d43ac1acec1da052208152273a60f1e896046ab64cc31c084178be8e0, 0x78f44b01d43ac1aced1d83a64dc6404956e8d56c8994ea3293d8db25600c1497d1c0ab0c12341d8bd8cc31c346480a81a408a20a082383ab074d5c080548a1138430961082f4094826d20524649cd992506759a3b8308d5, 0x77e7400701726e1240213c19a0f1e8960190add1aad9330c70d18031329d4900ca0525f4702ac3483b0c10822d85949a146520d584719331c9854f0ee364b4821800068ed4011cc77aef9df9d001c7440b96504e0106693c, 0x1329d46527b1b600c1497d1c0ab0a81986386911a0ec83b040d5c088126d2050686cc92821ab5634354c72ba0860020ec10811026051ab368d99253b5004750eb06b3b0754150330968400e20506809ce89cc3b474ddebbe, 0x5b26618e1a3006690148822d85951ec1d82012d0820508613812227084dfcc9b196ac4d00180076a008ea9d43ac1acec02a06612d02834398ef5df3bf3a0038e88172ca09c020cd2780f1e89603b474c9b8c8092add1aad9, 0xa224c0f8640ec9d47a0c00fa2e1560fb05c330d20ab038034fa8201f247db53235746bc772883dc1c00700076a008ea9d43ac1acec02a0660d0139d1398768e9bbd77cefce800e02e4dc248042783341e3d12c03215ba35, 0xa70760806f28a5207c8795121080020105e891b781714304191afb1f20d00020105edbe0ec108108f43c02976a008eb1d40d67602502744805c5080409e1245b03c1b414c759986383f41502409d026051d506600ce201e, 0x4e8900b8a100813c248b6078368298eb330c707e82a0481380f09303e1d93a8f44f64ace20cc0c8300ea8ab83b042042ba50c3b851a6b4ca180218004028f43c02976a008eb1d40d67602502a0481381e02700813c6d2ac, 0x813c248b6078368298eb330c707e82a0668420ec108108f41482409d0260500303c68c3b09303e9d47a1c43482e0fa8436d4040ab40e0aad583005d11ea7c218003ae1542a800402dbd1e878052ed4011d63a81acec04a, 0x1fa0a8198033880781485112607c320764ea3d06007d170ab07d82e4f64ac661a41570760840847a0902740901c0d0161af4541082191f3c21c0519ee0f23b95d00e000805b7bb5004754eb1d40d67602507804e8900b8a1, 0x1e105a3a160381740023d08504a0a02709ec71da8023a8561c141601e1058e9f41f010c0041d8206ae044098146d1253660840010082f6deed4011d53ac750359d80941e013a2402e2840204f0922d81e0da0a63accc31c, 0x1981b208238157074d5b696cc910d68ed3dc518382ce4f40443080004e13c6d2ac76a008eac1d3dc518382ce3c20442f0006de8f421412448ed41487d008008eb1d40d6760ea81716d0760840884502c6940d6d4dfdc11a9, 0xd01c1028e311ed742f0003c2a1c088680006b476a883dc1c033800402dbdda8023aa758ea06b3b01283c02744805c5080409e1245b03c1b414c759986383f4150333880781485112607c320764ea3d06007d170ab07d82e, 0x805b78350f00101e22476a0a43e81716c09c278da0a63ac5c0ab3883003b01e1261282481f4ea3312b0023aa758ea06b3b0284cc31c1fa0a8198f44f64ad1885e0a2191560fb05c1fe0ec10356184de987372db963867, 0x4e010278da0a60784984a09207d3a87f1423accc31c1fa00c011d53ac750359d80540cc7a27b2560d4559c41803312b00e462690148510c81f45c2ac1f60b92002c068174214100bc184851873727d40816a6fed40db05d, 0x1562d813c1d820710040760f0128600640080a41e0491b413c2887d0a607c75a75170660d20cc1e8ab18e2564f63ec7e9a32560b81500301c8c52002c06810c081f56b447c2e808000804178080f01d91236f02eed45b03c, 0x7a000668de0760f4003315ba0ec1d8000cc891b78171422ac13ab707a3141a000448dbc0b8a1156ed4139c41401f4070b4042aa89a88b1801940700039a7a84480e000804178356deed4011d63a81acec22402e2840f093, 0x77aef9dfbc03a2750eb06b3b44387e3080ce001ba9cf398ef5df3bf7807456c2f326c3f18e061000748f39cd5c01780020101c8900f36f02e24dda8b604e7101a08a1160f4218f14f6174001e73d456c218003d4748eb83d, 0x488d81641a8361e4001cf398744ea1d60d67691236f04eef5df3bf7801d0439d83a625c66bd40ceb6c9bb081043220ec108108f5e0bc2034f192e25a1ce16d20c146f2e0a0b4180d0000e63bd3a88991185b0b6000e79cc, 0x19af5033adb26ec20413c1784069e325c1909682da4147b0520ac162b069ce217b0c22b51c1ab3aa1b03427d1cc97c3cb83072024fb21016a0ccee1f03da2c41187b46ec84de868001076081a7351098d341973a6a56541c, 0x5b63209b9602cac213aa7b1045f4c11362bc4112d2b166e16c342b3288f2cf59df0460c80da286a68441583a0f30bc7a801000f1935079000dd4e7b6f83b04204224398744ea1d60d676813bbd77cefde007410e760e9897, 0x34e399c18090a40e50835b066159651f24560c8238464380a00037539edbc009d1398750eb06b3b4ef5df3bf780f05e101a78c18d2e1a8790f28ec1d304e0884b8747a8194668be3883c80f0f305021c5685f76c89030867, 0x3a82da1303d1703c4cc05e54e9e06383018a374008e9166395beb7805002c119f4624350a231b05600100b7d03c0c063b6f76a3c45c22402e24d3c8950e60103308001c008eb1d40d6760ea8a1157076084084648f120857, 0x804178730cc200072246de05c5081e1262adda8b604e7102f85d1223246802e18c9e42892b056add648c517004d6e82b0008041781e6deed42f9c41001746822402e24c1727917a09c958661923181b8910e602007002, 0x569e40a00039a2b4158004020bc3308001c8900f36f02e24c55bb516c09ce202b14a0f82a03707a2e0789a4028b7c180140007a8e91e739a0500a0006de7102a01e07c1991201714224c5582756e0d0628d04b29e47a037, 0x3c42400580001603d1880b0002011201e6de05c49b1b6ac288aa834000ed4011d402edf5bc00b04683589192288c6c118004020bc4000e448079b7817126ed4139c40cc050538cb14ca9c5287f19217c1a03111422d40043, 0x1fa0a81980303c24c0fa751e89ec5e92b346200070b85587106607f3480a40441d0460d0c68a452002cfa2161660700d2103c823c05800034f180d0003a4764f501a0340010082f6deed4011d43ac05e1301b016bd08f1f7, 0x100020070ab83b0420423d04813a04c0a0163606e4156d469e0700d4200dd8db560682886181a4c002c001941acb381b8004020bdb7bb5004754eb1d40d67600a04a0f009d120171420102784916c1d81e0da0a6b64cc31c, 0x76a008ea1d64480780b89383ac6dab17a14406c6193242a7ac1901a00080417b6f76a008ea9d63a81acec0140941e013a2402e2840204f0922d83b03c1b414d6c9986383f41503303c24c0fa751e89ec5e9a33886905c029, 0x100503b0780940101e0491b413c2981f5b29d45c1983483307a31c4f63f4d18bd05400c1980b47e068522900fc8400e1f523e0d10c2000364790b1df11a0200020104e3f5da8b800475a130d7088654482690680004036f, 0x4020bdb79c404e0205e014008020001d22d80500020105e891b78171422ace208001002c200290f0210392a5138325848080007344900b000804178806deed4011d63a81acec1d544805c5081e1262ac5b02784d076081c4, 0x574c8c771af3dc9943802f000805b7bb51700504000e004750eb4260340bd0e83243e35cc819559e068002016deed45c01410003a0e98f06e0bc0020104e3f5da8f1170634468d43249980d0006de09ce20bc0280100a000, 0x1269ec958554620bc06834000805b7c1d8210211e878052ed4011d63a81acec04a04e8900b8a100813c248b6078368298eb330c707e82a04813a04c0a3aa0cc0187d170ab0e207603c24c0fa75198690600ab0403a9b5145, 0x2888240880076a008ea00f31a8581b800402891b78290800f0138041b405dda8b60e61283b04f0a6b64041985de28424b1c004754eb1d40d67607e82a06671078a7519807828864028200070b85583007a0fb05c9f80d035, 0x448dbc1484007809c020da02eed45b0730941d8278535b2020cc2ef1421258e0023aa758ea06b3b03f4150333883c53a8cc03c144320141000385c2ac1803d07d82e4fc0681a80383b04108205038520a303406e045cd992, 0x4480780b8931568f4fa93025c4cdad04e05809121834000805b7c1d0081cc250080eced51201716c0f01384f1b414d6c9985de044ca0a1092c70c78fd006008eb1d40d6760eac260380d01bb9b350e74c801243004800201, 0xc80504000e170ab07d8fd05400d779d50663302002e4fc06a0e81132863dc012b11ea28093520680401ac104702ae0423d4649192085209d04a0a3822b01600784182cc894e06e01e0000a36f76a008eb1d40d676208238, 0x22650c7b8025623d450126a40d1670351570420423d02003c1204e1dcae93086f01e00100b6f76a008eb1d40d6760020080521cc3b1c41808900b8b60940f01384f1b414d6c9a403c2842499863868c788934ea3d13d851, 0x4544cc161305f600c00201010dbc148040e61d8e20c076a8900b8b60940f01384f1b414d6c9a403c2842499863868c788934ea3d13d8510c80504000e170ab07d8fd05400d778023aa758ea06b3b00cc6604005c9f80d41d, 0x3b075512017142078498b604e8f60e9c40100101483c1b413c398400a214c3b04a1801916c8491703c4cc1a45589d577b1c1983d07ea7b1f60a80192b05c0cd3f01a06a044c799411ee01450126a403c2aa3105e0903004e, 0x4f0040788100007a81d810000891b7817156ed40225908003c10822008000e68a901e00100a246de05c5582703c0100a08001ced40107f18e33ce081313ed7c2f0b8008000f390800800100814100039b7bb5004758ea06b, 0x3ab075080f709638447ade3c24c00980008507608408813028100ea6d4514c9b20024000f50e8020001008030f01cc420141000391236f02eed45b027388010408311161c8200100222943fa80008000538cb54e04400201, 0x9669cd432173a51806800402dbc1384818a8900b8a11faed4398141000385b331330c20011d583b042044098144cc0900d04a04c06800402dbc1384818a8900b8a11faed4398141000385b331330c20080023ac750359d8, 0x1c710398271fa8900b8b6090cc4d201e18a284cc3080a224d8e03066e324088ae0560b93c83e18e07c080dd0022f5888ab56e0c45c0023ac750359d83aa8f61341d8203651302334c3941a80d09c030120620b883da6b85, 0x222b81582e4f20f86381f020374008ab56f098748e50500040020147a138138c5090c447eb3176a008eb1d40d6760ea81784d07608023018090311a613a83cc988e6fee14f19a735006dc834f04c030002016deed40a080, 0x83b04204241108758ea06b3b0756133826fa69cc9144706c48048390648410ba0a06606ca407040c79838812000805b7bb5028200070030f0210e207304e0107ea2402e2d824331348078628a1330c20288936380c19b8c9, 0x18e0f86e80c0020d4091a601469c0989e4648f42706c4706ad081f60660b40d32437a924981e01c804c0041d820520a320473a64cd43850340001c99470004c003846fe0281d1453268610581c0e2864f308f014001da802, 0x34c029b501301302c6940d00200100b6f83aed4011d50061e0398270083f40a08001c8900b8b6090cc4508c51086618e0083886900f3080a224c1833705cbc406c1084c758ea06b3b032588c084820405702b4f22f40f811, 0x402dbc1380418a8907e84802000c3c01e02e24c423b516c07c5087302820007331330c20e21a40a2c7018337192044638ae0560b93c83e1ba2f4042f1622008eb1d40d6760eac1d8210221123d84c0352084e0180041a812, 0x39a7a83e009000734f386d008000ee9b036670dd09c276871dcc9c6006001008086de8900f1c404eed40b8b61262840a08001c00c3c0840e6010240fd18a0ac57010662660d231c61031c1805166e0b93c83e0029f400800, 0x1922fd7780d5d82b00580c4eeacc5080e0007a8e915701a00100801008014df1bf358020050850ea01c5daf1160b540603f0162853b80a00075ce90c201800100801008024029be37e6b00430305cbc4ceaf26362f405000, 0x37c6fcd60080080282809c01c0244188410c4a8b100d018010001d756aad07800d0008040700100a6f80509c0a0010049bf010c04528c901aa8c060090008040080537c0285b8500080240180237e6b00408500e2ed808a5, 0x1c9f41b26f1640405e29001c000e91ae020001008012d202402005006008df9ac0102941f00a01c70449a7001c000e6ad64e426807000402004029be0a86fc1f0080a00c17900a00079ce91310120010080100a00ce2802, 0x4fc2dd78af233a008002010080040280338a6f8d60084fa2e805aef6341400880040201000805006714df1bf3580204188410c0413e96201802c06b1a138030001cd3a479c0a8100008040200100a00ce29be37e6b004009, 0x172010029be37e6b0040850ea01c5da7e4e22e85900907e2505825713801c001d71a601000201002014df1ac0100100700210a1d403a7e17402d8caf10a000800201008004028030046f8df9ac010030088a507c150051c1, 0x5449fc4188410c0400600e12a044092b14ea32c060003a4564090003d41e8088003d45d8070003ae3d8060003ce1640580b00075cf5038758aa805800402004010b9008014df1bf3582512b8961380585800a00080400802, 0x12cc24068510263ec0600039a79c3b81300079ca58120007345781100075c778100008040380100a6f8d600c1a02dc0780c0007a8f39cd0d403c00201002014019ac01e6fc5904017401c010b9008714df00801402c1fab4, 0xa6b002040174030b48a50eca9406800402004060090042e402005006714d60084fa9c03b0ab4aa0100020100e004010b9008014019c537c6fcd60080189f4528830ec15150a554fc03856094156040680b7022a9c0e812, 0x3a4734029be1a66b0263b137e5910108c0b411552a9772e668031ae1549c801000402004029ac37e6f803804164008050d016e03c00800402004029ac0081005d00c0120085c80338a6f80400b01a9bc268bc00400100801, 0x6008001e73d4734df1bf3582a83527f11000c001d73ce748e69ea11834c029ac098115d88027545a40aaa2442008001e73a475cf51cd11834c029ac098ec4df1bf2c8808012353928d07619a2403292b80200075cf39ea, 0x63090dad40a00c18d80300079ceb9cd3d4014df8c42d26f9d5ba835816826045762ad1092a21be0e03e221006954018003a47a8e69e73ae014d61bf0b413022bb137c34c46002262a88b2221750ead5a0381888492a8df, 0xd28d55280700079cf51d739a014df1ac7621142600b0046fd6a806130018001cd3a47a82d0454e2b8c3e1ae2ca920030003ae748f39ea006014d604c7626f8df8c2262590020003ce748eb80200a6f8dfbaa7565a40c8c4, 0x91200300000500802004000f51d73ce014d63b108a1300122143680951002000748f380400a6f80300227a008001e73a475cf5003004014d604c08aec4df00619c01d553de0d2a94010003ce748f51d727a061552d4, 0x280240000601032403000004014e200800001c04009008019528060000184200600000c00809012000f384c01200001801010020001d7762020000060f001c0000400a0a403000004dbc02800006004020040007a822804, 0x18040010128040180f0020000200700c004048020ba0040000500200def80100001c0200200a17c0200000aed402800008014108040000290080813802000007008024010720140000480210002400002]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 480904 1248032 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1305 95 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1248032 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 513456) = true := by decide
private def ptags_1 : List Nat := [0x56471000524710005e2710005a2710, 0x5a67100056671000526710005e4710, 0x524810005e2810005aa710005e6710, 0x56681000526810005e481000564810, 0x56491000524910005e2910005e6810, 0x5a69100056691000526910005e4910, 0x5e9310005e9210005aa910005e6910, 0x524618005e2618005a2618005ab310, 0x56661800526618005e461800564618, 0x5a2818005aa618005e6618005a6618, 0x5e48180056481800524818005e2818, 0x5aa818005e6818005a681800566818, 0x56491800524918005e2918005a2918, 0x5e6918005a691800566918005e4918, 0x5e9318005e9218005aa918005e8918, 0x524520005e2520005a2520005ab318, 0x5e652000526520005e452000564520, 0x564720005e2720005a2720005e8520, 0x5e6720005a672000566720005e4720, 0x524920005e2920005a2920005e8720, 0x5e9220005e6920005e492000564920, 0x524628005e2628005a2628005ab320, 0x56662800526628005e462800564628, 0x5aa628005e8628005e6628005a6628, 0x56482800524828005e2828005a2828, 0x5a68280056682800526828005e4828, 0x5e9328005e9228005e8828005e6828, 0x524730005e2730005a2730005ab328, 0x56673000526730005e473000564730, 0x5e9330005e9230005aa730005e6730, 0x5ab338005e9338005e9238005ab330, 0x5e9248005ab340005e9340005e9240, 0x910620108906201005ab348005e9348, 0xb9062010b1062010a10620109906201, 0xa146201099462010914620108946201, 0x94462010b9462010b1462010a946201, 0xb4862010ac462010a44620109c46201, 0x89882010bd862010bd462010b506201, 0xb1882010a1882010998820109188201, 0xbd482010b5082010b4882010b988201, 0xa44a20109c4a2010944a2010bd88201, 0xbd4a2010b50a2010b48a20109c8a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd4c2010b50c2010b48c2010ac4c201, 0x9c883010ad2220109ca22010bd8c201, 0x91ca3010bd883010bd483010b508301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xb50a3010b48a30109c8a3010b9ca301, 0xa44e30109c4e3010bd8a3010bd4a301, 0xb50e3010ad0e3010b48e30109c8e301, 0xad2230109ca23010bd8e3010bd4e301, 0xb20c4010a20c40109a0c4010920c401, 0xbd8c4010ad0c4010b48c4010ba0c401, 0xbd904010bd504010b49040109c90401, 0xa24e50109a4e5010924e50108a4e501, 0xb48e50109c8e5010ba4e5010b24e501, 0x9c52501094525010bd8e5010bd4e501, 0xad125010b49250109c925010a452501, 0xad2250109ca25010bd525010b512501, 0xa25060109a506010925060108a50601, 0xad106010b4906010ba506010b250601, 0x9c52601094526010bd906010bd50601, 0xb49260109c926010ac526010a452601, 0x9ca26010bd926010bd526010b512601, 0x9a507010925070108a507010ad22601, 0xba507010b2507010aa507010a250701, 0xad107010b49070109c9070109450701, 0x9c927010a4527010bd907010bd50701, 0xbd927010b5127010ad127010b492701, 0x9c52801094528010ad2270109ca2701, 0xb49280109c928010ac528010a452801, 0x9ca28010bd928010b5128010ad12801, 0x40ad2290109ca29010ad22801, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0xc4000000bc000000b4000000a4, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x1cc000001c4000001b4000001ac, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x894000007740000067c00000674, 0x8dc000008c4000008a40000089c, 0x994000009140000090c000008ec, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xbc400000bb400000aec00000adc, 0xc1400000c0400000bec00000bd4, 0xcdc00000cd400000c2c00000c1c, 0xd0c00000cfc00000cec00000ce4, 0xd6400000d4400000d2c00000d14, 0xdb400000da400000d9400000d7c, 0xdf400000dec00000de400000dd4, 0xe4c00000e3c00000e2400000e0c, 0xe7400000e6c00000e6400000e5c, 0xe9400000e8c00000e8400000e7c, 0xf0400000efc00000ef400000ee4, 0xf3400000f2c00000f1c00000f0c, 0xf5c00000f4c00000f4400000f3c, 0xf8400000f7c00000f7400000f64, 0xfc400000fbc00000fb400000f9c, 0xfec00000fdc]
private def c_1_0 : List Nat := [0x924964d27d6d82d4b2b6072dab3b7075282818879e3ad006ae49259349e512a96655641c5987529ac140c60fad001b88c9cd6000240205c232a000965424009c2435600925190746, 0xd7a213b5855168ef012caa03a9418c7eb31f000a4511f8f80084476f6c401ab924964d27d6ebb5fb01fd82d48fb607edaf2b70a75a00238fdbdb0002213a1fd78009e32446b801ab, 0x2cb572492c9914b3d92903a94538787c9cd98024eac521636400b061d21ad006170d86006ad1484d6d1d651f0e2cd481d202513658552b83d1f006ae49ada3d2292b2452135db1, 0x4d83c39b647d20534aa5d31f2800b379e504779d5a600c36b75724c2e5af177cc669648a426cc39b4478a76cec729648280283c9a67769802499bdaebf6c00d814b6a002d1093bb4, 0x556c928008fe1564b30ea295cafd9961a600d5c910985c35e32cb2d6ddf319a69aaa99b7db071661d4a2b83c8400522974adb8030dadd5c930b96bc5df319a5922908d33596080cf, 0xdb8fc8e6147aa1c41f372c1f859420023f855921244940b61b5bab925e2ef96cc669159b553e5ca588e0024523414720ef18f1b8c79b72b4c011fc2acb572492c9914b30ea51a61e, 0x8f001a64224a3dbc221948b0a815948c2ea85816638004427444d30066e512a4a0024997c3e2f1588c4a28008ad5c923f85c35e10996596b6ef22cc669281c0b48c2e8269c7299af, 0xb2c1fa77c40030ab3490742e3b104615e56539accc8f5eb6c1378006156596c321249259361f2e8a4a6365b2e97c7838b38f85c7722da8d0a2b68f0010c8c2047c0084db6423991, 0x15209d2cc2b0d1f9180048f399fc2ac9091e9cce9073b9e4f743a28cde0380f69c607f88c4aa63c00c44e0301d6ea4d666e108702cb07e9df12009c20d12561f270301d49acc421c, 0x96a50019ccfe172d86424793334994c0552492c9b0f974a4ba5a2a002670923c2ac909399d20e773c9ee8745778cdeaf77dbf5ff01818c03d66920b8aa4582c18a8011991c823063, 0xb48b6b838ce0a300044274583537c223200c2ac908b34907466ae91698ac648c001db8541c0b58dd472086f238d32d0216d3acd4e0d53190d6ea320030b96c34924b26c3e5d292e, 0xc2ac909399d20e773c9ee8745a4d2c6966920e8ce45a6c4190c8000e059a722d82023400156733f855921133849a4ca60949cce9073b9e4f743a2d25df4b7abddf6fd7fc0606301c, 0x82a19746c732942c49004723d788e00024b2c60664578006aa3d7869c780178d547b107201345658c3287245895985ef0007f165d5890037a1065c40000a0e845e0004224b7a3c00, 0xd36434fa8c89c3522a0049238493800092706993e44e340e6e468273958c23e681240070091c00049699c0040b8412400a25966c38b30ea98ac611f340e00024951bd083eb3ce020, 0x4f4509c7000616982a6ca276f24150030b9615192733a41cee793d9f66a7f99a00a80185cb61a4987cbe6b3064006156596c3213399f15460c924c3e5d1494d0c6b478d97c7f4a33, 0xf18d3c95270ee26bd3d934de7a68c28224d0051d1324aad5966a40e9acb0af0f254768f5e91cde0968846081740e24fa00a3a264955ab2c8548469eb88fb16f168d6ec2cac03bac, 0x9213532700e6bb5fb1268009a99a3a264955ab2c908b35247c3a6b1dab91ebd0f11cde094734423040b865d4fe301c0014744c92ab56590a908700e2cd487d0e9acb1ac4dabde040, 0xb55b2db6e59210387a598753c3e27238501e789f4004d924964d28950a9092c96cba5f30994d0e1953d2c8e0000e2ce3e1d1026d5e402b29cf4009234f5db0380005547aaa256556, 0x2b29dba402727cfa00268aa4870b05a9656cb6db8fa950e2cc3aae0f1591c70004935daf1fa3c3e2979254004d920a8e160b55b2db6e421f5a7ae1fa3c4429791f4004d920a8e160, 0x4ea64766f2bb31bc35770b056d720aa03aa1548f8540027ec0fa00269c270839ccea773c9eac854840e2cc3bac3e9e93c3e27374f400384e1064d9ccea773c9eac9661dd60a932ae, 0x9edd279739ddc93e95b8dc136009cce93e003eebd109d5024cde576f0d5dcda160ac910d4d8014cae2b1e80138b7a54e000a3a889a00420a89a709c4e67483594ee793d3d1f5a688, 0x49acc421c0b2c1fa7741801cea60c2b8006e2b3754c1852802488351000544d3826e48834d800544d3821136d33ecf6e93cb9ceee49f4adc6e09b000a89a7a4ca11641d4da6c009b, 0x9e4f67d3fa05def57bbedfaff80c0a0d33840c6d70719c11e8002a269eb0ab29129430fc0c000544d4de15449f9dcf27a84698ff608f1ac890683004e120b241a254aae1f270301d, 0x9393454000c125641c59a883a2a0c000544d530f8ac9c15002c16fca924002a26a113785c3659447a326bf0f97452507fb0c6cbd1e35c8368319224e5030004de15442a26a113f3b, 0x93a0d98210eaa47c9e3eed5f5220ba4001259320c0018abaa908b215071a698ac521124da4c964d5994cae5b2e97ed3628fd70d644160bc8cf4000c55d30aa422b04092464964c58, 0x658a8008f440fc380042062aeaa4c0715a2146a4cb28326c9c30000c55d5484590a838d34c074f5271fa3d523b1f21d06cc1ea4188c30307000840c55d54b215071a6983d0fd1e3b, 0x49ab5746b3617cf484640f44ecb10c00ea7446a41a03086c30d45f000f89cdd4800030f97b84d1a00041194284002e5bedb1b0902d12801c4f40026b109a000c00c0d1526800763c, 0x830d074fc04000304daba60425965ae07a03642fc8c6d439e8107a00062ae985986c392741a4d5a3f4e97c060635400425a5c17c00262f2e4d4000c55d661b4c0fd3b2741870544d, 0x3ebe9ee141a00031000dd5d30b14e1e08c90468d00087470f860000c55d312741acd5a930d870544d2faa0f500121e4b8cb5c818e8081f11920dd643dc741389020009c680219030, 0x39cd7b161f919a290313b47400aba624e8304074603d658d074211a0003034aba624e830d870544d04404ee9d3ebe82817910e80018aba624e830d870544d0407600343cc04f09d, 0x649e8001804076ae9893a0c7c3a660a8381b5629c9a5f11c0040585c0100ac91d00196b91016e005f000240ec926802ae981f0203a3093a0c7acb1a2b124a71508039003c16d7209, 0x10401725f2ea9cba000c0203a3a4e55d312741b30541c0d93558198008d725f2ea9c32000c070f44d0d87440775c1614e19608fda20e0898a401900180dadb0c85dfc19000600805, 0x39c5432000c55c10ab809e1312741a4446920da7438ad3eec1f4380a48832000c55d3127418203a301d270323d1a32d5892100aa001c3c17412bd1fb441c11314801000abab124cb, 0xaee3abc800e57c6000c2e6e901ca554a9751a753c3800c2e7832f92c07000e55204c32000c55d31274182156910c891982a11871581b0400031574c49d060848aae0223490658803, 0x7617c015704226b159148c1e4ac1d1e2005d000a5e4770fab07400ab8211358ac8a46108790d2005a111c97034001a8ea3400062af5804226b35a4c5229232c365ab664455733b8d, 0xacab0363714a61d6b93a2ecb28dd73c9bc7530002ae9804522928f44258be4751ae592071b80031574c0229149118f202ac3c86d1e884b11d92742fa8db61d0b25dfa3711800d85c, 0xcb395145bc6b931c5329234003829ad0a6000c08eaf5804226b2ac0d8dc76294217d0ea343800beeb5c9ac0cdc1cbca10754380031575606cc05c542ec087462a100018ab8211358, 0x2da90369d4791c88c9428100ec597909b4520a3f84600aba601148a4a8d720726b253a472680030230455d0e8d1b86d66a42da8d724d1b8003078abd601089ac8ec52f2688c87386, 0x42250748a48dd3a4d23bad9258d901db6160bb95fdae268013a8f2233820697a9340018aba6010894186cf5b25c0dc0018abd601089aca62914941ca6572d9708c6f01569e11a4d, 0x1cbc875080d9c970c52d16550bb038e40018aba601148a4a246439c3658c88ace8731b8e1c802ae2355c02b00844d6602ad101dc9a297abc8203277be82e17004020277abab55698, 0xa45253a8f58a5c8e2864810ed0e85c1cca3175b68d8190b8003039ab88d57004c02291493bab0368f44258b44775b248804673681e13780ec00180bd5c46ab805601089ac8ec7829, 0x44d653148a4a0e532b96cb86fb23bcbdd6542d90da2ab670446e000c2cd2c1b1180031571c85d66960d85c00181c88e01570b86c6eac1005c0018ab88d561d1d8e42f5804226b298, 0x7655d12eb6d1b43213603a46243001acd8eb1d8001157522188a39000602f57ac02113594c522928394cae5b2e0dab148378016dd7348fcbe63331b80030170da181157522b04758, 0x128003017abd601089aca62914941ca6572d9708c6e8f4411d92041c8edd8ba2190a5f3199cd0b25a80934e6c512a5d940a118003004abd601089ac8a04ab17b028cb0b128003008, 0x21821d80680164ef010300030230ba3174032181810ec3c09a02602e01800180d822ae254e96a005e3528c0c0600062ae0844d62b2294c522928394cae5b2e2390a112f298ca4419, 0x1d85e0078131d602ac5c86cb8a8750502e000c55c1089ac564462918421e4061d888ee3a392e2021b2caa1d4140b800315704226b159118a40cf219065cb224081800180ba317403, 0xad9929c8aae6769f8daed471d5ea957c160b0009436390102e100b002cc283ad96786e5a37af4720068e24c437002213a770fd5f18ac7c84c4a000c55c1089ac564462918421e406, 0x183c84a77808880c3b1321072000c05c460bab8211358ac8a46108790187698801e04c7580ab172790d971f8a875138349c1280031574c022914944d62b229184208f5adba0f0d96, 0x148c210477902e00ab111c97059543a83a14509189d11038003157ac0211359118a40c3b183ca101712888ee3a392e2021b8198cb2f0542ec72ab0b01e20060055c1089ac5644629, 0x3898ea795c97150ea0a02d8b1010a09f806000603757ac02113594c00c080b770301b0c0580017ae9105d020b002213a770fbe42e004427452728402c0018aba601148a4a26b159, 0x4b441c118501c00180455c0c8f0da915898a45257a47029e0b6d15183822098501c0157ac0211359148c1e4342e81a02783bc000c000c06eae98045229289ac56452308411de406, 0x32ab606140cbfb5c1d00022ae071da917043100740157558200e3b52395f0160b80030060455c0e3b5206d109827865cb224082c00180355d3008a45251ebd0d8148eac03c015677, 0x9bcd66c1d000600c08ab81c76a40da21d8894c05f5cf210404b2eb221a59c1700062aeab0401c76a47607406dc0b3bc1e69759655a040843040000c022ae071da9036ec44a603a59, 0xb80030170401c77577907434197185c00180455c0e3b5206dd80644bacbe6d56bf828e7188692e1a000601157038ed481b7656113594c522928394cae5b2e2ced0cb0197cc43b33, 0xc46c59a0700062ae08038ec161780019d65e0d065ee06000602f574c02291490301c76a40da208e0b84108cacd0300031574c02291490301c76a40da208e0b8405cb4eb22178d2ce, 0x702000180351e9089515240faf0da90760807344de1f5e81c00060c51d1207d786d483b5152293b7a65369f50a954ddccd0ad51bc05040000c18a3a8a9149dbd329b4fa85488e4f, 0xc6e7f1c19db202621a99ae2681d0061646145980c19050d00340198cec07e3547864000e0abca106f0c80030490ae381632c365b1a8a0b80030490d8a9240b0001a8c182b8fd3ad1, 0x82a0644fb3ea74f026658ac590d7a010e8a86d97042000c01854cc0b81d00357841596031c0f570c637119a0b569150809d601e0c2ef908b44000030602e071961b2c64c3a2b3894, 0x1088d0238658ae3a8288bf0dc1d0001830215eb79441d1524818074fcee793d103302f22883ecfa9d3c099962b16435e874118000c185eb79441d1524818074fcee793d103302e03, 0x700031460d9241c055983442478a9ec124c8b268e8757a834001803015a2d737c54f67504c59344a108000c075eb782e1dc29c03a000c019bcbd03a883a9f154ed24cc9e0327a20, 0x519fed4270940018035180e21029243b3d84c56787b9dc593e7c858a0c2bc118028c060711cde9d108028c06038203a0d0711cde9d0e8028c06b05aaf93dbdcf2769fb5a56f377, 0x7509f0d96919410c335c64c838fc6a2816cb5b0f584b71f09c0018a30183aee03884921b598502aeabb5d6e66f7f3440acdb9094dc5614381780b2089d6c270001ae370148798428, 0x30628c230ebb80f60b55f27a0ebdcf02b3b6f4213e62b5ddef2270051846471388c00180301c42050e9bda22731480fd213fbce166e1380031460ebb80e212486d66140a8159b94, 0xf8d5002a5c32d24cc1c098403d779f96a7f6b900a241740b00006a3060461d66bb80f0b144b2412a3fca242833f42058c6658b858000a9486a88160000c2303985c457313445000, 0x1608c3acd14480ff213f435ae48100000d461608c3acd7701cdc46d63cda8012baf5bc1f1a8a996921c09840ef3f1fe1ad7240040006a308c3acd7701c586e236b1e6d40095d7ade, 0x1485d3ad3658985e387781c00060c51d13af1486d7aa41d81c014603875dccd13ed402010001830230e81c580110439e656712f0ae620f276df200d82cfc1159c85227a168040001, 0x42275e1b520ed7ade0b8200006a3006592a9420c10bd6f02d3ad3658985e387782000180351a592a9420ede5704276401b059f822b390a44fe2d649ea17ac050200001039897ade, 0x68dbc10bd4415c761b520200001035bc0ed1840883ecb150987092663bc7a2d90c35ae0f4d128aadb6c1a0ccc0040000d4603dbee008a4cf6e902a44f2e73bb927ee20700018316f, 0x1bc80fc7f908200006a3d830a0238008000603c201147c2848e007000043146030200ed1840297a171107e8a894f83a773c9f4fe8143a082000060c15c7689526bc360a000183007, 0x9e515713e1bcfe8942088000d469ee1e789f9d8280018035180e2102da41a02b4022c33d84cf2cf3bb327ecb64b158c10000c01802070108436b30681606140a9bda2253715a16e0, 0xa6acd4903a78ec2a14a8626a40200018021803808421b0283567030a8501186cb028de11cba286f8d5c63f22080051830010301c0408c3028de210dacc1a058185246154fa4a7633, 0x2146daa360b1111608000040d46010628f48a491f6f4c27b7876a4a6d3ea152c416836ec2cac1fc148180c09083f1a618a30801c0146030043007010229089a4ebcdfb70d8141b4c, 0xa300a9089a491f6f4ca693e9ede84540775276290b5882c86d60fe0a40c08079002052c9020000218035180547a45248fb7a613dbc3b525369f50a9620b41b7616560fe0a40c06dc, 0x7783cfc9a054341400339fdb6d68712c140003d1810020c2f51e4702834371581accf609260502b164d1d4e8fe048000c04b05bf0b95380200004a30087e070051c0804000600206, 0x1c3e0a1bc2d159a1ccf028e2b02ba3c3f399d68a77449e50a7d3f018019a0f4eac014471f965c20a0027560471fb851e53051717c241e31c1400669c8aee14787d9638130281e00, 0xb8389e034fcee793e9fd028517a20d68a03000080c04048200e18a30042e0e27e5b0c1f3222b398dcfe3b42801ac8c28b3542c006595c00c00139185036032894940030004e4614, 0x30600e012785f0d960700c141f3222b398dcfe3832800d48d7014542c0b203000081208025180c180185c1c4f4f8aa7692664f0193e9fd028521a20ae8a0a000081004a30181218, 0xe0204820020100060021b0b82c7401000080604848080006038600a04000180e0d018000604a300b60020001808210380006076f0180002a30241004]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 480904 513456 autsM_0 autsA_0 autsB_1 specs_1 [] 9 9 511 63 298 42 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 513456 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_0 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,6,5],[0,3,4,2,1,6,5],[0,4,3,1,2,6,5],[0,4,3,2,1,6,5]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1303984) = true := by decide
private def ptags_2 : List Nat := [0x5e47100056471000524710005e2710, 0x5a8710005e67100056671000526710, 0x524810005e2810005ec710005aa710, 0x56681000526810005e481000564810, 0x5ec810005aa810005a8810005e6810, 0x5e49100056491000524910005e2910, 0x5a8910005e69100056691000526910, 0x5e2618005a2618005ec910005aa910, 0x526618005e46180056461800524618, 0x5aa618005a8618005e661800566618, 0x524818005e2818005a2818005ec618, 0x56681800526818005e481800564818, 0x5e2918005a2918005ec818005e6818, 0x526918005e49180056491800524918, 0x5aa918005a8918005e691800566918, 0x5e2520005a2520005ed118005ec918, 0x5aa520005a8520005e6520005e4520, 0x566720005e4720005e2720005a2720, 0x524920005e2920005a2920005e6720, 0x5e69200056692000526920005e4920, 0x5ed120005ec920005aa920005a8920, 0x56462800524628005e2628005a2628, 0x5e66280056662800526628005e4628, 0x5a2828005ec628005aa628005a8628, 0x5e48280056482800524828005e2828, 0x5a8828005e68280056682800526828, 0x5a2730005ed128005ec828005aa828, 0x5e47300056473000524730005e2730, 0x5a8730005e67300056673000526730, 0x5ed138005ed130005ec730005aa730, 0x910620108906201005ed148005ed140, 0x89462010b9062010b1062010a906201, 0x94462010b9462010b1462010a946201, 0xbd062010ac462010a44620109c46201, 0xa18820109988201091882010bd46201, 0xb4882010b9882010b1882010a988201, 0xa44a20109c4a2010944a2010bd08201, 0xbd4a2010b4ca2010b48a2010ac4a201, 0xac4c2010a44c20109c4c2010944c201, 0xbd4c2010bd0c2010b4cc2010b48c201, 0xbd083010b4c83010ad2220109ca2201, 0xb1ca301099ca301091ca3010bd48301, 0xac4e30109c4e3010944e3010b9ca301, 0xbd4e3010bd0e3010b4ce3010b48e301, 0x9a0c4010920c4010bd6830109ca2301, 0xb4904010b4cc4010ba0c4010b20c401, 0xbd684010b4e44010bd504010bd10401, 0xb24e5010aa4e50109a4e5010924e501, 0xb4d25010a45250109c525010ba4e501, 0x8a506010b4e45010bd525010bd12501, 0xba506010b25060109a5060109250601, 0xb4d06010b49060109c5060109450601, 0xb4926010a45260109c5260109452601, 0xad2260109ca26010bd526010b4d2601, 0x9a507010925070108a507010bd68601, 0xba507010b2507010aa507010a250701, 0xbd107010b4d07010b49070109c50701, 0xb49270109c52701094527010bd50701, 0x9ca27010bd527010bd127010b4d2701, 0x94528010bd687010b4e47010ad22701, 0xb49280109c928010a45280109c52801, 0xad2280109ca28010bd528010b4d2801, 0xad2290109ca29010bd688010b4e4801, 0xc000000040bd689010b4e4901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x56400000554000001d4000001cc, 0x59c00000594000005740000056c, 0x5e4000005d4000005bc000005a4, 0x78400000774000005fc000005ec, 0x7e4000007cc000007ac00000794, 0x8340000082c0000080c000007f4, 0x8ac000008a40000089c00000894, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0x9b4000009ac000009a400000994, 0x9fc000009f4000009e4000009cc, 0xa5400000a4400000a2c00000a1c, 0xadc00000ac400000abc00000ab4, 0xbd400000bc400000bb400000aec, 0xc2c00000c1c00000c0400000bec, 0xcf400000ce400000cdc00000cd4, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xe7400000e6400000e5c00000e3c, 0xf0c00000efc00000ef400000e7c, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f84]
private def c_2_0 : List Nat := [0x16002211388c44010b16be8182c430b4010b068b50e2d0042cf680864361d0fb8aa6e41b4d286e673021e1d973002694273023bae600881b6e40085a00f67f41902e2007ebecf570, 0x5b42cf680864361d0f160dee2a90c5c94299039c1d8ee3c0b000b6859ed010c86c3a1f70b98e846c916a6622774eb50f43d8a8b2203f22aa058005aa8c58f25c9385800858b02486, 0x4326c48b9002da168016158d6b9b83c85ac911966e2c70d971342c00285321b119fde40085a00d6561bdc430a14c86cb2c74b1703cca60029720f4326c42b9003e9c810042897200, 0x438bc010b078bd0c2f000b216848d2c56c7b404321b0e87b1ee0183f89935113bb54f5158bc658e00858b108b15b2007571b9860ac6b4d1718e972c87992c0052e418087231c010b, 0x4327c42210042d0ea0115cc010b3d92d0040b8c4d521b7381dce0085a00f640232a626006d44225158a31c010b5b0b16284638bde570650604c7f16000741bb8bc8010b17be82030, 0x73dd0001b03b71ce00859ec96802006106267385df8164327c48240042d0ea012b9c010b3da02190d8743c96c72a2c50ae71bdc0a01b518f442d16a1b0aac01e8021623b9869f819, 0x1642c637108861423d0042cf680864361d0f1612d8e3d89b987570690de22848ac6a2f1916002167b1612d0040ba5c074f2b8c4d52a173011cc00859ed002c2009108a11b8bee2a9, 0xb80b217715486d420e0236de000859ed010c86c3a1ec7b30b22315b45a6d56bb65b6dce6b83c2de84508b8377173000590b732c50a37b884436f173002163d788e9e57150861cc00, 0x6523c4c240042dcc2178b49e43758a104c181223c420010c2d002c73320c37154861421173bc8010b78dc4361850bc4003a1bac5e20085a0058e664186e0d1780e962850d8844200, 0x1e8e962851706d928f118840024b8084f42c85a02e2f00d984d6a1073d1ee1433a5c7a00109e8590b403c449710c28422f5739e428a97b9acc89612001e30b3d884963758a107a18, 0x78000430b401ec80541eb05c24724aedcc0020119823d0042d0a213da02190d8743c4c9a880b0740036959822c0042d0a213da02190d8743d98e0135c934240042cf62c1092c4970, 0x132b46429683c800db64bc562317cbdcf2f10008616803d88d1f731e869ac2237ab1e20085a154224188e91ef0173e5ee791d002167b404321b0e878847b10894518f1a5539a3116, 0x3da02190d8743c4cd7880b2260010c2d01117323c4c7067304ad1100086167b404321b0e87bd4e08f1ec4224c78a4622d1100305c0617a8005cb11888616803daf554641eb051e78, 0x382117adb2cbc5309c2c31c001a06bd9e200859ed010c86c3a1e2166382e4c94cc4c5ab173000430b3da02190d8743de22e58a12343179446268f1eb9a211263c52311663800430b, 0x1d0018e4764ac44cca178c48e0011b25cc2e64802167b1d31dfafb2508500cc479007ac1788c562ab17125b6bb2391c010b798b908f078800430b3da02190d8743d8ecc705c9cc23, 0x2305ea6b7b99d2e147a0e944020e3a98e000e80dd63a0042c74c742a84484712000742163b25982e08be5ee7963800430b58a108ee003811dcaa3c31c0031073e5ee79238007447, 0x3c3c87e7e4715532f3771c034f7708018cd62f3dc010b43a7050f3000861682603c434fe0c8ed0cf2000861687510f032fe78800d6644b39800f97b9e59200125c4430b402841cdb, 0x859ed010c86c3a1ee64b3040edc719e220ab76264e0f90d0e50e3900319ac587c800430b401ecd63f60ad40e556e38c14763f3dde61a7b80022c90708616803d9e428e66081db8e1, 0x1cbee241a8a3ac0e0a71b1c000604b8e28007eb703a07033ae2400125c58e3908b85ee2185a89ccfd6e0700e05753ec010b5108432e605021d4e60037d50f17300022e17bb241c21, 0x3b3022e11cb8c14b900090430b42a8534b90b3f82e874e0944a0010c2cf680864361d0f125c58ecc705c9f624003ee240739a69f600763b8f11200010e0997d800497110b1c22e1, 0xb8c2d089911c58010b98a0269399acde2a001288616805cb81ea11673241c841731e280639271720012085d6b01b4500021700e5c21185a01826b6e38dcc090d3ad8e001288616fb, 0x18bc05e0058a9973711288616801344ce0aa3c2b452c817b299cd030301e4f109875ec2f000c464d064001737110c2d007b60b81ea40644551f3a8b4f0465958c694c3188a9800b9, 0x66980b6174c3d9b813790a400241085c20f64c001309c2d96c002e1933c640017a99737112890430b401ed988f171507ac918aac92a3192d5e6060b841bca3002e6e221588bd988f, 0x3da02190d8743e203d162d91e1114800482185a00f6255cdc452844cc5ae6cc478b87ac9188415606563786c2500299737112890430b400bd462389b5ce6ab539e0b8ae148c85acf, 0x1ea3c0802750b8010b40084f70c86c3a1e25880b07a8f6609108a114b8472c97b8b85ac78a0190ee61b329ac72168021680109ee190d8743c4b10160f51ecc708a40e78718b4010b, 0x7f0586a86180005a2410c2d0ea21b059fc30000905b0b5105842803dc321b0e87896202c660f51e0e648a50a8718375f0027a9e4f0e217800482d0b42d00213dc321b0e87896202c, 0x178005b0b3da02190d8743c4b10120854416170bcf06c22ba91c08170005e21120b616a20b3f90e30401ee190d8743c4b10163307a8f072b5c43c601a8d0c5178005a2410c2c6017, 0x600bc0021120b42efe85895007b864361d0f880b1983d478399229428590c386b0c08e033922c5e4856a9476286a8bc002510c2d007b864361d0f880b1983d478b41cc9149b0129e, 0x404321b0e878844825880b07acc478b41cc914a145c1717bf82c861c2f8cec10244842001808616803dc321b0e87896202c660f51e2d070902efe0b2185eeb5fb78f00456b887669, 0x330b40021120b2022c000844900160004821258d0fe2900090435b008544a00258d02a7f0a80048218dc9e7b4e008f41601001fd1e2005800020b7000400217f890010b10884007b, 0x158bc002416084f0468905c5b318126e64948241a11091701d227f260fa14ad1680059024d24cb42e00084487823552246da982d980e03b25c479a7d56a156a8d492694339958cf8, 0x1397550823a025de300003822c917800582410d205b1d9f526394aa040a8f4ba0d32854da251a8a2d000904312230b57adb068bcda0b660385a001608663024dcc9282e3101df47f, 0x180ca3b3ea4c72814a7ad0687421680048e06080462948e47a3f2090c8a4724929924cc95999cae5949a7c2232000b1eb0383c1462001608449318126e6494171e4562f3fa20a8b5, 0x230180aed1c00048545086480922099120bb5c070846a620d80021120acf27f41900a89220991703200045b80703015de2d000845a165eb6c1a0c7d3e0c80e15a0c1800108905ae0, 0x1208402c13224a04f518d3692daa652c6200108900232995566356ab82c723d230c582924a10514592ba7c8e0012476b51c1e802b3581c8004224008314219168ca6531058d98312, 0x41801000b0420c508e198e08901ce64e083e81e4905c09369949250ae0c0009058732a118931d5bc70ef02248000eca5a064924e48938000106284704708b246312038e0002c, 0x5b1cd164f243781a001608419029fcf8f0570c3edb6b60716c0021891fd1e3e39ab5ae232b800420c5081c167f478e068730cb489c0016409369949250ae3800090424b2352a920c, 0x38b65184c451f044371aac844001089040775495a7f1c9f47a3f20909ea45232428524060d965df706aa280a71262309e000c491a859240004201890309c5b058600f706d8341cba, 0x3a36136083f0f850b02d8016a8e099300021049f91c3e3ab60e827578d40021120341622763b8d8455aa38281304b9444001082c1a0127ad844180736c440050818361177dc05aca, 0x11b44b6002e0617ae82c9e9a265000b2049949164b800109e456e254838c8922d800582410c0a7f3e98cc88a357796cf22b5aac0e8d84d8a0107e1a800582410c0a7f3e22bbdca4c, 0xb115204351baa4b64d5d94084c2268004854b82f4a0415d96c00211f2b46f65b1d906e000680444351188800212d9fd1e341f2b46e236888c002c10cc665022dad8caa91a0f95a37, 0x52d8e0764e8340021120041b5b0a8040024108041a2225952b966aed7acf5fb0586c44d9014080a9158f86e7e3602498e506800491c8fc78a00010890584bb359eb95daf57ec161, 0x2413400251089068a9258d42a2236476931ca59869b4c0a80042241292c687f3d32cf214aaa3aae451c8f444001089448355b158ef3f9f1151c4c04b942a0012811424e0db9dd211, 0x3f0e838a11891c22c91d000482112804f44b1a1fc1aa90ab7d806a5b17c9a5c0c00da8ef011b9360d0008448251a004f44b3f8355215601ae7f3e2837cd4b62f93e42e99106e46a1, 0x9fcf8d850472d49921049e5f1227584a46479205c82fd5d8688493178004ae0188bc1c0364bacce1749bd0d6144b8bc0025702846211648c400df601a89a00108904a0d70004664a, 0x3c118dafb6b9fce6261f2b84c00120844a3a3c1189a3354104d4045081c22e3210004a21059fe622b991040025108923b498e52cc34da60e80021120941a01700e89a351782ca840, 0x2a938c00010894495583d5c7a392d8004a2c12084e0268ed26394b815304077a6a0c089d0513980a81993c00241f9816a4e000904a2c068045e42661c04d1d8e408ac2f000904a21, 0x168340024108941a0117b049ecc2dcfe7c782302c08a14901c22c96e38c321a3ca518c6231be0c4001609442c127b3207052d9e45683022840e116e38c340a3025904f90fa74b600, 0xb3d72bb5eafd82c362179046446310c05e00120844a0db359eb95daf57ec161b10045e04310c05e000b58cc40012a847019168bc0021128041a2f6093d986298cc85683022847019, 0x78004a2f008c142991c0640a6f03361b86e07b900a0077b940a106e0140024108b04b0206d72bb66b3ca2532a95cb25b2e97d7abf60b0d88020398189de9b370c00021120941b66, 0xb38064050300143254202a4563e54208d80926394020010841522015ad83200309596c1000090427823301501f1f0a876b5521440a0012884480dae574022f029181eb600800e026, 0xb991fac90d19d260500084661d3f024002512084a80102aa480509012dc0fe3cad43e6c3f1343a050008448252a080563e661f8972028181506c04931ca0500084482506d72cd5d, 0x2513552c11a07800010a37c3c1d7f0740024229b16a8e0a098002112d9a4167280641a00108904b54a9804a805a7d56a156a892ea4c1703f9d45090c8a4609269b16a8e0a0208f24, 0x2c76931ca552e994d0cbd496050009448210282c1a1d5b38040770a9e952cb601aca1219148c90a14906cb2e94e81826e50280042050682c4c1d0f0bc3a0010a38fc1f178004821, 0xa25168d470302c200c2796c08b650845ce0600095d94803a841800108904b49a5476394ba65367d40a0d0a8945a351cc00500950184017bf8b609765218049053306406000904225, 0x10894020503118da0b5b041fc135081c221a6e0140024108040a062302cdab6083f81c040bb6c260012841420e02061b61000045ce1000090422502c767d498e52a9740a65069b42, 0x4804002c12816040169bf1862e0d349845a058005821128900b029fcf8f0460315d1e0f030005821120940b029fcf88c017dad820fe0303808176d818002502a84701a168180024, 0x1280d80df269ad6c952f9a5f4ba091111c05000044aa2018000a06008040025108906a0b0092c687a118a552c026ad8b85f01861ded4011b93601000941605030d402c1703f89a1e, 0x8844a2401aa40ab60302cef024e4fceb3e77ac08a08141f80c001289042cb04a390445150f6aa39ab82c000304049c8090008402251200cd65f9fa55973e34915f48e090180001, 0x3683df657058004a241092c5206082d9f66d8ecfa931ca5d00ad4ca093e9b42065128f45a30180024108b00225018a4f43425aa40a061d0884d024e254ea5e77ac0102841018002c, 0x1d949f81100094029c2f2a050b2138eda610000844a011200c0d5caed9ace0c15aa4c250902712a7922ad4ea5e77ac010284103c0025108900d5cae91816b647840180012094f046, 0x8941e06b359d6a8e1504950fa359a52a150008402250601acd67ae5745679549852a509003c9a105a84ca60f00094029508aa088bc2890d86130004478fc1d945481100005647d, 0x5a94c88bc2890d8605000044a210181acd6727572ba50904c667369bce2769c4a83c186972be8de124ecf01a001203152152a0340a0500094422c0601ab95d298342702068004203, 0x41f87c28580540021160044a060283580a80f8fa04104a8140025008b01b024e254bc0d000844b5caec80aa50068004821008940d66b3d72bb5eafd82c362028f86ea8272541adf, 0x48acf2df5a9509413030000acc7002c1200160844a2402c0a7f3e98cc8f045702d4f20600094422403572ba0c078148a155aa381205000900225018840d5cae8148a0c36270eaef, 0xab53ea151a9254a84a0f105804d0a1a488f8469a18a0f070102cdb0200002254aa493a58078004825108240ccb5a9508a4ab3482ce501598022a8060005825108926302994fe7c06, 0x284864523021e08a2660a388208750706c1692350b25850010002412804062103552a609061e6ab56a7d42a3524a8111c127c1a580a81981000211289002050181aa95304830f355, 0x49de3b028e0180025108900949a501996b52501000241281442048ec72934aa5d329af503180f22a662a104202b02906060008448051280c0206aa026a60c3cd3eab50ab546a495, 0x710080005108044a04705981b67540adea1f4a84012001089408010280c100905305de754e1b2923aa502000030081010783b029daa03a828000502331c076048000a04120b04acc, 0x108b008086f8cd50028115404000188402040289410df19aa0041c9fa567c5e05a81b25d6290a24e2038394202000844a040081406086f87182e07502466a82f9ad2a5e500c41c02, 0x9f8a0eb3e581e00a00030844825008100605ae5981b5daf59d055f1587ec09cb08a2c4b24489da63b3130062780180006051288408010437c38fe015981b67540ac3e3c082040400, 0x28947a05000144839028000a0710d5c0a0002886ac070000c4b550280004063c80c000612084040302b7c94333f0080024128840a823f1147f3e9f814002c0088408250f8fa049c, 0x280012041087c0e0002824086c02800062500a5406000400c4952018000607125440600048840750018000625a780c000804816a608000244b3104800062199024000512d501000, 0xc02091780400010101828010001c0204500040009021dc08000400c0a44018000e0146820000302810bc07000140ea8]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 480904 1303984 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 326 40 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1303984 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,6,5]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 645040) = true := by decide
private def ptags_3 : List Nat := [0x526710005e47100056471000524710, 0x5ea710005aa710005a671000566710, 0x526810005e481000564810005a2810, 0x5ea810005aa81000568810005a6810, 0x526910005e49100056491000524910, 0x5ea910005aa9100056891000566910, 0x5ab31000569310005eb21000569210, 0x56461800524618005e2618005a2618, 0x5a66180056661800526618005e4618, 0x5a2818005ea618005aa61800568618, 0x5ea818005aa81800568818005e2818, 0x56491800524918005e2918005a2918, 0x568918005a691800566918005e4918, 0x5eb21800569218005ea918005aa918, 0x5e2520005a2520005ab31800569318, 0x526520005e45200056452000524520, 0x5ea520005aa5200056852000566520, 0x5aa72000568720005e2720005a2720, 0x524920005e2920005a2920005ea720, 0x568920005a6920005e492000564920, 0x5eb22000569220005ea920005aa920, 0x5e2628005a2628005ab32000569320, 0x526628005e46280056462800524628, 0x5ea628005aa6280056862800566628, 0x5e482800564828005e2828005a2828, 0x568828005a68280056682800526828, 0x5eb22800569228005ea828005aa828, 0x5e2730005a2730005ab32800569328, 0x526730005e47300056473000524730, 0x5ea730005aa7300056873000566730, 0x5ab33000569330005eb23000569230, 0x5ab33800569338005eb23800569238, 0x569248005ab340005eb24000569240, 0x8906201005ab34800569348005eb248, 0xb1062010a9062010a10620109106201, 0xa14620109146201089462010b906201, 0x94462010b9462010b1462010a946201, 0xb4862010ac462010a44620109c46201, 0xa188201091882010bd062010bcc6201, 0xb4882010b9882010b1882010a988201, 0x9c4a2010944a2010bd082010b508201, 0xbcca2010b48a2010ac4a2010a44a201, 0x9c4c2010944c2010bd0a2010b50a201, 0xbccc2010b48c2010ac4c2010a44c201, 0x9ca22010bd8c2010bd0c2010b50c201, 0xb5083010bcc83010b4883010bda8201, 0x99ca301091ca3010bd883010bd08301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xb50a3010bcca3010b48a30109c8a301, 0xa44e30109c4e3010bd8a3010bd0a301, 0xb50e3010bcce3010b48e30109c8e301, 0xbda830109ca23010bd8e3010bd0e301, 0xb20c4010aa0c4010a20c4010920c401, 0xbd8c4010bccc4010b48c4010ba0c401, 0x9a4e5010924e5010bda84010bd10401, 0xba4e5010b24e5010aa4e5010a24e501, 0xbcce5010b48e50109c8e5010a44e501, 0x94525010bd8e5010bd0e5010b50e501, 0x9c925010ac525010a45250109c52501, 0xbd125010b5125010bcd25010b492501, 0x8a506010bda850109ca25010bd92501, 0xb2506010aa5060109a5060109250601, 0xb4906010ac50601094506010ba50601, 0xbd906010bd106010b5106010bcd0601, 0xb5126010bcd26010b4926010ac52601, 0x92507010bda860109ca26010bd92601, 0xba507010aa507010a25070109a50701, 0xbcd07010b4907010ac5070109c50701, 0xac527010bd907010bd107010b510701, 0xbda870109ca27010bd927010b492701, 0xbda880109ca28010bcd28010ac52801, 0xc000000040bda890109ca2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xbc000000a40000009400000084, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1cc000001b4000001a400000194, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5e4000005d4000005bc000005a4, 0x894000007740000067c00000674, 0x9b4000009a4000009940000089c, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xaec00000adc00000ac400000abc, 0xcd400000bcc00000bc400000bb4, 0xdd400000d0c00000cfc00000ce4, 0xe2400000e0c00000df400000de4, 0xeec00000e6400000e5c00000e3c, 0xf0c00000f0400000efc00000ef4, 0xf4c00000f3400000f2c00000f1c, 0xfa400000f9c00000f8400000f64, 0xfbc00000fac]
private def c_3_0 : List Nat := [0xbc8016e552b368aa001c0dc74d0b4000703768580013a44528011f44220012e9dd1e953a3795c3abf9d002c168acceaee09bca7a7400974ea77781da4af200b50a2f0007c3509577, 0x1ea457c8e97a841131994ce686f9ab7dcf18250f0b07d3b4d9aa1032465a70826934012f984bc017a4ba2d221d9710d257b00150a6da970025c974b802c038b409af29dbd000aa54, 0x13539082ba9d523d2680274a3528f610009d136c0370ea589a009d5296a4d2bcf11ca352cf43a6b37a8518915f500104a674585c4d004ea953c9fcf942009d5296aa7492a4d61d, 0xa6576a54dae5469d50a7dfc005838302fc0049a34797d00581248c45a44877c004216a1a985f03b6049231224345cc0013a4b25c6f7c004ea0cad571ee60009d2d1569bbd86c9b08, 0x5acc0013a844c0337b832b8f908004ea950898066f97b688751c971c5a2fb7f6382dab80bd80078466060000cf4ab1c6e96640118e002c222fb7e604ce9754af80e655ea9cc65f55, 0x25bfc017ba222278f29f1b67ea50c9768143a0d08ba00371b5e74857524ba6014c1958fd3c831fe5d002227b3c904883d21bd8011154afd56bd5d17571f229908024121900003419, 0x77803042f753bc5aea003a1da2dc1001a0bd00b6c22ea778b6260044482f65d9148c3d25938a5aaf97f8f08d69b0d8ac764b2d9ace3127605cf1330974004537ad9a978c0801aaf9, 0x37a857d40041299d1617458013aa5422f81d4725c71681031d3b802adf0013aa5422617c778751c971c5a040c74ee00aaef0052a7508be2b840794ba455b202d17e44f22e9b626ea, 0x3781410df738f1ae4f203709a009d529deb4be06d6b08474bd2c57988dc3ea754cc9386b99af8de0873c60785823b55a610c1002754a77ad2f81b26a816a1db0248af3c51a967a6b, 0x8ba1da2d08802754a843bd684d2786d5c204ba46405a9128c9a00a54e95a1f4b24240599128c9e009d529deb4845f036b526a822c8e97a5b0457988dc3e7c3d29d53324e16a66be, 0x4e9d04d4a2603aef0052a744d744c168ab47a50372056c88b2a574002754a26a811cdc4923076e80033d2e3a6e002953a571f20c7956c8244a62d17d46f2089b540005db0802dd, 0x778f800b622afc863b9da99de00794ecdca674002953a0e95d1954bdd7eaac6af0f0b15d6ad70c48c001bc3a575fa30004d743be608c6e0749a009d3be60e849230aea62f90d3a8c, 0xa54e87c8e97a5caf31994ccdebf6e0e84c384ee00aa3e004ea941d464f14c3e9ed80dea145afe8043741b8d66c52294284b172e87c00783b82814004ea953c534f4debf7417d3a3e, 0x5a064348e4aa58af3b8b5f472be543cf0407c1b9ce184002c9605cc1801113d9e5ee5f7c98cce65820025558ad4b08af8000d0661116552a0db3b000f0b09f8b00034190e2d61000, 0x230e57c0203aedb6ce17849d62d25c793200444f6797d0d2470ac79048aff86c3801115faf552977da6556bb4dae53a9f50a8d4aa603600f0c4d5c3000723a68614014a9d0f89a1c, 0xc223148a5c19b43c991f8f8013ca2a394d468f86833089f2967f831fab5585c1f8023f4038079348d2d8fc96d1861907e008fa4c3c2e4fb808c9a0061d101a0cc22fa8d4d2d5328e, 0x4e8823e26871697c0c934014a9d0f89b209110438b45629032ad529708200a54e87d48a4c82453c9ec924d2894ab940a63e4aa0d7a2d1e916f220951ae41004e89a3e0e2d03419, 0x20934008240c708200191e8f3071f002743e209355c973e09a0d6019191bc5a6117c64009d1049a971f2b84d603e418ee7265190013a209352e3e5709ac0cfc29f20c7a190da0632, 0x7b2c0cc585409000f785990f060701c800b2581ecc800472225f31994ce6935b4cda6f6c9c5b4bf6f1c5c12f71b95cee975095da320a2f802728f2f800646c31bcdf8692d00064fc, 0x180e0c0138792e33000e072cf12000ba5f472225f31994cc70970d06610b54b25448db010cdea0a8585e04ed2b828001f10ac866000d0656b08188485f1e3903eee6f2bafc6624, 0x8780ccc00371b54a90798e52f851bb3cbe00440f2412291dfe4b866ac9cc439002203419bea95e46d19800ba8e444be633299829773b4bb7048c24b0ecae015c2f4849d1997a0e0a, 0x4e898e46e36bcd7a6000b61c6450080186bc300120ebd2f1c800332fbc872974b1c8be00c28dd8272002224039915ff0c66c0319743b1c802412291c964f7d0e8a200d43102c8ac0, 0x1952a1669bbb5203141dd01425a000c87c4d348060e60799b4d66860a3d84d21d109173007804013a1f134d25e3dc18b48f0517c023908804005f19a211c97c2b1d9e95c00dcaad0, 0x42c025a3b9e8d66c79804013a348051ec23c8ad5c970517c72f2089b4f4009803cf2001952a16012d5dda84180c52804550c3ce4f3739ace04647a7c067700528d4581e354e400, 0x1a0d63e2f135a47c2122c57604680064f3361c9023e3041a0e7b46002754a192ba027cbba04000f3ca9cf8009d528d8729e1de7aa1a050687423900147443b80216692d1347c5a, 0x632e12f7b2287c013a418ad2f78145a6362d41241b282004e8e48d369ade46826a0cf89d210285697bc0a2d31b16a0920d905002943c25bc520009d52ac0bf6325ef60a22a6e5c0a, 0x35968f47c46ab8e40a0f828014a191a0db777c4710e6a8ebb90a5a000ca950b00969186b3423502720507eeed420bfa284587c44e201004ea948d369ade4683e27484d20fa0ac0bf, 0x528783b2c15db06a0052876616a1a00032a55ddf0d4438edd25a00528640a371a6eef86a21c76e905000653a053ccd86a3907d5c7c7c4702e0e5482800321f1820d073d87c013a, 0x740b4d8ee258b97471004ea9432009b90e71252782e0a3456a1c7a7712db07c415f92e3641002fc1e4100274aead8f92f061388d867c004e8d41f571e800328eba50a68773d0d471, 0xc92e8c1b415c0703e1f000c3c2a30014a9056e472541002953a191b8153c473c9493d359b142a50d8510b021f2b9a740219485cd8601c02800194ea946e00a1ce24a4f05d048e, 0xa50ca743c4f3602e602c2b8f8000a005e66d359690eee76214e20076a15091e2d00294329d004146e2d1c4283b3427ab50e93a08f86a0fbec28003e07012a80d1f0001c5a5641209, 0x9d1b0b48e7928cda5d528cc23131bba9164428ae822009d004287136235465a473c8ba6d1997c23131bba9164428ae80200a50c82801051b0b4873e14494d33041cf71d81a151a00, 0x72af5ba250a45866ed828bc268f05000654a1e354c5196c12866009d528646c52b85461922a2db0440a000146c7ba04e41100528646c051690e113e14494d38e9810b07819ec1400, 0x19028dc0135bc876d434845007f8c051a64224b68220019004bc7883850000a37005c8e23f0440001053ccda6b089f9c6e24002800e7722002200a50c8026c05044c01f839c8bc76, 0x4f351b04624b8516099d908014a009f8146e179fdc51721119a64323b685e00009f814bd6e8bc84f76990c92506d0bc000a3498e1e42002edb62f17800220a37005cce43f850014a, 0x19528dc01363c87668351e93cd40f83df60100528653a00844287e17a022e4523279b0073c1c15c01000ca953a051b8022f1f1e20e7b3b4197a25210ec86a452a2c362f000ca9401, 0xcea94324f3502209530f0b0d808802953a0087012190d4591ca4528ff06990f024003200d2a74d44f2b838090c82958ad9048948a52e04400ac4adf032ae4888c1400050040200, 0x69860a3050f8027401a50c822a64ea44763c2c159ab076b988281f1d088ab777c0b232350a000643a15955ee511b4144400a53417e2c241161c1f004eab4221bb3caa82bdc9c2800, 0xa4cf27b69b0baed762b6d8c29640959ecb660a0028f6e55ad1461b56a94b214004e8654a0a07e793d50d028377a10268730579dd685b0dc1d4a590480294320a04478588b35420f7, 0xf80274ab5a07036a7569643e00a50ca740957520233c474f692450a5dc501f112ad465b0a00275080cab148ad52970440019528024a7fc14524b6727c10186f07c0001a54ea908e, 0x8247c110d42032640fa3844a40f0fd321f00528123e0886829160f802953a00aae45089002828009d0c968af0e04400019d52822095705077229007e100a0480274b40f86c38a9, 0x183e8c430006159e20180c000cf1bb404c2f6f0c20e7666af48cd75c90060003d9d60ecb380c000301ac085e00c2a224122bf999a0231ba75de552a08c00d012c1cde575f88c013a, 0x4e802320fa454c091f1604eab830e441855e33ceb606f0bc4600c3a214c91c288d9e951bb412d805b955729d200804cbd178c008de659e04000c2b3c6f805bae480c5105f5aa0b, 0x8c8ceeedf069140d0d02000654a00ce83ea61e24412238389573856a9885e3e058e440d18dbd52a965e030980485010013a00d283ea61e244129fbe89c5e000087d22091f1345626, 0x8c8ccecdf829145cc80200002320202447073d87d223682c0d0e0600004641f488244707128f9a0041ac0a0a85020027401195283e910488e0e25680987c0457ad14c3c6a989b03b, 0xb780cf704830013a190160041082cc38075a43c0409004e864833c83d68b30284011100280065071f1ec221a842c00c009d004654a0487d4c911e08e0ed86a8947662020b00cde, 0x61117022f1800188b81e8bc005734098014a9d0b8169405801fe4b4f84c16f50580274381d33ef02eb488c00011903122de838b200d541840f69d24c40e8808c07c0083163f42000, 0xc871057c41c20f71f0960c0b1c840013a008ca95027c41446386f41ed2eb184bd28969884c33324fccc9c336b1d88acc1c801229d1c0d9b8f7778b0a8d519802754abdda84cdf, 0x7b8b1ff6975c04722a184bd29313ccc8673308000082c1c090556a1f89976f32c8a80001194ea9507081edee2c7fc05aaf88288c70de810e49c241535af63f22b2872003f1f6243f, 0x9b90260088448ca1300222412392c864e2994355f32917586c563b2596cd67274ae58100000464de83be20a1048815ee3e3dc082213842c00a00194ea940182be1bd071c08c207b, 0x7b9ec7d06062444ade3b0e14ce08c08c1719130a584c822b585e0b000c8033aa537a0e1f7b9d8189112af4f63e830e14cf97fb55fa238cb304c80493081b2d5a0419046098340004, 0x83b7818911c07dee7612816eed48046452dc643308a0500004653a83831221f7b895bc761c014167e06a0198dcbc0b6d205000ca94c98b8e88ccc6c1141a009d004094a190360e1f, 0x309c21c09000d40c9d0bcc13006001456d2e030006404838140c3682be50e35163ba065c3dbc1a6342814570050000464915f01812d305c1430524f81800320b9453c0b00004654a, 0x4b09018002c222fab50f4bd2d31994cce0e0122457c0773c6076576a03da6f723949440b0001064019d0144e381b3800cf878c786886423ba046739c6a131516201a650450594cae, 0x138e14cae01879280b00220b0030ca453b7f0f0e25edc98cca667077950a6da228edce0300161100b0d244197e604ce9754af80e655ea9cc65f55a6576a54dae5469d50a780c001e, 0xd4203222050301400904883c9f1e2a951830600294329d2d0228f4a06c392058c88b2a50580294329d014702704bdc580b06dde3901070301200069e41a00078ad300d000067405, 0x623928021f1e035300c81d54e78c0ececd64e0f414000cc23041a5aa211c96be0917c0203aedb6e31884876576a03dee642c1c1c002004e802050f2392803060027401a5025220b, 0x4601400020224c06000081412910508422020a0880400024e8034a1902522050508423080ce0834aa5f4c00e1e3823804e78c00c76766b2707a02004e80204a50c812be48814141e, 0x10c810110e2f9bc3ec28291298035e5f0d31580c00090380406021901010de0c0557c8c0e06d6237b03146a5c7c3c5ec67050000b3a5a0240002023000e0001ce80202020692220, 0x181e740104d286408030100489bca75282583df8f1546f556ac34abc12b02d1331802000480b0a0a0000c029104802740902aac7cae0586c9e080000e7401530180003038240205, 0x2300800050080808090580801681bb0d6eb92002c0005020098a05000041237028000a040101c0d4a044e91e94448058ad01eae48d54afd56bc03aed700200a50745177018000a0a, 0x4053aae004000202812ba0200008114aaf00800020357c040002014020801804000104d80020002016aa040000814099d31c0a00014eaa8040000a9407]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 480904 645040 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 297 38 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 645040 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 1286000) = true := by decide
private def ptags_4 : List Nat := [0x5e4710005a471000524710005a2710, 0x5e6710005a67100056671000526710, 0x5e4810005a4810005a281000568710, 0x5e6810005a68100056681000526810, 0x5e4910005a49100052491000568810, 0x5e6910005a69100056691000526910, 0x5ed31000569310005ed21000568910, 0x524618005e2618005a261800562618, 0x5a661800566618005e4618005a4618, 0x5a28180056281800568618005e6618, 0x5e4818005a481800524818005e2818, 0x5e6818005a68180056681800526818, 0x5e2918005a29180056291800568818, 0x526918005e4918005a491800524918, 0x5ed118005e6918005a691800566918, 0x562520005ed31800569318005ed218, 0x5e4520005a4520005e2520005a2520, 0x562720005e6520005a652000526520, 0x5e4720005a4720005e2720005a2720, 0x5e2920005a292000562920005e6720, 0x5a692000526920005e4920005a4920, 0x56262800569320005ed120005e6920, 0x5a462800524628005e2628005a2628, 0x5a66280056662800526628005e4628, 0x5a4828005e2828005a282800562828, 0x5e6828005a682800566828005e4828, 0x5ed32800569328005ed228005ed128, 0x524730005e2730005a273000562730, 0x56673000526730005e4730005a4730, 0x5ed230005ed130005e6730005a6730, 0x5ed238005ed138005ed33000569330, 0x5ed240005ed140005ed33800569338, 0x5ed248005ed148005ed34000569340, 0x910620108906201005ed34800569348, 0xb9062010b1062010a90620109906201, 0xb9462010b1462010914620108946201, 0xac862010a44620109c4620109446201, 0xb9882010b1882010998820108988201, 0xa44a20109c4a2010944a2010ac88201, 0xbd4a2010b54a2010bd0a2010b50a201, 0xb54c2010a44c20109c4c2010944c201, 0xb5483010bd083010ac8830109ca2201, 0xa9ca301099ca301091ca3010bd48301, 0xb50a3010ac8a3010b9ca3010b1ca301, 0x944e3010bd4a3010b54a3010bd0a301, 0xac8e30109c8e3010a44e30109c4e301, 0x9ca23010bd4e3010b54e3010b50e301, 0xb20c4010aa0c40109a0c4010920c401, 0xbd4c4010b54c4010b50c4010ba0c401, 0xb5504010bd104010b5104010ac90401, 0x9a4e5010924e50108a4e5010bd50401, 0x9c4e5010ba4e5010b24e5010a24e501, 0xbd4e5010b54e5010bd0e5010ac8e501, 0xb5125010ac9250109c925010a452501, 0x9ca25010bd525010b5525010bd12501, 0xa25060109a506010925060108a50601, 0x9c50601094506010ba506010b250601, 0x94526010b5506010b51060109c90601, 0xbd126010b5126010a45260109c52601, 0x8a5070109ca26010bd526010b552601, 0xaa507010a25070109a5070109250701, 0x9c50701094507010ba507010b250701, 0xbd107010b5107010ac9070109c90701, 0xb51270109c927010bd507010b550701, 0x9c928010945280109ca27010bd52701, 0x409ca290109ca28010ac92801, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0xec000000d4000000c4000000b4, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5e4000005dc000005bc000005ac, 0x78400000774000005fc000005ec, 0x7e4000007cc000007ac00000794, 0x8340000082c0000080c000007f4, 0x8ac000008a40000089c00000894, 0x8dc000008c4000008bc000008b4, 0x90c00000904000008f4000008ec, 0x9940000092c0000091c00000914, 0xadc00000acc00000ac400000ab4, 0xbb400000b0400000af400000aec, 0xbec00000bd400000bcc00000bc4, 0xcdc00000cd400000c1400000c04, 0xdd400000d0c00000cfc00000ce4, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef400000e7c00000e74, 0xf3400000f1c00000f0c00000f04, 0xf6400000f5400000f4c00000f3c, 0xfa400000f9c00000f8400000f7c, 0xfbc00000fb4]
private def c_4_0 : List Nat := [0x8d236371c8ec7a3e8024b38da8241b10904069a0c005a37b3d060041a110d0741000b06d699b4008760420fec12d1bda84836b0d00003fa0105063f8010e402c30e1000844a90e87, 0x790990226004687416494a80087414691a4f6e98d9e61131460e3a2a24820085f2acbe54004698a0c442654a3d0daa526a31309800fd699850c004392080d342000341c528680087, 0x41c691ead0d124f68c601e4fe0f7b219ccbc430006e226f28416e60009476df430014492129e4008741c691ac14c1fc34c070a3c928227b74c68462218a89f6dca9d3073c9d0a2e6, 0x8d024348c1e8fd78090021e348d4ba7c92ce4234d044f2e8d812bc3f8bc74f6793a4ec090021c9f1a1b14510a65e0e87ce94988c121273bcc220900209d1079536dae5d2e8010e26, 0x492f056e3a7c19ef4e0712d322b003c07a3d0021e4964b2d459566a9c6e39548ed5a3d5790c8c7a0043a0e348d430248026460692e496713dba6164afca809000f47ebc130004c83, 0x49a8dbe3139bf01c008d0bc7c3949ad9bef208864e6e0088010e091ec684c8c0d25c9ee13fb39068d202a59261158bc7ce47c24d6c2339bb548eb0c8ac003d8d2368344a3522954b, 0x46ab20e07b920c2505af1422207002b479070023483048391ead0d231307903ad6042501bbd2222048010e091ea0e3426460692e4f67384fe2b4fb689ca96484524b50d8382c7e, 0x57011e2191b171541900039827f4c3786cbc1f891ca104b064aec8548b832006329c5a1900285222108800f0773d3bc1c0043c691b1b8e4763c0920b012e7f31069828c0747d0009, 0x8308420bc510905a004383a348d8dc723b1e8f9b8dac424101a62b0021e34090726034c13fa34b26920a2c22265701032f53d9fa04190021c120e60a62348d2c868828b08830d226, 0x2838818043fbc45eb47a8d822008d234120e60a60341915a3c2226060b4c6ae023c45ece1b2f048a2080e9be09001ec5e2f003de04633f2b85e000483982988d064561a4784418e3, 0x213d504cf250455b1b8e4763c5660065161a78bde04131329542a003171a22b0021cc2406409800878f928dccf7aa08320043c691a092115a371c8ec784c905706894971ec7c1c11, 0x4958228b3fbd6348d8dc723b1e213003282678ac98bd1784c941a4805e08305e2d45a0506bec1a0043c68125608a2c348d21295222d0da654040178023493518805a0043826348d, 0x8f1fc12422b30032114586920a5512480675183e4560043c691b1b8e4763c7f04908acc00c845161a482b5ea82679287a2b262f4b82f098354492300c1ad061336c9c39540340087, 0x50058560043c691a0921158228b0d242371c8ec78fec00c834560717af16a4a679406ee8789c41a0043824ac114583456078d234841a480c1e4f91d9f19e2f0021c1b1a46c6e391d, 0x21158228b0d24124bc03ad494cf411406f0383bc5bc7160188302ba08600087670acdc402c30c560043954a16441108c5455733a863b38a492e0f0c01d7cab1597cc2405f86000da, 0x243f18a811c8010e098d23484cf280f4302f78948ac1145869203b7cb3062d4242a18a2e188010e4033314620043c691a0921158228b0d240f80367a44a0371dc1c5e0043c691a09, 0x1ec08a04c712f4e42f0021c1218178c4947e8106000870c0bde20d8d23412422b045161a4833ca0371d9487a311fc19be7525bf9a861188010e483a30c96001cbf9702e1f8010e7d, 0x602f81e0d0021c5e110c2b41b1a46824845667a08a0f51e98862dd8316610396a06000872914206310021c221856836348d04908ac8b0d2405ecf413d4c50633aad983b178010e4a, 0x8ec7832dd28139b619004964e2f0021e348d8dc723b1e0492a3e4d21158228b0d2401c763cb017c0f0c0010f1a46824845608a2c34908dc723b1e068bc304a268f63e5071038ec79, 0x41034ac114586920915e02c76c07aba4ea180021c1b1a46824845608a2c34908dc723b1e251f87b1f909424618711fc58c048ca578b417865503e5ca4c04020021eb08d8dc708042, 0x91492df72b9dd2ed78bd5ed045608a2c3507be2940c2b841640c006a2800c060021c131a4690804cf28208ac114586920181bc1dd03b16a482a0702c00300043826348d210099e50, 0x1bc1ef8a515965810832281ae160c00234919481800878d23412422b045161a4846e391d8f0099e501e86241229249a50061ba4652020021c131a4690804cf280607b1b8e4763d20, 0x210f494cf0c374045608a2c34901bc1dd03b16a49561b0aa81d42635880c4b00c8010e0d8d23412422b045161a4846e391d8f47e404a9133d0450b7c924d72945cee976bc5eaf606, 0x4908ac1145869203d6e9299e1948af0163b13331e4200c8010f1a46824845608a2c3490678eca0dd74880c06260080008704c691a42679407a1159350462e242fc400043c691a09, 0x4958841145869200d010603250679296a06163884a227780800870c026348d21064a0cf2546e391d8f48646025a834ac114586920910302c5ec07c03860e2030010e1801036348d, 0x3e1ee0419000099eae1a060006c068440069353701a0043cae6f58008248259313000200012b59c33048010f509b804926e4b80400060121e1406000090f09030023402010010e8d, 0x16b884a220fbbc5a00010b06029830b400064380a5b519654a17540fd55c429158010e02088044c5627905eb2c3fcb5821f37ab84c000100580973f86920340fb884c003f0644000, 0xa0c2e1aad0519e850f5ebe62319894522b168bc603800058bc14a50e2305ca1111c95491320a15a073dc081400ac5654a1c460b9435a112445e00439bc3f1f46c6e3d1c8e8b80002, 0xac8b01d5a56a60b24a679a8d8dc170010f58afd66b55bb01babd5c96d76582c000090e3c458685aab0e1fc5829604181c684c33c941c0021c0c0216aac788b713d81c220f928f6c0, 0x90e3c158b438492b13d5af5209fdc4f61783844ef3b2ac8c6c33a25e43035979b6eb4287000d94e054600060bd8de2f00008382e713d8ec220fbbc38000121c788b0d1fc52c0, 0x3dc08540043870d8cf48088d6d9588d45b2c96928f62a7fbc8086733295fa1024324200043b3e592d253646a3052811e22a0631c7089298a8000643c2c8259840b400026dacc6422, 0x90e1c080a812197b1fcd0f209b841c2c31cb25a6e18bbd7c2123a3d181a0800062856d3b8be3100361d85e1880004f2048cd1e175280c26f96599426000133d201a478cd9c7c, 0x3f929c42f075061a97a143c871189c4820000121c664f458682e8c4826c842a0021c201c1502432f63f84d80e12784c0002030b0c6d06e1ba1b0f88c4a27142245519160d0851e13, 0x43840381306824fcf6154b1372d039251e97109d4dcef068000c0243c2e18638757e2161b1d88540067a40447e04025362d098010e060107020cc098a81acf48088321a16bd5a0dc, 0x411f810097aa94280478b2cc8100021c3810068c59e90111f8106b04a95b2b1168106b2c78cb4184a710bceca2068010e0d081b0127e7b1fc552c969258075373bd442103a3c6200, 0x964b4df4186d0a1f118944c869a0a011961c000081a34082b83811080010e02068d020ae28230348204a3c389770924fe2896b06b32cad1683800011d43c21778700087010d0a08c, 0x90e0d41140688c0d0403809478655c22708383c2160a84182d0680104147abc5bc711680004873f8a18359165692e5a24cb25a220021c0c0246069041157065ea7f608392e41, 0x80070000685a71465b0a0010e0106840ac7f6093c22ae4801028aa3210d7a19099d8ce465f04c00063242c22f933b3136302dbad46150c80022905705008aa789902800442388610, 0x3584c0006438084d0b088041a5627bd4fec10804c68cf0e2a9b804339185a253b225e4300b1ac20005036c2c160019c8cbe168010e1167959ea7f6099086bd39065e276510500a12, 0x710281aa54da884a7644adc2c724f365bc12090000406438044d0b964b422104b869203467929807f710281aaa6e268e46777b784a767904d12164f364241c001788ac20b0006016, 0x1342c20c04b9fc34901a33dc41c0903c2c130b895de720c8b420000342c5a5b75a8c2a2d002700a15668b400253b2ac4a007937cec16000080c8700c2e592d4b869203467929807f, 0x3891cd60377a74481b4483400870084012200c3d8552c969209d010900004870084430200803824e23fbd4664f45869202b17040008708860401007208a0f5609fc2400030082201, 0x273d17627008000c87010401201068d0a08c0d23d04200c089c21e85cb25a49163215227090010e0208024401800835ec7f154b25a4917300586e093204e8a532a152445537134af, 0x5c0114a940d81000a1a005c009a9a05801374acce633209800023d090001a02b8040000104dbc1a0000d9012000321c040108024401806a08a034460691e22708b03d0b964b42448, 0x71295cbb2109e58fe7ecb8dd2f0985888655ebe8e20e000190e120082404106003918c10d22c3d3885ce6593a974ee5f3c09cf42d3e9f85c42140209dfa2038ab9f4650700012bb, 0x43842d418000600412b4860001843842d018000600412b3860000104d94300006a1c2573068001a02085c41a0008008248704838fe2845869184a5dbf84e0e0000820870084812c0, 0x7b3f904275d2b0812c974be6138bace6ef3abc4eef33cbdcf67d3f0b864e2035281c36e107bc8320004804761a559ac36006aa702a1a000617037b75f2da19000601201b58600018, 0x2ba80a000b16da4709b2de6a055281400d24e0140a00438480c09080080248070f0528b0c9ec94ba6089c3efda0c2c15437d51ce54850d269b4c050001a87010482001048a47848, 0x985a71399d4ee793d9f4fc2e140781de4150d3a8b607000350e02080480c0900c2e71399d4ee793d9f4fc2f2c974bc2616baddef179bd8a5924a7b044c8c52941ef97d828ed0b7e, 0x14075928b8592a58ae970465ead0981c2ca52202d8a05000410e1201024300a1e0a516a813b2192bf25075ecfe02ab40ea55100ed8233a2dc6e0300008208709018120185cb25d2f, 0x9c482c4389a981400018490e490380006872b01400020321c200109024140302aa15228253015c1e21436590f974465f120985889135300c0010010190e0109024060a13b217e7f, 0x5d2b078282023176f5964ba5f3009ce2ea169cdde75789dde6797b9ecfa7e170a0106d07be0e94a080d2acd6040000c1212080050e06010140ea91e0a55ac12087e590d9743e5f11, 0x5810041d0200014085f82c000a0921c900a00008200503a1c02120480c10fd3f8a182fe569bc832c974bc261621991f4bd390280004080084e08000140e0d438082410048041448, 0x7a81c000e3f8200006040281c0589b15100c030001e0546014000e08008520f000280a08648380006090422406000182410888180006058121e060001016068681800040342c1600, 0x40490f2e04000160996020000600c1c0c00010254a0200018057c01000040900dec0400040082179010001087095e0100004010177704000080d05dd410000301c0651030001007, 0x101816010486802000280408ea020000406028540a000400c08090a01400070200c0a0e0482806004393d42e8061457a0a0002016090b020000802048021304000100b04cbc1000, 0x1002030416c0200]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 946323 1286000 autsM_0 autsA_1 autsB_4 specs_4 [] 9 9 511 63 240 50 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1286000 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_1 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1286064) = true := by decide
private def ptags_5 : List Nat := [0x56471000524710005e2710005a2710, 0x5a671000526710005e4710005a4710, 0x5a48100056481000524810005e6710, 0x5a68100056681000526810005e4810, 0x5a49100056491000524910005e6810, 0x5a69100056691000526910005e4910, 0x5ed21000569210005ed110005e6910, 0x5e2618005a2618005ed31000569310, 0x5e4618005a46180056461800524618, 0x5e6618005a66180056661800526618, 0x5a481800524818005e2818005a2818, 0x5a2918005e6818005a6818005e4818, 0x5a6918005e4918005a4918005e2918, 0x5ed21800569218005ed118005e6918, 0x5e2520005a2520005ed31800569318, 0x5e4520005a45200056452000524520, 0x5a2720005e6520005a652000566520, 0x5a2920005e6720005a4720005e2720, 0x566920005e4920005a4920005e2920, 0x5ed12000568920005e6920005a6920, 0x5e2628005a26280056932000569220, 0x5e4628005a46280056462800524628, 0x5e6628005a66280056662800526628, 0x524828005e2828005a282800568628, 0x526828005e4828005a482800564828, 0x569228005ed128005e6828005a6828, 0x5a2730005ed32800569328005ed228, 0x5a6730005e4730005a4730005e2730, 0x569330005ed230005ed130005e6730, 0x569338005ed238005ed138005ed330, 0x5ed340005ed240005ed140005ed338, 0x569348005ed24800569248005ed148, 0xb1062010910620108906201005ed348, 0xb14620109146201089462010b906201, 0xa44620109c46201094462010b946201, 0xa18820109988201091882010ac46201, 0xb5082010b9882010b1882010a988201, 0x944a2010bd482010b5482010bd08201, 0xb50a2010ac4a2010a44a20109c4a201, 0x944c2010bd4a2010b54a2010bd0a201, 0xb50c2010ac4c2010a44c20109c4c201, 0x9ca22010bd4c2010b54c2010bd0c201, 0xbd483010b5483010bd083010b508301, 0xb9ca3010b1ca301099ca301091ca301, 0x9c8e3010a44e30109c4e3010bd0a301, 0xa20c40109a0c4010920c40109ca2301, 0xb54c4010b50c4010ba0c4010b20c401, 0x924e5010b5504010b51040109c90401, 0xa4525010ba4e5010b24e50109a4e501, 0xbd125010b51250109c925010ac52501, 0x8a5060109ca25010bd525010b552501, 0xba506010b25060109a5060109250601, 0xac5260109c526010945260109450601, 0xbd526010b5526010bd126010b512601, 0x9a507010925070108a5070109ca2601, 0xbd1070109c907010ba507010b250701, 0xb55270109c927010bd507010b550701, 0xb51280109c928010a45280109ca2701, 0x9ca290109ca28010b5528010bd12801, 0x34000000240000000c00000004, 0x840000006c0000005c00000044, 0xc4000000bc000000a400000094, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x33400000204000001f4000001dc, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x69c000006840000067c00000674, 0x6e4000006d4000006c4000006bc, 0x784000007740000070c000006fc, 0x7bc000007ac000007a400000794, 0x8ac000008a40000089c00000894, 0x8dc000008c4000008bc000008b4, 0x90c00000904000008f4000008ec, 0xac400000ab40000099400000914, 0xaf400000aec00000adc00000acc, 0xb3400000b2c00000b1400000b04, 0xcd400000bcc00000bc400000bb4, 0xdec00000de400000dd400000cdc, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c]
private def c_5_0 : List Nat := [0x5b99400ed874661f1b22471851d2446c002a18d45bd5200090deada88021a868cc68406d5845c010d8a86d34a22cc58010d4da8cb515004522f158a00225138b456260076c31050c, 0x32970d68676c3a331a8844631298a285b32a911cea5219047e36925c87020855b90cca0086a19db0e8cc6a211165c622f298a4aa45219047e2cd939d4912b00e1d924488db748465, 0xe1ecf8843e0021a8676c66350e88445311889c50ca6b3d32e2cd91808dbaad371f000925c870f49368124f6003d1ecf4003e1edd67b00115606621adc86005d340926b0032e1a98, 0x11ab4ca007707ddef0218021b0e8ca1996988d3b6311088c4e53148b284cb2a91486411f358a8868508adcf8428d908010d4c21a331a76c621d1088c4e532a8a194d62a65c588685, 0x9a9c04f335aac930383b17d6065003e65286964ca5d304c00108af0e015263c24b0c8a79729f0006b3d108a0481da4dbacf0e03488889b10df4fb7e3f5fc656cad8e04672918006e, 0x65801f2a84589872a34606d9600602b46481000f08ac33f800fa7f40bb0fa0091918f66b2110ccac2382d474271a2859c1149a247870000e046329ab36660d4c224be7000108cad9, 0x1c949551800210748c4a0e4a4ac8c001f2a845a090cfa7dbf1facb7f44e281c12a30368d5389a26007c89472a54686c4a00422484f14000a0da545844c00f95422d968d0da314425, 0x7d3edf8fd7f1b1847d3fa4c380d40819865f758463070004611718002a104867d3edf8fd8c0ed111950b2e30007f111ff016112068ec81c160e328446400a889a111e3a8c06d1a96, 0x1e96ab2169e5ba140c3019ae7110101ee1708011aa71108800f95422ca6a13a895181b46a8c4c260010c74385a9f0007a21071084332b74fa8161818ca00231ecd6423e10ce0f9, 0x20008c423d9c0ce6b29995127c4224c92c33fc8cf4fa7d899f8fd80409c22f022b4eedd0a0618cce2d81000e117a4c5aeb8241a130a85ad97a2223b95b8770c01008000b811c804, 0x72924fe65001acf42617be5f4fb7e3f55050240ed26dd0f11110fe11a808c00773bde06b2194d10af364da6ea89c07a74939d8f054891780172cf240980042231ece05378011dcef, 0xea31442102001f2fa7dbf1faa829bf95e7f1c08d268e0f19c3a8c4a0dca2ac33801f28d4b0dca2aa338008c6b3d0985ef97d3edf8fd5419540fe36194006b3d098466e420781093, 0x440ecca0043908082f498f1127c3f9f466c02314cd8af230028ca0661b9baaf2f1180146a3cddb5489cd02753c9ecfa7e2f00108d67a0221c4c2f7caa08c656e9f4cea011a103c22, 0x742ea46c1d0e000025195087210bc8c1e3290c702347280d86e3e8c9a07f33bb19a1126adce01d0ba31b037159d158b828918008d1ba31541628b59227438000a66c611b80084, 0x54118f6650f24c78503fa25727d19841d84e5ba44e8a76b85c8c0052b542c91000bc707b3eb3cf4ba1e115607b000bda07f3d24d72cf0f04464ec26adce07b001c14c746b2902c70, 0x1ec8c42020be8d4f681fcf49367870cb1840d4054062fac1540023108082f3d9f5a07f498701a1132bad025f0330cf600679e974504903020eb2f3080a086f9ec0042020be8c87, 0x7dbf1fb1350bf9ff0147aa116ac428e9701b462547252558e400f945aa104867d3edf8fd89a85fcff80ab10a3a47a352e39292a570007ca19043c22a25863524bb20705838ce10ac, 0x32bad025f0330cd80017cb68c7b299b0dcaf3e90cff1849870d800a34a598a195b2cf60023108082fa353cf6aa3eb3cf4ba1e1408a925807073502f3080ac0568cca4007ca090cfa, 0x108082f23148d86e6620916ba1e115607c32aa80add579780800602b466aa00108f45f6e9d9607c3281580ad19a2c00d03d17dbac33b208004202118a46c179f5a07f498701a11, 0x249cc4c750043084720407808522f041b835571056e4c403558e5939801aec92d130004c64904d4974e87482000b9312e4c00375845e39002183b22308d80039918a4003a9c9b246, 0x559d40097469446ea93a802180429108e44449004ea541e1f10aaa02a1d402400800381e541f00042391d8eab03a802184239110085249005540543aa048a0103e9f6fc7ebfe0303, 0xa1010a492678ac380c75840734310070010ca0810a4cf2121d503819890ca8e50334f810101d492ec272dd04515daa4e82b6bb99002b002ad78373a231aa1641000ea1d462546e51, 0x75bf818a00e00218042933cf4423624802de3f9d8dac23948e48cc15c98f92556a15302499a826a01001bcda46502e4185e688ac010c02148846c49006821c3e215123c008021941, 0x491f03885448f03800860066c0429248f84217b3cf41c390adbc49550c40a39439cc48545007000773cb945600860066c0429248f84217cdd9e7a9d87274de9c545f4fb1cbf020fd, 0xc9440e73452d42a2e63338b82e000b0e6b666a80ee73000549633429dc003710a35481d398026c8c5981c0e00593705c51003b476486133c88299bcee713a2300218019b010a442, 0x8061b8ce38870010c0214884cf3d0066c2f0e0ed842b6f0b954317d3edf8fd7f0e0ca0543a804801000e074b51c00218042933cf4012107076c215b78a02f9b215607c2a1948d18, 0x86010841c773bde0202a224341c00068f81a00430027d213e4f81c179fd0a38170ec88af0e00218f93e004fa04292e4727a08061bcdc671c45c00863e4f8013e810a426241e872de, 0x49194a048a34b45d29664ac703a429440200860b80204290712448a3108ca8137819405100430020429071244817330fa426f30cbe3a004308401021483892240bcfa5436b0c5c00, 0xc3534a52a8e8000186a6d4e5617000021c86a18c69342960402a688a8010c0098c78042fa4cb054688700001860f0d21a441e8be63a0d11d6118c10e8a2602002184202148021c, 0x1e80002b64195446a4288021801444361d0f4326874b6211543ea41d000030d4d288aa4200430023d4a240885561334943a00430021c8698cf42a2810172b6290b8741b0eaa05400, 0x49366465c38a815cc1030d1ca6c02000030c3498c390d8721a1e2a0d220749b1e9596ccd1f258884a6107000a65187c7a001d0f4363a00005110d432a03a9a288f528908d9563ca0, 0x1853e255094cae5f3098cd054586818c745154025b8554da8cac04000061a1d0ba698a682a8021a066f82532a18b144010d08999323a002826a2a0043002690d22078045d148b054, 0x4dc3a1e86440f4acb6668f92c442530874000e011bc04004300269020c0789342960a8d92e1c450ae02002190d8721a1e453b2155e3618002180134869100486c390d0f881da22c2, 0x18004f1476bb9dea8784a5332a14b3c90347615436134d289a8c52e89c009b53168aa00752fd7c4f278000258170b8000186a6cd23a0d1456c58170e80001200f92e5100006190d, 0xa3b3256f2a4cbde74a983d297317ad326883a68aa9c420a86c060a00006190d4d8e8c2684d43a1e860e1a460516f388fac2639105c8e09029c04f019e018e3442482c2c0fa844eb4, 0x4268d0c90bb05b80f32041d04f01802180105068070d8743cd2043eb0888050da68d0c909b6c160c303a09e0b00006190d8743cd2043eb088886773bc3888491483eba35ca5e240, 0x7d8e130fc42bf42b0066c08590484418060000c30061c1e2e8a9239416141246c810fa52679a5841a060150ad16d8cc51275ac940a0086004d2043eb0a1b0e87910141a0182d501d, 0x5a4887188991d1e0f004326d0f870bc76486102c000386011600532a121b0e2243c14001b0e00a003b0ac080000c30d21c021f4063c5d148b05467c8d402a02a21246c1791a66fa, 0x4e291b0ca2e8a4010c872662111892862c28003c142998b09c00038603d24842901560890311404ba0687230430fa6543160f80012116f87000038602a6d0f871940ab044819ca09, 0x870d09a64048380001a6d94130e0000c0d0e034010c773bc0c0f0107ca00a139b5747a06b75b67d140a0010c018043e5007829747a6e92094b614194863b14a787a56140003613, 0x1a2d42a15000796009570551a9e1b9a96215000742e9c651a82a00860181e020f941dcef140241aba36bc02ae30c8580c00018042c684db282e160000d34c80b05800150e0540003, 0x86a187eee033bd266d94bc654f279bd1eaf67bbe0841b4da8cac060000e181f2803d12020321a30651d9b0120d3e92174523685582dc7634c1c9c521641a0009039d20e0000cfa89, 0xc321b0e87c4222860302986b03e8c40ac26ec49083f3d280a0835d0901a008600c020a0787ca006619f584dd360fcf46286ae96d172106d36a32b018010c0087ca00f06814ca88, 0xb034010c0681a1aa8430281cc28d8c0fa488f0242ca021305a61d8a8380001864361d0f22c42223f41a39ea57071b624ba131e81c00864350cee77c3a1f2978ca9e4f4798380003, 0x58018140e058095009361f476505d045b84d0aadc867004802180d3281814922910df2fa7da29f8237ea81fc6e339f41c0086018150d872a21e0d2283924525d24cf41104b75b87d, 0x5285960a0000c04090230c1010593706a0a000240a0500018068904800041a03000070c050181a6502ac1120e058ecd802242a25a0936ca5992b4505464ec01000070c069940a89, 0x5baf4980c0ba381a0e000240c22120340009010140203030e55e085c841b835572d5f27d3a9396e82260f82e9f058000c050182618501da4d5e520211187361789862fa7dbf1fafe, 0x639a01e00010240c933e84010dc1aa449cae5b930e8175383800060100414b91c840165e313ac1600028081203032e472103eabc10dc1aad55c0b07138820b00014041057821b8f9, 0x40001ed4649681a0004d1866d20687518a21083000090343004013e829720b770c5df46a3d3c5ef0a4d4040722f529274ba65341ca80653896b607b25ae560580006060084cfc9f, 0x430c08af05148ae5349b41b323781fcf45b5037428cd1681ddcef0380004061cad430256081c0e000343004093e82ca49324d185f2d371ee52cc959c8100c452d46ac17634c1a5b, 0x32180b77830000b863b818000281d0c0b00022190f050000a078702000058681c00030280404060482810c3022bc0eb93d178c4d0a0d09d6101cd0c40050000c0a0103008130c, 0x1000150c0300c18050380404c3020c08a938b834382707059ba620839c04000501806050383218010130c8a938b948601c13861d82631041ce0e000140e0154280841d4da8cac0d, 0x2cd00c000302c0731030000c0403cc00c00030080b2f03000060605cac0c000201e520600008091202000080702c44080005022191002000060ba800c000203d3c0600010241631, 0x300c0812018000604a700c00040681000030380a9a03000221803a600c00080582a9608000221803a502000080582a9208000080f47040000c04029080c00030100e2a030000c02, 0x8060134004000303815360300018081b018000605013100400]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 946323 1286064 autsM_0 autsA_1 autsB_5 specs_5 [] 9 9 511 63 253 46 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1286064 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_1 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 1304496) = true := by decide
private def ptags_6 : List Nat := [0x5e47100056471000524710005e2710, 0x5a8710005e67100056671000526710, 0x524810005e2810005ec710005aa710, 0x56681000526810005e481000564810, 0x5ec810005aa810005a8810005e6810, 0x5e49100056491000524910005e2910, 0x5a8910005e69100056691000526910, 0x56931000569210005ec910005aa910, 0x524618005e2618005a2618005ab410, 0x56661800526618005e461800564618, 0x5a2818005aa618005a8618005e6618, 0x5e48180056481800524818005e2818, 0x5ec818005aa818005a8818005e6818, 0x56491800524918005e2918005a2918, 0x5e69180056691800526918005e4918, 0x5ed118005ec918005aa918005a8918, 0x5a2520005ab4180056931800569218, 0x5e45200056452000524520005e2520, 0x5e2720005a2720005aa520005a8520, 0x5e2920005a2920005a872000524720, 0x5a8920005e692000566920005e4920, 0x56932000569220005ed120005aa920, 0x524628005e2628005a2628005ab420, 0x56662800526628005e462800564628, 0x5a2828005aa628005a8628005e6628, 0x5e48280056482800524828005e2828, 0x5aa828005a8828005e682800566828, 0x56932800569228005ed128005ec828, 0x5e4730005e2730005a2730005ab428, 0x5aa730005a8730005e673000526730, 0x5ab4300056933000569230005ed130, 0x56934000569240005ed140005ed138, 0x56934800569248005ed148005ab440, 0xa1062010910620108906201005ab448, 0x89462010b9062010b1062010a906201, 0xb9462010b1462010a9462010a146201, 0xac462010a44620109c4620109446201, 0xa188201091882010bd062010b4c6201, 0xbd082010b9882010b1882010a988201, 0xac4a2010a44a20109c4a2010944a201, 0x944c2010bd0a2010b4ca2010b48a201, 0xb48c2010ac4c2010a44c20109c4c201, 0xb48830109ca22010bd4c2010bd0c201, 0x99ca301091ca3010bd083010b4c8301, 0xb4ca3010b9ca3010b1ca3010a9ca301, 0xa44e30109c4e3010bd4a3010bd0a301, 0xbd0e3010b4ce3010b48e3010ac4e301, 0x920c4010b4e430109ca23010bd4e301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbd4c4010bd0c4010b48c4010ba0c401, 0xb4e44010bd504010bd104010b490401, 0xaa4e5010a24e5010924e50108a4e501, 0xbd0e5010b48e5010ba4e5010b24e501, 0xbd525010bd125010b4d25010b492501, 0x925060108a506010b4e450109ca2501, 0xb2506010aa506010a25060109a50601, 0xac506010a45060109c506010ba50601, 0xa452601094526010bd506010bd10601, 0xbd126010b4d26010b4926010ac52601, 0x8a507010b4e460109ca26010bd52601, 0xaa507010a25070109a5070109250701, 0xb4d07010b4907010ba507010b250701, 0xb4d27010a4527010bd507010bd10701, 0xb4e470109ca27010bd527010bd12701, 0xac528010a45280109c5280109452801, 0x9ca28010bd128010b4d28010b492801, 0x40b4e490109ca29010b4e4801, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x334000001d4000001cc000001b4, 0x5740000056c0000056400000554, 0x5bc000005a40000059c00000594, 0x89400000774000005e4000005d4, 0x994000008b4000008a40000089c, 0xadc00000ac400000abc00000ab4, 0xbd400000bc400000bb400000aec, 0xc2c00000c1c00000c0400000bec, 0xcec00000ce400000cdc00000cd4, 0xd1400000d0c00000cfc00000cf4, 0xd7c00000d6400000d4400000d2c, 0xdec00000de400000dd400000d84, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c, 0xf3400000f1c00000f0c00000f04, 0xf6400000f5400000f4c00000f3c, 0xfa400000f9c00000f8400000f7c, 0xfd400000fc400000fb4]
private def c_6_0 : List Nat := [0x53ba5b686abd3c2e1f85590356352daa1b0ea8566c30fb056ebb5f74801269213da8014e53ba5cea40bda4007a3dbb9dc000c87216d641bd1a06930376d00031969410c004310c86, 0xabd3e1b0ea8566c30fadd82bb5f6d8010cab1029c4b0d8743d3aa02ecc800914a0944a00a7299d0e752059ce00a74c1b6ee53da5d2ab105ae673249a4448e9002753e5cb58029cee, 0x36cf8de10431ce8f593a0e4fb74800240f02821f0e800088569473801b72a433364d2994334014e74ba14ce79907c2ca7850654adb4925050db00539d2a673cc9d016b258db686, 0xa7b35d25a5585ea022392c9d2006dd390c8c8cc6a371c7dc823b41a247a9149a552e9957ad56eb95eb058ac7219148ec94d8fa502e0d8205c002f1c4123e00a35163c008ec7e3cfb, 0x84c141906004c9490500218f8797a2ac40e747ac8f1686f3b0240f411420c9b0dbd00079431f03ee747ac8f1050b07216d5423d1a05d33b71e8006f3b01812411420a9b0c41400db, 0x3c0010ca58343e1a94490a0500086c3a1a0050278c1060021856e74a2394b0d871821e9e738010c20830adce946dc361c352043da3263c49d7a7d3c000f88f591e2d0de748481ef4, 0x111e50c8f59028e5279ac9a6d379c4e5ce501b3156665860004479431f2187847ac952720549e6b269b4de7139739406cc559995e800693d8cae7001e1561f73ac850f43953c2f50, 0x2f25e420055051c2c52843800e06213de800431e444f44caaa185a504999a712549d3e8a39439c2ed0a3d50acf90a79ae85002ad3c0e354253c0008815f12100208a0f5628521c00, 0x433d059149ccd671378a001169b11c88009942a19412666c9c8e9a2593c94d1238019a869349e512995cb25a857a281330e3988d6721971bc8e5e4fb018c1234158b2ca238013a47, 0x28800ca1416845667d03be2640023a1a1b10892650a9a22158b28f911015c43474529f57a8546b04ba90b1a3532ad51bf5591b15db2a55a84226784a3801560c4a800732dace4600, 0x89239585b11c8d20b39a82a6d377a45270b29c9908e00432a8a2f4872b00086a7d5ea151ac54aa754aa945572a73b84fa040a039ee51004c9c2c50f06c8a4c2b38216b31614472ac, 0x96980286d4d12c9ed1300010ccd7a3d90450472ae421b65bacd8606b1800018973a8bc8e0008d0d0d8816e471259cd66d377a45271393223d640a3d800f47b779e80085434348f10, 0x62049bc1c5049a4e4c691b558166aba8ba600011d0a861198244902b16d412666c9e512995cb25aac9717490c6240013a5d2425d58001191d0a863da824ccd93bd2507394ace572c, 0xa9952a8ecaaca956070d845e45100219e9140a23d3444728010c564d3102851709418c00242148e7a4348952564d31024e53f506854328478c0aca3980004526349580043159347a, 0x93ca2532b964b4bae1629408e0043335e92693a80287e4d12c9ed12a03a5d082e845df062e8010ca84d111409d2e950008686c4224c662b1dcb4fab946a1584d544fc6516d49c0b3, 0x4605e40ab4884483028424c321b8f8be07042e9b8d0a16aba07cfd591f45e0008b49ae7d03999f01435a84ba00462188a4c562cca01755a4436398512000864291cf448301464ccd, 0x55880a87c3018cb4a02a000e479763450460002ac40867a1e9bc124d150964f6895000474a244829343232331a8dc723a4862aac22fb17994dd083428428f4391e1a2b2768f8ba00, 0x3e811e2f7801f80f08491086293572d42cec292bda63838b6070002317180520011d288646466351b8e3ee3a48628bd569108905265d6901de41976151ae997694876c15817c7600, 0xd905e50b4981c0a395e0ec000e0c42de21b02248843c49af0043b0011d288646466351b8e3ee3a48628bc760e1c194dd08089a924a22105126f4391e1a2b2768f87000243141cd2, 0x758a40039133a85e004311d19198d46e391d4a0bd36aa2b11558902805d56911290472938514c781956ba47eea128010c4746466351b8e475f694243145e38410ec5e001daad2211, 0x3cc8ce6391342a03654baa0341b180bacd047cd9c264d62270ac1a002188e8c8ca52351b8e3ee3a253c96e4673690a5043f0bc8122411324d501c81849884425ac84a0017af87829, 0x1af406000d845e407032f44c0043232331a8dc723afb12a0aae17905695691ad882b893af582c5630d0985c480db1604110d0013690228b800821f8e6141b1e26cac53568980020, 0x65358d617000950c8c8cc6a371c8e8680679918a406004300c2eab4888072938586c789b54958a62456ba85403002182e504d862161b1e2482e00462185c48628ec4cab07061e204, 0x3bf036004300e1b279ac9a6d101714224c57296a181a0000d0c791185e4f262d9ed2017001e5c003118950d2339c999ab394142532295cb25a8e55a74401b2f27dd69754118c214, 0x54b98f41a0005c06860d0983122171419a180021830c5631419a18003810c144d12da26d5986d560e0c011e2180005c3403431c9a2f52d334a122629b5661b55838300478898001b, 0x2185cc64d314967e32845f0b30386c0023200b58a5645074421e54861887a09b7c34003916964180000c4a860b8606c40a7d5d9b50ac0b58a5645068e45a6885c002162b818c13, 0x4506800869349ce4b26680cf2e112bd49e8a0ebb4c6d8682780c117c0440079430b8b50c0d0003e205585c00254300c2e82a7d5d9b50a8d62a553aa55435231707a54ab0d8883003, 0x498f43c0043345c07e0a4e5353825c766af08e4de37198d06c00250b80d0c790d24d19192d46a371c8e9c830d11e8a9d81a0000cf2e11285d0c220d49a4e725927cc4a94c0449214, 0x47a686a4b68880001a43078b72348474f71c8cc6e341e000680686708b836444d310281e0000dc2250d8791eb20e82414fe0d800062543078f4ed0ea68ac556407800250b80ca2ec, 0xa3c983c001285c06860d079192666a7e4ef4111cc98e1910513420249c4daae5b09834002110486bf13001e8d27b1b440144b084440010ac812bd211057e21000d486d15e8244200, 0x7a01c001a0188dc22da0d0880860a3d0b41107000340311b845b41a11004a1743228ac44914993f271012496f4639b5a4071889e10ef075ac0e004aaec0e0700124c4c7100010d27, 0x1ebb030002d9cda4110009834250b80d0c23203845b3ba0cf2853da1c783d409f81e7cb247a7c12b1379c1b20700218340311b845b41a150e3c1e1285c0e0e912a5584c4fb48c46d, 0x46466351b8e475581170a6c30204786c682a393b1ea3d03800b4444d08000860181d19198d46e391d5604536e10c050b4446206000860181d19198d46e391d5626c361439061ea2a, 0x11901c22da0d0a871e0f0601cb23912d881409aa4f4c32b9619803000942e07442343493200610c0311b845b41a150e3c1e0712644a926189a4c436838008f4512430000d00d0c07, 0x1c361f2693b6c2c7d984c5dc073c021887e093e43200593446a16004bc0e1f828500003538a1dc0782839bc0f06424240e00070321685838012f5301c00861280c2e1a03a4d108d, 0x87c9a4edb0b1f661310ca9c2e1a0f22032000181ddca7434361e9f9349e613188c4e2b160db0c261e23275b20d2fc254a100f001931706a1c3c002b961981b000846c2d7b0680086, 0x3e86806ee039e010c40938df27e04000061953a51dc2603ae010190005806db4313da24b0ca9d28ee1301d70080d0002e0949ae44c190000db68686c3e4d270b064961600218070d, 0xa05c12930f1dd88130fb901000132c43cbd0a35042e409b10402a111a612e21809d7c1e00368cf0818ad044000f9944021003e5f47f404244000099f9f41f001bce0da0f0002c19, 0x183828ee0b820266b7227cc8090000c2c1a042c9a20953a51dc2b03b1038126f0200009042c83416018502eee49b7c541362024000868ac82c1d1f25012000d05918030c9f410a7, 0x48ae808040000c320d33a919c740c801eedc3a064000a3bb5014000ea0d090b0b000060e0a3b82e086da1812f43127cdc120b37c3a834242c12003fa0212160033ceed77aa082400, 0x48890140001bb94e1752da8120001b6d0c0e0a3b8120409b7d86e40b1fa0e506502008000d96410000183828ee0b821b6867a1893e8d879b8550d518482cdf053d504d26c3b43237, 0x30009cd1321253e100000ddcc3051f902a70b8110c8c49824c81047bc9ba2a3aa69f2563b3201c000400ddcc30529c2e0443434590f0c27c1a0001bb94e17984c52609084201aa4, 0x4b8c1e0c84018008901a9c08863f024c88c500b0d88a659581200022191e7819a69965604800100401b6d0cee53b0c2e8105035189304838c826478a9344f08345e64b1d2e56e06, 0x6da180cf4043b94e17068a9270d200d61ef5931de4ebc3e8180003043b94e1702218308f4527c880d0021806db033d01004038514e893c0acc68a5011010000400c0c070a4154e28, 0x7c14190984024088f4519094a0040000c0401b6d0c07440209e0a7abd0962a93a3e4c44038010c040181c0c8804158147e650c91e6435a7c140001bb9c80a05001348a150200003, 0x20140c03001406c15458180002a701400029201000028c00c008601b6c08060385e0aa7143b9840f064261008190b11894320ad344f6892d700202bfc04000380c2ea714019dcc2, 0x20201a6c0200018180a045600c00050300c041101000052f0100005250300006020281802010000416f600800053a030000534028000602]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 946323 1304496 autsM_0 autsA_1 autsB_6 specs_6 [] 9 9 511 63 214 41 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1304496 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_1 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 237488) = true := by decide
private def ptags_7 : List Nat := [0x5e4710005a47100056471000524710, 0x5e6710005a67100056671000526710, 0x5e4810005a48100056481000524810, 0x5e6810005a68100056681000526810, 0x5e4910005a49100056491000524910, 0x5e6910005a69100056691000526910, 0x5e2618005a26180056931000569210, 0x5e4618005a46180056461800524618, 0x5e6618005a66180056661800526618, 0x524818005e2818005a281800568618, 0x5a6818005e4818005a481800564818, 0x524918005e2918005a2918005e6818, 0x5a6918005e4918005a491800564918, 0x5693180056921800568918005e6918, 0x5a452000564520005e2520005a2520, 0x564720005e2720005a2720005e4520, 0x5e6720005a6720005e4720005a4720, 0x5a492000564920005e2920005a2920, 0x5a69200056692000526920005e4920, 0x5693200056922000568920005e6920, 0x56462800524628005e2628005a2628, 0x56662800526628005e4628005a4628, 0x5e2828005a282800568628005a6628, 0x5e4828005a48280056482800524828, 0x569228005a68280056682800526828, 0x524730005e2730005a273000569328, 0x526730005e4730005a473000564730, 0x569230005e6730005a673000566730, 0x569248005692400056923800569330, 0x9906201091062010890620100569348, 0xb9062010b1062010a9062010a106201, 0xb9462010b1462010994620108946201, 0xac462010a44620109c4620109446201, 0xb1882010a9882010998820109188201, 0x944a2010b5482010b5082010b988201, 0xbd0a2010ac4a2010a44a20109c4a201, 0xa44c20109c4c2010944c2010bd4a201, 0x9ca22010bd8c2010bd4c2010ac4c201, 0xbd8830109c883010bdaa2010bda8201, 0xa9ca3010a1ca301099ca301091ca301, 0x944e3010bd4a3010b9ca3010b1ca301, 0xb54e3010ac4e3010a44e30109c4e301, 0x9a0c4010920c4010bda830109ca2301, 0xba0c4010b20c4010aa0c4010a20c401, 0x9c904010bd4c4010b54c40109c8c401, 0x924e5010bdaa4010bda84010bd90401, 0xb24e5010aa4e5010a24e50109a4e501, 0xbd8e5010b54e5010b50e5010ba4e501, 0xb51250109c925010ac525010a452501, 0x8a506010bdaa5010bda850109ca2501, 0xaa506010a25060109a5060109250601, 0xbd9060109c506010ba506010b250601, 0x9c926010ac526010a45260109452601, 0xbd526010b5526010bd126010b512601, 0x8a507010bdaa6010bda860109ca2601, 0xaa507010a25070109a5070109250701, 0x9c50701094507010ba507010b250701, 0xb5507010bd107010b51070109c90701, 0xb5527010b5127010bd907010bd50701, 0x94528010bdaa7010bda870109ca2701, 0x9ca28010b5128010ac528010a452801, 0x40bdaa9010bda890109ca2901, 0x3c00000034000000240000000c, 0x6c0000005c0000005400000044, 0xbc000000a40000009400000084, 0x14c0000013c00000124000000c4, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x56c000005640000055400000334, 0x59c000005940000057c00000574, 0x5d4000005bc000005ac000005a4, 0x89400000774000005e4000005dc, 0x8bc000008b4000008ac000008a4, 0x8f4000008ec000008dc000008c4, 0x994000009140000090c00000904, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xaf400000aec00000adc00000acc, 0xb3400000b2c00000b1400000b04, 0xe0c00000df400000de400000dd4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef400000e7c00000e74, 0xf3400000f1c00000f0c00000f04, 0xf5c00000f5400000f4c00000f3c, 0xf8400000f7c00000f7400000f64, 0xfc400000fb400000fa400000f9c, 0xfd4]
private def c_7_0 : List Nat := [0x45001329a0d13c00c8a29f49417b10609a8925948ce3e1cb0094005bad89e4b001282a1a78a68e61879588964c459280145418a1e2992506115622612800f67b9d6c4007c454ed15, 0x773bce48700104cc882d0007e3a5e90001453e8609e174512c7e3a510ac803541a4050f1739d4e4bb761940e9e140009e176405434f139a45d272202e9d6872d199aa40000f872bc, 0x14000524a3307ca2a114801b4db3812800202919d4429003228a7db092851622005c964f2d0e50e7f3382054345827820ac399c9d0bf1496108d80b0a000e65f1ccaef26b1d4e600, 0x84322b909aec2e1b11898a0e6818a0a0007214a15567345a207c394528464730004c16cd45800cc515e2846473001c89640249c80048451c800c8a29f6bcf57857d3081b00a10a29, 0x5609800392dabcb6003bc0e990445a2c0077252ae0a8b4eafdac3e458010e041f99d12d6001ed101b5f800cc1b28a857c000e148cea24f002a147a5522929000562b3453ec1a0f5a, 0x8da5d16004bc62349700562329700516b1591453ea15baed19214b7cbe9f8fe804053cbe6d36ce28b39579ea982d8987cbf25abc800f26ab116006d36ce2bc5085c4cbf4bb409810, 0x630f4ac4b1f2f090f56115076b31d8009456630f0963f5e925eac22a0ed64b200515848f0b30800c6639918c00a2d3244c16123c24c100190a8c1699d18200494bda000a2c711717, 0x4852df2faa845d2f1b8e479faff9247e012590c065302954ae5cd060a31303b1d8028b46a7d605090a5be5f55045bee491792a5e531b9547a571f97485a0c146260ee3b458016455, 0xa9d169f0fa8c360d0785c22123b003e0ec28005169f46ac56451507ca42b6faa5d75163b7da797c2939b69b65baf3d69a714c2144d4e1f1695e4b07901584d130011745a353eb028, 0x2d260ee8b3807928840d22c01452d260ecd34a9d034d24187516003b514b47069a54245a00515a2d949168e2d34a848ec00a2b4928112d0004d45a7d5aa9531dd42a43b0009aad54, 0xabd544200a28a24e3b64490ed2545bd5208249a604270112510819108028a904c24d04d34a9d432d24188442003b515207069a542c9000515a4940aa400145140ed912792494ec72, 0x271e876008b250328f1d960cad9499502ab85d0042a008b0651ec5469502ac96582476008b2313092130691e952a0980116492311c94298980145a789850218b9f63350a8c6ea71c, 0xb3281c615737c9c363c8ec0015381c5b2150045928194785476585cb0d1a0536950c89f5d324125e56b809c363d05400158b250328f6ca4d945406ae18aad659a402653127dc036, 0x8b044328f4a950e0c565960ca0949ae81a0102b942c008b0552a1947250765762a34a66464828baae66059720636281be36271e42a008b0552a194a239b29329ae18a680119576a0, 0x47a54b07162a35966404835740102b9412000b3644c158b239285738b151a953204998bb050380406728d800260ac582c8e4a1c0a69562848ae65662ed260a070080ce50b0004c15, 0x13000c2637989800098b0a0fa06043bc7c075f8580116472e988055cb781a63798340116141f4221517918287c08801ecf73a05400098b0a0fa1322afc22008b0982a166c8d82219, 0x50898011610845308c048a0fa1517918f818069d02c853b8c1541b6b928a81e2b28c1a00258f878bc0b0022c9846024507d069911e165cb784c615e3cc7c0f5f834002665164aed5, 0xd955422600459180d048a0423f232f5c43d30215ba5643928cc11000262c283e884228c068b84c3f232f47a852b128cc55508340116140841a453e8b8228c04a70961c42928cc55, 0x1f919d4bd300b8009c5a8701889180001a2104c5851178cc6e3b1f900464426649f47c665fabc1616004585021460444c85258588a11000262c7d1312838672b2884c0004c58fa66, 0x288fc74c00b0001221231002200048848a8a0680043168b9f451198d8263b1f900342322133242c2e0597d7ebc2282400160688413161445e331b8ec7e401191099927d708b88a30, 0x559286c000b35978dd098d800166b00c6000068257e8833145ac161331850521d2ad60895bad8525c282a5e82e082182c003da20462e00318a43a302c0500004ae13a7313001104b, 0x3e0ad362d122b04200068242c3013084500b28abc2c00180581a091b374a25b57bd01e633f0b042210003412213904d5615251196eb64e1404886108002c091b19806266eb18e452, 0x10aad682657ad4602d4e1f046104985800784d841127c100c000b65b94096263c26c1e883d87c4c00918b0f69c078b526b01209800b65b94096215a82cf62a4d8b858ac108001889, 0x25add6c853b94012b4130a9382b102c012008a83422b65b94096095a058ee8557ad43e2b4e0980115048581a1125a14ee295b2dca02657ad43e304e0b412000685a461125add6c50, 0x10ad15e881603cf0290012c42853b8a5382a0fabc4200158816029000441b150b025b93b9ed127d40a0d0a8626000581b170b0022a098c058000906ce8220004cc01a008a8342216, 0x1b0a53630102c04200149ec6cb65b94096215a0b560b51203d0c29000d8962155ad96e505a0a43e9b160b56a290012c42ab5b2dca0b44e1f0521f4d8b046b5430406c005b2dca04b, 0x7d8ec0011068242d15230ce76f58341d2108854246c00048462a161d0b17a4452cee78309f3ee7e1c13b3858008abe5f430004548c4d19bd458000483662290012d6eb62808568ab, 0x49364da1374375705e070018ca15c0c87c000b024f03b670ac20ab279283e3c28a84d407768f40016048341efb182940e0e422543c3c000380ce80700013150b081626f52be438fa, 0x188edee120005092333e0ec0013240c8f631000488e313d04800168a824742c3c0d97ae476a944e42670ec1e008a8242c0d108e8f0365e8f484ed0413c1e0757b841c911f1447895, 0x688048d98507213068441c58008a9186a337a83c01150b034423a161e01c36562f41e6f043389e2b03ad1e84213b7424151f0c8b651490c4340641aa06e0e000352c840f0c40012, 0x20c4320241aa06e12000cac418268d4f8320005c98343d8c800168a8241a2122038562d5a3d15842138b848dd830cc241583a6065080401e130a490c4340641aa06e12000242d15, 0x1a1ec2e93058292c84110280002053a0140087c422412000462a169dcf04f3e9f83c00168a884740e078497a0e000241a210703c58ce168ade827093b5bc42b10d168ab19129306a, 0x121ae10d984c2814008a8242c0d5241903078a422130a864921c12643d24d28954b25acf0534014001702c946a0508d42e12a96426c3050022a16048360d078442614211d2f40962, 0x88362a160708414461ab72773d7aa067c5aa050414008a858120e108e97a0a6709024fb6c8c0d6a40500012168a836141c84c1a1107090001a168a824423a5e8385a0f524181507, 0x68242c211d02900a29dcca783099cf9f7349fcd66d379c0393008769090a6b251a836515083800168a884740a4028a720407000220e052a6760f050002c2f1803df6ce0e03c0009, 0x8a858120d0741a0f0884c28423a052014412023b41082498b8dece063742a13050022a16068241d0683c22130a108e81480512610292043b4d6ce250403ede3dd882e12000a42315, 0x38acc609800240a2184d0c080400024080393c1000091bcdcda6d9c42600060397812000282d151c8380026054548a0c000342d15048841d0683c22130a8643814466e43c1400, 0x7690c0e863733416283fbec54305202c0012064541c090b3b40e4f3f840dccd09b75702a14291f6300380018150a04c000a0484a2a267681c9e0821ab020e22305030b05c3502610, 0x9e03c613e513ee7e522e2c0740b000480e034ca6832030009a2a0c03a75701509918667c03800240a0745412167690c0e7843318740b71b74b813581f0480700028240c8a8382c09, 0x422543c03000041a98010000e030080400090681016020c80508a61c0dd5201004542c090681c060405c1a0f0884c29060c4a009089512808000d04a0d4e381baa418000889a2a16, 0x30000a12011a80c00020050a05000081412208100009018081aed0402d4883060dc0c840100004090686806ed0401416a6522106e030002802120b0348277429a8942035a881652, 0x802008143a01000081a034180800020580800040680d2804000100c1629010000401288080003014046b010000c0102880080002004ee01000180a4a]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 946323 237488 autsM_0 autsA_1 autsB_7 specs_7 [] 9 9 511 63 206 39 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 237488 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_1 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,1,3,2,5,4,6]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 1620896) = true := by decide
private def ptags_8 : List Nat := [0x5a4b5000564b50005e2b500002e063, 0x5e2c50005ecb50005eab50005a8b50, 0x5a8c5000568c50005a4c5000564c50, 0x5a935000569350005ecc50005eac50, 0x566d58005a4d5800564d58005e2d58, 0x5e2e58005ecd58005ead58005a6d58, 0x5a6e5800566e58005a4e5800564e58, 0x5a935800569358005ece58005eae58, 0x568f60005a4f6000564f60005e2f60, 0x565060005e3060005ecf60005eaf60, 0x5a70600056706000527060005a5060, 0x5a936000569360005ed060005eb060, 0x566f68005a4f6800564f68005e2f68, 0x5ecf68005eaf6800568f68005a6f68, 0x527068005a506800565068005e3068, 0x5ed068005eb068005a706800567068, 0x564f70005e2f70005a936800569368, 0x5ecf70005eaf70005a6f70005a4f70, 0x567070005a507000565070005e3070, 0x569370005ed070005eb070005a7070, 0x569380005a937800569378005a9370, 0x5a1820004a18200042182005a9380, 0x5b9820004b9820006a18200062182, 0x6c9820006c182000541820004c182, 0x5b2820004b2820004328200065982, 0x5ba820004ba820006b28200063282, 0x6cb020006c30200065a820006ca82, 0x6d10a0005b90a0006cc0200065b02, 0x5b28a0004328a0003b28a0006590a, 0x63a8a0005ba8a0006b28a0006328a, 0x6cb0a0006c30a00065a8a0004c28a, 0x65b8a0005438a0004c38a00065b0a, 0x421920003a1920006d40a0006cc0a, 0x6a192000621920005a1920004a192, 0x6d1920006c9920005b9920004b992, 0x65b9200065a120006ca1200065992, 0x5ba1a00053a1a0006d4120006cc12, 0x6c21a0005421a0004c21a00063a1a, 0x65b9a0005439a0004c39a00065a1a, 0x65ba2000543a20006d41a0006cc1a, 0x5bb2a00043b2a0006d4220006cc22, 0x6c32a0005432a0004c32a00063b2a, 0x543aa0004c3aa00065b2a0006cb2a, 0x65bb20006d42a0006cc2a00065baa, 0xffc00000ff40006d4320006cc32, 0x10240000101c0000101400001004, 0x10440000103c000010340000102c, 0x110c00001104000010540000104c, 0x11340000112c0000112400001114, 0x115c00001154000011440000113c, 0x13340000132c0000132400001164, 0x1364000013540000134c00001344, 0x13b4000013a40000139400001374, 0x1674000016640000165c00001654, 0x169c0000168c000016840000167c, 0x16d4000016cc000016bc000016a4, 0x171400001704000016ec000016e4, 0x177c000017740000176c00001764, 0x179c000017940000178c00001784, 0x17c4000017bc000017ac000017a4, 0x1874000017dc000017d4000017cc]
private def c_8_0 : List Nat := [0x76d200d1d3d2d100abb54349a8e100bf83e000dfe0d500e1e3e2ce0001cacfcccecc0001d50100a6bea600b4b6b700b3aca3b8b500b3b5b7ac00abac5253adab, 0xaeaf52e300e28825e300b5abb7babda66237d3543fb2e200647403d300b5543d2bb289273f88890012ab013277adcbcd33d0d1d4238745d2a1a251d200184849, 0x2f00e0b5ccb7b873ca12896ff50012b589f574f6b8b7dc77dbcad6d88900b5abe1b7babda654b2392d88f60032e3e1f500b5d2b7b8ba62e1bda689d3e38900e3, 0x99c200bfc0c2c000f0f1d900e4b5cccab7d7d9b873ced5e0e1dedddbf59c8a13a8805819f7d700a1a250f700e5b5b7b862730903042f80ca2127a8a80091922f, 0x80cad6d8b400b5b8acb4b6ac00acc4c0c233f3adac00ee9cc200c2f1adac00e4ac73ced5b3a3a300b8acdfc0c4c2f1adb4b6ac003345eef099f100f332443345, 0xc200b5f0d9a3ac73abb4c213f5c183c3c419b621f8384888a300f37af80073e1f71980dfcaf500abb643218838f37adf00aeaf52537ab600bfc0dec4dd191adb, 0xb5b8c232b7adfb00a3fa58fa00b5a8abf1c2bff9ad222f0d2566fa00e539495a880e0d2790f900ab01c2ad22f12f25f100222f27660d085cf10033f1c2c4c0, 0xabf1b758ba37bd88a64f55b2f100e50309040a71f100333848ab8821df0080cacbcdb5b8c2b77acf32f1c200a3ac73aba858ee121380b6f8ca2138df88a048ac, 0x1213b780b671baca21bda63e38df88a0438500f8c2f22c3e4d853e00657504c200faeefb731213acac00a3acf2c2abb6a8f158eeac0080cab5df7a75252f2262, 0x7180b6ca213e2ce2884348bf952c0080caabb621b5b7babda662f8c2d9f22c554db28e4f2c0080caa3f83ed93e002138df88f0a043a300b5a3ac86eefb6273ab, 0xb777adcacbcd33cfd08ed1d4238771951e4849762c0087711aa1a251950033953e45c48e00622c1304591ac43ee1a1a2512c00c0c1c33e00b5abb7babda66212, 0x2d522436ae258ce22400b5abb7babda6a7af55477da01a2d00543d2bb22d3f8b2b00b57471abb7babda6543d2bb22d3f8b9500bfb5b88eb7ad710012b52cb832, 0xe5e62c2de8ea3600139c99c01ac42d00ebec2c0024ab2b5886a82b00ab24b5e4ced5f0d9b49c13f5833ec419b6f8a32b00b5122c893ec49532e3abb7babda62b, 0x8500bf948300f0d92b33459cc4c02b00adf32b0085b5242bb8b736f0d97d8319c4f7c03e499cb1b2335575240080f8cacbcd33cf9c8300131a9cc4c07d005886, 0x8900b1b27b54746416065a187e7f1f2b00b52473b8b72b5886838533ad222f250d66f92701010058e58386b573b8b79c99c0f9c4b1b27b4555ad7522072f6625, 0x132d7d9c59c004c46244b877b70100012478ef9c36c019c40100ab1378337800b5b7a8b858e1f7192400b52473b8b70132712b89cc01004927883f741681821f, 0x80137d04592d00d6d82400d7b501cbd6d8cd2d24360100b5e4ced5d7b7deb8badd62e1bddba69c13b6218838c25540b23600abcfd09cd133d4ad222d00b50180, 0x3ec471442d00b501862d19c4f7c01de1499cb87633b747ad01000186d7b52dab36cbcdcf9c33ad44f7184947762d00ab78779c44c0c43600d7b5b736b86224, 0x900b573b8b7adb1b27b55756507666b47588609252f09000173832d2d00d7b501bf3e839cc413192d62abb6b721babda6368847d3544eb2010038755540b236, 0x13271d7b52b890900d7b50173b8b72ddc099c85c0dbc42444777e7f1f01002d0173d7b5330936b1b27b55756517075a090027884075178182203600b50949, 0xbda673622d47a048c2554fb2360009ab736201d72bd32de221882b00aeaf522d0009b5abb7babda601d754b2273f882b0001d7b5b832b7710912d277cfcbcd09, 0xbabda60154b209bff6f939e19d9e5a883d428d610e09009a9b3d429c0900b501096273ab12b7babda62be13ec436d354b24ea01a7ab6480100092be1b5abb7ba, 0xe14783090001369a9b9c423600736209d32db5abb7babda60131369d9e88c23c4225b28d2e3600bf314388262125903600736209d32d01e29d9e412b00b5abb7, 0x9923478474197300b5012bbf49b1b25509b8b7adc2475d58f40f7300478622252f710066765207806200061d585200e56d36009a9b9c422b00627309d32d2b36, 0x553662713c747e7f1f3c00b5012bbf49b2b109b8b7733c9e71ad78383c00b5012bbf49b1b25409b8b7add374485699197800b5012bbf49b1b254099d73384887, 0xdb247b3cad64e6e8d3566b1a1986990d38886b007e7f1f7b007886f744780022252f78003c012bb509b8b7cc3927887300b509b8b7cc012bbfdcdb2449b1b254, 0xb2553ce56d3c00733cb509b8b7cc012bbfdcdb246b66767f07803c0066767d0658f7447f007464067d003c012bbf09b57864f9746b6b00b509b8b7cc012bbfdc, 0x91922a0100546bb50139b1b2553609b8b7ccbfdcdb243c66760716806d003c019a9b4101006b3c543f5400b1b25454003c019d9e416b0073b1b23c543c0073b1, 0x419e16118074773f3db3b731a966be072ae56ab93c5300aeaf533c00bbbc2a009b2b410900b509b8b73c6b540139b1b255366d37ad746438e6eee8e92ced2623, 0xbfb36d6639495a6d00bf31435a6d00bf11185a6b00015309bf7d065580111898884a58860d55000754e59e614255001707e5615400010652584af706000109, 0x7649278855004321885f00cacbcdcf24da3139765500010953556b6dad77727b5f396638738564584af753000f036e8500f40f0f001d489973005f5a031d585f, 0x1bff9496458984a8500096dcccf73cbcd7300096dadab5377727b85646b41143d9e7c3f73000109bf584a84f72823498d7642389e6b00bfcacb24cddacf555f, 0x81821f0b001a19998500e5e6e805821a190b8f0e0c700b000d0b700b005309b3733139767300b3735309bf9e414285764398888be50d0e8d73000164584a8b00, 0x8c6b42f99e76380b0009535573777b72adab8c646b8c00e5e603e856858c000941143d9e7c39140009535573777b0bd30b007464e5e6e80f566e7d0b5e414285, 0x7c1b000b9a9d1f557677311f000b9a9de50f5d031f55802004530081822020000b9a9d118077546d1f00037b1411030081821f140009bf535573abad77720b14, 0x76a593c451ea1a25153000b9a9de50f5d0353118077076d03000b9d1b1f3f9a5576773153000b9a9d7464030f5d1f00531b641b000b538b9658f74e4c1f1d1b, 0x3f035316147631abad38ee04e8e7105d572c870a269192300300454851a22c00f41010002c045df4100400e759e9452ced84232c00030b9a9d53118077176d31, 0xabad03330bcc276608676846e5870e1b000103abad33cca4723a249cda0f002c8726239192300b0001030f10646a3a588b61f7c4333eab3c4304000b9d9a1b1f, 0x14851f00014a860d282f1b0001033a7412147d16600f0003abccad330b0f1b1f248e9c89d20b00bf39498824000103abad33cc66767d3a9c06cf77cbcd1f000f, 0x9f4e43c02a765bb9023c626a24001f2403e5e61bc43e261320071b0003e87a8033ca3c5f38260001033b74647d3614e613e82400039cc06dc48be5e61b747de8, 0xc03e5c43766606028013157e020003570b0f1f246027e5e628e87a33383c0f00132017280064588b4cf76c4e270001570b0f1fb3b703241b588b4c50f7c463be, 0x1f02e5e61b242743265a1320170200021b6d040f1f42033e8393c4c550c7c9270001046e033b0f666935aac27520175a4e491ea024001f040f0364588bf7c44e, 0xa295e75050c07700500458723040b009192300400022d03000103023a746412147be5e67d16e85a1e1d18a00200040f0302abad0b33c99cc0c4c5c7020003b3, 0x59870a080002ab320941c0055684c697c8c95159870a050001ab0510594b456505000201ab32419e370934cc6367693d080b054bb03675390776050001598704, 0x3fb0050002ab32059d9a370a0b5987105d08040e66393f2eb0040001ab4b45a57565396676070b00029d379a5684960851a20a7616111e800a00393f4fb00a00, 0x9416d9e313976a916113d80170759361e0b4da10900014b0b000234050002ab32040b09419e3705761611178004000204ab329d9a370576161117800b004039, 0x1a201400013a140002471200090a030c045f43ca880e6f127b0f0002250e0002370c0002320a0004b3099d9a31396d037616118017070a590b4565090004b305, 0x780a00040912ab8343090002710900013b050004090a030c0f3ee0c4c521c78812a0480b147505c91c1a790400090a030c040fe021883ec4140b364810756007, 0x9d9e02428d0801230b010075c21e200b000129010002220200042b9c050b0333756513102007605a157e183e83c40c070002440c000409880a0eab8a210b0002, 0x2000401095a880a0e02abf721ca6f7b19010003015a88020cf701000458860d0200040307bf010c5886022f0d666d49cccf72080100cdcb08000407c0c45684, 0x304010a0511073966065480020002040a05667f060600b37207000103765539b3720500042b9c0303000201280533750300ab030202000104312b9c28053875, 0x102088001000305020452020003010405540100030666030007030249030003bf030008070700050103110800060505000209060002]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 946323 1620896 autsM_0 autsA_1 autsB_8 specs_8 [] 8 8 255 63 289 30 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1620896 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_1 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6],[1,0,2,3,4,5,6],[1,0,3,2,5,4,6]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 515808) = true := by decide
private def ptags_9 : List Nat := [0x5e4710005a471000564710005e2710, 0x5e8710005e6710005a671000526710, 0x5e4810005a481000564810005e2810, 0x5e881000568810005e6810005a6810, 0x5e4910005a491000564910005e2910, 0x5e8910005e6910005a691000526910, 0x5e261800562618005e9310005ab210, 0x526618005e4618005a461800564618, 0x5e861800568618005e6618005a6618, 0x5e2818005a281800562818005aa618, 0x526818005e4818005a481800564818, 0x5e881800568818005e6818005a6818, 0x564918005e2918005a291800562918, 0x5a691800526918005e4918005a4918, 0x5aa918005e891800568918005e6918, 0x562520005e9318005ab218005ab118, 0x5a452000564520005e2520005a2520, 0x562720005e8520005e6520005e4520, 0x5e6720005e4720005e2720005a2720, 0x5e2920005a292000562920005e8720, 0x5e8920005e6920005e492000564920, 0x5a262800562628005ab120005aa920, 0x5e4628005a462800564628005e2628, 0x562828005e8628005e662800526628, 0x5a482800564828005e2828005a2828, 0x5ab128005e8828005e6828005e4828, 0x5e2730005a273000562730005e9328, 0x5e8730005e6730005e473000564730, 0x5e9330005ab230005ab130005aa730, 0x5ab140005e9338005ab238005ab138, 0x5ab248005ab148005e9340005ab240, 0xa9062010910620108906201005e9348, 0xa946201089462010b9062010b106201, 0x9c46201094462010b9462010b146201, 0xb1882010a988201091882010a446201, 0x944a2010bd882010bd482010b988201, 0xbd4a2010b50a2010a44a20109c4a201, 0xa44c20109c4c2010944c2010bd8a201, 0xa4a220109ca22010bd8c2010bd4c201, 0xbd883010bd483010a48830109c88301, 0xb9ca3010b1ca3010a9ca301091ca301, 0x9c4e3010944e3010bd8a3010bd4a301, 0xbd4e3010a48e30109c8e3010a44e301, 0x920c4010a4a230109ca23010bd8e301, 0xbd4c4010ba0c4010b20c4010aa0c401, 0xbd504010a49040109c904010bd8c401, 0xaa4e5010924e50108a4e5010bd90401, 0x9c525010bd8e5010bd4e5010ba4e501, 0xbd525010a49250109c925010a452501, 0x8a506010a4a250109ca25010bd92501, 0xba506010b2506010aa5060109250601, 0x9c526010b5106010acd060109450601, 0xbd926010bd526010b5126010a452601, 0x925070108a507010a4a260109ca2601, 0x9c907010ba507010aa5070109a50701, 0xbd907010bd507010b5107010a490701, 0x9ca27010bd927010bd5270109452701, 0xa49280109c92801094528010a4a2701, 0xa4a280109ca28010bd928010bd52801, 0xc000000040a4a290109ca2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xbc000000a40000009400000084, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x7940000078400000774000005e4, 0x89c00000894000007bc000007ac, 0x8dc000008c4000008b4000008a4, 0x92c0000091c0000090c000008ec, 0xacc00000ac400000ab400000994, 0xb1400000af400000aec00000adc, 0xbc400000bb400000b3400000b2c, 0xcf400000ce400000cd400000bcc, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xefc]
private def c_9_0 : List Nat := [0x5200528b5995cc11ba14719eafa18017079050bd167311b3d9e006ab58e942000950a0370a9c62250009478cb1280212b83cb8172498480090566fae4f30900424fcef003bcfc7e, 0x81ca6092b14cb25a71004160f0614801b6b312959727905a311e1414b289ced771f44a00399ca8429004264b0c85b6d707905381728e45a0082141489686bc3b1c5c2cb2789400b8, 0x302f84a0064028e33741c2c4d0d42438c7118ac4a28ba0036c4a5038cddbe7524381620b35320ec838589e1a85871922315894511c00211857e76004de71266baea732e844060528, 0x9b9c61e8e840a053018141206290042e1d0d47000e33712831906b41c2c510d43438cb118ac4a286b003226f1b21479491d15ab95e3f35801b625281c51c79701d492b235b217442, 0x65000188215ae97e288e45a366b00094186b410ad74285fcc65f3012801048d0e2fc00ae578fd7400129aca0bd211958cc7349ac00259bd00e26b87a3884a4158a682ae578fcd600, 0x6d18db4003f031d279052e4ac801f0f542838418d890d00419980c8398a100075bb0f50700164b94283001700a400f59eaf1f33c00855182c92b972802626c5fb2808e100391ca77, 0x16801df2f129ad673070a0c08ca139b0822d642e428795c3a49c2d002edb064062e45a0006328027e252cdca6ca133c90565cb689c79058a9908c139cd5c2d10b384e008685176bc, 0x35ae4166440a84540b003bcd6b312a08f3423707d425c31ae0acb94782cc6000518d2863003bcd8bf92c150701814120679003bcd6b312cbe60e141c060503820b504ba0fd08d905, 0x2549618ca38c2c0850214d90c0b1333056ba144ce640a003be4b0c85b28dd420e41603028240c4c009acd0160077894d62d3181194270082c825641ae014264002800ef318940827, 0x2b001df00419085aa4282e86ced771f45a005eb6cc42d003bc15072512e4b0c38ac21650371090c285d02c4a194a09c802700265001d13801028c0f09400ef2093d8a0b003bc4a0a, 0x138b5e02878a18850a85c311c3287c44ac63893e228f98a91560fb7f3f1fa27003d1ec63003bc850a85c311d0f88bd224f68a3e22af922be8ac0077940ac7571ab46432003895831, 0x229d580914619c8eb73a80214c1490551800331196c75003bc94ca35801de0a83bfc4e09020b5e02878a90850b86238650f88958c7127c451f31522ac1f6fe7e3f44e0077829ff07, 0x6d9426f40a0bc99c03701d8ec004aa68b0ce003bca02d5d3986c2d003bc947113141988f002910c6b021d4000a8389cd62d141d54827003bde0f10541c50272142a170c250c8aca1, 0x1b1d942940ca55345b3b00128992d25000ef053fc4e7547b6ca0719bd0270f0a0ce9e33b9e4f67d3f1b14960764743e2263893e228f98abed9cfc3b001fcfd67001def07889cea8f, 0x5ba785846003bc4e0a3aa3db6509bce2807116d06753b9e4f67d3f1b148ec1c4a340e8d12a0ed3c2d000e4a69d4a001de0a139d51edb284de802da09c6713a9dcf27b3e9f9496014, 0x2411c00ef56a8092460020a14835f8a2633016801de0a138b4850a41c2de10c789291cdb285021f11a0c48ad148a9148cc04894d18b64e91d6e9e1609c00ef28108d24660ad93a54, 0x7789ca6b32cbc8a8ba410515eae50c5814c2739a4bc2c61a5dd8182b24c82615c958000306b80ac0077bc1e254003198e6929801de270541cc50a41c2c5a2886051b004230f5589f, 0xa360043e5000c8202002b50a0301801de275627c044042008005313accb2f22a45814a15d2b95e820a1586e1761ba12e5f163acbc2151a1406170008470d210801de4130ae4bc00, 0x1801de461eab13e48108021466072442e0077c2a170c29acdb65c365080600138288eb30150992590a42906bf010004e0a59970046e6c2846c144100800ef13accb8530505c3e82, 0x3736194a10f8846e9f0e8f916a00c9050a020010090bc1b80024344021080210041cc41700008145401bc8b2cc839880600778084e0a8542e1803838b4501710811b8776e840ce92, 0x182408193f106351930ac8b05b8bb55ad428c33018c90bab95e200d00142bb0b86400c4528d02e004da703409004965e030180002096d80c00ef1382804038020c2eb36d9660d42, 0x3d848000304810fc41188d140121e360c80c7504800030481063303f1f02440363226342272bcb68b1d08da4120000c12cc6a030b05b669000042252f468006ba9c6231001a17a86, 0x10b6018cc365083e1906001ca1e150f964cb4f9543200019f9944a50c218a7b3e3b5b00c66394706c573c9e0f10b800d0c45ea194a033f02482040c86824171f361406406129d4d7, 0x3be008380c0a070413acc04bd09d08d9050980004bd13accdc130fae82600778097aca05362008313a0824c50604c6ee9622bd3e6017bb026001a84d4c414084c00033f3289417, 0x120eda217000e444d00d001de1313acc04a419870e2c80c9e1c0b92486400ef6fae090190009d66020504c32a45d07c6cc9098004e0a0b9b9b0144107d74190009c14c9a1050f217, 0x6e0b03c008b01cde970d0022c08382603200a11ba2c19550fc44ab6825ce098688542a00a11ba2c7737aada09712261a2150c800262759828321737361941436208661f0d2a8eeab, 0x5984c2ebd0f2fcd8046504c00ef13acc26020baf5c3169807844785cba89e1e003bd70e92708800020baf44eb3a11b826e18b4c2371d2a3c8151f9048645239205504196eaac34aa, 0xb89c328d0084cf40e0425d301a2a3c922922e82000884488034000501010dd040002e1313828d9423707904190d375b87a0c8001413838a03eba0f0004eca022091a260b8000427, 0x5284800ef1382992b00627c7aa024911460e003bc905121af018000389c328d05011b0140104818c46995c10000b89c328d00810260a04370ee076ea5c20980d151e491491740e00, 0x838a17436180edd004003bc1413838084e170ca3408016c0500e08148a106ba058856ad33900400ef0389c328d05011b0140b804040841a3a1f108944e2a0e0934d684e04000365a, 0x4387d2c59829b17a360232457090380002ef014010e501b3b5dc7d0200002ef8002506824310804000509c04138380548bd144017436648791a044484030e80080004015ea901413, 0x4b164d857352f8100077806008380c0a07044e26d0e7182aa52c0539875c8a836a88d0080f9b9580500005df004d825068d4d108a08662b305c166c82000017780a008380c0a0704, 0x3b931140b5b0941a066f00800017781405004e0250e8346a6484045eb3068d33592c5671549389ab15b83c0a0000bbc050004a1d06050423468501b3b5dc7d0280002028021d061f, 0x43108060000824060300009de0102a081337030140050198450406003bc02422821a6e090280004540200200020100002ef41a1c129b0101d1a05210107ebd660d1506b258ac6071, 0x858200005008240e0001c280a0002009e4030e014060002009de01793cdea057b8a166cc28018a4363f81400ed771f40c007780a4b2638c9c6729664a850050001004ef7901406bf, 0x290311ab80a9e1c0b924818000801815de8e02801de02028040e0304028948d5f8b636968e07c2a223c2e5d44f0500012025eb6cca288382800050080d200900021df0c040000605, 0x301d0c040000810037c00c000501810c603000080ac801000040587814000b050080c0819008000a77820940b000180e820500014060300010ef038240202028ce1e06640d8507f, 0xc0202043e4020000811f40100010027f008000809051140800]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 480904 515808 autsM_0 autsA_0 autsB_9 specs_9 [] 9 9 511 63 194 37 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 515808 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_0 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 521888) = true := by decide
private def ptags_10 : List Nat := [0x5a6710005e471000564710005e2710, 0x5e2810005e871000568710005e6710, 0x5e6810005a6810005e481000564810, 0x5e2910005aa810005e881000568810, 0x5a691000526910005e491000564910, 0x5a9310005aa910005e891000568910, 0x5e2618005a2618005ab410005e9310, 0x5a661800526618005e461800564618, 0x5e2818005a2818005e8618005e6618, 0x5e6818005a681800526818005e4818, 0x5e2918005a2918005e8818005a8818, 0x5e6918005a6918005e491800564918, 0x5e9318005a9318005e891800568918, 0x564520005e2520005a2520005ab418, 0x5aa520005e6520005a6520005e4520, 0x5a2920005e4720005e2720005a2720, 0x5e692000526920005e4920005e2920, 0x5e462800564628005e2628005a2628, 0x5e2828005a2828005e6628005a6628, 0x5e8828005e6828005e482800564828, 0x5a2730005ab428005e9328005a9328, 0x5a6730005e473000564730005e2730, 0x5ab430005e9330005a9330005e6730, 0x5a9348005e9340005a9340005e9338, 0x910620108906201005ab448005e9348, 0xb9062010b1062010a90620109906201, 0x94462010b9462010b14620108946201, 0xbd862010b4862010a44620109c46201, 0xbd882010b9882010b1882010a988201, 0xac4a2010a44a20109c4a2010944a201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xbd4c2010b48c2010ac4c2010a44c201, 0xace22010a4a220109ca22010bd8c201, 0x91ca3010bd883010b48830109c88301, 0xa44e3010bd8a3010b9ca3010b1ca301, 0xa4a230109ca23010bd8e3010b48e301, 0xb20c4010a20c4010920c4010ace2301, 0x9c904010bd8c4010b48c4010ba0c401, 0x9a4e5010bd904010bd504010b490401, 0xbd8e5010ba4e5010b24e5010a24e501, 0xb49250109c925010ac525010a452501, 0xa4a250109ca25010bd925010bd52501, 0xb2506010a250601092506010ace2501, 0xa4526010a49060109c906010ba50601, 0xb4926010a49260109c926010ac52601, 0xa4a260109ca26010bd926010bd52601, 0xb25070109a50701092507010ace2601, 0xb4907010a49070109c907010ba50701, 0xbd927010a4927010bd907010bd50701, 0x9c928010ace27010a4a270109ca2701, 0xbd928010bd528010b4928010a492801, 0xa4a290109ca29010a4a280109ca2801, 0x240000000c000000040ace2901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xc4000000bc000000a400000094, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1d4000001c4000001ac000001a4, 0x47c000004640000044c00000334, 0x4dc000004c4000004ac00000494, 0x5640000055400000504000004f4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x8a40000089c0000089400000774, 0x90c000008ec000008dc000008c4, 0x9ac000009a40000099400000914, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xac400000abc00000ab400000aac, 0xb0c00000af400000aec00000adc, 0xb6400000b5400000b3c00000b24, 0xcd400000cc400000bcc00000bc4, 0xdec00000de400000dd400000cdc, 0xe3c00000e2400000e0c00000df4, 0xe6c00000e6400000e5c00000e4c, 0xea400000e9400000e8c00000e7c, 0xefc00000ef400000ec400000ebc, 0xf3400000f1c00000f1400000f04, 0xf6400000f5c00000f4c00000f44, 0xf9c00000f8c00000f7c00000f74, 0xfcc00000fbc00000fac00000fa4, 0xfd4]
private def c_10_0 : List Nat := [0x6943a1f1a8846e39118ec4a3d138a4562d178c5405841a780d144626256a0008746a36d287c42391d8f44625138a4562d178c538074f1b9ac481c56d400073340729e004faf4994e, 0x69b51acd86d51a8f1977471df1d7847de32079485e7227a48deb247b49ddc0070bb65527080b08268938020ae1a8804e6680e49c010e040057a01000224e08003ddda3f4f8dea200, 0x7a002863e7980254d29e4f67cd36a3560cf184436130c8542de400512c604f1004a9ab017c3fdf4fe7dac4012a6abc022a25891d44003c1f88ef0004f25b30974bdde00695068544, 0x1300278d29ecfa8946954ae90efa4cca953479505e94e2aab4060a9b5326e269c4e44c009ad367426a2b4a7cf511a191a3d1300132c01ebd400cd674f11e90130980141a73ccaa73, 0x6934da8fe78d05404b1b11528f10022540232630940000195de6737f001a541a1511a6d46b361b546774aa9149a54ec4cf4a5bd9e800018297af60034a793d9f5128c26a3c1402f4, 0xa7909e63745091e2965030896a0000f4a8964b00282d269b51acd86d36db8f4a15128cee955229212a7909baf17f0f4a89478800c8d269b5046861ea2496f7a0d1d44a754145fc00, 0x6d519b6dc774aa573ba43be93329a2826a264404a9e421bb7888df700980064091ac5824510712a4468844f28023910003022214880069506854469b51acd86d519dd2aa4525e812, 0x66b38bc5e003b5ef0e1b8f93ea0002004c44692492c0aa78f93ec4270ad108e12a1400ad5e955000069048834f3c801a52a94bf277289ecfe80f87dbe888006934da941a135a88d8, 0x2f130744f061d874004c2f8088e448f80a873b0e874001e99d0e041d9d808004009888d2a7a807c9f1bbe1f4fb7ebfe0102273d4bc24119c11c0b4c2f876043b288000b279d81600, 0x4e12028b6020007a40620f000d2018fa9e3a000988879403490aa200829ea5e1208c749f458f8aa4b43be07afa46bedfaff804088e113c198781100198e21d330014ab52391c00f5, 0x8d442371c889e63b128f44e9d148ac5a2f1801d3c6e6b120715a0b003484c443ca00223a4f8f008f62753c6ea75414816004fa01a4924c9784823a7238ce877b95016981d8114e76, 0x8001000f87dbe89e0005d404c446934da82c20a2a9e10088512a0a1d91d906164838a077088009e0c3b11c00d626361b43b0011890a7541482800692591c2b0dad022006902e1d0f, 0x1d53e08080502c4811803fdfa4f2f0f46c404f04400874b86cbc008140c220066b38be0b00541a40b020f8aa3aa7a55740a02002a02622349a6d408a013e3c1d811ee4f273f604ff, 0x608080004a809888d269b50223aa7978100a0e22876470a2b8945b3b2bc32503b8440011a809888d2a782816242f0f4808e5e08cbc0020a7c723753aa0a43a00012a026223487c55, 0x1c00005059d845e4260033da06108801a40282b4da8d57c3e6573b793be673202001a550131100811400b08279a7a54205545118284f553f5ff008140e08023c134709a010000409, 0x13001a50569b51aaf87cc1a0e8b1588d3c9b1e934005328aa41a003b81c9a9d0ab2c120d5f82400120b30c9a006934da8026aaf44c2c20a287095240ec88005bae0b63b0029d5052, 0x4801a42c53100569b3383c2ecb07801a40282b4da8d57c3e4883e134094ea81c2c4a24d13001a40282b4da8d57c3e4883e3425476578341c90f004835164d11cede4266633da060, 0x3b83832763e210921a390f480bc11a3806075f85c000282c1a0e0912011a44015a1c1e0002348050569b51aaf87cc1a0e441f25476571307910487803c1a7704868e83d202f11a23, 0x7064347c350ac469e56328b05a1004926ab32a9886475d85c005a2e2e45800014160d0704890d0176934da8d57c3e53cac1e88d0e2600024140282c1a0e2402349a6d46abe1f20d, 0x40020100349a6d401415ab066bbe20ed97cb6db804048901e411f0e9143c6ea187023272640400014160d0704890d00f130b0fa190ba101e000b8241404014160d076934da8d5, 0xab44120001004086802001a40404ca9404102000048241864306b3806cfe810a02400026934da9056ac19ae8241be0eb076c865f2db35b7072646e81000014120c3201004a80201, 0xe43dab100480012040134a57299dcb250ef1f0901abd17108c80d00209073167b40260d0000904830c01002d269b529e733a3560c7b0f3e0eb0778120def93d08c7a0d5e1014213, 0x203dc60f0000808e207800048f480d01a0001010d20900009c20400348040102416554f20a8004000200802824186012249282e4c250e1bd021b02001a4090690408d36a2f55a3e, 0x231553e2e0a054dc170d064da21182c8360008024e87a1b06800040d06108170008864b30a800200d17104221400034761e098001e1004b941e000784012e4078000404318400002, 0x569045c110a8001e100480808e64039dd0e975105d69523061d82e0f054dc170d05832b33696c60b20a8000404049b0028241870307f3d1143000399a03c1c0001004090787826e6, 0x10344aaa1a0a922c90e8c56a16000242a4c0689410160c068069f1732192610400012ba5f2fc245da7068000202038546e0c0000404060a0da160002104830c8200010068542695, 0x41cc2806a73987c0600024201506894294e1f0580c921fb158c5d03000040d030d1221d16ad40c0001011186e2eb1d8a56031f80c00010101a255d2a82c8c371758e56031f82c00, 0x1b158c5d098001a01008001006340340009030406e8a358f8020362b18ba08000340c060006c0c95568500c00030344a0b030001e09068544a060f04d54e6171569c06000241e10, 0x592c6c454a054000908018108b438d8280004818020d01010140b2622806075f97c1cbe371f40a6d3e07c0e0004818020d01010140b26228065d03af8dc7d061b4f81f03800020d, 0x2622806ba0904c0ee7743a42815531012e5460038340c139b40600078401206040041a0202254140b26228060709b9dd0e95d0482aa62025ca8c00a038526e070001a01080240e0a, 0x60381e00010d466910700010060580c1207008342014439206c891e84d7a1208a90800c000280e0700028063b058001e0901819cc462aa281400048181e10040041a0202254140b, 0x520bc020005008080908014266d3e0cc4e20372ec2e2f390d87a9e02800080a0680cb2053e01400110603c40140003c08023683c000f02028f8110003c1a19078001e04011b81e00, 0x880cb6030001002d1020000401081000200008200e9b00800040c078bc08000a00558020003002010000814040301c1603008342009071b82e19369f00a20452f4e448250486ca3, 0x20040462008000203052c00200]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 946323 521888 autsM_0 autsA_1 autsB_10 specs_10 [] 9 9 511 63 171 34 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 521888 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_1 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,5,4,6]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 497312) = true := by decide
private def ptags_11 : List Nat := [0x5a6710005e471000564710005e2710, 0x5e2810005e871000568710005e6710, 0x5e6810005a6810005e481000564810, 0x5e491000564910005e881000568810, 0x568910005e6910005a691000526910, 0x5e2618005a2618005e9310005e8910, 0x5a661800526618005e461800564618, 0x5a2818005e861800568618005e6618, 0x526818005e481800564818005e2818, 0x5e881800568818005e6818005a6818, 0x5e491800564918005e2918005a2918, 0x5e8918005e6918005a691800526918, 0x564520005e2520005a2520005e9318, 0x5e852000568520005e6520005e4520, 0x5a2920005e4720005e2720005a2720, 0x5e6920005e492000564920005e2920, 0x564628005e2628005a2628005e8920, 0x5a2828005e862800568628005e4628, 0x5e8828005a6828005e4828005e2828, 0x564730005e2730005a2730005e9328, 0x5e9330005e8730005e6730005e4730, 0x8906201005e9348005e9340005e9338, 0x89462010b9062010b10620109106201, 0x9c46201094462010b94620109146201, 0xb188201099882010ac462010a446201, 0xac4a2010a44a20109c4a2010b988201, 0xac4c2010a44c20109c4c2010bd8a201, 0xace22010a4a220109ca22010bd4c201, 0xb5083010b4883010a48830109c88301, 0xb1ca301099ca301091ca3010bd88301, 0xbd4a3010b50a3010b48a3010b9ca301, 0xa48e30109c8e3010a44e3010bd8a301, 0x9ca23010bd8e3010bd4e3010b48e301, 0xbdaa3010b5243010ace23010a4a2301, 0xb50c4010ba0c4010b20c4010920c401, 0xb4904010bd8c4010bd4c4010b54c401, 0xbdaa4010b5244010bd904010bd50401, 0xbd8e50109c8e5010ba4e5010a24e501, 0xb49250109c925010ac525010a452501, 0xa4a250109ca25010bd925010bd52501, 0x92506010bdaa5010b5245010ace2501, 0x9c506010ba506010b25060109a50601, 0xac526010a4526010bd906010a450601, 0x9ca26010bd526010b49260109c92601, 0xbdaa6010b5246010ace26010a4a2601, 0xba507010b25070109a5070109250701, 0xb5107010b4907010a49070109c90701, 0xa4a270109ca27010a4927010bd90701, 0x9c928010bdaa7010b5247010ace2701, 0xa4a280109ca28010bd928010a492801, 0x9ca29010bdaa8010b5248010ace2801, 0x40bdaa9010ace29010a4a2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0xe4000000cc000000c4000000b4, 0x13c0000012400000114000000f4, 0x33400000174000001640000014c, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x7ac000007940000078400000774, 0x9940000089c00000894000007bc, 0xaec00000adc00000ac400000ab4, 0xbd400000bcc00000bc400000bb4, 0xc2c00000c1c00000c0400000bec, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c]
private def c_11_0 : List Nat := [0x7138dc8e772b98f600742d9822e1d1e0f6743a00128741b9d00039191e0f0005cae8ab1c0008c1c163746d2c0701aea3600160558b1b0008d8ec82b4680085420c63200683a0b0e8, 0x32b307a02003a1c45c42c6892618d88d944834a78040b092d94a55291f8ca3a01001d0e22e216344911b28909e519863670371804d1c011d0aa7e1d194f61d3500800e821a58304f, 0x8d88c04563a018ca7b0d1f8040058ac0a87e003a1c4612e38dc8e5730e8fce72aae5823b03224d85003001d02c52310345732b347a74003a1c4853097234498d88c042c523143457, 0x30982c6f09a5a38030100058136204c00693a2593d1c093114ab6159495e650c8ed122600030166903001c45c42984471a24c6c04963a098ac6065120166901001c485309723449, 0x738b09e130ea18c0226582d92484c0109cb65704804000e8bd5a1d003a0269819108c813003a09c393204c00e88c80916a71e8b19acc2b81800e22e008622842218c0238d3289248, 0x6934dd4eb3f069f4067d9a134141f049569448a1c720d102f5785306800301f5584800f42e82c00217d81800e22e4640c1a3f009487b1600800e88c809c45c71b91cae60d1f8867b, 0xd0a9ead16934dd4eb763b5e0f17982c2413221a1340f09001eaac3603c260074008307e0d0a9ead16934dd4eb763b5e0f17982cde591f83488ac362c828545584800e801061ead1, 0xd3d5f406092e0a27622b45a4d3753ac74fb87c4625138a454221d379641a44362b164142a2ac1a007a84c889d3403c3a0066b322c6e378442200010a824cd6615c240074008307e, 0x3f3ec0cea0d3ac24b8288358c2002204b43902001d00d09008523c021681a000eba4b818819fa041a10a1d7031289fd0204291a80800741eda67e0d21c628468b483a0074008307e, 0x681601a007401004a703086030284c69f50485416170c06c220f06753b1daef78bc8161205128ca961d018000a371bc2c0a003218e5609001d0eb754341a0074009a2d20c3d5f4d3, 0x10a2e1f1088c4a27148a8447e2c18104e418000080c2a67034ae0d003399b0e06c5e1ed16944230210d34c30a7458b05e1d068007e4038874010e06a6534ea763b5dcac559183400, 0x683cda180d265d4ec76bb8d0465580800e803010042a8745e302145c3e21118944e2915088fc58d16934c34733c0680002030aa1d178c08408200baa834007401808021543a2f18, 0x74ba9d604030e4ea3a3c8d5409f2681000e8013a5d4eb41a04745b019b8de1603001d0022c9cc7283408e8065b02001d00202018550e87c5e211888886248b89c522a11160fcb210, 0x28b08a60735868000a652ec1c0337860000274834b694490299490071bcce4c3c80cecb51a0407c9d0680004e874ba9d63a3c8186a904992870b81e905320d002813e4d03001d002, 0x5c1282411003a0040474ba9d6ec76971f4fb1003472b714c3de11178c49e71305c522a110d0e8f2c35e8d4945944aec26500680004e92d868f2bd053281c4c3386800022d861167e, 0x2a83400027416cbc3305801d00274ba8b8eb763b4080d0bbb9de2978a99e42005844b61a27a2c240a02000045b749e4348b5c11566ae23840ce6e0b068004a0906800e8010e87a79, 0xe014d418003a004d16934c2e21102294c298743e203a278e4b68b0c08c00e868b49a6d46b40612d880429faff7f084006e378583e0000bf0020074010163a0680c76590e8017ec0, 0xa001d03a11b884c8b279f88a132228c64484904c00ac362c82654669ac2813003a0043a2d80c46e2248296a100c1204a9e5c8b80ace3803c4c00013a0745b0506194392b229724e, 0x208dc45f42214745b019d826262482830b52409420b94f0f05ca50e1491e1300009d03a2d88dc48b279f88a1451911641c2a148d607610e5148d460946eb64a8b44c00740c89092, 0x3a8a800e83c0a000260202c021f01834ec4f3f1ac8a5429ac900440f0a04c00011f0500074008080b0087c060d0e8580e70610e4ea2309a10249212b1d920913000240a0900004e8, 0x130a116433f115ec0b0fae020f9160505a7a4e289082e26a6c5800743dc5a00743e0580009874080b091245000740cc4c00011e43a000202c3a010f80c1a264584826281504c0002, 0x3a1a2130001016130e89836f58090c108b0200008130e898161f1422c86fa3f114ec2c7da15081b122a4a8b2280784e1b000090427003e9f6c764aa0121b312a44e1b00010261d, 0x80ad9e33000090631003a07830003a0722f00009102d000802e29530b000e8760a000e87589c002610a2c92210022d4e1e08335985712001d03d0f001d301130211608003a1a41b, 0x188e000e81d0dc00040402842ea138a1da060986c66d56bb65b4db6e375bcdf703856a101a2395e3e198000808050840c19220b5422026b28ce0e1a00008ee160b4542f180c406b5, 0x27bb470ee5991ca8670b198c636120b0521a0d00054311789000e97a90c4200040843e0800020481210884000404085d4270304c360a198dc6adb44b6868d95a0e1aad7108002e4e, 0x5ba5d427143b43437030d470ee5a07822b8161285a890c844000b74ba84e28768686e061a914fc89771283cb810800045b0d000261b04069a67e0311410000408486ea0309c5045, 0x271442e26a6c340003388b8260422c860b239ac2c6a268443e032925c2600229f8220003388b80b0912410000204c36080d02dd2ea0309c6adb08be9aafb6bb69b206000101021, 0x5898108b219f82286300642cb2359500c00020200ce22e02c3e260884c282a490958ec911024c411003a0641300019c45c1302116430882c3ea2239ac26b808055381a668c05411, 0x7d8a924200a8001a080202c024f3f218c0190b2c8d6540a0001a081b84c0003040341a0008820160301800020b0f84400080580402000302c160001178160003074100002019c45c, 0x4e83800045a0415e2b078b4d817078001a0305820020a2781d74565c814a46a0b0001a0b040049e53039ac0e0009834060b04005164f0a0545ec22981cd61400034100109a2c9efa, 0x82c0614051dd725625b281e000402c02142a8141c6007000060d0982c021104059842f478a814b50903c46200b839200e00044060d0584c0206052d420c25d0bc1c94339ac7c46, 0x350140e000604c540f0001c1a2f0600004036101c00080980c160e03004aa074582824b92b03194250112c906601000060b03004280a09039720f2b03004ca300801c00011f40400, 0x680806102baf80400028296c0d000201c0f1282800070604d24080002c100a008340a5235014000a068209e0d0001c268b05000260c038341c0f01804100b05058308f1293838b9, 0x280802063100400020200c44020000806110481400050182972030000814c901000040704120040003004b8070001c181503000040605a7804000683c1c2e05800220b]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 946323 497312 autsM_0 autsA_1 autsB_11 specs_11 [] 9 9 511 63 180 39 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 497312 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_1 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 776864) = true := by decide
private def ptags_12 : List Nat := [0x5e4710005a471000564710005e2710, 0x568710005e6710005a671000526710, 0x526810005e4810005e2810005ea710, 0x5ea81000568810005e6810005a6810, 0x5e4910005a491000564910005e2910, 0x568910005e6910005a691000526910, 0x5e2618005eb210005ab210005ea910, 0x5e6618005a661800526618005e4618, 0x5e4818005e2818005ea61800568618, 0x5e2918005ea818005e6818005a6818, 0x5e6918005a691800526918005e4918, 0x5ab218005ea918005aa91800568918, 0x5a452000564520005e2520005eb218, 0x5e6520005a652000526520005e4520, 0x5e2720005ea520005aa52000568520, 0x5a6720005e4720005a472000564720, 0x5e492000564920005e2920005aa720, 0x5e2628005ab220005e6920005a6920, 0x526628005e4628005a462800564628, 0x5ea62800568628005e6628005a6628, 0x5e6828005e4828005a4828005e2828, 0x5eb228005ab228005ea828005aa828, 0x5e4730005a473000564730005e2730, 0x5eb230005ab230005ea730005e6730, 0x5ab248005eb240005ab240005eb238, 0xb1062010910620108906201005eb248, 0xb94620109146201089462010b906201, 0xac462010a44620109c4620109446201, 0xb18820109988201091882010b446201, 0xac4a2010944a2010bd882010b988201, 0xac4c2010944c2010bd8a2010b44a201, 0xa4a220109ca22010bd8c2010b44c201, 0x99ca30109c883010bda82010ace2201, 0xbd0a3010b9ca3010b1ca3010a9ca301, 0x9ca23010acce30109c8e3010ac4e301, 0xbda83010b5223010ace23010a4a2301, 0xbd0c4010ba0c4010aa0c40109a0c401, 0xbda84010acd040109c904010bd8c401, 0xb24e5010aa4e50109a4e50108a4e501, 0xac525010acce50109c8e5010ba4e501, 0xace25010a4a250109ca25010bd12501, 0x9a50601092506010bda85010b522501, 0xacd060109c906010ba506010aa50601, 0xacd260109c926010ac5260109452601, 0xa4a260109ca26010bd926010bd12601, 0x9a507010925070108a507010ace2601, 0xa49070109c907010ba507010aa50701, 0x9c927010bd907010bd107010acd0701, 0xa4a270109ca27010bd927010acd2701, 0xacd280109c928010bda87010ace2701, 0xace28010a4a280109ca28010bd12801, 0xa4a290109ca29010bda88010b522801, 0xc000000040bda89010ace2901, 0x540000003c0000003400000024, 0x13c000001240000011400000064, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x334000001d4000001cc000001b4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x8c4000008a40000089400000774, 0x9140000090c000008ec000008dc, 0xadc00000acc00000ab400000994, 0xbc400000bb400000b0400000af4, 0xcfc00000ce400000cd400000bcc, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xef400000eec00000e6400000e5c, 0xf1c00000f0c00000f0400000efc, 0xf4400000f3c00000f3400000f2c, 0xf7c00000f6400000f5400000f4c, 0xfa400000f9c00000f8c00000f84]
private def c_12_0 : List Nat := [0x214740014141a63a0069ba5d4eb763b4d4e88cbbde2f27a160f01b8d16438ba3490a320069aa926428d002371e8c801d1198ec69d000333a9d8ed7746e3ce8003a0ccd30034ccc66, 0x783d1e00074baa3922763cddaf1783c001138a199549321198010a89c4c00d374ba9d6ec76c79dd253014166a427478007c5704a4a0069ba5d4eb3548a410482965751d8f001a71d, 0x759a9e1187999a291d5d164a078521549c5e5a95400e90d84834b94da08ac0f67154f25500160a0a25a938a0008ac59e60069ba5d4eb763b4d5198fc7954668d1962aee504823658, 0x8536822283484400d374ba8d4eb2ac90a0668d455e723904623f1928001a6e9753add8ed35141dcef2c871e2ba79109e8692c06cf050003a4a078520689c7d59ad4be500034dd2ea, 0x40054aa0069940641149920aad46a9a436703e181682146a406050003556a204723062d50018044b347081aa006a355a80024358aa006d3d42201349d438110040dfa01052e80200, 0x4d2781e055f1c8005d2e2793c00349d43aec0034ca0803fa80b04b391ec6a48751a8f0a4758709c59348642e9b5402018be39001a6505524e343285154ee652c281400067b42147f, 0x7abf614488d14000590e21c900069921d2111904400a0281c9744824001a69e259ec9059753ac90003b920f6605a9393c9e0034ca0803fa80e477358c8907b303b16a7c0c85c9ca9, 0x5504478873391052318933e222c474561b108743c880069aa9271a088f10e672842ccc448933e222c464561b108743c88005524c2865221b1a22c2320c88002a91052673380022da, 0x929c0c0b410a35203033801a0ad301f15c1b0d06104660034e16995b3fa18e47fb6db9006ec05bd0270b8c8c0069942350b222656d0c7236db8dd6f37dc2e322001a6508d42ccc93, 0x33001a6502345088116db70d4dd6f19cb2e04ea1dc4e472c5dcd187447e43233939e482933800aa6d149c8004428045aa6c33a00aa7b301f15c190c191a4670004488d536140cc1b, 0x2a974c8a907b3992620aaf1820831000306469190005c25a74aa0022140224633920cc802a9ecc07c57060ca646911800d333b50a0462204490d68a455ecf77c3e5f4fb333f24a60, 0x6e1900050401fc88113d980f8626a9b10e0704994c8a96083c2ac931000ca176099400d328110f6603e1fc8c116a358ee62328a0d8870385c12c131000a0443d980f8b5401fc229d, 0x23045aa1d100a0d69d2a9751455000a4a07f22044ca9d43870da1d18a3858205798800503f910226232a750e1c149b4520069910a0112cbadbeea6f374c81c3601d8ac33099400db, 0x2695cfa780d13c002922140226c4386d027c03980bcb35a13d10210f22c4200279313e4f00110a0113fa0052623d980f8553621c0e092e3002e156483c18bd14800c444281ecc0b5, 0x4e8a1188e1888400d30e8a4885008964caeb6fa05d4de0db74d8640e07400462204442d5142749e600e9716a5d102283a00698448c2122354509d6a358525059ad0ba20421314ca3, 0x34c9e46088753a421486c34763d2090e055f3181e0c2025c823a2a814009b428bcaa00699408c110ea1d3a2814868e2420d9d8f444370b040a8398946ebf4d1009e00230443a87, 0x640785a2f588740005698384c6c348c8220002ae1340e13150d80f00044a044230753a87140845820029c0442f5801400110ea750e211611850292806c34823893c0ab8060959c05, 0xe800c2086202000d36d108e4d167848240002ae036103fb200e194e86400056d1a9020f08874420743944440f0001598ca3188800d3361a4642100015b46a408455070100c44e8d, 0x111453a07022ec220007b68fe800a85da416159c4240002b68d40f0909822213f86c1e0002b4c1eda35191bade54088a21910880ea124e8f1be1d0d1f4e21f09001b480368206289, 0x34acc401f001d526100e8001eda35044422c0c8ada42a0a9bc320007b68d411108b11e7115059a4190003db46a088845881380c51a2a690585671090000a0f6d1a8240b0da042217, 0x69055000b042ec04003621c080800015a6da3503c2221130b044514e848327f0d208e22b690a8308d18890041d1e0211202001d5d85d5587400d35d8098ab91e0743e5901000085c, 0x74ba878eb0c0000a026983c47138a4120d058387210113a8f1d7097504800020288c440f898383681088022a2307801b402010000a6a01230dc8e188c0427107088a28703ae02e16, 0x702c28176382000058182808000284830010581028b7008000a080c0041c1b4080400d302888105174ba9d63c3482c36045da040e0800014446c04028161b5da040e080034c4269, 0x586c08810708810513c16144a3050486c981b9e428136100c0cbb018016ec722a7006140001414222896146a22b2452e4e260e528120001444512c288ac3b1c25c14000286c0881, 0x84018000269b50060001015a6010183c461189c520822144153a1c2a1d464a4511600200028050e0310818a8a451160060000a1c0621749a41478520687079489349c7e030000a01, 0x2000020202819d27704088466c34960a635522587006000040a02749dcfe8006020d82366b2c1a523d020000102ba4ee542c29010000181404d36b35c42d80788e2714833660f09, 0x81014772c290a679078dce84d252ac2200028281c5348a589c4d1a2541e0002828a6351c2581c0002005000d0002c040511830000a1102c0008030141c0a00010027f040000c04, 0x17060009d4385124a9198f45e850a000b4495ca145e14000180a04009dcb0a4299e02011091381c13529306c94098006e4d4a84c000a0302150ac5585c2c1209000be60590480005, 0x9a5d2c0f23a952a4c0a29c86c80b855620e00050beb75490c28000a0f4b4920a00028352c12d72850c05000141f984b8b90c21492334905000184a8d07c9c430b830002d9293886, 0x61b14c2090001410060381c00040621c0a0000814165102000020c06820080503028ee0e4381d70170ab482c792b9e020095e804000102014140606820ee58299e1481007044244e, 0x100c084c489146c98018001205698f008000181808a10180006066902c0001018196201000080c080b8180002040342a030001c14b80100012010200890010000406d6008000e05, 0x1004149100800080101878020002031200400014040b228080004029a00a0005820041602800060b010ac08000181d080300004140b]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 480904 776864 autsM_0 autsA_0 autsB_12 specs_12 [] 9 9 511 63 171 32 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 776864 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_0 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,4,1,2,6,5]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 1832096) = true := by decide
private def ptags_13 : List Nat := [0x5a6710005e471000564710005e2710, 0x5ea710005aa710005a8710005e6710, 0x526810005e481000564810005e2810, 0x5aa810005a8810005e6810005a6810, 0x5e491000564910005e2910005ea810, 0x5a9310005eb210005a891000526910, 0x564618005e2618005a2618005ed310, 0x5aa618005a8618005e6618005a6618, 0x564818005e2818005a2818005ea618, 0x5e2918005a2918005aa818005e6818, 0x5aa918005e691800526918005e4918, 0x5ed518005a9318005eb218005ed118, 0x5e452000564520005e2520005a2520, 0x5aa520005a8520005e652000526520, 0x564720005e2720005a2720005ea520, 0x5a2920005aa720005e6720005e4720, 0x526920005e492000564920005e2920, 0x5eb220005ed120005aa920005e6920, 0x5e662800564628005e2628005a2628, 0x5e2828005a2828005aa628005a8628, 0x5a682800526828005e482800564828, 0x5ea828005aa828005a8828005e6828, 0x5a2730005ed328005a9328005eb228, 0x5a6730005e473000564730005e2730, 0x5ea730005aa730005a8730005e6730, 0x5ed330005a9330005eb230005ed130, 0x5a9338005eb238005ed138005ed530, 0x5eb240005ed140005ed538005ed338, 0x5ed348005ed148005ed340005a9340, 0xa9062010990620108906201005ed548, 0xb146201089462010b9062010b106201, 0xac4620109c46201094462010b946201, 0xb1882010a988201099882010bd06201, 0x9c4a2010944a2010b4882010b988201, 0xbd0a2010b48a2010ac4a2010a44a201, 0xb48c2010ac4c20109c4c2010944c201, 0xace22010a4a220109ca22010bd0c201, 0xacc83010b48830109c883010ad22201, 0xb9ca3010b1ca3010a9ca301099ca301, 0xace230109ca23010bd0e3010b48e301, 0xaa0c40109a0c4010920c4010ad22301, 0xbd104010b4904010ba0c4010b20c401, 0xb24e5010aa4e50109a4e50108a4e501, 0xb4925010ac525010acce5010ba4e501, 0xace25010a4a250109ca25010bd12501, 0xaa5060109a5060108a506010ad22501, 0x9c526010bd106010ba506010b250601, 0x9ca26010bd126010b4926010ac52601, 0x9a5070108a507010ad226010ace2601, 0x9c907010ba507010b2507010aa50701, 0x9ca27010bd107010acd07010b490701, 0xace280109ca28010ad227010ace2701, 0xad229010ace290109ca29010ad22801, 0x34000000240000000c00000004, 0x840000006c0000005c00000044, 0xc4000000b40000009c00000094, 0x14c0000013c0000012400000114, 0x554000003340000017400000164, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x8940000067c00000674000005fc, 0x8c4000008b4000008a40000089c, 0x9140000090c000008ec000008dc, 0xacc00000abc00000ab400000994, 0xb1400000b0400000af400000adc, 0xbc400000bb400000b3400000b2c, 0xcf400000ce400000cd400000bcc, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xe6c00000e6400000e5c00000e3c, 0xefc00000ef400000e7c]
private def c_13_0 : List Nat := [0x8ac7e2d175980164b32d20000314d9f075010c9e90b207138dc8e5732019c070c8019ace36338008f4008500006b35c36d890000f4850d86c00170ca5032003b11dce006ab9cec76, 0x332f8ac2810b1cf06b09b1442003d2700656001586ea81b800d069609a000e83dbe1f2fa8f451f8b37ec69fd1b7fc022a1709a157a665e8011e8a25c5400d58ac7d67188cacc00d5, 0x2cbd1ea032b2b45037003a0f6f67bb54749b4011dacd77c365f2da6db717a4010b193a6f6f0ddbeb5700e0ae4b520dc00e83dbe1f2806a91decf71d1018c6f531a06eb51c164aea4, 0x2005d14384193896a25f02c28690c80174c72e9a4007623865d0e9750e936803db59ae377c3657af96d085b69d6e3744200741edd2f66abdc744775a6dd8801bbb436ee0bbc114f1, 0xc3b042382c8dd4883511458cc9399015aed469d0be11428e000ba6397ce800399d0ead339800705752288004e25a406e005a2d4b421001d832e83dba46eea758e9d89b40085da1b, 0x3a800ec402f800ec31188005a30090e000a0508bc24007400412003b386030b89c8024010080002096380400760c8e202ea4924dd218189f032003b11c323a4d8c500e874a4926eb, 0x938c60df3d3802ee64798d72143782ce4cf0a0014cc7330517c14001d9cae0001d9c8df002d16ad56c37800766bb54010f0d43972225a800ecd65a000ec7c5080223103e000ec3a, 0x5e800ecf061800eceb5f000ecea50801ce191885060153aab08c2c3c0482e6e0a000ed2037001a6d40a85400768140d8704854160d0784424600018b9c325f561d59d1237285bce2, 0x76c7c8c2c46888f0514d0215ac70894948c92f0b4004b52044a2746494400ac6308544371b801ce190a1edd22d509e8eabe0bbb114bd2fab18c222bb41a20c0a001dabd77bcd86f2, 0x412d3415001d88e19891f06040563387e1c73395c8b57138c38003b36038d66b870008d3f0483837522e44c1c0030584671b800281873864f6e9438b5427a3aaf9d8373997e3c15, 0x7380402000c824707a0a05d24930080400e704a512a010a000282d1880402003b11c0293490602a01001d916470c87074ac399023c15230b0f0126b4823ed76c1a4345008a415aa4, 0x3a50ea11a065381c001d8761900004f2840a9ed0e1a8aa342a0000a18f2840a06892e2091f916e31037d06e019b98b8ac162e15626120f1921500004f28447b6040125a3542800, 0x5a069aaf8469a06ed87ca984087110b4969a0418d38c929020003710178969a168000279421edc41271881be377019492e65317022ac5c0b022000e09138191e8159826001d86424, 0x615576ba311cd580c0029d2e220a80002240c1e47084240d164801b2605e1d4f28c18555dae8c4735604400013c8e10c083d1f43824040000215431e470260402000013c8e10811, 0x74a2834a11b864409c3c0e4220000860f238421e8fa243dba5681a86a85aa681bb66181910369b6dc08b742a0c2c948429a5d18ce6ac0600002240c1e47084592006c96178753ca3, 0x1860100c0b9e470840a068cae25338c160e6fb3dc05073270ac5c028440a00009e5081a3292424a6560801c2c642e0e0110000430080605cf23842044489c0c80c0acc01800707b, 0x5eb7050c73526d002102a9066dd4b8140066323019461028000218421e470080605c06053dba5141a86a84d037862f94c2027089d80b3c29d7a3313ab1606a3190938c52c00c0001, 0x6000643b56830000101a4d2a173d214700504294160500194d00b00004f21006b409e9b0381194080000406934a85cf4383ca14f6e95a06e1aa16a9a1b30c5f295b423760401adb, 0x3c844f6e944a849a194d810c45c7c3e446ba65839784515a8d32530880002383c80d26950b82d226702891184d4d81c08cd061701cf87dad978fa15a813e2e08800ec4107000ec0c, 0x4a85c169133844fa811207cf6e9449e5424d5f26dd807021706ec0090397414572c89604000d8aaa30a00126958f451deb361c69e51b7984cb2ab09000020349a542e0b4899c0a38, 0x8035a06f011f470083dba542196383a3d1459c6a364314a5c0400008114a840680d2a10681bc0a93121edd22250af832ec6383a3d1476acc251a0380a371c4ec740400008140693, 0x27a958c675fa442c040000924946833c140700335986b0280004924a1edd2885086406c75688caad0678280800008e004920747a28b38d46c86294b80c000101a5526170281108a5, 0x1500c0002492502e033e891d2a15f3b0f71e8a3b5deb361c69e51b7984cb2af0200004924a0101c033f8ada6d20980c0001020907079012492817062b40a6d1f26d047730ae84a07, 0x8788e1c07001da20050000924940b80d0a7a37388fee30f37d1ce0253995a5d020000202492502e033e891d288508d8b619411dc98040731caa0737a94ce1d5fa44f29b031813cc4, 0x69b4826050000c049274aa57cbd7601400030124808e902a857abe76010000101249281701a1416a53d0e0f27b74a2036a102a380e4c0f31cee6a30a6cb45444ac5880f222a00a00, 0x180003010100004010080002944905c067a428e01679528400805141edc47f7187856df472096ee0251c8e2e668aa0ba4f65a6c0c6c462a86a010001004924a05c067a029b8fe2b, 0x40101838020000c4c02000100c080c0100002e8020000209]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 946323 1832096 autsM_0 autsA_1 autsB_13 specs_13 [] 9 9 511 63 128 41 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1832096 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_1 hmB_13 chk_13
private def autsB_14 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,5,6],[0,3,4,2,1,5,6],[0,4,3,1,2,5,6],[0,4,3,2,1,5,6],[6,1,2,3,4,5,0],[6,1,2,4,3,5,0],[6,2,1,3,4,5,0],[6,2,1,4,3,5,0],[6,3,4,1,2,5,0],[6,3,4,2,1,5,0],[6,4,3,1,2,5,0],[6,4,3,2,1,5,0]]
private def specs_14 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15)]
private theorem hmB_14 : autsB_14.all (isAutWord 7 63920) = true := by decide
private def ptags_14 : List Nat := [0x526d5000564d5000524d50005e2d50, 0x524f50005e2f50005a8d5000566d50, 0x5ab25000566f5000526f5000564f50, 0x564e58005e2e58005ab350005a9350, 0x5e3058005aae58005a6e58005a4e58, 0x5a705800567058005a505800565058, 0x5ab358005a9358005ab258005a9258, 0x526f6000564f6000524f60005e2f60, 0x56506000525060005e306000566f60, 0x5a92600056706000527060005a5060, 0x5e2e68005ab360005a9360005ab260, 0x566e6800526e6800564e6800524e68, 0x56506800525068005e3068005a8e68, 0x5a9268005a90680056706800527068, 0x5e2f70005ab368005a9368005ab268, 0x566f7000526f7000564f7000524f70, 0x5ab370005a9370005ab270005a9270, 0x5ab378005a9378005ab278005a9278, 0x5ab380005a9380005ab280005a9280, 0x61082000590820005108200041082, 0x421020005d0820004c08200063882, 0x621020005a102000521020004a102, 0x432020005d1020004c10200043902, 0x632020005b202000532020004b202, 0x6e2020004c20200063a0200043a02, 0x6cc020005d3820004c38200063b02, 0x5990a0005190a0004990a0004190a, 0x5298a0004a98a0004298a0005d10a, 0x6e18a0004c18a0006298a0005a98a, 0x4c38a0006e28a0005d28a0004c28a, 0x4c1920006dd0a0006cc0a0005d38a, 0x5d3920004c3920006e2120005d212, 0x5ba9a00043a9a0006dd120006cc12, 0x4c39a0006e29a0005d29a00063a9a, 0x63b220006dd1a0006cc1a0005d39a, 0x4c3a20006e3220006db220006d322, 0x63b2a0006dd220006cc220005d3a2, 0x6cc2a0005d3aa0004c3aa0006e32a, 0x6cc320005d3b20004c3b20006dd2a, 0x100400000ffc00000ff40006dd32, 0x10240000101c000010140000100c, 0x1104000010540000104c00001034, 0x112c00001124000011140000110c, 0x12140000114c0000113c00001134, 0x13340000132c0000122c00001224, 0x143400001354000013440000133c, 0x145c0000144c000014440000143c, 0x14840000147c0000146c00001464, 0x166c000016640000165400001494, 0x1fec0000199c0000198c00001874, 0x20340000201c0000200400001ffc, 0x2044]
private def c_14_0 : List Nat := [0x28002829802800d182292b818100282a81d100cfd0444248d00093913cd000414348cf0092903c4800cf984748994700454699cf00ce96474897ce00454697ce, 0xce4782d000d04c80c5078200670c0e668000a8676700607f4a4c00809b4a4c9a4a00494b9a800060588128222a7f002a9d4a4c9c2a00494b9c2a00287f2a2b80, 0x7880515100d4781b1c797800191a79d4004a94d300478b87d200c5678b01d100d18b393b8a8b00383a8ad10067883a3b89670038398967004a67650c0e666500, 0xd8d900d6d744439193d5d8009290d7d700c70fd70041429193d5d600c90fd500c5c8d400519f7b007832798b747a00797a1b1c7b7900191a7b7900511478009e, 0xb0b80aa300c2b8b0a098090899a100b80808000b0a99a000c501d282d37a2a7b7b007bd4d99e8fa4a07b0051d5a0009ea1a29e009ea0a39e00c5d4c6d9d90051, 0xa300dab0b3a1c20c9648b5b8756ea30302867500b0b3a1c20c9648b5090b75da00d3505812cf484293913c480081281dd300c2b0d397090b969600a30896d300, 0x4546973a0088893a838485463a002a9573004a658cd90c00510f0900b0b8c20cb3a19648b5da7508a3090302860800c20c6e7309089799480900c2b8b0040586, 0x405890500d0080c3b79d47280678b3a2c0c0051c93b0008d0090c787382397b3a800c0051a49e9f62613a423a006191413a003ace85383989390088833a3b85, 0x302f89460065c54a059407239b24ad4f57ab1c46986f1e2f706100403f994600565e2345004d541a11c460c30e3b00c5ce47070500b0b8c205880302890300a8, 0x5940761199b244f1a6e342d891900234e196e332e8919003d3e99610019bb5b001b1c5353004a65d4c5c6d8600e0daa033b0594075cd745614e5b1b245f466f, 0x535b19565e93459a266a35892e6e3e1e99190003ba5b5365c54a059407199a4f19004f616e2d2e894f00575f276a36892d6e3d1f994f0019575f24190065c54a, 0x3d99701f2f6c555d36269b4f002dbf5200c1934f6e524f00c0bf52003e1e994f00a8534600b1b2523b005119190065d44ac5c6d88cd560030594073b0e0dba46, 0x7886e1f99711e6b525d35369b53002f30935200ad454f001b1c6d4500034d4e4f5c6345239b246c34886e2f1e7034004e034dbabcbe65c54a0594074f52886e, 0xc54a0594074d34a9ac4f534089706b1e9820553f932e5c23249b230065c54a059407565c2d5793711f9840215540002d2e93570024339b5600034d65c54a0594, 0x572d7193213e98350065c54a059407367121983e932f5d27359b3500525d35369b36005105c68b877207343f4a945300c7143f008f16189c3400033b461c1b65, 0xd6145558643428cb5662cd5b72ce471d5600678bcc5b0005537201675600817e5500514a6560d4d63e0051544d68665ac8c605d65301396707721a45343f3588, 0xd405c6a2d5a4a53967a60772a73f9516189c150051544d4e35040d3e56d459107911341410003e5081225b72387c2b6d108e15179c1000ce471d5b00513ec9ca, 0x3c04004ea84d103b040d6f0b0aa097761a5081281d10004d4e101559111000544d8066041150815b72678b382c7c622b41427d1100518079110f62110051c59f, 0x8f8d4b0a0051244033149d0d00518a6e1f713652145d8f8d4b0b00510a5c63242f8a4033149d0a002d6e1f3d760a00a83b040d6f0b0aa09776d3505813cf9391, 0xb5072298b6d0d604a3725329d9c171100317d4442920d0045295812924142930b0051ce394e0410a80e8006689fd4c60172a2c9d81c45a4d5530a0b400d149c, 0xa2c9d545a5a6a71495189c24499d0f005147127277670f3a0f005179450f295812904142911200480e806807110051390a113a0f2c798b740a000ace394e0410, 0x329d9c17010051d21c450b0e8068b4c601123f2313b601000365c54a059407b7408836711f219813004795189c24499d120051a811d2470f0e8006689fd47201, 0x897002545a20983d932e045d26279b02008830af890400b71e209802006b0101004e01b902bb69bcbd01004ea810040a1147d20f0172670650296d0d604a3725, 0x8f0100012a020001020100d0787a7967720200d065d17b720101000c0819b43b23461c1bbbb601baa9ac4f02010003ae02af368840575402000365c54a059407, 0x2014301000201440300020c92020002d00302004c410303003e037f4291097972678b2c03003e934255605828228d494b9c03000280020001d9020002010c, 0x3010c9301]
private def chunks_14 : List Nat := c_14_0
private theorem chk_14 : checkSymLeaf 480904 63920 autsM_0 autsA_0 autsB_14 specs_14 [] 8 8 255 63 169 35 ptags_14 chunks_14 = true := by decide +kernel
private theorem solve_14 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 63920 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_14 hmM_0 hmA_0 hmB_14 chk_14
private def autsB_15 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5],[0,3,4,1,2,5,6],[0,3,4,1,2,6,5],[0,3,4,2,1,5,6],[0,3,4,2,1,6,5],[0,4,3,1,2,5,6],[0,4,3,1,2,6,5],[0,4,3,2,1,5,6],[0,4,3,2,1,6,5]]
private def specs_15 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15)]
private theorem hmB_15 : autsB_15.all (isAutWord 7 1047984) = true := by decide
private def ptags_15 : List Nat := [0x524d50005e2d50005a2d500007a04b, 0x5a6d5000566d5000526d5000564d50, 0x5e2f50005ead50005aad50005e6d50, 0x5eb250005e9250005a9250005eaf50, 0x5a2e58005eb350005ab350005e9350, 0x5a8e58005e4e5800564e5800524e58, 0x5e3058005eae58005aae58005e8e58, 0x5e9258005a9258005e7058005e5058, 0x5e9358005a9358005eb258005ab258, 0x5a6f60005a4f60005eb358005ab358, 0x5e9260005a9260005e5060005e6f60, 0x5e9360005a9360005eb260005ab260, 0x5aae6800524e68005eb360005ab360, 0x5eb268005ab268005e9268005a9268, 0x5eb368005ab368005e9368005a9368, 0x5ab270005e9270005a9270005a6f70, 0x41082005e9378005e9278005a9370, 0x4c082000690820006108200051082, 0x52102000421020006e0820005d082, 0x4c1020006a102000621020005a102, 0x6b202000432020006e1020005d102, 0x5d3820004c3820006e2020005d202, 0x6190a0005990a0004990a0004190a, 0x6e10a0005d10a0004c10a0006990a, 0x6a98a0006298a0004a98a0004298a, 0x4c38a0006e18a0005d18a0004c18a, 0x5d2120006e1920005d1920005d38a, 0x4c39a0006e29a0004c29a0006e212, 0x4c3aa0005d3a20004c3a20005d39a, 0xffc00000ff40004c3b20005d3aa, 0x110c000011040000102400001014, 0x1134000011240000111c00001114, 0x122c000012240000121c00001214, 0x13340000132c000012440000123c, 0x143400001354000013440000133c, 0x1874000017640000144c00001444, 0x18940000188c000018840000187c, 0x19b4000019ac00001994000018a4, 0x1dc400001cb400001bbc00001bb4]
private def c_15_0 : List Nat := [0x2d444b169e559c0015939e0081889c89464e181a559d00518b8b008158779b92934945442b464e141a9c7273419c003e40559c007b010100819b010100109c10, 0x477e237c68484e1411131873831a847300957778464e79147a770003026b9500931f20949f9594002b2c609f009b8192444b169e559d009b8192889c898a8b9d, 0x4d2b2c1b6d1a465c02340871653534009b819288898a8b83a04b169e5516002d2e95a0002122609500442d2e797a65830037386b7a003c3b6b79008c48780060, 0x9b81925888898a8b9d942d2e777326781171166509086b080036356b1600019b819216934944831134110081514d2b9f7e1a7c4e340026781311341100587851, 0x57777116703a396b16007b521100900f0e52090001130800819b589201089345442c2b77097116703a396b01009b8192089344452c01582b77797a7009009c01, 0x820e5905040f26254a0f0066840f00900e0f931f204a0e00909155008c4d5b512548520021225051007b4a50002e32494d00508f49007b7d4a7e340001091113, 0x998d5d828e2055858615005b5f0b245d55009a1f206015002f310e0f005f8915874c0e00909b55100f0e5e59050458112f316a040030326a58008c909b551012, 0x541e1c1d76040004448e8d13510e0f15325a071f0e000444936692061f001f20501500044b44474f170f0004448e8d13514b5b0e075a0f30150e00111595130b, 0x1c5b51251a1b686c1441721a00011b1b001b123e406c1b0013125612001b3f6c1b002d2e111c002b2c111700010f0f000e13127d044a7e0f0004445115694b17, 0x30325f1a0010088d788e160002465c0a0a00010a0a00161a10081d57465c1e027071390200465c023735711e000110134d5b2125481d00167b34464e520f17, 0x18218000112120096974c1819121200010505001d1e0f1c1721155f2000982c1f00010707008c8d4d04788e1e0034260424175f0400084d1625235f1a2c491d, 0x3a700b003635670a00010b0900022d3149050002050911797a0870577702000a021d7b344e1e0f07171c1f04625a2920686514380537126f183d721b845f0500, 0xd00373867140016084d26245f1a2c49130008050b130b00021608105b14132f491300011313002b17797a137057771300015514001008571625265d0903710a, 0x33408000503040400031c050f05001008570b1d13090c6403710a3a7003001008570d0c754243740c000b131d100857091464670d0c3b7542436e0900010d, 0x7b7d1180287f630d00050d05000a043c38650d0005020103045b0c513a366505002b2d6a0c000a04780b000803050922155f0a00010317090004010100010e01, 0x177b7d063a39904c45051933544f532a0500677e0500040a0207030805625a6528350d6f2904000701020c07000b040a0203080507625a6528370d6f290700, 0x30402012701000504630400040739040005060a080c090b1205000901980c0005900600040b07060500030a61030004070b03010503]
private def chunks_15 : List Nat := c_15_0
private theorem chk_15 : checkSymLeaf 480904 1047984 autsM_0 autsA_0 autsB_15 specs_15 [] 8 8 255 63 127 31 ptags_15 chunks_15 = true := by decide +kernel
private theorem solve_15 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1047984 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_15 hmM_0 hmA_0 hmB_15 chk_15
private def autsB_16 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_16 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_16 : autsB_16.all (isAutWord 7 2090416) = true := by decide
private def ptags_16 : List Nat := [0x5e2c50005e6b50005e4b50005e2b50, 0x5e9250005ed150005e6c50005e4c50, 0x5e2d58005eb350005e9350005eb250, 0x5eb258005e9258005ed158005e2e58, 0x5ed558005ed458005eb358005e9358, 0x5e3060005e6f60005e4f60005e2f60, 0x5ed160005e50600056506000525060, 0x5eb360005e9360005eb260005e9260, 0x5e3068005e6f68005e4f68005e2f68, 0x5eb268005e9268005ed168005e5068, 0x5e4f70005e2f70005eb368005e9368, 0x5e7070005e5070005e3070005e6f70, 0x5e9278005ed178005eb270005e9270, 0x5ed578005eb378005e9378005eb278, 0x5e9380005eb280005e9280005ed180, 0x3a182005ed580005ed480005eb380, 0x6b2820005d182000641820006a182, 0x6410a00064c020005d3820004c382, 0x5d38a0005d30a0006b28a0005d10a, 0x5d3920004c3920006a19200064c0a, 0x5d39a0004c39a00043a1a00064c12, 0x4c3aa0005d3a20004c3a200064c1a, 0x64c320005d3b200064c2a0005d3aa, 0x11340000112c0000111400001104, 0x187400001324]
private def c_16_0 : List Nat := [0x688aca1a6a55542e00b212e9d4542e019a1b54d19700decd86c580167054e512f61ab4b25404f3e828380058e9e6f40ad8b2d8b006ee2d37, 0x4141080494d4aaa888017756d72fbb490802cededc2e01cbe7f6cb002a5e7212ccd5da5b598b2ae540152f39ab459655ddbd7e9604200bb5, 0x963800f212c78099841824464f49320021c8b443220184e011d364030b141801c4094d280070f23349801c4ca4c1c00bbab68514e306e79f, 0x8928994053008e1b386275150100bb007004312513293008207386dd800c013293065352aaa03004ca4cc2647030488d1d920800e1f34892, 0x84285a7510c380198a28c00285c618001d352aaa03009d4540600a8204001822e95d5b1938c1b9e7d0500400117756c1ae5f76f5fc030003, 0x81000608100053a7a8048a285c60801c1c45471060c00a82061e2162e92e5b780c0034c1c4091b554aa861c00712213a8863400c0e0d347, 0x1008298040032808003041408100086050008ac404001930800115940c0020658bdc78c2dae0808003acc5957080018406020ce]
private def chunks_16 : List Nat := c_16_0
private theorem chk_16 : checkSymLeaf 946323 2090416 autsM_0 autsA_1 autsB_16 specs_16 [] 7 7 127 63 53 15 ptags_16 chunks_16 = true := by decide +kernel
private theorem solve_16 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 2090416 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_16 hmM_0 hmA_1 hmB_16 chk_16
private def autsB_17 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,1,3,2,5,4,6]]
private def specs_17 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_17 : autsB_17.all (isAutWord 7 1686432) = true := by decide
private def ptags_17 : List Nat := [0x5e2c50005ecb50005e4b50005e2b50, 0x5ed250005ecc50005eac50005e4c50, 0x5eb258005a4e5800564e58005a9350, 0x5e2f60005a935800569358005ed258, 0x5eb260005e5060005e3060005eaf60, 0x5e2f68005a936000569360005ed260, 0x5eb268005e5068005e3068005e4f68, 0x5e2f70005a936800569368005ed268, 0x5eb270005e507000565070005e3070, 0x569378005ed278005eb278005ed270, 0x42182005ed280005eb280005a9378, 0x65a020004c1820006a1820005a182, 0x4c38200065b020006b2820005b282, 0x6390a0005b90a0004390a00065b82, 0x5438a0004c38a0006b28a0003b28a, 0x6a192000621920004219200065b8a, 0x65b92000543920004c39200054192, 0x65ba200065b9a0005439a0004c39a, 0x65baa000543aa0004c3aa00043b2a, 0x101c0000100400000ff400065bb2, 0x112c000011140000110400001024, 0x13440000132c0000132400001134, 0x177c000017740000176400001354, 0x1874]
private def c_17_0 : List Nat := [0xaee4d324e9a639015abd8ae0272e306994b010d92994010284e9a62900a654b50a004a97314a900ad5219b0c01788521432c5c015850cb97, 0x76f0703002593a1005a39017448900e6299954ea5548964190119728366591900b8d9c3aca3988c022c6ae7e2808b1a39eae0294a5d2eca8, 0x244340e122148308b1400ced24003690e8a34052a752aa44b20700330d4831a001da6b6c68300c9d011835dbc1e3405c7a3003a720de8c, 0x1e0400932217b4584c187085221e0c456b144100284e9a616011469956aa6a4342444058bca133e4c02b46aa6a434ba0072649fd66ce0593, 0x1a662930658c402012b5a036c10544c48c46e545360202d300a0060b76f078200b1f45a40594b40040520a05d203100080b56da810431dbc, 0x43487450800b820400092065810200c81830138081013c0810006849a2040191a0420356a8dcd805c90100046960500e1d311c200205c100, 0x41820200104801410053487450a00c4538763840004b030004181000824002040013514e1d8e04001]
private def chunks_17 : List Nat := c_17_0
private theorem chk_17 : checkSymLeaf 946323 1686432 autsM_0 autsA_1 autsB_17 specs_17 [] 7 7 127 63 54 24 ptags_17 chunks_17 = true := by decide +kernel
private theorem solve_17 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1686432 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_17 hmM_0 hmA_1 hmB_17 chk_17
private def autsB_18 : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,4,1,2,5,6]]
private def specs_18 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_18 : autsB_18.all (isAutWord 7 1037744) = true := by decide
private def ptags_18 : List Nat := [0x5e9210005e2910005e2810005e2710, 0x5e2618005eb310005e9310005eb210, 0x5e9318005eb218005e9218005e2818, 0x5e2628005e2920005e2520005eb318, 0x5eb328005e9328005eb228005e9228, 0x5eb330005e9330005eb230005e9230, 0x5eb340005e9340005eb240005e9240, 0x5eb348005e9348005eb248005e9248, 0x944a2010b9462010b90620108906201, 0xad2220109ca220109c8a2010a44a201, 0xba0c4010ad2230109ca23010b9ca301, 0x9ca26010ba506010ad2250109ca2501, 0xad2280109ca28010ba507010ad22601, 0x334000000040ad2290109ca2901, 0xbb4000009940000077400000554, 0xdd4]
private def c_18_0 : List Nat := [0x384140105a3bf3d0420f210086388e380e53968dc54c0b5312e8d44c0dc41a69d3ee90530238b7dc08533addc0df8861, 0xd8401d7b61008e90c104007b0401039c60c015350e0c5007efcf41083c830289c71c04ce1a7efcf41083c94039913013, 0x430c02430c00f371bd030196b40c004208008a2eb080a8c36b080141491b8e0faf10084040b2f1040213c41001357e0, 0x4081c410020d50800835840020700800c15d8c42003042201003103002]
private def chunks_18 : List Nat := c_18_0
private theorem chk_18 : checkSymLeaf 480904 1037744 autsM_0 autsA_0 autsB_18 specs_18 [] 6 6 63 63 36 12 ptags_18 chunks_18 = true := by decide +kernel
private theorem solve_18 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1037744 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_18 hmM_0 hmA_0 hmB_18 chk_18

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_6 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_7 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_8 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_9 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_10 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_11 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_12 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_13 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_14 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_15 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_16 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_17 G hModel
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_18 G hModel
