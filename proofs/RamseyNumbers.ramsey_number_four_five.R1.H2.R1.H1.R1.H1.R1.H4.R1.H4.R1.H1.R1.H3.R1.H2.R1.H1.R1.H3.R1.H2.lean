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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,5,1,6,2,4]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 1006240) = true := by decide
private def ptags_0 : List Nat := [0x1804738b1c00f28b1402d28b0c00f28b, 0x526710005e4710005a471000564710, 0x5e871000568710005e6710005a6710, 0x5e4810005a4810005ea710005aa710, 0x568810005e6810005a681000526810, 0x5a4910005ea810005aa810005e8810, 0x5e6910005a691000526910005e4910, 0x5ea910005aa910005e891000568910, 0x5eb410005e9310005eb210005ab210, 0x526618005e4618005a461800564618, 0x5e861800568618005e6618005a6618, 0x5a481800564818005ea618005aa618, 0x5e6818005a681800526818005e4818, 0x5ea818005aa818005e881800568818, 0x526918005e4918005a491800564918, 0x5e891800568918005e6918005a6918, 0x5eb218005ab218005ea918005aa918, 0x5a452000564520005eb418005e9318, 0x5e6520005a652000526520005e4520, 0x5ea520005aa520005e852000568520, 0x526720005e4720005a472000564720, 0x5e872000568720005e6720005a6720, 0x5a492000564920005ea720005aa720, 0x5e6920005a692000526920005e4920, 0x5ea920005aa920005e892000568920, 0x5eb420005e9320005eb220005ab220, 0x526628005e4628005a462800564628, 0x5e862800568628005e6628005a6628, 0x5a482800564828005ea628005aa628, 0x5e6828005a682800526828005e4828, 0x5ea828005aa828005e882800568828, 0x5eb428005e9328005eb228005ab228, 0x526730005e4730005a473000564730, 0x5e873000568730005e6730005a6730, 0x5eb230005ab230005ea730005aa730, 0x5eb238005ab238005eb430005e9330, 0x5eb240005ab240005eb438005e9338, 0x5eb248005ab248005eb440005e9340, 0x910620108906201005eb448005e9348, 0xb1062010a9062010a10620109906201, 0xa14620109946201091462010b906201, 0x94462010b9462010b1462010a946201, 0xa48620109c862010bc462010ac46201, 0x91882010bd862010b5062010acc6201, 0xb1882010a9882010a18820109988201, 0xb5082010acc82010a4882010b988201, 0x9c8a2010bc4a2010ac4a2010bd88201, 0xbd8a2010b50a2010acca2010a48a201, 0xb50c2010accc2010a48c20109c8c201, 0xace22010a4a220109ca22010bd8c201, 0xa48830109c883010bda22010b522201, 0x91ca3010bd883010b5083010acc8301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xacca3010a48a30109c8a3010b9ca301, 0xa48e30109c8e3010bd8a3010b50a301, 0x9ca23010bd8e3010b50e3010acce301, 0xbda23010b5223010ace23010a4a2301, 0xaa0c4010a20c40109a0c4010920c401, 0xaccc4010a48c4010ba0c4010b20c401, 0xa49040109c904010bd8c4010b50c401, 0xbda24010bd904010b5104010acd0401, 0xaa4e5010a24e50109a4e5010924e501, 0xa48e50109c8e5010ba4e5010b24e501, 0x9c925010bd8e5010b50e5010acce501, 0xbd925010b5125010acd25010a492501, 0x9a50601092506010ace25010a4a2501, 0xba506010b2506010aa506010a250601, 0xb5106010acd06010a49060109c90601, 0xacd26010a49260109c926010bd90601, 0x92507010a4a26010bd926010b512601, 0xb2507010aa507010a25070109a50701, 0xacd07010a49070109c907010ba50701, 0xa49270109c927010bd907010b510701, 0x9ca27010bd927010b5127010acd2701, 0xbda27010b5227010ace27010a4a2701, 0xb5128010acd28010a49280109c92801, 0xace29010a4a290109ca29010bd92801, 0x40acd28310bda29010b522901, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xb4000000a40000009c00000094, 0xec000000d4000000c4000000bc, 0x1340000011c00000114000000f4, 0x1940000017c000001640000014c, 0x334000001d4000001c4000001ac, 0x4940000047c000004640000044c, 0x4f4000004dc000004c4000004ac, 0x5740000055c0000055400000504, 0x5d4000005bc000005a40000058c, 0x604000005fc000005f4000005e4, 0x6840000066c0000062c00000624, 0x6e4000006cc000006b40000069c, 0x73c0000073400000714000006fc, 0x7ac000007940000077c00000774, 0x80c000007f4000007dc000007c4, 0x854000008440000083400000824, 0x8a40000088c0000087c0000086c, 0x904000008ec000008d4000008bc, 0x9340000092c0000092400000914, 0x9b40000099c0000099400000944, 0xa14000009fc000009e4000009cc, 0xaac00000a5400000a4400000a2c, 0xb0c00000af400000adc00000ac4, 0xb7400000b5400000b3c00000b24, 0xbb400000bac00000b9c00000b84, 0xc0400000bec00000bd400000bbc, 0xc6400000c4c00000c3400000c1c, 0xce400000ccc00000c8c00000c84, 0xd4400000d2c00000d1400000cfc, 0xda400000d9400000d7400000d5c, 0xddc00000dd400000dcc00000dbc, 0xe0c00000e0400000df400000dec, 0xe5400000e4c00000e3c00000e24, 0xefc00000eec00000e7c00000e74, 0xf4c00000f3400000f1c00000f04, 0xfa400000f9400000f7c00000f64, 0xfc400000fbc00000fb400000fac, 0xfec00000fdc00000fd4]
private def c_0_0 : List Nat := [0x778da781e13e8ee20de00004914cfa78400109df27de000047190d333c4277c00774b311c513e1de000811a4f877400280a6121dc001163e48276c001206a1ac493b9da000c9329d87640008c24321d8, 0x201052e800799284a8004a12a23c904b128000080252b79800320c6085e50014a5515e5d58e691395013a4fd3c4f5e400141271e3001da76c41771e007de2000d4148827806b124ee780003508223c52, 0x731c7001bb71d400009c78de431cc64f1d84b4c506d3d00141791d8329e54a8120453a07c1d4c13c000ba5053f4ed392a8a91113a001384e53a4e4004ed3c4ec004f13d4f0004f9404fd3f000bb2e87e, 0x288c674dc7749cb0011b3e07c728004610720c901f8f834de24f4821a8f935041724004610720d0c4593d01dd02d4c571c067941b4b412254f0484584f4005295457975639a46ed40725cf729ce72dcd, 0x4f48222dce741c732821794b31a0503c1cd254ef4f40041d1824083431ca725cc2d4534f48272c9c78de431cca4f0ef159cd4807c738001310006d27240563f5cd0011801dcb2882374cc7749c773000, 0x4b41b7380008823321cf001d071d3d47507460ca084067952706d2d048951e12e485003d87e1adcd020a5408b53c03f138a473800725e13e8b520dcd0006b124b57240041d1824083431c9729cc2d453, 0x73c24724c01a8482d1e7001ce4f51d41d1808c1331d2d791c778dd274ca21f86b769db06ddc2fdcf0f47f05cd8775e2798007750a774007784127ca511dcf0013d47518741c7739cf088c93200604d27, 0x2308b204ea254e74411f15c33248df7b024034c47ac0027cbe09469341ec0010e254ea1c8be08824309eb000783a88c2286e41d1d304197a80004c233a88c2388a41cc2474197a40011c5134de8001dc, 0x5c1f775e7001ce798c671dd274cab4610772c6b791e3769db1247e4f51d771e72fdcf0f4ac1fc174b445409e234de87a8e878800285e97a8a37ac8e21cea2551f2408f37d210cdea000a17a5ea28deb, 0x7b01b49ded23c0904816481ee0011c42c827b4004b5001e1ec001e2734a2798662cc9f095eb000a12d42779800271e3790c73193a4a9e2001ce4f51d41d18798c672de41ade3769db789e773de076c00, 0x1280252c4ac914ac00791c778dd07340041d18739db4f4ca791c778dd2735d32893d001db7393d47507461eb7b87e1adcd78de4319ef06c1f4b5021e13d00127458827bc0046107739db7ad3d475cb, 0x354427b800760c773800461074f4fa20d0c29cb514dcd2ecca7952b738445053f4ed3976ce238c340992d4581b2ec002a844114e276c003e85329d2c330673bccb0d1ce000a73e8461149032cdd1592c, 0x770bb001044586a7c4007a020784fa2408334cea1a4173a1f0001f07bdcf781ef001de7bcf941052209f03b8667b89f7c00077883230d52cc427a1f0001de1a87d120a57b8ee20cfa354427bc0014de1, 0x1204d227c8002ed074608301dcc739cd14cea4f5ef779da269e04b9cf1e90373000080177753d001074613d3e89020d0c2ec07731ce71dcd749ef74c2405cac775f00fd2e2552d4800a2adf179c3d, 0x208e97d000730bb41d181adcf3a849735e0761ce32406795f273c003bd2d181e0000bb41d184f5cf734c8070134b5cf000bb41d18769de7809a73d2e40c7a73c00730bb461d8738c9019e57c81c4b5f3, 0x73c477cc003a11b1a44234dcf0008314cb5730002ed07461cc7cdc7735d0749d3289cf7bcd5080244f5dd2b1f410046114164b8ab0712d7d4ff2fc8f1e5f64f40034cf8109f60007d1dcd87d40048852, 0x1f34f4bb41d18354ff7ddcb289d3798447486671c9f328c7048117d1210d00b020dd7cc007bdf51f46a121f62d081144163a1f70006a120e97d4004f4bb41d1823c82148e92d01272dc97bcd5059f6, 0x43dec0013d2ed07461cb741c7329e5048217d1ed2541b4b89a779ec354407ccd77e051195f63c84d72c0027cb30e08146df8001e61106627df30013d41d187cdc972ca274dd271cca049f47b5ec06dcb, 0xc02e4487dc002ed1841d3d731cb4b4a10f9e67cca22adef7dc1b3fded23c09059207cc0041d3d2d48c284bb461cc72d2d2652e74021019c7320b37bc1b14501499f61e44d481ec020b27cc002388d, 0x2cc9f095f9000bb461074f5cc72d2d265c94047f4b9f3198603c4967d0a2359d00f9c7328210189f37c377e0002ed1841d3d731cb4b499285e60f9f3725013587f7cc004f507799f3329f771ca2741f3, 0x2652e7cc66180f1259f47e0d50f8cd11837109fa2cdef205017edcb0011b3e0791bd097ec00050162b9fa001f31991841d3d731cb2ed2d180f1398994b9c9404801387f7e1f90509e2c8350a0d87e000, 0x4510a049f8255227e883494f82d491158501e4cb29cd2115f80008f241227e8003c1211a0572d4a14942a150cb7e0004f5cb734ca794bb41c8b230b578012444954b8f0189f30013d2ed07461cc72d2d, 0x7cc00284b50b1fe001f61ed207b008150b27f4007e12e7ccb34613d72dcd329e2019e52ed077b41b4b495489fa20cb51910a494f8244793ddfc001f32cd184f5cb734ca788067952b4e8bb41c992692d, 0x74022085c73293d001072ed3d72dcd329e57cc21270c7799e00452e3c0622ec007cd3d72dcd329e54acbb461e24e8062cdf87f0124b4ef7801b2d4a13e5260f9fd15ccc7f8462c915294081ecd143c6d, 0x1ce000008102cdc719ff000494004c1fcb1275fc3480b4951b2101439dfd000280c8e77f000048117cd2502009485f80000d02d217cc00188992d89e100a7125002f47f780004c9336ecc631c1a72c00, 0x6f961701627056370964711c57f4a7101697fce70509546c0d02cde3487628c2a0cc2944601000bb7fcd21b1004086f1cd0a7fc0002c84495ff000bb449145a9ff800f55a16900169599685a0003e11b, 0x130f52896810d6a335127f132001697fe040009926a0180cca71dd0781cd18811050767f51b29c0b100d27f4004010280a030007d1f8c080800265321889a085e07e0c65295457975639a457dbc73560, 0x48cf524449370a70c50c09c8644a04000bb7f4fa475001e201000fa474757f4002649a18932804ca5295457975639a471d5f6f1cd741606f86678161701627056370964711c580dfd39e04100a72bc49, 0x14de13e91d2f07882c000741a2ecf571a002ac0b0f0dc82800329e58181a824004ca01811cd81a0707608000ca796067e207000ca31c218180019853811233d4561260529e0400045118cd814002ec53, 0x8303c835fd3e91d2f49425478138803a0e73602b4c800198533d5c636c49158a78160d000bb27a06291c7139d0748fa2b053751d5830008220971dd06ed546918e529bc6f9c0705c2711c57353206a0a, 0x132089cb739546918e529bc6f9c0705c2711c573466090bb26608038533d5c6800ac0fc3c334dd15a0b001fd3e91d04c782f208000bb4ca088254a5518e691bb71dbc735d06f866701c1709c47160b, 0x3a0932512282c004c824089ce7360b83a0f3e8d518840279320002272dce551a46394a6f1be701c1709c4715cd198242ec0e14d233d5c602856800ac2acb10fc2834cc21cc693a20f00049400bd1fe0e, 0x5a16a309121b212001d7845d700211785fd2408383cea0c4943a047194d333c438440084453241e68020f082102ce110020b8020f840e824c947d21100047194d377c43840001a42534e0f0008f14481, 0x749cd091322ee128500e854f5400bd5a16a309121b214002002683f34c471f4731f9043a01f1a4bf3086f854002ee0126840356131f875408ea1ac6e44a14001002f47f84c002eca42b1d4719d675d00, 0x734f52f4a25a16a30a1604d0c2348e85c9e178ec134613e217000990f21785c0004c0a430dd2382f0fd0a85c002f0c11b2160002272dce551a46394a6f1be701c1709c4715755795f5816158963591c7, 0x90228db218094701b07d14850007998c629d7000bb0902272dce52954639a471dbc735d26f9c0705c2711c5850998200e85e152b1d4719d675dd6000bb2660872dce5d58e5515e57d605856258d64, 0x585c0589c158dc2591c4716173d4bd289e6110c27f8702348e27a122645e3e8ec2404d34e17001cb75a06579a45297560d846158661d8873532284b52ed8d75cac7fa1510045308ab725f704a143ea17, 0x2edff8680b23dfa378307fc0046d2505093441222161a001e62c0a11101d2d49046c1424e1814921245253741a0a8c1864003cca10c618001cb4c9d6284b58194a5515e5d58e691c757dbc735d2581be, 0x615627058658dc261d6471188715d786e1c7f440349690a8ab7e1f780c7f4c8002408a48d1421a1c000bb076002660a7f49086c0081e098680085c1d4c9d6284bb3d4a2798318651d265127fc407fc00, 0x7ce003d5d648522245ff00052214e975800329e581a09075194bc090201424d215a400759327402171cca4c8004c9d6284b52edcb85c1d7fd8d8000b8694a5515e5d58e6915f6f183735606f984585c0, 0x2f41d8780044cc20fc1d27e1d000932513185c004f5cb2ed325a5546918e529bc6f9c0705c2711c57341d7fc9906a0a86cbc28a03474fa25031728a11444c3c5ff0005386603000bb465084bc1424c94, 0x685e2c89e7fa210009119853880dc47c160d49f88400198563c6200000f1d0a287c007f5e1241d7854ac75c004f4bb3d4bd5a16a30a1606e177b0b5198538321e49c0d8300046ce88742b34c9f1bd01, 0x2b0a2240531f448480d30dc4633e210022201e234701806d238880003c1247a23001f24641c06d2788800470123e6214789014d20284b50587b20ca53e1070b85b2ce210011c0489149a212d486420e6, 0x78000218b578204890007fd3d72cbb4c969551a46394a6f1be701c1709c47155e5d58361185619876215f5816158963591cd2660c635fd75dc62b2150f00d2ae2106e0c0011c3e61f04a21028238891e, 0x2520c215214889178000441112360c000bb84a24780fa7f613780004f5cb2ed325a5546918e529bc6f9c0705c2711c55d55e57d605856258d6471dd2735ff8311942212891e03e9fd84dff001e0100a1, 0x7341a82a1b2f0a25a2035a91d3e8c10c46e284af3160c0a60a0009d28cab131c63e853830004f5cb2ed325a5546918e529bc6f9c0705c2711c55d55e57d605856258d6471dd273519421e00752f05093, 0x75c00125e13ea201589139886430942591f86c002ecf5288530c4a184c003e9fd2f4a21fc800c4af10c293620c001e0265ff4f5cb2ed325a5546918e529bc6f9c0705c2711c55d55e57d605856258d64, 0x75d0c4748d218c2731c636cac0f1d70020a7fd322ec9475cc5311ec75c00829e0265ff4f5cb2ed325a5546918e529bc6f9c0705c2711c55797560d846158661d887360c84d8d7707575c297ddc636e1b, 0x43c7f2002b361e0001324f5cb2ed6952954639a46f1cd6f9c0705c2711c57fde02660a75ce6178b2278b87f83c17e0d49dfd148f575c00829e02653d72cbb4c969551a46394a6f1be701c1709c4715cd, 0x3a920251ff00182855812b18071a115fe0a000bd292157fc004f5cb75dce5d58e5515e57d605856258d64734244c8bb420e62645e2c89e0f1e003a153d4a25a16a3040a375200bde00011d3e9fd250bd, 0x3e8940c4802b88f145273c41b17c5e2e05e001ca480d310c3f37cae024ae001e02353d72dd77395e6918e52975551765dd785e57a5ed7c5f5bc6f9c0705c2711c5734244c8bb039ff1b20a3d4bc14c0a, 0xf55a168001e04f5cb75dce551a46394a6f1be701c1709c4715755795f5816158963591c7749cd091322ec8d7fc5e7f49926a124bc402b8d58385e001fe3a8172b800234bb3d4bd2886c400bc2650c, 0x7057958dc25e9647117b7157c5f45e3096a5a20a4c80e1780075c24178b24f4c272dce551a46394a6f1be701c1709c4715755795f5816158963591c7749cd4c8bb7f499268628492f10017354ea1ad32, 0x800204c924718912b12336dd742488430757c41f0f5dc4c8000c9201cc3534dd70000e80020784833a8757c5f079c41771320013d72cbb75c247394a5515e5d58e6915f6f176735606f977585c05e162, 0x780d54883e7d8db23de0001de7d01424d2e4b80044d09778147c00026453780db4903e160a72c80c79c0026453490db1603e0a09e29c0c780001793d4c9c9730a7491c6244ac36c454c8001793d2ec0e, 0x270a2124ac3700c160a73382a17ce679c00464663c520181fd7849236cdc4903c780004649c288491985d18099398f179cd50f8db335ee0e0462b1f02352e41de04b800464491990c180993c51324c73, 0x828002889c4b9e136d1e79c493e8662b04529dff85c73250973e10c0388a2cdff000f148067038b27c1ff000b327c2b7c0004649c28849784fa460db7809485d0c79c450f0a74900c160882c9e70003d, 0x7c741d9034c8002d50c4b83479c00270a2124664652e784fa79d1e36dff8283c370928012025e174b80047a0a3a12022892430dc3dd1a83015828001e83629e0c002171cc9425cf84308a248b346814, 0x42414480e825466194477dcf33f41f1d07640e0d001c929cb5199ff83c443a0d31ce0a000db0f9e77fc001793d2ed32091c9730a7491c602c918012336c3e79c8823109051203a0951986511df73ccfd, 0x13d090ac0385e44cbb49091220db43028250c148013828004f5cb4c9c5829ce52954639a46f1c46f9c2701c14c8001793d2edc9730a749092245238288809e0d424ac36dd78280024a00245c92208c, 0x4303e838001793244d8d4f5cb2ec247380e5295e5d5a460e00610206158661d886298c2b20a7860d83a0a0020e02a0e0000e80020838883dd1a75cd1374760d52083800430ae04d2083800304ab0a20d, 0x50118012007c0949a0a0005e4f4bb4c91382a0e2d4a12208d3dd244691230470241f78001b49809844420f8dd4c80085d047b07425531844008285e4c9134f4bb14c49490a724891221237fc440c4dd, 0x6cea318537360a0005e425323d4904053d2ed3024d1b48012318bc859cd1fc77731040820a0005e4f4bb4c9cd271ce818ca82892246004f01f4801424d304c8004c9cd4f5ce32a063185e2ed2446890, 0x4813c84dce04d545797557e165816a585685896458e0a0013d7353c73a064f0004c8f5430ea08053329cd84400240bb46cf8494940bc80430ea374530f9cd29dce838004c8f52413d2ee0a07d1b49494, 0xc8ea27883135133a06f838001e42f34e0a001323d4904f4a2179012ec9182a11848ea14c582d8148393c480b60009425520848002208344e11000914a1323d4904f4a21790172cbb4248882a0e84494, 0x4c8f517a0e85624430ea190563c60e000837b113890008385e2d91a4c8f52413d289011d93c2f053028113a9cc285130b0442389e34ce8136150005e2d91a4c8f52413d28901480764f0bc3f4d114c11, 0x1e8bc469094c80b21cc73a1cd14532000b64f4fd34c0810cc737dcd02452281320005e4f5cb2ed323d501288902d91a8291b838311ea1229dce02954579756395f735605856258d645a16a44e162d800, 0x820e234843dc6c1bdf63608f8942807cde31429898008948f22524454878940049a2521c8b456250011349887894008087d1bc1f40e150011322c8c454c507e0e000bb250b61793d404a20c4d51fc80, 0x255e08a0e644860780001b08d3c4e88986f8a09f7c0be8a4ea2d475028d58a00019c56278d508c49330432bcdf02629000202d4a719c4989cd30accc094432c0af0862800081014b089c00268981089f, 0x424310d8ac8a0002ec942d85e4f5e03d5247f475080d50c4422722834c473a20e855e00009c02cac0d90921dfe3a0668a0002ec942d85e4f5327f475080d50c442271e83a20e238b5855f621e0b3dd1a, 0x74124ff8a0003a10a14464080b0271e6780002d85e4f4bb251e046d0a8a13223e27205fd1d4ff145133547421c8e0c521254363c52f2b060090b54c8002ec947810a46cb61793d3d5241d40b21cd5, 0x24fd89c00125ee854d37ec002ee007ed01780002d9324745e4f4bb7e893780811b1131b00023d327e8b64745e4f4bb89c8121c8e144f73a86f8a0a20c0df378448a445180d84486c1b0001104533629, 0x1b0b64c91d1793d2ec9346c208388e3aa2a8adfb83c9c8a8001793d404a21bc2534e2b001321b0bb24d1b178b6474208388e3a93d2c1fb28a270c22a0005e2d932474208393d406161bdf6354df2bc7f, 0x11d7d1c924cd53a1f611e27000b64c91d0805e425137ec6c4f4bb404a2829e63a064828001b0b64c91d179e0081fb839fb0013d4c8b68a92223911208b03a86c4745e081fb404a289c6f10cd37ec00, 0x80093404a2488792002f356272c0523ca2a3ce270006619ccd3b03e759258a80020827446270006c178bb4260a46cf8800794060a0005e425137ec6c2d9324753d2ec2082a277349c819e6050643a20a, 0x2ec938a9cd2c0ca7b41f8a8004c8b62ec9348a274753d148f38a8420bcd5288498a8002d932476272ec933cc643a5fb1b05e34c73404794c0f207c67280cd3b0298a8007ec6c2d9324745e4f4bb46cf8, 0x7d3c480930513007c00044124c13c000b64c91d1793d2ec6c7ee0a89c208a8e8191fe284427d93c195e83cd0128830134ce1b0008aa0a4c8b6476277ece8190ea7b13d2713c4f0002d932476270813d, 0x5e1b12402cb64c91d0820e2c8e815e06000b61b0f54c91d081fb2edd54f45e4901f71dd2750931cd227d80b034ac114db819fe7dd13725f70006481467154b881800354a1125fb000c6818ca02c08, 0x81800124ea3cc70120bf7dc001786c490b64c91d4f4bb0801f7ddcd07c002d932474201b0f5179fb7de067d8473a20e855f7001f72ec6c7553d179242d9324742007dc7749d402cac818877f8e819206, 0x178002ed3d178b64c86c3d52407e0002cc771dcd749d5750ac7dd132ca06354491acea07c001160636e060005715205818008000b47487428934880d7dcd50b2063a8667dc001142c814db3a86021114, 0x464628046c000923541f2ecb215cb327c5e3d48f204df3082d740c471c0f321224711006c94104954bc5e000b22edfd1d47e17913188993a9121b89a4085e000bb1d41f2cc6b7e48b3a8c44444903c9c, 0x479fd4c8002400523ca537d271053d0001d0fca54c800505e47600b328c84e92a4a80039c1f44ceb1449f10ca2741c73201a02011464b60009223cdf1781f15cb327c8110d13289d071cc87601a020a1, 0x37c6c7f4751f9fa294931d0f9105dd44c1e7eca13ac621b0002488f37c5e07cbb1b0e72da0b205cd4a8c8760a2284ca4c80f7e86c000963a10a190681981108c9c33036830a7141323dc084813d168d0, 0x249fd1acea125cd4a8cc270c8760ca0d4080440f48d111808b3c50a1913d0001f248d51b0f51f8a52ec757f45e15cb32d9131ac8b094ea444497349c760ca03cb60001e188a12d800178923541f2ec8f, 0x225233b4558540048a2883800250954be0a000bb2d4b67dc948180007cbb0b8b62cc93194f37dc000b842428b60009f294471b000248bb3545e1b0f57f4b639d3d44ceb079fb1780007cf51f8a52ec75, 0x1f2cc8f165233b408214c38a00089ce7248bb7f45e07c8122c8c1a5233b4a50204211046828cc3aa0e196152de15000e7248bb7f45e07d133ac992681e1b206198b382a0e23e1548cb7022270008f, 0x39c5e248bb8a20b1953d3b4ff1a93d000922edcd4a8cc271d83283603d228a00089ce71789207cbb854b38a22b145cd4a8cc271d83283603d2285400248bb4f5233fc081d22a7d5cd8ac00795d832a2a, 0xdb48c3e81800020542dd3d000922edfd1781f89e150f8994f4b37e48122e2536ced0205f2745f000922edfd17a150f8e707d3d23e067352a320db0213d0001f1b066818157de06001f73a9f700227, 0x8045f0005f3d48f1789207cbb854e78a20b1451327c402649a11100828d71d9224bc9382c0017cf51781f15cb327c810b913078622d6150005e2481f2edfd17c572cc9f1102e4f60620513078622d45f, 0x17c002481f2ec5e17cb215cb327c441182e2b0a4741c73240f82e15489112245e00094040b519c623c509256150011d3e810138b582c001789207cbb17cf523e0b475270c4a27401071cc83280806d19, 0x82c9e854a517c8d30c083d6061b12a17c002792a332250001f2ccbb25031428cc1086c144f58540007c5e21cb32ec461142c294ad17c94428647f81c04d194208482c0007cb32ecea1910a24c737e8f5, 0x37d2773625104a5141fe01dce4a80007c5e21cb315c922ec5f475fd250313d4a24288f01c5149dcd33063328363c80f17c0001c10474070001f178872cc5782e15894511985f7dc5f0001f178872cc57, 0x16615000bb1d5fe3a81c2346b44a0b0012a17c1f178872cc57248bb23c5137dcd895f77e8930c10a2706403dfe325d87dc002510a191fe041ce7dc002485f3541f178872cc572ed1d7f4943d50a23c51, 0x30c12280b90c023325c7740ac2882c82cd517c0007cbb2485e21cb317cd54a9f73d475855fb198ea2346b30d120705e0001f2485f355f73d47e294bb1d52a178872cc57736253220b1910a24c35488f2, 0x7dc91845203d5df8403336c5f000bb24d1b269131946607d2a405ec354a12007f400be071f7000bb24d1b2690144df609c4d288b27400f71cb9761ec0006c1ac423552a000bb3cc933a81f2208e235ec, 0x40087f89e89c0007cbb354a120010294a282e1500043110cf82c00178bb17c9446c9a42612245f74047a355f60c44d288b27400871e2a7ec0007cbb1d46c354427dc0019466178bb3a8f324d1b2685f, 0x2d4ee04c0c040c85797557d605856258d648a86c77e100b4ac2acc30a05f001015a2165aa2a001fb178bb17c9446c9a194667dd018544289cdd480348a0002105e2ec9446c9a4041f7d8311bc4d288c3, 0x2edd0041c729cc83287f03c064011c06cf40001f17c9f178bb2511b1089a2cc757dca72440c04212480c7424135515e7c0b72909e0046f3f4010005e07cbb198653d05f2511b269337ee28244884a120, 0x445d003dc7310c5761df0001f17c9f178bb2511b26842005013d0a27e53344c010001f3d0a27e4bb2505e7c133480f1858081509e4cc0007cb31bc9f289f910e1604e1329caf37c7f024fd4cc003d41f, 0x309e2c9f0004002308e44df40000107c5f2cc5e2ecf57dde046c9924d25245227d1d6449e0000f50041f17c9f2cc5e26842405df7c08e1bcea14cd51fc4e3f4be278087dc0007cb32ed137e48b230a2, 0x4a1397880f4e93b4453f22d435194584000278a4139fb00091161283309e4e80c7dc0007cc82edd87381c3240f17d2388806780000240a4885f0005e07cbb17cb327c0178200268427d0ea124d529c58, 0x3ddf2cc64284f318d1c01809819df0009a0041f2edf43a86427c42841f044ddf7e48b27115444411d00f299df000ea07dcd320bb7dcd57ec23328ba7880f841223d4068400007dcd320bb08c082a8ca, 0x77c9446c1f1089f191f6005cd320082690189c4d2ca27001193d87829c420d0dd84000738ca78a060001f005cd3205e2ede0329e203ddf800f5019224709106d2577c00005cd7801f320ca4ad3a2ede2, 0x3c010005e2eddf2511b2681f005cd3201032a10026278493084000024060601b48e2700001734ca178bb77c9446c1f3211c06e1024627284df1904127e100009177c5e2edf689c751f4ff89c00178bb, 0xbb2501f741c7320ca4ad3a03cba0045e481df0191c06e013d87829ce00d13932cdd4ec464fdf7331432d44a5148335d4638400380e1114e0000bb3d4db1d43429ddf0001f2ec01735df81810840ca, 0xb8e1000bb741c73280f07cc80045e35d1d431312448806d2548e1120ceb16061284b327c2e35c0007dd071cc83292b4e801178bb2511b38491020093e9fd49c1b805004207f2110135cb21843f27cd7, 0x1d43129cd7000bb38494179208491b35dd071cca03c1f3200189c1b805233da04730a12d5120d088375101046d350d7000d72edd071cca03c1f320011791d431312441b48e0420ca13cd120a865374b3, 0x7f4f5289eb0c4a11989f878437ecdf4f452338e1000011781f2edd071cc83280f3849446cd724408024fa7f51c06e01401081fc84404a42c83f1849f35c002ece1251d071cca03c5e480d7470063d5df, 0x7de20045e2ec9446ce1849207adfd1d46c29c4477c532d4888442e2cce7184e1000bb2505e3852035c1f788013d4a284deb0c4fa804a11e0663f4bc878807ed01069eb000bb250d707de20045e244fa, 0x38400004e14750c2209135c1f7885e1b1eb1247e724a13f4c244c2e1b8c34481a7ac0007cd77886c2ec5e800013851d2450c29c440b8b3198653cc9387d2041012104ab30ddf7ac0033cea0a9df000d7, 0x7dc002d4b90b8652cdeb000a129c4978800329cd07cf5289cc284af1984327dcc000ca7341f2ec311111d27c53194b97300035c011781f788e14750c244887acf52885373211284c2110dd0a8c14481a, 0x480e17306511cb43f5f7220ea010137c60d01000309091a8762fdf7000b37c02d311cc00066161f02c8e10000107cbb35ce1329cd731fd1b1dc10de27ac917dcd7001e207c6c2edfd199e1810b37fc2e, 0x639545795f5816158963591685a9f78211d2512028831210c139808150bd2e1331953300091030532f4c2858883a89404d207dc0035c011781f2edfd80091030c9579a471dcd7406c77043104ac85c3f, 0x47494480fa7281f30913054e74f4614cc0035c011781f2ec043d40772dce5515e5d58e57dcd5816158963591685a9f7474fa82094729204ccc244c1539d3d18404000bb35c01010f501c5e739cd72d75, 0x630ac8353d0000435c01178bb3d40772dce5515e5d58e57dcd5816158963591685a9f747608251204cc84305120241b49d33000bb35c013d407179ce735cb5d58e5515e57d605856258d645a16a7de08, 0x80075849ef425c60fcac4f40072cd773954690012ed337f4914a14a6f1be701c1709c47155e5d58361185619876201f7346c0305e8018d2210c25075480134f5f17bc41718ac118e17c0cf194e10018a, 0x2ed337f4914a0d70305e8001f72dce52954691bc6f9c0705c2711c5384c22c93d4308c20cb3718612b0db425d71780035c012ed337f40c384c272dce551a424528529bc6f9c0705c2711c507dcd1b05e, 0x4bb7f50c01c9020cca8000f019314841b464f6448761b8f7348a71143f3745e0001f741c7320012ed2448c99068c903c1b4c4040001f2ec0135c044cdfd2445e7401001c0f71d234c4c806c0100001, 0x80002681f2ed1244c862d4202ce267c0a77ec5e000643a8b5040750801531de478de811c422f8d5028200001f741c7320012ec04179e03280f019fa471218001b269193d8f71d8040000407dd071cc8, 0x741c7320bb081fd4300720c863291203c1b4c4200000407dd071cc8004bb780ca03c097e922471218001b08108218b544464158b327cf10b43537820000012edfa8009a3dc1f1d811178834442022cb3]
private def c_0_1 : List Nat := [0x2522870b544462168b327c8b0b512378d77c1e23ac0400085350de1b47d11446360d700001081240101f741c7320bb7f50c028863280f025314841b449082306b044b3450a71849e2c82c178000101f, 0x41f2edd071cc801075040a73283108006024dc36c45010002edd071c04040ca03c7529c3107cc80051c4841b0da0a348de1049f2946c134cc0800007dd071cc8004bb010204905e78099268ca8000f, 0x7b91a048b53c82e184b34f4002ec9429cd508dce04cac71dcd481d2241d475533000bb1d49401001178a7355ce04dc773520465d2241247543c750db384000101f2ec311189c1b05e0001f7360608000, 0x7ae02301e14b8747d89523d213840007c042ec75385330c49c1b0013713d37968240513fcb31d0480b4e94f4002ec9400612481210496800004384bb1d5330c4ac08c1f2706c004dc2508f14a0084920, 0x321cd1b004004432ad6823d2448cdc0f16a000043841f321cd1b0432acbb4f4740ccf94643d5a000004bb471211043d8293d0000149123718db0f0dc4cc002ec750100107ce14cc31270ac3706c08d3d, 0x6316a2ae00481ee0d168148cf0a4410cd0b3840007ce1321cd1b0bb5aa00006124683f379685a000011cb07ce13215469128529bc6f9c0705c2711c54cdcd1b0bb1d4015a89023cd5378465a80007ce1, 0x7c431049c7b9ef14968118422b1041d1d63040908cb95a00029cd5028ab30429218ee5a0002ec752500472d8d07d28384c85295457975691bc60dcd6f9841b1c0615c1619c261dc4621c54cdef3058a, 0x490dc1782b5303c8292f440335300029cd50380a320ab5015352d4c001bb52dbc52c00529bb52d4b00175579386f5c852d4c5494d5454e5414f52c0007c040806c10c015a0dc4903f5a000384bb1d404, 0x630ee33cab0a9100000472c1f38420531dc024c8551a46394a6f1be701c1709c4714bb1d4941b001491c6370ab1783f0f0da8010a828742242b44110000e12ec752501f010201b00110d688010a23c2d, 0x10201b13d1d0333e4410f52f4f400440e12ec752500408001378d417874120d533d218809517800384bb1d41f010201b1cb6354c770093214a579756918361185619876211023def14a003058a7b885, 0x178012ed1c48522106007e8dc0d50a0b48a444e10001f010201b0bb25110178e11d048470e91042d4285e0000407c201b05e10d3d2ad10384bb1d4013e4ff1040a800a724046370e10005e440bb2501f, 0x7c040806c004bb10ce124c743e4418010a3f890370460ade2188e1000012408a4910c3a81e188b2188002ece124c1f010201b0743e441428013f85e4760e3fcea1f87f7d102264fe0001f010201b043, 0x4443f8fe000dc490403f800188890048f4905e0102007c8a430ea2646648ce12dc09028c5384002405648ce10005e07c040806c004bb384de350461d048788df3cc53199242cdf00fc62800620005e, 0x48c003f85e07c040806c0051d4a842268d53dd131c1100005e0102007cbb3f8b342866194933ccfe00001188bb8008f4905e07c040806c3851d264fe35449440ea4488c3f8001d47e125023a86e44000, 0x48cbb1780408066194f31d01f1b20b3a8473f801788cf105041ad2a0fcd22b07f08cbe4a800004f744c704a80017804080663a9102ec653cc9307c6c82cfe00442269e233cf74911a890331d8ab3440a, 0x806c004bb1986511cea3ce0b24d104a846348ac370ed46a241d8112f8ed0005e01020198ea4401f1b06582c014a846370831888f2b0d248cbb3cc7411cfe184ce105041c07f3b4fd2f885069123b400, 0x3848e2302e45cc2789ce08d4a5515e639a46f183305be61086701857058670987711887158a4cd8c149102acf333c930cd200100007ced2ccfe178040806c005247d0ea44123001ee125100005e07c04, 0xfc9a3485e289d001dc7285eb3200f018622d49a000043d41f0b8b31886518800470e906c41400d41fc6d3e91220c62000043d40110e0b378521780007cbb6340472c201b05e188fe3b4b348c9a7f50c, 0x7809a0005e010f52ec2f1104382d1b1489037c620000407c6228a0b178657c1f98745e00004269013d41f2edd071cc83844201deb2d40f0186218800741c7010f52eca13d007780e1000043d40107cbb, 0x828797e8f810400010f50041f2ec5e734203209a284b5328441182e03c06348de330b3471211344106cf8829fa178000101f2ec5e188a2268a17acb50b80f2cd0a194943cc5e001d071c043d4bb01c10, 0x1104314c66354df7e48f14a1e338d213841000043d40107cbb7409a71cca3200f0191c4841b400411183529c7f4043f8291b7e84100004741c7268ca07cc83d4062ec0f4701b40001484d2378761052f, 0x46c4e338450b0ad375ec44cc24741a2191208000010f507c4127c2014465198a22eca133c303a4f30989446c4e3c815848bd30a158580a178001986182d0134c4d13800010f50041f2ec5e104a20802f, 0x3a44e348762004d465081b4ff218b51993a3304e000bb081d071c9a3280f010f50191c07c4127c63005213212b294363cc66190504e92c1380007c4127c043d4bb28820198651445e0c4ea3cc2724c30, 0x6c014844e8285e7e801000bb081d071c9a3280f010f5018014841f3211c06c4e82922104a546d251e5013484043083219121780001020741c7268ca07cc82ec0f3d4064701b400014852b104a527c63, 0x6edbc10400005d9795ce064180401f49e22028200000901a2307c00004180640447131024060411e04000048134c4040001f1049f2942026801284a71400100020741c7268ca07cc82ec0f010f50191c, 0x1182e108de338b33e05718c00738a82a8442a462000ca178090211c498160481d8252f178003285e4f062178001880d480140593018800471260580b480620001d8261a4645e001364d4982653413800, 0xf94707418c66174494610729def058e873c8118c003e448470741f4a12d4632d8a534c211909846107144813a063000f91f4b634ca5470744288c238c24380b49840264d24092f1d8640001629437, 0x1b4e612e181804c4c4a70c44b0000116c3927cbb000011fca70ec444109f2946516c4d46c791ecf22d800005e21b04418c0911cb30b8b51905d36de726800175e1190000044716cf811c008846349c63, 0x1268a2509442d8bb46c4b32149385f97986612c0051d483840024c943205d3cc521711c320002509385d1d170533ccc80000146cf83f0084941a4f1034787b12c4b0004b40c7f410a70ec4b0010b, 0x132173c501001263dc7f29ced3d2174008a225163b400004fe42900000972605b85ce83f8003b51d7f431288f4000010f83b2886336c8f3b400004120450b4708923cb31946616cf33c90a15c9447cb6, 0x12c00004ed23c904051049ca10eced0005317527404002d8ed02408470f94981a4051f440bb4bc7b294430d4de3b400288634400024e1f4bcbb404004651e068ed249013d0a73b400005193d0a11985d, 0x3ecd17886c114f4110923701a000b6440bb4491329de23ec08498fc06917068002007f40917000013e51c0ec4449ca52487b4992f06913000013e51c404ed28444448002949f1ec5116d1b3b40012ced, 0x4ac5e818ba189394ed3f0684b0000112c1a268a2508bb510f846cb6385122843b85d493ec09470f91ec1a000011985d27e171114929cfb3d008448002007e3f0f4001f9798662d8002d81a0248f4651e, 0x202f3f14944c00004a182c3b27ca54485144d1904811860f247c57448002d409020de3f0f47f84d3e8e722886044794dd130011b49409020d41ecf3484964480078e067909a00001139bc318c7738ca, 0xb53cc2e0e10a45c001f849408f31e1130000106c5c25d422d83a51146385121985d2cc9f110a745d1349112001243e1ca1c90c4900048d2449000048783a50222471351240010c4748a48c004652f, 0x12c9731cc6738ca4481b81d194bc09020140592112c000044b2685c25d2b06d346f0622e9394ed3f448a27886c119244652f024080e0dc378640dcf344800005e211812044f244d171905d370fa16124, 0x4700901919478c685d26264d04c0734a92c31800294f80d42f224d036cb30f85778a254b0003dd2a4a8001e4a50d42f3712a00001105e54ac4b0853a44926000191743b2851200120428893180000441, 0x1174512d4b30b92a0000112cc603c18105e54ac2188c093e47b294f80dc634e844498b637d0d2488647d0c2586300009340633bd2a3711f0d4630000824454278df1192a0000112c18105e50850b, 0x3b623024180852a284b50b88a1b127341263b4000045d881274a8000040f0602101890204f949ce5174ed4a8a13b4000044b3180f0602118c063e47b294f80dc9049cdf498463792a394cc204572cc63, 0x4212cc680608d3ace72c9324c51d2188388cc6000010606342d1603c8c39463000010608b3940f470092252018c000044b060c603c634bd0a3b4e53bc8c22cb5458601800000441794c612c6346d0a, 0x2c80b210003e91d4a11e4fc75414fb3d53b1b8970e539458e239029388007f4cb478d6000fa7f518394971ad274588532c002cc68330e53c1320da0c2c8a70a05032ca51a83f40c3f000cb3584c32c00, 0x2105a0fc003e8661a050358d03d541210970e5e427927294d37600d32884000fa47541210f039c311d48d0a0f525c3949d16360851fce221000504fa4747a0d8e232cf52103934c84000f53f039210a5, 0x3c00004180190118c0000418285e2340064043f000011809812c18105e54ac214e86343c3f284b50a8844712703c863951e20c0f00009018db210000049818d0f084b3060c6431160fc0f4700901920, 0x4213948c2cc98060f0185304251a1508888d2701861000b543067258f027800004980845b2ecb327c3f0e02e43063000011809812c180840f16cbb2cc9f3c43f0b8462d51619c2d338633404812504, 0x1d47e165313e09818c001a86b18504184000049822c6b29c3e0a914184002a8e0180000044b060417952b084602600f85c634e8e53bc9e184964c51d318834111e1ec91294dc0d40f0006b20cd031800, 0x47c92018007886c110420000106012470060843f210d00d06c4c4421743e2d42a0b9140fc000044b060417940f0491c0190b084ba4ad3a210d0181394ed3f50d455188b2cc612d468330450c8a73c0f2, 0x765e54ac0f6f9c17001f000202a8a918044040004e09b03c0010406764060000112c4179418018190401f49e22028060000112c18105e50840f0491c0240618c3f49931254423ec7829cfa110340c4dd, 0x3c000194003c007640601800005e50801031c062a06276ce31783a018000183f70dd97952b03dbe6fc1f7080600001765e51389706d340fc0000406765e54ac0f08418139c3041be6fdc207c1000006, 0x657862000411786069c410000655060000066ec5e0004112c4e69841000065d44e000065284b000060fda510400019a40fc007e1194bc09020140592108000034094941f00006790100000f0194b, 0x1a0001a0061396f1a0001a05e1896e1a0001a06012d6d1a0001a04b18d6c1a000018625ac68000411784b6b041000411883f6ac410004118c066a84100041138636a441000066386300041180626a041, 0x26c310ed1d26c0023c9037c300e91c26c000406878c84254f3488661589114cde5d2295cde221000004f2484542452237c341103b334fa15dca210001a05e139721a0001a0600fd711a0001a0630fd70, 0x850c23fdf52a40000466176053e8562a000040012b1e3289e21152536c64241fe3fcc21a89e00010005e3170970e88421000040411a0013a5e350944350843d9251b51422dae519ad5cc9b5d08400090, 0xe89706c20061e3171194212f02416350e91b5021f4bd1e480484a72443b3e8aa000100049706c1f0801878c5c048e9210a22b1e244c9e2a0f37f8a9254e711d218145427800040ac78ca2788452d5fe, 0x6c9707c9e2a41204df217c0e4949e0001f4652f0281605d222a4000400125c1b07c20061e3279194212f2a816288ac788462e8d3408a91761b278002d4a91b8a9001e21f47e3fca8218b52e80004001, 0x5cdae5d1ad3204200001040682781b061e325c1217ca9108845cc095d12523c5f000100045f2781b061e317097289e21b046490ac2a400040010489e06c1878c5c25c1317cf349466174b348c5f00001, 0x4bc092a423028aa0e8df1103b294fa4747c17c00041e3288ac1b08411835354cf1f8373e0e93c9210b4572ccaa0001078c42289e21b0462b08402117378372a4000045d86c84000101a041005e3108b6, 0x1761b6b9737e57405c534749e000100046878c9e33c661761b27d7305d7447453278000043b1f0174750c2189e0001078cad27ca51b0450a8662f0ce3b84d1b4d91f00004001061e31709706c9e17d19, 0x58d61588ca000010e83d2acc6000100045f061e317097465084bc9e288ab210a92e86c278002e83833c370a4e92e80077cf30dcba00017058f32a400040410046825d2f4211978c5c0e89e0be0b6b466, 0x78c5c2a4cc82cab0f4ba33cc30e02e3a83d000680400178c5c1b0ad289730f5425d0cf510c85247c384c309c8b3b8cc000060fc6312cca32c004e1bb6f0ca6f9c2701c13280070d54579756395f59160, 0x27c174740e14d67598848011e0f40000410061e32783d1985f3185c33035358673989d0a03c424cc0003539cf27c016358000400178c5d198ce19ce62dc2405cac4750c0bc532191e330000400117c18, 0x29474350a603459000a73680e2949f1684f33c4f000d537c222949f1405933c500008f39138034af280a6089ce57975639bb7915f78d6059c48585665896458c2200010004cb2781878c970f466174cc, 0x4fde359d66328c7165f3470320509706d2f06c00140922404f3d0a5038a13f07f3ec563605a2bc16164f11640039139248904a44f164801fca54180e4ecaf2853f048212f04978c59000d23f0321f91f, 0x39139140922404f4a4f42940e2bc2106de2271e37913f31d3b4187f3dc1d868595a41b00141790e53bd1e159e67600a325e516400004502489013cf42940e2bc21088de4a4e44e4fc1fd06360bc4ed3e, 0x46c4f030cf398f11f057034de1400033d1b42a0b1182e288ab2b0ee3a83e0548b224503790e031fd0300046d0a2248737850000011985d3c52319cce13c2b39cb20544f0009f06c0e114fa28c4c13c00, 0x164240383100cb23e9ad21c7f6b91f2f5dd03000040011786025c3d46d0a48c1878c5c17c9e3184f030ce14003164152904a1e8bc3e86c0384a00109468871640004001061e31705f278c6338970f50a, 0x6c04a000060fdaf128000400178c5d2843b0f8ab0f4000400117c1878c5c25c9e3183d4291b13ccf0303b0f8ab03000040011786010497061e31705f278c60f50a46c4f030cf48c4a114362b4a32ac9d, 0x289e32d5e721050000101044a004cb78c316b5b76b9b8205b959dba5984f0004a12c5e6d84a0004a0fc066d44a0004a188636d04a0004a1804e6cc4a0004a188636c84a0004a1804e6c44a0004a1784b, 0x3416350e9291467d4c7000685ccbc5d06d240c12c4fa7984c290000406878ca178866289732cd740345337c9e000101a001105e31f1e206ca25cc255d1ae26dad1f00048c4f2ac502302a3047c00010, 0x100045e1803d78ca22ade21f47e11450364fa3382a1e4c12c49e00d0931c00220833709e000010605f0303d318971f10a278c72ac45140ac0a8c3058147cc7c000010401817c3d319e31714210944, 0x61e3170973183d1f0f846cc7108163a4c932844330450a8ce2d50c72896250fa14c5847c3d000a33746d214d433000041e329de2728bc4306e328000404278cc12c5e619cf2258141e50c2f427788c9, 0x2aca278de20d03d0a8c14508c0f400004b54305d0f4000041017c1878c0c0f51942042288ab788840a8b5030000400125c3d4bd084640c17c1878c5c0e842058e9214d41b4bc4087d10800040010305f, 0x4951985d190493e85646c0e248b7370677f05600017250b747c562492515800004ea4305d1f000004340a8ea4305d13000040012aca278cc12c5141a48c22d023b8e91305d1dc33430da0d04200010, 0x424951d8a3360112c84d27ccd19cea7a48c41cc20ec05084d080805000450c8d547c900c80006c2237c922400e378af285e20845a270b0094e80bc3547c2f000330a4e92f0001307c158cf3b82921000, 0x12065368b37a8f147811014001205c154f9044000049a16849174b37c0054ba1b014000c805228904611f2550c3a85d3948b4441128c9d1d8673dcb21001e29c0500011048c4044000c8fa35440118f7, 0x42f269e22cdf0228321245d3690c1221f3a5f5224c2484150d40033cea12075368320005a194cf08400004e44e02f269e2739bb691295d55e661996699b6719d6799f6801b47da3689a137035014cf, 0x45f060ab2880c78c5c25c3d1084c210bc33c5d190564748649492014210002f269e2739bb579a44a4e45d5385d9775e1795e97b5f17d60805604212cc8a0c849368481d0e97d4895fcde6003501400, 0x3180533c3e0d045130ea474ac338c12c49e00c8c4250a30c1401400040010605f084c62aca278c5c17464124fa01445370ce16005000100041878c5d288493e86417c21318973687d3e0920140500010, 0x6c4f06c00040010141878c5c82c5f0303a33c322b497798272a4ee4288b0c800041e30d04c3a8c109c320001010468005e3509446b9466b5735d09b3211b0840004001178600305f061e3170972ac21, 0xf442728c929c4c3304401400428b305c4200010004cb78c5d4311d09c8359d66125f53683d0001000468061e317097014210c8667e43a1741b058e917c0d3506a5cca45d0177e835000214291b09523, 0x30000303f13995030000306301994030000303f13993030000304b18992030000305e18191030000304b18990030000186363c0c0001000497061e31705f030050e8210c866175f906c163a48b0d4f8, 0x6c0006c3f1899b06c0006c601899a06c0006c5e12d9906c00018636601b000181885e620180001812c3f61c18000180184e618180001817862614180001812c3f610180000613983060000305e18196, 0x6860068da20d4001946633c3d000101280150405251b76e1b90c9ed059f92ec65198513e1ca33c7b4103b0d40032d676e9660c80006c5e1819f06c0006c060fd9e06c0006c4e18d9d06c0006c4b1399c, 0x116c5146c56000101a001504050d4430990b059f92d8bb1b0a5195731ec4d5d02720c51355ca2011d2f50307835000ee4585d134000401b32c01504050d47c09c3d7e416471ed4c40d59da026166, 0x238fa309150920306c0000498410802f5030741d0001006ccb00541014351596768166685a268c314002522e0f1b10b0bc3006c0009c310ed0c0c400004563a08c2045a46c56000972605b458e822c5a, 0x2605b1acb34588b0bc0004006030cb060015041b095975958901c1b0011201de6124533e8070014071d4b7455374c25000101046800541509440141b6b946085ad5cc982ec393f97426cd30747145872, 0xa5140f13040c790200003c1b0141642c8b4700d1042f54ca2090142d46147cab36c08020000400f00553289e33fa001040003c1b54cab36c090d4000400f0041b54ca278c057b4560bc160bc00779ef, 0x54ca278c050203c2308b1684d46c48034f9020000050a3a05b0f0000400f0041b54ca278c05059f5020984c50405dc90200003c100042f01416470350350b22c1b54de3289f53e07e4105d020ac114da, 0x174f947de2368f821c417a8b247802024b7008000400f0041b54ca278c081b02f0143c2308b1a45a1347c42d1646c48174f92d435104ac1182b454994bd020cc78368530001507859104000400f0041b, 0x146a3e4352e9140e03e1f1041ac3d0001003c5306d53289e30206c0bc0542c37008b31943d11c46370ce15c020001003c0118c6014c1b54ca278c081b00542c3724c2f230691347c45865120960e098, 0x5d310bc0003c0206d53014c143404020000400f0041b54ca278c050bc081b0530088b1a8b33e45b194660d4ba450c30243d7881c01217478020000103c1006d5378c080088b2cc5b2886c14c661942f, 0x42d1c0246d3445f0001003c1b54ca278de20bc0585c083e5041243d14ccf2e8370d50b23c2d11cb31540003c1006d5378c651491e024552dc530001003c1b54ca21f9e3014042f86e1e07c0f40001416, 0x1540003c012600206d5330423070ac309140ac080001003c1b54ca278de2016170202f1547d17c61010be1b47742c040001003d53289e34ba1b184000400f06d53289e3154487880585c0833cba0dcab, 0x120f917c5342c9314c0003c100041b54de30105d260a201455194483e4520d45f42c1624c372ccda7a87e3e0550000f014f906d53288293687e3e00d224b317c000400f54ca278de233cba0dcab3cc13, 0x8341c07c040001003c0106d53289e3788020109817408154532b0c217c8d8347c2b81c1091919409028aa0100003c0206d532b0c20ac5f000010400f06d53289e37880402055174980142408cab2e865, 0x81b54ca278c051b01642d1c034d31f47e41008304ab2144c0f91907c000400f0040506d53289e31b00d34c7d1f9042600907cdd0f8080001003c010081b54ca278c05788041b0160902f470ac30898, 0x480087c1208c1c4b41917498288ac4bc7d1201629437118cf0480003c100041b54de30140407c38118ac0bc2306816051314c098264200100003c1006d5378c0407c381f002304ab0a82f0001003c04, 0x3c1006d5378c040f0022881202408788233085f2386c1f00d04d200200004816020080000f0400106d5378c040f0a20145f0b8231f0b54405d190610d4340580003c1006d5378c05470f94422104927, 0x34f91f4482f84d1b40d0000f0400106d5378c040f08e289e2024241b02b00808304050351b261162142d4803d3687d1b4be0340003c1006d5378c040f08f21cdc0340003c080081b54cac30a0d02400, 0x42cd51dc8a480120001003c0d06d53289e378809090082ac02304040f005470f91d07d438be0546d1dc7c454120792048c160002a2186e354120001003c0106d53289e37880909002020c10103c0148e, 0x214891b47d3f40d0001003c0d06d53289e378809090082ac023040504819369040a41e454120000f0081b54c08304a21f86e2f8190001003c1b54ca278de202424020ab008c10103c0147d2f86d1b812, 0x40010481b54de300808304ab0342a1f0090103c2604146c160001003c010081b54c08304ab0342a78c4c2d450174120001003c090081b54c08305e30103c288057880d058121f015439091d41e45904, 0x6181550100003c100141b54de3008040f008304ab0342a11416458290248937927248020001003c0106d53020ab008c10342a0141645829024120904578c4c010a211d202dc1135c54338090000f, 0x1c000180c32c0f060010102565d6554d8901c05000040415d78c040000418c5e57004000040fc6256c04000041786356804000041384b56404000040fc6256004000040186055c040000412c4e55804, 0x45841020000188b5f807288bb08407000027706c0b407000061885e5f4060000618c3f5f0060000612c635ec06000061784e5e80600007018625e406000070fc605e0070000712c605dc070000613976, 0x21c0b30816000010ec4f48c120000200406020b41700c0ed1648c2713d7e0340003c011945c54ca2120f923c091160536c110300003d532b0dc02c090000103c0201cb41706527c441182e54cac3147c, 0x348922d7e048a248c0925c16030450d8ab1641a190512e60508c132e12f00c030000247c1a1d5fd3000e0680047d211d01a0011c3e5271d0902480947c360240000402288ac37024190b9064000197e, 0x404260ac0f0c28348e0207c4bc13020001741c7f8080000400881231da1f0bf1d47a47c0600006004020f0080348b5f812030160644500cab174402e45908c363087c0b0030000600801178600f008, 0x41a00200c3c020092048c22d745ccc50900e018d5018000400406068005425118a5198b5cc9b5d00900004008030f0a278824038ac3547e018c20202b835237f413434283607f2fc481b4b402000, 0x8010103c018872480301cb43105c19515020a27881e48d167f4152310e00c0000801010030f00601cb41706542c9f020a2771e2120f923cdc7c1cc45423078ab2dd23410330447547806001f902408, 0x288937891f030642e4060000201005034c57888c28809034000140201003018c4238c51f01701800014040040322c89058c20248e288ac1f0ae2585d1901a01800010020f00621c0302c163108b00c00, 0x10030900b0500d025e6174100983a2d21747c524040b0000200404798af280311711f1490104000014020040402c24289e2030192e4451904936ca803400014040040200c060900b0500d22c8902521, 0x40402c03030c2024a22b1e21142c2b864124db2a0090000501002034a2789c9030c02d06a030001a00501001009e6035735d08f4045c0e8a00340000804005e6175dc789c90e8277c40d0000500801, 0x40a22b06b1a8d53fc4523cab36c1c2151401800014040080b0240e00c171f0064740c034c409c26088df040000140d09cd51ac702f40d00005288ac1ac2c3540d00001014983088d305140700c00005, 0x31023304be1b8060000500804004030180927cb302007288b47705c0dd0b00c00008cb014040180319466144a059d661b0373cc96250f247c5702400010010080500c0602c0905c0e1f11d2600c034c4, 0x14f846c260e8b442c301edb73e5b8149b90c80700005018a201c0600005010bb0840701c00008047e465280b4098070000300404008057706c11cb301cb41704842c3746c9841116124722308e0b8a1, 0x25c5b0e4d3020262d10b45830231b73a1b81edb93e432148070000100c021a005010070e4d325ca6771735d0567b47b0200000c02010011a00546cf801ca0299dc1707b5cded5d007000030084a00404, 0x5c241f0bf1e40b3fc8347c09244090000301401010072b0a211c0847c092440b044d58140b000022d0b8214543b00b0000500804289dc478db0cc090000400852208b402000010050044a0080301c98, 0x34113010099355252440e000050040401807288097d49825d044c5c905c0d00004004030180247097170f88087e05c243fcf32fcb8160794840b0000500c060100201ca27703724cd3808691f47e, 0x19009000070600562808000030100101c3c46c5a230070000400c060140201ca2025f502c0d3e2021f817090ac2fc7903808040070000600a021cc2447cbf1e41000002004040385c3ccb8174583e80e, 0x200c0101404018a6024d33e0432609716ca24110b4c4490b4e805c38284090000201c010140629809288210e81d0240000c020140601c04004478087e090bf3086f3a0171f00c410fa170883cc10]
private def c_0_2 : List Nat := [0x62d74260973f83007471281161488e49d013111502c0b00006016190900b0000501c08010010240b1f4a20858b25cfe42c710240000c01014020180434cf82609716c3942d31289dc0b4e805c387880b, 0x800c010e4070000700cd300c0001c033e00800002018080100501c0900c0b770478087e1f4242fcc21bce81cc170dd8b1f0ac0308d834fa4340a0ccdd01c001a007020090140600404008a25cc21, 0x180a00c0800c0003c0254c460b8ac314240200000409238010000a02c01458010000800498004000200125c0b00009028030b40a000090103c024000280900c370240001402011dc0280001c0528805, 0x4030080a31001000030182400c0000c04015e200c0002407]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2
private theorem chk_0 : checkSymLeaf 480904 1006240 autsM_0 autsA_0 autsB_0 specs_0 [] 10 10 1023 63 1036 56 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1006240 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6],[1,0,2,3,5,4,6],[1,2,0,5,3,4,6],[2,0,1,4,5,3,6],[2,1,0,5,4,3,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 255648) = true := by decide
private def ptags_1 : List Nat := [0x5a27101c01728b1c00f28b1c04b18b, 0x5e671000526710005e471000564710, 0x564810005aa710005a871000568710, 0x568810005e681000526810005e4810, 0x564910005a2910005aa810005a8810, 0x568910005e691000526910005e4910, 0x5a2618005ab410005aa910005a8910, 0x526618005e461800564618005e2618, 0x5aa618005a861800568618005e6618, 0x5e481800564818005e2818005a2818, 0x5a881800568818005e681800526818, 0x564918005e2918005a2918005aa818, 0x568918005e691800526918005e4918, 0x5a2520005ab418005aa918005a8918, 0x526520005e452000564520005e2520, 0x5aa520005a852000568520005e6520, 0x5e472000564720005e2720005a2720, 0x5a872000568720005e672000526720, 0x564920005e2920005a2920005aa720, 0x568920005e692000526920005e4920, 0x5a2628005ab420005aa920005a8920, 0x526628005e462800564628005e2628, 0x5aa628005a862800568628005e6628, 0x5e482800564828005e2828005a2828, 0x5a882800568828005e682800526828, 0x5e2730005a2730005ab428005aa828, 0x5e673000526730005e473000564730, 0x5ab430005aa730005a873000568730, 0x8906201005ab448005ab440005ab438, 0xa9062010a1062010990620109106201, 0x9146201089462010b9062010b106201, 0xb9462010b1462010a9462010a146201, 0xac462010a44620109c4620109446201, 0xbd862010bd462010b4c62010b486201, 0xb1882010a9882010a18820109188201, 0xbd482010b4c82010b4882010b988201, 0xa44a20109c4a2010944a2010bd88201, 0xbd0a2010b4ca2010b48a2010ac4a201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xbd4c2010b48c2010ac4c2010a44c201, 0xace22010a4a220109ca22010bd8c201, 0xbd083010b4c83010b4883010a488301, 0x99ca301091ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd4a3010bd0a3010b4ca3010b48a301, 0xa44e30109c4e3010944e3010bd8a301, 0xbd0e3010b4ce3010b48e3010ac4e301, 0xa4a230109ca23010bd8e3010bd4e301, 0x9a0c4010920c4010b4e43010ace2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd4c4010bd0c4010b4cc4010b48c401, 0xb4904010a49040109c904010bd8c401, 0xbd504010bd104010b4d04010acd0401, 0x8a4e5010b4e44010a4a24010bd90401, 0xaa4e5010a24e50109a4e5010924e501, 0x9c8e5010a44e5010ba4e5010b24e501, 0xb4ce5010acce5010b48e5010a48e501, 0x94525010bd8e5010bd4e5010bd0e501, 0xb4925010a4925010ac525010a452501, 0xbd525010bd125010b4d25010acd2501, 0xace25010a4a250109ca25010bd92501, 0x9a506010925060108a506010b4e4501, 0xba506010b2506010aa506010a250601, 0xac506010a45060109c5060109450601, 0xbd506010acd06010b4906010a490601, 0xac526010a45260109c5260109452601, 0xacd26010b4926010a49260109c92601, 0xbd926010bd526010bd126010b4d2601, 0xb4e46010ace26010a4a260109ca2601, 0xa25070109a507010925070108a50701, 0x94507010ba507010b2507010aa50701, 0xb4907010a49070109c907010a450701, 0xbd507010bd107010b4d07010acd0701, 0xb4927010a4927010a4527010bd90701, 0xbd527010bd127010b4d27010acd2701, 0xace27010a4a270109ca27010bd92701, 0x9c928010ac52801094528010b4e4701, 0xbd128010acd28010b4928010a492801, 0xa4a280109ca28010bd928010bd52801, 0xa4a290109ca29010b4e48010ace2801, 0xc000000040b4e49010ace2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xbc000000a40000009400000084, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x1dc000001d4000001cc000001c4, 0x5540000033400000204000001f4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x89c0000089400000774000005fc, 0x8c4000008bc000008ac000008a4, 0x904000008f4000008ec000008dc, 0x92c0000091c000009140000090c, 0xab4000009ac000009a400000994, 0xaec00000adc00000ac400000abc, 0xbec00000bd400000bc400000bb4, 0xcd400000c2c00000c1c00000c04, 0xd0c00000cfc00000ce400000cdc, 0xdf400000dec00000de400000dd4, 0xe4c00000e3c00000e2400000e0c, 0xefc00000ef400000e6400000e5c]
private def c_1_0 : List Nat := [0x3a5632e38abb1eaa5dc4e5aad6700013295600012ab56aa8000969aa00009883a002861309800087409802a967cc812d04a1704cf20400636d0dd8d176d000c2ddace67208111804, 0x201f22c280026552f0e591760004ce959b55533167ac65eaf55c4e5aad68bb2d45c1c12beece00099d2d554acd62af55c4e632f96ab154bc39645d8002f0ebf04d6800660a959, 0x11b11503ccc80008a3d400190b04069b1a0d03459c4140ac3de0242b2a5863ad380008a4d3000276734108826766e940013b39a084c8c2904cec7cc8030b8d0681a418500011458d, 0x6643ce43c9ab3c06030001102810004eed672139dbc413392d8f5e12d72ab5aabd634e0009d9d00b0211a1919912d56af58ad572bda56e9299ba70403e62e48b8182fa80b3be1c58, 0x4d1ac86eb9f0a4a6680f4d8d410340c2a8b388281587bc0e05665c3987011d1c9a3372700c00044120800136e9299ae7642370a0807cc5c9170305f50810b0a1df0e2c1c206c4, 0xbb59f33a701874d15573b7aae4133d618e8cad572bd5fb0b903f018a0858237b18282323cc8000883b180050310fbde0200b1a05c80009ddacec813556af58ad572bc032099d9a03, 0xd0800099ad50002776ccabf4adeb399c82b53f876ab57ac56ab95eaf92ec3a9720c43f0185c51ee2153b05642792350867193b9432581e22b5200533259ba7d4800aa1f5ae9c0013, 0xb1562c15aae5680013a25173200a3d26ec0009d9eed9957ad483a56f6a4064bd557ab95aac55eab9ccee7b3fa1d00c49aa60180341a2d000009a0d000340a251cfe8016d000009a1, 0xb03201a2a9dd70014201d9cd05510b9df067148a9953c69c8ce24592399b5292f8f0e6ebb00002767469a0aa2173a69f041338a454ca69c8c14454c368795c0004ead67cad55c957, 0x1a4c80013ae0c40767258bec0682a87e02e77b904cec96aa32290b10b044f3d92350867193b96461930d8d642cb1001908d144ec540f41580001301d68962f40afd8033ae056844a, 0x9a00f439d48002639212c2c400b380e9776cccca6756ae5811a815f834553b9900026392137ab800b39a0aadeab002cefc8d9a2660001d5ab831b1656813f990cd82821385a6763, 0xd480e9776cceb191ae018035d3c9d83f4c82d5d8c36973118567ae00037518d07cf44fad0da58be605a6b80004426b40013b3d2eed99ad2057ec0d5835f8c825eb0013c9d8a75600, 0x996bd867ad807229022c89678f449cece43a07b5204000224d260009abd5441d8000ae3b61ebc0173495cc0004492480004b4db2d7ac00010f7320059e64033415560030059e6562, 0x8b6d0004b214af660009d9f596d990705d10d900026fc6412f62000980ecfacb6dbae171b9cc8d0b02bc08c11b259eb601c17450b2937705e040009d9cd0b001eb2db6eb85c6e657, 0xdc8003409461e4ee8a11ee000a251edd4400db858e618a122c99b7006d8864c939c40f31db80116c60484231b600010e61851ed00a14284a0ee8a2482d187911ed4008b63014280c, 0xdcca0e3272836474a43f6dc6877db80008a2da13086d91d458e652939c48f31dc27949b93f6dc6c8a57ae8d65413c5195ba8215c3eb05511b72000698133ba0001116952193074d9, 0xdaedb68050a6de4e47da0036bb4028524e719414b71b7000136aa251ed8121b6dc611c5224b763464db00008a2da10c99b9941c49327286dc300b3ba29187911a880004516d0864c, 0x5ace800044a9fb71b9764d8228c3c99c6e1c5c4e801429b6ea74d527cd800642a3ef72006ec68c9b8000114c361bb0287440e515f74712d271994a5e2f2b88c56d800642a31f6a00, 0x7aaca12f7681cb4f04500181f2b9a05e120002254fca44f09f75042aa656bb90f8842f09848000c0d8dee40004da254fca26ba913c0e9d0d94c7908cf98e272a40deab2dd4104255, 0x70467cc713caf4f04141816a83000d86e1cdc2e0cf2b00013688b23b6d44536b8f13d181f2576af53f50275091b0de6c83a1d104b45c651f1749c552f1083000114d274ac61489e, 0x30c0d460002254fca44f31da05413abce2db8c22612618196215a7822801a890001146890769e7b04141796a890001368a44f22d444729b6e30d71f0f0fc95dabd76c3041a8d128e, 0x38cda6b38138a27aaa078e53289004e1a64b9c00008952e9e5489eda9c8227d9e8a57736822801f36000112aa42a87d32b0044d800db8c1921200021e55e716dc60e41151a2a1258, 0x1c3751200026d12a7e5120dac9edb0c112361ba8ca81c6e9c4ceb844800087e1b9de8095523ed182d08c626b38388a1baa82e8e67a9907a8c0004a0254fcd65227912a32a1759309, 0x9c0a01e87910032398914880004c964e44000236dacc76815128e97981e440e9c180500f4028c000457b746c840e0b98fa312e90a4002912480dd2480008a241b5b688b4aa24a449, 0x2a32686cd5507d4600258e5df4300010f2a66b5a5296a08ce19e60142c154429d00008843c998cb222eda528e9b504670265f2a885360001108a4c76527b8fcae5b219791250233c, 0xe095193d08ce19e0f30281001d4000008d652150bb43463267acd912976c2c424e03a0f43c8801220f8dd5122000106c840e0b98fa312e926c0002148ccd652299473618501d73a, 0x4631c22771629a9c30425134945a6d32ed69b65ad4600026d1168924a0d3ca22919947368d2034740749774884186d90000026d13c8b44924a4a241a8e6d1a32999aca4911ed28f3, 0x3dc8a4c1c95a10f6004631c222c3bc980004915673158cbd5eab96ca5a154b51cc8800a633ecd92cdd3c8800048c1eed36a33a318e113b8b366cd55074f60002461ada3b6d024c67, 0xd8980844b1db0f647f57904cec75335e203d7a2c8ad0f3986b670e3da81160a5ea0106301f4d4ee721040d120002251060007989268000013689e45a8906d64492500716dc60cca3, 0x17ec764af2099f4acd6f0ecc0d79d8f454b201800276701eb2db3244ac16ba517375120009d9c07acb6c0b636eb85c6e73230224f5b0404ee7c25448002603b3eb2db6eb85c6e702, 0x1cb3512000980ece89b6a53583844800099ad1db737a4d6150bac74a000261dcc80ecf68d8d2eedacb75c2e373304ee78627a24ccc0e41a240013b380e65acb6dbae171b9a243b68, 0x5fb054e1f808c5931485bdc4f3d6a49086d91d22a130a389ad768a004903273b1be8448a2711ddae59198514000980ca83863976cf5c25d68633f278cd4ea00004c0689990e0a855, 0x5380008954a8002603b3db529ac1c28000134480ecf321c1518ea0669a2ac8a108ce28f80f8a980a614b4e46a332b98e2a75d1a51400862894e006a4908ea30004e643866b1cba8c, 0x91eb5460c7680202bf108a866f85380113320ea83642f45000268901d9d15990ea82d02fd8d2dbd76216951b8553a2400a71503d85a6430a0373c419914e009dcf4500d32a152a12, 0xa04fc9e333b3042c37b19d80013ae12e020009a2ace032a0e18e5da5ddb328c44b34d15653bb57ec10f8c46e2d85d8e483608865f523851b5da005388467147c07d02c0d58a46ed3, 0x4500026763d15664a0b3eb2dd70b8dcc06aa0e3358e6812ac0aec98a165e8651d4f5a88044800267601d9c7054b1334d05558154001301d9d128a1c1518e5da5ddb32edae406b431, 0xbcaa020009d9d12412acc9404a8d1d8f4b05f22900259dbb40013b3a24825599280951a3b1eb596eb85c6e603342c17d2d2b896290b2c855e9a84f900ca116a4f1149f001801a92, 0x50128ec7a4f8717ced346c7596eb85c6e60606dd250ba98dd410c3d30521e700f32d525380802038d0305650ed0004cab32502249567209d8f49fd8c41db01c68182b1606a7c0008, 0x6bb40f3101ebd0cc830c82a12030004cab32501d807673d224824a4f8717c68d8bb603a8c68201f2a0b438e05b6643dde53201ed14a84aaba421b15a166a3044800276744904ab32, 0x13095549f0015426031cccaa892ccde2d43ba41d6954ea653512000990494d88a978ec0001954aa00025dcaa0009d9c06762accb58a0b75c2e3734490896b0998ecc1afd92f88267, 0x7eceef40fbda09dbabbfb030184c1c040004bebb400036f46d3ea0a320732a00000dbc898de341fa84fd18bd999dcf45027556b57a1b0802518ff5e08d40002aa271a0f9922af13e, 0x3c42800044f424014e5340c00550980dbd1b3b2801b01995510199bc5aa7d481309694aa3cd329b021dd394c760000de4f31eb10b2584ec383302000113a9d00154060da317b32f6, 0x20daaa9461c17b333b408a35c760015426033b37a360d80ccaa880ccde2d53ea40984a41a52a8f34ca6c0c76f2798f588592c4413b0e0de9a12950b1bccd42962c6147600050604c, 0x8942dee0c38491f5b486000aa1301d1b32391c3daf44abdbb6ff8081856038276320af030000f518d4d85ddd4218eb990572ca5a261b0f6b606000226d36000184e36de3b635400f, 0x1aeb66a0c8a00006133b106d554a30e07399aad5eb15baec0d0301644309515af40c001301d1b32391c40cbd5e6412a19a8c6a6c2e5777258b21b89eb43d030000c2b427605cafa6, 0x893dcb322590304f096008a44006ab20ed2438c8e5621412c82e2c1b58e6e0e5900154bc164ac01ad6083042209258d78099100006f56c966271134c90e5140f8797b15003016237, 0x9193c000344a6d249f2bb213e00819d82b229913dd00d132027caa1293c000399321aa25550bdd1052bba0001325ba27e3b27b5c9e000980cec1581d18725eccb21aa5d86454af11, 0xbfe01d0c895cce56002a80ef0570fa057ec05588756fe898a4d2ff9208819ad99801aaaa911c648bd16cac00d591cae440001a6f04e80000e064fd426d129f2f321aa572ea581411, 0x7cd25600150ce692b0000caa137b5e096a7b02057ec006eae06002a84c06768193ded7825cca5701d4635021707cee7afe8b8a04e07d6b057810103fc9e002a80ded78995eaf6ed, 0xccde05f46d5363439ccfe773d3600154061381e35361795a04eb99bc0be8cd89fc18824d643544225614d0001f18ec67f2b0040c4d2bc6a042e0f188a269030040c4c1506cad0417, 0x9a05745369c4fe844bd8929ab3a5fb043f11893dc4f2438b964658322c89e000980e7f422512dabb15868a6c2189c45f12b600a5a723519c5cc652b45274000b8cd0538001540613, 0x27ce0ec396449657332ba04ba1586455ca0001a09382159000089c4e000aa1301cca4ae72ebdaf44bd8deddb7fc03a256bf6008626f814b4e46ff36a8dcc653b00006133b13d6103, 0xcee7b3fa018854eac2268cd9106109d800130193e0725994e0ec39642c9cb118926c42590aafd82da9fd09ee273592a46e6579e4ba6408c00fa223b0006e36b1cdc1ce60004e0732, 0x96c6cecb02f405eca02528000550193cecbe58666f025a349514809f1f400030993ced1b6f4b44d322f405eca0251d80055bc0984c002a84c064f81c94ed99bc0be6c25a36a9b19c, 0x993d15253b2c0fb321caf85a725eaa5a723239c800033ecc914765817a03a8c6a042e0f7c45e773d0389d79ad6088020ff45000aa4f3b2f9611b504c91480bc0967c8a0000c264f, 0xbce73597ccedbddb9eb85fb3f72c0e8741737413cad0884850e4000184ded326c6ab399dcf67f43a04aba8284f0004c9e76582f8fb321ca2a4a726a0b0a6a3910b000a8698b05800, 0xcc92e7f05a00cd7ec1410782d08b18d0fa002a84c064b7b6aa64d8bccdb39acbe676deedcf5c2fd9fb96074173740c49a752795a11090a1d800550980c58b03d6a49689996a9b0f6, 0xd51d3399dcf67f403f843a8ac7c00131a8900806036d374a69223f1f800f48d0f9f400033b51b327d18a2902760004c0676a366496315fb006706a08802907d68d114000980ced46, 0x6100007ad480888e9d9481d7a000a6b444347ca8000550980f3378bc8bf1346be1d09eedd65fadf81b83a2e5732b42212143a000aa13019d91ba84d9f5027c3ae66f02f9b624af46, 0x9b4c8ecd391a8c193c8b3dd7a7d5f8ce7f428a128bad56a000d2566e2f40003098b236723e1d91a313a2c97ec0198860d137c0a5a723502f5849d369c2530d2292994a00001c1329, 0x3e68a6c766c2fcfb12829c0450bb192922d508b94000309c6ce42c3e28345363b351b0bf609f625053808a17632506d22d40000cec8d1988622f83e8a580d80004e3672161f141a2, 0x84c4f6821922fc187d7bb5000038d9c8587c5068a6c764691e13137d08418bf7b9f48e0001c6ce42c3e28345363b3535a9072b4e46535191d22d56e0b4caaf0558d3a22238000613, 0x3b000591b391d8f8a0d14d88ed473395a6a3066b5202728301f2222380236723b34e46a351800f9a29b361cac172800ecf73eafc66d8a14d4e6e60000c8f1b390b0f8a0d14d8ec8d, 0x3d2c1127287c242889000b0eda93d2c08e7c791835e7c000b0ec7a5811c7a5931310f8000995406471609a64766f0e4bc8d7b5eaf6edbfe01d07d5f8a842fe3b0008e26161d94e8d, 0x799e9603d239898858872757c888106c151084a1d786f1a4b0f8000184caa2c3b6a66578aa5ab3348a55329a7a5811cc03ba753d8750a8d4aa71644959e83d313387600019f05876, 0x114c1706b1d800063b89078d2ab1d8002603b55528d99111b5703b0015406131611cecb03d6a4e532aa5e2d5ac1dbcae63d311f04ad220cb45d72b7dc05800019f0ec72166a476f2, 0x23eb5727223800066997824da9d390005813210ec8e1e23800062c0990ad554a366580ab1b9114cb11c11c001301daaa946ccc46243b60ae4406d5c0ec001301c4a236aaa51b323b, 0xa2200047349c9567d321c0f80b3b1900013018b1c5311c0219a9c361f00003098b08e9d0486dc276710e0c9856a99000032e991fe640004c826f461d8002c0980c856aaa51b323b, 0x9cc88fad322e55ca0352340da80da58705c6697000133211d567d4490470e25000006d9441c0b89d0da582919060418b1f7ca26524e0b23d1200160208a8f4480118c70d84b5119, 0xaa5aaf0c80689952a05528c4ba69f03d40002a80d9026bc335547012a75973e0d8f01e8f51800262c01904a73165820b09c50000586a03234c8001611cb81e40aac0c6a46970002c, 0x9954062c23973334679a48c8ab3eb66f154b5522954ca6d3a14f20f2803ea931aa84ad563e14deae4498c002c09d52d5a64a820b43e334c58bb02098e4d193798c00550184f3346, 0xccc48e03b4dc448e066caac2a7c20b259a8c851b1c0582cb85e07105226c7ad111f0000389445e4f32c18c00131600c8e5cccd1aa892793ced464559f43ca031906620836270b800, 0xa11c00131600c8e5c88c48767031d1b327cd4a34426c5fb0558222c166c6ad36a2576a01c269ba1975bbc623b0000d36c9638b6330a1b42d400009904149144800061316170c746, 0x35a4660425380006631d91cf85c4dc4a125d63c68b6a3063e8287375a8c000316448bac72da6d872022019aa912f06d30a30004c704a6e9f000034dc2600fd0617000034dc260b08, 0x1d1b330957d8d5aa704a9c0003098b28d9989c2440c11b9e436981ca34d859562bc0003160ec8e63a3665371289c24f8a37ab895e58028194e371030546000184c591384d8d5a1b, 0x980c77094d98e8d99aad5eb0472e28d5e411c12ab6ecae852befab0831c96461d96cc630000c765c31c4a26af2c3d4ba5b63abc00031628cc69b890ee12a703365c26e38a215e00, 0xc2638a3666ab57ac0ee1241add76bd5f25585d8e4b2052cafab3031152e244bc900001c4e124835b3d3a1024000062c1dc24286335018c90fd4a291400018ee13a84b06d2c00, 0x15800aa03a3664c63b89c25ed7a805ec18ed9e5fc2180b1a770620c22fd14000184c77091c25890f680128f80c76106388a24000062c098e0c63b84920f8dd714200c640d2687248, 0x3191343922800063b8486dc51f38ca584454791400162723d1000018b2265811a9d5a06371ae62230000c583b848309146ccc4ec69d101618282538dc5608032ecf2d98f82cdc88, 0x189e89a001619088a30000c262c318ee1214da364c842224c1ae463f800062c0998c770922be828d976018c81a4d0e48a00018b026f52418c7709060ac36103fa3046c57c8611045, 0x7f880b06e56914002c044781c0f9e354ba0e0000c262c2451b32631dc4e128a22974fefa064f9a0a36caac9b0f0f9b352e0970acb242083c1ab1f3303c12b3414a5de32158002a4d, 0x7cc3cb64c758380013160af1ba80710a5d2f03838000316120770915ea0368c3ca5a8d9940e352208704c41c452eb54bc0f1445da4160bbbc7866542d06e0e0000e27098009c20c1, 0x1604c77098998c1d54493c9e76a2c1093a640db6556143ebe82a0c0843e3ef9629b0133194905100e0000c58631dc24902bd46352c1b462381c6a2223598c80410c1f218b8402c17, 0x717c74566310c00550983aa96a989066578d3635261b3ca451e256a8344cd08b4782815403c074a91baa1663c1d800260307552d4410d82a12952b448e05a64ab474223c0ac0003, 0xaa5aa6241995e0f28c48894e0d589834b11e4983c760009d52d531208ad223b15800aa130700c7754b54c48332bc1e44ad51303e2f1e690582e6006bbd368e21bd1683c1baa07600, 0x89830b07a46ab0420c0004c063b15a7507a8aa5aa624184c4cb0f449ab040771f31818128f3541e0c0004c069d41d52d4412d1c12af4059615cca110f0ee3c00154260315a7507a8, 0x17000062c4e1b0d6702c4415adb100d50c2e000b0060c158234c934e06d069d2c0ac005516038060c995e11a6c89c44ac7d4a86f509d1e13ce0ba128b9f62b0000e622b41a74763c, 0x89c4538572b1f52aba12c68944f756a0ea18038fe4e0c001542603070b0560caa5aa65780469b1a934e1b1900d8b0502b0f174493b0e65959b8f0049d8c51fc28404b373c938a6d1, 0x86c606a330004c5803072451a383626a225717000580e018328d990469b1a824e1b1910106c58281587bc0ad1235880b4ad15800aa2c018382732aa5e2d40c158b8f49146898826c, 0x2cc48b0a74c08814ad170001c0346c4e22572b1f532c00d82d3aae110b8002c0700c1946cc8af528d171b227112b958fa9940afd801b4e9c044ae3682d74337805035281580066d8, 0x1087d59124d88c46000183815122b0cc3c35600d4001e1bafd54211a80182b4108cc00704631c1420113041400b186c1411d32b630580b368140001d1b33a946a445c215fb05587d, 0x63c3422586290c001c934358a581f80008a4294a8cc07568f000731a1dd4a1618508760001c24761013be63e1804b704e0001c25f418da3e5c721308ec000384d1b33630da30f2c0, 0x22800081c33e21bf8a2290c0004773747e792199f0d88c3e2714451f800083c389215b9a3366ddc674610c7800021c55a66770fcf24333e1b118a22e1c9000c5e32d0aa5a8e48a00, 0x43820860063c68ce3f00011aed6a2515ba711f8f735a3b6e6f4867638954d4ea6d32ed69b65ac7a0077374868c63c3422451eb343a682cac07a00258f5e23d0001310df8ee284a45, 0x43cd60600080209233401c0004421150e8c08a902d429501c02259e8201f230080008845310c021d88004002f0ec408a00022787e840e19d4c79950459e430e8a2081c0001148be, 0x2da5db4e30b805e00400013688b51290f6501d9f892846b1cd3c161e0f52801c36230f8a2a62d8f8c2e80400044f35908a40b0f5287e330fcca1c460459e4543804e20707cf62e5d, 0x12d1523e010001c03098ae5d3120c241946ccd8c368c3cb005ca8598107cc60817c5b168f47daad018024dc0f844a5f28f010080003098ae5d3120c241946ccd8c368c600b84e58, 0x1988440a94e8e8368e0201c12187c84053210200007094e86df52908221f2090000c1d0900825f4102fc7c0e0001a7612c5080a5f521db8100013018328d9915cc65c411a88d50b3, 0x8c0527210010002603070305731971045d46cc8d61202020dcf2aa0d82c42b24eafd585803be824d507b70bf3e01000343418509df38038002603070081946cc8ae632e208d612c1, 0x20002603848ae5d3120b35900c1703e2f1e0b8361fa80c6d21d213704230040004c1c03060ae632e208ba8d9901164aeac6d44936210508202a884972c6d50d97518884b9ba4e17, 0x8f03502280f2d00e0007404bc60c6cec1e040004c060e060ae632e208ba8d99013219a04051be24565707848815faa81a2a8f008001301b20182b98cb8822e848131a0d8b0502b0f, 0x98cb8822e0144e225603b21aa5704a057ec0056b55c0b3b0080003110dd3a7908be46819193c28415050001c572b0783eb404800260e0180a27112b270182b98cb8822ea3664080f, 0x84c4cd86b4e82831088792c04001600c2602214ba5e0704c4cd66c83c38960a0000c58130110ad554a36656c1ed6ae4e409000b026030110a5f2e88c48d6070003806130651b322b, 0x97018d29b0600058020184e246a4e82831078712c1600160081c03099a97b088792c140001808591235274c88d646341e088b85c2d0e0480006f6af01c002c0184c0442974bc0e09, 0x48b0260b0510ad5541c9101a70da4c08cd71c269e21a0680220a10d034002c0980c1c42b555073a68495818990580058030704e24092102ed5a684d50ac0c1ca6412001600c1130, 0x1610ad554a3666ab57ac56eba0725828d5114d9b00cb7d48840e000980c042c0490ad554a366488fc0544536c3036a450bf6008014000980858420502c1a06c68201930da0280002, 0x4fcd4a64c67804000907161c63e1d17d9e0c000085807051a8168d058000e021600c1464c69a8100c98427690f0580026030101c596aaa51b33114d81b528d109b16e0a0004c0602, 0x1601c040e0480cd464d4004ac695e9c008ae882046d9942d183695008001c022b1a43cae02000070900804002c0100c0e0e326a31a6a46821f80f8b85a26cc878064210063bc0860, 0x3d234426c56164b098778100a1b0c371229a8c9047065084ca342628b4c02001600806070483826014d8191b11361e842ac2c961de9805e9a129948058e03a64904812a4d0640800, 0x7000100746834000401c441800028041603021d05f050280010073d02c0005160080c0800010069b02800040716004d46446b231a080785e2e040000c58090104c0e0b00c453606, 0x2500c000b0200e0a030002c0802858180001049c00400020040200018080e011602427134d8288e063d234422f362b2645853904f8010003c16011882c0005072fc1e00058301a21, 0x4404084c008001006034b2020000c04050780408a0008000c01049b40200030455a060004018092c044000e05ab02000068b0186c058000a09008880c00028398205000180613, 0x2020583976010001810020181d1202000101403]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 946323 255648 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 463 48 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 255648 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[0,3,4,1,2,5,6],[0,4,3,2,1,6,5]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1430960) = true := by decide
private def ptags_2 : List Nat := [0x526710005e47100056471000524710, 0x5aa710005e8710005a671000566710, 0x56481000524810005e2810005ec710, 0x5a68100056681000526810005e4810, 0x5e2910005ec810005aa810005e8810, 0x526910005e49100056491000524910, 0x5aa910005e8910005a691000566910, 0x5a2618005ab310005e9210005ec910, 0x5e46180056461800524618005e2618, 0x5e8618005a66180056661800526618, 0x5e2818005a2818005ec618005aa618, 0x56681800526818005e481800564818, 0x5ec818005aa818005e8818005a6818, 0x56491800524918005e2918005a2918, 0x5a69180056691800526918005e4918, 0x5ed118005ec918005aa918005e8918, 0x5e2520005a2520005ab318005e9218, 0x526520005e45200056452000524520, 0x5a2720005e8520005a652000566520, 0x5e47200056472000524720005e2720, 0x5e8720005a67200056672000526720, 0x5e2920005a2920005ec720005aa720, 0x526920005e49200056492000524920, 0x5ed120005aa920005a692000566920, 0x5e2628005a2628005ab320005e9220, 0x526628005e46280056462800524628, 0x5aa628005e8628005a662800566628, 0x564828005e2828005a2828005ec628, 0x5e8828005a682800526828005e4828, 0x5e9228005ed128005ec828005aa828, 0x524730005e2730005a2730005ab328, 0x56673000526730005e473000564730, 0x5ec730005aa730005e8730005a6730, 0x5ed138005ab330005e9230005ed130, 0x5e9240005ed140005ab338005e9238, 0x5ab348005e9248005ed148005ab340, 0xa106201099062010910620108906201, 0x9146201089462010b9062010b106201, 0xb1462010a9462010a14620109946201, 0xa44620109c46201094462010b946201, 0xbd462010b5062010b4862010ac46201, 0xb1882010a9882010918820108988201, 0xb5082010bcc82010b4882010b988201, 0xa44a20109c4a2010944a2010bd48201, 0xb50a2010bcca2010b48a2010ac4a201, 0xa44c20109c4c2010944c2010bd4a201, 0xb50c2010bccc2010b48c2010ac4c201, 0xb4883010ad2220109ca22010bd4c201, 0xbd483010b5083010ad083010bcc8301, 0xb1ca3010a9ca3010a1ca301091ca301, 0xb50a3010bcca3010b48a3010b9ca301, 0xa44e30109c4e3010944e3010bd4a301, 0xad0e3010bcce3010b48e3010ac4e301, 0xad2230109ca23010bd4e3010b50e301, 0xba0c4010b20c4010aa0c4010920c401, 0xbd4c4010b50c4010bccc4010b48c401, 0xbd504010b5104010bcd04010b490401, 0xa24e50109a4e5010924e50108a4e501, 0xb48e5010ba4e5010b24e5010aa4e501, 0xa4525010bd4e5010b50e5010bcce501, 0xad125010bcd25010b4925010ac52501, 0xad2250109ca25010bd525010b512501, 0xa25060109a506010925060108a50601, 0x94506010ba506010b2506010aa50601, 0xb4906010ac506010a45060109c50601, 0xa45260109c52601094526010b510601, 0xb5126010bcd26010b4926010ac52601, 0x92507010ad2260109ca26010bd52601, 0xb2507010aa507010a25070109a50701, 0x9c907010a450701094507010ba50701, 0xb5107010ad107010bcd07010b490701, 0xbcd27010b49270109c927010bd50701, 0xad2270109ca27010bd527010b512701, 0xac528010a45280109c5280109452801, 0xb5128010ad128010bcd28010b492801, 0x9ca29010ad2280109ca28010bd52801, 0x240000000c000000040ad22901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xc4000000b40000009c00000094, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1b4000001a40000019c00000194, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5e4000005d4000005bc000005a4, 0x6bc0000069c0000068400000674, 0x6fc000006e4000006d4000006c4, 0x78400000774000007240000071c, 0x894000007bc000007ac00000794, 0x8b4000008ac000008a40000089c, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0xadc00000ac400000ab400000994, 0xbcc00000bc400000bb400000aec, 0xcfc00000cec00000ce400000cd4, 0xd4400000d2c00000d1400000d0c, 0xdd400000d8400000d7c00000d64, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xf1c00000f0c00000efc00000ef4, 0xf8400000f6400000f4c00000f34, 0xfa400000f9c]
private def c_2_0 : List Nat := [0x6c08e12b91c066610900621cb594bd72b55bac803119b6be72610712b604d095c85b3600c467263091d36140260c2df38001da85b01912adf3800c4089b02384ae471301d8653f9b, 0x23bae9000c4295f389cdcce698a9ae2eb38caf635cb8e32e3de0b0c8055ca00c4295f34872ababf62b0585ca007cd2f10a5b45b2d542a1d128b09b1586c15fa452a9000c42797c22, 0x5f2b8306683bc5f0b14387d5060780de7a382296984c200249445a1590188fe1f3c0018852be7128672afa13339a62a6b37574e4cb3b783e1613c33062608fa44f524e500119c04d, 0x12b5dca00c4396110f5c309e1300aa786e236c30800184fadc4c3a6c3c0018872ae210a57ce27158bc66371d8f614c320185f3080188c4e29f2a599cd26b379ccee78e55c43e1015, 0x75c54def9004c98444303c4b69d9eb00805b001109aeb788012ca910b0801887cda14ac25b5d1e3339a5aa6b6eb9dbee0a50062184b687419cb310b28572261c35de2000aa817037, 0x5f4ce69369c4ee791944c7022bf0fc1e7b3e9fc20c6435441c009c593b8414032af21000992614420822a1784332bba0e00994ce69369c4ee79902d85df27b4400dfe8b06c660c00, 0xc42972392c4e2abb32ace2f198dc763e0cbe7c9ed10ff45c1d191c4481d7e1f8410dd89c5a08178ba32c1c00db4a8821000c464724a5c4e2abb32acbe4f6ff45a23178cc6e3b1f06, 0x9c4ee785b83a3e633e9fd012a1da51b820ea4401a345b0036e287aa5000402b6dd00004326181d4c86e0fcf66464cfc0132458b2128826c503b082197d38c41f4f8006f163261200, 0x8410cbcc8608f03a002dcc310a5c8e4b138aaeccab38bc66371d8f832fa7c609fb0a0f06005012a1aa51b820ea4401a353e006214b91c9627155d99567178cc6e3b1f065f4ce6936, 0x4bd0a8744a2d18984375320c03c481793ed798b0482185017800a5c40752297a150e8945a351e934ba65369c9e2d80310a5aee471332c962ab25b98419166f164253a8826c1e281d, 0x5388c530431003101d48a952f42a1d128b462610d905b1f90484d81f803101d48a952f42a1d128b462610d9034750fe8f49a597a4c9f6b9045ca08c83a3889024807e00c407522a5, 0xa25168c4426b24bc002da97101d48a5e8543a25168c4326181d45e980fcc4d8620dcbf311f8014b880ea452f42a1d128b46a3d26965e934c0984364180b6421c27d8328312341e2d, 0xa4d2efb7fc060b0784c2e19885f98c9d1925c39697caa0f97c005bc42943a914bd0a8744a2d1a8f49a5e472794cae5b2f98cc8de619a1d2f9821f0c171585f00297101d48a5e8543, 0x46b8dc2592f800bc5b52e203a914bd0a8744a2d1a8f49a597cc43892a305b2f2f800b6a5c40752297a150e8945a351e934b98ca06e2d9298801880ea847ea548a5e8543a25168d47, 0xa1d128b46a3d26977dbfe030583c26170c3f2f9045cd8504965d871c2fa632807235c6e12c8fc003f2da97101d48a5e8543a25168d47a4d2cbc962fb61401e08afa4f2f0c0b66126, 0xcb65f319920b6140399866a4abe16862512f4803a3b1a45012425b000fd4b880ea452f42a1d128b467fc54f662000fd4b880ea452f42a1d128b463d935b85f0016c3aa5c42452f42, 0x99244be000ed069e140a000b0360a25828001f980bc000e8fcb05b004ca9e911f80310a50ea5c7e5f2db24bc646e074005f310fcb788528752297a150e8945a351e934bc8e4f2995, 0x6e4c8b0a50007428bf471dcdab07f1ac24bc528003a145fa394a77581e1cc620118800f2751e010b4528003aa52c4c92291000751cdc4b07836623c19deb0a36a9400f2571dcc400, 0x9a2955c7833bd560e87c298da04233fa34e44698800649aa9400be4ba78ee647aad8f06b5943c3e2350a44001d64c54288e48afcc51d52bc8f0b40f8497d2906188001d0a1dd4a97, 0x893a0172e071c966a6000a8850c6c0a14a000e8506c97471dd22f21ca3d94f5151ae18910007428364b9dd1c7833bd51e3d853305491000762a142f961b88e649891e960baf92333, 0x5007982007e2e21e0b363e9de7d838003a910a0d92e5f470e51e9862b5c2ea56510d2aa642b05710f009b242ef41c1800a642a18510e501a802ed59c840cc10025dfd0c370a14001, 0x2c371230679399823d6c2812e437f42950244c35c02426ab020e08279f54e98000762a142f961b86248bbe3a7583801830a86219820042b053cb612304005f4b90c549542c1c50c1, 0x3ebbe4a00152156d0e43c3c50a000b558c81343b582000ec54285f2c370c4911b23a0cf2733047aa04c21455085b438026a6abb50298002150d0f361f5df08000762a621b238285f, 0x5c8c24e81043b5386a180003a8e8fb487327000762a621b050be586e215229892c9a1c87878a1b02a77c74e0fa1cb5da43040c686000152150c2487b48cc8377c98008560a1a1e66, 0x4f0b660000ec551c307f050be586e189231a769ce50000ec551c307f050be586e189228a8d3b51a737227010105faf83cb55592530000ea622a142f961b862488d90a2a92c9a1c87, 0x183f8b0dc48afe6131082f9661e980003b150a2fcc43650ca12e8e183f8dc5f2c4b9c45256b903c2d4f4c4001d8a8517e621b2865097470c1fc6e2f961b891399e65ce25a9483ce4, 0x4c4551c307f050c4364b97cb0dc21ca1508a52a8662420827d4a000e8d8288e0faf93e0252c7d1ea500074c5150a23930ea93ca26005012f930000ec54285f310d92e8e4c3a88695, 0x181ecc4000ebfdb858180003b1547050be586e18922307f261df1d83a35d51a7114d5012032fd7c1e56acc9214000762a8e183f8c4360a17d30a57522a34314fb3c204c54260001d, 0x74be57303f9d443579cc94e225000601444491300704a1104bc4c000288844c8d30a54220576980007428a52c151fedf4129400146e2ad04516fa94005629aad30000a53ec775, 0xea3806178fbfc005f4c0511b1372175de5d00075de8e7fb20e6af799ddde000e8d4629f7f8017cea39abceef35985c071f77800be982536d50be0a389568d0f00e26bf0b0723edc, 0x17c77339a30a6ab7579e5f0682437c76004ba7ceeb33cbd98e3b1d8003abe7fa59223659a7cf2c7748ed22000e97d304a6db70babe0a4aa228e7fa594a3690a7c7ad46a908ba00, 0x5ba1e1e822ea64d468770ec002712b54ba002fa606014250ec9b2441151be3b00074be982536c60146e174768e484b5d275640d4789f1d801b6a85f3a9223b0f00d7f1f0905a263b, 0x851fa0e005faf03ef600214bb0f43c38fc9963998d8ec6e00052236926400854320a1c5d48a60dacb150a1aa5d002150d0e4897590ee151ad9698001a8d0ee48800be300a2607685, 0x6e0ee34fe75486141847afc332d749d432000e95c34a88d0003a142f8c1b83b7b454310c2b869511500074285f183720e3b7b4a81d0508235511b2b811d4e739c54001d474311f1f, 0x74142073543a8ae3b00050be301d86510849222505237b01032000e8ecbe300a3722a8641490f6b60cc6d1c57952a1b6100c801fd21850551ebf950591b2d8d800be300a4550486, 0x6e93c16003105254ef6e00028622f8c0f64d4422505075c01db8be559294adb6f82e54ef52800b90c7e240172d8c23416003117c601441010771a0c431b8000e850c45f1841e54e7, 0x1d839de054041604a88715cfaea8a9b9620b00438ccec3cbdc86a86d840dd018a800200e8e3bc011a0c43156000a188be303dae21e888393432be5b9283c806db7d56dc05808fcad, 0x15afd28021bb49ca000a188be303d82d0d0e5b296d0880c8ee34fe90c2830e55fda456026ab486e3b00074c45f8da38af2a5436c203b000754a143117c607b440660f0f5c02d572a, 0x310ec94db72a3816dc058003ae54718828881d929b6a82f8c0f60b432d94a4d484b424bf0f25850d5200f13e0b00188be3005a1828881d929badb3dc396ca5b4066430a72854b369, 0x158ac001d05988be300c85108852ec3d0eb7871f533231d8154aa1753206a3b00188be300c851107b059761e87871f5323b52bb0ce666682c006d363354a0015091a43b000742888, 0x1d9897c4a0f2a1b6bf093f438168517400620c82e468a1d97ea55115c3900b90292950db0940dfa6e0e3a85600310641723450ecbe304343d70805b8162aab4dbec460e6933a0b02, 0x31065143b0a1497c4a0f3fd50db5f84a5a1c0b428a40031064a480450ec28055f8780eba779b9f65200074c419450ecbe142e8157ea70f01ca4ba779b9c52a2c14800180d484dc00, 0xa895c86ea2e8003a3b3117c1752a88c0321491a2856644e9490d07253d80eab953cc1cef82aa0e6577512800143117c601905c8d143b2921a0ebe2507950db5f84a5a1c0b47c9400, 0xa30868b42a250c94001d988be300a128fc523700c12ba25000c45f05d4aa2964e910dc003117c6014251f9123b2eaa1b6dd282580652372f8a4000f8417e6e889b8001d3117c1752, 0x902c003b05988be300c85115233f14810092aab4c0506e82c00622f8c0280b0ca2a467e1d9549edd2a800c45f1805016194548cfc3b542e8aa56018095a5200128c45f05d4aa230, 0x92340044150ae5ae2615802ea861243d709e3e80648190002c7f41a85e8142c0a02800964e91028000a188be30250acfc0b5b00c16001d82cbadb54188be300c850fcdd2813d5ae4, 0xc80016b60680e00c9378ec000b0e866eb52a8a14c8c94e9f806ba0982628db2b8c00175a9544334610d168544a18640175a95466a1999cd03200ba8656d0e1580570a0140640175, 0x35ac00298632044ad3290001763b40c12f6945a18fd0f5c324fa676b2b8461e4b181b66d14b28940005d8c283b431f970c9089be04300002eeb52a886460141da18fcb864844df02, 0x2922511148e15c64db6a8a8aa00058752e6f45be51cfe92b060d0879148000bb48b09400b18c094b62907806b858324d6300002c950eb1adad0304bda516194b2749a606da1cdb0f, 0x543008aca184bc24755a948000b464b81c73598c0001d05d8ed0302525cab6bb6dbee3722b218490f5c409ae9e3e804648c6a4b84c0e5b89801635b5d0ac000e82ec76818128328b, 0x339e1b2b0238792c55000741619131ed0ac9758851cfe1a14a1506478e6189e1405d4cc866131bac322948001d058644c7b64a15d68e7f0d0425243092189e1ea803c016335498df, 0x8589c4c006c2857c9e0f90554d66213c4c000ea38523e86884000b0c898f621a0d42f5090c8003a0b132143252325452f5310d52ab56ab9555c7133b6608ba2384d2c210002eb071, 0x130f9fc4f2c2a426a82610dd4260002c7e3e7f3ade27754ba8264c5413c001d1f82d1c5778b6d50a9098f8001d1fd0a8744a2d18327a31b21d48e2bbc442a16c09804d69110520d7, 0xbbde2f26f164253a09290007e1d0cd0a8744a2d184c894413552035f2787c63753b9905710a85b01f20aa964c43c1199a260002c7e3e7f3a82643540f8001d058fe8543a25168c19, 0x9b089aeb3b320bebd589880d1a9017c00af5d9a4c4000902039132f8015d582e8007e1d0589a67349b4e0a45545df6757ec0e004c000e8fdfcdb2b954001d1f82c40634e320f576, 0x582f0ca4900075d6c91b0d8001d1f82caa8b13546a553aa556ad572ea5c26c226960c0eb3c11ce2b07c3765c66082357caf6d4bc02496324c5e1000074163f2ad46a4974715c6aa8, 0x2d168d17cbc9200059d9168c979d45acd080003a3f0589aa352a9d52ab56ab9752e192aa2cbe1054130c0ea549d86c8901c857cba24844312f469d65d11588158e3316a880a00, 0x579a8f2bb7483426160e4a438005fac43c6c5e988003f6425c32be2f87d7eb1361e4c4bd2f80016138a068231c73810c4001f87416c84aa88af14459d86c896a904212e39925965f, 0x4480e38d50a0c838001f82c1405b40652f6945954c41c01008001d1f828165721c512e8bb4898001d1f82c3226a8a5ea405101e9905f3100838952b98228a93b00c6c050002cc41f, 0xd1d838020002816bf4584c60b5979d438000e95628874706a161a00028163f0e816d0c81325432023b870261454961d68928355804101000141d1f82d9005b40992a023bc511ceb, 0x17cb84c00058fc140202da0328b1a5a52e141d868f81c97c5d1a331f405b0271135c3800058291611462825c2224b5c38000502d710208868003f0502c0b680cb204c95012f83eb9, 0x1ab612e267ca2638320a0ec06114f2e0440200074140b1f80839141aa5c325510b600a26810686414130007e1d0502c0a020e4506a97b45aedb6fb8dc8ac192a885b07c11471ae8c, 0x1f8080b6808899409a99928e93464cd51151a9098000a1f82c0a115c008641ca8ac2a474443244c00058fc1405b259cde3bb3324456501a7838000e8fc160a02864041c2ac50428e, 0xb39beccc9b2a2510d02f8007e0a05899160202d452f5299a20993464b8e6f399dcf07c5f0f2b8e27870b189c5f000fc14050cae134787b9a090de2f8009661584f43c921f000160a, 0x5828065f01014de3b0e3261e89441f6481c0002c141d2f899162c20a5d3c037ca387b2c01800160a130080a5f1625d40d80f2d93c23879f1a1124406df25f00028163f01016c85f, 0x1e92160f80f2f95c1fa42a852003c3dcd0486f120001d058291c1b47ac2527806ab87a001f82804050ca0d0ed65bb78525c4ac2c3e1b5f8a4003f05014330f5c21c36b7858607600, 0x54981c65802bf224893e3e5d6b625805601c0002c7e0a0ea2c04051300c39514bd4a6688264d192e39bce6773c1f0a659121a939813d01800143f01546a48864930aa050c8ec52b9, 0x30161160571985c21c13051f2f1160b912d74f340742b85870003f058283a8b30185c368a8a5ea533254d13b37259c672b07c3dd5d3b3c85678f29e8d58026000747e0b0522c3203, 0x75a25a12417a299e03000fc160a0e8080b680ca2c06a92c180388c70941f2eb4b9d08e4a583e1eeae3c8058ce80aca5f4354ab284c2211c3c0200523581026000747e0b0506406a9, 0xb6dbee3722b408f91297889ae9e1d0943cfb5bafc1e1a000fc3a0b05016d001b4a5ed76db7dc6e4560ca325c035486822a017889ae0300028161d1f805192e02da2d2970116088f1, 0x2da00369b5a5edb6fb8dc8ac03811f22e0254961e201000fc3a0a0100c0205b45a52f6bb6dbee3722b408f91744448321a5007836be27862172040808001d0500c0b6800da52f6b, 0x675128b460110428035c08a1c05409fc4a9165808000b5b036090045814000105c8c0e119245d148b8e00c001d1f80414584bbc6464475981a0a06c15008c34f9080400050747e19, 0x302fd60783a12dccc5572b1c6940b0dc252b0e0007ef10d8007e4d0d0003a3f0502e6734a95daa3779ade0a5792aa2c32001fcd030001fccc0a000e8047e0a2c25e844478d0dd723, 0x297c4d0002c22110000620440002ce24200028ba3e00076ae3d000feac3b00076aa3a0002af6370002d162c0002aa82b000fea6290002aa225000747e0b008280419268d8b0f1, 0x746a35000295c56000058a540002ad0520000632500002ce84f0002d184e00070b6020c86c4a29158686c2c1bdf0743b1e8f88478239125cf86ca34cc6797bf4220e5e9342c16, 0x7198496e17c108a8f79e9e4387a294ded3399e4ec040000bb038000b15438020c8686c5b0d9789c1127910a0e17c1e88e522a3dcac4a3c855ea354a89871220420cb008000297258, 0x131e83000052d84c00010940a423c19ca0f80d199c2e02306c003f2606800080b0444a054401e3818000092cc2251482c000525c10001fd480a002d97804050c064341b1b058aa08, 0x284501a481a9352a1f0c0003a3f2b92000020c078aa080b0940a78279581a503d0688ee3359203c00052e08e00058341a00052c03c00052fc36002a8202c2502878ac181b1083650, 0xc080522e10000202b17000162e1580002d2148001018160def825028a4563a1d8f47c4e979c080336688000080c0b06f7c0b04d2aa810078000b0984c00080b0940a180d8786c88, 0x17044523a040004a05040d9101e243a8302c104b8e61609841464124b2c7400058d11610971cc62cb080004a05040d9101e243a8302c104b8e64018b2c5c001281410364407890ea, 0x54a584839803acf620000062c1e000152a9c0c060003f218600002028b0ee9c09aa52c64158920008000940a180f120101a750800a00059d840000c0b01016128146c88104b91b2f, 0x46cb8840d5902000053b93c22b4088000a0810050262c080965c8d18cbd9611392d02000028509c0d97ac8e02d66894003f0a050000b1a08000021602030134b0805608000083c44, 0x470740001670440008160604010648465e4e0f4b910316bb2c6a737504000100c080105416234672e669c02200028604014041505811214be5c8d080000a2c040802813081dc232f, 0x9108c8678002000020804d2c200405822290d300a82c174bc24ad5a91824000102020130b0452c2014a21d61d0d300a82c270b8883161a3c60457a8b8000a500c4000b190b8001d, 0x5284400000c8c2c0000b982600028200410059e084440f140347a71b86005933cb03a127a16920e085a1c24003304824001fd202400059bc16000415420000101458082a04026a9, 0x90001c0f0d83c0005041dc16120995038060f05034e10300020081b878347a71df201022ca18452c6c0747023868500005081dc3854058dc562d0a0349ab20307c2c203d5f00c00, 0x58382ea907800032607000149e058000a080802cee06979389e1e284b8f503438481c1b5a07c0c0002820200b1b9dc0c4e27878a12e3d5f01e120a09c5ecc03000149f0a00014b7, 0x693418070d87c31140ecbc562d6689434791e32c340079c2cd41a00040180f2721505020a0000c0f274bc6cc9159501670068316a0c000200c10011103c50441e86cc975c007254, 0x1591012000104110840b2a514810480e48de2894d58030003c9d2f0605110160ca2822d1168300008010301e4e8a47028a90681c9a1b0f8603435058500008010400c0f2747028a9, 0x270440003041401e0007019d60e000243a0e0000c11140480018050101820037c8d992092a044f40f548a81d0e40a1ddb0f350a0d0cc018000a0c030d9f2c90482c1a172203c0039, 0x38220c080510a820bc3c8efc0ca1c141200810020000c780200053c014001fd943200055902e000605c320c000fecc19000142e170002ace170002490160004406088e050000f, 0x20441e06010400a03548340e4d0d87c30aa108d4b2d805bf0562266b104c46318700600088202ce3020001c140b040120f030082601548340e4d0d87c30aa108d4162b66b108c01, 0x38140005024380800028410e0500018090f028000a01058040008008242a01000180847048000c117e020000307051040600014181902800081702800061042810000e0a0581201, 0x40803010900200028092c0200024280e]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 946323 1430960 autsM_0 autsA_1 autsB_2 specs_2 [] 9 9 511 63 416 44 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1430960 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_1 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 1496496) = true := by decide
private def ptags_3 : List Nat := [0x52671000564710005247101001d18b, 0x5e8710005e6710005a671000566710, 0x56481000524810005ec710005aa710, 0x5e6810005a68100056681000526810, 0x524910005ec810005aa810005e8810, 0x5a6910005669100052691000564910, 0x5ec910005aa910005e8910005e6910, 0x5a2618005ed310005ab310005e9310, 0x5266180056461800524618005e2618, 0x5e8618005e6618005a661800566618, 0x5e2818005a2818005ec618005aa618, 0x566818005268180056481800524818, 0x5ec818005aa818005e8818005e6818, 0x56491800524918005e2918005a2918, 0x5e6918005a69180056691800526918, 0x5ed118005ec918005aa918005e8918, 0x5a2520005ed318005ab318005e9318, 0x5265200056452000524520005e2520, 0x5a2720005aa520005a652000566520, 0x5e87200056672000526720005e2720, 0x56492000524920005e2920005a2920, 0x5e8920005e6920005a692000566920, 0x5a2628005ab320005e9320005ed120, 0x5266280056462800524628005e2628, 0x5e8628005e6628005a662800566628, 0x524828005e2828005a2828005aa628, 0x5a6828005668280052682800564828, 0x5ec828005aa828005e8828005e6828, 0x5ed328005ab328005e9328005ed128, 0x56473000524730005e2730005a2730, 0x5e6730005a67300056673000526730, 0x5e9330005ed130005aa730005e8730, 0x5e9338005ed138005ed330005ab330, 0x5e9340005ed140005ed338005ab338, 0x5e9348005ed148005ed340005ab340, 0x990620108906201005ed348005ab348, 0xb9062010b1062010a9062010a106201, 0xa146201099462010914620108946201, 0x94462010b9462010b1462010a946201, 0xb4862010ac462010a44620109c46201, 0x89882010bd462010b5062010bc86201, 0xb9882010b1882010a18820109988201, 0xbd482010b5082010bc882010b488201, 0xac4a2010a44a20109c4a2010944a201, 0xbd4a2010b50a2010bc8a2010b48a201, 0xac4c2010a44c20109c4c2010944c201, 0x9ca22010bd4c2010b50c2010b48c201, 0xad083010bc883010b4883010ad22201, 0x99ca301091ca3010bd483010b508301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xb50a3010ad0a3010bc8a3010b48a301, 0xa44e30109c4e3010944e3010bd4a301, 0xbc8e3010b48e30109c8e3010ac4e301, 0xad2230109ca23010bd4e3010b50e301, 0xaa0c4010a20c40109a0c4010920c401, 0xbc8c4010b48c4010ba0c4010b20c401, 0xad104010b4904010bd4c4010b50c401, 0x924e50108a4e5010bd504010b510401, 0xb24e5010aa4e5010a24e50109a4e501, 0xad0e5010b48e50109c8e5010ba4e501, 0xa45250109c525010bd4e5010b50e501, 0xb5125010bc925010b4925010ac52501, 0x8a506010ad2250109ca25010bd52501, 0xaa506010a25060109a5060109250601, 0xa45060109c506010ba506010b250601, 0xbc906010b49060109c906010ac50601, 0xac526010a45260109c5260109452601, 0xbd526010b5126010bc926010b492601, 0x9a5070108a507010ad2260109ca2601, 0x9c507010ba507010b2507010aa50701, 0xb5107010ad107010b49070109c90701, 0xb5127010bc927010b4927010bd50701, 0x94528010ad2270109ca27010bd52701, 0xb4928010ac528010a45280109c52801, 0xad2280109ca28010bd528010bc92801, 0xc000000040ad2290109ca2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xb40000009c0000009400000084, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x204000001f4000001dc000001d4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x774000005fc000005ec000005e4, 0x7bc000007ac0000079400000784, 0x80c000007f4000007e4000007cc, 0x89c00000894000008340000082c, 0x8bc000008b4000008ac000008a4, 0x8f4000008ec000008dc000008c4, 0x994000009140000090c00000904, 0xadc00000acc00000ac400000ab4, 0xbb400000b0400000af400000aec, 0xcfc00000cf400000cec00000cd4, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xf1c00000f0c00000f0400000efc, 0xf5400000f4c00000f3c00000f34, 0xf9c00000f8400000f7c00000f64, 0xfa4]
private def c_3_0 : List Nat := [0xb7bf2d667b6b7af6f1321ca16b7bf0ec2c9dbd80214e93e5f8018b421f616b704250869d62058c70abd803168fc644ef38da45ee7f40be506fd42bfd168f51005451f2f004bd1e8f, 0x38e518eecbd975bca833c4f2b979fd033141ccd0b3744ced2b3f4cd05183a070807e28b31d9c9897b0062f29954eaf07642a6e864ad8440de4d460050e8d44a2000e2ec63e2d1e45, 0x331122cdd46a3a18f932df8018b63bb11a3b9735c2c9e5b8dc4509bf003169d5b2f1010b892dc4a146c4b4737b0062d1f8c22ded0713c6d20cf3fa037a825da15168f130062d1e45, 0x4472de004f2dc498d0062d1f5126dfd50debf01c2114bf003168fa8936de767e5aedb7bbfdfc01513b62efd2d851f1011485adc1a1d0a36d5453bf801f96fc5daedb5141c4d1f7e, 0xbfaa1bd949fd028342a25229581cbd330598a6dfb3385cde1b3b87cfe234189d0e2b069e168de4d83000442926c18030983bf003168fa8936fea86f20edefcb5a1edb7e4eadb1a11, 0x42004011c0a8dd7e535339488c710004191a839dc0200654022ae40191cb6d266a9402010062e38f108af42b2e29a992237651a0bd07d1800b8446ee88013a5fe10016fc5a3ea24d, 0xa8936fea86f20e2794c62f30730c7654593143e3e67909ae4671929ce4f09a2638834684042f42b2e29a446e0165220b714008022c8c1cbe620974811ce6566131dba292d8023801, 0xa3239912e9085830bd59814e4c41a002a38b47e52268326dfdbca8b78043a070807d7b140c85df3102b21f2b2b93e0cde695880401148b6898eb31db10c2da241595656005bf168f, 0x460f25c9d0b81968c43996c008a92bf3168fca6567f40a0d0a894aa65472f98cce6f3b9fd0004685c38111dac853a39183c09cba409d0bad17a730231068004549716c7760ec688d, 0xca657434dc516d3e2e1c49cb600060564e5b0062f29957e006a28f454965634261d54e132da993abf229755034003b5903c5f80316180f2f42cf8931a0dc0b592980013c59c1dac8, 0x20fe389a030d000ec809d634002297551130062d7994caa713ebd170764f2c1c4b42ca646be16268530031794ca879a5250bcb9181676c853cb3028e4e4c483801100e96348018b, 0x40c31761b83801db1733a980001a8e2d1f947e6072b979fe0b3140bf6668385cdd0b0d9da261f3f4ac468299891a688b69c5e41d3ebd53076492b1c2225d270b44ddac85a1add31a, 0xa0d0a88a643d460eec80c868c1e4d10daf6f96c29030c8905470b56c08a0e000ba325d6f0062d3eb840c2a22bf11b5e8c00642d93a7b5f8c629210062d1e8e1fc2934c70e131ba82, 0xae365c14a300002348be2d7f6f4ec1c0001c5a3c694833a1d4cc8164fe8141a15120e446ed1afebfb7a746800c5cb61481864482a9c5a8e044d8bf8006948c5a3c0267640b27f40, 0x7e58ec362008d22f464fae2de8c5fcb9ae3811c261200c5af5709f96c284ad71c08e5cb50a5bc00016462ec88f7e58ec3621a45ea30796c2aff460f29c884c4d3b07f460062d789d, 0xc496d781e07476580506ba4d4b336688d40022975bcfc000046917a8e2ec88f7e586c762849c48adebdd1a156f412003d0b5ba9d341a26251d83f41001188e85be0c9460062ec88f, 0x48a44009454086c8004d2cc404053ae990593237a8c004d08080a764164bade2e800cda284801043400d47168fca4fe8141a1512914ac0e5e4b4cc1662fd99c2e6f0d9dc3e7f11a0, 0x974987124343a9f00439b111c00c5a3c68827e1760e6a002086801a8e2d1f94969ab2b092e879781597051231a76048131d2e803168f416532b09008d22f460e06ec91397320b03d, 0xead11d2d928e01b27449af44e98d0107f1c4d0187e00c5a3c68827e4fe8141a15129151ca65f3199cde773fa0a55330382bf6170d87c4624b6bc352f43ab25a27d38018ba311cbf, 0x3482e3ae442969d2a530968000607c50b6009d2f8b0001e961823d00007168f1a209f8c88bd47293fa05068544a452b0397a660b317ecce173786cee1f3f88d0624b69c5e1a93ebd, 0x300040001c5a3c68827e3207e40a8e532b0963932613199cd671392c45c42de1ecb8eadd4d4b4babd2daf0a8921c324b41c7c43c8c5e60c20820b4bb90c0897f07000de5a2ecbf08, 0x1a000038b4ae532ae747d4eab56abdaedb71b95ceed59ad5702b5dbbac1705f0e003168fca54402348ba09f8c81fe54802184a698ede261d5ba3d970711abf2bbe21e900303d88da, 0x3015c018b00b9d1f53aad5aaf59ad5703e0662180e5112f2caba3f0062c02e747d4eab56abcb614f30e2f03cb05c1847a00c58052b94cab9d1f96cc54eab56abe6b399dcf683421c, 0x4ae532ae747e5b3153aad5aaf9ace6773da01eaf3421c1e8007a57c5805ce8fa9d56ad570f07d7aa30b0ea16f41f8f4000173a0f1695ca654591747d4eab56aba30790b7a0fd5cb6, 0x200fd71128605e5b0a79870f66056aa628fb23839b857000a4fcd61f803160173a3ea755ab55c7b2e863d47e1e5e85a14f3308f400017ae2dce8fa9d56ad57862b96c611f8031601, 0x853cc3862302b578a97dacde24702372280e0e00316014ae532ae747e5b3153aad5aaf9ace6773da0419307a93539007f0c2baf3421c1e803160173a3ea755ab55d064c1ea4d4e95, 0x96c29e61d409c94e9b2c90154a02a14c703760070018b1a2f002e747d4eab56abad55b125c070b25e0babe141d402a03800c5805ce8fa9d56ad575c4487b944ae5526a715c591b2d, 0x717944ae55ce8fa9d56ad57b0d8ac765b359ed1695ada86800c5805ce8fa9d56ad571a2b56abc0e07960b82f870018b1a2f002e747d4eab56abad55a950e17df6b02f05e16b7, 0x1e80002521f8fc004526bb47e0068b3c0a3d00110caa71c002c0a456af12d3211871b09f110796eb10e9c56434004c2621c0062d1e0173d4eab56abd66b55c0e431ea342fd755a01, 0x53b7436128a80c12ef2b8021ef60a15c0160524c8389f6c0d03c384d0f43ab759889aec32180d94d16b1c90607763a47654000f5289b228f400010f269b0411e8fd502a53930a2ec, 0x53b743c2b07b25b42324a48ae0000930a2ec2a002c0a499070a8236b9084ac95b110ca386e9981f031c002c0a49907068d84f9516c9d408931a5722374cd04058be565400004ae51, 0x43848bb1d7620cd40000a2c372a2e8000360524c8396bb75d2e1722b802c0a4b58e12b537d5b2a861399516c572c1684629648e00001419f9ac2c1b45cb40000bb18e352c000e661, 0x523ea641c35094669d621acd40063a680c6b0058149320e2044a9d621e8d6331980002a645c050e338e8cc0007421f246a81f9ac0160523ea641c40a7cd4033d3b8d400689514edd, 0xea75180000914a43f769f0a0cf74b41d4394600002de81149120000d816b1152144b30d6f2016f0f0a20800016ec04a26a00006c0a41c4456a6140dddf5752b9a8cc446e8e00160, 0x67894a00000d81496b1c17e2261409a91895a9abad95443a09bea7238783eac291362e3800006c0a41c17e2281352d6ee61995d4385743a09bea723a2500b77091918e60927d5825, 0xb029102669907100b71c27c4a9d0ead0c6c4199ac660022199ba6600048ba5d005816b0d2f98401605bc3c285f00006c0a444a0102522cc5dc27c281364523aa1e2a6b59900c389f, 0x3d18c3abc35ba5fe39308005f19059ac0160524c8389d6b8743c231ea9c886100176c0a4448e2d6b04c8cc4625b635c660000d81488940204d4385aa0aeea7309756033ba95cba00, 0x402dca06135d4ea881355ad2b6c158ccbac63c1e98863668da2ef941b1cd9144685e3cbc2f98c002513b3528630eab8d60019974a1605222500b7408e2641c308944ec66c3352878, 0xb02d6ee5000006c0a4409a8716b44a016e502e8ccc295a9beed82baa1acc6233d0743c9453a806c512617da7290100c180b8d8cc01605254ea8ae48121c254251e80001b00e14889, 0x2f802c0b75b40e080d198000360525ad026a19a1d156c95a54af75280956f042f82d3825005814881350cd0e8a95daed8b78202c5ab56c08cbe002eb5c4a246c094002311360ba00, 0x7f035b6631fa50826b3d10cc20049af83cb438b2598463d0008854358028b47318003a162f8f4c2934d110c2000f06132b41d1c5d6ec3f184002921a659a3d388f400018794430a7, 0x89467605b2dc3a38521843932a9ac2a81e2d144b24c4a10140d30100e40167f0341d1b3080002a7498ac52352d458b4000089467605b2dc3a38522567ed74e5029b41a152e9261, 0xe8ccc2234cb183c7802c881aa7499692a3f54250540d000047025889844699b02d98c053c48866b752144a84c35c792afb0e4d26d389cce8a60d6d46494687d03400ff6d94ca600, 0x99071aece1f9ac521e0fa6568a84a108e228660a400fb53a4c523d218759ab3388a4000106d804ab6888e046222ea658ccb3c014bc34773a02a727cb346c23005804ab6888e148b7, 0xb029070258883446293b9e1e0eb2f0d0661c992c1f415393dd9436068004b11068e052773c3c0bd236308ec0b652255ae6b2124d921e0f9c568330008c1b6012ada22385230cbcfb, 0x202bd421d12800036052072656bb603571127d88cbd115aa00c0895721cd4250b855d30e3da2e2c23005801ab875c000a0307032322500005f69661be8067275b282a367b88c0001, 0x5207264ae0bba40a1e7d5aed9120a8a4bcaf0e8118a282ca4c5635941a4171b028015094140a0000106c4ac0a488bf5006987370a447700a4016006ae1481c992b83cfa892d5405e, 0x516290d3e04a0011d81481c9903571127d2b84a05801a41c152f2bc3a2988201fc167501005190280002521b25052000083600698958149116ca008ee2881482a0000d801ab8, 0x643b46c0500581481c9954ea823029ccb083b5db01ab8892bc4b1776a1c586d35350667b40452208d0bbe178140180a500c05c6c680000d81481c992bc1ab85b3f83c164d3e06a33, 0x219053c23358d17cc1389199234005800ad720a78869c4a8357112520fcd6935f3043c465b30d000244aa1aa13051aa423400339a002118000360520726553aa08c0a732c20c6872, 0x69a4d06090f2fde4b6399e5d209005800a9c6b83624341c32936c82f444498d6c08c104241b546800b001538d74a83571125219112678283256d2182d9b0241c002c0054e35d2aa4, 0x1a015af604a83571125202448415b26d901e1181c3a7d59ba8883949ba48473668240160522241ab84db2020078a0642f1011800696002a71ae9506ae224a46c2798a4211809986b, 0x4c581496b6610c84d8b6070b025158d6646a7c54c4d545b0cd06040b3222ee936824016002a55ae34049c470d8661080a00b02900a9504914e2346b8357112120a16c1d0f2cc7000, 0x498796cbc401e40489910fd5008642fc6314040001cc54c0362560525ad2afbb61cd5c1d14a6dda2c3ea242a0062a62c00d5c448e2747dbe95c047485e001534838ef190700002c5, 0xaa20dda15005801ab8524c8389d0f074089b678fcd6a8538a81c0004315316006ae1480e0acc8881c4e8783a0449a9d36cf150fd500900315316006ae224a4048382b3222071b042, 0x402598150a4c88a1c4e8783a044a2a19e2a35a9c08000085412cc04315316052256a658128d6a8837c45c62bc010523e14000102cc48a1b4620004b3010c54c581480e4ad4cb025, 0x1144500895addc10afba99cae08000041b12028104511405814808750de1c520d0a01000b02901b120288a2280448916ab83c809886d8a46419006e05caa9004002c00d5c29130c5, 0x4800020904581480d89014082288a0112245addd7132ba870ae9d438783a23352685032070fe38cf3d850000d890100a2288892c0b8522bd67320f0713a0900006c0a406c480a04, 0x895814804114456b774009112080485265750e15d3a664388cc432621ecf31c020001208b02901b1202810451140226d6957ddb0587311ab828000458148090a256a65812d51da83, 0x1190c12c4679807f11540883a9e048000223b0292641c0283624093da1a22ed111493ca80e824000143c5916a6882107d1c6c0c81200028362560400aa229b110753c08000040a0d, 0x1d3a446003c9ee381a005801ab8828c0192b0a802c0a4221c6641c06ae03c935382012890a0000360524c8380802835711204c14aed295dd45c506c0881200b0292641c020141b12, 0xb02901b120a2d900895e4c8389d123602a87221098293c6810c0719fd02834202b8c8d50a7d3a9749318fd50110d3a632bf05470040200581480d89201121543810c0b80602e001a, 0x5aac4bc1200012c00d5c4496abc2f07962140058149320e03624145b2f13a246c054046601002c0a406c4828b64022579320e27448d80aa1f1a043008c043044400343a748080001, 0x524c8380406c49006044848d41a63a68f6c474891b0151199d36c805048003c1d4404600b0290040d89201121235010c1320e0993ac404868dc1a00012c00d5c449148795c14240c, 0xb00357112524c83802094456c220f3613c9a210501c086829ca80200050056006ae024b60f26949320e024108904002c0125b292641c06c480b11112783a04321155014000082960, 0x48383c93200d62c83641c9f45e9e8080002020362560572d8c00e0000411605200aa754289322c0900582d6024adb0080d5c449488715a2501115b1783cfa4d24cd84a6d0200005, 0x768d81200015491f53aa25440403529cb254b20159007621099ac2258200064382240a000129d262002002c00201000036b5203624b8028100495a9db039549a4da71399d4ee7808, 0x80aa48fa9d512afa2f021269a2896499648b0740aa20481cece90c85e20f901995720300004055247d4ea955ab562b55b7d5792b64039d9888970091155f8300c19150180002c8, 0x43846572c0600c0001015492a8f02166c953aa130a3162a0755ebd01ae8fe89081c012078a0642f107c9940600015491f53aa254067204a0c9a762c59112730384228190bbe40600, 0x5ea785b2c062c552b35591810001d899fc05000040403021ac8978bca6af420be1aafa2b020000202a9256a68faa010a2592a1322d6401ab9787439928d8097dac1b4763018912ba, 0x6b8341c2d064b0cea603c502ef9881580e0000cadc7492352ea14ea783800025580d4e5c59ac55246068000403024fa7f40a0d0a866b539d4b8ec1f9fd508949a1d152b02b5d3a1d, 0xa05068543358fd4e933a9fcb889760200e9d1d898844302a95b0c217b96384e749b492cd0180002020400c093e9fd028342a19ad4e752e3b1163f3faa11293a207420bd4f2cd5605, 0x351d4fec744908863b02899b0c217a96384e749b492cd038025e0200d492b53572f0b154aa9d5075635026b072ad3ed5e25adc5eba87454ac166996010012f0180c0002018127d3f, 0x1a25f82104a6c140c004bc04019f4fd3b40a0d0a863f0382112fc3b3b590bf4590c82277636198a57f12060e98ea140e0001cbc043f4504e2694541d84ebf7f020000297cf93b1a, 0x3b31dd889099a9ca0544040004320b041c002c0301a000396018070000e5e01010301a6a3ade2f37abe5f4ce2c04a6c140c0000e5e0206072673543a2827378c44d0c09068025e02, 0x3aa0e2e6a07a1cb72b0b061f072373ea586902800072f010100e0d9f4fd3b40a0d0a863f0725020c87e04cd51a729d510c702810000201cbc080d9f4fe8141a150c7e074e839280a, 0x9f2567f40a0d0a863f3b2a00e0001cbc0c83bc5519f53060400001014bc06040f815360e0f2d11652762b150063fb10d4e12483d00da03800052f0187c3d13a9256a6b05e9605354, 0xf07c0a0706025db3e459497aec54018fe6a0796c2cbf2fbe1888024368080097838b00c41d4aa754060025e029f2567f40a0d0a863f3b2a01c0001cbc04040f815360e03bb42058, 0x6c295fc303639a3ae92781400029780c093e4acfe8141a150c7e7184e883c1f07ab17ab4959be580b552c88e05000100a04004bc0454bc5528753a1036833fa0014012f018080204, 0x810060604828ec8909e8a2cae459cd60f90d8040004389d15c07000140204014bea979a9dea137cbe818013e028140004014bd2b3fd11c68141a150c7e054e8211276642fc8227, 0x300808092f848040001a90040001c000c000302cbc0404030043c1fb20a47e4d580262e70351fccabb008025e02028180e0900936c801000165e02]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 946323 1496496 autsM_0 autsA_1 autsB_3 specs_3 [] 9 9 511 63 284 58 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1496496 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_1 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 251824) = true := by decide
private def ptags_4 : List Nat := [0x56471000524710005e27101001e38b, 0x5a67100056671000526710005e4710, 0x524810005e2810005aa710005e6710, 0x5a681000526810005e481000564810, 0x524910005e2910005aa810005e6810, 0x5a691000526910005e491000564910, 0x56931000569210005aa910005e6910, 0x524618005e2618005a2618005ab310, 0x56661800526618005e461800564618, 0x5e2818005a2818005e6618005a6618, 0x526818005e48180056481800524818, 0x5aa818005e6818005a681800566818, 0x56491800524918005e2918005a2918, 0x5e6918005a691800526918005e4918, 0x5ab3180056931800569218005aa918, 0x56452000524520005e2520005a2520, 0x5e65200056652000526520005e4520, 0x524720005e2720005a272000568520, 0x56672000526720005e472000564720, 0x5e2920005a292000568720005e6720, 0x526920005e49200056492000524920, 0x569220005aa920005e6920005a6920, 0x5e2628005a2628005ab32000569320, 0x526628005e46280056462800524628, 0x5a282800568628005e662800566628, 0x5e48280056482800524828005e2828, 0x5e6828005a68280056682800526828, 0x5ab3280056932800569228005aa828, 0x5e473000564730005e2730005a2730, 0x568730005e6730005a673000526730, 0x569238005ab3300056933000569230, 0x56934000569240005ab33800569338, 0x5ab3480056934800569248005ab340, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xa9462010a1462010994620109146201, 0x9c46201094462010b9462010b146201, 0xbd062010b4862010ac462010a446201, 0xa188201099882010918820108988201, 0x94482010b9882010b1882010a988201, 0xbd882010bd482010a44820109c48201, 0xac4a2010a44a20109c4a2010944a201, 0x944c2010bd8a2010bd4a2010b48a201, 0xb48c2010ac4c2010a44c20109c4c201, 0xbda820109ca22010bd4c2010bd0c201, 0xbd883010bd483010bd083010b488301, 0xa9ca3010a1ca301099ca301091ca301, 0xbd0a3010b48a3010b9ca3010b1ca301, 0x9c4e3010944e3010bd8a3010bd4a301, 0xb48e30109c8e3010ac4e3010a44e301, 0x9ca23010bd8e3010bd4e3010bd0e301, 0xb20c40109a0c4010920c4010bda8301, 0xbd4c4010bd0c4010b48c4010ba0c401, 0xbd504010bd104010b49040109c90401, 0x9a4e5010924e5010bda84010bd90401, 0xba4e5010b24e5010aa4e5010a24e501, 0xbd4e5010bd0e5010b48e50109c8e501, 0xa45250109c52501094525010bd8e501, 0xb5125010b49250109c925010ac52501, 0x9ca25010bd925010bd525010bd12501, 0x9a506010925060108a506010bda8501, 0xba506010b2506010aa506010a250601, 0x9c906010ac506010a45060109c50601, 0x9c52601094526010bd906010b490601, 0xb49260109c926010ac526010a452601, 0x9ca26010bd926010bd526010bd12601, 0x9a507010925070108a507010bda8601, 0xba507010b2507010aa507010a250701, 0xbd107010b49070109c9070109450701, 0x9c52701094527010bd907010bd50701, 0xbd527010bd127010b49270109c92701, 0x94528010bda870109ca27010bd92701, 0xb49280109c928010ac528010a452801, 0x9ca28010bd928010bd528010bd12801, 0x40bda890109ca29010bda8801, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x1dc000001d4000001cc000001c4, 0x5540000033400000204000001f4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x774000005e4000005dc000005d4, 0x7bc000007ac0000079400000784, 0x8bc000008ac000008a400000894, 0x8f4000008ec000008dc000008c4, 0x91c000009140000090c00000904, 0xabc00000ab4000009940000092c, 0xbb400000aec00000adc00000ac4, 0xcd400000cc400000bcc00000bc4, 0xcfc00000cec00000ce400000cdc, 0xd4400000d2c00000d1400000d0c, 0xd9c00000d8c00000d7c00000d64, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xefc00000ef400000ee400000e64, 0xf4c00000f3400000f1c00000f0c, 0xfb400000f9c00000f8400000f64, 0xfd400000fc4]
private def c_4_0 : List Nat := [0x3209dcaf1559c48d09c094f132a598e0ac18040403aba75c119eaa5900402009bad702008b3f8e2fe0052f0250a5802592d974bc3e3e703e08e28b55e61574bc5db300045a7c3f97, 0x37e6400019c216214b1f140a6f1950e128080eae9546fc0801b4586c28c254b00006708545a487cfe004b25b2e97e5e603e992483f98a5943058bc1e3308479ae145136c361f10fe, 0x4b2b43b9a0022d3e22cd801a50831098ecbacd000033842918c98123a7db54b39160caa37887732ad13604006400ce10b8132bc5c199178e1e8264f940a72ac080270940407574aa, 0x9dcf3039a78e673a47700e0a12a1aad5263c4b0481415870280138429193e26ce4f8e3406950a879ba2a4e8f9d004e210adcd8756a961e67000fe00ce10a3e4f973359b5ab307826, 0xcd84031087fc306a778804800645eb7dfc019c21556b41f1953ea42e13c24cc4a66c38ff51a586a571849948001b89a00120019003384291814a4558f8140000ce10a46323fa733a, 0x42829bebd52049ca474f9c9a4cc4a66c201884430ee0a000dc5c267a34800a4322f5befe00ce10a3e32a7cb81227d2da59b6609b381200421a462131ed1caf0eb48009f9c0499894, 0x370480015290d112910000670859ccea773c054f67f41a150e8aa44fe6c25081800014647f006702662250ee123f0218cab488c0cb1509000c81272848013849d1d4800323f80338, 0xa150e8aa4180f8a0ab77848441a3c885beb14b2b4380a001ecf3096f8020cb20d068006400ce10a301f3c6733a9dcf0153d9fd068450a1d1548fe564229012a4be056ce79a4694ee, 0x3f8033842ce6753b9e66c443e7c38056479e84966ad6fc1964300dc91681a0d00270151a2586000092c83a1c5a04801383c88562960e04800fe00ce10b399d4ee7864054f67f41, 0x6fc2248265a25034000e87168b4004e158af729edfb24004e05729060a52ae5004f4e45c7037c001a7f00670859ccea773c4fbe07c2b70339fa4755cf63d13841d95600250f9c0ab, 0x558028543a2868000a7f00670859ccea773c0d0d5573d9f50284504fe6ce4f315b662c460500270ab4b2bc4308922ac01385a2cdca1b79a555c2055801fc019c216733a9dcf034ab, 0x663f88f16700e2012a13408f47b84b6400b28105604001f1408ee08b000033842ce6753b9e029481a55b31fc9f134215ab44b2bd463c6cafc7ada5a961b2002f97954d9004f67d40, 0x18ed8c960200c00c39c24d2ac50180c01384286966ac110483400b3da33622b494056f80d000033842ce6753b9e029481a55b667f4105000033842b647d399d4ee780a520695693, 0x49b31b0c516254360f5526c98436e36400d78a1398a00a25198600053f8033842bcabb5fb058ac9650d3312603b3c593e267cab45e807d9e55cfa07868008040ca500009c33126c3, 0x9ebf93f9b6f9c8b835798ad56945a25946aa1d0a92b1562831344024b6d3e00130e206ab0000670859ccea773c0d2ae7a0a7f33148c38b27dbe722e09870f46c8bd48007a2022b38, 0x1f11e2ce0c5ddc6b8dbc6025520c75e8705615e3ef694c85f16991bea5b257e1d0ab277f4ac5645940ba132b2107b3d462209004009a82658f6494ea8c00a400ce10b399d4ee781a, 0x4a290000a1c0652838000a06575ba28c000a4fca870560ca1d3e00191410a9f004b10a1a00006d57005008241300382206509000278a0500003389cce90b3b9e3f815740d4f5489f, 0xa91f0aa1582d669417ca0240585c48610661bd19efc3cc14a84d69b64007a3dc2586000082e592d970a25f30b7dd2656ebacd2db6b5500017730580014354fb4456a31c48c222f, 0x5b96944008330d9ef4772142e54442706c635d3c4e0a400415da634280002a47c02c56aa42b64232809026191241c1986847e210007361884f2c667c148e5469a10008441cad0600, 0x4b81b20061b3e50fc091e49ad36c8020cc367bd002f805b18f3052a2702eb3074a2241202b18010661b3de8017c02d09087e03966a43428a561854ac0b6c60005ca8a2440f874da, 0x6c8149a4c87379028589bf4ca7188930007e3e93226dd86adcd23a473345c4c00472367d6c8020cc300be016c66cc14f2fc072cc131c8d9f58c0061b3de8017c02d08546c83966a2, 0x3e42caa0000be016c608acc1d0661a6d5b05261540b1c8d9e098003cb3a571e38a061c786ec34d2636e385dc55208fdb4550044dfa71388020d053c805f00b63045660e61a6d5a84, 0x1f8fb1f2a80002f805a120cc363045669b07130aa638e1f8fb1f260000a4d858cd6c5928add9c2131800161159838aa05858cc28884795084dc2a8017d1c363711c541b2219214, 0x41305da6f0580098017c02d087104acc1c05858c0689141056592d674ae0a8997080af2f98335ad321889e690a2b80106f85f155943a31b34731d839d9e81136238e2001d0f19a63, 0x73449aa1239422e4c00028981986045a2570292940472846098000547a324729859405700029661602c2e3d1907344ac4750930008400be0164c4195e18dc089b166e0070161634, 0xb895d943a31b259ab63892d0e1908819e8953adca121e0580014ba364325019072cce2002a95c22198615c00555f02966160742e507c36325b88e160da1a57000289809598580b0b, 0x828165cacd7032718aa01e8621d329783591ba8ce3a00068742a9448eb635ad3252a061d000165c0099423287c8ac1c683132958ea1508468f63880002840582898be0d0f9a265, 0x8a00c5156c4218a22079e15c201d00014b356858c4dc47098c6ca5b9e0463640bd5020014bccfa2c892040073022bcfa0064ad89c780002cb8010515474ad312384cca318e80055, 0x298a3d196da38be845c0f48cbd270006e2582210000a0cc31b81140189b1082f9d2321607ad89cbb34ca4206b54938002019ab9ea0f07800ee0956a04000b2e004143a4086618dc, 0x8a00c4d88742200748c83d043466ad978453823dd81c18a588a000082c145c1d2049c1a59ab42c0531465b68e2f98dfe845e2e19a6e1e93c6cec42800740b2e004141a272cd5a16, 0x2a12328400309703d3580014221a89958ff79ae8642b728e21919401ac0ad878c558a69270025b2e22800020a059707481228886b0855989743a00004160a2e0e9024e4286618dc, 0x12ae9281931ab02c058c894010c5f1d2320f60254de1c60abc4263002f8020a0d4bc8a0b318958296421d10a1659864390c4a83c4a0085c65b637339b8bcf778becc885000295816, 0x3e315c669270022ae4351a8004e5f07c44351c40c9c00051ca3c7402a6966198640c22806c124a50e27000740105068172f228955b080c889b86312800020a0d4bc8a3a059397c6b, 0x59a6c2c056dc2c1c296c164b4da150001a2a33a4052001d004140b129397c728f1d00ab34d06618114036092588735d6c5214bcc4a002707c4435130e1e7195d312182b39200d4d8, 0x50686a530b2f934473a4786a00050a86a165f2cc122a0002834504fca97c192b1dd362a0002c023a128a97c55110d5c8ab798ae2a7f33ca5af143692de28737865d42500028ee09, 0x648d89400ac2cd58112fbe5c2621d002ce0eb45a46a000502c022a09382e03e0d0a800258f0088e1a15000e84a02a684a0005804141a128f8a02a1aa7e54be0c91d671e02828002a, 0x70b6cc4307cc99003a0056166ac1d17dc2db313e5000f93254681c4b0e801583a015584e0002cb9584ccbc8b5d0500425107957ec162b25946ab3560e82222863e506628e2e8f91b, 0x27028a50831371c2839320053121480074650082cb84a27561332f22828445f70b6cc43056c99010c8933cfea292948000105970944eac2665e45ae829e55fb058ac9651d59c6a5f, 0x56088c6290002816012e5625e99229289c3a328a566ac2fb6ca48007c992a340e2581e0005804b84a2756052ac2fb84c422598e8ca0a864499e835149a4a7f2900074650082cb84a, 0x15800140f7002c031e011c8352f228a4520014bb8603a6e2e9c26e769286c2b600a40112858bc66c025000e06f788e800ee93202247f33ca5c26d37bc4600070478e4836e46460b3, 0x59d946a0b000681e0a058048b2f2e07dc077049c9376bbc936d97835dd8621eba3dc4e290002816011503dc0292737ce56ab5de435789e4ec561fb61aeec310f5d1ee2707802733a, 0x1f440240200b31260e941b05e0a652dcaa786e0d8592b1bc849eb805800763c6682800010502ed5700104804000782816010d0a4573b9e37eba810938220557957e396041d88e364, 0x1e991a02a00048261a22cbc7c5c32b445200098688b2f984cadf749a5baeb6bb6848000200a35720507800261a095bee374b702eea0fb6cd2d60b0004c3445b94c2640f0004c34e0, 0x6913800c10513400130d00990465ab687e4a0002c261a228a4543597bb9df8241e0e544739055a290550e58437000a454f17784c3402278c56ac25f8ff30da1a80024130d1165e5b, 0x98680401028dc56cc01cec8f3c250f12c1b4a938a4f832838b728230b9b4d61f8dc00013283a51131716c000b0784dbe5f574204652001b878bc7720c9a158cc2cfc0e33469f129, 0x28bb99cd636979ec30000d5da130d0dc573b9e004160249815f0df408c106828c8c00029153c46e000583c261a01004dc3749acc8a291a8265eeec120f070c39045f0350002c1e6e, 0x9d91c0b3c1803c14b74b06d2a527c1941d28858442b0661a6cb25a6d02c000107be0ca0e17ca01e000583dbe5f134201e000082c26021a8dd26050d00c8e0f76bc47ada1803a1682, 0x169f62a24000101b15180000213010a526050d0f81ed12e02c2ccc799f62a80918e014ca15800020b0980852930b330ca0e9442c5e050515d940f0004c34020082c6a3715b300693, 0x98057cc1260e8e4ae4088db8ad0c890000b0986804011f0a598930b03da25c122e4bf08558292c1b4aab8460f0004c343e07b44b8010580852930b3300a2b182595e0a120e156f4, 0x90a86f2f334a44ec24f87da229000041616012e41e130d0908a37979b9829f0fb4448000082c2d0b0986804cc01a58360d4a8913e3868b604cf4164a5ae2e2c3216a46120001e0b, 0x986804015c80d0c93599146e19979b818be6082812c701800641f95344a60c00009720b098042d0b120a59803050ec789f1c255a24a8c8304cbb6b92c0c9b018001e0b098680245, 0x660e04cf4403622a7c2ab15c6dc3480c0001058302c0f018157c9f6884c34450fcbc48000183c16130d008028649a3566451b8665e6e1f8317cc10513012255d431ae69060001e0b, 0x809180300006980200004261a0583c060222a8c242a97af9844c0f09ce4d07bdac9f6c00800060f0584c04016624c2c0e858157c2f1c48c04000782c0401018302c055f27da224, 0x12800ba4269894000101298be62abb995a1a12000161207d56a5540d0001e0200d401e000903c174f078000202089b14c130003c174e090000202a683c0003059141800010681600, 0xd000040f85bcc0b1c399f60d512f86aae25000382d0b798157c1391864482567a1daac30532808494e890000101298ac25abb9834ad61b50b4596d0940001010954e1b5417886d4, 0x1385d712b8093c5200008094cf00da9cdcde0381224070000404034197eaef03133c881a568a550af379c0867953adc2e2195c057e311080002020da9cdede039f624290003ea21a, 0x10901c8305381dc051d298220989028002441838262503c1986cf7e1e60a142a2701400008082528418859cfc313c14c4103aa0809d5b8a414725d470aa0700008060b3d9e9faae, 0x83094011c2a8a400010102c06820acad502573a989e3104a29960812800c46f82b74ea2500004040e70016162108a9874ee54054420000809c0f4861dc12c3534187415540840001, 0x42780c0001894aaca1a218a62a138e5ef0f3b094001205ae196461500002120595594be120a5043495a1872415c32c8c25005314a2400038480a1084e46f4860941400128a4eec3, 0x8fb242e4619a9d0c3f20b682e000100416035385e56e80c13c628a0c00106ee1d1b974ed600d84a00048a4100000808240b052cc22247a43012be2a9a2512312b78dca70347c8c76, 0x372a03a83748441025344a02e4714cac56468789d9a971985c00da5c0ac560001ca224276b1447e486e8ac000b0193c62b814800240b0080814b3030650608088917d1c34448f91b, 0x34338be0a0dac54e5d0b8000202542c8bc0a0000404b3122d082a84d17cbcb2040000202052cc4811030650608129a22418373782ef32f9ce0c060000404120580c14b3120183218, 0x1804040645a488e0888143058ba8d4f098caed530b5eab61ac357c3d8b1163c4d9ace5f0540968c35682000010322d24080bbc0d8446798986b25a06d0e985888c0c00008081041, 0x3da995e1906b7012558a8ac000fa8bfc4a000902c1e080311e20500b545fe230003c180101848160204019f0d128107058ba8e13193199e166b869b61e6f88436242c0a0003c240b, 0xf2c1ee1d0809d512833901b0070004802020517c100611c40e481841894cdc418624c6e402a00e0d038002403118202c2514c1056720f0a846000080810161189453047981a1062, 0x101d7c0623b44e40a8402102a7571b8c04d5d040000101034141b53ab8ba0a0000404b35602838a7571741a000080950af2f028000f0900c020203028be0759a695841a89c8522a, 0x4018e01088059cceb280a420000104816010181de06f539c0480823815b6e20b0508d2b742e062100002c2401010200c075f11da27240834201b540e8dca66e06430070002c2401, 0x401c49577806a63339a041501b53ab8c10802015b6b90b05440e96685008001889e4e140000802071255c34f0082a036a7571815a08034402c196dbd008808a81000010581de024, 0x300018120100c08011255c353199cd050f00da9d5c6056ad00b100b0c9cc050003006020082c24041255c34f00da9d5c6056ad2113199cd0504702b457222028001812010040606, 0x900c0801014c6660a9a42050f888098eeba310e9501b53ab8c00600004480502800080301004240cabbc0353199cd05005542bce0618401864147c2fc44050003c240b0d54ead54, 0x808060619545e55d0557acf61b358ac601000080203020183ef81401c1c089420c22137729874060000c08060fbe050210704e500800010060b090143ef8cb91c2ee0038001805, 0xc16053400c000201ca006000580c0828018001606008440400008096601000200c0703000100a7c02c0006018103e0a00020080319020000607d441000008141a06000101e05, 0x2020420c02000200a180200010060a0082004a400800080600824080001821c004]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 946323 251824 autsM_0 autsA_1 autsB_4 specs_4 [] 9 9 511 63 313 59 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 251824 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_1 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 757664) = true := by decide
private def ptags_5 : List Nat := [0x5e4710005a4710005647101c00f28b, 0x568710005e67100056671000526710, 0x5e4810005a481000564810005a2810, 0x56491000568810005e681000566810, 0x56691000526910005e4910005a4910, 0x569310005eb21000568910005e6910, 0x564618005e2618005a2618005eb310, 0x56661800526618005e4618005a4618, 0x5a2818005ea61800568618005e6618, 0x5e4818005a481800564818005e2818, 0x568818005e68180056681800526818, 0x5a491800564918005e2918005a2918, 0x5e69180056691800526918005e4918, 0x5eb31800569318005eb21800568918, 0x5a452000564520005e2520005a2520, 0x5e65200056652000526520005e4520, 0x5e2720005a2720005ea52000568520, 0x5e2920005a29200056872000526720, 0x5e69200056692000526920005e4920, 0x5eb32000569320005eb22000568920, 0x5a462800564628005e2628005a2628, 0x5e66280056662800526628005e4628, 0x5e2828005a2828005ea62800568628, 0x526828005e4828005a482800564828, 0x5ea82800568828005e682800566828, 0x5a2730005eb32800569328005eb228, 0x5e4730005a473000564730005e2730, 0x5ea73000568730005e673000566730, 0x5eb238005eb33000569330005eb230, 0x569340005eb240005eb33800569338, 0x5eb34800569348005eb248005eb340, 0xa106201099062010910620108906201, 0x9146201089462010b9062010a906201, 0xb9462010b1462010a94620109946201, 0xac462010a44620109c4620109446201, 0xbd862010b5462010bd062010b4c6201, 0xb1882010a9882010998820109188201, 0x944a2010bd882010bd082010b988201, 0x9c8a2010ac4a2010a44a20109c4a201, 0xbd8a2010b54a2010bd0a2010b4ca201, 0xac4c2010a44c20109c4c2010944c201, 0x9ca22010bd8c2010b54c2010bd0c201, 0xb4c830109c883010bda82010a4a2201, 0x99ca301091ca3010bd883010b548301, 0xb4ca3010b9ca3010b1ca3010a9ca301, 0x9c4e3010bd8a3010b54a3010bd0a301, 0xb4ce3010a48e30109c8e3010ac4e301, 0xbda83010a4a230109ca23010bd8e301, 0xb20c4010aa0c40109a0c4010920c401, 0xbd8c4010b54c4010b4cc4010ba0c401, 0xbd104010b4d04010a49040109c90401, 0x8a4e5010bda84010bd904010b550401, 0xb24e5010aa4e50109a4e5010924e501, 0xb54e5010b4ce50109c8e5010ba4e501, 0xac525010a45250109c525010bd8e501, 0xb5525010bd125010b4d250109c92501, 0xbda85010a4a250109ca25010bd92501, 0xaa5060109a506010925060108a50601, 0x9c90601094506010ba506010b250601, 0xb5506010bd106010b4d06010a490601, 0xac5260109c52601094526010bd90601, 0x9ca26010bd926010b5526010bd12601, 0x925070108a507010bda86010a4a2601, 0xb2507010aa507010a25070109a50701, 0xb4d07010a49070109c907010ba50701, 0xbd907010b5507010bd107010b510701, 0xb5527010b4d270109c927010ac52701, 0xbda87010a4a270109ca27010bd92701, 0xb4d28010a4928010ac5280109c52801, 0xa4a280109ca28010bd928010b552801, 0xbda89010a4a290109ca29010bda8801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0xe4000000cc000000bc000000a4, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5e4000005d4000005bc000005a4, 0x61c00000604000005fc000005ec, 0x7740000067c000006740000062c, 0x8b4000008a40000089c00000894, 0xbcc00000bc400000bb400000994, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xe6400000e5c00000e5400000e4c, 0xef400000e9400000e8c00000e6c, 0xf3400000f1c00000f0400000efc, 0xf9c00000f7c00000f6400000f4c, 0xfe400000fcc00000fbc00000fac, 0xfec]
private def c_5_0 : List Nat := [0x43984ba0b5a271080d40c8d6f25abb7508000d8c5d557000d036ea92800845262c8c011dab55eb159ad56eb91e8fc86bb2392c8400793c466f40d052a2f600974feac091216d0f7a, 0x1e4f119bd20e3b40a753e8543422050c617119476c129a92889c59910d2c591800362e75270017b43184ba847121000793c466f57b46485085b42000f2788cc763d218f89240b6, 0x26c32b400ac96e7e99ac801bc9d08d640078ab462b20a06aa2ac003c462ad5890a6cc25d71564012e5f230555800265507f1a841a60281ae8ea35003f2260269ac42c354d2007c35, 0x5d116b600478a8f2788cd60487e30b4ab2b4ad16eb4003c9e23358121f90c8f30845a5596f568b68f00184f2788c9f9c53f4197448c16514d264f20aad342a02a3e07067f00c2274, 0xdba98a34262ae16003c9e2327e47828201706b2ab2616980a0675230221cba550a812117042cb6838e89086ad47800f2788cd60488f1556ab65b9fa6d1e00559f93eb20580d9503, 0x4c985500a3c3287c9a47bf226020b34d1e003c02995564784094d37f0211e003c9e23356124742e0a58ad804fc81d291e100430616aa2a22104117b15489587b0020cef37d600025, 0x7680104950f3d80048224051e0006aa014784c9846a2a588095f034782144a34d1586a0041d3a9f408ed0a860d4c985500aa25168d47a4bd8547f47d2a9602a634c20e6a6a3c000d, 0x1a195bb2300110d8c58580110821d16800817f105c84262968a5505210800ca66139fc00421e4f119bd539074f8ec8c1a35542642e6158809f90308021b89a47b1504f60dbb5f056, 0x91bf2974c048023b1e8f9e4f11906aa13217acc80b41b1a3aa980058984f2788c9f5068c06aa10a17ac96869017552c42a2a5800d21b5cd2c005b01ac9a824089f572e62d42e02d9, 0x5402a30798c821a6b16c04054fc4500c488d040002e027e40c2008702a82208001e109183cc65da5bbd0916c875918484b406d3150fc0190800b1309e4f1198c1081a854e8255017, 0x8987126a47f13666d38591a0c46000246c2a3c98568b003ace02650ab75bc3021000f2788cde909187696c12423ea301a0854228c21701274b4fc81d6422751a359c26504800f00d, 0xb6d82c963b0d89da00b446a36a85484dba00af57d08001d1498a460002454793c466f52f981f514be988344c3699460b45b2127c8c2f7004460b71d314a4a4509c484008cde9f8e6, 0x1a8001009151e4f119bd0346aa84c9fc6c1741220800d0002454793c466f4428ec7a42248f96d6920308208cb71b06d395b75315096c24b75db0b040021765b342c015eb3c2c011d, 0x373e1ec7161a90761855a589e09001e4f119bd0245408a720e9f1d06a6cc299712c0ca35211118a2334a9010008cde936838ed029d4fa150e030617016889a5228cb242002216607, 0x308027e664d061071da053a9f42a1d11b6a40995de642004fd071da053a9f42a1a65c4b0328d412d517511b47c7fba01a6d7c02400f46e14c1a005838a7e9941c769d4f2201d2a69, 0x6a9112a0c023069409004fd071da753d10b3221a408c5a5031834b00199c73f4d19d071da753c3042309e510b307110d2c5918027e838ed3a9e9c1706c1cd54a910f2005214caef8, 0x71825071da053a9f42a1d128b46a3d26948859ad69617348dca8817d0fc3e9240800569ca50027e838ed029d4fa150c10093319dc723541fc7ec32995df144a2d1a8f49a5a705c1b, 0x1a3a842f8388354814048027e838ed3a9e2e47ba842f838b0d48190c2692c4140800133f41c769d4f04198cf234d38d508151184ae17742202c2b10b6d1ec5308027f235419ccce4, 0x112c40c6f012c20629068027e838ed029d4fa150cc2997119413443ca21660e221a58a0900185c4659fa65071da753c128859838324452314a6737c0240061714fd3209040ad02da, 0xa753e8543a20253655542642e88411891e55004fd071da053a9f42a1d128b46a382536080c8611082552a51c8f22122905f310f5825552835d0107e00e1abd16954013f04a6c30a9, 0xa351caa9c0dd28c2190c1e52aaa54a94c444a42c07a5f033fd62101b3f1560328441864511200aa009fa0e3b40a753e8543a21545c1b4e02536a84c85cc4956a910c2009fa0e3b40, 0x4b1c5d0c3081362661001567e094d86146a90ca0ea352a753e3b1e8fc8a4926938204a8841238c4e21e97d83289483654e89584258fc96834013f04a6d071da053a9f42a18228945, 0x4fd36838e851a4da030b9623811b0c9e4d8e0b48eac118027e838ed3a9e8f22369b9013e1e4000d2acfc129b0c28d34a90caa9071da753c10602b465f00b30a3db8f30a1840095, 0x22035324847b54c423004fc129b06aa02e55512650751a90212a822c084e6253fba186102593e34cc4b0b8c0166f88c013f04a6d06080c8601a613ca55049611b71a6e8171c2020d, 0x621e400e116adce00097cc0c40006cc4c20006cc8c00006a3caa0075314904b000349048000348c23004767c7d068027e8304a6c1aa811a12d8dc768421768048027e83a753e3a23, 0x6cced1e684933928311b07918e605aa15218588025c899ea48000d21a3c01339a4d91c0011c85387f5b8905a1a74a04002324156ab3330184c49c38484fe8000034f27f0016c7251, 0x28a501718690c43ce6400017ebe14b48000d1c8e400b504cb8c461304cd1e6867250060b7e46062bf5f0a59800972a152890c0d918b50008c968197188c260999a566d547200ff39, 0x252ac807144d0a859032070300144d01d6a39861030012162cc6ab6c000d22330000d1d2c400471ca3da839000348e4700024464b402065c623098266696aacd62b566421b239, 0x81800128081c844a7f922dc482d0d3a5000006c8e4800231724600400265c623098266396dc0d7ebe448dc568c9105e06000696a440004c0ca46984354501e18b9a0600291a56708, 0x1cba19c1005b9a3e0004a024103a80223d225a8ad14be1b0a1181851ae1b6f67c398e4107447800b85c819700004c820750072a114a20ba3148208f002071e818001b1f8f0001b1e, 0xe2fd7c37690002e1954064011e25825012081d4010b58f88470a27c2303c710b861a4e861aaa321005c4dfc4d2680012809040d6b1e25d40108a5f0d83c8c7cbe02e185c1c95455, 0xd3a64c004d94dc4e333498006732b8a3e0006d063c00909fe48b7120b434e98980148806940e409b29b89c6667f001f2f839200000940542410326c8832a4693e5f0722680118a4, 0x934007857333b1c6e42f4000113a04796669662209a99710d5fa15383dcbc1a60ab8783c003dd90477b8009acc34bb83468574008f00003b9f47277001fc7125c9a425c3fadc482d, 0x601022fc1f8013e9d3319dc83c003f89b13a026e3d1f59a21986962c01263b4cb886afd0a9c1ee682a410783b0047ccc3f71b9076c93b97818f04895076007f44d371f59d023c4d, 0x4148a811e6620d7ad4168ec004d7f0ed066291184c1331cb6e10ae67b218a5134054b9173b831122765b349e150035166e41f8d5fad70a9987cd8611d0ad027a83026a90a801503c, 0x478ed84ac0f8ddf4ad2c139c4c92f8ec0040283895ac72f8f444c17d1c476000a86645408f20890888fa0c768f622502cb6600dd58b420058004d16891c11c8b85816a90b0002a19, 0x2815168ad1b8f400cc2a9223e4d168921b1c8a23cf6cb8ab808077710f4a8c11680034685e8ec00150ca0a45408f330aa4841a209a161d8b61ae94789129172f02d30160033180bd, 0x1d8001b421680206159048502250b0002b2e9fd422615001342a1991221054041c78aacc0b0eea35216a4180bd478f4bee24c10016cb0a8007ae2202b19237272b47a001eb258240, 0x1f8002d3fa04782a3ba8d484a55174599c471f00150a90c0f400169fd023c2da18545c4d0da728a251dc5e8e771e97daacc7b9a0343e1d801645e8241cec3e004fd31481e8001b46, 0x1e8f8483f2012184e776288d8187e258224a8e05800150b4fc7751a9094963e121007efe1e8ba024d109b979020192000fe0caa830a24688480007f0f43351a909016aa0c2891a21, 0x582a4d6139df01e5f0e064348e11d5a4f2833c7e000b4b82a8a510847c000b4b85c8c0aad572028743cea3b000582a381b2f85c000a9345c169fd023c3ba8bfaa4191292cab01, 0x70b51c05c2c00ccb016b1b802000a85842be0f1ce5cfe5aa0c9a4f61829d6c1730c4611c00bf4dd016a97002000680402000b4b9fc184586506151f8857c365c0e5b6ac56a589e3f, 0xc8f83001550040016973f82ab526861160173be0281e38ba17c0a190d238117e008d8d380b54c801000fc2d2e7f06032155aa0c9a215f0d83cb81cb6d2c016589dd6e62d8c42030, 0x178dd7e1e0046a367b0b0023a7d0a8002a169720d6a2e4606476396da5d2a01291a5aa275f07862e61402d9c010005a5c2e46065063b6da540269293542a4d108d1ce270005a5cfe, 0xb73b6a36f859e6e0ddb4dc6e573ba5d44e3c4385c34a0539485000740462ad47002c077657daaee53b5de2f227005795015aa058207a0f486a7513c8f022e1231703c0054041188a, 0x148a400a944a84308c520705600af05412085407a24ff744e0512f9822a633247288da72148811828000242e022d0ac42ea778d052bf850c45200040243d12af2a02b6caa212c153, 0x6ac40684c21af958c60e85c0009aa396bd51a98a010205f0a5fee8369c960f95195c381843070015e0b0405e8c14800135472d7aa35314858208c5208040000a821fee836880e48c, 0xb00a1c2d508910d2a0628383a000b8a2bc15048225f3098cc91d38894e82d3c490a45ea9460603800145782a09aa022a2e5a98ac38f37c3482e180a16946ff741bcd47187a547444, 0x4000135e0a85c392191a12c0282d2cc1c4434b141c0004d782a170e4864684b05b2dd6fb85c6e573ba3b616dd3c822d3750e848f4a0138200009af0542e1c90c8d096c76c2dba79, 0x7f34dfe67331084ce4461feda1d000387a14053fc38000083a80d0a18b42e000083ad81500006bc0e00005080900004100800026bc84b605c392176c2dba0807094375762ba8fc49, 0xe8c5c435118740001070242afe0b1e84e2f4621ac16d03c05aa5c8f89c00095f2bec00780b54be2700330d2074a81c000800bf561025d0703a163e1ec5e8633999be20000041c15, 0xab924441d000898222003f1d47a6288926e82832556781546594862d905c822002bca686698e17475882ecd0227d088000e7f491371f118001c017f0804ed37fc24ee5d03abda301, 0x3810010cd102f221ec5df87f9204022e469c25c30c330c51e685a2f98824100001c011e870151a7f8403800040041c09103fa881d8bbf2708e118d42e603098ac01b1281dd4c5, 0x4f058cd096b81c0600008242a0e7f0647a185528c06206e859e50b69bd1da5938a0d3c9558888000e1e840230c100001c010e8647a1855071f8200828de8d340164e29a4f255621d, 0x204967012e01000080745e42be460983800048541c010e80c45440bb76351b0b42c26ff769897c8b461845826304611d38098001c080088a88170c8f4301c5545c067f92081b2d8, 0xbb4dff090e4e0467f02239c8a930198c661581880e35028960c04000041d440bce0467f02239c8603318568620d8941a04000041d440bce11c6030988342478834000d02010005a, 0x890100a00008bc2c0400038021d115102e03098100b215f2305e03000041c0909810f41d0188a88179c08cfe8e72354c061315800ecc34ac0ccd8479a19005000041c130e80c4544, 0x54120e00d102e0511ce11c6030989db0b6e810fe1312d5c2600720d56eb018199c0130000cf4d53b1d160ba0381008000705402fe4621ada6733108fee4038001c01908717c8c, 0x8102e088f34310080004854020ea205c06059c08cfe8e72180c26276c2dba04098706ab35d1d008000a8241c01a205e708e30184c4ed85b74fe1b12835d4c55a21c92663f380221c, 0x3fc9244e412872ae030003802024540d0aa2903d0aedc0180010010700c08fe0c8f430065500946fd8740974140502de904401c91ef661334a002000381003020647a18032a8050e, 0x7f5102edd8d46e163276afcc48c309811d388b8982d120180012150700404a845215db6d85b7406fe11d102e7f0f0f1c8113338004000a8241c0101229db0b6edb550190800e8817, 0x6231d438840100001070241004093fa88179c08cfe8e6ab84c01130a1cc41a125814cee3481400010705404fea205e44384621ada25119fe4aa072044ccde0200004090a8381001, 0x5800020e0480810fea205c0b3847180c262b008c0604540e06ec01a86848c48223c0c0004038040101811fd440bc462f214622466268901400080083804fea205c081202c5e42fb, 0x3000060e1e81400030706408000083812fea205c06045401670233fa38c061315800c07058d566b78435d981a47b20060000839fd440b816708e30184c4030206c4aeaabb14fc49, 0x503d5f5964b28d6458282800090401c04040181ac0256640468e77e8843eef5283dfee836840000b00ce01800040040c0501c5e240a0580008010348910dc8f81c00010280c2c10, 0x8aa830a2a2238361730188c20a000041d380820cc4b1309811c0a6ab326b37050001c010380808060181411380820cc46130239e880388d234e77e8c4921f36be94ad37f860a657, 0x73c0e40f46e368ae120001c04380800008020381802951083c36f47c1c41e000101c1c0a020312a21419897e617b181f08e078001608010140803008300e0e0525442e71a0ca371c, 0x2039060b000101c6204800080a5f81400090a8381007010041e0b020400b6076895990b80b7468e71084a880d0bac4fee4502d8cc116f01000090782c0407040180225b03320234, 0x1a00400080281c060405018020f8d3f4626d6ac2598010002c1eb1050001a01033d008000683806a20180008030c00c000407029160400024188e06800120b300240009059841200, 0x401068326e01000041a099a808000107b30020000829aa01000040407]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 946323 757664 autsM_0 autsA_1 autsB_5 specs_5 [] 9 9 511 63 296 47 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 757664 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_1 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 518944) = true := by decide
private def ptags_6 : List Nat := [0x526710005e4710005a4710005e2710, 0x5e8710005a8710005e671000566710, 0x526810005e4810005a4810005e2810, 0x5e8810005a8810005e681000566810, 0x5e4910005a4910005e2910005aa810, 0x5e8910005a8910005e691000566910, 0x5ab410005e931000569310005aa910, 0x526618005e4618005a4618005e2618, 0x5e8618005a8618005e661800566618, 0x5e4818005a4818005e2818005aa618, 0x568818005e68180056681800526818, 0x5a4918005e2918005e8818005a8818, 0x5e69180056691800526918005e4918, 0x5aa918005e8918005a891800568918, 0x5e2520005ab418005e931800569318, 0x56652000526520005e4520005a4520, 0x5aa520005e8520005a8520005e6520, 0x568720005e4720005a4720005e2720, 0x5e2920005aa720005e8720005a8720, 0x56692000526920005e4920005a4920, 0x5e9320005e892000568920005e6920, 0x566628005e4628005a4628005e2628, 0x5aa628005e8628005a8628005e6628, 0x526828005e4828005a4828005e2828, 0x5a882800568828005e682800566828, 0x5e932800569328005aa828005e8828, 0x5e4730005a4730005e2730005ab428, 0x5a873000568730005e673000526730, 0x569338005ab430005e9330005e8730, 0x5e934000569340005ab438005e9338, 0x8906201005ab448005e934800569348, 0xb1062010a1062010990620109106201, 0xa14620109946201089462010b906201, 0xa44620109c462010b9462010b146201, 0xbd862010bd462010b4462010ac46201, 0xa188201099882010918820108988201, 0xbd4820109c882010b9882010b188201, 0xac4a2010a44a20109c4a2010bd88201, 0x9c4c2010bd8a2010bd4a2010b44a201, 0xbd4c2010b44c2010ac4c2010a44c201, 0xaca22010a4a220109ca22010bd8c201, 0xbd483010a48830109c883010b4e2201, 0xa1ca301099ca301091ca3010bd88301, 0xbd8a3010bd4a30109c8a3010b9ca301, 0x9c8e3010ac4e3010a44e30109c4e301, 0xbd8e3010b4ce3010ac8e3010a48e301, 0xb4e23010aca23010a4a230109ca2301, 0xaa0c4010a20c40109a0c4010920c401, 0x9c504010bd8c4010a48c4010ba0c401, 0xb4d04010ac904010a49040109c90401, 0xa4a240109ca24010bd904010bd50401, 0xa24e50109a4e5010924e50108a4e501, 0xa48e50109c8e5010ba4e5010b24e501, 0xbd8e5010bd4e5010b4ce5010ac8e501, 0xb4525010ac525010a45250109c52501, 0x9ca25010bd925010bd525010b4d2501, 0x8a506010b4e25010aca25010a4a2501, 0xaa506010a25060109a5060109250601, 0xa49060109c906010ba506010b250601, 0xa45260109c526010bd506010b4d0601, 0xbd926010a49260109c926010b452601, 0x92507010b4e26010a4a260109ca2601, 0xba507010b2507010a25070109a50701, 0xb4d07010ac907010a49070109c90701, 0xa49270109c927010bd907010bd50701, 0x9ca27010bd927010bd527010b4d2701, 0x9c928010b4e27010aca27010a4a2701, 0xbd528010b4d28010ac928010a492801, 0xaca28010a4a280109ca28010bd92801, 0xb4e29010aca29010a4a290109ca2901, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0xa400000094000000840000006c, 0xe4000000cc000000c4000000bc, 0x13c0000012400000114000000f4, 0x18400000174000001640000014c, 0x33400000224000001a40000019c, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x61c00000604000005fc000005ec, 0x69c00000684000006740000062c, 0x78400000774000006c4000006bc, 0x894000007bc000007ac00000794, 0x8dc000008c4000008a40000089c, 0x994000009140000090c000008ec, 0xabc00000ab4000009ac000009a4, 0xcd400000bcc00000bc400000bb4, 0xd0c00000cfc00000ce400000cdc, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xe9400000e8c00000e6c00000e64, 0xefc00000ef4]
private def c_6_0 : List Nat := [0x5128c377400425f308142a9685f1a0e9a4b55d09a3351ae916a06a4902c10a3850021109852195b748480016010728ae8002f989a70a000a056b4848021109851d210008ccd0f973, 0x6b001fa787f44df10abb0ad0c813134dac3e5eb18ae56252857013181f494005a2dc61760003812a55104e140084c2816864097da66820b84ba3c62310000bba5d4160004d76ea00, 0x7f0cc646673bfcde20603a11e5010001bcaf198cc000907188ba967d801f70084be1ac2b5a2dc60d6003ee01097c1e2270a8421902622eb4dad35410fa32bd2295cacb8508c0267d, 0x3134c120089a19025d1f4d57ac64115cac438cbd0f44c6d080004a82b45fa787f44df0d607025f6a25685010203fa10d233559f87e09002b6102055adcfc871dc655e45202a04000, 0x4e940004a15899572a43988c20d4d12800863117557354b0a81a8b2500210f87e9e226fe048ac4cab5a4a90e7c310c41cd222a4840717602400814907c400025415a2fd3c0250c20, 0x18a195a01ba05054005a2d8542a003f1d46a38d2d1abf4e914920704254940084311f0fd049e226fe3b3fc940ebac29f6a55101c28df69141e86669b54c209001c0acec33000d471, 0x250c568341d415751917d96cd68b4daad76c3323d1e0047a551e0051a91441a4a80154f809db9376fb82f4aca14f8751e00ba050cc00432b403740a12800fe7ebe013083b3fc942a, 0x751398c432a14d963c263694400153f9f0095115da66870954788d51001d8bd38939f8a2003fa2609840a91efc751a8e2f6a5a35ce9d228210220552d044f72b345361715001f108, 0x40a8c00fe7c02610a318bf1d46a3887deca30025454fe89be01308552d074ba8ca8c682f67d98d168b4daad76cb75bee0bd6315d243c29b6946007e3a8d4712bbd94600153e012a2, 0x7c4580005b07d7e005a2e874b6003d9ea7252000d4ad6907462b95d0e94600954d696550e9a95aa20002454a29a4d6963c2ab0454007f3e013084aa8982a30a3f0a0085100144a3, 0x8428854fd7c025468d5fc6a371c68831809c250c444b45f8013a9739181eee32d34401087c28d48a2153f412bf43129809d441c852c45a2fc00f74e07836bc440a588004a8314a13, 0x46a90785769b84d0bf0028a94553551904fca3c649948a4b1000f804c2182a25fb00aa6a413f03a6640b00000960afe10a27e8a8ef1446d31485769aa8d05910385894fa6d398000, 0x14aacd041659f8983c065952e2a00121586021b30fe4c1e032ca9624000ec48661fc8a4c0640acaa50792000095fba9fa2a3bbfe28f8841291e313b2d16a29478018009842897ec4, 0x479397ebf0018082cb3f130780cb2a5d7e0004c20f4482523c9c516593079656d1a12ce334b6d3015240018281515d0288f000c468b42400013087c3f454777fb017eea2731d1e48, 0x4c21804a479dc52003bb3cf4516593079656d258860c3f9dc0077301055884658308a4c49c06ca7652c081477002fc52311a2d8facf17982cb184204c18a560000130855ad0624a, 0x778a40165331388aa729b9d189b2f408e04948a3000681e36918002523cd04e20b2c983cb2c61b4953304ca68c180d94e770002610bf14939828f110c468b617875de29002fc522a, 0x56a741059000a6067a8245854091a0bd56b495208f8875e09c981660881e6a4389c8ab02381d9db016b984900015026104867be4527718aa968b61d4645eb5b2c612a1346304441d, 0x505e224800288a00804002e62a04c2052486740cf51682130ee290030502a2ba0594a0a2ca58c29c521c8ae9d56820ee0051294b26a30ab6046803a5cb200351555a6100270b272, 0x880357c4f7d340b6636f13c01734e93cfe3211aad791a8dc712e6833b789e000504e2248005ce100914bf1d44540820d4a4510a99c57821213a727b959beb01b0796a360025436a5, 0x67be53c0d7418c967b1b002e609150a610ea512546c487e1a93e4540a94369d39a78104f7c83592e86798ca47f11a15524488c14965e6a92c00fa68180c60075274e49c7b9cd3c15, 0x1237d369d0985e080900420122a14bf1d46a512912a360faa968571d0896a9c7b9c4a0082b37d360a0b81dcf000602001738402452ea51255f845350a902081b1214a9f0da749e73, 0x25802e6083ac208a2a7f0985d2a5aa202092101a94848000a454261b4cc52001317504360044a267815000505f550a4017304421f8ea35114eaa2372912a9c7b8190220552d4ae56, 0x14b488a48058a124aa171a8dcdf523dcac290002411085113da46a3a9b85ca44e3dc3e06552d4ac244da742e2e00022106a3aa91f41f172d45c008428896a40f95d544f00074aa82, 0x349921ee919969067e480fc6600048a4902a7c0205c5d432b6eb74031d54afe6a04cf0106f9a4c90f748ccb4833f2407e50005cc1681430f0be2e24001c0e17119c5c00b98241108, 0x7a0c800a12b2645a00b99401229243e01108432b6eb7403114eaa57f04cf0106f8cd58d01a8b0883f54a0c5a32878b00040222a5902d1f801502c1db1d523d16001bcaf1a8d400df, 0x9a8c92e65343f92ce33a1d4d3067fa602a0d731b5d8e72b958f6f4048001229240a8585d9aa54a0f8040c9fc75022942607838c80048151766a953c041023e5eb14ae4116b8c2656, 0x47938983c5ed966c2e2b99a70159cce85800b982610487c0a8945d9acd85c669c206724e262f674570a8a4014b4aa366d389ccf27b3fa00b426dc789582a0004024524815140585d, 0x40a3e7b3ea0d0866970c06e08a54b028b22c0015cd05b71b08bc42650cc01739ac226d389ca55040960932cd719d5a2e550b4d4ad553b5d52d955b6d58cc15ab8c801731482610f8, 0x121c96af73a958e0d803002e608840a45886568048a06609a8dc9c00802e62904c2058ce1723c782c005cc5308160f182612ba905800b98b05209844d66c959c4e4645752312753b, 0x3076104f51a881208442e83ef33d061e42243868089a5619cd29b6e85c5200842880209042903e064e8a56aba020bd4af03d05e30060000412371d3c1722f1480002a40faa89e08, 0x5346ae4518dc62391d09c7d36a19095a45269249458008b454f429000041208842889e0651874522439221741f791e86904438100c00008183b0827a8c12291b8e9e6b90f8a40001, 0x5d2e4742c000180209130bec35db0020017303004120884304644c228f2ca95148c4cc2c1d0d16b183a04daea54d9a4088403002e60900819824c148c55565331392b71190f210b9, 0x65495018180e06005cc8a92101a94807005ce548295cb25b2e9781874b2441d616073b295149f598693c250300254bc43ac4eab21da25660503000120103020582818be00200, 0x249095822000d044f210002e625144a8624c7288052870b03a180e000ac690c14802e601950a05436414ae592d9725664096900c0f2f984c44a00188a41200034a9a4fc1b0a05408, 0x18122f04002e72a040c4124c073043e20438182c1b79220e437798180173008201c092630654820fa90aa31728192abc4389e04ca0126c4424440693494220180001233cd8437, 0x4a8f82c8183bec04eb529c836ec4b9943e00098c09a800b000024735206b003ba0380173030210286038f2b1379b020000101dd6e80800018100914098540600005f8ea360754809, 0x2001f4d03288001354ba40861f000040c485e8588e8101dd6e816000043e06242f5ca2a569766a2e4a8f82c8183bd004a54c86d2e652d3b02c000081890bd728a9480e569766a2e, 0x2bcd52a81168f805075c078081f4b99486c6020000248152b4bb354a80971070e05d16a0100e0df060f8000248151766a95010b9023e0f85c40e73c03e001c62bb4088b501044283, 0x4b84036a50141c2e13868100006042b4902a023ec2c5d1715e6a95329a12ce32b1a5e898088647a42630440080488783200008082619834380a11800440001030215a16240a8ba2e, 0x7b9c1c00b9cd6975d1e154bac10400002040380ee9650901c01730201902860393078cd03802e60103011f8ea362901c6a475626e039b218aa04000040c48150215a5d9aa540811, 0x88000c48150380ead0425408147dc30f50d328412e0f000180ead07120ba2a07002e6010301d5a3c408218255520393e1e35ae01c0000a900c07568212a0401409701e7b9c93a18, 0x568201d369b8b8081247b05ca5709002e60e0301d5a089b4de713917010983e08ce97a660a95c2400b98380c07568226d379c4e45c042403d024c1f04674bd0a95c1e008b45e2a79, 0x174de35388dce41e4c1f5c67523b947a4520908100012078385c0603ab58216340cdc65e1eb281e00b983d8206408480ead0403a6d374a8112e180db414a96051642c00b983c0c07, 0x100e0b04120583625d46a00e00305240b05802e6084a8f26c82174dcbf3822ce5f84cb8846757233542a553aa556ad572b8540e00022e976b91c8180173030100ead0403a6c82, 0x7e0a9f6eb393b0ca104b82800060401c1c0b09074aa8117028d033719787aca03802e6014a80df9369ba5c301b682952c0a2c828000f52470ae2e090001f730346c1e00035ce340f, 0x172481095a1d1016660925cca68718f586562d3b01600008212a0a4900d82100da94040e838480007042542e138683800e5a282c0006b981c10120e9566c2e9b95cd4bd728f90266, 0x7db8c5a56073d01c00035cc114a0501d2ac1490a8bb36a30ba6f479c52273499dcf67d41058592e1009050310d058000ebd05304545d17194d0c671908acc30b000020a6081c545d, 0xb981802040582079369b9169546a3d22924c7e01c5426170f97a0a4a838f010628b4a8020e29d708b1d8080006b981c16081e4da6e45a551a8f48a4931f82a170f97a0a631518a62, 0x910b80e1c5e87a501f9383800049287c000492078000194870000f8f06c0006ad0640006af838000f8e02c0006b981c114a058f26d46174de8e3e22d22924c7e0092e6521b180400, 0x58b81c3e490201e97038400e000425414074904828188681c000f014705c0a04194d096719a5301a4e9683616618f41e000780a382e038f886c60d8001002075781619ac86e4121, 0x52901ed203b68f5180ba6d3e5605000026c0780102920503800060e8280003ba562eaa260820000201ab5a414038440600030bc0e000080c060005008162e070f80ec1010001402, 0x7002e64505002e7380400010070380004814903816a41703da407053c0e4f72b041b00700004d61000008108149039480f6901c160a3d36630673db6c1400014d45c974a80d0292, 0x7046744e07bc06e5309020000203cd43359053481c114a80e6c089cce9c95007d4ea810ab55c2a4e43090e4127795068140780008a60a00008a7090000d55080000d5207802e64c, 0x9a8536a50830920e72b06818174d281cc580600008ae0b8000c260b0000d610a8000407075942266431386e53090400006ae03c00080582c000203cd433364ad6406080521a72d2, 0x39a11401a068001607010401d65089990c15b00581f5b519392a121d050a31809a9536a10608cb47368281dc7006addcc6d06000160701038236507d6d46664a9390c121d050a318, 0x501700a0003808200d7383aca11332550c4e0615028348c04d36a51d03eb60a0d210d2642135d90053033c0a000581c040e08d941f5b519992a8627030a8141a46026a14da94745a, 0x40a02010000c090100002024300400010180400010200400043e810000c0380402000091c020002809a40c0002c0e0207594220f4a938cd5b4328c18540a0d230134da840a9a, 0x806010b004000302d8006000200c0c030001ac4060000c160701802e763038000608b200c000402d98080001d600a000181008000359c08000601c1403]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 480904 518944 autsM_0 autsA_0 autsB_6 specs_6 [] 9 9 511 63 273 39 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 518944 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_0 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 1691424) = true := by decide
private def ptags_7 : List Nat := [0x5e4710005a4710005a27101001b38b, 0x5aa710005687100056671000526710, 0x526810005e4810005a4810005ea710, 0x5ea810005aa8100056881000566810, 0x56691000526910005e4910005a4910, 0x5ed210005ea910005aa91000568910, 0x5a4618005e2618005a261800569310, 0x5aa6180056861800566618005e4618, 0x5a4818005e2818005a2818005ea618, 0x5aa8180056881800526818005e4818, 0x5a4918005e2918005a2918005ea818, 0x5689180056691800526918005e4918, 0x5ed218005ed118005ea918005aa918, 0x5a4520005e2520005a252000569318, 0x5685200056652000526520005e4520, 0x5e2720005a2720005ea520005aa520, 0x56872000566720005e4720005a4720, 0x5a4920005e2920005a2920005aa720, 0x5689200056692000526920005e4920, 0x569320005ed120005ea920005aa920, 0x5e4628005a4628005e2628005a2628, 0x5ea628005686280056662800526628, 0x5e4828005a4828005e2828005a2828, 0x5aa828005688280056682800526828, 0x569328005ed228005ed128005ea828, 0x5e4730005a4730005e2730005a2730, 0x5ea730005aa7300056873000566730, 0x5ed53000569330005ed230005ed130, 0x5ed53800569338005ed238005ed138, 0x5ed54000569340005ed240005ed140, 0x5ed54800569348005ed248005ed148, 0xb9062010b1062010a90620108906201, 0xb9462010b1462010a94620108946201, 0xb5062010b4c62010ac4620109c46201, 0xb9882010b1882010a9882010bd06201, 0xbd082010b5082010bcc82010b4c8201, 0xb4ca2010ac4a2010a44a20109c4a201, 0x9c4c2010bd0a2010b50a2010bcca201, 0x9ca22010b4cc2010ac4c2010a44c201, 0xa48830109c883010aca22010a4a2201, 0xb5083010bcc83010b4c83010ac88301, 0xb1ca3010a9ca301091ca3010bd08301, 0xbd0a3010b50a3010b4ca3010b9ca301, 0xa48e30109c8e3010ac4e3010a44e301, 0xa4a230109ca23010b4ce3010ac8e301, 0xb20c4010aa0c4010920c4010aca2301, 0xbd0c4010b50c4010b4cc4010ba0c401, 0xb4d04010ac904010a49040109c90401, 0x8a4e5010bd104010b5104010bcd0401, 0xbcce5010ba4e5010b24e5010aa4e501, 0xa45250109c525010bd0e5010b50e501, 0xac925010a49250109c925010ac52501, 0x8a506010aca25010a4a250109ca2501, 0xba506010b2506010aa5060109250601, 0x9c526010bd106010b5106010bcd0601, 0xbcd26010b4d26010ac526010a452601, 0xa4a260109ca26010bd126010b512601, 0xa2507010925070108a507010aca2601, 0x9c907010ba507010b2507010aa50701, 0xbcd07010b4d07010ac907010a490701, 0xbcd27010b4d27010ac527010bd10701, 0xaca27010a4a270109ca27010b512701, 0xb5128010ac928010a49280109c92801, 0xaca28010a4a280109ca28010bd12801, 0x40aca29010a4a290109ca2901, 0x4400000034000000240000000c, 0x94000000840000006c0000005c, 0xe4000000cc000000bc000000a4, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x55400000334000001a400000194, 0x594000005740000056c00000564, 0x5dc000005bc000005ac0000059c, 0x89400000774000005fc000005ec, 0x8c4000008b4000008a40000089c, 0x91c0000090c000008ec000008dc, 0xabc00000ab4000009940000092c, 0xbec00000bd400000bc400000bb4, 0xc2c00000c1c00000c1400000c04, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xe8c00000e7c00000e6c00000e5c, 0xe94]
private def c_7_0 : List Nat := [0x5849aa7a001e4f47c819e400e372394de9e00009389d002713a9e0ca70007d8e4c804361fc1004009ac9e380282144b2b8010028512632a05504004ca4e650122c04008246cfa7d, 0x9b47673389b9e8007d2d8d9a25b00345a4d332344007d892cd02241b20c48004f06dc6b35a00166b45a8d566003ea783712409e4dad73e0d1aa0a3fa0c6ce3000485a803e001728c, 0x1f9198ce300278f4d269800fad240230371289c5166818a8962ceb8b999a40005ae5d604332d1a4007b3ddf0735a000fa9e3c9e8dab46ba0024186aa2c485b6320c7e228f4ca74e6, 0x23349a928720b1663395089012b05b4572eb3415090de669b1d2b1731b9ec0072ab0ae5f6d398001f13b69ca003e919c82c240c49aa1240020701811edc8003e93da69c8e4ca8436, 0x1274faf61fad006837199e3d1d99c1669062341dae9c4e000fa4f3b091721b11149013554a7008665a270007d0220118684f19a2e1b9920627148b455ee003e8093ae327b195079, 0x11f53a241b344711d8f13cb6e329b5cf2d223351030583422130a85c30c6c71992100cd6f02c7ab9509b1cce94e000fa9d7193dec3f5a3dc066741a7166241a35d007905bac4800, 0x135dc81143a6c32937c2b1605702b69de0c028003e306ebe00002442643e9b0021d361e43800047d1b344711d8f35c8cd440c160d0884c2a170c319e58ecd6f0f4d8a174b99ec00, 0x50add0e88138c1fa9b001f53a024e0906cd11c4763c4f2db8ca6d73cb488cd440c160d0884c2a170c72044c6c77b8fd000b5cbd89aa102add34874409c60fd028002a0e7ea1c009d, 0x1ba104ab382c18b6004e815708b0509000023ea749ee3120d8b6d140c74c6531c4163cd7831e48cd263b5211097bc2a170c4e01446b94d884d8b102800fa9d01119c8113cb79344d, 0x1bb4538004e808fa9c121b5b0d212acc47369ecde7d389fd01c73c204ed8f392e345c6003e80a3d418eb8c009d010913d2837360165b68a04b9294208d38004e9f53c243702d1907, 0x37094009d011f538793b3a8162423d0da4e3328de8884598944a00011f53a9c3c8900a818e86a3c7f32829d4e300274040b2db51a2811197108d200274fa244e1b5a4d805b8d085c, 0x7c4edb69800047d4eb4a502438270b6b9238dda8e49584a5484598b4b6004ea70f22402b8ca2c6329ad6876100695cd2001fd50033b0013a251234d726e128013a2405895a68c, 0x63e1a6e906000047d8ec7a508194c160d0884c2a170c502ad13013d8303c9f550e8180001365300c06001f8db3d9bdb87b00335d2572fb6e020001204463266ba5a6ab2b97db6f6, 0x3c891c6511bb19086516d11660b00274487002ae5180b02800047d4e96e3b1e694a1032982c1a11098542c489e4e1e5a2536319cd6700291dc81224c3162203f829ec842e0300a00, 0x721240a791202d3c9a6a3789cb7062106ed140b10a70583422130a85c31421e050890605000791215073f03c001809df81e001f538252711dc849168c9420c00008fa9c1291dc943, 0x5ea7c4c2000009a29e2a031bc9a0c8552a9870b30aa19001b8da9e0600140b02202c009d3e8142479192009e49272fc3c22079fc14003ea75382523b900a1202800047d4ea704a47, 0x1203d6e4c12828003c2829d828e22019d0c82e894008b418e048003ea74040559ca252e44d378141282c1a0f1d8f422130a85b44f29e86a861c4e87a3221115882c329022130a0e8, 0x6e32cac24000099a931008000020c9bdba990a88000026e2602819001f53a0259c160d0768c763d1f9048a472492b902528949e53c9a6f028404993231006806150322319b5d2490, 0x82ca60d0768c763c0a238ad001273bdd525431ae58c751f99d700a001f567058341c141305000402409b7598570980004251304d301300008de564ca4426260000924992b8940020, 0x142fc4cdf37b84604c52898002f25a8c4c003ec160c25000153a023e91c147c73bdcf3284f345031d948ae3ca92a18d72c63a8fcceb8120000a753c4004000010153a7d3cca13cb3, 0x4e9f4044705090c47c739e58c03418d1008b208fdaf0712bdd3cb92a09934176b34050ae19a500c0d7805c002b321799e966083894c3198000ace7c978560002a00f2d72c3402e82, 0x8005c00054e9f405284f02a63300bb91a87c090b5083740cbe552e964b414003ea740a0a3ca788e7c7385c18675cba84017000153a7d23828f8e77b9e53cd7102e42e1d5485c0005, 0x7a0cc009d08a0c62b1508991a4b21bd062000a019e826000153a7d01351c80a9427a62179831c6e8197caa5d2c96890007d279023d328e8dd6842021c96c84340d1b07f08ba8ea78, 0x293c15284f50dc8d4122ce554412cac81086884d8eeb8498c729a6f080470a85c361d0f8844462ea130cc2024003ac40ea1987962a1040991a4b21bd04c0002bb96e08132349643, 0x4f2684c408f2d23a04391a20e376c0950820598d1d47f0b09800023e815344f054a13cc7758dc40d140c74c63994894471e84426150b864361d0f88445ce3175098661013000fa02, 0x758dc40d140c7570631cca44a238f422130a85c321b0e87c4222e718ba8d6b1770403c16000093a7d278293c408f2d23a04391a20e376c0950820598d1d47f0b05800024e9f49e0a, 0x3e8080a4f052784c160f1023cb48e8108468838ddb025422cd0c3414afc62e237b805e4b5105800302629062003e8080ac7758dda2931c8f8c2bf0f000047d028989e0a942782cc7, 0x7d810e468423606829101d95cb829b405626032550a641725d5a07030000c0d77818000567be8be26001f4049d02858149e0f1023cb48e810d1071bb604a8459a182e297d878009d, 0x87c4222176b3b8d6c6540a80c00028802061628342e895089c6aed579cc2e000285ceec2769102e0002b01d8430b8000a0e03bb41a003e8153a020f0589e0a4f2cd0237639002eb4, 0x3e88168064f2cd4c2511c1d00130c05c7e467507800b83f94cd62a6305c00d8759b02c00011f40a0a942789e240b0780d2912c1e10d18ec263d0a2042d8eeb318e4402386435710e, 0x15fcff3b890000501274fa0605279acfb803a42c200f3dd8e5a68a063a132a47918180b8fc8cea0f0013ab403278401e122e0181c461fc301e001f47eea230b026a81b090009d, 0x6f04c56004e808fa24030804c818e8a4471e401c43010752682646151fc5200010298eeb308193cd149950208c148000a9d3e8800c0a839684ac759bddceb438ba8222c3faa06c26, 0x122041ab8458881ea8499801a003e8080a2b4f0283c2975b60d0b4122044b0884c2a16d1388188cea63088c03862a4e180d0483d208817bf5da7379ac85c0d0009ceea1609405e00, 0x688e1022584426150b86119361315800fa02243a98c221b2043c0002a74fa06052783c296c3ac186873ad0e20d83895661d40061163654318580d00008141e14bad3cd8342d0e20c, 0x12c22130a85c30e2a806819d46049a1d102e58a84120e07000fa0546031ae0f458fc5ebe480381c0022131ea2f000a41a0a138c1fa2e00008fa0a14bad3cd8342d0e20d120795036, 0x30293c18462003ab31288e0eeb8ebde3ce7771c422164d2dc5e900a81dea25001f4040d0527848296c3acd0b4388795036688e056ea071801e9307000049e050a5d6d8342d04881, 0x132d2214070000a7d012741a060503a002503a0c3c3f8f2d23af7133ac0e003ea740a02070340c0a1b3463a631c4798ebf38bdc9a3d7724c122f480540ef503800fa054e80a000d, 0x3000fa050101c1a0a4f4004a8b3f83038d8598804cd18ec781c2a7519ce2ee0ba68660d0001405000501c4a8b063604c0d09a696e0e260551e0e000081a134d0641cdd661541c00, 0x8fc82428168830366675aa48e543d034007d6c2e48e0c001f4040603c763d1f90485021a15089ae0a000160024038013a024f0280c07068a5b0eb063dd708b0786134800b0843ab1, 0x4eb9d680e232e028113f84400060d0b1661400018145209800fa0a1b83400023e8193a0568c763d1f90484140d100388cb83f99422a86a94c14000335dd4650700004063ea763b1e, 0xa0000c0a3e80a2f448b44e2b140c00022170c064220003829d6c72d064007d4e844f2476bba8f4670c0013a157b85c009d051f40c022790170b48b9462c768a86a27140a8000a7d, 0xf0000c074e9f4140208d0c300e0a2e0f219388d950480bb9235198c45a2a1aa2d1a8f48a4d2a96660aae4465a62ac5cc1c0000a27140d000040a030468618071e432717214428a8, 0x18147d03a7404050e05023430c038f2190bb9235198c45a2a1aa2d1a8f48a4d2a974ca69982ab911969cc7e0f3697877282f44200011f414145c0d823430c038f2193895cd4c9, 0x8d46631168a86a8b46a3d22934aa5d329ac54102c4eed5f110420003028fa074e8080a1408d0c300e3c8642ee48d46631168a86a8b46a3d22934aa5870428272ac0d4736d3b0ee1c, 0x2fbb19273120000c0a3e81d3a02028468618071e432177246a33188b4543545a351e9149a552e994d76af88824000180e9d3e82804050e22823430c03828b83c864e236541202ee4, 0xa69982ab911968388a1089162255f0f0a0ac518d438003e8280c02038468618071e432660aae635198c45a2a1a119684e5f5609400023e8280a145c0d823430c038f2190b9c44877, 0xbb9235198c45a2a1aa2d1a8f48a4d2a974ca6afc28b8388d9504874b58cc150f2f07844648780006051f40e9d0101423430c038f2190bb9235198c45a2a1aa2d1a8f48a4d2a974c, 0x3a74fa0a0101423430c03828b83c864e236541202ee48d46631168a86a8b46a3d22934aa5d329a660a871ace95f82c3c820f8d5789f2805c0006051f40e9d0101423430c038f219, 0x52740cb97b94832a93d0c8361d5a85c000e03828b2150003426110a00020b9088001c20080000411a18601c0e001f41406071e43215331c5728c0a2e06ca82405c2009748380006, 0x1186d661300018361b00274f82300018cc2100011681a0e0649c490f08000055f878007d20070000573868000574bb80817002740e0e0a9f41417278dcec22598d15284020100010, 0x6894f224359d04cba1d90d902600158d2c8130013a0301800fa4f1280026200bb582c120888d00b30d88c001563090009d0904800100b05800057d88000040d2d040110988432a9, 0x1405c0007070880e0002ad82c003e91c260008848361d59848009d3d048001709b5840163c848486b118941a4945a103c03040b416264107c6abb4f9401a00098802ed60b08c921e, 0xf22c10821007cee5f11328e60800041e022000f088ca100000c650f00005430d0001a193c8908a170e8685ab30d844920b138783e44058000abe0f80020f10f0013a153b074000e, 0x80020d3070001c0f058002a830400152190904dc82d5981c92253c8909c08793143c8b01ac4163c280613e35018002aab0c0001aa40f89c160006aa416193c8908a130d3903049, 0x1ad00600008704211018002801008001a19548484a13720b492b30b01c360304075420b530c9140e5806002c5399a80a063b804000576014000d0097c0c0100041b606000280c01, 0x30042c010000c0201000040404029a038077900400100601c000d00850e8080385d66021a0250802000090c020005550080000c0c01210180003008140c004ebdc0a00]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 480904 1691424 autsM_0 autsA_0 autsB_7 specs_7 [] 9 9 511 63 248 50 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1691424 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_0 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6],[5,1,2,3,6,0,4],[5,2,1,3,6,0,4]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 771504) = true := by decide
private def ptags_8 : List Nat := [0x5e47100056471000524710005e2710, 0x5aa710005e67100056671000526710, 0x56681000526810005e481000564810, 0x5e2910005a2910005aa810005e6810, 0x5e691000566910005e491000564910, 0x5a2618005eb310005eb210005aa910, 0x566618005e461800564618005e2618, 0x5e2818005a2818005aa618005e6618, 0x5aa818005e681800526818005e4818, 0x5e491800524918005e2918005a2918, 0x5aa918005e69180056691800526918, 0x5e2520005a2520005eb318005eb218, 0x5e652000566520005e452000564520, 0x5e4720005e2720005a2720005aa520, 0x5e2920005a2920005aa720005e6720, 0x5aa920005e692000566920005e4920, 0x5e2628005a2628005eb320005eb220, 0x526628005e46280056462800524628, 0x5a2828005aa628005e662800566628, 0x5e48280056482800524828005e2828, 0x5aa828005e68280056682800526828, 0x5e2730005a2730005eb328005eb228, 0x5aa73000566730005e473000564730, 0x5eb238005eb330005eb230005ea730, 0x5eb248005eb340005eb240005eb338, 0xb1062010a90620108906201005eb348, 0xb9462010b146201089462010b906201, 0x89882010ac4620109c4620109446201, 0xbd882010b9882010b1882010a988201, 0xbd8a2010ac4a20109c4a2010944a201, 0xbd0c2010ac4c20109c4c2010944c201, 0xb4c83010b4883010ad2220109ca2201, 0xb1ca3010a9ca301091ca3010bd88301, 0x9c4e3010944e3010bd8a3010b9ca301, 0x9ca23010bd8e3010b48e3010ac4e301, 0x920c4010bda83010b4e43010ad22301, 0xba0c4010b20c4010aa0c40109a0c401, 0xb4d04010b4904010bd8c4010b48c401, 0x924e50108a4e5010b4e44010bd90401, 0xba4e5010b24e5010aa4e50109a4e501, 0xac525010bd8e5010b4ce5010b48e501, 0xb4e45010ad2250109ca25010bd92501, 0x9a506010925060108a506010bda8501, 0xac506010ba506010b2506010aa50601, 0xbd906010bd106010b4d06010b490601, 0xbd926010ac5260109c5260109452601, 0xbda86010b4e46010ad2260109ca2601, 0xaa5070109a507010925070108a50701, 0xb4907010ac507010ba507010b250701, 0xac5270109c52701094527010bd90701, 0x9ca27010bd927010b4d27010b492701, 0xac528010bda87010b4e47010ad22701, 0xad2280109ca28010bd928010b4d2801, 0xb4e490109ca29010bda88010b4e4801, 0x240000000c000000040bda8901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0x13c000001240000011400000094, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x69c0000068400000674000005e4, 0x78400000774000006c4000006bc, 0x7cc000007bc000007ac00000794, 0x82c0000080c000007f4000007e4, 0x8a40000089c0000089400000834, 0x8c4000008bc000008b4000008ac, 0x904000008f4000008ec000008dc, 0xab400000994000009140000090c, 0xaec00000adc00000ac400000abc, 0xbd400000bcc00000bc400000bb4, 0xc2c00000c1c00000c0400000bec, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xf1c00000f0400000efc00000ef4, 0xf4400000f3c]
private def c_8_0 : List Nat := [0xe0a400e69d8dd30d11c8a5102900368cd3b00369b6dc9c3ca74169d0002c173e85800f33bbd096573dce801399d4e400f16e4e800f16dce400da78999e2006e90e70003118dab37, 0x478a4008f6d36db938793cc2cf43b8dc967b388606a8147801cd3b0b1a8de4c218bcf61e408dd10c32e180c2ce47800c46369a2000c19d39a7616351bc862f3d8791e8114834dc7a, 0x94c81113b0b47c613c91ca8af1e8e4f001219db9dd06f74baa747b0f17102c31b4f0005775ce8008f5c2bdb22965ce9cd3b0b1a8de43178c0f6810f0a400b857b650aa514a3c0029, 0xb4f4106c40a98ea561a04506806c0a82200459a46f3d00199e46a280c92ee50f9fe78002a9594c8f0013461216d198cc005c2bd1e294fcf052009e3c82c772a9594d3c001364322, 0x530d0a64a488a40047280c92029002bd7029349b0ccf279cede83708b2c2200333ca766a6db711e7753bcde8362bb7dc2e271b9278a61a14d22982407d74112e2782200344ede6f4, 0x79bf82c6a7a3fccd008111e0275003cde8f52c3d984857c3e9f67023940aa903b8c82c6923800eafd38000f65e2fae4cc00349b052c21511061033812800f279cede837150005266, 0x263a48ee7740a400da90c8a5323924aa56189289658b80c91e4d2d93ca08e0008a4454c2428a4520078844943042a946f1b96858cc4375cb15cea263a652bd95b9dd091003c494f2, 0x78c0e0f045d41a0a4a44a4584a026bf401038743d604a4422584915d000c06166244002e16a3094002f17d7229000449429819982c11003c42275149110aa52c0bc871b75a055cea, 0x7f0de070483c1a0a4a46999b24d5293200130ea30362113aac260081859727a8084d18d11184c00693986e020060ab9a53756b00b900003c46e6030b386c083a3fc00c250135fc00, 0xe8c5722311800365a4108c002e16a384200788a606660b045fa1358221a4c2070dce82f1b27c26007884452fd81c1ccc168241a0a4a7f3fd0613691314a552b2a026007884452fd, 0x1ba252223003c422130cb99ce6a74111d2a075161d613003c42303871982c2909bccd4f46dc3c40dc69309be1f7fb85c6e410a0d1ea52a2486a230db9572310ea990033098011c7f, 0x1188243229491d1123924a8432595cb04ef37a3d4aef67c3e9f67016b2c22004f8a8e6163b99c9635568c5343e19b28ec0716801e32696c9e5027003c42611731a8946f0b1cc60a0, 0x88ecd4250c8855e8805a8054734b058ae7733a10963156a687c334e9d80e13003c91e50539dc2c0b3991464900580016d459988c6d3058009cd3289d82e0b3e02c00f10884d5eb8, 0x79bd1eaf67bbe1f4fb38044766a129d502af15215168f280c8aea7482f08a13003c5e4f37a3d5ecf77c3e9f670088ecd425099d502af1502d0a0b003c5e4f37a3d5ecf77c3e9f670, 0x87bcde8f57b04440af61198522a0b3fc268f0b9d0f03b1abe524fa7e08ca8706a93c460079148187611801e215602dc1c3b4c85c00834f0b04213003c8d40b0986440af05801e2f2, 0x9dbcde8811ba2d0a563b854109e17001e2f2351b10a161509c4a3b408b400f1791aa1d0f824160d0879bd1eaf67cc25f50a7e42ce10c139e61a27003c8ee7b2309c00f1791a8170e, 0x3c422f2799a9e8db7ab71ec0b8737e1ee171b904675578b51e770b1a45c361dcf5f2a40fbe858409bbf106923814064c44816416007923cee16349aa78a6170d0a61f4c0b80068, 0x8e4b63b2c95ca45aaf0c9110c2e000809a8616801e20b6db71ba11178ee5f31984c86cfe421606e180fabce6bc26aa41a230008c8aa85092008b23e8341a0058aec14483ea880e23, 0x5404c000b118b92631191303e2026a18460078b6db8dd6f381c5205ec723f1e19001e2231724c16db6e37422af6106488588e4b63b2c12cad0d29260c400f105b6db8dd0c4e10857, 0x78a24b0371485c2e00788b8626f160915ac00f1752260308dd9c961b0b800163c0541cc048bfc620035a19082137854100e600b800f105bf8223026a50882933058d2fd7f84caa56, 0x60245fe330008c16117f04c5c339b8d0de163c05580917f84c00f12521858c056a44c0610f33926361a001e21305bf846e7743a5d411578c4cceb2c0cc0016361e0941748bfc6200, 0x5782c22302219954161d9d1320e19801e2131182c2233180d0e616379286a3e16079a0961d8b000f14220476365e8f80071568b080811a8008829580d0002308a805c3437858f015, 0x398dd2289198005829580c400f15002c262f11b9dd0e9750455e2c149982c6c252e86eff3a05c2e007596058007882c46e7743a5d411098b110af610cc62667596026007884c5888, 0x1788c2e301f0d1109920110cc17000581c7420001e22f39a582c43379ec941e408f800f10584c5e2373ba1d2ea08a802e88188cc2c6f250f86e961aa043c1700245863e003c4d84a, 0x238dd22cd44928d8163f198f6af0f02870cc1c815007a0e02800930b1ec3c7f4b868147905001e213058bc2e4c4990c46111f26452669bab42c153a11c00f1181353245003c41613, 0xb801e201734b8203c131a42000788dc260000844220032195ae11000047a0f003c4600b003c4023c05001e2110582a3721973f81e3b008dce801003c41623098bc2efe2624c8645, 0x49cde70439c8184629182b42c371c1d1b0151c80002651c00002641b80020160b000206618000203e11800140b078456eb560164b8c66704cb6850b9280c1c03000206f0e000207a, 0xe49832440f47c4523818e4480508c6234429283850568dc70156c0e4005e2faeca00008b4090001910d60061488c0c0078ba88e0078ba48a00083a07c000839c7a00080c86400, 0x3028220f1ca4c86b75a92d3c5c2cb158c131c80072994a130643d1f1148e0620070604a220b10a06000408040000e5324c190f47c4523a500c311a1c8a085569286e380e3602a06, 0x58e4223f2624e70439cadd6c4b4f170b6c76704cb28528928061c1f8002079288001411681447e00008fc720003028223926340a2060002c1432552f486133924d0a0e25070a200, 0x8387400061f92c98321e88c7c452394c8644162550a1b25071188d2007456d4560880c00008ac5600148c16040298007e934cce087379c88c5230568586e383a3602a4b00019340a, 0x408fc3cb01f800643d1f1148e220e12902241f92c601e4b08800103d92c00810308d2d3a0f27c6a3f00110588511800643d1f1148e060b100e8731a0c54608600dc70156c0880010, 0xb1d0e6290aab4804c001013337200006e380ab602a0078c147e0008410680078c186200030c87a3e2291c44934ca207e16398d062a39d2c05222000893288498c87a3e2291c384a, 0x11074623475bb1dcf0030787e8111a512c4d9d0610a9f0e0b86b370f000202e170004c4a0e0fc000113098001e4b1403c009d27d08250f0703c001a0fc981c1812c94960f2046800, 0x4315c42933383810c01080082424d08800109787400060e88862340a91c8a1e118b502940c854001f0c24c46001e8f83c000e8886234030782c403a1cc2a44162b580a3281702a00, 0x8812838163c0456e2919a8c10c0070e45698118301800081b846000843844000a82c1406108788a4775bb026ee42a8de04a9d12038724983842000a828221d1102c0c3211cc0d684, 0x7000206a0600020f3040002a0a058440c8509a459006000842a0a08adc53125508a200605aa4941c0b1e066a30420d800e9bb5818d75b03c9297541380c0003054160a890855422, 0x16048089c5f13c08000085028006c04858074eafca40700040fa2c000042412000dc70d815800100e07855ee2713800207711800142a08a15488f1080020f60a801e2f507801e2f4, 0x20980e117bbe664a4112dc25107e450282123458a31a8c81000108a88400103805000f17d04800109881c000606084d2810b08d1e8513894560456b00ba6030a599c5c020000e14, 0x16000081d243c04a0c0f0a08a9f2381dd6ed7789400f1178a000049801d82c90f895140112800022800801e33d12801e2360380014693989852500610cb89f030000c08060381e15, 0x20ad80ad03074902578164593003a7c502f13cd8065103000202f1780276f37a3d5ecf717aa85e00354c45f3317800d4f34db69eb347b4d5ee2f00010181e141153e4703baddaef, 0x898862f180d164a31a0300198872d869761a000100e5c07244a008428cc644d1a001e233198015e941e0cc00044f8a0468f42980c2ce1880008060b0749027780a0589f9801c4a00, 0x100c1a08b015a0267184b6cf0b8140400020183411602b4c059679440402003addaef12801e23b0d000082b56b000c16128fc62072e0e868912819c181e428cc8a4d23bac4511, 0x5692050840f860a0bc5a1344085549b00a05000401a05000100c1a243c0181e2291c4a02773b00400020183448780303c45238940e2808b015a29010142cff39a8c160200040fc05, 0x13add1e16149ccd82a1028d8a540280008060d0742248014e660051137620088a03c42158b3e632127e0501a518d00800a45b9181a0002018340517cd80a0002018341d014c00e11, 0x800206d04800040a03058d2730d804a2ab04804000401015bb3914070603f19a209b37430900c0002008100c0701c0a0a0d098d29f60858a823028000802040380e220643c22a4, 0x18000802028a1bb390f1148e0108aa9e0b716094520701a509b37518b8020002015bb390f1148e01553c04a071402c26a30180008056ece4500a0d27c0e060b1a4948900a1c1203, 0x22878651d0d098041f16a192844010000802008a15d370c2510c4401000211c0280008020380c502711868a8c101800080103a7c342701a50b0445180c00024227d104d9ba8c3e2e, 0x81c1413034d85e0600010500b518180002009ccd219018000416010000802050744e280580e600709a8c04000080814270587838452511d0aeb0980c00010200c1c05758208e28, 0x8000a040380c0003020a00400010040a58008000403009100c0003008e602000140c060001402eb028000a03238140005019140a00018300600018780a00018280d1d0280c0004, 0x60080806a3]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 946323 771504 autsM_0 autsA_1 autsB_8 specs_8 [] 9 9 511 63 278 45 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 771504 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_1 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[1,0,3,2,4,5,6]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 1031392) = true := by decide
private def ptags_9 : List Nat := [0x5e4710005a471000564710005e2710, 0x5e2810005e8710005a8710005a6710, 0x5a6810005e4810005a481000564810, 0x5e2910005e8810005a8810005e6810, 0x526910005e4910005a491000564910, 0x5a9310005eb210005a8910005a6910, 0x5e2618005a261800562618005e9310, 0x5e6618005a6618005e4618005a4618, 0x5a281800562818005e8618005a8618, 0x526818005a481800564818005e2818, 0x5a291800562918005ea818005a8818, 0x5a6918005e4918005a4918005e2918, 0x5e9318005a9318005eb118005a8918, 0x564520005e2520005a252000562520, 0x5e6520005a6520005e4520005a4520, 0x5a272000562720005e8520005a8520, 0x5e8720005a8720005a4720005e2720, 0x564920005e2920005a292000562920, 0x5e6920005a6920005e4920005a4920, 0x5a9320005eb120005e8920005a8920, 0x564628005a262800562628005e9320, 0x5a662800526628005e4628005a4628, 0x5e2828005a282800562828005a8628, 0x5a6828005e4828005a482800564828, 0x5a9328005eb228005a8828005e6828, 0x5e2730005a273000562730005e9328, 0x5e6730005a6730005e4730005a4730, 0x5a9330005eb230005ea730005a8730, 0x5e9338005a9338005eb138005e9330, 0x5e9340005a9340005eb240005eb140, 0x5e9348005a9348005eb248005eb148, 0xa906201099062010910620108906201, 0xa146201089462010b9062010b106201, 0x9c462010b9462010b1462010a946201, 0x89882010bd862010b5462010a446201, 0xb1882010a9882010998820109188201, 0x944a2010bd882010b5482010b988201, 0xb54a2010acca2010a44a20109c4a201, 0xb54c2010a44c20109c4c2010bd8a201, 0x9c883010a4a220109ca22010bd8c201, 0x91ca3010bd883010b5483010a488301, 0xb54a3010b9ca3010b1ca3010a9ca301, 0xa48e30109c8e3010a44e3010944e301, 0xa4a230109ca23010bd8e3010b54e301, 0xba0c4010b20c4010aa0c4010920c401, 0xbd8c4010b54c4010ad0c4010accc401, 0xad104010acd04010a49040109c90401, 0x924e50108a4e5010bd904010b550401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0x9c52501094525010bd8e5010a48e501, 0x9ca25010bd925010b5525010a452501, 0x9a506010925060108a506010a4a2501, 0x9c506010ba506010b2506010a250601, 0xb5506010acd06010a4906010a450601, 0xa45260109c52601094526010bd90601, 0xbd926010b5526010a49260109c92601, 0x925070108a507010a4a260109ca2601, 0x94507010ba507010b2507010aa50701, 0xb5507010ad107010a49070109c90701, 0xacd27010a49270109c927010bd90701, 0xacd28010a4928010a4a270109ca2701, 0x9ca28010bd928010b5528010ad12801, 0x40a4a290109ca29010a4a2801, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0xa400000094000000840000006c, 0xe4000000cc000000c4000000bc, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x22c000001d4000001c4000001ac, 0x5540000026c0000025c00000244, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x674000005e4000005dc000005d4, 0x79400000784000007740000067c, 0x89c00000894000007bc000007ac, 0x8ec000008dc000008c4000008a4, 0xaac00000994000009140000090c, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xe7c00000e6c00000e6400000e5c]
private def c_9_0 : List Nat := [0x4f27c33020040293028240000107e1f61c00874ee940108001f920084f0033fa0004011c7ebfa3b1e8fd0402087fd540200412443955000dc82c3040000208738040047168410410, 0x92d564c17940ae52012e800568531b0ce46820b9568752e9d856007c3e4f0760011456801580002fc3c91c5b558104c2f2b4298d4e7234011cab4721d802007e215821a1fa3d0a00, 0x70b88e08f002bd603342801f8fd7f50a8745a251a8f488048645239249a5129009e082c3739d8be94959e00142a1d128b467e3f5fd47a4402432291c924d2894d56045d959e000fc, 0x48204f07d428751eb03b1d8001040a40f0850e9f5070f88446245389b085ccf139d86e41631d8001060a4d7c0b3b1d8009e4f86582000c861261900040ce1b89a0e1f10894456000, 0x63afe42839248df87a0014d84cb33971c6c7003edf47b67368f46961398aa5b639e800e460154becb3d000f27a821e4010023c109500003e9f67c820008208618e998cd32c000010, 0x11ac834005189438b43d0002076482051e1b3ea0e1f1042ac0a711614485d1367c504f1622c611a0849af81648000208e08004017cb33aaf47ee53c914907a22801f6fa3dd28f525, 0xca7daf25aac982f2815ca4020100482588396bf2007a1c9912a1999cd13659482cd700c639bce2d75b88c7e3852b5c00e1711c58e0066334c87a00068481b5986800fc3d13d441a, 0x9620e5afc8028c32321c288320051aa064190048242837e4b25b2392400f43900a5832954f176669a9a16166b81231cdea35b8c87e3852804007a1cc8242837e4b25b2392400c895, 0x7fc8644193f09126be0b9d44a921fbb0d2a42aa60c6a715a6c426d560e0000f03bac56007e3f5fc197f86832007e4824201914008a2440a8d4c1912a5168030e2918e1e0c8000320, 0x7e3f4481a0cbf8fcff90c88704f20a497a390b9d4aa9973bb4c679239a594456e13862a11c000426d5611400cc669e9486561b188f040184d3239000410290240750afc3b069fafe, 0x8d50dc4e649947cc85093176a0140e8007c27321e8a11e0a1404e003d5784e37001ced33717400107e1e034fd7f3fe43221c1d44abd278fd04ec07819d6480004102903b1203a85, 0x105c8f4aa58e90e2f271ca98a9270008f4aa59289e2f508d140af26531e87776af4804e0011c044f590dd7e661d0e800ce27d2a963790a0e474d9253a4f4f94542555195d4aa63a, 0xa04d8c992004944ca12151662f0f9ad56090036d6a4c17801f4fba92793e140a0009eb2729748f04370a050000bb949eb22e8e90e0225138a22f5da80ee285eab08644768a000e5, 0x41f8780d3f5fcff90c8848380c25534580f9fc90be208f1ce470485000fc7ebf9ff2e90c88827880c0e0b068041cfc3984426150b8613d4e3240094f22804c36974da753ea151, 0x170c5bc14000403a857e3f4f0240d3f9ff219105136093aaf47eec34914120008214f01a0a26df8fd7f3fd2c5990c8832245f1043ee723824120008215f8fd7f3fd3696108f9421f, 0x3ab2dec791080020184f0482cef0f80012143c0682800081f5070f8814e22a68919e26140004070094786cfa8342ac0a614612245c160c3791070183741200082143a8310b88a6c2, 0x34884aa394d861346b2c3104200369658a3900040288f34a3070284fa6ce09a028bc42120abb8420005031d22f000407018032783e2107029d428000857cf7279e57aca2d084005c, 0x4884b6a61c80020141c061349e460247275242f50688278d442a353080b0914b85c6a00080e0309e0a23d18095f13d7aa211a0c42a6733b4aa16093ed80473534c7200080511e38, 0x4188412a62db991e8c1c0602c9e4d048e0fb688217c39078e8008248878720008231fa780cbfa0eff80c86072282c183200080511e091c0613c9a1a83814394a9614c69033a86a00, 0x1f2f9da473534c3200080503283108254c5b730e134156823d187506af4724f1f0022f151e00020140ca0c42095316dcc8f460e0749f4d848e09a0abe9a0085f0e41a3a000402819, 0x7d444691a8928e32081e06400100a0d536704d0653e8f460247069109b40a83562ac5e345193d7aa21188400100a230328387c4223121d0f2302104a98b6e647954709f4d848e0c0, 0x4d0613e196a030f0836723d1809278dc8ebd5130c086a43b4c5435000e018be51834449110800201447a325e091c0d53e9b0c9c2369a10a98aa593d212645b98b9a60120ac3e20af, 0x5ea898626021a90ed31502000a4740984c0008064f0380a085361844269aa0e04af9460f102446a0008064f0830a33918091c1c134d40c22442081b91c6af17930ce821000407014, 0x4f02812a60300dd41400041f25b4a804c0b95d1441200080e012144623c32786720c429b1a8dc8e082aa9996690307c1000080e028214d8613c196a838f0836723d1809278206e47, 0xf9ddf0e939815e4190d1f51089208dc68a70f800209f1c00c10b3053e5d473788bc321a3ea2112411b8d14e1f003f1fa1a7f3fc34000820d2a960d26936570c8002008598e0300e, 0x112bdac1e0c8002038042cc12c10528e58830ccb5f832062887ead01815d2140004010b31c0513e0a0fa9842f90496c18015cae8a20900040c4774b3e0b62100040700859a7c1403, 0x192887ead0300dd40600040700859825820a0a039f25b0d298fa031406400101c02166096082946193b885f0a60a00c34e94481468880a0002038042cc12c1052e146f90a0691234, 0x4289c5c31798640010042cc0c094289d0638073e4b614610b82cf30a00020085981812834289c700e7c96c309e3e80c5014001e048090004010b31c02582a3050501c199620e5afc, 0x80751e1b581f4280002841f8fd3c09080fe914f6433e7f8b036d204001e2f23981800101c021660604a0d0a270a27d123314a21f20c2d865840302ba40a00080216606048511229, 0x23ad018001ca646e1d0001420093ea0e1f102044625130d10962ba0e90ca0aa5c8cd100c0fc0872991b868001f11271be110f8018e6f110013ae00987c00ea789cc3400674603200, 0x7c8310afc7e89080fe914f6433e7f8b036d2060000a0c17391e64226ae818000284028f969024347d41c3e20cf721022242892ea263c2194230aa5c8cd100c0ec082e0d02271ce22, 0x5c8180010870148122034846c08430300603000413c9f0c030000508020fa8387c410a408885225131e0648cd213830528955038e6f1212c43b020b83c089c738888eb4040000a10, 0x161c12233e9f67b040021c050800c1836008192c3d3225410e6051897406004380a0c091182afa04000210e028d818184a8ed1c580334824460b3ec0c00870147636008301460, 0x5c830010e028d8023b30ae4180001c380a1004031ccc2048d9060800014100a248b8fc0c000161c467d3ecf60a000421c05034090c8b1b1e8028d3f1543c9d04000060c033081006, 0x769c81adb781b01a008704006051b20c12e6050b8024b182801a00870181003080146c7a73119067890c8a472492cce6b369bce2733a2a828029d6c84cea0b761c9860c4ab201a4b, 0x7325fa7892bfa030382c1a0ea0182187aa11a22d5c040780294bf90a0e49237e038010e028400c08018d8f52141c88f00991b9a48460549667359b4de71399d154186f4e3602275, 0x982c16000202dce0b000140606870286ca617215fafe7f86c2417aaa646e12000161c061b2713052090021c0501828924b078d94c2e182801e00084380a060192cf60a2491906bf, 0x7495fafe80c0e0b068382428646493462a10a0000c0387264ac5f48bb48214000400b0e230481d255fc9e512a95a0cf1339acda6f389cce814497ebfa030382c1a0f0884c2e190d, 0x1008010e080180a46051241e1241afc1cc87e9e24b277f4ce02db944d6072a9b4165737834e20f089cc26750b86434161445a184a551d979b2a01002c0010870141449232fd0678, 0x6b082446419e01d2599cd66d379c4e6740a17290ac714cb1936dc038c558040002004020000c0c1002c3816e6610d90609010c916ae020080005870400c0305b9984364182514ad, 0x18280080002c38041001818100d6104906093c0285ca42303a4ac86d8100eed631d4c6614c3d022040001410108700c1ac20920c1278232fc82725a3b0ea07000161c080300c2002, 0xb84d14d3118c95c7215a58423d5d0040007048040200069e01c0004841060d0001c127a05800150e910280009084841400038161c360480008064301c000302835840a248b8084b, 0x4809ce02000181a0e12824000606804380800008080357018000a0080c0e0b068200c04341c98e225695538320ba2c04000102c100607034060405024200503804185e722c4aa9d, 0x9c4020004024180301015b8b626810000202031be020001016072a810000800b1c0800011e404000182a1c3f018000c0401ab4060003034640600020022206000040d030b41200, 0x1804040525804000104821b60100004060c5a80c0004]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 946323 1031392 autsM_0 autsA_1 autsB_9 specs_9 [] 9 9 511 63 196 52 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1031392 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_1 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 777888) = true := by decide
private def ptags_10 : List Nat := [0x526710005e471000564710005e2710, 0x5ea71000568710005e6710005a6710, 0x526810005e4810005a4810005e2810, 0x5ea81000568810005e6810005a6810, 0x5e4910005a491000564910005e2910, 0x568910005e6910005a691000526910, 0x5a2618005eb210005ab210005ea910, 0x526618005e4618005a4618005e2618, 0x5ea61800568618005e6618005a6618, 0x526818005e4818005e2818005a2818, 0x564918005e2918005a2918005e6818, 0x5e6918005a6918005e4918005a4918, 0x5a2520005eb218005ab218005ea918, 0x5e6520005a6520005e4520005e2520, 0x5e2720005a2720005ea52000568520, 0x5a2920005e6720005e4720005a4720, 0x5e4920005a492000564920005e2920, 0x5e2628005a262800568920005e6920, 0x5a662800526628005e462800564628, 0x5a2828005ea62800568628005e6628, 0x5a682800526828005e4828005e2828, 0x5eb228005ab228005ea828005e6828, 0x526730005e4730005e2730005a2730, 0x5ab230005ea730005e6730005a6730, 0x5eb240005eb238005ab238005eb230, 0x910620108906201005eb248005ab248, 0xb9062010b1062010a90620109906201, 0xb9462010b1462010914620108946201, 0x89882010bd862010ac4620109446201, 0xb1882010a9882010998820109188201, 0x944a2010bd88201094482010b988201, 0xbd8a2010ac4a2010a44a20109c4a201, 0xac4c2010a44c20109c4c2010944c201, 0xa4a220109ca22010bd8c2010bd0c201, 0x91ca30109c883010bda82010ace2201, 0x9c4e3010b9ca3010b1ca301099ca301, 0x9ca23010acce30109c8e3010ac4e301, 0x920c4010bda83010ace23010a4a2301, 0xba0c4010b20c4010aa0c40109a0c401, 0x9c904010bd8c4010bd0c40109c8c401, 0x9a4e50108a4e5010bd104010acd0401, 0xbd8e50109c8e5010ba4e5010aa4e501, 0xacd250109c925010ac5250109452501, 0xa4a250109ca25010bd925010bd12501, 0x925060108a506010bda85010ace2501, 0x94506010ba506010aa5060109a50601, 0x9c926010ac52601094526010acd0601, 0xa4a260109ca26010bd126010acd2601, 0x9a5070108a507010bda86010ace2601, 0xbd1070109c907010ba507010b250701, 0xbd927010acd270109c927010bd90701, 0xbda87010ace27010a4a270109ca2701, 0x9ca28010bd928010acd280109c92801, 0x9ca29010bda88010ace28010a4a2801, 0x40bda89010ace29010a4a2901, 0x3c00000034000000240000000c, 0x6c0000005c0000005400000044, 0xbc000000a40000009400000084, 0x1240000011c00000114000000c4, 0x1640000014c0000013c00000134, 0x194000001840000017c00000174, 0x1c4000001ac000001a40000019c, 0x3540000033c00000334000001d4, 0x3b40000039c000003840000036c, 0x554000003f4000003e4000003cc, 0x5740000056c000005640000055c, 0x5a40000059c000005940000058c, 0x5dc000005d4000005bc000005ac, 0x7940000078400000774000005e4, 0x89c00000894000007bc000007ac, 0x8dc000008c4000008b4000008a4, 0x994000009140000090c000008ec, 0xacc00000ac400000abc00000ab4, 0xb0400000af400000aec00000adc, 0xbb400000b3400000b2c00000b14, 0xddc00000dd400000bcc00000bc4, 0xe0c00000df400000dec00000de4, 0xe5c00000e5400000e3c00000e24, 0xef400000e7c00000e6c00000e64, 0xf3400000f1c00000f0400000efc, 0xf6400000f5400000f4c00000f3c, 0xfac00000fa400000f9c00000f7c, 0xfcc00000fc400000fbc00000fb4, 0xfec00000fe400000fd4]
private def c_10_0 : List Nat := [0x4aa5c42253c34c862500529314ca6a600013698281ac7050028e14aa002a067a9801b86733801d504964bea15108d48566ca8001f52f20d4800c653146a20090449f4011e168f350, 0x87080000e0580c0cc71280166b763184065f032fd80cf052604a20a5d3a9ea72593560b2280d0989b1000180bf59a3124e9103a12ae78cb75cb1a6f391c2e3100016f4da5a484022, 0x11a552e321180036899e08216504c2dd8c032d0199a200002c4b4a4c298a29800351ab3d4a25450980028cdb068537210500006d12b38ba10e82012a98a2a3831fe1058854461b10, 0x57c45610a4c1189cc2303021f0c8708000985b26972461d12d3c4600194cc126d9dc8c460013c9ab94c00036895bb18060666969087430b0046dd6f37cfe4f272c164574b800e424, 0x7a4026d0f7bc066f117c40a74f981cec4079360744000100d87ca6100002844171b04000a3d22a8090480041209600412c60480036891025c160e12b514c5136c18fedc83958b108, 0x730ce9a9331a68005e112351a008b0fa26748ac52a23c3611844964a0cce80060afcc2460016890a61f001d4fa8244a412c97baddafb7e416610877bf66709783fa690c793fe6b0e, 0x9691a5c224b250669a00080e86d4d3194c263626c9a551c264e80058abcb09b00080dadc6eb78785a36119c25e11235c64d7239534923196d26c01212d08b059048aea54d002954b, 0x1326540b025b0874642b528fe8c090094a3a0026c702036a84747f090696c7330071803a001486ca0500004079361d25a9e97074e800368f88c224b250669e00080ce3c3c9b0e85a, 0x33c1e0d2139899d8ee77bc1e2f37abd9eef87cd284e740030e4d259199052964a0cce6006a358c86400080ce9a63298e8354d9547099268e9a8d6320e800795b8814d514d9b4aa38, 0x3a000e06736a5044306d2f4822439069007b1a1d00020338ea0f06480d4f26c241d08cc646934740033c1e0ca6381d16e8c6e875bcdf48000cf07833b1dcef783c48c5e112411800, 0x6c3665e8744054e80033080ce744d1b06a415514216bb2793c006717240da94240888c9a003743ade2337c9a9b48000cc20339c05c746e8765c2b6f45e5abb6fc64c31b8fc723d1d, 0x2c0800066171a08879100800020754bc5620001c4561d5da04c2200051c1209005201220338e8cc4f3c9d082da22a68e02e1822c1200338d546aa28162171186c421c9a001108347, 0x4e1441c6407800c2485b2101e566403c007a4e1849abd3d000a255321e8009b3e160947f4e040aad23a0025e1108800406622548f4872085db43a00198406c38112a47a208d5547c, 0x3a23c189c07191a4512b040fe0c002210e484d9f09a585a9fd4a0e0601d900c0001996c4318399a9c2d1d0008707a3c0ccb62020c60e66a70b4614203c0088439d0f4ac52018080f, 0xfadc10004399cdc716eb7874a6031d196816f820fe84248200058482b16e5513190740063038c951131b44000824825801a88040066100e822870605c5cda388ac22004385c1e81, 0x219acf01c10000d0e6100010e1110020753c989ea7b32132dcb4bb4098410004384510156d858ce6d388b4d66f1a1e8008708a202adb0b19c806b150b4e23a000210e063a311020e, 0x8000ae585703c008708820400f409d18ca607191a5512b040fe080019c747a6eb7840815088000bb6faa8f84950800ce7a6eb790e1144055b6161d4c6653c9ec2ca0e071391ca20, 0xc040403a3e1fc1e080003858c4a881874000719058005b880c284100016ec62d16c0ccd10001101132b6c30870a9d502423b9a8586e079fc20c6a8838c81000019880e5b968becf, 0x3b7644de91b7e4a1d932dc4c1000220e233392440e636701c0067632986a9b3e0e0aaa004000220133a1c100f632981c354d9f070a000800780666b3cc60f000450e8804195b615, 0xb61b215080002201083ea0912904b07d513c8f0020000844ce103c9b040c653240da71a89203e275c04000200e9691820002048c5b0f978449210000ce0108820790790c186a70, 0x4b0c044bc13802a7504421c02794e0b022150bb65b75120058da6b150440153a81e50e9c16039100168ad58804681753e3b83b3a0c3d289a11e2708802a153080208208005411087, 0x63298946e3e07ca26c160200150040444e8130a10746c0c8301800a8020222740840561f388e80150438044e8f241f1364a26ad0eabc293186c173609c015000874da71240cc3ea6, 0xa5878ea81a6968c6cf0f002a1530404110870096d94156d9002c6b3c0783c00a9d40208843855b6400b1ac542f38a586419003359e6308802a008361e4400c005410e080889d020c, 0x831cc4c07005401208438041806088782ec465039385a2da043c00a802432870f310f29c070780150a98241011082210e010f1c4b4812db282adb20058546b0f002a00904006934a, 0x83c1a4273133b1dcef783c5e6f57b3ddf0f9199c9221a012299c0401002a1533c84010411e2de0e07831c06a070054ea00943840101e078f08307830d4e02003adc120033c1e4207, 0x3802a641100c08a441722c4e00a99e4822022878788a428580ac568034b8990b001b0da330800150a981cf30790c186a70012dc821061c92572593ca2532a0f002442b08002a750, 0x12413c020054c6a9b1c1549a990f002a7502f118b50783120e08c0e85801533c8787807632986a9b1c15540995812d84852e811a0070054ea0790f0f00e41100582ad93309d348f, 0x9c2ce67369a4d408004a25866050054c0e16010406022102d4822902b25a00d022280800a9814f63b02802a15383c860c10763b9def07891844944b0cc2000a9d400e08632983c6c, 0x6eb780800a9d400417101040c080a06c8cbc5a920c24a0726cfe77580e4a6a202002a6070b020044f0223cd83520a6d5238268d8949d01002a15303858100227ce42004028745731, 0x40502e2020a70160e6881c015001018101b022991e17100ac0a72110c448bd02002a0020302036046303859514d9fcac9802002a15301018101b0a05c084d4daac90df252118023, 0x27300c260610100002020080150a9818101b0201d6ea60583859518326cff0784160ad0a88ac01a10421397c830a810015385c321f0e08001a2b56912ccac2661741a00a98100406, 0xd9b60c7f83c2214042c15d6406272121607058941e9c020014c8f1582c005a0ea3c0e002b9600c07611683a8f03000b21c4701c01504230092060054ea10683c22147f88ac02084, 0x10100606070b189510b80c0153a800c081b0131828176c290829c0301c16720300004a6478502e316232948cb0718992a82a01c0048269180c00a800806254b8502eca01802a153, 0x122100c00a9d40225a230880add6f37d1a4d6c32856632db2d26c01212d087e568600800a980404080604478030054ea0020180410110781188ca07270b45b4080400030b8640800, 0xa8180153a800822011e1e4b5173611844058c375bcdf70b8dc8e5132349a03620109e0631a4814e603a01a654020002643169ac0e00a9d400401088f0d879021688c2201b2d2612, 0x568540800a9d4008020880478792d1b08c2202b75bcdf46934064f0316d804b3f2b42a0600542a60101808223c3c93c085a8b9b08c2202c61bade6fb85c6e472899240a7301d14db, 0x320180153022998c01010786a9b1c1558899502c096855f0540c00a980404111e1b0f25a23088081f2da480800a9d400c0401044023c3c968d84611015bade6fa349aba600ac967e, 0x30040e35208281800a828ca00a85828015004d4cdb178c4f28c08a2cfe8941a1828013d9f020006c3c81c0e00a854d206d02920444603802a750020058ca6031b0f29036816a229, 0x61c008029e51a622018015ba089ecc9bd3fa2b7e8144a10040153a800418700300c042b20814f2301113d88a45e0a4c21f5ea5462283935c345440008015006010da0a058100153, 0x26084de09000683686040000953050140e3502800095303006a00a8d1c10034359e08f1759a0a3221028140003010680c000100c360400006a089018000350438080009a854c0206, 0x28000406021ec0600a98140e41530080400030040602a982409501e41c23060b0fc6808349d8d621010000e040320012000201c12070054c6a9b048240006018080238349d89a08, 0xc020401088020002d400282008000a02020740a0003810e004000080879010000b50368140003009a406000300c1237018000b50009f40c0001d4c1234]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 480904 777888 autsM_0 autsA_0 autsB_10 specs_10 [] 9 9 511 63 209 44 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 777888 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_0 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 515744) = true := by decide
private def ptags_11 : List Nat := [0x5e4710005a471000564710005e2710, 0x568710005e6710005a671000526710, 0x564810005e2810005aa710005e8710, 0x5a681000526810005e4810005a4810, 0x564910005e2910005aa810005e6810, 0x5a691000526910005e4910005a4910, 0x5ab210005aa910005e891000568910, 0x564618005e2618005a2618005e9310, 0x5a661800526618005e4618005a4618, 0x5aa618005e861800568618005e6618, 0x5e4818005a4818005e2818005a2818, 0x568818005e6818005a681800526818, 0x5a4918005e2918005a2918005aa818, 0x5ab218005a691800526918005e4918, 0x564520005e2520005a2520005e9318, 0x5e6520005a6520005e4520005a4520, 0x5a6720005e2720005a2720005aa520, 0x5a492000564920005e2920005a2920, 0x564628005e2628005a2628005e4920, 0x5a662800526628005e4628005a4628, 0x5a2828005aa62800568628005e6628, 0x5a6828005e4828005a4828005e2828, 0x5e9328005ab228005aa828005e6828, 0x5e4730005a4730005e2730005a2730, 0x5e8730005e6730005a673000526730, 0x5ab238005e9330005ab230005aa730, 0x5e9348005ab248005e9340005ab240, 0xb9062010b1062010910620108906201, 0xb9462010b1462010914620108946201, 0xac462010a44620109c4620109446201, 0xbd482010b9882010b18820109188201, 0xa44a20109c4a2010944a2010bd88201, 0x944c2010bd8a2010bd4a2010ac4a201, 0xbd4c2010ac4c2010a44c20109c4c201, 0xace22010a4a220109ca22010bd8c201, 0x99ca301091ca3010bd883010bd48301, 0xbd8a3010bd4a3010b9ca3010b1ca301, 0xb50e3010a48e30109c8e3010ac4e301, 0xa4a230109ca23010bd8e3010bd4e301, 0xb20c40109a0c4010920c4010ace2301, 0xacd040109c904010bd8c4010ba0c401, 0x9a4e5010924e5010bd904010bd50401, 0xbd8e5010ba4e5010b24e5010aa4e501, 0x9ca25010bd925010bd525010ac52501, 0x925060108a506010ace25010a4a2501, 0xac506010ba506010b25060109a50601, 0xac526010a45260109c5260109c90601, 0x9ca26010bd926010bd526010b512601, 0x925070108a507010ace26010a4a2601, 0x9c907010ba507010b25070109a50701, 0xa4927010bd907010bd507010acd0701, 0x9c928010ace27010a4a270109ca2701, 0xa4a280109ca28010bd928010bd52801, 0xace29010a4a290109ca29010ace2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0xcc000000c4000000bc000000a4, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x59c000005940000057400000564, 0x5d4000005bc000005ac000005a4, 0x67c00000674000005e4000005dc, 0x8a40000089c0000089400000774, 0x8dc000008c4000008bc000008ac, 0x90c00000904000008f4000008ec, 0xcd400000bb40000099400000914, 0xd0c00000cfc00000cec00000ce4, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe0400000dfc00000df400000dec, 0xe3c00000e2c00000e2400000e0c, 0xf0c00000f0400000ef400000e4c, 0xf4c00000f3c00000f3400000f1c, 0xf8400000f7c00000f6400000f54, 0xfac00000fa400000f9c00000f8c, 0xfd400000fcc00000fbc]
private def c_11_0 : List Nat := [0xa18002c358b45c00eb389b4e0741dc5800356bbec00d66b9b1ae0075bedf9098b45e4740a104c020b0000416c700801b2333a5045542002dd8e5ea08008c33380cc004b2a8ed4340, 0x36bb1daee77c61671a78c6de71d7bc79f31f7d48243174522c3b167dd0458d36a03c1e009dc8a2f41070b22d17001d5f4fa003adaf434da70ea390b45a86006bbadf7178b229161d, 0x6099e2e005da186c1d6c2302836003ace26d7ca6d38397c801f2b71130182677c80058559eaac86f77ca29161d7c802773c7c801e67b60304cef7001c0f62279801e2f378801d671, 0x63463e0075b01848510074f08b9dcf0293d07031a31e0003dd67136bb1daee77bd5e2f98b26d38759d8da34232a8390aab0881c08c88e8016ec70223e2e4e33b08982649c6800c0, 0x139912e27000a96ec71298d2c25003add8ed9c9b4e2ee9d3be860f61bc1eaf27a03c00eb389b5d8ed773bc1ef578be62d1d8f47c1e008fa29161d8f802773c9e8396e67430751814, 0x1b000cec24287516809d9495a810a2e800703a190dc721f190007021b1ce93b8ac18ae4e1f101644c5e2202864001c0e8432031d46592000054b763c5cc0255d2144ebb4305c2e00, 0x8140e0b0a8643e21118a05cc83628875173b8ac18c6bc438502e00331317ead3598c008c454ee2b060a2f95a4c2880174861b075567f429446c008b9810c1d04a15149731cec6c96, 0x262782e000881d900700229161d28801faff7f0d800d96d36db8de703f5c4fe71bfe05038285dc8367b90d563e831f82e008fb0184850ea2d0d3b832e8c63600365b4db6e3f5fcff, 0x7d9b8e4495087e2edc31aeccec2261995a823591d6ca514848de731e84800d7249b1b019239f0c6000b1442c006c85e0141150d8aaab3a178a33b9e038093d9f01d18145f2b91f3f, 0x509ac00dc6f3806ce28138e06e472c15cd067398c288143930c8005e2b498630035c2cd96d36d161231924766e1b39200e36f381c412001c0f6fb0fc5c9c7231801aed96d36ce82a, 0x8bb706d0281c160c630a11cf81200365b4db324006cdd6fb89c6e472b98d68fa01b0061555318a864001d1061f25224d8006cb9cd6740f9b0388344928d60041131106c00138aa3b, 0x92bd7e4a090002a481a1bc240005805b2da6dc95b926944a66f2a9b4b2692d994ba632f078001ed992c9a50127e4264740a104c02010003db2da6dce674176b8582464249c0f61f, 0xb05cbc92098893c2c530ac1a6f0b8001651508393cc40204d445d109292217000e884ac0980017415590cbc7b28848080e03b113c8c0a2f8ccbf5111424000594682ab0717808c4, 0xa03b1daee77bc1e2f57b3e1f4122305e2c7b798d4bcb4098b0fa47532b0d2a5651a014a7410f014002a0e94c470002cdaec76bb9def00bc58f6f32f278f213161f54c0d0b8001651, 0x7828daec76bb9df27793d252f595cb658490002cdaec76bb9def078d01eaf67c3e82446051442c482f01142c40702800920985d682251174424a48920002c530ac1a6f0b800166d, 0x5fa88683a399b00117111aca83a47280426b002bd2834358001651051b41cb723c5d5e224a0ac6838532748a376b190000b28828db430b3101ca123c5c4494108ad6ca62298c000b, 0x31b101c0c8d3450c1904b30c6000e0515c5b262bd28bc610908a7a3180180c11188c000b3c2310e260ea18a60005944080a3698cc8c435a840e7642a3038145f2b8d824299cc0e00, 0x4904e8616230e42eb411288cc21439bc38070026d38391c8001651051b4860403a6d388f1c94c46630b3101ca104a18cec22609926070002c2c510206812cc0480016231c944088f, 0x218ed57432301c000b28828da072a8ed42478b938409c1ca3ca604010719499398c54ccb2101c000b3685c3873108e0f49d212a868451bb584000059e10e200b8001651051b40eab, 0x2c8e5136a6d383929808088f2718c2c096221818b8260992602002489c8f01329320c183500400059441cd36a1a88e008b3dc72370010c7646558c4000b079b4144903c5872f7, 0x984b862048b1ec725e2588824131a9f490b4450b14c6908354040005808da5123d0542162f12c90921c810000b36ace150d874422513188dca31523a8404201105c741c471e84202, 0x1545d8e604789c4a4e43308cc4c5720832bd19114366f01000160192004000b0080a0e71843664c36944a66f2a9b4b25b2e804be6b3199804000b0083cda079c4a24f36014d26531, 0x85b65b4db6f381c4e31980886c7558a80e3e2ba78804e5902498be06024000c72030009e37395cce874830280c00311d40c00221024c0480160b12e01c000b00b64670a859c1ee7b, 0x590fcb0a309800160138b660f081e9088aaa09800160104944e30a85b660f080703c844555318ac1200005b26f148c94cd22303c000b04a3102870ea19005206000020b38c1e110a, 0x904cf46f078a4642a6307441174f2d04a160a0f15ebe1f0a11a0f0002ca3175a05828be549944a001097cccc2121892c200016c9ab2601403a0005804e2d983c20844509aa98c5b, 0x3848287a211143ac6551607e9f27a197a1a0cab80e0005804e2d983c208445632a8b458208fd481d0002c030a859998450398a464206305000c06093c24000082c125138c2a161c, 0x6a300c106403c000b049c4187a500701a8c40840b6d3488a41e000580412716c91426c65515818000082c0e7183c21b23680c0e087e830240001059c5b30784024a20c0e03d60b1, 0x59c60f0803b641e5119d0514092e87818913796c9ab24094024c60d8615cb52c84800562c2e42400058240e7183c201e5d0f031226f2d871020f0002ce2d983c201e423d2803803, 0x843640e0907a28a233a084818423d2800c10628617e1f381d07c57272780e00058481e8a061e9401009b4daa6906000020b09031407183c200ed9079446741148a8e09a2184c0001, 0x793d1ecf87d0e12a78343359c440427d0c6104000160f46228380f0002c0e01698198ac80c00cd05167830da0a1b8c41e000081db2da6d8cdb8afa0030000b6c9b41200058060e71, 0x34b54a80806a28a20662b24306806334da0a1b8c410000383cd2d52a1cc522b05021369c3d08c40080001da654079cc520a041e840c0122753638078000e01059b5d8ed773bc1442, 0x3824243a3d081805031091200f000201e080003c2410078001610462283810000240e73378e8240003824020b17031b4296dc61b9196ec6dbf1c7083c009b4e8e018000081c160f, 0x985032af0b1181e0005850a2085b2bc40168bad1420e0b0000209090c88a0c3d09040c00c8000e01048207614532848b175b08028000391caa140001c1202418ec2600010dc0400, 0x82410130300d9a312129940112e80822000482c26060400cd0cf21280ba5f4200c000b462283813000041208079e96c450780016070483c245d0f3c1d8ed77bb81e0000824240f, 0x1804160808038a89119034567506801a6d534838000303b1954102a34daa69040000e010480c74455501800070082416080784c06110331590cd0c0c484b65317404510700c0007, 0xe0550eb43303c00090082c0e082283540130c0c818245a838ea394e0722c2d29b50140e0002402082283540211a2d01c000380c020b09820301007151223206b402a343a8340007, 0x232dc040004b69b60f000040607048208a0d50039224a6e03db4db07000060704804160822835400e489281e510111908663ac5844175f06c1e000181c1201058208a0d50039224a, 0x280012010382c1c082283540dc0780838784381450020002402070580db80f0700838873c0208a0d5019982263bb0026184894150980281400070580412dc07944ea848b008442c, 0x771f5de04780040002090200006011e80c000481c0601098208a1806a80044a488c81805120394c705a8bc0400008240e32228294c4707000020b03824764618abde03277bb1daee, 0xc020633004000200b000200010058403000080c081200800020403004000103c04000081db8020001802010001c12020082c1003250795405763b41445]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 946323 515744 autsM_0 autsA_1 autsB_11 specs_11 [] 9 9 511 63 191 36 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 515744 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_1 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 1047920) = true := by decide
private def ptags_12 : List Nat := [0x524d50005e2d50005a2d500003b14b, 0x5e6d50005a6d50005e4d50005a4d50, 0x5e2f50005a2f50005ead50005aad50, 0x5eaf50005aaf50005e4f50005a4f50, 0x5e9250005a9250005eb150005ab150, 0x5a2e58005eb350005ab350005e9350, 0x5e4e58005a4e5800524e58005e2e58, 0x5eae58005a8e58005a6e5800526e58, 0x525058005e3058005a305800563058, 0x56705800527058005e5058005a5058, 0x5a9258005eb158005ab158005e7058, 0x5ab358005e9358005a9358005e9258, 0x5a4f60005e2f60005a2f60005eb358, 0x563060005aaf60005e6f60005a6f60, 0x5a506000525060005e3060005a3060, 0x5ab1600056706000527060005e5060, 0x5a9360005e9260005a9260005eb160, 0x5a2e68005eb360005ab360005e9360, 0x5a8e68005a6e6800526e68005a4e68, 0x5a5068005a3068005aae68005e8e68, 0x5a9368005a9268005a9068005a7068, 0x5e2f70005a2f70005eb368005ab368, 0x5eb170005ab170005a6f70005a4f70, 0x5e9370005a9370005e9270005a9270, 0x5ab180005eb378005ab378005ab370, 0x5a9380005e9280005a9280005eb180, 0x39082005eb380005ab380005e9380, 0x61082000590820005108200049082, 0x538820004b8820004388200069082, 0x3a1020006e0820005d0820005c082, 0x621020005a102000521020004a102, 0x539020004b902000439020006a102, 0x3b2020006e1020005d1020005c102, 0x632020005b202000532020004b202, 0x5d20200053a020004ba020006b202, 0x53b020004bb0200043b020006e202, 0x4c3820006e3020005d3020005c302, 0x6990a0006190a0005990a0004190a, 0x3a98a0006e10a0005d10a0005c10a, 0x6a98a0006298a0005a98a0004298a, 0x5c18a0004c18a0005398a0004398a, 0x5c28a0004c28a0006e18a0005d18a, 0x539920004b9920004c38a0006e28a, 0x6e1920005d1920005c1920004c192, 0x5c21200053a120004ba1200043a12, 0x5c29a0004c3920006e2120005d212, 0x5c32200053b2200043b220004c39a, 0x43b2a0004c3a20006e3220005d322, 0x4c3aa0006e32a0005c32a0004c32a, 0x100400000ffc00000ff40004c3b2, 0x1104000010240000101c00001014, 0x11240000111c000011140000110c, 0x121c00001214000011340000112c, 0x132400001244000012340000122c, 0x13440000133c000013340000132c, 0x1354]
private def c_12_0 : List Nat := [0xdf0093cc930026d571aac6de2f747100ccd5aac66cd73d71832f3140429a7100ccce77cf7700cccece00d4d9d5dcdc00d3d9d900d3d4d400141594de0094d894, 0xc6d4d5e05d5fbf5b187be1e00041409be100d620d7deb1e000867a3bb100cc77718993b1d73c8370414325b5d5aa202f9a2000dfd519251cb370b142b100c66c, 0x9be7004244b7e6004345ddb7e5006e7a1a1a0047469be40077125b8c7b87e30398a6084c48acd3004345b70800d3030608b9030085793fe3005f618ce2007712, 0x7c883cd7b744461482121400cecd7c883cd7b744461482127e007e801414007712c6d4d5e0e2d3181bbfe0007712c6d4d5dcd3b2bfe41a6fe5e6e7d3002a2b, 0x7c3ce800742f2daae700dec6d41412d57ee0002b2d767e00c6d4d5d6dc7712e07e14d1cfd7e57a6e8241e402796d1d14007703a60207ab0200d29bd700cfd1d1, 0xb000e7198b8a60da00e72bdbe9dab0b1ec5e6019bfb000e72bea9023be396422eb92ec00b641979609eb006667beea00959906054041b0b000e87c9940e90088, 0x170994a5052da4a3002b7e76752f05a3a4557500b07880e9b000dfe67ccccd08b619cf9be900b0ccda7c889039b000666793da00e7b0267e17daeaecbe907c39, 0xb0e72ba476a5977075a400181f8ba500b0e72b17a4188b8a5fa400179497700905a39ea44c100f2686c366a400e72b78801918e60897707d4875a35354b95300, 0x5f618bb44b1b29004b9f595a57c44b0049484bb94b00e72bb053a4406f172f2d6d99b13c5f85a529c33435a729006729902900232629aa290017940e10a8a500, 0xcdead1cfd7e13abe3964979209504faeb9434aafb0007c8839a800e7b029da8690a45f23bf89192900cc5aa4005d5e8d5a00b053e72ba4406f17296e42449979, 0xe3658c4ee009fa60d0f060ab8b8007744457c9bcdcfed0088a86690ec0080e6089b080086c66c749039649217731d2e85974f5051b951002977848b78a860, 0x605188becdd1cfd7083a5100908629771794b0512208e1ec39ef9b6df01d436e5100777ccdcf9705aead55f000e1ed77cdb8d10905d7af3a54b94fbeee4da0ef, 0x438156510077808240e17ccfcdad00b0297717945166ea8860cd7ab1cfe9ed56510055e1f05600775506a60550885500f1ad5655a655004042aef10029778690, 0x2c2eb0aab0007750cf2acde87c9940b00077b09d06a65005885000770ea9a00d06e895b00029777a868bea5c8c1785793e56002977b051ade9edeccdd1cfd7e1, 0x4be1b45600e908185500530853006790c6d414d5d67114005150500029775017ade9edeccdd1cfd7e14381f055500056299479ed806eb050e12490a882ef5000, 0x36981400343235c4b0009b709743094caf7100de841853e15b55b47a5d5500de8455905b1856e17bb4175d67853e5500de845b8c17791e4b6700181e731e0061, 0x772b19897d263d994147b73b00dee0298490505b14df7424aa2e27e18f7b171400e084de505b906629141853e17b17948f55b13b715f6e792427b0c30e9da706, 0x5c8d5500615bbbbf5d3c007755cc3c25aa30999a434283250077262593250077cc708f9d26b4933c3c00261c899d0055aa01318f002f2daa5500cc4041834700, 0xd6db260014da55bb849a01140077c6d4d9dcd5019d89bf190100770126c6db010077cecc26dbaa6c2f31dd013dd083d20100cc5f608d9a0014dacc3bdf47253c, 0x42b2396934e2239970100de77c8ca72aacb2fa2a10404008478a85f612026002026200086bdde659326006664bd200001209a0100d9202000d426202000c6d4, 0xa982500dee72ba52d240001dee0505b86b120b42000dadeb18c7417249473952f2e0649a6200014cc013bdf47a8255b0100770129dacc14782647a8bfa49d20, 0x1dee074505b297b1794732e205db4267142b8094caf200001dee0505b205db47b175f7974732edf2970b0a99f25489c2600de709f4c5333407bb4426eaf24, 0x505b201853e17b172f795f56b1200001dee0505b29201853e17b1794267a5db471b0a99f0e4caf0a09982536c42f0044459b260001dee029df7420e12c2eaa20, 0x14bb29bd5b2900cc8d885c6abd290068699320006a6b9314001401dee0208b2951bf8a5e17ea92642f6501005d5ebe2f0001dee0208b5f5dbf290001dee029, 0x8d1500cc291315941500c514de867a3eba5b8c1217791e7f704042b43b00686abb31bd895c330029de310090921229008ed82000c5cc142029a4babc5b5c8d14, 0xcc30b00c514de867a3e3320883b15c067c6d4120cd58ce2c3295bb232150088701b290015133393880e59c31500cc130d0e86c3681300696b15315abbbd3c5c, 0xde20c57a3315cd13c00b840ce9be1e5c58d1cfa0e18cd70a0643ae0600e7191e0014c533152013c00b84de867a3e675b578cbcc31710791e6d9f28099e0c000b, 0x17b8437909eeafa04d150014dec531906a6bc6d912db7e0c7b3f2fba13e218e1d30c00c6de12d9db7e88becd60cfe3e1021300c514316b6a3cbe5e5cba0c0014, 0xde201ebe5bbc2907570dc007005b5f329f7b07e30700480507b907005fde1779e33e6e1f9f4c09af3200cf18e72900cdde1ecf1508e11e00cdcfd1d75c607bb4, 0xc682fba07885f5b0b1e7053407bb41779b0c30e25c00600181f741e005bdec6d912db187b7ee1d30b00c5060c681420070bc00e0dc3070014cd06c50c682fba, 0x141e2be71f001eed1e0006bfa4deb279a8e117cd82d1d73a432f8139f01e00c6dc1400e5b642e6dd0c0012178a070001060600c51406696b31060014de20c506, 0x22d9bead231a00dbaa1f00bfa407de1f1e1a201e0020c6e7ad200006dbd978ada84075972000061fbfa407de5e0c1e14e778a84075971e00bfa407de5e826f0c, 0x60c141aa81ee7201e002b756f9740200006edd1e1d73a43be81f0391e0006cfe72322be1a0006bfa45ede071e1a0c1478a8cdcfe723222f0700066e1a2eaa1f, 0x1709b96d4a45af1e0006079ade0c6e602ddbd978a82f20140006079ade600c1478a8cd1a1e29e72f0c0006a82b23ebbe392f001794cdd1e1b8d7090543ae2900, 0x9ade14c6e71e14000c079ade141ec7c912cb82e1e4acab4a140006079ade0c6e1d6078ada8e117cd94d1b8d7093a1eafbe521e00de863a41be39647c9792054f, 0x70006077a8bc6dce50c1470881a0c0039e6b31a00c6d4d5cccd117ed7d1140006c6d4d52c2a227688110c0006079a60de0c6e1d142c1faad9221a88cd070007, 0xbf981b03267903000cde14049304000601decc07641a7022c6041bbfbc6104000601de77072365c6df043a7d1cbfbc611400075f5dbf0c0006070cdecc887c1a, 0x30164cc04df47a8395b7083bca41bb5aa43309907000603772319890400060c047a8bc6dce503cc07831a03000677932307000c047a8bc6dce5d4d50712e27e, 0x10c07640ec2c1631000060107cd0c640f141a0e10c20f00cfa91a00060f07120cdee7222b9fa34f0554b9140006010c640f0dc20f00060107649491170c0006, 0x737a2e2970140006030c07dea8e9800f0006010c07de640f9268140dc2c1620c000607de640f926810cd1a14c6e714000607cdde640f9268101a22759f140006, 0x7de0fc6d41222d5920c7e68a91007000603010c07de64875ba87ce9823746c2b7340c00060c07de0f14227053390f00060301df3907dec6e774645b87bc175d, 0x307880c70400b17945b447a6e5db4b0c30e2425c498360e00030c405b5f4b7ab4420f00030bdf041812530c000607035b877be2653893df0b18530b000664, 0x12040a000a7704e70a0003070106880c0b5b171074e7732e70e10f857927865dbc65280e960a0a0007030106880b170c5b1870400f79447a5dbc65210e960a10, 0x10000a0e0401dfc6e7cfe10b1629947ab8094caf100004de0e000104cd0a0001cc040003070601885b0adece770493df653abc7d83d21cd08f010007880b0ac6, 0x41e413e98007000a06070e040103169411d1cfd7083a4129be7a5e151100060310072319be12000a06070e040103c6dfe7d1cfe1d73a10be5c7b1629947a5e15, 0x700020310180a00079408000601160700020e0b06000a06030e0112d1cf11d707653a92e908697a6e82e402856d1d02000a0407030e12d1cfd711be5c7b878c, 0x100070302480200040754040007040106090aa3040009102b0a000b0a08040e010602e129b87a094caf0900020e0c0b00010803020e0a079f970d570fc47935, 0x40201b9010007010805]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 480904 1047920 autsM_0 autsA_0 autsB_12 specs_12 [] 8 8 255 63 268 33 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1047920 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_0 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5],[0,1,3,4,2,5,6],[0,1,3,4,2,6,5],[0,1,4,2,3,5,6],[0,1,4,2,3,6,5],[0,1,4,3,2,5,6],[0,1,4,3,2,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3],[0,2,5,1,6,3,4],[0,2,5,1,6,4,3],[0,2,5,6,1,3,4],[0,2,5,6,1,4,3],[0,2,6,1,5,3,4],[0,2,6,1,5,4,3],[0,2,6,5,1,3,4],[0,2,6,5,1,4,3],[0,3,1,5,6,2,4],[0,3,1,5,6,4,2],[0,3,1,6,5,2,4],[0,3,1,6,5,4,2],[0,3,5,1,6,2,4],[0,3,5,1,6,4,2],[0,3,5,6,1,2,4],[0,3,5,6,1,4,2],[0,3,6,1,5,2,4],[0,3,6,1,5,4,2],[0,3,6,5,1,2,4],[0,3,6,5,1,4,2],[0,4,1,5,6,2,3],[0,4,1,5,6,3,2],[0,4,1,6,5,2,3],[0,4,1,6,5,3,2],[0,4,5,1,6,2,3],[0,4,5,1,6,3,2],[0,4,5,6,1,2,3],[0,4,5,6,1,3,2],[0,4,6,1,5,2,3],[0,4,6,1,5,3,2],[0,4,6,5,1,2,3],[0,4,6,5,1,3,2],[0,5,2,3,4,1,6],[0,5,2,3,4,6,1],[0,5,2,4,3,1,6],[0,5,2,4,3,6,1],[0,5,3,2,4,1,6],[0,5,3,2,4,6,1],[0,5,3,4,2,1,6],[0,5,3,4,2,6,1],[0,5,4,2,3,1,6],[0,5,4,2,3,6,1],[0,5,4,3,2,1,6],[0,5,4,3,2,6,1],[0,6,2,3,4,1,5],[0,6,2,3,4,5,1],[0,6,2,4,3,1,5],[0,6,2,4,3,5,1],[0,6,3,2,4,1,5],[0,6,3,2,4,5,1],[0,6,3,4,2,1,5],[0,6,3,4,2,5,1],[0,6,4,2,3,1,5],[0,6,4,2,3,5,1],[0,6,4,3,2,1,5],[0,6,4,3,2,5,1]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 1116960) = true := by decide
private def ptags_13 : List Nat := [0x456710004547100006806300038063, 0x454810004607100045c71000458710, 0x4608100045c8100045881000456810, 0x45c910004589100045691000454910, 0x458a1000456a10004609100045e910, 0x460e1000460c100045ec100045cb10, 0x4566180045461800569310005ed210, 0x454818004606180045c61800458618, 0x45e8180045c8180045881800456818, 0x458918004569180045491800460818, 0x458a1800456a18004609180045c918, 0x460e1800460c180045ec180045cb18, 0x45c520004585200045652000454520, 0x458720004567200045472000460520, 0x454920004607200045e7200045c720, 0x4609200045c9200045892000456920, 0x45ec200045cb2000458a2000456a20, 0x4566280045462800460e2000460c20, 0x4606280045e6280045c62800458628, 0x45c828004588280045682800454828, 0x45cb2800458a2800456a2800460828, 0x45473000460e2800460c280045ec28, 0x4607300045c7300045873000456730, 0x45ec300045cb3000458a3000456a30, 0x458a3800456a3800460e3000460c30, 0x460e3800460c380045ec380045cb38, 0x45ec400045cb4000458a4000456a40, 0x458a4800456a4800460e4000460c40, 0x460e4800460c480045ec480045cb48, 0x9ca220100569358005ed25800569350, 0xbce22010b4e22010aca22010a4a2201, 0xbd622010b5622010bd222010b522201, 0x82c8311062c83110828831107288311, 0x62ca3110828a3110728a31107308311, 0x828c4110728c4110730a311082ca311, 0x83d45110730c411082cc411062cc411, 0x83d6419083d6611083d4611083d6511, 0x82ce519062ce5190828e5190728e519, 0x829062107290621083d67190730e519, 0x83d682107310621082d0621062d0621, 0x82d2729062d27290829272907292729, 0x7292831083d6929083d492907312729, 0x7312831082d2831062d283108292831, 0x62d28390829283907292839083d6931, 0x83d6839083d483907312839082d2839, 0x5c38a0005438a0004c38a0004c382, 0x6db8a00065b8a0006d38a0006538a, 0x774000005540000033400000114, 0xff400000dd400000bb400000994, 0x133c0000132c0000132400001104, 0x15640000154c0000135400001344, 0x231400001ed400001a9400001574, 0x232c00002324]
private def c_13_0 : List Nat := [0x757cd17d0075d07c00cecf75750019c37b0019bd7a0019c1790019be780019bf1a001a191900197919007d7e1919007b787a1a1a007f1a7b7c197b007f80197f, 0xb17e0019c07d007dc4cd0202007d767ccc7d00767ccb7d0076c67c0019c277007c75b5750076777600b6b7b87777007dd27676007e77bbbc767600b9ba767e00, 0x27c78777a4544a09424b500807cb58000c9c8b500767cc78000197b767775797a027d1a276f120c07694eaf58a91f4c987f0002797776197b120c0704090e, 0x771902787c7d7a7e170c9e45838d1db600777a7c75807d02197b761a78797f3d276f7e17120c07611f4c9848528da233383e420358b5ca01621871548ba539b5, 0x75021a7c7a78790c6fb512273d7fb65da94d20086a487e170798563588b7c5012e9a943ab7007c197b767d021a777a1748277e5688281d18715f57ac8623b700, 0x22282fa36438af3c0d9c5d8db5c5012e669ab50002197876777d7a18436b9f811eb500197b767d027a7c1a787e17273d7fb5b648b72f8883337f007d7b761977, 0x27879767c7d7a7f37597e17838d1db50079197b76777d021a78120c077fb14ea44c35b57f001a7702787b1976757d7a7c797e17120c07b169214ea456881d2c, 0x182d628b8a341800751a7c8002197976777a7b787f37637e17120c076921af3c700d26b5333845882294ca0118656bb2293f81940002787c7a2f442e94940019, 0x2197b7a751a7d787c777f3759637e17120c0794ab611f4c8d333e45aa6a22af880d26964718c501446ca0170079757c19767a027d781a7e177f3759618d4233, 0xe273d840c001979787a7b767577027d1a070c127f635937176f27af694db6a24c070019797776027d1a757b7a7f5963120c07174e52ab1f4c96a22617007976, 0x1d49830f18ca0171305486a50617007d7c190760169218007d1a79757a767b0702787c19773252485c611f4ca2036387b12b2c0e0c45839d0a1700197a76787b, 0x127e00bd122a8212007619757b7a027d1a075248176f0d26ab1f4c871700787577077d7c807b027a761a7919325248179eab353b450e27a2035864a96a209d87, 0x172a400c7348329e61aa4f220a6a5c2b84047fc5016cb43aa03a007507787b19761a027d777a32402a2b841b7e74155462a88a237f0078757a027b19403c0d26, 0x787b027c7d07767919176d25324840730caa5a61b08e043a0076787b7a027d1a0775197932524817402a9e5c4c3a87960317007d7b021a757a0776197c777879, 0x3e2900770775787d7c8019761a02797b7a17250c3a516d3252488e041387262c1b8c42369da25a49b00f7fca011554688aa12929007d7c7b6072ad7f001a7a77, 0x7027877757d7a76191d615e453b5125700f7fa2ca033601876e46202b9b831e15851e00757b7aa2962654001a767a7707027d7c7b78176d2532480c2961aa9d, 0x513a293b459d5a5e611d54038720262b1e0e830f18ca016e71a8b25b17007d7c787a77021a797576521725513a293b5463326d48459d5a1eb01e001a7c7b8079, 0x787b0219790776757a403b3554036387982b3a00787c02453200787b024029007879023b1e00781a023518001a7807757a7c19800277767b7d7948523217256d, 0x27975777a76787b7d197c1a07173a2f251f45403b35a20336586364a9b16a0e273d83970f499d48c50116559048007b767d02787719715f46ac8b0b48001a, 0x45403b63590437af6f70ab61aa8d0a45007d1a754753001a757c5352001a77754d48001a78753131001a7802777a757b76797d403b35173a1f25486faba4593a, 0x4700a4982745007b7a76272700777c026d40007a7702253b007978771a75767b027d7a3a474d403b351745b16f27a9981f35001a797876757b027d7c19773a4d, 0x80ca6d005a60ad1161600007936100197b1111007d7c6060007d7c02615a007a7d7c1d1d007d797c5a590007894d007879763737001979760404007d797659, 0x79757663350017181e29323a31485253353b40454704379d4d591d27606d016e65462d999b4a1d007d1a4a4a007a762d2d007802464600797665650077026e6e, 0x8d403eaa5400787b7c3e3e0019757c141400197b750d0d0007827f007a75762b2b0007846300070c0c001a7d024c4c007a7d021f60007d79025c5c00078e3a00, 0x4141001975761313007f8231820007878200797c026767001a7702515100271c54b1ab5c80007d7a761c1c001d354704373a5c5a604c540c6331482b7f0d14af, 0x10100079026868007876434300271c72ada74b84001a7d4b4b007b7c7272007919750303001977750808007b757c7070007b197c0f0f007b7a7c282800787576, 0x84007d7a751b80007a7775202700541d172b1c27803b5145675c8240b013033a0300413e280f702b541d173b51457f5c0803846d016e43682dae85100300197b, 0x541d173b4051450c4d675c13b08270283e278097844952419d3fc5017255a63e001a7c555500406e5fa89f3f3f00787b3f3f007d765f5f001a7d7c494900078c, 0x7a7b75266e0079787536360078757c42420077757c6a6a00a99c3c5d007b78753c3c007d75765d520017543f3e1d9eab3d45007b78763d3d005c604c453f0003, 0x6d015f26158f86271f001a7834270019761515007a02302600207255a625001a7c025620003e541d276e801ba90c5cb11f0002777b757a7d251f20261ba91b00, 0x275f68a1ac2f2700771a502f007b7671270079197c0505007a7c022f25007b19760e0e0045521d17543f3e5d08843c4241486a1f03b167b00f28839749208225, 0x1c4798b0671f007b7c02730e007a7b022a08001d1754033e3f45525d6a0848844142363c1f0e0c2583050f974920a227c501165530030007903000197c161600, 0x7c6c340078797c383000777a7c22220040271d03080c0e17595aa39e372a0077197c0a0a00771a7c4f27001d03080c0e1faa595ab004373a1f001d03080c0e17, 0x79757c642f001f2a27220a6a037e081d173504378d4d3a302b5c9653386d01653e3f2d99a82f04007d02623f007b02743e00401d3438a03800787c44380077, 0x41c4798a36704001f40270a6a1d03080c0e172a04a32f3067982b82961331538d9c38c501343fb30400797c663f00220a6a7e3e433f2da8850b380019770b0b, 0x197b02120200220a6a0420514c1d03080c7e0e17521c479c88a3361f6d015f3e152aa88a2315007a772323001a02572a00676a343fb31f001d03080c0e171f27, 0x121563a113310202007a757c2c150079783912000420514c1d03080c7e0e176a0a22159e3741a39c2f3080531f026d1301883e432d2a85a10606001979060600, 0x4e03001d044c510247379e02000604511d03080c0eb05967aa1c02c5013f9ab40b02007a77240b00030e061d080c59aa1c30052f04207e5f3e2aac230b8f8a43, 0x437470530598d0e00020c0c00777576690c0006043747633a600b000304063b514d090002060600777a7621060002040400771976090400020303001a7776, 0x604370b18324d250e830b000604030c020b291e35184d3baf3c1b0e140f126d0165261346b281100e0077766b13000603040b184d60471607614b1200079107, 0x603b08101e3a5d520e0006030c0e2510059720083b60a412afa9141000797d755814007b75766f120003060488830f1000781a7c330f000304064d63180e0003, 0x12204d08070700060403670b0e3d2597200fc501550711a707000306020b6725970f141053800e261368439f954a0f000306a3972812007d757c5e1000040c0e, 0x2012053088257f0daf0f6d013e132a43a19f110100797d5b110004030608200e3d120588253f0f9a0f007a7c2e0f000406030e3d4da40808000304060b0e3d67, 0x205040103068801000127010001220500010a0200030406090b024d08601e010100094c180102000603040c020b0e3d419c805310140708]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 946323 1116960 autsM_0 autsA_1 autsB_13 specs_13 [] 8 8 255 63 244 48 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1116960 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_1 hmB_13 chk_13
private def autsB_14 : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,4,1,2,6,5]]
private def specs_14 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_14 : autsB_14.all (isAutWord 7 1832096) = true := by decide
private def ptags_14 : List Nat := [0x5e6710005e471000564710005e2710, 0x564810005e2810005ea710005aa710, 0x5ea810005aa810005e6810005e4810, 0x526910005e491000564910005e2910, 0x5eb210005ea910005aa910005e6910, 0x5e2618005a2618005ed310005a9310, 0x5ea618005aa618005e6618005e4618, 0x5e481800564818005e2818005a2818, 0x5e2918005a2918005aa81800526818, 0x5aa918005e6918005e491800564918, 0x5ed318005a9318005eb218005ed118, 0x564520005e2520005a2520005ed518, 0x5aa520005e6520005a6520005e4520, 0x564720005e2720005a2720005ea520, 0x5e2920005a2920005a8720005e4720, 0x5ed120005aa920005e492000564920, 0x5e462800564628005e2628005a2628, 0x5e2828005a2828005aa62800526628, 0x5e6828005a6828005e482800564828, 0x5a9328005eb228005ea828005aa828, 0x564730005e2730005a2730005ed528, 0x5aa730005e6730005a6730005e4730, 0x5a9330005eb230005ed130005ea730, 0x5eb238005ed138005ed530005ed330, 0x5a9340005eb240005ed140005ed538, 0x5a9348005eb248005ed148005ed540, 0x910620108906201005ed548005ed348, 0x89462010b9062010b1062010a906201, 0x94462010b9462010b14620109146201, 0xb1882010a9882010b4862010ac46201, 0xac4a20109c4a2010944a2010b988201, 0xac4c2010944c2010bd0a2010b48a201, 0xa4a220109ca22010bd0c2010b48c201, 0x99ca3010b4883010ad222010ace2201, 0x944e3010b9ca3010b1ca3010a9ca301, 0xace230109ca23010b48e3010ac4e301, 0xb20c4010aa0c40109a0c4010ad22301, 0xbd104010acd04010b4904010ba0c401, 0xac525010ba4e5010b24e5010aa4e501, 0xace250109ca25010bd125010b492501, 0xb2506010aa5060108a506010ad22501, 0x9ca26010b4926010ac526010ba50601, 0x9a5070108a507010ad226010ace2601, 0x94507010ba507010b2507010aa50701, 0xbd107010acd07010b49070109c90701, 0xb4928010ac528010ace27010b492701, 0xace28010a4a280109ca28010acd2801, 0xace29010a4a290109ca29010ad22801, 0x240000000c000000040ad22901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xcc000000b40000009c00000094, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x66c000005e4000005dc000005d4, 0x8940000088c000007740000067c, 0x8c4000008bc000008a40000089c, 0x8fc000008ec000008dc000008d4, 0x99c00000994000009140000090c, 0x9fc000009e4000009cc000009b4, 0xaac00000a3c00000a2c00000a14, 0xad400000ac400000abc00000ab4, 0xb0c00000af400000aec00000adc, 0xbb400000b4c00000b3c00000b24, 0xbd400000bcc00000bc400000bbc, 0xc3400000c1c00000c0400000bec, 0xcd400000ccc00000c5c00000c4c, 0xcfc00000cf400000cec00000ce4, 0xd4400000d2c00000d1400000d0c, 0xd7c00000d6c00000d6400000d5c, 0xde400000ddc00000dd400000d84, 0xe0c00000e0400000df400000dec, 0xe5c00000e4c00000e3c00000e24, 0xefc00000ef400000eec00000e64, 0xf1c00000f1400000f0c00000f04, 0xf4c00000f3c00000f3400000f2c, 0xf7c00000f7400000f6400000f54, 0xfa400000f9c00000f8c00000f84]
private def c_14_0 : List Nat := [0x5f87ce8830aade5a2548244561f00301821096800dc72172dc012e714b698750f8956e1f0003810b7a60025cbe5fd3020835f8025c86425325a0e042de9e009248e9c006138cd74d, 0x4d8116606020014aaf29ca800b269488006f3c861c200178dd36df004ba7730614f0e9369aa88013c994d0e8009751cd6706a3554520a4b5a454b6bd39b3266dc9dbf2870caa594f, 0x26ac5404b5500152aa2e124006d1faa5549324a81424522800b64352a243c4a39a6c0c3f0030986c4a0b196edf6405c3ae1659e102a4660b86c3f669f4dace67b41a32295120c60a, 0x33cb9073b9e30986c412811ca7a73ba1d27f63b2596cc66b387acf36b41a2455524cb64352a24c5221b160f004002a8b6a50f030de7318aa800d2612a492781b488c41d52abce457, 0x14290921b020003b2a0b98d02a4498a07e6d1f80052c22aca82e7840900a8e13ba4c1854001fca88024a4cf036202c8de0c52abcaa550010ca8891406d48540015164362c1e0a800, 0x438a4a80072ba1ce45004ba773c6130d88c57a395ece77c3a1f4eb7dbb1faee7f3bc7e43532001c3f004b9387c070fc012e9dcf184c36220c2b2d33810d8713b0f43a541fb14fe45, 0x9c8fdc2e922b19bec81f32d9804004ba773c6130d88bf020fdd2456332196cc1f4a9be482a38536032a810005f29ac92a622a8003c09241cca8006103dc23e2a3347c00708bc8073, 0xa68f986c4a05043ec6a332290ca0f8029b400234ce14a0fd1a8f491f0025c04611ac0800024ba81460f915d343a28100141a15103e00974ec3ec261b1278a2a0522714b022190814, 0x9525448551f800a65a45a0488550002978ba31828014d1f3d5e804a507c8aea763b5de3f708510a7c2795254951214d16540002414ba2a0029a371e102549b250c574bb4b1907e00, 0x1f4a8782470a5428533e22c9e6c005347e04a507c7c83421e82a543598a54551e154003e024a92a242a95400ae52148d600a68ec466e2a000094a0f8f9eaf42a20d087a0a8fdc20a, 0x83c7a6e3c12034de0d005347d40025283e3fa45186343a28c4014d1f812941f228f9d4ec76955de6c31078d63b2a1c5c273250c52c31000502c85388029a04a507c8aea763b4aaef, 0x8026ee48f44e7f08858061a010044e3d3700c3247339fc1a010580c120503008020f1e9b806192399bcdf6f67cbdc02007e41e3d3706c3a4b4100b845e374d804000103abc0200, 0x804013700b4dc6e4793fe29298fca24327a7498020095cdd853c7947e420192004012b9b80585319e391e5158ec6239198dc6802008f4ddc8f000b09e33c8444a170d87bca2310, 0x1b000e00d249e42c1f038c4014d5b87c001b48244561600174bca906800e2164181c00d38a4ea7a0400534094018b92741f00804014a00b4dc6ff8a4bce9369a804013769bfe5f32, 0x44928003f22b15e8f5039c9341d1497c6ca44583492584a86d124f27274f4ad0a024da961e8f4014d62114014d618fc0001021c062781b0ec5c9a1f0029a2e170029a3b1d8029a36, 0x628f494ae310752a060e2814250030001a07372b8a24d1a24cb61c539fd165901ab51c250e0000e6e2a850f47f3b16c881945819124d1a24c0c003e1b46855000d8f06e249603646, 0x392682e363c03c006b0383c3a173c0945c4d0e03c00bc5e9904a003581c3e6e0e1346893230953e7b21a9d020f95188140f000c896971280140a12807000010201de83e1f914a8f5, 0x2085946630625964853b82870034c9f46006004a8c4484d97ca6790480d64030007c442519188692a19000cc69353006800359888e954d1686c78190012091158ac00010201ca80f, 0x3818120a060c0f06e4dabce0230bc5c93160d9895c58448d49e6d3d0500c000603c6000a6b7c1e00a68f01800a68dc1400a69001200008100e06079c03e2b191ac683b144a8f052, 0xb45890160000c010206ce0321806c006f3c8a43490478a8640054aa0b6290000408f4030fc8a2314bd58a6f39874140c522b95e492c06d12511a9389e6d56a74f40e0d8000204, 0x451481a492c0d5407c4c8cc981249170ac8259854c6835c03824001a9389e9f199312e3500070a22d00188ca25118000c1b16b84460a061ad5e1d328943600030040870160c0de2d, 0x1824793786c02041f915c2f4628901a297a8683caf2f95d14880e0b4a07e4f0c0964d562cc20682c9810a8351ad41c0e00291283b18000360600810120a060c0dc9b5788d282d, 0x91e41c701907cb43001894168543054060000810360e3807c2012030c9a8d50d071b2db6f00dc003003880634359892a532d10916191329c0600a6b5c3800a6b58340041a102a10, 0x500e5c019d810e00b45a411e2a070029a2f058000c03970067604380c862073c07c6c2e15a6850c0609a00c0001cb8033b021c1a8d50d0727cdd6db640c009ecf00800008100c1b, 0x45024180b461cc10474a2c81a205280800015802178bd10820000155b740c000200dca0400004080400535cc0400005fe0300004072e9d810e0060503c168b0709d80be338040006, 0x5b02000010200c68d46a86838d8060c86207181e03e23110b92a9a0299c26a74016c0a0011ab5726132261683a02800060102351aa1a0e361b4dc0323520913a8ac3e07080146402, 0x408036a354341c6c369b8066f3801009058280e1039b88540d0000c02046a354341c6c1e03e1624828000302005a8d50d071b0da6e0186431038c0f023238ed2aaf4d0a4c257, 0x5008000308a15061405000060400809a8d50d071b0da6e018180904800020302351aa1a0e361b4dc030141a09190c40e300f8884a050001006010482c149b039cc582a4621c7209, 0x10fc0c000080e4001000080a0190804000103004014da7018000400c9402000101614050000407090280006d401008000401805aa1a0e361b4dc030080a09190c40e300f8884a08, 0x8000e050600c00030300830020000c02020f0040004019cc06000381016040000c0c027081c00080181c0600040103e08000040406028742e30040000c04628180002031140c00, 0x80806a5]
private def chunks_14 : List Nat := c_14_0
private theorem chk_14 : checkSymLeaf 480904 1832096 autsM_0 autsA_0 autsB_14 specs_14 [] 9 9 511 63 168 42 ptags_14 chunks_14 = true := by decide +kernel
private theorem solve_14 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1832096 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_14 hmM_0 hmA_0 hmB_14 chk_14
private def autsB_15 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[1,0,3,2,4,5,6]]
private def specs_15 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_15 : autsB_15.all (isAutWord 7 1031392) = true := by decide
private def ptags_15 : List Nat := [0x5a471000564710005e27101000f38b, 0x5a8710005e671000526710005e4710, 0x5a481000564810005e2810005e8710, 0x5e8810005e681000526810005e4810, 0x5e4910005a491000564910005e2910, 0x5eb210005e8910005e691000526910, 0x5e261800562618005e9310005a9310, 0x526618005e4618005a461800564618, 0x562818005e8618005a8618005e6618, 0x5e4818005a4818005e2818005a2818, 0x5e2918005a2918005e881800526818, 0x5e8918005e6918005e491800564918, 0x5e9318005a9318005eb218005eb118, 0x564520005e2520005a252000562520, 0x5e8520005e6520005e4520005a4520, 0x5e8720005e2720005a272000562720, 0x5e492000564920005e292000562920, 0x5e8920005a8920005e6920005a6920, 0x562628005e9320005a9320005eb120, 0x5a462800564628005e2628005a2628, 0x5e8628005e662800526628005e4628, 0x564828005e2828005a282800562828, 0x5eb128005e8828005e6828005e4828, 0x562730005e9328005a9328005eb228, 0x5e473000564730005e2730005a2730, 0x5eb130005e8730005a8730005e6730, 0x5eb238005eb138005e9330005eb230, 0x5eb240005eb140005e9338005a9338, 0x5eb248005eb148005e9340005a9340, 0x910620108906201005e9348005a9348, 0xa946201089462010b9062010a906201, 0x9c46201094462010b9462010b146201, 0x89882010ad062010acc62010a446201, 0xb9882010b1882010a98820109188201, 0x944a2010bd882010ad082010acc8201, 0xad0a2010acca2010a44a20109c4a201, 0x9c4c2010944c2010bd8a2010b54a201, 0xbd8c2010ad0c2010accc2010a44c201, 0xa48830109c883010a4a220109ca2201, 0xbd883010b5483010ad083010acc8301, 0xacca3010b9ca3010a9ca301091ca301, 0xa44e3010944e3010bd8a3010ad0a301, 0xb54e3010ad0e3010acce3010a48e301, 0x920c4010a4a230109ca23010bd8e301, 0xb20c4010aa0c4010a20c40109a0c401, 0x9c904010ad0c4010accc4010ba0c401, 0xb5504010ad104010acd04010a490401, 0x9a4e5010924e50108a4e5010bd90401, 0xacce5010ba4e5010aa4e5010a24e501, 0xa45250109c525010bd8e5010ad0e501, 0x9ca25010bd925010b5525010ad12501, 0x9a506010925060108a506010a4a2501, 0x94506010ba506010aa506010a250601, 0xad126010a45260109c526010bd90601, 0x92507010a4a260109ca26010b552601, 0xa49070109c907010ba507010aa50701, 0xbd907010b5507010ad107010acd0701, 0x9ca27010acd27010a49270109c92701, 0xbd928010ad128010acd28010a4a2701, 0xa4a290109ca29010a4a280109ca2801, 0x34000000240000000c00000004, 0x840000006c0000005c00000044, 0xcc000000bc000000a400000094, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x56c000005640000055400000334, 0x5ac0000059c0000059400000574, 0x774000005e4000005dc000005bc, 0x7bc000007ac0000079400000784, 0x8ac000008a40000089c00000894, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0x99400000944000009340000091c, 0xabc00000ab4000009ac000009a4, 0xbb400000aec00000adc00000ac4, 0xef400000dd400000cdc00000cd4, 0xefc]
private def c_15_0 : List Nat := [0x1a5b4db353bc00ef781d968003b8d43104262ccaa0b76bb8e27282b907c615a1300077310fd1105002b95e3478800f27c1a8c80032188c40032572bc683200414ee77003c4ee77, 0x2a82da8400fb4c540076bb8e440001dd66ef4434c7f04360a976e2200a80104361c854e1541b85400743a4dd04001ddfe7b188ca01018140c9835788605cb421221de1f59b3c16f0, 0x3c9e62a001dc62ff3d8c830f115288064c140b968dc399081688691a05000343bcd0006f1b050401400186de2b9b0006b82130007778bfcf70080c0a063119060b835263c1862a, 0x1f22c26d90408cccab0400220314ab6010305582000770e4422b1613378582a7a49a4a68189313aa812a7c94b74f08d3a003bb917a3e54000d04625b596e6a4e800d0315b274424c, 0x130c5569c3702554214a065163e252b16225073b1a24710800622c5a1d1b0303b2adce6e54000622333aac46003b8a03910153d24d258ac584c6818b7858b40a1d13a491eaa04aac, 0x262dc949f5e89410003b872202a7a49a4a6b11b6c3e68542547f158b09862211a2a936654a068328b1f12958b212839d8d02283800770e44054f493494d6236d87cd0a84a8fe2b16, 0x4991400121737542031c000ee3f134b25a409710842c32cb319a5f118006e3f618840008142216a26069001c003b8a054310e1a221157a45a4c2692820d63f5108db61f322841c38, 0x2384c9ed9260019eb0221140077040a01c23698b1687497cc26231249e4302a598e1ba608abd22f1a8dc723e45278bc8e5f2f32924131c00062c9528c08e0018b1d482f178022120, 0x2f91c60003b820500e11b4c62493c8e01645162d0e82e1f86124c60204c7cca4f93db2611127952483335c440018089ae22001dc10280708da631249e4700b228b168740c140bc98, 0x1c04d42035115598cd2f97924c60200c0077040a01c23698c492791c02c8a2c5a1d25f3098860604711141aa982b04c5ed92784c00771b9745e4700020500e11b4c58b43a130445d, 0x1dc07248441c100e36378800d09800ee03924220e08820141c003d1f86e08001dc50080700e490893c1e5129214a9a72b1300c00771883892790c020503f11b4c592f982d2622e, 0x8819cd4e64a1d40ee505000040a6f008007701820262269b78d06202b3846260044108234a868129974860d6861a9058423004410867353a5286b0d26830861a9058423000348022, 0x4a201029510080011042020301a05059465c1ba416a5b2b835dc0a000140ee81fad41a0f6f858011042020349535368d2861a9f12054519900e2374358d616613105a5e0532c1400, 0x4a87cfc090d399289932831caec3a83000056e1584e0c3e830000506370180027145b4db350bc00081428c0b04170fd6a28000240a0d083805c000c1706e8f5a968ae0d768a00110, 0x322fdb923178319d168c466371d8f09c3f223f4843499060014eae578846833502986c270034dbcdb322fc5f108a2122313890314eae578846833502986c0c0034dbcdb322fc5f10, 0x21a3d20b00080400771304c060801452266c0298a220a892844e2f0600220847a0a810180525040283536cd2861a9f11e53519905c238235cd617610305a0a0044109156f34db695, 0x3b80c263f3d1ac030683c261422378b8180f03b842c0083238f68d2f97996a615c2d28952903000770980c101819098d86b02831a6160695cde2e6e3745aa1138a9e81b432592e35, 0x980cd63f3d0602cd33418a2b160382434963285c4882558cd40ac1f01c0077831eda6628ac58d03f3d1ae0f09850312e073385c4883550cd40ac1f01c007770b88e2e35e8f82e00, 0x3b81dbc03518060c7b09860446f060681e8e2d8247a8a5d0f094bc5009412003bb78dea38341e130a3da34185a080247a895d8ec94bc50094180070b88daad7189412003b8060c7b, 0x5d37c768d0c81930c12805522ea09048007703b7806a300824f40f66965b83a581760c8e24accd0bb7012d745a468640c98601402a916484820003b924b63c5d83c006f381001800, 0x3d8a80ea36f024f449062cc1e1266a38b25d1d10144c55806c3af57b3ddf0fa7dbf1fafe081c974df1d8191a01001dc06093d1240ede518060cb33403d9a8e2c97474b031b702072, 0x7c3e492762431dd4bb4e0ec529b04800ee0600908e6b5691a00e00008300c145a1cda4dd038340c006e33cc607001dc180101820f47e2103d68c83a1d98eea2d01800770184c0306, 0x63a91729c230a57009001dc020303cbe60b40a1d0107a3f349ba7b5f1248860154c5eaf67bbe1f209643acbe3c63a708c9b5d0a40e003bad088be97cc0f7313a349ba60153d5ecf7, 0x1cbe60b40a020f47e3dc1d7c49220aa630912428f30b8602deb0d7b439ef0f7c175f20964294ec4863ae4769b5c0a412003bad088be97cc0f73183c26150b153d5ecf77c3e4be3c, 0x3d0600cb53421828051ab087a0e519385ef4052fc54ae578cd40ad1b0112203001dc060104908f418032d4d086088500f07840f5840b51815b8bf2c014005d66334be0b001dc0e01, 0x28140110423d054994d1fc341f0401400023bbfe212497810062102000f4880e00c007701bfe492c9781004020010858113d01000014ca683403000041203398040077018041242, 0x1808058501800073b81a120600018ef08038000805838180004830140002009dc1031022653419029246e921b27d0e4d7a24c541e78810007701004089a4c865108b1b2489c93, 0x1f8292685858e884c303000120801004143a289e130500f1f414003b81c0808048087e4951a493a504c0280004029ec080004828320900014029a050000a014c8240005008111808, 0x280410021c80400060102516020000c02780080006040387c060003008f40700014040949014000302020a20500018048802000060500a4c0600030100403018000e05008181077, 0x0]
private def chunks_15 : List Nat := c_15_0
private theorem chk_15 : checkSymLeaf 480904 1031392 autsM_0 autsA_0 autsB_15 specs_15 [] 9 9 511 63 132 45 ptags_15 chunks_15 = true := by decide +kernel
private theorem solve_15 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1031392 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_15 hmM_0 hmA_0 hmB_15 chk_15
private def autsB_16 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_16 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_16 : autsB_16.all (isAutWord 7 117536) = true := by decide
private def ptags_16 : List Nat := [0x5aa710005e4710005a4710005e2710, 0x526810005e4810005a4810005e2810, 0x5a4910005e2910005aa81000566810, 0x5e261800569310005aa910005e4910, 0x5aa61800526618005e4618005a4618, 0x526818005e4818005a4818005e2818, 0x526918005e4918005a4918005e2918, 0x5a4520005e252000569318005aa918, 0x5aa720005e2720005aa520005e4520, 0x5aa920005e4920005a4920005e2920, 0x5e4628005a4628005e262800569320, 0x5a4828005e2828005aa62800526628, 0x569328005aa82800526828005e4828, 0x526730005e4730005a4730005e2730, 0x56933800569330005aa73000568730, 0xa906201089062010056934800569340, 0xb946201089462010b9062010b106201, 0xb4462010ac462010a44620109c46201, 0xb9882010b1882010a98820108988201, 0xb44a2010ac4a2010a44a20109c4a201, 0xac4c2010a44c2010bd8a2010bd4a201, 0x9ca22010bd8c2010bd4c2010b44c201, 0xb5222010b4e22010aca22010a4a2201, 0xb1ca3010a9ca301091ca3010bd48301, 0xb44e3010bd8a3010bd4a3010b9ca301, 0xaca23010a4a230109ca23010bd4e301, 0xbda83010bda63010b5223010b4e2301, 0xbd4c4010ba0c4010b20c4010920c401, 0xbda64010bd904010bd504010bd8c401, 0xaa4e5010924e50108a4e5010bda8401, 0xbd8e5010bd4e5010ba4e5010b24e501, 0x9ca25010bd925010bd525010b452501, 0xb5225010b4e25010aca25010a4a2501, 0xaa50601092506010bda85010bda6501, 0xac906010b4506010ba506010b250601, 0xb4526010ac526010bd906010bd50601, 0xa4a260109ca26010bd926010bd52601, 0xbda66010b5226010b4e26010aca2601, 0xbd507010ba50701092507010bda8601, 0xa4a270109ca27010bd927010bd90701, 0xbd528010bda87010bda67010aca2701, 0xaca28010a4a280109ca28010bd92801, 0xa4a290109ca29010bda88010bda6801, 0xbda69010b5229010b4e29010aca2901, 0x240000000c000000040bda8901, 0x64000000540000003c00000034, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x564000005540000033400000174, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x7ac000007940000078400000774, 0x8a40000089c00000894000007bc, 0xac400000ab400000994000008b4, 0xcd400000bb400000aec00000adc, 0xdec00000de400000dd400000cdc]
private def c_16_0 : List Nat := [0x5925b319b442b5054e0783802b3200a9aa320700075805050005df05005b5c0f9400e2589390550c9000abacad3e930096973b5a009593943b590058595a0f58, 0x19b442b5054e4d073200464513ac00d158549406250f533296890e8809a9054219174666133200d15925324695ab1e056842173200a9aa18ab006966119500d1, 0x968b5a89540e882d4346ac130966a917052f440900d15a545c890e3291888b96534959b3b4b5c44ec52d804d2c097aa9230515422d005a9690d153492532acb3, 0x43d71544312d320081322d00d15849d6595c06092dd7b3b4b54e322b83070515314409008082343200d1585c06094959434695ab1e05681744421f2d00d15c53, 0x49597653cacbcdce2b7d500c66004ec4c7c65300b23f4e002d580630503000d1d60532441746d71532003205d149d62f1fd742174632006667681e460005d1d6, 0x36025539003c39a297363900a9aa3d7a2373a5a472287600d158d659939066d9d80f0caeaf3e8f5c696a1c67001114685c00d15b5c480f5447140f009093d158, 0xd1435a5848696a1e685f427d800506a9aa181800a7a6a83d8000d158594260770339657d002b632f2c6f60005ad15859124c6f179a0339025f602e5f005839a3, 0x44220d4f180e88180059255a18b319b442b55c6b6c1e399a77052b6f632c18005ad158591114399a5e2b5005838406075c00d1585903396539005a59185c1800, 0xd159a9aa3d085b45ab6a115a8954880e08003209d14959b3b4b52d30a9aa085b4d07842b188e2c0700d149b3b4b52d592b89a9aa3dc4c5d6d767587625197372, 0x6004e1f3244571039004e58327a0d259332004e5803230932002a16101800446103350916009fa0a13c090058064648160800d1580932074608160648070046, 0xa9aa3d4e58081816bdbe46bfc0c135769d9c1b93257372243000a9aa3d4e8a6f8e8d253293e3441b46e4239d9c3a08004e580706309408186f1f39325256512e, 0x605bcc3df152f440b000706bcc2c3e23a2a1001440600dae2010b7a0100074e06a9aa3d30c4c553c83a359b9d9c2573722406008a6f253a004e301f2a6f3000, 0xc34ec4c55366c80700058006000706050b4e17c4432dc5315344c810194c7a2305000b4e06051744421f17000b4e06071746b315b4dee0b6dde1b7dcb8db1700, 0xc34ec4c57a230b287e22838434300028b0b13e28000607c34ec4c543153a19107a76231729544f5a2e8384341900940a2900a4720b28b0b13e17007475290b00, 0xb0b13e3089312988190005c358194461039a0d45940cb0b13e7e7f30322d2b592e1670300005c31944325861039a0d305d4f4a312e146345005a1698993b3100, 0x384900051907c34e2d304f4a4522330b8c252c9230008384344500051907c34e582d94298c2c989992254c0d9a0302a2a338300005c358194461039a0d45940c, 0x30000530891907c34e582d940e0c879a2c02989991254c03a2a3383800c3304994290e883000053019c34ec4c5582d4f4a4522330b4b8c230c2c9a989902a2a3, 0x42cc0dcfd03b5094204f0b2e4a4900051907c34ec4c553582d305ac9cbcccf382c35876dd021420d3b504b2030000c029e3b0098993b3800c3306e384f4a4522, 0x21250d4c3b00b0b13e21000549301907c34ec4c553582d87596dc921cb4ccc0dcfd0033b5094204f0b2e4a200005301907c34ec4c553582d2c87596dc93521cb, 0x7070006432d4e071920153a2c1059070005c34ec4c5582d3049202b50454f3b9a36790e783c23034c2000a2a33c3c00c3302d202b454f5049074e580c790478, 0x1401140058440d322c0c26944b410b4a401414007f92217e912e2c0006072f1f6f200007592a194416015819000507592a8710bcbdbe46bf1bc07ac1351900c3, 0x131300bc46581a0c481a00061415bc46581b262c14000506876d1920142d582715461b262c19000c1a264126006f8a2727000506876d192014bce2153a2d0044, 0x1b460900010d580c0007062014197a2c1ab315b444b50132b658b70c039409b9babb5e13262b858634627e1d09004401583231714a912826000706606b6c9899, 0x59a932019bc46580b32257a2c230c1136640b00385756910e0c004c030b0b000b3871700c7b243c0b00228586340c00367c3c7b2e70220b0b000620090c4415, 0x3a6f8a93e2e367325808441b46e423090b5e0a2b52858634517b040300076f3839568d0a0a000236570b007c3c9c7b330900050620099a0b1544610103580300, 0x309bcd101104401000605031958044612611637679a081a7fb0b121097e89313388090011126b6c1c09000d251b4208000607d5d4580318d3d2040006192003, 0x20006071903012f2ad104460595110f6a02ab1e29470100060703012ad12f5a55540229a9aa3d050006070503012ad1044658671f2f1917089a37029c3c0200, 0x201033f010001c2030001b2]
private def chunks_16 : List Nat := c_16_0
private theorem chk_16 : checkSymLeaf 946323 117536 autsM_0 autsA_1 autsB_16 specs_16 [] 8 8 255 63 137 35 ptags_16 chunks_16 = true := by decide +kernel
private theorem solve_16 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 117536 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_16 hmM_0 hmA_1 hmB_16 chk_16
private def autsB_17 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6]]
private def specs_17 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_17 : autsB_17.all (isAutWord 7 244640) = true := by decide
private def ptags_17 : List Nat := [0x5e4710005a471000564710005e2710, 0x5a481000564810005e2810005e6710, 0x564910005e2910005e6810005e4810, 0x569310005e6910005e4910005a4910, 0x5a461800564618005e2618005a9310, 0x5a481800564818005e2818005e4618, 0x564918005e2918005e6818005e4818, 0x5a691800566918005e4918005a4918, 0x5e2520005a931800569318005e6918, 0x566520005e4520005a452000564520, 0x566720005e4720005e2720005a6520, 0x5a492000564920005e2920005a6720, 0x5e2628005a692000566920005e4920, 0x5e2828005e4628005a462800564628, 0x5e6828005e4828005a482800564828, 0x564730005e2730005a932800569328, 0x5a673000566730005e4730005a4730, 0x5a933800569338005a933000569330, 0xa90620108906201005a934000569340, 0x9c462010b946201089462010b906201, 0xb1882010a9882010b4462010ac46201, 0xb44a2010ac4a20109c4a2010b988201, 0xb44c2010ac4c2010bd8a2010bd4a201, 0xa4a220109ca22010bd8c2010bd4c201, 0x91ca3010bd883010bdaa2010b562201, 0xbd4e3010b9ca3010b1ca301099ca301, 0xb5623010a4a230109ca23010bd8e301, 0xba0c40109a0c4010920c4010bdaa301, 0xaa4e5010924e5010bdaa40109c90401, 0xbd8e5010bd4e5010ba4e5010b24e501, 0xa4a250109ca25010bd925010bd52501, 0x9a50601092506010bdaa5010b562501, 0x9ca26010bd926010bd526010ba50601, 0x92507010bdaa6010b5626010a4a2601, 0x9c907010b4507010ba5070109a50701, 0xbd927010bd527010bd907010bd50701, 0xbdaa7010b5627010a4a270109ca2701, 0xb5628010a4a280109ca280109c92801, 0xbdaa9010b56290109ca29010bdaa801, 0x34000000240000000c00000004, 0x11400000064000000540000003c, 0x1640000014c0000013c00000124, 0x1a40000019c0000018400000174, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5fc000005ec000005d4000005bc, 0x7ac000007940000078400000774, 0x9940000089c00000894000007bc, 0xccc00000bb400000abc00000ab4, 0xd0c00000cfc00000ce400000cd4, 0xd5c00000d4400000d2c00000d14, 0xde400000dd400000d8400000d74, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xefc]
private def c_17_0 : List Nat := [0x9dad4b1700a4224e17100718991119094f1100a410220818521800a4104e61510817991119094f170099983811005f6010116110006a6b22236c22006a6b2222, 0x4b001255701609494a009697494a984900172e1b4d3e003d10083a583b0011163b06091006004d4f233b3d3b007b7c3d3e7d3d0017242300179f1900179e1800, 0xd8d17c60d68dd7021e643a0017d9d2d5d3d47c00cfd07b00172e6b001106c3d9bfc59810d8be3b09c63e4b235f76c8606a00172a3f705509600017c75f004a4d, 0x7d098a70d76bd67bd87c0900090e8a090034627d003f12676200c0cf010b8a0b00113aaeb9c0cf4b603e23763a006a9908621118193ba04b234f5a123a816b7b, 0x24387024003d57393b0011aeb9c0c3cf7d0670816b3a00116a3a10aeb9c0cf0b7d3e810b006a99083a0b3b61094704028d3a0091924748934700111819a00b60, 0x64907001118190b3a1007613b08a009c147c2038b068e043e4b8123124f06001118193a0b10073ba0a1a26108607da324066776098e59033973641e090017, 0x143b0006151e7f3a0017a8390017a72b000647c0818a42047f6e2b1122129c0d1d5211000c1c2f4c120007c008afbd090b4bba110017bb0b0017bc090017b008, 0xaf093847674f040b0007c008afbd0947c11148c20b1b6b3eba700434670900070611c008af4722a5a62b39a9aaabac6b703a4d0e7f3b039302405b480022525c, 0x302940409550b00172a09000708c0af090b16a5a62b39a91138080084853845863800848546380007c008af090b16a5a62b39a9473b039302405b110007c008, 0x469941440861100220d0e9c0c1c512b000622674f04880d0e9c0c1c512a0006b9383b221511136c51140b881e0d83110006223815b93b5b0b881e0c82110008, 0x88390d2e0c5b57351100179b9c1b2e0e4d2e003d38b95c5836390038b9232a9403415c230008094204552a0038b902405b23000638b9224e3b112a234d2b8803, 0x3739813b000a3c56390011085d383f38003e5d7637380011086237230017b1190006071108cea4aecfc4cdc6cc5fcbc918180017ca180006b938111819a03d23, 0x574053388725367566780d20398a706b200006957120282c652000064e231108af19b2b3880d2e0c573553388736753b323200068c32443200806f3232000e7a, 0x772c000624880d2887367a0e5d550c6b9b24001108623f221e280067761e1e0011082a036778763687623a222400073424230011084eaf19b2b323322a030b94, 0x765d0e0b002024642a03409424000711203d23280d08131e0955702b0e16836d1424001120232420000624357e362c88283224000d830e59550c6b9b32002a40, 0x769402401a6215220b00d7085d0a6b7bd8d69a7c0f1a000611704a0f950a1a500a000f21500f0011203d23080d2824870b641e1409552b2e4a1c6d0b00282a0b, 0x7161b8a07000b61086776150a1b7bd87cd6d71e0e5e5a36644102940a006715760b22521e145e0a0f6b9a0a0011086215221500061108203d230b882a0367, 0x26718c2905560500060b6111080a233d4eaf58371936b287545eb33526070f0e6b8870023994687471952d1f29650a000687112381833971339589800c438f0f, 0xd267a0a000618057f280809550e04114a6e2e79307263251d640a000611080b610a093f2a5570880c0e829c0523793564131d526d4a0500063d583536795439, 0x7f0e8f2e020d61020017b50b000618056e7f08280a221e1209550e2b9c521d0a000618056e7f110a67764a310a000618057f286e080955040e0a0c122f616472, 0xae03000210020006081118057f6e0a233d4eaf27194bb20eb3b40bb6b7b8020c610d03020004039003000618110a234e056e3d274b08af19b2b3b40bb6b7b804, 0x10203550100080403067d0300050609020005060201010002c006000506086707050002a4080002cf0600030423050002b9040002]
private def chunks_17 : List Nat := c_17_0
private theorem chk_17 : checkSymLeaf 946323 244640 autsM_0 autsA_1 autsB_17 specs_17 [] 8 8 255 63 129 38 ptags_17 chunks_17 = true := by decide +kernel
private theorem solve_17 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 244640 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_17 hmM_0 hmA_1 hmB_17 chk_17
private def autsB_18 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_18 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_18 : autsB_18.all (isAutWord 7 1041840) = true := by decide
private def ptags_18 : List Nat := [0x5a8d5000524d50005e2d50005a2d50, 0x5a8f50005e2f50005a2f50005aad50, 0x5e9350005eb250005aaf50005e8f50, 0x5a8e58005e2e58005a2e58005eb350, 0x5e3058005a3058005eae58005aae58, 0x5e9258005eb058005ab058005a9058, 0x5e2f60005eb358005e9358005eb258, 0x5aaf60005a8f6000566f6000564f60, 0x5a906000565060005e3060005a3060, 0x5e9360005eb260005e9260005ab060, 0x526e6800524e68005e2e68005eb360, 0x5e9268005a9068005aae68005a8e68, 0x5a2f70005eb368005e9368005eb268, 0x5aaf70005a8f7000566f7000564f70, 0x5eb370005e9370005eb270005e9270, 0x5eb378005e9378005eb278005e9278, 0x5eb380005e9380005eb280005e9280, 0x5d0820004c0820005388200051082, 0x5a102000521020004a10200042102, 0x5b202000532020004c1020006a102, 0x643020004c2020006b20200063202, 0x64c020005d3820004c3820005d302, 0x6990a0006190a0005990a0004190a, 0x6a98a0005a98a0005298a0005d10a, 0x6e28a0005d28a0006428a0005d18a, 0x4399200064c0a0005d38a0004c38a, 0x4c3920006e2120006e19200064192, 0x6e29a00053a9a00064c120005d392, 0x4c3a20006e3220005d39a0004c39a, 0x5d3aa0004c3aa0006e32a0005d3a2, 0x64c320005d3b20004c3b200064c2a, 0x10240000101400000ffc00000ff4, 0x105c000010540000104c00001034, 0x10ac000010940000108400001074, 0x11140000110c00001104000010b4, 0x113c000011340000112c0000111c, 0x13340000122c000012240000114c, 0x135400001344]
private def c_18_0 : List Nat := [0x2a302a004d523233330022333300337b41437a330042447a3300326c28296d320027266d32005630023100327131307230003332723200568a5756000b0d5656, 0xf408d665c000f191b654000573e3f001c603d3e003d783e40773d003d3f773d00605c1c1c001c321c0031335757002a576c5700753b39746c003c3a2a745700, 0x756070077333300779977003f3c3a128c74988b0f8d6699006d8d9798008a4897003c3a46748c003f5c656d8b77008a8c6d006c4665000f7d46181a6546006c, 0x7b4d0080818240007d7e7f3b0040753b397439002a1c400f8d66400031222a753b397432004d52222200329a7c227b220042447c7c0041437c9a00333d079900, 0x86878807000756760603480b0d580300030c580300375e2b2d5219598658540d504c2323008e63528f5d5200206a6927520010181a6710000756767d9a7c14, 0x668d10008f5d0c00191b6707009a7c147b030039225603074d1c3002020034065107003922563b7d7580403083841c14854d730637105e23742c710389190703, 0x567d03760e078d101000567d0e8e0c10970b0d580a785f08054b5b1f10003d0e10371478100037205e5b2d1400761010000e6414107b41437a100044427a1417, 0x32560b0d0a7d58063d7860030e736c0f100037754b0e1f075b5f050e0032023d605c22567d3b037673107580376f782d0a4c206a27296e02000b0d0a580a003d, 0x3e10567d030214733c3a467417003e380678374b1f14115f056a26286e1400075b5f2e1400567d034d763d100032026d8b3e652256107d4d033d760200026d8b, 0x37d0f0033560300020331223c3a2a740200023e03223c3a128c74988b0f8d6603003e02567d03108a8c7398110703003e10560b0d580a0678170810000b0d58, 0x170a0470150033030b0d580501047204008d5a458e901700618d15003f02778a98071116551545246b26286e1100333f0d0b181a471200333f0d0b191b471000, 0x79361e4a0c00330b490d53360a1d790c0099335703770b0d58108d8e0c1505700a630945141f6b27294e090033570b0d585f630509087009003399571015915f, 0x11098b450b0d58104e28151705700a1f63150033110d0b4e49105f5a0a351e79170077570211098b106b6a2e612f2d4f1500339957110b0d581070055f5a0c35, 0x3303090f3f77120b0d580a0678080e45176b26284e0600333f110b0d09181a4709003303577711098b0b0d580c14451517266b090033100a1f631700995733, 0x5a2f4f2d086b257b13011d79621e9396950100033357997702067010120b0d580561042f4f2d086b5a257b210149682b010033579912067004450d0b26284e08, 0x3013f07010001030216010001095001000198030033995777020f0b0d105892941206700504615f]
private def chunks_18 : List Nat := c_18_0
private theorem chk_18 : checkSymLeaf 480904 1041840 autsM_0 autsA_0 autsB_18 specs_18 [] 8 8 255 63 106 36 ptags_18 chunks_18 = true := by decide +kernel
private theorem solve_18 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1041840 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_18 hmM_0 hmA_0 hmB_18 chk_18
private def autsB_19 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_19 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_19 : autsB_19.all (isAutWord 7 1040032) = true := by decide
private def ptags_19 : List Nat := [0x5e6710005a6710005e4710005e2710, 0x5e2910005e6810005e4810005e2810, 0x5e9310005eb210005e6910005e4910, 0x5e6618005e4618005e2618005eb410, 0x5e4918005e2918005e4818005e2818, 0x5e9318005eb218005ab218005e6918, 0x5e6520005e4520005e2520005a2520, 0x5e2920005e4720005e2720005a2720, 0x5e2828005e2628005e6920005e4920, 0x5e9328005eb228005e6828005e4828, 0x5eb230005e6730005e4730005e2730, 0x5e9340005e9338005eb238005e9330, 0x910620108906201005e9348005eb248, 0xb1462010a946201089462010b906201, 0xb9882010ac462010a4462010b946201, 0xa4a220109ca22010ac4c2010ac4a201, 0xb9ca3010bd8830109c883010ace2201, 0x9ca23010bd8e30109c8e3010ac4e301, 0x9c904010ba0c4010ace23010a4a2301, 0x9ca25010ac525010ba4e5010924e501, 0x94506010ba506010ace25010a4a2501, 0xa4a260109ca260109c926010ac52601, 0x9c907010ba50701092507010ace2601, 0x9ca280109c928010a4a270109ca2701, 0xace29010a4a290109ca29010a4a2801, 0x13c000001240000011400000004, 0x33400000174000001640000014c, 0x7740000056c0000056400000554, 0xab4000009940000089c00000894, 0xbcc00000bc400000bb400000abc, 0xcfc00000ce400000cdc00000cd4, 0xdd400000d0c]
private def c_19_0 : List Nat := [0x7cb2f00bb797af000840201636f0476004046b5f2cb002bd85ab403f7a9e000a14543f002058c00339f6fc04288b62003f8030600cbb19b3, 0xca2644174e80449c4c5627400c1092396d95840017299591394ecc1574371bcac406806af07e3018b1b2640337e27940025f7af0002314ad, 0x54ae32a0015abccdc070a002063a961828500ec2c10e2a04e04bc25c0a0060109042004902000102455f1403b60821dd801822c5e8938690, 0x6a289b6cfa34ea743c6ad47ae73e140199e53c16e35831f3e00ccd23788c0130ad5e1090e800a0ad5e0ee2b79635844859556c9b2aac4980, 0x349e91c456d2a6985403340ca7b14401995288191500cedce244cd9a4f48e26985403335428a8260198540c90b1c888ac2140028a0a019bc, 0xefe7c7af7f151e9c4d2e0c2c080067bfeee54002b375c38ad583ec905523911b6819556240005663b336cfa34ead678a9090e80332b1099b, 0x7338a0f008d2540e0040bb739da4a14540400cd79e08f9e4b1030086837038100ccf0478d4784003d4abae3c00a21224981401985214c8f6, 0x738ba76e10001792c40c0d682090738ba76e1c0336b1042716dcb4786779dd82f4199700c0076a204db08182001b6e7127e1038f0e03193, 0x6614a813c0b9ef73b8d0100cc28a2a04b9e5dcfa45ea4100300041950200087078daad1a3a7666c8c180022024db40c30db60c00c1004209, 0x667820008cf784000c26e08001ed08001056668180020d9859ce4f025e080330a8008100c808100042a168100800acc189724cd274410003, 0x80414c020018504701000218080661434e3c7d786001499b0c002020c9420008081a60e00383a40c006049c380041498600100db0800205, 0x7]
private def chunks_19 : List Nat := c_19_0
private theorem chk_19 : checkSymLeaf 946323 1040032 autsM_0 autsA_1 autsB_19 specs_19 [] 7 7 127 63 82 20 ptags_19 chunks_19 = true := by decide +kernel
private theorem solve_19 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1040032 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_19 hmM_0 hmA_1 hmB_19 chk_19
private def autsB_20 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,1,3,2,4,5,6],[0,1,3,4,2,5,6],[0,1,4,2,3,5,6],[0,1,4,3,2,5,6],[0,5,2,3,4,1,6],[0,5,2,4,3,1,6],[0,5,3,2,4,1,6],[0,5,3,4,2,1,6],[0,5,4,2,3,1,6],[0,5,4,3,2,1,6]]
private def specs_20 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11)]
private theorem hmB_20 : autsB_20.all (isAutWord 7 1149728) = true := by decide
private def ptags_20 : List Nat := [0x5e2c50005ecb50005a4b50005e2b50, 0x5a4d58005e2d5800569350005ed250, 0x5e4e58005a4e58005e2e58005ecd58, 0x5ed260005e3060005e2f6000569358, 0x5e3068005a4f68005e2f6800569360, 0x5e3070005e2f7000569368005ed268, 0x5ed27800569370005ed270005e5070, 0x62182000421820003a18200569378, 0x4c3820006b282000432820006a182, 0x4328a0003b28a0005c38200054382, 0x5c38a0005438a0004c38a0006b28a, 0x3a19200065b8a0006538a00064b8a, 0x5c392000543920004c3920006a192, 0x4c39a00065b920006539200064b92, 0x6539a00064b9a0005c39a0005439a, 0x65ba2000653a200064ba200065b9a, 0x64baa0005c3aa000543aa0004c3aa, 0xffc00000ff400065baa000653aa, 0x10240000101c000010140000100c, 0x1124000011140000110c00001104, 0x132c00001324000011340000112c, 0x1cbc00001cb40000135400001344, 0x1ccc]
private def c_20_0 : List Nat := [0xe3550b0602a2728a438d062500300b572f1a34018523052a180152b58355009b3a8523f5c2a3286109f009e6a328610d4011d3d6a752aa7, 0x12020c2867438076f1e960c01c3974582809a9ea1f180d8840600205201820064cda110c01ab66e44280081ab8508012254c183004e501a9, 0x41431518c4c199f46902000a6020009157b008022515ec8204007c9963c047943c003171c2862a111a11e6180c0018287124c580891631d, 0x1056983625c3d234241807cfe01b12027d10e00707127018002081000e24e02000c2862a3188246a440114780800c146aa1020003171e40f, 0x20502c408006080920200282025c28007342800a1020006080850a0094d425c2800208286]
private def chunks_20 : List Nat := c_20_0
private theorem chk_20 : checkSymLeaf 946323 1149728 autsM_0 autsA_1 autsB_20 specs_20 [] 7 7 127 63 41 16 ptags_20 chunks_20 = true := by decide +kernel
private theorem solve_20 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1149728 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_20 hmM_0 hmA_1 hmB_20 chk_20
private def autsB_21 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,5,6],[0,3,4,2,1,5,6],[0,4,3,1,2,5,6],[0,4,3,2,1,5,6]]
private def specs_21 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_21 : autsB_21.all (isAutWord 7 1112496) = true := by decide
private def ptags_21 : List Nat := [0x5ab350005a9350005a9250005ecb50, 0x5ab358005a9358005ab258005a9258, 0x5ab260005a9260005ed060005ecf60, 0x5ab068005ecf68005ab360005a9360, 0x5a9368005ab268005a9268005ed068, 0x5a9270005ed070005ecf70005ab368, 0x5a9278005ab370005a9370005ab270, 0x5a9280005ab378005a9378005ab278, 0x63282005ab380005a9380005ab280, 0x6cc0a0006328a0006dd020006cc02, 0x6dd120006cc12000621920006dd0a, 0x6dd220006cc220006dd1a0006cc1a, 0x6dd320006cc320006dd2a0006cc2a, 0x1a94]
private def c_21_0 : List Nat := [0x249c10400420400a9147a020062280800420401020e5080d6694410071d7403ed515b9d01e71dc9c03179f780c7279e, 0x10065bbc40031030134ae10400405c3c401d043103011084002821d02003b6e50301d0550ed0c0411d028030338a3d02, 0x30812810040ea0c00811040045c400108200504101c14500316a1c5009187006b0b36b18030eac6016105004c186af, 0xc1181]
private def chunks_21 : List Nat := c_21_0
private theorem chk_21 : checkSymLeaf 946323 1112496 autsM_0 autsA_1 autsB_21 specs_21 [] 6 6 63 63 37 5 ptags_21 chunks_21 = true := by decide +kernel
private theorem solve_21 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1112496 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_21 hmM_0 hmA_1 hmB_21 chk_21

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_18 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_19 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_20 G hModel
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_21 G hModel
