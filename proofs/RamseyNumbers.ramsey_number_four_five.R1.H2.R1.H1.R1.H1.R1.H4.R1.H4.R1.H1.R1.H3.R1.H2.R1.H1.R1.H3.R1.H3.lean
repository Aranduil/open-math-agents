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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 946323) = true := by decide
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 480904) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,5,1,6,2,4]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 1006240) = true := by decide
private def ptags_0 : List Nat := [0x1402d48b1800f38b1c00f28b0c00f28b, 0x526710005e4710005a471000564710, 0x5e871000568710005e6710005a6710, 0x5a481000564810005ea710005aa710, 0x5e6810005a681000526810005e4810, 0x5ea810005aa810005e881000568810, 0x526910005e4910005a491000564910, 0x5e891000568910005e6910005a6910, 0x5eb210005ab210005ea910005aa910, 0x5a461800564618005eb410005e9310, 0x5e6618005a661800526618005e4618, 0x5ea618005aa618005e861800568618, 0x526818005e4818005a481800564818, 0x5e881800568818005e6818005a6818, 0x5a491800564918005ea818005aa818, 0x5e6918005a691800526918005e4918, 0x5ea918005aa918005e891800568918, 0x5eb418005e9318005eb218005ab218, 0x526520005e4520005a452000564520, 0x5e852000568520005e6520005a6520, 0x5a472000564720005ea520005aa520, 0x5e6720005a672000526720005e4720, 0x5ea720005aa720005e872000568720, 0x526920005e4920005a492000564920, 0x5e892000568920005e6920005a6920, 0x5eb220005ab220005ea920005aa920, 0x5a462800564628005eb420005e9320, 0x5e6628005a662800526628005e4628, 0x5ea628005aa628005e862800568628, 0x5a6828005e4828005a482800564828, 0x5aa828005e882800568828005e6828, 0x5e9328005eb228005ab228005ea828, 0x5e4730005a473000564730005eb428, 0x568730005e6730005a673000526730, 0x5ab230005ea730005aa730005e8730, 0x5ab238005eb430005e9330005eb230, 0x5ab240005eb438005e9338005eb238, 0x5ab248005eb440005e9340005eb240, 0x9106201005eb448005e9348005eb248, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620109146201, 0xac46201094462010b9462010b146201, 0xacc62010a48620109c862010bc46201, 0xa18820109988201091882010bd86201, 0x94482010b9882010b1882010a988201, 0xbd882010b5082010acc82010a488201, 0x9c8a2010bc4a2010ac4a2010944a201, 0xbd8a2010b50a2010acca2010a48a201, 0xb50c2010accc2010a48c20109c8c201, 0xace22010a4a220109ca22010bd8c201, 0xa48830109c883010bda22010b522201, 0x91ca3010bd883010b5083010acc8301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xacca3010a48a30109c8a3010b9ca301, 0xa48e30109c8e3010bd8a3010b50a301, 0xa4a23010bd8e3010b50e3010acce301, 0x920c4010bda23010b5223010ace2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xaccc4010a48c40109c8c4010ba0c401, 0xa49040109c904010bd8c4010b50c401, 0xa4a24010bd904010b5104010acd0401, 0xa24e50109a4e5010924e5010bda2401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xbd8e5010b50e5010acce5010a48e501, 0xb5125010acd25010a49250109c92501, 0xace25010a4a250109ca25010bd92501, 0xa25060109a50601092506010bda2501, 0x9c906010ba506010b2506010aa50601, 0xbd906010b5106010acd06010a490601, 0xb5126010acd26010a49260109c92601, 0x9a50701092507010a4a26010bd92601, 0xba507010b2507010aa507010a250701, 0xb5107010acd07010a49070109c90701, 0xacd27010a49270109c927010bd90701, 0xa4a270109ca27010bd927010b512701, 0xa49280109c928010b5227010ace2701, 0xace28010bd928010b5128010acd2801, 0x40a4a290109ca29010b522801, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xb4000000a40000009c00000094, 0x11c00000114000000c4000000bc, 0x17c000001640000014c00000134, 0x1d4000001c4000001ac00000194, 0x5640000055c0000055400000334, 0x5a40000058c0000058400000574, 0x5ec000005e4000005d4000005bc, 0x62400000604000005fc000005f4, 0x7940000077c000007740000062c, 0x7f4000007dc000007c4000007ac, 0x85400000844000008240000080c, 0x8a40000088c0000087c0000086c, 0x904000008ec000008d4000008bc, 0x9340000092c0000092400000914, 0x9740000096c0000094c00000944, 0xadc00000ac400000aac00000994, 0xb3c00000b2400000b0c00000af4, 0xb8400000b7c00000b7400000b54, 0xbbc00000bb400000bac00000b9c, 0xc1c00000c0400000bec00000bd4, 0xc8400000c6400000c4c00000c34, 0xce400000ccc00000cc400000c8c, 0xd4400000d2c00000d1400000cfc, 0xd9c00000d9400000d7400000d5c, 0xdf400000dec00000ddc00000dd4, 0xe4c00000e3c00000e2400000e0c, 0xe7400000e6c00000e6400000e54, 0xeec00000e9400000e8400000e7c, 0xf3400000f1c00000f0400000efc, 0xf8c00000f7c00000f6400000f4c, 0xfc400000fb400000f9c00000f94, 0xfd4]
private def c_0_0 : List Nat := [0xe002dfefd4870001c316f11a8a5e28356dc5003514a8a09c4f8a00228bdad131af1000d76c9178600dff053c416bb648bc2006ff801fe08017abf11f000102822637e0050298a1be, 0x16816886fa8e18351f44e0673e38014069356fb8a90e3341f8b6228255bc500229200d683f55a324444f8c00e296910dfe271400d27e8b523c46ff1400f173f0a3dc0e00038a9e, 0x56b7cb5240984179c4007188bc46b8b788004f335a635399d23ec510f1800a0349ab7dc54f3378fc6e437c6b1f1fa6203c50016922fde40014069356f93ccde371e48fd1aa45bfc7, 0x6a2a352b15f6a75aaad66af58a980271a3d8e934fa5d369001409ff280147a8d4ac5399ecea79c90071b8e097f3dce61d8772000bc5b08f8e000984179c6007154069356f94dc4, 0x3835b4a0073bc4d2b3181d13cd302d6800791b35ab2004aa814dbe351a4eee778a58f3c0e2c7b89c8652b68f7dc5e8793b0d172b4953add754357228cabcd32a1cdd158005053957, 0x7da653716d40011e3046a85cb0b304322c386b931ac407da2e3cd30c93d3da700341420548a7948fb27965aef82169400d050d66b46a59e9624303a699a605ad000607452698002c, 0x69c8f4e87d2802191de00b8b2d76993f88001839e1a63d3c761889e0001f6d52269c00a1468c11fa58f69d2c3686374c69b4f335f6193021e2ba5000c34ba7d469c008f46c7a4687, 0xd2f134e5f327162d1d4472c00f98f1d78a007dc80efc400154b4dcd2801a15ad2accd46973bc52c3666b2caafbd39923d0c8ea22b40068695cf0d31f1070966bc489e2c6b1319653, 0x6af1489d100240a68273a512b25e800398544820f8ae84a7379cd32273ddc8436b579a0025955abcf001ac92e7e70039883e246509cd0047df476e6000eea619a5780b3351a5cecb, 0x638726c006db70add200256b033ad1dcd46978a586ccd659234bcbe269cbfd1327164f0c4469401cde8f48aa9174f14ee43223699e4ae88039bd0e290c89cf6fb3ca9d200210dbd0, 0xa31e6947a8d4ac57d9cdbe75709e5c67b729fdce8174bc3a095414e4d000253f1b0dec2bb5e1562a6c344900a6ade000114ab062a250a07984ab897105aa46983ba6009b4df42c6, 0x9a3044a14612ae250b1687948d3e203a6800be044ec9c253a0d97b9b5e8fc6f9f89668c7d0cd000aa5f09984ab154fc0011361faf336e9cd0deaa5f09984ab154d800113b1dd2a25, 0x255e40076741b0ef34530ccfc961b3cb97365c1a8d2cdbc00148d311835572405cd8007608cd26d40bef2795969a0018cc712d000157a112a88e8a31b26c00089f8ec954e129d06c, 0x4df12f400d2acd1f5818254675a3ba5a1979e2b4cc69b3f279810510de401a559a3d2d0cac0c12a33ad1dd17c4215e4b2dc484024876bc802b0364a8ceb4774f337a49002c013978, 0x468c11f79bd45af699e2cc51640be1f949cbe6461157900659704a30b2f960011875559600302008a06c61581dbe003888be2b4d307e82dec017a30269cbc4d422ef40085c726287, 0x869a8c6b3bd7492dc0866945d58005e9cf0d31c491d0c1c6974e8791b6d23d2005ecb2dc7c14c9e9c520174a00699249f7b7c5ec00cb6e95af6001b0b2257a00256b033ad1df4ab3, 0xc5f279557bc91d56264f290937900560223350d02fb8be4f2aae955509428ab1c5e6f642e202a46db48de4010c8ea21bb7b2b3c6f60073c34926369c74b37900256b033ad1def2e7, 0xe939de37b34bbba62030712620cea372f20025151a8fa21f50010c8e83111a7e2f4c0025a05f717c9e555cd467775ee1a63d3c7419d2002305ec16a2191523bd802b01119a86817d, 0xeb8039e9129a09aab1739b7abd6002cdd218ea8008b343b8452a1612831551d10414863fe2c366291178d5b91316f48015808d02fb8be4f2aae9519a84ef34bc921561612f015436, 0x36129d0b20bf6801cf5076401d6ecf5801d9699fc93ce6aa7bb1d90073fb26d3fbe7a8cf7710d066c7d76401d76ac79f3d83592563d90015509d5ec0034e5542751dc8336351f443, 0xef80154db0577800a1eb773ba00ee285384823f6d54dd69828fc7f8015106095977000a14e7649047edaa9bad33f1fc93ce6027813d88077000904894d049e73f6a006d25f57b600, 0x8288bc3e355778280a48c8fc800f10afc600744606a2a89788011261853c20022aae817dc5f279557178b585ddef77fc000efc323034218fe63df001047ddf98c4d2ddf000f86b31, 0xd254fc95daf2848b794ab56c054487953f1e351a4a0e778f0b9079e40008a4667f9400452337ec000b0576bf5f005e6b011a05f717c9e555d2a779a355b445e92afc0e78699cc643, 0x177a80055502cfd21f8b4a513ea00278cece238b9baac8b21c3915f48023cd3f387fd09ef3800a6638f7a001028b13ce2e7f38008d6050157cc00ac046817dc5f279557d0ec28fa2, 0x271ee02bc81073d8006fb7866479033485028b1c51ed8749b8c515f5803cd1f19253d453f5a79bc0bf50012253b04a9be9e2102e53eb0047bced3f54a9be9b81458e2e7339a19cb3, 0x2aa4940b36ea2459168ab0439ec0039e3c1f81458e3ef007993dedf615567ee73c791e1f8b7b000940ac93dc00f3244a69e05fb3da00f62512b25f6001cfeb1949648334b2814cf1, 0x8b3377c71203b2026ef3803d2902a28166b819bcc6494f3b388e2e6ebb4128660f9c01e6f57b7d867342e140b319bcc64948f79c42cef48ba4116217a401e6f6b4d3decf7a512b25, 0x231149be52a939aa4d001509ad426803d2544879c6245237963c553439fd4ce208b62de900298d3be78c083e9b5b480387980fa801e948151a7e72a9a13def4a2542b2079190d302, 0xc5f2795574af91435d22d7abfc8489563ccf1d99ca961739357ac2388b5bc9291bf8286e60ab001e91309578c126a795867347a99e3215ba09a00198b1d3ea001356c67347949a00, 0x81177da00299a3d5ec0019c9fe569fa800acac0452ae74f0981d1e6988b91e410c14ee815efa400bf38b09888cf2000fc735e9c584c44688633c8005e6b011a06876147d1692a77d, 0x5ea04f6d348741bec21922248ac007b3d05381478bbe8002b2f35808d0343b0a3e8b4953bee2f93caaba57d26a33b3fdaa124a91a60ef4802ae67a151064e81451abb5e48fb3d11e, 0x9202940ad2c719e3c6000255a9f0a15de3e8000c879248722af20019ab122906ab7cf63273491115800256b011a051efb8bd0f2761a2e5692af53bcab3d2d53ba86bb5ef439d3c26, 0x48a4104df268c8791fac001cefd4424c16e66aa782c96b0281e28a273b5f857f480142334ab9eb15eaef194d40a3e8761a2a9e92b0004ab9d43587b0cd58803daf1f8e6445e7d0df, 0xe9a2040dce2247a600ac718ee9573a99ab3448a4c1cdaef3713c2fef8b7d8003b8cd4cd59a039b49e22f18009573ab14233ac2b96a274127bd226e329ab000508cd2ae7565617be9, 0x672ccd26878fcc00d8688210dcc6f0bc870df980090476c7c8004015c2fe2001c10a3bf00022016b0f7803d958e31dd2ae75674d3c26072ad60fb1c220851df6800eeac242ac2ce6, 0x72c2c5ed3457303ab831713ea586dfd8004b2abefea003b3a0ef34531f92a368939617f4178fda7cc457d0009f67074d3cc59a2860d3fa000ec4a741de68a63f254dff2f98ac6c2c, 0xe3255ceac4f7bfe28b48acdb84766b6cb1f3001ddf69cf82adb890803789476bc3a3e2aaf9fd3e200fa1de68a6199f8ec95fb259e5f79b2e0d06966fd0002f73c34c643997dc0112, 0x19d60229573ab111ef732787096183c567c66b9edf7a7314c78c004a9df89a7314c78c004ab9d59583bf1bd9edf992060b3fa3ef4ff1443992cf19898ab00048a4db9f4007b7d958, 0x7e5e4b0ade384034098ffb0015808a55ce33e322d23f4599208ecd6d9638c0019f1bd8d06e713e1c60071ab0114ab9d20054f12060d26f2cc5ec50847e48434b1ee62f17d98bd800, 0xbc802b011e3298eea0e3939f8f6f6255cefd409eef2df56fa046bebc802b011e3298eef6f6255ceac78a58f2e67e222f2df56fa38fc70056023c6531dd409573a4526d07b3f5007b, 0x255ceacac0478ca6501dfd979682400adf4f0bf8e8f440b58ad2081ee48050039c5ee64b1ede2d72777dadc7007b2b17948016c09ebc802b011e3298ee9573ab2f2885839bd27b, 0xd3d60ef592411142f16bca846194010d3f0130864009502c79ceac4f69ceea108d62b3a624111e2b395138869880b38c379002540b1ed39dd421173ab140df17f1c868f8fb142158, 0xe269c44994db4cd67e8b300e221825280005bc865a749509dcfd000c800235011b2b43b0a452401a1a468a9000a3e8691480058aa538d1ec69149a7d2a9d4ba6d329000bca540b1e, 0x4a8163ce756285a011a852190ca0801a3e980ec0694805312060cc5995696006bc08834a006876148a40012a058f066949ed39dd42d008d400ccad0ec29019002540b1e73d254277, 0x4a8163ce7a60bc870e3b41488225306400194a8163ce74f52cef4c1790e1c768291136a68c047a42d55d2c00775625698485336a694c0047998ce25751b4dc4948db636a60013c19, 0x137220be410d3c0019198152ae73bd2d4d4608d015d7dc5f2689caa1538006b13b4e96004a8163ce7a5d2542770cb4cd67ea688581e41306401054ca6e091638d34014ba4a84ee19, 0xc5e8793b0d172b4957a9d76bda34f34c4c815eec400271dd609ba30053832334a8163ce7562982340a3df717a1e4ec345cad255ea75daf53c775813936f2004eac05b5800279a622, 0x228edc6ad7b4e27210034eac1e6a0bac5ade4948e5a963ccd60dca9dcf27b06007184e3bac2b9ec4de38013cd3409d17bc10f9ce04994c4678c00bcd38329502c79ceac08d028f7d, 0xa4d2190ca0841a1c8c39d360c0053478ca1d790e12ccc859a350b383000e8525986400ac4ab9c0b1e0cd3af3b1e3c193cd311a04e8c5e09cc0a0056255ce058f0669d79e3ec46627, 0x8334e6aa6501dcd14e1391476eb56bd85a100333a3e65830000a119aa80d0a63bab2a0d0665205aca758400c8c8fba0cb4e000155833240c198b3344d400114ac780aac0ca986750, 0xd868b95a4abd4cd0672eea1a758f285942e63b8b74ecee941800055612542f6afd849ab05e9c75000830169cd30ca9866a14e126f20002cd54ca03b9a142ae13d3800958f0155811, 0x737492cb38948d0f4c002563cd3509df4f4c2181538673441af134e941556224df8609e3372a9fc0abc000ef064ac794cb3241111d05895e2f0004ac780aac835e68147bee2f43c9, 0x2ab1a74c19915c7389cceaf179abad750b963501953b9e4f7633ee5530012d048225db1005f717c9e56a0006833f96f2003ba99b534bc001a7064ac780aac50a70ee68d3d32f0b0, 0xa83c9d1484b0e1911291a759c0804a1da51f3d90e00d33f1bdad7a004180aac4ad32f0683392542335033c64f20b25960bd8948cf66e6aaf0154c00015395719ea280a65014af000, 0x793a2029637c4a0c00bd53022958f0155950a4b3290c86504382a053148eed36801a3e654c3ca947ba500090471c375e40932c7f8200a60460c958f015586833a8166b819de84610, 0x989e69800563d02306028ce82a0536a0b852652a44739642e9493a9dcf2c13d48026573ee55280005562563d06a6046f54a19d0540a6d41dca4ca6988c203b22b21ec068fb50ca1d, 0x11841a0f23b92470a4fa4d74f0d9a800230602ab29550a4b3290ca08530903852399e42e2d945665c29402920008d4290ca08525910602a5540a62e1dca4d0522423edf0d0748701, 0x4a923a7f486e9e98000709a00b706d280005339a26b065625540b35c0cd4249a4a901bcc10c3517eff8d24013519a84ef064ad38910dfa69e920083015589508d24d06729a817033, 0xbccd000059ac18a75ea4d034347d868b4953ae92558673bcd294a434256997a6af4be9de5878055e1a60019eda255e800059ac18a75ea4d034347d868b4953ae92558673bcd294a4, 0xa03294ca93bce5733a9dcf27a055202c1b2e9f7280a009acd13833abea280a63bc180aa02e2569d6086a4076f6028026b0602ab0ce53af5268147d0ec345a4a9d74ee499a529494c, 0x869996800563d0169e52149e800d44b96af4834d1e8009a4ee68009e4f668009ccea0c0054b84524787b487a4040405e8009f7296a00502cc52ac002b20d359a272aef45ade067a8, 0x4f39fdd3b00285ede79d0000aac14c3cbef648f42720002a81be6848a4d3cf6f717dcf0f45cd40005194963e911e3d9e800508155d57566a168c75cbd14c29878f5ec914149528e7, 0x45ad00147d0ec345a8d255ea75eaecd400a102ad1e93563d1f43b0d1692a75daf244a72092f41be3d4a309ce88f5ad000a17a2d00b359cce87b2087a4d173b2e19cbaf386a526a00, 0xd154f493b002d120f6686b757396551f43b0d16a749390001446100d27949332d8f5e6a6294e4000550ad120f69ab1994b904836569e5416e71069a2d6ae682ea81d2f31ea52410d, 0x48f1278000d97c7aa09e80168056508c209e52320eb392dbcdd05c454821a669e0002005e6494341d489724ce979a1d16658bce400055a56e733b650424b1f48869ecb40051f43b0, 0x5aad842ea6001fedc407ca980002c8278b4eca40a7db92a79287673c01a87f25ba51ec205bfd00d8161006b0ba50013ca424d2400b49e51f43b0d1523513bd2542b9a9a0eaabd3d, 0x34b36ba006e49c8553005316949069da9cc025d38000574a8168764a53295209e03580a55c1fcda3233b9d1ec205b7085f27c2029c00a54f16805929da00d43f92c64a4503a4db4c, 0xb1546c764b2d9acf68b4daafd7fc06070583c2616dd6d02c829586a60369d5d503a5e64a601fcdb6bb65e016dc217c9f080a500156c2175e001493417c978753300955305aad6e47, 0x7c00c02e5e4800ebcee4001169348fd08eaa6da1f831d0a84a25c70007c3917e0802d8acb5d74008b499fcdb6bb67d2f047f92a900707c07c3917a7001693cd455e93a1a962efb47, 0x48ad279a8abd274352c5df68f62a8d8ec965b359ed169b55bada05503a5174eaefd38e47175e1b6b0e421fe5c92174a1b17ed7298196a7000c6e7ed7298021e9001289599f28011d, 0xa3d46a562bee2f437eb1ea2ff64abe02cb6dc0d9b0567c1da30969c2daa934a48a4f0d4e3412d4d5d87e5b8f6c14dae940045e1cd2ec668b32c00582745d870017f0f53ae8029493, 0x9c91680002c3dd3964f290cc7535c372c000282c1bccf7074430d98a302714cb00278b4a62ba9c6d53530009c570a69c00a532a78c75a524160de6533dc2145c3698005a4f2dc05, 0xfa2ae7890a982d628a443169518768203b26a5000be68552d88069933b4aeed0017cd09a32499da082bada940002c9600769e001693ca53198ecaa66595d490583799ee0e8866212, 0x1889dcf0d33658000587ba568682fd2a984b531189150fa52278ca1184163144552800057b56d22909dc959410a60000ae98797d694a7b28521e6a50000ae98797cd0b425a988c48, 0x92c52729149fd1632716a30c8eb960008d4122d814ce3d42b522933fce20c23962e96b349600294b42db2a91a8a8504b60002c3dd2230845114b1331a8b70d790c46ecc2d80138ae, 0x83001c0a9245280046a09154ce35ace20d345d1fd03077180291a8a850658005a015d30fa5658b65b0016e595ba64ed94100d47cb6005a015d30fa5658b7cc9654290ca1184034c8, 0x5029a404b2fd3272002d81658ca1184190ba92c7d161a58d3272ba00321945b5a240132b71b41b74a832e94c48a1fd388ba00110602c2045e86003f9b575469a5156b435d0027106, 0x86b9e72a02312088a1fa71298002e19a4139002e8b6b4028c1168d47a814d2057308965f50bd89a5b002ea734a58b9c1eba00014d067a2ae0214a001a0cef3a2801745b5a014608b, 0x2d81462a14e7168ab15a12088abe243c2a1f8ec3112ba002814c4b5a0000ab45d16e989418f4938b1a296c00ba5a015283150a7394485029897d2007d1572505a41b9ca002e96805, 0x41ba3b2002dae9a67502a528a9ea6287a63d7b157b1e774bcd845444c93a60002d15430f998a7a5d379978c33a80af70e4ce9800aa697b3c8bdd3003b19a2ce9000f4155ed300094, 0x2dae9a6754a0168a9ea674d40a640af7c05f904ccaa5e7ebc8b5d300015ed3a2af67c0002dae9a67502a528a9ea6287a720928f5edd9f39517ac279bc8d2ec669b88101e98024a54, 0x28a49e72ee9ad682e2001a9984765b74b1d3000264aff4941c00dd9691d6ad7a0b8800bb83a05c2004a16c0aba699d543d35755f50c663b2973b15acd20ca970d388f14710a17400, 0x5d03d634a4a16c0be118921986a79f8df24432ccfc2003a93dafe3002e81eb1a54b190ca4a16c0ad3541d60ce19a3889e7ae9b765a475ab3283e1000264b244974c00d3710260f25, 0x383f8128792f9000d37cf8fc30f8a265362f464585accdf1a546d26cba8106f7f79000302243fc600503a461e100250b6055d03d634af0a814c6a2934df23133332663732bc97400, 0xf00000a94a2f90eaba50b401f504f523c2ca2a81a4be7002e9285b02b4df231f0f8d4de425a86b6d09d95595250379000055d16da6f9f1a9bc2314a2701f2c65323c88d47bacd2ea, 0x5d2500b45f38c53c0ff0281d2f35623d853a1e97a673a000152945f38c53c0ff21d575e09a95641d92f9357ac238f8000054a517ce314f03fc875a616d8cc76574fc05f998744328, 0x4f3743266534a08107000b787c30003cea94029a93c316801a4a5a921e86ed7f00011a8c8a388013af21d574942d81540e9f0d391a8f07cb1d69e5432990e127c19c53470803c875, 0x69f87c7be70905aea371ec574008b3e1325a9038400ba3513cc6f3df94574004f78d4dbe3a70a28735d000b6054a2ebc8759d385c4ae07cb194c8f041dd60f0023ce30f8a1ce0fc3, 0x17238cb1299cc8244451b4c9f0700479d6ba739a8c6f38b19533335d001d6ae9632846ba70a81d2f3f0e99a69e3f1969aba001a93de3df384826469480b4e1003ad5d2c6508d90ba, 0x92b8010f99a383a1a8ace800c86523dd30f3327ab02dd8b31c707002e95d2c6508d911e83a3dd30f8a1a8d2644ca79d42df18bf7cd97c409467e37821fcea00479ce6a31a81d2f3, 0x7b499e46d43a9a25870919400ae2d83e3c05503a5594e46cb1ceca1184190f332cce3e99030264cdb202e8005b07c780aae963284610642e9d50773ce93666503a5e787471962532, 0x2d83e3c05572e8cb57d43198ecad8ad5d50fcb26ccc9969b9d3c6b460860518389940157d45394ca936c1973347500174ae2d83e3c0596328461064389ce6a334821f33420743465, 0x1d15107d95905d7400699f8fe49e727bb02680300a8830bba15c003296c1f1e02c821e8446b9e8a673417540ac7b1b7907669c260a4821b81b8ce6cc1925c09a48e5afe9f00c0600, 0x8f26536c66384e46f104820d32794ab842a14f68d74005714d05db73ac574263692d66ae002b9b2ae00364da7f25be7a8ee419b1f4d421b6401d78f3e5746b24ac5b200ed761ab00, 0x1941e0501aea94e77123518106280c00652d83e3cba46b9cd0a05611142d3e42e8005b07c79336132815d26873aea76e05a1ac88d35d001ed5f700001e6502ba4d0e746315c45b, 0xd0dbee970b9dc6e4ea00015d5200799694e72dc7846104f4cfc3e30d15568f6838001e65a539c065b8f0153699d545a6e8f74ae994230827bc6b47b1540d25750028fb0d16a748ba, 0xf195568f684801d40302c3c1ee747b08b71e4c4ce12a11d8c9a69e5287ce71884800ca5b07c780ab43b78d80d33a4240067342e20e00019941e05a55d5ceea87a3e35076551ea58b, 0x7c79329b751940be35a3da04a1df68d800001994b60f8f0160ee784a6d331647ba58ac069f8c5ead568011ec5389ce04c025b00000587c81d4033296c1f1e73a3d85098b07d3de1, 0x8d41c011560872340060c4827090021c59236e84ef2aa838015aea01994b60f8f01536998b3028a6874a3d1cc18904d80000196c1f1e4da662cad73b01a69e3888605043f300005b, 0x3280dd4ad604821f0773cb666214c27bc3e32aad1ec030041dce8f6147a5a879184d8d37502d0ab3596803c62c6ecdc00c109c8e1609040743929968023d4534175410784a3d8516, 0xc0b201126d329e58c5b4e8f25ba442000280e81a8abd1543350795640224da653cb18168ca1a70780007409aa840ba8abd15d2f32a47d304d6123d1cec8a9841e000296c1f1e, 0x1239ea0568b5ceb14a257aaf347128a915763e8c2ad0045984411071788915680143cde8fd78891427161eb321a54efcebd1215626128302caa5f4746c4c31bc4ca004ca62665b, 0x3f7520aee21a19a877007d4c92d002b5d48f38bd9662612b057c6e7b0009655d3f15208880378ec4a17ba1ec0073a512ac0259574f25e2a41d40058b9faaf347128a915763e8c2c0, 0x484024a763b801426556aaded168d4b4ee65001ddceb14a2542a1f79f14a80b921dc0077136f966303b800ee305009440b6e2130c0877b9dc00e9599dc4a205b710986048af9efc5, 0xee130009e3723854d8ea9c5cead001953ca15709b7cb31623954cd8b070981f7bc0f8a873f1fd210026000ca9e5092cabf5e79a65acd2390156ae8ac58dcf742c742ae7789c52cd3, 0x21905a4dc267519c4c00284ca9e3b9325aae13469671647b9d28956013000a155cb7addc96801851560cb51ee74a255812d0027967d50f39f887148b4e5a003b995424c55ab585d6, 0xb1546c764b2d9acf68b4daad76eb6db098224da7a2c2d47aadd20c2ac9c98000296c0740d455e8a0f10d4b438bbed1ec551b1d92cb66b3da2d36ab5dbadb6c87ccd1ec28b098189e, 0x79bb22e61260000a03a06a2af45a9687177da3d8aa363b2596cd67b45a6d56b07dbadb6c1096c98e7589d44c2269aad850f751051327078000a5b01d035157a283c4352d0e2efb47, 0x260000a03a06a2af45bed881fc58f3e5433518a784d4c5eb090271261864ad52a3cdd0f2329a63aec66810812807801349b3245faa8e32800aae979a24a924308028b2087cccaa8e, 0x78140740d455e8b52d0e2efb47b1546c764b2d9acf68b4daad72092a426b6e10db6d84c58834ca75131300125559d50c2a6d9d40114595e094d55f9c8ea0060c5c3c650023d1514, 0x7931842612ac56c7590494408a8b3a21c5e07801228b74c3cbe5831498ea00078140740d455e8b52d0e2efb47b1546c764b2d9acf68b4daad64c4883a6a9e58db85b6dfa5b09800, 0x74d251ec212b0498770000c0a9e3b895855847a205ae955b48a0466a9dc009e02c800740d455d82b6263a4be69ac0822c887c49dec6e5e1dc00306a9d0e0be260000740d455c0b45, 0x3b899848f443a4d05f603a920f650bd3d6770012e78f600547438bb15f68f52bf5ff0181c160f0985d455e6b8625d75aaea00222b02d322ae4f60483000003a06a2ae053b94cd135, 0x68772770003d2803a06a2ae05901de3c224da662cc0473a4d0e74f0874ea19ac0b46501080183150f30000059003d28033bc35cf394da65d316473062a1e3b8000b2001d035157, 0xd455cd05573a7a6a8b181d897236d1146bde600004203a051f177da8d8aa5a1d86cb67b4daedb6e77d455c0ae987954bfbdddb0379de7a0a98516101dc00ab6e031e8003bee37477, 0x84ee03610958287060981e94a054b438bbed1ec551b1d92cb66b3da2d36ab5ea2af35b7526db6cef3d22a8b86b9c825d93c58011e91904690c8a80042770189582871303d2940, 0x4a084ee4d47a251d0d73b06131233894149f5b8c86a6350b47920f001dc420f4a00e81a8abb084c2560a1d811648c7a471aa15128c4d5e26530703c4149a0050aaa93d4160d59f1a, 0xd6884420010fd788914252dd2334ab9c926769b3c8a2100134aa9156716962210ac44200e8716962173a512bd9268009267698848a2100124ccd367910420001d035157c5d4aa20f, 0x780e81a8ab814423174a3452326799cbce74a47e1c839a9b6f421000a0643c870c800210780e81a8ab814d05f9043d088d9ab9d63c818839a6310003c0740d455f42ba9dd8758e0, 0xd455c1ea1e409844abe2f749a0e7518c002d4434c9a0001d03515707a87900546a38da3155f745cd5ef0c91294a2ac41dc56996c8327198000ae789514ecda1a8c8002612b0c6200]
private def c_0_1 : List Nat := [0xd455efb6202a8466e9879a0c6e7589dd28261145157c5ee8a81cdb92ba80833002c5d8223145cee005080e81a8ab81466e925c3c1e63a4f445af46e69d11c5318000a3387ba40740, 0xef3d08e770008889493b8001e0574a340740d455cc69486b9cba630003c42a102ba4da8d01d035157e40cea551a296de6b1e297894260772b98b06a83491f2e92fc02630003c0740, 0x4680e81a8ab8c9294558885426de41dc44d5bd4cc1c43698880063078854205749b51a03a06a2af0d7399cefd66adebbcf41921c57261f8fbc43200085420f01d035157029de4084, 0x190000740d455c0268108cc0ae758a504dca581208e69668880003a06a2ae0f10a879033a95440ae9469b46494a2bcd624a132c15622e283a4ad5069208ff25fb3402010003c0ae9, 0x860dc691578960020010a840740d455c024b3403c0a22e7b57bc0e58b88ea943b3c5b43511000022119a841e03a06a2ae051123518828797ea6937b0ca92ed240955622000981ac4, 0x998283b260780002110188592100286c353311000482564084000101e86913b962eaa15bae6aabd3d07844000708c801e0001d035157078854233e4004d04b11715a6d9d3f79e841, 0x75403123200a1e97850260f07800031b03c2bb3259601842c90780042c90280342ba018000a030089022216432420220787867250382a4c01000181326198000210018141f20, 0x44489e6e5808800014d3bcc4a074ab0808d08911487c3f449ac8e37c60420058c34f8a47c8dcb2cc08800030a8db8a4b1f58a45081da2ba4cc6a86ca1f2f049148f4a67c3488410, 0x4d3ea6129108cc86e946ac61a533e3e4200000cbe151b3418962f1411f1f243000065f0a8d8891ae934154c49e7891072df19800032f4d42a36b13414d40ac2011149496e9f204d6, 0x1b23596b12b166502100004210a09cbc3a9a7d4c2529710bbcc4a059ab0803846b316211ad6948811000065f0a108891ab334189e22100006144386acd1a2100006151b0804e5e1d, 0x4821e840800003aa01c2a360f6508c0cc8080463e1d97a5a61244d88444b14f23504b39419011580780003304dc2a36673414de4a0563e4844927b5c440000a6d2cf03228166ac, 0xc2a361109cbc3b2a48a116655779a4b0f091a5c220000c2a371f0ecbd2d2408885e05a353ed629e3c94118f7898205aa308800032f8dfd4ab017d9e44200502cd58847d9b6b211, 0x48a12208e43c464697110001e060d4a84200650140a000083e912c01d435fabd704400018dc2b54030784022240381590060a4aa5e1d07800031b8503c21aa01b284606640442200, 0x88b98b4a0560d9b6330000642929125c44a0598e10edc882b0480000961def134088000fa400ea1abd680c0001078440a230306842c88f81d2213112ccaaef34961e1234b8840001, 0x198cc000119852420a04ca86600008cdf72a04c8426963ccc9eed11f0706ca34eef86600008912d224984e3f32048cd12b32d3c0d0b14f56038f7941e476a66d8d86600008912d22, 0x530f46cdb21800029990825f4434bc7a1b314d4a4108858158b2f12180003214cc881033502cc7b87681f948f918165624300004beef781a466001080c66051080042030788c34c8, 0xda6486110288c0c1a6447df4132225e3d0d41390be53502cd3c3010800029919a8166448f435048f88910007c1d29088000788436030288c34c82190c004309a5a3f3204a69ee79, 0x523e7c230240e48d0f6f17d10e466230c9182180046218f10c892087a2c86000088c1e5f963202731779888800008841ee9f0a2d1aa44f481c8491e94da043000440611000041e21, 0x8434f8a47c9208c396f16598ce33840000107869f51f11885325d9043dc92c080a590d0099fa42a449121b8100000446210790fc6994f43cba8d7210c000107869f51f11884867c, 0x6f9107263003e63c7c2e000420f4cc821e8f469d1c2eb52154963b6813c00010786a3e2310ac4d0529629190137793886999cc81fc58218021af91c971be430003c34fa8f88c86b1, 0x5a94a68bb0c80046105029886445227832100003c351f7d08c20a05310c9e5c3191088000088c20a05310c9e0f0d47c428b48a4e1e03974a644442fb8cc83766110000f0d47c4320, 0x1b2013219584cb7338706486a02fb91c68c58c34d4cc780dc06001083c7a486db72864074ca0be8a662c4b2430000656a44f2a28b0672065a0db3fa988e406637250590c80282ac, 0x3cca2661d038000601a029940c763484252295c6c0a5f3412d62a17e09cf3119043d12060000e809c7181400010788422051186806c80dc8266070504e420300004420f118682006, 0x6bed625ff083c0003a0328fe4b7cf841ab103800020363b1a4212914ae811b532a60c060581d39571dad5f3343fae40c000080d8ec69084a440605d014ca06504e365f25a85f83b, 0x4060763b1a80ca04c84252209c6d42db5a5246c470596e6d283f9f83a408283c000101b1a80ca04c84271b031208ca14e36c6c5ba281c1ef9941f83a408281c00034e50195f4, 0x81d8ec6a0328132109488271b06a814cb42f9a1f89e3c82cb733940741a00018041e0763b1a80ca04c8425228d8f4209306bee41493cbf01a0001b1a80ca09b746c5b99ca03a10, 0x3f5fe7e08000060103d0194c76346c26128fc89301d044a01a000180680ca63b1a360990cac252203835c89cabbc158b53527816d3078f420070000e80a6549fe0cb99a03c0003, 0x910480f40081e9021950a71b8493f0e1e2e7801d4340000c6c7afb1208a1eac43c4032000080c0f406531d8d1b69836420891040f4818f265312a82ca4487e0fc3d429ea741c5211, 0xc0211a031d8d1b04488241a52054363d0c886410f45a1e2419000e0f6d210800020363b1811220a8480f406546db8380dc81324298ca43a1b0000c45c77486c000101b1d8c08, 0x8a983208910480e973dbe0201c524c43e100000c0207a03298ec69084c240d8fc883a937bc94f2190000c0207a03298ec60886642130947e441d4982def2552278f259803c8a211, 0x9082022191bb71bc450c80006a011581429c5a0640048233702200018040f406531d8d1b08a814c190448824100d054361d0e4a42000114c640990d801489e29068000101b1d8d40, 0xc26170d8804049b63603c821e9318224590c0e70650b12e83400010181b51578d97e86e90380006016331e80ca038403322044840c130691926db928d80c00018042007a031d8c12, 0xc160f0985c36201aaa1b01e410f49a4860891630d5e100ac79ce5d038000203036a2afa1a8c6dcd0c0107e5010000040611034d715a8abe263751d0e2ec57da3d4afd7fc06070583, 0x5f1f8460001806f68c37c4046000080c0da8abc6e1ae72e88800010181b51579ac6c965f7d8640143180b241121d0340001018440d35c56a2af898dd47438bb15f68f52bf5ff0181, 0x2621c1a000080c0d35c56a2af898dd47438bb15f68f52bf5ff0181c160f0985c362022079082124aa06865d2b31d098442321a648131038000203036a2af1b77464bc430000c477b, 0x9083422169110c182f4637e23100201000030081b51579aad04a268dc8818196a9fc88457c90d3243000051a8f88914008873158b2b6220000203036a2af1b74c3cbe11000051b10, 0x8dd47438bb15f68f52bf5ff0181c160f0985c36200eb412aa84c04068451a45608d098f4020000601036a2af355a0944c9691031aa7f3caf81a00018040da8abcd40eb41289afb62, 0x181b51579aad022b31b09032070000406069ae2b5157c4c6ea3a1c5d8afb47a95faff80c0e0b0784c2e1b10075a0984aaa020c562223419d9e3915ba008000080c0d35c56a2af89, 0xa3d4afd7fc06070583c26170d8811056440d5536c100d0000406069aea2ae04a48882b2205b4c927f132d23607167481afb4c9022e0d000040606d455e6a04a4c881692448401a00, 0x8dd47438bb15f68f52bf5ff0181c160f0985c362154db044882404a48544cb46e0e0220d46c410f204ccc48419479fb96d88c1bc20000080c0da8abcd40949c56263751d0e2ec57d, 0x18041a06d455e6a04a4899698ac4c6ea3a1c5d8afb47a95faff80c0e0b0784c2e1b10aa6d82244dc09054701146a3e208790264851e98842f87f3836020000080c0d35c56a2af89, 0xc56263751d0e2ec57da3d4afd7fc06070583c26170d88022ac8eb41a442166b462347cd30883832d5771ecbc4a8201c00030081b51579a81292265a0342007468b08ac1880480800, 0xd455e6b8ac4c6ea3a1c5d8afb47a95faff80c0e0b0784c2e1b10045591d680791114220d0a304d68c699341d13190d5be070000c02069ac8620e535959a7ef068000601036a2af35, 0x8863be0d7ca653119038001c326f83400010181b51579ae2b131ba8e871762bed1ea57ebfe030382c1e130b86c401156475a01c54c235a311ad31903832ee2f129f407000040606, 0x23c661d182f8f9dd0333929f410908d4f37a08000ae095b04000994c4641a000080c0da8abcd715898dd47438bb15f68f52bf5ff0181c160f0985c362008ab23ad00e2d611ad188d, 0xc362008ab23ad00f4916d61848c46844205e771a032695b02829210380006018d8100d35c56a2af89a8e871762bed1ea57ebfe030382c1e130b86c42ac0f4916b09188d06845886b, 0x80c0e22036a2af35c56263751d0e2ec57da3d4afd7fc06070583c26170d88022ac8eb408861626833bb82000018040da8abcd715898dd47438bb15f68f52bf5ff0181c160f0985, 0x8d84048312f19c950e7d05d4ac41aa3a42ec2b84000e85905c62000080c0e22034d715a8abe263751d0e2ec57da3d4afd7fc06070583c26170d88022ac8f49589a0cecf740e44800, 0x3381f1589a8e871762bed1ea57ebfe030382c1e130b86c401156ec8b95c7d21990d06400018040da8abc6cbd35253e8ce10038882ea5158d5d9212b89000030081c4404036a2af35, 0x6d0ac7f17190000203036a2af35c56263751d0e2ec57da3d4afd7fc06070583c26170d88022ac8eb40388830110817849332d97c642a15b0af46d120000601036a2af1b2f4d494fa, 0x1a8f9cb2188158db227c354f40e69838010b729807c000080c4806d455e6b8ac4c6ea3a1c5d8afb47a95faff80c0e0b0784c2e1b10045591d68071106020f32d92cbe1999839f27e, 0xc40115647038881d49588dcba682499e44cf7c8e4b2f20380006010801c4406d455e6b8ac4c6ea3a1c5d8afb47a95faff80c0e0b0784c2e1b10045591d68180889064174fadc722b, 0xd0e2ec57da3d4afd7fc06070583c26170d88022ae924803ad3bc1967b54fee81788962372ec89e4f92c83800030081a6b8ad455f131ba8e871762bed1ea57ebfe030382c1e130b86, 0x58be85a0961311180e0000406069ae2b5157c4c6ea3a1c5d8afb47a95faff80c0e0b0784c2e1b1007022ae92485a77832cf070e4442d17b09dc8d070000601034d715a8abe263751, 0xa95faff80c0e0b0784c2e1b10076daa8bcfa04a94ce5766811562d17b1020000080c0d35c56a2af898dd47438bb15f68f52bf5ff0181c160f0985c36200edb55011574907178ce4a, 0xabe263751d0e2ec57da3d4afd7fc06070583c26170d8803b6d540455978ce4a7d15c12cd5292169de0c84044ec1b8e7aa8e4344c20000080c0da8abcd4958ac4c6ea3a1c5d8afb47, 0x22ac90b4ef0659e24110b45ec27723448000080c0d35c56a2af898dd47438bb15f68f52bf5ff0181c160f0985c362008ab240400eb4ef0659e0e1c861e62400004060e034d715a8, 0x40624034d715a8abe263751d0e2ec57da3d4afd7fc06070583c26170d8803b6cd0196696032000080c2007034d715a8abe263751d0e2ec57da3d4afd7fc06070583c26170d88, 0xba5de6240000c0204190444810034d715a8abe263751d0e2ec57da3d4afd7fc06070583c26170d8803b6d54ab59bb829de4630a20854348870d53f9edb0ff37844000346a3d8432, 0xb15f68f52bf5ff0181c160f0985c36200edb5501168b8bc024d86d800e00003008642222080380d35c56a2af898dd47438bb15f68f52bf5ff0181c160f0985c36200edbef2497122, 0xbee2f43a8bf4d6af7fc56270181c160f0985c362008075536c1c100c84445d5188907018902643d1747219846c36c0008000080c481007064222218f540d35c56a2af898dd47438b, 0x953e87a4a50844000101c280e0ea00400003502ce9cac03038000300e868f8ba95f6c551cbe63339acde733b9ecfea2af0ad00180e000200d43dd572ac0c000080e3606a3d46a562, 0x80c22a06ad028f51a958afb8bd0ea31957c6950cf8e6fe3f2191c964f28072f3ea3e4a50e56c08d1427832260baf58872088021ae72e864000300d38230a030a422000200ca85e, 0xc0940d455d325d114813c8313061dce71909000040180422e959d028f52b162f43a8b781eaf702f150cf717d47c457225172e6a1ba5dec1764f2083019088013298950880004, 0x200c23e50709281a8ab8e07c2946a0d20d567f5832e87c8f0b8813eaf609201008001e514a359e19140f062e87d290f83e0000c1d40d455c23e574bb918280cb3faa3d523ecfa38, 0xa06a2aeae12aa9822b21000020308ddfca20725d870c7a0329403d903ec7e19212cc400022e98e8216982c8400021f52ed3522401617920fc0147a958b17a1b7dd2e173b8dc87000, 0x212ad6e43eeba614c215852202a42a1888191688a3d3129b355a027c00800e9eaa5e93241c910000355304562b000100203a06a2aeab1977614c247306201490264ca430001006a1, 0x8528681a8ab879d0ee218984b49551305819678e43c0001809421e67b50fc6f9ffc84aab0f00006a1a06a2ae421590d84e94285089310e87a541e0000c020450d035157d0bd53eb2, 0x4d25aabc619c03c000080e81a8aba8404068507932227d824fec19fa18e0ee010000803a06a2ae06012843c9004be554c13fa19aaee1607800010187983101285086e90f0000203, 0x16832be50f0f9d2ee460a032cfea8f548fb3e80800010200e81a1a3e2ea57db13d72f98cce6b379ccee7b3e02d06331b8ec7e432392c9e532be5126a2ae83483a1dcb28f05c528d, 0x12000060160c40242b000042e15923ca2256042395e290000e9d49182c4480002124a6f90f00006017ad028f52b15f717a1d465f1957cc637338ecd63f3790ce6473b92cf64f3f94, 0x74284209608b154a21e9c1f6020000c0801855384424f30f640fb108652e7d88a905c7214a8c4200191174c7410be416210000e9ca1bc078482986c788a0b158b15412988743929, 0xc89074f39005d32b10f08400030084404a05c2cc429c035e143490a85e22f34744382368eb7416240000c089c035e14245180ac254916471ba1d0e24017291080006010128170b3, 0x12ac86c274bb85a29568a9a2dd37a4110ff01000060160c4028290000c40a14e07842195889baa4312000ba1e0f00006204e01940b310b05542c1080006b308ae140204e2840421, 0x770a106d42e3ca49ea062f42200018101d40d455c0c1001244777913c7963d808800061110285380610890042612d2582aa263a5dc42678d8742301000060412081429c0f0840c11, 0x5084004918f390ba11ea3a41a2f67921562612aa846361000006d3a79fc22000200c200248a101d40d455c22198f2301a0e00010061107503515703040048474a47b097a4a78ba67, 0x7390200248c7932982e88140b3180c91ed34f07ce918829cc40000081006100739004918f1768038bb5dd4211ea080603222b3c4a1615aa9e6871ac8c400000810060ea00e2ed77, 0x1810400e7204004912e8868038bb5dd4211ea059d20d1d0bd9e0d00004060407041c85d10d007176bba84049108f504032228c02ccf798e42c00102816630191153c15108000801, 0x4883140b319114602b438b1ba0c0000406200739021401c5daeea10f0313c26ea8c818000200c020ea00e2ed7708009220d7c88022c2888306e7a690300003169c556d2060440001, 0x68448ca10f2c42b114722583c18e834000e502cc1a10010442c110000c020e60831c810010ae22898ef04389e8b9742c00022450e2c6e844000101b1ef038bbdd81a00020382002, 0x615e1568e60c40141169b74fe34bd1846a020000c020407390200c0c8368038bb5dd421e58f544cc247441820244aac30911b9863a131c9054a5c08800020307390200c0c80940b3, 0x7796246dd8e25c810f05000080300808ab57d4245a6c663d0195b15a83dc884781a4b46a77b363a363243c140008008040002004060248839c80c0c8368038bb5dd421e5889baa18, 0x8e4c41222048000401314be62990700006010155f50c663849de9c05480c52f8e0f436d50a8681a000180b5007ab97c18000200c020248955a6e4aba1350c663d0195b15a83c1412, 0x19a12e9678839f7f5271ed78bd06be03e1c9883c000b0448c1a00018041557d43198e12778352e0e04bec12000180aafa86331c1540650481a9704870347b7c02c112304800032f, 0xa03282725e9a401e99940703b320780008020082a4009854c3b2647803c0003008086607984bd8cc70e038000200810060a049a13c0f9017e1407ecb1a80ca0985de20e048000802, 0x10101e090703028c76504c21303207136f0791a0a89e9202c1128040000601010318e0f04829325f4e3c07a6a323553d1d1f82e3c100000c1520063181e0f0000c0809054801cc7, 0x5081c14fb5ea04a08069b613a9023ca9be3c07000040305021f61a078258f40650fc1c108e82c1b1e09a62640d00010381f98c78269005c9020000081215300fc7a1a82070000601, 0x37a940e000100406040482810fb0d03750071c55feaa1bbdd81c104802d052a92064785e0ba7c0e0002008060806ea2aff53401c14fb07b4cfa198f718200001808080806ea2aff5, 0x10040e042a822140613d81ceb12a20c620800008080303954bf207dfd5423b8f3e4fa08000100202018281e07636a0700cabbecd1f50d28579773c939017657bc57a700c0fd8a28, 0xab91b50096331e80caab29b62b9029fdf3080f8ec9d30778480a000182813a86331e80cad8d556b549a02400098302400099c028014704824000701a9e80a9230240002340201000, 0x80c04072f80400030201c05f5018000a035080c000600c2802000281c0c0600014069c03800100503d800a0002811200500014089104000060701004109c]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 946323 1006240 autsM_0 autsA_0 autsB_0 specs_0 [] 9 9 511 63 813 55 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1006240 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,6,5],[0,3,4,2,1,6,5],[0,4,3,1,2,6,5],[0,4,3,2,1,6,5]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 1303984) = true := by decide
private def ptags_1 : List Nat := [0x5a2b500003b0630003e04b0003b04b, 0x5e4b5000564b5000524b50005e2b50, 0x5a8b50005e6b5000566b5000526b50, 0x5e2c50005a2c50005ecb50005aab50, 0x526c50005e4c5000564c5000524c50, 0x5aac50005a8c50005e6c5000566c50, 0x5e2d58005a2d58005ed150005ecc50, 0x526d58005e4d5800564d5800524d58, 0x5aad58005a8d58005e6d5800566d58, 0x524e58005e2e58005a2e58005ecd58, 0x566e5800526e58005e4e5800564e58, 0x5ed158005aae58005a8e58005e6e58, 0x564f6000524f60005e2f60005a2f60, 0x5e6f6000566f6000526f60005e4f60, 0x5a3060005ecf60005aaf60005a8f60, 0x5e50600056506000525060005e3060, 0x5ab060005a9060005e706000567060, 0x524f68005e2f68005a2f68005ed160, 0x566f6800526f68005e4f6800564f68, 0x5ecf68005aaf68005a8f68005e6f68, 0x56506800525068005e3068005a3068, 0x5e70680056706800527068005e5068, 0x5ed168005ed068005ab068005a9068, 0x564f7000524f70005e2f70005a2f70, 0x5e6f7000566f7000526f70005e4f70, 0x5a3070005ecf70005aaf70005a8f70, 0x5e50700056507000525070005e3070, 0x5a9070005e70700056707000527070, 0x5ed178005ed170005ed070005ab070, 0x4a182000421820003a182005ed180, 0x6a182000621820005a18200052182, 0x5b982000539820004b98200043982, 0x5d18200064982000641820004c182, 0x642020004c20200053a020006d182, 0x3b2820006d2020005d20200064a02, 0x5b282000532820004b28200043282, 0x4ba8200043a820006b28200063282, 0x5d282000642820004c28200053a82, 0x643020004c3020006da820006d282, 0x4c3820006db020006d30200064b02, 0x4390a0006dd0200064c020005d382, 0x4c10a0005b90a0005390a0004b90a, 0x6d10a0005d10a0006490a0006410a, 0x4b28a0004328a0003b28a0006d90a, 0x6b28a0006328a0005b28a0005328a, 0x5ba8a00053a8a0004ba8a00043a8a, 0x6d28a00064a8a0006428a0004c28a, 0x64b0a0006430a00043b0a0006da8a, 0x4c38a0006db0a0006d30a0005d30a, 0x3a1920006dd0a00064c0a0005d38a, 0x5a192000521920004a19200042192, 0x4b992000439920006a19200062192, 0x641920004c1920005b99200053992, 0x5ba120006d9920006d19200064992, 0x6d21200064a12000642120004c212, 0x64c120005d3920004c3920006da12, 0x53a1a0004ba1a00043a1a0006dd12, 0x6d21a0005d21a0004c21a0005ba1a, 0x64c1a0005d39a0004c39a0006da1a, 0x64c220005d3a20004c3a20006dd1a, 0x53b2a0004bb2a00043b2a0006dd22, 0x4c3aa0006db2a0006d32a0005bb2a, 0x4c3b20006dd2a00064c2a0005d3aa, 0xff40006dd3200064c320005d3b2, 0x101c000010140000100400000ffc, 0x1054000010440000102c00001024, 0x1104000010840000107c00001064, 0x112c00001124000011140000110c, 0x1164000011540000113c00001134, 0x1344000013340000132c00001324, 0x136c00001364000013540000134c, 0x13a4000013940000137c00001374, 0x13c4000013bc000013b4000013ac, 0x13ec000013e4000013dc000013d4, 0x1454000014440000143c000013fc, 0x147c00001474000014640000145c, 0x158400001574000015640000154c, 0x15cc000015b40000159c0000158c, 0x16740000165c00001654000015d4, 0x169c000016940000168c00001684, 0x177c000017740000176c00001764, 0x17a4000017940000178c00001784, 0x18840000187c00001874000017ac, 0x1994000018a4000018940000188c, 0x1aa400001a9c00001a940000199c, 0x1ac400001abc00001ab400001aac, 0x1ae400001adc00001ad400001acc, 0x1b2400001b1c00001b0c00001afc, 0x1bd400001bcc00001bac00001ba4, 0x1cbc00001cb400001bec00001be4, 0x1ce400001cdc00001ccc00001cc4, 0x1cfc00001cf4]
private def c_1_0 : List Nat := [0xa0d0a8400a954eaa0603002008cba80294a0ba0022b2a964ee793d975bee0b3488c0377266916e6adb7800314150a8c3573005c41b720050542a30d5c4003c28b36e000230c59b6f, 0xac0beaf7ebf802897d3d8985cefbf000482375df40167b604af800b3da2d000b90318f7b0001aa41408aa2f400bbde04e223e5e40167a902eed780052aa567bb5dc000a04b1eec00, 0x9fd03078479395de5a353f70a0080415e4f2004020504c200305117160c010e88608010057604007b4152aa567035dd8cc48adfda8a8228502ae1c00004d0ca950aa606b45f0236b, 0xc50f6008cc5800f8ce0862800ce3e1142c13706240185c31d71000c361c46596161800eb769730e001216987860040303159dcf27f40c1e11e58535bf4b26a726140100c0c56773c, 0x7e9ac7eddc7800d43e6e4d400586710084457010800558acc664401e915c0d4804ce6842754d66cf39be327139548c31ceb2588d7933001331b8e000904abdc68008a387063000ce, 0x6e12c86f948998f792630c046bc7100040225e64801007993708f27a3f4966b75b91ba4cc8910ca7bc730044215ebd0004448dcf220075135a939548c31ceb2588d799000611e535, 0xbeccc00ac6b08e6400a95ed2389282d1c4581ebcd598711cc4004f286358021112f5e600c5c030981463ca77312acce79329ecfe68eaa04d884e29bbce704dc7ce7200f7a1a9c8ef, 0xc24060701002bd1b68468011aafb3da80eaf005d4ed748aba8fb520352ea762a15e58d7a185ef018848cc4d2b4284ca6757b1d62698c30cda62005cd366c003bb26a411b24d00144, 0x86e0a1ca2441a1230f270751ec604c4000914e138a6b187802190d87c34010057456772a9e4b27b2f9843a210e00324ef52b3cc82534005082353b15929103b1d566400a25160600, 0x3c1b43a1e3e922630c1ea8a0088c37048d2a3487ede1bbe1f43a2eb6a72003bc461b8229a3d63420ecda88c6438b056cc78dcce7376d0fe70007fbf4d3370003012c69b000ef11, 0xc13aca739a58fd98f0319b9f48e580c59a4e47ac4126e0052d996478368c6317d52c005d399a1f4915998c4c2f6cb14182ea923d16871b059c36400514ba687d2446ee007861014b, 0x2a1a29666660fc6e3a705900091598996a1d628345e7aa5802728d2a4461aeb29e0a1d4b1fb30dc5d399a1f4915998c4c2f62874182e6254916204383994ad0b1b8008d2a4461d0d, 0x2e398008d371dd9352088fdc2df2004d24327c398c664661f098ea76170dc00649dece12a9045c213783b9cc73269f1cc0046c44a90e86baf0539373e2c8f031b307f4537001f08d, 0xa14c92739a38da074616514780f1ca4664006aaa89c0d4bd1400e1a4114801081a4a8cc21c19058d53e2a84b39001b91a7764d48223f70b7c8013490c9f0f973188c8cb3e12dd4ec, 0xa48fd98d299328f036709002c38494c800f84694e230dc1438c532a924e8a1d5ace6909e459a66400080155b480054aa893aaad672c70289d1745000b18c2f0222272007c12d1b41, 0x7592f050e9cd1690f06d189b869322d124275a821268807d2000733452db865a40021b0e228f718e049058207ea2801f036700f072910b83ea4939c801f08d73152230d759b9f24b, 0xc1098e6eb258da8ae16e1885c78628545e7aa2800625d6d52c008d29c461b828ab79481d58a986cfa2e8e5b54800235cc5488c35d66e7c3e49732a4455a0a41b0754d32003e2230d, 0x3488a3c18b8566910b83d3c80070355b4800236230d7594f050ea452df545228f1669107a001a1856d91c20e0ba7a8a001e955af6400437050e6d380d0b348d151eb106514010d, 0xc624955510985aa0ab00249680b3f52834a2c6001e0cc11b08602562b5c583262248100e445f400b348df53d41a10301aaba351d5600690681c805a03464adbe800e85d7db349d79, 0x30298d100061cef1129c3a21382712166ab3abfdcc00469b9cd32889520145868fdd78269590a748bcbe956ab004461d0d46baca6d2b25228b82559a19b7d5d07562c22587dae32, 0x82c020504730030f499a04846c173048011129c39624e2424556757fb98017211b158e30608030ee6a959ed0068850ad744095f0a76e54ac5836d2764424003bb26cf6c09048014a, 0x991299cd7398d1b43a1e245660c022567000492d0600513b199c22059fa6400240f4ea696715495025e0757e26119ec18044ac1000300fafe04003bb26a43408b7dc23509a48803d, 0x1ac8a8a130011524b4080c026085002c2caa0980061456304c16a009801cd1187125d782821203b3822d146a925a04026304aa818c099c001b4a91351400e624bac3b118760a0848, 0x5f88d060c4ca5434830020d3809b0a0c00e688e0892eb8745a311b8ec7e41049c04e8a4a5a4c83f320039892eb242c4a711c1339ae73138d159226d10c74bf488102e95a28008a13, 0x3f001cd1187125d648c14c96e1d6208106451ee3094356d380e6383e0402c944180264e624bac90b70eb1223828720c94ce6b9cc68da1d0f122b30603d2a83000803b8c3a9a59c55, 0x829f891017c84800e6889261aeb241fa2ad21a2903ab15b94e03053f001cc4988c35d648c120e030529a3d621d3f3118c2611830f67e0050a88eb10024f07ea50b144cc0603c68a9, 0x272c64c0046c160384094a70e48943e4c0cc418d12920692dc46e60ec90008d82e1148bf548f1cc0080d0309159dc5a79189f46e3f1d69002452493250010c72a0c0187a4cd0248d, 0x2662994551be31ba3877000f352351de70004694c40ea99ad65d15954b26800753b08d3300116e6ad990024d72bd9fd82cd22dcd5b26001ef10919308e667fa149800c71261e4853, 0x9f1ee68c70550403340031ae8093fcd09c485d4d00126635d2e376051fd8f3266cd09c485d4f8008f4abb8a70182cd0008d632ea68799c1a85711783ba1a732e9fdd6b57c3e62a66, 0x32d46c20014bc4d42858d44010f2c911fefd3ac3c0172635343d4c665cc2aaaa800052c7a20a03b423cd2400c7a2076847fa4002e93e638243a7fa2802e81e052027c00935d18d77, 0x9a01a8b480f3ad001daad521e88093348a1756200001d03526a10f878018d55aa505441e66055550f3d9cde2e9b087e2a45565908843343f61e0048a70cb51b2000e781621a1229c, 0x6308a698c2d9557f6100334f60fa8002df15ba1daeb314009c610f059f03f264912a68ba669ec6245b9a4dc3520bd140050252ea68003a9557f26003183ece3e1142caa87800ed26, 0x1c5847e37593e6c9640012c9a2176d9000d7709306cf9b0800451349134a0bb8a000b6586044c0145b7c56241fc50a84f83890006115a2d42dec6b0e285a2778609c7128a44e2400, 0x36155d37c001d4d86a3ca2ca76db7338a47d750684056413004775001007a166f5b801745106ada007d88ed80c0d266d800489eccd6c00456772a9e4b27b2e28919236b0031952db, 0x73bc4965e7de54006b2a1e9983fbe20f2193299a9cf94003802a41a52811ca20d279245e3e3c49a78312c4500c54e4c00440c5f522eb23174f7900011030913a17474fb3d93afa00, 0x1208d8b98002347eabc8651f595cb3a9d846cb800ae8e580842b41a1a8e880b63e5800de700c72a00ca400d67a6620c7f9070054834a472046f953564cd8e929135d6fb25e400083, 0x7666436465986c001b125118a1b002347eabc86533057cd23d6341a151040b0be931a824bc96967790012d60fa10084ba4e62b362a31cd001d4eccc6648cb3cc000b4517ee64001b, 0x359688ccf18e63266c1eb3b1aa9600a044ac208019741a1d9d429aaa041ad98a20a048a9cc001595512aa7300047ac685440d95c437d585f40021263ecbc4d78b385038545f400ea, 0x208032e8d1faaf219435de6fa18c8b51c05a1b0dd66916598ae215c9d29407836068f84dc6860006bca6407f7d3a1772a361b904f6cd0c505429a0d060019499b2c7f95209d32100, 0x88011aabc8652006b1fe5c310c641d9deea2b905345a1e3503000262453a74ca8c42afb6a12c6d984d000af730d350b44154b005021638a8447c20800344c120118a23062149b8d, 0x200f72acf0b148f8a0001d200416ea6b2a16491f07a5267a6800404d24969150b02d4a9a0010020924d000d8925a0a816056210401002d1d5047ba91a218d83b0f1a811708c82092, 0x78bbcbc9a0006ae80e05ae854dd0c8595446001d266f6492d0ae1a075d016c06316854f16e99432cd0880321943584522749995d3a9a50249680b600c188083ea088c0800400d8dd, 0x38011aab0c022e390ca1ac22fa2327925420d934f85e86360ec3207b868f0358d186c2106aa82200b886ae846612d13428502e8142b172b432166d9180171633101b15568c94000, 0x3bad644c7d1949ecd188e94e0800235566b8001cd4f177a68d273492d054276202c5b74448680e0046aaf2194801ac3008b8844d8dd200f62acf6fb79b0a45394afa073e0d92c16, 0x293a8b04b75885800d122082200c0b168942baa3c116d0882000c5a250b0375479d4d96e67154a47d0d245044e759e49e5f592e00e1100316894236604f88b2a948be28753116a20, 0x1eb759c1529328fa582586980eb410903000c082988b05b0a5e25f143eaab33aa1608cce1ea800141628294ca50a11800290f5f03600361f02255293a8b08e580283000361d4f855, 0xb8a09d4213d3acd64e4825cc0a000604ea6c0c545880ab69f0a41b75161408e0c000424d113ad782050002e8a2b88681a7c5f9543600c09d4d818b682988290dbc5406214556a846, 0x128d236e67154a48275140b084a8a3c81750400188c505506e2a30082d68bc509b17c82501719d8a202908000361559d8a202917c004e2f8eaa1005c50491a0a809cc0420910800, 0x8acee793fa045a311b8f47e438322e11e46b7ebd4d460278e9c8f870b5c9c531f141d5220c6498cb418100007626961fcfb263adcb92605b17830043100c1800604d875040628371, 0x1c0d9aca00013c62457c8e4bed67c1431cc0108897aa0002360a5f80be5080080613028c79456776b22cf27f40c1e15224072bbc9e6a7cbd49c392a359d4502b905e840006160181, 0x7f9d0d4567c9e596141caa97c002102274be0024618c83b395de4f42280846a7fa80006cc5955d44279908009127951d4574ebcf144133984e8f87ca8096a00013ce8f9313cd40db, 0xb203d12404e8f0800007e0f146c4ea80d6c87fbacac9d0060f146c079153aa035b213ed7050e9649d002449e905909220a24e0298c1e5f1dd900027ac84890053183cea604417cf7, 0xc19a6013097bc800b4362360b84809d4d2b35fb609cbc7c8a0c0ef79001c8eb4213db0008ad16a16f028c224ea8a6284f83153185a40491b17e75c2a7400c6c1e2aa06146ae8e8f8, 0x7e80078dbb20e2c3221fbfdec3e6b3dc00591e335ec008acaa596fa2d413b8a7945a30f0c1848c85e97c6df1308e9f8d31f7cc8026f45dacc425a593d4004e6b0e466da7a00168f2, 0x1c36e7e0046c00e80759bfdec6a724e800f5a2c57152a965bea09d791851a6c8b460bd2f8dbe2611d3247e40f759c488a386dbdc00fd263e496d61b0e5b712003adae4e7c8e86edb, 0x632e9fa4f2a30d200a7b801292392bd40115954b2df45a827714f27a9851a6c7bce9f0403206821125d25c0c400062aa0f8321000d3f8925c1edba010001611bbe496366b5000045, 0x963c881003a17967833a9867440005bc80ea8acaa5945a827714f28b4625f1b7b984fd837ccc23a4834c7e40137a35966331e2a64440003a91b277c191e13f719e0d9308ec7e40f5, 0x4ee21238a64226007434ad112008adbe8b504ee288004c43211a91954b25ef8981a56864784fd13127eba97c54448011a91c19b140b4359d190f8324fdfac8005162b8a4ed42df2a, 0xa2d42df8a20013109144b230661502d0c06c7db609c40002268a40025be2b504ee21238a8b462552c5f4be37308e9a63eb490184267e7a3e59000801d0d2b45f0028a40025be2b50, 0x46ca5fd052c611a4ea90492504f7ae357ec800141685b2a909d4eb272f324238990800505a16f06892a909d4eb272f3242389a8001832da35fd056c162024e753e6484f448013b15, 0x7a000b6b4c416986f2750849abb790003d3479001914559a4408d8001013b15a2d42de505a16d901227af71ad22aba8b0f364001fcbf2c079d4d200456df45a827480a0282d0b642, 0x232000402e16e2a73132cca0b449016e9318782d3a00c29a0b65a7f964e0e42d8030a6875a0cb2717f96c0115b7d16a09d20321b188c296d68f275bd984f4754d03a400013440bb, 0x7e002854132ac5f228a21998d10113c9ee0004db4f02b77bc5e492309912cf2001a4de6c7e3c800b449015b0008acaa592e0e11d681c001022a5c2da74ecc82828124054e8016691, 0x721a91a845fc08cc064103da8341ab75f800183f444ea8114dfa00633003e56753f40076028c190406c19ce9834ec55fe9ea0bdde26b46afe040675208440fa6aa9a94c0a0546ae1, 0x6322c5342a24a000766460e26e491c9401232514d1b23003208067756009a56b8868088e6022eed2300100cf1535235084a336001ed41a0d5bb13001d990406c19f069d8a8c1f8fd, 0x1984c00657ca3cccf2559fa4a00a0d0a891014319e42010bade4004e900ed8364360e8677e495fec2941945c287ca3d8c66a15dde4e5a2085f800c19d9e2e435a3494eac00803404, 0xe8810345000183a779d0007d589a0011abf910d466dc9480168fc8acaa5840132ccbb2f9845a311b8ec7e40737fb0a4af1333e4266b46afe443519b719200201ce2aab09929b8c9, 0xab293000b88094698450a4c0c45aa5c16745a008005359b00acea69ccdd85c8d13ac2f94ae289e4130be06e386bd9001158bc66c2002ca09a97321b7dc245a30029954a6d545079, 0x47be52e562603580cc2cdcd9a8a000211e6a011e4a754a8d32da814922cc2745aade9a2001000a66a053105351aabbc54735a184e8f87c99130ec6693074cca8800b22327b019856, 0x5c268016ab48a8c2c346a5cd6cc0adcc7ee0a88011554aa8a28a8b78a68c0b25c1ae03054d0011afa4b9ac9ac3670382c19552680154aa8a0f229453c5de73152d134617c2349602, 0x318019cdc4d300b24366a68002507209340045606a955141e534925a0a9e351302352e6b0d039fe8659964d0cdb986486e10c80164b835c040f05a880115454d0a8c35161be80e4c, 0x809596c8f258640154aa8a0f21da2a2ad5690c98c54b4619d0ce617c2e11a4b26190d68f4c33104cdb9864001945552aa283c8768a8b78d44c066469ad86ff2b2c0c69a0b295b645, 0xaa55a693a29d168c63103a9a6ec2e08d673327469f295b093f144130be06e386b9040152aa55a6853a34ea8b6411a09d8d4b95cc3315181155a6300552aa283ce043275042360afe, 0x75878a8b23f18c5c886d5cc080f53904008da9552ad34299e6b628ad445570dc13ac3d445950cc6b3450acdac031802a4f043b64e65d331942af86e858709945000e0436d18c0152, 0x3c94e2a41a9550c68aabcd28c9854acc1e3141139f24f330e99863000c04cc7778bd30001031846044122800ea76430b873c518c0152aa55482410054aa9569a104f338144461a7f, 0x8b462371d8fc80e69d78999f329318b2821359440ee4a9394d28cb1f04c004031acccc6b5924052c6bb0b2e87891885d62c001e4a715954b2773ca918cfa869ecb8d0262eaccc600, 0xab8b00041a91a8ef1129c3a1b823f98d8c2b782196668318018c2b78548ef1186e08caee3f175f286000b8088831802eea24383c56d5560e0580064ad1f915954b08026599765f30, 0x6c18c008d5fc8868356e8b000fc8acaa5840132ccbb2f9845a311b8ec7e409d5a32426657c8b2266a98a349413002d13b153f234dcf861935d5274a3d47d34635dd262c05506a863, 0x59974e69d8a995f26631a18fc6e7c3fdfaeb263a83ec6c6229ba451c354c6001b8e9aa8a00218d486001951ef74300080fc132cccc138acaa585d97cc22d188dc763f2039c085931, 0x8dcc23b1f9004cc6f1333e4dcf84c32db84822cc5a8d81a84c00331caa6449800274dcdc1b0e5aaaa111b8009d8a914dc4d11249b0aa0b5d0dc00753543e3863630dc0009bf08026, 0x341d9b074c198d74fa0393586ea14a60c60072bbc3c2863a6001150e1002700341d9b032c18f2029d30c1495806a06a6a9e7fb08e3287918c009d204562d18954b1f873132ccbb2f, 0x26015e4a4b98c014aa95a00d53b15de84c6135fe18a8c185134c7abd8c5f5ab2bbeb75caeabd60b9af92cc4e357802ccb057d80a6af0057890b00009a1944bf0bd34000e1002700, 0x5819c94ea6a0886ac6a6aa80d4c415c42add7099866f964800d1305c800381320400d0766c1d0c6305818c00b0253a89a225dac000ba7d07c9aea58000384009c00d0766c1d13a63, 0xc1d2530980060e3d8f8fa5242940011470d543000384009c56552c31cbd73833b324dc6e0010038305819cc68d7c219e26e333e4dc001818c389d2045494c97503c4482630199200, 0xc1c5a311b4ea35f04d7538e4e644325078d54c32574a99abfd852892a180040023255ea2a150c2add568bd920057899350c63e0c5ee577b24925f422c4d4c9002352e6a32ac59200, 0x370027a52318008115391d5c41c001022b2a96274381331cbd7276c1b60dc863092b001a0203da8354a1c1fec24f1c5e413003c5b8337c98128000e1002715954b0c72f5c9d9b06e, 0x900e8585545351f03416000a04d4522800130e100ed8364140e86589be51eb1330b9e48600235f05526ba8e400098722b3b9e18cdc40180994076026015e9c2a9c4004059b204c76, 0x43000261c201b8a074339c8584a183a8b022600b0011509b887a2c6e3c438403912a63806403ccc867c8b0004a19b510c008a84dc43d0e1022d1843099665d2819636f98e99a3edd, 0x11602e21a0c19516e4bb12d1c9600234aaea115df06990c5d92c18004160c5583ba9a8589ab0211091123a158085dc43499bb2740183363f8b06f71a2800867516044c0430003f26, 0xc001f01825995c8180049930890004c39159dcf0c66e20174ec3118011418057a70aa3100456773c0998c386e20174ec31808b12ca044814ab14750c4008ac19d93a8d2aba8b0c0, 0x318b0386e75600b1710d03dfcc06a5dcee8978a50ccf87caf4229600195f2bc4c999e48900454263d189c6773c318b0386e2060d148975600b1710d03d80d40c250caf95e264ccf2, 0x278797a1800161e6fe0910862008a84c7a3138cee78630e06262762ac991b4882349d61800454263d189c6773c318b030962ac991b047587892bd0c000801839c54263d189c6773c, 0xa6d320b840c1d47a7d4e33ae204079a454aa7785452ad16002038486468a469670f62b178c86000408acee78130e18c30e239a28260038c56773c0998c581c372183031751564d24, 0x1e8b2843118011389aa55dd597a0e0011b058099ce70cc19d97e061527034897799852bd188022b52aa2360b840c1d47a9c7f1619c61349d834044ca157e5f245545820160022a77, 0x4be015e040004c8115399a31500460c4001c099022a2cba1d8e6262e9f19d892285926e0550d416b416000381320455b18a338b0001320457161c39c30ed83371b11afe829bf08e3, 0x3716c6276c1b63146146be8c8e3022e80c2a4c25ee21a07909a8633301dfec3380a5de04000e2806600019554fbb53a9863001053c42000b0dc31c184e2a76c5071b0612016c6004, 0x11c64ce2d800638b291480031865c0d04000013023100070ee2c000100c13620700004a554ace090531426008a810080095010080096100090c97098625d59810001c099022a2c, 0x46ad4845b00184fc7100010625db9314190c99334b823429e434632dad3166937002185e2d96c0004a92e12a933f17cc600025c98a0ca9430e62e78a2c1c1a292d0b6b8499f8c05d, 0x2e12846eb75130badd1eb0cb4577f0f40015cb26d86582e800088d5a908b600202c04a2ea81480004202cd237262830ba6e0716ca47c45a48b84731d4080001881218694916d7071, 0x169daeb2e168000462d1284b83e22d3c632916cfc28350f46a345696c00c4bbc1708e6520f538a1c3208f64a3462a18761e8020b01c25c6e4c75c030c1527897c5c9507e29c0cd, 0x80400b348dc8ba001881080c55c51285522de2cea72251f9d4082c3f8b600023168942a916cba934b868b600020c4b6c5a2509707e303c4c65fc5068a48f2524700c3383d8b45d, 0x4c078d0eb7b07584890001094863badcbef114aa46a9443000084a75135e8b6758850c00020c6e3728800cfa6e34200e40000dd0dc0a631b801740fcf99c7c22859546e00506cf71, 0x253a89ab61161b005b001f314ceba0586ae040000083144a30b65d1e1012a86c500cfa6e401a0dc00b3c412a00022d52e064600008312d9747875205c6e5103962960865abe89aea, 0x4300008955102e1ec4553a8ee160c8a682dd0aa2400045a2004ac40307d048600249680e05d2944800001166912eb15700c3f181e2632f869326e000c408402d974ea3c44a30dc80, 0x46ad518064986924082a9dcdc001896c806e1e1c8dc00020c4eab4492183574019c816c55c3111272001f8c028789a454615a2240004492d10c8962ae2887e30509e35214289880b, 0x31f42cc5a2076847f0b00062402e878d0eb7b07490b10b00008402d9b8f98a6762ee80322859698905a4cfac455038e41e17ba40600030a45e8817800083162ae1127200010b66e, 0xb000080380c14038a20059d4223b82168321797442ebc83fe6b461900008c5a250840799c17d1e2f0015494b4c60882c0002102e8010b31014c504d48fe7d299211e01000108076, 0x20c58806a6d3080ea3b86411411911566b01e24954100a851c232000104a82b90318a450001062c4031dc32b426aeef682190c80050489d70c320000e030500e288016750886577, 0x29000094aba28ae4c506148f26e001f3140bba16c000400a342c0303901894d035312e320fc3cf80e22801fec329879d6320062caa16000100701828071416620c83e55252d00200, 0x362589761100400042000dd4017d234fa973be28340826a480200018040e8d200588a52bb8c986975d5c8060002114028d0181c2cff29900b61f112eb186e05a7c14c5049fcf252, 0x231688320001026c4030a8ee130001044133b8a812a2b68598b44105090a13000c4bb723aae924610b00008220580d4685050818a090001282090531406000210006ea00d2aa567, 0x3081d6a4500010ee40750648ac51908051423c864003100901d4132e884527575a0c4068613d88a00020c4ee01203a8274d0cd32834219174ea3c5a185f497bdaa870150a3843200, 0xc19a0bcda7c8d490336b114001c5a24b1809b6824001c5d25ee419000c402407504cfa770c914ba755a1857497b904c000418b11d413628c84142229d4d291450690a450001168c3, 0x728a6e000114e5b000f026451907451423c948000462914001c0984c001c1884c02402e9d478450f3ac3a121526184687b0f00031c1848d0cd0900008312e9d58819049c49461, 0x48800dc5d390a4a47d430a1e2ef152d0c25e7d4b9d44d10198e28c000125a8600012567d000c4ea72001488a322d8a285433c9b83a1538881d4ec2888d666e000c4a251000114a71, 0x660fc2aa8138011a1a49dd2a4065ac56552c971d84ef1354d9840e05b181c00b8ad44f766303418c71380062684d80038814080038a24d000394c4c00008464b00039544a80008a6, 0x7c93cf40a1381400ab469ac0e0e1354ace06bc5096ac68aca80b2c975f84ec2779a8600003a35566b49d4ace06a12d62b2a964b8ed786309c4d443d89046eb130018c301331cf624, 0x469ac0e0e4b899f010138a9e2dd67188ca3f0ab28f6e02589488eb6015c0a0046b09583e9c89c00ab469ac0e0e1825c4cb58acaa2c05084b230c263ab25d1b350f9e2ef39c70f739, 0x5a81aab54a0a4d6eae7c235566b628692ea2051182005361d5e2dd67188ca3f0ab28f7392c2b18025028000c0749869449746aacd6100289c54f167194b87b028006005aad5282ab, 0x2a358aab03be15cb75a81aab54a08452493a6d308c100683d54151b0e1c20d0023556077c01aab54a0845246b4b840f64e283b4b47c1219054c01395c70ca08000ca67788400007]
private def c_1_1 : List Nat := [0x390a4a48c48d552a964c269034d0b885069b66944b2cf7fac40a33030000805028018a8d5581c0a6b7c2b96ab7aa81aa94108a481a0a08190f04b26885da05003c4f862269e02000, 0x4d8403a91aa8452a9a0bb34b2ff588149006003addb1a2387d6810001b8ba72295840c10088a0f2cb0a00ce206005552c9508801300d40d35242175bb6344708000396d06800dc5d, 0x566b012000711011000185911868403b5b75b443c322dd0a86953cd5ab2de0aa60234d15840001c438440006164461a4548d54225d0f25534120b8400052b09b8ba29390183c83, 0x3064240759115f41086894025b1bb40404c75898010dc1090bc091280062691200038970f80008b50900008c4080000c2c88c370410008f0e645190443b42ada54ff5607b682406, 0x80652220753b0a2235986400330c8fa0b019707dd4200c80008b70f8011eb101881021900018208d092e83e1903914182613821fe6a3c94d822076030001c020201000164444e00, 0xb1e4be270b0003213030404cdfa396cba273810d9a51c3ba842270023d63428189c003442020d43f7f8980013b08182142018c9340d409742c21391f1d6928d11c2c00099f50c06, 0x3f4370427240cc60d1008f0e645780ac2c007dbe494352f3384e000b0982c001309c60fb1a0644c00240cd96300018494356709c005f1306508f9041ab28ff130009260660640019, 0x7c9d00c0003040181613804781304c44fc251c00400045c0e00006060584e3c195088a0120040c2093909010337f1d9146f0d38d0a20048003804508cc01155209c0006080585911, 0xb90c0f2cb5485c1800008b2230d3f01890eb3a0e03c4a74338183506000080c06001882788c37050e15bc0d02e59d2ccab57c9241800164461a7e03121d6b21c15203050480002fb, 0x48270a81100004587e03120940c74338ca3b1ab68180000830fc741c0b00c4888c370467123c0222d325c5840a471b460cb6d0e41800008b2230d3f01890eb3a0e03c0c33bc0222b, 0x14b30f415700e80c482fb9c2200195088a1d141e4180016444fd0d03121d6090f0302009000305911869f80c4875878220c000702211001f8ef112443a1b827588718693a86c1571, 0x604c900647924c0191d14d06e054c902acd069cc5c8b098000209060ca8411131e4be0647924323a353addaa982860948009800121008914641d14508f21100004214d4c0244c1e, 0x5baf2022a82bc4d419000c512180004c121114878905f7385800010984412260b018905f3cb2c06394d2a6e4110000426110489892600c8e8f4a9055c93416000041226228ca8543, 0x48603e193a0600009300a030ef0c00038820b000020930045987a418d074d47061c2a374d2051cc12b2a56218098000209098443c29418580c180f864e8110001032190031452b1, 0x242672040cd7f05b9404701800180265f78bbc48615a248540d0802c260000824c0110993c2cec0c0404245190bc4142829e602630d2650a61110646a346e84c00041e8640001, 0x8800020a0484c0c5f3a18470f11484400010484c0c5f08840300b3a184701913829341601938f20a00006e20aba034f8506a03c140000824c27409818be354a06400b449034160b, 0x88019b50b985dbe0e00071260c00004140904114640c14508f2412123dfe4e039ac2c0e03800128d05000120a04800260a088a4300a00012a21800044140909818bef1778a848b4, 0x6d838000905004100714bc454b477af9f064061cc34420703c3ce70e94c9cb106000120106038a1717c04635619f83db6664084c2ae107800f0ca0a04c000900941f0ea8919876db, 0x2094e84eb190780600050241002141a80aff01000120a0081c520878bbce62a5a2f9f06406268f60e0100c04000080e82060f93d98e70a8e846aa0180038040100800012732c7236, 0x109404000281a2205000145806000041408028000202058040002080080003009d0020001024240300024140216445570dc100dff372a9f19c0d020080031b7010000a010b2230d, 0xa0201828020400800040d0180004033e008000201b380a00030041455018000a03]
private def chunks_1 : List Nat := c_1_0 ++ c_1_1
private theorem chk_1 : checkSymLeaf 946323 1303984 autsM_0 autsA_0 autsB_1 specs_1 [] 9 9 511 63 680 44 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1303984 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_0 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 243360) = true := by decide
private def ptags_2 : List Nat := [0x5a27101807138b1802b38b1001d38b, 0x5a671000526710005e471000564710, 0x564810005a871000568710005e6710, 0x5e6810005a681000526810005e4810, 0x5e491000564910005a881000568810, 0x568910005e6910005a691000526910, 0x5e2618005a2618005a9310005a8910, 0x5a661800526618005e461800564618, 0x5a2818005a861800568618005e6618, 0x526818005e481800564818005e2818, 0x5a881800568818005e6818005a6818, 0x5e491800564918005e2918005a2918, 0x568918005e6918005a691800526918, 0x5e2520005a2520005a9318005a8918, 0x5a652000526520005e452000564520, 0x5a2720005a852000568520005e6520, 0x526720005e472000564720005e2720, 0x5a2920005a872000568720005a6720, 0x526920005e492000564920005e2920, 0x5a892000568920005e6920005a6920, 0x564628005e2628005a2628005a9320, 0x5e6628005a662800526628005e4628, 0x5e2828005a2828005a862800568628, 0x5a682800526828005e482800564828, 0x5a9328005a882800568828005e6828, 0x5e473000564730005e2730005a2730, 0x568730005e6730005a673000526730, 0x5a9340005a9338005a9330005a8730, 0x99062010910620108906201005a9348, 0x89462010b9062010b1062010a106201, 0xb1462010a9462010a14620109946201, 0xa44620109c46201094462010b946201, 0xbd862010b5462010b4862010ac46201, 0xb1882010a1882010998820108988201, 0xb5482010b48820109c482010b988201, 0xa44a20109c4a2010944a2010bd88201, 0xb54a2010bd0a2010b48a2010ac4a201, 0xa44c20109c4c2010944c2010bd8a201, 0xb54c2010bd0c2010b48c2010ac4c201, 0xace22010a4a220109ca22010bd8c201, 0xbd083010b48830109c883010bdaa201, 0x99ca301091ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd4a3010b54a3010bd0a3010b48a301, 0xac4e3010a44e30109c4e3010bd8a301, 0xbd0e3010b48e3010a48e30109c8e301, 0xa4a230109ca23010bd8e3010b54e301, 0xa20c40109a0c4010bdaa3010ace2301, 0xb48c4010ba0c4010b20c4010aa0c401, 0xbd104010b4904010bd8c4010b54c401, 0x8a4e5010bdaa4010bd904010b550401, 0xaa4e5010a24e50109a4e5010924e501, 0xa48e50109c8e5010ba4e5010b24e501, 0xbd8e5010b54e5010acce5010b48e501, 0xb4925010ac525010a45250109c52501, 0xbd525010b5525010bd125010acd2501, 0xace25010a4a250109ca25010bd92501, 0x9a506010925060108a506010bdaa501, 0xba506010b2506010aa506010a250601, 0x9c906010ac506010a45060109c50601, 0xb5506010bd106010acd06010b490601, 0xa45260109c526010bd906010bd50601, 0xacd26010b49260109c926010ac52601, 0xbd926010bd526010b5526010bd12601, 0xbdaa6010ace26010a4a260109ca2601, 0xaa507010a25070109a5070108a50701, 0xac507010a4507010ba507010b250701, 0xacd07010b4907010a49070109c90701, 0xbd907010bd507010b5507010bd10701, 0xb4927010a49270109c927010a452701, 0xbd927010bd527010bd127010acd2701, 0xbdaa7010ace27010a4a270109ca2701, 0xb4928010a49280109c9280109c52801, 0x9ca28010bd928010bd128010acd2801, 0x9ca29010bdaa8010ace28010a4a2801, 0x40bdaa9010ace29010a4a2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0x12400000114000000c4000000b4, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x674000005e4000005dc000005d4, 0x79400000784000007740000067c, 0x7e4000007cc000007bc000007ac, 0x8340000082c0000080c000007f4, 0x8ac000008a40000089c00000894, 0x8dc000008c4000008bc000008b4, 0x90c00000904000008f4000008ec, 0x9ac000009a40000099400000914, 0xadc00000ac400000abc00000ab4, 0xbd400000bc400000bb400000aec, 0xc2c00000c1c00000c0400000bec, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe2400000e0c00000e0400000df4, 0xef400000e6400000e5c00000e3c, 0xf2c00000f1c00000f0400000efc, 0xf4400000f3c]
private def c_2_0 : List Nat := [0x32fdd08e269518ecb533405a4acf67c012c96e293c9f0ae7801038099f3a003c4c0dc98cd9205a7655868ae8fce0013102a89e2615caed4ea9577c560e35a9706132912a56d1d9b, 0x87e7eab560d922b07655b1eb3a10d2813c05adc834066032273e003c4c13e90ad968c9a043b91963ed0800744324b4b400087c26b878aecc2d36ace40e0297cec80826861a244a10, 0xd042738973b2ac34984816b4200cfc26a27898572bb53aa556ac1b24560ecabace80349f4856cb46443b90ba3e64e800109502791e0c32449200a0cb3f400084d44f130ae576a754, 0x72b5f1cdbce9b11c8b252d874a55280182a5528014a1e13b0d4a000e89982c10062b1cdb9984d238e0036f1d986d8031d9ac700335a2d1b9734002916c6ec2d1800a65c1c30f4400, 0x98427419c81a9490b6cdbdce24d6d2fcb4592fb5e0e6c52801c8d938b69f06e2cc0d6c00d0427389780c0cf169b567e613199572bba116e2f299b7be372c233885b2eda96e64b459, 0x5d21013a0003e1b215cf80207011e391c454ce000c03c5f8f000789812338b6300f17eb6001b8af9aa8d70f130ae922a6d9aa1c6aaf8ce000a43742e6800ab68890362d733040078, 0xd0002b878aeba4e0634833c34078367142177ec70cd9f000441510ce000f0a560da6d4245b670dc57812611ee47167ca899d0ba4220e31b3c1407882d8001a0a8619d2fd00bb4200, 0x78000e1a4420b85526d20002e1093690008f3c4c2a35caed4ea9552467f4090438ff3e003c4c2a35caed4ea8b6aa92036a5609b8ae8fcfe8120871fe84001a0ae859ca1d00245d1c, 0x1206ed56928800f0a560d46615caed4ea8b6aa86c91a11e23dc8e2cf969201ad033c0ece546917e51780b82e841e002612f6f470826661a24bd2886bc04a062a2f94882790bc5723, 0x1e000f0513b546615caed4ea81a0ca811e182b9825e975fba09d55530b96c001e1e14a513b306b95d9821120cf0d2813c8f0515cc1204b904cca661a244a0d94210005a31ba50800, 0x3fa5c40c1000682497771b96c0040260dc234bbb4ec0f52802613160cc8a53342002a35c3c4c2bb53aa295823c289d908b648168c89843a3dc8e2aa8f81ecb20925a50a5d1784b28, 0x39b2411f6b904a88d6aa480cd5000546ae85e0a43abdae000e02c742f0641d5ebc000804c08d6c002d94b34a55b1d982f03715c40ee540b0c60754a9400ed81c0452bd5d875e000, 0x3f5ea172e255ea0003c5f40fd7a924b88d6c02742003407971a0003b9de117780204f80a8d6b92e962f0402f5ed7400d1559b8470380af1aa1d242f5ee327800156d178571d307, 0x1e2114aab60b44e46e1026204bd5d87532ef7aba580151a8625cea1368553a079bfcb84972b2c7cf50043b41a00001c1519d0802041d77aace02c08ba8302f7c6860d9c7ac5f40f5, 0xd2002512a1357400351608dd2f5000806429743c0003c4229556c15b35434d5000f108a555ad982d1393c1ab034cbd490f87c861aa001e210e4a555b056cf081346ba487ab55aa00, 0x9198908004a8e0a689d38034ad82099987a6000e0a6c3d280034d1d20574a70601434c3829a35e610d2001b09533041e7a6005760da26c25413a5003a4e15dd13612a6604bf60c17, 0x79001fed2336a0003820b634e003314db1a4004c263329994836ab6a8007884a0504e542a1a9556d16ad11e07f5eaedea800d690dda6d3842bae8d10542ee56c378cc597fbc85e26, 0x1c87940a0d0a868484d10a4abd269d12f23f88064e8790007872295028342a1d134c8484bcb4528069793e920d3c800ab72b60cc09830c8e2175eaedfade37165e5a8310985f23, 0x590275200d41ba055d55c27521ed50546a188368412b8d4802041d84ba5f04865044b91275360142f3445f540061971cad804c18e2177eb78dc5981ea40103808775000100c9d123, 0x6a5e5a82bd75083c3faa013142e34958171809e45ac000f3539a424257a81919d973aa4f27c35ab000161e0d064af5400791c909091e2ad82b691af577a8374083a99d48e34ed8, 0x2e2de1e7d13eb0001a0b261d06ed5801e484848f3539ad5eb1767e919d96e06906ab3aa03706931a9000f3539a7921213a837262041d4ceb040760d0653ce908c49d40a028be2fac, 0xd66b5e5235ebc801a9791c909091e2875ab691aef506e810775c48468e0927d0f3fdfa1879001f0f90c6b8003c559db35ad006a5e484848f356a04f25d826e4c065d211894ae5405, 0xd4868327f502792e6e813a450115e44a561dd50a9de7d2e66800804c1b84503d480078abcd14b5ad5791c909095ea057cb9154ad9438d4a7d31aa2d24f34000c8282307d48010909, 0x600546abcd407440574ceb9501803ba9baa9130fb40cb7f925ba003708f50bcd500078d5395028342a1bc90852a269b49a744841409ed5036410f03148003c6abc9090955eb4a59a, 0x5b14034bd408806c327b921ba3824e81a4411e00168b305680008d65041ba00cd0f1aaf23921212c1076aa04e9600546a505e3743a990c3ab422659e834ef344840a000609ca04e9, 0x4ca803a078147cd807002f167a8054823e6b34c12041d79000f03c3fac834881ba55b0096a8017a811b68108001c69c823769308925b73148013039140003c42425aa7279668a4c1, 0x42da4780798daa642499cd612c2a8cdc91529ce2f36419d6364114c789720acc8e49aaf25c0d86b1a25ced444d1eb640e00051b132f20064f3cd50021478781c14908d51b2f166f2, 0x5100110c60d1ad2e52002147807559cca43744308241a2da812eee85828d31f038010b69a89e2a56ab590640ba12c285d8bb7e36e18fb8e42e991c9354604b39adeea6702a64e600, 0x546a2e393974b05f93001c5f1742b64c00956f05ee8002e1618771000253a7735c05ee1e192ed3a0050278fe32974b0276f004800e851e5e63e521bb44917a735268141a450a8d43, 0x10ca94c292900156d1cf0b4fe3214c1b4000ca39adf96cf0010b985165e40071e0dd56d124651cd96b78693b931b0c97906673de5d2cb88bd2a810806186f8109595d9a003997abb, 0xcf0010aa04f0280b1ecbe789088610483307cd0010b691ba2184c609068b6a04f25ed5293f830432a530a54400cc01d0b691e4814597cd22184c62904834a04f25f405bb54a4fe0c, 0x380b022bc92cb52d935e8ca0c9d5c468609d000bc3af9c980178f867b980b1709be64a5919397265c4ec297030928002a18976b0001a40a65299e0a8d65d2c5e0bf40007c3c8b2cf, 0xd1651103820fcd6a80f885495b0023ab7250025ad09d0001d0b691e660a4a255b47341a44122dae6b5e8015ac4ec1c232b7a1733ce529002d285cc66834882439adb6b5102b5907, 0xcf35c0169291e2d485a8d4b178dc7e4323926ae532d97cccc6643c5589256d77a67b1ce547179ae0087c49e2f433b5c0052cd81c7920adaadae5981c10ac6b6caa0646b001911ee4, 0xb2d6acd674ec95b2544ceb9f2186d1adaed19056cd60029216a3523c5a6d594cb65f338bc6b9122db0c368d66468b640052cdb68d6d74ca473c6b00149b43c7941c22d731991e8e4, 0x6c8005a4865a98721e51b6c003c429ad32d7291e1c4e332365562d6d00078eb689480e6383ba4155b9036400187f12032886b800a485af9e2c169b5586c751a954ea8071e55ec958, 0x793652cfb09b40002d24299e4004c9ac0e851e36d2cf1243edfc136d80196c41cbc4003c82264d6523c01d0adb7f36430db000f20899b4948f16a75bf848d96782a40b9344616e2f, 0x9b5c0169291e2d43c75891a2d042d46a531994d66f399d01d7c775d2083b3b814f27b5b9f38da0005b8193c820d208006b291e00e851e40d33046bb69b6e42c394c8cf6f0285cd0, 0x2900079694281ca478b51ad064879221842e12848332603800d769291e2d43c75891a02e8e40106680f2dd0600291e0d6d0174be3969b50f1d6247db5d401a50a0d042f418012cfb, 0x55e9f4da4b7a2421289089c64bb418000e3c98070d6c27b1204b86c29ac00070e4c07852c2e18908863048341983ca5409e05032410c209ac001c9809448ec558bb46ccaad46a754, 0x1c8f03c6322586481bd25576f084a2420d191f97b5d6600070415621400071e1ae81413c1ca8543a220d10c20906833075002a404133318d600391e28141a150e8945a39206f49, 0xa781a068780400e50d0401306388c89a17ba3f550bf0080400729819974ac1694eab51aa54da000985def378bd5ec5b7c55df746cc0050282783950a8744a2d1d0acc3314d5872, 0x401217831340001038f17cba209991304802083afb0a279341a190000e6b394c19801a8d4ea95516bc97441008007807359c998d0824c263329a2166cc644b0e7037d12ad5824, 0x82e1e81411900002d1038f0644d8e2b10453428dd8c32003aea278a9d52ab56ac5664a24249dcd65e61955f6144f2683482004a252703580002071e104cc8961c009a9e0a01a304d, 0x2f191c40700140780700bac644d0e14a0185176180200280c8780175b440f403c5074637a11ad11430906a88a04f1fc9a0c904a8142a8893400016881c6552a25468789d1d0b1185, 0x61451ed2b2462f2957b26372d58b2e3f2f5ab36433325b3e453b92343561f8e2e8c8003c0e01c4a527b01c001c00940797fc2e030c2ec0c01d8cc1692308ab6131b066b20e09a490, 0x4c200f0501e42584481baac6c355eaee5a2217be464000094079319901ed29899da920251909156733218dc8c82c8fc7cc503800a131994cea352a9d52d36aafd82c36300a7c7909, 0x4bbb41e32001fd7abb07d74c60019135cc014014078ab688d8907f5eaed115d0794800014c200f09f1e16d56d11b0d4587f5eaee0e22d4410d2a82b16126d86f01828178b1340001, 0x1e01cf05000a006cab1ba20d740a0d0a8632a227c1f2a062045652748c5d0214dbcc1a2b0007c44e88205866668e1480007190f212c2419340001401e0a03c4c0c89a521ba20c61f, 0x1aca0073c5028342a18ca88014027c7836558dc56a0064a8c07015694881f294118c2220ae6226c15800cd2069444d80519bf16e130f3e8a40043ba5e631330859d11431108800, 0x122ad745bbc242ee6420999c8a68267cb22b0001ca0783968da22b001407807a01e28342a18ca884d15e8da3a4d3a0d8c07001400e78a0506854319510786b15aecc627446986e2b, 0xaf0b7f286030d87c0e20883fc162707841f800a151a954ea956ac5664a01480acd69f1e1911ee42eca81e881f9210e5982271fc6609c8230051f80156d116910000700940782b, 0x7c84c7e0003940782b84b08e44866652aad0cabd87e5ca8d52a62b000f05709039c998d07b0053eac3e8181b0f1f8000e01280f0563fa01e0e480a0b468437a1a228863428d94c2b, 0x480fc886472165330426badfc2409b5d75183400400014f8ad3032285a6d55fb0586c4901f81de42d399340050b4daabf60b0d8aa35298ccb1794c6e5b1f97c866723926ae38b299, 0xd1384362e588c8001b123ac36000201e63329a4db0b38c3e27102b00010a007000069f5ebb01080654401000019fd3ea15ebf62b464400800785000a7c0e2bafda53032b05aac362, 0x173b036000081c098bca6332a4032e3747a26163c499058e443825c9319d8d51812d4632000100e011962f298cca900cb8dd1e88378f70ac7201cc8b1b24d51812d461b0001c57a3, 0x691258ccb1907860c478b9d9a421e09e26bd130f0002119be87800021fa9c320001002070dd028342a1d10ca40298e18c2b000040e6520104ccc60e0000e1b190ac5ba3d12c43825, 0x38103740a0d0a87440e0ada44032b09103c3598c883c0001c08c2441254cc6658cc42e83803c5511642813c460644c8800008100e1ba05068543a20728b473290347a2a52c5cb4c, 0xa0d0a8744a2900cb4744308382b563487949a598e9a33194b0601b0001c08010dd028342a1d10382b692b080656122092c61e110febb0403c3c30833ec2c3c000a46621741100001, 0x20196a61c61552ab56ac5664a2b69428bc6b120954cbe1d28d88550ec1036000081c081ba8d4aa754aad5ab15992870ca403c0b892ac3ba99e4c62aa09f69f0a0ac00040081c3740, 0x7138cc85856c043c3a000700e1b021e2d551a94c665359bce674c2122214cbe20b4857a89d8e9c4e32b16130fd0cc005600518e9c4e35699056000d812d21c000040e040dd44f152, 0xdb0911513c54ad4241589614ec20b2c743c22389c63e323215a120f26202561580196f11c879464400011c89172b80c8906f06078000e0103678615a8483a2ac05e258720e8001b, 0x6da41610c04d01e53934001b02006663a3f98c100f2dc19c2160b000360715ccc7504630e1a4411e11086c40e99d683c000063b1e3791000a35390c780003cc6643a000700e04, 0x10369781c041e552a3b5ca5b1e000081b008ad84881e134a05210a5e0208078795a036980c001b76c073a688835a140301800027954020a4000206c9a584bc041e1e76ab4b650, 0x4400c86c61e134a097808683c805d8d8060010960a4500006c0e0400ccc7438690588236402cc16430001c56c24400c7904630e1a4412210d46c42a074ceaa0180078210b148b03c, 0x1580036e6a4858001b0201d10c215ccc74031e27d0043561f42c061b1114c41018000e040dccc7438530d976bd3194b517121800020405848350750064312f1e000360415ccc74c2, 0x138d95a27000100f52a891086383b81a145c069ac8600561f40c430006c0896ba8c800010386c08032054aa3331d5028342a1d1a9016244be003770910b94a85530d0327db5c5e81, 0xa35202c4880110576cb75c2e573191a2143770955b92f139ad241306a8456000201c021b200f13e43a9546663a401104f0a761a0a1011380002070d8108152a8ccc74372e1acc65e, 0x38103640a9546663a1ba0532a0d487434bb5e1f06c430006e0302370ac00070d81002032054aa3331d5028342a1d1a9016240add60300070081b0081c0640a9546663aa05068543, 0xd540886187e95524dc0989c000103870081b2054aa3331d5028342a1d1a9016244bc6ee101c9cb96cb75c2e5731910c9a9e4f868307c49210abaa7e8c800440284e1924061340001, 0x45a49e032693952a091cac9964119000360401ccc74a570cbc64dc09a793e920d10c005576170bc6b1900002070206c0640a954666371d5028342a1d1a9016243865e32139f16c84, 0x353bd50321c5c46400020043607998e80643139d9e0bb5eea0d4b2d5075eab619295a4e54a9040ccb1cbfc3ca4570f864000c0bdd3173867072000d8100e03998e94a274f27c3476, 0x938f476253aa984639000103627018c8f0513b0f120982d1b92f03079657ee4578ec447519000081b0190c643c4c1b92e0fd58c800040086c0e43998e84e033b2d9e0bb5eea03baa, 0x4360401adb52be5ea01306d4f8c8502a88cadd80c3443818000d8100e034c1ba0627a8a42a45a2cb91ca3930c2994411c80038040d80d30902d1ba065972b90f16a4b89f56bf, 0xc1c65e3c000060ce8350e400040d8c84e034fa60dd03061d96c231d1d4f5332d0fcb22d723964e3b30afc18000206c06983725c6439998e901a95e83356ed7449c625c6f384b40c, 0x47aa034203b14000040d80c75332189d2f03742fc34153b3e05a3d72388a83d000ecc8a4708f47a000081ceca605905704d00010021b03d46a46e36c0d7ea95c16482e4520ec8600, 0x600c863d71ab9525537bf60c1838cbc7a000d8100207138307533a8d489a03218f4d506280807641692e0b00a7ec6c303d0000cae2765a90763e3a3942a587e8ec00010200cd427, 0x168f4001c03810360c018e4783a99d46a453b54d66f399d0c84e9781868ec231b3e1d22d08e725ec98819e2eb5254ec94000086c08071380cde6a8d25c82090d234a6000d8047533, 0x18e47827371a9fae908e72551a67970d0448bc34824a530bc403b540bc00043ea981a363f2f43a2f750bc00210f2ec94000e06c18031c8f2d43a12ccc7a4a37141f0fd2b96162e1, 0x60c806391e0be4d2b088bc00040d83006391e09c7a7817a5dda1a2e1d876bb5e0d85e000d811bcd213a5c34768180f50bd4248ca6e12d191fa680f34d60541d8000801038f4f00c, 0x353f4151a679a0be445410440215302800010206c3803060bc760e4b9b9faf835278223d1909c160a3b42182201684ed4a892094b00d3e828000c194ae4c111e80002e9839b47600, 0x3509cec205415d285450a302b0607041810a760f89e688cb508c0c0001036071380c640c17828303c974bc32761a8b4f0c1d0b75663820b4814000d8100207178304e031d8392e6e, 0x6c08031582942273b2654e1d408e8a333652381a11000043604018ac14a04c89cdc6a4c068ec205415d2854063e1fa5869384d02d53a043a0c00004081b018ac1499501b9301a, 0x85468b855379e122e347144c40d8843422020031d9242088000e1b02031da031d8ac14a1502644e68049121a410884caa5448b94f733016a074ca3f03404000080dbccf2a9b5fa13, 0x52644e7611aa4b4594a03000040d81c180315829409913a60348c3b2840415743dc1c1060429d84f344bc882d20d71ba020006c0204018ac14a04c06942273b03076fd073b404d2, 0x5e8d83ebe4bc0466e87b8a0544961b20064023912226801800ecca0780c001b0200c560a500303402998eb5281010003604018ac14a006068049948244b20200010360101808da2b, 0x8187cffa98222184082903cac588324c2e08000103601014cc74984000c45030f9ff5304051d984082903cac588324c2e0c00010360700ccc747f200dd647c0402800040d8080e01, 0x127d3003a89e12152b50fc8049173c94c771205195240680c00040d8040e98998ea8080a0d0a8603d488a061f06020814659520de16243adfc2c1a41c06000d81002024c2000622, 0x18112e1a3b22010510602000010200c36024b869106d3b08d525a81965280c1feb1ef2d4585c968d06000061b0380875330d1d91023248b9ba430600037aa5e820001c0206c0207, 0x1b03c92f7060cc2a6d5c4548208000103603010212e1a3b2342ee86e8a41e000201c04030da5c3476444060608061251a171c839baee122f5761d04000081b01a5deef80a830001b, 0xd2801618970cc624d59e301e000086c08030101dcc0c0d2801608100d984a912048f0b3b7c1cb6186fcb9fc332ca1580cb1f03c0008441d8400c000103602018040e970d220ec08, 0xc04d8c21530d952a41f37d44644783000070103c9208102984233618e454130001c040f2482184ca10298662a1c84400010d80c180b0403df10737049840f0000408020183f160c, 0xabe6df1aeac062b4df9295022000081038030103110c20d02c24a03f9d20f6a0c0901ea6170965cc82603c0007011249d2e0780002070106c060404030340b5003c92cb0884a0e19, 0x6278fe14288b648ca06854001b018201e6e7c0442bac0d0e65c8c0713d80110000c080701030ec1a3f844922e5304c00010380c3604061fc7533a8d4aa7545003c106a5415cdc2b, 0x403c561308924182e6092986890805c7208000040e0201810260c0403cd4a8370ac92cb3b85434171c839ba101db01e651279617abb8cab03a46343aa1c26060000e0202124260f, 0x886c194608800220e03d0c2200088380f42088002204085042200080128011000407410000383733080001c07040dc1e0007012a20e000300f52070001007009001800038103602, 0xf4102a0003808200c00855d6331b0a56706378580003060103610420444036d42f02a000604036015dacb506a088002207041200e00088080e4909800221608800221b065202200, 0xca2880488a8480002099dc26000611028000104c200c0082148b323834000e0403c061b0204c0415051f0661a4f25c42c3448a81a149100800040600c200203a102a165d8c1f61d, 0x160140003040381406000140eeb028000605088140003082f40a000680c6c030003c04100a04c180302004360e3e2c4340b502792eb3028183f1f35049dd112e00c006f09309d645, 0xe0101038b8010000c04ac010000a0300c4402000300c2609018000604081fc060002804190b038000c01378040003080316406000140c0d]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 946323 243360 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 403 47 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 243360 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,5,4,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 1693344) = true := by decide
private def ptags_3 : List Nat := [0x564710005e2710005a27101401728b, 0x568710005a671000526710005e4710, 0x5e2810005ec710005ea710005aa710, 0x5a681000526810005e481000564810, 0x5ec810005ea810005aa81000568810, 0x5a69100052691000564910005e2910, 0x5ec910005ea910005aa91000568910, 0x5a2618005ed510005eb210005ed110, 0x526618005e461800564618005e2618, 0x5ea618005aa61800568618005a6618, 0x564818005e2818005a2818005ec618, 0x5ea818005aa81800568818005a6818, 0x564918005e2918005a2918005ec818, 0x568918005a691800526918005e4918, 0x5ed118005ec918005ea918005aa918, 0x5e2520005a2520005ed518005eb218, 0x5aa52000568520005e452000564520, 0x5a6720005e2720005a2720005ea520, 0x5e2920005a2920005aa72000568720, 0x568920005a6920005e492000564920, 0x5ed120005ec920005ea920005aa920, 0x564628005e2628005a2628005eb220, 0x568628005a662800526628005e4628, 0x5a2828005ec628005ea628005aa628, 0x526828005e482800564828005e2828, 0x5ea828005aa82800568828005a6828, 0x5ed528005eb228005ed128005ec828, 0x5e473000564730005e2730005a2730, 0x5aa73000568730005a673000526730, 0x5eb230005ed130005ec730005ea730, 0x5ed538005eb238005ed138005ed530, 0x5ed148005ed540005eb240005ed140, 0x910620108906201005ed548005eb248, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010a14620109146201, 0xa44620109c46201094462010b946201, 0x89882010bd062010bcc62010ac46201, 0xb4882010b9882010b1882010a988201, 0xa44a20109c4a2010944a2010bd08201, 0xbd0a2010bcca2010b48a2010ac4a201, 0xac4c2010a44c20109c4c2010944c201, 0x9ca22010bd0c2010b48c20109c8c201, 0xa4883010b5242010ace22010a4a2201, 0x91ca3010bd083010bcc83010b488301, 0xb9ca3010b1ca3010a9ca301099ca301, 0x944e3010bd0a3010bcca3010b48a301, 0xb48e3010ac4e3010a44e30109c4e301, 0x9ca23010bd0e3010bcce3010acce301, 0x920c4010b5243010ace23010a4a2301, 0xba0c4010b20c4010aa0c40109a0c401, 0xacd04010b4904010bd0c4010b48c401, 0x924e50108a4e5010b5244010bcd0401, 0xba4e5010b24e5010aa4e5010a24e501, 0xbcce5010acce5010b48e5010ac4e501, 0xbcd25010b4925010ac525010a452501, 0xace25010a4a250109ca25010bd12501, 0x9a506010925060108a506010b524501, 0xba506010b2506010aa506010a250601, 0xb4906010ac506010a45060109450601, 0xa452601094526010bd106010bcd0601, 0xbcd26010b49260109c926010ac52601, 0xace26010a4a260109ca26010bd12601, 0xaa507010925070108a507010b524601, 0xac507010a4507010ba507010b250701, 0xacd07010b4907010a49070109c90701, 0xa4527010bd107010b5107010bcd0701, 0xbcd27010acd27010b4927010ac52701, 0xa4a270109ca27010bd127010b512701, 0xac528010a4528010b5247010ace2701, 0xb5128010bcd28010acd28010b492801, 0xace28010a4a280109ca28010bd12801, 0xace29010a4a290109ca29010b524801, 0x240000000c000000040b524901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xc4000000b40000009c00000094, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x89c0000089400000774000005e4, 0x8bc000008b4000008ac000008a4, 0x8f4000008ec000008dc000008c4, 0x994000009140000090c00000904, 0x9cc000009b4000009ac000009a4, 0xa2c00000a1c000009fc000009e4, 0xabc00000ab400000a5400000a44, 0xaec00000adc00000acc00000ac4, 0xb2c00000b1400000b0400000af4, 0xbcc00000bc400000bb400000b34, 0xc1400000c0400000bec00000bd4, 0xcdc00000cd400000c2c00000c1c, 0xd0c00000cfc00000cf400000ce4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xf0c00000efc00000ef400000e64, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f84]
private def c_3_0 : List Nat := [0x374466d5db3d1287809a95efd3499086bf68bea36c17bb0d8ac764b2ccce0055302ecc2a302cefe007eb1c976600572cd10542a40d33004ca6732005fefd7e005050794004890683, 0x20c759840a4432f30da81327821b18ce1269a588d99002050521cc00164d21d65c00833bad0af43a25168d48a552e9a5935a772a872a10993960007c3ca6ca8029a9aa68010677, 0x3c17380041a0877207e4e58e9609061559b001187eb39c8026d399bcdc017f419df2c21444c8af346a4d498809b6673400ccb9f32006a65d07997e1fcced32325824aa0801e0b99, 0x7f1871800260cc2a870a801079aa3dfcaecfa1d1a8b7f0066b157f419dda8b4cb88511329a4d66f369de331b8ec7e432392cdb9f32544b671f91c4084326a8bf800fe670934d5410, 0x3e9e9fb661915967790031d2c14a0800998d9880096461fb4c2a0098d06855cb96042b8d06638180043a5c438e0000c18fe0600080476a634017f98d06855cb96042a6ec65fc00d4, 0x4bba0da5669acef4c2478e5f8d23f9f8d1038dc69a80507aa6f200bfba2f20c41e30fa613d3f6cc5659de984397e348fd1d330b96e30b30004a377a5e8000c41deaf377bb5d6e78c, 0x620e65349acde76910f04d50a97e470320f89c4c003e1cc806e4f5763c01660620cda565988265799a4ee6b37bc8001883bf85662c84bd04da5669acd0020b35e6cc00bf831078d, 0xbc801041c1dc81f8d21b94d2c5610309802f16474cc2e70adcd62c0014c9eae29802cc0c41dff1ae8bcd048c3f9cb4f1eb2898f32051900dc9eae898010a1f0f654269e631632000, 0xc904029916462c8e6082b4c0e2c0044c1966c520efe2cbce4322fcc91fca8c816002f20c41dfdf8d23f99d90d3239b73896c900330810dc7954910b8e121910062c5590003f5ce6d, 0x168c52ced128b0000c41dfc589723901698d2a5990d13cd9b4acb3b30001883bf8b12f8d2390169972a5e7259ccc14874c64286540a72e44c000cb3629077f898b272860f8715579, 0x552a136470b35242630cc6d38648d8001883190f041791544c985474258ff418e0405a924900190973fd06384616b4cd2655b44c000c41dfc58972a11f1a405a598783b1f30af313, 0x6069ee2552ad9078508151aa01405d22d9a8d4d5600c0aaa9ee23ebf430ab0bb66a7514889860b755800e67c3dc4acc00502ac0a1d5487400a0558155600741f4ff1c418502097, 0x3d377031f6ca0d02477e2acdcc83f1fdfb1d0c03e353b9bcd6693215adc4cbd1b8910cc527aac016640bf2a7817153d575108e4942706425c26ab000781a8d8e8d4c0c059b4c6f92, 0xa351d2548a552e9ae83f9f5f91c8da191854231a4ca976a371c09b22318b05d7ce55e61d428d1781d001703a1755874005c6eb46cc06889e956807eb4e426740bf15600b33440d11, 0xc1ade8dc2daac007f3ebf2381a082a93600bf830588841d0e8b46a3a4a914aa5d36f21d260cd90973f851f88646204364634c293ab4029118c582ea983a00bcdfc182c4420e8745, 0x3e98456fd73a34ac0b4626c000c41a0096e8c6218fa6115b1d1a5605acc58000620efe2c4450e8b46a3d22954ba6a483a8025ba10c9b639b566ab0f8692efc6911cd0d40e801549d, 0x8d001fae73909df11a003a1904c6280247244d802fe0c418766d67a250f0135bf4d26568bedec581d000b064201539c58000620c589b260cd90973e985fae75a02cac8c16001d18c, 0x62984fb254dcca693588ce1773a9e4fa34fd739c9ecf81123a811b000769c9462c69004b4331e36aa0c01de8dc5996e34000f8691afc1846c001da72507d1a4692c73417e09c26a4, 0x62c95367d30c6c2b3163a5e787a7ea027d53522a84e8659861e8dc2dc6c001f09a19f839a980122c20fde90d3e001843b4e4a495378c5a4f122130dbf278001d0c1f93c000769c94, 0x43061fa0b3a351a4fc34648001da72518a1598a5e82a45509d0cb30a1a8bafd8d061aef42dc6801410f84d0ceb13dfc014e3f9fa3ae917241821111291d200a7286b73c000769c94, 0x4dd3ea554ab562b33c62ba5f90075c304598608e218008d8769c9462c95361598a5e837f522aa34273d2182807860632593cc8986cf58600186901a05e4399003017c3dc98018e27, 0x3e986351b7e4c4337f003c330dd2e4c4007e08c763600a728d525c0f28234000ed3929254dd3d8b1ba9552ad58accf218b25da442b314bd04261f0f3acba584f430001d8dd392925, 0x3d25dfa13631458f3e2700330810cc792036770003b4e4a495369159432fee864150811a98bf022ee2e649c2622c38d884e27000ce5d63e48011a9886662000ed3929254da4564e2, 0xcf000c240646740199cdb04443477e7000261c3c33600a728d2026cd0029cf15264b3200c905a3e191c243240054a3832348fe48001d8638a9c9492a6d769161139e2ee746331a7d, 0xa8546ab56abd6a7894a1d128b46a4d2a994d273c5f03878661b2247416856b6860003a58cdb489c000ed3929254dc31c44ecce6b3920696773c267805c6c8f1b001823d112ddee5c, 0x7c3c1b25a270003b4ea78d911504a50e8982c26170d87c4546ab56abd6a7945a3526954ca6c31645878be1498954865e0b6122d801986cba0b42b5b2d80016c4e24001d1b539114f, 0xc2e1b0f88a2d1a934aa6535372794cae58f17c29312a90cbc330d974168fae08db18824396ab158000e8da9c88a7d42a355ab55eb53c4a50e8945a3526954ca6ad8d6b2693809c38, 0x5bbdcb8b6002b1862296cc25d2f5b0016c27560003b4e1b50d2944a2d19114fa8546ab49ab52aaf4cad536784e5616164d21130d6c2727000722a73ad8014ea7a22a094a1d130584, 0x6cc3164ac61889ecf72d2b0014ea7d40b8f751c325c1942ab044c38600330f5970008a4357c30008d5a0380a7a81b64001da753c6c88a82509cc515d0e889b93ca6572c5b2c8d658, 0x27314567da1d1158b659430b8df35961b2a1560029d4f44540567d4a50e88f751cb8b0196fa690ad92290d950c000e04d987aad8001da753c6c88a82509cc5159f687445b379be9a, 0x6c9ac8a9a4b8796c00a753d1150159f52943a223568d90f9e934fd2092d30d9001a0268d5b0003b4ea78d911504a1398a2b3ed0e88ac7e348d0d94d284b0ac000769d4f1b222a094, 0x68a5c98542ab2d9c632837dea5a688006c1d272b16ce06953948f8a7a22a094629f43c1b542a5341931bd63a5a07b46087168800fd1b09c75262e6c8029ca4a7a22a094628ad6cc6, 0x25ab18e861909584ac000769c9425d4d580073bf4ec4e000769c94a78d91143a85109cc53e8ad58a45b2c9b2d146ad0f4fd25d4c6c001b0749cac5b381a4f8a753d11504a314fac6, 0x75a22a478aa4f2ad59ac2d800360ed39294f561f5c550803ad10790ad0558001b0769cac3c1e542ec072b000fc1b0769cf8523183c1f0daa5a819272b0a31f4c13558000f8769c94, 0x1f3092237904782c8e5088e18001b0769c947a8a600860d13b184ccc064a099800003b4e4a3d497397ec44e5000039d8e4b7a8006c1da7250f22873b1efe4b688006c1da753dc550, 0xad55aaf0000244682660b4400360ed39587e3fb4548783cbb15800561fcfd1d8d84d408d330c164d1000d83b4e7e2b11ab63e8ad10d17c2918d00c9309dcd427068a30c432b00181, 0xa7250a2fd231ca231e0039d8e51778006c1da7250f07950b1deaec77c79f9000b3b0001da70d8f0a17ba501b0069170c4df708fe3c00c0d3dc483521e1def750d6da323925464b55, 0x6ec49541738a2848265ea2800fe746050700050783e5250aa15317381e02ef88fbc23211634109a714c42224464c0003ca85483c33192900330520d864a09928001f8ec633bc3af8, 0xed39d8a4560d9a88a548581afb719c1300008866328a000769cec523e158367e319df1e283509c1a430a44a3946b09143219001fce8c0a6240f13a9e1a5097b3dd425c2f1e80a1e, 0x8c660d1d06aa02e0685c24001da7251d89878bd464a47c0d9fa4e392d222d8858a48c860fb7423188e85c1aa8840029ca350169ba00190769cec522633081410662aa906a600032, 0x20a659c5484001f6e338260001da72a43c8d190d928fc69048cf1a463c4523c1f25910bb0a9d800ac1b0769c94762906498693c5eb0840350ed09548781aa08e99864000ed39d8a4, 0x549d82c1e468c86c9806ada10f66ea7d9cb27035c7c60462cc0e7600539521e5025234c621a64a8556733800a0468769ca31b250f07011be18cd06ec2164d71f1c579103d4200043, 0x634c5ae006a0c9581da70f07c885db08c07a16b4e2e37670006c1da72502467460a4783e4b22176460ab4e18a0002b03b4e51aa43c8d501d9a9978d339f0666ec1db0713b0003b4e, 0x3b0c83b4e4a281f8b60ce61a8ce6b9eabb446c50d76601ea311c1a0b4857600a7252bc9b92b600032502d9f8760ce619cac8c8769cb36bc3642165403c0d046b8029c940d218884b, 0xf14950a1031c221123d1480076192b06c1da72ed1ab40f07d50a138338f51203148ce114634e162f1baf422000f06d52110cc6422000ed3a08fc2914800520d9480111880199c00, 0x52aa54c06058420c0500170f079593c9ec261a1b982c3ae59dab221cda2d2e7b58aad876002b06c7608ac9a419cc3511452468a07a3e63146421626a1022000d1450c51000d83b4e, 0x140996ec32e0d13af392a01360505814008841a4554390c219183f05801b8d42d391e8643b3e0dc7788cdab95db3a0e8943c04d6fd3499086bf68bea36c17bb0d8ac764b2ccce005, 0x428a04cb7028003a36a704548787b9e4654f0299122d11cbcc0a00a80a8c8000e8da9c11521e1ee794a01564914297136d892d75be41649108cb3028006c1d08c029ca43c3dcf294, 0x3c8a143950b21de6540d2582200028d83b4e4a29154783cbb0bcf750ac9a49d144024a6a2021d36d171bcc1c801c82e2e8c0802c00360ed386411521e1ee057e348ce5c709898841, 0x3e9fdd676002c1a0341a0000a36209647a3e1d2d56069383f8c4000882c3b4e508782ce306ad98c7d283f864871e8f986511c4848200028769c94201148ed51900016360ed392878, 0xf54d53210c904001da72500ab630d0e88884dc9e532b960d8691e6397c16cb9698d12ad0b0e5b63a00660363a0c8e1261b0004416051b0748259310d0e0767f66036191c24c6800, 0x5b318c24544268561e4386c000b028d83b4e08be0681b183f89c1a1c94518c6351b114e051a70b4110004416411e8f860c3630e8705126c8460001a044161da73663cc61d134aa87, 0x58769c30630c886340c9490e380b2851223180000a11591b0d60b1b0769c948fb6c961a28a5852380002c3b4e54a643c340002c6c1da7229521606a606000029ac6c5e058769c68, 0x29b0d6e13302c3c0d43c75401a0001422b2359b034814136c220008ac8361a7f068000508ac8d86b1b178161d181d8d04e8f31d8c1a288c93c290f21c340002845646c35b846c5e, 0x443091e270a8412c1a005caf77c8a30b24110001518b30482c001da72506c0508bf1a4682f3c4164c203fa8647a2014000508b48d86b058d83b4e0d2853c890f88d0e0b00045a4fc, 0x168443567a250ed96bb4cc9848f604d021359b1d84e22caa590e5408800fb721886837963706801943f9f6382db924910c24785420963689da6e61c86c01943f9f6382db95cee876, 0x51388e87148f218f5108000b9405845d0fe3a9f0f60a890203a6e23d3a9ef851a1cc83e48308481d00652b94487d0c37362bcd51b3410cc83a007c28ce21b0065016313e9fee51c, 0x6d248640002d083c046837dbc161935a24690431e065f06a9dcc73190000a094b1b4e8f83b398b51b518c8014e50a68b23000651fd8cc6bad0e131200328291e39deb0c118000b94, 0x1925c3c1354b9810198709001942a0c934632132c640002e5014474b8d001940e82c42d411890601e1921c420002810a840a1222874423bf8646b31909f6c465858b27d34dcee80b, 0x740d1a8241925c3c13542a5429a041bcc70e810642e0f8b090019402d3a9f9dc6b8aa0977a854e8279f34c4800ca5383a0b7c08468d4120f878c2440973af571084000574539a824, 0x7404c417a610f872276cb984200ca01468e8639508c970f04f2aa90443a241937b982600ca030ee6e7ab528e57a350e8a23006503a0b1089046793c31f2a5443884000510d383a0b, 0x9d0d9ea386a3fb1952aa55ab1599e0e9f0eb12ba5841d00014de7481b58c63a00016b87b8843c10a30dd987000714ec6c00ca5728943b3cda6b3499082d0f5120003a0b10832f223, 0x1470751a108019402d39f0213e1ec14388940c8e0854a641a49631040194a753c3ad47f1a8d888a18c9c150a216c5613438c03c2100650161d10d72bb44a18929ed8994d26b38, 0x2e503b4e10904f87b050e08512238d0101b54a6492c60919c1a9880858caf1702c42a2d4303400d47f1a48200ca0169c1d20909a8fe109a9ed43191e0df4409a5ce81e892a41021, 0x25d290d4b55d342600ca0741a0c0d8851143a2516f2230b519d0136a51c403225e390c1f06803283f2b31c4200ca034181d2085a8936a1cd4c1809a5edf57e995f436001a1b82c00, 0xc7a450a3c77c809e375707c0005bc830dab3102447c3913b992a7e8ec0c5c7b57afc921d00650260c4450e894511d1a8ef5491b5661b00650180d10a228744a2de44746a3d21ea92, 0x6c267dc63a0dc1f006500a130659e6d809adfa6932b45f6f78c15180f8b30d8000b940604c361f124db00b39adf8f934c64caf6fabe84c01940d84c180dbc88f1ae80eb1deb39, 0xde343e411f958dc967425c281b00650180d0d87e55289326d238d0988da8fe2b9fd2e14460c435141cb4e266d0f803280506034361f954a24c9b4884cf86e59b4dd02f1c86a2823, 0x23d9a06877b838b09a118000a0d09d3948e87f1d43600ca0141a0c0986d11434ed103f46a3d22954ba69ada87c239bb1ce849050feb3431118d662e961f2130065289450f8032813, 0x4da4548d4c61a9c4f53a09d662400017281b0684e9ca4a7a22869da8510fa236a1b0d6247b9bc74d663918460030a74b86b6f89001940284e9c88a7d40362b3ed0e880d4ea90f87b, 0x684e9ca45506c47254da4734063e9fdc51c0803dd56639905fe1a460180005ca04e9c0d11c9536915266836aa121f0f675b344a06f70308a1e8ec68392e06006500a13a70344725, 0x68000b4e7ba84e6048904c019402c95360d09bdce62660afc7a0d0001728783788990bc200f96813006500c0592a6e9d4f3eb8aa480aa34eac6aac2d2b23d18cf1786f068032805, 0x8414fa7f8e03400050dbdce6265d06c000537889701b006500a74a7024109623440086f508680005ca24584094b1507e0b088b60acd24044019402c95374e06a44266f89020e6a3, 0x31507ed359a09018ac7c8320c21b88c0005ca034187403a587e464659e6d809adfa6932b45f4557b0d0000a095501c21053e9fe380700017294e92a6c1a7408e6834aa0d9192c07, 0x12201a66a5a0acf0287cbcd22731ac491c04020000d94263152f4115802773d9f8904cb3352d07a8ea009000261f34d686a130000d941d871688720098000648b0824ee8a0900194, 0x3eaccbae03296dda0d000181a1a02159a6b3412004027903086e04006501a0c0d08c089b934a050b42be7456fa950100006198f314b3c59805000ca0180a0d060684696994d26b37, 0x4e820e6a3020000d940250910335a201a669363153b963c04c2600ca0340942a1d100e464b0340005036500942441e4e80d400cd8ad35a1a41a00029d0f342a187e8c88a3e29c590, 0x19c4f130209a6130033c1a0d006500d81c56091143c262c3f85a361a8f87523c71198c4865520d000172804a122287440fd181a13a3b8a934fa55469955a6d5aaf5a9e1bcb112, 0x7d60ed571b5db6dd6fb80680194c0e288c96431b720f8cc89584240001b2981c501046130ce2e65349acdc489643158eed3410edccb43f901901a0065302609dace6e2a9acca6819, 0x90912c2908803295ca250c3407120466d789adde6976995d45573088032805ae575b0047c01e894314258224a17b1822003909572280065118861f890019402607040d0d01c4967, 0xa7290ecc50f181d612150903c00ca068087662d3a9e11322202a6a4b2d0522a006500d4e2622066b4438c03c1e0001b281a40012b944a184446d3351816833994d26b36521d9d6c5, 0x1304954914a8407b1c56af0027f008000b9482b3402010001824e6631402400ca018348069878182a19a20ac110aa58c02648b08242d8e09801940f03034b4cb1a58a2a006503404, 0x36500a013d9f100d385205cc7f338bd8a8b2f8a4148d0100328040d0440246012590c6d3b3e18a72128a57c01000042202038080006ca044344c40011a61e060a866880a980ac96, 0x40249a6bc2e889f207006500c050091cf67c0201d001569c2a8488408cdcc87338293a0400014027cc083446070001728060091cf8964300b038a0684f2019373212e7fc8c500800, 0x14f87b891d6cc274882810a703801b020020032805009f0f71223810eb661a3212eca3e80c9373bda140e23122584e03006500a063a8d0f87b8911eccca24a152e0344276f974, 0x80c8e026425c2804000172806009f2b967a250f017e01da1017d69decc00300652b944a1cca69359b0e148910d80c0005ca004f803ae5768943118912c04994d26a079b0082602, 0x23bf62503412024181011b82cc84baa8fc1c0739953660bb29ca4907a15984f63a184e02000040c053e3f5018141481e366213c146aa0b8080005008080604371d69c12520040194, 0xca004040cbca090120c551c06210202c76375a100af9d6462e28c26c8100006ca00419794051c06214148004aa0c09076375a14d8e400eb20ae040050e8c1f01803280602804f87b, 0x3a2078b401a0900daa49ae954da60200006ca01005254d81c76085a1000e00032090120788dc10c2040000c014063c4ec704000020502009fae73a3e0e4250381c01936101c0006, 0x2e500c074101100f171480054e3a1e5665d6d0933a1c0c27d445b04000039402808094e7eb9c8c74432901207000040a04a70080e881e021fae73a3e0e4255f0080006ca008094e, 0x9c4e86cf5403f4e8a47c0245024020000e03a181c0002ca5100e000100eba040000ab8030001803940253a9e0203a0900e2788218f394400db551a4d569556a655e9b5a2c4f00400, 0xca5f804000380b0002000040877008000c01ca3d402000281ad006000080767030000a0399014000503e5268050001728079a8140004014d80a00026500c010181404076c4ca6935, 0x1010180807028b002000100ef602000180a02be8080002]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 946323 1693344 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 386 45 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1693344 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,5,4,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 1693344) = true := by decide
private def ptags_4 : List Nat := [0x526710005e471000564710005e2710, 0x5ea710005aa71000568710005a6710, 0x5e481000564810005e2810005ec710, 0x5aa81000568810005a681000526810, 0x564910005e2910005ec810005ea810, 0x568910005a691000526910005e4910, 0x5eb210005ec910005ea910005aa910, 0x564618005e2618005a2618005ed510, 0x568618005a661800526618005e4618, 0x5a2818005ec618005ea618005aa618, 0x526818005e481800564818005e2818, 0x5ea818005aa81800568818005a6818, 0x5e491800564918005e2918005a2918, 0x5aa91800568918005a691800526918, 0x5ed518005eb218005ed118005ea918, 0x5e452000564520005e2520005a2520, 0x5ea520005aa52000568520005a6520, 0x52672000564720005e2720005a2720, 0x564920005e2920005a292000568720, 0x568920005a692000526920005e4920, 0x5a2628005eb220005ed120005aa920, 0x526628005e462800564628005e2628, 0x5ea628005aa62800568628005a6628, 0x564828005e2828005a2828005ec628, 0x568828005a682800526828005e4828, 0x5ed128005ec828005ea828005aa828, 0x5e2730005a2730005ed528005eb228, 0x5a673000526730005e473000564730, 0x5ed130005ea730005aa73000568730, 0x5eb238005ed138005ed530005eb230, 0x5ed148005ed540005eb240005ed140, 0xa9062010a10620108906201005eb248, 0x9146201089462010b9062010b106201, 0x94462010b9462010b1462010a946201, 0xbcc62010b4862010ac462010a446201, 0xb9882010b1882010a9882010bd06201, 0x944a2010bd082010bcc82010b488201, 0xb48a2010ac4a2010a44a20109c4a201, 0xac4c2010a44c20109c4c2010944c201, 0x9ca22010bd0c2010b50c2010b48c201, 0xbcc83010b4883010ace22010a4a2201, 0xb1ca3010a9ca301099ca301091ca301, 0xbd0a3010bcca3010b48a3010b9ca301, 0xb48e3010ac4e3010a44e3010944e301, 0xbd0e3010b50e3010bcce3010acce301, 0xb5243010ace23010a4a230109ca2301, 0xb20c4010aa0c4010a20c4010920c401, 0xbcd04010b4904010bd0c4010ba0c401, 0x9a4e5010924e5010b5244010bd10401, 0xb48e5010ba4e5010b24e5010aa4e501, 0xb4925010ac525010a45250109c52501, 0x9ca25010bd125010bcd25010acd2501, 0x8a506010b5245010ace25010a4a2501, 0xb2506010aa506010a25060109250601, 0xac506010a450601094506010ba50601, 0xbd106010b5106010bcd06010b490601, 0xac526010a45260109c5260109452601, 0xbd126010b5126010bcd26010b492601, 0xb5246010ace26010a4a260109ca2601, 0xaa507010a2507010925070108a50701, 0x9c907010ac507010ba507010b250701, 0xbd107010bcd07010acd07010b490701, 0xbd127010bcd27010b49270109c92701, 0xb5247010ace27010a4a270109ca2701, 0xb49280109c928010ac528010a452801, 0xa4a280109ca28010bd128010bcd2801, 0xa4a290109ca29010b5248010ace2801, 0xc000000040b5249010ace2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xb40000009c0000009400000084, 0xf4000000e4000000cc000000c4, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x604000005fc000005ec000005e4, 0x784000007740000062c0000061c, 0x894000007bc000007ac00000794, 0x8dc000008c4000008a40000089c, 0x994000009140000090c000008ec, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xacc00000abc00000ab400000a54, 0xbb400000b0400000af400000adc, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xcfc00000cf400000cec00000ce4, 0xd4400000d2c00000d1400000d0c, 0xdd400000d8400000d7c00000d64, 0xe2400000e0c00000df400000de4, 0xef400000e6400000e5c00000e3c, 0xf2c00000f1c00000f0c00000efc, 0xf8400000f6400000f4c00000f34, 0xfa400000f9c]
private def c_4_0 : List Nat := [0x71a28ea22c6afcf22d6f378018c05809e18d0002c28f038c008a073923f180074ba8458b002d56c35c50006815c420b12001f61d0e34c40007c4663e1c0174722702929004a64f27, 0x45270543338bc31e0041240438e005d31ab55b62b16e33a891208a0e63400b65add21b0b71050448a718df1a0095dd1072291c924b2794918a5871f134fb8954a8e1ab55b628798b, 0xc3e431eeac88031c0c0e3653875c78009a340aa0b1000ba4a568b4006211420198ed72ea15640498f782d0f0b40020c281cc463972ea05e41e002c4003188ac789077005a1df2000, 0xac3520353ab8dd222ca00324775864de2368693028384065000792f0b58d051b64c0083c464724777ac00f25e6caa32675c8801d2ea379c5e82d588bc66f0c98018ef22fe480083, 0x70c306ab7100ddc835004aee8839148e492593e52170c70bbb1595448d56e201bb932800ba059440b0e061e18e72018a500039c91f95004aee8839148e492593ca722b55b6509a7d, 0x9148e492593b4e5388c3e480678c720920e975098ecb74529c44142e16912f067858160f493749c7960938017441c31c2354485944020c3c18ae40583cea56851e4bce069969a600, 0x897dbce01b435c47d0c33d9ce32c38000f16c1dce592781f5c00040a187ade0011b0e3e548d1680095dd1072291c924b2794b7b1ab427138004e86c2c98330a2009c00ca4aee883, 0x776546a0095dd1072291c924b272728510995a639c0e44e3acfa330ee496ede3b823262378a9d78511eaed300f304289c00ba139112b41c8a472492c9d32205ba28eaa1c72f43a79, 0x1b07948bc27c40006c2ab1dc200ba42e197b502842ce0005daf17769802211127002577441c8a472492c9c9d0b860d540a10b0d4010c85b506b8a1a8006b0b1a801c30cba0d5a689, 0xbbb606c1b000e83c28522f1b04fbb8002f293c9781cc67b816ec0078b60d7290013a25113b9b17a7914bc436de1b07948bc2786c00824807e220027449c392c3af4ee7914bc42ede, 0x63dd9e4fc34c280897068440cf67e0018ef230dd80052489348136001008cc720001c8cb2b390009c4b95a6a0099cda6b100013a25100d918a44dbb24436008813a241bbb3783c28, 0x143c49ea42780074365229000994a285401648a047428413f0eef11b2980900779b8f1783225d7a1153001e04c1c2ed4e56bc0014c587595aee97588214c0040a3c4b770025142a0, 0x638e85277233671c6e582900174ba8d5a779bd381401b4a4da21374ccd49d148b46232a10b38d94a62293d0c8b8d63948c7793f0ce4f0002148561faec220f8329000cb538cd4800, 0x869f543378861dc2bd731e4bf296713dd0cf2c13c001827a006e3819ae09e0026140a2c227802e8a0ba8d5a779bd3803694884dd3335721f49e1d5215db2903c984a4405f86c0087, 0x530571311290f89a87518e89a00c961dc31127af4a27953000ee037a94400bd480309e001a93ae81b27c48a2940d8021b7450c4932e264cd430e365160a200ba5d46ad3bcde9c01b, 0x5a3849e4d00603058126802d96b1a802e9751a939a779bd380364d89299934f9ecd5c8140d802e9129e442753964802e9486a13a9512a5d3a994d530003774ba8d5a779bd3826f10, 0xbe5f510836a2d1927a5eb84aa6c1a2a43600ba5f2fb02848cc1a8a8086192008441c1aa60006da974be5f5072291c924b2796cbed16a1adbadf70b8dcafd7f26e0f0985c35ce6189, 0x5d8fc86a35a0014ad0689b9d2ea2c1340031143c4140090ccac0b426e1c029000800020a7900401219950c9ae15a000963209a089a00ba13540a10dc2e18160d800377426a8142a6, 0x373a5d4b45a0000678410c874a85a25992596525d8a1465b9494b400050310e1886502cb002e0d260679cc6e18400fc86a365001aef0399cc00964ab48d2ce6785992002c348c05a, 0x4d948231dc9d49894522d188cad2351b8e3271f8e09ad0007c0985438ca0980194e53a1d938ca001d4429c362a4ae556625cd4ca003a5d51d68344b0c900522920a274489ab0, 0x3b640dee237801f2fa2505d1ee20000c18f270001063b452dc178b39a2430148712832de4789da80000918d8d35a20cf813c4b95950e3b02d26ca002edae500c24d2600c7e3826d3, 0x75a71b8226da6c1eba0020c9e752bb28fad705a29382e2492400ba3a9b0e8e16f9f5ae7b05981f08e62924920070b1d380b0a1cd94005a1b08c7700b4dd2ea65351041c702893900, 0x1e001040b6ba4c290e250651e811389c00013b918d8b4419bd6ab6c59d4dc9c75a95601c05888469324b9da67c24801c2013a95dd6ba639dcdcca5812b26235e34c0077373e99400, 0x240bd0a6032b3090003aa70e8f23e3617048192a4ae555525cd44800289068a6f0b81cc17c301ee482400092014109d449c0f9d106b645384787c1cb79b0d7071e85cc07bb05f048, 0x2228d849718941690e24000280262bc0ccb40012f0e6f001d492011e03038f251270f8153a121ae6f2baa464394512000d800cf5993b9d4e2203d2f23e120e37800ea9c3a3c8f8d8, 0x450f000c124bc98e0c410f04c5c42b4c004824804965237dd9e4c741a94f45d4b910b8bb6080168027817432314097400e566174ba0024804ea4825948df767931d06a53d35d7653, 0x790ad046f419498f76059d4ec5d7663186480012490c11e07104273b099a77663a94b802538f000ec059f1ca7dc63c004d30012002d33e0f02ae53a1d9383c0034d8201410f06426, 0x159e8188237a5c885c5d89c00012584c90822e800643b45120003c0e120978e139d9a6270002c383c24dd9e4c715a08a4486baec28532230d84022829e1c380ca049000008707849, 0x98700c60193e5d0023d03770f29e9072a4828b800351693ecb7800990073923c920041b1d4497221a976802d5dd3ee80b3ec0aa8630c488006caf4963c00004923c13975e4c7, 0x88341a33d22125aecb4f961d7389dce818000089c9e4625948de3c3d032ecd12220d8e492e1740ef060b2d3e24468ec74b824801e0a72d3a13e1860800187a2ebc02819663c4ce5d, 0x61800bab7118d9cc5d000ec4a386b8a9dd0a3c0b98aac32174004e8944e2b17c91e4ee445e1503ca8248008a4a78910000c00918966fbb2504e000089c9e3c2312ca46f3d032ec83, 0x802397ec523b5000231b399a6005e2417a7778b4d505d6a2dc46367317400251c35c546677314f0d4002f0a8684c975021d4527040d30012724792f9dc88bc7897502a80bb999c59, 0x59000ee4535a04e070002f4929000a8540445e1758e686a1ad327040875149c10174007011b4dcd0e0b1c000b71d89564eb381c000c75e2417af15434d6e3b128e164d7020445466, 0x540742e97731a4b2ce61800f27b094241b0830dd8ee70250c50270004398c1631b38e000482f402a150125865d3d848e08f229287ac62e801bc70591c0010916adc4adc6b95070c6, 0x549dd8cfa319e156c4780b4081a40b7966971b90d005d0019cc2986a00208f1159dd52614a330d0ce002417a0150a80ba834a1c088c33bb1eec698225c621d4097400bc41bc46281, 0x598004e0c008f0f45d482210861381f064a93bb19e27909425166316aace0000609cba8400a21203c50a82ec49381dc88c33800002a1502f5205d3e4382cce3c9ec250906c2056d4, 0x373c8f8ce4a211be700006c0270599dcd89937401f20438001a8944236cf8b36facc00215495cd0cc6f801e4e1c91e932dc3ab6c00cebb350007c5995d94a91908510ce003953274, 0xb438f84a0ba04623641a216e6f1dddc705d4135d662ac92986c00009b1327565271d64a0ea04628859acc00753b9b9f4ee2523c46b71c0a9aeb30006c02707735606a606c28f23c, 0x5e2fcd647382a070d762998a0002a1a92e70001ec24d7408e0ba0082438f27b84c21ae0d1b940fe50001f096bd48055dcd58200c24485499d98c6349150a8f101ad38480006c0270, 0x1ea5d2c5b2d278a0006cb744a44409c0ee7263bc18a663f801e2a80b96dcccd2c9c0009c4735cf65d22929e25d001ed78bf35bd4064763b14cc5d00289dcd5018818e9c47140945d, 0x63140012e9613c0001419bd7a900e228a0b55b174f25f28b1c5815160016cb53e12e1c4f5ee2a0704161e6102c004220e2c2e80090d951140665d101fcf27b09426100dbb91494c6, 0x104176d71f8dd4e37002d96aeb28088a0003e0b002838236312743b2d56ceb28088fe0000a0e45239249511305aad8ba4f93a6dd69c0a35c1ed68562820792f3785a2382a3cf845, 0xc59d4a10e666281703518b416008720cea5754a148a390e24c16ee8240c6e2d6f02c00a24e2291c741c8fd1ec50291df2390043906c67d3c4bc3d5d1d11e3745238723f23b150a00, 0x4182dc2b55b17717923a9b8a0ee1b80058014182c26b55b17416003784f138e6a84c007f3e0b002832f318ee0bc4b7daa0b001f002833f9798c453b8b2452392494deb55b4c09f27, 0x4085c580000a0cde2c058dc721cc7354a01405801078770a09b43bc92dce6502800106e9753684592449dc1f0a2f64d50500061dc29c891d49cb96ab691592c88ec06821c8005801, 0x1b00036360602ddcd5530b0f23c373c872322baa4580000bc8f84b19209521c0ab559875342706e3900006201f364e1533a9dcf67c5734b5572970a4fc04c51b800890a820346303, 0x5c8510a000a131388013050007362994fe000d83016a623174ee0a160d8890a78a041a178285c007914945045d0006c180b1b005e5923c8dc890a5e1d9381407b5ca000258546482, 0x2e80004727a974001c5d9eccd0a5e29c1e024fbd4b06b758d8003b102ecf70a078b91a170006c580c058d94c01281dc8c6c052a0ba1742c0008f40698e0cc40b05800033c1b9047f, 0x8f47e40eec4364807914a0838514baa4d21700005a0d10ba5d38362d05c00974e0810053212f86c000e05d204b2331c2e000e240965229b642e791b1750a17003054e6642801785d, 0x3a3c0e000085e21389d4ee7b3e1b2892e4834959b2c7471dc8d11289e6110706a5884c22510d8c5d004fe8141a162081110e00d2ec7348d8004e00d2229498b462331a8dc719217, 0x39be25115e87092480380003100bce2753b9ecf80ed55ce227e40888700697639a40e000b80621389d4ee7b3e1b17438902312ca4c76cafcd2793db4a11073125996f00101a006b, 0x82108f890248700697639a46c002590084006ad0a82ee00d9cf27bb0c220f62b1d9ac965884e2753b9f5002e9606a883802483c0a4cb1b000c4d22b2ec84c22292886c60b8009c01, 0x1b120f27bb0c220f62b1d9ac965884e2753b9f17572174b035441c48149463a16a302e000090a7e90018702ac74b9a4ba001b00488bf2124038510ab1c92694b9200001770d888bf, 0x5280492c7683452e3635198f2aa222fd78312441098477811c00a500918965237b1da0d11b1e57ebc2992004b4820c502aa0c9a98a190025d008e350955448004220e621b0000367, 0x891f252480013836445e0f002424811cee6b54a6624699a8443a5c6baec98480006c883c00bc4f8496191c001b0602c2c3c0385c2c000ba9432900e00c8e7c1905553046619c2e00, 0x852f17e743b2701ed75d930b8000d80478792242978bf2420d106f2fa40a47778bd4f878298ec66f0628b8c8ac24001068a5b875a6de2980153921a148001b1e1e4024e149212849, 0x311985e7722a3c1c057b8bc005e632a0f99317adc5e004420ce6d7291d4aa9933000bc7d19e496e77c9aa0c4004197910743b26538ebc7075bc981195d6e52198bce65d0006c0244, 0x3715d4906800201a047b174001b00a501c453b918d8a84ccd4ca1069204c6416003800f2548c88a004a15cd2994b9d0209d07000f25e6f449500e029b1ee05001e4360141a20de5d, 0xbb0c904a92b9a532973a0753a4500058581b00a98905c3c8bc504e02a501c5d79114967d1915cd2d74125cec1d4e814001616298905c3c8bc504e0283836014a1dcd8734ccd4fa18, 0xd8068f4613d1133453aa205e9c75e3888bc0eb7846b7198a8cc0e0006c0a270b0b002834a1388a773602950998a4d4ea6e8b40161180363a321d8d20488793f83898bb050012883, 0x241b13275c70bdd6dc0407454de5ba9c466047a607a2a0036c904800220688254954d0991795c3a9824001388a100bc004eb144e2a0e000142c2c0d804140e2a9b152520fa201400, 0x43c0fa1819b599eef5396808bb589305a915410c1a000d80528834b8a8ac9d0f16d502a00239ae4c4892886c615000360513858580105584548322d88d80a0006c03618b89c1c88, 0x5e0cde0d739095502b00186eca9190d1102d0006c143c0285802834a1845576548c854000286c143c0b0052861419e84e90161dc8e790958613621503516311d0b58cab318a8000d, 0x27126247c2a3c51e12118007a8a5b87410de47a9c46542dbac460019b5eee200926578541a0010898632a1901d189e114f0198b4007a0d8045a8415aa4d05f4c45ec2120e838888a, 0x6c022c0b0144e0a1e240f42a159dc466116a201a4478af0f85319b5eee253801400883c84a12de06ac9149d19881ae0d0006c784e23c48f3138bc545a003b86c0284168f46823, 0x545ec20eb10dc14000506c02055003016a2283b8040d783141f0a14040ca86050019618254381a000d8040aa00602c9ca20e1dc8c924820a223a8926950952c905788f65840e60a, 0x41270380d000054a19051246ed0688d8f229222f104760e27014003e0c904030aaa608cc33828001b00815420c058f00e1703800360102a80180b050f00e1702800360102a80180b, 0x649d4429c75870b0826812c800e0001c360102a84180b270281a0e68b406e364d9e4b0445e3acec0d0044826e107000140d050001a1f360dd5255068000348a49e452445faf08476, 0x413542a0a001dc8c6c415200651a4ac05010000c83e3a794497077542c0dc786aae42873629fc7f0a1719100960783c00070d8040aa10602c9c0e1ba5a91144dd262d188cc6a371c, 0xa893aa5698954ed154aad5aaf58ac81478292faa50e0301800aa1f54a1c06050006c0201000040aa103804000c0381c000b2701c1a0e050e4d9122681c000a270041e10792a49657, 0x33f81400982d56c4f5d0280001a84d26682438f80e0000d4269339148e49259322536050e01dd6225bad47682438f80a00122bc04717f01c009b44a2938240280003509a4ceda35, 0x1e4c09ea6799e818000080c0a0b0554269339148e4925934a2541c03898763c56cc0600227bcc0400a82bd1402033f816000181403509a4ce4523924964d28952703807050ed5e02, 0xf0a1b0050054142a07ebf8080300006a1349980e4523924964c050502c040c06ba85e6d56808002438ab81a0000d4004a201814160a9a4ce4523924964d28953fc08ae123a8ea2f, 0x99db46a4eb4c4ad0056f0280e0b1e154e8a904aa07a5e5e014000a03806a1349993a256d1ada6d0056f17cf2a904bc5504a2a2f0160000d426933b68d6d368274483e291e0280031, 0x486952d710844780200006a00250a82693391222463b9201e4b264c8bc401d6f02552087f811fc6e1e045e018198e21c04000740401a8266693334260ae3c0897db80900006a134, 0x202019f8020000cc4060000c3c040000d42695a99809db5bae4ae455d91d7a495f92ca2540100006a13499809420302c89100491abd14b792018f1255749b166d5d648978e]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 480904 1693344 autsM_0 autsA_1 autsB_4 specs_4 [] 9 9 511 63 353 41 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1693344 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_1 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1231648) = true := by decide
private def ptags_5 : List Nat := [0x526710005a47101000f38b1001718b, 0x5e2810005ec710005aa710005e6710, 0x5e68100056681000526810005a4810, 0x5a4910005e2910005ec810005aa810, 0x5ec910005aa910005e691000526910, 0x526618005a4618005e261800569310, 0x5aa61800568618005e661800566618, 0x526818005a4818005e2818005ec618, 0x5ec818005aa81800568818005e6818, 0x56691800526918005a4918005e2918, 0x5ec918005aa91800568918005e6918, 0x5e6520005a4520005e252000569318, 0x5e2720005ec520005aa52000568520, 0x568720005e672000526720005a4720, 0x5a4920005e2920005ec720005aa720, 0x5aa92000568920005e692000566920, 0x5a4628005e262800569320005ec920, 0x5e2828005ec628005aa62800568628, 0x568828005e682800566828005a4828, 0x5e273000569328005ec828005aa828, 0x5e67300056673000526730005a4730, 0x56933800569330005ec730005aa730, 0x9906201089062010056934800569340, 0x89462010b9062010b1062010a906201, 0xb9462010b1462010a94620109946201, 0xbd462010b4462010ac4620109c46201, 0xb9882010b1882010a98820109988201, 0xb44a2010ac4a2010bd482010bd08201, 0xa44c20109c4c2010bd4a2010bd0a201, 0xbd4c2010bd0c2010b44c2010ac4c201, 0xb4e22010aca22010a4a220109ca2201, 0xbc883010a48830109c883010b522201, 0x91ca3010bd083010b5083010b4c8301, 0xb9ca3010b1ca3010a1ca301099ca301, 0xb4ce3010b44e3010b4ca3010bc8a301, 0xa4a230109ca23010bd4e3010b50e301, 0xbd243010b5223010b4e23010aca2301, 0xaa0c40109a0c4010920c4010bd64301, 0xbc8c40109c8c4010ba0c4010b20c401, 0xbd4c4010bd0c4010b50c4010b4cc401, 0xb4d04010bc904010ac9040109c90401, 0xbd644010bd244010bd104010b510401, 0xb24e5010aa4e50109a4e5010924e501, 0xb4ce5010bc8e50109c8e5010ba4e501, 0xbc9250109c925010bd4e5010bd0e501, 0xa4a250109ca25010bd525010bd12501, 0xbd245010b5225010b4e25010aca2501, 0xaa5060109a50601092506010bd64501, 0x9c906010b4506010ba506010b250601, 0x9c926010bd506010b4d06010bc90601, 0xb5126010b4d26010bc926010ac92601, 0xaca26010a4a260109ca26010bd12601, 0xbd646010bd246010b5226010b4e2601, 0xb2507010aa5070109a5070109250701, 0xac9070109c907010b4507010ba50701, 0x9c927010b4527010b5107010bc90701, 0x9ca27010b5127010bc927010ac92701, 0xb5227010b4e27010aca27010a4a2701, 0xa49280109c928010bd647010bd24701, 0xaca280109ca28010bc928010ac92801, 0xbd648010bd248010b5228010b4e2801, 0xb4e29010aca29010a4a290109ca2901, 0x40bd649010bd249010b522901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0xcc000000bc000000b4000000a4, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x1ac000001a4000001940000017c, 0x204000001f4000001dc000001c4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5fc000005ec000005d4000005bc, 0x7740000062c0000061c00000604, 0x7bc000007ac0000079400000784, 0x9a4000009940000089c00000894, 0x9fc000009e4000009cc000009b4, 0xa5c00000a4400000a2c00000a1c, 0xab400000a8400000a7400000a6c, 0xaec00000adc00000ac400000abc, 0xcd400000bcc00000bc400000bb4, 0xde400000ddc00000dd400000cdc, 0xe2400000e0c00000df400000dec, 0xe6c00000e6400000e5400000e3c, 0xef400000e9400000e8400000e7c, 0xefc]
private def c_5_0 : List Nat := [0x751ec007c3e854f400041e4f2003c9e8f6153c800b71e99d2810341d8b95a08004ce591e87ae68afc4d02010002f9b02cfc0005970b90014086885c001f91d2d96c00b75c2e49eb7, 0x416cf2b7362681d1d8f3f5fcff8040a59482401db0100a2d2920024079114800020b748825129340a1d0a580033249262d8f00010793d038f6d80a04026fb8e80010793d00c0e06, 0x1e4215cae80006096c57001142856c00792d8216e437ed69fcb944c01cd34a04f6053c9ad06593b9b4ea6f399c4f400e472b9800e573161ca002dbf5fcff8005a049a9607ab400, 0x2b1b130003c8241af44c476c26d3680178bd18d8400bc5e93d68b314acc005b7ebfac0000416e92b721af17a4f9ec4125118944e295b5c2b55e1a14acd7f5daf086be0079bd0b35e, 0xa800f20906bd1e04839800115fa4c7924150a800f2152fc74da0906bd02a003c9edb01009851f66d00020f2bd5e068e6153a115661036b6130037305400792db05b003031edd434, 0x2d854e8035b8ba3c92a48241af48e9916610458d15a3b14be166003c9b4c8b308361300373524005b5b8b9ccaf1a1d000083cade935f7fd823c920a9ccda5f0d3448e8701818acea, 0x5e9d0068759d81ff00814b1ec34af8ed6810a4b603d620a8001c4e3258800797ab7c215f0016ec0ff8040a582e56d2077497abd800f57b3dcb4f5001e40610aeb61e84da48001079, 0x901bc68067559c000707376cc00b13d01b64b2800b62479bd1ba0d11d90cc627ebf898bb7f85934c21a0969b4c26000464d3159000790858c005b173d8007904acc005b3cadc2a2e, 0x77038486834000282c345b8016c76998476d0016df6f70a0ec4a5fb60016763b45a6d4ac7a592d6003c80c20d85613ad4003c80ed2000459ed0002d932caacb317cc82e5d2ee3e4f, 0x3585ed600598556ef639dad536db4dc9584e23a68e600041e6e3720000ee15c56362c8f4070909c64b8802dc99b7bec28411617ee000200acbb6f00024d16e00020d16d005b4576e, 0x208b03e5f093ac140c7983c00637dbdc822c2f83ce07c3e9da6612a2a6886b84439c0a0f0003090d6440168a0078bc815330016e1f33a2d2a9752a75469f5087800881743db4005e, 0x37bac44ff5c235ce580a0a156280016dea872d3e9c6ec128ecbe0e7a134c4221420d028c1b0a0000e273dcc8f7000389c1e393c09af7005ac5e3531ab2da26a9c3cf87d3d5bdf60f, 0x4123604ec738d8b0975594832cc0c800a49e1f8d8d45d40864320083415d800460404c3c2f38c015cb58bc6aac46000b603b8a1c5e9904c79fafe7abdddcf37a094764d2c97d3462, 0x804df64116050be8d00035e8f007090c848271815810b604ca4000780eda28718421cac6c4345f0c8542033647a038484e32064005b6c2b23cfd7f3dde6f426964c46f77889ff00, 0x1db4328d71a3012134cbec5e410a21cbe2c07800b68d438bd320d7a3c01c4e3207916924f041d6ad14be1963b0d1b11a002d8d0d8500d345d6007a085daeb2d0a5f49e001498299, 0x65802d66317a7800d50b8998367b59f0fa7a3b0bd587046091e8dd118e8cc9a0b23000192fa300adb05031e68c00375100c243bd18002d8e85c880c8001f0fa9b8ea957ab03c000f, 0x35420072f9b0acc165b963c1e0b4ca62e5003cde89a2c835b71e2a059a2e50016daa1022305971e71bf5fcf37a374b24d6d9bdfee51a14134e300479eee30035420c1468340cdc, 0x25ae9020043b04aa6a1c8e14a822c881e081450786088180010ed508395bae975018b11e6db91da0e60954d4391c2950459103c1141e25a21c8002dbf5fc5f360782d047fc0606ed, 0x2b058a8d146000b6343e2780a17361d8a08a003a5d45841002a75440800b60f73555ab5487a313c1071b90603418000b6876eba5d4062c479b630b3204c8ad0f0eeb35818000b62e, 0x725b40e5636228005b730d18299080bdc287099000e6e72002aa818785d8210b838426db0016c600907b9904344605d8210b804df6141617d1800465b50e9917a3000070317cd91e, 0x2db98696b3e1e93c170f9d98250135bcd8e07d849b60007d55030f18232d67a4f05c3ec1135bdc28c0016c1ee61a0c012db725b40e5636230005b07d55030f1839904344502518db, 0x814117348611e134c70a0ecb2f8520f8b2005d2ecde4f5d000b68a07d55030f18398688c6d825c2e44cdb4aa0703158f08c000bd0e07030e4dce40005d8210b804df6141617dc200, 0x90b0765f07801180faaa061e30049b82ee160a648210711b8005b180241e8c753a6aa8187b98b2c14c8405ef57121c283b030e4dc6e0016c896d2a818d4758f0e470fd7f2957500, 0x2b99ce5137000f2082d83c603b7ad329a3413840786b2f1105870440b84e002d8edf0f9090f8b82913a504e0047a41222d18000b60faa8c1030f45230dc7c4f05c3ec1133d5c0e2, 0x40800f2082d89c1e30373e9f65a40838268a018a088875d0ac5c955687868da37000b6e6710d114002d8204e7c063580aad171c0882f35a0400790416c4e101e1f0d644380b95a34, 0x37309b2344081dce54028dcd22700021cc7c02b9ca23535a040008139b9028a609ac5e63382b0481937000105b221c1582e28ab5cc3445000f25b0403982d82200c0ead750b80cba, 0x2dc7e452147800b6790409c1e303722868ad1747e432291c924b2693ca2532a95da8e044179ad18000416e41408fd06842ea1992881e45000b608613642c34324805d1f37000b627, 0x1e041f0f91f168525c089c4ee7805b1c1ad801819d40b001e48a5755a5c0c0b6c3d0120b001c8f0453c00010f53e1f4f4781e3e1f2111e000f2101e1ad205e1e00058950e2400008, 0x8a159ab52780836b64ba807a02001e4600e13d203c076c05020fa7d8a878004a254542a001e608277300c4e006d4104e000416cf20f1809d183b7ad32b123a6d64688f5c8ba9064, 0x2c000b679078c016fc7ebfa0102960082cb921a512a88730b502031e3a1ce052c1706ca6113d1af5c1505020fa1e800b6084d0c1f8fd7f402043c3e030fb480f1200a944ad145a12, 0x7f9600610aeab0888d68b48ea571e800105b3c83c600b7e0f63f2047c8e49259349e5129954acb00308360ee0e4d02c015d18058a0944aa22d4773b801e6f4111dc0008381105e6b, 0x60818f6ea1a158d877005b02677001105e991e800b6790403c60fd7f02dfe581e9ded8135d0a088280016cf2081e83c60fd7f02dfe5801d715844468a0ee002d9e4100f183f5fc0b, 0xb103c005b3c83c60fd7f02dfe280580010792c0a0ee103c0f41367718a0005b041e63f205d2b00c7b750d0d85660b2c1278001e4105b1403c60fd7f02dff1f90161aa091eae8eed8, 0x381bc886b192a0683b19ab4ea0004160ec7022160005b041e63f20300a1743d56260060604835b858001e4216c098f400083ccc6644468b48ae7507b04216c098a0007904835e81e, 0x3047e40752c2e87aac4c00c0c0906b70b0000416cf2758fc811e5891980164419aa1f87760a64216c2016000790483946770016c683b6cab49c334c8cc00082dc7e408f2c48c167a, 0x5112048644403068a15390902003c82012753d80d0eac29042dc7b001e410096a84159678f0340cdc3d800b65805bf5fcff802e6052c7641e130b01430690da4439ba750016c1079, 0x4d1211a002dbf5fd487fa69728d0016c682e56a20762c7cbe0228c00020b658059ecf87d3d18d02fd7f1d5ff000fae6052c010d05cad440ec58f97c044f6000416c60660f88de8f0, 0x4d0f13c002d820f6589802cf87d31cce5e8c46a4060809707a5a9a2824400083d1f2d6173b304a026b79b134fb060480ad648000107c3ea32667a468c0cc173b3044c2b7d8b17088, 0x75cbd252e3d801d2ea1c288005b3c8214058058d05ce9752b5103b7a84182f82c8a47c7e2c800b65805a78682e56a20762c7c304523e0b9f940003c820b6e1183f5fcff802e5f902, 0x7912008001102980d75fb58a60a00359544a25000107d3e3a1ce0450000f20343ab0203f16050be91003e9f63f1f800f2082d962600b3da454087019654ea85101cbe6c2815a5ac3, 0x289d8d62299b06de2c7d89860020b028002451a683e161808800083d1f4f80b5429c84584017ed6173b0e408c10fa8d420c05000be26b78fc24ab6b8c4940402ac50c8e21828469a, 0x3db98142e1880dce8756041ea3b7dab4262b1bdbee16e2ea902e3f3f294fe2005000b60817501cca0289d8d7141d44d5b121dd06211118800107b7316016a754244f87d3d18d400a, 0x149d5246529204a2002d9e4105817028880b4c9249434199d55a887a841f02949194a48125000b6797392876f56f84094004cab46e9d50951840eb1085142449128005b3c820b00b, 0x3c945ce5817128a6ad1b82820fb09902de6a2ea2c5001611b8a80534804005b7ebfa01021ba2878052e1a402010016c76416f94c005b3c820945817028880b1a0cd5a8820b05f049, 0x2c0b8027c3e8c4d68c1a19d5a75209258201001e4b6082c0b8140101b98b23424a21d4752601a3c010016cf25817028880b25145cce729ab46e0160d71435e07588488a45804005b, 0x5110b00b3e1e8ec0218440cf118944e288146a40040004028160154110d6323b1f14e427e009403955901824951a8418020016cb0fd7f402052c0082d72ec0141c04002d8201444, 0x30b8927751a84be21490a1f801001e48499608c820407ddb156144924c72382f9b1bc1a1025c5c00041e4040b00aa014440338532c140040802c7d8180049b2a8c480600020b601, 0x40042aa9018281252342b2c80b7a00c007904d94480b001e410015480d68060ab85b08916028005b5e854e8027aad07606001e40610aeb615965a4890040005828880153aa08402, 0xebeee413030002a06018297ca95a02c282c2f80c0079ae02c00065e8242b630136182af03958d80a0005566735e80d7d63015a012003c82002155e818061001211c209b380c0079, 0x2dc2a0901bd80d636c306d2e64f04086d4361540eea018019ccf6815c20005b80dec090aaa6d2d8031b428fb7d0ac1560ad3fc5443083280c00041e5c21000020cc0a0017cd82c, 0x182242c28000556e172185c00b77b00c120636268900c0bccdde1f185828f2c804082e00045182e0001addfe15b00c02a00080542e1500020ec1500020f41300020fa0900020f806, 0x220014ea8b08a800170a80c26b7140a8560a170dc7114adae15a1d16304481f11bd050002dc4c70002dc486e00044445c000444056000b85406b79e859728850064ac6b150002e15, 0x22b4c981f77c5e31191680050b7018240c15158b86e388a231346c098282ebd5e13d3e456a1304888418145a85168016e03048182a2b170dc7114460c11a9026000f31a25000f31b, 0xad820102960a02ebd5e13c06130481ab4fc4d0a91089a28142411573348ad4355ac64355805400280baf578150184c12065b8c0562e1b8e2291546458d89a060aa3844250b6c26a, 0x7b2f17a323511454315034c3216150016ef65e80c2a6309978646a232f08a09030cc50ad20b31f01115000b6341400010670b8000609032dc2ebc5e8a02a8c18b4da8450a8005ab7, 0xf88900220000c723224aad64402b3042a000084020000180402005b80c0c0909854c6172f581ff00814b0553dad3f135452404822bc5eb3464453500c00b7018542f607f978c613, 0x98240ca0169acbc316a1b1341c2b830c4bf2284822b5168003a56440c4000150398263553aa138962126cae1531888542d60874ac8816800036f133245a0018202b42a000042096, 0x633103e244a254364a000045a130481884d4362683857061897e45090456a44000403ab821000202d35978681d5c10000012f1ac260903350d89a0e15c18625f91424115a8d00001, 0x28800113426000026c4d03a3a40ad2200ed8b18519444000223c400000420031690088630b8bd729c16800202d09818884a5c9417030052b458c10f89046f42200002d436268ae0c, 0x2614604079ad0658e873948a8059b9a6703629a9e74552c0f0280baf3100a0000d8c296c643e8b4140000c1c3c6c4fac73f1e000f33c2c000b73b2a800113929800b736290001140, 0x170dc711456a20580260a60840a6a0706c0000acc48beb43d0040d119880400080045a44028ac8092498b830371c452b6b8568a590bfb1886bc985982c001000d82b4fc5cc0110e6, 0x440944a002dc8088000447c8400041805a00008405a0b1b569f8054401da89a2b83828d8058002001158b86e388a0d8a0d4362680e0e8eb6015631e0706c00041e6e03c00040022b, 0x358d54ea84b0a87215318898226020fc580400040842522140160001804200b1690888252801d38340a0bc0e00041c0280008005f85003b51345707051b00700040844447c8c5aad, 0x6982c0805020000210028ac6c2e202486e388a56d70ad1486990bfb1886bc9859814000103b4c1613022b5115a1805c141d163043e2411bd008000084026090301da60b283994056, 0x272642a00042e81000041bc0e0008004084369b50d89a2b9200a060483266c42718c941f120712a0500004211d2410da80e78bc84e4b06408c30010581260a0e306c63c028000207, 0x28000604028543a07041349c497a01000100a8145afc09c741ab37a0740010028b5f815099b42a00018540a04038208e99178c95015000400203028b5f8046a269391d038208c2f, 0x2b1ac28002d8ec3a0000a598af4028382c0001838c65e1783800100210c12064639940311a9ac1c000083966c5af3d188050a90014230500020435c859cc88b4951ce150001c104d, 0x5018280c0b038160827028000101811ec09030392c49318911888500e8ac6b07000020369b50aec42498c3e244aa5036160000c080903058921431bd83e8c1814541410eab5843a, 0x7b830000408029ec6412102c01e804b2040b0001002b305035e8f001bd8c81e1224926216206034d301800020359835e0f45f58d2c0a1683c3c78325a806000504e3a0d59bd01400, 0x82004008181333098b4840704078888f1448d103323919a80300010140209850162d042289c281280800010202966beb180c18c5af3d188050abd880640100800035982c5a08, 0xeab5843a2b1ac0a000204012061585c5c8c1bc5070050001020090300c0a2b0b8b918378a0e006000101002037b01813330987a9064145154012088656a6b2f0c5a6d422870c405, 0x28140001020411e28918940a07040cc8e466a014000201908882d4c0f40a00080100605211111e2891b643a0300010060903014508c6c9783a417cbe02205000100af6019454141, 0x18103a030001c0c03af80c000201d8c040003809b0020001c0769038000ce60380004030201450ad44075eb634c361f2f8b48a47c822e2142411391c49e060001408f6028008444, 0x200c04016400400050300ca8030000806016500c00070339c0c00018155a0500010105a0200004037d020000201bec0800]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 480904 1231648 autsM_0 autsA_1 autsB_5 specs_5 [] 9 9 511 63 365 39 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1231648 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_1 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 1281952) = true := by decide
private def ptags_6 : List Nat := [0x5e4710005a471000564710005e2710, 0x5ec71000568710005e671000566710, 0x5e4810005a481000564810005e2810, 0x568810005e68100056681000526810, 0x5a491000564910005e2910005ec810, 0x5e69100056691000526910005e4910, 0x5a261800569310005ed21000568910, 0x5e4618005a461800564618005e2618, 0x5ec618005e66180056661800526618, 0x5a481800564818005e2818005a2818, 0x5e68180056681800526818005e4818, 0x5a4918005e2918005a2918005ec818, 0x5e69180056691800526918005e4918, 0x569318005ed218005ed118005ec918, 0x5a452000564520005e2520005a2520, 0x5a2720005e652000566520005e4520, 0x566720005e472000564720005e2720, 0x564920005e2920005a2920005e6720, 0x5ed120005e692000526920005e4920, 0x564628005e2628005a262800569320, 0x56662800526628005e4628005a4628, 0x5e2828005a282800568628005e6628, 0x566828005e4828005a482800564828, 0x5ed228005ed128005ec828005e6828, 0x5a4730005e2730005a273000569328, 0x5e67300056673000526730005e4730, 0x569330005ed230005ed13000568730, 0x5ed14000569338005ed238005ed138, 0x5ed248005ed14800569340005ed240, 0xb106201091062010890620100569348, 0xb14620109146201089462010b906201, 0xa44620109c46201094462010b946201, 0xbd062010b5062010b4c62010ac46201, 0xb18820109188201089882010b546201, 0xbd482010bd082010b4c82010b988201, 0xac4a2010a44a20109c4a2010944a201, 0xbd4a2010b54a2010b50a2010b4ca201, 0xac4c2010a44c20109c4c2010944c201, 0xbd4c2010b54c2010bd0c2010b4cc201, 0xb5083010b4c83010a4a220109ca2201, 0x91ca3010bd483010b5483010bd08301, 0xb4ca3010b9ca3010b1ca301099ca301, 0x9c4e3010944e3010bd4a3010bd0a301, 0xb4ce30109c8e3010ac4e3010a44e301, 0xa4a230109ca23010b54e3010b50e301, 0xb4cc4010ba0c4010b20c4010920c401, 0xb4d040109c904010bd4c4010bd0c401, 0x924e50108a4e5010bd504010b550401, 0xb4ce5010ba4e5010b24e5010aa4e501, 0xac52501094525010bd4e5010bd0e501, 0x9ca25010bd525010b5525010b4d2501, 0x9a506010925060108a506010a4a2501, 0x94506010ba506010b2506010aa50601, 0x94526010bd106010b4d06010ac50601, 0x9c926010ac526010a45260109c52601, 0xb5526010bd126010b5126010b4d2601, 0x8a507010a4a260109ca26010bd52601, 0xb2507010aa5070109a5070109250701, 0xb4d070109c907010ac507010ba50701, 0x9c92701094527010bd507010b550701, 0xbd527010b5527010b5127010b4d2701, 0x9c52801094528010a4a270109ca2701, 0xbd128010b4d28010a49280109c92801, 0x9ca29010a4a280109ca28010bd52801, 0x240000000c000000040a4a2901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xcc000000bc000000a400000094, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x774000005e4000005dc000005d4, 0x7bc000007ac0000079400000784, 0x80c000007f4000007e4000007cc, 0x89c00000894000008340000082c, 0x8dc000008c4000008b4000008a4, 0x994000009140000090c000008ec, 0xabc00000ab4000009ac000009a4, 0xbb400000aec00000adc00000ac4, 0xcdc00000cd400000bcc00000bc4, 0xd0c00000cfc00000cec00000ce4, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xefc]
private def c_6_0 : List Nat := [0x46234e48e475c8008a454ed168bd1000883c09048000948e4800811da460089c8eb60109048004717848f2120044e47249851002091d1058601001e5121d04802994400825d201, 0x20532b4003113d6c885ba24234c0017eb6c2530c06f00809e42c184f3a418587bc84007e9147c006d31add1271062741e0676470015a7fbf93a9e06c6c011d8fc8634008c4663719, 0xa7d4aa755ab55eb1598dc723f5a74adc9ea7188d2011b0056e89198d47e3ae43b53ea553aad5aaf58acc6c535a3ca74195a0056e88e48cc74ed4fa954eab56abd62b31b8e0a54f21, 0x37dc2196f800d0d6711adac00671c0b15b9f4ee7b4472218f2a736ba23e9d4b068180472d4860b4520e042aa40b8c26506dd5400a63c0e6a40007819d91f0056ced44724663b1a, 0x4b068aa91ab00046346cd54015b674fa773da2390b070aa8b1acc31a401f6747d800586d76359131fab275ac007421a3e1a060112d527288c6e355a290702140b8d2e136fb2ca156, 0x93d640001918906c373d2cd683911c6c70d97125aae81ac564641b32b6924a42b14997580004c2e9dac802b6986d84c2e9dac001f6b7adba6aa795397eac1880364e85564d5c009d, 0x71da0d9580036eb6986c25427680056cf502b25957f5caf57ec161b1566532b964ba5f66b3b21b6505f802b7674ed8c27670056c2e1b802782767002413050b30025e8d978024b28, 0x27d11871831d14006a919196c88398245c117498ed545a3d1a9257a552e8a003c298116a005a413133b1e87369004c10c461cb617f6900224f2143a090032323560f8393d2fc12e2, 0x16a9ada001239416b6351adc4d8b59ced800602bd86e92ddac00233451960af1babc006d373d68c00ac5a4f8a601bbdde00a34c10c46203bdde00448262676a2901df46001ce8a7a, 0x12562d803535ace6d8672fcd6575b5b40130ac224f36d7138d9e6c4c5aed60011829a2d509dac056e749b8d0ed5809450b3b5800522659db80079449ad10b60a02dca6501b0dd25e, 0xe480c28d8011279ac3bc6c351bc4cecb35a3ded6468040464ef0044cf5458dbdc0158449e5de24b600d4d6d049aa26763d2da8b6e05bddde001cdbadc002715d6d6e00224f2ef, 0x3f8a42eee780098a00341998ac5005bcbec90b9feac233cdbc00a711a95667f028a5dd6f00309d057b68016e89065b001233d5123718b58006c37899d8f4b35a46c70ab572040558, 0x7a2bede007138cd8984a9cd8ad10533daa153ca24463159b54002f0a9e5aa007138cd8984a84d9e0ab6356dac5369a0dcf5628010d319a1b1300a6acce656c09dbcaa5353b1446b3, 0x8490216c2865c2e2bf358bdd26557a91ba96305982ecb701429a007138c466c585a0d02f74dc4002086b89c63c66334a7700048eb07ab5d12363972308f80355bd5ec2037b89aac5, 0x100c518814a21d9e271d9c580ee212300012a6d38136ba68002495a753801234ea783698a740e090546d9a9c004ea78367e4087a9c003cbbeb08991dbe0609a74129b05134960f26, 0x36db4e40009224f34d12024d47aa23489f1831b0d180bac33c40b3118d1ba8c00048f44fa2460c6c3350c6b0b36e8d2b0003d13e891831b0d4e2318aceb0000930d12794ea78fc1b, 0x5c1c800e2719b19ed409ccdc332511a28d6d0a54860b35a085700061ba4b0a200048f48ca7224f34d12080d6b35a348463805b752cb8408d02e320da2c9aa216ba5fafc329c956fe, 0x9d9ca073c8209a0ac55f880d62f749955ea46ea58a5660bb2dc05039000252481c120b25934ee78261b389c771361b6d0e917b140012922329d313d4d0e4e271b14d898b4345aa0a, 0x8012c6a00258d13e4b004902479449c9df4e04d15ee7aa21fa7ce4278dcc6c33a05ad240531c8015bb20dc62784fc02024a0b1fd3b650d4f4133b0b000301645858012409224f28c, 0xeb4c4d4fa8546a68b619064d5492a2c003a92c9a4f28954b25b2f2d981fc5d162a11600094906a722611ce95c94c02bb591d1f46c4b44800252439130f5441d460fa416191ce835, 0x3c071080092048e44c1aa24027d1d4964c41acba6532a174b25b2f1e96cc08b5323950625b1c1fefe068a90835000fcbabb4580205038200517059dc96792613105d201000046d02, 0x3614134de4a32832030013cc61d53a300124091c898841a804fa3a92c988289749c0bc717fbf9845d313311c3d06ad53c5201b95165048328260d00271c01345801d0d2312240088, 0x30d4e34801d062ce6c884cee3633cca05452324c8575b0d400db70460c44e610340012920d4e44c420348f5cb24a6bb6544d66dd6d12a3074623e92e00dd248c4ee0305a2d48b5, 0x9d59826db28320540009490e44c019ea883a8c1f4820d61acc8e371892e00030044cec7a1d30c8ea78a4562d17260d20049189d168771c489021306c6a33556c8d442e6160a9ae0d, 0x258d06c37598d4012401d38e43559a2c1a410680024b35a2ac7081570091600810048e4c1b12e015ba853e914781c120b3192cca4f33944d65736964de5d3897ce454350056c9277, 0x4c07844e20800248722080e9c107abd9ca6f052b9ce3308002481201d38e44c219b804b2198e1ce80500ac14105dbe8941000490824c5627c8a9a000d4624b004909847800d46a00, 0x490074e390d402c320a2c6e9a080cdcc2c6988046e2080029c8b158cd5c0237bd8660009539162b1c2015a1b4b08c44666f8cc001240a603c22710ac01240900e9c7220a2c2081, 0xae4fe5736af5025937afd065d38b050a5f39b08f6c477b1d0c5452b304dc2c8280340012921c81a4b00840f43a00802481001d38e44c00b0c828b1b9e13414158cc27467abcc0410, 0x17050f04a002911a023700094cc6698494001e96d6a522838494001f975783f004c1202a66334c22a004c07a5bb32d454003b9ec7a100040a070482cc2773c98cca673592c9ab33d, 0x1eb3020e9239258e0d001c07e10004c2773c8140e090592c9a0f0985c30824c0691dd270080a87ecc1e96e1cb587c42231272928260d0040a4b262091dd24c7a129206e300f59477, 0x3d1da29158b45c83182600c0cf50210cee874f06d02980f00c009d018680600452748a047a80c0012921c80601069f4f43a008020503821320b309dc1e13259e498830b53c301b0d, 0x9490981006a10342a61ba4743d92a343926301894c2a002216c111e8002524008693a082081854f50890da687328a80006763d41e0421b4d0e65150002401921e8063a618400113, 0x41f1f7f1c02200919ea89188da241a1115220da4e6103400c3539ce3689088b4f02a0017e36c2a60340124008481a7a018e94e030004a482a23d701b5d94906b2a71d0340001, 0x900648963fd38181a989ea683d450e9681f15ae03e00018e042a35c93474009211a362d004902401539b4f40331c716f5a069187a4eb5044fe9d0d0111491728c1683851aa87c0d, 0x9004da7aa706aa4040183022e53f855f62d1e87cd63a6a5b43e007138cd8984a9ce63230d1e05c7a9a2e2d80c053a5fabe34010263a781fc2e3a0008c427950a00344d0da287400, 0xf0c168381920554e60c951a25c0c802001e0f00202d83a8c8cadb5a3003c50292a83c001094d52410000425244b00d6f4e0d4c66888451adc62136285316826b557cb8050fc0124, 0xc818060d0fade9c1a369e8722d620fd683840aa836614910c00c2530dc607980405b0750c19596db601407e0000c902403538343eb7369ea9c1aa91fd2c681fc6c722d489052eda, 0xfadc3243598e8722d1f8340001094929c1aa94c6688835b89c645360e9aa98742e0503a0038ed06c2280002120c80d4e0d0fade9c1a21a20d6e271884d8804c06c860000c9024a7, 0x520780012a722c561b400e15c0202bd43e0000868beb7b6161fc0f2ea44320009004f54401a9c1b18a701116f57b018de7f4b2b856683308ad89772b7c2a0d0004a48a73d00cda0d, 0x2ab5418a5748183e000900648e2719b1314e98cd19e155c07c0001091e81a5f01d3833560f389c62136201301b0f0002524009e81a5f01d3833560f868f85235a22362dab8780830, 0x610e8001292005667a2fa940c1623325a418143a4563800004b00f7f0ac005f9f56e29153b2ccff168bb924240a6338b0e95b858f21880364e8556485800120097e9c19ab3888a1f, 0x742d8d6d84a85060780a0027d5b2f9616e4f9da1a7b148aace2d17721b584a618360a465600e8001292004f4192f868f8881c155662b1d059d2460c374700000868f804033968c30, 0x7609ddabd22034001200c90f40d2f80e9c1a3e066ac1e5987cd6881c0a1a44667058281400476b75c0a464c75d8a454ed168b850003a9f56e76869ec522ab33fc5a2ee4368fcae39, 0x90041b038200e0d080a5b82ca70351984a617096b91faeadd181e0013cb0b70b0024812a7d2e1550a551e92140000424033d5101a148c13d6e19ad2753c7e1683c561ba61c502bc, 0xac8582c0044b08bc1f000649e190004a48010680c3d2593566532a964b65e1f53980500f2dbf8e089171194c3d31078001200addd26aa2861bac92a8a0001236c70c6115b87c0124, 0xacc70c729953948d2c0ab0a5b2f1e2d4a2990c95120136587c00010a86936e1098640001094903c9d0d00c3325474982cb7351553216000064812068793a1a4200c801f235925365, 0x9203607040a4157e450b0000324090360704018793a1a420594e040fc187308489f028250e3493246ae576bd1c31d7dcb600a866c254b124d97670a002480109274081a92a3a4c40, 0x920481b03820520b259329cdb4e0d4ee78034b2382c1c741c04ab7411a082f171a5cd6de191d552b1799840e900380003240a538340d230b8f01c004901b03820520abf0b3883200, 0xb324198cd3087c000192048060d0a4ee7903824164b26539b5d0705b81c4a0658059c46b78860361747a5dc0cb2b07800010953834160da5d06210b0000212a70693085110580001, 0x49024010a389c66c4c064380706c0e090592c9a9c1b4794d986061324da180bba5e80f060080aeb0b000252400a9c0e0606c0e081482c964c6d9dcf1d02558059c41e0f81c0012, 0x9490020d81c1029050b07c321c03c964d3b9e53806555bdb0ba7074348da6472bac2a1370bd0ce1e0049024010c8700e0d81c102905a700dc4e3360591c55b62e99eb524055c216, 0x4b0169c0201aded80f75808012409004281e4b0360704828583e190e01d986029324301770b28a00700490240106c0e0814828583e190e01c3ccc47180a41b64a5c3017363843c00, 0xf25804176eb40d60f5b8080001094901b03820520a160f8792c1b4781cc2970c8724b26a706a773c60814046b44349ba4012ac10632703c8d2020004a480106c0e0814828583e1e, 0x39e91a262dbf80e00010ac525b3d81c00010781a8c11761c40a0001048020f063f84c703d0ac06186181a3f460180002fe733e40c155100c012409004060d81c1029050c8702c1f, 0xa23a85d6e5303c0001010481a1a0a892007317dbc0e005bb4c1a050000648120780e9c0503b0c1a18089ea895a8c0a80600010985ef80880002021a92c2a493b834000109008060f, 0x1a9a52392c98806361044b45566058006a6902d3a9e4386c108d480ec28009193d195408d4c1151b6d3c100061a9c5e11001aa4673232216c7105ba57c87319a231267ad1a4a42, 0x4408c16b33fa784e1b40850006a9183da4715f050f44fa2460c6c37729c46b33f8dc631b4427c16444f21d4a1b210f9e0940c03c006a07b48e2be9182428880b13c7211611a28c14, 0x401c006a9183c1073232d8e2e931c628f2692d10122ea4daa9457a5820006a91850120844058724f610468c6804000d4d2058213a9e4686cb29004000d4d2919e89f448c18e36a7, 0x80c0a060453808090582c00120d85d3cf00982c00010900a481a02091eaaf31a61c4200fa90725049824000209074c67aa24601000008082403028343007a7074fc3110401b8cf, 0xc10021602400030081818050000c0a030000810120181c46964c9a806000901c06023fa086c0800018021a0380006124e8180001018140ee903020174e7e810120a073ac0600, 0x3816032c03c01240683818030781c040b035bab5193e4786f209101c000c0704a880f00030247a07000140c08034000b0100c4c0c0001412fe058000206010200a090a8d1f20a, 0x103840040304030080f070481ad6008001603380100007040300202050cc02000081412eb0080020060081002000503d8610]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 946323 1281952 autsM_0 autsA_0 autsB_6 specs_6 [] 9 9 511 63 272 44 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1281952 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_0 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 1548144) = true := by decide
private def ptags_7 : List Nat := [0x5e4710005a471000524710005e2710, 0x5e2810005a2810005e6710005a6710, 0x5a6810005e4810005a481000524810, 0x5e4910005a491000524910005e6810, 0x5ed210005e9210005a691000526910, 0x5a2618005ed310005e931000569310, 0x5e4618005a461800524618005e2618, 0x5e8618005e6618005a661800526618, 0x524818005e2818005a281800562818, 0x56291800566818005e4818005a4818, 0x5a491800524918005e2918005a2918, 0x5e6918005a691800526918005e4918, 0x5ed218005e9218005ed118005e8918, 0x562520005ed318005e931800569318, 0x5a452000524520005e2520005a2520, 0x562720005e6520005a6520005e4520, 0x5a472000524720005e2720005a2720, 0x562920005e8720005e6720005e4720, 0x5a492000524920005e2920005a2920, 0x5e8920005e6920005a6920005e4920, 0x569320005ed220005e9220005ed120, 0x5a262800562628005ed320005e9320, 0x5e4628005a462800524628005e2628, 0x5a2828005e8628005a662800526628, 0x5e4828005a482800524828005e2828, 0x5ed128005e8828005e6828005a6828, 0x5e932800569328005ed228005e9228, 0x5e2730005a273000562730005ed328, 0x5e6730005a6730005e4730005a4730, 0x5ed230005e9230005ed130005e8730, 0x5e9238005ed138005ed330005e9330, 0x5ed140005ed338005e9338005ed238, 0x5ed340005e9340005ed240005e9240, 0x569348005ed248005e9248005ed148, 0x910620108906201005ed348005e9348, 0x89462010b9062010b10620109906201, 0x94462010b9462010b14620109146201, 0x91882010ac862010a44620109c46201, 0xb9882010b1882010a18820109988201, 0x944a2010bd482010b5082010ac88201, 0xbd4a2010b50a2010ac8a2010a44a201, 0xac8c2010a44c20109c4c2010944c201, 0xb5483010b50830109ca22010b50c201, 0xb1ca301099ca301091ca3010bd48301, 0xbd4a3010b50a3010ac8a3010b9ca301, 0x9c8e3010a44e30109c4e3010944e301, 0x920c40109ca23010b54e3010b50e301, 0xb50c4010ba0c4010b20c40109a0c401, 0x9ca24010bd504010b51040109c90401, 0xb24e5010a24e5010924e50108a4e501, 0xa452501094525010b50e5010ba4e501, 0x8a5060109ca25010bd525010b512501, 0xba506010b2506010a25060109250601, 0x94526010b51060109c906010a450601, 0xbd526010b5126010a45260109c52601, 0x9a507010925070108a5070109ca2601, 0xba507010b2507010aa507010a250701, 0xb5127010b51070109c9070109450701, 0x9c528010945280109ca27010bd52701, 0x9ca28010bd528010b5128010a452801, 0x240000000c0000000409ca2901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xcc000000bc000000a400000094, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x5640000055400000334000001a4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x6740000062c0000061c00000604, 0x6bc0000069c000006840000067c, 0x89c0000089400000774000006c4, 0x8dc000008c4000008b4000008a4, 0x994000009140000090c000008ec, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xbc400000bb400000aec00000adc, 0xcec00000cdc00000cd400000bcc, 0xd4400000d2c00000d1400000cfc, 0xdd400000d8400000d7c00000d64, 0xe0c00000df400000dec00000de4, 0xe5400000e4c00000e3c00000e24, 0xe7c00000e7400000e6400000e5c, 0xefc00000ef4]
private def c_7_0 : List Nat := [0x72325020b331b1435b57009ce0320a3a32321fa3e32003619816811323ca23f8cb181cee078b11d5b002f57c0273b1c0673473803c1146c64010f88241e52090c4a27148b4662f16, 0x719ee32b11556c00f242b389228242b2b60067c3e4090908c90ea1362c5267b0238d5cc616228010f9024242f20484d1e512130a325042bb90e0042a1d14f1428019f0f9024242f2, 0x792392449288f8cabf5e9e4bcdb54a291e2a0fb911a7408b80bc0009851528a0046a2d0f9024242f24556d4209438aa327b71b9c927c473181e870022a351667c3e4090909acd95b, 0x9024242f2190a5c67b58c64d24a50a3c27400039192648c8010f0f9024242f231829242214d019141209bd368d0043e209079482431289b3e351643a08145e1150283158c45d0e00, 0xa9d568200a65528200a753e800043c3e409090bc91b40a0d6dc6b0211257c8e2d8511e9c0c9e9ba8d004650ae36418eb600a021e1f2048485e47b20c651c4a150511f41002350f0f, 0x5518c4492580300a7b70464248966b68b4120043e209079482431289bcde88746d3628d0a049e535095d46595296d065d5697d3d0e007ac9aa74f2d3694e0ea780198a10753c0141, 0x8cac50a8634b36b80043c3e409090c41e51289c51a0f37a3ddf2fb7e2354aa0555517c8e2d9e02eb04e1ec9b19aa80078415855000fd46234008787c4120f29048625138a295a0a0, 0x883ca25138a341e6f47bbe5f6fc46d54824c71d54010f4855464879048620f28944e28d079bd1eef97dbf11aa5502a97c5b3c570f642aea710216612847755001e0b6d464216ba00, 0x43a815510483ca41218944e28a509555e262ad90ab81608a71b477090021ea15396ab80009555e28787c4120f29048625138a295407b20c657c854496ddccd31188008787c812121, 0x4e066bc002d9bc30b0710021ea0554812121793cde9277bd7250f90b055f6fc46d56ba9f4b90090217125c008f4e072ba001e90894c9aa800250f43a82409090bc8844a8c988010f, 0x9bce0b2760cac4c4aa9c8110e000b81936ea248e4fac8310021f20483ca4287552802462afa614b5e0b05d423b4f0f0924164048010f502aa409090a5dc55e0b05d42a92d57c008f, 0x11820c2aa5885cf6e3149251c7d003c9e6f47a964e01958c840012793cde8f5984ea793d9f21d7e0b1198554b103189d4580c1f5607d003c9e6f47acc2753c9ecfa633299cd26b36, 0x158a2c42b000204d16a3e640098b8d0a2c64ac0d131002084ae4580b4d0b1988020694459edc6e7249f1369e470b036c64c294765851be80012793cde8f57b3e0fafa90afd040b, 0x2fb10010345849028205a5154260b05df4b1321a1244320a6cde1b5290c00e373b1092c64da7836434c10c015b98c3d40cf6238d0a2c64ac0dac4002084a0a722382132169591ec4, 0x82c1a0e43844cd2d3153afc1694528688600098595533001f6061221afdf4130a2598931381d962a91010c00a73b9e5bb310040d28aa0b05d2c33622c4e0a5539ddf4003416546a7, 0x11cf27d3d0c80024433ebc9e6f4288e894f56490802876a20816be5516030174910c00019800400430940d170482ccc744a8325993072142262a76a02d28a50d1f400123ec0d1704, 0x512a0ae570010c241981a2e09058341e107d4e1d8b27064a15a68f64105360a4a2aaba331a26166ab4b0ec2aa25415d0e001d12884c93e801e4f37a3d6bc3a2524d921921352613a, 0x1a18014922b80024430cc0cae9c9898c128f3c070eebb6ab5c6e60052490e0081a514b5d3180024430cc0d170482c1a0f083ea3d38703b165928569a1cc6394d82928aaae8cd2c15, 0x47140120a7721c00de8442a190d2b80024430cc0d16571d128fa936491c860023ad5767c1b2dc8e0081a2ca2331a2ad6e4723800ae1221866068f4e4c4c60943b74f41f3caedaad7, 0x8395c744204ac412000910e988b1d4120b068395c84c9429450e331a0b55696473c4a450182542a16520e13a09053b812000910e988b1d4120b068395c84c94294576941b0dd5696, 0x5a0e02c0021d326696458482c2b78a245c884ab382e06579ad46394da38b01b6c0580043a64cd2c2404849170482c1a0e5770bb5a50d3a8697e0b52c2616160010c254c45c120b06, 0x45c120b068395d1f334b058d02b4a2a9f4245f9841a6468095daec44a21d2dc37058007b642c04a2c739f18c250010e99330902c28bf620ac0043a60251f334b22c24b10b2ec6aad, 0x12049170482c1a0e5758248f641053257c3037b644a000b10e98123409176941b0dd66b0491a406ae1200024680b024874c130cc68bf4b2ccb21c9997cc6d86d03848000490c254c, 0x53257c2d3b36038001285812265f8706843a622c2439470297c583d37456000b024874c4584976941b0dd2d334e07c4a39470297c583c3744a005d8581243a60d92d334e07c6e94, 0x212c4380009024874ca6d3a4359ad3c8642319afca252558580043a604916090b0904a334b4cc38aa0aa7d4838048004a16048997e1c1a0908612a622e09058341cae2b58248f641, 0x17a3aa8240010e994d04d3ab35a093c9e6f47abd9f0fb7e2355540a8546a54190858395e5f85d0461589ec495871d5c584c4705800453e1c17e814139c480021d329a09a73c8243a, 0x90aa91a1648892335b42904de9b5f05c0a6006271c0520e13d12c0182f59aaf2e85800164890e994d04d3ab35a093c9e6f47abd9f0fb7e2355521211ec495e5f85c0c8206ae1c0e3, 0x4bc8874cacd6a9b4ea0542a352a085aac12908409a9c128002c120490e994da7485e4f37a3d6b35a12350840baf02c00e464984480021d329a09a7566b412793cde8f57b3e1f6fc, 0x1b96966602db4c2c0005840c0c80900006714d84000d3719c4160079439160a00048874ca6d6412f279bd29d40ad3d64350a8d4a8216ab02d0a1012a70ac1c1923814e3699bc1200, 0x7a50064f6a8239f1517dd49f9417ed59600337ab80e070026d7c0f03a02a6e44336cb4cd661800e0071b4cde25005398b0845c120b07830700009955324f2942b7c5a865dab9b436, 0xb000120aa58e80ec99fd0895436837a9544a4d169146a381c0009050e962565e0910a4aa653424160e01c0e0012158744a58d329b0d85c260f0603c120a070002448851298178f3, 0x87c4222905e15a25130e49e50f37a3ddf2fb7e3f5fcff253919225678fcccc112800130f48570d26a8040604df07334520f47094000a04c522a4a8bb9230168d2f9c41c0021100f0, 0xaa7c70a43417124b05700c2a009408dc8851536c1c8978870000a04af0ac0787c41211179bd225130e49def287cbedf8fd7f3fc4b4d8b50235508054603528153dbe07000281207, 0x81a58288a4d86872bb518d86a5a56ac8701c00024149c47d74ee780ad7a0690822ecb3051b0dd93064b2160edb84039be025c90420150002938783bd751f2693cc438905d8dc3ea6, 0x71169141c0002812150a070308a4d9dc72bf4905864d3588a4c34ca1d0838002c0612418000282a1409c0e089682c1a0f080e160de926428c36855db246c3534ab564380e0001413, 0x38540e0004854261c934c54ebf0fbd44a960d2ec6c1d58a98c20d78054000a79bd04a009349d20a1ae4a19e23362c43e0005054261c87c42409050c9623228948e27248ac5e311a, 0x55743b0f8857d413388c4ab9138a074015d0e095eaf67c076613f7dbf03a00050244af599aa82e184daa47277492fc640d58bc0c21d0040e66aa4b05c34a95396036920e00012bc, 0x2bcee0f04834143a0005025780746a303a560f8e962c9198d10a4a16aad1d4c6f955540b608300e000543e20905044624258987d2ed07bbf1f2fb0f80014098a38894be720583e00, 0x2da803e0004af1181fae81c02aa0b81a669b549dd7e1606b4d82e027098000a0390a6111554403a1f12865ea17310603e00048280e4298446203a462f038474987c000a98446213a, 0x39099be0e6d36c1e2b13000140987c4223128981cf6900faf02614132fc2ce315c5a291aae0b8000a248a51c2b0002a1f1088cc4e0260002414075e2303f5d00aa82e260da392439, 0xf811be1409899788a4db4c7292518b0b4ae28000121f5e1dcf08a21800121f03af2ba9c3b9e0e4df17578e0b519800152698839b4db2483d362e000243e075e43d202e4e578ee78, 0x50040e4298446203a0ea4c32470d000121f03af04c330985008012806802001b3d54e254b0695c5a2da8c340005060b0964928c36ae5d9a46c3556ad0703600024143321afc2c07, 0x71cd9ab01481c000a214c1d4070304d540700004a652098513c1300028853088c40741d498648e07000280e1f009083a4a0d01086ea6a09802000485802073f1fc8ce760a0c4c00, 0x100800010481ca63d679b0daa1013298e100734420000500412072294c74c9429289ad17584824000500412532937c9a07723242c3a1eaf9850f482819f1a33a0c7e6d8b2857ae6, 0x1000020a0101c8a532944240905044645551ec8e48b164c9464a5558c5b4cc2d00c00128780804000500412072294ca510484462513082c59232429289a8e55c51a2cb018c6b8e8, 0x84af5af05d361802800050387c9a613f90d7810bf01800140287cc2987d010001401048080e452994954031d2c5928525135a2f17582c9e891818190cd38a6d800c02af55e5d, 0x52c18990764420820b00024060a012a80b044a01e0ad152c1a0f08042711e7016b240a000500c0409550140ea5824160d078434528177d26d1cbf378b02ce30400006024a5743807, 0x2cafc1a6178018000a0100c120155014720b12bd6bd330b86124a3548c9620608320982b6fb45e212270bc1aaf5e9740a00229c97e1200004f6447504000090180414398201e0ad1, 0x2a8154079985d429e1d81c0003010040aa0482a9395e52d70ef5f3c301b44b08bc40e000100c0aa0481a543334e578b8a5030000602550140c0705a9410594e014000204895eb5e, 0x39ec82b1470c80e000282456c871858ca5e780880e0005024023b4f26878412d321a24c0300014010181620905044625130301c11548a0c94a93ae4cc0a001e12482c8040000601, 0x248f9c6655e9e8e87917399a27205800040305442229003a3ebd279408c54e43d8c810ef10ab17440040000403052400e8f190a090ac04000060505442229099851420667c68d916, 0x40000403008280b10484444a0747d786527944a41754045362d2ba046e59508e4b6a31d9754a3d2fa7c7c0e000100c140504a400e8faf49e502319272211167c6a2c2a721ed6008, 0x3000121b1634420001b8d1760c0000c1407028041202044120b0683c2136be0a059388f2c9c02ac968a150d326daecf2201bb59560c4c95158c31382c00020281c4af5af050309b, 0xb02d2abb0686c20f068b75c661991cd92b63d820000201a3e67315f8d43cad531501abd058000a030101c1408824160d078402cde583b2c1909c998512ca30303020bb1aab56438, 0x991fc48080000c0e0a1c8180002028240c084705138030a9dcf0721737c06000100c1205030211c144e4c5a2dd0703cf4796d80c0002018240e0500818100c47ccc289698a6d3cbf, 0xa010000201804980200024180202b7da2040a808000b0400abc0c0002c0ef5058001025058000c01018240405042c1900c2623dbed10205410000500c12050081c824472b7dd4b5, 0x40280412e5008000403009100200010280641028000406640080005020204404000100c920200004056981400040382c1018028001805]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 480904 1548144 autsM_0 autsA_1 autsB_7 specs_7 [] 9 9 511 63 219 45 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1548144 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_1 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 1296304) = true := by decide
private def ptags_8 : List Nat := [0x56471000524710005e27101401748b, 0x5aa710005e671000566710005e4710, 0x5e481000564810005e2810005ec710, 0x5aa810005e68100056681000526810, 0x56491000524910005e2910005ec810, 0x5e69100056691000526910005e4910, 0x5a26180056931000569210005ec910, 0x5e46180056461800524618005e2618, 0x568618005e66180056661800526618, 0x5e2818005a2818005ec618005aa618, 0x5e6818005e48180056481800524818, 0x564918005e2918005a2918005ec818, 0x5ec918005aa918005e6918005e4918, 0x5a25200056931800569218005ed118, 0x566520005e452000564520005e2520, 0x564720005e2720005a2720005e6520, 0x5e67200056672000526720005e4720, 0x564920005e2920005a2920005aa720, 0x5e69200056692000526920005e4920, 0x56932000569220005ed120005aa920, 0x56462800524628005e2628005a2628, 0x5e66280056662800526628005e4628, 0x5e2828005a2828005ec628005aa628, 0x5ec828005aa828005e6828005e4828, 0x564730005e2730005a2730005ed128, 0x5ed130005ec730005e6730005e4730, 0x5ed140005ed1380056933000569230, 0x89062010056934800569248005ed148, 0xb9062010b1062010990620109106201, 0xb146201099462010914620108946201, 0xa44620109c46201094462010b946201, 0xbd062010b4c62010b4862010ac46201, 0xa98820109988201091882010bd46201, 0xb4c82010b4882010b9882010b188201, 0x9c4a2010944a2010bd482010bd08201, 0xb4ca2010b48a2010ac4a2010a44a201, 0x9c4c2010944c2010bd4a2010bd0a201, 0xbd0c2010b48c2010ac4c2010a44c201, 0xb4c83010b48830109ca22010bd4c201, 0x99ca301091ca3010bd483010bd08301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0x944e3010bd4a3010b4ca3010b48a301, 0xbd4e3010bd0e3010ac4e30109c4e301, 0x9a0c4010920c4010b4e430109ca2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd4c4010bd0c4010b50c4010b4cc401, 0xbd104010b5104010b4d04010b490401, 0x924e50108a4e5010b4e44010bd50401, 0xba4e5010b24e5010aa4e50109a4e501, 0xb49250109c52501094525010b48e501, 0xbd525010bd125010b5125010b4d2501, 0x925060108a506010b4e450109ca2501, 0xb2506010aa506010a25060109a50601, 0xb49060109c50601094506010ba50601, 0xac5260109c52601094526010bd50601, 0xbd126010b5126010b4d26010b492601, 0x8a507010b4e460109ca26010bd52601, 0xba507010aa5070109a5070109250701, 0xb4d07010b49070109c5070109450701, 0xb4d270109c52701094527010bd50701, 0x94528010b4e470109ca27010bd52701, 0xb4d28010b4928010ac5280109c52801, 0xb4e490109ca29010b4e480109ca2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x334000001d4000001cc000001c4, 0x5740000056c0000056400000554, 0x5bc000005a40000059c00000594, 0x5fc000005ec000005e4000005d4, 0x9940000089c0000089400000774, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xbc400000bb400000aec00000adc, 0xce400000cdc00000cd400000bcc, 0xd0c00000cfc00000cf400000cec, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c]
private def c_8_0 : List Nat := [0x44940b40049258b35600270e68651298ce581e02c10ed3980114921e0f00074430825200572b46afd003f4e07000432391d94cb29612aa8e47ec48e800e8860ed54004717848e812, 0x27131b4724e1686a0b00080b45a00168367d4c87cb4003e2603c5a001c2528649b69c4d0368bc56dd3a898b438511e14c672c02d24962b82c000b043b4160043270e65aab02c34bd, 0x3dd551400382288e4c7da280129aab41ba6d7dd58fa8a1512dec8a000402ef6ab001f6fc36bf000511c2cd1200191c09c4c39270683586c38b50f6ec40a31161988e600191c01647, 0x3db761e348822a22787dacd383c1e00144a61e0202017738f000381f289f6003814470892da2936ae193f09286aa88e1b0e3d37a1f1b36c4234e48c44a288a0021462fc19271144c, 0x3d46dfa3c8891e25148b46a303c003f0627043554d02386c38f4de87c6cdb1088c4a29168c4687800193f4620b058006470058f0eb551a938989c05800647039ca50d553414a1b0e, 0x4308dc494688d0fa961b9a4f81306b4826000a0681cd34a9a4680005bf062fd380d06a7a1e2288e8611899bc260036ce6140d3712a6a45000fa96111cc00703ac361d0f8802df831, 0x43554a4751e0010c1333280b026aa98d52340024c4c1a4b248ae2600255225613001c4e33404c007005bf062fd1304c5e344355446db058009c494d8d0000b7e0c5fa703d0f11447, 0x9f501a400a1d0952007cbe8d8a0000d016701004c46d2620fccca0548983a260008026232c229403b332bdd02b69000b0ce66985140005ca50c13118d1d0c4158f1ac282e1d46800, 0x532e4c0140002c4cd5380d07ed215850b41400168f65a001c07f1f8f1395ed020bc9d244141b0e49c86c39f4b387c42229369818280e7385000963e895a6003847e3d4454cd85137, 0x87c6e211189c562d178c8b400fd16280e02d36099883f1a3a84c00381387e448faf9751e209b288a89f39153401a000ba6052898000b380d09c266a8ad402c0a310725e3ab346a3b, 0x621953e341e25036954894c4c004b248a83c0021aaa63540d000147e82c4c86118b078d714170ea2d003f458a0381384cba16b10725d1eb344c007e8b0e03f1a47da4ea8f4361c7a, 0x8f47e41219148e49250a0fc8ee82e8ed5e5540a643e2600474e00b3a1e4728b93050000b0a3f44cd57408c26654f9545a1d31aa016004a0f036954894c5a000a3f416264308c262d, 0x57ae47a1c1718118856f30c10994715068000b821e208001da4c2d00474e00b3a1e4724e8f47e41219148e49250a0ed7c3d460fc8ee82eabcaa260da01301e130023a70059d0f239, 0x42b2586160420130814c89028000b06dbe9935058011d3802ce8791cc7a3f2090c8a4724928fc8ee8168ecba34579545a008e9c016743c8e63d1f1fc82432223ba0ea4e1d9757c9b, 0x12000291d49b88e00b3a1e472160d2591c570b000291d3802ce8791ca551a560b0023a70059d0f2398f47e41211f9d49d229191e48e892850765d5f2bd723d2a98118264d8b4382e, 0x1da2c481a40a583e24000523a0b402543c2400474e00b3a1e4731e8f9d4292a95bf9ff028241a0e16668ec49080b0023a70059d0f2398f47cea14954adfcff814120d071dc2e130a, 0x5a8dc4aae01800291d3802ce8791c89834804aa34425629a9036000d06d341a000523a70059d0f23940a591c222b951482600474e00b3a1e4731e8f9d4292a95bf9ff028241a0f08, 0x1200c3655668f57cb02f3a08e496300c00148e9c016743c8e4481b4a00c3495469a4a6cd1eac0bc0e6c80c00240d8523a70059d0f2398f47c7e4e40a591c692a2613e766680c7aab, 0x7401400030289800029089000149006c00148f85800023805000024584800028f02c00023a828000301008010c8e4b2774b09008040001029d00200474e00b3a1e49c398f47c7e16, 0x4814262b311461517b18ac00058583624094999a8a028545ac61a48e4a3c2b00029241e00004941a0002a187e0b400030c06000030a854002674014bca0028000605028001805, 0xa11c8e002d0a0d8a02f28cd626759d0006a384f67f23928f0d400014f8e000014f0d400058599a122b27d80200a95d46e82f16940560000c185a0018cd6f30399868570000c0e07, 0x536a94e49000055148800055346800054c4480180c8131b5d08100355d06340000f25b2d80028893c80028ff3a80028fe35000140b093342c1b93090ac6a3a355681523b18ac00, 0x7e1ec683246a8d683946800468a51a340081400545afc601ec4c32518e4a4b44480028391c800047b3d800d4758040607052da002b5240a251a91492529e8100052a094000512492, 0x109a8eb0181c14e85b671cc0100109a8ea21000d0f62110800e61a469f0422100008f87c000092a8d00008341a00008e6730000c1e0f00159028946855aae83295d020060099d02d, 0x40bb1e69232a1c9e9e5c07d28004e87852b140800283f1f800049a3c800ac812d2801e21399ec5874489e4a292429cc000308a4800141c244005a50338bca3358998a7400169400f, 0x2b03d402b4a23d2495518e4b8814c13ca0be580f914c561bb08c1926b3dc2f10080400030c86400142311800141f0f8009e0f8a96498001ac0eec4a800f20f500acc291518fcd607, 0x6800ac733c9d8029474061f831518e4c2995a23da2520cb0c7c9a282f13a0d0f2340200279417c50002f53c0e0fa593400012592c001cad11499000fcd6075a3ccca94001ccec79, 0x4fb01e4156a9a16c665a878889d220000ef232b55681823bbd4a002b0e4c2995a2759c52800d1381e1b234347d351d54800011f4fa004f9d80a2d4e000052d4d80005363980028a9, 0x7a80565a3b2c00002692b800012b111522152ba05a183b3f06244001ce2266532a26e1d17b555200542a550000143952000143550000a43d4c000a440cc000095948a3529e44226, 0x10c44cca6544de812e382c4b93051cc44cb29accd6a440005268b50000a64b2000525eb10015802445803d405a3b20472a303bc9d4413621dd809408000609048015ca85319a2221, 0x889994ca89bd025c46382c590c39811662b299ad56c76478d812ac5b0002b351301546b60015922ce2700560b45488042764e2945ac440800284e27000ac01a2034e69b222c10279, 0xa2034e644272053a044f0d86e9f3b2b44d37a028ce05c52010004427004ac9d5b400d4041b0dd5a040015a006a48805547d228698a8d200103c7102000d4753500122cea2034e69b, 0x48d101a731a099e4c5038244278889994ca89bd003846383504e27002459c4e5187968e84c9485a341a000b4a02f0780091671393e761328c0a9c0a8859052232d1c85c02800ac01, 0x5a3a132520c401a26a4d11554ed0f8392c0500159220113a3cf2345191186c80293a880d07a48b8a07c1c1c8980c02280453ebc460080011832e47417088005281c120f493b06800, 0x39a6cf221134466a66532a26f40972d4e0b199cc165310700008052815872614f33810764e07842b42902000391b07d70842906a007c3502000012b1392205139e51e34519118608, 0x17cfce0285a07446db02800047a0400030317e01400e8621741ea002000ac01022c1522152ba05a183b3f062010001002560294010a3072940e3407bc940263b21d304102002880d, 0x12894001c9c288e662188002939180002a197b8a000024609c00e85a0549c3b7e2f898230000408187e01546550d2d09c39239258ebe1e87c005d07a8034000c3f05a05041c5fa49, 0x490d0503b1e934dce06514c68000f9e40255119743c2730a41242870bc48a64758f400b9281216ee1348ec013a18395e8f7232e5663154298cd11312884a3a2030942331a0013cb8, 0x5a1fc56921407c00220f9e40255119743ca03b8b068000f9e402a32a88cba1e139dc72614824850344f2e06e2234a7556837010894c11100002a32a87cf2232e8784e39309704290, 0x298d0001f11004503f35ad1e6073c969ca151a1b9c0cb298dc001f1100598e12a0d000167902c0e0e14000ca2011000ae167902c0e0e100003e79110d188157e0c9fa723d8809835, 0x1aab8fe6b493ac3e000087c44341b9e44c281f9ad685d0f3ad24604800400340f804761a1b8003e37131e40e340c3981e3b1a0014a941d8003e37131e40e2200b54680f731bdc0cb, 0x1a001225142890000b1206c36009148e4a3c110024d270f8003e0813169aab40a8fc8eee040003e7902b54560f040d55c7e4aa4810000f9e40ad55003c3e00133942ad55003c587b, 0x248f21e302404400009e4b54a682bc4c20144a0103f35bcdd692363583e220d890e8a2618d08c8544094863a243083e0082c0e026a38506920d1a5168e351a00029461a8000548, 0x44ad0464c519c8641f000782c0b1083952a31c949680e00004f25a682802a1f6207844273bb6072611097058529d0c0686239c45c938332a14c1e00005b0d057bad442524101e234, 0xfba01c2f23a8d68132c02800013c8783ee80a8383a1b6d4881c0007078f2261f881681f000383c210e8fcc6b40e8001c1e10a00f2157e07ca4a319074f61d000383c21401e42afc, 0x503e02006000502010002d10c10089447085080016886060451e10000041405518b5041809948d058453512ec1648680c0e2f8e97a06000091c0e000280ced0801800010f0741427, 0x510949e9d5d8a41800008285a1802818da194b9a1680f50399ea075180cb80600008060c01800185d45830000a008605a0603bc1cc0907a5d68670300014050c0b546065a0681e12, 0x501680c0409310b93a1814820613b0ac1882232e9663154298cd11312898a2525901e21100004140f501690406733440e04621d8248a15970c2109d3d5f030232cc62a85319a2262, 0x88b927066542980800008281ea003310b4040914820612e1d8568208b9026b30a0f98a154f0a866f608800804d7885400147d850000a03010c4a2628949e404eab06c1300004140f, 0x30090240e2c8e9700800029980e0b83800010503d405a4123cf0c30d09474cc538cc2200358242d110599848a63c2a03810000281ea02d01808c409170a461084e8601161b50c473, 0x92602000040c045a3a10020341cc2d111325c166604d114c0d544de80702da89862e02000140107a80b404038212e09493b008000082808070603d405a41018d008083b12411, 0x2005d0051691c7202912fc3602000281e030180140030180008012d2080c051c80c06000528d880502800083f208a00c000082808020303cb4a002000020a020085ab4740804c06, 0xc020213004000400a08020001018080001808500300008083f01800060a]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 480904 1296304 autsM_0 autsA_1 autsB_8 specs_8 [] 9 9 511 63 299 44 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1296304 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_1 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 1035632) = true := by decide
private def ptags_9 : List Nat := [0x526710005e471000524710005e2710, 0x5ea710005aa710005e671000566710, 0x5e4810005a481000524810005e2810, 0x5aa810005e68100056681000526810, 0x5e491000524910005e2910005ea810, 0x5e8910005e69100056691000526910, 0x562618005eb310005e9310005e9210, 0x5e461800524618005e2618005a2618, 0x5aa618005e66180056661800526618, 0x5e4818005e2818005a281800562818, 0x5e2918005a291800562918005e6818, 0x56691800526918005e491800524918, 0x5eb118005ab118005e8918005e6918, 0x562520005eb318005e9318005e9218, 0x5e452000524520005e2520005a2520, 0x5e2720005a272000562720005e6520, 0x5a292000562920005e6720005e4720, 0x5ab120005e6920005e4920005e2920, 0x524628005e262800562628005eb120, 0x56662800526628005e4628005a4628, 0x562828005ea628005aa628005e6628, 0x5e4828005a4828005e2828005a2828, 0x5eb128005ab128005ea828005aa828, 0x562730005eb328005e9328005e9228, 0x5a473000524730005e2730005a2730, 0x5e67300056673000526730005e4730, 0x5eb130005ab130005ea730005aa730, 0x5ab138005eb330005e9330005e9230, 0x5eb338005e9338005e9238005eb138, 0x5e9340005e9240005eb140005ab140, 0x5e9248005eb148005ab148005eb340, 0xa90620108906201005eb348005e9348, 0xa946201089462010b9062010b106201, 0xa44620109c46201094462010b946201, 0xb1882010a9882010918820108988201, 0x944a2010bd882010ac882010b988201, 0xb4ca2010ac8a2010a44a20109c4a201, 0xa44c20109c4c2010944c2010ad0a201, 0xac8830109ca22010ad0c2010ac8c201, 0xa1ca301099ca3010bd883010ad08301, 0x944e3010b9ca3010b1ca3010a9ca301, 0xad0e3010ac8e3010a44e30109c4e301, 0x9a0c4010920c40109ca23010bd8e301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb4d04010ac904010bd8c4010ac8c401, 0xb24e5010aa4e50108a4e5010bd90401, 0xa4525010bd8e5010ac8e5010ba4e501, 0xbd925010ad125010b4d25010ac92501, 0x9a506010925060108a5060109ca2501, 0xba506010b2506010aa506010a250601, 0x94526010a45060109c5060109450601, 0xb4d26010ac926010a45260109c52601, 0x9a5070109ca26010bd926010ad12601, 0xba507010b2507010aa507010a250701, 0xad107010b4d07010ac907010a450701, 0xad127010b4d27010ac927010bd90701, 0xac928010a45280109ca27010bd92701, 0x9ca290109ca28010bd928010ad12801, 0x34000000240000000c00000004, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x604000005fc000005ec000005e4, 0x7740000062c0000061c0000060c, 0x8ac000008a40000089c00000894, 0x8dc000008c4000008bc000008b4, 0x90c00000904000008f4000008ec, 0x9b4000009a40000099400000914, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xaec00000adc00000ac400000abc, 0xcfc00000cec00000cd400000bb4, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xf0c00000efc00000ef400000dec, 0xf6400000f4c00000f3400000f1c, 0xfb400000fa400000f9c00000f84, 0xfec00000fdc00000fd400000fc4]
private def c_9_0 : List Nat := [0x5f3f4007a158495270768016ed62d04800ed7ebfa211e09004123a202e40200412343c09004b63c0104b600200228b02482090023c89803fe50c294bdddcef7a3c1e2f6003d9e8f4, 0x3a402b91d3fe00d8248784e34403f8f42b222042460571e420b4738f4b0c11e801c2d230bf800e924ba9d60176445ff128010172d8139d9daae709c0242a40284a65f69244a416, 0x7e8f50240804a1ff2a95cb038ae459504a0850894004a0e20142080e001d2011e90201287fca8752b42cb03c276420400e92480572d81d3fe003d76b85fc611f9b15e8c5722c203d, 0x358f443692b8d63d0009412e9198207ad6218715c1c0009412e90084436c84d988071f9449e412a9348657229648e4b241e80012330e22c6600748e09084198d13c33003a40249, 0x57201426f29a5d8016293402c0000c4624e9753add8b0469d9ac43152b900a10da452e500e8004ae90082438ff801c4c4b01e9d8f2e7062413606409843aa26d95c3800593488881, 0x943fe545695cb03a000b361722574ba9d60176445ff12801d84eed709c03a12218a95ca129870002574804391189058ec755ab9888160009438e900ba9d6ec7fc00e21d6b1e8862a, 0x9207c9e5aadc56592faf922170e8002411300f9161c003a44a165cb6038090e8a8ec792d045ce0c2c24c2c00151e9acc6300a800e16c2e5fc70360495c43150002cd85cba40300, 0x3a42c453d80438d663180d900942c1ff2a2b4ae581c003a42c450087201287fca8972b584b0ec1c003a42c4516208f6010e2c0d84b0ea2c36914d97832920e001d216228b1047b, 0x89444c4b03cb9c189b0b819a81d00058f61c38b59d2453b1d56a3f2235c3a00748588a2c3dba9d60151871d9117fc4a001d380fc24d65a9d438000085858a30e44624a915899ae1d, 0x77bc1e2f20e8150e971187400e25299046d30e800e8087129504721b298380000ba5d4eb0b1ec5845410703b00943fe54ec19cac112c6b2dca81600071d216228b1047b009c5ac1d, 0x60154380000859067f3b1d4a8072292590d8731e96e6a3a38882655881c00010b20cfeee77bc1e2f2582d47244242e1ccc73dadcd28b038703a825186d2e942881c00010b20cfeee, 0x419fddcef783c5e40724ab88a3a5c8703ad63d301a4552d8e5aea112b894a641134c4a0039909b8b43c094006a37b4ccada711dce6dc0e80002163f915063a5c9255cc835358f4e6, 0xc452c4148014a3114b504a0000859067f773bde0f1791d1c4a5392986c8201a192c9b0f869301c0001c0216419fc8a491d2e438253a3894a7220a99663642820188e040000216, 0x2a9bd80d32e138caba0e000100700859067f773bde0f1791584ad63d1ec86c05cab8aa5b1c8758ea1468913c3752a1c0c1d000042c832b0200e1c5ca8cf6c61299c52aa140b9c825, 0x4b98dc4a40207d1004004752c08000042c833fbb9def078bc9f0fa038203ab00e360f6c637b4d2e6d4c06904207e2180e0004075600700859067f773bde0f179071ac7a3d90dccae, 0x3e0619e821008d541800329a69736b2d300d120000216419fddcef783c5e5118a45a311a8d820da046c87160c82281000773c39c38000218ccce2020000216419fddcef783c5e4d3, 0x77bc5e0180047913007fbd82c07773bde8f07886000010b20cfeee77bc1e2f28881e29168c46a36080232c381812ac19045038004865343884a0000858fed83d9156024371bd30d1, 0x3fb195c4320800c04a5b8fc001600865101c658699497078b0001f10aa834000d0653619000042c833f91474405c8ac00f781b084a008f0603000940602d290c00030f28f1fd06ee, 0x419fc842c468e880b91600084c800859061916220867908b9c18860fa68d63f691e8580000858fe2a1e9c4860000859067f3d915608d0ca20583f209e422e74d0303e86210000216, 0x38b0da010b20cfe42289ec8a82102a90c231b0dc4888821b20cd1839f2130f85438a4420014a170d29000050c542707c5200361721c25b2ca2003f900c4821208046aa210000216, 0x228008ac8219d8860000859067f3d9147eb0209d88a000b005108336a60c46c25ae5467b1934464000b0050cfc298004a0700859062c3690832884c188d84b28a8cf632689080025, 0x64b2c1436000042c832c9c4c4d337904ec752a3996e7a2d00172d82b16400d16784c6c001a8d95435001b0ded3298004a071580484f87d14c8a1946a0840420005802881907d3043, 0xc968c44b518280098699b8b4002114c4a0700859067f1aa206d043112e0cb9839ed9e7c172a90c3784c28b4026aa81500a1f2ad3a3b050014f0b1f2c4b40029805a696370d8f65a, 0x15ac11a010b20cfe43151c47a7908b9c18991f9acf47b690a8003d6b1ec7a000b00432881aa0cfea32e17d360c73b0cf214150a8000f0db9c18584997c00421281c56010b20c1482, 0x432588a1d003202d1015a3432881aa6106a32c970585f69a1c42250001e06010b1fd06ee77bc1e2f27abcc1400128042c83038ac840a46ac054960632586762b051727101b680e00, 0x38b596e79088e1ceca4022c18501126d3e0603000568d883204a71021d8f22c73a581804003202d100ca213004062192c1f0200220194c321b41d020b1920400440321641874b203, 0x4006d229727874001241a484ea32e979821200454ad1351a206a1200441121641bb9def078bd0568d0ca213035022c0f60638a8cb8562fa1d2e21088022089092ddaca32a0180c00, 0x130008c2e552706e3d001d9062513a147858598f000751120c4ca21295d664674390fc26004252025000e8aabb11001851044c443212583743a3a2aaec3a00880653083490995234, 0x9114011044925063d1d28c8a006730a211189c562e255e460991904470100074330fa7e70339bc6321001851044c44e23e380751a266e8f22a5689a8d765b1cabc7ae8661f89abd, 0x308ed1088865301238b584c9601c4e2a254913024008806510980d07d9aaa430c006a70180018036d098011044898847c670208a40468642888432583e080030a211122a356019, 0x40039ace438015badf059111e1a000e07cb7090000e0a880590689773bde0f17a020645a088000f10448460b38042da72f4773bde2f004001851044c1a1008640491a49200f0b208, 0x9b3834000502220890385906ee77bc1e2f415844323641068407132aa94e37088000e0a880590689773bde0f17a0ac10821aa206c2036aa90c231b8912e593d8c452c406b142612, 0x3e3a01000389954e320002a200836a603289418c04082428e8600005440106d4c06422ce82a260d085521a1213273a21e85178c06e3000426150e290c000110502220cc69a58b46e, 0x201c412b01986cec9b13024001874ba9d6ec259883ca3040000e0a8822423380d0216d397a3b9def17801c0011054162089834218408889b59c980c8c22715129390a34100c9727d, 0x16bf01000038626ee9043fe0501038026f3a9dba41009050e8acb004000300874ba9d6ec9bcea7659518d04eb024829d07e1fb18ea546eadce00a000b88c9c05000300874ba9d6ec, 0xd83c5ae7a25141546a383094384582400934a8ed5a1fa4030008e451203eb24d1ac1400064d812000c4dc0e833fbb9def0788e8b88d58064ac8861070bef371a1d36f517be5d0fb, 0x7450cfa7e238c536e31fb3c1ad145ab0146631a7dbc4f382fd765b0480140e0278153e0a000600f3741b08ff2e97cc2633299cd26b3a9e4f67d3fa0506848d580643888718253686, 0x3b39022000c4dc0e7f2020c44dd07800313703a0cfeee77bc1e2097b82990593b100e28d01b5818000c3cdea0a00060113703a0cff3a614f27b3e9fd0283420492480b9518d47a88, 0x3fb20b276201c51a260b800313703a0cfeee77bc1e2097b82810864b0302e2e22a1480715800c0c0c00061d0079ba1936833fbb9def078825ee0a04108fc17382350a0f0885c0028, 0x673447e0c0014d9e09000626e07419fddcef783c410097b8282e0c74108fc711f1c1461d18a35540f088200018064dc0e833fbb9def078825ee0a0a1151a4006000300c04cdc0e83, 0x185504874b88c06000c0226e074192cc4b907800300c740226e07419fc24093683d5c1161144c40900060b25438adc2200044dcd86f672612e150780030e8044dc0e833e9f8126d, 0x3fa0ddcef783c4100306028966207bddf2a37d8b90cfc0180006089b81d067f04b39301909a192c2042a08740c001b4dcd30480030089b81d067f74030120f61330b26d201c59c98, 0x60280ea31aa2032b93d849164136881a2aa431f046371483ce0bb6e8e4208f0780002084437950020780010013f830000800a0c1400018040200018581000018605607000626e07, 0x780800180190c542c07800300104028180325988d8b951904f63509221160f679f05cd155218dc3714840e0e053808040004004180a03a8c6a880caedba390823c2000018200218, 0x980012100208022000781d0410000180219078000c02020600636048000c01012600c000200812060001c061805020040102235607b0ca213035031c5465c2b17d0e97108100002, 0x282c8005000321805030240a00024067b0c8002a146205c000909840621500054080a2c8240016088243004190100013080dc2c000a00808011205400130801046140004410aa, 0x44020843004000e02025ba04000242813080a4120006860e00e0003832d6068000c19073900c0003024f806000380c19728180017030081a060005c1402070380014008092e02, 0x2020781d1e0100008060c22008000207055be0200034040a028080006020041601]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 480904 1035632 autsM_0 autsA_1 autsB_9 specs_9 [] 9 9 511 63 225 47 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1035632 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_1 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1],[6,5,4,3,2,1,0]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 515820) = true := by decide
private def ptags_10 : List Nat := [0x526d5000564d50004e4d500007904b, 0x5e8d5000568d50005e6d50005a6d50, 0x526f5000564f50004e4f50005aad50, 0x5aaf50005e8f50005e6f50005a6f50, 0x522e58005e9350005e7250005a7250, 0x564e58004e4e58005e2e58005a2e58, 0x5a6e5800526e58005e4e58005a4e58, 0x5a30580052305800568e58005e6e58, 0x5a505800565058004e5058005e3058, 0x569058005a705800527058005e5058, 0x5a7258005e915800569158005ab058, 0x522f60005e9358005ab258005e7258, 0x4e4f60005e2f60005a2f6000562f60, 0x5e8f60005a6f60005e4f6000564f60, 0x5e3060005a30600056306000523060, 0x5e5060005a506000565060004e5060, 0x569060005e7060005a706000527060, 0x5ab160005e916000569160005e9060, 0x5e9360005ab260005e7260005a7260, 0x5e2e68005a2e6800562e6800522e68, 0x5e6e68005e4e68005a4e6800564e68, 0x4e5068005a30680056306800523068, 0x5e906800569068005e506800565068, 0x5e7268005ab168005e916800569168, 0x562f7000522f70005e9368005ab268, 0x5a4f7000564f70005e2f70005a2f70, 0x5ab170005e917000569170005e4f70, 0x5e917800569178005ab270005e7270, 0x5ab180005e918000569180005ab178, 0x5108200039082005ab280005e7280, 0x43882000690820006108200059082, 0x3a1020006e0820006d8820004b882, 0x5a102000521020004a10200042102, 0x4b902000439020006a10200062102, 0x6e1020006d9020006510200054102, 0x532020004b202000432020003b202, 0x43a020006b202000632020005b202, 0x652020005ca02000542020004ba02, 0x4bb0200043b020006e2020006da02, 0x4190a0006e3020006db0200054302, 0x6190a0005990a0005190a0004990a, 0x6510a0005c90a0005410a0006990a, 0x4298a0003a98a0006e10a0006d90a, 0x6298a0005a98a0005298a0004a98a, 0x5418a0004b98a0004398a0006a98a, 0x43a8a0006e18a0006d98a0005c98a, 0x6da8a0005ca8a0005428a0004ba8a, 0x5c992000541920004b9920006e28a, 0x542120006e1920006d99200065192, 0x6e2120006da12000652120005ca12, 0x5ca9a0005429a0004ba9a00043a9a, 0x543220006e29a0006da9a0006529a, 0x43b2a0006e3220006db220005cb22, 0x6532a0005cb2a0005432a0004bb2a, 0x101c000010040006e32a0006db2a, 0x103c000010340000102c00001024, 0x105c000010540000104c00001044, 0x10840000107c0000107400001064, 0x111c000011140000110c00001104, 0x1224000012140000113400001124, 0x133400001244000012340000122c, 0x1444000014340000135400001344, 0x157400001564000015540000144c, 0x1684000016740000166c00001664, 0x1abc00001aac00001aa400001a94, 0x1ccc00001cc400001adc00001acc, 0x1d0c00001cfc00001cec00001cdc, 0x1ddc00001dd400001d2c00001d1c, 0x1e1400001e0c00001dfc00001dec, 0x1e2400001e1c]
private def c_10_0 : List Nat := [0x7abec58f67e2a892f4003bd567c3e9405aa58c001c0e170801def343bcc00ef401ddfc148b80202c736321a63f80800963e64348d901003bde0f13e3dc00e90904800ef7bc0422ef, 0x7ea0d2cca233d5567c280694af400059fca9153d400ef359dc2ca5283299400778490e130325994be298d192ca003bde0f88c059e2f97a0b10e8855125e80077be9f0f478059e2f9, 0x7712892aa76801def0788adf6fe75bf4262b003b05afb003be1e803b859eafa003bd270784085eaf67826de2257a801d2117b001de9a813d5ea000ac0dea000b4402c00779ade813, 0x24321824f7c80024f43591d06f8003bceefa77049f28715be16213033f542fe250a9941565001524b642a82a15003bc249b783c456f279bb5d62c1140dab02070357aee003b058ed, 0xc259f00023a0d126a2034a2000093f08e83449e0d44025349423e0db15f800093dd52464485602ab7e3f000ef0926cea9c6a84c1cb12f3f08e4044bf000f954b1cd4184b3f00046, 0x652c5f119003bdf107879edf8ab88c26250a8c3e0010b8a45a300089c5228002842e160077c3c2cf57e001de124dbddf0eb4e3b044f8003bc24f74d84c0cf87e0b84710551218e6a, 0x2730a320077c6c249b7b8ae34fb16aadd65e2804c0ca18e3e602c74093830a38d8008e4a44c7000ef7e36db8ab6f178a0e149a19ca4773a885e7d8d3a9d0ec8d801de9b7b8963400, 0x5aaa462466497cbcc12f001de127bb209a940caa856db6e2cdba4d001b18e46419e028b37c9349a0077849eef079a25e4466db7166dd6f3863239481acd4c78c80024e37a4658f1b, 0x7bc5cd4c72312114c80caa9482d028d0bc007784dfa127ba390296809d62e6a12b1d4a481f01990aa688d0384d003bc26127ba855a0e8c924684d2f2512c6b1a00034b15514c5cbc, 0x168b044aa242a58e233235c980077bd424f015bc5e4f376bac260e7ebf8282a4820d2c150f914989b7c8882f193b0f9a6c53605000d26b992320053aec7c64693e400ef2684dfa12, 0x4dc68d84e69aacec4c32364ec0026198980077850ee3343048f84c759f444fb76a3d021726001de7c3e888440077850ee3343048f813071315a06528960281449198e640c2ec9800, 0x4e85400462422986052f001de120aa5100f752bc40c481a2a8584d003bc26fd093dc9a5e419d9e2463ba1dfc151505400c754861e2007784cbc8348049ee2b169dc68461c8198ec2, 0x5e8e400ef3b921b6dc7ba3528dd1d9b430ab628c892bd449c072d81c800242b2693400f726868d69626801de943e0689a007784c24f70aa011a94268b468062f31cdcc81db4c4a73, 0x7885d2af4330c97a15003bc24f77804dfa1526a940c39793f9e62a5492d542c1a2855a808b839e89041a597841221b4c8d10a801de130a9354a06093dcee34162a890a91cbd0cc32, 0x6b03c004f2bb4c720077849e0f775beddaf3793b102174788936154391d12345883c666955b584c55570d000ef090550e4744a04a6085f8d000ef093dc2aeb763ec58ed5521d0248, 0x38b4db27404001de8f4125473065241484378234e046e4bb4820566604000ef1a049e0f775beddaf3793b102174788936820a90d2a8723a24580f19aac72b05ba9010425734c4c68, 0x112702e003d9fc66475e8c8ca7106aa148c65e0780a6b4cb301210003a424113f83c00ef0a849eef075bb1f62c76a1d02f32385de4894aa091e2221a6c680f58af410bf300415665, 0x985424f723c70667841a84362c112f478715e3643c3a6287800ef0b83dee9b469317a6538af046d93aa71ae1306bf4f4981945c44007783d368d83c3df47b7e426230a894615610, 0xf088eedb5591e38dc3c20d42dd0d9a9f0c51e0e9a434003bc10137e85424f7783c9fcf37f92942ee0fa422e478008800ef0404dfa15093dc3c7743c5dfc4a482843e2c110780008, 0x5f0196239073547200778f510be2c01992b11b0e40047800dc00ef040d1620e0985424f73bb6d56b923b70587841b756e1b3517d6c264e88e201b0009850d113001de08098542406, 0x11a9c3600198f1a47469b68ca1b003bc2a345886c66803b85028007782068b10704dfa15093dde01b793f844f3153fc6cb61bc5d06901c07d36396a974b0cb0d801de124da1c9488, 0x1a34868007782026120a85056778e3dc5a330da35283c1a349b21818a9c36007782026120a8acef1c7b8b4e43a4ea9c4634003bc10130a848282b3b91d06898e3dc5a6a0da6e203e, 0x98509afd0a91c6e7841bfcd6db6e375561e19819621b003bc10130a849ee14158b4eedb23c71b8890daadba344dc40463e5385000ef0404c2a120a0acee4741b6db81b55b74d43c, 0x19df0f098000cfa070000cef8382000ef0905410137e8509a1b401de2efe1525906900fa6c3c22650e40c69070e16cd52e9619606003bc36800404c284d3307962060f001de08, 0x80122842d91890c10f0000c0e3f058061b0028d78310b000260803038f70884c2a1711890521b0c559988e623015164bf25208202c1729d78310a800281655942261400438cc14, 0x5914d884a0d8783ec0258c58ccc3607014ba13340803e6c840006f063303e00070188ec401805a0402ca783c0077849f4113080c021e361910a92240c8f2cf580a44e9e6b97018cd, 0x3883548bc6cb30303a04a1012006eb882800040181c7b84426144735c2d56660aacc20e97b8b17a3232b182000098200c0e3dc22130a858556711890521b0c559988e6b4184058f7, 0x74ba81eec160240008033bc1c7b8436db8106eaac66b14691cda534a824c4bf25054582e53af06209000181c7b19ac4c4473faf40a3260854000803038f708558cc78b3161fd7a32, 0x8001de0804bec349474ba8120077a35eee908ba0120f6eb7d561473390120077b6db80f003bc0d0210c0d3e200480010ef8436db81046b7556df0a391cc097bba01000778401294, 0x612d0ba1400399c818000181c0874ba9f61104bf0d6ab702c8cc100e8513e151d9e82a000327ce8276cb44c815000380ce9088f0e68c68120b48b6100c280077bddb6dc6f2cd6402, 0x252e9800a18b30300071b95ce15000380c0874ba9f6e808825f80f35854a0de70861700a5c8bc28854613c8e3c60a0d3e5d021d0369e0a000140b6606c0006073a422481da7c7814, 0x29ac830000303810e9753edd01104bf01e6b0a055c2de082ad642f0106118484580c36c05d12460c40a0000c0e74821d4fb04bf01ee80a055c2de590095666080bcd6470f20d881f, 0x43a5d4fb08825f8660ea14cacf27949641d000181c0933060280874ba9f6e808bf09032678759c6437a1016ac5d1485e92080edc2150e800be615907400060a021d2ea7d825f850, 0x1fa7c3a0041a588e1a3d860000604bf01e0874ba9f6e80a0603aab5c378146970ae42a2f0f008404e2b00d221400039d2ce0d99d22841d08000b4501759c671a82d081e000183014, 0x7e120923f53a7c5cb01903572200001828f7040691c2540a7c7e243d078000607051ee080d2384a817dbac5a0935861f8a159ab4924a2830c3a4f233183a000622d845f03b35860d, 0x321812000302012fc0a3ddf62d0d3ad1c250e8780a200c290a02e122acccda388357608000181c147b824d618043edd61d0208182c323860000607051ee080d2384a817dbac5a09, 0x5030b8d6138000c084c894002336090001e77a34460006a284400030213421003bc3c9b10000120e0c0f03c00049283a000c024801a000200c930c0001ac10a000120e238340008, 0x191948cc60180024fa0fb39ac671882d080b003bd368d093f1c6e16db71bcb2013e8228649a686647362640627179fc381b0b099ac630fa0c2c00093e88e333c2894c4a600c598ce, 0xf801f41f532e8601f003e85e263d9b48ec40f800cc013580824fa089b0c8854c3315ece2407c1453602e8922f14310f6d92282c00ef469accc9b01049f4d04814c16513080d9e84, 0x33f004000f004020077a6c2411008b4587f00801dee346b8536127e36db8de7d04564020b198d6030082c3e312312198af41b18f40a06071742600800221251b01081b0f928928c, 0x103d84222120104a070d82c1801088481e0b0003c46de07800040f0780004b30900046e1088003ce3060003cd405800341d103d84222120104aa1038b0021b0182800025c00c0023, 0x480004138884c000d4485400180f4681600058284222120104a070a8b1eea00b06c382f01ac43a030003812330e800305a0e0001aa60b00024b5078b822f7740302a000f0541800, 0x14103c0077c083600012ac2e00070c82800030782e0a0005148030180006e9023dc5803003bc047d0200014037b3dc16151604c0812048600600044503000118222c08000241d12, 0x3f01800ea763a0040c088080023010400400071201c000200c58f774030220f0b8783a14008719e0f00009641e003a408f7160100003052c016147b05c37060f07c3600074143e00, 0x2000464f0300006047b82c402c0986812810c064242102814001b0203c060205880261a0481830070e00c00088a81c000d5f8180003070101e027b82c402e0d01946150380c0006, 0x7d8100005033a80a00010105e07000140c02010000ae9030000617018000e030300c00071081c00057b01c000405814000405010000302015ec02108b00c170f074021c0d2c42c2f, 0x6040300802010001034040001c0816020000a04]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 480904 515820 autsM_0 autsA_1 autsB_10 specs_10 [] 9 9 511 63 239 45 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 515820 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_1 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,3,4,5,6]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 773920) = true := by decide
private def ptags_11 : List Nat := [0x5e671000566710005e4710005a4710, 0x5a4810005a2810005ea710005aa710, 0x5aa810005e681000566810005e4810, 0x5e4910005a4910005a2910005ea810, 0x5aa910005689100056691000526910, 0x5a2618005eb31000569310005ea910, 0x5e6618005e4618005a4618005e2618, 0x5a2818005ea618005aa61800568618, 0x526818005e4818005a4818005e2818, 0x5ea818005aa81800568818005e6818, 0x5e4918005a4918005e2918005a2918, 0x5ea918005aa91800568918005e6918, 0x5e2520005a2520005eb31800569318, 0x5e652000526520005e4520005a4520, 0x5e2720005a2720005ea520005aa520, 0x5aa720005e6720005e4720005a4720, 0x5a4920005e2920005a2920005ea720, 0x568920005e692000526920005e4920, 0x5eb32000569320005ea920005aa920, 0x5e4628005a4628005e2628005a2628, 0x568628005e66280056662800526628, 0x5a4828005e2828005a2828005aa628, 0x5aa828005e682800526828005e4828, 0x5a2730005eb32800569328005ea828, 0x526730005e4730005a4730005e2730, 0x5ea730005aa73000568730005e6730, 0x5eb33800569338005eb33000569330, 0x5eb34800569348005eb34000569340, 0xb9062010b1062010a90620108906201, 0x9c462010b9462010b14620108946201, 0xa9882010b4c62010ac462010a446201, 0xbd882010b4c82010b9882010b188201, 0xb4ca2010ac4a2010a44a20109c4a201, 0xb4cc2010ac4c20109c4c2010bd8a201, 0xa4a220109ca22010bd8c2010b50c201, 0xb4c83010ac883010bda82010aca2201, 0xa1ca301091ca3010bd883010b508301, 0xb4ca3010b9ca3010b1ca3010a9ca301, 0xa48e3010ac4e3010bd8a3010b50a301, 0x9ca23010bd8e3010bd0e3010ac8e301, 0x920c4010bda83010aca23010a4a2301, 0xb4cc4010ba0c4010b20c4010aa0c401, 0xac9040109c904010bd8c4010b50c401, 0xbda84010bd904010b5104010b4d0401, 0xaa4e50109a4e5010924e50108a4e501, 0xac8e5010ac4e5010ba4e5010b24e501, 0xa45250109c525010bd8e5010b4ce501, 0xb5125010b4d25010ac925010ac52501, 0xaca25010a4a250109ca25010bd92501, 0xa2506010925060108a506010bda8501, 0xac506010ba506010b2506010aa50601, 0x9c526010bd906010b4d06010ac90601, 0xb5126010b4d26010ac526010a452601, 0xaca26010a4a260109ca26010bd92601, 0xb2507010aa50701092507010bda8601, 0xac9070109c907010ac507010ba50701, 0xb4d27010ac927010bd907010b4d0701, 0xa4a270109ca27010bd927010b512701, 0xb4d28010ac928010bda87010aca2701, 0xa4a280109ca28010bd928010b512801, 0xa4a290109ca29010bda88010aca2801, 0xc000000040bda89010aca2901, 0x5c000000440000003400000024, 0xa400000094000000840000006c, 0xf4000000e4000000cc000000bc, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x204000001f4000001dc000001c4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x78400000774000005fc000005ec, 0x89c00000894000007a400000794, 0xab400000994000008b4000008a4, 0xaec00000adc00000ac400000abc, 0xcfc00000ce400000cd400000bb4, 0xdec00000de400000dd400000d0c, 0xf1c00000f0400000efc00000ef4, 0xf7c00000f6400000f5400000f3c, 0xfbc00000fac00000f9c00000f8c]
private def c_11_0 : List Nat := [0x26b08ea4f6382186092c9dc322a3f2d8788d001c5c4af1e30c00c261b10bcc2001c5168c8c0062e9626a3400e7743a4d68c0003d160e078001d3607001168c4685916007bc54e271, 0x58c6a328d00235441815a81860079bd1ea6f51000e24246a8452a082c1a0e7515a2e10c78488a14606182446773a0d11a000d0a540a10028142a218a800071211cc1e0e45a34c096, 0x5788db000388d078435b35c00717c3e5ac0038a89868b611d49f284b005b408622bc78436eb10005910a698800389ccec3327b0986006b35db06958800e28d514da360f619d89b17, 0xdb614e7e71008aeb673bad7c0d2aa1d7c0038a3562c307a88852345c9d88fa6b281ae920db614e7e71368ae01012d92c4f73bad7c0d2aa1d88000a0c0f4e7003bde0f136b880008, 0x1c51b2345ac5860f51109888c8c0062e967d35940be1a10d6c02318f8eecb11b88ac3f3709558902608c00ad708fc7e0038a3646c48c45df4d6502c516c3460052c4f07a888492, 0x12800e28d91ac446a19b86941381e31a4f2995359f6fc7ebf984205103d6cdd1b1644b0281c10066e2eab57a4c17a3c0600611646cac700e898bd41aacfe5b0900d6603004020225, 0xf0dcc4596280c005f2da55c23f2c800d86b750fc0123439c83c3e002b4fe0b128011ab111a864727630694129953089ea207a2c061022a390a253f8590e830f0e91e030011c70bb, 0x2c802468640b497a521f0011ab111a85440322068922f47894007146c8d16b111a864ec60d282532a614de71178cc6a3b1e904849e205103c0680582bc1225258f81a17562950322, 0x8d46c7cbd6908ca8d1448444a008b2f1041111800e28d91c9d6223508694537632801f3894ca9844f019107625692f47c1e47965723f6d810a03a2ea9c060042ae808040017cbcc5, 0x1a8a36c607becfafc223f5fcff129251e2f191ec7c8741949a06f11b44a823001a4d4d9290002c17470f8003218a8c640038c5a2f188cc6a36d25e895a0bb2909400718b45e3119, 0x492a8324c0013096b025800e3163a88c52423983d1603530218eda8bc6184eb2f050bc00389c958a52f2a878431b2d8bc00319403e972f0022c5c0620cb60038c5a2f188cc68ead6, 0x2902d10090021574022f000e2425108c660f3b0ad41369cce840d67d00c9c576795c007101c58eb1745c604642149cd4c0f0436802962dbacbc1425a0d50524393078431d2d84600, 0x514da6f3907a2cec2b5035a713a7d0ec405742ae98a1030b2db20937339c2510221008003890a6c8b118cd440f2ba166e7615a8270d67d0ed74610832c125e2200d58e0248fd92df, 0x712c5491a1046e391e8fc8644027327c5402001c47861011f8040001810faa60483c1c140622dd6080180046033ea981e0e5122c10e26d1580296149e85e277582400711180c8433, 0x7b399aa6f32b90160001b4d504b52825ece66a9bcd0db0480006a825a95a67023b6d60aa34119d4d43302400035ab70044d2b48dc48b04010007101ad5b8c28b1d62e5827a2e3119, 0x922c64d2504a801e00019c5b8b5021f4044d2b48e48b19349412a002000e67d0d02400035ab70080907010005b2b38a62084583800030494992a5059c094e458121cad4320240003, 0x10466341414a1cf84c8d90c823a5b03c00525412ce4232a1983a941480006a869b51524611800c04f5885001310381c007d3983e0b230c03c007307b08ea58103881e00389f49a56, 0x48a6530370880006872908d504b390750cd33e81116016d381586614a7106fa6b1e422f6081145874088000e8b008201805700ac00710203c1c074582002e246380ac05611d62e83, 0x60a698a196c8bc187c25aa1205116afc180064a94942f001c4067d0201d160146021c40f3ac5c41192646a364360b546c50520a400043e8ac0e8b0403d0e525408c96720e8444e32, 0x83b82106684c2e1b0f6baa8c21f4f064003248a65303716800e2033e8100e8b00a3010da7103c520c5041a0f0884c2e1b0f6baa8c24e60a5c5819001c4067d03a2c10e2078809834, 0x1c4fa0403a2c021949b08222b46021c40f292a0464b390745a2013c1a0eac84452131385c4a1b0f884443e0038844087d1581d160146021c40f14864a4a81192ce41d168804f06, 0x3022b191c9ce609500825019001c4086085232312b8ba2e1201841cc31068384400710183c087d03a2c10017136918110cb09261f0641a0f0884c2e1b0f6baa8c24e60a5c580c, 0x712301ed6103e9f6c241bf0b2fd4c3f8649da23fe861fa04fe7d3d9e4ee7221218d9821f00010181191864568733ac4c48b04388400f6b3e906594c0c93a921086d4e2100506841f, 0x20214c6708a605a590ead05cf660344863758030000407830232358a2cc419158210e677007d407a0d0c92098169644c1d5a3205c08001c4060406046461915a1cceb13122c10da, 0xc10a608ac434b04911858f60b800060f0429822b15006a46750218918903c12c2ea5053b024d26ba48fc1b0900010a608ac5401a0218a46873d19c184f2aae01e00019c46490, 0x64a943e243ca8c262c7b0480003043b55c480f800dc6d79074000304298081158a80120f029889eb82aac896a50cbb0dc6d7906c00710429823233aa8008b1312302e3c1a11d6c19, 0x37bd82c00090214c1158a80340c050280003078214c1158a80352319240f04b0b294f226053b5d81b050015aae2306c0003020214c1158a80120f02868c52327ac970550906d5a1d, 0xa305dc5d0780006080b36c3aad0229822b13138e472704ca118d67d3edf8fd7f30828ff0b91c6cc10500006040429822b131280120f0284814952cafc2cdb7187432ad048000670, 0x53045626246025acfa61052465940828ce87028f814000181010a608ac4c48c04b59f4c20a1657e1691a2db6e30eab4149d0791c20af3a0a014000181010a608ac4c48c04b59f4c2, 0x5f84000085304412d67d48c1483022c4c48c61050ce051f1fd084b528741e10238e024050000d82120001010a63384412d67d48c1483028f8fe4b52abd000d0800006ec078000808, 0x1ad5b8b16613cacc20280008085304646b13123012d67d308280a418156816078403a0c5287cb4174104c080001b002e00050152a040429822b13123012d67d308280c0f0300003, 0x1ad4320001b4c280001b28220002014108c04cacc51745ac41401851d8181807c1a0e05001c6100f001c6120c001c4660a001c63009001c476080000d6adc02935845827b340a00, 0x73354de657205400037204c000402844200a61458ea58103882000023242c050a0454a19080208059464adbcb74aa2c40018341c1e0c8521c7c78189e426170d144200001b503400, 0x9601422520a059b64056089402096cc25c0703800e32f0380008050884016193b0200e8c458040a00023242c050a29414398b45d06090402c2615178fce8951802c0003293242af6, 0x201c15168b8241002029482816610d41658560e57a7571080209f1505400037304000036e02c000402864108c95a2c02760399cc41e58a6c3007000103208464ad16013b0262e3d, 0x3a22838020001408190502c1c022e458eac22c38840831f1ec64951f84c2c250827c5407000100a070530a2d171a824100b01160a4ac0a0e42c836d8542e683f0180a00388f02e00, 0x8040006460400008458380006044b016000381a6a090001c1117038000d2b040000c090380004040401800040282c325c0503985163ac5c045841825c43e10220f6324a81c2e06, 0x7d04c000e050144e1100008220e0002c20023100800095882c000603822140c078260d0704800120b040281d2d0c4cc23321002400719a0380001021d81400038101404000380410, 0x100e0c0200008070781000040404e0e040004c11060200008020a85824032980c00036a80c0014008110816000500202440540011008f8280008820267a0880026d6098001207, 0x3c01000010802cc603000042c152980800020080c22054529c1a010000c080601800e2430300008068781000067101800060702844060004d40060001012068701000040481a1804, 0x806014b8040001020543801000501013]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 480904 773920 autsM_0 autsA_1 autsB_11 specs_11 [] 9 9 511 63 197 46 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 773920 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_1 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6],[0,4,2,3,1,5,6]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 1815712) = true := by decide
private def ptags_12 : List Nat := [0x526710005e471000564710005e2710, 0x5ea710005a8710005e6710005a6710, 0x526810005e481000564810005e2810, 0x5ea810005a8810005e6810005a6810, 0x526910005e491000564910005e2910, 0x5ed110005ea910005a8910005e6910, 0x5a2618005ed310005a9310005eb210, 0x526618005e461800564618005e2618, 0x5ea618005a8618005e6618005a6618, 0x5e4818005e2818005a2818005ec618, 0x5e2918005a2918005ea818005e6818, 0x5a691800526918005e491800564918, 0x5eb218005ed118005a8918005e6918, 0x5e2520005a2520005ed318005a9318, 0x5a652000526520005e452000564520, 0x5a2720005ea520005a8520005e6520, 0x5a2920005e6720005e4720005e2720, 0x5a6920005e492000564920005e2920, 0x5ed120005ea920005a8920005e6920, 0x5e2628005a2628005a9320005eb220, 0x5a662800526628005e462800564628, 0x564828005e2828005a2828005a8628, 0x5ea828005e6828005a6828005e4828, 0x5a9328005eb228005ed128005ec828, 0x564730005e2730005a2730005ed328, 0x5a8730005e6730005a6730005e4730, 0x5a9330005eb230005ed130005ea730, 0x5a9338005eb238005ed138005ed330, 0x5a9340005eb240005ed140005ed338, 0x5a9348005eb248005ed148005ed340, 0xa9062010990620108906201005ed348, 0x9146201089462010b9062010b106201, 0xac4620109c462010b9462010b146201, 0x9988201091882010b5462010b486201, 0xb4882010b9882010b1882010a988201, 0x9c4a2010944a2010b5482010bd08201, 0xb54a2010bd0a2010b48a2010ac4a201, 0x9c8c2010ac4c20109c4c2010944c201, 0x9ca22010b54c2010bd0c2010b48c201, 0xb4883010ad222010ace22010a4a2201, 0x99ca301091ca3010b5483010bd08301, 0xb48a3010b9ca3010b1ca3010a9ca301, 0xbd0e3010acce3010b48e3010bd0a301, 0xace23010a4a230109ca23010b54e301, 0xba0c4010b20c40109a0c4010ad22301, 0xb5504010bd104010b4904010bd0c401, 0xba4e5010b24e50109a4e5010924e501, 0xbd0e5010acce5010b48e50109c8e501, 0xbd125010b492501094525010b54e501, 0xace25010a4a250109ca25010b552501, 0xb25060109a50601092506010ad22501, 0xacd06010b49060109c906010ba50601, 0xb4926010ac526010a45260109452601, 0xa4a260109ca26010b5526010bd12601, 0xaa5070109a507010ad226010ace2601, 0xb49070109c907010ba507010b250701, 0x9c927010b5507010bd107010acd0701, 0xa4a270109ca27010bd127010acd2701, 0xb55280109c928010ad227010ace2701, 0xad228010ace28010a4a280109ca2801, 0xad229010ace29010a4a290109ca2901, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x114000000c4000000b40000009c, 0x1640000014c0000013c00000124, 0x564000005540000033400000174, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x68400000674000005e4000005dc, 0x774000006c4000006bc0000069c, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0xbb4000009ac000009a400000994, 0xcdc00000cd400000bcc00000bc4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xe64]
private def c_12_0 : List Nat := [0x42a66733a0e26400d76c1b27400572bc6b39002713a1a9c002090b944b5ee27163366e003d3d83af87b801ecf77b002146a369adb336001a8dad78500132180da71ea007ac28f47a, 0x4c16678006bcedea982786d2498001ea168f3fc5a22d76c45276006331ca7140046e4f0c8bc9a310e8cc3e351488c4e220085ca070575a4e800a75e4de709c4c8382a28173add600, 0x4c838bc3a2e8502ad54c8026ccb6d9b0cc045a974ecd5251f67a325617400791a4f400331b2c0f2003b1e5e2f33b9d800bb6e974ba002f248bc002f1858c5e001e9eb369d2701cce, 0x9cd9793a4f039da579da44be99001d4e4ed3a800f4990cb78ec136a4d9684596bc5e49e4f8516a003d21deb364cb35684722cb5e2f24e2742899001e9eb3643bae753c9c2713a6c, 0x74b9cdf0a001e86f0a59a28ad3c9c3b9e00077029e0ef3a3b800ed771d1dc004f27c353c0013e146d35b6614006bb64d6eb0002c1cdf6a001cf25032796a003d26432b5059d594cf, 0x16800f5368e3e1d6f07b19e146e532ee729535a5c333845111a6d116ac1623516801c8f23c344007a7599e39364a8667c9742228d244688b5caf43c25400190dcf800180da783600, 0x4a800f499018656a01371053c066a2d26c631686e3a7f9da44d31e7b1120695550999ee32c1a4010080c092a007c3e9f91c9549e4d297f3fc88000da6c36001698e4ae75a818329c, 0x37105680e4ab6dbe080a055aa6c592c53042004d9aa59621557694240e51cb1004940201004e03018004d8de03439096895210012b2500a5401364e2740c0e70b6ce6140ab39aa6c, 0x6ab11c26c2a821a09428a000080492557a8f2f228fa60279527aa97c3646a980f2c0a8003d3d930003d2490e374a8018cc73021c007a209a4007a4c9a50ef59b10830014e2740d0a, 0x381c6582c0000c69212f4a2630dad0100e60b1c00e16f96182006bb64a2bd0026562b55a800f4375a80190c9302c4009460821320021004309c031513b365a039b6df0a054e659, 0x270400010102d54abf451f454603088d522000108be516206caa200000538064e860d26e21151008a5a97ca2c70d821820e062d16e6316c75b47f8f1604c81428f8b41f522a44008, 0x3480484184e2740c0832ad01cdb0a055aa1049254bc8a621541000371a4840832ad0de014e0181ce1399d5badb0aa7428d50806040814c8c0be5155a91881b448a8a6231cac942b6, 0x494110c0da5c390982c18201110000f50708800f50808000f4813e8dc12003d434100000ca25a0908b780c000082214064f27032010000484690400c329e0335169363586c1000, 0x98797cde731f07c0e0a0fd145d0f000f4401f001f0f97d8ddfab42b8e4007a1c0dc00849c8786000408250e91288b4013e0c90a4a084f27e1809100b4c8e7740104000753a4082d, 0x1a800fe91200722caa2f9394e54000d0f28627000f51120000329f4f0827c01211ac5a300f260660453b5072de4884ca2b90f000846b0ca7d3c209f004609819a9c729128ae54687, 0x1800f45401a9c713a5a278b857073bc060001ae426cd059d5c06e2a80c00e7741c0aa003d1f904382a000413e0c8043c1b4b988a81e00150124f1aa517c4e2fa9ca8000e2b95e35, 0x8f29df026489450e131c0f91cb61fad0b8dc23309862b01801bae33b171bc380002d9a7609b0c260001c30fe91200d62d0f2fc414ebc1600c007a870d401360493c6a942700d4e5f, 0x1e88a17001d885363586dac1705800413e0c804841e01a2836131f1ac5a645a02c60333aa614e381ca44060045ad0160b001e8981300078413e0c804853601c752e2d320c06698, 0x4e02c1c9d00b7599361036c28156ab98d0150006c0c034e02c1c9d008103ccb0a055cc200037598660f0000c034e02c1c723abbce61b00018069c0c005bc1505ad02617463c48e0b, 0x65a28900100018061800854ecbc2f17c169c07165da5758a04fe2764b20d823590f476a1100000c030c0042a765e178be0b4e038b2ed2bac5027f13a7428326dab0081b0006c0c03, 0x3fb219253590f516eb0e82c00012a208fc062fb21923d29ac80c00009f90454634507ab203000030b9b9500600210040c030c270160e0a9d9785e2917cb2ed2bb21921b6a94c40b2, 0x7480804000ac12381d0a8002a9e4f890349b0a8010c9e4f8682a00572c0680e000040c0b1ba2ca0f7758895cb01a02c0001034dcfe330597e76876345150b20f8f5160b000040d37, 0x9b86116130d9b114b39c4f1dc5639334ec175d88062493d8680a935214c0a0078bccee20002c996495e1a4870a0d80016069bcd9eef0070d84409530559738010c57818001b8e255, 0x9848431229948c462d9a0b00076924d4d6776b0b40138428ac001f8040607020f8006737099a4fab35e4e278ee0bcba60189908e6935238b94026001ea6623001ea6218000041606, 0xda2c3aeb0280002069b814fe334c430100b364504c8b0e8882a440f8ac58bc3719d4caa6da90de65303855ac405090f0ca6b04848003f22c4824004dcfe1d8ec7a3f0c040b25d20, 0x40a069b46c16543f4322e7f09822308a5998c37389e3b8e4de8d05c16003d46436000281a6c1d3f839e0501b08902a60ab2e700218af016006c368d606000040d3705814fe24, 0xe4763d0c041a5bc7202b5436824d2054c1a0b01d20960f2b07adb179ec2c000080ca90c040d61e693f86c27100bb78481c31298380001a2967389e3b8e42400005045443ac4be1b, 0x4e45665161197e68c59a84824003d44c3c000080ca87f05a2c391d8f43010690981534de6a890e4161085196db0207958320b00002030e208a8904b0f4427b1080002032a1fc168b, 0x510a9deb839058013d0a05000331b2b8280001804240b4584c0a9a0b8809231071ec661a3e814000101814169a45951041b861fc1035878723b1e0b1d82f2e10449a5300a078309e, 0x70499ade780094c160005c6220090000a291383816000080c168b098480acd0a1f6713c0b1354028051d40a000ca2c6879511356c2805334ec4b76028000101848280b02b351613, 0x5c0a82c199605c14000280c28133ecf2700b0b0483217970825e49981ec300d992cc47369a02a6aa02384800030b335bcf734c3010190005824cd11075d6120000c28133ecf2707f, 0x59830787b0200163373f8757a6d0216966cc3b1298816004dd20040200044a4338118004001ea190d26104fabc60068ec0748374b4120000c28133ece2781295bb96736052809aa2, 0x7a0ddc36392980e027101c0009450940c00018040a0a45cd828987b87618447581811141107c562c6f1b8cea65218408600200126829b9fd6212458742d1d5ec78446d0209cb4b7, 0x583a521d95008000302804148b9b0502a043fc160c0e04bc022229c29820eb01424a0bc1f0c56606069d11a934438876705d0080137783dc0c1a03a0d6622352580c009b86a7938, 0x1004380a000140217048000a096f0140008009a4120001004fc010001c100800010070c038000e060296c0a00020198cc82f81c000200a080c0001004a804000040a030522c0429, 0x602264080002c141805800140c8f028000a01c7414000583011300580008033f830000901cb81600038241515038000e080f01c00090501e24070001c08038781c0008038d40e00, 0x4010040c3a00800040501a3004000100e7003000042605000080604478100007040180a0204c5a6a5f3bb140400029d812000106c04000400c133404000100a11820000b]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 946323 1815712 autsM_0 autsA_0 autsB_12 specs_12 [] 9 9 511 63 215 41 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1815712 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_0 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,5,4,6]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 497312) = true := by decide
private def ptags_13 : List Nat := [0x5a6710005e471000564710005e2710, 0x5e2810005e871000568710005e6710, 0x5e6810005a6810005e481000564810, 0x5e491000564910005e881000568810, 0x568910005e6910005a691000526910, 0x5e2618005a2618005e9310005e8910, 0x5e661800526618005e461800564618, 0x5e2818005a2818005e861800568618, 0x5e8818005a681800526818005e4818, 0x5e491800564918005e2918005a2918, 0x568918005e6918005a691800526918, 0x5e2520005a2520005e9318005e8918, 0x5e852000568520005e452000564520, 0x5a2920005e4720005e2720005a2720, 0x5e8920005e492000564920005e2920, 0x564628005e2628005a2628005e9320, 0x5e2828005a2828005e8628005e4628, 0x5a2730005e9328005e482800564828, 0x5e6730005e473000564730005e2730, 0x5e9338005e9330005e873000568730, 0x910620108906201005e9348005e9340, 0x89462010b9062010b1062010a906201, 0xa44620109c46201094462010b946201, 0xb9882010b1882010a1882010ac46201, 0xac4a2010a44a20109c4a2010944a201, 0xac4c2010a44c20109c4c2010bd8a201, 0x9c883010ace22010a4a220109ca2201, 0xb9ca3010b1ca3010bd883010b488301, 0x9c8e3010a44e30109c4e30109c8a301, 0xa4a230109ca23010bd8e3010b48e301, 0x920c4010bdaa3010b5243010ace2301, 0xb4904010bd8c4010ba0c4010b20c401, 0xbdaa4010b5244010bd904010bd50401, 0xbd8e50109c8e5010ba4e5010b24e501, 0x9ca25010b4925010ac525010a452501, 0x92506010b5245010ace25010a4a2501, 0x9c526010ba506010a25060109a50601, 0xb4926010a49260109c926010a452601, 0xa4a260109ca26010bd926010bd52601, 0x92507010bdaa6010b5246010ace2601, 0xba507010b2507010a25070109a50701, 0xbd507010b4907010a49070109c90701, 0x9ca27010bd927010a4927010bd90701, 0xbdaa7010b5247010ace27010a4a2701, 0xbd528010b4928010a49280109c92801, 0xb5248010a4a280109ca28010bd92801, 0xb5249010a4a290109ca29010bdaa801, 0x240000000c000000040bdaa901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xcc000000bc000000a400000094, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1d4000001c4000001ac000001a4, 0x33400000204000001f4000001dc, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x78400000774000005fc000005ec, 0x7e4000007cc000007ac00000794, 0x8340000082c0000080c000007f4, 0x8bc000008ac0000089c00000894, 0x91c00000904000008f4000008dc, 0xabc00000ab4000009940000092c, 0xd0c00000cfc00000ce400000cd4, 0xf0400000efc00000ef400000dd4, 0xf3400000f1c00000f1400000f0c, 0xf5400000f4c00000f4400000f3c, 0xf8c00000f7c00000f7400000f64, 0xfbc00000fac00000fa400000f9c, 0xfd400000fcc]
private def c_13_0 : List Nat := [0x5548c28140005414b4918000403542a0000603aa24400359a41e09050416921001a4d41690001c0572c8c23e00601dc349b4e13d800017070f09b0d30000e05fb017e005f380a6e0, 0x793d68670681d4caa000a5df20018580a672e2949e4e4ea983a223c97400ef9030028672e13d3a660e974f27b148a4000a04ae44691148a826bc5e83c52000b1acd3210482a44a8, 0x60afc431f3848006070d8300aa52d001de5c33998b61b0d8001c075301c005810968ee788f8b842002c084145a2d000431f0a028d421003057eef3f3023e709000c52a008174d666, 0x2e13c3a9d0e80182bf7788488b65b944b40060afddeaa109698060902981c162d8b8f0b24300c0e0e000a02ab259001df2010970362e12030eea6430a05ab253000060552a9800ef, 0x43834004f2126d1e4109800fc1d14b01de9d0699c364f2ea45481306801df200b1accc0d542814a10262901a0090088b8163583572a89108d5e6e1aa7400e01a8d400ef3c96c2c67, 0x3580182bf0684c2c1b38218ba285d2eca40d001dcf02e2e801c0301b0e50c1b003806c16003806013003057eef07168fcc08fc80520d5c2dc86134e19d24410b0551e665211c064c, 0x3f180fe219012124035781ca05c528b8185b038001a481f2212400678fcfc21222d96e51488005e351c2150a00700e07000700bc5e0067c29b30d47801c0d343801c0d23b801c10f, 0x35220724a1816070017450cf05af1247f2f99456122d82c001a4b25c9e650017450cf068b4a45c0a98034904b084384f4116d3c0b1f02c00654402c90044c284240b0003522cf, 0x20370985020000d5fb0988c63f180400885214fe6e0b820000d0c02c560006b3da0d13ba1daad74786d0a9103c7c167037480fc7f0188490a7579414a0c1196c2400248fce00b, 0xfad414b3400e92c001c094dc6b00384c2ec30801c0e932801c07e498e4be0004385c4127296cb10a7342e230c3596c01128a16c00e072048000d89c40d6125fb0988c6860ac1008, 0xb180152050801c0394f000bee12c080c06b900293aa05980c3e76370d53a007098240582f880d6104c2697a17139ed3a002b9ae40974c000ae961aaad46030f9d52e005e95cdc84, 0x5b2dca25100385c41272b9ccaea3097cb0204e8593c7050a60647c4d094f6760c9213e7b0026956484d000b0980b1c1488c191194a351c2ad3000401b43ea5002311a47460008c86, 0x2c3e5f4204f180d7200504140bc019482a703398d3a9d004808e42311f8180a58a7400164d1c1189a003842c9e3826064c94d000bee171049cae732ba8c27b28a853c6090028f600, 0x471788a33408cc00e12c2fcbe7b7cb0df4c51031d909a30156400a2a801c2583dbe5f4bf61b158ec82f8813a9864980d7205ea5806a00789caa00138e8aa270025956354b000bee1, 0x230827b0026d384f2f000105b2ab84b0490c0e4e08c20a40f8323595e401052258a23900021c2582d95430493823066461c801c0e272395cce774ba8c249521c072570a18c8e42, 0x2001def92c3e81859384802c03359d12e0508199404c051f80a0077be4b0fa388f4af2035a5c20bc0a948ce6323908c47e06029620c000593c32360f506381aaac7a0038a348e71, 0x3595e407001a8020bd4b83d922702800105b2a8e4bce12c3e5f41a020140800100985c7a0f8956a05003bdf2587d01440262fa90081f12ad40800779e83c9c259d0ea4c1a998ac04, 0x8bbe9f218249c118332302000e08a8140008709617e5b2a8e5f2c37d3158ec82f1ec08702ca680a4b900501467272bc6a6e4107c08000416caa392f1edc2587cbe97ec362b1d909a, 0x2f1ece05925c81db1b774714a35539d43e250046974bb349a8221100381e41500381e20c00384b00402c60ab177d3e4921838230f60828a40f8a41915e401004001c2582a8100b18, 0x809c1e64341001e004ca28802700384100402962150b8bc6422e209395cce832bacc2702cc8006ed8dbba38a51aa9cea1f13001c20802014b10a85c5e321171049cae674195d661, 0x658d598a96687d9c751300010e12c42a16e209395ccf006055e6f47abd9eebf61b158ec8020162f1908ba0caeb308944c0f2b858647c64b294acb1ab30eccd0fb394e250038640f8, 0x939410e62f068b10a858817ec362b1d90e832bacc2ca52b2c6acc54b343ece3a89c00e12c022150b12881c41272b997ec362b1d900402c5e321174195d6613f24c2c3b141f194a5, 0x2f0684e16258cc6a84528c44a00539d43e3300099c2e20939410e62f1ec4a1a2c42a1620020162f1908ba0caeb30a184e3b18a106aa90f9e83c2d4a89c00311d228620012899c2e2, 0x2786800750f9d1461c15250280070c80280f1399d5e4e07800060a082904e0070962150b420c592543687d04200515c4c007082008052c42a17178c845c41272b99d065759844a26, 0x1d951f002251a00400549d43e140009410e12c42a16e209395ccf006055e6f47abd9eebf61b158ec8020162f1908ba0caeb308584c350795cc05e25abca0140d03c00602b869369c, 0x8c8558e6108bcd90f47abd9ee25078086a260a1c10c20140eca86d0fae48a093200800461929106341e22428008542c04763807c8ca901001610a8588148a91407c287a16a543c7e, 0x384c12865d2eca409000082609430a0ba6d8587c1200700c06c3b430240002039fc5607000081a481f248de134885c100002015c2e22c0497ee504429cce885bc186658b8318aeb, 0x10340e490b180fc019002806515045a2f188cc6e391d19c786aa500800040d038bc6a8544426143f09a44fd0b2201c0008010340e0b381fc26070002004070486c0e0084c28047d, 0x3b828300b00011a0d10500008099000c060000ab15a5004800020804002050e5f14c10000081206070000803080280004047100800018101000010100800e0718080004008040005, 0x61806f1f60afcba0a399dc5c873cb59b08f2fa7842243e288322c4c8300001028080e040600e3ed406a1cee0a82418bf051003c00e083834000201c7c120b2f12c180000809a887, 0x38100cd40682d0e77054120c5f828800c0000820040360afc14c03ba1dacd84797cb40e432780c0001004080901c7c1ec1062fca0ae390b8b806341289a9c018000401040101203, 0x78143a1100018051f078001a0b3f038000504808b40d000317e0c0001404c1060000a047c81c00050581c1202020347e913f41089068281400090104c16000300ce009000040a02, 0x3c3f602fe803fc08005b2dc440a00004100c47820000a00815b0010002802056b028000a0121c140005008ee0a00030140a000380a5e0a0001e049004c000c0703c0a2909000180e, 0x183c2610018001a035200c000102b7c02000a0241c4102800021302b7802000084c0add0080002136e014000104011b6010001002086d00400070881408120604c2808013ec14fc, 0x4010280d1601000041038008000202178080001090440a030301016020380400803710c468b588a80e00]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 480904 497312 autsM_0 autsA_1 autsB_13 specs_13 [] 9 9 511 63 195 49 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 497312 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_1 hmB_13 chk_13
private def autsB_14 : List (List Nat) := [[0,1,2,3,4,5,6],[0,4,2,3,1,5,6]]
private def specs_14 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_14 : autsB_14.all (isAutWord 7 1815712) = true := by decide
private def ptags_14 : List Nat := [0x526710005e471000564710005e2710, 0x5ea710005a8710005e6710005a6710, 0x526810005e481000564810005a2810, 0x564910005a8810005e6810005a6810, 0x5e6910005a691000526910005e4910, 0x5ed310005a9310005eb210005ea910, 0x5e461800564618005e2618005a2618, 0x5a8618005e6618005a661800526618, 0x5e4818005e2818005a2818005ea618, 0x5e4918005e2918005a291800526818, 0x5ea918005a8918005e6918005a6918, 0x5a2520005ed318005eb218005ed118, 0x526520005e452000564520005e2520, 0x5ea520005a8520005e6520005a6520, 0x526720005e4720005e2720005a2720, 0x5e2920005a2920005ea720005e6720, 0x5ea920005a8920005a6920005e4920, 0x5e2628005a2628005eb220005ed120, 0x5e662800526628005e462800564628, 0x5a6828005e4828005e2828005ea628, 0x5eb228005ed128005a8828005e6828, 0x5e2730005a2730005ed328005a9328, 0x5a673000526730005e473000564730, 0x5eb230005ed130005ea730005e6730, 0x5eb238005ed138005ed330005a9330, 0x5a9340005eb240005ed140005ed338, 0x5a9348005eb248005ed148005ed340, 0xb1062010990620108906201005ed348, 0xb14620109946201089462010b906201, 0xac4620109c46201094462010b946201, 0xb188201099882010bd0620109c86201, 0xa44a20109c4a2010bd082010b988201, 0xb54a2010bd0a2010b48a2010ac4a201, 0xb48c2010ac4c2010a44c2010944c201, 0xa4a220109ca22010b54c2010bd0c201, 0xb48830109c883010ad222010ace2201, 0x89ca3010b5483010bd083010acc8301, 0xb9ca3010b1ca3010a9ca301099ca301, 0xbd0a3010acca3010b48a30109c8a301, 0xb48e30109c8e3010ac4e3010944e301, 0xace230109ca23010bd0e3010acce301, 0xb20c4010aa0c4010a20c40109a0c401, 0xb54c4010bd0c4010b48c4010ba0c401, 0xb24e50109a4e50108a4e5010bd10401, 0xb54e5010bd0e5010b48e5010ba4e501, 0xbd125010ac525010a45250109452501, 0xad225010ace25010a4a250109ca2501, 0xba506010b25060109a5060109250601, 0xac526010a45260109c526010b490601, 0xb5526010bd126010acd26010b492601, 0xad226010ace26010a4a260109ca2601, 0xba507010b25070109a5070108a50701, 0x9ca27010b55270109c927010bd10701, 0x9ca28010bd1280109c928010ace2701, 0x9ca29010ad228010ace28010a4a2801, 0x40ad229010ace29010a4a2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1c4000001ac000001a40000019c, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x6bc0000069c0000068400000674, 0x89c0000089400000774000006c4, 0x8ec000008dc000008c4000008a4, 0xaa400000994000009140000090c, 0xadc00000ac400000abc00000ab4, 0xcdc00000cd400000bb400000aec, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xef400000e7c00000e6c00000e64, 0xefc]
private def c_14_0 : List Nat := [0x351b5b8de359a8009b1b130fa9b001a4e27d0f9cd2a054da6c00e02a2ed36531725d462d4d8017299298b92ea416b80006e188cd7269000262c0900198d2d86d19ccc00703e8dc6e, 0x588f0d4d1581481e00371f1367554024fa1f7003c2ea63bb85c41a16b8d74bc192b1262107800963453298007e418d1c000541995446561b5a0c02f0f43e2150978006a20b14da00, 0x332a80e6d680ec743d6a01c006e07b25507c04998e27d0d1c9daee243bde0f12c2c4d4c51428c54be342b5a23c57b80a0075801c00a8331f1549b3a979520f0f9cd2a172e814fc83, 0x47034ba05681a98a6b1434d460216a800400541f01207551981e3c3e9c43e6f0ba39180d67254264c62a0c204b64328421a52034006e36b41803b1d175a83c00294f60d07800dca8, 0x18121e0b1789a872b0028003e0535341626626304484f4c814006e0fb157e66681ac50c851b85c41a13b29c6b72dab89ab3688e4a4b002801547c541981207078f0e27d0f9bc2e8c, 0x370140e5864b283e9525c190a39108b90ea370b885ae34baf17435478c94e0a5e84190c41f83400d46a9900e0037014bac90d161d8ed773c528ef78014006e02b2434ec76bb8e4ef, 0x58014006e64c1a0e850fc392a4c589a98a2851b85c50813b8e130d85432160f001b80a071c96192ca8341c3e952583548a170b885b083238d2e9f5e395ceba1aba522ea193ac1a00, 0x8064624758a5c80578cc4a2224001b9d8ed771c9de3123bc162f13515d601000325946107800be6264834006e01114e27d02808006e028341e1a763b5dc72778c090f058bc4d439, 0x8115e06978210162565dae4a810001b8263a32bc5fb0f7e11de09777865daee09800dc131d01c260037114201938091f6fc80c15fb022bc0d2f042034162662b33d5e7f0984c006e, 0x6e1ac6400374188a021d3f5f831719d426240da913c2f1f24c5e00370e88aa34e8bc769012000dce17104c00cc659841e0001034fa0f08008001308040006e0809032fb7e4060afd, 0x5101078005dae4a83d001b9c2e2718f05a752b2ed72541e000dc45010ec8c931e1d5622e3510058a06234cb23c00158d23c00241d63b001b80472189d56240190a946a40d8d400de, 0xf078006e1b0f880322393c246f3d8783c003d224404f0037dba6b23801a05152970c21e672258e6f090f8006e08385c4e31e25d602d35098ead01e8d8a2a53087912c3379b056ce, 0x71079c6fd7e078006e0803e0d0722809c2e28438dcae774ba83c75588b4803b2310526b5161256e1e001b8781070b89c60f228087a560f0ec8c3349a68361e001b820e17138c7a2d, 0xe1801f0683b2c3ea38404c46e37e3f420d02d1753e10001b9466a13b223432239ae391d8f47e41213ca302410000081e7d3017cc4cb078000410078bcc01e07800dc1007c186ae1, 0x641102e003703c14453e2a0128c4585c20003703c04713e98038100d3b1da72519d9dc480fbe5def078bc8b0f4589a854bf642f8642c341e03cd96d82814007bbe03c00371c4047d, 0x5402420fd7e0c4eb113344834406005c006e0803c14453e2a01266010e9a0408d4902e359287845209090644909186c5059499d52c3808000dd1c92c763f1e0f000dc6a051141eac, 0x83f5f8177184ddaee77bc1e6f5011019af601000dc17078288a7c5402420fd7e38c26313a99804d0600903802001b81e0a229f15009083f5f8f1783bc2eed7705c006e0503c8a7c, 0x37009d8090a0c88011052a4160e6b028000276024281105058f00f4c0b8582151b183e0a00009d8090c1c8905343a109a0f00008060669028000245a342c09001b81e0a229f15009, 0x6a160c6cc65ac0204b4aabc521100271702b08000046e76024301419100140b54840140008034200006988be6065834000235220c0c845054200001050d466072fd9ece5f1701600, 0x48281ec007361b46708800dc02053b0121839034f8303a0442c7807a2962601080c0cd42c18d92ca580409695578a41e0037009d8090c1c81a7c181d0147644208c01c25260b406, 0x4ab1d70a517108687c49080140001055d8090503d800e390449cb103338521651a905c1600009d8090503d800e588400cce149b12ac7258580002373b01218391c0e8300a80004ec, 0x301cc66a0a33d60af671402600010062001002c5301108800040a13c6464090a044000a0983c00ec05028006e011c812180503d8066070449cb10301d9c151d18d9e293605946a4, 0x13466351b318240c294a9542ce36580d92b224ad102080180014028cc6a366304860c8035a2090a490180014021346412188d46cd4580cb00f80e212942c0067ac0a015000080209, 0x1b8046a5880412060c020e074228fc204236295700e1b955ae924a894100001004120603af81cc02c3082000051b8046a5889821198d02636061d00d9cc2071615208000281e02, 0x301cc63a0c2bd9c0e54834b07c718540a0825ae10043062b4180065330c00800008dc0a352c402090c0180e08169c0e83f1849020fc929b1fc235c3fd8055800340abb5cb2c9205, 0x884c02090301cc615601999e6c5c31c9615000081e0c0884c02090301cb0e30412d7080090540011028400a00011b802090301c746367999525865b24c010001b8040f0884c0209, 0x8243006038e8260c028552a08360a570703a0dc603f7e491fd257fc01861d4907c46c002800dc02088041206028552a07318e830cf58199520d2c07cf8080ea49383704000040c, 0x373f4220006045f811000580a560b80018051e8580013010602a00088242600063ec2200079b80ae31882090a9060001e0537029c6e42739a2d178aba2311488c4c1000011b81411, 0x2000046e05014d401048600c07600399c6c63984f83f924949c3d5b12c02000103c0a01048180e582638c7a07000542e740b80026020b844dc153505160321c900f8a90684c0011, 0x14d401680207a4c02004000535005a05102139b0da33810000537008146a00b40a2567dbf012fd7f061fe7413400084b0301000055e2e8a806000285a09352198e6c15b394404, 0x301a003018002e0a0080822580800d8426018001806010001801008000a0a011b802fb7e0f40c097e930ac4b0c2c0e839319f0325c43011a0a90a100640100014165163b382404, 0x680c00030205c4004000080801490100001028586c010005c142d0200002020b0d004000a8100c013e2fc84030000c02a50080006015f018000302858a2030000ccc040004c0603, 0x200c0202558040003]
private def chunks_14 : List Nat := c_14_0
private theorem chk_14 : checkSymLeaf 480904 1815712 autsM_0 autsA_1 autsB_14 specs_14 [] 9 9 511 63 152 38 ptags_14 chunks_14 = true := by decide +kernel
private theorem solve_14 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1815712 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_14 hmM_0 hmA_1 hmB_14 chk_14
private def autsB_15 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_15 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_15 : autsB_15.all (isAutWord 7 518944) = true := by decide
private def ptags_15 : List Nat := [0x56671000526710005e4710005a4710, 0x5aa710005e8710005a8710005e6710, 0x526810005e4810005a4810005e2810, 0x5e8810005a8810005e681000566810, 0x56691000526910005e4910005a4910, 0x5aa910005e8910005a8910005e6910, 0x5e2618005ab410005e931000569310, 0x5e661800566618005e4618005a4618, 0x5e2818005aa618005e8618005a8618, 0x5a8818005e6818005e4818005a4818, 0x5e4918005a4918005e2918005e8818, 0x5a8918005e69180056691800526918, 0x5e931800569318005aa918005e8918, 0x5e4520005a4520005e2520005ab418, 0x5a8520005e65200056652000526520, 0x526720005e2720005aa520005e8520, 0x526920005e4920005e2920005a8720, 0x569320005e892000568920005e6920, 0x5e4628005a4628005e2628005e9320, 0x5e8628005a86280056662800526628, 0x5e4828005a4828005e2828005aa628, 0x5aa828005e8828005a8828005e6828, 0x5e2730005ab428005e932800569328, 0x5e673000526730005e4730005a4730, 0x5aa730005e8730005a873000568730, 0x5e9338005ab430005e933000569330, 0x5e934800569348005e934000569340, 0x99062010910620108906201005ab448, 0x9946201089462010b9062010a106201, 0x9c462010b9462010a9462010a146201, 0xbd462010b4462010ac462010a446201, 0xb9882010a9882010a18820108988201, 0xac4a2010a44a20109c4a2010bd48201, 0x9c4c2010bd8a2010bd4a2010b44a201, 0xbd4c2010b44c2010ac4c2010a44c201, 0xaca22010a4a220109ca22010bd8c201, 0xbd483010a48830109c883010b4e2201, 0xa1ca301099ca301091ca3010bd88301, 0xbd8a3010bd4a3010b9ca3010b1ca301, 0xac8e3010a48e30109c8e3010a44e301, 0x9ca23010bd8e3010bd4e3010b4ce301, 0x920c4010b4e23010aca23010a4a2301, 0xbd4c4010ba0c4010a20c40109a0c401, 0xb4d04010a49040109c904010bd8c401, 0xa24e50109a4e50108a4e5010bd90401, 0xa48e5010ba4e5010b24e5010aa4e501, 0xa45250109c525010bd4e5010b4ce501, 0x9ca25010bd925010bd525010b452501, 0x92506010b4e25010aca25010a4a2501, 0xba506010b2506010a25060109a50601, 0x9c526010bd506010b4d06010a490601, 0x9c926010b4526010ac526010a452601, 0xbd926010bd526010ac926010a492601, 0xb4e26010aca26010a4a260109ca2601, 0xa25070109a507010925070108a50701, 0xbd907010a49070109c907010ba50701, 0xbd927010bd527010b4d27010a492701, 0x9c928010aca27010a4a270109ca2701, 0x9ca28010bd928010b4d28010a492801, 0xa4a290109ca29010aca28010a4a2801, 0xc000000040b4e29010aca2901, 0x540000003c0000003400000024, 0x13c000001240000011400000064, 0x33400000174000001640000014c, 0x5740000056c0000056400000554, 0x67c000006740000059c00000594, 0x6c4000006bc0000069c00000684, 0x7ac000007940000078400000774, 0xac400000ab400000994000007bc, 0xbc400000bb400000aec00000adc, 0xdec00000de400000dd400000bcc]
private def c_15_0 : List Nat := [0x8310c584722af19a4d2680198bb26934004517a488a001891d2647003bde0f1359ac00c060b08b259003ccdc6e003ea01178d474491e7d00190ab21478011286c05f44a2e071351d, 0x1a18d3e9e00180cc206b2783cbb002391e1a470009b0139890d3188c871000b4723c349300404e6f383c20b23f26b756e242a1a49a00763b5dc6934802030239bce0f0882414546b, 0x790590a8b25a78009326c04e70784165bac82e27978d62f131763a440e800d880a24328142228a2bf43b0c2c3a632a4183a0018ccc226a9783c9f5e0011c025db55101e028693c89, 0x52801490d3e8e9ec4d498b0626b8f0a44ce9528021a7d1d3d89a930f355ac66520014aa41a24c00f47a934010139935263a558a8389e3336110cc33a299c141d00202596b2259a6c, 0x5da25aca43e8e9ec4d49b61101d0c869003643145325d3239c7eb716108d6990019ccad85d8021a7d1d3d89a8a529e4321b48a94010d4535d487d1d3d89a931a29c3a8b52b4da818, 0x89b662b1415000fa930e0a8d61240234861122bc854001d434faf626a4d48a55db5912995e075161b3d07c6a780d2006c862725c069d1fadc5842359f4007b5386c3e7a5e0021aa5, 0x4badc062c4c311a25b12a1d8e164c801329d642ad4899000b0846b52000482634a74007d1d3edf87a7e87dfc787f86900361fadc584235a64006e3e8e9264d0e3ddf02a64091f316, 0x5b8645879688c432003e8713ac04e800321b4886c006e3ea405499528713ac04c80190ab52300007a3c87c6aa752800dc653e8e9321c250803cfb7e1e978787e8d434fe433fc9c5c, 0x1b1ae36438e1bc8e451f8498cf208a1ca2ba4319036e03f1589275490d0a200329b9321b478a93a193cb018299000d052a7630c460d460800fa3a37275f6fc7ebf9fe4a10078b878, 0x1a3054ec01a864f4a5003e8dc654c94526bc529e432c1602640093130d052a76487582005e06c467a5e001f46e3e8e89af77c14448f98b44db3158a14400fa37274fa1c1d321571e, 0x7409c00070137c400049a65f46e529e4367f063011810632a82e466984c00997d06cfe7a3e8e8dcfb7e3f5fcff49928401e2e29cf0b716311a2d21284c6446752a8180c0024df46e, 0x6030001349be868a71a9e852660c84c00fa373004c2918b505630748a40029130b062e91880132fa099984e791a0854e13003e8dc93600e84c692906d208c0d040f027102dc582f, 0x239147ef208a450e0d6d81174582db816875310d0fc9220030007d1d3e8dc4d7bbe1f31689b662b1413800fa0c0e265f46e482302624059a4320064478246b0980132fa099e44e66, 0x432047c8700819c20c00031f46e3e8713a2712321571e3590cde451504de4c508a441a672883400cb460341a007d1b8fa3a4c830389d0c86d1e2a1389190ab8f32c263635c6c871c, 0x18a00f2100bba43800060e81a93131a4a47d7d1b9f6fc7ebf9fe1e2e3116e2c0c800fa3a7d1b81afb7e3f5fcff49831804a0f1716e2c52311a06c17b454e78110942a7958b803690, 0x3f319921d4a905c4a11686400522aa081a007d035260c0c870f234538a442c106001f419371f4740d7dbf1fafe7f83126263494838b71fa011c1010070001906a4c18267d1b858a4, 0x1369be1234395bc3f07244220d0c970c689068017edf6a0652c4b6493c38750c8001819389d49e3c64a543a19001a432625b0709e5241864000c1099cc49550ab0663e4d870000c, 0x2915d060d00030d2094703534522ca0cb4c34116c1c840c9409e044bacc2a1469b8cca6154b70882d3881000045a8518ae82f849b8d436810007e648f4784b262b4320034824dc8e, 0x37238086a0680934da6f0480a6848b98223f5f839a8144c2e02a040003096a81ba546a2114250fcb024054000c5f958b64f7526d7c7e171c0e8390a000b86044038009a3b8080400, 0x25a360282571255e0d2b83c36c7651f118160fad12e03018001804391dcd2522c8e0aa3b57040006904a38081a08244400102b902e127481000110b3a40a0000819be0100030d209, 0x47009cce53401001003700c000c34810e4772916603021c1ba0704540fe0a4c0830c968d019a95e3d4186d20010283402005b39096428333c1a00061a4087729164e4385413020c3, 0x5d8400003008106c052caa0700d0000c6c052cc06044c81c11911e82c193cbb45338361841a15164f028006c59029323c0500404dd0281c120a59832f59e4b02800060c3ba687f12, 0x6aae3a142616623102543a1e154506cf2331aa9c2a000600cd20106aae3a142616623102543a1e725da2434883c07c2a000600c1a7200aae3a8e62049ba102e12a07020a001aed6, 0x4d050b91d3901cc6890a800180d39005571d47020049a73394d0140000c020d55c74d21426166224a8843a1e153d06d1250333614c1d3d820bc635c020000c5128c10080000cd201, 0x47009b4124d064b8f62c92d16d808999d6891003c30002f399ca680c8001818069c802ab8ea3810026d049347b53845d6333c8801e1800030109c06a55289b1f060000c008355608, 0x638442ce1040001801069c9571d4702134026d048285c0ab7c30890d244220f75804000c0a8041aab04268285c08060e51d47008ccd80e8853e1800030061826821380d39005571d, 0x269c8f41a441e03e0800030070d0da2820e6040341c597b13578880d1c8ee3604000184c25a701c0006434368a0807446963e280ec4c25868c89a44039724e06800030d0da41160a, 0x693146960e820000c08434108f44999b00d070101e9c0e8853e040003096b84b13c3a7e4a8f01e0026141700e00030bc022e9414675108340003060421a1b48228100226165ec36, 0x8684008054701c08000080c1613038001803009c8ee3602964a8050000c181086810101b4501c98597b0d89a723d06910780f810000c3ba680e0700030081086a3d126631b613462, 0x34008000803a381200060040a070200ce47725166045481c10b9056ec188408000163a0700030020401814e4771b1660302839cca90c81c263d0a85814000303a3a2f1a04c780a00, 0x4804164a8140cb8dd21038341748a08145a702d00c01000100e050082c945941940b47e618f0a6b10700012080082c16000601e0e0d000080a0425030000c048100a9a01171cce5, 0x8020501c28020000810190b008000e0486010000d010161202000300e7302800020c5900800020080400040280c1007]
private def chunks_15 : List Nat := c_15_0
private theorem chk_15 : checkSymLeaf 946323 518944 autsM_0 autsA_0 autsB_15 specs_15 [] 9 9 511 63 148 45 ptags_15 chunks_15 = true := by decide +kernel
private theorem solve_15 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 518944 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_15 hmM_0 hmA_0 hmB_15 chk_15
private def autsB_16 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6]]
private def specs_16 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_16 : autsB_16.all (isAutWord 7 498336) = true := by decide
private def ptags_16 : List Nat := [0x5e4710005a471000564710005e2710, 0x568710005e6710005a671000526710, 0x5a481000564810005e2810005e8710, 0x568810005e6810005a6810005e4810, 0x5e4910005a491000564910005e8810, 0x5e891000568910005e6910005a6910, 0x5a461800564618005e2618005e9310, 0x568618005e6618005a6618005e4618, 0x5a481800564818005e2818005e8618, 0x5e6918005e4918005e2918005e4818, 0x564520005e2520005e9318005e8918, 0x5e8520005e6520005e4520005a4520, 0x5e2920005a472000564720005e2720, 0x5e6920005e4920005a492000564920, 0x5a462800564628005e2628005e8920, 0x564828005e2828005a6628005e4628, 0x5e8828005e6828005e4828005a4828, 0x5a473000564730005e2730005e9328, 0x5e6730005a673000526730005e4730, 0x5e9338005e9330005e873000568730, 0x910620108906201005e9348005e9340, 0xa94620109146201089462010b906201, 0xb4462010ac46201094462010b946201, 0xa44a20109c4a2010b98820109188201, 0xbd8a2010bd4a2010b44a2010ac4a201, 0xac4c2010a44c20109c4c2010944c201, 0xa4a220109ca22010bd8c2010b44c201, 0x9c883010b5622010b5222010ace2201, 0xb9ca3010b1ca301091ca3010a488301, 0xb44e30109c4e3010944e3010bd8a301, 0xa4a230109ca23010a48e30109c8e301, 0x9c904010ba0c4010920c4010b562301, 0xbdaa4010bd904010bd504010a490401, 0xac5250109c8e5010ba4e5010924e501, 0xace25010a4a250109ca25010b452501, 0x92506010bdaa5010b5625010b522501, 0xbd926010b4526010ac526010ba50601, 0xb5226010ace26010a4a260109ca2601, 0xb2507010925070108a507010bdaa601, 0x9c907010b450701094507010ba50701, 0x94527010bd907010bd507010a490701, 0xbd927010bd527010a49270109c92701, 0xb5227010ace27010a4a270109ca2701, 0xa49280109c928010bdaa7010b562701, 0xa4a280109ca28010bd928010bd52801, 0xa4a290109ca29010bdaa8010b562801, 0x40bdaa9010b5229010ace2901, 0x4400000034000000240000000c, 0x94000000840000006c0000005c, 0xe4000000cc000000bc000000a4, 0x13c0000012400000114000000f4, 0x33400000174000001640000014c, 0x5740000056c0000056400000554, 0x5bc000005ac0000059c00000594, 0x78400000774000005e4000005dc, 0x894000007bc000007ac00000794, 0x8dc000008c4000008a40000089c, 0x994000009140000090c000008ec, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xefc00000ef400000dd400000cc4]
private def c_16_0 : List Nat := [0x9e00a9aa50e8f5d3d2e99d7f2b3474eaa427769f00e8a9aaf6f5d3d2e99e9aed9fec6deb0b76b5240c5c9a009ee8a9aaf6056e069f0c9f006b6c05f600bc53f5, 0xaa50e8f5d3d2e92b3474ea1d76a400a9aa50e8f5d3d23f74221d769f009aa9aa50e8f5d3d29f9e3f5e74863422a476279e00e8a9aaf650f5d3d20d9b9e143f86, 0x743a0500e8f5d3d2cbcccdcecf7fb5f7a9aa76501d9d55743d85146b6c050500b5e849f64f976647aeab480669f700e8986748acad084768f60095964fb500a9, 0x4bab02686f4d03ac4b00e8659695054aac4b03694b00e8f5d3d2a9aa509e05b5cf3ace74cd1a760500cccb7600e8f5d3d2df9adea9aa50e99f9da405eadd26dc, 0x5e8f5d3d276cdcecf4b654a486903066b4a0065e8f5d3d276cdcecf054bf6acad4a4d974a00e8f5d3d276cdcecf4b05f7ab77479997481e78650005e89665, 0x4d2259046b6c190500e8e94aeaf5917f347700e8f5d3d2e94aeaebeced2b3f7f7600e8f5d3d24a4bbf053a1a4d59046b6c196500e8e94aea7486264d00bdbe4b, 0x54a01310100057f5e014d040d9b14536d12bb136e1109a1010005014d0d04070fa053006b6c194d00bcd0534a00e8050500e9f5d3d2054aeaebeced657677, 0x8b4545004a04869d2b590a194d600d4445308a812e5900590d6b0a59000aee0a009b5974862714375459004a2bd15f43452f8b802e59004a34f24d14b7b85204, 0x9b307ed68d3c936a1330004a01862b45434243004a01862b452e599b7e308d3c946a1343004a2b45422e307e8d3c993b8c432f802f004a2b452e44308130008a, 0xb7b85243004a012f8634f2304330004a748634f3445a25279b43004a014334f33074445f25279b30007b7c2a5f00f42244004a05433401592bd245d4422ed5, 0x5645d44bf4d5d6e0c0e2c1e3c2e4c3e5c4e654e7291393893c30006a623c29004a344337f2275a29ba136f12b928387028004a3443273739297129003727545a, 0x74862804004a0530012b2fd1d256459dd44b2e3404d5f3d6f4e0c0e2c1e3c2e4c3e5c4e654c5e7c629c703c8a3c90c04004a050159309d34f2f3433728742bd2, 0x9b186f6d030fa8af151500047f5e0a4d0d9b160102aea7036e1117b01800047f5e0a4d0d0114169b6d02ae036e1118b01600045e7f0a4d140d0f16af16000104, 0x9d4d0d12bba713026e1108a1040001047f5e0a4d0d1615186d12bba713026e1108a101001516047f5e0a4d0d01190f6e13a80603a0180016047f5e0a4d0d01, 0xa0400014a0a42452b3f3a55efb51df05f0a0001083f5645223d557e2e0a00b3b4510800019d864d0d04903d453fb3b45104009d4d0d046f6d130fa80603a004, 0x683b0f0043f24d140a000408740a08000a5f220ff10a004426f30f00011d2527900a00010f0a4d140d90083d3f450800d1ee3f0f00869d04d1ee3f04009d8604, 0x1500412d8315004a01284b261af243bf270a156c54570f168e882d35840a0001b52c3b84923617ba160001054af2d2d4d5d7d8d9b5da0f1292883b150001b563, 0x1ca5f561d3ab51600010428080aca5f1d2790155d16b60c245c1500ca230b5b16000815851633aea33224827d2315000884833224a27d231600158f402c82, 0x74b53ad104d2d4d5d634554d149045086f620b41b603004a011574043d452b3a55db4d148503ae4702680200db034869030015161500014a164b1abfb5453d16, 0x79981f3c978f3b18000801024915000301b5080003db040002050146030001054a0408157402b53ad1d245d4d5d634554d1490030cb60b40610200054a010215, 0xf615819bf1b674b7c200f00011a0203044c076607001805551a0002054a3105001502010308161d72187a212a98793c4c8f973b180002150103081d7216504e, 0x108051455161d0a5f0a000304050115086e691955161d64723c1b000415080105026f6d060f8572131d55140c53b20e00150c0ea00c00010803044a686d3d3b, 0x9ba1120a10b110000502151655090d11a10d0008011d5f1616000e1b060c142006000108050253551d5f1620001622e116000304e0160015b60b9b0a13b21400, 0x80502040306664c4f670a09551d1f790200020104031506664f670d4c0e100b0aa5a65217b10a0001040306664f670d0e120ab10a000104031506664f670d0e, 0x1a044d0100010304071502054f661b200c149c0f138501001a030408071598671966051c733c3e8705001a040307150108186719669872793d3c1e7505001501, 0x1]
private def chunks_16 : List Nat := c_16_0
private theorem chk_16 : checkSymLeaf 480904 498336 autsM_0 autsA_1 autsB_16 specs_16 [] 8 8 255 63 125 42 ptags_16 chunks_16 = true := by decide +kernel
private theorem solve_16 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 498336 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_16 hmM_0 hmA_1 hmB_16 chk_16
private def autsB_17 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_17 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_17 : autsB_17.all (isAutWord 7 1493792) = true := by decide
private def ptags_17 : List Nat := [0x5e8710005e6710005a4710005e2710, 0x5a4810005e2810005ec710005aa710, 0x5e6910005a4910005ec810005aa810, 0x569310005ec910005aa910005e8910, 0x5e6618005a4618005e2618005e9310, 0x5e2818005ec618005aa618005e8618, 0x5ec818005aa81800568818005a4818, 0x5e8918005e6918005a4918005e2918, 0x5e931800569318005ec918005aa918, 0x5aa520005e6520005a4520005e2520, 0x5e8720005a4720005e2720005ec520, 0x5aa920005e2920005ec720005aa720, 0x5a4628005e2628005e9320005ec920, 0x5ec628005aa628005e8628005e6628, 0x5aa828005e6828005a4828005e2828, 0x5e2730005e932800569328005ec828, 0x5e9330005ec730005aa730005a4730, 0x5e934000569340005e933800569338, 0xa1062010990620108906201005e9348, 0xa946201089462010b9062010b106201, 0xa44620109c462010b9462010b146201, 0x91882010bd462010b4462010ac46201, 0xbd482010b9882010b1882010a988201, 0xb44a2010ac4a20109c4a2010944a201, 0xbd4c2010ac4c2010bd4a2010bc8a201, 0xb4e22010aca22010a4a220109ca2201, 0xb1ca3010bd483010bd642010b522201, 0xb50e3010b4ce3010ac4e3010b9ca301, 0xb5223010b4e23010a4a230109ca2301, 0xb20c4010aa0c4010920c4010bd64301, 0xb4d04010bc904010a4904010ba0c401, 0xba4e5010b24e5010bd644010bd50401, 0xa4a250109ca25010bc925010bd4e501, 0xb2506010bd645010b5225010b4e2501, 0xb5126010b4d26010bc926010ba50601, 0xb5226010b4e26010a4a260109ca2601, 0xba507010b2507010a2507010bd64601, 0x9ca27010b4d27010bc927010bc90701, 0xbd647010b5227010b4e27010a4a2701, 0xb4e28010aca28010a4a280109ca2801, 0xa4a290109ca29010bd648010b522801, 0x40bd649010b5229010b4e2901, 0x11400000034000000240000000c, 0x1640000014c0000013c00000124, 0x554000003340000022400000174, 0x774000006640000056c00000564, 0xbcc00000bc400000bb400000994, 0xefc00000ef400000dd4]
private def c_17_0 : List Nat := [0x58002d7f58932d0058598726343a765800383d29795900373c28775800c02d9c2b4102582d00052d42592d002e43065bc0004a2fa8b300a5a649a800a8b34a4a, 0xa209501b927045976f1f45001a2023926f4592000a1c62099f18737424900080943d8f004a585976409a9b4677008f904476005b790a5900582a9a58002a469b, 0x88033c28047d083a0a610300a29f0a521c1873742404002d8887263a45030300030a90520300a27b0950621b041a237a6f32034b030070042c4c040080816d90, 0x8f6d1d1f15ac735371541c0c1910a2623c0c004a292e802fa5a64923004a2d88778f032fa5a64903002d885976033d33b41aa2093c5f0300b4083a5d1a002d, 0xaeaf03002d88032359768fa80c8b448c156d1d1420ac735371541c190d10a2623c0c00593d33351a837b2615002d888fa803235976498c0c3d33361a847b260c, 0x14b215007688124f338015141f8b140073711c197b952b15003385863f0d004a06404eb1b6b912b5adb0aeaf0c004a2d88032359760c06404eb1b6b912b5adb0, 0x9998461f004ab303809425b4158f88933819835e349142379c5f0210661a003b277c190085863f15004a037f152eb3802585863f0300037f2d8859760c0d6d12, 0x2003806da81d231778081b1ca21b00091b551b007374242300acb4b8012312336d0100ba795b072300b9b840015b01004a1a582ab91f02201a00676566102000, 0x1b047876770c03001b1a0120437f933808043c873427409a9b4604008d8e4427001a0120031b0976387f029c0542631b0020330d3878083da2093c5f09001a01, 0x6e2b0003016869115b4e1856171c881a001a01200359795b889306029c054291041b806da81d2313717224030039150c341b005f83843e0c00a0a14804001a03, 0x14174d51282b004a0301686910115c4e5a7628127f60ad14ae40afb1b014004a03b38980582e435a2c004a031ab380582a2eb91f4d5a68694143119152421618, 0x2b321a39b4604f6869291810114d5a573816641a004a32b32594b4b52ab63200030179686910114e2d7614335f32001738512d00032b2c0179686910114e5c62, 0x686910112b3262522c795c14174d51280300031aba686911bb042b5b4e1c56bc122b004a1a0403ba686911b32b52801c584d2e2b004a1a04ba033d25602b0003, 0x27ab2b156c8586433e815f05050038348384873e2b004a7901686910114e5c144d515628a9125faaab1a00034a7901221794764012b1ad4fb0aeaf1400031aba, 0x4d2b10227563162b004d5a132b00a3a4491a00030179201a0b054e0f94a706144076272b6c211375050076273834822b009a9b4614004a1a79011423a912aa76, 0x5a10112264571605004a03052b2c942f31bd1a200b68694d5a1122520d380d004a582a2e43b91f5a20022c004a0576272b9458432b004a03b8202f311a0b6869, 0x4e221d56be18bf0d00030d01200b0f1a4e1d0f00031d22231d004a032f31bd1a200b68694d5a101122525725166064380d004a03050d892f31bd1a200b68694d, 0x418ac4f398068690f1011582c552e645a1610000d03686910115c5b0f765a123056a71e7172240f0001686910115c4e172d4d5162280f0003050d010f686911, 0x69110f000508b4ba0739520700100808004a0d052318ba120420080f4d518f582e08009f1212009d9e471200030d051c0418ac20100ba70e21551000050d4a1c, 0x330267e1a0008030d01200b4e02069618000d050c82390c004d5112170168691112004a08296d582e1700084e5229120007201000084a526d580f0f00070668, 0xd034a0112a70e04582a061f6a0204000d054a178f800478251bb704000503080d12014e200a0b04a70e0c186c1a781b346d8a2714400100050d381b8a1b00, 0x610030b0b000704686911060002084e04000f0202000801030d054a2502173d78193883348a911e167502004a2515020003100d4a12010b046c02962a1f01, 0x1040703060903000104270100010b0d8a04000401051301000e0875050003047804000604050a04000f0c033003000e08026b0f000c0103210e000b0da70c, 0x3010d8001000201041440010006021802]
private def chunks_17 : List Nat := c_17_0
private theorem chk_17 : checkSymLeaf 946323 1493792 autsM_0 autsA_0 autsB_17 specs_17 [] 8 8 255 63 135 29 ptags_17 chunks_17 = true := by decide +kernel
private theorem solve_17 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1493792 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_17 hmM_0 hmA_0 hmB_17 chk_17
private def autsB_18 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5],[0,2,4,1,3,5,6],[0,2,4,1,3,6,5],[0,3,1,4,2,5,6],[0,3,1,4,2,6,5],[0,3,4,1,2,5,6],[0,3,4,1,2,6,5],[0,4,2,3,1,5,6],[0,4,2,3,1,6,5],[0,4,3,2,1,5,6],[0,4,3,2,1,6,5]]
private def specs_18 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15)]
private theorem hmB_18 : autsB_18.all (isAutWord 7 1013920) = true := by decide
private def ptags_18 : List Nat := [0x454810004607100045e71000454710, 0x45e91000454910004608100045e810, 0x5a9310005eb210005ab21000460910, 0x4606180045e61800454618005e9310, 0x454918004608180045e81800454818, 0x45e52000454520004609180045e918, 0x4607200045e7200045472000460520, 0x454628004609200045e92000454920, 0x45e82800454828004606280045e628, 0x4607300045e7300045473000460828, 0x5eb278005ab278005e9350005a9350, 0xa4a220109ca2201005e9378005a9378, 0x7a883110bda22010ad222010ace2201, 0x828a31107a8a311083c831108288311, 0x828c41107a8c411083d4311083ca311, 0x83d4611083d4511083d4411083cc411, 0x83ce5190828e51907a8e519083d4419, 0x829062107a90621083d4719083d4519, 0x83d27290829272907a92729083d0621, 0x83d28310829283107a92831083d4929, 0x83d28390829283907a92839083d4831, 0x6e3820004c382083d4941083d4839, 0x5d3aa0005cbaa000543aa0004c3aa, 0x33400000114000000040006e3aa, 0xbb4000009940000077400000554, 0x1a940000187400000ff400000dd4]
private def c_18_0 : List Nat := [0x2b1b1002b02a00c73aa5361480cea9500d15d8801589800157d7801594680158460015905805e3050b662803164306b318017b018359af, 0x6a72c0018c55183732b805e3453116a948c6198f1510e9b39081c09c4292597411dd005e2948b184422370cc00a5e2c6660c949852491cb2, 0x38a013d9a018b0189d0cabe0178b603150d52298e6269433a645d1d84e8661c6a1c0d2b00178b603148d14a98a0465f3134a19d329d1c3d7, 0x15983133c54436b0005b05e3450c52a98b2cc192939a5074e3c544476c5cd1c973402f163548c54c188a659832526eac38081c0cd977e918, 0x6a5e2801aa45310e06958002c52f52a86e60c4e69fb01ca1d6b3400b1abc62914a98b0cd34fd864192939c39026a50c11b50f6c0016a978d, 0x9a009246f14011283a7b20194207034d280ca08288a84c00b18286af60a5531cc4d28664ce6a71e8623938a04588a50752786830052a8645, 0x1ef805ecd872934aca9974682419c1349246930da30178f156980013cb86f66a714d1d9b2cf153325ba1a6032e1bc4e2cd3c55a530142a27, 0x6ef50b700a580b14bc6b2782303c0035529622c52f6033323380de2640c9f020b407a184f000d14c548b18a982fcc8ce03788193e8a62837, 0x1ac14af142c63154dc3849e800e6460ce32bf5890548f611b780183152a868a16bc666460ce32785cd1d6f7e8058adc02a5e345301878a88, 0x163452954c4714423d386cd11c9c5014448a468b001ac1786cc5882320005a954bc68a62c066646c8e036e103819e81e1e2a21ea74309180, 0x791a20132d4b0054c5806cc71448780062960c502684dc00c52a989735099005ec062962a868a1e1b3141c59119905cd5f3c21b1600317b0, 0x52a8697347659600bd88d14c06100d9938f4258189888d10f00c582f522c52a18847a7cc5888466c9a992c017b052298aa18847a7cc59937, 0x36eda0e420050d182d7b052a98e60c251a2069498f211121842447557669080603058a5e354aa639818612411a28892a25271b01a4200631, 0x201b3353864fba704eba0762400a163578c52c188f201b303128c9a54459095aeec7204d0c180163068a62a94af61981890c8d1164a4c7a1, 0x306ec4a3c8233c0e0180c52810005e2c91e00a869e3601531366002a1860b0014354870e0188a5204080142d48426006aa16c452918c018f, 0x44018aa3870001063c806cc4a19f42f408018c112100a869f3e014b1162929200298a916bc6aa12107900d99e474a48fc108004810e4c816, 0x2c60dca12018aa52685001aa949d120062a525c380124c3840414458080050d102000a161428014c4102002418fcc110013889e8400c18a8, 0x280182f52387005e35494220178b5244200063c806cc1038902e109792f428100315192e009840e0c7e6027113d02009820a22c130024507, 0x458dce3c15cc042080140e281020004711080c790cc0a022432df9f10da70b040178d2a2c00c169040002442020a2290200047041eee385, 0x203c181084470226143cea22d136247c0800a089832198f0872d8b8700089811c101900d98b183626c3c3c49c9f43202800238884063c866, 0x8080dd0200182560800304b0200020ad820004159060008204001030402e5a56b2e8300b575d0403306]
private def chunks_18 : List Nat := c_18_0
private theorem chk_18 : checkSymLeaf 946323 1013920 autsM_0 autsA_0 autsB_18 specs_18 [] 7 7 127 63 110 31 ptags_18 chunks_18 = true := by decide +kernel
private theorem solve_18 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1013920 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_18 hmM_0 hmA_0 hmB_18 chk_18
private def autsB_19 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_19 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_19 : autsB_19.all (isAutWord 7 1040032) = true := by decide
private def ptags_19 : List Nat := [0x5e2810005e6710005e4710005e2710, 0x5e4910005e2910005e6810005e4810, 0x5e2618005e9310005eb21000526910, 0x5e2918005e2818005e6618005e4618, 0x5e9318005eb218005e6918005e4918, 0x5e6520005e4520005e2520005eb418, 0x5e2920005e6720005e4720005e2720, 0x5e4628005e2628005e6920005e4920, 0x5eb228005e6828005e4828005e2828, 0x5e4730005e2730005eb428005e9328, 0x5eb430005e9330005eb230005e6730, 0x5eb248005e9340005e9338005eb238, 0x89462010b90620108906201005e9348, 0xb9882010ac462010a4462010b946201, 0xac4c2010a44c2010ac4a2010a44a201, 0x9c883010ace22010a4a220109ca2201, 0xac4e3010944e3010b9ca301091ca301, 0xace23010a4a230109ca230109c8e301, 0x9c9040109c8c4010ba0c4010920c401, 0x9ca25010ac525010ba4e5010924e501, 0xac526010ba506010ace25010a4a2501, 0xace26010a4a260109ca260109c92601, 0x9ca270109c907010ba5070109250701, 0xa4a280109ca28010ace27010a4a2701, 0x40ace29010a4a290109ca2901, 0x14c0000013c0000012400000114, 0x774000005540000017400000164, 0x9a4000009940000089c00000894, 0xac400000ab400000aa4000009ac, 0xcc400000bb400000aec00000adc, 0xdf400000dec00000de400000dd4, 0xe4c00000e3c00000e2400000e0c, 0xefc00000ef400000e6400000e5c]
private def c_19_0 : List Nat := [0x3131002602260002856f0102005a04263d3e0b26005a044e0a773f0b065f863a3926260002055a770004780400856b6f77790786016b004e5a2186003d3e0b85, 0x6b0a260239077764101c426f253a24020050512525006b0a39073f0b343237361c156f427700850a3f0b6f4a2105065f6f001f3c3b2c6f006b083139006162, 0x26b0a79393f0403643206006b2c0305065b03006b0a2601193f4a0b273c3b2c2c005c5d2e26006b0a045a0504004e5a043f065f86262504004e5a2404213a26, 0x4714030033380d02006b0101000a02060b056408042603013f01004d59050500646b0a052c5a07101c426f243a05006532346b0a373f0b36150304421c6f0b00, 0x506033105000703030065321c33380304131148120e55030064101c33070004110600653432666768693338030413480e566a1f274e05004647140400330246, 0x1040500653205040400070404006532340616082d354404130400061908000619260700653234164e351c3106301163070600161e35401207001d164e060033, 0x2260a19020033380c56572b0a0002195c5d2e020038020a0200412a20350a58290e450a00270c430a0033380f0c5a2856572b08006c6533380c070005640600, 0x8006470737174167535760f08004e16250717080700494e5a1625085f602f08004e5a202421385223184c08004e5a220700330407380c6d6e0f085a02040064, 0x90900080203810b00080b06050d0e0800847c7f7d7e0e0008057b0d000203830b0002037a08000279030006010503040702191a2d085e531b29284b02000872, 0x4003000504081e0a000504031d09000105070233380a0c2a540500070263080004033007000104070400060d01071907000b0803090300820909003d3e806162, 0x2030124010001032503000307024f02000105061603000301350100030804090a1112]
private def chunks_19 : List Nat := c_19_0
private theorem chk_19 : checkSymLeaf 480904 1040032 autsM_0 autsA_1 autsB_19 specs_19 [] 8 8 255 63 86 19 ptags_19 chunks_19 = true := by decide +kernel
private theorem solve_19 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1040032 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_19 hmM_0 hmA_1 hmB_19 chk_19
private def autsB_20 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,5,6],[0,3,4,2,1,5,6],[0,4,3,1,2,5,6],[0,4,3,2,1,5,6],[6,1,2,3,4,5,0],[6,1,2,4,3,5,0],[6,2,1,3,4,5,0],[6,2,1,4,3,5,0],[6,3,4,1,2,5,0],[6,3,4,2,1,5,0],[6,4,3,1,2,5,0],[6,4,3,2,1,5,0]]
private def specs_20 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15)]
private theorem hmB_20 : autsB_20.all (isAutWord 7 63920) = true := by decide
private def ptags_20 : List Nat := [0x5a9350005ab250005e2b500005c663, 0x5a9358005ab258005a9258005ab350, 0x5a9260005e3060005e2f60005ab358, 0x5e2f68005ab360005a9360005ab260, 0x5ab368005a9368005ab268005a9268, 0x5ab270005a9270005e3070005e2f70, 0x5ab278005a9278005ab370005a9370, 0x5ab280005a9280005ab378005a9378, 0x3b28200063982005ab380005a9380, 0x5d3820004c3820006328200043282, 0x63a8a0006328a0003b28a0006390a, 0x4c3920006e2120005d38a0004c38a, 0x43a1a0006dd120006cc120005d392, 0x5d3a20005d39a0004c39a00063a1a, 0x4c3aa0006e32a0006dd220006cc22, 0x6cc320006dd2a0006cc2a0005d3aa, 0x101400000ffc00000ff40006dd32, 0x112c000011140000110400001024, 0x14540000143c0000132400001134, 0x1edc00001ed400001cb400001464, 0x265c0000264c00001eec]
private def c_20_0 : List Nat := [0x745c01730e8b80244ca1538f1e9e2600d9c7a7003f3879f140048d9d78f8a930119a116a5cc3824009b62249b91004ca3726023479125a34, 0x3670a0a100040914f0c1d1200e3c7a78c0028f8e890128408001c4301835888012838e1ec440052183800eb83085a1800712b43802ee4c9a, 0x2658b895e2e5070e009891e358321624013122d88e18c0480844d24fa04c04248aa7d1044c0132e20a2f100048f1ac8a0066386321200409, 0x2027d2054c1000c0424fa40a981004518508a02002648386952e64d8710589765480a02040130cad609862e206011528b001cfa08224012, 0x406701000410304001084c080071300102001d0a282080080c04127]
private def chunks_20 : List Nat := c_20_0
private theorem chk_20 : checkSymLeaf 946323 63920 autsM_0 autsA_0 autsB_20 specs_20 [] 7 7 127 63 41 17 ptags_20 chunks_20 = true := by decide +kernel
private theorem solve_20 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 63920 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_20 hmM_0 hmA_0 hmB_20 chk_20
private def autsB_21 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,2,1,4,3,5,6],[0,2,4,1,3,5,6],[0,3,1,4,2,5,6],[0,3,4,1,2,5,6],[0,4,2,3,1,5,6],[0,4,3,2,1,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6],[1,2,0,5,3,4,6],[1,2,5,0,3,4,6],[1,3,0,5,2,4,6],[1,3,5,0,2,4,6],[1,5,2,3,0,4,6],[1,5,3,2,0,4,6],[2,0,1,4,5,3,6],[2,0,4,1,5,3,6],[2,1,0,5,4,3,6],[2,1,5,0,4,3,6],[2,4,0,5,1,3,6],[2,4,5,0,1,3,6],[2,5,1,4,0,3,6],[2,5,4,1,0,3,6],[3,0,1,4,5,2,6],[3,0,4,1,5,2,6],[3,1,0,5,4,2,6],[3,1,5,0,4,2,6],[3,4,0,5,1,2,6],[3,4,5,0,1,2,6],[3,5,1,4,0,2,6],[3,5,4,1,0,2,6],[4,0,2,3,5,1,6],[4,0,3,2,5,1,6],[4,2,0,5,3,1,6],[4,2,5,0,3,1,6],[4,3,0,5,2,1,6],[4,3,5,0,2,1,6],[4,5,2,3,0,1,6],[4,5,3,2,0,1,6],[5,1,2,3,4,0,6],[5,1,3,2,4,0,6],[5,2,1,4,3,0,6],[5,2,4,1,3,0,6],[5,3,1,4,2,0,6],[5,3,4,1,2,0,6],[5,4,2,3,1,0,6],[5,4,3,2,1,0,6]]
private def specs_21 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18), (2,19), (2,20), (2,21), (2,22), (2,23), (2,24)]
private theorem hmB_21 : autsB_21.all (isAutWord 7 2065568) = true := by decide
private def ptags_21 : List Nat := [0x5e4e58005e2e58005e9350005eb250, 0x5e9358005eb258005ed158005e8e58, 0x69082005e9360005eb260005ed160, 0x4c38a0004c3820006a10200043882, 0x64c0a0005d38a0005cb8a0005438a, 0x5cb92000543920004c39200065c8a, 0x65c920006541200064c120005d392, 0x110400000ff4000543a200065d12, 0x1654000012140000111c0000110c, 0x297c000020f40000177c0000176c, 0x298c]
private def c_21_0 : List Nat := [0x34749320100c0df04d1d24c80c092504c1104480409871003292030c030e1850d47840c03e08003c20808020808e73cf, 0x1000c12c300205d6ca0c00812420010820022d95ca0806162820023010c10060d45470c00e22030203e10c00a00e8301, 0x10204a0400c270200309a]
private def chunks_21 : List Nat := c_21_0
private theorem chk_21 : checkSymLeaf 480904 2065568 autsM_0 autsA_1 autsB_21 specs_21 [] 6 6 63 63 23 11 ptags_21 chunks_21 = true := by decide +kernel
private theorem solve_21 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 2065568 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_21 hmM_0 hmA_1 hmB_21 chk_21

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
