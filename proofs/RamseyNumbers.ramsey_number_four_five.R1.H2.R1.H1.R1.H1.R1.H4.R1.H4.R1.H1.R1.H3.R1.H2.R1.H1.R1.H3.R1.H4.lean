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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6],[1,0,2,3,5,4,6],[1,2,0,5,3,4,6],[2,0,1,4,5,3,6],[2,1,0,5,4,3,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 255648) = true := by decide
private def ptags_0 : List Nat := [0x1c03528b1c00f28b0c00f28b1c01718b, 0x564710005e27101402748b1401748b, 0x568710005e671000526710005e4710, 0x564810005e2810005aa710005a8710, 0x568810005e681000526810005e4810, 0x5e2910005a2910005aa810005a8810, 0x5e691000526910005e491000564910, 0x5ab410005aa910005a891000568910, 0x5e461800564618005e2618005a2618, 0x5a861800568618005e661800526618, 0x564818005e2818005a2818005aa618, 0x568818005e681800526818005e4818, 0x5e2918005a2918005aa818005a8818, 0x5e691800526918005e491800564918, 0x5ab418005aa918005a891800568918, 0x5e452000564520005e2520005a2520, 0x5a852000568520005e652000526520, 0x564720005e2720005a2720005aa520, 0x568720005e672000526720005e4720, 0x5e2920005a2920005aa720005a8720, 0x5e692000526920005e492000564920, 0x5ab420005aa920005a892000568920, 0x5e462800564628005e2628005a2628, 0x5a862800568628005e662800526628, 0x564828005e2828005a2828005aa628, 0x568828005e682800526828005e4828, 0x5a2730005ab428005aa828005a8828, 0x526730005e473000564730005e2730, 0x5aa730005a873000568730005e6730, 0x5ab448005ab440005ab438005ab430, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xa9462010a1462010994620109146201, 0x9c46201094462010b9462010b146201, 0xacc62010b4862010ac462010a446201, 0xbd862010bd462010bd062010b4c6201, 0xa188201099882010918820108988201, 0xa4482010b9882010b1882010a988201, 0xbd482010bd082010b4c82010b488201, 0xa44a20109c4a2010944a2010bd88201, 0xbd0a2010b4ca2010b48a2010ac4a201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xb4cc2010b48c2010ac4c2010a44c201, 0x9ca22010bd8c2010bd4c2010bd0c201, 0x9c883010b4e42010ace22010a4a2201, 0xbd083010b4c83010b4883010a488301, 0x99ca301091ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xb4ca3010b48a3010a48a3010944a301, 0x944e3010bd8a3010bd4a3010bd0a301, 0x9c8e3010ac4e3010a44e30109c4e301, 0xbd0e3010b4ce3010acce3010b48e301, 0xa4a230109ca23010bd8e3010bd4e301, 0x9a0c4010920c4010b4e43010ace2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb4cc4010accc4010b48c4010ac4c401, 0xac504010bd8c4010bd4c4010bd0c401, 0xacd04010b4904010a49040109c90401, 0xbd904010bd504010bd104010b4d0401, 0xa24e5010924e50108a4e5010b4e4401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xbd0e5010b4ce5010b48e5010a48e501, 0xa452501094525010bd8e5010bd4e501, 0xacd25010b4925010a4925010ac52501, 0x9ca25010bd925010bd525010bd12501, 0x8a506010b4e45010ace25010a4a2501, 0xaa506010a25060109a5060109250601, 0xa45060109c506010ba506010b250601, 0xb4906010a49060109c906010ac50601, 0xbd506010bd106010b4d06010acd0601, 0xac526010a45260109c5260109452601, 0xacd26010b4926010a49260109c92601, 0xbd926010bd526010bd126010b4d2601, 0xb4e46010ace26010a4a260109ca2601, 0xa25070109a507010925070108a50701, 0x94507010ba507010b2507010aa50701, 0x9c907010ac507010a45070109c50701, 0xb4d07010acd07010b4907010a490701, 0x94527010bd907010bd507010bd10701, 0x9c927010ac527010a45270109c52701, 0xb4d27010acd27010b4927010a492701, 0x9ca27010bd927010bd527010bd12701, 0x94528010b4e47010ace27010a4a2701, 0x9c928010ac528010a45280109c52801, 0xb4d28010acd28010b4928010a492801, 0x9ca28010bd928010bd528010bd12801, 0x9ca29010b4e48010ace28010a4a2801, 0x40b4e49010ace29010a4a2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0x11c00000114000000c4000000b4, 0x14c0000013c0000013400000124, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x22400000204000001f4000001dc, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x674000005fc000005ec000005e4, 0x6c4000006bc0000069c00000684, 0x7ac000007940000078400000774, 0x8a40000089c00000894000007bc, 0x8c4000008bc000008b4000008ac, 0x904000008f4000008ec000008dc, 0x92c0000091c000009140000090c, 0x9a4000009940000094400000934, 0x9e4000009cc000009b4000009ac, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xaf400000aec00000adc00000acc, 0xbb400000b3400000b2c00000b14, 0xbec00000bd400000bcc00000bc4, 0xc2c00000c1c00000c1400000c04, 0xcec00000ce400000cdc00000cd4, 0xd2c00000d1400000d0c00000cfc, 0xd8400000d7c00000d6400000d44, 0xdf400000dec00000de400000dd4, 0xe3c00000e2400000e0c00000e04, 0xe7c00000e6c00000e6400000e5c, 0xef400000e9400000e8c00000e84, 0xf3400000f1c00000f0c00000efc, 0xf9c00000f8400000f6400000f4c, 0xfa4]
private def c_0_0 : List Nat := [0x228aa09c30441f6001af7cd876f1bf5d9334446e7d4005bd715cc795d1756fc006fdbe711cd715ce6f1f46e9686f000589c6591667d0007c9615880058562584007c9be6f8007c9887cc00581851e5f2, 0x29caa08df8001af7cd874a5bc6fd76679a168da569da86a9ab7d9ac7dd33445f508d492280c1c8a97d8000402c229f7001af7cd874a5bc6fd76679a168da569da86a8d434cc87d5f6041585642e7d800, 0x1af6e9bb4c9f361d9c0ac34439f5001605842258d9c001f267133001af7cd876f1bf5d9f62c4872c1f94cc144c80c0294a4c8007d9af7cd876f1bf5d8877e4a72c5337d40c5253300199229f87e400, 0xa885800007c99b66c004c9af7cd877f9ff18c5a371fe001f20f9ff001af7cd875d9bf7d5ba6edfb4c9fc31dfd7f80008433435fd000620a8c77f0004c9af7cd877d9fa7ec001885936dfa001f20f5f6, 0x269f68084d3ca040000a081af7cd87675324cdc36e99a708a866dc11c1c0805be129bd269f68084d3ca03001f213e02000d925014804004c9af7cd876e9626ed637ee007f5f531dff18c5a371f500016, 0x24114be0a0001a148361fe090007081e0700207059fd2fc738210d80a070009636c16820002b08508607001f26e206001f26ce05001af7cd876e8200500a80d766fdbb810d91c0ac16421216030004a, 0x2901e840003a89b1a01e4060f0006a114ec838008345a4945e1c4262f20d0010461880178224960d0020c124f34bd2d120e441067108e83900018c3e390e40007f0b5563ac5183000144190d47d82c00, 0x83c0040d072981683c203b15b290561995583c00839032981683cec162120009c2945155a0e40ca683c43404a407a11001e4825e579e0a82ce40402c1f48423c480b546438491be0d8390329a0f10d01, 0x482e2308c00008064f14b4103750729816080ec56d1426ca419858105131d45d37cdd0006a1ae0e3b1144143d18459374dd000091247f25c6f83611020193c5560421283c6a1acec451050f461164dd, 0x3a8df000081209c374002ec091247f25c6f8360f3749c294481452d838c3230583b03237c8c000df099250886d32cdf0007f25cbb1be0d294ea26c6830830230df098384288c000ce354710892537c00, 0x983849ca85790a50c2e3a9390284a2a475484e013d070013a4bc5225c7f144f1838df41cc3414c28345e0f05a665632456134c8a0e10a0b8ea160ec2741637c003e8a68360d000f82900d8340010c68, 0x990a37c00600bb6448c4bc520687f25cdd4e8df2701904107088c134cd45bd715cc260e0795d15e429750b976565775f9795f08c0012f6649141c34585904fd63639876358962907001992452f34cd4, 0x2ed6167d630ad044146b30c2a56c67218c00260e000192ec0841e0d518520687f25c2241c00024491fc9708a0d000192ec08230c134d6f5c5731e5745d57637d46024491b49741c001481a1fc970bc38, 0x107230bb304d33516f37c792283c30c3d448f318c3e2e82f5620a3749c5185130400024491fc971bc264a125165120008c2ec080652d3c41041e0e34cdf518091247f25c2f1bc2644907001992459e, 0x104414a119c6b56d5830c2a83c005811223c7f218520f9044158628467108b21acd830c5e1743c488ad3401b0292b83800618a1284005802b711c5735c67382263c3425cf30f987621896398a63112, 0x71dc861dca725ca000c85bc471e60a0020e7920982de579e0a83e0c558400b486794000402c1908483c00840bb230c141c091260d1fd996782b67e0e000c141c8c6460e0441a3ce0f18dc4560b204d07, 0x84973001e5839ca1fc97830d35bd715cc800bc261e5745d60f37e125c4003ce104952716d0229419848005d86d8400018c655620f0002b089c467d9e8300010052218f31260a5802b11dc471529621c6, 0x4bdca170401fe13494221696f201ca0005e1c4262f213001714bde5838865cd8620187580226219e11d9f8441940956191e77986f495261c4262f0d61742a404a055cec050563a9ca00086670d36fc26, 0x334a90e87548617000803f43485800098d634d600899c0d199679083b9a00a9a43b1a5119a64eda91c5aa52c6f85400171aa8519967925098d36703467da9681a6691a5850000885a5bc80850005c60e, 0x84176429770b9793a9398603f3ac9c190195655e5f97c72800294f90204c798eb79c108600079571728521fe1583a146652549c5b294193c408799e7040eb8599c34cd40e10a0b8ea130584b09d03820, 0x171069e58381179de6024f3101ca85c0f18cb22018704d600ad8856c2a348ba11a18001c4560b204e170001902146728005c5ca3710e149710017179580839ca1487f8521585c2234cd45bc806fc38, 0x799e786c19041565c4004bc07438b202d4b520cc1b59e244aa118473b21b099251705b4088428451670eb350770e55586c002ea1a3508a0f21b0021967e1a0016052d48118472e8ec0aa19000076bc07, 0x5595e470982a07152c463b0161dc9a554ea14c98000074386d2444702d4b118ec05877259551d41b2a49800156438075214902c7124c4b128ea1dc1455cec4d89813c764fc4b0020e7957106a184bc09, 0x1f4e0000f150c5306ca91d45f380830942733898000bb86c4b0001a43807024195581012c6d244472600302c712a003000915594b118ec05877259553a9351d87350ca900c1b26803000074386d24447, 0x244002c8141a0f52f4a00fc2e2e488581618304658ce31b091001601e4790001302d3412c0001c090690e00cb202d4b5206d244aa11c463b04b82d561dd553a8981d9353802c21003000642ecf50b043, 0x14c98001345214b244763c543338980bcb82e42e0dc3f364f4094672a1011b45f48c91000f150cce0bcb90fc433d067404c50dc98001345214b2c93505091408672089f0b863225c55a160585c659964, 0x26161338ba0c83c36d601b10258c6727c9100079584ba0c8db0842958d1c27c3319d033146b580001e4460ae0c714e37186c3380052d481e4464d0b22202f2e8320f0db2e089050204d49a1d87350d0b, 0x2ca082684a364701d4a848c6d798001b4712a1e50007911cb2118ce8206c2a07148c75384a9050204d49a129600010c4b47403896338001e4b252d48118914312d1d00e258910014b52079118474d091, 0xc4bf2b000771df779de000ac1c135838bd3c0370c48d2b0001746928e0e000e14885679c00795604d87911cb20587756535799e7490ac1c0e1488567980048c7538522158f218462110f12800c79c00, 0x185023a153400673a0002c8531ec9a0dc20224a920c211a4ba5642b3a00048c792b0753852279c583c8610f50227c6754ce814cac0012d48d361e4b24904f769e15794f781e72b072081357788022462, 0xa8560e8cb008020007962187525304312d1d872031362a4625d8bf6fc2a3a0002447911d604d9e548de64b4ac38c75385223a0f63c8bf0e8020cc2a53ce1000792c880224200309a28cbd0080200075, 0x2c8e84c0796218718d0252491008768044d12a084009356c7113d2318402000794fd0313cb21ec932682f1c42031d232a4210a4cb13c0005877268d91290000079621874c136188773d8f22fcd942c32, 0x7380f000b21e4632009f0ac6756c2a348460387e13c001e5306206361c0f0000f710030001a5c5e3024076e4030444b2c8191e49138530525b06e98861c021c0a85d9bf6c9bb6cdb86d1b76d5b600800, 0x3c1356d5818c8061c2b0a988348462e87e101044150710a0b2dcd85185e1747648d22340740dd244ad53078772a53544c05008003cd2f2c8197294603c4f73558564672082f0b8d01d80c51cd222433, 0x4110541c6710a0b56cd85182a1785d240d248d222b4740792420800014021247f25cdd0ac6d1bc804952618c261c4d3220bc82c5d50ca44041b03c0000a09148df1fcd30ac050001a0092f3cc1100c79, 0x3309100005008f31946364504415072011219e0b1fd46108d81785d488ad23d5306cb21ec0c0dcd023c000402c23c8f000050080f208f37286518d9141c8044a0b23ce40b00f000023cc632002b1fc40, 0x32482000051e4025c5e303c8f208471fc970ac6d2006324e0b090e1495260987152d342f0461749d2900d0493503c002ed7324c0003c051e40223c471fc970b4910ac6d2ed25201bf1721223c0009871, 0xb53020800200790083e1fc971699e421a168da569da86a824170c103c001e4020140f6218718c863cc2b6fd765e17a5ed7c5f9806060b6090260c8225d231245b52149495261c005000f321a1209871, 0x725876258a6318e63d91649938348f1fc978300500052100f323c006c1d26c4820000503c8203c0020a0937cd320800201bf01479008863cc8225e1067908685a3695a76a1aa1bc2424c820004982847, 0x6fc26841274945c16d0230400008510649c24c004bc021fcdc3746f495260987184cbc8445d064a44055650c1406cea1ec531ec001e5da785de7800f0007900805715cd03dc6739c773dc874482731cb, 0x330524392f11db06c59c0f886330001e561014025c5e33707f6702261d9e5958867d675a56a03c344bc7b24cc1090c94952641105174cc000245b16e5b4c9000bb30422245274945b171023040034c80, 0x320001180e274e10009d2983d0f4001e405330806fc02374df24cdc4be101ecc109125498261c61352d482f2111185d274a40807b000524392f840471260a520241c52537c001fc860f8dd000051e402, 0x330806fcdd37cdc24c7b8248c350d3856140e10a0b8ea0f4c84e4e1390163b13b13405000a52703f390003ad3a130e1000792003d350d34282e481bf8412516c6f294f1320e1334202a4721d52c4843a, 0x6189e088a7170246799f61d882c4b0148343902022c9d0a8461e46f2454b49d1a0285b06e164b051050eb1ec003b13b118790010e25c5201400008055bd8561999711d9374220d02b43802000021e405, 0xf8f311c49521490283e0020c5bc806fc870903629c5a840f31ec00008051ed6f201bf21c240d8a74be1001400014026702261987278a72c5880905c1ed2f11c6f390c11441d3ad550507b0000567002, 0x348ba330df001f2118cc00186200c03cc2b0d1e97a093001f223c47230007c8020147f218dd1018627805000020147b25c520f82b711c5735c671dce721cf744827304772c8f7249e014005bc802c0b1, 0x1910641c007c802279876208c2c4b0014dc04d2b0701b489014003f17ce240000408c641851174e236027104b8400000815856c2b0a8b922c850d4f1030f04b0693a000619877cc8024c655615b0ac2a, 0x2308002d2b0701b3a0651187b0ac2d488e27348b1d5ce490333a0007c8022c00502c9e61d88230802c5001b59e29d9f1bd4b8644b118132e92b0a81c06cdb3a50141c3f14502118002e43c0a4b836841, 0x3c4e800002618b02c40504c9e61df3230df02d2b06c1c200e840065190465682b118006189e37d877cc805615b0ac2a2e8cc2fc6b1a8fc36a0216c6129d241b50000002618b1284202c00504c9e61df3, 0x370b12c0050fc513a0a13c40c37d2f1e539070121dd5337c007c8791e400619877ccb02000b1b59e29e1a09216304df001860089e61df3230b00141337c0b4ac1c1183f144e84084b194460003f12051, 0xa8852fc0d118002c00b1b59e29d9f1bc5b865270909141c003718661df32c4b0200a10810002c6d678a767c6f8654b090cc22cec0a90000014080794e40c3c4be0d43222d00001860089e61df323046, 0x520b9330ec2e8324000011c49520df001f211c47000460092f23cdc230df6108f0008c21c363005c168a737c005899c58cc01688c000050098620187278b17cc8c118dc37ceb4006441c791dc6a56539, 0x58c5a670ec7da0231d0d08513001f2745120008f0140201cb002cdf1183f41d07000072c00b370eb191005899c41d632e5481686f448ec451f6084c741c001a83231d12000eb371bf21e1029c6f0914b, 0x712b5780b300340d8873a000118050088f01cb002cdf37107208513a14b520cc1b4ec58ca75885c21c242e8c60c8234308f000dc3ad005899c58cb91686d6e8826ed1273dcd44c32188c72080037162, 0x56d210002317ca748a1048000589635916641c2b2e5fc4e1140843c434db2e0333304d4f907000ba31df6450005a13141c0000cb004cc03cc36070870d02b535000004623c05008032c01383c3f14502, 0x17c62408a20d4201f4ab000460140223c032c01383ce84000b2acdf23c0000cb004e0f4000b4ac1c2c41b405076fc874847b0b4e24884b17c75408351f4be0806e2acab001012e5140d502480da19032, 0x2c48f1190002cdf4ac1c06d012ac51408431aca240c203a07b450b80f08a5883358dda1b5db1ec0048d2217ce8000b02c52b06d01205076fcab2e4354086b480a2254202ac00404811ec2d3892256d58, 0x228d508025289107d85938c5a144001a014211070012b52c1c06c76514f4000815615a0b1cd7fcb12c00b4ac1c06cab48d221d52438df6808a273820228ab0005a29d0f1bc5e3d0ab00005008032c013, 0x440750a060444bd0280c1ccbe1a8ec4ec475287b0015a051100a0602f40a030732f9381a87b0000223c811180500cb02c4131edff18dc55615a0b42c2e4512acd1120f4028f5341495a1074b01b429f4, 0xf83e000510088f20446710b16f1bf1ecab29df808d110b0145647b001762acab000512ad2f43a102ac001440223c81118520d8dc1686d300ab001bc7107b2287b001c42c4b0080a27d8961f8591ec12, 0x2319c1b40b8654a2084800800008460f8ab6fc8f3d0f52c051014524bc0b37c52001705c8f5001f25d0f4001f25d48f0007b1440223c811199958cb15883e7e420289f6188ec0f800008520f83e001f2, 0x128468084d3c8460016258c10820ed0860d1f88c058ad56c133710e014460016258c1081e01810167f4bf134e700a0d5481f51834014ba0f8007c8500140000805118511ec3e2adbf23cf43d4b0148dc, 0x290977fc4d001393e067134002147e7d8460014a6bdf361e030f9bf32c895d8a91c02749c3e001af52a032c5327cd876e9b0589b26ed63815b46d5b66de066e5fb0f846801fd2fc738210d8083e00201, 0x61dbf32cca5d83c118202a44d0f80032c3e329af7cd876fd7609d27094d30b0304b0393c43c5254a4c8b1135f61886b39c504e4f818c4d0000912450000024246f1249712400214c40585d56c4d02471, 0x1497c5f83e04008601494a80c064362a5231c87b001326bdf361c637d5bf5d83e144c0148100214912c0c220a8224a909452000b12c0140301302d2c4ac1b148007c8dd144003710e0144d0003e6bdf3, 0x500c149395246f1480021ca70908f001326bdf361df56fd765e17a5ec3e134521ecb121cb029c820500c1192c524ca0e81b0746e57d230d87b000b121c207e482001326bdf361df56fd765e17a5ec4d, 0x49827148006bcb21d8522a87b1c80a4994b1b852000aa2a4721ec006bdf361dba5d9fb6fcbf3c9bb0cc52001af7cd877d5bf0f9761480852149030a91c87049c3e0007b6bdf361df56fd760f8b129c8f, 0x7cd87675324cdfe6699b0f8ab21df90f8006bdf361d9d4c9337f99a66c3e148cb2a9ba70dc2705c06f9bd6fd785e97c5f98008df71ecab0010935c021ec00149496bdf361d9d4c933668aa66c6e228ca, 0x3e6bdba7cd87675324cdfe6699b70dc2705c06f9bd2c48729c827e4462ad493283c354cb1b927430da0941d1210b264318084e4b84e001fe6bdf361d9d4c9336699b21df92c0b10300a528ab001af, 0x440555cf4001af6e9f361d9d4c9337f99a66dc3709c1701be6f5bf5e17a5f17e139800f8240b51837c006bdf361d9d4c9337f99a66ccb528a92247009d2737400139fe6bc0852149030a91c87049cab, 0x8cdf4a8f409038488dd0004e6bdf361c512e0097fcc03d0006bdba7cd87675324cdfe6699b70dc2705c06f9bd37cb83d0057fd03188df0004e6bdba7cd87675324cdfe6699b70dc2705c06f9bd144b8, 0x2ad2d32cdd328390f0f0118202a42749c25174c47d862180db0f8001383e2ad2d065af7cd87675324cdfe6699b32d4a6e9c3709c1701be6f5bf5e17a5f17e600dd0800a07446220a88103c0ec7057d26, 0x328000f9f6330bf2ac002c8b0040520007b4d46f138006bdf36e9876753270d337f99a7099b705bf701786f97a6f57c5f84e6003e2a85222823529254987009cca0f8000f9af7cd87675324cdfe6699b, 0xec008dc1dc323a8ba1f99c5bdbf350ca5d97732d795657b5f17e32c00671bf358261dc0216a104bd390e11d32c643e476130cd2546e32c00008ef30c6a3e46e1209532c002c8aa09ca942c1b0795f, 0x3e1b599148102c4a70801b1bd4052c02330993d0000f8473704e3a86d664aa374e01906f29d260245f1fd052f59c37ce00008a2a82737c000f8473706d664a1211630b162350870f1802acb632cdd, 0x3e3b2023312e3d4000f8473706d6644e1dcec3312e304e037468191052f4f02ac3a13800050102c4e00007b4d86f304000f8473706d6652c13852380f40400b2c4a71fc1d06c6f23c243055e0d04e, 0x4248a308000a99f424000f8dd190473706d664aa380ea3b12e160561f50b0b02717cc2308000f8473706d664773b0f533108304e0374681910541c8a0b030350e0000dc5899c58c5a1b5fc6e9136ed07, 0x2a8c21ed591bd2a008dd2848441c233503c2acb630800664aa16d0d2ec23374000f847380ea3706d37464308cc3b06a4342c0c8c3308006648a1f56210d634150d0003e374473706d6659e3086a2fc32, 0x1b4c152c6a1c4f649c5b304001ec6f374f12f8f10003e1ec6f4a86d434230d5273c4711d94b3c4001ec6f4a8021e8193c476304cd0c90d0003e1b599030762a54b1c87149cdd0003e11ce03a8dc1b599, 0x1906a288c10002c0c88b304005bd86230520003e11cdc1b599138e03a8c212852040b129c0a1bcf452d0b330738204e0003e1b5991ec6f4a802374f1304cc820ed1cc4a42ca914c1d50c4a0003e1ec6f, 0xa8b30009d354ea4bd3930838098f40081a264f4000f10e91d350243d0005755f808345bc800144d3b077544e00991d0908704180228cb0c8b63c40034cd50b0e0000b93444c30800058102c40c304be, 0x348a00d2163f01d110000f84e1e4774e4dc148c11ecea058b3434323488b090b3000522c40c1dcc15647b2f8c21a82480087434000f84e1e4162cc774e4dc4bccc820992747e1cc6c0081c0c91057cf4, 0x2c4f40003e1392f1e4dc1dc163a939148c1564b3110320a8c2200d518838434cc274f40695f2cc000f8dc138791dd393a832308d50992f0e052200f23e8f416a024690d0003e058462147e2006a33044, 0x3980f3f402545e2074b1110000f8771392f2cc0576539305591ec163d080434627fd173e873332083d000015d9200d5189ff300a60903821d5c0690d0003e1ddd9305590aa0003c441a8e62f802031e2, 0x8045306c9a110000f86c4e47342ca90750d0003e2147e42208764b12a4100a0e72240203de23d000821d9080b12a4101d4e74700207d52214000f84e4bcb3015d91dc164e4c1564f40c846214442006a, 0x1e0b30003e3300d2587e1b0326788a424850003e1104e4bc794ec05331d936cb21b0aa1d51b2a41b57878550124e4d9034551f87d0a47d0003e1392f2cc05764444eccc8206c214f405139434735790b, 0x2c84e1f4774e40a214b342d4e4419e2a8fc189a22fda00c88a21400284fc17cfc0003e1f477110b213939028852cd4e62cf461d8a43510001f26250d0007d13862364fa3d0007fc5a370d90001b57944, 0x8362d86a0006a1ddbc5648a7dc640c8c31a8002147d1dc441392f3f18b440d93d0c06f1595388a380890e039578f40003e61d8a43510000aa2a4fc284a017cfc0010867862688bf68032228fc00044, 0xc8000b0241ecfc0003e30832348ba330f90003e014474bc85000442146a2a8a93d16258ca12805f1a8002a48937cf40003e1387d1dd393d076330852c4444bd8b440d9300f91a97b5e5776fc2a03de2, 0x5581f284aa17cc2000324e4ea3847d000853d4321104e0c43c4e4ea3086a0003e348ba3304e000b8384d0110001383276452134320004e1f4774e4444bc6a134853a8f90d080228322acfc21d802d8cb, 0x1e98045c007c9ee44c007c9eb3f0000f9d96f19c03d0e0d91e571e22c4b006cf90003e6188061c224344d6298b32c008087e05c152a4c22008937c1f430ce09cbf354620b95a30800664a91359c0d0a0, 0x765e83e5bf5dd795edea3f1ec7b5137bdf045c6d4bc364795c7c4b12c01b3e400764dc439170d8387c4d52c52045c007114c5715d0b01b53cb207520001bc6fc057fd5c421290097711d793017d0d97f, 0x354880b01b4e8eb2249445c4c484000f92f0d83c0e50c08c27499176188061c344358b62917001264e52f118ab364f81e40557037150b745c000f9263707905469250bf1b128098c42dc411e4000f8cb, 0x81a2d89c1609c0003e1b40e020bf3354b1a459090f81ecf94a0703e4000f82d32cf91359c1b52f0d8054792157d1d1e202098d50b0eb4312e07846258293e4004e96f2249445c4c4b8000b52f5bc38, 0x2308c000d64bc8c4e8c00e0d412026428393342e4b076230000f87e32cd91b53a3e52f05494384f81e424270d6478790005a479bf352104bd3a300380995c428050b8eb3a9391311e001bc671fc47800, 0x498261d4d54303b1c0000fa021347e054172c4c232cd91b4224bd3a224053acf92c88a1e42743078230240d51e2fc69164a43e1283781c1c09c500170003e4e86c1d8de5049c478003ad3a1209c000b6, 0x57c1c1e48926c311604c2dd173c069104c4148000f8120555a27462330f21e4000e0264282e57cd40d8700003e8084d05c310cc705bc80224d91b4152586c164fa05c00666020c433224d40542425925, 0x214f51343205cc9414ff1a4700003e214f50c4d6134521b5990c880354462ac15208ba2a4f405c2409d25430710e41933cbc47c73174f01a8000c8853acf51352f4e8521a8342007d05c7034cd522036, 0x4ad3d04c473709b000c021807014dc450ba61e027cccc1f4b004c0b0712b23000068095087d001f2638790003e214f50c44d1486d6659e3586a5899f58d6559d695a8701fcba330cf7940b1a8005ac02, 0x270210cce34915f3301c508b08349c00002619877ccc011c86660806519526d972e8c7808cc57d42834b12c01b07122405241809c001f26589b000c0218072309b2c01a0253c4a847044dc2300002c1c, 0x32c003008601c47451874358a2e8cc808c76306d1e48c3709c63d24308c92c8b0024116454235c194092316c9c0000702d4b5100906cb13240048901180c20018661df33004721998201946549b65c02, 0x17103404691a8000f89c2e8cc2acbf1a445415061705e494c2000c02180711d142e8808089c678c267c9c000c02180711d14201622e8cc31d6559d695a8cb024b029cc91bc8c490c230800508cd0096b, 0xfcdf000583385507d2c47c7337c000f86d66505670cb495261c42637ccf358d5338390d4fe364001bc242eccb0003255955154c20003e134521b432214eb3d4311a82e308170990a494380dc6f090bb, 0x3e0c8853ac6a3a8581f84d1486d665252a06f0905c358cd2d80237d5f5000b2941f338f8000380dd5537c000f8581b4240d92549871098bc3545d0f0d91f8cf37cd9001261619937caa32875210de, 0x1b4780790c4b496274751d12645d4b02de51d000135391bd170003e5bceb3a8f9224803844c1b52d1e03b42c8a354be08043258731d527444261c462314f7178f70003a0f12c42c8a130284b49607cf9, 0x1b409068ef3e5412f47810d0c338840a4f90004c1cd2d4983b170be314433e4004bc053d4440e8314b0ea384e10003e8084d1b52f30005168ba618800ccf70003e3acf50cd6f8084d3a8f9224f74e52c, 0x1714128819110003d47405c312e0eb10c69808335bc8905496384f713556430181d429498c61bc5c3d8180003e014eb808f51347f2e8180c4332e0442246d054963e4b0264a70700b0086f500180003e, 0x3dce1144b822415258181312d0ec8a2f843314441bc5c3bc020649906000494a7498710247352c44000743d4335bc312241505cb820051384f73ac4d2f46910c181e03b228c6110a702419504180006f, 0x1fcba424180f0d53215f0081a264821a800664370710b2a025320000f832214eb1a8ea3084d1486d6643423cd934e1537d2549ccb16e143e0180f15f2281a064c81d0000cd6f20202134f53ac7405c31, 0x371bc710bb350d317037451550f02e229585681037c007108f025aa09091350d343c370e02e554d9001990c8021d01a558190d48a32c0066499208740003e134521b59967832214eb3d46a3a85830874, 0x554140495a364006f0dc6fe10421c4679a168da569da8364096a9ab37c1a070ef4a8b2171ae041146b5113505b0f0c636400421bc7119e685a3695a76a1aa6acdf6b1ad7dd5644423228193bdae37c00, 0x2e909350cb0608057c91188ff2255630903154151709629c4402541364006f1bf37210421c4679a168da569da83647f23daa1bc24244d434d0f0dc380b955244006f1bf37210710d92c4872c01b7e41c, 0x1e2020790c2587532c005bc3806c88268000f86a134521b59967832214eb3d47f2e0582e90906080224d432d5f244623641c2c8a80809a28c5e104c5060000f84d1486d2147f0c8eb1a8b8160f56659e, 0x364ff40d251708300071098bc2dc41364000f86d664342008f224d40907b495261c42684ccb2f088174fe3643d080aa39075378cb001f20f43d0000907140364000d8242691d32c260b0d532c0057d5c, 0x214eb1604d1486d6659e3d56267d0941d65155675a96920c002d96b154000f832214eb160181a84d1486d6659e3d4cb558c21541720c152589d1f90923cd40242450444110000f86d6659e2248342469, 0x1c0000f86a1107c214f53a8150603205c4d1486d6659e3ac022d4240d92529d5684c1923c3540d092107e114830003e0606a134521b432110833508f0d956110006648f350190d48a23c000f84400832, 0x60000f832134853d4521b5991a818110ea05c8357c70200d424424189253ca133310332c170003e20c6a1107c214f53a8150603205c4d1486d6659e5899f425075947e59ccc5a5425a86f1c12535826, 0x3e05d5c575d9420187880f110804643209051148891a8375588807052000370e4d51a8000f8174655c575d9420187880f110240c81b2c81d4312d08c083bc5c16cc614800350d30dc44000b12c01b, 0x5715d061e27c5e17c0521a8806fd775e57b7a9ef3f1137b1ed148007706a1c0831a8007c9e020c007c9de1c0007c9dd1a8000f8177655c57418788324211903c80110523710e460477fc23300d50e052, 0x1e5a65a9906a56b1c08120c19430fd16c81000aa2845b20c0029daa20400205911c0000f8224bd0e1b4220003e1480205dd97a1e962d1058964599695a96b0685108838370b4150220003e05dd97a1da]
private def c_0_1 : List Nat := [0x52008177643208880214d434c8f0f08a065560683814422000ab2d88f0001776480148322115606435228850001a0d8512100008881088000f817421d96785200832589a058d65441a459d8d69569, 0x817765e80887a5acb4589e95a9692451062d6559c220003e2d162148020887a05dd92c09158d2f4386d244000f852008221e817764b00c8802452f4395611c6d3ac7415ccc7d8f22d0000d81c14491, 0x17148025ac910c8225783576485228b1264202140005c520096b24432689d967908680851d0b40003e05c2257832331f63c8573ac477fcfa0c8000f9d97a080441627a58b5a9655a567244000f852, 0x568510bc22000177645200822578851e8190c880228d423c3c05c00148022147a05dd97a1e92058b4403223c2a084db0c8001480205dd97a16b244b4215627a5643096632c850003e5a4cb0003e5a8c2, 0x4d53481085000171ec7a0c86323c3c0bc2e144c0318e6024bb4a93516c190690c48c4a1280020485204000f979214000f977204001497c5f8520017b148520017d5fc5200022565580b8320001704011, 0x49d0a17c442f92c1c872000b4014f32ec000f8472d00005d6f201bf1e980350d323c3c228321488118c4a56c620c4e621416080a909527428445452c064724b485000a6214f3068c854085000170244b, 0x71024045f1c80005cd45bca90a0d30943c200511c82f0c5161c80005d6f201bf1e980350d323c3c228321488118c85044510bcbb25c3d0982049ca91c8750c5162140005cd35bc801442f350a929025, 0x171e96f2008f214726fd80350d30f08a0c852204630444a56ce50c4e63082546c1d14d5e1280005c11468a8070f30244b3080005d6f201bf600d434c3c228321488118ca90951a49ca81115d06472, 0x12d7b024811d085000171296f200510b47b090972d0bb3cc365715d0e054268d53b4892ac3c1c80005d6f201bf1e8d434c8f6003c2283218c52204851c820128512983d7d8b4258f30a03846d5e0744a, 0x8d1c308005750146c354091c17ca6000175bc80070382c0c0210110252a268001c84a5bcd52201c3cc850f08906d5d40435408e823d1c46c5f214000f86d23c0005cb41c8131296f201bf2ad140b558, 0x5ca20247412d343d81932cd90003e580cb0003e11c97024114a874000e248c1d15d5d1d01907400318c52e4b810cc8000f35bc806fcc22048f5ed200d52353c230b07b3080005ca60601b044b21ec1d, 0x201140f08a318b91ac4340cc2044b124820264a215c6416d0c15c003982e0c55b3080005d6f224851c84a201bf3ccb43088a080c80b42f1ed5b560241897b40c81074d916cbe4086e12d2a2c01907400, 0x1d08406553214710003e79885000171c84a5bc1d5795c0d48a065002c01302d2b0740005c721296f201bf2149a3cc1d0dd0115c2d0bc7b560245ed2220425299272a05f12cbe1b81d000173ccb41c96f, 0x8c094a88406523430a8260840003e794a800017074bb1c84a5bc80228d52982f04cc0320b92c02e04409399354a84c210194b5432144c000171c4f33002d0d9502980005d2b4296f2007102cb004409, 0x450c248232480005c7b12c231bd232680005cb22c0110247b4a93408c192a123260005bc1c268881300005c1d2ec721296f130844aca62c80b3ccc00b43654036000175bc8004cb22c0880442f1ecc0, 0x2c4180115126415010007c8040100005c4a1c836130f35bc1d2ec84260922009a56d5812c62025038081f2649a00017128720d84c3cd6f074bb21098248800b411450b10ec2040c997d89a000172682c, 0x1301d2ed6f0b4113201815d0115c0005c4a1c836130f3074bb5bc80210982489a0102c0b411569147e43b40df67e804000172684a1c836130f35bc1d2ec84260920d4801ed5b3955812c231880925503, 0x248e72600912d2a0650226846258a63202f091584d123188cb16cf6010000dc310a10b298005bc80080162250c3383216c623d89a000b12642026000212027d8f2248000f8cc2100005c043544a1c836, 0x1300005c1d5bc8001063228d5260200c8890d80005d6f2000418dff1284627499258111ee175615939c1319c311dca3224591a5112f4231840c2f81d000171296f20072074bb0d84c3cc04228d515c7b, 0x60610003e75457001f2750360003e74c23000175bc80010637fc4a0d81d2243c2e82d1ed58564e708c2419c2f1dd1138cc41641d000170d81d5bc8001063128202c84c0b02d5685104c1d0015856412, 0x100005c4a3556f228800749201063421cd7411208c3615dd675df60806208865288220004c760b01880005d6f200047fc63074924205a25c847d8f22ac4a0f03b2255e53c2c18617128000515953810, 0x11cdc660806519526d970843338d243307d2c01302c1c4ac2200017010025bc801ed585654c0b8d3220131442425dff2ec1d000175bc80011ff18dcd07492421d01691225c230d857759d7088b1045d8, 0x1ed511dd5b0bc2e134d40902e0003e4bd5511c773b1578084a0016f35488381511dc3056c89048360003e0b42b831c4715bc719874358a6307963c701946424ca111c7425cb10882022c230018661df3, 0x2295a0c0101102e428ad0981d0015d041550d0f10d838040005450b574230d8100e02e040000bd0a540250b4d40b8000f95d1296f2002e0b4d421c110408a0c03c42c4609cca2b85a1b4f3040000d95d, 0x2c0135682c228201181438004008320dc6142c920a2080c80057d0a0e82542c3200017074040096f2002d21cd434c320bc8a5683c0c046040440795f0400005c040096f200b12241d044510b4d30c82f, 0x344460a467444a31640a000170756f20010144112c08704d5a0b08a0c8341c52b3400a0280005c1d5bc8004051044b004d5a21c2c22814184182490b4b2083040a1cd380d00005d6f2001d0405104487, 0x17010024a87b5bc80028630401304851125510bcf306cd357005090970400005c040092a5bc80028632c0881402f3001000017010025bc800740a561591314c4a8b22c08824850020140802f258c0, 0x18c04008b22c0200443d144bb0b55c574440480005d6f2000a18c040092a04150048b022050300f30e01000017010020415056d2a1ed6f2000a18c1b57551248bb054772741c3cc0b1bd371206e38812, 0x1441c40410044040095d2ed143009208082229fa23d030c83b3a03400103408c60ec32000175bc8002863010020481b574bb248100b487350d304438275010808a294e40f06b30c1d000170416f2000a, 0x144c0450110700b21d010d0960c829318b91ac3f2881d000020b0294dcda0304850429000172596f2005104487028630108a7e42c0a5fa0d8da0c83f0c800289f6164960d80005c1206d6f2000a18c1d, 0x1515c0480005d6f200100481d04c510b42f34c1000017048105bc8002863010020755c4292b2ec290b48734c11098970740005d6f2000a18c513000b0a40005c120416f2000a18c040081b574922ec1d, 0x481d0b580148813d0a90942e495270dc3809c5f3ccbe1d06f375410480005c2f5bc102c48002863010024a950140383cc1d000175bc10224b12000a18c04008d33542d0f07b4a8ab2dc24140973ccbb, 0x88120003e27010000045880a0016f0100400017200040080a18c102c412144c0044504a804000175bc102c4800286301002048114a81d140883cc13071500480005d6f040892c48002863010026fca4, 0x3008601dda2310e31cb22c0090452a0081935d5e409231ac5b31501414374508811ddb09800010c02d12a0081d0a9fc2e810244845accd090004a80239d362101d00017010c000dc5735bc719ce23c10, 0x1ec03300120906f024b004d5b0a81001c240008c438c73008601dda7a02602c134ac2711d142e88061ccc589e94354b6280962cb15941b59d5d5a4025a87a5ac07001db3b9296fdf67e97b5e17a09c00, 0xc0015440100017210b400c4b4a8cd52cb22c01a790a8065e321426068000f8ac0980005c0400c0f09809789e3335e403c0005c034418b244b12c09e02c832cc205748b0096b098000f80f03c0005c04, 0x3e13c0c0001700c1319c9f024000101700c010a95b07413024b00040005c042d02418c7b00cba210bf03e020686f024b12c01302cc94accf0712448875180e248cf0160452e0a1094200311522cbe, 0x2403440423b4d80084017950414fb279910705d4881b2a58c63c0c03c000f879030000101756c2a2107e18c7b2c8b027c0c08016108a04b5373b4d807c191005d1792a3eca901805490060003e01806, 0x1523054353447651478039242a816004000f86c05800348841f95b540160541b54415001501ed044185b3495b2806b31016068250dd1554477058002107c340431ccda25608068004889414c1600017, 0x4ac18071012d1062f06416cda45443094b8038000400701c00010170041100dbc0489e1940900004090016f1580240100017010241ec0318c010255b0a8d2138841f80603d064105b17040394b615491, 0x2d2b0600723ca720c6f0814b2109626402504dd1cd3742c1401c0005c0400c01044b004c9e194c002d2b0601c404b40252201c2a0893829c84038db0a0b83a44101c0005c03004112c013278653000b, 0x16c1548cae064070001701001145861fc862c49e194401ed5856ce50a842241060805b2b8030000a05c0400c01044b004c0901d6318cc07f0b402c8f4e084058e30040005c03004112c0132c49e194c0, 0x210e901c000801e2c95f06c07000040047f2d051618865615b0a8d2240840180741504108ed36002175503ecad06c0503545018000100114586219581fcb456c2a348062107b00c40394551089141805, 0x1c0562d8d6400c00c0005c040047f2d086144061950410807008ed210d2414d81752251c560cc3a244b55ac0700017010011448601865415041fc423605d2b4b4618fb0152201caf240210cd9e51d09, 0x17010011fcb41448600c67419041947b16cae10006015230652a020d16189f0cc3c5488e0a84c01c0001186441da2458b0196b471e11e819788060003e1a8060001700451619101fc8600c0619591, 0x1945c1ec05000170047f2d0516188600c6741904194401ec5b2b80601407260848094700c0005c011448600c67419041947b16c7f100ae0180548cb40652a020d101cd22402007c8e2b5240e47351407, 0xc057340900006015100200001c06020070000a595670200000c0701c000f96801c0000c046f00600003710050000105c040ac030000100c0100017144861fc030150419c42178d800c0005c0300486, 0xa024bb02c000041700c080180502407010651ed585642f19c9f4184c16ca01a06b368c410dfd0c47c02800014060209e644080000801c0963c08000080300800007020096300800009011ce02400, 0x4c090000100d59004000240105c2d0040001007358090000b0300702406088070000a05c0624c090000205c010bc040000302c090040405d58568110b4231e8020080002c0c25c0b0000105c048300c, 0x40400c0219801000050180b05c030209f418135615a190030000401406280040000401c2001000024052c8070000901c04234040000205c0b]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 480904 255648 autsM_0 autsA_0 autsB_0 specs_0 [] 10 10 1023 63 729 49 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 255648 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,3,6,1,5,4,2],[0,3,6,5,1,4,2],[0,4,6,1,5,3,2],[0,4,6,5,1,3,2],[0,5,2,3,4,1,6],[0,5,2,4,3,1,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 1248032) = true := by decide
private def ptags_1 : List Nat := [0x46063000160630000e0630000b063, 0x4547101400f48b0c03928b0001a063, 0x456710005947100055471000494710, 0x458710005967100055671000496710, 0x59c7100045c7100051871000498710, 0x4607100059e7100051e7100049e710, 0x5a47100056071000520710004a0710, 0x594810005548100049481000568710, 0x556810005168100049681000456810, 0x558810005188100045881000596810, 0x49e8100045c8100055a81000598810, 0x4a08100059e8100055e8100051e810, 0x568810005a48100056081000520810, 0x496910005949100055491000454910, 0x51e9100049e9100059691000556910, 0x520910004a09100059e9100055e910, 0x556a1000568910005a491000560910, 0x49cb1000568a1000598a1000596a10, 0x59cb100055cb100051cb10004dcb10, 0x59ec100055ec100051ec100049ec10, 0x5a4d1000560c1000520c10004a0c10, 0x59ee100055ee100051ee100049ee10, 0x45461800569310005ed210004a0e10, 0x49a6180045a6180045861800456618, 0x45e6180045c6180059a6180055a618, 0x45681800454818005a461800460618, 0x55a8180051a8180045a81800458818, 0x4608180045e8180045c8180059a818, 0x45a918004589180045691800454918, 0x45c9180059a9180055a9180051a918, 0x458a18005e6918004609180045e918, 0x460c180045ec180045cb180045ab18, 0x55ed180051ed180049ed180045ed18, 0x520d18004a0d1800460d180059ed18, 0x460e180045ee18005a4d1800560d18, 0x4565200045452000569318005ed218, 0x45c5200049a5200045a52000458520, 0x5e4520005a4520004605200045e520, 0x458720004567200045472000568520, 0x45e7200045c7200049a7200045a720, 0x45492000568720005a472000460720, 0x55a9200045a9200045892000456920, 0x458a20004609200045e9200045c920, 0x460c200045ec200045cb200045ab20, 0x59ed200051ed200049ed200045ed20, 0x45ee2000520d20004a0d2000460d20, 0x5ecf2000566f2000526f2000460e20, 0x458628004566280045462800569320, 0x45c6280051a6280049a6280045a628, 0x526628005a4628004606280045e628, 0x45a828004588280045682800454828, 0x45c8280055a8280051a8280049a828, 0x456a28005ec828004608280045e828, 0x49ab280045ab28005a4a2800458a28, 0x5ecb280045cb280059ab280055ab28, 0x460d280045ed2800460c280045ec28, 0x460e280045ee2800568d28005a4d28, 0x4567300045473000569328005ed228, 0x59a7300049a7300045a73000458730, 0x5e4730004607300045e7300045c730, 0x566a3000458a3000456a3000568730, 0x55ab300051ab300049ab3000568a30, 0x460c300045ec300045cb300059ab30, 0x5a4d3000460d300045ed30005e4c30, 0x456a3800460e300045ee3000568d30, 0x55ab380049ab380045ab3800458a38, 0x526b38005e4b380045cb380059ab38, 0x49ed380045ed3800460c380045ec38, 0x4a0d3800460d380059ed380051ed38, 0x460e380045ee38005a4d3800560d38, 0x456a40005ed23800567038005e5038, 0x51ab400049ab400045ab4000458a40, 0x45ec400045cb400059ab400055ab40, 0x51ed400049ed400045ed4000460c40, 0x45ee40004a0d4000460d400059ed40, 0x5eca4800458a4800456a4800460e40, 0x55ab480051ab480049ab480045ab48, 0x460c480045ec480045cb480059ab48, 0x59ed480051ed480049ed480045ed48, 0x560d4800520d48004a0d4800460d48, 0x56934800460e480045ee4800568d48, 0x5a4c5000568b5000566b50005a4b50, 0x5ed250005ecc5000568c5000566c50, 0x568d5800526d58005a4d5800569350, 0x5ed258005e6e5800566e5800526e58, 0x52706000566f6000526f6000569358, 0x5a4f6800569360005ed26000567060, 0x5ed26800569068005a506800568f68, 0x5e5070005e6f7000566f7000569368, 0x5ed270005e70700056707000527070, 0x910620100569378005ed27800569370, 0xb1462010a946201091462010a906201, 0xbc4a20109c4a2010bc4620109c46201, 0xb4e22010aca22010a4a220109ca2201, 0xbd622010b5622010bd222010b522201, 0x91ca3010b5483010ac883010a488301, 0xac8e3010a48e3010b1ca3010a9ca301, 0xa4a23010b54e3010bd0e3010b50e301, 0xbd623010b5623010b5223010aca2301, 0xac904010b20c4010aa0c4010920c401, 0xb24e5010aa4e5010a24e5010924e501, 0xaca25010a4a25010b54e5010ba4e501, 0x92506010b5625010b5225010b4e2501, 0xb5506010b2506010aa506010a250601, 0xa250701092507010b5126010a492601, 0xb5507010b5107010b2507010aa50701, 0xbd127010b5127010ac927010a492701, 0xa4928010b5627010b5227010b552701, 0xaca29010a4a290109ca29010ac92801, 0x7a88311072883110b5629010b522901, 0x82c831107ac8311062c831108288311, 0x7aca311062ca3110828a31106a8a311, 0x82cc41107acc4110828c411082ca311, 0x73584110bb5441109b5441106b0c411, 0x73544190bb5461109b585110bb54511, 0xa414419093d4419083d441909394419, 0xab164190a31641909b1641909316419, 0xa4164190a3d6419093d6419083d6419, 0x728e519073584190b4164190ac16419, 0x7ace519062ce5190828e51907a8e519, 0x734e5190730e51906b0e519082ce519, 0xa414519093d4519083d4519083ce519, 0xb4165190a416519093d6519083d6519, 0xa394719093947190735471907358519, 0x83d67190a414719093d4719083d4719, 0x9398719073587190a416719093d6719, 0x829062107a90621072906210ab98719, 0x6b10621082d062107ad0621062d0621, 0x83d06210b3906210735062107310621, 0xb416621083d662109b1662107354621, 0x939482107354821073586210bc16621, 0x83d6821093168210a414821083d4821, 0x7a9272907292729073588210b416821, 0x82d272907ad2729062d272908292729, 0x83d2729073527290731272906b12729, 0x83d472909b54729073547290bbd2729, 0xb41e7290ac1e72909b58729083d6729, 0x83d49290b3949290939492907354929, 0x93d6929083d692909b1692909316929, 0x73589290b4169290abd69290a3d6929, 0x62d283107a928310729283106a92831, 0x731283106b12831082d283107ad2831, 0x83d48310b412831083d283107352831, 0xb41e8310ac1e83107358831083d6831, 0x83d49310a3949310939493107354931, 0xb3169310a3169310a414931093d4931, 0xabd69310a3d6931093d6931083d6931, 0x829283907a928390729283907358931, 0x731283906b1283907ad2839062d2839, 0x83d28390bb928390a39283907352839, 0xa394839073548390a4128390abd2839, 0xb4148390a414839093d4839083d4839, 0xabd6839093d6839083d68390bb16839, 0x83d493907354939073588390ac16839, 0xa3989390939893907358939083d6939, 0x83d6941083d49410ac9e9390b398939, 0xab989410a3989410939894107358941, 0x6a1820004a1820a4989410b398941, 0x43282000542020006b9820004b982, 0x4c282000632820005b28200053282, 0x4c382000653020005c28200054282, 0x6b90a0004b90a0005c38200054382, 0x6510a0006490a0005c10a0005410a, 0x5b28a0005328a0004328a0006590a, 0x6ba8a0004ba8a0006b28a0006328a, 0x64b0a0005c28a0005428a0004c28a, 0x5438a0004c38a00065b0a0006530a, 0x6d38a0006538a00064b8a0005c38a, 0x6a1920004a1920006db8a00065b8a, 0x4ba1a00065b920006539200065a12, 0x5c39a0005439a0004c39a0006ba1a, 0x65b9a0006d39a0006539a00064b9a, 0x653a20005c3a2000543a20006db9a, 0x65b2a00064b2a00065ba20006d3a2, 0x5c3aa000543aa0004c3aa0006db2a, 0x65baa0006d3aa000653aa00064baa, 0x240000000c000000040006dbaa, 0x64000000540000003c00000034, 0x11400000094000000840000006c, 0x1640000014c000001340000011c, 0x1c4000001ac000001940000017c, 0x9940000055400000334000001d4, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xadc00000ac400000ab400000a54, 0xddc00000dd400000bb400000aec, 0xe3c00000e2400000e0c00000df4, 0xffc00000ff400000e6400000e54, 0x10440000102c0000102400001014, 0x1084000010740000105c00001054, 0x11340000112c0000111400001104, 0x1344000013340000132c00001324, 0x13740000135c000013540000134c, 0x1764000013b4000013a40000138c, 0x17940000178c0000177c0000176c, 0x188c000018840000187c00001874, 0x19940000198c000018a40000189c, 0x1a94000019b4000019ac0000199c, 0x1ac400001abc00001aac00001aa4, 0x1ccc00001cc400001cbc00001cb4, 0x1df400001dec00001ddc00001dcc]
private def c_1_0 : List Nat := [0x5e57b5e4005e17b16d7b001b26cdb451144003025aa93a4c00c02fea4c00a729ba769f5aebdaea935a955a52a15516a002bfaeebe5aa9f002c0af16ab069d0029ba7555a6c00a7e9ca7000a72a05529c, 0x1745d9735cc005e45b5d45a5dd735d0e5399985cc006659a66ce65dc0065d9a3957600144b9d765e45b5d442169b65f17a10d440005b5d579511b510976001795ec5a5d97716c5b0017c5e85b5ec00, 0x23adab8ec5b6ee4b72e5b76deb7ee0b841c6bdae5c5720017916d751697c5e81d5c400b0ec4238005dacc5e45b169715c88e6218a2348d0018962d8c23576002d75cd73001735e574169730005b5d574, 0x6318c002f940cff9358c002f94952a4b67162c0062572b218a001735ed7762189002c7b1988001735dec55ec0023576239770008db0976002cc2345b5d48d001735c97200144b62d9b897916d75236c2, 0x3a23d6b8005dc8db14861f5ae7d23d3a1af00177b1588b22f948d1e66d0a41a556b80023468329e166c00a4ef9408fe934fb66800be50d45d0f9a999002f9491264b27166000be4de380e48c197000fc, 0x8dde532cdf8c1b300177236c566a9366588b219865d8c62ef93a45e301aea71af6c9b3310ed869ae00176510f381641291b300284a1686535b20030dc6309c29476bc005dc8db16f96bddb1f88c7d1ae, 0x622c8a4ef962d8c65d98666581e4aa66a042c0b92d5ae17cc16cde52008c76d97000dd38e306cc005dc8da4d9965ec5622c8be5ae93463311b376c80794dd37e306b8005dc8db16f9934c465e931a886, 0x8dce917a1978c9d3b6026b8005dd4423576be5971e0a9a4d42b1588b20d1374df38e584952a4b5ae8dce917a1978c9d3b6026cc005108d5daf91e0a917cea7b6197905e270ed805ae0017751176236c5, 0x310d02460165c005dd76236c5be5b3248cc94ccb1a5e3310d0809b3001775d88db16f9864c0244cb8dc6a790c4342016cc005dd4423576be5971e0a9a4d42b1588b21b3870de380e434a58491264b1ae, 0xb1588b219750c7a2adae62d8c6699866604254af2e0b17947f22c8176d88001444e13dbe4de381ae6b80051143392306b8005dd4423576b1588b2293be5972a4786b90d45d0f6cc5f305f77921917869, 0x510781e000235441cc73001444dd37001444e138001445c88d5ed8a5cd76be5884391844d8b2a4786cc5f305f77918c17869310d02460162000439138658c002f94391844e6a62c005dd445d88da4ef9, 0x1cd8ba4d37bbd38be5f77891763197871980017337597001733798c0017245d1700293bbef9439187dd8b0017246118001724390e001765cc92248005d9722749d00176510a6298005d9442a4a90008d, 0x5c8e93a400234862180023481204002357b17c5f0008d6286a1a800be4782a6934deef4e073299db2749262d98435997b4e438e1c668005cce338c005cce4390004deef4e18c65e1c664005c90d43400, 0x3b4005d8b12c4006292c4b00062924490005cd8a348d2001735ecc6318005d9732589600173380e00017241906001765c89b26c002347d1f400511364d8004bd059a1ae0017241505001444bd2f0017b, 0x5cd8a344d100293434e92045fbbc861a9374e0a6be4e039096318d2961244b2008f8b13b5b36c9afa70ad1f5d56cc005d8ad2b4005dd05879b30018a5cd775dc005dd76b14be325fc23d77001725eced, 0x4deef4e073be5999a50a78ce438e1c6d0005c90a42800a4d9a2045fbbc861a9374e0a6be4e9435ae6c9afa71361f66926d066ce1c34495961d5494b5801b3001762d4b50018a49525001765cc9525400, 0x378005ccdd37400bbcdd379e9374001f6932045fbbc861a9374e0a6241b56d9d5926352d4fc49200864005ecfc3f00062973329b6001735ecbf6d4005d973240900017b5c8ee3b8005d972280a000293, 0x5d9722689a002934deef4e073be6198a19738de387800a4eefbe58c391e3864002f8c98c5b400173628c9324005cd7b2f8be001b3a4d9a206ef21af91e1374e0734d87d6d117280ee864dd78ce438e2b, 0x218b12b4ad000ad1f5d52b4005ed723bcde001765c8a128400a4eef6219a2045f2186abe4782a5374e1b337a9c6bdb24bdb4878ed45e68268e78c60519cb52c5ce2d4002358a19c67001725ece739c00, 0x2850e460de86481a71af6c92f6d21e20400a4d9a2045fbbc861a9374e07329af94d87d2b4dd754958adb532a49494ef800810017b3ecef0018a5ed732fcca000bf329ff2fc0026c90375df37400206ef, 0x4b52c8e99a0018a4b52d002ef44d268e92a0018a499260018a4a91300293bbcde2d6f946081621374e12f99ce7910fb3fa41408005ecfe3f8005ed023ec005c9132d400a4eef62073be4786686a17cb5, 0x293bbcb5438a11cca6be4643bcfb1f58b1f886375d52e0b18287d0008d230860008d1f87e00293be4fb3bc641cca6bbc861f4ad3760a754b81f4005d8b82e0002357b19064002ef378b5be5184aa55, 0x310ed9549d31600664e978d020017243cc50017b5ccc4310002357b18c630008ca4eef621374e2f93b8ad3bcfb870d2961244992c8f8b10017b5ccc52b40020693bbd884dd38409b26be9c668fe1f48c, 0x9549d31600664e978c92001022c48c20693bbd884dd381cca6be6588e90d45cc53f2551b8d078e1b32c928009200173628cb32c0062973340d00008d6286e1b80023081a4eef6207329af94912c8e463, 0x3fc920008c20693bbd884dd381cca6be4b1249132746a4992a960fc3310d45cc56621b7886e250cb8046a001735d894250005ed03330005cd8a3309d0008c20693bbd881cca6be4924952d8e463310ed, 0xbbef9621384dc6a248fe17d2d4b23a17c00a4eef621384dc6a248fe2c52a3a8c117c8c2047329af99549f3b517805993a5e217c005d97227c9f0017b5ccc1304005c97b3a8ea002ef495248e8b10017b, 0x2357b1785e002f9a4d2cbbd2d1b85f1d0811a8733fe582d58b40800be45f230731d0a676c9fa4d0d315f73fc00be52cbbd2d248fe8e8a700176510a723000235441d074001444f481001444e46a00293, 0x178801fc69274e037e00244af868d7a71af6c87c2b1ce40c005d8ac2b0002347c1f000be53635e2b35c005ccd735c005d8af2bc005d973244910017337cdf0008d628691a4002347f1fc002348020000, 0x17c7423293bbc811aaf91b92d3412c29d0240e5843517314a07dde4178801fc69274e037e00244b0868d7a71af6c87c2b1ce29c005d8b02c00040a9317c6abbc8129ef93406e1d08c2850e460b57dde4, 0x3fa4943c006291e43c005c97b3a0e8001444c503001725d89c2700029c5f1d293bbc811aaf97dc5e2007f1a654998a9275e4390c438e012bcb035db26be9c4d8db8ad020017336cdb0007c2b1ce35c00, 0x4780029c5f1d08c270e976e011a50f0005f1d08ca4eef2046abe5022710e4350f76c94790e037e1c40800a4d02434e9bbd0e2705f1d06943e9c6bdb21f1057b90f0008cbbc811a9039a4e88d10f80092, 0x274c18090f0005e1a63817800300cb8e102001735ecc03000029c5f1d08ca4eef2046abe50227ced4611743d1ea71af6c87c76c917889d306021f00029c5f1d08c178691f201730ac1f000be50a40e69, 0x29c5f23293bbc811aaf91e0638e0e93f0ef9512a27e0247800a4cc5bbcb517c811a9254925843c0029c5f1d08ca4eef2046abe47c1e0634085e43d0e3a50d8e125492581f000be5e243c9f2521a43c00, 0x2007f35db26be9c419039a47c0009c3a6004e400a4c5f1aaef2047c4c4ea29c8cbe52a808a94a8001f10f3a8a717c8ca4eef2046abe6383a4fc3be544a89f8092a000c5bbcb544d26961310007c43cea, 0x2e4002348b22c001f0a617c8ca4eef2046a2d4c543e003f0ef35e9c6bdb24bcf3910b50017b3ccf30010640e6935c0029c5f23293bbc811aaf91f0b53a8c543d1e4c52a310ed4e6542a612244af2c1e3, 0x37de24e5254925837c00bbce037e1c37c002d47c29c5f23293bbef943517280ff9986322c86808b935db26be9c1f8ae754ff001762b8ae00293492ef4947c17c811a92f3166f35c006291d314005d8b9, 0xbbc811aaf91f492304ea3f8b1848b92e09f252667910e435ae22c866c9afa707e2b9d51f4001f0a7a4eef17c811aaf92d4ff37d0e460de998b135c7d6ca9c6bc7d000b51f07317c7423293bbc811a999, 0xa4eef17c6a2047429c7c298731f49d4c48c661e218c8b218c032d8c65e012e4b824a9c6bdb24bcae8a05f00173354ae0007e2b9d524800a4c7d49aef44c5f2046a4390d9608c0007c298a717c7423293, 0xad2b5ac9681f0001a87c582afac5611a800a729b1f6adaa96053aafac6a15407d0029ca6c6a1f16053aafa794f1f400abab05847c001b2c3718c754c5367a9e46a582aeac1611d000aaeac5846a002f9, 0x194004bd37bbd383f0ef3ce4429c004bd37bbd38631972ba2827400bc2f124800a7c8c23000a756baeabd2315dac2ac5708c002aeaad5c23000aaaad582a81f0815a481002a920481002b6acd6820400, 0x318c18a215344d4354df785b5241fd3040035c728d4df0017b2345d35c006297366cd500172410d4002ef910c6194c92d6331bcd17a62b1c8c10008d510721c8002358a1bc6f00173350b50008d5ec65, 0x870bf23cc9284de1c1fc2fc002358a1c070001735d88f23c008a0b57a62b1c8bf00096318d25de143505d2389085ca5001445d8a523800629732345d17400b088eb14bf7805d1a1ff17400bbe44194de, 0x3f8002f8c98c8fe00137bbd382992f29cbf2f8e7304e03a8d1254f2854a137a079248e3a800258c634a043c800382ef8a214258c6282079248e3a8003b8ad850e00017b3c8c1002ef304ee190ad29628, 0x315254926f0040017c7427537bbd381ccea014011b92d3412c78d1845e58004001cca617c010152f274fe29e01310ed78c630040027c943f9e33f8002509f2e2ef2e4a918c8b218fe84c9a39dce8c867, 0x8363a39ca0254647749d0005f1d124316ef4966f1cc71960a03b8f27ecb12f8e7195de27400511762907300144234711c400016f2014000167cc771e014009f28ec772051405002ef17c744e1374bc01, 0x8d628681a0002b464381dd1c4b1001444b8ab00071060356f835001440d43500172060180009a39dfc29c0051143298005d9442aca40008d5107a1e80017c7431524bbd259bc711cc9d284de5ddfc, 0x8b8e2018e65b5d40a828525c8729bfa8c49124005cd7601806001506be775465c432805ae2e388e687d040027da3f08c270a51d030018a48cff002aaab560beafbaa2a9bf1515a2b43f800c270a51ce0, 0xad8fe002aaab560ac6af1d2ef290de29d771f4fe46049124006bd50c6b193814ebbc920155ea455c6da1626c68254a41e8a62e08b3fe6a7de5b47d204f9b04fd411d48540db17a1da7b06c410b48395d, 0x18060015d53aef2480557a9a57e916da1626c682907a2988b3fe6a7de5b4f9402148347db18b9da7b1d07a06c388063996d7502a0a159729bf16c0c018005c80c03000aaaad582fabeea8aa6fc59968, 0x5ec0701c0055d587e5d39b0a30a800c215d8fcf591d56a2c289e2a452c280016758eb90a000c370f03000ab6aa53aef2480557a9157160ac6af25474290de29d771f5af5431ac64e0a6a81126983f918, 0x33085367759720c3b1fa455ca015fa69608d5b68589b1a0a4810958f0a622cff9a9f796d3e4fc8547d2168d9c6c1b11ac760a22d92cce3d58e8fcbb5882a74a063221f8a8076151b619ac1ec0700172, 0x3942a5bad512400b5c2a0a800b302a0a800b0ac3b12c5b36ceb62e6b9ecfb52d0b4ed1b482a00063310ed78c2800310033085367753aef2480557a9937a985947c4600701c0053aef2480557a99a6310, 0x61eee5c463124006288d5c94418c63002c2ba2edba6ecbaaeb18c00c83100330ec7f089e2a452e8c9214a4c1f9124f042c6346449000632f20918c00a4ab942d6b6b21d95e4b3c4d368063001ac65571, 0x1800bbc920155e53a9957e9a54a91573100330ec214da01606da1626c68254de2907a0a0a6460b822cff9a9f796d3e4fc8547d2168d9c6c1da7b1b11acb41da0a181001255358e925920c25ca25b985, 0x9c446fc2700007b2c070000762972b28070018a62572b2407002aaab6ef2480557960ac6af378742917729cb18f07d3064f2ae351c604255dd1cd4e01a99c415fa680cc214d9dc0754849aa6b6acd68, 0x818270015fbbc920155ea455ca6950a595d9fa356da1626c68290de810951e828299182e08b3fe6a7de5b4f93f214834862c769ec8fc972d0075b17d82aee1850118d7e676475e45b2f45a1517c5e9c6, 0x57a915702740e9957550a5c270015fbbc920155ea455ca6950a595d9fa356da1626c68290de810958f07a2991822cff09e6a7de5b535464f88520d21c36958b1da7b23fc50973d31601d7d747172e956, 0x54290a5d40bcd5c20a2e932f490049adc7b5647cc20e01ec0040dd07a0b3264e239a0a888621851a5fd7e6a9872887c001506bd03a2b1cc6f19381d07a0b32660a750611ec00bd6f6bdc49002ef24805, 0x5c0a203d83611c15c418188005019e9646106d6d5bc9906c0006c0e7041b000054f95ea4297502f3570828ba4cbd240264e239861124625fd7e752b756622469aa61ca21240040c83576f80153e57a04, 0x5e2ccb5ad8b9ae7ba2edba6ecbaaeb124008d522bbc920153e578a437a042547a40ef8574831edeb760b3828494841bae23f570851864a8b1001818f1896c5faee26463605795c58560c1c06c0025d82, 0x8d5b68589b1a071810957747324805ab6aa582afac55e018810a0a6460b822cff9a9f796d3e09d2206d3f1257c5e8600741a6f9c11140f9fda82146c61c06001745e5a46a46b071856ac7718000bb85a, 0x35662018001a8811d25d45ca086a0d340739381a002ef2745f1a881298a41d0c54906932d25004de29d18868e43424e1cdfc834f3280af0180600074bbc7a290de5dca793c355d05b5e47d2acb18f0c1, 0x84210018a098260006a2047d1d09a39cd47edfa3b8ff98849000748341a268350008d5107909c0051142074005d9442a81b0005f1d0c5490cbbbd250046a2047d2747a290a60181a268a73520d280c6, 0x38cdb2f8c196de6218657de3621c265e574181711b183071851b477698350006b220759686c0006aaaaad582b1181841881c1800061c6d1dda6188001b076694600005f1f4681a4cb098216fc260018a, 0x6ef17c6a20474494cb490c50181b07435284de4620d29e1a1ccd0938060005f1a8810181d06c271a4cb0a07431524bbd2524805006aaab560abc7d0d496290b91265d941173b8711ccab86a6a7ecd0, 0x2b1fa170be7787c0008d5ec5c17000bbc6a2047d1d2689a4711cce81e5fa2f9dc390e38707b002ef330fb924790006a2047d4daef2981d4611742a691240017c6a204749509f3b6383cdfa8c8730d400, 0x124de1e0e81e6493b8b123cbe7e8490005f1a8811f536bbca607401945b68598c65e2b1e00017c010d4491a8811f5361e0a9bbca60747b3b87c3a1b58621663049002ef17c6a204741e649194c63f201, 0x29250124000045f1f65126ce87fa343bc7c0005f1f46a204493fd2cbbd2d0047b944e88d6343bc7b002ef1eca41f474238ab8424f2807b0007d1d26f9c0ab1ec00006ef17c6a2047d1d035074a62a536, 0x1697a5f30811c470017b3e87b0018a4704900001bbc5f1a8811f4741249a39cd41e0354b52c3fc7b28262284de29c35002ef835fb284ee9887b002ef17c6a2047d1d0494b52c3fc7b06c7c238ab840a1, 0x1ec7223aad57960abc7768da90cd3f1d53340e99761352cd9f828f91dc005d1791f4721d0c919c6aaaaad57960abc19071be7040911c5b614831d6816ad5c0ea911dc001dc8569a7f0805b0017916d75, 0x1d0c919ead57960ac5795d05a5f0775c48d0641c6f9c10245b61c76212596b41f0ea82a455c024001a8811f47b1c88eaaaad582b16a9a34d07650033a69d94d4a867e0a3e48d001745e46aaa93e2047d, 0x851dc2ad0a944180005f1a8812e0af2541b280d0bbd2d1b8741f4060d4493246724805004d41e2519888e284de461ff3285d86a6a1fc643018c7de3a1e809060086f81800172020080006aaa93e1f472, 0x16c001a8811f47b1c88eaaaad582af6ada60f0754cc3340e9675d322dd9c828f616c000f935a442b000742686a2046e020196dc190018a0ac190005f1a8813406e1d07d01835124c919c012801b25418, 0xa469a4f1346b4150030da045b0006aab6aa5782b150872047d4d87223960ac6af16c2a05d83a44881d54e40e5a6a55d158340ee6ca5dd6139342d9c5678f805c00b541c0a9790a8006985b0cc3b055a3, 0x3dc160027fa442002d3569817001745e45a5e97c1aaaa21ead57960ac6af6ddb805d7105815610766a83b4c85ba5b08c2550c281500174055790705a5e86aaaaad582b1abd710590316d5fc20e0a594e, 0x6d4bf78427200657dc87065795d05a5f17a05447c34175713c16d5d4ee820281f059a56ac760a984058000330d1a8811f47b1d04919eaaab560ac6af16dcf5753b058b6a09bb8281f11265a5d5fc4246, 0x17c741f435124c91a881075361e07c350a0256140600017c741f4060d449324671aaaabbc92016ad57801582b1abc811b92d340181f08e1c9362ae10258a1290b02e615268e73526245cee86a6a7f8c0, 0x5727fa440b36a240e400c3474324677787d1c88e1246aaaaad582b1abc5b576820281f696640e4d96f2231043900047c35745e45a5f0741f4491aaaaab560ac6af05d5c16d5da080a07da5991341d400, 0x788837d9d85c4b36b6121d862188004d4da650880013f0c5b0210001a8811f4dbaaaad9062530a26c371d6bf0ec8548c4324c8cda0e9941dc005d1791697c1a8811f4db1d0c919ddeaaaad11c7589439, 0x7789a1a8819509f1f44942a511c9f477c8e988edaaaad57960ac6af5e5741697a0e5b76e4590c03f9c9a367051071ba1dc84189af5430a12a7bc23091280040c7d1c9df2386aaaaad582b1abe994d488, 0x6cb18d4160001617c741f4060d44932467bbc92014011a881062543b51845d0a8e10217a51988fc3bcf3238723487077df409c9f779b522e44269fe290952bc4a020136dc160017204c130007432467, 0xec4a0000721cb676c13000742686a2049f020136dc080005f1a8810592c3446f1d07d01835124c919c01bbe51350e8429dd8d2543b8fc074a6924180005f1d07d01835124c9004162ae511f0d43a0a0, 0x7584d155ba7344cc37186bf1352309c5b1752b0ca970b12c6d001745e46aaaaad582af1b4605c46c6146c0006a2047d780dbaaaad94e418944a070624a43e6987600291890da18800600c2334d8671f5, 0xac741f4ab205361c88e1dda30cc2c8ee757d54ec8887a45cf140b66ea0512100908500031dc84870003b4c9f51dc006e1b75d1791697c1f4722386aaaaad579a60cc2f9fe9153888788871b2122da0f, 0x1dc00c3474268671aaaaab55e582b1abc17571cf16cb65761276e821800a180001aaaa2047d4da5427c72429f4239e032813774085d1791d09a3b4abab55e6ddb81d82b1b41c050501b4001aaadaa95e, 0x4b018238724d8ab9509f3b51845d0a8e102179f4775e03f0ef3cc7a218706d4db32a44258b006c085e5741697c04c6d11c608947670c775727f1880b01800c346aaaaad582b1abc5b79d5d36282a5c44, 0x17c7d1d0ef2c5fd351251766237876002ef17c6a205fe840ef3ed254b6381b400284961d07d2d5b6796201c0d498818000ad255fe0580017c6aaaaef24805ab55e004811f4740183519cc9124161bcd1, 0x4949d7f07a378c6794760007d1d0df780d43a2352ae1493cc92640017c7d26c8e9461632c90000d73a1e023400bbc5f1f474241b56d8b5058181b41b2bc768d4ab296148a0e71ea33798670600005aef, 0x418bbc5f1a8811f4741b468124ff780353510a494cb06a4e378715dddd1b40017c7d00418234901b41b264761b40017c7d1d89b23a521d80017c7d0608d1d86d2bc76000efbbc5f1d0767f48f2f8c9, 0x26cd43a1dd0581800001bbc5f1f4740606d258a11da21794d41c25d880c906000006ef17c6a2047d65ce38690a8587277df42007600001062ef17c6a2047d1b597254e38690a8588e1c9df754801b400, 0x258b006d795d01302db812916189290f9a602c005d1791697c1f474774d4781b51aaaaab447c340b5712979c77361c37d43e459a602c009fc6202c0b002ef17c6a2047d1d018074a6274351e06732449, 0x50001aaadaa95e0ac580bc5069916128000185f1aaaabbc92016ad578012047d1d1243452c0d467324497749a39cd41e25195271238722ac9f3b518782384085e905f436cfc3be301e8861c05d91008, 0x352511c9f4781b5239ff04ead021745e454168db3b4e72695e581b76e02b12a7fa454e05062891a67b4331b2122d9d66360f4e85568dcd3ad4c72dc93c0fd370d3984140006a204ed27eaaab51605050, 0x248050045f1a881aa87d1d018490d14b00b0d46732449774e73507894654238722ac9f3b518781f440a38179b51e886194703bc08911ff5e57406c962c05a04d7c050471800b0006aaa88127c7d1d1dd, 0x73c550ac005e46aaaaad582af11c175713c4485b4ed116ac1700014282ef17c6a2047d1d01d299362747c0d449060003b85f1a88145c01bbc7d1d1244b03595049074a64d8783a234924fc0500001aef, 0x30da2128001aaaaab55c4403ba45a33e43390017001745e45a5f06aaa8131d09a1f47223867ab55e05db76e01576cb60af0dc631d6bf0ec2710c45d6747125704d5214aa45bac304cc2ea512c15001cd, 0x6880a0006a2047d1eeaaab560abdb76e0171285b0f1111599290cc31280005c7d6d46aaaaadc20e01283e44994385ea79f15c4c4a000171f5b51aaaaab560abe91538f97aa96900c20f1110cd9c64842, 0x284a42c0b930197268e7350191edb5784bf5e57420065168135f17a056418944a11c0a570179fe916ec4502800c3474324671aaaaab560ac6af16de757511384c2a080a07da510d9230ce268596108ec, 0x50ee1d07a1949d8f0e73064e8f4ab0dc68859c04243b699a30cc170008f2f9fb0540002c18bbcee280143c85f1a88145c06aa892016ad578011f47419cc9314499507c1b92d3408e1c8ab8421a771fe, 0xa083673cb682c1f97da457c3ca41c311017001745e45a5e97c1aaaaab560ac6af48034c41a5a5d0807c005e45f1aaaabbc92016ad5795c9fe911140b019105d0811f401061170283532e1a36ce334125, 0x76e0b1ac1f001745e45a5e97c17c7d0040a0d4cb1a88102c1845e1a36c74340143baef494e3280f2055e61963c39e4e2ae1626c733063d810a11e89d2500624805aaaad582b1abc47c340c05c5b57511, 0x4844e528506fdf912c50001db828891863f14000c20e01aaaaab560abf1d5331371f157aa96261111583c72656648ce128001aaaaab42b75b1dc794ec802b0006aaaaad582afc345b73d11158b67c25c, 0x938736e0946deadaa85416a0404c7d36cab8589b3063d1a0155781f0acb682c4a1414e41e917bc3e44858121a69b5bf0a41f003083807d1a06a2061a36c940a2aaab560ac6afa595d444560f2979b108, 0x7988649465810131f63c3063d1a0d039e4e1ccf31e89d36c06ab55e5e5741697c5e8176ddb807d5c440559fe917e1ef5384d5230dc61afc4dbfc27161331752b0ca970b12c17000741a881868d08f0e7, 0x340141c45c8c80a0005f1d00b280ee0500a0546a2047d0041845c3532e1a36ce3bbd253c9e61963c810c18f4262c0170500017c6aaaaef248052040102c1845c0a0d4cb868941a4e33b8a0050f21d015, 0xc2716c5d4ac32a5c2c4b05c0038c9565cd1bbca1460de811e31c08b1f8dd75415002ef1f4748ce3c1ccab378c68341a280d4948d5050001c45c19e3302c000045f1a8811d00b45c180283532c6986828, 0x3fdb61a20407c29821da1981f0029101c6aaaaad2d09776dec22829000071aaaaab5091301f902032d09776d822281f000c71998207c001aaaaab55c9fe91130177bc07208b276c180030dc61afc4d48, 0x9785b0cd5da083607e6e1093e6999f934ec07c0042115a401f0007d8f5b61a1df8106a204281d00baaaad579b76e43f165a36466b0cc516fc220624a07defc772152017c904cc8c180007d26c6a2063d, 0x47d1d035494cb274281e8a4298142f8e73ccc1068de46114056048f61a280af2e0686d8263921477d795d0732ac9b1697c0604707d5c9fe910dc45425c46983f0cda305000c346aaa914ab560ac6af, 0x9c641bc6a2048b32415944ab2387837c0b1fc181edb577d9740a143411777018001fe058a0850180007402c6a2047d350e842a3577136342540540017c6a2040a22c6f1907f09c06aaaef24805ab55e, 0xa4640538f982a412c87501db76e5d116451735ba05c4c07c0017c74060e71f401050493140a09c641bc6a2048b32415944ab23878bbd17282544b4d08421a290b0300bf0680017c741f401050493140a, 0x73417000742680b6e5746dc595e45a5f06aab6aa1507d23849841b52047b39cab3255e9fe919014e130f905e0a904096f49301dcd098005d1791697c1f48e1d0498406a2047b39c9a2aeaaab55e5727f, 0x6d591268ab37cc902c6aaaaad579b76e4599ac516e82605e112d1db02485895ec3840900074269b95d1b7165791697c1aaadaa8541f5b52047b39cab3254e0e84c6999f3b20a904096f4e124e2701c17, 0x3140a09c641bc6a2048b32415944ab2387837c0b1fc06aaaef24805ab55e1edb577cc02458c408bf3407a291e1840de460a02e0195e5740cc1f0247507a4189645308090017968d740cc7d2387412610, 0x324159447802eaabbc92016ad579a3024d21c12d4ae549c517020755d1be0c0090005f1f4011d014124c5028271906f1a88122cc90565123aef0263d7f8de2826202400645a317c74060e71f40105049, 0x60e72687d00414124c5028271906f1a88122cc9056512ac8e1e0df02eaabbc92016ad578d21c12d950ed460088e1e15d0fc6d644058a40fc396e417000180045f1d07d050493140a09c641bc6a2048b, 0x3140a09c641bc6a2048b32415944ab2387837c0b1fc06aaaef24805ab55e05e62284de462109123d32a542e07a4f87b77c199058c5e5741083f6f9c10e01e0cc2098e7f57009001a667cec0780017c74, 0x1e251238ab0609a39c1a0251645262348704b417786546d4db27ced021fe059025e5748a05a290395e9b76f8590c19c3ae41814842790301cb37357d6bc83a65ed220010000917c74060e71f40105049, 0x4952d3aa38310ed84e4e324070005f23001434e9bbd0e2706a2047d074a62a5362766926ce87f4793fe010180017c6aaaaad582af2047d1d2ef248010155e0180a09c7f1906f22c0b050c93144937c15, 0x5c8100280017c8cbbd25490080240017c7423001414e91a8811f407021244b0ea8e0c43b613938c901c0017c74230014150d3a6ef4389c1f65d314499889b3a1fd0200017c7423001414e9bbc6a2047d]
private def c_1_1 : List Nat := [0x5793b02c3369a604f037a45b76e14e1582d0b2569ce975c4126a1bf0900b002ee18d791697a5f08cbbc6a204b94b092016aaab560ac6af6c1280d20b6c4b62a19002c0017c7d1a08c0040a085bf02800, 0x5c65f040003351f49dea04000bb8635e45a5e97c17c7d232ef0050d4387401c71414081bdf11e8ab1946a2052f3a5244b2381ee361a07906cd1775772e4ed2d4c92b88620073aaaad582afac55d24805, 0x2aeef439f11e8655dc968609b1a8814bce94912c8e07b8d8681e41baa892014b920086270133ecc4324ae1cead582afac55dbb82a18d791697c5e80b9c6304a0106c03c10dc36e1b111c2433e9064d5f, 0xab55e07010109a60500d096915712975a0b2d8100000a5d17917c7d1a08cbbc6a204b94b0d11beaaab4920155e0049c6fdc00442fa454e489d182cb60500017c7d1d08c0050501c710206f434d1774b5, 0x8d80a5d1791e40b1093a651f2c74d602c0017c8cbbc014350e1d0071c5050206f7c480345dd2b87d2d47a2ac651a8814bce94912c8e07b8d80a5d1795dc968609b1a07906eaa248052e4862701332473, 0x3a5244b2381ee360297925a181e6ad5780b03e915713c7ca2fc74d602c0017c6aaa88cbbc92014810050d4387401c71414081bdf1194d1775772e4802189c04c10600ae1f4b51e8ab4bce94912c8e07b, 0x1e8ab4bce94912c8e07b8d80a5d17925a18312ad5780b9c630334e168c426522f03c0b0005f1aaaa232ef24805204014350e1d0071c5050206f7c465345dd5dcb92008627013041802b87d2d47a2ad2f, 0x2b8b55dc7b1e4b904e361a00a5e5741697a0400b6fdc01383c0b673159b711f0d7c82c0eda302c0017c6aaa88cbbc92014810050d4387401c71414081bdf1194d1775772e4802189c04c10600ae1f4b5, 0x3246aaaaad24805578106e5c111f0d0555ca084497a97088100027fa4445054000c03f68c100005f1d07d01cab1cd2f1c48c00505434e9bbd0e270920146a206aa021241bcd14b1f1776381e88021865, 0xbbc920155e582b1abd50038246c5a810c256c2990c417001745e45a5f06aaaaad232ef24805578470570d57282a5c440580017c8c0050dbbd0e1d1051c1f11fcd2778ae1f4b5029745e45a5f0682906f, 0x5d03f0c0686fc119c8596dc475e41c1697a5f0c457a2905d50a2412149f3a0c830dded650e104800a428a14c17001745e41c1697a5f08cbbca42480503416708300fc17a4032105b1058001aaaaab48c, 0xc431f54046a428d14c0b0005f23001436ef4387401c714140b1c1f11fcd2778ae1f4b5190ab1bc271a8814bce94952d8e07b8d40a1ccbe325fb2e08b248051e4a43549b332aaab560abeb157410059c4, 0x230014150d3a6ef43892014811f4071c52f1ccab02cd21c1254b5de7c6382b8be324b509c7f1906f22ccc1edfb1e6352e0a41a0d50289b5e5741697c040166fdc4044300fe72165b711f0d0301253b20, 0x16d5c0400017c8c0050dbbd0e1d00601c714147a7c47f1f5b61bc08349de2b80a5d1791697a1a8814bce93fd258e0cc2906802d03248056fdc4144520c03f0c4409d80c0005f1aaaaab560abeb157474, 0x3fdb60180b40c7401c734bc71230014150d3a6ef438920147a291f11fc6f020d2495de8e0ae2f8cc029795d05a5e80c041c20c0110fc0c00031101b0044005e40602c5f1aaaaab48cbbc920155e11c15, 0x9df12007d6d870020d1774ae029745e46aaa89201481195772e48627013124681cead5794ec8a9121d5c7c81c035c00503e6980d0005f1d07d018072ad2f230013a46a2049d1e6380400017c7d1a881, 0x5f06aaaaad582b1abc0b40d5f248055783d0b9a55c40ea682503da669c4208db1a582c0380017c6aaaaad582b1abc0602d0357c8cbbc920155eae29057150a58110005f232ef0050d43874018071c505, 0xbbc014350e1d00601c71414277c4801f5b61c008345dd2b80a5e41b1cc0b1aaaaab4920155e039b811c1516d5c0140017c8cbbc014350e1d00601c71414277c4801f5b61c008345dd2b80a5d1791697a, 0x344ad810050005f1f46a204ff6d8681d00601c734bc7102c8c00505436ef438277c480218651c008490d1774ae5dc0a2e5795d05a5f00d044056fdc013c3d0ba7415db711c5b0b03b6c4050001117c8c, 0x3a6ef43a340149b0280834870354050005f1f474018074bcab230013a4098d00526db61a10d1bcd17800a0005f1d07d018072ac71230014150dbbd0e1a8811a1b63fc0c0402706c057c618780651c096, 0x55008000060169e0200002006554060000501ea1a89540200001805a6c0700005a700600001bf4050005f1d07d1a881232ef004e9018074bc090147b8e12d4b008004000245f1d07d018072ad2f23001, 0x8000080301306008000240a00b05008000240301304024000040501004000050040300c000240202b03024000156a0280001401008020000101409c040900001016ff0240002005006880200002007, 0xc020055b0040001805006870040000801a9c0200002006a600c0002002568020000201f07]
private def chunks_1 : List Nat := c_1_0 ++ c_1_1
private theorem chk_1 : checkSymLeaf 946323 1248032 autsM_0 autsA_1 autsB_1 specs_1 [] 10 10 1023 63 585 85 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1248032 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1304496) = true := by decide
private def ptags_2 : List Nat := [0x524710005e2710005a27101802708b, 0x56671000526710005e471000564710, 0x5ec710005aa710005a8710005e6710, 0x56481000524810005e2810005a2810, 0x5e68100056681000526810005e4810, 0x5a2910005ec810005aa810005a8810, 0x5e49100056491000524910005e2910, 0x5a8910005e69100056691000526910, 0x5a26180056931000569210005aa910, 0x5e46180056461800524618005e2618, 0x5a8618005e66180056661800526618, 0x5e2818005a2818005ec618005aa618, 0x526818005e48180056481800524818, 0x5aa818005a8818005e681800566818, 0x524918005e2918005a2918005ec818, 0x56691800526918005e491800564918, 0x5ec918005aa918005a8918005e6918, 0x5ab4180056931800569218005ed118, 0x56452000524520005e2520005a2520, 0x5e65200056652000526520005e4520, 0x5a2720005ec520005aa520005a8520, 0x5e47200056472000524720005e2720, 0x5a8720005e67200056672000526720, 0x524920005e2920005a2920005aa720, 0x56692000526920005e492000564920, 0x5ed120005aa92000568920005e6920, 0x5a2628005ab4200056932000569220, 0x5e46280056462800524628005e2628, 0x5a8628005e66280056662800526628, 0x524828005e2828005a2828005aa628, 0x56682800526828005e482800564828, 0x5ec828005aa828005a8828005e6828, 0x5ab4280056932800569228005ed128, 0x56473000524730005e2730005a2730, 0x5e67300056673000526730005e4730, 0x5ed130005ec730005aa730005a8730, 0x5ed138005ab4300056933000569230, 0x5ed140005ab4380056933800569238, 0x5ed148005ab4400056934000569240, 0x8906201005ab4480056934800569248, 0xa9062010a1062010990620109106201, 0x9146201089462010b9062010b106201, 0xb1462010a9462010a14620109946201, 0xa44620109c46201094462010b946201, 0xb4c62010b48620109c862010ac46201, 0xa188201091882010bd462010bd06201, 0xb4c82010b9882010b1882010a988201, 0x9c4a2010944a2010bd482010bd08201, 0xb48a20109c8a2010ac4a2010a44a201, 0x944c2010bd4a2010bd0a2010b4ca201, 0xb48c2010ac4c2010a44c20109c4c201, 0xb4e420109ca22010bd4c2010bd0c201, 0xbd483010bd083010b4c83010b488301, 0xa9ca3010a1ca301099ca301091ca301, 0xb4ca3010b48a3010b9ca3010b1ca301, 0xa44e30109c4e3010944e3010bd0a301, 0xb4ce3010b48e30109c8e3010ac4e301, 0xb4e430109ca23010bd4e3010bd0e301, 0xaa0c4010a20c40109a0c4010920c401, 0xbd0c4010b48c4010ba0c4010b20c401, 0xb4d04010b49040109c904010bd4c401, 0xb4e440109ca24010bd504010bd10401, 0xaa4e5010a24e50109a4e5010924e501, 0xbd0e5010b48e5010ba4e5010b24e501, 0xb49250109c92501094525010bd4e501, 0x9ca25010bd525010bd125010b4d2501, 0xa25060109a50601092506010b4e4501, 0x94506010ba506010b2506010aa50601, 0xb49060109c906010a45060109c50601, 0x9c52601094526010bd506010bd10601, 0xbd126010b4d26010b49260109c92601, 0x8a507010b4e460109ca26010bd52601, 0xaa507010a25070109a5070109250701, 0x9c50701094507010ba507010b250701, 0xb49070109c907010ac507010a450701, 0x9c527010bd507010bd107010b4d0701, 0xbd127010b4d270109c927010a452701, 0x94528010b4e470109ca27010bd52701, 0x9ca28010bd528010b4d28010a452801, 0x40b4e490109ca29010b4e4801, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x774000005e4000005d4000005bc, 0x7bc000007ac0000079400000784, 0x994000008b4000008a400000894, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xa7400000a6c00000a6400000a54, 0xbb400000abc00000ab400000a84, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xcfc00000cf400000ce400000cdc, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xef400000ee400000e6400000e5c, 0xf3400000f1c00000f0400000efc, 0xf9c00000f7c00000f6400000f4c, 0xfbc00000fb4]
private def c_2_0 : List Nat := [0x2332d6022b4802d0a0ac55e9b4ea7d42a29645b8196291132ad200b4282b157b258eed69bbd8ad570b0daedf6cb75b68000a02814000aad330c19cd800be3b0ca983200a05554155, 0x4d801349b9ea68004c5b899705935be2da004b021f6ab415b00024178ea1d6b004dad0deb5119c2b1045a80168702c00f6a005a14158abcd99f71a0535bcafa753ea15164da5c22a, 0x12235b29b0011a6d27b4daa8171b95ce423cb636104fb03db5496850562af64b1d8ac30c5c165352476078de9b1a5ba59142e091a49b002605ef6691a2dc009eba8ec2f392b20a21, 0xabb8dd0b323a902d2476078426fb70d2de9d865b8008a46c6ede009ec4cec7282db800130b4f42c0093da6d540b8dcad0a0ac55ec963b15864336b98f08d6c6c209f69b4509a3e6c, 0xb8c866c9b50aa1d0b323dbae082263ed489d0405a489b003615608b80013727b4daad176bba82b157b258ec561b5ba08f364b5b9b16e0049ed36aa05c536a8509326c9690da14158, 0x899d8e305898004e6e86bad359e0020ae04b5ba844e3d7e021725a35be33a00b9a0ae09603bf1463d25a8738006baa80f7300356e76e0049ed36ab45daeea0ac55ec963b1586d740, 0xb75cd059ccea8d72e359c4e46eb0e880dc5d4e97401707e175168e8d9740015094f62600415c07afccf175171f36239b2b90008d730d2d26a46eb0ec4c925d6c97400a5690806b3d, 0xb8dcadc82b8174f141a150ed6a171ba1664b51bac0f230e8827e9d7e2e61a3585ce8e27682c9c008b4746d7200c260d3600b4282b157b24daed2193d8ed36abbd8a8161b8dcad69b, 0xbbe0a8580a1d02d771b95b8f082b849c65835192d6e2737435d90c3349c000791e0cbc2052e0c000791875053fcea75d6fc86a2d271bc18026d73b55a14158abe153776bbe0b0140, 0x761bd6f754ec3114938fc8001272eda14158abe1537369060304de230c5c3294b378005db4282b157c2a6e6d27b4c8301826f3812d2a708ca4e002eda14158abe153736bb5aae741, 0xb1da6d577b1502c371b5dcadc6650b8dd0b323dc0f28226291d808920843d3f4ebeedf0c1a42e74723b414ba00230c6e9703cc82463cbaadcde2686bb1d666330008d704b01edb24, 0x1dc8000fe931de0a00922b990de120bd990e10b7801242eb8d6694428865f0e4c3780066b8354ba08b6290985a7bbe0a85271bf484a00011c90e833002d1769b282b157b21764ede, 0x8dbdc00f77c150a4fd290013e677dbe00e59322e1142c85ae9da0117ac40200aa975a2e32a49c01706aa85bc4c0429240006aa8498ec37a91bd4cab5830d206f000bb6b71a520ae6, 0x76290de1b0f4667d3f492713f1c83230f52f00800ccd5b81e640a092208ba4c938040200aa80436230f4fa7e5e10be1746a162e00200b8004a4649fa75f6077b8040059322e1142c, 0x5b39812010008c3c1b9f884ceba7c0b0d4b810802ab7f3ca09d8a43788c3cc17b86d5cc8c0deefd7cbebdc01559f4fd389f83148f4f67b80094557f14800d5335c0f2a09220a4001, 0x343edea597b802aa0190a80cd706a93143271088c372409a682d3d9e3c9306a7aae0d02c5d084002122d316221002d9cc09108014066b8354ba7992006f179c03dc98a1938856245, 0x6f5e2f380885fd82aebde06fd7cbe8040023335c104134d05a7b3c4c1fd582f73c5632297bba82c00862e0c119004f27a2fa6261d2f27bae195152c9c10d008a802aa291642d743f, 0x7e28c3c4b50c9c36439fac0015572824aaa650002aad500dcd05702ea8c97270b1156a0972a58b2fc7c10ca2547e884014c5805801556a974cd7041280032110a904616923b0366f, 0x22d314e81253f62b19383b8ee363d4f22a008f47d0b19005548b4c53a05fa4a150ad96ee428e61d15005548b4c53b1c94bb380b8571f7b800129463bf502de003540373415c01023, 0x8840ea058356e6826f38dd1274a15096a5014563723973ad3a1a0e8d8dcfc57321733a1285d9cb90044cf11b004867e780ec8e2a00b811698a773ab9bcf78abf83e1c9fb780155, 0x16a3962e62288000d52e806e682b80840ea05c88024788da6a7ade1c90c893b00801725d008840ea058356e68291881bc45a639d5cf70d026432e0888001552eb8d4a546f002aa5d, 0x911f06d2f5800146aa25a8001552e8066e544a389aa230ac9d4a0a1091daee58dc8e5c1d1b4882a0055a9098210055446544a08174ed05056472e0e8e5f5226d1f42a004a216c0cb, 0x4a3dc42ab52081f0827699154b91b8fd2f235c802aa544a079729705ae90b60650b02ce522bdc00e69a9057200aa854ba019b95128e26ac9d4aa03308416e66c2c03c419aa9400fa, 0xaa975aa019bb8928540aa9572fa914c9ee661a455051b4bb996001004025c7d8d801b0ab4b82c27235d2751d0d8a80146aa50139f0f7002517247202a82c8222bf1ca975c802aa54, 0x5c8007e3191ac000a5728fc69231a0007c369329401552ecdca89400bea45320aa952ed7729ec6d2e0a8014ad87e0f54a00913e8f8b0923987aa5004888e341e4564697732c02a00, 0x732d48c34005543ea634188caf85c800025d9ba502ab94bb89cc40920d4652b0a800bb374a1064c331b4adc4002ecdd28b97cc8560d7729e0672e5c800bb374a0d256b0728f86726, 0xb988d73584847afc4120c0083412121282000ca492f1e9e9f2b0000540234582580ee6711183eb51a001cd352038800e5582c0001500c8573261a4f678981a00173261a0512c07, 0x8f0d00155009742a340495576a614219191e0a8000234238d0004719c987c419fcf93847004847ca5934f67898238002a016d0d106967291ee0827d8f1f3219fcf8f49c930d000da, 0x22941a515000d002fe1f3e6423352a5a5d003c294003400c994a3e4b3e6432e3c0c6e6e20000469261f485092fb80c94a0019c9a5e3e3cbe50800aa804ba942acdc12bb530a10c8c, 0x8cdb91b5d8a14a0000b8866a50aba62b1b94c6c00bb901b698a7948014cbb12c8001601a0046721880f8610553c6c0155251a22b5653be1e64528201b8dc00554946826d594f08, 0x931f54a00aa9754b372a055ac34008ce4c3e9938a32ee32c55f0e2000a0e7198c800023419c987cf952cddc49797400f0e2000d0028480b880001710cd4a149ecf130a5000554ae2, 0x1a295b401732c106000ac8506d67105401211a295b4019bcacfae24bb965c3c3dbedc4006d1f5cd2f1e9f1f8e200294680141a59ca461e5c1f68241800681500a95ace290cac7cfe, 0x1b3c22ee43231923400369ca346ab8cf52e3c0ddf725210d000e56d38862f9971e868004b25e6e150020c02964bcdc02000a8d14ada00b95c4317ccb8f40100394623c91b880015, 0x934b94a311f35df2781a0026e961a25e5d266ab8cf0446bc946ea5004dd2c336ab8cf4397f494889700554025d2aa0ddcbb0880d9e9600004ba86465819283005566e012e8d0aaa6, 0x1bb8db23c3f3ec6e001a4b243375a0f9c6451c91298a77ea05c52e801fa3200aa974aa83773880155964dc025d528e530d99e2006cfe5a15506175dad0012687a0d4a009b8d12c97, 0x5553178009758ac00b9494c5200554389c532b7024a53c6c0080569f8387e00004692c1ba62f0cf8cc85c6d9402b4387e6bbec78e200208fd2383a74fc008c8d259219bb89cb2e, 0xaad32ad78c34143237005542a012ecdc6921964646e98bc33dc47e6bbec90420d3f5828024ab5b4172aaf1a85a1a0000234960dd317867cf3011990a08fcfd8d948f67d91c1d3a7e, 0x679224d3440069dac1429d194190033c901c94aed927324000c4507c12001552e8d128017f1219f4cc30643200aa97468940ac0104da7f0f8a81c6388816de5d1150a74a63289000, 0xaa974685400924384854b0095295da99922b24802aa192e8d0a8940a8064d340d27492855d3b42e0b9492982c24112400c965249971d059cd8a4900554ba342a2502a010ca06acc0, 0x398a552150006642f90097468941bb3c2ada7f40104789704466c705b788a4473cfc824900554025d1a2506ecf2a05432496d3fa003e0e209aac71102d8ade5e2e9ee4e162e03200, 0x804bc22976315014226f2e840340055642f93d054023797840f2c26c129dc6d64b2ce62a548d0005d4a25a6e1900554025d0a8d1283767865f321249ea5c7807b5d824a771b592ca, 0xd02ada7f4047ce3223f64a7f1ccbc9200aa8d02a5d4a151b4fe808f838826340014226f2e8401800004bacf685e30c020c0364a02005542a012ebe642191bb3c68da80a090879, 0x29bba40736490801551a054ba189b924aa9641aec38b421361f83d4eb55c6668310da67e25bf4a2597c06001550c4dc92961a174aa835d871692c0aa09bb061e275c724211fdfa42, 0xc0d0021c2d36488a6251a180482d000849cc8008681c0c00502a760644902f29b8d4c3e2d0026e020c29500987fb64f4399e148fa49004dc04181a005fb2540a02aca7602943848, 0xc0566e499606484a54b9e9ccd5580640049960646e020c0d0021c212054ec02414e40bb649cc840024cb03242010602aff6c9e8892f731e486fc2100084494e16b1e49005548402, 0x3091c01552e864a89400be24e4f23aa48e000a97432949ac9804181a3987ad53d0810098294f0fa420055404182e86529261a0566a3d6a9e8cc9d9a06ca8ed7988140de050800002, 0x4a1506e150e12152c0254a54cbb648ac02002e86528020c0d02b269a91c7a206a9e82a0021054ba194a4d64c341e88130399e3a06c200010804340a97432949a86c6ed8522c48a47, 0x48dae780c800cc1597a665d0c0c3a08638874951a15001006b0b912283000008dcf4da80a0a00aa022b8603bc8e402a0000c91f832411e4ccd7552a0080200554ba011a0083019, 0x8119eb3ce02a66350028154a368944b8fd1a00132188606000431a0d45e2f000e05e2f00556f179955e8aa86770e001258723c5b161a8013238864961c8d1a000034c570580820, 0x69828003b1861b038006800029d1e854cc2017ba08018068d4692502029660a005553986c3e20aaf63099da23500554403806a730d87c4155ec6133b441a00008d00835598341a00, 0x6150c946d770d0013f9f27032004e8f4cc0a54070361891b5c1e820b2d58e451db6f0c816102800015408008aa51ad4ac4568b6ca218000047a664e8543220051e81aad08a84ac58, 0xb9a80f0b78621c680000d570d90c3e38098d0b6231391c5633162f00008cc34050d42a20203a08a2f3d2b4221f59054009e4fcfc6a0000d544141a12a0300408819543797a082101, 0x63920015501028321519118803521a730d87c80bd9e1f0f1097f67238e00f730b20b1191b331cab659490c0155978cdb4a62511c00341c4bcf4336d10800e44a621be38000059e07, 0x24b22342d483388400009190e2786338f0283837492005528dee5c28bf49000008646a481a0105e16518ecb2b55107c6800008660848022a946562c945f0480033d7e1f0f5cd0282, 0x27158a2f82100002020506480152310c68d61910a0838022a9464e2b145f038005559ebf0f91d023856915be555d8a10cc81c00002020506480152310c68d6190d49004679083e1e, 0x923f1f5223e0d001550090c040a0c8546446200d468d61c61cbe47240119e1f0f2997649198ed912f6fa182a00aa804bed60cc10840467afc3e47532ec76286fb210c470000554a3, 0x412a5f8401c0000295cd91868386787e7e3d923f105737d488f83400007361c0201833046d07c8481600e0000123254681c0206554480fa0952fc200d000012325736cf0fcfc7b9c, 0x6ab9bc3e2084a12b28086553113432da20915d0420066d9ed306915eab38990c0001cd8105ea00e3a56a87653344a420055402954e17c76a61a199a6565087008380caa8901f, 0xadb210e276532c461800554039bc3e232191c964e8342a1d132946cad272d4acbd2f3056cc8f8c4d32100002464a8105eaa1ea09f82f000047095cd854cc180c00084a80c0bc3818, 0x178000355cd8614f4da753ea0950a9185e166781c463821552713c1e8fa48fc5c9f1f40700546a7522100190cb138e0006610080015500a5736151c61f1018cd1185ecf2155eb35a, 0x19bda5e645107984c710206122f001b512738f0800001cd87c0ccf0c00134990a800039b4a81c0e0000d542a18101180e162f8119e2f1f42832280faec0e00aa86040072fa7068a6, 0x7e0f46a1917b9430a62a97e622f0001c8cd7413f07a35918543240cd8d2032f19835b8af1787c5e00aa81c8cd7413f07a3591867361817954bf311a00002827e1007abb144286478, 0x30615ca154065404b0510c1400038bccc386ba09f99b809081aa7739dc80360ccf01447004be5c152100002d7728d1a6a603285504b1c002ab9b2a97eece0bb8d0015503919ae82, 0xc3bb9d188448ad0d1e17800021673ab8440663aee528915c785e00038bccc471a02814000081c5e661c029768921b81ce8615c7814005d91640e88f0ac86000081c5e666ba09f99b, 0x2310c7c470cb802c1820aed5e284307614c89183c5e00cd8f8760dc3bbb10284345c8e0000b5f36d35301830cf0c825f5223d85246ee302256e43000040f9b3335c7082178ec1a45, 0x20814321c0d2ed8f2315ca5930b0903c003b06915dce8129045718178005e07233947c0f1d835dc2812c5c1e001f06482d74166c2caf0f87446bb91b1c5129853201e0f0001f362f, 0x1f064ca41513e1a41f8a9158e161181c0155079a00e661c0288ae868904c41905002aa0103999ae821c03c159b53b9d5c4a208158e190e02800010501f360f3335c708217859ceae, 0xa2d1e934aa59889b0207802aa012fe6d4e4a053695a550306260cf04828015503e6d62681f064ca41513483e232205814cd130b2340a000a05d1a05002aa07079a014466b8d104e5, 0xd0000355051a00f9b07904326250b44384553ac40a226c20894c60c001d0e72283c0155cd97f0e6805620aa0f6d0f88a1932905a40a005541541a166cbf90c8e1f104aabd66b55b, 0xd00002a15415c98d80c002ab9b2fe1c14180d620aada11a85504d05002aa01cd97f201ac8e1f1189c562f198d03860aae602e396c1c1180003550c0280f9b53ac55c4a02b69c255, 0x413ec7ea95113c3400008280ed45366d9e1f0c86034b711b992ae5160f10523b83ea447b0d001aefb1e0b0000104a2644ee0a08c0001052983e1903b50c25734c91cc1504bd64414, 0x1c46d841068159b1f0705e0f5da9d624115888370b63490da136487000010d0280f9b4a81556b1410bc8e0d1635ddd2e140c614230000414075335034060e39832950287dcaab, 0x570bc46000d0280f9b11870320d16105dc0f1411e14b1578403d240e00002230d0280e192083c1aee214bc5015853d42056521a8d6f81600034192083c159b1983614af1407d760d, 0x506838cf118f8320d2087ddc2864481202c58c6998082202dc8070000438230d0287c0d770a16e2c214bc2af52b0b0001c0d0280f9b0c83482ee078a08ec870a1858000e068159b, 0xb0320460004028160d460ac32d6b01cd901a0e32c44c6651c43e00b0248e4ca63888380000818340005834568c12a19be190047a3e90068000289058000f0f050000f26040033607, 0x6633c2e0c0a4b4780004028161f53068469043469996812ddaa20cab8b30a2e178e29b4e1d802ef821a0eb00ed6c9d87000aa9786800aaa6c5e00aad3c5c00aad405800aad604a00, 0x1c02959a0d64cfe5dc75110a089e95043000040e959a0d64c33850a1111d21002793d4c10401680180c003b05c281a3c118454c331f0f0000f158f8000b06a3120860cda14c1a, 0x2181422ab85220e0cb36c209e7d7910c00d4729108c00231988800038052b34933f86e422203c863615c2c7ed751a083acf64814dac22100002074acd24c42078d8862b85ba8c644, 0x3a564d341a9094ce52315c8647444761a480a9080007933f8910a209c0fb0884a04900003c99fc37089e96ebf13414db122400214b70891c000700a5484462bb9488a6933f86ea1, 0x29802acbf290002b231a93d503219b50a200039e4f50727800028844bc498000081c84064a95c8ea1442263a3591bee382637121a633209ec28c324800d46b7c12000014a90c0001, 0x273a916928e0801c98644b5200c660380178943210c20000040e533d93840ea8e2483a000081eaa952235d04358394c9c7d750a916a2910742d41a11de8744a34a29016004221281, 0x7aa06c7a0b075ae3f85c8916060001e0c1d00208f00e918d42c0003c1c1c000081c929521018990a28bb16ed42235da682259482d230ec1c1cc38182480d60300002074ac8c0c7b, 0x40a0500080140b530696e167b350642000028160d218f94c1a5baa02cf66a05488f56b92c40000095c2c00210194cbb05c28660f15c7a3e900300084430d124990a28bb00c33, 0x489bc64fc1a8fc00078e0c800181011064d3078600002200c800331535040d3780985400220c84ed3760805400241a4400021018140b85035182015b58e619b03200a1a63b2ce406, 0x2134c9644188d43c646c085d482290a43a813bc12f1391a2c474d20c0000f1d25800763c5d91c34067890864f01a92248512480002562400126928f908003c5d8687606152a030f1, 0x600c211a8a43c3b5d8c8630a239e82248540cdccd3220d00001438c400079a0a400079a88400077f078003b1e2ec3403678503018000ec823c5d8680c09910fc8e4910061e033, 0x1e018230a209c0fa53030003006108d4523c020786f295eb284031212fa14ec0801800010201000340c0786e3b678e8287d9494c46701e0003c413d148a607369ce223a0001e0a07, 0x39b58668c8801c60a70c0000c1a1b878101120850faa96014c6c0740b142e1874c52209008109e24b30844001e031c02031488a4969d0c0000c327827440212310c20001d8603c34, 0xa70600011532ec0e1e0c82c46070001822a65d87c0e1e0c82ec00d158f918336b106201c1832d5e050d84e4811002983ebb94d80300b380a0a63e3ec440e305381c01600f834563e, 0x440e1e01b3c12180505018cc20add58b31985c960e3a86400061e985a8170005c192d0600022230380d208666096ed510655c5985170bc30190c0007177873f70476c0064014d, 0xd8000e110307806cf0b02c1414208a9501b4e8c83a6e0b000144b0d864360000a2032000f01c2203678256e230c028284106330322453ab8d8336205c961b16859a816004909e1b, 0x2112c0c0008818461603834306d398dc103a600503000038440c0b1b82074cf0a018000708818141b4e92c32217e00cdecf540505441030001407088c862297d80cdccf540505441, 0xaad64180001adc02370f01c9abf04802aa4a03800025800800060603002aa680300022070b060140601b3c121406104f4526220406000c02822065b8580e3767850827a540cc2017, 0x3ab4660f688d88a399100a5a0547338040070b7c044001002aa550880006090f0309a7a748400003030dc3c07ab894195a53d7ca6503ebd13179c05eb035caf0401800aad742000, 0x380241000048281a09002746a0d0000896210c8280002190a462090000810100100006020682422010d5a04ae9ab81d5a1f1983c56020000c0c090504022010d5a04ae97c3beae5b, 0x9104c0a000180810110d02ed025ab81c0a0d258383291414919a1502089d6d71011148040000c040808da04b570382c34320e8c5228291b382a05113b1b0202228c0a0001078100c, 0x181c0600028780c00008081605000180803010242201b4285f0cf2d81464314889a464b0abb0406451c882401000100c030102402f82d846d0cf5083496194889e481575880c6a4, 0x601010117e01000146e02000180202380040006]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 480904 1304496 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 460 48 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1304496 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[5,3,6,1,4,0,2]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 235168) = true := by decide
private def ptags_3 : List Nat := [0x5a27101c01b28b1806a18b1807208b, 0x526710005e471000564710005e2710, 0x56481000568710005e6710005a6710, 0x5e6810005a681000526810005e4810, 0x5e491000564910005a291000568810, 0x568910005e6910005a691000526910, 0x5e461800564618005e2618005a2618, 0x5a2818005e6618005a661800526618, 0x526818005e481800564818005e2818, 0x5a291800568818005e6818005a6818, 0x526918005e491800564918005e2918, 0x5a252000568918005e6918005a6918, 0x526520005e452000564520005e2520, 0x5e2720005a272000568520005e6520, 0x5e672000526720005e472000564720, 0x564920005e2920005a292000568720, 0x5e6920005a692000526920005e4920, 0x564628005e2628005a262800568920, 0x5e6628005a662800526628005e4628, 0x564828005e2828005a282800568628, 0x568828005e6828005a6828005e4828, 0x5e473000564730005e2730005a2730, 0x568730005e6730005a673000526730, 0xa906201099062010910620108906201, 0x9146201089462010b9062010b106201, 0x94462010b9462010b14620109946201, 0xb4862010ac462010a44620109c46201, 0xb1882010a9882010998820109188201, 0xb5082010acc82010b4882010b988201, 0x944a2010bd882010bd482010b548201, 0xb48a2010ac4a2010a44a20109c4a201, 0x944c2010bd8a2010bd4a2010bd0a201, 0xb48c2010ac4c2010a44c20109c4c201, 0xbda82010ace22010a4a220109ca2201, 0xb5483010b5083010b4883010bdaa201, 0xb1ca301099ca301091ca3010bd88301, 0x944e3010bd8a3010b48a3010b9ca301, 0xb48e3010ac4e3010a44e30109c4e301, 0x9ca23010bd8e3010b54e3010bd0e301, 0xbda83010b5243010ace23010a4a2301, 0xaa0c40109a0c4010920c4010bdaa301, 0xbd0c4010b48c4010ba0c4010b20c401, 0x9c904010bd8c4010bd4c4010b54c401, 0xb5504010bd104010acd04010b490401, 0xbdaa4010bda84010b5244010bd90401, 0xb24e50109a4e5010924e50108a4e501, 0xa4525010bd8e5010bd4e5010ba4e501, 0xbd125010b49250109c925010ac52501, 0x9ca25010bd925010bd525010b552501, 0xbda85010b5245010ace25010a4a2501, 0x9a506010925060108a506010bdaa501, 0x9c50601094506010ba506010b250601, 0x9c52601094526010bd906010a450601, 0xb49260109c926010ac526010a452601, 0xbd926010bd526010b5526010bd12601, 0xb5246010ace26010a4a260109ca2601, 0x925070108a507010bdaa6010bda8601, 0xb2507010aa507010a25070109a50701, 0x9c907010a45070109c507010ba50701, 0xbd507010b5507010bd107010b490701, 0x9c9270109c52701094527010bd90701, 0xb5527010b5127010acd27010b492701, 0xace27010a4a270109ca27010bd92701, 0x9c528010bdaa7010bda87010b524701, 0xacd28010b49280109c928010ac52801, 0xa4a280109ca28010bd928010bd12801, 0xbdaa8010bda88010b5248010ace2801, 0xb5249010ace29010a4a290109ca2901, 0xc000000040bdaa9010bda8901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x674000005e4000005dc000005d4, 0x6c4000006bc0000069c00000684, 0x89400000774000006dc000006d4, 0x8bc000008ac000008a40000089c, 0x8f4000008ec000008dc000008c4, 0x994000009140000090c00000904, 0x9cc000009b4000009ac000009a4, 0xa2c00000a1c000009fc000009e4, 0xabc00000ab400000a5400000a44, 0xbb400000aec00000adc00000ac4, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xd0c00000cfc00000ce400000cdc, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xef400000e7c00000e7400000e64, 0xf3400000f1c00000f0c00000efc, 0xf9c00000f8400000f6400000f4c, 0xfa4]
private def c_3_0 : List Nat := [0x88445ee4e1f8f660635a883072f003fd3438152d11440c18008b117b8fc7ae37f8e30400203d474397fcbc00ff742e07150adcca624eafb8ebc3faec452e2a17a76260089cbcba5d, 0x9e000bab87413abf5eb40c2d382ae8e2b783003f9f23f5a2cc7b82003e0e71300175d0b87fc4c7110a856e64fc988f0604e97d7dc75eaea5c5e9635020307339801d0b897ac88b82, 0x184f48cf59f3827a002e95c60467029cb83a7f380005d6d2a65f3e00175d0b8a04f0604e18e0e41219148e49251c49df38248cac822b9697a5d3d00176633c31cca7a389f3e67e3f, 0x2b801014f9f800ba73883d4eb3098cfa65331c4d1f23f9aa0da6573a800baf5881cdd0b81813a5f60b0cf90e75379801e5717c260ed8111193b623a8000c18434f8005d5c3a09d60, 0x1c528eb2fa65367e574a17026184315c00603786cb8009f15cae002e9cd7057a04f06046704bd5257001750e73742e288832bb79005c7f0e00f3244cc41e30274265f45759812c27, 0x1fdba9337b852a7171a5ceae54eb9cfee86f3c21816833d920ae0098328c744a3526954ba74feeb3b379217a7b099bc00d64184cde002eae1d04eb00c3073da232a8e3fc15222511, 0x292a40130318810e73149893617052ddca523a800bb303dcc665339a18edd35b820e6f719c5ca7573ba1bcf080241cc01132b95c005d2bcc262639e4ca8141998e289429a3f9f346, 0x9f061ea8609c4c00a0508bdd6002eba26063104c665339a15d70757008452a6b74d6e137b8ce2e53ab9dd0de804307016987f161c0002bba170624daa50a060a3d5c0000b8296ee5, 0x8a45663322bba040e0893e622eb10a9835188d4723b133da0cf47840121c0009818dd61a419ed0ee8979600edd6f224b64d07b94f4153d001ea988f1825e00098a88060300022312, 0xb0da2c5699b4e272f91498a273b0a3d40e064da44f6196c12092e23d8010a865485dfc0872adca51300176606370586c5319915df3132b21cf6a638842130706940f0f9001766063, 0x83940fc4724d89ba9c0f940005d2bba1707b1813968b3705807b127ebf872f78981cf6002e8c0c4712c29c8cdd2d87c968f7b80168b3228f5eee000174aee85c4c26263994ce68e0, 0x9818e291598cc8f6f87f95dd0b8311c435448c51634208e4765e586e96c3e8f25b6026753d444ea002e9edf0ff2bba17030272d16760b09162111098508087311c512f71583d1d09, 0x2c07040983d0023f430d1d4007b7f9d6a00502800a07b7fba170854344c15110ab956e523a800ba7b7c3fdd050984c4c7323a81dea143d082c3622b065b85000269302a3d000ba50, 0x4ea705c1f660941e2413228dcee2b9047f0d2b80168b31d8f56eba7b14864405f95c001c15b60a0002eba0ae7b7f9400a62389d4f5209098cd1220e48d01242b01400750d5110145, 0x5c000c4710e375a61f15a7a242a4d0024d2847000ba6390486452302c924a559395ce2dc710c4703f48ca6572d3a8ae1ad81706d3c7b001a25c75001740a372aa94e05623ae52250, 0x15706238871bade0fa7974502d23c984a25b217400893a4542365ae8005d188fd72b800174f663904864523654a51c9a188e0ceb95c268002b88435a6441717d3c150d9a9ac2f, 0x33c49863053b719c237009a0e4e56c0c74607dbb10a860400c009e4a8a8b4cb6f86dc0000e374b61f4aa9c005d02988e21c6eb78b61f4aa3c6e4c252d166c825941b0a7894440603, 0x2e80d387b02a68c4710fb7502584a0dd68b33bae85ccc07899629a0044a22455d000ba9d31c824322918e1288e300fe2511179ad2f3e4d001952930000ba7b3181534ba018c47e38, 0x229ec005d02c8242639148cf6034ea7134e088ae5d22c18988e2260fb3006002eb8062b8339805c8e6a4346e1f0e905c28a0f380005d311c45c1f6620448268583c4a663b8c1c000, 0x62124a233513a000352614d46e80017623128a4540b448b51663321b8e172e910bac40cd4d3118a3529a8c3c5a2517dca820ab80005119ab534002ec522a623886a2d31990dd68b3, 0x2e8fc40610483dca4417055468f6aaf094f7001746f148ac58625533a94344e70b8990c926bd8005d0181625113db81ea3133b0c34466e1ec005d02cc664551c37172e9743d400e8, 0x9d070de5e42a18f009078c9cabd0a90220030017629151fde2dd79b7dc06f71b95cee8f698cce69359bc62711a9d470df1d42a18f0f7338ce3c5e7c000ba3f39885ef0c85845ee00, 0x483dca7b001768750021546e7002000ba0501c7e6150b00106ef63b80c005d0280e29153dbe0c4711486add448b32adf70a34c44237b8d2666b15a1dee54a9a5ce9737ba53a713f, 0x5d0100661381568945102c5ec850a03607130017460f90001408864280c12f888855ca100783a16f80001408850185d0c7b04b35caf60742df000018142e1072b30b4f60000c0a17, 0x28dd68b35d4522a040195689168c516351c8eb042e097b395620f60800ba05025128b148ac5968b35d00cf2854085097105f9158236193223c4c45298400d81b04005d028dd68b3, 0x63800ba050200c6eb459aea26c152aacf6874285220d882498850d14a344a65290d18ec824b04005f3707c4a8d9300168b322c1084a32f87d1a2083c2419040040a080c82000bb13, 0x428501b0382000ba05024522ac1a8d6ea553ae5762d54af556bf56abd62b2c78230c604627295820002810062948c110a860b829ca0e5b84216523d880cd04005680f040011c9ea6, 0x3c3e4c8864280cc2703911901269444a22e00c4ba5e00419ac372e0005c7e4186ca0005d1f8fc000302b0568b3822e82f136fb3036254f498005a25ade26005a2cd74050200d62f6, 0x42000ba0502304c72090c8a47242b8dcaaab2b80008f96e4c60d2f001766506001746edc003e25e05022190a03888560ccc72c4c14dc422e492840000c20e983028a4b7830000a04, 0x2d166ba2bb040a04529c1567b34a1d0a810fa344b0784832640002811826301ad166ba9313962cd7b214280d81cc000c8648da4c007c014088501a125e61381ca50c12b9a10126, 0x1b810c6302d2543c1f49c1000050215e88c13180d68b3982ea4d47a452a994d9fcca093c0bbda7aa93da9938913087c4acc5480006f654a99221c9e800086940968961e5ba345d3c, 0x90c8a4657548dd1c3064b2186030bbd94d046fb7599322692254825fcb01c143ac2e7a7b8200186f6531999257608140803401f0384848b7c141e4acf400df66135a282074c8005d, 0x1b95cd0802814000c96180cf67c24388a09105161f4500015d82050200cd28742a0429106c2fc90da0c208d41d99000ba05548dcae048221d0a812d3f1f40682000ba0502304c720, 0x31c824322918c19460982386e3000174ae0502304c603548c186c98214028d85f9ec90df18000aec10281220d85f92106da0c208d41d17a78f6002e81408c131aa460c364c1264cd, 0x42140f65e393720d3118b0c2e3f86bcc560a48940005d188c40050423e0f8050221406339430cf600423e0f8050221406c12b8c0c6801b94000495313c2051838dc005d2b81408c1, 0x2811826318140064f080360e7b001400a040185c290d1fb04ae30319ec6edd6c169ecb7531306e000185ca014868fc0abf5f4bcf6cc72c4c12703d8002052589ec00050200d0af8, 0x8904c067b18ae40e38723e81a3c671b8b67b0001408637ab80f600028106e7b3e2e462637ab806e003d9400607050e1f47c001747038000dca003029edd207053e9b8b459ae8f600, 0xca07b0a4400a041ba1d825734a04f818318c00c8373b2e06118413c9ca65f925060003031ce83001a9041d3e0000a041ba1e25110c1ed8257349a902820e9ec0050028106e87, 0xa0fe1a442f9ba202c172803ccd02812f1791015c0003281ec2837028118257181a50283722d9080d0ea99bc49180006e050215d02c1348c006503d851c8b606a98921f6c2803c84, 0xba206000018fe1b0e220b42a5f1b800062b34270282d129fe1ee50484d0e30001764605001764404000140604280dcf614180fe1a442f8b8ae6318a440e387900c00373d8c00650, 0x6f96c3a596736d3c697d8bc143a731fcce0207ab00400318c53a6a282e52237158dc00384b11078082f9b8b61e2cb84a00001a545a25729100003318c576b948ae06037868b4d216, 0x16895ca2f0018c9d20908100a301c490888e304a87f2c3a809bc82970bcb05b7da0410020000dc2d90c36c369e168943ccc17800c720908100a301c4911c601f910783718b25904d, 0x5a2ce4c4f5329cb662408287c002e8f86e0001808c64e38a989ec8648c01487429a41a2d12c0998130f36dc24d1800006c964298e22f34a3c20e50ab649a4a5528e4c43598c00003, 0x26320947b3d800f6de3d800072e2c070c41b2b8401d05578602b2687ad06e7b0000dcaec0a889aaa41bc9966570000dbedd0da785a256614000030118c9d20908100b2422238c037, 0x3da7938691f158a05b47931904a6f160381b3115c2e10073d15e2a9343d68372b800062d128bd985b3d80006303da705a25660bcb630000c00463270f8f67b00158a05b17a78d28f, 0x261299030000c10c0231938e2a60393c1ae464324285705041d8570000d0e69098b44adb661343ce12b80004302b9c54c83052140e0d720506000179a42e1072a0c000318008c64e, 0x3494108dc7f16410822c80168b341bfdfc3d42000125a3820c004e220bd1e9c1f31c985022000063e92238c0375a2ce4c57002edb8b459c987c003193860573da707c5628208b68f, 0x950de58b4599d4a04c421950e85168943e620a40818f01e819f6080000dd25916895987c0f930c4085a2cd08874285204be06125e0de1e87532080000c6edc86bf8280842820009c, 0x98c0000331938046648020d320908100a576393d4c810fa346edc94a386000018242c0f728200063274824204028086057278214c020000cc602181124121020158e4f748211c60, 0x1c24d90c9922051c1f304a87e3796338ea231311058e22d3e9f8061600192c826b79b21b1623117261600204e509969b6e126910006327008cc90041a50a87180c570935c8ba1b0f, 0x2c0450089038b000d42616d6e2c0018e4121020149c02332401069160c11a446393d02a60f80800b459c988800018ddb929922386000018c0c64e01199200834a150f20908100a31, 0x541d80065413b4b00603a88ec393b000460d312080086401625cfd05994005411428a8008642ca8590000c04639048408056393d4cb18642c6e30483c4582d4f270d22213859da6a, 0x64324b290220dcc720908100a573b0b61ed43e07912e16a87cb618313950e103b000944d5bb88b6890000d90c92c910c720908100a574f270d254779d8e20a0823dca435728e4c4a, 0x4f270d2540a2c21d0d930582a7418000282b4299d22100505dca140005056670a0005c266a394b47c004924a3893ae252760000c0463904840805161106e30949da4925938b00003, 0x8098ce7c001d0f88742a04b4fa7e018e800019f02c09728404c673e000067f30828202d729f000694a824147f3a0000663904840805161d8043164324b329470e176b9488c14a7c, 0x5cae02817869d0003805254e800863c444ed568e8600001808c720908100a2c18b2192593b0c170371c2951d2a961d4e8903e278d2952a02960679308d64ed1d0b000031687902cc, 0x33950467d76ab474b95c3fdfc141c82da65c03001389e2c95160ef1b2c872325b3b482235c99c700a4a950009c318c458f9011d0ce7e11bb55a3a7fbf80c0b4301800694e18c6274, 0x304a87f2c3a8e4830c18338d697061940c003e104c2410000c466706a142c1005394820076ab47439000c54af15ca45707c17434822b450500063188b004f9529193c9c348c0e806, 0x1d3e8785a049b82800318b004f95291a412102014708e304aa58751f818630c85b394e670a2b474fa1e168146e0a000446b088310c140018c622c013e54a4690484080503050708e, 0x348c070952d375be1b0300006315ca45702b874342c170aa2060000318c622c013e54a460a2e522b817352261400018c63116009f2a5234824204028e11c60954b0ea143e104c2ad, 0x2a07cb87120834d03a0007ce2594281ddaec2d17000030b029ca590000d02cc0b1500006318b004f9529193c9c34850968f2d828e23a00375be1b0a000c62c013e54a46030513c9c, 0x30005c26728180063010b1f2a52301968b35893c74b9488f678410a0b84ccc010013c9c0a05000b4598f4968489a3c5c41003fdfc3d1e800c62c7c8080cb127a948c3a3e1851a26, 0x5cba44d078488cd00d061dce287160599806001303e8f3482458005a2cc7a63904840805170194cb10fb304a6107a04dd24238f8a4b71dbb8489f15871ae06000b84c06661683eab, 0x848883c005a2cc7a0231818c491468054cb1238945ed083c250887428300c000118e412102014581e529c0102543a160f0900804000316b30202540a9648551600006b4598f40406, 0x981800024f1a43c100480004639048408055a2cc7a063482562e904184ee701105caf13230500c004e299624728131068f110013c9c0f040ee623883c12230e2952acf2a8240107, 0x121d0a013109a0f090601c000342a1c040d03c1e10e413090266a500444b01768dc02010000c0463904840805033e46e5771b29b84792a40e2a693cae5a75048b6010d878410e85, 0x26110a44b52834000303008c720908100a07530359437589ed1a610fa04a80f0380248560680006060118e4121020140e0d05041ca5916984ccf903800c4711307da1242b0340006, 0x34274181d35b444e090000c04061c38c6e63904840805920c53c9c349d12a140f19d06231cc201e0e4401c000231c824204028180e9c069c54c0903000069e4e0781aca0a0dcb68f, 0xbf024005dbd81c0063030c40520908100a3871c907f44a3d22954ca6cfc02ce2c3e9283c2d870dc67050040063904840805030e248310101c12670082820ea00800042683c25a023, 0x176660900176ca070041ad93103000bb6b02800bb64020017291148080120008040121318100a02030c402b85ca46f0e3655ea4a0793df2577d96824eb7f180af0085c0804005d, 0x46810000300da2d23714186c362b1812cf6603cc413349b032720d071e2760d001460e10079c5340e00006c362b45a6c604b3d980f3104cd26c0c9ca14f33b299460e0d00176700c, 0x8e9e0671e2f050005db984c005db883c00031b8a07e2946838005d8a834005d8a01c000300da2d2371400808e91f8a51a060000c0368b4d86c563025a80a06b3d980e281b835d01a, 0xb7dc01f7209dd028a60f06a8916a34c69209a54d29737a70327f3a0e124de640f0002edc78a6c401e0023562200b800036eb7dc01f7209dd00e0d18cc413349acde300c8d4ea386f, 0x1aab04400018040c1e108606e284686000060f13e630604cd00221b71ce6b37b80301f3ab904ee86f431e0a20b6e2d11a20568c97a182043830007fbf8160b00018020706ba41d6e, 0x244420706c5834182ab49c2e227321924d0c00176f1270600003030043c4f10cc60c18740506e281f98536a1113118a531aa8c94e16c95496eb6f249b61b0a000a2334d020f253, 0x37808000103050056eb786262099a5c01f7209dd122210f29968b3588687a209b98418089d214de1e000042802035badf7007dc8277448ae6627304cd26b37064e8de85433dc161e, 0x6b5d8540b004321611058000378bcdbadf7007dc827749882669359b832746f431cc043810a98f50c858440c00008182802b75bee00fb904ee818989cc13340f4d66edc0602e7486, 0x4cd26b37064e8de854301816113104400031b82820e52185546bc6a9291e2d0ea80220003006dd6f988266935bc5e6e00fb904ee937064e8de80431cc043853160162050a603777, 0xb55b00a05000040e0d8b00af16ebcdbc70565a2cd8eab931182800018080207068def16ebcdbc70118b3e58e5648321921970b889a110000c6e01bc5e6dd6fb803ee413ba0087131, 0x4c0640003088080b31830e0022846a401cb35a298e2ab108103036630d096a3370403000532cd68c56011584db1912114a236a08300001844020706c5a2f190a0a120465293ad11b, 0xba1bd0a863c04014e52c854e50e191017a050000c220202cc60c3859ad0022807185208d0c15a894510ac432dd6f07cb61b4794898e560058845f0b0006cc6290d094a30d800b01c, 0x5262b504cd26b37064e80378bcdbae00fb904ee86f3c2190ab4011882e0a08394b2153943864405e8180002008440b31830e012b49a05af16e9a8181737bcdc0c40c07ceae413, 0x55820000398c18020614234c20e5981404a6589581079409303e5b2217ca43472b008408000140378b70516b79b84c4120f9a5ca6b3709832e93a37a15000610a99621c10020d806, 0x383408388356e635caec5862280701abe08499189ca501000342167020005daf01800030081c1a061423411160d29956210211888040000c0206142340a0298c181021b0d88ac55, 0x200404610080004031b80800020080c5001000063e01000040403090100001b680800030081404376e572b6010000c0401]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 480904 235168 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 349 52 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 235168 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,5,4,6],[1,0,2,4,3,5,6],[1,2,0,4,5,3,6],[2,0,1,5,3,4,6],[2,1,0,5,4,3,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 257904) = true := by decide
private def ptags_4 : List Nat := [0x526710005e4710005a471000524710, 0x5a871000568710005e671000566710, 0x5e4810005a481000524810005aa710, 0x568810005e68100056681000526810, 0x5a491000524910005aa810005a8810, 0x5e69100056691000526910005e4910, 0x5a9210005aa910005a891000568910, 0x5a261800562618005ab41000569310, 0x5e4618005a461800524618005e2618, 0x568618005e66180056661800526618, 0x5a281800562818005aa618005a8618, 0x5e4818005a481800524818005e2818, 0x568818005e68180056681800526818, 0x5a291800562918005aa818005a8818, 0x5e4918005a491800524918005e2918, 0x568918005e69180056691800526918, 0x5a9218005ab118005aa918005a8918, 0x5a252000562520005ab41800569318, 0x5e4520005a452000524520005e2520, 0x5a272000562720005a852000526520, 0x566720005e4720005a4720005e2720, 0x5e2920005a292000562920005e6720, 0x526920005e4920005a492000524920, 0x5a892000568920005e692000566920, 0x56262800569320005a9220005ab120, 0x5a462800524628005e2628005a2628, 0x5e66280056662800526628005e4628, 0x5a282800562828005a862800568628, 0x5e4828005a482800524828005e2828, 0x5a882800568828005e682800566828, 0x569328005a9228005ab128005aa828, 0x524730005e2730005a273000562730, 0x56673000526730005e4730005a4730, 0x5aa730005a873000568730005e6730, 0x5ab43000569330005a9230005ab130, 0x5ab43800569338005a9238005ab138, 0x5ab44000569340005a9240005ab140, 0x5ab44800569348005a9248005ab148, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0x94462010b1462010a9462010a146201, 0xa9882010b4c62010a44620109c46201, 0xb4c82010ac882010b9882010b188201, 0x944a2010bd882010bd482010bd08201, 0xbd0a2010b4ca2010ac8a2010a44a201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xbd8c2010bd4c2010b4cc2010a44c201, 0xbd083010b4c83010ac8830109ca2201, 0xa1ca301099ca3010bd883010bd48301, 0xac8a3010b9ca3010b1ca3010a9ca301, 0x9c4e3010944e3010bd8a3010bd4a301, 0xb4ce3010ac8e30109c8e3010a44e301, 0x9ca23010bd8e3010bd4e3010bd0e301, 0xaa0c4010a20c40109a0c4010920c401, 0xb4cc4010ac8c4010ba0c4010b20c401, 0xac904010bd8c4010bd4c4010bd0c401, 0xbd904010bd504010bd104010b4d0401, 0xaa4e5010a24e5010924e50108a4e501, 0xbd4e5010b4ce5010ba4e5010b24e501, 0xb4d25010ac925010a4525010bd8e501, 0x9ca25010bd925010bd525010bd12501, 0xa25060109a506010925060108a50601, 0x94506010ba506010b2506010aa50601, 0xb4d06010ac906010a45060109c50601, 0xac926010a45260109c5260109452601, 0xbd926010bd526010bd126010b4d2601, 0x9a507010925070108a5070109ca2601, 0xba507010b2507010aa507010a250701, 0xac9070109c907010a45070109450701, 0xac927010bd907010bd507010b4d0701, 0xbd927010bd527010bd127010b4d2701, 0xbd128010b4d28010ac9280109ca2701, 0x9ca290109ca28010bd928010bd52801, 0x34000000240000000c00000004, 0x840000006c0000005c00000044, 0xc4000000b40000009c00000094, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x55400000334000001d4000001c4, 0x594000005740000056c00000564, 0x6840000067c000006740000059c, 0x6e4000006d4000006bc0000069c, 0x774000007240000071c000006fc, 0x7bc000007ac0000079400000784, 0x8ac000008a40000089c00000894, 0x8dc000008c4000008bc000008b4, 0x90c00000904000008f4000008ec, 0xac400000ab40000099400000914, 0xbc400000bb400000aec00000adc, 0xc1400000c0400000bec00000bd4, 0xcf400000ce400000cdc00000cd4, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xefc]
private def c_4_0 : List Nat := [0xc10025a9ac0802e6a07ad56af5bae576c161bde00cf035c84f0000b9bb96213c0001614fa7802a1615bd84013f7aceeeb7ebf8027538bf002e77472dd66b3299cd2ea0092cfd333f, 0x2f063048a112983ab55d9e916ed6e14176002c3d6e755ba2828d26bb55e9127bbd6e9329bc572952abcd76972bbd582992cb0d369d4fc02f7025b92608ceee5885b0600b9c0d7216, 0xabb1d765e2d85478d41fc0979035c84cb6006389c4a8b5307178b6451e9b6ec27af0017392404bc3f4db5031821222844bc53070bc0028e0c92c72c5ceaaf5acd5d6ebd520907924, 0x495329900481c460c2000a258b996e8a5e24aef06ec3ea35b0a87699490bc2d801767a323b5b0a83f14179830036552125e0009e47762ec0141a250cbc002c5cca3557ae0eb249, 0x2461c006171d4220fb9115f08f5c324d411515a153b098004114b9c380220fb7aceee7554cd66af3299cd26b7ec2b8d23227214308938aa1612b88001914ae5c8770c0024945d585, 0x4bba09eef2e170008545c65505c09039585c001e646fd39a15170c5425c24ef5496514db77802128a82b70b9890038a41217197f10007dc40ff50aa944a06171e1d2294ab61140e9, 0xb0a09151885b99524f4699ce6120d27542c623170005171390fef57f625165c7cb8cac5c001fea155ab281eb58ad572bd5fb0a295389459711a12541588ee82e000ff8942ba63279, 0x38035e6d6429b1869b00409e06c77801eb3bb9d55335923d5d8b329993e693a9ace14200b9a65caa0288b1c87900440a387723ecff50aac8310917ad59fc5c4aa82b096ad572bd5f, 0xc204126b18a9dd0ac55c014ee00883d67773aaa64c279acd5e65339a4d5373a9c26c00f5885cd32613ca848efbc293dc8e838109e6ef2ea6d36004bc8220fb2110c8c3e912814c9b, 0xe12ad38da34f200ab5b6ab6e1c256367d46c1da6213b801f7103f946a18772171249490b8cac4f3bc513c8208bfe12b94597001107dbd6e6994de19caa03c94458432838e449d, 0x95532f12ba6de6594ebd53f004cc0930012528c9a4e5cc2baa8346a1d2289493b8b4f374a2d2aed5594d2eef5795532f15b95d36f35c9653af55db05869e4c96a6af69681bb8ce77, 0x2dda6d0774abc88e6437b60ee0079994e0fa3b80265332d800a25b2e61680a03bc711b1b260dda42dab554fc2184130005bc2d014146a45264d272f145d574be5169576beca69777, 0x7c95d328c442e58c2a4e8783ab8599ad34003b932c4a96c9e53a992291998bf2aa64016253334221a433e13200048798cb9530d50c41869e4004cb150a82499b5b2eb35b5962696a, 0x799e890707d43d36d85435972a6728a58a9e04a6800b9531b880f17280020197c3c4dcd60023110b9628a93c1c0f2dd64684d80099623bd468541aa54ea4492c3a9e47a239bde70e, 0xaf57ec2492c3a9e67a243c8ac9b8420a3a5542b713600793aac48a343f9729b6b2d564030544536006b079b09e15358009d64078469e4d800b04cb11dea342a0926a953a92692a56, 0x2c12536957911cf4573ba6aab56ac56ab95eafd85d4d95aa0a0e998725224fe40264009b2bb65344cb150a82492c3a8ef118ea48ab127f37106b5001dc9962a15053555ab562b55c, 0x24924004c3b926eb0abf4ec920026588ef55a150492587526aad58ad572bd5fb0a6cae95791e88e99453f9725388c75240a2aaf5c20d24800a68240c1d8c2a11af8a6002658a8541, 0x4b214289157c55d6e40a9a8ecf12600092f5a840d729629c9216e3c12457ae405181ae550054173034b06a48e685e08e8bd5b030a6009f924a08d74438de91503905a2b60930013f, 0x21119e6a60a8715e74003d6a15550582af5dadd70c0009f926fef5a8554986127ba21c4748a81c957168aeb6c267d70475db0d80980024dfdeb50263a4aa8a4640612b76db61bc5a, 0x54206b929a5cbf246b84d24bd8f834a6007aa44ba8a8194d2e5f8fb5d265d004fdea9130d42ab015bd84c071aca86ae744f318ba1c0a47d72a649a1c810d2e800ba3e5f9740049, 0x5436ce829530783ab659854d4f114800522551b29a8141e3cc52000ca60b2f33a054e80024ab4e800a82de03035c84cba009f926fef5a813cbb1429a2a12b70627d542d1809da853, 0x861d81a916b9dcbe9900125c67700125c876004fca050004fcb85c00125b45300132a05314a2a06b94b866487409af41e06860a40049571d000f5a855603095bd84c071acd5cba8c, 0xab9d8e2990abc426a61d095a825002d0981c4c80092af260027e4824002ff50260a4a65c4ca2a03095ba142a9a138f19c29001253e9a0014efef5a840d72974c49204e909a14a0bd, 0x30268535913a16aec36a1a8d83c5a3c4262500096a08a4114c52035ee080c0f862640049550a4015014895146881ae5cc135eac03a7a5909400f5a855603095bd84ba60375649070, 0x4da7d40a5360f47ed163804e2e6299a47a00bb5e13e9f004feee9f004fef29b003d6a15580c256f6130564d9570aa6852271e351320075440e26c003d6a15512a6603095bd84ba03, 0x5ee0a4896572beaeb3acca5612a344add32c46a0702596b8363e91494504a009fc9d66009fc995e0050290d8231e34d5a505700092c256802a0254ca297303bfbd6e813925ef057a, 0x6b31980467200092c06000092c16b0027e6167001222c698b62c775aafc013f27ad4005046a65b26948b1e2c2d5700092df4c8027f4d4b0027f491e802fef5a85544a994540d723d, 0x8c2dc4592580092e271002fef5a8556af5957ace532a95cb2e89f4ddea8d481ed2a974c4b53a9f80c0af4c16112be9b25a6712e48c6c110cce9d58875ca00572fdb31767188962d, 0x259411a996ca09222c8a4395a9216b88ee4a2fbb87a007adfc4b50aad5eb260b0d1a903da552e9896a753d5eb394caa572cba27d377ac0605c8e51631896733da6552ad772c5042d, 0x501411a9954b65227025290484b569c45f168a20896001231d948217c5096000102e284a00096fef5a85d2aaafaba7d67594dca68c60bd4aa9161958f6594aa5d312d4ea7e0302e4, 0x7adfea03d50094965938319d2914caa5045f8710836a14e98000f5bfd407aa02c9c18ce948ad5b0772aa2cf28638ae204744e8600c46213c9d6c43e17c007048bb4e3163bad4b200, 0xa83d6fe251e92d4091383a58c5930338ee5f410a406bd520181e3b17c323c170b801eb501ea81227738b62fe5938319d25545ae204178717d6c0607c4c5e0c5217c00420ba742e00, 0x673d6fe4b6c1dce2ed2cc38c0b852a104d156b0ccb2002fa68527412015a91519980000607c54be007ad407aa01285db2ce3b9c5b17f259218cfa4c10a069d4586d71005b03cb200, 0xbb659d507adfc7a4b5c294f6538ba144f156b0c8f600a80f54abd5c16540250bb6490ce7d3d6fe4b38bb4f715428a52c0345954f60024b792c00190cdac7b005407aa01285db248, 0xbbe9b2ce24164de7b071c5da5f301d16ce80d838007b2c85ea0f5bf8947a4b29c5caa0e8ac010a0e000942efaa80f540d924339eb7f25c5ca6822a970f6745406117022a800b225, 0x9f95c4a00a82de120e6705d52f90e22d721b004fcac1700541ea250740612b72ea2c2e910db6016ce5483801737fc0612b745c0d72130d801f4d92d339b617005407aa012dfdea4b, 0x49031f0740c96800597b03134293a0b44e1d52964001c54a2c26f805354b25a2e09c4cd62c8014aa716170000a0e834e9130a948071c2d00092552c801bedd3115400fc7f2487a00, 0x3aa095749c1403716b58b800098701d50874512a01739e146e916149404c3885406ea2d002a0b78483836d83ba2d721c548947a5942438b4d57b450c41329005aee9739e0b200, 0x1c3346a417c0f4013fa11800059a82de12d83ba307a5a06268522d1809da85a005416e596c231721c1e9de12d57b04df05a44210b85d501c0e2eb5b1ac2af22d000582d683584c5d, 0x1503daca51996400fa6c89482001ed416f09073382e1b3b439f2b542230c11d5cd04384c01831f8f6360543600a82de120e2c9699c17873e56a8842230c11d5c8f682010e1c13ce9, 0x5c904b4fc7f0283600a82de121b6c22d721c3b8f41c59872561e5a28182824838ad9e60c0abd8b40087070eed84f130540c4ebda28190a804071a2d0001d50442121f1512a789838, 0xa82e1fa0d3c000360e20a29fd50aad597277170287b235c034b4003bb62a01b0710514b90e028b314872052b0f1e8017aa40e83446ab918b860ad601885c000754212b71e86db08b, 0x20b382ee1873e4a8888a8f401500d838828a5caf4380a1eb382e4c5643a3c545a84c2b1d0080e340100540360e20a297355ab3f8b417873e56a883c2122b1d6603462bd66804b400, 0x6705c7a76873e41e882643c345a00105b0773a03e3e784ac38b4002d540360e20a2972010e8347ad83b9d13a2a131e21c951bc3e3ea06a20430718a3cc604856804008842454f000, 0xea0510088a439cf1a1f1c80cc3591f0b400075413ca3129221ea0a31428e5900540360e20a2972017c35cb4bd0e1e1b0772cc392a19879d1020c8a00400ce31ab0f000208742c5a, 0x382c01a006c3e42e040006c1d5020a2972015c0119c171e9da1cf90683d10f82643c340100540360e20a2972015c075b0773a2741e2a7b85830592d17e2b1a02010001c45059f018, 0x43450e6b0591e8b40074d41fcf838059414182c64c0bf42818525a0003808010dd4114b90e07822fe7c35c1a1a1eba47a000da041d50444521c173ba75562a1b9895aa4180f40068, 0xa82e516256e18cee744e83c50fd530e05aad3d802a0b9070100355381eaaca2530a0e600582c4ce72000f41c0400844b4950d439f10d4317c01505e83808010dba4b48b8285a1a80, 0x4cb518ac818a18ce69892d16a0f3b8c400010dd42aabd2f8757272399c2aca453088be0007010035074b192a38871e4e600a82f47a1b0717d727239ba58c7b1c27148442f8001c04, 0xa917c013fa9938003d00838be1c058c5d2950a4789a0007012a0b945804375518d58e0b133bd0d29c27135b831001b4ce2214320d200a803808b945ae0021b50298e0483d08850fd, 0x268221a161e86a0a8b7f078372838129e04b35b3544401343998841100037505c808e528252914c22010015eb325002a0b926804375105928048d3044683542717d4ccb11008013f, 0x78621816003ea0a185d2f4060b0ac2c2c002ea10220007010021ba80f49a020e04410bd86858350545bf844a0a0ac05860571411a9956c3904241bb3c040000808220e0254038bd, 0x22b00446206b80180600542aaa0ab0068260010b13c505fb38ee2d4d038085c87045700607895461b18889041d89a48185a11000933f0b08800e36c37d5457840591655700317a06, 0x4e8301e2a91a8ce031000342e22872896a070eb34f0356b81c013f238880025243a422004f28c900d000081c040086ea15550506ac2c3027946ce281dd7e5c16c3934d608ae00cd0, 0x4508c54b9523500e9d6b1dc4c1d198317123421721c07000080c0d9412837501308d482600540368a5c9dc0d28250081c04008c570a5133586627860a47e0c89c8c066c130003a74, 0x383601020080d28250340e1d54894a029233351c9065c505e0100339ac2617891c108290f21629001419cbe659484c00118a9028867874000203036504a07010021ba8045524c, 0xafd840412030d80e745422c50b87ea981e320e14dc4d455890c4ad010019c17112b532e8122d597124001c009d510880c00a8554020e20a46aca04a2a41a111b1404d1217a3a2202, 0xa8280040107556b15aae57abf61452e5fc1c0f24d7aa49182d9c253a0ba3f220c03c0076568c0160001006a0914a0d9fc0d452ddf80b03800020ea855482914a55ab0fe5056ab95e, 0x53229183422b501ef68202c801186a1c10000a0ea1f0d4383c0150500040e0f3796404b752229721e591a18c0840860ecad059c4490b1e419e61a040019c5055b34c4346b8600059, 0x84c1026f886a1d0715098012a3e8f86400020708e121887869f0138205c32a80c0010f0d6204cdc6a823c12e1a0025477040c0027f35078027f3405802a0a003808020e2c82038b9, 0x2d82c1e01074f9a83291864df3d744f2fc8d5ac55509602a3d702742b440a00a80208ca60e00854a00396c160f0083814189f350641909a29fc6f9eba2797e46844ec4c060280002, 0x1038702387a051acf038000350aa816ac2b028000550040156ea4118140150041194c02152800e0107070140511861f8f6081bd50ce0b9d898710abc80a00050208c02155414007, 0x224b9812f31cc1c2f43a80c015003adc9528a09800355ab24404590e2e5626e63140ecad168200001a8556ac910280914b9039643c9d671d95a2d03802a04a94504c001aad592205, 0x46a42fccd9e1127aa49f0200005a800d4006010041d55ac56ab95eafd8514b97f0400e00028041d50aad589491944a6832a304ae58075b820710f469418a7616a69acd20600daacf, 0x87a2918955bc1028010054006a0070201411040001c0887a540b5001a80026f62808ec7164bc814d4198fdc3157b95108274b0280023180edec0a00016a00350004dec52d82c1e0e, 0x648140162a1506e4029b4d6685bb7db406612b3e512d96f8b042c201802c542a0cda6b342db6112640b198421f6480c0171b8008015007004040501a800c07489bc10c52c87812b9, 0x9ccdc0e0000905126502318fd6201cd8d80f0596c0c3903000933f03018009115b04c2d9610800c009f9240603004da8562a0dca6a029a16edf6d018acde056d0b4e2c901800cc21, 0xb3db54141b7180820a448952aad108e60e0a000040d4050504c007055144a76568b40c007d43cfc0a004fcbc07000040d3b0382012d9241418c0600004ca7e63024013fba8200136, 0x41a0604829327f33031d80e3eb615012048027ebb070027f830600090506302800060503214096c920a0c603000020a03598196720826c736b203cb60b060027f65060000206, 0x81a8141302819c5004a58427f698400001a0504c007a28959ca04487dac211cc201200008181336b15b0100f0500c160d2dda6d09136010721f56b599c06004fed40d004fed60a, 0x69010fa0200496cf6db75bc041008960a2d246c71a638010024ac130b0840d954b7c24a223d06847f27b482200a15ca8210000040d4050504c007a28415a211ca6512968385c0c00, 0x4b19090503eba58ae8210240002009219c66024c4b60b07cd8a07f7681c00060090c42d6020028002010000206500800499670252c0200018034050082826003d14822c21884fe02, 0x10040f0200008020581000050216c0800024c40a00008180e2021a640804000080205020880800010040cce03a591209b14dad80807828820b0696ed22cb401c0002008199c07, 0x8080c054ca58ca7e112d5d2c574108040001004cc7f0281400010101c060c073b1b0a846af1da65028000e0200a24c8993300cfe7d7600c00010158a6c080780c16ea6396c7203, 0x20080336008000e03]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 480904 257904 autsM_0 autsA_0 autsB_4 specs_4 [] 9 9 511 63 320 49 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 257904 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_0 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,6,5]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1290144) = true := by decide
private def ptags_5 : List Nat := [0x5a4710005647101000f38b1c00f18b, 0x5e67100056671000526710005e4710, 0x564810005e2810005ec710005a8710, 0x56681000526810005e4810005a4810, 0x5ec810005a881000568810005e6810, 0x526910005e4910005a491000564910, 0x5a891000568910005e691000566910, 0x5a261800569310005ed210005ec910, 0x5e4618005a461800564618005e2618, 0x5a8618005e66180056661800526618, 0x564818005e2818005a2818005ec618, 0x5e681800526818005e4818005a4818, 0x5e2918005a2918005ec818005a8818, 0x5e691800526918005e4918005a4918, 0x5ed218005ed118005ec918005a8918, 0x5a4520005e2520005a252000569318, 0x568520005e652000526520005e4520, 0x5e4720005e2720005a2720005a8520, 0x568720005e67200056672000526720, 0x5e4920005a4920005e2920005a2920, 0x5ed120005a8920005e692000526920, 0x564628005e2628005a262800569320, 0x56662800526628005e4628005a4628, 0x5a2828005a862800568628005e6628, 0x526828005e4828005a4828005e2828, 0x5a882800568828005e682800566828, 0x569328005ed228005ed128005ec828, 0x5a473000564730005e2730005a2730, 0x5e67300056673000526730005e4730, 0x5ed230005ed130005ec730005a8730, 0x569338005ed238005ed13800569330, 0x5ed14800569340005ed240005ed140, 0x91062010890620100569348005ed248, 0x9146201089462010b9062010b106201, 0x94462010b9462010b14620109946201, 0x9c862010ac462010a44620109c46201, 0x9188201089882010bd062010b4c6201, 0xb4c82010b9882010b18820109988201, 0x9c4a2010944a2010b5482010bd08201, 0xb4ca20109c8a2010ac4a2010a44a201, 0x944c2010bd4a2010b54a2010bd0a201, 0xb4cc2010ac4c2010a44c20109c4c201, 0x9ca22010bd4c2010b54c2010bd0c201, 0x91ca3010bd083010b4c83010a4a2201, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd0a3010b4ca30109c8a3010b9ca301, 0xac4e3010944e3010bd4a3010b54a301, 0xbd0e3010b4ce3010a48e30109c8e301, 0x920c4010a4a230109ca23010b54e301, 0xb20c4010aa0c4010a20c40109a0c401, 0xb54c4010bd0c4010b4cc4010ba0c401, 0xbd504010bd104010b4d04010a490401, 0xa24e50109a4e5010924e50108a4e501, 0xb4ce5010ba4e5010b24e5010aa4e501, 0x94525010bd4e5010b54e5010bd0e501, 0x9c925010ac525010a45250109c52501, 0xb5525010bd125010b4d25010a492501, 0x8a506010a4a250109ca25010bd52501, 0xaa506010a25060109a5060109250601, 0x9c50601094506010ba506010b250601, 0xb5506010bd106010b4d06010ac50601, 0xa45260109c52601094526010bd50601, 0xb5526010bd126010b4d26010ac52601, 0x8a507010a4a260109ca26010bd52601, 0xba507010b25070109a5070109250701, 0x9c907010ac5070109c5070109450701, 0xb5507010bd107010b4d07010a490701, 0xbd127010b4d270109c927010bd50701, 0xa4a270109ca27010bd527010b552701, 0xbd128010b4d280109c9280109c52801, 0x9ca29010a4a280109ca28010b552801, 0x240000000c000000040a4a2901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xc4000000bc000000a400000094, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x61c0000060c000005ec000005e4, 0x79400000784000007740000062c, 0x89c00000894000007bc000007ac, 0x8c4000008bc000008ac000008a4, 0x904000008f4000008ec000008dc, 0x92c0000091c000009140000090c, 0xac400000abc00000ab400000994, 0xaf400000aec00000adc00000acc, 0xbb400000b3400000b2c00000b14, 0xcdc00000cd400000bcc00000bc4, 0xcfc00000cf400000cec00000ce4, 0xd4400000d2c00000d1400000d0c, 0xdd400000d8400000d7c00000d64, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xf1c00000f0c00000efc00000ef4, 0xf8400000f6400000f4c00000f34, 0xfa400000f9c]
private def c_5_0 : List Nat := [0x9f8ae8141825086945bed1aff48c06430382c1e47241f486102af96f9612000a72794e58c90013aad36611be9e0ae44009ba4e40013d3c22d0c5a1f951cc5d21b2b1e008f4f5073d, 0x4f63e219048728009ee3c489038ac0f13e43cfc423ba029724473d07d32b44e9088acac9800f09013e460830791f4fd1a480004e387d201031cc880048c28f47c4320a754e4354, 0x5ea05db0e3e019b6ad2c29df8155e80216d93443801848eab430bd0063c489038c384e745ea40018f12240e2b02d1e3279496b09868c5de447a6e47a943ea13639566150c81e1d0e, 0x4f8032a1a4fa7c001e0d2832a006e9d0f67a89e4c00b46b375fc742eb61ba003896960d21ab7400782d35d1624c8a2562c28f47c423b1a58e414e742defb62908aefeddc06070583, 0xa724c7e86122d9e0387bb8900f0004132c30783c0005a3c539263f35177269f4309c48b64f8029c934fc132ce8cb935da7e0a46940114f8012cc80a65c00d7821872c004fb89c081, 0x482d97a2438ac0f08958b08423bca53b24b79f87e809d5691d32454b321940d3412612e00009ce8b15e800f0bd73380d4d74589322b65b001e0d7458916c387138102e000398ae9f, 0x61a31763d609b91ea50f81d42995996088c706040cec58492566001f91daec1004f5c18f482d97a2438ac0f13e43cfd38211dd0324473d07c0e9960ad13a451eb297c495f0027b8f, 0x3c63c48905b1c5605a5eb8322b369c4c8e6e3d5394ad85f6483e194ea65ca452c1119824004f723941f30d1896640dc1a6071c6cd0be004f4f18f7064520b65e890e2b02d2fb292d, 0x6240013dca4b65d2f984c488c21e234ee57991b9ae36748b8b4bf5a0f92cc806c395a062d0027a464b3201aad09826165a004f44efe3b887232d43cba5e579835e626e99110013d, 0x96b091a3c2d3f9fea43ca414e930fa84b6b71f180bec82d0029d4f49d4aa350308fcd4fe5217727964ca182f957b2cd26007134d0074822cc00275bb08789900539fcff3ca9ddef1, 0x94cae5421004f448442d4f90f3f108eedd407f3feda7915a9d32074e87d12912e99db2743d2fc0e00049c97e670016d12b15baf4e40735c2db70d3381c00e67396d32009e8908994, 0xc818cd6544b320fb1a8d9982692178c56e24004f4480745a187e549f4fe814123d084277a1d11904ea34128e7ec83108207004f47f3e43c7e413fa054dfcff91d513325961064f28, 0x2c110013d1fcfa7f40a0d088e21a1d109d468251f204131b1042009e81d2e8b1fcfa7f40a0d090f43a251a8f9035890da205a090013d4581d2e3f9f4fe8047a0d0a864e825128d47, 0x108fe7cb438111cce74db48d8164f3902a5a004f40e97458fe7d3fa021c4953aa47e412392c9e5021239072529421109d7dbfe030382c1e110215723e4b04400410c7010a859c8fd, 0x273b8ce009ea2c0e971f968d6e621cf9ce6c4f17d521f4a9515c9b42cfe80871254ea91f9048e4b27940848e7004ac1a4c094854a1126fbf608fb009cccd02008027a074b9510a8b, 0xc05230390c11072583426102a816fbf4b05a004f40e97458fe7d3fa011ca8852d1adcce74d9b0be9e54804cedc6913806fb8906c02009e81d2e3f9f1adcce73627936160ac0dbe69, 0xa45168c01004f40e974588402231fcf90e24a9d50545a819c1604142648e41580830c6f5060027a074bbf5f24e390027a074ba2c4201118fe7c871254ea93fa05068433bed16ff46, 0xa9c8ea92593ca00296641f454ee275168d48c81ac82445a4a50804008027a074ba2c7f3e43892a75410cfe8141a100454232d40ce0b035907248406161c815a6c069863a5bba944e, 0x4b93802541e0da3838292b8e6009e938b4009e81ddc014bcf90f3f1d8ae80476b9acc71a330c16e44004f4a841004f48e24004f6800c004f40e972a22c7f3e43cfe3f40905068424, 0x53946a72c22112007f3fcf288004f40e972a259900da70047e2135a1f243b5a01202160abf1c858108000e974421088502d14a3886004f4e60103a5ca838293095c3b290027a07, 0x4588512074b9512cc806b95aa4e01b7e02920b248013d03a5ce4882c395c84e303a12400459c91058458027a214481d2e544b3201a1574961044e771f6351b789fd16008e4750482, 0x81d2e1541139dc211718dae47a04fe428961b09763d01af08e009ec7e4089003a602593800db421004f40e972a259900d10a2516920ac0504032736ddc473ec6a37073f834013d, 0xa754c02074b91d16a70aa089cee4921d8295173a4b2b1238027a0103a5ca823172156901022c400c3612ec7a035e254015415a4800882c22c013da701d2e474f28c7e47004f41b4e, 0x984c48f329be1e73889de26798a1b62f1d8cc69c801329accc8e009e8040e97a754c1a47392211659722c49c3a40b7d731c90888708961034013d0081d2eee72a487e87588027a0d, 0x9fb468541518027a074b93af985be83402541f9c87689bf6190b22bfc930127c0ca30583c20586c50954ae58b15a1b56c1551aacb0a3003f1c8585b000ac60642c4013dbe6165d2f, 0x208050e3b42835cce7581b0089e5a00db64333b70b4ee181a59c67004f402074b83546ee223066561b15d662b6982dc5763b7dc41a00974bd6e00ba5cd6c009e8340e97275f286a3, 0x430027a0103a5ec64eb8bbade2b338000e9700cf90f3f06090ce7377111ae2b1739a3466220000e979f4fc182400a1c764143034cee673ac15c6c21a79b603338000e979f4fc1824, 0x745589d57acd6ddd5c1757ec016004dc2c16004f40e972735ddc0d00950fb38644ea783c42a5606b40b28cbee1508702c0003aa5f61c518000e7b8a1d412a94a802c2c3612547a8f, 0x1e8951e1501c4408967f9c002009e8041a074b859822e27254a83b44a16420458ad12a00be615d1863925400b0690d85c009e81d2e3f00d86c5755b19d6f3098cca69539b2182c90, 0x284705c00220040e9739812c362baab15a0d0f99d568f5b8882c8812cc844009ecc44a009ecc02c009ead81a009eb0408009e83402074b9502cc1275f05c732947102953930d84f7, 0x1744ddc05241c5280400004101189c18f67d850b80001b0905581e02a62264b110027a3f038000e01008012e4417012c20100800444400a32c57533834020022004448403a5cb452, 0x1b0ed0a1e56a26422b58ad0da096442c263d000046c1e0ba16383c1c3086c0000df1588c0d0da3836005f2fb62805fad6b7b28584425b44cad36a170027b661100002070235c4408, 0x3a2642b14b320142a5a0f4000744c84085730b246c0003813282b64888008990c8a496cb7c9acf70b108ac807001040e042d5f30a2e122d46c3dc301000010216af841038b848b5, 0x1008000140c73081a56138013dc1134013dc012c00010f029584424000020808c288800008886cb503a264277370b87a3e1fbb5ac2a052287a009e9347e009e8f87c00008886cb5, 0x38886cb51eb24167d2400b2e851000800011f01c083d649f416221b2d5132145081da3fbe8bafe7a25e049b832711158a0540141d84278d588b00114c72af010007a3644c85c6fb, 0x12cc88e7a9bce206449d2b27805070d60222000040e050702e02783b3fe06281ab0c1600008141d010b82e067a4345046757f82c0035618e450fb058025a8c5208c0e00008111321, 0x128f56a6a3092e34ce072b15a8c0387e649a479b4590a86128580000844cca02580002854b00a5ab70b09417322b088f44456235400e8d46ccc361e8005e645c0d80001014b56e16, 0x2b1b46ad61c00002854b00a5a04160a478c9463081c308d18444d71d0e22e2c000081622110010a960101058c93b9e00efe7fa4050935c2d4b65f3b1d1b02c000050a96014b56e16, 0x498a16ab83b1d0b6d814800052d022590a2c1c324ee781481d10fe7fa414e28499811cb80f96d402c0000458854b00a5ab70b094087d191fa351b089fc629857b0caa2363a21d332, 0x268016a8a969d226386b3608c792e29974a20f8991a4a000fd4ef94113c6a154211800011f00a5a88523f926a75a814e9131c3587ef97b0547a009e9187000160f914773c0a5fcff, 0x408c9148b07c02968f49c9f5293c702e1fbe8359638822263d00005acdd1fc11ee1a278000204648b07c8a014b56a712529411131c3587ef70d1355ec3298d63a4e000c47318, 0x268009a87974bcd53098b74f5349b138011e4193400ed1e0e986c21c89e30f2178bc0004648a4583e4500a5a3d1e23186c243644704d6b0f400046480a5ab70b0947b322b9b96a3d, 0x10b07c8a02324523d17cb56e1612bb47f3723919102e1c6589a71253c950f7043609c181ca38940071c60c84e003a26f7c26df5dd042747e417e909ea7edda09ae849ba2d268d48, 0x160f9143f173a0ae6e5ab5c743d00008583e4501192291e8bdda3f1780008c9010b9d0772b9b85eb517800ee7803a407a0002324583e45008523d768fc5e4a40c74a639578a40001, 0x309f56aed0581c0001014b6a756abd66b75c8d3bc235f560a40001071f80eed03800583e450080829178f5ac38250f05b1a8dc14fe313db421aaf60130080096a310c4a000a408c9, 0x562b518111ac563a1803800020ebd8a4013dbb898002c1f01c70d61f811140296adc2c25309f66eb523888884646aa1405c132e81600020b07c8a014b56e16128ba644a1f81ec029, 0x88503a1a8b81c0001014b56e16128b07c8a0201c78324630d844a070c0711a6b0fc74399be588e22233e1e479020000204160f914029681c70d61f82edee8b9036ec26bc5e6f429, 0x8c02c00010380a5a040f2b559040e86a05170304e160b00004052d020795aac0a0449007058622009034280e000081c080296850901e560455b028b8183910058000202968103cac, 0x562b40e0b0782a090b0e8681206878080001014b4081e562b4160f03820140d8c074350f0500002040500a5a1e560215a180e43c1a000081c052d020795aac058201502850683013, 0xd0783aad0601a161307c5c1800008103cad8207435028783c130b0600004044382c0007010128407000280e0b038027b41058000e0c0500004049f81c00029f0100001014b4081e, 0x7503c000273388d616000041602820683e0f7545c2c178e458b43464ad4bae6599881e00010100e0b8226c27432d0d192b52e9ad661600008089bc9290260040206380d000040904, 0xd0301a0f858421e384b1b4eaff799e018000082c0404820681a0f85818f89d56c342f1c2d0d192cf5a9242c6c2ea798a100800004040082e081a07a755a178e16868c95a858c85d, 0x601448c9371e82ed28083500d6819881e0001209ecdf7c9601a00010100e018203138ac0b836868252b7df25c0600004010581018ac0f272085a1a3256a5d54294ee0d000041504, 0x37294e8ac0287aa7543d35a062a42842101673a64d0456304000d6819882c000102c02040503048c937295581ea9d50f503152444e856b1d21e0f4e1746c4e678dc8ab8080001401, 0x5010200c12324dcad0987c44000081c140b020081824649baa754aaab03c100d516b01dacd22b590ae836bd920ab7df28b080027b460e80016331fa14340000810140b0103048c9, 0x73a74d61871820000a0202c02220f03048c93754ea87a0686a062a42b588a6867890000b03828080206091926ea2876919006d4ea955ac566b55d0857b241f0aa754cdf7c9781a00, 0x8100400c0cfb1a08ab138ec88970dee58085c1e000502004388db34fb031f94dbc0d0002802080201c700e0b2b07e1fa184c1800050040404061e82008110781e0d0d43dac24, 0x139c1840621641a0fa1ba1bd923e87c241b4e295e8df2e034000a04008080105b9c184006b10b26b1c0fe06143ec68227f4e2b1500f0805437017181468b50780004044f2a8b810, 0x24a715e430300004044f29d16130001c0404a183c369e53a2c20000380a86df7ca2c1e000502c04411c035acb41f8edbc0f578e41a000501c04081c50dd0de3e94e060f0001c1004, 0x31b440b40300016080101002e7080372f53aa248fa130f86d38ac0f06914986b39232060919450c68b9440c00008280408739e96a6306e5d64093a92dfece3801a1006000080806, 0x9d51241f3ea7158a50f03835033d1d56aff2e9c1f7010b848000202020160106e5dce06359641353523fd241e5c214500600028160800e5cda204285039030480002080502c1b97, 0x7d9a10103068000e02020281143a20768f90030e0183f81b58fa688d83000020502c02080239c1b9703378246d102156814241ae06d740018000b01010100a00819a8de06e5dcf53, 0x40080903400cc34b40f12136d73583c0007050100409a28303a10a46401a0003828040404d163a1da4640260f0f855580c0002002060665c120d048000e0a05d0cee6d102d0beeb, 0x9000160a040080809a9d50fa92030301e7a5a849cc6c332799c1f2110d4a5b2eb2c18000502c100202004135349550fa0c079e96a060998c3e9c56294d85b2e885f617090001601, 0x40041353aa1f41a0f1c65c0c060002c1002020280209a9d50fa920303024130807c360f4e2b0f46c0f2d4346b7201800010101018090326dcc1e362153c1f0da95aa5b01bfd6023, 0x20080e0a736402543a251c3a12000080c0b02020020d3627aa6a6aa16cfaa508bc9d45f0c84024000580818e44537c66100001808024e8340009008781800030115a0900010160a, 0x82022010001408024e0080003069b00a0001010240e04830020a04278201580a0842050186b2eed6d8e0d2da0180008020903812014f354200335c05ca17080001208008381c00, 0x800020c0d00400010683c0400008080ef9008000e030922c04000800402000083804090a8662c010001c2413080000e0c0682a861a07bb4da0700014107d06800020e8d0140002, 0x401004062800800040c428080002050e00400020140cc002000040a3d01800050402c56050000802033a8100007020194c03000041aed]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 480904 1290144 autsM_0 autsA_0 autsB_5 specs_5 [] 9 9 511 63 295 52 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1290144 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_0 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 237488) = true := by decide
private def ptags_6 : List Nat := [0x5a47100056471000524710005a2710, 0x5a67100056671000526710005e4710, 0x5e4810005a4810005a2810005e6710, 0x5e6810005a68100056681000526810, 0x526910005e4910005a4910005a2910, 0x569210005e6910005a691000566910, 0x524618005e2618005a261800569310, 0x526618005e4618005a461800564618, 0x5a2818005e6618005a661800566618, 0x5e4818005a481800524818005e2818, 0x5a2918005e6818005a681800526818, 0x5e4918005a491800524918005e2918, 0x569218005e6918005a691800526918, 0x5a4520005e2520005a252000569318, 0x5a65200056652000526520005e4520, 0x524720005e2720005a2720005e6520, 0x5e6720005a672000526720005a4720, 0x5a4920005e2920005a292000568720, 0x569220005e6920005a6920005e4920, 0x524628005e2628005a262800569320, 0x526628005e4628005a462800564628, 0x568628005e6628005a662800566628, 0x5e4828005a4828005e2828005a2828, 0x5e6828005a68280056682800526828, 0x5e2730005a27300056932800569228, 0x526730005e4730005a473000524730, 0x56933000569230005e6730005a6730, 0x569340005692400056933800569238, 0x9106201089062010056934800569248, 0x89462010b9062010b10620109906201, 0xa9462010a1462010994620109146201, 0x9c46201094462010b9462010b146201, 0x89882010b5062010ac462010a446201, 0xb9882010b1882010998820109188201, 0xac4a2010a44a20109c4a2010944a201, 0xbd4a2010b54a2010bd0a2010b50a201, 0xac4c2010a44c20109c4c2010944c201, 0xbda820109ca22010bd4c2010bd0c201, 0xbd083010b50830109c883010bdaa201, 0xb1ca301099ca301091ca3010bd88301, 0xbd8a3010bd0a30109c8a3010b9ca301, 0xac4e3010a44e30109c4e3010944e301, 0xbd8e3010bd4e3010bd0e30109c8e301, 0x920c4010bdaa3010bda830109ca2301, 0x9c8c4010ba0c4010b20c40109a0c401, 0x9c904010bd8c4010bd4c4010bd0c401, 0xbda84010bd904010b5504010b510401, 0x9a4e5010924e50108a4e5010bdaa401, 0xbd0e5010b50e5010ba4e5010b24e501, 0x9c9250109c525010bd8e5010bd4e501, 0xbdaa5010bda850109ca25010bd92501, 0xb25060109a506010925060108a50601, 0xbd906010b510601094506010ba50601, 0xac526010a45260109c5260109452601, 0xbd526010bd126010b51260109c92601, 0xbdaa6010bda860109ca26010bd92601, 0xb25070109a507010925070108a50701, 0xb51070109c9070109c507010ba50701, 0x94527010bd907010b5507010bd10701, 0xbd927010b55270109c9270109c52701, 0x9c528010bdaa7010bda870109ca2701, 0xbd1280109c928010ac528010a452801, 0x9ca29010bdaa8010bda880109ca2801, 0xc000000040bdaa9010bda8901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x1ac000001a4000001940000017c, 0x1d4000001cc000001c4000001b4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x774000005e4000005d4000005bc, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0xac400000abc00000ab400000994, 0xbc400000bb400000aec00000adc, 0xc0400000bec00000bd400000bcc, 0xcdc00000cd400000c2c00000c1c, 0xd0c00000cfc00000cec00000ce4, 0xd6400000d4400000d2c00000d14, 0xef400000dd400000d8400000d7c, 0xf3400000f1c00000f0c00000efc, 0xf9c00000f8400000f6400000f4c, 0xfd400000fc400000fb4]
private def c_6_0 : List Nat := [0x4228ea3d8c80112741cc6400ff0504400013982801198d492674708c2eaa013e80401339680414e400800b236272caaa0085c926747aa42c001a16091a15400466162c23044ec11, 0x8e4653b2d1f2813a00572bc683556bfe371c4e9dc7cac968253ea91e01534891c4b4008a3a8f25a00572bc683556bfe371c1fc654319002b95e341aab5ff1b8e0fe32ac1f1d808a9, 0x6fb81a85a65b30b0580013cc8a1520015caf1a0d55aff4ec6a49335227400ae578d06aad7fc02029d8140d49059dcca0f3c98cba609d0055548372d13d66a4002b95e341aab5ff1b, 0x4ec2cb13b9e4f67eae0d0b1a0a13f0fcc8b35babc7cc18c8015ef92d8304e7957800202a2f9e95e008e50236ae003fd3b0baa4be3f2e2c46e3d1d2c0013b0baa4be5c240d3feaaa4, 0x9193c7d1b8e49000ff9dcf269359b4de7b3f574ea733850971f26045040ee47923c1582c56001fe3e31aca460f92000ec870d48c008991c6800d04eb748e7759add5e3e60abc00ff, 0x1f8dd42ac0027616ff0d162693b9b4f27b37164fda0ae9d4e6711b8ec7a4121914655e648d2b0a6e523c9182f27996cdcf91517d3e58003fc7d245e2f498855802e480099cd1ff35, 0x85960f073864361d0f8829158b33babcc64e6091978bd2693232107c830fe850f2bc010b402184519002b13b0b2c1e0e70c86c3a1f10522bd6e46578013b0b2c1e0e70c86c3a1f10, 0x625cfe17138785e85a8d4aa69c20131d0b65e9bc94f6589c8d8db4e0015ef4561dd3b0b2c1e0e70c86c3a1f10522cdf20c4b85cfeb55e270942658bd4d8726e270000ca3464009d, 0x39c321b0e87c4148ac599de76af9f4fe8342a1d128b194b9fc20f97a2704edf702dda06c252c538004ec2cb07839c321b0e87c40c64e60abe914aa5d329b4ea7d4148ac599ddf2f4, 0x61a96673002761658399e2190d8743e20a488c49587759a70b55589a8596cc30c50c51657a5e30055f8bc26c92c000129f600c82e7257801fafe391c800cb66184c2004ec2cb078, 0x7c968f02468390cc730027616972c495147a2d00e4c730000d5635552040403001b406aa410d406002c27616924b9dce4fd7f1c4e6a17839418f771338c0663d340547100015c4ee, 0x421cc0abf71031666a2bbc53e226816c16c1438f8e6003ba7616973884cb092421cd66573d089a09c01afdc45b1382d82a5438f8e6004ec2cb1259309138004ec2d2e0c71338e660, 0x591a86ce754a2992d32a08146a3000a4baa364801bee0362b000222b1e9480059be9f66a379c1ce730027616973b9c42673508157ee230830b6fa7d9bce2003ba7616973884cb092, 0x1dd3b0b4b814e25849494e60c710bd3ca3649a9582234a915a753d49a4e2c2d4a2532a95cb084c3280e96a68001a084b521001c42f73aa4c03260324009e2c27616924218548ac, 0x284b09d85a492e84110c9585745291644666bf0b41372a90009d1928616584227054035183016e54384c8cfc52001c4f909969caa3001c4b09d85a48d09c40088642a5638cd468, 0x2c276169335871288107271f665001613b0b3ca78ca024980800584ec2dd2aa38035f6934e0715a68001dcb09d85a48e26850a90ea7a2baccc0427192978bd2690800ac211a5e442, 0xb9c93b0b2c2116cbd36119ae930a1c400584ec2d709a06079226800108ee586f00962cf0e85ce4020012978bd2687400a1211dcb09d85841665334008ca0d0cbe9289c0ea080400, 0x32ad02343700142423ba7616584205ce4e5231699aa4003c9e66e38801425759ab0c068719a5e4f3371b000ac59908ee9d85961081739074d071262d5786c233612815340008477, 0x108ee9d8596108a1011b13e713482158871f47236a40e24556d26716826e5010013b0b2c21018e509bf08cd04e09d5aab0027d429d29a89902f68270dcaa0e0b9b41c00276166e, 0x72181c6680eac4d0004e9dc84af0496216de4895c0ab330031ceab001613a1c6f1acce5378aa57e2f363410e2707b9d48004ec2cb0841f391829c1b1e0d8006fb80d66b0015d581c, 0x2c211e2b5361185ecd5f9846c383c42a010980c2209063600164871383dceb5001a0847701024b09d85aa40a793a244c267290e16ea400274ee42012bc12a4558795aa94e19cccb3, 0x12bc847704aac0a6c36000b09d11079bcaf0004054fa7d9c148000b8c8e46800108ee584e8095e68522d43cde2b32d9862010014868211dc04092c276166c02a44d6675a8013b0b, 0x4e0a84e6e58bdd5420173685c004ec2cb084230bdf8a3000095e9d3b908d10b2c211bc913628438c0388210e3e21c7236a3681185ed536000542751a8c00b85190546004ec2cb091, 0x3888810871f472370201c02020200276165842108ee0234291c60938b3c4408438f85ca53f80c06004e9dc8402341b05ce3080a8cafa068b8000257a74ee4234024e2084390d46d0, 0x12846e784e46e38b2680f88c3238bad8ee330108009d859610802508dcf09c8dc70d0a471b3ce2221f2c85c004ec2cb084010dd248a1107006004ec2cb0843b90804685238d9e09, 0x4200c7f1c8d8dcfc2e4ba480a22563c4d40300024d0a4718b800024ec2cb084508dcf09c018b884226f1959453360652c8c2880c009545940d8001eac4c0fa7d9c0ca004ec2cb084, 0x4ec2cb084011b142373c272371c019c4103e591a5bc650f288a4500ca511e5128000b09d85a4d1a502800006024ec2cb0841fc7237021b9f8848053024d800804048400012761658, 0x5018c08f12800127022a22c06004ec2cb0840100cd8a11b94114751e808009d859610802362846e784e00ca09f329b8329345950a000011b1429d8596108373c270ca9446154dc00, 0x28089089310204f6422a40914200000802235625c44562722844000108d58223ea80c60434bc4440000808f450403fc84030dab034692b280a000011e92e807f908061b56068ac7d, 0x68cec4a55000083654000052e5000005242100004049710060427a403fc84220dab0ac1a3ea80c60434bc4400000a5204554608800014b88030224225042823e108ab02450840001, 0x5ec7c7a3f23b0858000080840924006cf4864b9ac582da45244ab36a12c48cf6c97c927d5802c360001004d6ff6eb444b3b9e11858765904816ce1600002020dbfe5cae97cfc5b3d, 0x10944a00010b4580000c78360000c6c3400008810c924b9e900ff2a86cc61a16280304e1e46d171d1d479791f1e8fc8ec20c000022049200aaff3d218346350138791b46474771e, 0x82c1c4b5559b446e3f258b18ccf7e18c7c2d249ae460b5807400fa7d9c05a0010084aa547fa18301a8e86e3f2016485a322128ac5acf7c9c8b81d610fc3a0000c685a00010ac5600, 0x2c0f86ca02800178bd26960001827080421d1d0287a498743e21118914226fc8a8c22f1828000043018000043327000030d24800030c1e80002781d000408610941fe422a1543b03, 0x88c4830655030626327a0ac5a2a0c00040210e8e8143d24c3a1f101f11982650014040210e8e8143d24c3a1f101b8fd845000080421d1d0287a498743e20860c1399e2b168a8a047, 0x2527c2a1d101442a0000a50400000a303a00050540eef0a80030720b92c66770c0002c4a191d8300010028140043074143a281603036050003a0a10084743d24c3a1f1043140b03e, 0xd0ea383e0a88042c7a48604a9f599c4d415000069021000285846393c1806a04a2040000506a391d0d8f8741516119c8727833d8009078742a000526132190e80014ca8fb1dbc18, 0x98881205172a4300005394e2107188800110d0ea383e0c080584660bc02a3f0a800221a8e474363a2147dacc701880000a1100c32030000406030004494c1390549618000287836, 0x3eb8ddaa4162983000050442a360c0f886f120888081d3e814541771bb5482c53054000a61394b410730a800744287ccc6b11000041f0f800220a0a8d830a060919f82f241d0241d, 0x13831f4fb37860000a088fa381a1b020fa150b84df847230c99eb834ab1a02313a6866000108c460005041482d59a684e1f580c8000a61394b410063e454000882a381a788a80817, 0x80b4605f3a304902800029e4f3369c584e50839c045c3c8a0000214008000a0c1c5e4f33684dca100639c30000505c26ee09800220a1f47034360c020fa2a0b84c66fc208b14ae2, 0x14000220a0c0a07c2a8e0686c2278820fa3361394205a70cc9f331014c14a18000a866a5978b066001838804277d3ecde33001044422000065c2a000283071793ccda280bb8d80ee, 0x113b0940008860663c440e584c6160c07c22760e400111b868831c1c8f886a01c800e8850f878d643000051241001503e2a1e000e8283c8e0c23944150a62a19800029115000027f, 0x29dce20b02dc84f0004414390c0747c08023c494000886066391b0e8823c1c214a46b1c8002218198e4743d24c3a1e4a4407c544f883187c3900044723a0c0cc6ec2630c08e3e, 0x7e0e0000a08860121560b906c0f0d2c6386a1fa2072000513c24e40782dce38000282a180e8e49471793cca06d27848a2e44f16c1e385c0600012183c0a20038bc9e6c1368489e50, 0x3208d529f1380cfa421b0e81800050443009788fc2a4f58b9ce60c2800014101693c000a0886012f109855dce25f9c8184668991aa1f29aa4c2232dac45a4a0004414381c9182c12, 0xe82426f11f928a00c08344c814609c8bec00600014110e841a218048548c48191f4be9f118a5f0146b050000a0a0c5061400028520d418a4000a08874a01804bc4261558b9c18d1, 0x1f089e205000441418060f8081d02825e20400028100478810000a088602a0c0287424c1720e46c0f0d0e962e38e47484722706c589f8f80c1800088288c16093f02400088283038, 0x600014110c07412f11f8102a1739118420c27ac5ce73010a2922506000220a0e85ce41804bc47e0c73b882014689901800088740818061f46c5b20830000a048b84ea9060002204, 0x2822180e8240a1558b8c2e722308424d15604e92250900022041d0a06c02500785ece09800140c0c07412043388c54642aa982400050603a090281018e3603b89e5f503048648, 0x20301e4f19b908c167e0805e3650040000a06014100500074244f06030000a08830301d0481020130b9c9a246338a8c9102aafa1e3d24c3818000881408c02fa81824323121f813, 0x80a8c810003c9e66d0800022422a00c1800021609605000282218020300a100938c2cc1390d82e1a1d0ce383c1fa200800050440a0c020601239199182cfc100bc6ca0090001411, 0x31048000405041c6c00793c5a6009240320e472e9d45d5cba08a1000028082d3013cc45e472e9d40d5cba08a12000282cc1721c81e4e4f81562565603074ad53164601f7c82cb6bf, 0x278b4569f30048ac0e48188bc8e5d03476b92626968023307dc4f1440c07ec206800140408ac85a2b4f9802456278641c8e5d175724d2626968023307dc4f1440c07ec20700196cc, 0x71858e405589393e170915958d0060e95aa62c8c03ef90589c045b152157e640998920c50c9b428e91302c000140850000a022398819200393634098000282070001404088401eb2, 0x1582c7a4956c383f0f6f4400a0008908a90205800080a01820e26a2c2f17ab12603d682d0f8ad340500044141006b8c2c720b9380a9f5882cae1c440dc8e3a5f108c60301800140d, 0x2a207e0b072a00e07000441403041c41205440fc18141a039500706000220a01820e20902a207e19030394e3406000231c0d108ab0205800141101820e26a029107eb18e03c342d, 0x6000220a038140c3a1e9261d0f88024e2696f1983ca504000061d0380006043b01800030221c0a0001814060005044107104815103f058315a071a8514e0602800220a01820e209, 0x3044083a0627d5a1e0138c9e5f1384960375e2f49802000141407030103c081d05ce40d17b384e025d80800111b8fd840d00018140734291c60c0002018080001c1406531a148e3, 0x88fc08000102c08000280408bb008000206010900200008084a0500004052600800060100800032500800040401c8c06000281814070400812713498dbc1e569a148cf010000a07, 0x40802100040003014080400010448402000100e0a0b8100004008448e01000100ae5020000204]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 480904 237488 autsM_0 autsA_0 autsB_6 specs_6 [] 9 9 511 63 295 52 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 237488 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_0 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 1281952) = true := by decide
private def ptags_7 : List Nat := [0x5a4710005647101800f38b1401728b, 0x5e67100056671000526710005e4710, 0x5e4810005a48100056481000568710, 0x5e2910005e68100056681000526810, 0x526910005e4910005a491000564910, 0x569310005ed210005e691000566910, 0x5a461800564618005e2618005a2618, 0x5e66180056661800526618005e4618, 0x5a481800564818005e2818005a2818, 0x5a2918005e681800526818005e4818, 0x5e4918005a491800564918005e2918, 0x5ed118005ec918005e691800526918, 0x5e2520005a252000569318005ed218, 0x566520005e4520005a452000564520, 0x564720005e2720005a2720005e6520, 0x5e2920005a2920005e672000566720, 0x56692000526920005e492000564920, 0x5a262800569320005ed120005e6920, 0x5e4628005a462800564628005e2628, 0x5ec628005e66280056662800526628, 0x5e4828005a4828005e2828005a2828, 0x5ed128005ec82800568828005e6828, 0x5e2730005a273000569328005ed228, 0x526730005e4730005a473000564730, 0x5ec73000568730005e673000566730, 0x5ed13800569330005ed230005ed130, 0x569340005ed240005ed140005ed238, 0x890620100569348005ed248005ed148, 0xb9062010b1062010a90620109106201, 0x94462010b9462010b14620108946201, 0x91882010ac462010a44620109c46201, 0xb5082010b4c82010b9882010b188201, 0xac4a2010a44a20109c4a2010944a201, 0x944c2010bd4a2010b54a2010b4ca201, 0xb4cc2010ac4c2010a44c20109c4c201, 0xa4a220109ca22010bd4c2010b54c201, 0xa9ca301091ca3010bd483010b4c8301, 0xbd4a3010bd0a3010b9ca3010b1ca301, 0xb4ce3010ac4e30109c4e3010944e301, 0x9ca23010bd4e3010b54e3010bd0e301, 0xb20c40109a0c4010920c4010a4a2301, 0xb5504010b4d04010bd0c4010ba0c401, 0xb24e5010aa4e5010924e5010bd50401, 0x9c925010ac5250109c8e5010ba4e501, 0x9ca25010bd525010b5525010b4d2501, 0xaa506010925060108a506010a4a2501, 0xb510601094506010ba506010b250601, 0x9c52601094526010bd506010b550601, 0xb4d260109c926010ac526010a452601, 0xa4a260109ca26010bd526010b552601, 0xaa5070109a507010925070108a50701, 0xac50701094507010ba507010b250701, 0xb5507010b4d07010a49070109c90701, 0xb4d27010a49270109c927010bd50701, 0xa4a270109ca27010bd527010b552701, 0xb5128010b4d280109c928010ac52801, 0x9ca28010bd528010b5528010bd12801, 0x40a4a290109ca29010a4a2801, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0xa400000094000000840000006c, 0x12400000114000000c4000000bc, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x8a40000089c00000894000005fc, 0x8c4000008bc000008b4000008ac, 0x904000008f4000008ec000008dc, 0x92c0000091c000009140000090c, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xabc00000ab400000a5400000a44, 0xbd400000bcc00000bc400000bb4, 0xc1c00000c1400000c0400000bec, 0xcec00000ce400000cd400000c2c, 0xd1400000d0c00000cfc00000cf4, 0xd7c00000d6400000d4400000d2c, 0xdec00000de400000dd400000d84, 0xe2400000e0c00000e0400000df4, 0xe7c00000e6c00000e5c00000e3c, 0xf0c00000f0400000efc00000ef4, 0xf3400000f2c00000f1c00000f14, 0xf5400000f4c00000f4400000f3c, 0xf8c00000f8400000f7c00000f64, 0xfbc00000fac00000fa400000f9c, 0xfec00000fdc00000fd400000fcc]
private def c_7_0 : List Nat := [0x2957525988020e4092800207083801d0703800021607b801ef07844966346085aed868080015ace295b000e9753aed23f145a92b6b00120a2a4b50019aac28da4004014840e810, 0x1ed17780db1d9067bc80140a1195e000fcbb1b59cba2e5dc00cd5c96eec0083beeea0083beae800083e6e600083e2e400081d6e2000822ee00008222de005ca92db6e0041c7f6d, 0x5f2f4237b01b842ad603982f8200f2742a0037855af7c04878f415005c6e573ba5d6ef7a321899ad6699b4de1570b5ef826049e9c200081e8f400081e6f8006a354c97b00042f37a, 0xaaf414b70a8002b71b95cee975bbde97aa0be35c1cce32189a6bd0041c58134eb5c01711007970a10b84d9c6466db456735e8020e9d5c000e8771a2740067b8dcae774baddef4b8, 0xbbdeefacd3233a4a293a258a04f412c42c150004104820041cda3f1433974a4399a076660bb1ce86210272fa0083c2af60008426ee0083ba9c20083ba57a00b74c4cac76419ee16f, 0xacc4cb7d643ae2f7710deefd7f323392d25281d0ec1710800c9804a9d0a617511cc6c640041c7780004c4522067190c49cbf80168b526df800108b5f40131b71958f6f0aaf5c2eb, 0xc2610003fc1e100028091cf06004aab05182001a4d0dbc0800db25149d02e133eadcc84f4b1880aaa6d94efe640041c743f565fc006442ac42c640014ca0b4320020e33280017ae1, 0x929d02e164608400652e61c2e054636c106400056622132338c581c16170d870b814fadb281719067bf5c18a5308adc42005c1d2ef80bde1c0030102730c00b6e10fab705e140107, 0x508803c966462f180083e2b1600248d14b8a00615aeb7c48004371b95cee9750acc58e6524bf0b8ce4b1b5882e50615aeb7c40020e0b121d8e633c28002b3110b1cca1ac2b10c8ce, 0x2e0ed4a7e0403da66a35b9318000824310000823d38000acc44371c4630c581c6a81349cc29716ebb15da4420031606e2205c015b65c6407943855baeca3694a8af1a00b8b3b12a0, 0x9ecee756b031a6d8294b14b152f0036db806030027d3d9e800e10a9fc267e0074ba9d6ec77631e16caf576b758c6d4f1c4014a58925252e380146a8e380152a9d4c0156aae340068, 0x100f522150041c783c00629aace4b0f058a90a10078007339c281400040f73e00040f078000411e900023d201847802f6fcbbdd65f74b95ce6000084be5e00383a5d4ebc74be7f30, 0x981719c6d928546a1a1e0f52c162cb11624f0a80020811e800e87e0d0f00107c70d4013110dbdee9cc44c0b8ce929f12015b89e27c494b0b062b711b55523c5514c6b7f4385986d6, 0x3e9994aba202a4010740ae8ccb9520fd0200839b480b952999020067494da1598999eebd708a52c74260842e355a13d888c0b0d40049758d4009cc40f65e21004c5ee214e622de65, 0x671b42b3126124b17a5624186b80ea4d620454b0c0035b8cc4937a481602a4c672042e13549d954b11200daac36b2149ec30004112d6002402616073798600bc2653603588020f7f, 0xbc1ec14b154b785e663e8ead29837045c62f00399ce2d4c0020ea55d2f8684a4c0bc5cb2730445e005b41587036f001f8fd7fb0c0015989999c6d1ab0d2c1d500805cc41a8006b71, 0xee1dfa173edb4a0ac54e05f8620435932004e6212006bd171fa00b885662352fa04f0a050a65266817b297c51b4aa4249900391ca265f00021073abe1f2fa7d82ca6761241940a1, 0x29ab994d108839c6ff000415cae0022d084a57001e636552b96a412d38ce40a073446c0008210e400089045472208017ae1bdb6eee6275868c8640005662352f99ae372b9dd2ea99, 0xb6aa46d8714875264c29ab9941162acc94360017cccff313606c8227c0d26aa5abcc26412d2cc6c0029ab9941109b15664a818002c364994d5cca688441ce31b001acc4040586c93, 0xa8d4be9905a73109010cbc0cae2e01800995eb842b311a97d026632171d6360b82f0eca148770893262b822c55992816004ccc46a152f990b97d8baf5c2eb76bbde2f234204cc7d, 0x5eb848200502843c53000186cb75dda6da2b091cc8200838946c00128313a2500018be66b71acd40b67972fb338cdc5fb1b0ac7e41239228142be1a800211d0a800213205801ef31, 0x1a8000c53bdddc82657e4dedd752d1aae86405cd2e573208020f35320020f362d000a77bbb8d58e413160482001a818b868beb1cc441b8c5f0c6ac3b3419845b94c00c863bac8253, 0xc39a418ca3480020a954800e10a84c99d2ea93bae50a994db2552b964b65c69b48ff06a90004c803c548020f6b4c802e57340801398820cc0a60083e3082007b8d4829cc45be605c, 0x40df2e97561a65770650b617c0b0040605046c001589515aec0050241f532009a264160b0041d6ab50017076053f2d400109caa400f72981af6fc9bddeea5aba19103340588932a9, 0x25a31da4e392cc220b003b58c11768020eed76801daf376801deac469a02ead47131e6002d8652aef0016496ad4697076173f3b4010788c3a20990004218640041e165a00168c80b, 0x8228ae004e621212fbd14c000bbe81ae3778bdec446a3461d9b6d141cc2e90b78f55c4e000d40cf7299a55268c01056b383f0302eca0982ee3774160b085a66990ae9989c522aa2, 0xbf9407c00c39f84ea9c02c46ce43529c7d81698c8017a0c15cf469c39f95380588d8620e01a6c649a488f81c00c036db8ca1f01cc01151b301c0e0041c8ca9000201e0c02b44d200, 0x5eb8416007b82c9c531a81af40e6b5f0640c02b2826116319c3ec81f18536ab341293cd9498ac1c00030d4164e7b94c1d7c6b5e8640c02b2826116307cce1768b6c4f80492988e7f, 0x5819eefc29de96236191aad96e36b5ed2ca5b9786400723959e6c01b4064005eb85d6ec770383ef09d8c86a0e0041e7a35000427e3200042741f0002c0c22292581c0005939d60e, 0x6422022676111c0010839ad9a757c3e5f4fb1f5e51e0a060953aa0bc2c44e681c37c882e1f0015ace2a110001083a3d26036635128111d2a14e38222c070007e5d87c0007206e975, 0x3e89800fe8002400c2bca3c8eb650285264a03828126e59388a2070038d6654048008ec249929560760a285a0960348c2266581c006703a240e0049929560731b45a426038017ec7, 0xc81c0b033dca46ab625adc6d1f5dad25316b296e5e16802f411160985a00080804c00501c0269d171b84c403f08188c73308000707c3e5f4fbbc1ee02476101c125d6c8e8bc04, 0x551f1a8a800804010700804016e6692056952b8020e34298020e5b1d2909c00168c81c0b033defa53bd46636158fc82452327028d60c1b0f970a0bc1b44e441c0540124502857c4e, 0x1f1392cad139b5417cbb03f127e0e80400492c154fc1707a149c000594e4aad1f0013988068340015190381606358fadc4e36db4ca48222b52a533f03138903c03e7c570e29da623, 0x6e20636c94527407055c86ab73345a9c09b296e5e070002c6d6f8b4012500dc4527405a580cf72a0304215004940371149d01696031541e82070001606070c85a1500b91ca0d, 0x88c80001bbdec51712f071949314ab8222d0041c52290060c5ac53e9282eb22c9dd6629148009666591298c13201f85a00838e8500000dc6da2839854000b072b402062a83d040f, 0x2c9a9deb9520fc30000785c2a1500054160e56806ef7b03390d56ebb335be28539cc5ab7640c98f7e33966e018088f900e25910cace00a80020831f000160e5680504d62799ee0c6, 0xc20a5da11251c8420007006ef7bb882c7a440a861c8e506860003d485bd5c150002c1cad00dc40cf7079501821078001e0e00ddef77105b902a901e862deae078020e180c0015ace, 0x89955337d8b888d474548e54e01000601e0b072b40377bddc40c592260afe21bec5c446a3a5b86ea22f2b99411148840001bbdec160e56966ff71c1110300f1e3bc6e7d5101098ca, 0xc56042750c0028d47a43a21b588642616210055eb21800556ba0f00420eb097454e155607000020b058002147058000206030002151030000c0b00dc6ef7b2d1901cad0786042b4, 0x190dc0146a3d21d0e9753ae2d0919462171c864761f1e88486252289929848b088c8014657a10223200042c161168002107a8d4aa75e07e343022148004357ae088015aad8840146, 0xa4d88303d19532b43e21d3c88b5180c000e8b61b8263c1a1192d6a182b0e60418002a09322000214e218020f4d1f0020e3d1e802954b1e8020f8d1c8000c01b883853520c0b6b562, 0x162748800b1044920021bf0b83b529f818440010c883456a585843001f8e849162b488000604d9c4300042863e0041c1e0f0041e823d003f012c9808c80006058045352a9d205a39, 0x120ad7224000ec0a5f3f0880010bc91c3e0003006e281ba5d464c38087dbd549e41872350c500443d07d0abe3e16d10894507800204422002c4703abe1f2fa7d912f24905095c613, 0xa9d51f0f950286f0fa3dbec92d861880136c340d6d23f091f47ac7640781200b608926665d318a44a598f400b6809c1f0f97d3ec13794791cd02203d904895288cd9a73090d4001c, 0x3abe1f2fa7d8c83c335219890a55d5e476d7053555403100020e103abe1f2fa7dc1940a1bc379307b6c04414c3718803c00035c41f57b158c1364220240010048240070c6c1ac40e, 0xf0cb0a200fb0e035faa5771a210c0800107081d5f0f97d3ec641e100d5483a232554a3112275ccaa0b97d9c961e8590a8927880018a52a583a3d0019838ba4ab5cbcaa1a8002107, 0x15848a07309000023007de83eb6b8a06e9751928142934c00c40116d0984200838884000008c0122d07de96d7140dd2ea3205080d43606282f0b81c09c12000841ceaf87cbe9f751, 0x4287130a4460e88ca5262592e5c311356cd35e0080400008c2e281ba5d4640f0fde8122109399ceca3780c40c20da7c629e14010e60400004423007adae281ba5d464d7b61a2d2bb, 0xc2808a04b5200801071780afea433295744001000201e0133974682e256f22405399cee337808001083878ead773008622e0ea554a3a22a4404000841cea1e6bb985e9d0b858ec79, 0x41c0a05003a5d4257590c129d0285c26ba32971b608312300a001606974090000404d70203d6c1fbd5b02268612ec94585980c000102589cce7169bc520f0fde9844a5580d9436, 0x252180600240652a08000d076ad4b04c3487471280a0001db0dc131e11ad4ac5916c94c501800b83b529f8a41359b1894030002c020219522ea81ba00800010100c520516d92c602, 0x8dc042916d8ac752025223518be816a6390c00c116c2e601747e0600c0165510201000b3d981000745a006030056806030041c06050000c22051e04c2f6c341714a6a042911a33, 0x4e00c00370100800010100c1ea050ad83f7a4c2c4220413082d802000400e04000040c0b1b80a34045e8a6a5488c3845b7d765880aee7b3c5e403043d1ea030004c843c040001606, 0x302c0602024680b52a4462fa41b61baec6ac5a583409529c48403000080a0400a04f17a9f5d0557561c05ba23038140002723941a070000920050001006010a0100002c40100002, 0x40101d6802000200430010000c0c0e0200006020a8080001]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 480904 1281952 autsM_0 autsA_0 autsB_7 specs_7 [] 9 9 511 63 335 38 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1281952 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_0 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,6,5]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 645040) = true := by decide
private def ptags_8 : List Nat := [0x56471000524710005e2710005a2710, 0x5a67100056671000526710005e4710, 0x5e2810005a2810005ea710005aa710, 0x5a681000526810005e481000564810, 0x5e2910005a2910005ea810005aa810, 0x526910005e49100056491000524910, 0x5ea910005aa910005a691000566910, 0x5ab31000569310005eb21000569210, 0x56461800524618005e2618005a2618, 0x5a66180056661800526618005e4618, 0x5a2818005ea618005aa61800568618, 0x56681800526818005e4818005e2818, 0x5a2918005ea818005aa818005a6818, 0x5e49180056491800524918005e2918, 0x5aa91800568918005a691800566918, 0x569318005eb21800569218005ea918, 0x524520005e2520005a2520005ab318, 0x56652000526520005e452000564520, 0x5a2720005ea520005aa52000568520, 0x5a2920005ea720005a6720005e2720, 0x568920005e492000564920005e2920, 0x5eb22000569220005ea920005aa920, 0x5e2628005a2628005ab32000569320, 0x526628005e46280056462800524628, 0x5a2828005ea628005aa62800566628, 0x5688280052682800564828005e2828, 0x5eb22800569228005ea828005aa828, 0x5e2730005a2730005ab32800569328, 0x568730005667300056473000524730, 0x5eb23000569230005ea730005aa730, 0x5eb23800569238005ab33000569330, 0x5eb24000569240005ab33800569338, 0x5eb24800569248005ab34000569340, 0x990620108906201005ab34800569348, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620108946201, 0x9c46201094462010b9462010b146201, 0xbd062010b4862010ac462010a446201, 0xa188201099882010918820108988201, 0xb4882010b9882010b1882010a988201, 0x944a2010bd082010b5082010bcc8201, 0xb48a2010ac4a2010a44a20109c4a201, 0xbd8a2010bd0a2010b50a2010bcca201, 0xac4c2010a44c20109c4c2010944c201, 0xbd0c2010b50c2010bccc2010b48c201, 0xb488301094483010bda820109ca2201, 0xbd883010bd083010b5083010bcc8301, 0xb1ca3010a9ca3010a1ca301091ca301, 0xbcca3010b48a30109c8a3010b9ca301, 0x944e3010bd8a3010bd0a3010b50a301, 0xbd0e3010bcce3010b48e3010ac4e301, 0x920c4010bda830109ca23010bd8e301, 0xb48c4010ba0c4010b20c4010aa0c401, 0x9c904010bd8c4010bd0c4010bccc401, 0xbda84010bd904010bcd04010b490401, 0xaa4e5010a24e50109a4e5010924e501, 0xbcce5010b48e5010ba4e5010b24e501, 0xac525010bd8e5010bd0e5010b50e501, 0xbd925010bd125010bcd25010b492501, 0xa250601092506010bda850109ca2501, 0x9c506010ba506010b2506010aa50601, 0xbd106010bcd060109c906010a450601, 0xb5126010bcd26010b4926010bd90601, 0x92507010bda860109ca26010bd92601, 0xac507010ba507010b2507010aa50701, 0xbd907010bd107010bcd07010b490701, 0xbd927010bcd27010b4927010ac52701, 0xb4928010ac528010a4528010bda8701, 0x9ca29010bda880109ca28010bd92801, 0x240000000c000000040bda8901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xc4000000bc000000a400000094, 0x134000001240000011c00000114, 0x174000001640000014c0000013c, 0x1ac000001a4000001940000017c, 0x33400000224000001d4000001c4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x6bc0000069c0000068400000674, 0x7940000078400000774000006c4, 0x8940000088c000007bc000007ac, 0x8d4000008bc000008a40000089c, 0x9940000091400000904000008ec, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xbc400000bb400000aec00000adc, 0xc0400000bec00000bd400000bcc, 0xcdc00000cd400000c2c00000c1c, 0xdd400000d0c00000cfc00000ce4, 0xdf400000dec00000de400000ddc, 0xe3c00000e2400000e0c00000e04, 0xefc00000ef400000e6400000e5c]
private def c_8_0 : List Nat := [0x559b60400068783ab6088583710098001a1e0ead8220404c141600b8804020000ccc0200b804e2d73ba5d4020b810040173ba5d00170b8dc4001e0e8816d7f004d2fb7e004590f7d, 0x9b5048e229bd0910a14c1368640a22fca2098633468130003604630880164b43c834001e0ead8037dbf8441a0b09b82046a89a04d11247a9a9443a4a7cb947572be90264a02c00a9, 0x54aac56bf02024ed0d7139ce89c5791c449b50a34f4426a14c88dd06800220d3c2d8037d099e5fc9b2e2954d3623cdd12a3268a57e093a4342600088356c01bea715f452e2954c8d, 0x6b45e21b08a7112a32b45476130212d7e04000783ab605835e21b0b010130a020016c01bea4952ab302b9c44d27b25642209800a8598aa84ac11000783ab600df6fe0d3c0442692, 0x900d6433c914f6473fa0490bc1600088f0fe3d1e5f4fc5785426000227c12b03c3f8f4797d3f15e1508801526d373b81a004b241144b4f824c6b005801189f11024001e0edfd6c0b, 0x713cc9a2d820580004450052c112c240160d4904c2c1b680760256763f4c41300200ff137c040f2f70e800ee5e7f884c4c3763a4701b005f62f188cc6e3b4c9b5366f3816c7e72f3, 0x763b82e6b7484c000400a5afa904502d240d0896026b0110583a1e76198ac3526c24220077384da08721980069253643c00401fcccf3898d4d37b7486c70c30e802f82c0d8020256, 0x4d800088a48129b85734879b60e4c000088a2ba422a54809a43d11071a000044804cdc96451603b157521602690f4441c66005f42e51bd5caf7790b0740116be5cee978bb5dc2c00, 0x711a8d0003612cdc4a76c64b85b6b9980011020052c904504cdc4a33370ae59249a02e9880951be9b07341b3006c1c406107823d1c2f09800037d8bc61a6db6d0414a8e8c8c444bc, 0x6288c5ef009801206c4b5f514d331ac28a5c114da82ed9bd0891436d2e68831282f0260000df408968bc61208a0884c966c333a42f1541856026a344440a825eb686c59448440103, 0x89968aada80a04620008804088a0584c5edb89968aada80a04260002241140e35404aadc6c95c5e00022292001bea5a2f183302cd81109838d5012ab70ae5924951a0d80822062c3, 0x4104c00dc24bb8dc6980a19d4848a0d468bc2a0002611020052c90450c46cdc6915c92d977038c409580c40013088100296bea4114552812af709775f0986b16b8dce8c028d800db, 0x5ee137c0dc7d872090950003100df62f18713a89a1a84d56bc0d52d5ac0058cd5ec35dac58ab959add68340043159d436001b4dcee18800220400a59208a098c4a85a2a8d9b501, 0x26a481ab6563905a060f41cfe06004952c1300011208a00df52c110996096311b068a21dbdc25240dbe1345ae42a0221011005f62f18809a5dc6d35bb6331a8e150a23479b1c4454, 0xc5d4ed529add6a60c034000409c5a2f1848228960671136a9739bd56bd729b5823356b0d5ec558acd6ab75cae815242d113cc0c0002228ad014812c625808c58a370bdc243b7c, 0xd931801b0045a2f1871036331a8e062e61ab906001168bc626f55af4dac119ab5841357b1016b15dacd72b55b0d000311e0c00062ea711c1e62d62060948b4f084300048bb07418, 0x8a4114183600e32b07698cc2486a80c00110222920138b45e30060c199226c10a78165c9b3b66e6d26299cae30180c00114f011149009818300b79bf45e1b05802fa552812af709, 0x90c924523058001217bd02c2972bdde42c090002416171a85182058003834d33805001168bc60d86648ba46814005c0280b00018081301d1aa963048081903018000c0409c5a2f18, 0x61bfc541100025fc7a3cbfc220012178eec27f904c4c304800c678158c5fcc41381800044524022138b45e300601826331b8ed1a98b09b5366f1f9002dda4818984c6d5018008a5e, 0x89e056fe3d09c28ce8bc6022001b8f9f4cf1e05000113d1e5fe110051933477f090eeff1504693486710072cf7d8f42200a32bd5cf47a83c2200030440c00089b86261363f84877, 0x200c22183d1e44eff15869c0146706e6aa70c0022c5c49304e005aa556bd6faed5abf6eae5b6af6bac56eb35a0d800f4797f984c6c40d000f07a3bbfc3000a32c1320653b829519, 0x4b11ec300480106868a8bc017daad7a596f95dba541dab57edb57ae5aeb15bacd683c0093ca43a000200c222b0d17036c192a1e4f29384aa592b0d0026b36bea9e6e63383043400, 0x200c237d0490d3ed31b0386e2f779ddfe2a8016d78cf02b00804e6582400177d8bc5e0080b80d43700354f4797f8d8017d0d060080308a498205ae8789ad3074002efb17c05c031, 0x41206262f00010061104cd51b36a0df68aa79bd0a71439cd12773d9f500d86b18b198840048000803088264b34a5d52c7709353a514f95542575196d4a5d53980926332048003418, 0x80868aa3c5c160aedc17801e6fd2dbb1c26537c103400024d51b36a0df68aa79bd0a71439cd1276359e8367c6ca006000030c068122f048005e33808f5f68642c545e0079bdc7b01, 0x20253a03088fc302f111724a8767074832a95cb0e0e21ec05c033180e4b0456d0bc00582d15db845000fc5e3d80b8066d325960724119339f22117801704a7730cd639000fde633, 0x2a380ac3b1e45506580dbcc34801944006000d9724a870eb06547095cb036009aa9cb0001c938ac58678ec7d155c15476002712c62c42a0008ab927000b4596e114004020b3c7200, 0xbf00c0809461149cd31b0e41c138bc62351c08996c76b8f5b2db6fb704400041ca4118c118816001775045e2987631c7411002190b1508802fc4f21b0412000200c22094e8bc724e, 0x698d81e656205452ff6b16c8eee0780176c623854017e4634c1c0408a28729db1c4834ce4a0f848cf4abbc54150785daefd871401e00bf58ac363b5d92cd6cb3d82d15eb4da83400, 0x1898496636a86c00030203c374658464ec7808bf92c7313b2c1e000203e8cb08c8452c39670f848cf7f0a8f2ff07802fd178c044017e0790d24c102936bb540f03c000408a28729d, 0x7f1c8eeca7f9d41c0002810300605802fc0407cd66c589bce272069d4ee7b3ea01b124c1069c00a4d0bb4e000e02802fd359b4dd1a112c531611ba681a3a8a8f86e40ed058180048, 0x6005c0172bdde42c16005f81c0bae8780a03022587ece5e83c8041651bc98ff5d35cae44219353ae63a03c00b76433a4a9620ae1944c078001605018128cb08c8452c3f15b384e41, 0xd0b42e00bf00cf87b869f8161669c1886e67219c2c003e1ee0e16005f81c0b02d743c0f0886a342d8e34de71f218d64016bd14c71225ec8e48177fbe4ba647703c000e0596c426f, 0x1f8ae54ce95cb0e0e21ebc46630831f4fd0d01802fc0e058140604079f0f70d0b05d2c1d1f8ce54ce95900832c5f1bc98b85d35c884361b8830511ec3c1e003216da418000381605, 0x1df823190d34de64328dc2e4b5b9934086f260153d06040100003bf3cda651b82d4de4c7ca78200500421ce64020000a0e01c96e0220b8d5e603005f81c0b0280c080f111712c1d, 0x1699524c1062d40a0e26d7abe517e8d0a0c70c010017e7fb5c84ee04080160e0002d8839452408a496aaec4c0b000c4c0906a9142a9d1482c000358aa0ba0800046325b10b1c0a00, 0xefd359b4dd824d5abb94c1f2c018c4214eaf0940c0000efd359b4dd824d5ab5c16a60f96062c41cbb8948a05802fc037fcd66d37609356aa40597440b105800077e08c643404, 0x1cafc14078584000035a8803eb607afc147566c3442745783c00031533d2e3e0780006ff58974180001df809359b4dd6aa4493049ad305830d6580902a02bf0e06472fb271e9a20b, 0xe3a01e0001dfa6b369bce272a42c018d80d9d0d41a0001df809359b4dd6aa4059b0b0200fa98180f081189a9a5017498af6688416001007d6cd30804820001007d6cd1789383819, 0x4a88126ff5888c1600018126aa45a82c1a200f83d4c0c02000077e058126b369bad548200fad94c6b07bcc5b64b5d96d82137a5d163f282fe180a078000735522d43ea6358816c35, 0x2839e5e436984a1e1c0cc2c180001df80925498fc260b5a87d2a205b2343b2a9588d34ad964b4b66f97385546b222fd440a28435cf2f3a10da6121743da2ef290300003024956a1f, 0x18124ab549a347e131007d2a0b0603d50232dabc1800522b41e0f002d440b15416c1e0001df80925498fc260b5a8803eb646876552b062bd392c9696cdf2e70aa8d6445fa801407, 0x1007c16b64a8f80e235683e585b37aa8d6bf053061a433a0400e0001df8092549ad43e951f0816c0b062343b2a95abd392c2d9bdc2c0542a8d6bf0501d82cb218e850de6a91c0e00, 0x2002fc6f2635c1c0001df8092546876552b4981d2c0a122b6580c1f33c54b5608389a0b005f818049281d2c3946876552b4eac09d2c21935820a0000efc0c024951a1d954ad6a93, 0x541ad203927025c0562abb012000200efc5ca32b56a782fac040a84f1080e0001df8092546875272a958300e961f33c14241526828ad7fcb0164369839aebb1b908e8cc5f1f088e3, 0x1004017e1007d3cb321021540800012fc0760824020a3802e58c79590a54180e8680200025f8e15e964ae541daf868682c7902c0003022b5607805000097e0181d629e3c1093aee, 0x32d40e080080008030508926961f81c000492d184406000066a8d010340400025f806019acd94937011600c6c38304020001cd56aa41007d62a65997404000181d24c1008216b54, 0x468752695954ac10ad5788c12000217258c13802000040080efc0646875272a12cad5b2c2d970de707381800040188822ad57c6548a62e8180001024966b4603014b8020000c0202, 0x280008090081c057e2e0200b2b0eca80200030080e0700018040a04800040603000077e008116a200f818120b10a44b7369b9bce0cd03000060908ab55f1952298ba0b005f80606, 0x20040ec1008000a01360040001018094801000040c58028000a04049c0080002dfa6e05000040536]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 946323 645040 autsM_0 autsA_1 autsB_8 specs_8 [] 9 9 511 63 221 45 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 645040 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_1 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,1,3,2,5,4,6]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 113568) = true := by decide
private def ptags_9 : List Nat := [0x5e4710005a471000564710005e2710, 0x5a481000564810005e2810005a8710, 0x568810005a681000566810005e4810, 0x5a491000564910005e2910005a8810, 0x568910005a691000566910005e4910, 0x5e2618005a931000569310005a8910, 0x5a6618005e4618005a461800564618, 0x564818005e2818005a861800568618, 0x5a681800566818005e4818005a4818, 0x564918005e2918005a881800568818, 0x5a691800566918005e4918005a4918, 0x5a931800569318005a891800568918, 0x5e4520005a452000564520005e2520, 0x5a472000564720005e272000568520, 0x5a87200056872000566720005e4720, 0x5e4920005a492000564920005e2920, 0x5a892000568920005a692000566920, 0x564628005e2628005a932000569320, 0x5a662800566628005e4628005a4628, 0x5a482800564828005e282800568628, 0x5a8828005a682800566828005e4828, 0x564730005e2730005a932800569328, 0x5a673000566730005e4730005a4730, 0x5a933000569330005a873000568730, 0x5a934000569340005a933800569338, 0x910620108906201005a934800569348, 0xb9062010b1062010a90620109906201, 0xb9462010a9462010a14620108946201, 0xb4462010ac462010a44620109c46201, 0xb9882010b1882010a9882010a188201, 0xbd882010bd482010bd082010bcc8201, 0xbd4a2010b44a2010ac4a2010a44a201, 0xbd4c2010b44c2010ac4c2010bd8a201, 0xb5622010a4a220109ca22010bd8c201, 0xbd083010bcc83010a48830109c88301, 0xb1ca3010a9ca301091ca3010bd88301, 0xa48e30109c8e3010bd8a3010b9ca301, 0xbd4e3010b54e3010bd0e3010bcce301, 0xb5623010a4a230109ca23010bd8e301, 0xba0c4010b20c4010920c4010bdaa301, 0xbd8c4010bd4c4010bd0c4010bccc401, 0xbd104010bcd04010a49040109c90401, 0x924e5010bdaa4010bd904010bd50401, 0xbcce5010ba4e5010b24e5010aa4e501, 0x9c925010b4525010ac525010bd8e501, 0x9ca25010bd925010bd525010a492501, 0x92506010bdaa5010b5625010a4a2501, 0xa4926010ba506010b2506010aa50601, 0xbd926010bd526010bd126010bcd2601, 0xbdaa6010b5626010a4a260109ca2601, 0xba507010b2507010aa5070109250701, 0xbcd27010bd907010b5507010b450701, 0xbd927010bd527010b5527010bd12701, 0xbdaa7010b5627010a4a270109ca2701, 0xa4a280109ca28010a49280109c92801, 0xa4a290109ca29010bdaa8010b562801, 0xc000000040bdaa9010b562901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xa40000009c0000009400000084, 0xcc000000c4000000bc000000b4, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5fc000005ec000005d4000005bc, 0x7740000062c0000061c0000060c, 0x9a4000009940000089c00000894, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xbc400000bb400000abc00000ab4, 0xc0400000bec00000bd400000bcc, 0xcd400000ccc00000c2c00000c1c, 0xd0c00000cfc00000ce400000cdc, 0xd5c00000d4400000d2c00000d14, 0xdb400000da400000d9400000d74, 0xe0c00000df400000de400000dd4, 0xe6c00000e5c00000e3c00000e24, 0xef400000e9400000e8400000e7c, 0xefc]
private def c_9_0 : List Nat := [0x3e1f2f80005806832cb190c860043c2c1701810d878311698c86438018a8330218006787c01fe187e3e1f2fb7d18800d56b1882e004321c2c17440580086438582c0071bf4ce67, 0x2c04578d60043dae166a80910cd0436db86466801aad630b54006787c01ff288c85d0e867e49df6fa7c46a4d247ecf9409123a1c00180f89d7f3e003e43efd00138e091030102cf9, 0x2fa1c010f0b21daed501189045862b18be620019d0ecd6b43e00ff7e189f6a07d07df0620019cd90f0b21daed50224600ff7cb5940476b000ced787c01fe1601011f288413319e08, 0x70b3400db6e188c8dd43801b6dc31988006787c0221190b3fe50621885df9277dbe9f1118d0f64d1257c92273e8a1c22a048b4622e170043d0ed70ba182e0087859aa02411618ac6, 0x7d801c0f8503e636870b025f4000b99c6c3148be00067361c062e00019cb41b48929aae472b59bed5002e172552b2e9be007311dac002d3dcda1623a19b0022c209aa007037cca66, 0x1442000007845a7100019cf08524a04fe31408010ecd5e325aafb7f059f8fd8000cb2886400832987d801aad84c96034c8800002e671b010d8fd0009c3ebf7e000cee472be9cd3e, 0x8a0a13a1a620a6280061b8832294ec5000670b8382d38089b07b329bcce6d349ac4c00fe98b801c0e003ed0e1b0f8a97f12003ed0ed58007c54bf88801aafa7f37c2cfd8000d1081, 0x38dfd0c87c6e6323934b64f2c94cae54e30019c2efb43b91cb119cc4a27148ab7c94af2bba1d4fe76059db17774440116710a4203f35c5c000f140f8d5160005dace65795e2a00, 0x5fb30af14001c224516645000670b8d8ae7889001fd1b703e22a065044400e3112fc36187dc3c00c56317cc0c77d8010efb88a7a773097b8e2f0f1544dc6009d4e61e000b4b9c6e3, 0x1b8e5405a0b0108aa73c829100b01aa9aecb2215c7ec062a08be790019c2ee472c51daec8c025c0706f94628000bafd99152bba1d5180019c2f1b8e492451d8f496431f9037e2809, 0x3d020707b1c80008393e1ec00ce6c35c10041c9e0ae5a863158c83301e80039501682c043c9ed5607010e1780f1fb48f2001ca80b416020dcf2a83d03110036b95d8ac64117cf200, 0x3b9def13e000cee3723961f110b451dc7b04b80d8706f8d0f6003385d7ecc1c8d8aeac7d928f2210d378f44f5d9ec005019a7cf4004923466790005872a02d1e552de1bb287cbc, 0x283780e20279bc72006f85810503f94000670bb91cb0d733a21cea76bb0f20033b34f63d138382ce33602540e472bb8f2ac6f8e5cc47488e4007c77281e64a3c88434de3d13d7679, 0x33b91ca6f879e8f6167f46c0ce0030021ee38bc51dc7b0005d7f188abadfcec0b3b62eee3d000ce2a0744c2d2408c94d83d37800ce1771b34f627070f42c6c04a8072792ba448edf, 0x103784200113dc2c39109cdbc20108000e2210b7872001c818550f030002e671c81a72e3803ecdefa7f3fc2d013dc082303360f40c000b95d22477f37ca01628b3dbc0303a20de00, 0x2f090da531948cb45092c7200113dc2c6d142f1921a0c8118ec80d91d222a0005ccef736b8042220d9e06c31578a87acd110010ee07dc49782a57b309c22003dc2c22109d13808, 0x1eb2146491b8e4165338ad0562a00295b2411c801ee16151cc720f5f32d78c92c8a80067113dc2c7307b3578c90d01004d84c23c061b3bb1190381e920726452b648c65512d49a39, 0x23294480a3482800f713030e40c00089ee16021d138030cb6162cb51af46e0b1d11560a62b0344a6e058014a0b119a4160033889ee16151d1382866af192190200d32d848351961b, 0x33dc2c29081d01600113dc2c6d1538822bc64810141b4891d0cd801161040a0019dee16110a9c41164af1c23d439b5400a2702800227b858080b0d32148be2c065b0ca398e018a6, 0x7d084142206b600659441d0eec8880651e481189194125a1556a14171c8240021048586909000c6526d2d0cc2400295b242118001ad801964707706800043706034006a3b0641800, 0x64830080a0019daa0d36be8420a09008b088061cd90030806920cd2484c98565a854cc726cb045a3d5ea84c64553030008736ad0cc136d2d4e25415b3d7a4e31ac14a3a09801aa6d, 0x502c000a05828009a4da70600b00269362f050000cf711058140905821bc07101cc0c0005bec0cf73a20c340b0005c0cf70b088140936885f0a02b91d220b00019ee161102816bc, 0xa00218820b04d920443009b014000441ec30980018e65d37e18160692922fd0932422105b834000c7337e1816049409ede09001c0706f9281a000619c16e5060001667720300006, 0x5b96820c92813c280d00379ba1f0a000190c0b3999ab308048000c7337d744886034285027849bc7028834000b06018cf0c41399be163c850d8701a3c1e4f47abd9921007b85c43d, 0x3016e68637c1a4963920fd0d870583e120ab3440fc0900016cd6489cb4cc10000161007b85c4270a800180b86059cc500385024000602dccdf864361c165d0343e127e09c94cc, 0x449024a48860141b05000190c7337c1a7f419241a000619dccdf860581a4963920fc1210085921007b85c43d089b01a0006399bf0c0b1400ede04944e021004302cfd43009b020, 0x3345843c0ea2844000b99dbefe3f924ee0d052202c0f0886dc4c8242b4423611199a2c22e86c00c16816c44001017d84a22208400a16090840000b92892af4195c36008241a0a12, 0x7f3fdbe7f0b222020a24c08ef03090ce0e1b85c2a12020e8104f3e6621c121b0019c0cfd48b61304a641215a221e88c3a2f512248c1d0001914961e08c000664310444416a284400, 0x6b9dd2eb249dc66680e8d8af12023214001240249c886483c22b611000181773ba5d61d7c2448e4e50074000b0c4f83e8566b30221d0002e633e07038000c074441c003385c160d, 0xb02826189f07d9abf08828000c0b83436e774bac1c0a0b3e0261111281ac574884c00097cb2444000b8301a1b73ba5d60e0508910168aafdf4092732576132404c000c0319c2e1b, 0x74bac14362bc4940040f938448e0804588b72484c000c0b8181a1b73ba5d60e0b0291c13890101400030302e0d0db9dd2eb072202c0a470083ad82c84c000c0b82c1a1b73ba5d60e, 0x170798415000302e6705818140d73ba5d6130d8c5f0af0c4f99a1508a0108484700cb0d809800181705b9dd2eb0da44301f5006c000c0bb9dd2eb23939401b00030ce17058181ae7, 0x1186446006925c52230019c2ed81b0887e10559ac7c2956a386422003895c3e8b2ad1c33110002e670303426fe7fc0605031eb7d22342502806d84cb500458641d82a8a4b0ec3a00, 0xfb6db8623205032003385d921607a2020ae65b506c5750310928e0d0a1389d0fb6db8640d000ce170b3606c57501e012c9088893c2307a2020ae621251c1a1425c440056b0c908e, 0x242d89c7f249dc405f6128888140005992106605046614a3445c140024da02c11800e8990fb6db8623205028000b38820293a06532cc0fb6db8623205032003385c6c575030c329d, 0xb99c26df489281afe7fc060503050f57e510eb242810713101e7e241d832056899582d02e06800052f1d40a007f10c6ad13e81432003385d0ec91105834e2080651c141b15d40c3, 0x1826df4892834a036025fc0d02b6132146a008b07e641d82a19452587605000c970b92a86400136fa44941a501b012fe0500d9210713101e7e241d8328c510143cd14e8b40a00, 0xd18184a22181400c15090434000b99c160d09bf9ff018140dbe050c4f84e875fabca2050004dbe0a48928346c500240a116480db0990116190760a114748c4a8c00a0045a843814, 0xb0250e1f02324229e1f3898610109dcd6150a2308a13000342c0e0002a360e068000afb050001a050b46c1c050019c2e0a0684dfcdf028d8af125001012c908045c4c4079f89076, 0x80b5067021c2ce10128384c0067028c5be511a278080003014ce0a0b8d8af12500042c0404a3992874f046110709a8d563310adc9cff59c042502008000a670505c16571b2822401, 0x20000a133c28012115e05000050099c14175fabc08780d84c12fe7fb7d789e808647d023f34d6402094220e13000057eaf0228c26130001402670505d7e780daac12fe7fb7c429e, 0x40c050b828180b3384c283d98cf19b3d089013c040ab9dd2ec76bc1e4f3470641e88018219e0400336621970a202019000080eca0c80014670bc0e62ff814042a00058103e70, 0x6601c0067060187a6c038180005070457807038001a0b07024a0de0381c000d0584c1c07279f80e0005b7c2600058541800040101447058000c01488200004058283006000380804, 0x1a1b022d3710082088010000e055e014000804c2012000484c1d0704800120c0b828ce1204800120d05c0812000485ccf0104800160d7f824000702a781000038202651038000c01, 0xc040600b500200010141c1001000040e0480c0600010351002000080a0e0780800090282014040580804000b95dfc6d6f8583091]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 946323 113568 autsM_0 autsA_1 autsB_9 specs_9 [] 9 9 511 63 235 36 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 113568 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_1 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 642848) = true := by decide
private def ptags_10 : List Nat := [0x56671000526710005e4710005a4710, 0x5a2810005ea710005aa71000568710, 0x56881000566810005e4810005a4810, 0x5a4910005a2910005ea810005aa810, 0x5aa9100056891000566910005e4910, 0x5e2618005a261800569310005ea910, 0x56661800526618005e4618005a4618, 0x5a2818005ea618005aa61800568618, 0x566818005e4818005a4818005e2818, 0x5a2918005ea818005aa81800568818, 0x566918005e4918005a4918005e2918, 0x569318005ea918005aa91800568918, 0x5e4520005a4520005e2520005a2520, 0x5a2720005ea520005aa52000566520, 0x56672000526720005e4720005e2720, 0x5a2920005ea720005aa72000568720, 0x526920005e4920005a4920005e2920, 0x5ea920005aa9200056892000566920, 0x5a4628005e2628005a262800569320, 0x5686280056662800526628005e4628, 0x5e2828005a2828005ea628005aa628, 0x56682800526828005e4828005a4828, 0x569328005ea828005aa82800568828, 0x5e4730005a4730005e2730005a2730, 0x569330005ea730005aa73000566730, 0x8906201005693480056934000569338, 0x89462010b9062010b1062010a906201, 0x9c462010b9462010b1462010a946201, 0xb5062010bcc62010b4c62010ac46201, 0xb9882010b1882010a9882010bd06201, 0xbd882010bd082010bcc82010b4c8201, 0xbcca2010b4ca2010ac4a20109c4a201, 0xa44c20109c4c2010bd8a2010b50a201, 0x9ca22010bd8c2010bccc2010ac4c201, 0xbda82010bda62010aca22010a4a2201, 0xbcc83010b4c83010ac883010a488301, 0x91ca3010bd883010bd083010b508301, 0xb4ca3010b9ca3010b1ca3010a9ca301, 0x9c8e3010ac4e3010bd8a3010bd0a301, 0x9ca23010bd8e3010b50e3010ac8e301, 0xbda83010bda63010aca23010a4a2301, 0xba0c4010b20c4010aa0c4010920c401, 0xbd8c4010bccc4010b4cc4010ac8c401, 0xbd904010bd104010bcd04010ac90401, 0x924e50108a4e5010bda84010bda6401, 0xac8e5010ba4e5010b24e5010aa4e501, 0x9c525010bd8e5010bcce5010b4ce501, 0xb4d25010ac925010ac525010a452501, 0xa4a250109ca25010bd925010b512501, 0x8a506010bda85010bda65010aca2501, 0xba506010b2506010aa5060109250601, 0x9c526010bd906010b5106010bcd0601, 0xb4d26010ac926010ac526010a452601, 0xbd926010bd126010b5126010bcd2601, 0xbda66010aca26010a4a260109ca2601, 0xaa507010925070108a507010bda8601, 0xb4d07010ac907010ba507010b250701, 0x94527010bd107010b5107010bcd0701, 0xa4a270109ca27010b5127010bcd2701, 0xac928010bda87010bda67010aca2701, 0xbd928010bd128010b5128010bcd2801, 0xbda68010aca28010a4a280109ca2801, 0xaca29010a4a290109ca29010bda8801, 0xc000000040bda89010bda6901, 0x5c000000440000003400000024, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x1a40000019c0000018400000174, 0x1f4000001dc000001c4000001ac, 0x564000005540000033400000204, 0x59c00000594000005740000056c, 0x5ec000005dc000005bc000005ac, 0x89c0000089400000774000005fc, 0xbb400000abc00000ab400000994, 0xd0c00000cfc00000ce400000cd4, 0xef400000dec00000de400000dd4, 0xefc]
private def c_10_0 : List Nat := [0x301e10e390cc664a6e8c0c50e006cb69b66451000d0886c21d401120a155015073c142006e374c8a00028142a218228006880405120044225141644001d6ec76995d6007fc58d068, 0x8cc619622133dc41098542e190d8743e21118944e284d19455daff4911892d64819058d4480003aff7f8007cb5238b5acff000884cad768022e7e760012e6f6100822df6d800d002, 0x659dd6c6e1c0884d1992bde302084c2a170c86a15403e6cb68c83e001a16c3892a223318658884cf710426150b864361d0f8844625138a069b64d484556aed1f0f800680d0e24a88, 0x65ad87125443ac026e11099ee2084c2a170c86a15401f2936cc800341025a88321b92c10008e1d064000a85cfc320017e151f0f8003e368f800683bbb0626e1f0a8802e7e0f80068, 0x2a1adc4111f190a41565099360540970fe0405b940a000639c0a05001a0c8694840125011c40a4b26963ae5688938065440374a59620320016c96150a08efc49002107148000d064, 0x3e9f6fc33888006892c66310244c26150b8643a1e056f4400a0034496331881225146e2032c44a1028f80a007abd9ee661f000d1258cc620489451b9962275a2144870d36c9a32, 0x3612d84db1599000200c191269a3f8d09aa53200186c462970fe000c12d3464001a0711992c99d71844006586e029925727204a9972910014006845426150b8643470b6200a84464, 0x26b1d8c5c48000020903035c68700220ee1053825b0a056205a485219201aad40800d0a73b821101004991b8dd56206388719462371a320018ec62721c00686c2b0828100220c88a, 0x67b71ba5463b189c4e0017896bb258008e2e4719000053ba9cc83e940251005001a00aa73b821100900b7dd61032289028742a42048945069b6322a134a46b08ae1c46332000fe7e, 0x400110100488850263883428f0130004c2e78098006802a596c40270889c0034100544296cba608a324be63001c082024e813497ca02931d8c5c27000d12d8e13a311b8d138004b, 0x40800d039208c96e7100089100514228d84e0ca89930d2597496003412cc839192ec96003c2a01464001a2130a3642e184e0003e5a0f000156c96271dc4ca7028004c08130001128, 0x8ba20d87f1137d24b010828ac6f05000d1178c464fe3920addc45649000d00507a202022259012c016fbad685d91a04d924490e482b7711581e005824c429200409128a38ac12623, 0x4e96d7cc4790304a753a8005a133ab1000060738d86003445e31191ca200241493f5fcb77119d42065ab8cb692001a22f188c9750a7e3116dc6a1002c162b2109ac22fd7f1108800, 0x824160c88009fe351b8ec7a3f2090c1dd8be031213aa617b103cd1520757c003445cd9188c976472444c0e090583220027f1c02888928d46e3b1e8fc8243071c8852e565081986e3, 0x2c5e306c44464025d1c48e480a22248eaf47c3e422665f1f580d270188fa002419d4cc06813d8000342d80b178c464bac168970a07d603490a123e800d11736462325d91c911303, 0x304baa281065128a61000d1258cc61d65f514342f0c84c2a16c1001a0fa0f5b0165a2244005d65d1c28a04c844a28329249a6864c0000685654612480068191515054001a01eb6, 0x15a7524980e0919a920013cb0cd490018ec62e20400a25b01585023ea25248a3e800d0934d0c8fa00340141eb63eb0184c32e9c545022fa25143840a4c7cdf4903c012575a2002c3, 0x37015825f2ea881e000782110093e89820966f80410003403c1088048f80ab643b0c025d1c37d44853138cfa6c481f9122081c120b0640a49429351a9198431b8c20e8e3e80042cc, 0x2118072023c03c00681c8e4000f5b020dc05152282e2813226047f513bddcbb329352a7d4710868b1590ec84001baa0f05b013bddc657011d62b2249f40008370145c1e690980008, 0x2e8e0fc4d3e0dc0600041b80a85348789a00340e0700004209188b07bacdcb60192c722a3c250bc4d5100c00ef7700c060045a302c4200220106e0283d6c4b1522912171440944b3, 0x141244c4d4e838c4a605001100307bac7005041b9846c2ec8e482005044fe395bb88685650839c6ad31328fa79228f1d2110001024e93e800d4770c9f0000f75820dc054110806c2, 0x881d20853f22128eb8c0d2371d2247e412147115724f1aaac0600308f15645001a23c44001a23434003bddc6508800060f75a20106e02b08ba383628a467c920801411222c162b2, 0x21100a0000e2f22940149453538200068188140005041b807089105c0600041b80a0f758296c4b152282e281327422031c80c00083701414b6258a9141744c09440f140993a03, 0x20220735a29d6782f48e482131908267a57058167b651187a147504c0003041ad15239208528a226108923c592bcf69c198302c8d6520c361409b582600019a4da3658ac8920f, 0x4a0a114632299150a04e0f83c3010a905400018a0ec6350130a2a276128500003908f06b31a981a277c3e4cc28000200694453ac220f03908f06b2f18e47241084d1ca6198356026, 0x28879d805299a9c21009800ec2858ac892280000c10051b1f850003c1acbc1a51098000a01821d611452504c28098a90a5e322a07c2118ab00a363f04c00032605d4a93198c4000a, 0x188000608028e2302615000d119130001413130080eeb140e0c4635601c00133c18c500621098000a0404426023c1acc0a22f0621a4e09800060a08bac26260383c5063322807cdf, 0x48f8a67e03b0c72382925c3e6909aa89e615d04c003c1aae82600018282607150c40c0f1418870a70f8252e3e2914dd807001894038000a8d47718b04baa21880006773e17c9894, 0x88e44d1809bac040b2c2001600340c82600188180c000401986132e9890a06000281003188040c2a03a9c123e6f94c207e2d04cecca1a92026007ebf8ce350002806081881854a7, 0x304472268c3adc20b298f8160000825c20b0000c1408038182239134600aeb1d0087e76532a41a6053b84944c0805204bf44a28320b72194089e73218e01b062100800050200e06, 0x75c60040502108d477349d83c0400020060a030440e39758084d18099bc743f0218d404a28a8a044c44a28161006088d2196608c4ead02000d0410c80014100a2fc1800040280607, 0x287c545b808f0ad1d0700011489251e1c1635436000e8b5ae11001803e9f06000322f4982c000a01824a63e038000803043b00a95351dc941e4281800080500c0e06088e47e26, 0x8c1b1c62610004041f079a490395b808000a4f9bc0402000100608762d52a050301d4e4a51214164c5c0180003050140ea725409128a51005c21017088160c0db3022a413870460b, 0x1b154b4ad058000808018280c02701694e5142928ff18361304c1769974d4e10800800080181804283b21490375b8e44d18251dd4e07010000608020280c513ba9d400903968a43e, 0xc0806010d854693b14540520f82dc20c173801e992c9419c020000c0806010d8d22a05b84182e701d8a21d12b381e00018180436349d8a2a00fa8d4830060000602029fc6606, 0x61086215708b8d4a40283c8e6c9829a621f10b301800341001e0002008060b7005196e11ab0cba2f5129098c23f8300004010184e0e359bc84132dad428cb709d416007c3e4cc06, 0x60442c4203850126c1a8f85e20520300002060442a161a85800020400c18150a0b8d4a43a0141e470b1fcd930390ccab31162b442f112058000401b816a5a0880008020182016e0, 0x1a8505c6a3928c0a0f091b260bd5e4c442f37895c16000105884140582c0002041081830168d45e6b37a8ce6190984a60bd362f2625c1002d96e15f02c0004700441616000201402, 0x1a46c240f238ce38c84740e0f04834140a000400c0a6c3f9dcd44c0ba88240001814ee4a51408f88945014000401380220e03038000b0225418000602c16000400806300b0b41615, 0x90080803060381a097181cd88709a995a5150148de290c0894443302c564ef770ec1000242c56449098001c0221048000e0903800020a8146a120002c0608010500a7f8c1b04c89, 0x3c004000e0182c0812050d404cb7081c540161974ea9d5130898085a0ac04003424cde320400018031ab2dc206288a94cb02401c000a010481803038241a7f040d866ad01000100a, 0x6982000010504820010001c060c28820000503a9c0e00008480e07000281e101101c000208814000102808000c0182824040583804e008818b6cb709d4de5100b0cba9d513483471, 0x1030085b01000040503010000202380040001a28060003804127100800022200800060405a6c0e0001a2406000480e0403000240e032500c00093f82400080380c9809000200401, 0x101038f0010000c04080d0080002071bc0400]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 480904 642848 autsM_0 autsA_0 autsB_10 specs_10 [] 9 9 511 63 224 44 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 642848 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_0 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 1231648) = true := by decide
private def ptags_11 : List Nat := [0x5a4710005e27101000f38b1002d18b, 0x5ec710005aa710005e671000526710, 0x5e681000526810005a4810005e2810, 0x5a4910005e2910005ec810005aa810, 0x5aa910005e69100056691000526910, 0x5a4618005e261800569310005ec910, 0x568618005e66180056661800526618, 0x5a4818005e2818005ec618005aa618, 0x568818005e68180056681800526818, 0x5a4918005e2918005ec818005aa818, 0x568918005e69180056691800526918, 0x5e252000569318005ec918005aa918, 0x5685200056652000526520005a4520, 0x5a4720005e2720005ec520005aa520, 0x5aa72000568720005e672000526720, 0x566920005a4920005e2920005ec720, 0x569320005ec920005aa920005e6920, 0x56662800526628005a4628005e2628, 0x5e2828005ec628005aa62800568628, 0x5e68280056682800526828005a4828, 0x5e273000569328005ec828005aa828, 0x568730005e673000566730005a4730, 0x56933800569330005ec730005aa730, 0x9906201089062010056934800569340, 0x89462010b9062010b1062010a906201, 0xb9462010b1462010a94620109946201, 0x99882010bd462010b4462010ac46201, 0xac4a2010b9882010b1882010a988201, 0xac4c20109c4c2010bd4a2010b44a201, 0xa4a220109ca22010bd4c2010b44c201, 0xbd642010b5222010b4e22010aca2201, 0xbd083010b5083010b4c83010bc88301, 0xb9ca3010b1ca3010a9ca301099ca301, 0xac4e3010b50a3010b4ca3010bc8a301, 0xb50e3010ac8e30109c8e3010b44e301, 0xb4e23010aca23010a4a230109ca2301, 0x9a0c4010bd643010bd243010b522301, 0xb50c4010bc8c4010ba0c4010b20c401, 0xb5104010b4d04010bc9040109c90401, 0xbd644010bd244010bd504010bd10401, 0xba4e5010b24e5010aa4e50109a4e501, 0xbc925010ac9250109c925010ac8e501, 0xa4a250109ca25010bd525010bd12501, 0xbd245010b5225010b4e25010aca2501, 0xaa5060109a50601092506010bd64501, 0xbc9060109c906010ba506010b250601, 0x9c926010bd506010bd106010b4d0601, 0xbd526010bd126010b4d26010bc92601, 0xb4e26010aca26010a4a260109ca2601, 0x9a50701092507010bd646010b522601, 0x9c507010ba507010b2507010aa50701, 0xbc907010ac9070109c907010b450701, 0x9ca27010ac927010b5107010b4d0701, 0xb5227010b4e27010aca27010a4a2701, 0xbc9280109c928010bd647010bd24701, 0xaca28010a4a280109ca28010b4d2801, 0xbd648010bd248010b5228010b4e2801, 0xb4e29010aca29010a4a290109ca2901, 0x40bd649010bd249010b522901, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xc4000000bc000000a400000094, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1f4000001dc000001c4000001ac, 0x564000005540000033400000204, 0x59c00000594000005740000056c, 0xac400000ab40000099400000774, 0xcd400000bb400000aec00000adc, 0xdd400000d0c00000cfc00000ce4, 0xefc00000ef400000dec00000de4]
private def c_11_0 : List Nat := [0x7c858c8fa7dbf1fa775a8fc28eb7390c2a633786c56b362085fcff8038a030281c120a31418100ed33c800f47b0b058000403b4cf0003b9e0f2163b8011a8e478bd1a0076418be5f, 0x159e1064625a9d4cb029a38005f7c9dcd2160520994076d2206e5a041bd04000202994820024520f934858eeb53c84028eb3c10c2a834fa80c66f1a91036824a0ec42d23c800be90, 0xa3adce780a8f906633786c56b35e08446e3051e52a4b2329d4cb0299e000907c9a42c77051e5048e08051d6430a98cde1b15af0f200483e4d2163ba08208e4700028eb21854c66f, 0x440dcb408379e000907c9a4f0295aa08f2b214801f2693ba098e0451b288c0d72038a468540ac46db3c80122907c990ee0a06b91c00e261a046db148add4290017d22907c9a4ee8d, 0x59b1056545206c005f1ba90563e741cc005f7c9dc5210481a5047851b29120d72038a468091bc6ea4158f9d01200390461b59adc5646522c4a84a39ad024120017df2693b8100eda, 0xa3adce2e0a8f8c61200049f2693b86d46ca05035c826291a01c1b003e4d2770201cf0b5050359e1b003e4d2643ba405210092d4140d723801c4c3408c36894401c2400341ccde1b, 0x3c80052120dbe4c88d399e16aca0c07410c661a108a780004836f93b8284a0e721e0005f319a060730017c241b7c9dc202d75b9c2a2e1f18c5200482445e1b0017df28d348483628, 0x6b1711000091e02ea365209040009318364a3b829700e2907ce4e006a0800c16130cb6780043436171480227180f89d6c1b00235f2770906c52783cad414251339024000c0743cc6, 0x3b1bc0e376b23800d96d170b8002f86d2cb613c65d11a158dd14d96d1711e00090944ce4051de1b180b89d6c8e00048f0176306cee822c81110da44a08005f041686e6f44801a8d5, 0x3f001048e0915510896cb68b8072c9b4783b3f8bd027e19a3c5e004785e1a7447800beed7706ce870783c5e41f4b2d882277423c005f092396aca0e878f2c62aa3c3ee111a28b808, 0xbca64f43b7838240fae90400240690c48003118a742d9fc00e47007c5e002f849daee410bd46ca231f9de170d9dc147f2907d62e02886c005f3f259c83028ac4fe0055ab15a53, 0x3f85c4470159bce4300d80024295a9dc142f069fc2e0e4b2d84ee8098ac82601580024290dad4ee0a17834fe17471454604111d8100e6808800b51794490be4121856225b3783e22, 0x1105ddeae5794c4400090a4ee0a1786c1a6628a8c088811225b4d02c838ec220017c24293b8285e1b06998a2a302220c22b379d86ed96d0ecb03c4c088005f090a4ee1b5a8285e0d, 0x72b98bc23003adce271100024293b86c44b56501110896cb68b8072c984cc741d8f02e9c3b0acbabb1183102601986c00dd70a6c3e965b10456002f86c24293bbb5dc0a17834cc51, 0x7785c9c002f8884627148acfc70209212a4218a806c3752120002938104904a0b9d090003f08846275ead88c1f57ab9c2e22712000af5714c82002fbb5dcef7805de2b67907c5600, 0x63b70080e359a05a524188801078744ce60901b2c1200090a4ee1b08088462775178900a17b71b61f2eb7c3600090a4ee1b0808846270a121104e02120005f14bb5dccd8487e10b6, 0x2ba50723a4000c005f319cc6f08848bc005f3b828360e319a0e6528428d5d09021406e5c67088001b049dc140363b70080e519a0a403003ac28223b9f21c030732c060075850360a, 0x65041d4eb0a084a8ef3a1fce04a20884005e6bb60ae06599b0723a4ea00ba2116278ca6619884005f0d824ee1276bb81403080896ccb7238c1a5d17821465138199de251215118d7, 0x49dc20eb0a0dc421276bb858545e8cde0f1791315048418b526610c1092a33001192a4218a8090003f1048c95210c54033003bce87f2092858002f80c36093b849daee5b32c5e08, 0x3b841d61438104a0bd25a5484311b280a000241186c9528001def0263c5e44e0017c42030d824ee1276bb8103765041d614199c0ccef780b4a8f141af5e448262a066002f80d941b, 0x5417828060d2f578570a001941a418b526610c1092a1a0011890951d108d86036984341a0017c42030d824ee1276bb86684271f8a0b565011b4072c9c0824625b1866003f00c3609, 0x3806800ef22854005f0186c2a63398fa0e770805020007388c28000d824ee030a1a0e62f282d594046d01cb2703b10496030017c42030d824ee3384a22100465335ae10263a9d684, 0x860f8c696072d48c4a6308c007703b28440a06b900e000201db4070017c3684093b5dc15839dc420a113901a1a3814442002f849daee0da102b073bad5944b0d01c08da108020e41, 0x93b5dd188c9dc5f1a040dd94a3110292ce42a034a2ef3801c005f0da1024ed770840e73182581c4e6543910770201000218381c342303800bf0784426150b3f00c361276bb8e02c, 0xc2ca36b950ea783a12c8c4a5881c00f9148241e7302000be1276bb83603080100e3e318201eca519dc440a4b391c60d289c0ccef12890a88c4035c72062b9b006002f840081b, 0x45a28540a000749266068006a315882800035025d3e7d1e15430345299c8c090000cf473030580e5a3f9b88a54440e1407d040256a070000c40671a9356209002813e444d2641808, 0x332a8382a40204640a00320dac0202508e8115064cc801a02800035fb212cb56538498a904989360d36b0080090002414090000c146d2483562671882800031c0f0146706b198018, 0xcf67a64044e61354afc2c0d3a1b58cc00c1010a8d4925002024080400033d1cc0c163d81d2c0c6404c22090514898676f330404e468380e002fbb9da0e002fd90a90516c9294, 0x1ad8047a039bc1809350ac3ecc038000616132d5c21f469a4f2090000cbe161ba222ed71e9b8c4553c31a2c1d34c543f1403800be033d1cc0c07180dc7cd71e9b8c45a00ad81802, 0x281c0400038382eef03800065f0b3e8d4fb0f3f0fefd2a3f80e002f80c047a0289c7c6a37a58120c02800be0301058f67a5b01c0c05379d86ed81e9b8c41d13024d20b0fb880a00, 0xcf67a398196c0c640442cd766130143d37188020d0000c8a544435cb46e1e8e1407d213ad54281a99c12002f80c0c3e09b21420c4b15110d72d1b870a0210f144c9278140002, 0x77c5e29168a80800030b234d469168a1d60a0000c4e2e350240003020082c7a398241c8d351a45a2875814ea780c01400032f810f473030082c7b7781412b606320220d1b9381409, 0x351a4f2b5130804ae4028000605020082ccb03a34d469131e56a070017c080265a909912888ae210f03800be040102414cb070ac3eef8bc522d1502800be020281c12b605038561f, 0x389f86235500dc7c3652010000401008005f01014e6841801c1c154b1309d1287c4620020017c06303d234d40722a58184c6f081c2070000cd48d3a9e030070000c08160281c4e8d, 0x7ba1d2110800012033d03c0009019ec1a000146012000105008002f80c050784190e21684838e02c021b80a172a12d08020000e0e16381c4fc46253180a000197c05070b1c21109, 0x8d8080011029283a660280012110917ce814029d98c18232341d1a0b214604e4b01400120780a342b1704dd0160003c3c4b421a0a8062d35c280001026321200024061608800040d, 0x46020005f09040123621829491a1b814001101814c402250d4da02000480602088240a6a8e4681c62383bde0f179bd028b1230c5f0f57bbd804000917e340e181382a960a0000409, 0x28102028038000403338140003020402209011fcdc3f02a806a7004114286f038080004018441a0f08008dc3f02a813e3521288763c331c962aa04135a40b5cb44ac065a210482e, 0x10241a05072905654399f52c061f830dc0100800200506808140b078b908732a0182696640301c0004008280d00020251a05800140277828000208868040004038140003a341000, 0x80205080b80200008354801000041a8401000025f058dc0200040281607080101e03]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 946323 1231648 autsM_0 autsA_1 autsB_11 specs_11 [] 9 9 511 63 185 38 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1231648 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_1 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6],[5,4,6,3,1,0,2]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 497584) = true := by decide
private def ptags_12 : List Nat := [0x526710005e47100056471000524710, 0x5a2810005e6710005a671000566710, 0x526810005e48100056481000524810, 0x564910005e6810005a681000566810, 0x5a69100056691000526910005e4910, 0x569310005e921000569210005e6910, 0x524618005e2618005a2618005e9310, 0x56661800526618005e461800564618, 0x5a2818005e8618005e6618005a6618, 0x5e48180056481800524818005e2818, 0x5e2918005e6818005a681800566818, 0x5a691800566918005e491800524918, 0x5e92180056921800568918005e6918, 0x5e2520005a2520005e931800569318, 0x526520005e45200056452000524520, 0x5a2720005e852000568520005a6520, 0x5e8720005a672000564720005e2720, 0x566920005e4920005e2920005a2920, 0x5e892000568920005e6920005a6920, 0x5e932000569320005e922000569220, 0x56462800524628005e2628005a2628, 0x5e66280056662800526628005e4628, 0x5e482800564828005e2828005a2828, 0x5e882800568828005a682800566828, 0x5e932800569328005e922800569228, 0x5e473000564730005e2730005a2730, 0x568730005e6730005a673000566730, 0x569330005e923000569230005e8730, 0x569338005e923800569238005e9330, 0x990620108906201005e9348005e9340, 0xb9062010b1062010a9062010a106201, 0xb9462010a1462010914620108946201, 0xac462010a44620109c4620109446201, 0x998820109188201089882010bd46201, 0xb4882010b9882010b1882010a188201, 0x9c4a2010944a2010bd482010b508201, 0xbd4a2010b50a2010ac4a2010a44a201, 0xac4c2010a44c20109c4c2010944c201, 0x9ca22010bd8c2010bd4c2010b50c201, 0xb5083010b48830109c883010bdaa201, 0xa1ca301099ca301091ca3010bd88301, 0xb48a30109c8a3010b9ca3010b1ca301, 0xa44e30109c4e3010944e3010bd8a301, 0x920c40109ca23010bd4e3010ac4e301, 0xba0c4010b20c4010a20c40109a0c401, 0x9c904010bd8c4010b50c4010b48c401, 0x9a4e5010924e5010bdaa4010b510401, 0xba4e5010b24e5010aa4e5010a24e501, 0xbd8e5010bd4e5010b50e5010b48e501, 0x9ca25010bd525010b49250109c92501, 0xa25060109a50601092506010bdaa501, 0xbd506010ac506010ba506010b250601, 0xb5126010b49260109c526010bd90601, 0x92507010bdaa60109ca26010bd52601, 0xb2507010aa507010a25070109a50701, 0x9c907010a450701094507010ba50701, 0xbd907010bd507010b5107010b490701, 0x9ca27010b49270109c9270109c52701, 0x9ca28010a45280109c528010bdaa701, 0x40bdaa90109ca29010bdaa801, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0xa400000094000000840000006c, 0x12400000114000000c4000000bc, 0x174000001640000014c0000013c, 0x1b4000001a4000001940000017c, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5d4000005bc000005a40000059c, 0x69c0000068400000674000005e4, 0x88400000774000006c4000006bc, 0x9a4000009940000089c00000894, 0x9e4000009cc000009b4000009ac, 0xbb400000abc00000ab4000009f4, 0xc0400000bec00000bd400000bc4, 0xcd400000c2c00000c1c00000c14, 0xcfc00000cec00000ce400000cdc, 0xd4400000d2c00000d1400000d0c, 0xdd400000d8400000d7c00000d64, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xf1c00000f0c00000efc00000ef4, 0xf8400000f6400000f4c00000f34, 0xfa400000f9c]
private def c_12_0 : List Nat := [0x67d41005c2d321226467800502557a0c3f500010470a6a780116801c2b4006a02ba55a41039f0d4008d8d508184ba55021c8e000e26f6b1bc00978e25c00160c27030001a8cd5e35, 0x4bc6d0c5629b21e6cf418703ea753801e2f2678023635420612e6f6b058e0160046d2ad63ea19ae980b25c3eaf410d0666a55ab69eb46784022d50b0012e6f8db29ac953802d340a, 0x3f28990023218d864101a2c04008da18fa35420612e6f8e0594e1c4b2bc6cad552995c3801015680b07b802c005681c06aaa7ad0160f702a800978da194e7f488703ef357b3d4e00, 0x4c24a1b0e6b254ae174827554a334819d26b20a2d5400100d90aaa001b8e0d60e0012e6f8da19230d87009ac700f95930c84828cc46102b0c820745808011b434361c6f37070a698, 0x512edf41d7da142c1e12b382c000891c5c7c0b00236860b33de6020c249301c55151908f3195c2e9656a8802675e849965d062c9b64b191e804000e8d10aad0046d0c1667bcc0418, 0x190bc96802e904d08b0b001d2c0030c5785d000e1168e340f964602fb8c96004ea517c3817a2d7868033a45e003199128320046c30980121a3a7d86a49911e67c38c6f5523dc02f9, 0x492507055458bc011b0c2610c161795d24942c0e116160046c309d4c0090cc879b3d08204128cd206023a5584135a2c5e008d861301c4e8090cd64b059e6cf420755ea20099d48ac, 0x8da1830980e0585ed6259619ef349240c2a40228d7820091e9983a04ac008008d860969d4c0090c8410209466903011d2ac209ad16580046d30862ba4928581c22c96008da610c54, 0xba0d9ef34b87130793fb592c536418cc83c64ac4bc0f06bb42c000146d0d1d0225cfe79419bc391e67a2d30f37a8fca04e86bdd010e7c895f4ce683ec580a4f2c062a7690100002, 0x225538020c065302f479f9e61d67a1004008d8112a024325cfe8329b3d1ef301000051b4347408174b9fcf2838f33de6f586bde1cf97d0594e56640e5fcfb7e3f408008da180404, 0x39850252674b50ca12000603a7a421b83c3e5917c1820670b858bb9399e4ce3208bc0025143b040003e22c3c1c00008090d47c3a2b0f8844629128985800f03b810011b010080086, 0x400d03c123ca0c9ccf7dbd1ec2f1649e6326983e5f4120033980251010488756f8bc00800f0d038184d275281d420bd4812673004a28209cdbc1200008301d421b85c2c5dbba4e67, 0xa55290d8b04ace1d00201011780004382922c40000e01024384e200681e0e8e99cc012880ea2f14104f2df6f0042400170b1dc4a189e074000f0d106184d2103a1d000083838, 0x10d0cc1b6020c5cbb77328027604b687400010102d2f974b040801a04a563a418607c8b333005cbb6500412a46d0c8ecc5190008246600f800020249a092d81cb2042f93cac743c, 0x2138c020001058240410200780143a7068411f139807917061dc9d0a34d8c51190000816102006812194f68a3a45905802e5dbba88ca3b50c02839fd1a8540a0804000104b680200, 0x3306dc6743939862820a39da6650e000043c0208068010e0783a3e67cc5e9307b3e5f4fb271e430944d1502400010102c1210200683c00a1c648b3306d80831706176ca422385027, 0x1e04814c020999160a000b808201a0059428061fcf283308e459314a3250f3005165da0a003287804100613a943096d481c45a68823e71bb8e86c3b0c494cc519e01857588300002, 0x8091a00829007c310ec40913ec362c188745d24418c4648cdd2e2c0aa544d0040002008123434051f61b160dc3a2e8b8c106323e1618876dd3f8a030b049268a80a000080820, 0x8826645848000205012347d86c582c1b8745d16418c4647c2c310edba912e06160924d15018000101234803e080fb0d8b05a1d17310ec831848c64304649374b8b02a951340a, 0x1e048389b6ba2c7cc06210012b52711d6cee699c0941444024000c02080143c09071884059b25ae8b1f300026e2a2d8fca828138989e660d8622a752e0480941824000232945881c, 0x1e04980090dabc6c311120d961815a7508297683854880e2806e4062004005027a383800010300820050f0241c00a2c7d45048dd6659a32045f0a81426070882c18120006010400a, 0x93410793581aa669021786a4f3222cc19a240900004048d1f61b168745c8118064648a0c003717e160086522614902414d95e178180003815d20a0005426ef048000404008281820, 0x52afc481a22d143a1e03999b2d10787400c4721683c000106832490a071321d00008354612071620f72344cc1c001c4e0d70e00004041bc9a6a1293cd0a438992d2605a0c0000404, 0xb85920913218592280000808a52008a1c2386aa4a4270000802042010e4d0e823a21b03018f26b02534d05e3893ad2645a9808800041b8f520200000808cf008306ef47b06080f8, 0x38209ae1a0880138201380408225f91493457732c22236702cea2970b88067274844002a410928c2900008465253324066d60b08c2230000802042010c443c7414806a611000029c, 0x111f61a1a8729480220000808222010e4c3c9aaae4f340d4c953301c169682200008020452afc344917abc6b021a212066a823669e0f5a088000200a702e893c8804e2811044461f, 0x290e1680f2d3b1965c05854927e778cc26483d08800010c88c08c9091017ec4139240e635e09c0001022fd88c2229240e6d65b941e415a09c001648984c4c91180004043887ce0d7, 0x6a84c001907835da0e1524d466332324220000a70f0880ba24f21f038000401024682219449e444371e9f61b160b2461d173090230928c91412bc03815d205000080219020884627, 0x1b45c20b0380004040281c1837099024d049a84a0734290e204b41796a4f309901400040281c183700864f28952afc8b3da284c3f3e0e04c00354207c00a50504562d9389c02a13, 0x418985aeb0380008052048031210280004010ea702e05024680e37104362c1648a421d171c98a3119228f9b85e5c02d681b332980a000107538046780450a57a06034f67c0903c66, 0x81c120a40832957e458381d38194187c1411750c028a349990c6c9028000405021f46e2f8140e08405f9160b0683cc267349b4de71399d5168f48a4d2a974ca6c2212010bc2a9d3b, 0x32afc140001148cca60480004043e8be05038201402194187c0c7b45144cabf4982822d91828cc8636481c0007033641e0d073b40c00030280c000a0240e000100408053e8bc6f02, 0x6800040403b3de8f67c01414b31253d420c00008a21a32a9414000085c329c04800040500810fa2f8140e08074e2082e831b53d42ba04ad16e2105220604f659d454b9038000451, 0x162d18ec00584006d8018000404064361f10888581291310f80e0550a9834665b83400020201d9e0500bd1ecf87cbe814b31203036255bb38580d2711d40ee1b0549478060013efb, 0x101c032090c9a4e049148e49250286848b301800040902804080c8685a1f1088a44c262490f9740d01a70160600801188d2682c0002020321b0f884442c09489887c614901c021b, 0x100a021b80800018581400040280514b304010000194014000201810140400005fe04000063e0300006180200008080503806412690c8a4e3c91c924a03508e152512cacc0200, 0x2018057e010001002052280400019e00400040280c8003]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 480904 497584 autsM_0 autsA_0 autsB_12 specs_12 [] 9 9 511 63 151 42 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 497584 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_0 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,3,5,4,6]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 517792) = true := by decide
private def ptags_13 : List Nat := [0x568710005e6710005e471000564710, 0x564810005e2810005e8710005a8710, 0x5a881000568810005e6810005e4810, 0x5e6910005e491000564910005e8810, 0x5e9310005e8910005a891000568910, 0x564618005e2618005a2618005ab410, 0x5e86180056861800526618005e4618, 0x568818005e4818005e2818005a2818, 0x5e2918005a2918005e8818005a8818, 0x5e691800526918005e491800564918, 0x5e9318005e8918005a891800568918, 0x5e4520005e2520005a2520005ab418, 0x5a2720005e852000568520005e6520, 0x5a2920005e6720005e4720005e2720, 0x5a8920005e492000564920005e2920, 0x564628005e2628005a2628005e9320, 0x5e86280056862800526628005e4628, 0x5e482800564828005e2828005a2828, 0x5e9328005e8828005a8828005e6828, 0x5e473000564730005e2730005a2730, 0x5e9330005e8730005a873000568730, 0x5e9348005ab440005e9340005e9338, 0xb1062010910620108906201005ab448, 0xb9462010a146201089462010b906201, 0xbd862010ac462010a44620109c46201, 0xbd882010b9882010a18820108988201, 0xac4a2010a44a20109c4a2010944a201, 0xac4c2010a44c20109c4c2010944c201, 0xace22010a4a220109ca22010bd4c201, 0xb1ca301091ca3010bd883010b488301, 0x9c4e3010bd8a3010bd4a3010b9ca301, 0xb48e3010a48e3010ac4e3010a44e301, 0xa4a230109ca23010bd8e3010bd4e301, 0xb20c4010920c4010b4e43010ace2301, 0xa49040109c904010bd8c4010ba0c401, 0xb4e44010bd904010bd504010b490401, 0xb24e5010a24e5010924e50108a4e501, 0xa4525010bd8e5010bd4e5010ba4e501, 0x9ca25010bd925010bd525010ac52501, 0x925060108a506010ace25010a4a2501, 0xbd906010ac506010ba506010a250601, 0x9c926010ac526010a45260109c52601, 0xbd926010bd526010b4926010a492601, 0xb4e46010ace26010a4a260109ca2601, 0xba507010b2507010a25070109250701, 0xbd507010b4907010a49070109c90701, 0x9ca27010b4927010a4927010a452701, 0x9c928010b4e47010ace27010a4a2701, 0xbd928010bd528010b4928010a492801, 0x9ca29010b4e48010a4a280109ca2801, 0xc000000040ace29010a4a2901, 0x440000003c0000003400000024, 0x840000006c0000005c00000054, 0xcc000000bc000000a400000094, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x334000001a4000001940000017c, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x78400000774000005fc000005ec, 0x7e4000007cc000007ac00000794, 0x8340000082c0000080c000007f4, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xabc00000ab400000a5400000a44, 0xbb400000aec00000adc00000ac4, 0xc0400000bec00000bd400000bc4, 0xdd400000cdc00000cd400000c14, 0xe2400000e0c00000df400000de4, 0xe6c00000e6400000e5c00000e3c, 0xef400000e9400000e8c00000e7c, 0xefc]
private def c_13_0 : List Nat := [0x1ccbc009c4e9325c002d0d65a002d3319a006633598002d3a1c8002d39d96002d314c05d17b14012a95ac40479233158c566280196e42d16800c56315a5800950265600391cc292a, 0x98248a2354a8bd389d2110800540499de66573b999c2f66254c0510f9f5061a28801e6555f004a27028800a80933bccca48982546ae77333998834206a60000487c9060980014489, 0x12176540944938f2723591098664f11c648e04801412a0484c28a93a11010935c010e400329212a352719c127239850d200512d09c65003c0d251002815aae79950ca6d97824ce39, 0xe46a2f4a8a00009214bcca4e1f8e4f217191885047552c07054342a42412000fc9c4d1f25c8e0019188261454984a828540a0001c15aa4640021281cc5e743a5d6ed77144d239, 0x1f85cc0799500a1c090045a2b2b33118c072004583d1533001b8dd2380084096db962828094bcce07048009c3f0b9e42400212801212958a0ce4e1f8c812004a9e43e2441a105832, 0x83025c1196fc61bd1723c1e2d088ac26150b86434852f33118e4603cac65402210007e17301e6545087108004250025c0e782c1a32e68c37e2ede23c1e2d088ac26150b86434e52f, 0x3919e5402419884429608ace40006b058c132325506002d39dccc52133998660fac4123917a54527d311557c4f021c0e400330643e22163050a1814aac520041a10586600169cee6, 0x952d0e0af00951706f0402c26c100800b52a73b999ccc541e48292551c15e012a2e0de080584d82ab0013c307e55000a0bc5e95552003306550002d39dcc426733012c53307c32b1, 0x282d072422e8049eb8391bc3601001e502440d97c36000a04cdc742a02d427200090cc1921000b40973b9884ce661ca5ea854ad0f2392097524ab420049eb83f06c406f5084c4000, 0x97120e4823f0d0607540801aa753a800b476410d0fc000e88d84720016840092f978cc280f99d0662110a5822b14801fc1e2f800a01b543f83c4f00314f2414e274981b00168132f, 0x818a793f178201611ab020002d0e4cf2b081a8924c601acb00d60840000a0830020002719e540227800b42004bf4024f408d4cf2a01004005a7e88052c53c97998fe68349a6d4, 0x4a97a5c69184b03c72410d0b81b480f5184b061ac020063a3492304e06c005a00880124f082d25e423c8fc832e08000b4090806c2ea808000cf2b084b03c5e41918c495110ad8210, 0x73179960c2ecaa572358cb0031d91478201b90030005a8f86c005a9084000c57332dc8e92f3365a799712060a058b6a58016cba9b0d06934da8d56b35c18002d08002101c8d45065, 0x9349c84450e9ec84008e97654e62f3923ce90dbaa40ec080d644ef92145e325791083a803b0d098005ba34684200168683400169da3500176572c3c9f88c5e0eb1c920a350ac00c5, 0x26118844727970f6800d31d6a212aad8840010834c421004a8052b2b0296c6e30818de620d06800e270a00007b3b0b8f6002d0b85c002d37cb8002d3789e008ec7837200848a4925, 0x2b1356c06291bca4002d0e070009500a572c1711510c75b8f8acb603148de3e004ae592a65b988c79012f17a5526000bb2b964a88491231e404bc5e95484002ecae58e3950305602, 0x2113056020618468385bafd28555b1281a6b06000185e2e930572b961d8a41d30800bb2a260ac044295cb0180f230f8f69b1c08ca4215b1556abf0d1389a8a06002540295b1d6e88, 0x32028012d3c8ae5c48960c116902b0d118821987566381e260620015cb86048248c5162f000ae5c30240bd160a249a8140015cb86048188f4d48c0a12cd62f001685e2b00176552b, 0x331f43e22460cc002e1c26c62005e2f4aa2f0003220661332192580a800b43906000180a65931cc6015828000c969e4572e24178612c43904142f4f100e2311ea30ac4b639ac3a15, 0x321925819800b42814000560a878552a2f1b0cd7c37331f0721f1621cc4a955010e2060a800fa7c160e401100f44626371b800b5121b80056154a8bc6c551ba405c314dc41723c, 0xd1556a0d000781422069881a000cab55c54190002a0a2f879fb2c0bcacce1e000282ae62f32cbe1e96bf6352c8d830643697054005a348d8000a158565a284aca066263307a5215, 0x4a8c4043e292289abf3c15442b60a80162010d0003c5e051983f2c23055fa3233ca81a024a898343306800cf2b100a58a7e2f1c9fc1a00054141e330c8ce0d2f07e584658ad84c95, 0x1f9e4320033098660d048642a002d02412002d4bc1a000f1788e4f2e035c00a050003c5e051983f2c2311c9e5c4038c34264a8549c0a00054cf2a05078cc1f961788e4f2e201c646, 0x68b4da8163a8b86897048003a165205800e674b903c000c828ca1e27048f2e697105c8e975030125d9503c12000503512ea969e456e674b903c0005194bc150ca265a2b3c864004e, 0x65b98045d1580800603cca85e0201000152a0b2d01e2019858002f01058000a04b2e1ee0731709e47880342e3f301e6542f01024000a328659a090b8911328750ce5b291d8799e2b, 0x340180a0005289680919064a01c7e855fc2c430758823152983e0029870fe1c002b55c540c800b4f60b800b4f50b000120a3305464a20a800120a65b999ccd011982a32510080016, 0xe00132a72008000090ab359c05120083cec1abbca26c381003e00048559ace02890041e760d5de51571bd4c5865044d8702004400020482944b4194b432500e1bc3e7f2aafc6805, 0x280004097ebd02acd0b3f99c177b81448f87cbe9f60436bf00800088242acd6701448020f3b06aef288cc4c0a0f8801c5b1d8e9128e209515ea50e1cc16402c2c92c04020003850, 0x4a7e3a0502008bc1e66c79d8d00d8d5a52077b4c20516a48840110aca8c05d1816daa100048c1c1500014126c3810022000200812fd051b4330406a253f2d3c8acbd037fc0a0101, 0x5ad8320004b399a05050551250201dc3085311bc4e5321a4c32000b8382e0019b24b2c44d9142e000204412ce669d0c6141698828001983c2c000200a5a2b3c85400602e8ac2200, 0x9505968500b904ee096733594a761860c6850402cc46f1394c88930c8000c0b5b02c00040804654160a8253e0a3d8502eca538642e0002054f614052240a792804654c34d0203206, 0x379515e157f0740200050401a0520810807a1686108150001826ba0980020021a0e17611000140809050419ccd08ca82a890b2d0a01720a48ee1907094c610000282015448140811, 0xaa8d5e452a26cde59032e80c0004bf5fc100507446c407800080296974141006814a0097e9d006bf1a23cec142f3f83a0c00028200d0281012fd06176540f00a482241479d8f213, 0x8281000018e00c000172808000a0480808050803402b4034b4a00c619765408059bca853372d806575fa3c680100028200d0281004095a4b4a05d950301c1a490208211479d81e5e, 0x1004010181c020000c5006000100c1a02000140467020000c0202020240200005e60800005b606000080604140140001]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 946323 517792 autsM_0 autsA_1 autsB_13 specs_13 [] 9 9 511 63 192 36 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 517792 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_1 hmB_13 chk_13
private def autsB_14 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_14 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_14 : autsB_14.all (isAutWord 7 117536) = true := by decide
private def ptags_14 : List Nat := [0x526710005e4710005a4710005e2710, 0x5e4810005a4810005e2810005aa710, 0x5a4910005e2910005aa81000526810, 0x569310005aa91000526910005e4910, 0x5aa618005e4618005a4618005e2618, 0x526818005e4818005a4818005e2818, 0x5e4918005a4918005e2918005aa818, 0x5e252000569318005aa91800526918, 0x5aa52000568520005e4520005a4520, 0x5e2920005aa72000568720005e2720, 0x5aa92000568920005e4920005a4920, 0x5e4628005a4628005e262800569320, 0x5a4828005e2828005aa62800526628, 0x569328005aa82800526828005e4828, 0x526730005e4730005a4730005e2730, 0x5693400056933800569330005aa730, 0xb1062010a9062010890620100569348, 0xb1462010a946201089462010b906201, 0xbd462010b4462010ac462010b946201, 0xb1882010a988201089882010bd86201, 0xbd4a2010b44a2010ac4a2010b988201, 0xbd4c2010b44c2010ac4c2010bd8a201, 0xaca22010a4a220109ca22010bd8c201, 0xb1ca301091ca3010b5222010b4e2201, 0xb44e3010bd8a3010bd4a3010b9ca301, 0x9ca23010bd8e3010bd4e3010ac8e301, 0xb5223010b4e23010aca23010a4a2301, 0xaa0c4010920c4010bda83010bda6301, 0xac904010bd4c4010ba0c4010b20c401, 0xbda84010bda64010bd904010bd50401, 0xb24e5010aa4e5010a24e5010924e501, 0xb4525010bd8e5010bd4e5010ba4e501, 0x9ca25010bd925010bd525010ac92501, 0xb5225010b4e25010aca25010a4a2501, 0x925060108a506010bda85010bda6501, 0xb4506010ba506010b2506010aa50601, 0xb4526010bd906010bd506010ac90601, 0xa4a260109ca26010bd926010bd52601, 0xbda66010b5226010b4e26010aca2601, 0xba507010b250701092507010bda8601, 0xac927010bd907010bd507010ac90701, 0xa4a270109ca27010bd927010bd52701, 0xbda67010b5227010b4e27010aca2701, 0xb5128010b4d28010ac928010bda8701, 0xa4a280109ca28010bd928010bd52801, 0xbda68010b5228010b4e28010aca2801, 0xaca29010a4a290109ca29010bda8801, 0xc000000040bda89010bda6901, 0x440000003c0000003400000024, 0x840000006c0000005c00000054, 0x13c000001240000011400000094, 0x17c00000174000001640000014c, 0x55400000334000001a400000194, 0x594000005740000056c00000564, 0x5d4000005bc000005a40000059c, 0x78400000774000005fc000005ec, 0x894000007bc000007ac00000794, 0x9ac000009a4000009940000089c, 0xbc400000bb400000abc00000ab4, 0xc1c00000c0400000bec00000bd4, 0xce400000cdc00000cd400000c2c, 0xdd400000d0c00000cfc]
private def c_14_0 : List Nat := [0xa700179820ba8f7d132597cf98001c2899ba00babbbc4199007213f897cf3998009897970097993e97005c7576a2a327f800b8b9405c00bf425b005a5b5c105a, 0x20f84508bb00a84503087276a75ca939750d977930a42c8e122f63bb007997a48d27b29b9a3ea400122f60b2005cb2b176752ca90020254903a7a800a7a8a93f, 0x8485254503085ca97276750d39a4972c308e122f637500bb8461853522a0c928d98bc4c6c8c78500f8450885008485863884005a4246cbcccdce98bb4200bb61, 0x97c284692f800c536a005a8e570c6900bfc0c1a0a98f2511e7c2e868006a42420068691f4200427517768f13119717001c1a99760042bfc0c15abbe8d5e7d7d8, 0x8454920358476001742bf5a680815e5ecf2e4f3f411ed1af551ee6ae7f6e87500f125f07def35846a005cbfc0c1681aeae96a1172939225a3a23d6800995a, 0x8e8d71702c170087883636005a1742bf75768586f8720339a79800bf5a868b8600a820618b00bfe8d5e7d725d8a0d9288600bf454920e8d5e7d725d8a0d92885, 0xae702c36006b6c18180097b9b8175a468436682f9369309e61490336008e930c8c9e023ba375005d5e0909005a1742bfc0c17576b8b95c9897c284362f9b9a3e, 0xc1b29443600175ab8b95c097536188c910c9f023da11800421812180036175a688586f8a9030d9e3600175cb5b9b897e04e36e3e2e14218128e719b9a693e, 0xbebd1d1d005b46cbcccdce4218175a8c976fcf369f5c09b7b0334e83bd7d413995823209005a400991023da10900afb6334e83be7d41398295325c000d1c494e, 0x33904a004246175b5a09124b6b6c1f4a4e999e029fb260640f8132682825207d0900605c13732477782d68004567035c006c6b4b42465b5a0c1d0d1c458b4e00, 0x18175a998c9e4a9c9d606c285173032cae75277b243133b3b4404a00898a313100acad3c7500605b952c734f6b0fcf576c0025207d6b009c9d3e60003b13612e, 0xc996c0060455859280f956c00178e7129180940154a613b9ea7693969003330844a008c6f292900b3b4b540400042098e4a4e1b090009718e5b46cbcccdce42, 0x175a8e71696c9e0c815d5e1069000c60594f0d2c95810018091740158e696c5a81036c0069609c9d7118091740155a617533025d5e53104f522481005b5a596c, 0x232b267a2300141e58950d8e004f431443005f86368600a75f84c9c2c3c8c5c7860018091740155b5a536c8b0d5171001809174015485333898a3882621e6c00, 0x26005d5e10179e69180940155a260e0d584c144d1400bebd0e0e005d5e10a7179e69180940155bc0c15a71862f6f293644438e65474c320d9523782522612600, 0x3984c2290040976f3961a533053d844f222777782d2900a7179e69180940155bc0c15a5d5e1014260e866c2f976f29394461432277782d1400400d49454a2a6f, 0x3f84662f1e87887b382b006918091740155bc0c15a9ea7140c9f290d494533282a84806f2f140040bebd4129953d7b3283338788382900bebd4140294a83612f, 0x2b00146918091740155b5a2b5d5e102a3a9f3699284503acad0404000d264d4c8e36008c6f0d2a452a00146918091740155b5a029f0c998c28455c0361acad33, 0x3a329109005a17180940156914042b613384473a026f5d5e53222110447778432d04009f364700acad673fa5661e36001418091740155b5a0349453325e8e7, 0xc96bebd833941979a8217378d1700603e9b4a61393ba717005a5d5e5057100e813914005a5b7640098b3345610309005a025d5e100484535237095021247409, 0xc1e531f17005a5b7640048b3317181e1f898a3821003732a11f708d78231f008d702c1f0082621e6d6e1f1e00bebd83418237328d180061a75a5b769e400414, 0xc5d5e5010811f00a75b5a976fd9dedadddbdc22000921465bc0c1a75a769e1f0c291f0084045d5e53102f521f371f0091a13d1f0021a75a5b769e0461172518, 0xd633d517005b5a0325452200a63621001f5a5b76409ea72117d584d7d8224a232f7c530c17005a9c9d96750c1423005a5b7640099ea721d584d7d8171f224a96, 0x2300178fa01fa7395b8479c2214ec0c1210017a08f1f795fa73997041b12bebd149b9a413eb1560a21005b5a03223b49d6972ed51f005b5a76401f1721032249, 0x1e149e34898a38140004178fa01fa73997213023141d1400975b5a1b0c4257c02fc153c21d00178fa01fa7399721305a6d6e631d2f0c141400bebd8341b18237, 0x14178f1e354015334617008f5a7d898a38821d0355540f1e005b5aa79e2508511d009714045b5a1330427dc03bc19ec2075317000417a08f1fa73997213023, 0xe0014045a17290734481642118f1e35170014408c9e211311422900145b5a8f1546cbcc33cd7dce03cf51252100045a9717342f9e9b579a023e75563b0f9517, 0x16000e84e379145b5a408c29e2e0e142138f337d03512517023a57170042aaab64129b9a3c1700045a17bebd410e078c9e29ae020aa67c563b2f600e005d5e0e, 0xc115c28f8430230c53572f17005b0e841716c0c11ec20e0017160e798499145b5a1e03112151f225f4f6f51e00170e845b5aa07d082e20511e005a0407424b16, 0x40ecf208edf351eef46af5e7f6e80800170e045b4246cbcc4e16cd1b40cecf18392e7d0e008f96331818000e149717424e131b12961700e4970e14045b5ac0e5, 0x450d9e0922751700d55bd6d7d8845314d997572f1400530e84085b5a281a45722a0d2f9e149c9d097514003b0359140084045a0734530e005b5a14170e118f15, 0x85b5a281a45720d9eae090f7c0a000ed55bd6d7d884085a17d9281a45722a0d2f9e9c9d0922751700140e405bd5d68408045a972f9b9a60560a8d920f159428, 0x400333610f000a085b5a0f281a45720d769e400903337f09000a085b5a99ea0de95125207f55898a38547e050f005a14170a99800c0a00041417878838520a0e, 0xd095b118576260a0008045b5a0a090f99eaf30de9f2518b25201514175418055d5e100900acad3f1800379260321700a27e3714000a085b5a281a45720d769e, 0x95bc0c1085a1805991a61020f2e840e302a0500045a07029e020018095bc0c1085a0a97c2840f300c0561561a3d940500c20f530f0097c2572f840f005a08, 0x9e07005a040705095bc0c10897c23b84a79e250d0c451a80942f0c00095bc0c108045a050e97e4c20fe58430611a1599140c80050009085a11612e840e302a0e, 0x4450120c005b0546cbcccdce085acf392551720d031d0a00054b429757120900051642085a2a8c1c07005bc0c10905070f11391fa705000509045a070c110a1f, 0x71351161c9e03404672330902187e7f3212680a00090a054b46420c120e2e136109005b0805164046cbcccdcecfd0d1d2280a729c9d603331757324277e0e00, 0xd4050002d3040002f703005a5b04080546164007090a8b450d029e5c031861663319a202000709051642085b5a131cba51029e030a9c9d750a005a085b0542ba, 0x301040211010002df020002ca0400040151010004014503000705030201060ba0010002eb050003040507286b040002e6070002]
private def chunks_14 : List Nat := c_14_0
private theorem chk_14 : checkSymLeaf 480904 117536 autsM_0 autsA_0 autsB_14 specs_14 [] 8 8 255 63 198 36 ptags_14 chunks_14 = true := by decide +kernel
private theorem solve_14 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 117536 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_14 hmM_0 hmA_0 hmB_14 chk_14
private def autsB_15 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_15 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_15 : autsB_15.all (isAutWord 7 1035632) = true := by decide
private def ptags_15 : List Nat := [0x526710005e471000524710005e2710, 0x5e2810005ea710005e671000566710, 0x56681000526810005e481000524810, 0x5e2910005ea810005aa810005e6810, 0x526910005e4910005a491000524910, 0x5e9310005e9210005ea91000566910, 0x5e2618005a261800562618005eb310, 0x56661800526618005e461800524618, 0x5a2818005ea618005aa618005e6618, 0x562918005e4818005a4818005e2818, 0x56691800526918005e4918005e2918, 0x5ab118005ea918005aa918005e6918, 0x5eb318005e9318005e9218005eb118, 0x5e4520005e2520005a252000562520, 0x5a272000562720005e652000526520, 0x5ea7200056672000526720005e2720, 0x526920005e2920005a292000562920, 0x5ab120005e8920005e692000566920, 0x5a262800562628005e9220005eb120, 0x5e4628005a462800524628005e2628, 0x562828005ea628005e662800526628, 0x5e482800524828005e2828005a2828, 0x5ab128005ea828005e682800566828, 0x5eb328005e9328005e9228005eb128, 0x524730005e2730005a273000562730, 0x5e8730005e673000566730005e4730, 0x5e9330005e9230005eb130005ab130, 0x5e9238005eb138005ab138005eb330, 0x5e9240005eb140005ab140005e9338, 0x5eb148005ab148005eb340005e9340, 0x8906201005eb348005e9348005e9248, 0x89462010b9062010a90620109906201, 0x94462010b9462010a94620109946201, 0xad062010ac862010a44620109c46201, 0xa988201099882010918820108988201, 0xbd882010ad082010b9882010b188201, 0xac8a2010a44a20109c4a2010944a201, 0xb4cc2010a44c20109c4c2010944c201, 0xad083010b4c83010ac8830109ca2201, 0xb1ca3010a9ca301099ca3010bd88301, 0x9c4e3010bd8a3010ac8a3010b9ca301, 0x9ca23010bd8e3010ac8e3010a44e301, 0xb20c4010aa0c4010a20c40109a0c401, 0xac904010bd8c4010ac8c4010ba0c401, 0xaa4e50109a4e5010bd904010ad10401, 0xad0e5010ac8e5010ba4e5010b24e501, 0xac925010a45250109c525010bd8e501, 0x8a5060109ca25010bd925010ad12501, 0xaa506010a25060109a5060109250601, 0xac906010a45060109c506010ba50601, 0x9c52601094526010bd906010ad10601, 0xad126010b4d26010ac926010a452601, 0x9a5070108a5070109ca26010bd92601, 0x9c907010a4507010ba507010aa50701, 0xbd907010ad107010b4d07010ac90701, 0x945280109ca27010ad127010ac92701, 0x9ca28010bd928010ad128010ac92801, 0x240000000c0000000409ca2901, 0x64000000540000003c00000034, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x334000001a40000019c00000194, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x6bc0000069c0000068400000674, 0x7940000078400000774000006c4, 0x89c00000894000007bc000007ac, 0x8c4000008bc000008ac000008a4, 0x904000008f4000008ec000008dc, 0x92c0000091c000009140000090c, 0xac400000abc00000ab400000994, 0xbc400000bb400000aec00000adc, 0xdd400000cdc00000cd400000bcc, 0xdec00000de4]
private def c_15_0 : List Nat := [0x512a0691b00211321e0c1fe340026c28d897448de1ec08831e25138ac5e30f82846908990f060ff100005e36093fc7144a81a468010a4ac69f000359b1a46c003e0f8e600398f87c, 0xe434006136b4a18000b861321800178bebf2f8009b0a85a261c373625e210d8646da495369482e7f10aa10a9e190100aa5460ee160026c2a1689874421b0c3625c6e508d05cfe1e, 0x2911cfe310f2888e001d22d525a05b5954c32391c00f92fa4c307c7d3ec770c02aad18ae8701400385f948748b548321c007c9f1f4fb1da021a7f690c442523f279020502800fe8e, 0x5b358ac520027d68506919ca4c3280013cb31630c0065282dca000029408e5d8d9ac00f92fafd2293302dd7002238008e5d300157e500280216f9403e8f8fb3797d2618029aca0bf, 0x2d8302ad659b08ce0c001ac9a5f283e526183e0148e80188a0feb4248e0a6ae29001f2fa3e3edf8fd49bf9769565844a00035814ba4d8827d690a44940d8954b9486e17179fc9a00, 0x3e5220c00014d64d7ca00be4749860181545254710d028000a524f94cd64d2f941f2930c1f100d56716c22de681a0d8d68690c2a0026be40a524f98124533597ca07c3c105568c, 0xa8ddf25f49a649ac521aecf2147285400e60a8dc184926961607639b909a001b8e1f291268000aad47054bc582695810930c0540123722641a4d000151cad06174ac94918653215, 0x459847ed7588f87c000a815f25f498611c385f98178bd0894c00e6249347058581d8e6e41c0012f254b2183e52001d4e8e428001cc1502b155a431bca0be935d844f4e526801cc05, 0x280ac7eab1f14d667b1f0005605309a5a6d13b94c00e61d905a63f003989a150294cba372b2d11d23914924c500b82a42e42d034ec81623887cb315a1a4b2730c823c2b0048ccc96, 0x7e8547104404924d2593bfe05010a8002a17093e4be93090002a4d0505cba5691c90a0e42d034ec81290f93edb6c84990c932048002b26b90b48116054d22067a60ee1270048004d, 0x192a02a000c25d0c12032152c1f0900030864ba91be1f01b49081d09001cc05268491c37248e1f2807d11d7efb1d168de6e548544a7353aac48666d01400e6028491c377cbe9f6fc, 0xf28840002a1cce4045a1bcdcdc0b800f077718100005730496ca1218550ca50c238040442a5842020001424a10aa18308e52a91be210134a34020001424830aa94e0716f8480033, 0xaa84de3d6a888f02300015ccd5209dd56be689706c9f4e88844007301506206a9e08277122ad7c8e2e08d3e20000dc7ab6120000ae6419bcdc3b5b2e556432a9706c8e56430464f, 0x3d1ec2c00015cc2341a8430124ba18de3d362b4e6d50e87d2ccc0686458a93f11456007301542121ea0c3097362b50ca8428740c0d4a82806d80e8000ae6400082e200c25d0c6c, 0x10a3866007301500ee77bc1e2237b8b0561543060d88e092d85aa8428a9cacb3d850663437375bc64090000adc5c95468003989dc2330039892344e129342d153945a00730487a12, 0x288ac00d6629bcd89f4b88d2ad2109b4ce9e6a16590c9048ac001e32a98460073201dcef783c446f7158550c18160499a3372844f29512239081e09001cc154306100143d2152c24, 0x6810408ab390dc00293d3346600730484a2b73ba1d2fa7dbf1fb0f889b058c58a400f51580aee2d038cbe09d040603000e662ab4862c0039862e7743a5f4fb158a574cc729e59abb, 0x4b9b15a736a8192cd20c8349cc254afc8a8f1c818001849945241903279861f4401800e60939dd0e97d3ec6225158312e336b314de234ab48426d1b84428c13e82488aa06001cccd, 0x24a7d3a300a001cc807d415f70683c2050413f048000573285066f03bc9f6fa78bc018111a90090824e8c00e003f2303411003b9de0c003980a1273ba1d2fa7d83106a10c0f4de93, 0x9801cc06111cce4125a15100112412564120039844723981a121202051eeee77869e0f1090000ae65081a12d509051dcef783c434f27b98c7a223c08800f27abcc3400730446a48, 0x7301906a10384826190b26406146298cd4f27dc79befa38bc444f039030091f01801ccd96daac6ab85b95c440039829b21400015cca141848329901819aab46e9cca8137d315f663, 0x209dd56d13481000e6034240604403ea0a1c12bee0c2c83c2006007300c0c0406055e0867886034f27b85c40040039806060e0c44a2c56ca4932a1e8d0c46e6527ce44b558100005, 0x30000ae601c9a48807d4964efb0320d42071e98c580a240441ed50205808004eabc360a00015ccfa7d80e4c8093c924a1c188a458b61e9bd1c180203cec88720c8148703001ccd5, 0x462ac1e0f003986c421e2d4240073014c66a0504518ab090d878b908801588d070480005732856c351dad13e2f088000a62262e4140073010072290c9a48e792c9dd12075479d6ec, 0x5001c0005730100c0c783c5e412038550c1809a392063352d8f0c4052b01c8c1a8ed6807003988624098000ae60201818f078bc824835081c7a63162bcc469262d41e771aad00e00, 0x37a395a1843054149d57988d24c07ad46ab44f8b80e00730146c481e2d5460f25ad13e2e050000ae60201818f078bc8220701ad9420a0aa18308e16aa054e5701184eca1326c6c3c, 0x1406040301e1ec08900827138ac5e30f8051b18e970c46906090f391500b10a5804000201c0c0360008272416238a01863a182a1d2907c1ac605001cc0403031e0f1790440e3d, 0x12380200020140413010000a03010440600013e40400014280600018080a060080400010435802000148c0c00014740a0001809cc040280c004314840fe050000a500400009da03, 0x203]
private def chunks_15 : List Nat := c_15_0
private theorem chk_15 : checkSymLeaf 946323 1035632 autsM_0 autsA_1 autsB_15 specs_15 [] 9 9 511 63 134 34 ptags_15 chunks_15 = true := by decide +kernel
private theorem solve_15 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1035632 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_15 hmM_0 hmA_1 hmB_15 chk_15
private def autsB_16 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6]]
private def specs_16 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_16 : autsB_16.all (isAutWord 7 498336) = true := by decide
private def ptags_16 : List Nat := [0x5e4710005a471000564710005e2710, 0x568710005e6710005a671000526710, 0x5e4810005a481000564810005e8710, 0x5e881000568810005e6810005a6810, 0x526910005e4910005a491000564910, 0x5e891000568910005e6910005a6910, 0x5a461800564618005e2618005e9310, 0x568618005e6618005a6618005e4618, 0x5a481800564818005e2818005e8618, 0x5e6818005a681800526818005e4818, 0x564918005e2918005e881800568818, 0x5a691800526918005e4918005a4918, 0x5e9318005e891800568918005e6918, 0x5e4520005a452000564520005e2520, 0x5e852000568520005e6520005a6520, 0x5a492000564920005e2920005e2720, 0x5e9320005e8920005e6920005e4920, 0x5e4628005a462800564628005e2628, 0x5e862800568628005e6628005a6628, 0x5e4828005a482800564828005e2828, 0x5e2730005e9328005e8828005e6828, 0x5e6730005e4730005a473000564730, 0x5e9340005e9338005e9330005e8730, 0xa9062010910620108906201005e9348, 0xb94620109146201089462010b906201, 0xac462010a44620109c4620109446201, 0x9c4a2010944a2010b9882010b446201, 0xbd8a2010b44a2010ac4a2010a44a201, 0x9ca22010b44c2010a44c20109c4c201, 0xb5622010b5222010ace22010a4a2201, 0x91ca3010bd883010a48830109c88301, 0xa44e3010bd8a3010bd4a3010b9ca301, 0xbd4e3010a48e30109c8e3010ac4e301, 0xace23010a4a230109ca23010bd8e301, 0xba0c4010920c4010b5623010b522301, 0xa49040109c904010bd8c4010bd4c401, 0x8a4e5010bdaa4010bd904010bd50401, 0xb4525010ac525010ba4e5010924e501, 0xa4a250109ca25010a49250109c92501, 0x92506010bdaa5010b5225010ace2501, 0xa49060109c906010ba506010a250601, 0xbd526010a49260109c926010b452601, 0xace26010a4a260109ca26010bd92601, 0x92507010bdaa6010b5626010b522601, 0xa49070109c907010ba507010a250701, 0xbd927010a49270109c927010acd0701, 0x9c928010bdaa7010a4a270109ca2701, 0xbd928010bd528010b5128010a492801, 0xbdaa8010ace28010a4a280109ca2801, 0xb5229010ace29010a4a290109ca2901, 0xc000000040bdaa9010b562901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xbc000000a40000009400000084, 0x13c0000012400000114000000c4, 0x55400000174000001640000014c, 0x594000005740000056c00000564, 0x5dc000005bc000005ac0000059c, 0x89c0000089400000774000005e4, 0xac400000abc00000ab400000994, 0xcd400000bb400000aec00000adc, 0xdec00000de400000dd400000cdc, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e4c]
private def c_16_0 : List Nat := [0x6801b478341d858654321c69000983603025981c0cb80300006045c408000b06302020007035800d003697500099d0ea195d001b4622f184c835800005c86438d174005cae8b6b9, 0x450b80a27143000a000cc01103440014100500229b4622f02102b507a857c2460aa92cb226820003d2c9a9540080368c45e58a001ec3068f4d41d2d1510000552acb45a00259644d, 0xe8854827002190e3407801b405032e8c4193b1d0220807841840d02025680d0002164bf020241eb407800140c5f82000773a8480c005d0159405003680c113a1d4ca170c8b20088, 0x31452153ba0000c662b681a32338a42e76068018ac60a0a400da441a05e173383400ba02836000f16a29122c138140027512fc3a2111a9052270009454275406c40a4138005425, 0x68510cda32848d278180458e1500051b4156484458680a001b412169a42a006d1d0ea290a3205a8a348b02ac70a001b4743a8a428c71605cd014003698ac606b250066178c1120d, 0x5308c00155008c482562054001b0e0755e150003c0a0d6d1786888330547c330a1a918161283978140009c64145109454bd0a8003a215385000da06850ca870ab259011191a01a00, 0x7c01b4743a864280002b68bc626db71bade0785112154408c48a259074b4df2a03c002514281781c0e8c15224000141e144485510da33834bc3e1888cd48c0c0404abd118003a1f, 0x6b68bca2460f81a0007815b462119f48a5a2425448ae0d955082300070ac85120001e056d178c4db6e375bc152d15d2a481186d5c1c239fc460007a2838ae231f846006f9502a00, 0x80368c40c26b05842613001b45e310d44687430501f004609018c1610984a001a9351824000501f000288c1a0c58280082411800460d07814fa25122bc3655420900095581404a00, 0x3e8948a5a240092a020003cfa2659095b4622296890148001404992992934ac0c154eebb01808000f3e89964256d1888a5a2405200052e8593476260095abb2b008002343a18280f, 0x283e001411a190e020200d6c0d17adc04006d178c4db6e375bc020a03e0005022c0180d0a824b27206801b45e3136db8dd6f008280f8001408b0060342a072c1c4060007815b462, 0x279bc2c00752c12a155b85832183b1d01017040001ace751dcea0b06310144e3705800ea04964e41500035a014000359c0f00034040366834000201b301a00018f40a000132c0600, 0x2411c3e9f561182a00013b02c000680c04b04aba9d65a673b090e1710f410610e8882c5f0b820001727a7c9c364885c0092620dc9c9f0b8001ace75059880a271b82c0006b39d40b, 0xb800222c1f98036002d05c90180c000301b5711c387f0c0008c1b3f06c0082418608c7e4f8808ead0c00158ae0f11cfe180007504831a05c00035c950b43d2d9642aad30874f882, 0xb3848a64021d0ea190b80006e20b000041a0a80172052a3a9d65a07851a4080b351aa150b960e2ac039843a7c419208c214fab48e080003cb4ea0b984307c35b58261b650b4807b, 0x200a6a00810e8750c810001c0298402043a1d4321c00021da170b3b9eee10c069e41b32010e8750c87000031206c00037886800027806000027c05c00080b82000572d1502aed, 0x5a1d82011033280200040117205352302c0c5804c020e2e1d9681104b280c09000117208029a802743a8642c000407008ed0b859dcf77087430a20d079e40400008441e00008561d, 0x3a34904c5201c004625a900e00030e00c0047a4088060026d38530280002c10f1f49ae029279386d08184708b479208e3a57a748c040002008b9029a918010b031601304accb607, 0x57a788e0400005821e3e935c00402818c20745a3d204804274d8460ca34da3b020000a4829a788e39470200005033800e9e368dc326c042388e495181c00482528c10000294d3a36, 0x40c7d4b0783af37a01c0c00013d40e00280140c000283c0c450db45e6077934dfc1a770600a00013fc0e0006b3c0c0000810b8c20f1f49a51700153a6c07184708b481208c3c, 0x7203400037183800037383400060e8205cf620830f244211e98e3308b20f012060000c1d041045cf61a0c4f4c72184590780903000027782400c5631741000020056406000100c04, 0xebd80ef404bb9eefe080082208098588e704c0481200751cdfa125285800037e04400027d80800020184020007cbfdf41000018081d040b9ec097718dd20c460541ee8708341ce6, 0x4c0480400018f80600018d41200008140a0000818fa1d040b812410617c020003004087d06874102e460541e092f85d2637202601200030343a081b0fd2e17000040c7d0a9681e0d, 0x400c02450080012023080800080185412000380cb4080000c0a012401c0002022300600008180a091c00dc0e14a01deefe04039e81072009ca110a349a8d56b35cbed80b3648e6f, 0x8010106402000080ce8010000406750200004060384d4001008000808620040200018040a0b279bc0200018040a0a271b8100000b800600]
private def chunks_16 : List Nat := c_16_0
private theorem chk_16 : checkSymLeaf 946323 498336 autsM_0 autsA_1 autsB_16 specs_16 [] 9 9 511 63 159 34 ptags_16 chunks_16 = true := by decide +kernel
private theorem solve_16 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 498336 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_16 hmM_0 hmA_1 hmB_16 chk_16
private def autsB_17 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5]]
private def specs_17 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_17 : autsB_17.all (isAutWord 7 1047776) = true := by decide
private def ptags_17 : List Nat := [0x5a4b5000564b50005e2b5000562b50, 0x5e2c50005a2c50005e8b50005e4b50, 0x5eb250005ab250005e8c50005e4c50, 0x5a8d58005e4d58005a4d58005e9350, 0x5ab258005eb158005ab158005a4e58, 0x5e2f60005e9358005a9358005eb258, 0x5a3060005e6f60005e4f60005a4f60, 0x5e9060005e7060005e5060005e3060, 0x5e2f6800562f68005e9360005eb160, 0x5a6f68005e4f68005a4f6800564f68, 0x5e3068005a306800563068005e6f68, 0x5e7068005a7068005e5068005a5068, 0x5eb268005ab268005eb168005e9068, 0x5e2f70005a2f70005e9368005a9368, 0x5e6f70005e4f70005a4f7000564f70, 0x5a5070005e3070005a307000563070, 0x5eb170005e9070005e7070005e5070, 0x5eb178005ab178005a9370005eb270, 0x5e9378005a9378005eb278005ab278, 0x5eb280005ab280005eb180005ab180, 0x5a182000421820003a182005e9380, 0x5c9820004b9820006a18200062182, 0x3b2820006e2020005ca020006e182, 0x6b282000632820005b28200043282, 0x6e2820005d2820005ca820004ba82, 0x543820004c3820006e3020005cb02, 0x5b28a0004328a0003b28a0006e10a, 0x5d30a0006e28a0005d28a0006b28a, 0x3a1920005438a0004c38a0006e30a, 0x6a192000621920005a19200042192, 0x5d212000539920004b99200043992, 0x43a1a000543920004c3920006e212, 0x4c3a20005439a0004c39a0006e21a, 0x5d32a0005cb2a00043b2a000543a2, 0x4c3b2000543aa0004c3aa0006e32a, 0x101c0000100400000ff4000543b2, 0x112c000011140000110400001024, 0x13340000132c0000132400001134, 0x143c000013540000134c00001344, 0x16740000165c0000146400001454, 0x17640000169c0000169400001684, 0x178c0000177c000017740000176c, 0x1a9c00001a940000187400001794, 0x1ae400001acc00001ac400001ab4, 0x1b2400001b1400001b0c00001afc, 0x1bc400001bbc00001bb400001bac, 0x1cbc00001bec00001bdc00001bd4, 0x1ce400001cd400001ccc00001cc4, 0x1df400001de400001ddc00001dcc, 0x1e2400001e1c00001e0c00001dfc]
private def c_17_0 : List Nat := [0x6896bbc0bb00ba411e78bb002ebb828336ba008e6a5c96beabc0b5bab86800606d05c2727317670005ab67680d0500abbcbc008e5cca008e6a6a00ab67680dc9, 0x2656f511404117055100e8302000daa0d005e6c0101008e6acaabc1bc67c2bfbb5c865c008e8f6a685c90beb591b8b95c00b9ba4178b9001eb97e7f22b9006a, 0x92520200969799c1acc2adc3aeafc501029b689c0100b3b29c0092c6b1b068005c4e014749680100969c9d9e8a8b4b0268000264020064a46400c1c25c4e0c0d, 0x926004e525e6c680b036b3a5b553f26928283350b00a45b5b00c90c680047498a8b4b52005c4e961d01023f782c5264a45b373a8a8b4b01000c0d5765305200, 0xb00606d0572731704005cb44e010b640c0d6551236b056f140411705f55102b0e8301004e655e39545a2542262c23789b1d989a230082302678791d26007856, 0x5d0211643a3f5b0100606d10051100b772731710005c010467606d960b0c0d13020e894d3e1c65772f2b5701000d0e4749618b4b0e000d624b636e060e00abc1, 0x1111404010011600d670b05bd0c6d96130e894f401c65772f2d2b821400606d05be72731705001141110011781e1d7e7f2211002c2e82833611005c01abb6c9, 0xa905000111046705606d960bbd0c0d13020e894d3e1c65772f2b570400118e6a14969fa0c4a1a2c5c7a395939411006acaabc1c2c31400c8929394809511005c, 0x11044e0c0d0b65091d1f7e0b00040111961d05c90b05000111044e0c0d650b783f42840b000111044e652c308258340b00011104961d4e64a452a66c1213a869, 0xa452a65e6c0372731716a80e69a9030064520111044e1d0e874b882012562c317b0e000401113f438512000111041d1f0e563f42840e000401112c307a0e0001, 0xc0d624c636e06060013157273170b0001040500484a0304008a8b4c03000111040353abb6c9023f5605100f010003c9a4a60ea769a8a90500050111044e0b64, 0x5f8e1107033b3a7d0700018e8f6aca1403909607c40e5f190700050b6c060f101206004e508c8d511200a46610004d0e8e8f900f004d4f8e91860e0001050bc9, 0x62070311780b2934580700050162383c845a4511000501070f1210c90c0d620e783b3c845a3d0700010b270e0004c90c0d62298258320b0006010f121071a7a5, 0x11a0400040103030007011804389274040007011804a48e565b24743e375f040004c90c0d09627e1b04000506075e68a4a6a7a869a9070005010f1210c90c0d, 0xc0d085e62023d3c5a0400040103110b123b759527a45910332b76134404009394130009072112000b07091d11000b140b000904c40b0004077e7f2209000307, 0x50b063e0500021110060002045b0500c90202000412070b0605110109030c0d0e085e62020f3d4c71545a63a72a0aa5577c5f28468102000907050b0104c9, 0x30102360100050182010005018303000201032701000204560200059205]
private def chunks_17 : List Nat := c_17_0
private theorem chk_17 : checkSymLeaf 946323 1047776 autsM_0 autsA_1 autsB_17 specs_17 [] 8 8 255 63 107 34 ptags_17 chunks_17 = true := by decide +kernel
private theorem solve_17 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1047776 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_17 hmM_0 hmA_1 hmB_17 chk_17
private def autsB_18 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_18 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_18 : autsB_18.all (isAutWord 7 2072224) = true := by decide
private def ptags_18 : List Nat := [0x5e4810005e6710005e4710005e2710, 0x5e491000564910005e2910005e6810, 0x5e9310005ed210005eb210005e6910, 0x5e6618005e4618005e2618005eb410, 0x5e2818005ea618005e861800568618, 0x5e491800564918005e291800564818, 0x5ed218005eb218005ed118005e6918, 0x5e2520005eb418005ed318005e9318, 0x5ea720005e2720005e6520005e4520, 0x5ed120005e6920005e4920005e2920, 0x5e462800564628005e2628005eb420, 0x5e6828005e4828005e282800568628, 0x5ed328005e9328005ed228005eb228, 0x5e6730005e4730005e2730005eb428, 0x5ed138005eb430005eb230005e8730, 0x5e9348005eb248005eb438005e9338, 0x89462010b9062010910620108906201, 0xac462010a446201094462010b946201, 0xa44a2010944a2010b98820108988201, 0x944c2010b54a2010b50a2010ac4a201, 0xa4a220109ca22010ac4c2010a44c201, 0xb5483010b50830109c883010ace2201, 0x9c8e3010ac4e3010a44e3010b9ca301, 0x9ca23010b54e3010b50e3010a48e301, 0xba0c4010920c4010ace23010a4a2301, 0xac525010a4525010ba4e50109c90401, 0xba506010ace25010a4a250109c92501, 0x9ca260109c926010ac526010a452601, 0xba50701092507010ace26010a4a2601, 0xac5280109ca270109c9270109c90701, 0xace29010a4a290109ca290109ca2801, 0x34000000240000000c00000004, 0x840000006c0000005c00000044, 0x13c000001240000011400000094, 0x17c00000174000001640000014c, 0x1cc000001b4000001a400000194, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5e4000005dc000005bc000005ac, 0x7ac000007940000078400000774, 0x8a40000089c00000894000007bc, 0x90c000008ec000008dc000008c4, 0xab400000aac0000099400000914, 0xbb400000aec00000adc00000ac4, 0xce400000cd400000bcc00000bc4, 0xd1400000d0c00000cfc00000cec, 0xd7c00000d6400000d4400000d2c, 0xdec00000de400000dd400000d84, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c, 0xf4c00000f3400000f1c00000f0c, 0xfa400000f9c00000f8400000f64]
private def c_18_0 : List Nat := [0x90006417a080a0b550c097659326933344e090031324f320002037676005343452520544b3f31687a007a7b40540053540c5300417d41008692be0625164306, 0x9061860611d25000b0906415425164a1f62191d10616f320600434a0f32001b1f611f00090653080a5455160c48471f0b0006410943452520543f7c68403567, 0x3d105c1600066c74121d710b0f3a5c723812006c74370b0006312c6b6c4a22302f21650900090b063f1825167c19344a262756060009401960160e6e6d3b3400, 0x130b725c100b001b1c5f1900069394444b415395161874662f3109636b2130437914160023364a18000693419495534b44b250b109664523144a32120b3a5d72, 0xc000bbe414345201b00be410b4487881f8962488a1d1e61470d0f4a285857290b0006100f708b362a660f0006bec7bf1ac0c814746c3c36125e3d3e39195f71, 0x336756405080074662e1100be41c7448788898a1b530c0a47480d8b8c8d8e8fb3c990b5ca91b6cbb8ccb9cdbacebbcfbcd0bd1715780d005152110d000c0d55, 0xc2c3c4c5c69ca931154d0707006e682b1500bebf0dc041530c0a08944c4d96979851522d080006be530a55410d7e7fc7c8bfc011800236086c04080073081123, 0xb00202a4a0800be070700bfc7410b0d7ec0c87f0843451b9496979881828384074b2142850700081bbec70dc841bfc094969798a2a4a5a6a7a8999a9b0b45c1, 0x49a21615a34632202366150006160d9da15350499e11a0239f3246150006160d92aab01101180d00070616415308664518b78bb68a890b0eb46cb3140d008788, 0xe001f625b1d3e5a0e0007067ead7fae80af0e146c07004345201500160d9d8049157e7f0d0006150d9d535049164632282066451f1c585b241500060d9d5350, 0x410e0818800b7e7f0800410e08234a150b1f89628a1d0f610b000641151166b120084ab20b1f89628a1d0f610800064115ac070b1f0e8962668a1d20614a0f, 0x410f000107940b0001074408000193070006088692aaabb00711150101000d06080c0a550b0203770e6c04057508003651523b0e00060d080a5511740405790b, 0x8020366046b33306a092f637921144301000135316a04000f0b0702081823a243a314030001070b060d0c0a4c554d356602030e6c04057502000b0f950b0007, 0x1066c01000908075f070005033e09000507085e0500030b3c080004081a070004010212050003020f0b1802000402430400030b0f23040001067403000601, 0x60204011001000207035c020005033d0300090804190700020103370200070271020005010339070006027206000704011306]
private def chunks_18 : List Nat := c_18_0
private theorem chk_18 : checkSymLeaf 946323 2072224 autsM_0 autsA_1 autsB_18 specs_18 [] 8 8 255 63 86 42 ptags_18 chunks_18 = true := by decide +kernel
private theorem solve_18 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 2072224 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_18 hmM_0 hmA_1 hmB_18 chk_18
private def autsB_19 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_19 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_19 : autsB_19.all (isAutWord 7 2072224) = true := by decide
private def ptags_19 : List Nat := [0x5e2810005e6710005e4710005e2710, 0x564910005e2910005e6810005e4810, 0x568910005e691000526910005e4910, 0x5eb410005e9310005ed210005eb210, 0x568618005e6618005e4618005e2618, 0x5e6918005e4918005e2918005e2818, 0x5e9318005ed218005eb218005ed118, 0x5e2720005e6520005e4520005e2520, 0x5a492000564920005e2920005ea720, 0x5e2628005ed120005e6920005e4920, 0x5e6628005e4628005a462800564628, 0x5e4828005e2828005a282800568628, 0x5eb428005e9328005eb228005e6828, 0x5e6730005e4730005e2730005a2730, 0x5e9330005ed230005eb230005ed130, 0x5eb248005ed148005ed338005eb430, 0x8906201005ed348005e9348005ed248, 0x89462010b9062010b10620109106201, 0xac46201094462010b94620109146201, 0xb9882010a988201089882010b546201, 0xa44c2010944c2010ac4a2010a44a201, 0x9ca22010b54c2010b50c2010ac4c201, 0xb54830109c883010ace22010a4a2201, 0x9ca23010b54e30109c8e3010b9ca301, 0xb54c4010ba0c4010ace23010a4a2301, 0xba4e5010b24e50108a4e50109c90401, 0xa4a25010b5525010ac525010a452501, 0xac526010ba506010b2506010ace2501, 0x9ca26010b5526010b51260109c92601, 0x9c907010ba507010ace26010a4a2601, 0x9ca280109c928010ace270109ca2701, 0x40ace29010a4a290109ca2901, 0x14c0000013c0000012400000114, 0x19c000001840000017400000164, 0x1d4000001c4000001ac000001a4, 0x56c000005640000055400000334, 0x5ac0000059c0000059400000574, 0x774000005e4000005dc000005bc, 0x7bc000007ac0000079400000784, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0xadc00000ac400000ab400000994, 0xcdc00000cd400000bb400000aec, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xf1c00000f0400000ef400000e64, 0xf4400000f3c00000f2c]
private def c_19_0 : List Nat := [0x320077682fbf00bcbd0d5a090b7b7b00bd0d5a06050203787800bebfbe00393b75bf0074753c7500bcbd0d5a0f0e57563dbe0058590fbd00a5aaad04010777bc, 0x97a470085552290800b9707000706a297000984e999c9b9a60614b1c7b474a1dbe00980d5a4c550f14547b00bcbd0d5abe630506787c7bbf685232340032346c, 0x5370bd59ba29232a3a3b764f643c0c247223006f50151e4a2a003f4070bb2a676b35297329002a2e6e2a003f41437d3f0098535300984eb9668f9192949596b5, 0x60611c470d5a4c550f14541400afb7b80a0098ae4e9db96648b09fb1a0b2a1b3a2b4a30845495859237d7e0a0800984eb94866aeb0b1b2b3b49d9fa0a1a2a308, 0x848c858b878a880900984eaeb689080a48828384850988870800984eaeb6080a60611c4b4823145d1d47090d7d5a0b0900984eb8b7484bbf142300984eb820b7, 0x90a0b484750161568753a107613385e08006f7737100098326d52336c5110502c2b740b0020227768326d31331f6c301e650a0008984e99908f9c9b9a82834b, 0xa9a8ab1d4a09aca722a6682014004480100008475009110b0060611c0900989d4e089e4860614b1c7b474a1d080098be08bd0d5a55520f54512d0800be984e08, 0x2008d1010000b14810910484a1d0b00140b0880161d4a11156f221c2618425b7e2514007d7f401c008e8f90910a929316000baaab10148f4890ac0a1400aa10, 0x633957563d03000bbd0d5a0905067c785d2f3252050010030b0809116315aabd0d055a7c0609000b0827161d02685d220919ad46bd0e030020a5bd0d025a7903, 0x6a0c0400340303000110034750751a116281828348138428858604681718710300203650040047501203000b03a5aaad04010777010010030b08bd0d0e5a0f05, 0x5bd060005bc06000401100503064a681a1b205c217a5f3e0500010310221c427e17404a1d326a0600031027050003101d0404000310328e8f6d5290330a6951, 0x70603014d010002011a010002011b030002045d020005100302020006050e060006050d070006]
private def chunks_19 : List Nat := c_19_0
private theorem chk_19 : checkSymLeaf 480904 2072224 autsM_0 autsA_0 autsB_19 specs_19 [] 8 8 255 63 69 35 ptags_19 chunks_19 = true := by decide +kernel
private theorem solve_19 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 2072224 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_19 hmM_0 hmA_0 hmB_19 chk_19
private def autsB_20 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,1,3,2,5,4,6]]
private def specs_20 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_20 : autsB_20.all (isAutWord 7 1686432) = true := by decide
private def ptags_20 : List Nat := [0x5eb210005e2910005e2810005e2710, 0x5e2618005a931000569310005ed210, 0x5eb218005e2918005e2818005e4618, 0x5e2520005a931800569318005ed218, 0x5ed228005eb228005e2920005e2720, 0x5ed230005eb230005a932800569328, 0x5ed248005eb248005a933000569330, 0xb90620108906201005a934800569348, 0xa4a220109ca22010b9882010b946201, 0xb5623010a4a230109ca23010b562201, 0xb5625010a4a250109ca25010ba4e501, 0xa4a260109ca2601094526010ba50601, 0x9ca29010ba5070108a507010b562601, 0xc000000040b5629010a4a2901, 0x64000000540000003c00000024, 0x5740000056c0000056400000334, 0x5d4000005bc000005a400000594, 0xac400000ab400000994000005e4, 0xbc400000bb400000aec00000adc, 0xdd400000cc400000bcc]
private def c_20_0 : List Nat := [0x20142800a1c28054aca96581c01328b02806ef4f84000c08200043040a940808d2c08266040039e1818046903074a180040a941cf000e783, 0x408848c1aa040b5c20020442448068d4e9e6c580082a54015625d7b032540185ec0d15003860d503c0264e387a81c0010720010210a1c004, 0x21c7955a2a58612040040604b155a8854c1135f3f80460a9850e2452651609001264d70e654990ea3bb7820008060c0042c484201638400, 0x418244040032054180203c18020040801e540ad062a701001028f2ab548a22c9f887c0c001086ce126c04003]
private def chunks_20 : List Nat := c_20_0
private theorem chk_20 : checkSymLeaf 480904 1686432 autsM_0 autsA_0 autsB_20 specs_20 [] 7 7 127 63 34 24 ptags_20 chunks_20 = true := by decide +kernel
private theorem solve_20 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1686432 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_20 hmM_0 hmA_0 hmB_20 chk_20
private def autsB_21 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,2,1,4,3,5,6],[0,2,4,1,3,5,6],[0,3,1,4,2,5,6],[0,3,4,1,2,5,6],[0,4,2,3,1,5,6],[0,4,3,2,1,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6],[1,2,0,5,3,4,6],[1,2,5,0,3,4,6],[1,3,0,5,2,4,6],[1,3,5,0,2,4,6],[1,5,2,3,0,4,6],[1,5,3,2,0,4,6],[2,0,1,4,5,3,6],[2,0,4,1,5,3,6],[2,1,0,5,4,3,6],[2,1,5,0,4,3,6],[2,4,0,5,1,3,6],[2,4,5,0,1,3,6],[2,5,1,4,0,3,6],[2,5,4,1,0,3,6],[3,0,1,4,5,2,6],[3,0,4,1,5,2,6],[3,1,0,5,4,2,6],[3,1,5,0,4,2,6],[3,4,0,5,1,2,6],[3,4,5,0,1,2,6],[3,5,1,4,0,2,6],[3,5,4,1,0,2,6],[4,0,2,3,5,1,6],[4,0,3,2,5,1,6],[4,2,0,5,3,1,6],[4,2,5,0,3,1,6],[4,3,0,5,2,1,6],[4,3,5,0,2,1,6],[4,5,2,3,0,1,6],[4,5,3,2,0,1,6],[5,1,2,3,4,0,6],[5,1,3,2,4,0,6],[5,2,1,4,3,0,6],[5,2,4,1,3,0,6],[5,3,1,4,2,0,6],[5,3,4,1,2,0,6],[5,4,2,3,1,0,6],[5,4,3,2,1,0,6]]
private def specs_21 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18)]
private theorem hmB_21 : autsB_21.all (isAutWord 7 2065568) = true := by decide
private def ptags_21 : List Nat := [0x5ed168005e9350005eb25000526b50, 0x5eb270005ed170005e9368005eb268, 0x4c3820006a1820003a182005e9370, 0x5439a0004c39a0004c38a00054382, 0x6541a00064c1a0005d39a0005cb9a, 0x64c220005d3a200065d1a00065c9a, 0x110400065d2200065ca200065422, 0x198c000018740000177c0000176c, 0x1ed400001cb400001a940000199c, 0x298c0000297c00002754]
private def c_21_0 : List Nat := [0x124461c01c30c00c86192430036830032570c01c96c30038c208090c3430c092504101f8a00619ce04005d7810259a5, 0x10108b04004304005c0400441001071465440041465860135061c00422832c70401c53d0187]
private def chunks_21 : List Nat := c_21_0
private theorem chk_21 : checkSymLeaf 946323 2065568 autsM_0 autsA_1 autsB_21 specs_21 [] 6 6 63 63 21 7 ptags_21 chunks_21 = true := by decide +kernel
private theorem solve_21 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 2065568 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_21 hmM_0 hmA_1 hmB_21 chk_21

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
