import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 1685152) = true := by decide
private def ptags_0 : List Nat := [0x3e24b0005e14b0006e04b0007904b, 0xc00f28b1c01718b1000f18b0007c063, 0x516710004d6710005d4710004d4710, 0x5d871000518710004d8710005d6710, 0x5dc7100051c710004dc710005da710, 0x564710005e271000520710005de710, 0x568710005a671000526710005e4710, 0x4d4810005ec710005ea710005a8710, 0x4d8810005d6810004d6810005d4810, 0x4dc810005da810004da810005d8810, 0x5e481000564810005e2810005de810, 0x5a881000568810005a681000526810, 0x5d4910004d4910005ec810005ea810, 0x5d8910004d891000516910004d6910, 0x5e29100051c910004dc910004da910, 0x5a691000526910005e491000564910, 0x5ec910005ea910005a891000568910, 0x5eaa1000568a1000526a10004daa10, 0x4e0b10005dcb100051cb10004dcb10, 0x4dec10005eab1000568b1000526b10, 0x568c1000526c10005dec100051ec10, 0x5ead1000568d1000526d10005eac10, 0x526f1000568e1000526e100051ee10, 0x5eb210005690100052701000568f10, 0x4d46180049461800454618005a9310, 0x556618005166180049661800456618, 0x518618004d86180049861800458618, 0x4da6180049a6180045a61800558618, 0x4dc6180045c6180055a6180051a618, 0x460618004de6180045e6180051c618, 0x5e461800564618005e2618005a2618, 0x5a861800568618005a661800526618, 0x496818004d4818005ec618005ea618, 0x4da818004d881800498818004d6818, 0x4de8180049e818004dc8180049c818, 0x5e4818005e2818005a2818004e0818, 0x454918005ec818005a8818005a6818, 0x4d69180045691800514918004d4918, 0x518918004d89180049891800458918, 0x4da9180049a9180045a91800558918, 0x4dc9180049c9180045c9180055a918, 0x560918004609180051e9180049e918, 0x5e491800564918005e2918005a2918, 0x5a891800568918005a691800526918, 0x49aa180045aa18005ec918005ea918, 0x4dea180049ea180055aa18004daa18, 0x568a18005a6a1800526a1800564a18, 0x51cb18004dcb180049cb180045cb18, 0x526b1800564b1800460b180055cb18, 0x55ec18004dec180045ec1800568b18, 0x526c1800564c1800520c1800460c18, 0x51cd180049cd180045cd1800568c18, 0x51ee1800568d1800526d1800564d18, 0x564f1800568e1800526e1800564e18, 0x5270180056501800568f1800526f18, 0x5a9318005eb218005ed11800569018, 0x498520005565200049652000494520, 0x59a5200049a5200059852000558520, 0x5e2520005a25200055c5200049c520, 0x5a652000526520005e452000564520, 0x45672000454720005a852000568520, 0x45e7200045c7200051a72000458720, 0x5e4720005e2720005a272000460720, 0x5ea720005a8720005a672000526720, 0x514920004d49200049492000454920, 0x516920004d69200049692000456920, 0x518920004d89200049892000458920, 0x4da9200049a9200045a92000558920, 0x55c9200049c9200045c9200055a920, 0x5e492000564920005e2920005a2920, 0x5a892000568920005a692000526920, 0x49ea200059aa20004daa200049aa20, 0x5a6a20005a2a200059ea20004dea20, 0x4dcb200049cb200045cb20005a8a20, 0x45ec20005a8b20005a6b20005a2b20, 0x59ec200055ec20004dec200049ec20, 0x5a8c20005a6c20005a2c2000460c20, 0x5a2d2000560d20004dcd200045cd20, 0x5a6e20005a2e20005a8d20005a6d20, 0x5a3020005a8f20005a6f20005a8e20, 0x494628005a9320005ed120005a7020, 0x556628004966280059462800554628, 0x49a628005986280051862800498628, 0x5a26280055c6280049c6280059a628, 0x526628005e462800564628005e2628, 0x5ea628005a862800568628005a6628, 0x5968280049682800494828005ec628, 0x49e8280059c8280049a82800498828, 0x526828005e4828005e2828005a2828, 0x5ec828005ea828005a8828005a6828, 0x49ea280059aa280055aa280049aa28, 0x59cb280055cb28005a8a2800564a28, 0x564c28004a0c28005a8b2800564b28, 0x560d280049cd28005a8c2800568c28, 0x568e2800564e2800568d2800564d28, 0x5eb228005ed1280056502800564f28, 0x4d47300049473000454730005a9328, 0x556730005167300049673000456730, 0x518730004d87300049873000458730, 0x55a7300051a7300049a73000558730, 0x51c730004dc7300049c7300045c730, 0x460730004de7300045e7300055c730, 0x5e473000564730005e2730005a2730, 0x5a873000568730005a673000526730, 0x4daa300049aa30005ec730005ea730, 0x45cb30005a6a30005a2a300049ea30, 0x5a6b30005a2b300059cb30004dcb30, 0x5a6c30005a2c30004dec300049ec30, 0x5a6d30005a2d300045cd30005a8c30, 0x5a3030005a6f30005a6e30005a2e30, 0x45aa38005a9330005eb230005ed130, 0x49ea38005daa38004daa380049aa38, 0x45cb38005eaa38005e4a38005e2a38, 0x5e4b38005e2b380051cb380049cb38, 0x5dec38004dec380049ec38005eab38, 0x5e4c38005e2c3800520c3800460c38, 0x5e4d38005e2d380049cd38005eac38, 0x5eae38005e4e38005e2e38005ead38, 0x5a9338005eb238005ed138005e4f38, 0x5e4a40005daa400059aa40004daa40, 0x5a6b40005e4b40005eca40005a6a40, 0x5a6c40005e4c400049ec40005ecb40, 0x5e4d400059cd40004dcd40005ecc40, 0x5a6e40005e4e40005ecd40005a6d40, 0x5e5040005ecf40005a6f40005ece40, 0x5a9340005eb240005ed140005ed040, 0x5daa480055aa48004daa480045aa48, 0x5e2a48005dea48004dea480049ea48, 0x55cb480049cb480045cb48005e4a48, 0x5eab48005e4b48005e2b4800460b48, 0x5e4c48005e2c48004dec480049ec48, 0x5e4d48005e2d48004dcd48005eac48, 0x5e5048005eae48005e4e48005e2e48, 0x5a2d50005a9348005eb248005ed148, 0x526d50005e4d5000564d50005e2d50, 0x5ead50005a8d5000568d50005a6d50, 0x564f50005e2f50005a2f50005ecd50, 0x568f50005a6f5000526f50005e4f50, 0x5ed150005ecf50005eaf50005a8f50, 0x5e2e58005a2e58005a9350005eb250, 0x5a6e5800526e58005e4e5800564e58, 0x5ece58005eae58005a8e5800568e58, 0x5e505800565058005e3058005a3058, 0x5a905800569058005a705800527058, 0x5eb258005ed158005ed058005eb058, 0x564f60005e2f60005a2f60005a9358, 0x568f60005a6f6000526f60005e4f60, 0x5a3060005ecf60005eaf60005a8f60, 0x527060005e506000565060005e3060, 0x5eb060005a906000569060005a7060, 0x5a9360005eb260005ed160005ed060, 0x5e4e6800564e68005e2e68005a2e68, 0x5a8e6800568e68005a6e6800526e68, 0x5e3068005a3068005ece68005eae68, 0x5a706800527068005e506800565068, 0x5ed068005eb068005a906800569068, 0x5a2f70005a9368005eb268005ed168, 0x526f70005e4f7000564f70005e2f70, 0x5eaf70005a8f7000568f70005a6f70, 0x5a9370005eb270005ed170005ecf70, 0x5ed180005a9378005eb278005ed178, 0x990620108906201005a9380005eb280, 0x89462010b9062010b1062010a106201, 0x94462010b9462010b14620109946201, 0xb4862010ac462010a44620109c46201, 0x91882010b5462010bd062010bcc6201, 0xb9882010b1882010a9882010a188201, 0xb5482010bd082010bcc82010b488201, 0xac4a2010a44a20109c4a2010944a201, 0xb54a2010bd0a2010bcca2010b48a201, 0xac4c2010a44c20109c4c2010944c201, 0x9ca22010b54c2010bccc2010b48c201, 0xbcc83010b4883010ace22010a4a2201, 0xb1ca3010a1ca3010b5483010bd08301, 0xbd0a3010bcca3010b48a3010b9ca301, 0xa44e30109c4e3010944e3010b54a301, 0xbd0e3010bcce3010b48e3010ac4e301, 0xace23010a4a230109ca23010b54e301, 0xaa0c4010a20c40109a0c4010920c401, 0xbccc4010b48c4010ba0c4010b20c401, 0xbcd04010b4904010b54c4010bd0c401, 0xa24e50109a4e5010b5504010bd10401, 0xbcce5010b48e5010ba4e5010b24e501, 0xbcd25010ac525010a4525010bd0e501, 0xa4a250109ca25010b5525010bd12501, 0xaa506010a25060108a506010ace2501, 0xa4906010ac506010ba506010b250601, 0x94526010b5506010bd106010bcd0601, 0xb4926010ac526010a45260109c52601, 0x9ca26010b5526010bd126010bcd2601, 0x925070108a507010ace26010a4a2601, 0xb2507010aa507010a25070109a50701, 0xb4907010ac507010a4507010ba50701, 0xb5507010bd107010bcd07010acd0701, 0xb5527010bd127010bcd27010b492701, 0x94528010ace27010a4a270109ca2701, 0xb4928010ac528010a45280109c52801, 0x9ca28010b5528010bd128010acd2801, 0xa4a290109ca29010ace28010a4a2801, 0x72883110628831105a883110ace2901, 0x6b0831107ac831106ac8311062c8311, 0x728a3110628a31105a8a31107308311, 0x730a31106b0a31106aca311062ca311, 0x73143110b2d4311062d4311083ca311, 0x6b163110b4143110b3943110b314311, 0xb3583110b3d63110b3563110b316311, 0xb41e3110b41c3110b3da3110b398311, 0x6acc411062cc4110628c41105a8c411, 0x8b9851108b5851108b1451109316411, 0x935661106b166110b314611092d4611, 0xbad4419062d44190b3586110b3d6611, 0xbc144190bb944190bb1441907314419, 0xbbd64190bb564190bb1641906b16419, 0xbc1c4190bbda4190bb984190bb58419, 0x62ce5190728e5190628e51905a8e519, 0x62d45190730e51906b0e51906ace519, 0xbb945190bb14519073145190bad4519, 0xbb565190bb1651906b165190bc14519, 0xbbda5190bb985190bb585190bbd6519, 0xb2d4719062d47190bc1e5190bc1c519, 0xb3167190b4147190b3947190b314719, 0xb3987190b3587190b3d67190b356719, 0x629062105a906210b41c7190b3da719, 0x62d462107ad062106ad0621062d0621, 0xbb166210bb946210bb146210bad4621, 0xbb986210bb586210bbd66210bb56621, 0xa2d4821062d48210bc1c6210bbda621, 0xa3948210ab148210a3148210aad4821, 0xa3d68210a3568210a3168210a414821, 0xa3da8210ab988210a3988210a358821, 0x9b5672909b92729062d272905a92729, 0xbad4929062d492909b9872909b58729, 0xbb1692906b169290bb9492907314929, 0x5a928310bbd69290a3d69290bb56929, 0x62d2831082928310729283106292831, 0xaad48310a2d483107b5283107ad2831, 0xa3948310ab148310a31483107314831, 0xa3568310ab168310a31683106b16831, 0xab988310a3988310ab588310a358831, 0x73149310b2d4931062d49310a3da831, 0xbb569310b31693106b169310b394931, 0x629283905a928390b3989310b358931, 0xa314839073148390aad4839062d4839, 0xab568390ab168390a3948390ab14839, 0xab988390ab588390a3588390abd6839, 0xb314939073149390b2d4939062d4939, 0xb3569390b3169390b4149390b394939, 0xb3da9390b3989390b3589390b3d6939, 0xa3149410aad49410a2d4941062d4941, 0xac149410ab949410a3949410ab14941, 0xab569410a3569410ab169410a316941, 0xa3989410ab589410a3589410a3d6941, 0x5108200041082000390820ab98941, 0x43882000690820006108200059082, 0x540820004c0820005b88200053882, 0x3a102000658820006d08200064082, 0x5a102000521020004a10200042102, 0x5b902000539020006a10200062102, 0x5c90200064102000541020004c102, 0x3b202000659020006d1020006c902, 0x5b202000532020004b20200043202, 0x53a0200043a020006b20200063202, 0x64202000542020004c2020005ba02, 0x65a020006d2020006ca020005ca02, 0x4c3020005bb0200053b0200043b02, 0x6d3020006cb020006430200054302, 0x3990a000543820004c38200065b02, 0x5990a0005190a0004990a0004190a, 0x4c10a0005390a0006990a0006190a, 0x6c90a0005c90a0006410a0005410a, 0x4298a0003a98a0006590a0006d10a, 0x6298a0005a98a0005298a0004a98a, 0x5398a0004b98a0004398a0006a98a, 0x6418a0005418a0004c18a0005b98a, 0x6598a0006d18a0006c98a0005c98a, 0x4c28a0005ba8a00053a8a00043a8a, 0x6ca8a0005ca8a0006428a0005428a, 0x5438a0004c38a00065a8a0006d28a, 0x539920004b992000439920005cb8a, 0x64192000541920004c1920005b992, 0x659920006d1920006c9920005c992, 0x4c2120005ba1200053a1200043a12, 0x6ca120005ca120006421200054212, 0x543920004c39200065a120006d212, 0x5ba9a00053a9a0004ba9a0005cb92, 0x5ca9a0006429a0005429a0004c29a, 0x4c39a00065a9a0006d29a0006ca9a, 0x4bb2200043b220005cb9a0005439a, 0x64322000543220005bb2200053b22, 0x65b220006d3220006cb220005cb22, 0x43b2a0005cba2000543a20004c3a2, 0x6432a0005bb2a00053b2a0004bb2a, 0x4c3aa00065b2a0006d32a0006cb2a, 0x543b20004c3b20005cbaa000543aa, 0x240000000c000000040005cbb2, 0x64000000540000003c00000034, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1b4000001a40000019c00000194, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x7940000078400000774000005fc, 0x7d4000007cc000007bc000007ac, 0x7f4000007ec000007e4000007dc, 0x89c000008940000081c0000080c, 0x8bc000008b4000008ac000008a4, 0x8f4000008ec000008dc000008c4, 0x994000009140000090c00000904, 0xabc00000ab4000009ac000009a4, 0xb0400000af400000adc00000acc, 0xbd400000bcc00000bc400000bb4, 0xcd400000c1400000c0400000bec, 0xcf400000cec00000ce400000cdc, 0xd2c00000d1400000d0c00000cfc, 0xd8400000d7c00000d6400000d44, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xef400000e7c00000e7400000e64, 0xf1c00000f0c00000f0400000efc, 0xf4400000f3c00000f3400000f2c, 0xf9c00000f8400000f6400000f4c, 0x100400000ffc00000ff400000fa4, 0x10240000101c000010140000100c, 0x10440000103c000010340000102c, 0x10640000105c000010540000104c, 0x10840000107c000010740000106c, 0x10ac000010a4000010940000108c, 0x10d4000010c4000010bc000010b4, 0x110c00001104000010e4000010dc, 0x112c000011240000111c00001114, 0x114c000011440000113c00001134, 0x116c000011640000115c00001154, 0x119400001184]
private def c_0_0 : List Nat := [0x50e00166a9b0612bc00155372be17d1ba9420000baaa5540015803c0c0ac800017564ac0000175600f0004a195f2c25f4d89c33d41e0170554ec0b800516a703d53b0003b07dada0540000b82a60205c001161540f14583c, 0x9db3b27600050f2969f00050f4f69e8002a03ad4dd3d000a1d4528e1d74f000017518a3000287965384000179633600049a97d2f8004b0564a894f0f097c0000baa254400143942960001438eb9340000ba8750e0024d287, 0xa8b518002871d95140053c5361fa7700050e3ae768eb000a1c7d1155b33b4004a69dd4fa76d3fa8550e755449d40000bce8a880005487911cba6a1800a81506a100002f28ea080002f28aa000050f2929f80050f3b276800, 0x2ea494d000550a3957a9a3721e43f1bba80a4d635411bf4fe9f4a6332b650ad475d4bd96891b1603c5742bc2ce46c0028705551c00017526a4c005460f34ed4dcb0a8c002a0541a7f4fa530eb9dca6d642c637237d4e28f, 0x522bd9542a01be2014d2b51e2b856c180034b6d618192360000ba915220029ed3ca8c1808daa85606e43c87e37750149ac6a8237c3dd3fa7d29875999540b650ad475d4bd968ab4058464580f15d8a695b82d034bf48d800, 0x126c35873043b87700053c5b646c75a9ba81504305465261ed7c2f9377520000175595180029c51620aa080022d51ea000050e4588b00058cb1c702db0014f29ecea1d6a6cdc8792366656ca15a8ebd54e0ae42e181642c6, 0x582b217c018524c380e0ff00005d492ab0faa4800546550a4c3d8df5f0be4dd9560fea6d5bab5a923fd6c8ff000a1c8ad490015229e2db2372c2a291653677147860a8ca4c3daf85f26ecee0005b637c412c1526ba80c090, 0x2ac3c568d4d000a1c7d0fa00005d5254c00005e65d4b00005e5a54a000a1e59d4800046e4e8ff3b8b048d80050f2716080050f26cee0002374f16dd483b83fe4d29ba82182a32930f6be17c9bb1fe0007f860538a2c6f87c, 0x584060ce30c5f20f4ddaf42b00017d2c26121f01eaf95ee6ed61000102685629a1000a32a5ccc9b1386a354ca9aa294bd491f4c00fb2ce374204ac2f90fe5595e1580015326c4e15182a46f08e6007687d2b9540600ac2e4, 0x9b13854654b998562582c222ca6d450a91bc239802c3554be97c1ba5eb534401a0588560002ab5ec0fea680002eaad5580033c1f961ac3000a1c7dac200046d4654b999362709580c0a71458aa1bc23d80a8a3b5524d0afa, 0x97953e585491f54ed80060a98b24dcace3ec0b18c3193f046c001800c0abca92f407d5416d2c90332f56480007c0b1753013355400029b5141e6a780050f2e2a700002ea1e58ac39672e65a4b896d2ec004bb542b0c0011b, 0x9713ee7d4b80014067c4f997000143aac5580024dc9c9eb27665cb199b2ce68cb49a52de69cb89ad2ea6bac35480f579adf2a4ab00049d548ab0a92a400005e7b2c900005e8015800046d464d89c3522a51589772daa74b9, 0x3407182b0500136270a8c2372f65a4b5000b24ac28ca112d25a00050f2d25a000a0340a7bd049672d0004b3a0b41e598009eb2d6834b49632ce59800a973308d958592ab25c4fd9792f4000179f92f0002879712e000501, 0x5460000bab1562002582b0078ac94f4be5703e87f30f61a0626b0005f0be8dd4d30012694ccbe0c32d565aad374abc17ae85de104b33059a20014cacb30328657c9a97c1865aaad374abd8282f082ba2658005ceb601682f, 0x57ea454428d3b83c160ab893a3ea6c4e151000030cf85703e80dcd957f368ee49d582afc000179b3364004b0563269518f253f3da7b966064b567c0009b12d270d491f4c027b80056418030d46a98aad519569ec0000baa3, 0x9593ce56cf495d540150ac516a3c7602a0000a945a9c1206698082a000baa5a5475380b15f9589b540566cf91f53e8002ea3ed51cb129c5b40b00cb049f20003ccd99b4000cc950571364001f651aafc003186327e146800, 0x62000143ae959a4548a80050f26e4e0eb93d36a4fa9b59b280fb08e2c20b95c1da036c19880005d45625a5475380b27d542a7f4fa53ca99560a9880ec000a1c1502a0013d6745019d728a51cec9493be52cf094f3c654cf2, 0x9b6bee6e4dd95728a51cde94937e52ce0620bec004a8954c40002ea1d846d884bb936a72582c25b458c772bf5a63b0004bb23618016032a98454c01995b4c100cc9b000baaa029c5640c98806122aa68cccd9600200582f6, 0x2363b1752b20c00c830d4622aaacddaf85ea1018001b61ec34cd99b000ba8764e15f739e534d82374f9884eaa7f26ea14e49387d8b108f22ab694795003eae07600002f38a4e00050f3964d80050f3998800002ea1e594b1, 0x80c00ed1a05b4c2cb1119998a254987f0800008d8eca96ba8cda9ca8ab6947c9e2007d946ccc3ee24181abe3b6400004b022a678803083eeb4d820fc200002581003b6b59821f72000000d99e5546780030f61a76e4f000, 0x3ec23c8acf65383ed71ae430240030ab05546ed7b041084b898b96751e100002ab52c6ec402fa2ac1fd5e900000a1c7d8fb0003eca12da6027d8b18ee5a63ec0011b1d952d75100a80a7159060064186a31155566ed7aad0, 0x31276a31ba284a68ee2c103000155af80fa5080029c59c1001902c0880f98a0ec000ba8760402b0b257d9425cc7696d1625192e1564bc9fa100002fb592561734f95192e1564bc9fa508000eca96ba88d840519362664e1, 0x5e6c32a4aa40003e984cfea932f0ac2c9970a900029c5161f1508002cf519441dc583275481425100000baa4520000cda930f6a200001752066c0001755259c000175425080028896018558cf81d8ae07d01b9c2c3d86cd8, 0x100b394251877160a905f6b987daea11e7d81e2b10c2b7d728415e4b79549815eab41470ef56a20166ae9234b4c002f25bc551548009613580c53c51936270cbd52859d50a882843e83e153374ae40f19c58b3fd520ab, 0x9987dd4619b5d6c6a9e07b122b216f00008059ea583c562185752fb5cc7d9484cfa8e58a9e4cd538b696d9da5a75194987b5200001881e610b4c002ea5cc7d97d8402cea30a11dc1f6b054e290062b4cc02da3b407984290, 0x2c40016d040510a40b3ab15d44557119b5f0b203d8df5f4a3cdd8315ecba02099b0001001e2b10c2a329e29022a3803f2f5a9a2b9801da340b017c000a967726608f582a3e4ead39b076a70ae200059ea583c562184fb28d, 0x800f1588615d552d482885bc454cd962519360a14cc9c23ecc0163538b94189172aa6057aad0a9a0fc7828a152c016c1a022e0001e2b10c2a3a768a953ab598bb1422e45c0003c562184b15452fea71528312c6c698c82d, 0x520a9030d3c9dc2095d99b000ac9532a4000a8972ae30c23b65aa9d52000265c9a518b95719809a26e6698180fc3795d99b00135a58018a78a326c4e11f52f54a1422cea2150aa459c45d6f031086c01745492a4b7c0c000, 0x5e46d742f2082ba80019b532b2e57adf5f26eaa302f5debac4908e56ab1c3e2e2000a41532fb1f4b596cadf000668a8ada5722c96b0005213b6752a60013625a4e19daa400029959732ccdcaf2b26e57ccd337551817acc, 0xa6575061564a2d65ab005e0c0cdaf9374a85662e85df5040c2b3570ae97a8ed344af56d0b1336000a9959574bd40019b532b2d472e2373504412f95d4ad55c9ba12468aa302f03cc2175000336a6565af937454ea32a5, 0x3eeba80002e3ecc19750009aca65710619f0ae1480fa03e546532b9a7c1ea9fd425c4000dca8ea783c9464d896ab903d4e155a54d5c99a5c40025853b51950a4d53f5714f87d4a653200165a995d4184cd9b995eb8a6b19b, 0x518545522a71dec20001b95c4b354d82e5f006d5c303610001819f657e7dd8d303000be8cd2d41fac1cb32a35ba545818009c2bee73ca69b0c429f1619374fe4e5429c8be8001b959aa6d7519a93cbe00002e5d4c1946b1a, 0x54224573aec23210415b155d8000dca9b5be3ca9ea8c9b12d5720de9c2ab4a999a572c3c001b9336b894db0895e18573ab0078ac94f0420834ed7ba8ca846e8a8d3f5d8a929f02b1df2997f99a038b7586800610ac94f53b, 0x5d80024dab293f4eca8a8c9360015929e548a9c77c9f0006e566af805cc6581ad99360017c01b6320018aa8c5acc54002d65f73a96b00011d512748a962a0016fcf8620001760615d80015803c564a7a9d9435b6a4566caf, 0x5b2564002bb1dec155e0b05ea000ac95354a564002ec5f26eaa32ab3361855929e516a8586add95ebd5738425ba00257af75ce1057a8000c2bd5524a11deae00e9a25bab74000de5b6c340019b372c3587aec620b358ac9b, 0x5ad2d0cd800336bb17c9ba2b250cd12dd2395257915900151955ae95ee10573af23f00c08dad45bcb740019b2b250d760189a62083f2b4344001762f937551a69aab336b754529ba822083f2b20c0ad0acab9576bd4d14a1, 0x336002a4afb238c70cd8185cc688b3aac5b6b75498df156ad18e8ae2380016d86007aa2d8e8df15cb216e800374688d1000638061735465e60f50b03c5626898b1f65de0c545aa161a6880002f05abbd6a1f6344002a4ae2, 0x344a3575ccc3eeb6d6a07c122ad0d100011c7d96dad40f82455a1a2000566a491c3360616b1ba345519798b0082a248e000a92bec0c2e62cebc15603d5b6b75498df0fead56b000a8cbcc1e83d0015257d8fa9692696b2b8, 0x5ba1e94653c05c0c96a2ca000564d11535c53596e87a0f8a31632c7a781f4172ca344000acab456a1f5651f805cb569e4b551ca257d2b9334b74002bf2d058d52a89000b7e4d2fa5192d25d99a1bc54d5c9530006eaa5818, 0x5c459c8dcd711ca326aaec3ecb504882e5224700028ca9733a6a4d05d8bb0000179a4bb00008e998238000185f6b987d08e5b2a324d2e2000471749a2594b7d6ec9a97c1865aaad59400158c9a9f12d08dadd000b8a6b299, 0xa84a4563d3f0fb4fa69ca694e544cd4a9548b68b2aba3448554f08156caf476881000b3449abf120ae959af75a42c476abd53c00256cac3440008e29b59a688172b253c470002d43ecafcfbb1a3440008e2e9344b2aa5818, 0x12714682b5ccbae71aec374a326acd7548000fc2d505caca9da8ca84688a8d3f610a929f16594cae0cd01d60ea780009105ca44d1000536b34172b2516564fb49c10338e9d881000b3449abf120acd4d82e0792b8fb28c, 0x154464002d860e104211a15ee6840001d3b4c1d4f00059aa6c8e1593f00b95803c564a2c40ad553d34d522b63b837960c9d9b0a8a709651deae15181d3b4c1c4080005ca30d12912c2a483eab858e0746fab756caf478ab6, 0x53c1096c9a1000ac54d292590b183f8dfa8ca2c3011900134d4d9593b8b064e9190c2ac551cf62a8a7d728f12acb48788003b8b064ecd89c2b36a588e9a62054d91c2b2ac1592a2516551518305aaa78d08fd5fa4658b2a9, 0x5b4c187e892610a7c300445261fc58af70c00016ab071fa3f400061060ac96ad3b51950a9fd3e94c66983b061fa6840008159aa6c8e1599a63c5461190c20c15803c522b555207d2c26847e81d5faae16c8ae1e2001602fe, 0x1e200158a9f058204002cd102180fb2bf3eec6830000102b354d91c1e26843053b0f4ac97c319162c0c7ead50c00017d166334a8d5c9511fa0015c2d962a2c40011c536b34408f1342ac4aca8ca84a68a8d3fa7d298cd2b9, 0x306eaa32ef062a2d50b0d1020008e0602867d95fc9c3eec6840951030b79734e3236688408002a2a2d4c8932a2000fb2bf3eec68fc2b20640b078a895726687e9510012798101a1fa000fb54457e24049d3c528a308dce9, 0x7c07d808ff000ab65ac9aa78b7c7f80007a47030143102b54acd4b9a6060470925184656dab50601f0b3ad61feb8849000238180a18815aa5648aae923466d6b31b3755197783d05eac41e800238180a1959102ba4cdad6, 0x102b541e9f81243fca9a9903f2687f28c0f407c0049a9b13865a4bb9603f95c99a59c7d95fb1a3ee3f80049a9605a0c02d45ca3c07f0009aca395c0fe03eba80f8000c0248cd83d23850c40ad55e83fc182b15baa7d882b8, 0x15cad00e0000c0a215881f538b3818917086bfc0e01e07ac5d0aab20c26ed682f1234a28400b25882040003d03e45d6729c1d80b01f11b628c6d8e2170c00000face538afd6f02c07a000ac81f3726ee6981f00047030143, 0x102000ee2c10c00000e4b0a96a326c0de99938447ac2602458189585933f65c4bc07a0008b2fb2b00f88c2b3158a3ea2a8c9694055603100007d6729c22e0f4302b151010c18b175fe8540e31d42ebc97f08195e0608d0b2, 0x11eb997831b638b1d0b8410f837d7989205ebb8fb0906280bc0003005ec5c17800376249669611240015c2bd03a5595b89200045818b1b6382b44780007b2743001ca8abec8b0405b527840af90fa675600810006703e2be, 0xf92c1614af60cbb98399d0fc0002054703e0f4002b2078a325a53b0f4458200300000f15501c9600f64e8605233b949081a8f50017ae61641f966caf1265854f2d905e0001e03d93a18155291524072584ee56151ea0031, 0x94d29e5483d0fd35a6cacd0f8a72a003111f2ad8e29a51a10415b130600001e81fa800c447b1b638b1d0b87c5e81f0002911c0a698682f06150a9fd3e94cac8590ac0fcab84107c5e81f80030d1582c83f2e95e824c48aa1, 0x56c517e2bf338c041e8009b1385461585932f25c031000ac817a8b51f5166c4e15192c01e11606256164cfd9712f0180005640f017830a761e86f4b00802a818958592bee7ecb89780bc0002f060ac81e2b0a84a469fd3e, 0x840015902f516a3ea2cd89c2b0818301078102584fd0620f4dccbb59a58d5f83d000ac817a8b51f5141e4fd06336270ac2060c04204b5544a315854b5553307d9f65c8454aa181200be55c03d03ac2c1e80037410820ae8, 0x51f5166c4e15180f01e8302b12d280aac0600015902f516a3ea2cd89c2b08183010792d55128c52a10aa5ccc1f67d9721153024015c01d33cb1185b0a15a0c0002b205ea2d47d459b138561301078102581b9976b34b1abf, 0x46d4e83000007670cd85f607c0e4eaa78184762b105e0001e2b205ea2d47a95a8aa326c4b59c2b08180e0588a580e83d22c2a421300a962380e8005640bd45a8fa8b36270a8c0785625a031a033f55603d000ac817a8b, 0x5e0002130e5f60bc8b03d56210270cd8a8ab6a4f2ab9a66742100003abec179169c3362a2ada93c0f55891b036102580191f867147aa759e6e4412ab57055c2100003abec179169c3362a2ada93d2c03081a060c387e03d, 0x1620f48b1589685868082aa074342107a0f942c3f08107a00143d0a102002845090fc00143cb30f80000bd0c0f400143d0408400180ada2d00f40001d9c2bec17cd896045aa2ada93c0f55891b08006c214ea372ae166afa, 0x5d43b00d9169695155c82a2c2b655c0b203600017cb42b0ac680a8d634c441529a056c71498ad1beb181500007a1025a4b522c3b02100005e7696129c59c064210190000b1822bf0840000e82f03e668dccb059aa6d7c01b, 0x584768fb2bf3eec68fc28e5b22455a2bb0102c15aabc1de020002b93b4b6552a8e584c4973ced1528554ea9b518b844000856a020002870100200003c5621869e96254a0a8150003005fd5402a0000755883d080b354d82e, 0x882ad8db1c42e1100031d62685c571f75c2c495db182c8110002ad55e5481f00042a0ad8db1d42c0ac0001f5381100e2159694f05953d5f6b390b8ae638ad01f11a054a940429b53aae4ccad3550a807682b0003c544ab9, 0xa8aae41800003807d4e2b259c0ac202b10c2112a4830536a2aa7a8ca7a0aa752a5010b68ccad3550a807682b00007d4e2b205610158861038b397dcb4a7b4f0152a5010b68ed2d35500f83cd425b6a4e9f8dfa7d29e54cab, 0xbc0c81c5852c158916037276a2860572a68188e011e0f4002c858c37c1880005e065732b15180c5564fd0360015883d03206c0c80005e06e580fa5ba0ad6c81b000ac42103d08006c1801b0000bccccd92a0b64158b2, 0x519514bf81c0566656c83d0000bc0d83d0c153c0e4bd93a5094e8ee08800017cb01f407c15ace600b64b403d0000640e861036000178190380f6a38420360640001d51952c0e4cc22c3ec8bae3284b926991b2a818555842, 0x360f42207c960b09452da5722b18687c00007c0e2ce9681e43d2bf0f80001781b03e0714e2cea7a1e4160080f40000d83da781e56d2b90602c9748790000bced2c26000ac3c80003a0658db1c07e1100001b05e0f54d844, 0x1e22c40008115c78c580001542055f8ae0002a4473001540004982f1f42a40008e11e2484980005e06d4dd4f332a316cd3d1240003f01c11e0003f02b11c0003f08059c2040007e03e2000002f0f80f5611165b41f80002f, 0x50f3048b8000360be4e5449c73a6a78eb973362a754896d528758001fe4017291500024c1787c1d6400000fc1de2a8b28ff0002c45509311e3bc7f0fc00024c3e02f9da3bc0007e100a70770001620f55c8df0002a80d881, 0x1d645c8c80002f30c8e0002353126291a0000bc0e4c6a801088d00005f31c75cc822f3248c4ca9b12d2a44baa9553a5b91900005e6111800006c17917230466a7cb01f407c15ace6007d88b80002f2fc8c80050f3008c000, 0x7e4580001b07a0bc8e0eb22e4625a8fb5292d06f01c572b087580003a10a5da8ca863ed588615152c27b81f3ecb387d8002363ec8b01f1d83ec000fb08007c7d800036a316dd3c2380008c9181d645c8d0002324694611c, 0x5f2c07d02b5b22c80002f07a4647581c0c0b08482b90c00001781b07a0640ed3c039276582c2a8e1814dab960c208188b205a245802ee60e680300000360bc1e81903a46475d3d9340714dac2a8f5015cadc158c70aaaf1, 0x5860c4001190600c40f81c59c1e55f8300000bc1e9191d6b0aa3d405722b0220310000bc1e81b0320748d119a783ac1801a0f52c16129b572208188909dcc1d7682d0600000d82f232458300b253624815ac2a8e0c018000, 0x5a0b40007a15206c6f8ac16400145018532a5d6281e158000570813ee2400007a0360c54a0820001103c8e00f40005883d1263bc300790012c15aabc1e4180000ff1620f55d8440001f00d91b062000800300620c000017, 0xf21786e11a2360001e2b10c28b8230ba6664680001d0321e83c8448731b08c11900014d2e0612301188c00045c2e86633123000244c8b46245c001150600f458a2d2dad848b0005620f17003f5ecb84ab8eb0003f00e819, 0x50e4b03c0001261f84002d1fe0640e8310f41e4478fc0881f0a80ba08cb9c1fad75a250d68326016131ac91a3081e0468a7756130002872764ec001005185400024448a46611a5847721a4c23e2364700001d0320c42207a, 0x15c2083c88f2a089a9652e46845d17d0e7e49f89d8ba4885c4619163c82ad7407f5a250d682ff03c0f8d60eb5ce5494c49147d0a51dc164027808dc874f72402616c1c2da46d08b14c3524b0c60ecd35d687820cdfc26000, 0x2e29105d3f680b4b29723448a45a0791745e9fa873f22324702645589c91c2600044c9129652e4689148ba7e2328be873f24a21320b22548f2502600005a3fc778df1dc06c188900fc200550fc22a110498810600f4588b2, 0x1de2a85708112101455aff03c0f875a7e3e245d4048a46284845a5b3ce831f888b00091202c324cc1da07c640f022c003f78648803c0001040c01e8b122a2c8ba0cb0ec1d8002441865c5b38760001103c83022a208590c3, 0x3b88a8300360c46f95005e2c45487a11e24c4007e7ed0140f03e36a4ed17d0e7e4944e7c16386dc4648736e66e046b8a0e60014394011a000cc08d714d6039873000a1c7c88d000208590df1dc4541801b0620f4400ff, 0x230234000ee0360f4400ff1de2c81883022a2b8408fc1540bc410901be2a43d07e162542028ab5d05494c0ed5fe0781f0eb4b679d0640f0e645cf82809148c633bf14a273c5191382ce5ce188d6e2d6064873000a1c9888d, 0x8fc32400515a303500050e84713a47a28192002873f88428ec6300090322918c8247709a4ba8614c0002207909902d220ba7ed0143988d146000220790f40640e88d8d84648c2368da2340001d0321e83c844468a021c46d, 0x8a24700050ea1e46400287252418000a345e3e4004588ae914518007ed0142640b11628c6d04c0003691b28022e8bc630c91b40012208d14c8be870c68423264ca5390e9008d8da00143a11c10a2144c64d1a1a91110e21e, 0x15c28d218f9156bfc0f03e1d70408cd12a2945a8cd1a2388d094a1c8e689914496238000fbc468949c8f62107de4a4000f982046451d12a2945a8cd1a9132024591c46d2052011b2380008e4968e88990f43e23800114276, 0x1642406f8ee22a0c00d83107a2007f8ef1022ba0b3f609828e02a4311a96cf38ab5fe0781f0eb41903c8e239468a0094c8743898a3222088312d24a2a47f14249a79258000410b212037c7711506006c1883d1003fc77881, 0x360c4400ff1de2b84083022a2c84103d162131f9bf614690e028f9156bfc0f03e1d62352d9e741903c8e23984c94e0b12c91322e4317b1aa46c98c8746c5013dc932fc36db691c0011462aa49280001152289244c400082, 0x8709993011888d0e63321c18a54e3ea0f3a6f784d10a6a44700001f31273c7ab842a6001438f51ea000410b21be3b88a8300360c41e8801fe3bc570811202ad7f81e07c3ad2d9e7418fc4a880091322d3f92c0002406f8ee, 0x45af9caa800a610d2989540000f4400ff1de2407711506006c188931542040e8190f41105907911e1f06f82f1522384107e162fd8260a320c2ad7f81e07c6ad21c051f23ad74152530fcc8e1f12588d14048a4fe848a8c32, 0x894b051a431f22ad7f81e07c3acf892c468a00aa48a2309fd094662aafdca8c2d4c0560acc5092a898b08008830c9239590009dd304412b0000410b21be3b88a8300360c41e8801fe3bc570811202ad7f81e07c3ad009e0, 0x9800237c714b65fc004102cc46689514a2d464b3800a354728f966000fd851a4380a3e516c0f4b70b50dc4144a938b1159447000b200092b25913162000208590901be3b88a8300360c41e8801fe3bc5508103a0643d079, 0x46c31601c1f914584f8a7f4242e4a8b4c85a4753035370b128381800010151b413480470b080081f0a52b11c0000740c87a0f2111fb40509828c7ca43239480b088d2c9058b3a512ff0008c119a251c28a25b8bb17207a1e, 0x4028b4e0c0f4b674616bd843682e2097f8e0895272232c31464b24a3000001e8ff1de23c480df1dc4541801b06224c3c8aa1022c8410b11001f8223f614641855aff03c0f8d5a4380a3e57407f5a250d680eb2a4a61ff245, 0x23344a8a1807ef0c916a1b81f0b63e47d1963482b273330ce11a2802a900c2998000096cba18133000245c892f63553fb6b302000410b21203b88a8300360c41e8801fe3bc178df11c2a43e3f614690c55aff03c0f875980, 0x602c48a8b27ed014518f948660200418332a01ff19a7e922d16a644c703c6699885a86e194412b28952749592d1ed4198000111e25a1b3340007ca36830664000790882081e8301624545907a0360640ebf614690e028f9, 0x35690e05ae80feb44a1ad011645d1a1b63e0a0201c1b83e299189c10c81cc3b4388ce330a9b710e60004987e1003f02202d5a250d680830c8ed032000098fda02d2c3014b91a24522e66d17980001439fc99b0001e44103d, 0x45e4192187f5ce0fd6b81a2a4a61fbc3838214c663526e2cc472153040d9de717002422c4580002ed1045800100208590901dc4541801b06224c7e0aa0f21101788f0fc37c5487a80afd82618085743917906156bfc0f03e, 0x8c829a0b27f424544ce0001261f0470a905e23c3f0df4b7015fb50e45e41921a00382881ec4412a692633c3c4be298001150622c87f8931540643c8441521e80d83005e23c3f0df1f80f45882d1de074804053e100dfb50e, 0x80afda8722f23344a8a10635690d2da0c14cf622e95314c0001e8ff1de1e44987e10023c410b212037c7711506006c188fc154204570ab5fe0781f3f6a1c6ad21c055d01fd689435a03acdb1f00c822d2d9e741894c94a62, 0x602ad74152531015fb04c3010ae05d0e486419178737f89151b0c580706e09961481098ce12c83e29a360cc6a46047204c00024c3e0821642407711506006c1883d1003fc7788e1520bc4787e1be70455aff03c0f875a00, 0x4370f112a488a90fd139d56ee348390888faf49079e67bc825f03ae32e65c00446a6868000239481088cf0001469169719d0014ae96d2e7f66700022c0e70ad171800014ae15073000240188930f21103f08207a2c48a8b2, 0x25ad51c30770ee000c019c4370ca20c4a44a93915a1d9211ed349a1000670c052ca5c8b5fa99785a86e1944144a93915c3f92124d3499700060116bf56007e03eae715ec30edb091226729652e2a94c29925b1966821921d, 0x600b640face2d0a70190f15727d95f9f76345955d8911580b14a49a5ca7e0301420392d16ea453386029619d20c90e972360fab9c1f8af5c0b5d862e80340783d83e5306aca999718a8d6374883430b61e25b196895a9454, 0x3c14b0ce9064874b91b0c546b1ba4412d85a86e194418948952722b43b2423da6932e0000fa9c59cafc160323ec7dd8d1681e25955d891528914ce52c33a90cba25b196d49b38f52b8d69b794430edec9680003a3ea5802b, 0x45afd4e11a285b1a90da5f8830fd271b800076cfba5b3ce741e69a20006007d4b0056c016c81f59c5a14e0321e2ae4fb2bf3eec68b2abb1222b0162940c07e0a1acb0feba055b09385269729425983b54c0af5fc914ce124, 0x5ae65dfa9b84370b4968c00ce6e4a992d000074e122da574b122d2e2a867521a363b6184561f77ea6e10dc2d2e832dbc1c6026dbde533912e5701bb9a37200116bf5385016194413446e112a4e4570b64443f9209a4dc000, 0x2853dcb19f651a58c0001d1f52c015b005b207d671685380c878ab93ecafcfbb1a2caaec488ac058a524d2e53f0180a101c968a316e9803c0914ce52c33a41921d2e45a8d8a19245961fd742cc15e2ac76afe612a600d1c2, 0x249016078f9468334cc1ba00028d21d2b174254569f88df0d216a453c886df138c8825641aa259292546c85c242c8cdc800a56256961f8a5d4bd2292a3c94c699be27180d4cbc5ea686e0000b523cc882b02672665c0002a, 0x5fc06a961b9a634c1229e47e8f89c61ba06a5d8dd99786486e1e4478f88945ba713a7155aa24d242771bc8d38c31ed241dc0003e0e549673a930bd4613b8001438f81f0000bfa5a37600051906a574b0fc531a60914f238c, 0x86b80dc0a3486771ff245a610d29884100007d4e2b259cafc162b10380c95c9f63eec68fc0fd0114f54654f2caaeca1ad12ae0ad729565ee5081f041a561805d083086b80dc0a3486418ed4b4122a500f2c500ec244a8b9, 0x55ea5cd59ba3626edc243226516d0cc0045e55a0ac224ae6c40023945f054ab00050e4c89900003e0714e2ce064afc162b95647d8fbb1a3f0ac47e808a7aa32a79435a34acb2abb0c02e841ae52854b0159572ac0f97b841, 0x5c2bf851906486551229e47fcf89c61b906a65cd887f33eb1404000a560700fa9c59c0c95f82c562ac8fb1f76347e144ab91fa0229ea8ca9e28c8352c2a8914a19e471849121bfe45afd1689655762454a0605ca50974043, 0x3f0b2c1728aa78a3a5801896abe8b2ad55123e95f8f15727dc042b55ae0697f0ac0fe2bd7401800007c0e29c59c0c95f82c562ac8fb1f76347e144ab91fa0229ea8ca9e50d68841a565955d86017420c489daa580fc4a9b8, 0x17420e961431227e030cb003eb3878bf47fc97066053082491c61e4a614c8cd09b88d4d02080003a1845aa1d0acce04d80003a28d218b9a5618607c054b63e6191984368d22344716a9882b33808200066087136f9017000, 0x8e082c5b80003a28d219062862440c06196007d670f15723e8560b90c74ac5d083082914353f77026889209b0021a8002871e626c00063a5607d671c23450c90dc3c44a2de2a3542424b9a93800d41a80001d14690c8352b, 0x883129b422b43a5e63dc6449c3cc000a34871061912423d03e02c4a49c3e522a348a322e44a4a4bf1e05b8003f12c00fd491f4ff9fbb812480044d8b73d10151b4138069008e09b000bf85ba5c81e835ec3a93182dc003e4, 0x8e01a8000a320d2c05a243436d4e19060a565955d8ba1062de01bf448a8da2540523c3cdbd95c16e00051a43437105129069602d1a9c32a565955d88316edecae1e46d03ce281791d103d2524e92b1ed408b70014ad0d8b4, 0x51810958861a9f2c00fa9059c58e7b8f10c03ed469f76345955d87d5a050c48818a567e15c8fa1581fd740af5fc0696b8955282e572cbb5983b54c06317420ea4a166134ec21aaf146419219ab0d50b44da1b8642dd2e25a, 0x1e2a407da8d3eec68b2abba567e15c8fa1222b03007f5d02bd7f01a5ae2554a0b95cb2ed660ed53018c5d083a594ec21aaf0fab40a181805c1aa97245254791fa19b718f892e0533564901abb081ec84b88e56520600001d, 0x248e04e122c3321aa004188203011c8c267204dbd37839a1a80025c17a1a9c018c6f0710eb09b7aad590686a000a1c7b89b000970858e577c631cd3783881a8000c3108199d806600007546042562186a7cb003eb38b1cf7, 0x7aace41b86a000074fc06196007d670f15723e8488ac15f4ac418ba12b4b1d40852a80b851a43172bf83ead04b814c350c5082ffa1699a16886e250564e6ce02080003b4ae961540a697051a4320d2c00f8fa0c200dfa961]
private def c_0_1 : List Nat := [0x5a050d4a08317418c5c895030198519064866ac4bba810a570aa02e08300dfa0c046c315fa86a2667a1c73e42488360abf78648e52aa1b93325e16a520300000ebf48074ae5801f1f418602924702709164072a6de0e3013, 0x5cab8d5d8bb16a2e15c8185282b0758cb07c1619c33a0a00c80001da574b02128c562186a7cf75203ee5801f59ca34fbb1a2ca7e0789635723e95d8911581803fae815ebf80d2d75cb2ed660ed5315250b309a7610d5787d, 0x765801f0380ca70afb9b13aa9e0611d8ac41900003b2c00face5380ac0e2453388b9164078066029652e33a90d2dc324370f124154a614c8d021d44b15113c7b33c3e83bb005b2b401916893450c7812d96a3c65a2d1, 0x3394b29742d8d486d2fc4a8c88742080048a6711722c3014b0ce99e4874b81942d4366861944149c8ae49832000914ce180a594b8aa22e458674cf243a614c92d8323410c90ea1b8788952445444e92a49c7b4ac9be49032, 0x1f407d673001e2ae55f9f75b21807f165576380561f85ce2bd7f9db612805169e25a24ae4d4b4064fd60240818a8d4a9c03198106991a043b190214326a486cea90c6eef786920f8fa1a8001f73ce831f284200060116c04, 0x88c14c660d20acce04880007a06c17a4533807c158925a250d680fa5b2c01670f11fc5954e2bf0583acfc22e300788d3d2c33b4b8d59540d4970f41b07641dc0001b07a0bd2299c45c8b0c052ca5c664aa19d4874c015892, 0x7ee3080009116f0c50ea718fd1f1390bb00090d220a316e000590931002406f8ee22a0c01887e11e0b47e0aa0f21100c81d0f406d7f81e07cba03fad1286b40d39e145cfdcc02214374b218877336fd0d5baf3c94ba1c19a, 0x5a2c8410790884541803d1628ba01aff03c0f97407f5a250d681a73c30acc041ba1c466893f780c3091ba302587be18d14768874db47e8f83a2372601a25e4661746d43b0003f780d189185148f91f9390e800144521a2c, 0xf22c8411150600f458c138070191b8f08309fa370cd2e895a0a0b92dad8c780000f21105908207a2c48a83080d4388cd124303a11847e8f83324521a4c0344bcc046d45d0780001f82a84987e1002406f8ee0360c4408ae, 0x22a3bc5502d8308c03fc148468ea430746d63eca795f7683f4000b20f21e80d83d1623f00e91505a1fd9cb6b05053dda0fb00024c3f0801f811016ad1286b403a08a7681d000061336674798c409acd47b800a5d15c79800, 0x809021c791f6aa1c9c39896e8305ab09b276de03a00012037c7711506006c1888f164bfc0f03e5d06cc3947e0e40005907907a2c48a8ef1540b60c23082700c3f8fd48295a434040e8dac7d94f2beed03a0001641e41e8b1, 0x1d94b17f81e07cba03fad1286b40d39e145d0c50e8747ef0c9108740000c46f81d0321e42211515c0c04808011e2c83f0b105e24c5487a86304e01ae82a4a6076aff3923c116a2c443062310531989507ba300e8390ba15d, 0x8641dd0d99b356ebcf252e871118cd0531983482b3380e80005907912037c7711506006c1888f0fc1d07622e5fe0781f2e80fe8746087744266e19243182001fb8f01820007e0aa1641e44987e1002406f8ee22a0c00d831, 0x80d0391b8cc808da8ba0ec00024c3f0801042b83c84405ab44a1ad010c1ac663b2182000590931002406f8ee22a0c01887e11e0b47e0aa0f21100c81d0f406d7f81e07cba03fad1286b40d39e145d00c7652c0e83045bbf7, 0x1201e44987e1002c8181151042b8221791a22ad7407f5a250d682ff03c0f875952530868762011e02684306b752268000821640f48a8ae0601f8588904345e4688ed6d4390ba15d6aae3c8e8f00001e42203d16245418432, 0x1641e42207a1520f4588301001f85584c1770c85bc3143b189222ff3920781f2e80feb44a1ad034e785172e707eb5ca92981a25e44d42b300ff07640e18a331ba36a316391c109a000a1c918ec00037c7701b0620f47f8ef, 0x5ce0fd6bad1286b41edb9f316521df1230000f4588b21040740c87a0f211215c0681cd8d1b8531730647ba30242001439381fa000590791f81101687f0d031442baf1f60001681d0323fc7e0aa1dc06c188df1202088a893, 0x7a2c47787c05e2c83c87a152131170ab1770c85bc314310ae960fd43b1897f9c903c0f97407f5a250d681a71d65494c355214391b516b24280491a067e466c7a8c56e84b4000930fc2005907905a0740c8ff11c2a48a87f, 0x7a3fc778930fc2007711506006c188df1202083e02f1641e43d0a91561305dc3216f0c50ec625fe7240f03e5d01fd689435a069d170eb2a4a608512340cfc8cd8f518add0918001fe200771150360c46f8901262083f030, 0x3667257383f5ae3aca929825a27c5a374316039c38f7214391031217845aca43a31340006f81b07a2007f8ef1042c8481150620c0770ab5d05494c0e40988ba15d2c1770c85bc3143b1897f81e07c3ac9192164e0d090800, 0x76000308c409acd44f80007a0b47f88f12637c7701b0623f0550b2120208548800fc0740c87a0f21101807c1de45455ae80988b8f0aff03c0f83fad1286b40d38bb8642de18a1d8c54d2992441351f90c42ba594c07d8fd, 0x3623c0c8ab0982ee190b7862876312445fe7240f03e5d01fd689435a069cf0a2e5ce0fd6b8eb2a4a603a0c113511a3e0fb4306cc7e92d6e90ac4f18b01d4b1c389f1ee4287ac4740d001320d07848c19c9a880c0ed00bc0, 0x1fe0646f81b0f42a40eae80feb9c1fad75ff01e040533a2cd5ba00b134001220b786c1d000082164130558bb8649105b83b86c0ec0003d1de0b47f8fc1543b88a83006237c4808216424c549501001f80e84405e1f03c87a, 0xa4dd1fa47080702805a352b22ee0241449c8fd2c49685089d12b3792a364058001642085c916176000480b205a3fc0c87908806c0e87a15237c17ae80feb9c1fad713ecd5ff00b3008b51637413473c4d0001202c83c82d, 0x3c0f97407f5a250d681a745c02e37c5e39f4d1ba5333114be9642b3014387605270202c002871e81480009005a3fc181151042c86f8191dc2a40e87a0361103c874862876254361865c620a2e5d01fd7383f5ae26808053, 0xfeb44a1ad034e7851743186c5c46180b1a021c358cc76402c000b21044541803d1628762522e8bd4d299d2fa590ad0c47e1a25e5b40d00001e4480ee22a0c00d8311042c86f87a15224c178800fc1d218a1d8950d861aff, 0x11e24c4007e856602870ec356419c091600037c7711506006c188901641e44987e1003f05502d5d01fd689435a0bfc0f03e358914f23af1e8000550930fc200480df1dc06c189150602c8410fc0f2110168745fe0781f2e8, 0x5d01fd689435a069cf0a2e2a4a622080b1e91290ec6022d4b2970f335641a1a1217fce046291d0e002c000800fc2c4223856a61c0380001641e4480df1dc4541801b06223c3f2ff03c0f97407f44a1de28c507e892890800, 0x12602c3a2ff03c0f97407f5a250d681a73c28b87a116a594b879c2d3564190d8707fc664cf46a4c107e0b2358dd2212c12100024c4007e4583b1c08700003f0550901be3b88a8300360c4478931001f8590790e8bfc0f03e, 0x848dd1aa0183e4e0002498a4a0513c7225a0007e0aa07a2c48a8303c28ba20c4a4923edb41718a4a0513c7224600138c7e8f89c89080001648618a1d4e31fa3e2720160007e0aa1641e43f08012037c7711506006c1888f, 0x3a0643d07908823854c52156bfc0f03e1d6830f3ae80feb9c1fad75a250d683db39e040bf8c131672c4fba97baff0fe94f000208590901be3b88a8300360c41e8801fe3bc408ae48896c55aff03c0f875d0e336fe10d404, 0x762ad7f81e07c3ac05a0c5d01fd689435a069cf0a2e5ce0fd6bc7e1a25e4919c94884b63ca278a44e1033db29f0ba991cba60f76960a57f8dd8628a500024c3f02d1022b8410b21204541801b0620f4400ff1de0bc6f8ee, 0x5d01fd689435a069cf08c5246dd1ed8c140d1849c1230000bc6f8ee03a0643d07908873c0817f1834c84fd302460001681d0323f0550930fc2407701b0620f4400ff1de454180df0f8238410a90f42c83c84c8628769a121, 0x82c8e89c4224a848c0049992ea149c0004870e91823783122e3728025a0007e0aa1261f87711506006c1883d1003fc778df104240590790f42385487c4882ad7f9c90988ba188a54310ae9621da680ec0f03e1d602d0625b, 0x22a0c00d83107a2007f8ef1022b92d8ab5fe0781f0eb45a8042115f000208590901dc4541801b0620f4400ff1de1f0470a91be0bc2622e8622950c42b0762ad7f81e07c3ac05a0c4b67249199b7e881896bdb39e5fe0422d, 0x168312dae80feb44a1ad034e785170a54310ac91c418949247d95f7fc5a05d9718a4a0513c9414a0007711506006c1883d1003fc7782f1be1f0470a903c0f875c048108d4e7c1883e974ec2117be5a0000821642406f8ee, 0x44e53d033f2a2144e8a0d44ba59a3725146f058528001204541842b8f84852dae85ff106253fe4923ecb443c1765c47d8001f82a83c8930fc208590901be3b80d83107a2007f8ef22a0c21884c43a4841d8ab5fe0781f0eb, 0x851b90d23587907d24a6588202c000fc1541e44987e1042c8480ee22a0c00d83107a2007f8ef1be1f01d8ab5fe0781f0eb09802d0625b5d01fd689435a069cf0a2e862874908a58f88621595f1f67252252087911924c79, 0x22eff01d8001be3b88a8300360c41e8ff1de208480b20f22a87e08f1262003f08115c2ad7407f5a250d682ff03c0f875952530131171e134e0ec05a5b3ce830528b71e845a9615fa5c3cdff1293564190eb810e119081199, 0x43b17f81e07c698ce3fe48b4397407f1f6dd1ed8c120b1c5a6069128ea47d80050e414828001202c83c82f1be3b97407f39e040bf89a1823ec0047c8fa9cc528001200bc4007e5d0bfcc4052702130004057ec8bd1a245, 0x880b5689435a01ac663b92d000124c525032564a28329e000410b21be3b88a8300360c41e8801fe3bc480ab5fe0781f0eb4e4841f79230002c83c8901be3b88a8300360c44988115c1e8470a90fc2c4479500f879c39d2b, 0x22a0c00d83107a3fc778821202c83c8930fc200570811541e8548df1dc671ff2458634ac01073430296968ab5d01fd689435a0bfc0f03e1d679d060fb3bc48e2094fa5f4c6995343689ccb409a6e80407d8001261f840079, 0x3c0f81d9a63003b08b3fe0041306289a3a296dba40a1980080052b81b0252d89a000208480df1dc4541801b0622c8478930320743c8440161ce8719ca562ad7f81e07cff80124518a6987604c1f70260505319826801000, 0x161ce8752b7ec6017f81e07c6987604c0046717407f5a250d680eb5cf025f9c010d633118c7039e82ded9054061c1a6096178f020e9a91f6000410901dc4541801b06223c498b21be1e85487908802c39d0e3394ac55aff, 0xe743a95bf63006987604c8628605280243eba03fad1286b417386b199170e7bdb20a1c1a614812cea4ef1232d0534da0726d01c80002d07a3fc7788012623c480ee22a0c00d8311041106f82f11c2a43e07e1622c83c8ab, 0x7ec6017f81e07c6987604c0043ad7407f5ceb447da5b4181ca0647117873da63db2101c80002d12623c408ae1042c8480ee06006c188801fe1106f82f11c2a43e07e22a1e4550ef07a2c455aff03c0f8758fb41879d2d80b, 0x1204541801b0622085901d0321e42207a15237c770ab0161ce8752b7ec6017f81e07c6987604c3383143909f6e80400800005a0f4400ff1de24c478901dc4541801b062208590791be0bc3f0b111c2a4628ab0161ce8752b, 0x1be3b88a8300360c41e8801fe3bc4107a1522c83c8ae10224055aff7ec02c39c314302940121f02112d3907203c0f875a103dd0be8752b3006987604c5d01fd73b741f63344e1e77de130000df05e744e7c5d0e40004988f, 0x83d02c8b84c0040005325b81e1300008f34c1c0080001be3b88a8300360c4410900f224c3f0801022a8590fc0880b40100b3382ad7407f5a250d682ff03c0fa18bf643e042259ee2426d02606810aee00100005a24c478aa, 0x430294d31801d8f6ce78720988dd2fc1682294c0100011e24c4007e8cf1b9181b5276e0c260001be3b88a8300360c4410901641e43f08012602c39d0e3394ac55ae80feb44a1ad05fe0781f0023584180840545e8d20d12c, 0x6e8038390000f2110590820f406c0c81d3394ad19a800b4359fe46e43e32e17b390a61a0000821642407711506006c1883d1003fc7787c11e24c470a91be0bc05873a1d4ac55aff03c0f8758023922dc3a206862fd92da0c, 0xe88dc96068914980ce1741961c84b2628fc344bcb6a13800039a1814a9828723023344a8b519a56ff10fc2f87c92914a4c92d14a8d27747546e48c79a3c9b291488a4894a9352aa50258000b20321e42207a1520746289f, 0x46e8c09621814a1a2452603de27237404098988db47e1a25e4530721981a443bbb098000590790880f45887e060601fe21f1790bc6636a69c390530001642088a83007a2c439919a1c30a18a1814b4acc04067ee8c206a44, 0x382330cc36b81e3905e3846e262c010001dc06c1887e1002400e8191fe24c6f88115c2c8411150601e4a808f0883f016873233438ce52b5d01fd7383f5aeb44a1ad02a4a617f81e07c698c00ec184fde0340d86272522074, 0x160007701b0622401681d0323fc498df05e1104111507a2c4180b20f22003f0a90f42ad7407f5ce0fd6bad1286b40a92985fe0781f00ba561ccce50e00413202bf68160ed17a3416e6b12290683522c9646c7ef0e4bd8d5, 0x45cfd805a840988fa4cc9750a02c0050e82144289c3d88689a8ac4ea314682600085e871173f6147439f94050161324323487b1651324489d1552380b001439f923e50d0f51344e92491c260001471b61ca8048921a2ca3e, 0x214ed1cf9451160003999ca1c8d117c8b0e40008a8301642081e8b12f6355b5868000fd6180780980000e8190f41e4223f680a90d1c50e147166030737f48d122a2d8d866c8c42f01687a1343f4792189891b01600217a1c, 0x3a2a87782d22b015fb08d00413065974864fdc55ae80feb44a1ad05fe0781f0eb2a4a61168783870fd2422a8574390021945e6ac8347e3308d1311b63e0a021c4540c91b53c88b6e214e3b89731acc5081ec7d8e101015c, 0x80f102188c213800125a4692d251240c2000fe85322f442ffc530000e6fe917c40862ffd3a24d44f25a4aa4814c0028722c45effc4e0001dc0c47f8791be23c4988207a0c0588b21520643e1500f406c570811202003f0fc, 0x7c6ae028721963ae0a4194a4466891c1400866135167ce8e68c883a34015b89531c80004103d0602c48a8b200413065974864fda028680e423445c141386614046d8269585300080c27039bfa14c8be36bff5008b910c6c, 0x7a2007f8ef154205fb4050042ad7f81e07c3adfbc320982993fa7e258998f8a604248d0aac591c81e21fa484551de2a27914c0001e8801fe3bc410b21dc4541801b06224c3e0901f81105487a05e23c3f0df7ec4197f81e, 0x118052a711380000100b7ef0c845c0b43718052a711160000100b0990ca028a61c89f84e08b1160000100b14cfddfb40545a22cce41a46822c0008207a0c05891516432ccc48a500390000821642406f8ee22a0c00d831, 0x4d4960530e41743ee0a1084482980022f9172091a2398a92413c90800024c8a8301201f85888215c418768fb2da384ad42971ad311c8842cf4807d80022a0c05908207a2c4bd8d56c83ec003fe83e8d8720008cb1fd288a6, 0x4ee8960b1080012264528022c00220d0e7e4fe8aca1a89f0c1271080010fe1824e1f600205d2ba58fda0289c4369ca1fc3049c29a8719d7f4ffa2aa2814c001178a62589814048a14c0003c84445e9ca1843f49c86e95c16, 0x1641e4478800fc24e05d2ba58fda02ae80feb44a1ad02a4a617f81e07c2988442d8c14b8529ac3663f52eb85a2841a87510a26298004411f74ae963f680a42117a1a81e9388b25f9170511a2584d34ba29d204f259d1cc90, 0x422c558a64b70c1faaff03c0f875a0c3cefda873f2147164e7a453c866df521e40f11225a7141e74def108000fda02c0ba574b053243471439f90a333a66dfd22d82c90928a3c92f2608d8a600037c7701b06045418890, 0x45aff89180005e37ce7a1e247104aca492c5255141230003b88a8300360c41e8801fe3bc6f87c1522380f03e1d6881391d582d1f53320f7bc48c0008115c3b88a8300360c41e8801fe3bc410b21f82a84807c1be0bc5488e, 0x37c17bf680a73ca40e482c87929a518fb25e4c21a50d098a68001be0bc3e08e152705003d8290000410b212037c7711506006c1883d1003fc778aa1022ad7f81e07c3acf8a124fe544a28000e70020825124706215a36, 0x23cd39a60e62980008212037c771150600c41e8801fe3bc590790880640e87a03600855aff03c0f875c057ec22c5325b418fd61810845e90c8b12323344a8a14529a5fe33a5f8fb1f052a631a68782b40319814d9c08b, 0x3c0f875a5b3ce8321d3f586042091a2fa1d16439a4545c66c840001be3b88a8300360c44789303c0f891d0e34c6ac83070246000410b21be3b88a8300360c41e8801fe3bc550811202ad7f81e07c3ad219e5146fa903908, 0x882ff915a4e8ac568000ae10237c1782d0f42a4479503c671dd7b740ca568005348f85340050e88a1cdfd21a45d0aca280045f43a2c87348a8b8cd923000208590901be3b88a8300360c41e8801fe3bc5708111600855aff, 0x5ff0e8e8c365d01fd689435a00781f0eb2a4a6039a2e3c269d0ec2b2431f8a6d2c434344bcd2ea5f4ccad0c41c478d03be3204805c18e20004541e8ae0602403f0b11263b5b40e22b6e35a991f1c40003c844874fd06615a, 0x49d158918001042c8480df1dc4541801b06223c498800fc42045802156bfc0f03e36a4ed3f123862974711a64583b1c18e20003b80d83107a3fc778931be2a87e0b2104454180790882b8408901001f80108b862294a28ab, 0xfc2948b2e80feb44a1ad05fe0781f4164b0515c19b683d22d0ea5f8fc5140003022a0c4400931641f858879089058529160feb44a929824e4f60fa2e43e6720f2622431f92fc149042f11d44b698310a280046499a20a7d, 0xfc200480df1dc4541801b062bfc0f03e5d01fd689435a029a8722c430514a28001641e44987e1002406f8ee22a0c00d8315fe0781f2e80feb44a1ad014d4ac39980a1c860a296800037c7711506006c188901641e449880, 0x360c46f8901543f00e8190f41e4221168630ea1b1235fe7440f03e5d01fd689435a0298b422e3c2874909458010420c42b4a2a013252c82d22e9722d7f46212fc5f8bc3302995a13e5140043f1f69ea3d1880002c83c893, 0x6006c188df1262a87e01d0321e83c84422cbfc0f03e5d01fd689435a029a18c3a86c7449194524a3b039c00821062159e143a94540264a584860b48ba5c8b4c43fa4bf17e2f0cc0a65684f9250002c84987e1003b88a830, 0x360c44789311600855aff03c0f8840e224a51687243356418080e20002c83c8930fc200480df1dc4541801b0622a87e2ff03c0f97407f5a250d680a60e68b8f08f48310ae2ca36a5890c01d2e28a0005907e10024077115, 0x1543f17f81e07c0421b46a1d88b2872e80feb44a1ad014cb9c1fad71d65494c05220a49ded8384165fe380cc218dd0420be0cace5bc34d0280484a41e7507840900011e24e8724335641808010000208590901be3b88a830, 0x86c38a351d11d88b2872e80feb44a1ad014cb9c1fad71d61c0c28656e8d306686d1291c105bdb406f01ef99332b22c0a00007a3bc168191fe2c83f0801262408a8300620bc470790882b84108f0362a43d0df1dc074a807c, 0x7c0421d1d14b604a1b46a458466875121d74528b5190288c9039c782cf6d1d20ba340140a00007a3bc1681d0323fc400931042406f8ee22a0c00d83105e23c3d07e1621e4591500f8238548ab5fe0781f08b02000a1d25b, 0x1dc4541801b06237c1788e1521f055aff03c0f8458100050e92dc361c51a8e8a2ca1c3ad1920738f059eda3a47882e4bc982ff1c12a0840000f4400ff1de3b88a8300360c44808216437c1788e1521f05588b1c4bfc0101e, 0x360c4498df05e23c3f0b10f45403c8b20f8238548e2156bfc0f03e5d01fd689435a022c530021d7439160ec0210e8e8a5b8d50d8090141081c0c2865350d31ba09419a1b63820b7b6f01018120000f4400ff1de20859090, 0x7a3fc778b21261f84011506006c188901be0bc470a91dc1f00e8190f41e42243a4b70d97f9d103c0f97407f5a250d680a61d671ded8384165fe3815a19827c1c00049d15940a2792c0500003d1fe3bc400821203b88a830, 0x108000410b212037c7711506006c1883d1003fc778fc1540483988b45d0ae961e11c400855aff03c0f875c318748752d9218d50da970148828c9038387f4fc916c164789443683800143839c97930a191ec157f28b836800, 0x5a0298a92988951050e8fb1088686891d7ead4dc2a5b12e640359d16ef1c06686b0003b88a8300360c41e8ff1de240590791261f8400df05e1f05487a088ba03fad1286b417f81e07c3ace7a0b77cddc3586b0010b61e249, 0xd4e04cf1020d62fa16c3c10879d061208a8ea5c31ae0060013943f8603ed2dc548d489d304164b09aa444904ec2f8000931203b88a8300360c4410b11001f83e1501be2a43d0b20f34b2971548b2bfc0f03e5d01fd68943, 0xa5c55298436a646801c0008642440900007a3fc778791042c8480df1dc4541801b0622a87e09311e2b8408800fc2ad7f81e07cba03fad1286b40458a60043aca92981c404839a2e3c30ae960381e9166971544866ac83003, 0x882c8411150600f4589218c50acc021880d03852c7e0d4330689792e8da8488000f21105908222a0c01e8b1339165170124870c61d21d2431241c462a590acc021880d0385286a198344bc9746d41ac004017e68c835000, 0x66a038608001042c86f8ee22a0c00d83107a2007f8ef1202ad7f81e07c3ad16a017c64080001903a1e42207a03701a0723025814e0c2800b43599c8f00003f05552c8c47869a0f0a650fe97a488a489e4a47950238800079, 0x1261f85502f12037c8a8300620f4400ff1de2085907c1023b87e0441521e80d81d15622c018125fe0781f0eb40c71e188028748b90e891243188f086b5d01fd689435a02997383f5ae5494c0c11c42950c0f020408c42b74, 0x2487490c621234b060d0e7f48b6070cc0a63dc0900012037c7711506006c1883d1003fc778fc1542085907c15c2044580386200a1d22e1560490e8913c2bfc0f03e1d681860c363c640a032304651a88b0c10000b40c879, 0x430fde0340d14a1a91817419660460a731c518e17a604672280900003a0643d0790890e82989f87c9292645692c888710001642088a83007a2c4529218fc344bcb6a182000410b203a0643d07908800a1d43100622c55a2e, 0x102788090001522398480300037c7711506006c188821202c83c8930fc200550fc156ba03fad1286b417f81e07c008458a60061ac090100e68b8f08f40040004103d0602c48a8b2156008458030d70c61d012a561ccc050e, 0x989ffc4049a9e4929274d714e3d22a28a00135a3d87c49c004915032524b28224a0012bc875088f24c1200002c12200201600cc00120d622c8422d21847400090794430000df390420000df38422c000df3b61ac000aa, 0x8465a28d0d48891f51fa699306200050e84631a08510a270ec6a51ca3f48290a3ba47260a2a568088c4b41680005a29296800149e949680014aa4614500101a1924430002c9041584c8f2439452b48d09000016e90e2c95a, 0x49917cc980045c8a20ac954fca0a0347a4406400050e82144289c2243d1f46a51a89f2391418d00143a08510a26620c69661a91f53921a864fe122188001438c5bf8488fde1922031a00116d207ee910c5800a1d04288513, 0x326002873fa8568b50d073a59165fca45a2144df949992e4e136c168fa3512f51aa3923627d1f449254c9c3a4b465631c154b865e311930001cccba1d32e0028887344e8ba2042b7f29169052e32e0012d2578c665400252, 0x45c9a64c8c948a8f4cba4649b238c40008ad10098a6c80d0553f1970014389c1959310851ea1a8b0fe92219500143942a3c846fe10d19500143a885138211f46a51a7e496839c597f463627a57320fe615a3d45a64e0327e, 0x8fb43a4aa245050ae3d19f4d08820b1a100143a885130e6fc91721e32f1f53f51433e0020ac054a065c002713268763119500145d3399382a64c005174ba64c0025ca1cfc92d0738206222cbfa3269c90d4328c50ae10995, 0x32e9712d2728c51652827e8d88d13144048d13cc8190001439fd4594b8fc92d510a261ce3ed14a2a654d0a46880915fca2e33e65e3623433e002870737e49692e47da2144e8a51532afea2cc4f3428a126bf9880914d0800, 0x4e491926c4d8f4a0912c9680c89d3f19734200287510a274528b43ba3346e8f19f0006212e50e7e496a885130e7165fd19f4e486a3142b45c65cc8417a2897e1dc4491691922a628806400050e7e462039bfa33e86a15a2e, 0xa1c1ce0aa2e7f291519c4090e89d159a19226840050e0e6a191ec157f28b8d0800310972873f24b41cdfc52033e684cac7d4e51890e9974fc98a3619500143a885130e7454ca995000622873f8a4067c51bf24b41ce24440, 0x4a52612819032a30a2024546d4ba0ad2c45d0acc4000147120ca8008d88ce2bc384886400050e7e496a885134b86212819032a911fbc328709ca3ed144e29a12f46c3428d14044090e91926a7987d2564b23d505244c4000, 0x86293490000016ffd219a134e00287510a26914cdbfa3211168a0d487f0c1f925a4b89321f44e43946a311974bc8d2361a1000878c419000143a885130e6fc92d18885f18d3947d8bf45138a5e80d1b5103fa46b0120a23f, 0x4506e0002432b5438d0873362001ffa43a1cfe8d70004894ae9622da5c69cd38004c2910c022ca574b116bfa43b4b921a338810f9269a900101a192442414ae9622da5cfd4d3a2c43a8b9fd41348695a2042344e8e892927, 0x1f0a80943b8000a808f0c47600019ca5b02697d313aa000178df382744002800e70acdd1c83967340001903a1e42207a0361686b3323960000e81908c720000791642f0dd00005e37ce39b900143a2c9888568ce1fc3e, 0xf825d0a8001dc1210680003a3f0102090001e854b70406000dc9d83b8778f11e63fa80901a094040004782f3228240008e78280c000a911cf65010000620f4400ff1de3acfe8000f8808f30000f8818f1000152239eb1de, 0x90cdc9e23bc85c000ee0680d0000ee1be029048008650188e8b04889723146c240a0130c7d35269cd71b13706e4e69193a344a8a1d540472d01a0941a855e3a1642e7f4dc0000f88010b80022a0c00d83107c85800150, 0x8931f10ba438989920aa55471218e68005084e11c0004886b916c2b4501ce885137e54506a20d8434691e48e89d2191ea17000910d722d41a94243131236834002844790990680045a82506a163fa0d10bd0e0e70ace4034, 0x485056132744f68f24b2884551e64926b5120024ac9691aa091d4915100012aa4b47124540c9492ca0921000a1c46689432487018e88a54e69928a46282a8092a9cb4712190b80080c910d722d23a1ce159cd43c8723643f, 0x1641e4698d30002a87e1e85200004993251e0000e81909aa34000440f23110b8003711b631c3280c475221ae0687368724342f1322026343cfd144a8b46718a1ea4b39a00231c6d4c2a2c00406864910d722d23b1b245a4b, 0x42c0542ec9202a0000c85d0ba000770df02a0540001b0f4cdd4c8000f42a5bb297000a48d9a9552c0003f08070ea540008f3666cc000b21903200008f2a01a4348001621f9aaa9300024c7ea9200060295a274571e548800, 0xc40daad5340004782f3126240008f35ea5c004323008b5163fa48698c69c144da0553985d1900540001b0f4cd86400003a0642b05d0010c8c022d458fea95a2e8448e8dca437eb1f148c56880a4949869190a594ba99, 0x3008b00952ba588b5fd22ea5c90cdcbf480e8cd0ba8d51f1b1480158982954f2965348583da9f5364314e88b006054000df1dc0794f80052e6254d3c90f622d4d80353aa78000821642ad4e800120ba14d8001042c83d87b, 0x190a8400243461102451cd49a8ce1f2a00010c91924423a6011652ba588b5fd22ea5c8c244c8a466fd12e1a98c4a780050e2328c2895148f91f4e6a9600122a44a6139a0013f23222c6e0004321609120311d37118e369cd, 0x1ce19232370a7950a2e8d50ae0752ca5d4be98aa25463c15229e0001103c87a0320747baa40000740c85354600022079198a880029e8648c92207345d0ae0752c4b94ba97c62a62876342a03369150ba8d8986206985d, 0x3708c94b29e31a8c20840032e0540043202a8c94b073370a7a0e52ca5c910d722d542a960a80b7e465c36a3c54e8f92aa868c46353644c31a000181151642081e8b192f264bf0db6caa9c000821642e552800060454b6aa1, 0x1e94b2971544b87a0d83b21e80000ac3248712052bfd7ed0f20aa678208c20322d44b081ffc2331a9052e2558c721a48a6e53ca94004879249e14f00080d1b23126c4e68e231a5790e8d61f24d4f114a48a2531a00219015, 0x48a6716892b2ca7e17383f5ae068a1ad057300dd9236309056103cc4729012aa352a72624cbf58e0949540001be3b88a8300360c4410901641e44987e1003f05502d0042ad7407f5a250d682ff03c0f8530100e68b8f0c2b]
private def c_0_2 : List Nat := [0x3eb44a1ad05ceb394e02b1f4c015f82ca6496cd0432708870d221b26442a2e3b941e09de134806c09c0001f59c7ddf2842214e102100085b1c10da5a864aa40003d03a0640d82f0562487d2d960007d670f11fc7a12e243, 0x5b21815c8fe2caaec700ac57e7de4d2e55380b0a10ed5981fc3ba45338b44959f85ce2bd7f9db61250d681521d72d29622d402780ced2e4866acaa25c3d06c1542a908409d2dba97084281380005e064ce52ca5c5512e530, 0x1200c08a83111e1f839802156ba0a92985fe0781f42ba594b8aa0f34b890e0743904eaa0000df1dc06c410b21200c08a83111e1f8010ab5d05494c2ff03c0fa960f3486fde1c8270840001e82f03607d6702b1243e9800f1, 0x256914fc2e715ebfcedb099690c9c21321cc429df3ac4007f0ae400810f09d1a2f2ac1e20ac5d7de9552f1b23be5789c3b188d218f52aa00090c0fa5b7084c8853be4010011795682b0852aa52932aa4000df1dc06c410b2, 0x3f8881e13a38bafbd2f1b22bd219d8c463d46c80025a33807e20c4a49293d0e43c8b89a63d9b41fae147e80007a06c1782b1243e96cb0003eb38788fe3d028d218605725955d8e0158afcfbc9a5caa70161421dab303fad1, 0x2567e1738af5fe76d849521d72d1a2836552aa90625a77ceb0822002b8e02004081cc8bcab4158429012aa599324c47e9fc4406c9f79df04e0000d82f0562487d2d99352d1df2008110000face538c015f82c2847dc788fe, 0x1cf200700003e83c7eb851fa0014390e1fa0010e1dd348ee43b80003a0f41781b03207c1589259c3e9800f15b21815c8fe2caaec700ac57e7de4d2e55380b0a10ed5981fd689435a06c0f4245338118519ab48609df9877, 0x3f126972a9c05850876acc0feb9c57aff3b6c241fad75a250d6815251803a1938426442894a1c349171dc8fd04c7b1e134806c0380001903a670c20465ce07d68ace41896894a1c3481de2e3b904c3f5e109706cc79a3904, 0x1263f03e0ab5d01fd6892b0e60092e042286b417f81e07c6c1540f41d65494c1ab7084ca3840045e55a0ac214ab2652904c47609c0700e0000f40d82f03a064158fa6007a00face1e2b643019c2caaec5d2b957e7dc700ac, 0x104240590791262003f02d15420455ae80feb4495873004970211435a0bfc0f03e3607a1540f401d165f91327080991b08d354eecf880e001054cba5518d2641300007a3fc778df1dc4541801b062208480b20f22004787e, 0x4c0000d82f48a66c1581c1243e9802d903eb38788fe3c9439f925aa2144cfc3fa3211161fd141a86851442f76d1390e1e8a35188cba5e4691b0130002b403a1c00e000569fb8024b90e40700e0003f06f8ee22a0c00d831, 0x8e30011795682a95d1f4989329481600048b0e4398a3336fc8d082732e1b464a3b04e0011a08d22e9f8138001be3b88a8300360c4410901641e4498800fc23c55ae80feb44a1ad05fe0781f1ac0e63d0010b7486fc8131af, 0x82a8e52ba3e9312652902c0002081e8301624545922f46860413000004039228268720b12e00e00037c7711506006c188821202c83c8931001f84780e48a2ad7407f5a250d682ff03c0f8d60f40050e49a02720ce10d7c6f, 0x8648662e4393d067075a394aa9024bc994a41322ea3b0f04a60221c46b04c1b0000f22406f8ee22a0c00d8311262003f08f1de2c84100ea1c41855aff03c0f8d5a431e80097407f5a29161ca5c268e10d794b8df1c465826, 0x4866ac8302c870970d84397084c81b41545e8da3300e0000f47f8ef1543f03c87e126200478821642406f8ee22a0c00d8311022b855aff03c0f80750e35641921ae80feb44a1ad00040b21c1b07085494c25c2651c0853f7, 0x7ee0b14003688092d3d8428a900245a814328d639c4c4c60d80024b4e91524a496504108002714c91701b0008db1993f02c00037c7711506006c188821202c83c88f1001f849802156ba03fad1286b417f81e07c3d00750e, 0x7d1b5181f1258eecdb07700037c7711506006c188821202c83c8930fc2007e0811540b407002156ba03fad1286b417f81e07d0ca1c25c3d06c01b06d8807b890a73368ee41b00049691a2a49492ca08368008709721cc32, 0x7ac3f4002354c713063000124990560001be3b88a8300360c4480b20f224c3f0801022a816ae80feb44a1ad05fe0781f4633dc485dc9b41240006f8ee22a0c00d8311202c83c8930fc2005508105aba03fad1286b417f81e, 0x7b84100003d1fe3bc7711506006c188900f22a87e08216423c4007e12637c1787c11c2a40100e156970f42e80feb44a1ad05fe0781f1b006c1dc564404970f49ea801d6818e399c438fd2070c69168c0dab8826501ce0a00, 0x2140023612c4603f4000791261f8178821642406f8ee22a0c00d83107a2007f8ef0f83f0550ab5fe0781f0eb06c818e380e004ba03fad1286b412e1e83601dc564404f63f6319048b91cd230770001f06f82f11c2a5079d3, 0x3380388521c7e900c632809171b11810e00037c7711506006c1883d1003bc4109005a0740c8ff11c2c85487a0f2110074400042ad7407f5ce0fd6baff03c0f875c2f8c64122e47d48c9c908473898f713d8c537d00db80ba, 0x101a262214e2fda3f25c4c51b0d20005029d2494814746840047392b258822828f452c0021c4d704c95800510a0648a3a2704a40002f1042c8480df1dc4541801b0620f4400ff1de1f03bc2e156bfc0f03e1d60d9031c7, 0x3a2a43d0360ee3f5401f0156bfc0f03e5d01fd689435a06da170eb40c71cce00e004b9c1fad788043926a792524ae1f14b5029193a1a18f51c48b05e1b895c822562351f6148644c06a9998c5012dc00480080c880d21aa, 0x8806552321b87701a8a27e0c8000410901641e47e0aa05a00855ae80fe970f43bb06c0001b0098af165220090000d83bc2e1fa025310090000b41783d1fe3bc3e0930fc200410901be3b88a8301543f00c83108806c59079, 0x9166d4870004fc4b03b8000f223c410b212037c7711506006c188fc15424c4007e8b02ad7f81e07c00a873f235e4ca8851301cba03fad1286b41199b63e00d83226288091a1dd144fc4edc4064001439fc3f2a2144e31121, 0x3d0972873fa156bfc0f03e7e46bc074068da8b45642b8986408d000a1cfe03222d0ef018320000f2208590901be3b88a8300360c4498800fc23c55aff03c0f80150e7e46bc992e80feb45224580c81de3625c8da4f51ab88, 0x386ff5eb1e34001ce158ba6e01946210e4b87a0d83b621c0007ea808da6aa312624391021f24d21c00007002a1c439fd0643710188d22d8d90ad401908db130d22628c41900008f1042c8480df1dc4541801b0622a87e002, 0x8daec85644089092d3da1b8c68723ca8144b2548d0001261f8178821642407711506006c1883d1003fc778df11c2b84087c1521e8479500f21107e0aa05b01855aff03c0f8758090c8818e380e004ba03fad1286b41ffa2d, 0x35f1be38c00196289ab10e000208590900604541887c156ba0a929822444c8b113000a1c8911200037c7711506006c188821202c83c8930fc200408ae1f82a816c063c14ac07002156ba03fad1286b417f81e07c970f41b0, 0x1dc4541801b0620f47f8ef15c204470a91be0bc7e0aa126200478b21041f0a807e1622ad7f81e07c3ac0486440c71c070025d01fd7383f5aeb44a1ad080c439223fda56804f03d63087048d0fd36c7c1403aa8da4d089b88, 0x9252453593200118890a60890468000df1dc4541801b062208480b20f224c3f08011e1dd4011601c00855ae80feb44a1ad05fe0781f1b035e0b200119a243a1314408909e53ea4d4c11ea494914d644c0007905a0740c890, 0x1de208480b20f224c3f0801be0bc3e0aa10202407002156ba03fad1286b417f81e07c3ac321c740c439181f10ee6e08b1b6500ff50927fa57480aa96747444c1b11a4c44ca0190a438024000774c5102242794fa9353047a, 0x4c51b12e3f6458874399130002c8411150610c93f0774cc459404404c09e53ec4806c30cb886448c0b08525c21c00237c710ec428000821644541803d1632524b0d82fada4320007ff1303c0360003b88a8300360c41e8ff, 0x2085903022a5c46191a8d84293ca46929258322822340012e24b8731b51aa809169d24a4960c8a088d0001042c8480df1dc4541801b06223c7e0aa01c00855aff03c0f890a714e698889c5c8d91b4d79e81582b000406, 0x3480004993c342000408aa3e2610001554b844e3115500118e36a642aa000499432960003f0805a04f4000440f21f43e80005ab9c990000f22c8578af0002a44730c15800007002012fde1910e1591001b11a7fb1210d809, 0xa1d44289995884fe28a5151a9480c99663580000ac32487121fe8a5a406b08cd12a294546a1932cc6b00001586490e240a57eca9404a5d00700035a8f1582bc9907d27a52caa9840eea01311a18c4971481a435800016b96, 0x8c48ba2bc5851a85e960a38790ca0322d44aa45fd47936a6d91fc938283611aa998da1412e2a25481400001d0a0140000b21043606c00092504d20a358286d8001b236aa64da8000f21106c9b50000740c85c3640000a9ac, 0x2b0f21950ea2028e2bd1332b109fc4580e74506a21da594810ba8d45c974b34624ce140df40e4b8a8951aa40a00028707345c8b512a917f51e51b9b59106d91f9be00005621195a1cfe290510a274506a1664ce1ccd621d, 0xa7a0aa752d95b47681500003ea71590405621841581c59cbee5a53d054b656d1da3f80007fad73e20000e8190347a80002d5fc77c00090598774000b20f21fced800126490df0001f82a8f09950010392e2a21e03c0001ac, 0x4e6ce06f0004b9015fb2b20a61854528e0c03308c52b0e702e8722f3388d245c894ff078cc40f0902f1988bc00007d4e2b2080ac43081c59c0a94654f1bc58d534f70c03f8b28e05760a80001f538ac8202b10c20ac0e2ce, 0x56414d22a341bc66d17a43917225ff17b1aa9fd16c0f2ea6059605b1c104d2c2549330a51c8de00121a43a541c0001fb405468915590618170adfe50e23344917a43a2922e449987fc8c607c300908812fb318971f05b056, 0x2f6080003f6486ffa02a2f56418645c893b502dfe19846303e18048440cc625c4a16c15939b380ac001fb40545f226458d52f690cce52c45b4ba079753306059642d0b686d2fc188824668924e4474523a1da00097202bf6, 0x5762b570afa1f4b680f2c51982f06f19c0a6bd9462ad00cb40fc2fe056ff82b2802787c2454183820819886212820da33e63182901d1da64a42c2b0006e2f604a1da001015404135640cc100487cd03c5203a2ea95996414, 0x5183ad568065a04f14002b5f43e96d1425ca0f80f30c58a01d849f86621884a08368cf98c50a40747699290b1280012e3f64870151781f538101589fc054ac830a9459c07145163a7850a7b8f151c3f8b2ae51d60f970060, 0x2c6508b2ae55763ac1f2fa1f4b680f2c5178fd82b2368269008e22f8312297006015ab84660de33814cfc1c10408b44a40b0400000fa9c564101588613f80aa9e01c5153dd472ce1e23fa029f02c6595700605762b57b294, 0x48047117c8a5c018056ae12e490c660de33814c15b0c51801d84abf3e0081fbc1f3ae9fc4a40b1725b598b6106625dd00200007dd2d9d03cef504a00003ea7159040562184fe02aa78071454f751cb38788fe4b9014f8294, 0x5c2bd94622f0ac8da454188269008e0209169fe0f8e045a12205c2666294c3118168c528100004b807d4e0405627f0152b20c2a516701c51458e9e1429ee3c5470fe2cab955d8eb07cbe87d2da03cb145e4057ec1591b413, 0x4b8be87d2da2843ad7283e03cb15700ad5c2a51fb0bc1bc6701050e1470ae9752c0400000fa9c080ac4fe02a5641854a2ce038a28b1d3c2853dc78a8e1fc59572abb1d60f97d0fa5b4079628bc4b9015fb0530c0331700ad, 0x810120003272d6d99d189e1431f825800a568b9590227190c4e80487fd01827a300970e998198114358943900900000f22d384885e543209e1200001f080b380e29c564ac4309fc054a28b1a8ea793dc788601fc5955d8cc, 0x4b83302989f0414ae18a1da588b87bae015abd94a28c1d6ab4032d024878415afa1f4b68a12e507c079862c500ec25708f23f0bf95f9f766a0881ab8c7c4148198956e8c7cc610b1eaf0c2443628e12cbac3a488ff916a2c, 0x57697066053a574b01022e1eeb8056af6528a3075aad00cb40921e15c23c8fc2fe5f43e81589f0901944b8857c4e30198950a4c7c85bdb7866302400003ea71590405627f0152ce0381854516351d4f27b8f10c03f8b2abb, 0x5627f0152ce0381854516351d4f27b8f10c03f8b2abb4b833029d2ba58081170f75c02b57b2945183ad568065a0490f0ae11e47e02424520c791c604800007d4e2b2080ac4fe02a59c07030a8a2c6a3a9e4f71e21807f165, 0x7c4470000a911cf746f0001dc2041182300006c3d3351780005487a6e827c000b222a0b43c8901dc3bc498310602784f00003aac4308f25961fcabae807c10c4f0000881e43d01903a27c310000fc1202b00003ea7159040, 0x3be7a8f89b9486a89518564941884f1e22782148615723838cff1c174c5804f00015c0c0b01600000b5f69c1000454718e30000b5c61570001107e08510a000010030d62b0579df3d47c44f8bc39408c6f11c3fc4f00002d, 0x2c02186593c39438c43000120f34e50001042c8658cb0002b84108610c001fa21700400c358ac15e4c83e93d2961884f8241c64f0b000005ae389e00005e3d4718001f8074120240000080186b1582bc9907d27a52ced9dd, 0x2b0f2169ac0a090e240a54301cd1721d85711a310f045a89548c7910c97231c037e89910ba8d36a2792445636c8d53723f910054004047ea8d44f0000e68ba15a2d32a6e5218020061ac458ac15e4c83e93d2966f84f407, 0x18a3c0003f480703a31c323010ae872437fafd8280f018c5820ac1c4848ca310fd51614000432370a01449600009cd3246282a90878000864601fea4435cfda204564e69911546282b0723ca554dc8c91c29e90c14000432, 0x2c0000591151620c01e882330660003f481c8b601a358288fe192411e09105b89ea574b231a2c80e5810e9ac0bb0c6200c8184a34aa1600001103c8d235800295d2c02b18a9a291a6514a9822551b1e6491b52c00003c8b2, 0x394001fa40381d18c0ac32a574b11689e2c06b9164077f490ce54408ac9cd24462a6914a9952ea5e58000432486a450ea618623f4611ca000fd201c0e45a27865c638642dd1ac1447e582102804c8662202744f7254db225, 0x244000499222440004993f27e0003d0a96eaa20000df1dc0340680003213909000060454bca0f0002c41eb6c418000181152fa5f40008115c780ed00045a6b85b87446b0521023f5009903bc8b8811b13a27b497250db225, 0x55000cef93255222ce91ea1ec1f4893c75544f09e9031ec0007fb9b5540003e1122240003f080710aa40008f350aa000030298a9800031530a94000301cea640003015c579448000605dcbb8001621f9ab93f0004fc9113c, 0x1b05f50620f8989107824147e3221149204684806a8d4a09ed0b2888af0d0fea97460a40f112227e3da421121b65dc068001620f5b7177000208590db1b60008a8302fc44800177513038ed52b532a943daa6536ed54e8af, 0x14c00016bb2274000482ff2440008f93c0fa6f89e91f0001f8402d123e0007b11f2783d80009323e47c000932743d80040e86518e01bf40a0580e522c8e076916d2b02a89d15a9143a984d605d86231a45a8f48d0524a496, 0x2b4914068000a05820743201b1005311d86c034004634e718a1940e806fd0281603951c0ed52b51ea407b11f2964f43e93215e4885329f52e858530000a14ae071da86518e01bf42c07288f94b27a1f40aa95274298d1a9a, 0x1055231972c10e2360645072392bc398da8ccb0000929258322820c800125a5591a580003fd1ec86d388a5274001fec484363d80050e0e70ae964320a0035fb43143b189512a3548298002432b466d228500010c9fa00d, 0x2427b9399b477a5dc0027114a580002604370707b0008650547b1214e29cd3627090c5821cc6d8b88ce1c06d0da0012e24d4af0e21f487466580000b2104454184327ef0541b0f61865c4b010a496954322819224e1420f6, 0x7ef0c89d0090041b47b16006c5c461c1548c65cbb86450ca0e4717700037c7711506006c188821202c83c8930fc2007e0811540b40499700491a1941501c2ad7407f5a250d682ff03c0fa46c9936e7c941c8e4af0e51f836, 0x4667a21c092000fde1913a8b89712bc3821521dff97e4666dc003f70f10c21fa4c455154bf00001cfde1913a012008368f62c00d8bb97e43297a001770010ca2d17e0ec1e132c042fc0022d45d0ec5f8000821640c08a80e, 0x1fe3bc570811202ad7f81e07c3ad221e340efb0bb8001042c8480df1dc4541801b06223c7e0aa01305407002156bfc0f03e7ef0c89d17788048538a734e0581360f690c6dcd799792f2651dbff8ac8aa48a9e4af0e636892, 0x9a11a074284ae3100004d46122a449cb09a0003c8440320743d01b8af1106204d65e134000b21041e42207a0360640ed2b82affe228b946122a449670b4358cbb328b81192bc28394000410b21be3b88a8300360c41e880, 0x600f458c154d89ce31a5c470a9ccba678bb1bc669746c6728000901be3b88a8300360c41e8801fe3bc570811642080c81d1240260a80e0042ad7f81e07c3ad392103d848538a704e65ddfe93aa57482032603948de100b9, 0x4024621ca7fb071194063860781f0eb40e9120ac624b895631a384dc788cba678591f8e3a1e7ad0ad001c300125e4ca698610fd29131814788000b21044541841545a2e4b6a1a39518a3f2554ce8e1539ca0002c83c915, 0x7fb071191c33687b53627347118e4325c26895e438d61d26bccbb8792f26487a692ee43c000b20f24543f03d1620c237c7119a5d1ab36b1d23a4000ee22a0c00d83107a2007f8ef1042c8480df05e2385487c156bfc4900e, 0x3a1e4220920130540700218843dffc204888ddfed2b31a9712ac6d4708d6433f408c2e8e58c400037c7701b060454188821202c8550fc1261e42208f1001f86209201305407002156ba03fad1286b40a92985fe0781f1ca, 0xa563863d49243895dfa40381c31916c201c200018882120200498441641e48a87e07a2c41800201305521462a562ad7407f5a25494c28192a894879344af0a2470ba32f1be388cd2e8d39b18e11c200231c0e43843c00019, 0x19a5d0693556d439c690001042c86f8ee22a0c00d83107a2007f8ef15c204480ab5fe0781f0eb45a804f03e824a0000100982a03a202428c54ac70a4d50718c879254388b495bf47ff0811a8e100000804c1501d10121462, 0x1ce0014226a9303840008212037c7701b0622007f8ef1022a8498b222a1e42207e07a2c41852b0040260a80e189101210ab5fe0781f0eb5d01fd6895253118870a842707d54349850a8509290f268936472465031be38c7a, 0x80c8de902608402e473c0e08c1352f4893972282300003a0642347e09a870268001dc4541801b0620f4400ff1de37c410b21202ad7fa728987262000203c0f875a5749a3864928192b239410e78e839c0007c4bc410cfa06, 0x8991b1394625164d12ba4d09b21d4223c930024000790891b23128b4c235a3d0e950265e4704d0002406f8ee22a0c00d83107a2007f8ef15c2045908203207462092013054070ab5fe0781f0eba56349392103d886e26177, 0x3b821843000074198c4000074228b500006c3d32f1560004106f0de000220b50fe0004993909a000181151da1180003022a0c4410901641e43f08012624804c1501c00855ae80feb44a9298189101210467fb07122232, 0x54a1f49e84d3be7a8f8bf251f0ad46a178641414987f0de2ad4a8b5188a5cc4a16086348738e900222d01b5a30e411a010f20e1bc0008e77e43c00030288410002a145a3a4748001620f5b18e90003bcbb0e70000f5708d2, 0x86916c4c80c62d3f16632e3340000d14c9723150e8561ce1905002a875399880de2d6180cd8091ace52620de0021924446e634aac1519a0003c8b219a2d400015a1c1cc068a64b91890e8090061ac560af26476cee846, 0xa57034c00e7000971512a30c43340028d42f0c82800da1cfc8398a64b918837c4049a91a4a80144f2594147a3581746406f00143a885137e429a1905088091a1dd141a803526c958560546680135c5a112a5036d0a51f801, 0x3e44d00012921f1e895a6124a00140c9492ca08878008641400686f19b1887ea338268f487bf64af0553144049a9e49486f0000361905019a1bc738e921e0023121da57034c00e900014218c404b89347ea338268f494a27, 0x81c9712bc628509b1421382720007e0aa3da4d00000d864141fb25c8c4054048030d61bcce440002934dc8fd24a9e49a4154af04d30c7a503256472822728ea142257fa91058143002000483d12860006f9d9272000550fc, 0x1200c358ac15e4c83e93d01b0ca3d1662ec598000502d114a4a9a74470acbb0005048962b3fd4885a00014b28643cb313e2cc0004993e27c00016b982cc000550813e650c0000d864141fb25c8c50189cc154c41dc9c800, 0x3be4ca338bc13e5990918c1c6df10b17614c000479a62ec000180ae2ba598000931d83b00006f3390c82800d02a025fb0034b81ae310ac15e4c83e93d0029cc9a04d27259926976488ff4aa52c0020021bc564985d800015, 0x25289e95c0d3001bc004320a00343799c00229a18c404b8935138c18af1652200100118a190fd24a3040006f338004cac320a003474a1d4b8a895180207029801d2c3721acc00918562b20343a1d88605786a4608dc780c1, 0x8641400686f7ec97126c621fb0f930c134ae9ae0a9294f21bc000018641400686f8623a448a2743b1e48786f000a88284313374ac3999c300ff2032444648c21d0e239a2444880000266c06c324b8936310fd87c98609a6b, 0x1f80a01400003a124248005001686b1252720000d87a672494000440f23586b00003a0642d05a0010c82806f880004cd80d7ec4e52e0a68c43f539a6287d0552ba6c8268e13c491182000b4452488ffe2b22a14c0000099b, 0x24a228d0968046000550fc3e02280013900400c358ac15e4c83e93d2961402488a1785a0119282ae08c000441f8228450000882fc248002720080186b1582bc9907d27a52c248281785a0429282ae0a00002d7205a00001d, 0x474c022c86d14a9653210d4c0430001830c8068010a01be200e94b8244010030d62b0579320fa4f4df21d32aa8d5119b8f30f41182880c474c045244a2fc002302580a0000020061ac560af2641f49e94b0a04e414023, 0x45c87e9587333918e1f06a544a8d252291c44e5222379151493bc794c51b84b00d0000561900d0a0004cd86f88030474a5c544a8c4880232a87401d340d62b0579320fa4f4df0bf10d0191802827208e450384654b1fe001, 0x18290a2006f000056191ca35d0811b8c100052c452803426905f8001264cc4b0000881e43d01903a4604300086408e9580143918e1f06f49b1003780002b0c9311ca35d0811b86f000ff4dc23283808c00001864fda188e9, 0x4581cc3780086490c00a3005003437a2e1d26700680086490c00a2ea561ccc011981b4492e5148c687e2022944492c94c7221e49d30c929028e874800002056190090061ac560af2641f49e823a561be310865202585fc15, 0x87c481269348804a00002d7d64800000180c1be192447fe476368862411888e8005006e8e41cb23a000220791742e800015003018378090061ac560af2641f49ec32a56ff5221d57fe971480960686ea368bf3964600022e, 0x21e9ee3c9294389ae95c927fb0991e1180009551c4862500000080d80c1be192432302e8e41288daa00e59180010c9219b901b0180a8010de0240191823aff4458ba406854ef52c0d62b0579df3d47c4434622a8870fd085, 0x569229180000061900da1d44289c587e41cd2222e7f402e2c99087f11514514a2a35227246a3465cc99b88810191a20d01a00000c324860360306f230fd8068000020360306f86490c8c46c4b918e3692882a5562024b, 0x23aff6961544b8a404b4634390f525c402ec3c10188b80c0a0608bf02a000d74494345d80043201a4600099c45cfd92252e35d4b01191d8d897231a1c43d1248e80023143839a2e17472099c578b2910aa80042ea3455933, 0x20348c15502a4751706f80d0351802819a3a631c3143e0040000d02a85e190012aa6e48c0c1a561cdfe823489018d71d137480c8e800174720998c10010c80080d2aa6e48c0153388b85d0097ec00c358ac15e4c83e93d, 0x320742f05e0004668911900103a06a5c1222440025e4610ee873f20e63a618c4048c4740012143a3a40000145c1bc39c0681b4388ca3005144a8a00d52d229392338fc98617aa25469709c8150008c93016089003400432, 0x91424519980442fd0cdd2ba5886e18c484b8a82978e81220022f5311d00000ac0e002034961169148cc2d0d633624474c318809715024d44e3a0949198010411d2508501786e1331220000d87a6764cc000440f23706e000, 0xa5886d16c3188112113a44a5efe8613f44b89347e8e887c4a4d492b02a00048c063008b51600144286e242447f46e6263f58810c40aa1751a39e01c074671b06145f1a6a2064011184000770df022044000150020348e92c, 0x7e8971268fd87c30a0aa5782698470c481d0912979ae8988820340d0474b0610004e4386264284884e8708000023089d44880c9811811618400000a443706b8d50c20004e9221ae8988804880000205448c063008b110d2b, 0x8503080002301a8c014266a572285d1c80b4358708e1000910580fd1fa000483d01fa0006f9d41d0000550813dc39c000150022460302301a8c01452b9144591985a1ac3085d1c81c23080001b0f4cc870800880055fb001, 0xa1d44289bf225710048a4680d0ed2f51402a0006150e7e4055fb0012c048538a724e7116222442aa4ea074064cd054cba578444ac000157ec004dc8c22c039d390090061ac740fd274ff6904064609987096782b0391d257, 0x670749804374b22452e046000008912c039d390090061ac740232743f484009000245fb01533800603023a594b8799541c297207023000fd80a99c00310048c060460369652e1e65511824222d05448800002055fb0c2, 0x2c43f3521c2000180ae2b63080003022a5c448800a631bc0a8008731552680d0000040a99c0128b874c3188089e1e82380d0380691d4b8934e68918ae5529642b44446639d140120000699c4894ba2652c4e50ad4b091, 0x12317e263fa1a63202b81142ca214b9020a4414088000fc201c210500023c179852040000c8570ae0010ba8d190320003f745a9700aa8f48c190488c2098fe85a8e10a43f4810030d622c860c20001f0828fd0000bc29052, 0x7ee0040893a1230e50b82318300d19a351851ac5d8768141d8000117ec02519a358d9080870c20014acea823000025fb8010461bc0918045888695a1b45b4b218c408914bd13a2b01a85c6140380e27947a4692d25032248, 0x7ec025fb80121c3d88e800012044490030d62b0579320fa4f4a5bf70024e9fb4390ec580908e74e29cc26c5c51e3094802318300d19c6c21c3d83b00005ae5461000012fdc00811274fd81b4400ec90a0a90e2341d800009, 0x7ee0040893a7ec1d92e11306d1008524649a1b48741532e95e470360011000880906cfdc0093a7ec4683686d000045fb0764b8025fb80127458090a714e647489c6c82a9b13825736f21ccba339312651dbff2fc44c00011, 0x48a1b43b0920000b5c987600024c9506d0002a87e1e406c000a5a5c5202586101100000404811124fd80186b1582bc9907d27a52c1b4384b8a404b06d24239d3984d1840240000906d0e008bf68801b52110e82a1b400009, 0x1747212f46c90e72c340000130e122c3987c9344900151e39a37c7102a32d2647b0f09c8c444704c08e97868a58054004208389fc340680003bc498e61cc0000480e0061ac560af2641f49e94b00248473a7309a0461c036, 0x4af2611c49990e4486da3b1ac428cd10e8384380003029c438000b107adb4850000f21b0360000882604c0001022b8f60e70000261c245872fdc00c478fa08d0c8270d08d117c6c258398000090030551f2574728e211410, 0x3d47c5228362641f49e86d2961d8881201310e5fb8e116a1b02647121c44d1a07721c00004a450030547b19747c95e23c989328ec898000130e122c397ee0380186b1582bc991db3ba1195287d27b1b11a13682a65d54a3e, 0x48b0e52b8157ee0053921b11b1f87b46c4c321c468000130e122c397ee0050c87304f0ac3408d4681dc468000128d2360771cc00004c3848b0e44900187c9340a8e64e439e3d90e4991840a800870024070030d62b0579df, 0x29677cf51f145a76a101571ae4048711c010260808001542c43f0080100003d0a96e44380007c20240400287202404000b20f235c6b80005e37ceb0680010e07300948b0e5fb8014321cc1386804e0021c0e682a0251f238, 0x4ae8e0468278f84050e52b3ab04a0e43c4c321d3fa778400343c1318f60340043801239a0aa3e48b0e5fbc133369851cc6c259262114990d04060e3fc4fe8ee1017e202000e88e60120380186b1582bc9907d27a1b522836, 0x2a09d3bc208a92483c2268f700e15c0a4909e2872198ba2349610131444089aa8234000483bc2260006f87e11e0bca991000024c83101000241ea08d00037ceb8270002b8409ef02a000493f70130e122c3902a39a0aa3e]
private def c_0_3 : List Nat := [0x91b2393c0920002e8e41cb2540010da258ee4740045453c4680043901305520245338fdc008f68ee46916a258411524926544d1ee01a7a1ec00000bf71ed1de1c80982a9012299c01c00c358ac15e4c8ed9dd08ca960e27f, 0xa28351140e689c65e8d00d0000b5c90f6000204551e51240000480e0061ac560af2641f49e80d4b8a404b4391248d85fc6d0ee0340000901a9721ca45338a40493f7003055212554808e07b1288da4688e92a85743911a39, 0x60454ba12b000110520a40000b5f811d000090438e60480000d87a662398000fc08821c43800012398ad4381240000480e0061ac560af2641f49e94b01a2dd218922b41408c1ae36343a885137e41b4c828f1ed1161fa90, 0x3e20061ca368db00c162664fc1dcc20ba3912293027f04f180120bf21638c8e88d1484ac65b5f2624d8e893a29d064a98f00f083a2482c00023854bde2a60005883d6ce538000df37e4e8000ef2e04d80007a152dc498800, 0x36028925444c40480e0061ac560af3be8da09a54480738658e314e2a24c8a80002c8540a80005403e0a714e0003d0a96e638c000a911cf68658000fc0805f800338fdc06c05124024070030d62b0579320fa4f4ef9ea, 0x7ee2bc991db3ba77cf51f1002398622092626305419b2028bc8e9052210010c919a2d46402a3914e73a09a8025639607c5d0f029c001151ca394000b222a2c41803d1046049580019638c538a70014680280500023cd591d, 0x54a1f49e9df3d47c4c50e62904ac8588a5006849b03a148c941d00003a0e81d00005af989b00006052473000088254540000883f0418830000c48007c05e0600c0000120380186b158036028920582fc21a16546a88ce086, 0x2028bc8ed16a320e8828a42165989b3be256441400058268e49d1ce1960140007c40a4e8000a911cf609b0000120380186b1582bc9907d27a77cf51f1752414858a400003602809a1c8bc4900e0061ac560af26476cee846, 0x42ca883e93d0dafdced9dd0028bc1311d220416000e543303e2e8780740028719b0e6218160007ee036028920120380186b1582bc9907d27a77cf51f100267016086544a8c5f84342c29c0c08315102e15d0e432464e89d8, 0x872a885f84342c0b11782623a0e83c40b3305987304c6fa0ec858862901cc0280001b0144900900a9161c82c0742fd513f701c00c358ac15e4c8458182621e00000900a9161c80e0061ac560af3be4c8c600d80a2485f843, 0x9264b86c02604c0005887e6a809800005016fdcc052ba581bc0499b33a0340000501290c2850e45c1cc05800012034028b70160140000d80a2480480e0061ac560af26476cee84654a1f49e9df3d47c5fb80506c91436a34, 0x15e4c83e93d016fdcc052b37c0483794b48b0e0130324b8a404b13c04c000498320640000280b7ee6029580948a0050dd2ca5d0f112c5444f0e11606f01a67880a2d01c00c358ac15e4c83e93d09827878403826a891f8e1, 0x894874d605d074024000df1022b8d10050000040480e0061ac560af2641f49e94b00a02dfb86f02460110d2b4374b0df00d20209a1c95706d0e29725c544a8ccd4463581741d00100006c3d3380740000280901c00c358ac, 0x14a1741d00b0002c85b0120001f10580e00037ce800d00067205d2ca5c66a16a1b8949ccd605d07402c00001336404283fe7e83d0091800074ad16d2c1161ac028ac15e4c83e93d2966f8ab836a5c668aa42d4b8a8951a1b, 0x81e8b41dbfc124290731c56be29c0009079e2900009076e2480008115c79c3c000060454bd84c000208590d504c00000bf417ea8d5140522c00801bfe33602d2d80d81e8b6159193a25228a13101d17633a2002497e2544b, 0x45a7684581881e55c989033182d88e40006a4659fd141cb169b121b4be32e25c7e1aa174058002003546a80002ed0c6a8000605a46580003a0d41a80005e37ce78b6000004010030d62b0579323b6774232a533696c3c00d, 0x108546a8667505501b0080002c84109015c198330002a023c328d5000208318cb000004010030d62b0579320fa4f4a59db3ba77cf51f1013014cda2f22c404283fe7e8a89518bf0868588e80b06c8d24582609829e05d2b, 0x2025fa19b0a0ff8058088161e12d97f16c0080186b1582bc991db80a8bc8b0364680ee358a404c130810a71241b01d8000025fc5b0020061ac560af26476cee84654a1f49e9df3d47c695a2d3b54b045c0f16a4c4658a8, 0x7e800a0280345e1ac8b0ac15e4c8ed9dd08ca940597f16c02205bfc4b61e01dc3722e8c453891114234619c50d8399ae0080000bc4788115430c618003ecafcfbb1a8dd1ad401f0778f50c899291430c0008216430c53800, 0x106544870a2196000a807c144288000010d60252d4704b602c0a82711a32c000014b20252d4703764a08d249447252472781860013f8260984281d800154204f480b000fd00400901000000a5c37602400001012141ff19b, 0x4810a06180000202004c034b51c12d89e80f4391b1bb48a6702822c3a28b60ac1c4b29552023984b264890db07719c6181519603401a9d2a248870a9f3fa858618000f88447080000296804c704b719c3401501632de5803, 0x20000016b912200004994120a000408ae3e84080000848a6721599ea583cc800000020212299c0126ed2d00b80701d1b0c382a3d0ca810006858358ac15e10c990d20fa32c9e91f12c30c000ef1263c86580000230c04259, 0xbc4d89b0002a4473df23e00016be423400000aa2546416374884b095a1411000035c2d92520a0000c85b0b6000779722040000424533830c010030d62b0579320fa4f4df1952969008050e4588e61449827040882910, 0x781706cb3c0780003c8b21ba374000190be17c000ee102094128000031c04d878136000008020061ac560af2641f49e9be32a52ced9dd3be7a8f893c8e042d2d80d2351b8620a846a35c2dc3064098c8a45c23f4504d89b, 0x894364fd0d9000201e20d90000bc479821800003c8c00ce0003c8670be0005887e698170000012206701287810e4160546a8dd22296258a5d0a20b42d0be375301582b32524aa270620f0000790881e81881b0780c4002b1, 0x27842c8d0c41501702fa151e019c380c01b296c02c6e8604142d9fb640ca08a12b23ee8cca0e627426c0008e78c4e8001152d44ac001152f84140000100400c358ac15e4c8ed9dd08ca94ef9ea3e26720552ca5d0b45f1a3, 0x2124240028721242400001459438ce0020061ac560af2641f49e9be3be7a8f88a80b817d0a8f00e10dc6ca5b0e0000008020061ac560af42c10c6922ca1c464ce1320fa4f4df1953b6774232a529677cf51f122026c5b03c, 0xa1c8b00810142c10c691021361c09d2351ae16e1b8b524a1502a0000321502a0000031ba442584ad0a09d0000025fcce0020061ac560af2641f49e9be32a1c0958788150d29652e0e00009907d27a52c9e11a2124ac0007c, 0x5f43e96d1425ca0f80f30c58a01d84afe57e1944b8c56f6510c18630e00cde3ba00188b5fa9756b4e7cc610b67e1c00032763e5d4a510b7eb0c1d621a2bb0b4380001860211683213c16c000c300400c358ac15e02122850, 0x7c261c0637b652528aec2d43668e2534708a26c0001f080b380e29c564ac4309fc054a28b1d3c9eea38788fe2cab80302bb15ab841052b3c28b8fc25c19814e960f720cbd94a28c1d6ab4032d02483c9c61724861229702b, 0x5183ad568065a04907938c2e490c2402b5f43e96d1425ca0f80f30c58a01d84afe57e7dda5b4c2168b5161c2136408a237b30adbde50f509d02194975136001acb602eafd6044044083d51abd783071081000a574b2973c7, 0x408f01f31a8831229161ef83e50400367652d70e804e85af285a1bd6cc5e4af3d02040029581f080b380e29c564ac4309fc054a28b1d3c9eea38788fe2cab80198700c0aec56ae1040785171f84b833029d2c1ee4197b294, 0x30a408ba94a7eaecc2715d6830b4858b4282cd1e38450146f5d039c2d20280002b03ea7159040562184fe02a5140729e4f751cbe87d2ce2c6b68a10f11fc59475ae507c079862e00c0aec56ae15ec7e15f975294fd602235, 0x3f80a945163a793dd470f11fc595700605762b570820a56785171f84b833029d2c1ee4197b2945183ad568065a04907938c2e490c2452e056be87d2da284b941f01e618b1403b0957e7dca92cc1dabf80d0331362e431b7b, 0xa583dc832f6528a3075aad00cb40920f27185c921848a5c0ad7d0fa5b45097283e03cc31628076125495f9f712a2e431b7b30a408ba94a766cf8ae90b85a5045a3c73846f5d035d2d20680007003e1016701c538ac958861, 0x56be87d2da284b941f01e618b1403b095c23c8fc2fe57e7ddc60700140699734c09c031169c27940280000a0e007c202ce038a71592b10c27f01528a2c74f27ba8e1e23f8b2ae00c0aec56ae10414acf0a2e3f097066053, 0x5fcb859734c09c030e13f56ded64bab673a10b50d969882d99270d187e0680001f538ac8202b13f80a96701c0c2a28b1a8ea793dc788601fc5955da5c19814e95d2c0408b87ba4320cb8056af6528a3075aad00cb40921e1, 0x894e94c61fa77c0680001f538ac8202b10c27f01553c038a2a7ba8e014571671631e21807f16557697066053a574b01022e1ee90c83048a5cb8056af6528a3075aad00cb409202b5f43e96d1425ca0f80f30c58a01d849f8, 0x51458e9e4f751c3c47f1655c01815d8ad5eca51460eb55a019680530414ac920cc63e42c0515c4b94b1170f74864182452e5f43e96d1425ca0f80f2c53f0bf97081a0ca25c62bf52eac9dd21444b6cf5c0c2d01886cb4b9a, 0x57697066053a574b01022e1ee90c83048a5cb8056af6528a3075aad00cb40922fa1f4b68a12e507c07962ae163e0691696d7eed319386518a5d5c0c304350b61e24934b151c312e0340000f84059c0714e2b2562184fe02a, 0x5a049015b0c00ec24fc2fe5c21944b8c5702cf5fa9c20185d5cc8704b70b45a21b2d3129d2b2b0721c00052ba594ba193a44370f11296c8a8e9d0507000007d4e2b2080ac4fe02a59c07030a8a2c6a3a9e4f71e21807f165, 0x2e2d0b4b660180000bb4202e0000fa9c564101588613f80a9472ce038a28b1d3c9ee3c47f1651d6ab54a01a0c6be87d2da284b941f01e58a2e5702bba562540515c0c097066053a58081170f74864182452e15abd946006, 0x284b941f01e58a2e5702bba562540515c0c097066053a58081170f74864182452e15abd9460065a0490f082b61801d849f85fcb85161c20185d4a53f5810cf82710b1eacf4a09857aa03000367652138063f56b896ce7c2d, 0x7eee04c2817652d702718c3a0fd59f42d168d98bcc3f25e939aa45417001c00175294fd6023b346a5760fa7f8d52287c8170001c00fa9c564101588613f80a9472ce038a28b1d3c9ee3c47f1651d6ab54a01a0c6be87d2da, 0xc27f01553c038a2a7ba8e014571671631e21807f16557697066053a574b01022e1ee90c83048a5cb8056af6528a3075aad00cb40921e1056be87d2da284b941f01e618b1403b0957e7dca92cc3f0bf97081a17218c3800c, 0x5183ad568065a0490fc2fe284b941f2fa0c62d1c09850cad7194b66318138bc94c8921150eb4a0340000fa9c564101588613f80a9472ce038a28b1d3c9ee3c47f1651d6ab4a128c0ca25dc0ba02880300001f538ac8202b1, 0x5c02b57b28c55a0196812401457003833018d305cbf70914b99481a09d0b5faa5b0340000381f538ac8202b10c27f01553c038a2a7ba8e014571671631e21807f16557697066053a574b01022e1ee90c830485c02b57b294, 0xcb40921e15f43e96d1425ca0f80f2c52a4b855f9f7018d305c86303405c0300003ea7159040562184fe02a5140729e4f751cbe87d2ce2c6b68a10f11fc59475ae507c07962a940c0aed2e0cc0a74ae9602045c3dd21906, 0x152de0098001de5180600003204c050000fc201c08070001f8030060014ac0f84059c0714e2b2562184fe02a51458e9e4f751c3c47f1655c001c1980a2b81815da5c19814e9602045c3dd219060914b856af6528a3075aad, 0x3e2718053d5188c819401a0140008a8ea0340000085485616c042453394b0ce901a5c550618020061ac560af2641f49e9be3b6774232a53be141512a300c4409d01842c35c8e92500e02806183026d6c0684c8d405c0007a, 0x8ca94280430300390b05c23a8547806700e030c181e8dd2212da5885b0a05f1a31bb1040f8201f64dc060001621f9a80200001f84038503e000010030d62b0579323b6774ef80a23e4510981c03c0005887e69e070001ea, 0x3e21402a42ba594b8ce95420216c0bc0716c030fe8d242c0f09e12b2162a02e05f42a3c0338073063648225b8dc4140535b00e0000085402f01c5b42b0b60212299ca5867480d2e1860080186b1582bc9907d27a6f8ed9dd, 0x2741713f8680191a80980d018000a80bd0180000080848a670ca8c300400c2852ca5c5500322d06422c0284100c0020198083707c9d27f0140000080848a670618020061ac560af2641f49e9be32a76cee84654a52cef9ea, 0x37c4000323600e391161803334b29700600052c3b9843425a0038000020212299c1860080186b1582bc9907d27a6f8ca85000f00c0552c00d4b8ce84303055080a165440420c00c45a0c8458050820180000180600801c1f, 0x7a6060000ff73c05c000302e60580014b114684b40130000080186b1582bcef80c1064c4098171c6058060000320580b0000361e9998170001e4650130003b840821018000618020061ac560af2641f49e80848a67028195, 0xe0000099c2ff0ba1b90923c1fc7835103c00000aa202c5fc0b8000f85404c816000005298020060343c25b82700c358ac15e4c83e93d3be7a803813916382430260990b9358dc2151f40b25f02f190e913403001c00090, 0x2b86f8811280300000101030c0340546d04d204032c20080186b1582bc9907d27a77cf51f148a6702822d8170ae1341b4b6036871193a240517d1401801c8193602e4c40f2a317e03a2ec6744097c0944a14b1f41d05d, 0x902a188d8170001acc227f04e23409000a5c5500400033902e1a52ca5c01c000010a00212299c1860080186b00d0151b4032c201c7227e0ee6108b4184fe09e8711901945205d2ca5d0b50d2608fd1053127d8c91ed27006, 0xc4612299c10c5fe170074b703e1b808a580787ca7e1b49460b48748046e432628c8882209594928a8b101f0000043c25b16c914ce11800400c0311602405e0b48748046e432628c8882209594928a8b101e00000528938, 0x2e0ac0000103f0140322f1f29fa873f205808c108f38b201c1352c82c3692882a0000040315a85c01d0e25b89711207a204e319013000003439f9006468081289381928f94291b9300840000690f2191f11b04000000c05, 0x4a305a43a4023721931464441104aca49454588040008cc8be873f20540000080603e0a8ce15a10c5fe1700743896e1f40f44c8a22a49648e07c000010550151a0770574ae094028168f87025384c0a80000100c2181017f, 0x43c9ca23476a5c9269602b22c05c0941605600000a2f4fc0ae0b253056002870738568b9f942184c941423f605689a2a49147c0ac0045592490015800002568ce01f80a018bfc2e00e0210e25ba590be07c3703c3e53f0da, 0x1000000a5b81e018ce1c81740201201f80a0ad0e01e85e078000014b703cad19c80a0180f22f1f29f8cec59a5836928c1690e9008dc864c5191104412b29251516203c000008020060352d95a33801a2512187b19113220, 0x4690bc3b817a561ce0940ba1c4651f25b45f4521340f4a687a43c7e4d6020002340ee914030210408bc0b8170000060281f0542d80100300c670ad0ba3900201201e8171a69652e2c83e61681782c980ac012882564b124e, 0x4b687a1845d476978a044144c8a13ac9603c000008db2250552dd2b0e704a13c1c3a20ee101ba43d0c22ea3b43250220a281091ed3729290e1a08704902e0780b8001621f9a981e000208678170000040340503e0a804245, 0x92f2651326d2810c11d81f000004041bb012968154154aa9092cc704b71980324585f0cd219012ad25e4c81703d05a43a6e4db1ee1823b2808991449191b021118170000064cc974b6079faa3b28089a48c8d4ea07800001, 0x8829253a96292a8a00b800002018040094b519a3802a4b70552c8173385680fc870408722e25e8829253ac9544d2500400089497a2ec7c4e40800000102e568ce0083760252d02a82a9563825b8cc0192042f866870ab43d, 0x91667217a634c887224c6422e96e1a821000004ce00800c5fc434704b605e00467a1c4668a45d8b898c0b8000026700317f10c5680401703e8d917c3302e00202c152544a00f800002670bf8868e096c1021c8b90bd2f09e, 0x1920900040f8c88781080005afa40b8000020200319c2b405d2d40546ca003b80745e3e479c59a5902c6d25b4a303e0b02610d0bd3221e8c801c0000180aa00ce02110d0b803a1c4b70fa1ba2622f1522824900e00000a80, 0x8c14b29bd2fa674d29a82b00000602a644380852dc0b8c14b29a52fa6609800001a1c1cce40ba4b40080186b1582bc9907d27a52cef9ea3e30154007716c2181242f1ec9908581706a2618f10326c0852dc0b11705928a58, 0x30c248360e66be0c8005379120b00000100e968010030d62b0579320fa4f436c05010a003b8b648a0d80322f1f343a88073a260901343e8888992e8d405696c3c40f8c88a24b247a349460b2208822dc840a404c00205c68, 0x61ac560af2641f49e86d2962d92283600c96c3c0324c80cc51c4748712c908e709a1d8190009161ac8bc3014897c841608960cc000010f096e45c0522c130010030d62b0579323b6774232a504319217a5f88e45c521c5, 0x6502e95d2c06645e9783c0571801225f4870fc7da7a8aa0900014b4c90be1f0864f50fe99a5fa6c4d02687607800000a5a06502e9582680a0214007700c28e901642cf059288330000040425a80aa001348b1ae45803802, 0x2331c12dc2f45e1ca8a2638ba098000012fe00a028035001dc108865454ae0f40b4b6036079ba0e67449882100000602c7085e96d320210420000080748a0d8040064b400a028035001ac560af2641f49e86d04c45a4582c, 0x4b29551c92c03c0780047085e0780f00000209003a4500c0201080986690e3825b85e5fe9587323209a0ac1c4b29551cc1292f264890db07708233a1e8bb0c06a23ba3450246a7804c0000082400e9140300804202619873, 0xfa4f40322e0e60410b0431a432e871013389141b22928643c9f00803c00016b940100000080601001d228240420263842f86696c0f28045f002459194c74522e8070000041302400e9140300804202619a432ff0549501f, 0x45ca003bc1e056000008071e800c358ac15e4c83e93d00c8b83981042c10c690cba1c404ce24506c024058961ec0980003d1feb80120001de5b81080000c01d17073a1c90cce24545207a2a81e00001c7a0030d62b057932, 0x3389141647085e96d0fc6e8c898c13800544a8c9c82c000004bf80700c3d00186b1582bd17073020858218d20434ac37c1a83c9fc0a82783a030dd02c8e0025512a38dcc9c19027000454ba8320000642382c0000180386f, 0x20858218d204232c1250e20290cce24506c3b037c668e00aa17a5b0f00350fc6e1ed19085a1e1a615c158177ea0d44c1e66541708f82c3b81a0190270000f5d1032000454b782c000454bd02b000004158272fe01803a2e, 0x34c2b83a06400000a5b04e5fc130071e800c358ac15e4c83e93d00c8b83981042c10c690cba1c4052199c48a0da1f44b4529292609c4e439e3dc780ec134150000025fc1302700e3d00186b1582bc9907d27a01917073, 0x1be74c1f0001dc1601e0000025fc1300600e8b839c5d8c88601d8000025fc13aa35440980380645c1cc0821643f190698570740cc000012fe09d51aa204c0780380645c1cc08216a1c90cce24505487c1947b49c9322a82a, 0x8a000a80b30820000097f04c01803a2e0e74392199c48a3d0018338960ed390401380342000000201803a2e33891439d0e48712cbf827546a881301042c3d00186b1580f1391608fa0e81f0402a6100000b21421000002f, 0x4038f40061ac560af2641f49e80645c1cc08216086348108245341eceed0e486671228ec2321bcbf82604ea895182a0660ec2044b07842d391608fa0ea8a25e0821151784769b1b80d0260002c41eb6408e000a80ce, 0x152ddc1500000c01d17073a1c90cce245a570be25aa34e4756238270000041325a00e0187a0030d62b057a2e0e60410b0431a40854d07b3bb4392199c48a3b08c86f06512d3903c8fa0ea8a25e082115178470391b80d01a, 0xd62b057a2e0e60410b0431a40841229a0f6774991dfa1c4052199c48a0d87606f03409413a1e1a615c15c0c808fd41503354663c0b835130811953220b80b0489113b8e861a8371cc0680008e78a0dc0001d06e0cc0007a, 0x1304459101600006da50270000041301a02c1a52d0b600e3d00186b15801917073020858218245341ecee8af26477e871013389141b02504e87869857818a8c0b835130c888895306e63c108000020992d0b600e0187a003, 0xaa05c0000600e8b839d0e48667122d2b03405a17c4b5449c8eac4702c0000082104c0680b0694b42d8038f40061ac5600645c1cc082160860914d07b3ba2bc991dfa1c404ce24506c8786985781809d5108731e05ca9835, 0x15e4c83e93d00c8b83981042c10c690cba1c4052199c48a0d8378164b62680bc604e406a20c4b2b29382b83292c2d4438211ec09c97029364020040001dc2041482900006c3d33a04e000220c7042000410b21a2068000ee, 0x47c9da48006000020038f40061ac560af2641f49e80645c1cc0821608634865d0e20290cce24506c87d0c0a58971f87384d0ec0400000600e8b839d0e4866712280843e86052c4b4e40200000104c9680f0071e800c358ac, 0x82aff63c274449250040000030cdfa4704b71062aa2982a9ee3327e4e9259144082328646a416a389a00380000201803a2e0df4ac3999ca1c9152181e04c968040108c91ed2da4e8031822ac414c08a20b2514b09aa4cc14, 0xd0c52d0098e096e2e9bb88092d2124f898fd217c3300e9100411902d4506a4794600410e23aa57059fe86f00e0008ca19a28351184164740400b000a394680800000201a18a5a0131c12d9bb88092d210738010211721c, 0xa1c4650cd141a8978084164d001c000060e701d170c102c000008061e11c12da440101ce004078108b860c157fb1413a49644802000006a1c464dcd141a88c00823aa3705a4b494458745fea03a568905d09e80602000001, 0x52c88290fd0540ac000a911cf6c150000882801480003a0e41380005afb813000002018ce52b04a1e03140910e0780050e2328628a5151a864c0801700001800c31881130049bb4b493d2124b8e096e2e8070111062a016, 0x43a1acce01e42ea346697f1342d8160181d00b0004412b20b239832058000031b55060c80000148f1d24a282058000008062689ce2e0b64b4009fb00343a1acce0ac42ea34579df2647a83e9f127a52c2681e18442413027, 0x2019fb0e98823ed0ec614b70d8488d006e0010e8e98940d80000101296819833000004034002fe1ce384074b68ba2ec307ec9c52ec4182a53d2aa6792f2651d83300001800807a1c05e3f0a54e64d015809004fd801a2c, 0x6c85d46839058000008060e60e4bf83a80e2e9171c81560e400006012a8d510bc074000030010e6969fb21d45c3a62547e857104ac8fb06e33601a3546722d2ec6e4b693a1b46a92c244190bb92b05112a774b10581c800, 0x46b1ba45a5d0720000080600400c358ac15e4c83e93d3be7a8f88384b70da9790813e0e4151070760ba2f533a680b80004405a1e47e02e05c000620a863c0ec000b213a0e40000100c5fc0b0cd02c000030070581cc19bf6, 0x20181cbf601296a384007e496d1845d8610212ea4482aff52ca2d82c0e4000010e68b81c8094b501c1c80000c00439a2e8574b10ec7e32a0081c00342ea340b06b16c2b0579320fa4f4df02e8c20ea01a330720e400430, 0x9e0f0000190a20e40000100c67004bf645896c4d0b50e8388160000020180382c0734380b9b98fc2949a02b012009fb0034588743599c03c2b10b8cd15e5fc4d13216c060ed89f3ba1a42303b54a6380f000120ee81d800, 0x85f1fa8702c8ba06c0d8000020185b1b985e024010030d62b0579323b6774232a53be7a8f8bf687d0c03a2440f0ff00c22931d1481d86c35a27d0a8d510a0a89000e21209c149fd6488581c83c03606c0001b69206c000ee, 0xc9ce1780900400c358ac15e4c83e93d09a52dfb21d3394ad16134a1c0612d89a16afcc710a707427c110520ec09c000fc03a0881100000c004010031d0fd90ed2b0d64d2180180f0fce00a314c11ba0f262030000ce52b, 0x8a429c1b83a544158110352ae470291ff13e3781c83700037ce60390000180081e00e05e3f0a54e64d217c3e012009fb00345887435d2b1582bc9907d27a1340dc4b7fc8a41380d16d0062ea604990592c2709260a400001, 0x8e0003f08071210c0008f05e6582000005e3e01e0000883f04603b000004030020061ac45a2d00b0d83a0b02180e4000060028b9fa00900400c358ac15e4c83e93d37c52cef9ea3e2876960383363a4cabfe882a45128fb, 0x47411c002437ec1cc96a2e0860000080645c66cdcbf40120080186b1582bc9907d27a6f8a59df3d47c4cac3a0290fd2dc794990d913c3e16055c7e91c3fc378e083b079255121c02181000003c0804fc218470780003c871, 0x4b687a0401e00001c0f02906601c0000100c0ddfb0094b40ce3843380096d1845d8610212ea4482aff52ca2d82c0cc000010e6875171951d31f9fa42b336a48048373720e4200744b718421c164a68e823c984a80dc00138, 0x15866dfa19500b02045bfe06e6e42b20801c0a8070007fc90e18c2b8751852212d83f0591d24182108d0d47c88e97531c6e06e0000301e8741cdfb22e3370ad16a1a7fc10d2241f88e99131c6e052000008094b51c1fa42f, 0x1a034c4583a0520881a82a2ae470290a86b2088000ef2d60a8000b107ada01480000c1cc0f3f645d0adfa0e943b0e814c0801d0d83a0a7122ffa209591a08964a4954940380000100c0080180d8741cdfb22e8574b01c06b, 0xcc0c04f80f63e4347283501e000591501de1f0258350000640780f0000c0a3830000241d802a0000040301e01c96e1b0737ec0080186b1582bc9907d27a6f8a59df3d47c50ea2e8574b01c19b7e83a4ca87414e24625bfe, 0x7e90accd8ac15e77c991ea0fa7c49e94b37c0392dc3604405220c793722c1139578ac3f52611c87c310541fe1bc7041d80f44886a4a8a5078a48070000020192dc3616a0080186b1582bc991db3ba119529df7ec430c182a, 0xd497e0fc1647811e12a540bc371431d52748740a2648f30f91383101e0000080687496e1b0020061ac560af26476cee84654afd90781aa56868ca90c1806f4150666ba0c0078000020183981e004fd801a1d45c6547486b, 0x4bf05a08a530440000300100400c358ac15e4c8ed9dd08ca94073f645883c0d3f47fc03c3a2444b61e006bfca56868ca8051806f41106c1ccd7807800120ecc110000020180750e7ec8b1ff1b97e89ca1d25b86c2c007c01, 0x60000008064b68dc1027e883070a7d2ba594bc1600000c0053900ea1c009fb00345803d1721fa570be1f44b0588a61d0740f0034114048dc8a01541602403c000124fc4580900000294d1d24108f26249a8605400000a37, 0x4588b911416a572524b2534ed0441a80000296e0226382b0a53a26d92925a43a764a720c1a80000201c0701714a9c80780937696a383f485e96d0fa1e4e6fd60214d4be98e994660580c214a6d4d320c1880000296537487, 0x43c9fa03c159114391626d4610a220a6f0620000080688093d2d00903c01c6326580719a209554600c40000600201c18c31880024dda5a03c93d2124b8e0fd217a5b43cfd6022638cc0d51ba65882078000014b687a02035, 0x131c12d9bb00e0c53992106e98d3fc038cc8790fbff8100b00bd3229a0b0000010629cc90a5a0131c12d81e00f01233a1e80f439184418949253aa1751b2524a83206e000030014b40263825b37601e2024f4840c602467, 0x4e512a2095942ea363903292a9253bc6a07200000806862fda3825b8751b91ac0343e8ba2e0734300dc0000100c01c04a5a8e00b22e1880629791844149e9253ac409292540b87380e898160008014508c8310000040325a, 0xf10e80946e4fe8d64503b0000040302c862fd80f27e06e0e439a2e1d287601c2ba580e10ba8d07496e1d46e46a0e4000060030da352324ff104acc6e49c9de4b4950640e8000060020781627e06f0c403d0e02e8c05282b, 0x7885c1d0040009c84e03c00001a18bf63380d81b00000c00496266370459314412b248e2524e4ee3c146c9692a0c812800002018010038630e8020740789980926204a21e250620080023746a4fe0f00000100c00801a5b, 0x6c85d468cd0745fc1c80000c0041600200607803a5b0f00361d0120763c23726546f1041b275492a364a495064094000010580080181e0720123800d0760100000100c0e49602c862078038b60770d8020258d48c81b28d, 0x32a8b80381a41e8684f25b05d0da208291220501280000201a20c36862fd8118d01230e80a0130000180f007058009fb0030d62b0579320fa4f40202586c0f01c9b80eea001b0cd0468b8ca9be026010000060030da35232]
private def c_0_4 : List Nat := [0x4a28f64c0390000180f28d42e01c1e4317ec04c66c702b20a6958738154380ba1f0571ca39832058000030018e02da18bf645d00e0526404b17c148000020180f3f68628769603851a85c010030d62b0579320fa4f4df0e9, 0x4030070790da18bf60080b0ce52e06c8b90e829a589121743d3010e92541f0289923d02900001800c3600400c0f2170584212243a0723345a97f13e2d81600000c004164367ec0100f4700534ac39980a1d0591e047, 0x201a1b2448751c05b0020061ac560af2641f49ec317ec8b8caa1d37d0281752c05c0000080642f0d80100319a5fc098b62109104fc3a16a04c0000686d0c5fb19ca5c0d91721da589121740a3011660b23c08f0952a02c, 0x8dc9380a4961220c85dc958288952c416052000030070780780202c0271c01c95951a85e18bf6a561ce0550e02e87c15c728e60c81d80000c0780383c0080b009a8d42f0d9fb02ea561ccc050e82c8f023a3a47b2601c800, 0x2169741c91a14b170541fb04a09a159800774380e00c0780f48989f0d20300002f3880f4000790ea0f0000aa3d60ec000932760e400006002fd80201e00f0d81e02905885d468138e02d81cc412b20ed174038140962fa63, 0x7ec0100f00ca561ccce18002f05a0f25346609601a3d43f2622e2510180021252b04a0000080603c0a52dc3a1e00080180d0f01ac560af2641f49e94b3be7a8f89db862fd80200745c654df4032782791ac6e50099235c8b, 0x7907c45a2d00a030000068750c51aa648dc0f000006002fd81322e0180a52dc3a008078c041683e94d1ac258dc8fd404858d69501d80000c004060297ec0100f52b33860066c162fe94d288259308f41300000c00414c31, 0x4c0000080601896804c074591c12d81e80627916bfd00e882870f048910527a494471024a49502e0c815a8d894098000060020100f0027ed0c4018294b70e87800c04c8b8ca8e943a0ee9603851a33698d2f29f1e41947a, 0xc004060094b51c12d9bb03c01e01c0713d4391622d44009a2024f48492e20c1584d1e53da532531ea4926b04c0000080604c0312d00980e8b2874704b607a0189e3760100b82b8b89920aa594844a1374564668aa1ea9e, 0x82a0a63327492c0ee042204511e90f0290000040300c37692c1306f4850552d0090531993a49649f1c00201e00e0d62e2198831e8042287fe0ec0000104c1bc061bb485055278094b51c12d81e00e2793da2043d1e814800, 0x4c1bc060094b51c12d83b8b89c40bc418f502116a287fb1592203b000004030298800983780c01296a3825b03c01d39a1e242ffe044411e0912871d1372ff501d2b1740ec0000104c1bc060094b51c12d9bb00e93d2124b, 0x8e096c0201e00e098378298800ed2481f43cffc4f0308520f40f8009211491d83d0000180083b0531001306f0180252d4704b66ec0201e00e6222e0170621ce0425d03e8aa0ac564b295533c879328fc0f80000201814c40, 0x84ffc040080000040600403f0592ca5a01201c149888b805c188734ba8ba0a829000004030260180100fc164b201d0fa7343c485ffc298829041480000203004a5a8e00100fc164a696527a499200980000100c03004a5a, 0x88092c0421e8102781ac66010000008060531001300c01296a3800403f0592981e8b8021172293380963d23d4d1260040000020180625a00e62004c5c0626ec14c404971c00201f82c94d2c81e82b0993a52b92925860a24, 0x1202203d0e8e096c0f40313c0980201f82c94c14c259308691d4418a89a23e05d2c03201480000201c0600901100d3180403f0592c81e4db2214048547a9ae1e8290000040300c00807e0b25901296a3825b37607803829, 0x4e905403800002010060094b407e0b02601101e8711900f170188d40208e934441008000008060180252d4704b60780440313d01c0201f82c94d2c9bb00e98c14a4b88005d320a591086936c2500e0000080600e34c0625a, 0x26619c0b8a25105440f0037920340600005e6f00f0001042b8448170000642c810000454bc00c000010009bb4840252d407a1d1701880749747646c037e893c044154590a20b23d461150040004fc9ee0b47a43202000222, 0x9109bcdc99c32b0f4762181b8178be8d80160302084502e0780e13303e09814810716df8178d5646030000932600bc000190940a40028726a0980028724c07c000fc0882200f0002a023c3701700001800c8841803196810, 0x4b627925d0e8b80c403c9492c8921322c49f4764c48d47b151184168229d90c17d1b122137c7a0182c22401a41e83006000008004dda4201296a3825b13c92e8703100f2524b22484c8b127d1d9312351ec5446105a08a76, 0xa3b2363825b13d2524b22449f2621323d4588607619c8a8655181b90180e53dc7a4e40fa240b0020a202084503803000006a1c8546a8670200700b9d87500400007c3f205c000a911cf7008000008004031bb4840252d470, 0x4e21cd13a1d21f1e4060000080040300937696927a42496fd201c7080f1712dd0e06227803c9492d4768fa2491a0212980ca55262134118608f50c45448912291528a4949804000008004031bb48496a870098b80c403a4b, 0x8802943980f7fc06c06000008018040027ed0c40186b1582bc9907d27a03052810a561ccc050e44547639a838e52349a04d02e07007bfe036020000063388f466c138048cc0e0007e80ac0b80044e3a50e90f8f204000218, 0x208600701648f2524b2820200001980e01c000008062431e61e8a58fd1c92397f8b83340480f020000030010111009a21da561ccce180a1c8600b80900400c358ac15e4c83e93d09a0306681c81309c12a5301800003008, 0x19a070000060020222000c02048439c2ba5805c1c21751a0580e0328e71e923816000018020018560222000c0204850ba8d02c0c92d47a48f4764ac2282092512a3d4ba0e89c416038000008094b501c0b8000024861ec79, 0x37207e2e0b64b40081c003a580792d8788743c12202213f148a7c6e042049064162fa0a80b00000201a2542e338025252a20040e23d003a580792d80d29f0e84f8a703e0001606a03c0000080642ea34194738f491cbfc5c, 0xd6544018080000740c83f0320010ba8d0640680000100cfda0aa59a1c6ed184162507441a202396058000060111000601601cfd10c00914b1f80780c000004030088800300812102d4391621814b1f80d20f0386721744a, 0x4f705a0aa2c01800000806011100063f60126ed2d0177e900e3845ca1c4652da715240c68a8d413c974c9c15a349564bc8d93205a20a4929f2551d81aa5c9e22b19c8954b09427c2690700a81127a1f49901915e090910e1, 0xa1d0541422c43105a3f2534c72624426d02c00003001338030040380794b12d81e02a000030040020213985d3590c62000937696927a4249605dfa4038e1438640c64c296e2a4048ce0a003d1d92925a46a244d709647253, 0x46098e3381d000004044034c805e8725a8e096529a3a2712600b05e1b81686b13302c00003017a1c0321ec2e80602141a78880990140162508ea0ac1645806400017a1c0a00b13890c0580000101100d3200c4b405d2ac70, 0x92d2350ca5e4488f60b4254a6074000060190ba1e81906d129259218800640000100c0321ec2e8060200aa5a02f1c28725b03292e2001603a924a7c9548888e184164c68c2338190000213250e019249374154588620b47e, 0x92d23c0a01a47f2380a00000300c0ca330189680bc7003a48620a4f49207c10c9492a068110004470593a92c04200000a594a72400f80000c01000c034b51c12d89e02e6ec0c80c0111006324b48493e33c7900f47639494, 0x8624840403c02a96c09815000004044030328cc0a02237605c0e816a1c9901412882d055160140000040a01951a85e0180807896e0502ea56088000040020180cc03018020113f68620f1321214b60de20c0a2b293a95d1d, 0x400e18bf60180200ac134dc058ce038a58078c000a4b61e006c1f024020000060020100a0098620200ac134dc03090802006fd86681347a5fd2d87801b0e92223f9329468ed1ea4060005416024058000060020300a009, 0x14b4ad0f86f85f0f807a298fc4d02681b89609c068b68031753024c82c961384930040000300c010fd004bf68620390c0a58fc03c0400000c004060140130c49080806d104668134925fcacc959280680400000c0040a009, 0x3394390c0a5004028158cd2ff0260109a0470305b26287453e3700c8f510514a2846e0aa0b0020000613900c000020030027ed0c5170734306710f9210200700500000c020008020061ac560af2641f49ec317ec8b839a18, 0x120080780a4e64d22e2920224f43e93215e4894fa163666c00800b0000b5dc8100000080080b0160000100137603c0000a0131c00680000402404800015439f900c00000800a5a01400000806010fda1886f45c87e95873, 0x18080087ff0c10f0130000240600201e0200300b2430bc088c187b12925a2614d1e8090000120040100f020028040068b80461780b0629760aa594ab05a13a30040304088000108b90c073022000068014b60400000b, 0x140300980b24253e3cc4149714801a1e45a8923f02a06305918003000040068018088dc0ac1602c7680295f00600c0000a02074516c0802c000008024b2906148150000180780d02404c05921894911fe9a0a594ca98014, 0x242048098037fa91220a4f49207c0a0c101c7205d0214470593ac664c872c0280000c03c06801014030040141820388c81202602c90d2c00691297c41a64924a6d348ea0c68a8d444c64e8d4950060000080201e0180400d, 0xa645369a031a2a3529b25d3270560e51a4849569bd3891b26412d3a4774e5ffc560271d91400300001a9599ca5aff6978050000180680101002c9081202600dfea4488292402c95928898018000100180080d0040280480b, 0x8e50be2a8314600d60b44c4a69120894589148a94524a4c00c0000501e009210020000140100149e0380000501e0092580b00000c0344000a0000400c0061bd0f8110060000680a0180080780601002c01d2b0e6015fe919, 0x22d1f22ea5f00e0000180282a00c0000601802c01805004020050100274ac39bfd84c4652209114e8ec3242900e87a8a45d00c0000200901c0280600b0040140400101a0180186f45c8a69587333888a8ec8da3f23893a3d, 0x140124700e0000124c00c0000280251d0080000380300a9d00500000e0300503100e000030090151700380000c01c03000006014068010100080580443801d3a27ea3b2348dc9891c94d3dc8700e0000600301404018c67, 0x4002670008000020080080001000c0111b004000008040080000180447a010000060130bc0200001401005c8d0060000600e0020140180100000e4380300001c01a7e006000018054f60140000d00294c00800]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4
private theorem chk_0 : checkSymLeaf 480904 1685152 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1973 94 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1685152 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 236192) = true := by decide
private def ptags_1 : List Nat := [0x5e4710005a4710005647101c02718b, 0x568710005e6710005a671000526710, 0x5e4810005a481000564810005e2810, 0x568810005e6810005a681000526810, 0x526910005e4910005a491000564910, 0x5e261800568910005e6910005a6910, 0x526618005e4618005a461800564618, 0x5e281800568618005e6618005a6618, 0x526818005e4818005a481800564818, 0x5e291800568818005e6818005a6818, 0x526918005e4918005a491800564918, 0x564520005e2520005e6918005a6918, 0x5a652000526520005e4520005a4520, 0x564720005e272000568520005e6520, 0x5a672000526720005e4720005a4720, 0x564920005e292000568720005e6720, 0x5a692000526920005e4920005a4920, 0x564628005e262800568920005e6920, 0x5a662800526628005e4628005a4628, 0x564828005e282800568628005e6628, 0x5a682800526828005e4828005a4828, 0x5a473000564730005e2730005e6828, 0x5e6730005a673000526730005e4730, 0x9906201091062010890620100568730, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010994620109146201, 0xac4620109c46201094462010b946201, 0x89882010bd862010bd062010b446201, 0xa9882010a1882010998820109188201, 0xbd482010bd082010b9882010b188201, 0xac4a20109c4a2010944a2010bd88201, 0xbd8a2010bd4a2010bd0a2010b44a201, 0xac4c2010a44c20109c4c2010944c201, 0xbd8c2010bd4c2010bd0c2010b44c201, 0xb5222010ace22010a4a220109ca2201, 0x99ca301091ca30109c883010b562201, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xb54a3010bd0a3010acca3010a48a301, 0x9c4e3010944e3010bd8a3010bd4a301, 0xa48e30109c8e3010b44e3010ac4e301, 0xbd8e3010bd4e3010bd0e3010acce301, 0xb5223010ace23010a4a230109ca2301, 0x920c4010bdaa3010bda83010b562301, 0x9c8c4010ba0c4010aa0c40109a0c401, 0x9c904010bd8c4010bd4c4010a48c401, 0xbd904010bd504010acd04010a490401, 0x9a4e5010924e5010bdaa4010bda8401, 0xba4e5010b24e5010aa4e5010a24e501, 0xbd8e5010bd4e5010bd0e50109c8e501, 0xbd125010acd25010a4925010b452501, 0xa4a250109ca25010bd925010bd52501, 0xbda85010b5625010b5225010ace2501, 0x9a506010925060108a506010bdaa501, 0x94506010ba506010b2506010aa50601, 0x9c906010b4506010a45060109c50601, 0x94526010bd906010bd506010bd10601, 0xa49260109c926010b4526010ac52601, 0x9ca26010bd926010bd526010bd12601, 0xb5626010b5226010ace26010a4a2601, 0x925070108a507010bdaa6010bda8601, 0xb2507010aa507010a25070109a50701, 0xb45070109c50701094507010ba50701, 0xbd107010acd07010a49070109c90701, 0x94527010bd907010bd507010b550701, 0xbd127010acd27010a49270109c92701, 0x9ca27010bd927010bd527010b552701, 0xb5627010b5227010ace27010a4a2701, 0xa45280109c528010bdaa7010bda8701, 0x9ca28010bd928010acd280109c92801, 0xbda88010b5228010ace28010a4a2801, 0xace29010a4a290109ca29010bdaa801, 0xbdaa9010bda89010b5629010b522901, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x55400000334000001d4000001c4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x62c0000061c0000060c000005fc, 0x7ac000007940000078400000774, 0x8a40000089c00000894000007bc, 0x8dc000008c4000008bc000008ac, 0x90c00000904000008f4000008ec, 0x9940000092c0000091c00000914, 0xacc00000ac400000abc00000ab4, 0xb0400000af400000aec00000adc, 0xbb400000b3400000b2c00000b14, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xd0c00000cfc00000ce400000cdc, 0xdf400000dec00000de400000dd4, 0xe4c00000e3c00000e2400000e0c, 0xef400000e6400000e5c00000e54, 0xefc]
private def c_1_0 : List Nat := [0xc3001188d2f4fa7a89c361cb28199622632e984bc012e97cb800470c1a40f08851641071858e072bac4002110902e1c007603c22140885c84e2572c3bb0c001c0e5752100484bc5e, 0x319da190b2c80916781c0f958b13b82cba057a21024150c38d381e3b8011a8c97e1809883b1665e0001012150c3b1e4b8391e2c31000844270e0886618e45c2d969db86000f076b9, 0x9c831a003bc20c676c5171058c002251587c5800ef86c3a2f0c00979dd128ac498ced8a2ca04ee002f4fa7b3298cc25c18c50000f887883c1c0d8c62400160a0563f88004bc0803, 0x461a40d0c97a18ba5a752b6640e98bd1f130094ba00281035df000c517106ea2ecbc012f3bc221386c60180f0c319db145c41ba8ba77001df172f45e331af0050301719c60002212, 0x8b07014da3609db4009bce67138001aa753a0008d59237715c329d4e800b01a4f48c012291c88005e9f4f6f161995de63309758851766bdd0412f0017a7d3d3b8be1109c5e1c7a07, 0x2be24b2ee46960110b1d000ee3a2f4fa7ada2ce29d1242e07a449c4e000bd3e9ecbe4922974c263349b369ae3f9bbbdb4009797a7d3d9248a5d3098cd26c9d352954d3a134e1b314, 0xbd80131fc007a00b0978ee3a45a253908848f4e4602e169da5b0ec313c08b12310c3fc6b5de00c1d00074892f4fa7a7717a7008694e000bd3e9e9dc5ef81d270d207024291471, 0x9e98ced8a92489361b743a4b43d0062e13081d17a7d3d1e9dd5ef509aed389323929d0e92d0f4018b1d17a7d3d3bbd427001eabe1308c50a1361b743a4b49c00031e0f60993d8077, 0x11c51b0551306ccc7607a70002f1fb0136002f4fa7b61b13bec96bb2d9ed169b51dc003a2f4fa7a3d179dd803d000e8bd3e9e8f45e931fdea0077159dc017b4d9dc003d84c20bd3e, 0x4d8f6c2f56013ecd65b1cba61319954aab56ac56ab69e31b69de0c44a29020f91bdd0a050342d3c008a362be0faf225de00352954c0c8a45448da00270d4a513366281e061d93c00, 0x9f4f6c277b3596c72e984c66552aad5ab15aadbbc7a3a7b1621c5701211ec002f4fa7b613bd9acb63974c26332a9556ad58ad56dde3d76214ae03863d80081aebbc005e9f4f47477, 0xa7cba61319a4da713a77a05ee8d05009fcf80000c16ff7b80036f777800bd3e9e8e8ee9b1ed86cd65b1cba61319954aab56ac56ab6ef7b1a9ee9c0dabd380091bb0ae1951bdc005e, 0x9f4f474774d8f6a29ca813d5e47a753e5d3098cd26d389d3bd02f85634cc29c001860120090a8826230800262b2118e0000088a4806130800bd3e9e8e8ee9b4e13d5e471ed46a14e, 0x7b3be46af4ebb966392bc3874002f4fa7a9e3b8e93893144ba6131994d26c6a9d3da70f60017a7d3d4f1dc749c498a25d3098cca69361ea05ed389d0ada6237ba3414027f3e0005e, 0x118f61c58770654e268a13d802b174447a001186cc85777068b06d868f4048b4383e284f600ac2d111e801128a040150f8807bc47a002f4fa7a3a1e9dd369e4e24c512e984c664f8, 0x73274001a1539d38000d8e8bc3d1b9d95e0444a280e0fc4bc4da160d39ddc2d0ca9c7a000d990bc3d57b5d362b3bc685ca7358642cee43960050e1e802351bbca2514143b8003664, 0x2f0653c2973354262144bbdec001b98c1e077cbbc00197706976f02488534de29278003a2f0dc5e934e800c83a2f06c7a9d7808d5ed71ba6e342e5386442de1e800362b4e2a43229, 0x1299a1000320f53a7657be09f0054068549c6b04c44898a03df000542a432296a8844f155400176f02940000641ea755e761d17926f654a6434ee242ec549c6b04c448977be0003a, 0xd53cd470003662c2154a9c3a226db6c00f81e9913a631d17a10a936aa0322927b5526212b3bd0889c6aa000f81e9913a631d178342a6b08a10932b3bd0a8b44e36100027c50aa0f, 0xd0f5f070543c054d632274c63a2b3b10a193629f1a2544be40f080006844d68c8a842bb2514132a8003e07a644e98ea23a543c2000c49a25145607e25b66d381c0014e409c10b50, 0x4e98c74f8382a4da195411c9484752ef1a4d44a29838903290e00049a68acec75124b84c60aa000707c0f4c89d3186950f01535a10937a91c26ec75a1512190728df25d03434e000, 0x4e98ce0a90d3e0b20457bb912190383d4ef10b0b5ce3d0024d82ee7611df0002b86546c1001c07a644e98d526d0caa126a460961dca9001648ea4761618200022251589540007a64, 0x38000e0c1498e8bcf8773b1524aa0d08f544a3d1582009ed027ea9000e8bc372c9d95e0454225140707bc42c148fb94e0ee0d2a8c468222b4981c481c000570caad422d38000c83d, 0x841259ece84ac87ee1a0b840036182d612002f0e9527aa384df0631fc20003a2f12948a93d51d82f8608028343a3511f0001d17952cb26baa8b42a2304012423a90007060868b0a4, 0x138a432ab381d95eb3800a938d609c2044892403d9acf1a0c568d5000ea489d92abe4e4f94a7800c1770a400702f0f6441a55aa832c14f0a5aa2113c55c29d27abc4e00730e8bca9, 0x3d1845200381787b224989c521955b5494a45d9e99708153d5ad208395444117ca35160613800bc3d9109c5219559c0749e54b55c2f080089bed5000a9383f71505c2002f0f6449e, 0x89c0003a2f1c04e3731b85aaaf7b2ad321a4e3b9764813800343a2f0a938d60988912ef4e0004e702f0f6443a2b54a4926a9ca2552b960a494e17606490997080034494d38400bb, 0x104a4e0000c92130190009c363d2f3b83248339c1322b4b35cce00118822855132592c00784015edf179459e99000e8bcd1380dd802b7808ca2df38000ecaf11881e1141583d9289, 0xc8004e1b1e99c34493424832700c800e0d16825846208a4544c53481980c700035dbc2b283c12c003833d2cd76f0aca0f03800046208a1544c66480192c002f488752417c955f27, 0xbadcae17165b30a696000e8bcaf6b8ac7f7ac206af98533df6ff7e38000cf80c119c0179c099c01833b86800270d8f475732f065762b6b88c416dba4522b6eb7dd6e570b8b2d9853, 0x1386c32701188228961b9d8080f44864003ab98f44e1b38082db6eb917ae975b7dc2e22811c504d154b0658055333341e0d2421d188a0100e1c96000eae65e11882db748a456dd6f, 0x7a2d120c0da3de01308e35cc8c242f992082aa81f4661206c007607a24188b0c978040487161dced598e436a34987caaa63dc893c1b000991ca533080aa348ab40a61b000e8bc3d, 0xca3c3676063e628f00384d804f1e921dc493e8480d07298019acf24acc62345a0f400194786cec8b4483228f0098471ae69023090be648209efa3e84093125991062b413800ec19, 0x6197c0896001d8185f329c0a4d1248c56653000651e532f89ca4706892462b3138009050182b8e0000c94cbe6a4509d1e1b3b3e6280702881f50d498189e8d1e84090305709c0027, 0x2c135ce990004c2d114c000ec193281198cb4580a1c5801bb5667d258d0e4720014e28764b19408936008026a5888b92c003b25890ee5916092306217c0896001d9a249772ccae31, 0x772c8b049181f59cbf2fad06c125cc44881b001d8326565b3008724c265385801bb5667d258d15a720041e1c1501235380088b50969976848987d4c801324c739649ac04c8017eca, 0xc289c003a2f06c6e277715c903d6194ca42700190745e0d8de2820498c96835229ed9a9c24161dc530015c90c3669547a002c1261c7d5f8082a8b13800321b1394e2896279c87a48, 0x469f116032441d0e1207c4538002f0e9531a8e50422964c801087c24258003a2f0dd26c0100ff0b84390005e9b6046a381308a1cfe4829800745e0d8dc32274e8bd36c0c20b94a20, 0x800c8a43d3db3490ee249f42499628fc4e0009398228707c1df2064c800aa355a0f4003a2f06c6e2729990e4524c8fd380287418b011774447a270006cbc271d0dca6991f990e452, 0x8e070261176a1cb0578706c008f328bd96cc2a8d55a4b76960990e4915c041d3a238703d0006c32273517ce43213800745e0d8dc32274e8bca6c0390b94a270009c745e0d8dcc872, 0x65b32443360ae4ae34871f40634001789a9465879484f31c89b43d001784e2f65934aa355689c0093601c94a260f0b9a82700064745e0d8dc4e65478f526c0390fd4aa6130b9a91a, 0x16a08da151e8003619479644e93600d14a260f0b9a827000803028690d000190da3cb2272f0f468554a32c4ca42798e44da13800321b479644ead1a11c9ed91a000328f2c994bc64, 0x9214d248277e24188a4a000e4ec7592038cd4b92d240024875347200214fa4929800362725064745e352954c3d499a4b256063c1de8b416350a6d0e8f4003a13079a82e163023e56, 0x13928ca8f2c95e1c5801a144e00499a4b2074f89c00191d06c4e4a1ea512e9334964ac9f03971041b000803153a925c003d0da504c1e10061b294001787b220d89c943a499a4b256, 0x2c4387a000c89c7aea41128ca8f2c95e1c5801a144e000c89c7a820da4cd25947a58a78945635e00a05c6504001ea4d2459478f40019138f526592e27c4e0025135963d00065d482, 0x32d1d52f8a151688270006c325e13c913b22319a94aa64123c949341a14927268ba890270020f1af00502e32830022cd884c487d0683001647a82000f4070e2b809083d002350a02, 0xa552e9811094790400253d54aa60f0b9d4d42409186d17e17492eb418004e1b0c8e8bc182b1925c6a52a9a74f5980785d316a4cc49358c4e04b153682ce4000c8e8bc272b24c9447, 0xbedfafe670d049125f0a90638ba2006800721386c325e7aa09126a2f9964428921dca64241854831c5d101040062b8892830006dea7213864745e4123d072214491529629be29149, 0x418004e1a141c832822ca3cbd229214d2c4a1d0dd128a2f9c0e000384823e17380002a6778404e00564c082e7000105743020324ce003906504594797a452429d4aa63a1bde9077c, 0xc89ce4822ca3c941a352954c1e75121a24975a143e6c48a0d245d173e9a8240d00032822ca3ce4270d97a45244b14c34283820c340041a4824f041800160a8ca4801139002c22f0, 0x29a30b21344124fa801792400277846a360a22851fc60040b1405900249e01208c78a6000c86c34af6b9787e274592826168d128001b0d2bcbc87241f0fe2f25000be772109c001b, 0x7fc38ae0243a2d300e0c800361a5797874d71f8644e37248f682a917a3518027f439860a08161baee3aa20904e1c84d8c955ac68282c219807a000c86c34af6b9787e271d0dd1e4a, 0x7418cb81e480f450a5538ada60b10c6434007438024bf711307a002b0dd5e270000dff0e7b83958981c1e036000c8e8bc377bab1a6420d000745e0c86c34af6b8dc7e27248f5ee03, 0x49a5c461e5287c00191d1786e04319d92e5636211d21f5308d58d33086c008b0c8e8bc1a6bbd46e27023a1d2632e079204d259f99014788341d180d000068b0c8e8bc1a5786c4e04, 0x6984a0e42099e0340087434908b1d178180b3c3d024158d0fd36c05494a8547a251490000ca11d25d24000703e588f400030d06e1b0e45864ba741c2b0180b43bd0241571969784d, 0x319d830643511cfec0180d856c60a11a063d00621e20f072e092008743470053c621e20f073fc7a000c9c4bc1b601087e770f80032712f0c85e7a0d80032030d06e1d0d0f8f490ac, 0x43a1a0823000321a01a04745e1baa0ac761e80006021e80c003d0934c160a7e8f400f48282c22d31e800323a2f069023d1baa0ac760d000321a38a05148b0f8f40d211cae97249, 0x180da067a0291d841a000650289698682cf5601488e7a0d001c65b5e13498c3680d834000c868068945204e23d0f9180d211cae97249319d830643511d80c3158c06cc60a05e0603, 0x2aab47a0001029e6360000d188d0ca24e21f1cae972753c98834af078d82e40698f42cc08fc10a42d0299542fb1086800e37896c7a008305a06d42d8d8001938a05121a204197c16, 0x1e8e49ce3250fcc6760f08c50a51e801fcc082148b44a25001fc192f125811f8214888b0251689c007d955969017898c64a000fcc62e118a14a4900178ea791fa6d807d2932c6a4c, 0xb8db62910b8086de6a1e800745e1b80c3279319d8725642ba06c1e481309a801b000b63c580d8000346864343d088da0cac2104c72790d000340346234325e698286cfe0b831c91b, 0xc8e8bc1a011c642370f868000346064745e0d0dc6c0444a04e20713958720f5998972fb78858291f728b542901eb715a211999590520d0011a8c080eae61940dc8bc4c259f5a04f, 0x6414804008fbc5f67120911a6ad1b0b438aa3408c62651b00142901092ccac8290d8003a2f00d1a8c0d1186e190102112813889cac383b2e80e0f78858291f7911020b601000068d, 0x6998406000c8e8bc0346a3034461b80808633b1590ae82e079204d262000400010e8bc0346a3034461b865128113958ec0707bede2160a47dca363a989722d50a407adc568846665, 0x90b6023600010745e1b808329f4800c182757ba1d24d25b40988505a49ac8b09056021a000e8bc3701064c6762b3a1d25c0f27d204d25b4098850182c46d64904917010a81000ac, 0x639543a001d1786e1913abdd05c0e000083a2f0dc04190d07018ac69be4061307a3d178d08c808267311545abc0d000343a2f0dc041913abdd0e90f071541d428d9ac0b12be43800, 0x15104c41a00285f6210d000745e1b80832040d01d161c062b1a60309e34228f46480ce41312e43a60330ec66555ebe8861089010002d0106418ac6980c261120a3ceaba3387460dc, 0xc6845792016904c41a0001004197cbc41889451c710160a3023f0016904c40700008323a2f0dc088945204e2272b1d80f8907a35e2160a47c342d3418862415d81000f94f8681102, 0x8914054003a988b62d6a0a800040c83158d36e04f1a11464808c412d9d43a0002008325e07899129306400aaac09e34227b900bc821d310700004010640e0f13225260c801555813, 0x6e3e8b6103a8f16c40904482c10002286652329e8464f8b04043175588866004481126c011858d4281043c660002009e1003ba4d8023141a85a000301454415dbc201021885c28d1, 0x874340a8a08120163e7a1cc2a5a6a040008a0243432ac69b70245a83a18841e3184000040c8411a8b0781c0d0d02a2818d34c04a0e070001004190d0703a89451c40a46030a85a33, 0x5448240003810043a2f07126634ec00a41b322a4228fa3c21f12000848de010001c045e46a2c20f978854342c0e050dc100001004231723d80520e0023f1d24868008b4681c0806, 0x8000e040106402ac0824cc69d1923c52010006402dc8a34d5807021783c203b190842f60040001003810045e00b5024230f23cec520fb00143f89468220100010049331c003611, 0xf3a030473204800040c8e8bc1f1f8bebb84ae1915385acd06a558aa55c200002064745e4998d3a1b1f991535dc25728385acd4ab154ab81c00040c81c02264998d3a556594864ac, 0xf055a8120001002f517064745e0f3a1c618159925c6a534ea602498c6266259a9b6700b8a85400047a81c04192f07c7f1a8e10856115623d1a7f2802e32110001002f5038642076, 0x9aede01c7fc64148d4581838001282ca2680e0000889450340afc0d800240400bd432e36a04d128a06bf230051283978682a068000400bd45c1e0ab502a0002005ea07170482276, 0x463f810a2810b010000205526190d135781744a2902710291e1a7a2d818ea7d1885c001c0901002f50104de01e46a3014fe890202f020b800080b493fd16060f000240400bd4041b, 0x23d4021022a4c104215a381000023d4024530058205e1f80976f08d851180b29c64fe5004000085e00bd424085787c7e1009a4e342e00800240400bd404150b859168909bc1240a, 0x2882800047a808325e042bc0ebb7802e44124998d481645a48147d8c944100014061c012000054aa710c6416223682c0019ae804bc13038ad4b2214062a52469552b959abd600e00, 0x1d1489043c5780d8c038a87d040000e7a0c9c514890206c0ad486818b67d3a8c41000023d4100a0981d5e100881c0008023d4045e5dbc23501058a07e1e9124d5e8d52028fb19, 0x8103293600d14a2315b4c100000810041903a04e21f57820300a322954ebb7811c42b78c8c0a2d10380008070fabc32817a8ac306a0500008070fabc328144bd52663238202c08, 0x3183db8f9268159b0d18019747d18814000a0401ca47a65830aa0d26ab41c00319a46a0d00028100700864bc64358bc9e4731b61b60f058001007008652e645293c8e236c0280007, 0x3000983159820000701064100547948145526b700a00040080a8f0c81ca4ac1917802a5912913f003333460ba18904fabf03028000a0401c08020c978172252039580314a25141f, 0x2065580314a243e4f3b4501e03000080f00028043252560c8ec08481981f1427b340c3018ae80c00028640e52560c8ec0280155b8f98a13c100645a243a08001f59e06182fd7441, 0xc8e8bc064780c4605549e99829658328e0d7c2c096e9a151688020002004064781c062302804bc4f4f45a44215381400020323c0e0311804bc553332c1e2f3182000020323c0a07, 0xa6b5dea560280002020181012203480c000102010016ca6cf276471793d5e0400006d803000065a020006408010380926c001a94462b698040004013012607100a30b84018000e02, 0x20081126010000c0a060089c020000cec020000d340c0000d800a00028180428010000379030000601028140160]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 480904 236192 autsM_0 autsA_0 autsB_1 specs_1 [] 9 9 511 63 380 40 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 236192 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_0 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1808032) = true := by decide
private def ptags_2 : List Nat := [0x5e471000564710005a27101001738b, 0x5ea71000568710005e671000526710, 0x526810005e481000564810005a2810, 0x5ea81000568810005e6810005a6810, 0x526910005e491000564910005a2910, 0x5ed110005ea91000568910005e6910, 0x5e2618005a2618005ed310005eb210, 0x5a661800526618005e461800564618, 0x5a2818005ea61800568618005e6618, 0x526818005e481800564818005e2818, 0x5ea81800568818005e6818005a6818, 0x5e491800564918005e2918005a2918, 0x568918005e6918005a691800526918, 0x5ed318005eb218005ed118005ea918, 0x5e452000564520005e2520005a2520, 0x5ea52000568520005e652000526520, 0x5e472000564720005e2720005a2720, 0x5e2920005a2920005ea72000526720, 0x568920005a6920005e492000564920, 0x5e2628005a2628005eb220005ed120, 0x5a662800526628005e462800564628, 0x5a2828005ea62800568628005e6628, 0x5a6828005e482800564828005e2828, 0x5ec828005ea82800568828005e6828, 0x5a2730005ed328005eb228005ed128, 0x5a6730005e473000564730005e2730, 0x5ed130005ea73000568730005e6730, 0x5eb238005ed138005ed330005eb230, 0x5ed340005eb240005ed140005ed338, 0x8906201005ed348005eb248005ed148, 0xb9062010b1062010990620109106201, 0xb1462010a9462010914620108946201, 0xb4862010ac46201094462010b946201, 0x9988201091882010b5462010bd06201, 0xb4882010b9882010b1882010a988201, 0xac4a2010944a2010b5482010bd08201, 0x944c2010b54a2010bd0a2010b48a201, 0xbd0c2010b48c2010ac4c2010a44c201, 0xace22010a4a220109ca22010b54c201, 0xb5483010bd083010b48830109c88301, 0xb1ca3010a9ca301099ca301091ca301, 0xb54a3010bd0a3010b48a3010b9ca301, 0x9c8e3010ac4e3010a44e3010944e301, 0x9ca23010b54e3010acce3010b48e301, 0x920c4010b5243010ace23010a4a2301, 0xb48c4010ba0c4010b20c40109a0c401, 0xacd04010b4904010b54c4010bd0c401, 0x9a4e50108a4e5010b5244010b550401, 0xb48e5010ba4e5010b24e5010aa4e501, 0xa452501094525010b54e5010acce501, 0xb5525010bd125010b4925010ac52501, 0xb5245010ace25010a4a250109ca2501, 0xaa5060109a506010925060108a50601, 0xac506010a4506010ba506010b250601, 0xb5506010acd06010b49060109c90601, 0x9c926010ac526010a45260109452601, 0xb5526010bd126010acd26010b492601, 0xb5246010ace26010a4a260109ca2601, 0xaa5070109a507010925070108a50701, 0xac507010a4507010ba507010b250701, 0xbd107010acd07010b49070109c90701, 0xacd27010b49270109c927010b550701, 0xa4a270109ca27010b5527010bd12701, 0xb49280109c928010b5247010ace2701, 0xa4a280109ca28010b5528010bd12801, 0xa4a290109ca29010b5248010ace2801, 0xc000000040b5249010ace2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x774000005e4000005dc000005d4, 0x8ac000008a40000089c00000894, 0x8dc000008c4000008bc000008b4, 0x90c00000904000008f4000008ec, 0xabc00000ab40000099400000914, 0xaec00000adc00000acc00000ac4, 0xb2c00000b1400000b0400000af4, 0xbcc00000bc400000bb400000b34, 0xcec00000ce400000cdc00000cd4, 0xd2c00000d1400000d0c00000cfc, 0xd8400000d7c00000d6400000d44, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xf0400000efc00000ef400000e64, 0xf3400000f2c00000f1c00000f0c, 0xf5400000f4c00000f4400000f3c, 0xf8400000f7c00000f7400000f64, 0xfbc00000fac00000fa400000f9c, 0xfdc00000fd400000fcc00000fc4, 0xfec00000fe4]
private def c_2_0 : List Nat := [0x93800f0428b800f12a85800050b3c1e000029484400023e8240142a70464f1701025da02004d22e8a3d86e2e0008d0a51271c9058527005764f171691c227b08800e47482c0ce77f, 0x1e08f8000009215d00060349a0c000048fa7000049aa1000052c9a000f12b3b800ea7783c24ec750022e4f28001e24e1c361f09ab6bfc9c00023c4d66c25391f09ab63739dca6d, 0x3aa1e0cf238011eb42c1538200e03575d6622f0519687000093782005fc230b37bb41317941de687305bd6854e0c0201c06aebad0e3b472f096870021d1851c06065a87000092d81, 0x61e18a0d1c380186ee2ce18006c376130a0073b94db84001e2190da8000047894caa572c3e8969f51a854a5c2e9830e63832d98a06cf2ed3c000247ccf060008c2c137f8b9be50ed, 0x5ff0f508743e2388c5ba62788001e0058ba1d168f48c31205cb75296716003c4321b0e87c4715135b894b2a5c5800f048c4e280078210e98789001644aa5c4000f1856aad8ea47, 0xc9002ff88c85e20cb0588a207862c9d54ad5768cda6eb346440188bfe1f1e27c6a9416612d8612390001ceff8c5802f1a8b1c6393cbd2763c007826e3800783e204758d00009058c, 0x11f6e55ba8d6aa957aa000f16baad5eb358ab800f00294dba572c97cc26533bf65424904b1472c0064b7ca39500652cf69ca002e568ca000055e74d7ee5930000aed07842693614, 0x66104c8b6720914d7e28d68016b2c13dab5a001e0de4232add16720202de55900008f16b8c466e5548d572371d8fc8e4b26ac04c607c408eaa800c4d5cca5061d6000d64582eae00, 0x3956830104206d6c991c9458c7e000181cf3ad000049a3b4242b8d18208f21c2522eb2003c65ad754b3c32b55986e1a1f5b88c5a2915aa000264a181f2b6003c5aeb3863a9dab4c2, 0x458f35900009356bace24fd78ad89cf95ccb5c8fc003983a0b96001e2cf0cc3434cb0f6b444e714ad454e116bdd7000d677196b600011e3129a411e4fd67bddfb0c7037995ac8b, 0xaa269367eb723cfad14a4332b0d3b44225148ad66f649ae096e4813e0f0fc00011e1a2726430cc4900b041f2bd03905eb72000081c06383aeb41408321bc904b15990006b3b8cf5c, 0xb7000f88b0f5b40076184271a158f8023f1d8e802cf69b4802a96bb6002d76eb85ac016bb7dac00023c59b2794b51f8fc003f550fc00aa5aed954001e00529b6cae5b2caa0000478, 0x6f00160b1110c5bc3100009069617ac444346f0d000023c345349b4a20a3f89c35b4de060c5b9bee74b0bc2c085937946af1022872916118864cb6014e3e0001074da836b040115a, 0x8cc6a371d188d000311a0c4011f1a04868006f635a3096fdbd6031198e31386459bcd6af18802f0371809d65866b0e0de6b57dbc00028fb442619c4e192c831a42463781355dd86b, 0x3b0bf0c836f47c00020926d042f559c00efc6f0000526411f800023c57b247e1a2fdd343afc868d188cd1e35498dd2a3d201a000f002b35c6d96ab4da0687d1a0000478b3486d118, 0x8f48245243f5e23f26133b1a81d73088d4aa5500004788c466351b8e47a4122921fa3eb241aad2afc3800f0c943a9206066b6a95c8e70c18440809300004074da54146a6a2540002, 0x6b8000495412c552d8333b057046b82844964a800040333258cc00012a504835580db000015e24c8355a55defc0199936d807a5400260eb524c0001252831f00008f1188cc6a371c, 0x626da08c33bb2cd70001cec16c4be6da085580004964187554003c00a31198d46e3935554e2753c9f4fe3e953b35c5e8355849bc9b0b01df2950000904b154b60cd5c781cc5704, 0x63cdb00039e5ab58677800db6e6b61b2cde001e1d87307b60dad65b921b00073b5dacee809a428f86c000f075243916e6e6b80004784da6956d73a920616d040614a6148b30c4ab, 0x7e36000fc098c31afc0000b13576f634320b4b20ddc2f131add8fc000dc42b26f00154d80cb7adb896c000f013185b5023a6f00004aa4d26d56d83b05b136d6f39dded677404d20f, 0x92b786c3f134faad89f1a187793d573841aac00026c3f1369a3a9d8618d0c0549f3841aadd8fa7c1cc1e6f02bd1f40017c9a7000bf25d224f27802b01318635f8000136128e5, 0x7e0003e652830df4000107d2c6d0f800058a6c07dd81909a5aae6d6c0031a8b109b5ceec00395cc1f0f800f002ac1d4ec13246351633329b042e4699b4462a143a106f4051a9d8d8, 0x12555682582c714d87e635163810be824e219b65d8652830d2a006cb94555b6c801a6e2141b60906bf1614ce20000842837d0d44633713e800020c84d38fa5b83a0786391bc08f2, 0x11e0309b4d381acefcb03b0c06383aef614464288ee2001e0ea480aadf2c0e3934dd6ed6a9a1c000011e105188cc6a378d13aad16d6243640002410dd641e6f251c11cad8cd5600, 0xc26a190d8743e22067b19ce0e27ede31513422dce42d803d800021a256ec9a415e1b2187113c3cfc52818cef66c80004784da6af6f6460508f0a7b000c25248bf000024a13c9e00, 0x1e2f6fb461bc7247612300078864361c1c282940c6732bedf8003c366190d870d2ec1827bd9f81c28295ec00011e0309b4d4321b0e715e1081b16a2a144d0a2ddfe0e7e000f002, 0x9a70353e0e1b0a099529ac0c657ebd800020ca7316d602018160e78cf800024d0609efc7fce800ffc5bfc007801061350c86c3a1f1103230e0fdc51be26b739569da7316de108ff, 0x9f1747ca6522d6f05339c157872202d950649c39950003098d9b3e001e09a3c2da7af0f600008f0346cc321b0e7b6345c1c45b5b1225ab546ab536c800f0026cc321b0e1a3da7419, 0x9510986d6269f6eca8169e8785b312ed206009330c000011e2532a4590986d6269f59ace9f1747cc25a94d30e33d2d84903829ccf4005a880d07a75850f400011e09b29953d99ace, 0xc1e5087216c01db02209257a9800008f129951f51ecd9f5d8320b2ea71217881868bea6390b5db0220a3976494c000f00294ca91648213598660478f0b679bc18000780122c9129, 0x8f0c33ea69361807019d61465af120514ca252c3f1d86d7c794311ef10a9c11c00100456978000106416044e5e1e40e5689206a800008f129951f5305b315e19e902e8642103, 0x7385dae72005d82674001e0047d171d6532a4c294ca6f9abb66c7239000f00294ca8fa60449d4902e5ba614a6f543b534723a3820660001e0046094ca8fad64c30cdea84791efc89, 0x3c1205c7c4c00068d9301c912c377260e4003c008fb0c86ca654659ac426d128a454e8190225af66d8b5f9428900009295933dece8003c008c129951f45c723a23efc5236a94ca96, 0x57b9c4269512fada675698000023c0d1b3293ecaa190d301ca4e98adbba6b10211be6d123e4506d153a5d95e967384842696a28815785f2b4ce34005f9ccce29af8006b11abd5e00, 0x339c9d8194d26c30fc460c5bf080b1c80002565e2da190426c30ae4649a7016841c800023c1ba6b7e4a398338d10a88a6d01cad8b1366f2c0b000011e2527d95108deb732a24f836, 0x32d0e391b8d1c83944c6ce832044e3ec0c580000a3119390000458369aefc94729b8d2fd379c8098d1088d5c58001e2f6c45c0e4e40001259ce692c19ce4fb2c000f0022139cd296, 0x460000478b34863b1b8d1cad173b55c6a96b4600004789ccd5a337909ca351b3a0c60e33592c06e890047a407400008f0602c2ddac422450e88e9a35368f49a552e986000008f058, 0x5b9d4d85052870e51a8dc711895852adc26d0f39160b11a8e1f4190b23498a01c90584350000aea8c4600004781d1214b5ebaa25195f8e1ca371a448000478b3232d367b55d2d971, 0x11e2532a3ed9aeb68b9daae36c1a800f0ee3aa256e3587612a072361ba34a568c6cc3214a9d062310037594524a8000584371d52ae1361b71a967205cdc0010b79606c001e1dc89, 0x94caa572c3094a5b2e47cc2673129000f0021a181dc31949f6552b961ba5b2e240ba60b752cc4a48f998c4017e2914800023c1f5dd359b0d4902e529856e6e00610aacdbf148c200, 0x4822cc6100c860f28016bb600cc209257a6e001e00529954ae587dbfcb65d3098e0cb66267a40c6604586430801686daa61001e09a3c5d98000023e94986a5128705cd1290000478, 0x1e000f00294ca89a42618f11e194e2403440470f000021e16cc578481e4323c001e00529955fdda4130a2c32134e2412c1a2b17d1cb971c08984c00008f129951f6fe5b315e0c0cf, 0x542691ebcbf240c45123a5a5a3c00008f07da84a6557f2953d4a619ac426d121ac522a6e47cf8787305a2d304d5e93a2ca6169e87800011e0dd3e6723cfb7fbc2985b0026120f43c, 0x1e160a2728d46ca49a0c209784fbc2a9071c9c231c44f005fc080bbc3c9526f290008eff2614400a8021bce2fb26000055087579195f23800f002bfca4fb2a95cb0784237bb4eb28, 0x8e11000788d93400788d11c0191bc5e44e7318e341742ad1c2f77d2100004781a0c4785827e351642a1944884712d16914718800f04226ac15238222788800bc09ca2003c0086831, 0xa444ea451295149e000150ca4003c51ca200015449e00a843afe7327e365025c745de0bd231180073bf82e84180701ab484759c036ac6a8c89e003911c9b91c614b1a44459b30865, 0x5a938409d10000634e3c96ef57bbe0d07844000c4230b3bcd0137f8b9be50ed2650b04180701908eb168ca5aac641080191211108d7a1893cb22540930f37bbe0c401508743e224f, 0x20d3c8200210c54a44105e88234bddf48200220c4230b3bcd0137fbd0d2f8b45de38792876867015d9697cccf520800f0411e00062341e0d0017f3982cb67c66cfb1c3e2ea996cbd, 0xb01c0087a7a96fef52fb3d8c631a002fe3108c2c8378bc89ce63421294def5385eefa3100106f073138c4135008c2efe5ba7334165d3e49e0b8e30af6204e8945a2915210006242, 0x1f2d4060008c2efe3c5b1930a87a7a9412622fd399cbd200fe50b90c95b02310021e9ea5048c6feed790d00e62a73367c5d5240c5a3563ddc0e003a8259f5d3180d49821681d92f9, 0xbfc180e3c5b19062cfae97406a3608bda41d739a1e610078ad0a100021e9ea5038c59e632ed76fe11858f176b6830240782a703cc0bd9410c30ea3d92592cc1680c00030cbc4f868, 0x67976ba0360dfe0c09a160a9c0f0b181e7280285df205000410f4f5296c414e0c0010f4f52826a01185dfc20732dd399a0b2e9f24f05c71857b102744a2d148a8400087a7a94230b, 0x9000f03a09001007b0384000781c81c0005a10640a00012700a00bf8250f4f528403007018c582cfae974c70302864247c0edd8c035530b40600bfb2a005b0e8010f4f528600e31, 0x906200000c0a1a08038317f39e40175a03608e0eb7d854286f0eb2ddafe718c8d4a26d94c3a00013bf2d8604018d6704b3ecca1d001649e120283b2d030c000258d459b0a184, 0xc0a1a080383031c60ac6e385906000030c0141c1a080c7057f832957806103ade2150a1c196fdad45c565e4fa4d8a3d03ad56c54158000a19100b54a04033c462001b8e1602d, 0xe34597fc288db81b0001c0601c68e05ab20c0000e0300e3564b01b838000300e349e2503800077f0283834100e862a188872f00c1b75bc5aab66d26408320392d449149ad40201, 0x4648f2525181f80600018071a0e0c0a80e010001c0601c6dff0a6c6aad9a6b52581c0007018071a8b0c63c4e1800638317f0daed404e0c0000601c6dfc581b45e3976bd2706c0003, 0x14f030003c4c01c000080f1a810882616778bcd1dc9896e10aacd67988060000e3807501b0700f0e9b0461717770b86b92181293c030000a6a0700024e46c23e109b1c8ee271521, 0x29b3924cb0b391bed4c00296cba5c17076f1609c01400012503a0000d40390e08c2c30ee378d8ce1e5686c01508704616779a01e6d37174bc6b3b0764831323b4f70740cac7c3000, 0x85078dab058b9070337d05820d346a481a28443d08a3d6000c0009181db18b0589f866d3848a1b1049149030000080cf985a80d8390ec2044430b0c3b8de69522bd45813186c3ae6, 0xb186c0078b086000015bb5814121b8c165071984800015bb58158e580e0669e839282400015782000015981a003c120140000e14067c05024e4123611f084d8e476b6653ae1c30e1, 0x406b76b0281a02c6a0422095f9decf341acb65f92071da64c9c1988040000addac0a068431c121b57ec1670c588361c010c0949e01000056583c21349b0a0080002b20700078, 0x38040303018000d00bb81c000282414023a835c26d722642e0d00008120a029d4ec137225cda0d000170a0a0000c041a0480002b76b0140a0001808141583c24ec05000080a03, 0x4b85a497c002dbafbad82c000405bb816000502514100003014e8078001005368300003050253208000081c0d0080c0c190460819010a059f0030003804030306704080603de60c, 0x38001a0507194220005819fa0d000201c053582c000d00818140e02840175c36845f6e432e01be0100034020503024140208570dafb4c8f032f7c16002d08088001a0103008200a, 0x100c22f3788bc44a15896aa15d8701000090700808020003014094b824000d080f01a00058180a0f04305f0572b01c462253848000b0300c1207050815c869b0c848d5038002207, 0x2b80800020403cac0400004067f010001e0800848442f0100400030682c180a08810040659ac542aca80a61cda7ad74b40200018040b75bc5e6071301142c12d0100006058041e08, 0x802030054e010000422050187c0200008180a21030002205c201800010302d5c01000080a08]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 480904 1808032 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 350 42 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1808032 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 1415088) = true := by decide
private def ptags_3 : List Nat := [0x56471000524710005e27101c01728b, 0x5a67100056671000526710005e4710, 0x524810005e2810005ec710005e8710, 0x56681000526810005e481000564810, 0x5e2910005ec810005e8810005a6810, 0x526910005e49100056491000524910, 0x5ec910005e8910005a691000566910, 0x5a261800569310005e921000569210, 0x5e46180056461800524618005e2618, 0x568618005a66180056661800526618, 0x5e2818005a2818005ec618005e8618, 0x5a681800526818005e481800564818, 0x5e2918005a2918005ec818005e8818, 0x5a6918005e49180056491800524918, 0x5ed118005ec918005e891800568918, 0x5a252000569318005e921800569218, 0x5e45200056452000524520005e2520, 0x5e8520005685200056652000526520, 0x564720005e2720005a2720005ec520, 0x5e2920005a292000568720005e4720, 0x566920005e49200056492000524920, 0x5e922000569220005ed12000568920, 0x524628005e2628005a262800569320, 0x56662800526628005e462800564628, 0x5ec628005e862800568628005a6628, 0x5e482800564828005e2828005a2828, 0x5e882800568828005a682800566828, 0x5e922800569228005ed128005ec828, 0x524730005e2730005a273000569328, 0x56673000526730005e473000564730, 0x569230005ed130005e8730005a6730, 0x569238005ed13800569330005e9230, 0x569340005e9240005ed140005e9238, 0x569348005e924800569248005ed148, 0xa9062010a1062010910620108906201, 0x9146201089462010b9062010b106201, 0x94462010b9462010b1462010a146201, 0xb4862010ac462010a44620109c46201, 0x89882010bd462010b5462010b506201, 0xb1882010a9882010a18820109188201, 0xb5482010b5082010b4882010b988201, 0xa44a20109c4a2010944a2010bd48201, 0xb50a2010bcca2010b48a2010ac4a201, 0x9c4c2010944c2010bd4a2010b54a201, 0xbccc2010b48c2010ac4c2010a44c201, 0x9ca22010bd4c2010b54c2010b50c201, 0x91ca3010bd483010bcc83010b488301, 0xb9ca3010b1ca3010a1ca301099ca301, 0xb50a3010bcca3010b48a30109c8a301, 0xa44e30109c4e3010944e3010bd4a301, 0xb50e3010bcce3010b48e3010ac4e301, 0x920c40109ca23010bd4e3010b54e301, 0xba0c4010b20c4010a20c40109a0c401, 0xbd4c4010b54c4010b50c4010b48c401, 0x8a4e5010b5104010bcd04010b490401, 0xaa4e5010a24e50109a4e5010924e501, 0xb50e5010b48e5010ba4e5010b24e501, 0xb49250109c925010a4525010b54e501, 0x9ca25010bd525010b5125010bcd2501, 0xa25060109a506010925060108a50601, 0xa450601094506010ba506010b250601, 0x94526010b5106010b4906010ac50601, 0xbcd26010b4926010ac526010a452601, 0x9ca26010bd526010b5526010b512601, 0xa25070109a507010925070108a50701, 0xa4507010ba507010b2507010aa50701, 0xb5507010b5107010bcd07010b490701, 0xb5127010bcd27010b4927010bd50701, 0x9c528010945280109ca27010bd52701, 0xb5128010b4928010ac528010a452801, 0x409ca290109ca28010bd52801, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0xc4000000bc000000b4000000a4, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x674000005fc000005ec000005e4, 0x6c4000006bc0000069c00000684, 0x8a40000089c0000089400000774, 0x8dc000008c4000008bc000008ac, 0x90c00000904000008f4000008ec, 0xac400000ab40000099400000914, 0xaec00000adc00000ad400000acc, 0xb2c00000b1400000b0400000af4, 0xbcc00000bc400000bb400000b34, 0xcf400000cec00000cdc00000cd4, 0xd4400000d2c00000d1400000cfc, 0xdd400000d8400000d7c00000d64, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xf1c00000f0c00000efc00000ef4, 0xf8400000f6400000f4c00000f34, 0xfa400000f9c]
private def c_3_0 : List Nat := [0x93ca6571c00545c8bf709e962090ea394ab21e25c4c95032f4c0e55693834d28183c9c008e225120096cf67d51af5aaf18b05e30820b002394221c6000040b8382c00501a0511d8b, 0x3716c83005793a3c91562c4142947470015e44d027f1f8e87564971331d9e95030f57d1e004763d1d0017a58703f9cea3524e4015e4b271b91ea88ed4c3a1e8f295532121c8e4b26, 0xc231e043063411800a8abe009c3747c831d948743cb24ba384ccf4a8f57cc4030a97a6056cadd4fb0aa70001a1dc3e5600a8a4558b1128a596953b821c92900178e11caf226813f, 0x9f2a4e0df5f5411e899fd02994da753c42a82f0782b8c4dbb8a0393419e32670007c3ab862002385e3854600af4e2a03ab2549814e8c3c019be15771a0cf0d46000c07e0eaf5bc26, 0xa6d069d42a7d128d47622a4cf2b4eacd7043220194b4a78b4c9e5e0004c230aa50003d4a01e3296566acac00706fa30b73e541ee385e5499d3ab3219114a1b839a1ec1333801185b, 0xa793e56003817888d47b22524ad1010d1ea43313e2aa4001b504928d0c064cb65800381a87c700118751b5ec000c06e1e8c002cdec1333800e05e8e230b67b9f23d513fa6226a140, 0xf978e11c521b882ad6a174d0123327d97152193db2a4002251ee6278cd1aa4000183e5e382755e446a284d0120499d18f68e32d486e47cac408d33802a08947cfe9940a69ca9d06, 0xfb7dc9080c06c947f7e43c107950124001f2f224ce4950adc825d5487c0067448183e5e3802518a4751ba7ea9a0175649f2192694f1831c89200591b96ca224cada86d248011889, 0xdbc9f81233a0a164a3fb4d18793380016899fd011f6bb619cdb0b251c9a6670023ed76cb6a267f40b1390ce4a5034c266700082dcbfb01cabe6700178e00b449b882d450848cc1e, 0x62178e08924cfd5340a0d083e1e50adc885d681a1e4507350cf21f0019df5517c4015e7e0aac4f2004322236670002d8849549783e6750adc885d4e87c00706f860168924cfe805e, 0x17926649d89c56733b1acf13e00461c97ee1138e10afc4e801a6f127a3001329accc920044d92c76db5c76dd60b6482bf2292110005e05a25881f5c07942b75a10552a73007c000b, 0x99a0cd1a224ba5f3098a8949325a391c3095b87034814021020fc87c452e771cbc03e007242618805b800947269ad0011a79ac4f8b27a84148008d225709517a7de8b012a88011a, 0x8487034814043dcb11032a0b6667e468ee8434bc1ce863800016892f23c418c69958d00005a24b64150978000b44d02653f9899a6044974bc720005a24e05e0fa45506e20ab1a8a1, 0x861b1010b3800016891cad2121f382a83cac3642d00e538bb0cd1a220412c971e8fd82700002d12395a425c21f38070346c85a0102e588c70e2e776218b6f07e1dce0000f82dc8e1, 0x41a38ac506dbf090585449c30bc6fbc0e8680007c16891c8b4dca69fd268342a1d128f461680016891cad03ebf341c1c60e41a42162e4020618ce168b4000b448e568bf34424e0b7, 0x6ec5ce80442c11c0fc4419000160bbfd0800340b6000b47d4aa62c0fa99128e2b141b2fc2c36cd8a862061649b6f88c06bc380005b0005a267f40a923ea71d90c8e4b261607d4c0e, 0xa0d08d0ec0f2a162713197d53003e211d0857e3fc3270005228b46340005a1f05a24dca69fd268141a11929145a3190001f373b016a616a25186430c00d0700f2a1626c389f15284, 0x16d49128f9fc76a740a0c84594291c964c6838238ac746d920b0a893af1840319b7dd01524000168fa954c581f761b150c407ac9529b30401de230c2f1be033a00016890fd267f40, 0xa251e8c480007c162d242414caf33110462d0019188975908c46004b2c4446400190162da907d12482099888edaaa32ad58ad56eba580f039484800239422a12308b0000fd24c80b, 0x53a20e8004431164a93022000a85897d10001682d601f44a3d2a233719984ed13a30e8000f82c5ab8a4a247248321b8b6662f1103c0e972552c9f97cc66070002267f42a09900143, 0xb59b43e89a93b6d95547d588358ad56ccc2357d74e0004124184cf180ca348e07198000b169c1606653a205a00058b570703a576a466223b6ab5bab56ab066000b41689581d23b1f, 0x241905a000f82d122d411c0721022298c9492404000701c8b5046d0f82d128f20978cc13552483c0e19259591a1e9b060975da55745908349462225341dce32605a0a100002c5a82, 0x8e84082d4370796263564a49c0a2c000168916c7e3a1020b50dc1f119f578c2589d83d074716076fd7405498001687c16905788c72000802d122d2d905a82d0007c1689534fe9340, 0x449051c2d8047e3a106a1b87c96622c94a7e2dc1cfebf708a8bc4f3c99854007c9e8c6df33001aad62b978002d0f8ddf0e84296c002d80040168920b50dc9c271fcb20005a245b1f, 0x8105a86e2640054589a1651d3631cde70b19d3127897590f84cc863a540c2a005463c91562c44ac74a9dc10e42c800168916c7e3a1020b5200582c8a8c6cf58b112eb2130a8000b, 0x76526808832400d0396a1f5621e470d049075e1d8160005a245a1f1529a933fa0190d010259420e390002c5b5244c7e3a39260aabaedaad6ead5aac0a8000b448b63f1d974be6131, 0x7710ca4ec8fc752e2667af47c063c2fa0a6b1500016f0690608ede7481874be0f802a2293f1e964cc0e8f12c1d0002ea2933e890ecb15e3115cb22e840000b4487c202d1523d4d3f, 0x58090babc6780cea3f5f1c43e0f35b45df052a07c000b96ac58897592b92660132ad9e1f118dc18ee1c8025a945788c5a0005a8526733fd4420af8007562c4572c94a605587c18d0, 0x2d421f3dcb526293ea59f6c41bab94a946a90ca4bc7f00cc4be260009440708e4000b96a85261f149f52d00621f9641f000b65aa15887d88a50f800172d58b112eb25724c7300, 0x16b8abc930808de4c69e2059031844ea704c00474882c8fbc842470002c064b28388060005a4d422a710d10b2d4787cf63926359fa871d3ed2c24622515ca5239557cfe019757803, 0x5298086e955b40300c78160003e18b1a7881844ea704d0002cace201d7a813f49cba5f3098cca693626400a83e6333c9ad55c89c9800058b6bcc84b205891e892b8e20655950000b, 0x7111e5c4c97a866131994d05a109b400a84d14804020005c02a2b1622b9646055a955e932c3a5d8188fbc23a0c07a5da0ee6d09802cf5ec647c0635af8020005c02a2af58b115cb2, 0xacca925f828080005d027f2e97cc26332168792cb10188c7c3d80315762561ae88c03003199e3f4bb2408030002d2603af5027e01280d25c1f97cca6131008001603af5027e93, 0x2600018a65987c36a85a9703e00883f4125c5407c001b04c4020003fc19c239329105a732d3514013078002e0587030000b428042850a04fc071d220d23ec0023c60c202d0292403, 0xba5a1c3e1d33e203f4025d9a3218436340d0b800fe0f06030000b601fe0c0c078403e136a1cd5eb13e840000b600411e0c8307c9a2b1054ea41f00299304c2680016a84c9bc7ac5, 0x600002500a21406101a23c720c0b87c3c961d09052d4188fe30030004c648d1f80162fd3909000b816ad0e4a0045283e0047b860c174a0b46e5a503ec26246a05c008f70c18ca1e, 0x8300418f2098c828991f329300506000fe0262078129a4c3307a140002c06e23f80404730623c781458b103cb254abd4c5d06000527a66050000b01b88e6010112c8e0f0f2596229, 0x2c020371008ff06415ac260c7092c2e1f8d0381ea647aa2d82059ad4b8170002cd4306187c000b0080dc4023fc19056b09831c28d2023cc84db61200b49651302e000580dc47f, 0x5921a32fe06985a0c328895160c0002c06e225851a87300809881e5903d4caf549742e000583006e23fc19c2010112d0413b585d881e04851700f8807d1ea90c5b1dee9101816c14, 0x46355ae57458958624440f4ca446789c000b5db1586ba23090000b30b0c4a276605c00f242039dc14001f8f900068001603711fc020225b8418146a1cc2eb13d1f620af80014fd0e, 0xa050000b0080dc40258814287d792101d020a000160101b8804b13fc00281d13850000b8000406e2012c4187f259e84ebf270ccbe96618944e0005c00020371009620c279fc9617, 0x3f804044b5fa74662467a587a1f0002d04131fc691aa31807d86ba561143a00058309e03711fc960102850e6f20742504131fc691aa31807d86ba5611428000580406e2012c41ab2, 0x408cd941d0002c06e239bc8184f3f804044b0ec25030b0b8c52ccc1985c000b01b88fe01258309e737907612816ca3004145c07cb48f54298664246a7834177e05c000b01b88e60c, 0x578ccfa1f0a000160101b8804145c0309e7f259cde417418743e334b2507ac55d89070e97e1804aff4f3c0aa170002c06f20613dc47f00a357e130d231d2fc3087c00831f8ba1694, 0x490280800974bc18000580dc401011fc184f0a3103c095c05ce6f20f848670b8223d2897098607aa074af8b47156808002d57aca3b1f532a4ba170002c180101b8804145c05d622d, 0x6f179afb72037ab0da6c765b359ed0020002c02037100abd409f8123f1d168780ab14b4498c0d110f56500648940e95008001602af5027e037100665319803088044616840bf, 0x180006edbc54aa957ac566b949aee0008b154170080005de1881e0aab9cc6f02002f02d01b11649706be4f21511c6d9e18132c0060016de1629606ac9f4167c46c461967ac04a03, 0x6a050000b00de00403a1991278c2394c26004c2cc400d004a2540a00006f00201d0cc85a20195a6070022a4e04000080378bcbb4071dbdc7ef864be9a2fd7f0205d5ea6622c5505c, 0x45a78b92c05034291b0d3ecb4e139028000b00de00403a19926e4998cc018107104c8eeb39b14a4286c050004125b88260000de00403a19926e4998cc0181329870281008000422c, 0x5241540d5a0557e2005000160700de00403a19926e4998cc018b478afc343c8d841d27175b146c1500208222b5f9fc110a06800052492c980801bc00e86649b9266330062e0de42, 0xde1700201d0cc9249bc94932698cc018040382922ac06ad20ce45f868403c8db4d80102b1cd02d47e425c6837b850fc436c01000029201e4b2602006f003a19926e4998cc018b8, 0x482825043386c311675c51d269068000602259cda80a0002c03785c00807433201245208e8312896980f87b3149b00924b3fcdc1e240506870bf4690008008dc506a2f8a828000b, 0xbc008074332168800769c50221200006f00201d0cc892469001e0005806f00201d0cc83b7104c547f04828243285824000b0200926c0069fc120a4104a160d0002c0801bc2e126c0, 0xc14683094880b80c0a8501000090781003785c00c047f5a02023038506105158d20c100000de00403a199072a039169c20f000340801bc2e006020483c34125fad01011818240001, 0x49b001c0a03000160400de303820100e8664b6dbc0d72b9dd2eb76bbe0f0985c361f1189c5032613124ce6773c170dc14e204002e370030000378c0ae0080d0483c1106708440e12, 0x8001601bc00807433201a6e4998cc01807020217e3c49b000a0a848380a0000de00403a19926e0724afe622b9803010000581003780100e8664c0db7056f035cae774baddaee08, 0x2024480400019e808000b00de2f20201d0cc804034dc933198032f77cbedf80b7f251fd6872c0281c4c0158406eb9]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 480904 1415088 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 222 46 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1415088 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,4,2,3,1,5,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 767136) = true := by decide
private def ptags_4 : List Nat := [0x5e471000564710005a27100c00f28b, 0x5ea710005a8710005e671000526710, 0x5a681000526810005e481000564810, 0x5e491000564910005ea810005e6810, 0x5ea910005e6910005a691000526910, 0x5e2618005a2618005a9310005eb210, 0x5a661800526618005e461800564618, 0x5a2818005ea618005a8618005e6618, 0x526818005e481800564818005e2818, 0x5e2918005a2918005a8818005e6818, 0x5e6918005a6918005e491800564918, 0x5a9318005eb218005ea918005a8918, 0x5e452000564520005e2520005a2520, 0x5ea520005e6520005a652000526520, 0x52672000564720005e2720005a2720, 0x5e2920005a2920005ea720005a8720, 0x5a692000526920005e492000564920, 0x5eb220005ea920005a8920005e6920, 0x5e462800564628005e2628005a2628, 0x5a8628005e6628005a662800526628, 0x5a6828005e4828005e2828005a2828, 0x5a9328005eb228005ea828005e6828, 0x5e473000564730005e2730005a2730, 0x5ea730005a8730005e6730005a6730, 0x5a9338005eb238005a9330005eb230, 0x5a9348005eb248005a9340005eb240, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0x94462010b9462010b1462010a946201, 0xbd862010b5462010b4862010ac46201, 0xb188201099882010918820108988201, 0x9c4a2010944a2010b4882010b988201, 0xbd0a2010b48a2010ac4a2010a44a201, 0xa44c20109c4c2010944c2010bd8a201, 0x9ca22010b54c2010b48c2010ac4c201, 0xb4883010ad222010ace22010a4a2201, 0xbd883010b5483010bd083010acc8301, 0xa9ca3010a1ca301099ca301091ca301, 0xbd0a3010b48a3010b9ca3010b1ca301, 0xa44e30109c4e3010944e3010b54a301, 0xbd0e3010b48e30109c8e3010ac4e301, 0xa4a230109ca23010bd8e3010b54e301, 0xb20c40109a0c4010ad223010ace2301, 0x9c904010bd8c4010b54c4010ba0c401, 0xbd904010b5504010bd104010b490401, 0xba4e5010b24e5010a24e50109a4e501, 0xac525010a45250109c525010bd8e501, 0xbd925010bd125010b4925010a492501, 0xad225010ace25010a4a250109ca2501, 0xba506010b25060109a5060108a50601, 0x94526010bd906010ac5060109c50601, 0x9c926010ac526010a45260109c52601, 0x9ca26010bd926010bd126010b492601, 0x9a507010ad226010ace26010a4a2601, 0xac50701094507010ba507010b250701, 0xbd107010acd07010b49070109c90701, 0xacd27010b49270109c927010b550701, 0xa4a270109ca27010bd927010b552701, 0x9c928010ac528010ad227010ace2701, 0xbd928010b5528010acd28010b492801, 0xad228010ace28010a4a280109ca2801, 0xad229010ace29010a4a290109ca2901, 0x34000000240000000c00000004, 0x840000006c0000005c00000044, 0xc4000000b40000009c00000094, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x574000005640000055400000334, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x6bc0000069c0000068400000674, 0x71c000006fc000006e4000006d4, 0x784000007740000073c0000072c, 0x7cc000007bc000007ac00000794, 0x82c0000080c000007f4000007e4, 0x8a40000089c0000089400000834, 0x8c4000008bc000008b4000008ac, 0x904000008f4000008ec000008dc, 0x9a400000994000009140000090c, 0x9e4000009cc000009b4000009ac, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xbc400000bb400000aec00000adc, 0xc0400000bec00000bd400000bcc, 0xcdc00000cd400000c2c00000c1c, 0xdf400000de400000ddc00000dd4, 0xe3c00000e2400000e1c00000e0c, 0xe7400000e6400000e5c00000e4c, 0xefc00000ef400000e7c]
private def c_4_0 : List Nat := [0xa552e994db95d02e2013b1e8c004c9cae6034723c2d74003a5d464b9800925118ab2e400b819decf5345c400f77c1a2e0007c9a6de00472302b6e005b02a8c4685ada004723c2d6c, 0x13002e6e731d0e8870349907a9f0daa85e9a490c87a006b35cc4e80039dd06473802874ea23e68b4fa83eaa2fba93f2e546462342c720b8804ec7a200289457cd1a8f487d3edf949, 0x13002868c4685a887034c1a0f0884c290c748643a1e72130fcf8e80caa5543013002868c46858e544381a60d078442614863a2dee6e73196dacd77431cf83d5006c4ca9700bca49a, 0x34c1a0f0884c2a190e87c4224268a14462ac1e98432a13a9902a933e900643e5c0f800a9550c0c8006a354c43d0050e887034c1a0f0884c28e886462342c26189f0dce80caa55430, 0x54aa8361b0050e887034c1a0f0884c2a190e87c4224268a0f93e2f0c8f54015b61f07eb768dcdce1031ae1b4521f0028744381a4e66f192800144a1a84ea6401a65ce9f0050e8870, 0x44a391e194f16dd2ea02824001ba2055402617a794ea801b7012f17909012000dd1142a95500db60979bd048260050e887034c1a0f0884c2a190e87c4224268a0f9acd744855402f, 0xa1d10d27004a311a160d990dc72188240026a1d10e0698341e1109850250c740d86444ca0d802860946a3036f17902c4c00a1d10e0698341e11098506d8b369ccee7b3fa05081275, 0x621613a0010145329e0002528a61d16c0009b557ede318b9c03718b05ae33618d08a6d649c59a78269e99e7ccf5e5049686a10f800f67ad9d188d088980162b188800c1611603600, 0xb5d8440226cd92cc2633bddf0684f802ba991f1bad96f2ddc5eef8728b13c2f5180d188d08a780009aedbd323e2ddc5b36aafa4d5360b5a7ac21b4e88867644859854264f0013ac3, 0x371c8623e00576e29e338b9c62e005c56e3eb7a7cdc5bb65b45c93528ec8e03481e8fa1a17002e2b71f366d56f4f8b9407028b14927cb69bce6324f802d62050000136aafdbcc960, 0x642241a0e6f9e8000903278b40d6c37cd0440734956624522c329f00024088c03234c6e5149e93c5a06b4db0df08839a4505f9257a822b9e800096d320b49e00218b81969ba0f400, 0x6c124229f692fca0bd00028a67f4f800128c035b57a9e2d27c1a086c1a088d255989148b0ca2c0079430fc32cf14b89ec685e800eea504284016d391b80863462940c7a4fa18b819, 0x17cd8f289478fc327062d0a71419e4fa7abd000251e321d2691e0037a52da313923c008f4738d7a2944b9432601eb4cc0004623516e314b9410bd43224328b000240c9e2d035a6dd, 0x4885909e0d3f5fcd46abfc3a5e8025a030226c0d850445801321b5c298ae2f4e9e80009b7db4dc721c8f8c01b5c298ae2f4e980016d391b8f4a1458551c06302f53c0d05374c000, 0x4105400f179198b60004be51cac2c85d4a932d88d62de1d8ec0009a9d6ea8f37a19848f9ae5551cac599642ee12d88d62de1d89000181408d902300024723f6ca3800a9550904800, 0x2d2e04600150b1a08a00024643a5c0a8802c7a89000091254eb55baa3e6b955ab566af588bc62331b8ec78765b119953c4037ab4b49ab685498590ba9846003fa28984c004802a57, 0x663280009b78e852aa379f43e5a2e2250c0f5e802da043b2a800d94ca8dc67a1494446a100026de707d3ecc07a1d1bc5e8b119e80009a988cd270549911e241f5b4fa1a0ea29a84a, 0xafcb0509e1200012243e8683ad445128b4b81200142ca17576df6a5e8a5b4a6681c0e83e07db17a00b5885a0007b3d4d0ca000245d5db7b9874a131a957aca3e98154a100024b45c, 0x608dc900030b21b6414d300364b4c1c410560027dda4177838ac8220801666d0736c00271008450f045000122397cb84864b04b4415f960ec48000488e5f2e478fada2454d825a21, 0x53294104100024e0fa7d88c4027470ed8efd7f3a07aff30c02028a24100dead6d905341025a60e2081d800fe1b082f8200030b1d9056399bc90340e304aa37559200073379206891, 0xb0890e0fab03eebe3b20a74ac725c22cee6f12000136d371dc72a652820ee00049c0aec10da64e439b6a50fa1a0c13da8720002474da5c08470a6498e4ac00048a0806f4a5b47277, 0x3d23ca22f118b8000917266bb6f50b2876a33d0a448239d58ae5389b0ec000950b285d5db52f54a636d299a1623a8901e741d8001223124162b5daf586c02400091f269120001223, 0x5b96892d350800125a2d000130d3a800130b390005d5db55c1b2b7501c0a2c57596d3c652d800c8e81e87032a734802bb6f171b8765600024723b00576de99170eee0e573364c6a3, 0x320a54ea8181c8016f4f1d4a4725c425425a841f6dc0606b6056684b2fda44d559115e178341ce400048e942002d8babb6fb55ad8b06839921109391d6231350b2852748a1d000e6, 0x2ba70001baedbe2e748cc6ad470b58c056ba6696188574e0843ac83a80013183a0018b5d9b5bc7d3a9c1a4f83b189456f712d800b62e3a1c9b2b728944015d97dbe5d0f651ca592d, 0x61a012c575c2857a063e82c001baedbe2e748cc6ad470b5a7042c86d28568bd2c0d976814b9acd04602ac9b00b0580186962f351ac4b5e800369c2c30d00962bae0e6064e001889c, 0x508d8fb6e030d8005e6a358c23600574e0c5105bc76d9b882c244616a482400672ec9a120002ebaba61b05002b2b8492cb8428181600aedbe2e748cc6ad470b58803675058b57658, 0x58019cbb0f0d5244400044868836078860056b16ba2e289c040216c82cd044672ed5e350f2485a0056b16ba7db696ce021b703424af3133910115d3609c5d1b0156ea416814016f, 0x178b40013642e01a52558dd86c12b82c015d569f6db6e069580acd5582c0a00aedb826ad62db6de2d1d9b95e437c338be0b5b1c8a4506002c00ce62d74e0215d910a0c36082d8057, 0x95d7cf22d8b9c0e8fa22465f7618e3f48c4e7f5923e50b31604c4233c04d4bc9012c5a0004c00b00004bfca00004c749c00048888c0004d808800959e542c59b4e865384d0b14ea9, 0x7d3edf88f208853c6c001854240642e0642d1b95556680030d824b16801a8d630cad0e7962b340aa1058b590b8291a1563761b04960b001c042732ab0d825734001a8d6308159ac5, 0xa0e520931980c00a55198c28004d86c2000360804e8a4731c2e3d7400c806f5a04096710a039de03003c0906a5899414b3399bc70534c1c52a0301801f4fb7e1b04017472b0d800, 0x80a0806f0800120141c36842523784068100002474943e8603ed60e9789e961c00012907d3ed70731d084fa9e0fbf1acd7742b8201d2f0cd2cc4268500009121b006414e840aeb8, 0x342b4fa0d64d908cc609aace02d1080c32101009db2c721b483c5f492d86a140002420391fa8c28e61d18dcaaa379f4301f2e225d08607b442000518a080a637db408760a000dd6d, 0x959e5f814058f91f6d0f874faa1192e0802c7abdcce380029d522f0f801f4fb0a0025679963510ed63082cd0ad3edb41ac90a4bc7d2e9699032a7540c01600959e4176543b51ac61, 0x30814012b1c1c26d37105b8167913a398ed95a3a07a622e834c2886c04c22d221800172b3cbf02838180e4df6d2d8fcd27c1c00076311fadc7e00508c93439001903e2f182a06000, 0x2a3dd1c1200024f56f383e9f7219148e2f188ca6436242088d4a9d1146a4863b23f64b2ab4d99fd267fc9e012880ca4668c46da0da1615020f008004acdf6d1c02c8605091f1d03d, 0x4dbd32318bc62321b381e810a6178a054234ec69eacc108b0961a67ab48e45488200009b7a64627a1d0205e6fb704c0c126c2d4c6547223852f504000123a179bc26066c3896a29, 0x1d822384e8f8486901480200038959fe4012004acf20550a6a6c38384dc28fd7f140b00bb2d908c030840468c161135aed50c820012b9b0e0e1373c9beda054a158ee3b040400a00, 0x443486e5535b602205004acf20550a6a6c38384dc28fd7f140b1173a466bf1c2213ac31f2304ac8571a59904bc809a84c0f07802567902a8535361c1c26e147ebf8a0588b9d232a6, 0x8b9d232a16d102bf318e110104eb083e3e469a04ac966130a884673533d79352582000099983c000999020012b9b0e0e137059e40aa14d020400f2009db4e663ba07a620e1745a61, 0x45951428b23688c8b018400a000282e5638384da6e21042b43b383cd7e78449ed867c46a0d92cc260798434cf33b686c5c51020012b435081e00958e0e1369b8144279964b65d30, 0x8b9d2331b27478e09e201bd5b6d2d2682a4c0b8494c1400024b21200014e16f140613c210402d70a13edb81a0f0015586c12b82c00f1799941000958140a009b1e470709b8500a21, 0x59cc06000594cae3461ac06e0b002311a160b0000a201385d8e1500014280fb7c5ce9198d93a3c4037db81a136c019349f0abb0fe672bbb9040e07000100b39db81a19000141f6f, 0x568340808469f906524d019b013088ada4bf4b078c4925580402000682810524d01808dd020000a5a25268160002d96df17381d2331b274781e140cd908c03070542060379e02d20, 0x3d8f16a541aa650807018000803b78fc020857a8480b8040000a5a0c2e03e1d160958c0800014644a57818000501dbc7e01091256e99138c0080002dbd1e3937db6dc7c091256e0b, 0x1806048bc64e806000080b1a03000076f02000055d018000a0382c562d53b9055323e010080009010080005b780c7e01021f1596d030213c40142bc3e302d07458c633031c0b2, 0x68001604030c81800038241405008095aaf68048602e058000403b502800010482400030296830700f929700804800042c7abdcce080001c0c0300804000403008763128adee207, 0x2100c00100100c4c02000400403b3040001007812c810000408c100003c2004b084000080811020000100ebe1000020156b0780010010f820000e00820100006035700e0002c08a1, 0x18080e0148004000104029400100010120165804000800829a001000100a1202000080c06ae40800078180a04b9010000207004540200008160e]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 946323 767136 autsM_0 autsA_1 autsB_4 specs_4 [] 9 9 511 63 246 46 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 767136 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_1 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5],[4,5,6,3,0,1,2],[4,5,6,3,0,2,1],[4,6,5,3,0,1,2],[4,6,5,3,0,2,1]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 507376) = true := by decide
private def ptags_5 : List Nat := [0x5e4710005647100052471000562710, 0x562810005e67100056671000526710, 0x5e4810005a48100056481000524810, 0x524910005e6810005a681000566810, 0x526910005e4910005a491000564910, 0x5a9310005e9210005a921000566910, 0x524618005e261800562618005e9310, 0x526618005e4618005a461800564618, 0x52481800562818005e661800566618, 0x5a681800566818005e481800564818, 0x5a49180056491800562918005e6818, 0x5a92180056691800526918005e4918, 0x562520005e9318005a9318005e9218, 0x56452000524520005e2520005a2520, 0x5a852000566520005e4520005a4520, 0x5e2720005a272000562720005e8520, 0x5a2920005629200056672000564720, 0x5e4920005a492000564920005e2920, 0x5a9320005e9220005a922000566920, 0x524628005a262800562628005e9320, 0x5a2828005628280056662800564628, 0x5a48280056482800524828005e2828, 0x5e9228005a922800566828005e4828, 0x52473000562730005e9328005a9328, 0x5e6730005667300052673000564730, 0x5e9330005a9330005e9230005a9230, 0x5e9338005a9338005e9238005a9238, 0x5e9340005a9340005e9240005a9240, 0x5e9348005a9348005e9248005a9248, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010994620109146201, 0xa44620109c46201094462010b946201, 0xa188201099882010918820109c86201, 0xad082010b9882010b1882010a988201, 0x9c4a2010944a2010bd482010b548201, 0xbd8a2010ad0a20109c8a2010a44a201, 0x9c8c2010a44c20109c4c2010944c201, 0x9ca22010bd8c2010bd4c2010ad0c201, 0xbd483010ad0830109c883010bdaa201, 0x9c8a3010a9ca301099ca301091ca301, 0xa44e30109c4e3010944e3010ad0a301, 0x9ca23010bd4e3010ad0e30109c8e301, 0xaa0c40109a0c4010920c4010bdaa301, 0x9c904010ad0c40109c8c4010ba0c401, 0x8a4e5010bdaa4010bd504010ad10401, 0xb24e5010aa4e50109a4e5010924e501, 0x94525010ad0e50109c8e5010ba4e501, 0x9ca25010ad1250109c925010a452501, 0x9a506010925060108a506010bdaa501, 0x9c90601094506010ba506010aa50601, 0xad126010a45260109c5260109452601, 0x8a507010bdaa60109ca26010bd52601, 0xb2507010aa5070109a5070109250701, 0xbd507010ad1070109c907010ba50701, 0xbdaa70109ca27010ad1270109c92701, 0xbd528010ad1280109c9280109452801, 0xbdaa90109ca29010bdaa80109ca2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0xe4000000cc000000bc000000a4, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x1cc000001b4000001a400000194, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x68400000674000005e4000005dc, 0x774000006c4000006bc0000069c, 0x8b4000008a40000089c00000894, 0x90c000008ec000008dc000008c4, 0xabc00000ab40000099400000914, 0xaec00000adc00000acc00000ac4, 0xb2c00000b1400000b0400000af4, 0xbcc00000bc400000bb400000b34, 0xc1400000c0400000bec00000bd4, 0xdd400000cdc00000cd400000cc4, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xf0c00000f0400000efc00000ef4, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f8400000f7c]
private def c_5_0 : List Nat := [0x5789d0e8e4e839cc29409547b0748934004c26adc98005d8281a063eb59d30661d3400733a3a20c002d9718ae900094fe0a430c0949f25800944b5b9280031182b4600074c18ea75, 0x2527842af4389c9b2e073981e29472047a3648838007526cb9184c449e4428757838508d400f06a9107000f28c2622442af13a1c9a0f73038508d401507907489340079461311221, 0x250a0000a3eba49a9c97020a80006855acc8032fc0a6244134000e1e860329d1e800503d052725c0814000fe89070f10a98108f400160ba747800a683830194e8a00075449e5184c, 0x740448c2b3c8480013240b4f62c000488e2c3d0480028571298e3d2a154005408aec960361a85d25400020fa9c7493496c32a000e2727412c012e04020004b140a000281e828a886, 0x4e8a00028639555c4a160ac96c3748488e92040345acc1680138bb2581986e923a3d442d24064f088100b400753da046c48000c45a224fb44422d00174bcc523800609f16000242c, 0x22af4da003a8fc88bc6c0e4b0ae2c000ea5d218f9925e2e800c6036f978007551aec86e70a8bd065d001d5d4eb2a800da6e730b4002863ab89455090b0564b61ba48e9216a303019, 0x461b8d09701025b65d001d5163622af5946a3736cdc0002031b88c0031c1518693b0aacd2eac172e936b7d005e5f9880a972e8023096418854a32400006632568c800752c2dc6c40, 0x58d98a3527a28160008aecbe036f9780c872113096c374a8424ae0538c48093c1c400d22e84576034c1c4e4e82e80176c37491d7c6346b413000339a1a68d0034a30cd63828ba03, 0x8c25643082ec24b0b72011474bd6cab8b271001d4744022af474003ac1e11098542cf90c63482331f8dc7a3a5d00174e2c7050b56a4c252c8160c240993c215197cbc0b001d5ccb6, 0x839f0e41a05800984a5921850b03fa8c165e3917d14003ac1cf85584426329538bba352178175e4f33922972036ba8c547200045760350849e88a0002846c75728c2403509c80075, 0x37b30e03d5808558550d3b0e472000a160b5161bc5acc6388456bb2598d86a2239c0006f38398de00142c0984a432b9642d45084163c4991d44636d9acd8e005801144a430a1600b, 0x32801467f0598542e9528a064853b9307ad5052d45a280004496c31e80146a53081864a91400050b005ad4e06f168f598c73928d3e63192a5aca20191d0a1525b0c16001402d6a2d, 0x36381140001afcd469701c8002805ba48ea13300d60bb13828222f711c0001d50a90c2215d8bd90ba139bdb66b36380cc00059fd462832acc984a4f1d8640352a85d22800194ccd3, 0x4ba1038ac1992026110ab742600618b9acdd0784dc8130046160650525daa1108341640004ab4120005035b4ad000255ae308855ba090005020dd56800126f6d02400bb5f8bdba6b, 0x8c25d08600e2b040960f8d4001f06b202ade399d1d01f0035db61537b203e007615630035904dd2a10e8c108160b87826003a9203e8b4d8d83c943d0d43c0001bb0ab184001812ad, 0x43a280cdf04804be910980400ec2a84d46bb089d164b90eba558bf17b74d66c7004c0011761546a160b9cc3cb0560284e2f711d000037615630160b808901e560cd54214b07ce600, 0x738a9760654b58c20d580a800726a8285ab516800984a4f04c0028009d8fa4a7484cbe082a09d38e2a69340200582d4426f6417c002f8330c26001402ce03d3935414b0168856a4c, 0x7491d48010000426ac2a8a0162a2a0f5607d428685b18762442600582d4a26f16b21ac6302afcb65c628b400510a85176c330818acda16800021316a1454158330c540000ab0500b, 0x262c050924382806d50892d302d000a0020b0ea8c602c30a9498e923af80c63438a80001059fd121d14000162800a241c3c09a71f5180d00400180ca7426003ca241c1d070000213, 0x73a70220b001dd0e2146b25a0081392e0c9c71028160005804502a32ac1664c250b44ab413834ee010002c54651400546305291c5a065d0560cd01680002305291dd2a31502ccab3, 0x23044ec28000ac502d001d416015d8f884df019050c760e99592d0128349706710a800750082c54bb1f10a44df4e00c16003a90c513808a7054003a90c92e714000ea770590c5f38, 0x1f48938066f9050c7614324ca0d6835a0c2800074607f51a94c2e923af9240614000ea01058a054bb1f019be0320a18ec1d648941ab405800ea430ab9c8c11159d85400008a8502d, 0x9800eb389cc8d70d49d49a5b2794caa572c14000ea0105a8c7d2284c8e102821b52492696c9e532a95cb016003a80416a31f0a006df03108ee87192614a4b74ae450003a80416a3, 0xa09f1f6fc7ebf9082a804060503a24128b46a3d22954b03c16982b03802707c4e20856315cb9dc2481789448a26d81cd2e00380270844b8a9582b0e3345400178819c2a000f0269c, 0x468a85e9c3e8b456af5c9bc1edb6e1a80e003a82cfe01218a07d3809a4dd24703b10aaec0d0aa8342a1d168d47a452696993288e984615ab9428c17800aaec24268362a001d45138, 0x8403dd8554225d264746880c6a214000ea0103aec7d2284c20500b3fbfe68fe99bf6640f0d4c5932f1183c00fb7e03c0075059fc02439c504503e09a4dd24703b10ab427608c3499, 0x591454230420582e1e0580016b032828a6b3729304e0d3b82c00510ea841600032e82b066801c00750082cfe075d8fa441349ba48e0f4b8a1a466328040075058040ebb1f4882709, 0x3a804681e0787400763e928a2b33283c00018c1952e130383d60b32d13094b42b829388f3e860321e0380002751a0fa110907800ea018c1952e1303a7120031a02c0e0076156300b, 0x3e4663455773c1e4f348a5cca50621492c2d50984c01f1680038f43c1285a003a80631194e060321d841f11f092ac685038771d9e0f4793cc540028a24cab05995c1a4c252d05000, 0x4e0bca0c1488505e0067a5c282f000b45e1f0f8003e05012b560d728845721f0007c62b032acc140d26129681f00144a4c4188020e904b149606559828b44c252d05e003ac1e1109, 0xa31070f87a3d5ecf70a000765a710505c770a000eb0784426150b1f1451ec4890eca4af2d35c870c88c3a1e3c001d48611178bc0075839f2612f84426733b9e4f67d3f73b358140, 0x1a3b0901e05ac0aaac0114c143372aa84e020000630654b8a80e138c9f03e2f8d051ae230a000eb0784424f93097ba9d6ee783c9e63e518f0ca970b05d3a2f6bb4014106abe404aa, 0x479f52eec0e1550802000040518058f062074b07c5a06049840c00009d630340382c16000082c1c0305800ea01761546802058d4e60e0004c1c07001d4031832a5c2607150582e14, 0x8b10daed02b92e0ce20684d3207001d402021a13912b00799410b34e130940d5a094600642060321d038000275270d160539449d12089b1566eed92bbe46f1030000318011440c2a, 0x1b82d60282602920b42d038007500c1e11091f10daed00512e0ce206969200b0041d1f1204800eb0784426150b864421b0f04000ea010101e0f08899f11f174e426285114454ca3e, 0x420582e481488962d31b13d2802001d402070141e11133e0222f098a0262a518b1941c1305ac050b32612814905a16816003a804040804944cb078b9f2110989c522b1603a453288, 0x37088f6811b03801184ab4a331c63334a71b0882d60d7339a0a4635108108160ba6c160067a5c200b0015ca6cb0380002750101c16342701912b032be8a60a59b94980d439dc4e32, 0x294612a0b2f35c081110b1cfca75603cc4054b81000db540901e008c255a4d708b1c080f5304cd8db5509008006e2ac4c1300230dc0e322b1b8ab1303c00df51038080c6e0100075, 0x63a311c36201157a130014c4acb03801a4717601d60522a810dacd059e442ac510acc6d702000e2ec2ab480eb0294600879109f94eac31b5c56c7079880a9702000e2ec2ab480eb0, 0x581380e00028123095692c0a4c40581cc6035f00c00c46b84572c7612302a0e3f01c000469460f28910948fca451310c6ec2a81dae1315b1c1e6202a5c0a003a9e630956b8ad9ab9, 0x12a359805001d402020394c680527019120a05b1d5ce52412824173c2b0642702800ea01010d0a60a72ab9960d25019062719a7c16003a8040407298d00acb050140075010046803, 0x9b4c26e080495c1c58572dc740f000e0aeae070000a063e03400073ac2416000281a1007000160e060001c0a0500004a6059a8140075008080e3402a550c9c270189489410b1660d, 0x6382812000381404010682c110c048300e003a83074b71c8fc88bc06000ea865715c184022af5b259060016ca00606d160c0001c0c058581c000b3a81e1407000181a0500808172f, 0x82c0404029d4143e90b5cba43028000a0600808ea040503a43126217410092181001074323c700a000340a06008081e233c81c08956202812c70881000d2292352ed00b05c209d, 0x100c020d0d0040005022c00600008140e020001402040100c0200]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 480904 507376 autsM_0 autsA_0 autsB_5 specs_5 [] 9 9 511 63 226 38 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 507376 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_0 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 1820080) = true := by decide
private def ptags_6 : List Nat := [0x526710005e471000524710005e2710, 0x5e2810005ec710005aa710005e6710, 0x526810005e48100056481000524810, 0x5ec810005aa810005e681000566810, 0x566910005269100056491000524910, 0x5eb310005eb210005aa910005e6910, 0x56461800524618005e2618005a2618, 0x5e66180056661800526618005e4618, 0x5e2818005a2818005ec618005aa618, 0x526818005e48180056481800524818, 0x5a2918005aa818005e681800566818, 0x5e49180056491800524918005e2918, 0x5aa918005e69180056691800526918, 0x5ed518005eb318005eb218005ed118, 0x566520005e4520005e2520005a2520, 0x5e2720005a2720005aa520005e6520, 0x5e4920005e2920005a292000524720, 0x5eb320005eb220005ed120005e6920, 0x56462800524628005e2628005a2628, 0x5a2828005aa6280056662800526628, 0x5e682800566828005e4828005e2828, 0x5eb328005eb228005ed128005ec828, 0x564730005e2730005a2730005ed528, 0x5ed130005e673000566730005e4730, 0x5ed138005ed530005eb330005eb230, 0x5ed140005ed538005eb338005eb238, 0x5ed148005ed540005eb340005eb240, 0x910620108906201005eb348005eb248, 0xb9062010b1062010a90620109906201, 0xb9462010b1462010a94620108946201, 0xac462010a44620109c4620109446201, 0xa988201091882010b4c62010b486201, 0x944a2010b5082010b9882010b188201, 0xb4ca2010b48a2010ac4a20109c4a201, 0xa44c20109c4c2010944c2010bd0a201, 0xb50c2010b4cc2010b48c2010ac4c201, 0xb4883010ad2220109ca22010bd0c201, 0xa9ca301099ca301091ca3010b4c8301, 0xac4e3010944e3010b9ca3010b1ca301, 0xbd0e3010b4ce3010b48e30109c8e301, 0x920c4010b4e43010ad2230109ca2301, 0xb4904010ba0c4010b20c4010aa0c401, 0xb4e44010bd104010b5104010b4d0401, 0xb24e5010aa4e5010a24e50108a4e501, 0x94525010b50e5010b4ce5010ba4e501, 0xbd125010b4925010ac5250109c52501, 0x8a506010b4e45010ad2250109ca2501, 0xb2506010aa5060109a5060109250601, 0xb5106010ac5060109c506010ba50601, 0xac526010a45260109c5260109452601, 0xad2260109ca26010b4d26010b492601, 0xaa5070109a507010925070108a50701, 0xb4d07010b4907010ba507010b250701, 0x94528010b4e470109ca27010bd10701, 0xad2280109ca28010ac5280109c52801, 0xb4e49010ad2290109ca29010b4e4801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1b4000001a40000019c00000194, 0x33400000224000001d4000001cc, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x78400000774000005fc000005ec, 0x894000007bc000007ac00000794, 0x8c4000008b4000008a40000089c, 0x9140000090c000008ec000008dc, 0xadc00000ac400000ab400000994, 0xcec00000cd400000bb400000aec, 0xd1400000d0c00000cfc00000cf4, 0xd7c00000d6400000d4400000d2c, 0xdec00000de400000dd400000d84, 0xe3c00000e2400000e0c00000df4, 0xe7c00000e7400000e6400000e5c, 0xf1c00000f0c00000efc00000ef4, 0xf8400000f6400000f4c00000f34, 0xfc400000fb400000fa400000f9c, 0xfd4]
private def c_6_0 : List Nat := [0x2f9743a204ea7401180a4c925180004828928c0010c8d37c22304c708011a8642228986f001b4dcde36801c26f31000c2626586000170c2482e007e10286007e3fe840070bf0defc, 0x8bc1dc3186f178bc0095189c4e3721b66b36632d53a18271798286178902e12381e0e8841d9780018273053076121782e7867950bc0031389c6e4662349a17092e914583c2c448c1, 0x311b4bd023827600642dc054e688c2480a0e6a178000305b4e30003a2083501000e880b18000162d228a7400627f4060070004aa6b3695cb0c4e271b9220fe8940229018ac122d05, 0x1aa51bc4519a54cc00220c128940051202a7a351000682889134648c2482b45a30000a0e67d14005b2506935440027600642da9cca68681a4d4dd33000ca666b994012a9acda572c, 0x7244190705b44831048a4162b078b45dc217411008c945a111625722000b2572b800ae585d95c004422ab08800632d49cb400315684c4a00255359b4ae5862811c0cd4420118749a, 0x48978001f508705c8a3d844f60033288f69409998007a4587d2800188b9426600321bf2a6f4c98a794907026a246164bc003ca283659003c9eaf32c00254629acadc4e3964d8bc66, 0x280e5a2a627b211a340b1cc6800329d4c49857998a03968a9868730b234c6a7412d00a7a4587cc6006a27c1c1f45ad00099580d0cc009537d90182f1998c7b511f05c17509e43c11, 0x783dde2582f1b456f47b0ac00f795188eaee77bc1e25880274c82b511f02e820c3219859094c85600953dcc475773bde0f12c18cca344c99870c8681d0569402b516453158025462, 0x4a9267c31b7c5e325098c001308a48c600951102e7c3a988565391990cb21773bde0f12c3de64d8491a40a0e68350cc10248e5025e0048a4253001e5f434004a8c5203abb9df1f, 0x22ab1524107a0c8a0053aac3a413faac005b202096800170c1449a1316c80db539a96400224a8c42b909d5dcef783c4b0f729c8e49259349e51005896d82820b978c7454902e525e, 0x53959dcef783c4b0f729c8e64d834949b48733040b43f5314c012a2218857213abb9def078961eef87c8d0a7232f1b5beda5937a65336c24a68691305426a23e1e04a0d5a3555646, 0x970ac00ee77914012a15cc4c53595ab4eb2d9b4ba612f220025462221d5dcef15bc242f12c3ddf0f91a114943a53a082e7c298bcc6da6c9a8560095110ea6215c848a4a1d2082e7c, 0x5a80254629a95d0c761d1794e5134af26cda773bc5ef01a3c5f2587c2b40051349a9b6690015d0c4a0c234bc002244e55359b448571029802542b9898a56f798161e2f022cb25b2f, 0x63060f6c16f9b4f6009505d5a6287ad9790c46c3a1a7c31a518c0ea287d9e9d5dad800a13d0c0f09a02aec012a9a8ae6cb5319a9b2b6004a8c5359b369dcef3e0bde03478be4b0f8, 0x311108af078961f0f91a099b46d31a4db8092b148cc872d0fc20a604801a4c12d98c012a0b94cf86222115e0f156ad8c67b15bc96ad914a845e366fa69645b608a4005331ca8f88d, 0x499f052de048ad1ac54a07026a16f8c8120014b7a5417299f1266222115e0f15e335b0587c3e4683613369b86d191e8186304a68c8053335092390820412005e3365417299f052d8, 0x298a46e7c510b98edf2c8483c009514c52373e289427908b7d8e120f37916140880254533ca845237510c5bcc6088791811000e06c37518dc0009224a8c4783a0e85200299125417, 0x8ca8a6291b9f0129130311200f18802546208824885322bc1e2f25a2c6004a410780053148dd4409950443cde628c43a1b3d31d2213088002253148dd44de628c436c718800232a, 0x1a4ea773c9e878613e04a48120095110222b299888af078bca6b379c4e6753b9e4f4b0f87c8d012b4148dcf8a26f3627c14138967edf6d35680131886cff4120aac8caa4183c1200, 0x1e949721e003f08c1e00025f8430d80216fea1440eb114d1e286640ba350c1807a9cd011003f012d1210b14c992783c012a04824013531110a645783c4521115961e5377c4e1f339, 0xf00216fea1440eb110895d0c173a06e86d2340784a290c04400097e1e0e83b2191972c12a0f4d0a91480012fc85bf9fe8d0b9e0e83b219008eb9423494a5434029ba250007958a8, 0x242614a5c1a00069198f021689d04000020869020000918b8834e360b9448e78eba6391a8d8d000453e3c02ef1792d200b1411286200048d8d84316bb4f817411803ac915800122d, 0x2fb813e420b089021400389c6380042e20757f0d622ff1234982640eb2c405f4f8d0003615821fa757f0686aff6089c48db672f4d42a1a05c1c723b214e23c1580202b4232c52a57, 0xa1b0862d701f0dc17410603abf452f4140a000ac6c34720e0289c1e275a4b1139a59cbd6197028003299c7800048ae16361a390707c0bc0104180eb2d14bd100284e7a5fb482864, 0xba18de574d10006a76702c28007e42c14750a2342e783a0e828007e028290b3a86182150b9f0388a5e82c28007e208f03a0a801f809859b086e03a05c2a7c46a502800048d8570b, 0xc9dc88007e0263b1e74c72351b20801f8090a029fafe0bbfd0c574d16cc8405383c202b212c09e3e649c8382d001cd021915801f80a85c4029111c391ccfe743fdd4eb760943029, 0xa018b498578702cc903001f8380a0285ae57390488470c94046993b81c5a007e0253a9a219294e47003f070e573904d0514d06488002229856490c81d3219003f01239212c18007, 0x495dfafe433fc2e7080c0c8d05830b0a43b562a0906b528b400fc04850142d809e086462b8e856fd7f219fe7031c0e0b0603058aa2c290ed5006003f509081600012b04c8b02c00, 0x22219003e15842309207015a823003f0805b5386400097e3fe331a7f46c331c8e94046163b81c0e007e024ae4123bf5fc867f85cc7012190400fc1d1294e47000b488152510400fc, 0x5316842992a801f8410a94d3456239a57e661f9694c810814c00fc32064906b082fccc491ca04a6008c2481c056a120004a2da6882007e05014061181800414d1e00e01320642e16, 0x108014c810809800fc048fc84b00a00078640cb40906b05001f80a0a019da7522bc1e2f2208542e7c298717a262aa6878640cb40900b330411c4903001f8092b11ca40b43adc2042, 0x1d801f8092310dfa574305d747081c160c2c3194876ac542907a683598496856e36d220c06001f83a23c04883f003f00ced3a915e0f1791042a173e14c5e0a4d1588e14131684299, 0x43f4eafe0d0d5fec113891b62a10ac4ae2d430302f0100801f8b432038907e080840006108ed34780399032010b1208817050410c2f159c87c01003f046571fbf5fc860bc0418ff, 0x450f024d25f9a44e007e004ae25720e0750b0b9f11a5e4a0714e0e45145b60b13801f80185c40eafe430e222ff0bb99d0ea75bb04225148604a007e0040c301a08400fc030046c30, 0x1c07534781e05cf88d4a0bc380557b2c3e4e4b81800fc00b907027858186c30511f1622e0b8f1709c80208301d6632c9a202fa5c3a007e00616062b89474273a2086c300c074bc98, 0xe001f8380880217103abfa2342088786a2403305a4203232c1e5d03000029e0780002a303001f80185c404e063abf8422588bfd3478201902e8d0c03d4e6800801f82700c2c0ce4, 0x49b0420085a2d86c20687400013c84c010b0339022373e05c383c4c270af433220830206632d165d0eb5c1e4b1122408ae5984c42be53034a0c302001f8391080002960e80002a1, 0x32014000672044390b020542e8d3e07d2812539441cc2068000ce408c2c6e7c0b8101a820d8496204003f07412000121606720446e7c098703020458753a2119b817c1206afc1a00, 0x81844000406bf4eafe1dd09345b06800084a20a68f1197901c0a450303400fc7801800fc78814010b030100a184685cf07409010000485819c811098542e7c46a501a9a01815acd7, 0x298c890660fd1420494782800014d8440004068242a44038640e00023f4eafe1d88e849a3c1c032640b8442c4843048204f048b0988e0182e12a48502400098302400fc828480009, 0x30000437028001a090100800040a81d34561d91dda1c2284ca2690585c0cdc6da4c0a2807151e4a04405004101334cb4020001c14fb0380008070e03412150b84cf803088283264, 0x48141004032c5a45716a181817808140009a10240005043f8120002bf410000380808050401400fc040200006010780e000281004ed0e1d40c7c1086c66174118040ca03001f831, 0x80400013e80400040480820020002804050482090040001c04c1010000c04010680400060240a03018000a090203412007e2d01a000502c1e0c000180435058001205320280007, 0xc040b]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 480904 1820080 autsM_0 autsA_0 autsB_6 specs_6 [] 9 9 511 63 214 50 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1820080 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_0 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6],[5,1,2,3,6,0,4],[5,2,1,3,6,0,4]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 509872) = true := by decide
private def ptags_7 : List Nat := [0x526710005e471000524710005e2710, 0x5e481000524810005aa710005e6710, 0x5e49100056491000524910005e6810, 0x569210005e69100056691000526910, 0x5a2618005e931000569310005e9210, 0x526618005e461800524618005e2618, 0x5e2818005a2818005e8618005e6618, 0x5a2918005e681800566818005e4818, 0x526918005e491800524918005e2918, 0x569218005aa918005e691800566918, 0x5a2520005e931800569318005e9218, 0x5e45200056452000524520005e2520, 0x5aa52000568520005e652000566520, 0x56672000564720005e2720005a2720, 0x564920005e2920005a2920005aa720, 0x569220005aa920005e6920005e4920, 0x5a2628005e932000569320005e9220, 0x5e46280056462800524628005e2628, 0x568628005e66280056662800526628, 0x5e6828005e4828005e2828005a2828, 0x569328005e922800569228005aa828, 0x564730005e2730005a2730005e9328, 0x569230005e673000566730005e4730, 0x569238005e933000569330005e9230, 0x569240005e933800569338005e9238, 0x569248005e934000569340005e9240, 0x8906201005e934800569348005e9248, 0x89462010b9062010a10620109106201, 0xa9462010a1462010994620109146201, 0xa44620109c46201094462010b946201, 0x998820109188201089882010ac46201, 0x944a2010bd482010b9882010a188201, 0xb50a2010ac4a2010a44a20109c4a201, 0xa44c20109c4c2010944c2010bd4a201, 0xb48830109ca22010bd4c2010ac4c201, 0xbd883010bd483010b5083010b4c8301, 0xa9ca3010a1ca301099ca301091ca301, 0xbd8a3010bd4a3010b9ca3010b1ca301, 0x9c8e3010a44e30109c4e3010944e301, 0xbd4e3010b50e3010b4ce3010b48e301, 0x9a0c4010920c4010b4e430109ca2301, 0xb50c4010ba0c4010b20c4010a20c401, 0xbd9040109c904010bd8c4010bd4c401, 0xba4e5010b24e5010a24e5010b4e4401, 0xb5125010bd8e5010b50e5010b4ce501, 0xb4e450109ca25010bd925010bd52501, 0xa25060109a506010925060108a50601, 0xa4506010ba506010b2506010aa50601, 0x9c52601094526010bd9060109c90601, 0x9ca26010bd926010bd526010a452601, 0x9a507010925070108a507010b4e4601, 0x9c507010ba507010aa507010a250701, 0xb4d07010b49070109c907010a450701, 0xbd527010a4527010bd507010b510701, 0x94528010b4e470109ca27010bd92701, 0xb4e480109ca28010bd5280109c52801, 0xc000000040b4e490109ca2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xb40000009c0000009400000084, 0x13c0000012400000114000000c4, 0x18400000174000001640000014c, 0x55400000334000001a40000019c, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x774000005e4000005dc000005d4, 0x7cc000007ac0000079400000784, 0x82c0000080c000007f4000007e4, 0x89c000008940000088c00000834, 0x9a400000994000008b4000008a4, 0x9e4000009cc000009b4000009ac, 0xac400000abc00000ab4000009f4, 0xbc400000bb400000aec00000adc, 0xc1c00000c0400000bec00000bd4, 0xce400000cdc00000cd400000c2c, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xefc]
private def c_7_0 : List Nat := [0x7aa59ec367c3e57200148ad4306004ee7482383f5fcff1b401603b80c0d730944412150685c321b0e87c4222804311a060083c448d11004e85a82299556f3b003ee74fb0038cd93a, 0x10486ad2080274e78fc786c3559ba4003b1d2d9ce009d0b1c8e57339dd24453135d72a9732a592d26802073b9d3cde878833d52cf61b3ddf00081c5a773a89ae5f51579bd0f106, 0x218ed60365c9e20cf83aa2132166406134770290c00764c80d32009d10c77039d935ceb620880dc98148ad44b90040e773a984e172f826cc672e91b1052cb337158522b532883643, 0xb3a590862f9794e89042e9461a05b19ce001e830de7e0d068006f3f069d20084220867a899e0dc7372451cae67eba1d4fe763b5dcef203c1725d2e2a5ce0078b216e495c802753b, 0x2f97830a7631dc120e02b31f000140a942f1004e9c8e58c47a331a8f935cd1b8e474384e4c2d840b600044268b75802108821ba590862f9794e89042e9461a05b1834008422086e7, 0x60b78006533b0606003eaf0844032aad56002b0d554fa001dc0a0949330620e523189431001c274f37a3d5ec787ba202cc80c268ee054d00210eb5b3e132f9001e1e27921a202cc8, 0x7c15d4e3112014c68b01821962205ab98c4c199f444009d10caefa53891b68b01890005704b301c24632ac2c642f33592612b36c48006f2f58c643317cbac132000b85e81b78c866, 0x789d52c973ca3c44764c80d222f19a9c480865a8c16476309000574417cbac819800f0434d08862a72ba202c5f640880024458141e09660c40003060219624002688678833c51e79, 0x632a41c6a3a20d56252691944b4138940043321b4e22f23aa45e0021a9c633a0182122cb2911d04c6731a1f4ae6d98cc800843ad10703c091f04e3b28410186fa1c12330010cf106, 0x2f319523c1380086a718ce9c8e51280c109113b99108223094013a7d275a6140daa98f2a1d4ac4e009d391ca2f21a9c628b369c40a0966094b87d440b9f4826d934c2b21280086a7, 0x200580043538c6742513a2d0c6d3881412fa6d9845e7d17209644d128019843538bcca4f669a98cb52f1319282591105e006a37d821b4f27c302f0009486a71880c10cb5189d10c8, 0x84220345c4490cbaa7748598cb013a1c120e5d858010821a20345d53b9e261850c509c82249196e2700420f5135f9f9d6887c8cdc91412b95cc82743a9d8ed773bde0b90b170dca9, 0x3f29c4a1a5814caab70b002107a0b1e1c8e57344e28734410c386f188b92c4929adc34002f97590180039e108821c4dd21a2ea9c2c31170604ea14b4503816004210e0f04aec5c00, 0x18cc2d21980211130b3acde2e3f060ce1f5e2843a17432e8140a00300ca676f8bc01140e0b801080d224bc5c6409c001684040248b0d002107a21a21ce163c1cdc8e5733f5fc18, 0x11ae88c0013065763c004222616759bc5c703f0605e4e830ccca1d529d942100c9fd4842198021016758cd263c2cb210c192d84124852a0cc01080b3ada45b6421c2e1248a14a43c, 0x179d4642e584186c9b31985b40a00420f43b629a4d6e11900015080d224f42d418616e3228129482f000c09e475186001080b3ae266f3f0605c70179381433580f1421d230280017, 0x418c9fafe89c502ceb179fcde0a498a456a20dab06a34590c800522a2dc64000509e1016759e864cf1b3f9fa2d731d45e33723945e008326c660031985b42f0009e1016759ea260a, 0x758bcfc6f0d224325b4912c94852480035080b3ac5e7f37828f51372451cae6743f5d4fe763b46463308cc6aac0d9251c40772306400148ad38490018cc2db19802107a72395cc1a, 0x4389c2cc562034920084059d62f3f1bc2e0a1933c34898992923148a8848f164191c01080b3ac5e7e378c892c82c85c9432004202ceb179f8de1a44a8522196411c9085250021016, 0x629a4d6e1038021016758bcfc6f0f064143267868fe273d284ee17119190cc303af14a0d20109c4ad1d01c000a1933e1016758bcfc6f0d225901723961ac49109e5423c0f0780108, 0xab8c432f984e263329cccc393453cd4873605008522370cdc7c2645a346a9f4f01004009790d442b133847a6d460d53a9f0100800070a06d840a004202ceb138285e6f1933c0e21, 0xb8100082409542e0021a9d6d3a7d0cc140d0b35414003299dc0160005036c795082560d0010d2a9f268a450824823c6897299556e0a002fdd67e1b2c0a0b740a48a604498100007, 0x92cae53269449dfaff8040a090502035441f6f85c9eb01b1f9d6250100101070b8000e14068817c0d0001dc615012fc5d125b4a6501c954ae49259349c3a296f87c0843051f96009, 0x6809e470363cde8f57b3dc6a2c59834000706809e470363cde8f57b3dcac44598540007013ca0c78759c0d82d229f81a00013ca0c780804916040001dc615012fc5c1c8949254b6, 0x8ea0d00008de040001c04f279bd0d906383d4f0f675bdc08362b9f8040002009e5063c3ac2a0d0caa0348a2f17192040017cbac90d000080279418f0eb209fc8440568640007, 0x7584000024b03400fb020345afc7e90c2afe7f8da00190e0ee08cf0e85c3c1845040248b02000604f2428c3c0003c143a0003c08380003c043200010542a00759bc5a83080491615, 0x233c7e4220360721c2d36cb0a33d8203a0002290f8090e001521c0d00034aa0c2a438180031d8c3f0e000bc5c6486000072285c00047e3ad045529adc2a007d8b5f810090000843, 0x9801f60d0885df8fd7f04c6a3a6c84400fb02034241867b1c752f9c3acfa1a0e87823395b1382611003ec332f7ec01fe13000082211001c0d82d37bc4f01109a2c22000123c3c00, 0x7d8342a120ba9c9d2375aa8222c06154a0736f93c108b3883c50dd0f04c74395783000047d8342a120baa858115393a46eb5c13ca6df39824e48b150303c136e0e474af0600004a0, 0x9148422068f328f3200300008fb0685424175393a46eb2a940e6df27820e22809860c4606836c2218003ec1a120a85d4e4e2837cca550603d64d10886000077d04400072203c0004, 0x4d2641a00008401800030122e0100800080d090542ea72748dd60c07861704f29b7ce609390a8260658ac8c40600011f60d0a8482ea72748dd60c0786170533993dbe09390a82684, 0x5f29874140001c280700009300200011f7237585630ca06c66351c8d85400078e8540006020c41e12098000806083ac4a0a090000e0a050000e5708000080618bad6c0d078000806, 0x63168280019b542ca75f8d876d7349adc2070001c0417010000401380080002038044807000080207068340001023ac0e000601802fb09a9c21188f056331f2685c04070d8500400, 0x381462123c3c4f2244a088ec0801a45965305ac99c5101800080675a9c620f0289414050001808a718bacf0f13c878288b0282598db070dd8c7b2c01400060202006db658e0161c, 0x340401063ec2201000300203008000c030204d4e108c47a331f26abd2a200180008eb380909c175381000fb0301067237585420a7]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 480904 509872 autsM_0 autsA_0 autsB_7 specs_7 [] 9 9 511 63 177 35 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 509872 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_0 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,5,4,6]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 513696) = true := by decide
private def ptags_8 : List Nat := [0x5a6710005e471000564710005e2710, 0x5aa710005e871000568710005e6710, 0x5a6810005e481000564810005e2810, 0x5aa810005e881000568810005e6810, 0x5a6910005e491000564910005e2910, 0x5e9310005e891000568910005e6910, 0x5e461800564618005e2618005a2618, 0x5a2818005e861800568618005e6618, 0x5a6818005e481800564818005e2818, 0x5a2918005aa818005e881800568818, 0x5e6918005a6918005e4918005e2918, 0x5a2520005e9318005e891800568918, 0x5e6520005e452000564520005e2520, 0x5e2720005a2720005e852000568520, 0x568720005e6720005e472000564720, 0x5e6920005e4920005e2920005a2920, 0x564628005e2628005a2628005e9320, 0x5aa628005e862800568628005e4628, 0x5a6828005e4828005e2828005a2828, 0x5aa828005e882800568828005e6828, 0x5e4730005e2730005a2730005e9328, 0x5e873000568730005e6730005a6730, 0x5e9348005e9340005e9338005e9330, 0xa9062010a1062010910620108906201, 0x9146201089462010b9062010b106201, 0x9c462010b9462010a9462010a146201, 0xa188201091882010ac462010a446201, 0xbd882010b9882010b1882010a988201, 0xb50a2010ac4a2010a44a20109c4a201, 0xa44c20109c4c2010bd8a2010bd4a201, 0xa4a220109ca22010bd4c2010ac4c201, 0xbd483010b48830109c883010ace2201, 0xb48a3010b9ca301091ca3010bd88301, 0x9c8e3010a44e30109c4e3010bd4a301, 0xbd8e3010bd4e3010b48e3010a48e301, 0x920c4010b5243010a4a230109ca2301, 0xbd4c4010b48c4010ba0c4010b20c401, 0xb4904010a49040109c904010bd8c401, 0x8a4e5010b5244010bd904010bd50401, 0x9c8e5010ba4e5010a24e5010924e501, 0xac525010a4525010bd8e5010a48e501, 0xace25010a4a250109ca25010bd52501, 0x9c906010ba50601092506010b524501, 0x9c926010ac526010a4526010a490601, 0xa4a260109ca26010bd526010a492601, 0x9a50701092507010b5246010ace2601, 0x9c90701094507010ba507010aa50701, 0x9c927010bd907010bd507010a490701, 0x9ca27010bd927010bd527010a492701, 0x9c928010b5247010ace27010a4a2701, 0x9ca28010bd928010bd528010a492801, 0x9ca29010b5248010ace28010a4a2801, 0x40b5249010ace29010a4a2901, 0x4400000034000000240000000c, 0x94000000840000006c0000005c, 0xe4000000cc000000bc000000a4, 0x13c0000012400000114000000f4, 0x33400000174000001640000014c, 0x5740000056c0000056400000554, 0x5bc000005ac0000059c00000594, 0x5fc000005ec000005e4000005dc, 0x6bc0000069c0000068400000674, 0x7940000078400000774000006c4, 0x7e4000007cc000007bc000007ac, 0x8340000082c0000080c000007f4, 0x9a4000009940000089c00000894, 0xac400000abc00000ab4000009ac, 0xbc400000bb400000aec00000adc, 0xce400000cdc00000cd400000bcc, 0xde400000dd400000d0c00000cfc, 0xefc00000ef400000dec]
private def c_8_0 : List Nat := [0x1797400386834400301ba89a0004d9fc827e17a3832204897400d068970220000b50ba0900389f50f8b80412670d08452ab008021efa74ba0864a18a4812008bc3e0e01048457401, 0x75bd9eef82e8e07cba0a000de620d174000104b4486670d38dc8e57339ca69f68174e09a2483144045c170581446b4c54140002524ab18974ced1000047d18088fc545d68c651a8e, 0x18bf4cefc3523436b35a165563e15045a20046a385e8d0000412fb7518dd6d57e3b070d67ebb574d87f8f9b30008bbdb5011fbc1b70278b72065e823c888b80000412f90a3a9ea63, 0x46a9800143119c9464258cd2045221e938005329ca26400024027d0a1e5a26f312cc881c411911a547935574d614b5d38f1753c1d8ef7685000b35a165660000824fa143cbed70fe, 0x25383e15045380004a7d563811aed203a4e00012010a27042a631b8cd42325391cae65386d20aa1527d686f1c0e988c52d05000b329b9d6800009e4f4e70e14d549f1529c0021, 0x258cd202200024443137acc862200004130e86c4a20671123623132ec30530a4f8e0440000824ce7d4e2cc34e335391cae673ad13ed015045543e1108ce09a670304400339bd389c, 0x89440889c33a9d771168a9c000900c4e28298aa7c71088b425a200009a91a1b5d800de1c46c44baa700024c83137988384346c453800008262510113a8c6eb88c4cba3e1c2e93e64, 0x10c8a646980012925584c7c1153800027d0a060f80b11128c872279e8886d4e00064354b9e800010c1f0160d6608800010a44044a73c9e9a2674e11428000e0691ad1000042822, 0xa060f83054918f06c688d5064801a086000301b43648000249030489b8920c28338600000860f8d14180ca605621a80001049f428183e2714e4569990f2d73c11cca1e35355ac65, 0xa060f80b1112120aa09a7c9464390c89e6d569186400009f428183e19460a705834909f098559030000041a183e02c06055e1200001329f42818351e4f04639110603000004ca7d, 0x299e566780f06cb08918000027d0a060f8301929d66500194c0ac40a00002183e29c32b35d20c26150d2c0d259172c4a0000082566437518ce4eb0d11ca6b629065181900004607d, 0x3110cf2b36baedaad6068000214399f4307c0f02c1a22241293e130ab201a00009f4307c538c0a01e699a83c00008242873331e4f0d70f06d1cd56b07800013e860f8143300c0ac4, 0x25b856e1e000247c111800012b2578f8440000825d4eb1c19066a81a055744b26a583c00048347c11520482a00048c4de6221acdae1c46b55ac14000501a0d000240273069d4626f, 0x75bb1da6431914de331c079dc3e5d12c44984d9052c5b26b34e220061843c00048f46ec311000120106ba9d638320cc8a636ab5a0ad883365b4db6e374bcde6fb803c441104860ba, 0x241a3e180fc545e0934858403f054000d0082428ea31991d6ec768784433191ad203e0a8c0971a7704a36af5c0500009198e120ba258c800010f050c66f2eacc44000480428ea, 0x5131c84061e2d8be1f11000020906850ce1537878526371a35c81c729ad20b37308c14e75a2f9a0704982084a20f0001a090a19c2a1115234bcd52e849acd757b49485c5728c8c1e, 0x892cdae2a10ba9d8ed77bc1e2324788134375f95104f463bccb07c571702cd20f0003e2e570c80001048343c1433854de6371a35c81c1539566aa7308dceb4681c134104caf87208, 0x47a285e37441c0ac043b810000900834286746975aad66bba9d705830843c9f37acca82065a68503763960b478572202c2b6908800090083428670a9bc3c226a8a617132eb58230a, 0x3387168280000412140f27c083875baa14676ac2dad0c6bc34350e55884440000824281e4f99cde040e2cd681a31b8dcce4728100009009bc281e4f99d1ad52eb5966d72a3a9d622, 0xa0793e041c3add46771b91cae6142ac460c433185e8734818080004804281e4f810563a1c3add4672d0ed0e96130bd9ecd3412418760600012140f27c083862314b42b000503c9f, 0x5508ca0681607560140001002140a8a924230f1a41e1764850002e133243c00008113eab2408cf668018bcd20707af4280000810f67c0c030001402010006711234080400024020d, 0x214c06c46296838000a0742a1c0d2cc280055a482a1500050422366334b61d0000412630a0c43a922508d98cd2d85000010a18c861c59874000902004c6e372395cc140e2d13e2a, 0x905982230003002040680d4aca220296a593c01c1cbd11000080c09b00b8c110800281b222143c0069871061d00010020c06acc38ba2820c261921aa82e71051457c9e03018000c, 0x9328142650af48e0e3c0a000040081cb078130001a0c0200428060ea0c06234e84c24a5650980e583c08c000c0682942bd270980001020301a144180c0c1d0f2d4ac593c01c4222, 0x7518cc871758809a8c118dd0207000cc68961180018040181d7a0700030080e53838000c008101a140307446451404d3a022a2f9160a0dad4b2780b839920e00010180d00ae8069d, 0x39144f4a81400018040982c1e176485c000406024020e05850b6184192006bc2d31d8a371c254a4553b88c000c02004165b6613c94720c0001804008241c0b0a0601ecf6681d064a, 0x5e2dc24bd66b3c28a5081b15a1b0f2014035262a42000008348c57392e492103a040000d02030020e058502630552dc040345a0c36940b8a0b64f661c8941700030080105b349464, 0xd8008a640b8001804008241c0b0a08d9ecd0820c94ea31990e4eb102306e81198d92e10000101a0c048041c0b11b342e4801add7a122d2c988bc1c040944d38840000d060101c0b, 0x1c1a0c02004380359a096e4509848445b242f0ee5607000080c008501c0b03840365b0c20c901c019dd785603800080c038401c0b0a33436830e00c4cbd0d8000e10070642e4a, 0x1b85000090603408070829cb60f4180d04b75e04c245a592958ec5220dc70ac4a9542000068300e090720c201d2285d04d70122c1ebe12a39aad608000080f0c03c0004030641e10, 0x42114320003825027f188ccc818000044e205f18c9417000101801038241a14418419acf5b84c24ba61129d463758811437041841000020300e090833c06bd2d31110bc1c0911481, 0x780c2015070717a26040000e08533319a5b080000e0846825749f5303d9a0f00030082909844120004804180d0833d9a1441820048b0b860328c1bba9d608000101807251254e06, 0x222d41e0003038121d05000120e058180c0003a341209000041a0e03830080b0402434ba65098061244b043e163c02400080603414080002c180453838000806010160b000101808, 0x800020805af80200018181c450180002094180c000406038140f018984201008001401070100a563b804000805810180706804120e0302974ca01898248260a248a16169e10a59, 0x60103a080200008301a02]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 480904 513696 autsM_0 autsA_0 autsB_8 specs_8 [] 9 9 511 63 157 45 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 513696 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_0 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 1558448) = true := by decide
private def ptags_9 : List Nat := [0x5e47100056471000524710005e2710, 0x5ec710005aa710005e671000566710, 0x5e48100056481000524810005e2810, 0x5ec810005aa810005e681000566810, 0x5e49100056491000524910005e2910, 0x5aa910005e69100056691000526910, 0x569310005e921000569210005ec910, 0x524618005e2618005a2618005e9310, 0x56661800526618005e461800564618, 0x5e4818005e2818005aa618005e6618, 0x5e2918005aa81800568818005e6818, 0x5e6918005e49180056491800524918, 0x569218005ed118005ec918005aa918, 0x5a2520005e931800569318005e9218, 0x526520005e452000524520005e2520, 0x5aa52000568520005e652000566520, 0x5e472000564720005e2720005a2720, 0x5e2920005a2920005aa720005e6720, 0x5e692000566920005e492000564920, 0x569220005ed120005aa92000568920, 0x5a2628005e932000569320005e9220, 0x5e46280056462800524628005e2628, 0x5ec628005aa628005e662800566628, 0x568828005e6828005e4828005e2828, 0x5e922800569228005ed128005e8828, 0x5e2730005a2730005e932800569328, 0x526730005e47300056473000524730, 0x5ed130005aa730005e673000566730, 0x5e933000569330005e923000569230, 0x5e9338005e923800569238005ed138, 0x5e9340005e924000569240005ed140, 0x569348005e924800569248005ed148, 0x99062010910620108906201005e9348, 0x89462010b9062010b1062010a106201, 0xb1462010a1462010994620109146201, 0xac462010a446201094462010b946201, 0x9188201089882010b5062010b486201, 0xb1882010a9882010a18820109988201, 0xb5082010b4c82010b4882010b988201, 0xa44a20109c4a2010944a2010bd48201, 0xb50a2010b4ca2010b48a2010ac4a201, 0xa44c20109c4c2010944c2010bd4a201, 0xbd4c2010b50c2010b48c2010ac4c201, 0xb5083010b4c83010b48830109ca2201, 0xb1ca301099ca301091ca3010bd48301, 0x944e3010bd4a3010b50a3010b9ca301, 0xb50e3010b4ce3010b48e3010a44e301, 0xa20c4010b4e430109ca23010bd4e301, 0xb50c4010ba0c4010b20c4010aa0c401, 0xbd504010b5104010b4d04010bd4c401, 0xa24e5010924e50108a4e5010b4e4401, 0xb48e5010ba4e5010b24e5010aa4e501, 0xb5125010b4925010ac525010a452501, 0x8a506010b4e450109ca25010bd52501, 0xaa506010a25060109a5060109250601, 0x94526010b5106010b4906010ba50601, 0xb4926010ac526010a45260109c52601, 0xb4e460109ca26010bd526010b512601, 0xaa507010a25070109a5070109250701, 0xb4d07010b490701094507010ba50701, 0xa452701094527010bd507010b510701, 0xb4e470109ca27010bd527010ac52701, 0xb4928010ac528010a45280109452801, 0x9ca29010b4e480109ca28010b4d2801, 0x240000000c000000040b4e4901, 0x64000000540000003c00000034, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1d4000001cc000001b4000001a4, 0x56c000005640000055400000334, 0x7740000059c0000059400000574, 0x8b4000008a40000089c00000894, 0xadc00000ac400000ab400000994, 0xcdc00000cd400000bb400000aec, 0xf1c00000f0c00000ef400000dd4, 0xf8400000f6400000f4c00000f34, 0xfd400000fc400000fb400000f9c]
private def c_9_0 : List Nat := [0x76976720042324465142ce0001609a6586c5061e496fc4da6c00182726d36007a109320461831d2f4003cde8777a000e47473cdc011c54b8dc0a609cd8001a0e2b43400399c5cf35, 0x3f20200d10047126e29aaa435361f344408b4795a07044f4147c001f38a6b368e24d128e2b40e08d182b44011c714d5521a71cddb09309c002ca77a26c9f382633e723e4f8f800cf, 0x7a9a824006933e725a4fb48006e35bcdf07569001c6d88e4754cad0e34a411f48238421c00279a4576900238d1719cd50d871400fe129ca79a4575338800d140856729f69165c400, 0x54cdc24930ab98fc808091c309c268718a3e0013ca25364870007d3fa060215004707cd10938c2b3554048012970a9c2a1500362389368b8ce6a871070241b8038102156926484f3, 0x544d552938084d4c490e21440894715a07045041492008e2a26aa90c40426ad534de3a9961b141c497ea0cf2208f23c92008e2a26aa99b84926470c27038c5281499218004715135, 0x3633598eb30014001405b65d21834bf9d67c05800f20c74bfcd27c75860011c544d5533749c7430490b29d5a0f62a6c971e4223c460f0004c2c4f0e4e1384b6083c16fc07800311c, 0x9aa4c9e1c05b120a0d4809960341b2f81e0081c101a008e01434a99aa4c38c0091223a888bc7a3042769ecf8797f82c00128e24d51379aaa47c0f7337090996182d5a1706b69d405, 0x73888aeb2359a9ec2200094b2b3371b5ec2500014301b43a66381a54b35aa2373894da5a5988c0022351616423004700a1a548494cad0ea650e2244a38ae581635430008e01434a9, 0x11a420704058004cb05a0a8deec1180238930906090050d35542391100238050d2a66a120c06d32223e855cadb1196cb8a50c0019cd437b35d860118000a180da1d331c0d2a44625, 0x108b94cd30d98cc8a50100238050d240308805aa66a93602c070b420808422e533641422004700a1a48061728e5c00804001a0d97c18004700a1a54cd526182787188c01116c1705, 0x2e38050d2a66a90010c44ce53f2020202004700a1a4803d52220108c428e5706ca09d010001f1c0286952e75309036af4e94846008e01434900c22016a90924c70475a2d88202, 0x80054007d0ab942400874421e0f0021d321f058020482028023802010023a930901434a99a83c051e06c162ea18c02d0e9d138b1da333aad0b64062148a0c9010000b1c0d8755a0b, 0x10899c80a000080a0b4ca1d3a888542ce055864361c686788ce8727408c000202a22150b864341e1288c4a261572b6c44321788c4600803e4607a7d93896af118011d1411000fe81, 0x1cb2a2f1a8c82800050e13c1433580dc6abf05000040524056541c27869110a85a42181886ac01f0e19444851289cadf422960be5b007ccb8980a3d1ee5ec9794c2633299cd08697, 0x10888722446c3a1b0c1287a150b0500160371aafc4a001c9099e24000080a23278704270562222ea18c19c3cb42d88800c407ab0e671740840074393a01e000106846052446c148d, 0x2334044004e0418eff3d884000a50278c820002b4140527871389642868361d5a8e4769e0e8001006223e03a0041a50401b000cc6e355f068000a0d8755a0a0000834051193c380a, 0x130a870a42b18d541e0c1916e2e00008148850078acaa150000a9e510e04c000303846230004010f01180004700783c0002052590a1b56ad440553130cba0e10bf8bc891a2c57a43, 0x10178c4896b999161b1a141622e00008142a4c2683c504786034b1150001405130a870a41d159282a00028661a47888001d568292c850d0881ec30708c422e10800040a428692c05, 0x108756a2031175fc7b2f36d12a2168d020cb58af43476233c434000102984c60f1491e180d2c4340001088148b478795623082d5be61170015a0e110843a2a118405cff1500014b5, 0x3803d561a0f2d440550b0000c0835be03c000130c1e704a14190b115b7dbc7a0d0000422108755a0a070a85c1a0308dd4ab0b8791018481516216512907e646a85800ad150b81c22, 0xba58341c6187d1e8e1a85c00020b2b414054b0718670558696a060407976f84a1dca0bc588d8340001080aa1a002b4140507b0dba1c2405d0b000d9282e00012b4141d108882cc3, 0x924a211239107400ad0b05c341b050156a234621924261c0d140b73186c000e44a4446105abfcbc1b002b42e0e0b0684f277f4a0502c44a44bc2367868000a47a386a1a000081405, 0x80a0d2ec1a4f2583ca2490891c880e005a858180a4423c3090311757afe01838bea30801dde03000282c170d06c40620ead1188f0c24010bd03858000202834405d834964f07, 0x5215070c20d00004103cbfdde0e0428ca8386104000027f3b81c757784146541c26020000b010180731175fcee0717ceaa3778402e0005280c8666b01c000a5a80c0ea032199ac03, 0x6aa8426030000806170b03008e90a0280a100d1e5fcee3e0388468841d60ef8831e01aeb47860fcb15bb987a594a83400020b03008050805dd214053fdde7c041d5ee78759f9aa65, 0x77bc4f406002e978340c00004700b8001405278708a960a05001384a850004206b0c260002c5c0f185a9081ac3080000468068002c0a028300604748502e0d5045e30757c0193e65, 0xb83d56120c855ca08000300cff7f1e40c00070a57e84450d50a8b1e0180005018400cb51c821860300008aa080000c2c0a0281026f7031e028c30b83cdc9655a541052642c4302b, 0x90810000a018100487478886e355f80c0002058080003028111a071c81000050e13c4425020000a03110109e1c1280c000a0b00c440661820180d0223d703502000041f0600186ed, 0x180205010040007018101001008000209768040003930200004038200c240300007160400006050301c10070012058114382000039481c00038a8180003848140003]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 946323 1558448 autsM_0 autsA_1 autsB_9 specs_9 [] 9 9 511 63 154 49 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1558448 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_1 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5],[0,1,3,4,2,5,6],[0,1,3,4,2,6,5],[0,1,4,2,3,5,6],[0,1,4,2,3,6,5],[0,1,4,3,2,5,6],[0,1,4,3,2,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5],[1,0,3,4,2,5,6],[1,0,3,4,2,6,5],[1,0,4,2,3,5,6],[1,0,4,2,3,6,5],[1,0,4,3,2,5,6],[1,0,4,3,2,6,5],[5,6,2,3,4,0,1],[5,6,2,3,4,1,0],[5,6,2,4,3,0,1],[5,6,2,4,3,1,0],[5,6,3,2,4,0,1],[5,6,3,2,4,1,0],[5,6,3,4,2,0,1],[5,6,3,4,2,1,0],[5,6,4,2,3,0,1],[5,6,4,2,3,1,0],[5,6,4,3,2,0,1],[5,6,4,3,2,1,0],[6,5,2,3,4,0,1],[6,5,2,3,4,1,0],[6,5,2,4,3,0,1],[6,5,2,4,3,1,0],[6,5,3,2,4,0,1],[6,5,3,2,4,1,0],[6,5,3,4,2,0,1],[6,5,3,4,2,1,0],[6,5,4,2,3,0,1],[6,5,4,2,3,1,0],[6,5,4,3,2,0,1],[6,5,4,3,2,1,0]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 102176) = true := by decide
private def ptags_10 : List Nat := [0x5e4710005a4710005e2710005a2710, 0x5e4810005a4810005a281000568710, 0x56691000526910005e4910005a4910, 0x5a4618005e26180056931000568910, 0x5a28180056861800526618005e4618, 0x526818005e4818005a4818005e2818, 0x5e4918005a49180056881800566818, 0x5a2520005693180056891800566918, 0x5a2720005e4520005a4520005e2520, 0x56672000526720005a4720005e2720, 0x5a4920005e2920005a292000568720, 0x5689200056692000526920005e4920, 0x5a4628005e2628005a262800569320, 0x5a2828005686280056662800526628, 0x566828005e4828005a4828005e2828, 0x5a4730005e2730005a273000569328, 0x5693480056934000569338005e4730, 0xb9062010b1062010910620108906201, 0x9c462010b9462010b14620108946201, 0xb9882010b1882010ac462010a446201, 0x9c4c2010bd4a2010bd0a2010bcca201, 0xa4a220109ca22010ac4c2010a44c201, 0xbdaa2010bda82010bda62010aca2201, 0xbcc83010ac883010a48830109c88301, 0xbd483010b5483010bd083010b508301, 0x9c4e3010b9ca3010b1ca301091ca301, 0xa48e30109c8e3010ac4e3010a44e301, 0xa4a230109ca23010bd4e3010ac8e301, 0xbdaa3010bda83010bda63010aca2301, 0x9c904010ba0c4010b20c4010920c401, 0xbda64010b4d04010ac904010a490401, 0xb24e5010924e5010bdaa4010bda8401, 0xbd125010bcd25010ac925010ba4e501, 0xaca25010a4a250109ca25010bd52501, 0x92506010bdaa5010bda85010bda6501, 0xac926010a49260109c926010ba50601, 0x92507010bd526010bd126010bcd2601, 0xa49070109c907010ba507010b250701, 0xbd107010bcd07010b4d07010ac90701, 0xaca27010a4a270109ca27010bd50701, 0x9c928010bdaa7010bda87010bda6701, 0xa4a280109ca28010ac928010a492801, 0xbdaa8010bda88010bda68010aca2801, 0xbda69010aca29010a4a290109ca2901, 0xc000000040bdaa9010bda8901, 0x5c000000440000003400000024, 0xbc000000a4000000840000006c, 0x13c0000012400000114000000c4, 0x33400000174000001640000014c, 0x784000007740000056c00000564, 0x894000007bc000007ac00000794, 0xac400000ab4000009940000089c, 0xcd400000bb400000aec00000adc, 0xefc00000ef400000dd400000cdc]
private def c_10_0 : List Nat := [0xe58005758590e5700adaeaf44a300abacaa435000c7cedaa1023fa2503f00c425a20002ce0200a3a1a242a100ce01da00d9c7013e4f0100c424d900b3c445c4, 0xc5577d084b170f7e5900716f7e006f701f6f00c4b4d0b5d1b6d20f158d0f00c4217d00c4c67c00c42b5c007c7d7e315b00c42a5a00a3d65708095859005a5b5c, 0x2245268d2200c422244500809522863820d3b34522008687883d8600b0b1b2449e00c4a32b8d7f942581963b7f009e9fa0428d0050a195595a5ba25c7ccecf, 0xa7974509225e5d2745009978195d005b7e58470a14817b23275e45006b265d455f6d282600451a9879274500997a2845006c6b5e5d272600c49e225b2b2da322, 0x7273741f6b001c4b670a5702450026455d5f7a1f196c97424200265d976b186c5e295d009879296b002642286c9878185d00996d8d0157d95ba265941f196c, 0xd9657e7487763ec7ccb6cdb7b8b9babbbcbd34883b503e008a8b893d8800c4b58700c4b47400080a9673008d01d95b9e5cd7227f7542451c7d6b4910d8761472, 0x3e00223e2200c42c2aa33e008dd9015b57a27f3b58470a739e811b6542233b008dd95b7f0157099e723e0745507d3b863b008dd95b7fa2735809223e073e008d, 0x4500c47ebe49572a20a3091b4a42008d3ba1a25b2226946b481b029e570a3e00263e1f6c5e421997782726008d3ba1a25b22997a5d42008d3ba1a25b225f6d5d, 0xa1a25b17164595a35a1700263b161b954500268d3ba1a25b6b66173e50863a1700c4203e008d3ba1a25b229475263e455d2600a7a8a9435d005b1c119e774215, 0x1010017595008035826008d3ba1a25b2226177e6545463a50081548170017657e268d3ba1a25bd3d457d53a5a954500a13a078066585a1402d5d43a00268d3b, 0x3f570600015d02000108a10757d306025801001708a10107045807001701da570358047308a3965c5b77d97cc53e884a3316b67e26080087742600592657ce, 0x181900017aa6a57930160001777e5b227511439c7908196a642908006860270800023f07493888807d425b0700023f1701a1146b661538c57ca25b7722417507, 0xa751108a49b781618a5792e0800015b2218647a1a1800012f2831a66e621a1800626927160001777e5b227511089d7a16180800196218686028180029316960, 0x3f020706175b0849c5157c48d904a1140007023e39880800035007000617023f07030814474ad93e7cc50300173f020601070358047e4938887d395b779622d9, 0x220200c4ca2200153fcb1500193fc81a00161815321900078818001507023907000803761600150808003f0207140301178649c5157ca2a167d9237675401500, 0x6260923001a0815262600474f10260022039523001a16174022000106158c751a1a001a9e0a1c2d481a00091b2c471a00027e15001a02150200c4c915001502, 0x85379093111d00be1d0c4c1d005653372c0083358e911129008f92111700070617674b04060026170604270022a1260015145c150023a315001a151610100023, 0x579e6f1d215b2a20a3091b4a1b00c46fbe49bfc0c1c29e811dc3255b2a2024a3661b1d00c4be49579e1d091b474a201d00c48481be579ea3172a295b7f042c1d, 0x551e35718e91110d0044839e5758094b564e53361e8e91701121002203021408109a7b6a632803002614a214000323010810060215a47b312e631b1d00c4be49, 0x716a1708694d050500290c4c541208000123081007191527023fa41d6103131f4c03009ebe5758094b7e1b0d0b4d551390931113009e5758094b4483210d4d52, 0x205b042ba30a1c4b0400c4be49bfc0c1c2577e3d9e8183258dc304584b5109134e050e55379093110400c4ce578d81044bcfc6c59e5809a30fbfc0c1c2c30d84, 0x163402000201071415050100013f024e0200011502061b0100030207180403000107158403003f1901231802031507270d85a6043c5283510b0100c4be7e5749, 0x30123028201001a18]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 946323 102176 autsM_0 autsA_1 autsB_10 specs_10 [] 8 8 255 63 147 32 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 102176 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_1 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 1048288) = true := by decide
private def ptags_11 : List Nat := [0x5e4d50005a4d5000564d50005e2d50, 0x5a8d5000568d50005e6d50005a6d50, 0x5e4f50005a4f50005e2f50005e8d50, 0x5e9350005eb250005e8f50005a8f50, 0x564e58005e2e58005a2e5800562e58, 0x568e58005e6e58005a6e58005a4e58, 0x5e3058005a3058005e8e58005a8e58, 0x5e9058005a9058005e5058005a5058, 0x5eb258005ab258005eb158005ab158, 0x562f60005ab458005e9358005a9358, 0x5e4f60005a4f60005e2f60005a2f60, 0x5a8f6000568f60005e6f60005a6f60, 0x5e3060005a306000563060005e8f60, 0x5ab160005e9060005a9060005e7060, 0x5a9360005eb260005ab260005eb160, 0x5a2e68005eb460005ab460005e9360, 0x5eb268005ab268005eb168005ab168, 0x5eb468005ab468005e9368005a9368, 0x5eb170005ab170005e4f70005a4f70, 0x5ab470005a9370005eb270005ab270, 0x5ab278005eb178005ab178005eb470, 0x5ab478005e9378005a9378005eb278, 0x5eb280005ab280005ab180005eb478, 0x39082005eb480005ab480005e9380, 0x61082000590820005108200041082, 0x3a1020006e0820005c88200053882, 0x6a102000621020005a10200052102, 0x532020003b2020006e1020005c902, 0x6e2020006b202000632020005b202, 0x4190a000543820004c3820006e302, 0x6990a0006190a0005990a0005190a, 0x4298a0003a98a0006e10a0005c90a, 0x6a98a0006298a0005a98a0005298a, 0x5ca8a00053a8a0006e18a0005c98a, 0x541920005438a0004c38a0006e28a, 0x542120004ba120006e1920005c992, 0x543920004c3920006e2120005ca12, 0x6e29a0005ca9a0005429a0004c29a, 0x4c3a2000543220005439a0004c39a, 0x4c3aa0006e32a00053b2a000543a2, 0xff4000543b20004c3b2000543aa, 0x102c000010240000101c00001004, 0x110c000011040000105400001044, 0x112c000011240000111c00001114, 0x114c000011440000113c00001134, 0x121c00001214000011640000115c, 0x1244000012340000122c00001224]
private def c_11_0 : List Nat := [0x6d000d08966d006962184700416d8d0543004341479a4100393b3f003b3f943b00670f8a00b77677106700abad67ae240024222722008a8b2627002327218b21, 0x4670400bd2224acb0b18abe6a6703433d47086d898b0e96030038bebe003a3e94be0022248a677b647e033f6a433d47086d898b0e96bd00670c8b00030b6d, 0x369e36002364686f38336a72144823009c9d4f4800999a460d0022248abdbe6a670383860b04430d47303c968d46030004670b090d960d000442430042489a42, 0x189a841101232b00a46018000322248abdbe6a83860b040d018023116029a1a05614002224670b040d018a2bbe786a2314114b60722933368c900918650b0030, 0x2224310e470e002224290b8b840b0022242b048429a1a056290022248abe6a290a186811290041be2b96a14552978d2d2b008022248abe6a5630a0954729450e, 0x940e00ab38396e0e00525458a10b0021030a0022248abdbe6a03140b898b0a7c040d018023114ba5a66072a833a9aaa1a057030022248b0ea12a0a1868110a00, 0x5a5b5ea32900233b923a3e94230038399223007a82a460143821646685052100262589210014a414001160653828087f6b40140081792f1100ab0e3b6e3a3e, 0xa133000383417a3fbe7e0e8a82212829712b233348210063714d233300514e9d2b00299f1c5c5fa32900a4a5a660a7287f28007a2113234b71299f1c5c5fa321, 0x6905196b0800670f66850606002f590e8abe0b21116209981408286b2948714d0800231414001312232300410e433f8ebe3600038341827a0e21593321008b53, 0x1400040d0142670f634609852565623e6b12484d686f190f0063713219008a2122266685061098056b1970201f9f05000e8a36be0b2122592f08266685061098, 0x555359a10500444204000b210e3fbe360833051114acafb31904090d0165231b6f01001c1b9f1b0098b419000b0ebe36083305118a21226b0f98142848294d71, 0x182367d911709004c2b0900220182417b213c2d05882608002201823663627907050003210b8236638a24417b563088266279070300220b017a410498050100, 0x2412130b0e0022018236887d2e0d000c4ab7087677100c004a0c080c00b60b080022018236638a03087d0926736c0b8105370770504f91030074ab0b000922, 0x130d0226b7b96187bb0c002cbc93943d1300a122018236638aab6e6b2c781548128726887d2e1000a122018236638aabadaf0441b1b2b5080c0d2617879c0e0c, 0x18236638aabadaf04410c10b1b22a0db51826080e81178f073d6207000c22018236638aab6e6b2a0d1618260e818f073d62100022018236638aaba10c6e102c, 0x8236638a736c0b024812a46027341ea3a25d080022018204410307983663491527ba8008b9020200b7b8080022018236638aabadaf0757882605316eb1070022, 0x8090b3d02056b262d8801000302481227080922018236638aab3d051a0c751d1f9b020027a460080935341ea20c0022018236638aabad03af6eb10b00032201, 0x1ae010006042506000804017e040003be08000507020a0606000336070004017c0500033f04000a03630300028a030001240200220182413604638aab030798, 0x6010203110100070a82020005040a01020f01000102ac010004]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 480904 1048288 autsM_0 autsA_0 autsB_11 specs_11 [] 8 8 255 63 115 31 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1048288 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_0 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 2090144) = true := by decide
private def ptags_12 : List Nat := [0x5e4c50005e2c50005e6b50005e4b50, 0x5ed450005e9350005ed150005e6c50, 0x5e6e58005e4e58005e4d58005ed550, 0x5ed160005ed558005ed458005ed158, 0x5e4f68005e2f68005ed460005eb260, 0x5e7068005e5068005e3068005e6f68, 0x5ed468005e9368005eb268005ed168, 0x5e3070005e6f70005e4f70005e2f70, 0x5eb270005ed170005e7070005e5070, 0x5eb278005ed178005ed470005e9370, 0x5ed180005ed578005ed478005e9378, 0x5ed580005ed480005e9380005eb280, 0x6b28200064202000641820006a182, 0x6b28a00064c020005d38200054382, 0x543920006a19200064c0a0005d38a, 0x5cb9a0005439a00064c120005cb92, 0x64c220005cba2000543a200064c1a, 0x64c2a0005d3aa0005cbaa000543aa, 0x64c320005d3b20005cbb2000543b2, 0x177c0000176c00001764]
private def c_12_0 : List Nat := [0xb17b09638001682430e1e040379a3c034703410b743800988240386834606742c089660400847084804a9a20800243086c1800d1c3dc8d, 0x367208500e1a0d0c3c14f741003176187870a202116af418300c5d84080043e100081278200011c8e62d4328442400402e44252218725023, 0x41821c102bf0c58c4c94b40800f043000438083345c240985974908007173130200020da04701868f9c0843a1408007642000532fc380, 0x89439f10a21463a1001e102660e703460b7420022703460b742401e42e068c16e8400047e407002520486100023c76445521002b4eaa382, 0x816004001419a0a0030302102000405482001814804000820400281065030006042850015f86265424650140022b20200080c1800210200, 0x4043450200203024c080]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 946323 2090144 autsM_0 autsA_1 autsB_12 specs_12 [] 7 7 127 63 47 13 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 2090144 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_1 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 2081952) = true := by decide
private def ptags_13 : List Nat := [0x5e4910005e2910005e2810005e2710, 0x5e4618005e2618005e9310005eb210, 0x5ed118005e4918005e2918005e2818, 0x5e2720005e4520005e2520005e9318, 0x5e9320005ed120005e2920005e4720, 0x5e4730005e2730005e9328005e2628, 0x5e9338005ed138005e9330005eb230, 0x5ed548005e9348005eb248005ed148, 0xb988201089462010b90620108906201, 0xad222010ace22010a4a220109ca2201, 0xb4e44010a4a230109ca23010b48e301, 0xa4a250109ca25010ba4e5010b524401, 0xad226010ace26010a4a260109ca2601, 0x9ca29010a4a270109ca27010ba50701, 0xb4e49010ad229010ace29010a4a2901, 0x240000000c000000040b524901, 0x13c000001240000011400000034, 0x33400000174000001640000014c, 0x894000007740000056c00000564, 0xbb4000009940000089c]
private def c_13_0 : List Nat := [0x102a54c182004ea03040084f1d242910308953060600e9e142d52b1a2801d78f4f9d007503a767ce807c79c393e7803a767df007d210a1, 0x14cb3686828062c8d0500052020ac591a04001814211fc005064ca45326896a6c6241061485000614b0410022481c100061274f0209a81, 0x405b04000c0a12004003040488200101ae06010820238204003d7b02c1000202b169404000a12608001420d204048e1c48b182c72a5d701, 0x10083380400202dc080]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 480904 2081952 autsM_0 autsA_0 autsB_13 specs_13 [] 7 7 127 63 27 21 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 2081952 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_0 hmB_13 chk_13

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_13 G hModel
