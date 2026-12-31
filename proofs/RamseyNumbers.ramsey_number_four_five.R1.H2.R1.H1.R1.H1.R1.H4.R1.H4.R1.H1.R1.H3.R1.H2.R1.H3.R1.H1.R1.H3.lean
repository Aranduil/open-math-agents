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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 946323) = true := by decide
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 480904) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 636576) = true := by decide
private def ptags_0 : List Nat := [0x3dc7101000f18b0003e0630007604b, 0x564710005e2710005207100051e710, 0x568710005a671000526710005e4710, 0x5d4810004d4810005ea710005a8710, 0x5e2810004da810005d8810005d6810, 0x5a681000526810005e481000564810, 0x51e910005ea810005a881000568810, 0x526910005e491000564910005e2910, 0x5ea910005a891000568910005a6910, 0x4dab1000526a10004d8a10004d6a10, 0x4e0c10004dec1000526b10004dcb10, 0x51ee1000526d10004ded1000526c10, 0x526f1000526e1000520e10004e0e10, 0x456618005a9310005eb21000527010, 0x49e6180045e6180045c6180045a618, 0x5e2618005a261800460618004de618, 0x5a661800526618005e461800564618, 0x4d4818005ea618005a861800568618, 0x4da81800498818004d681800496818, 0x5e2818005a2818004e08180049c818, 0x568818005a6818005e481800564818, 0x45c91800458918005ea818005a8818, 0x5e2918005a2918004609180045e918, 0x5a691800526918005e491800564918, 0x456a18005ea918005a891800568918, 0x526a1800564a1800458a1800556a18, 0x526b1800564b180045cb1800568a18, 0x564c1800460c180045ec1800568b18, 0x460d18004ded1800568c1800526c18, 0x45ee1800568d1800526d1800564d18, 0x526e1800564e1800460e180051ee18, 0x56501800568f1800526f1800564f18, 0x5a9318005eb2180056901800527018, 0x5a25200055e5200041a520003da520, 0x526520005e452000564520005e2520, 0x5ea520005a852000568520005a6520, 0x45e7200045c7200045872000456720, 0x564720005e2720005a272000460720, 0x568720005a672000526720005e4720, 0x45e9200045a92000456920005a8720, 0x564920005e2920005a292000460920, 0x568920005a692000526920005e4920, 0x5a6a20005a2a20005ea920005a8920, 0x45ed20005a2c2000460c20005a2b20, 0x460e200059ee200045ee20005a2d20, 0x5a3020005a2f20005a8e20005a2e20, 0x5a26280055e628005a9320005eb220, 0x526628005e462800564628005e2628, 0x5ea628005a862800568628005a6628, 0x59a828005968280049682800594828, 0x5e2828005a2828004a08280059c828, 0x5a8828005a682800526828005e4828, 0x49cb2800564a2800558a28005ea828, 0x4a0c280055ec280049ec2800564b28, 0x4a0e280049ee2800564d2800564c28, 0x5eb2280056502800564f2800564e28, 0x45c7300045873000456730005a9328, 0x5e2730005a2730004607300045e730, 0x5a673000526730005e473000564730, 0x5a6a30005a2a30005ea73000568730, 0x5a2d300045ed30005a2c30005a2b30, 0x5a3030005a2f30005a2e300045ee30, 0x5e2a38005d6a38005a9330005eb230, 0x460c380045ec38005e2b38005eaa38, 0x5e2e3800460e38005e2d38005e2c38, 0x5a9338005eb238005e3038005e2f38, 0x5a6a40005e4a40005e2a40005a2a40, 0x5e2b40005a2b40004dab40005eaa40, 0x5e4c40005a2c40005a6b40005e4b40, 0x5a2e40005ead40005a2d40005a6c40, 0x5e2f40005a6e40005e4e40005e2e40, 0x5e3040005a3040005a6f40005e4f40, 0x5a9340005eb240005a7040005e5040, 0x45ec48005e2b48004dab48005e2a48, 0x5ead48005e4d48005e2d48005e2c48, 0x5e3048005e2f48005e2e4800460e48, 0x5e2b50005a2b50005a9348005eb248, 0x5a6b5000526b50005e4b5000564b50, 0x5a2c50005eab50005a8b5000568b50, 0x526c50005e4c5000564c50005e2c50, 0x5eac50005a8c5000568c50005a6c50, 0x5e2d58005a2d58005a9350005eb250, 0x5a6d5800526d58005e4d5800564d58, 0x5a2e58005ead58005a8d5800568d58, 0x526e58005e4e5800564e58005e2e58, 0x5eae58005a8e5800568e58005a6e58, 0x5e2f60005a2f60005a9358005eb258, 0x5a6f6000526f60005e4f6000564f60, 0x5a3060005eaf60005a8f6000568f60, 0x527060005e506000565060005e3060, 0x5eb060005a906000569060005a7060, 0x5e2f68005a2f68005a9360005eb260, 0x5a6f6800526f68005e4f6800564f68, 0x5a3068005eaf68005a8f6800568f68, 0x527068005e506800565068005e3068, 0x5eb068005a906800569068005a7068, 0x5e2f70005a2f70005a9368005eb268, 0x5a6f7000526f70005e4f7000564f70, 0x5a3070005eaf70005a8f7000568f70, 0x5a7070005e507000565070005e3070, 0x5eb270005eb070005a907000569070, 0x5eb280005a9378005eb278005a9370, 0x99062010910620108906201005a9380, 0xb9062010b1062010a9062010a106201, 0xa946201099462010914620108946201, 0x9c46201094462010b9462010b146201, 0xbcc62010b4862010ac462010a446201, 0x89882010bd862010b5462010bd06201, 0xb1882010a9882010a18820109188201, 0xbd082010bcc82010b4882010b988201, 0x9c4a2010944a2010bd882010b548201, 0xbcca2010b48a2010ac4a2010a44a201, 0x944c2010bd8a2010b54a2010bd0a201, 0xb48c2010ac4c2010a44c20109c4c201, 0xbd8c2010b54c2010bd0c2010bccc201, 0xb4883010ace22010a4a220109ca2201, 0xbd883010b5483010bd083010bcc8301, 0xb1ca3010a9ca3010a1ca301091ca301, 0xbd0a3010bcca3010b48a3010b9ca301, 0x9c4e3010944e3010bd8a3010b54a301, 0xa48e30109c8e3010ac4e3010a44e301, 0xb54e3010bd0e3010bcce3010b48e301, 0xace23010a4a230109ca23010bd8e301, 0xb20c4010aa0c4010a20c4010920c401, 0xbd0c4010bccc4010b48c4010ba0c401, 0xa49040109c904010bd8c4010b54c401, 0xbd104010bcd04010acd04010b490401, 0x924e50108a4e5010bd904010b550401, 0xba4e5010b24e5010aa4e5010a24e501, 0x94525010bd8e5010bd0e5010acce501, 0xa4925010ac525010a45250109c52501, 0xb5525010bd125010bcd25010b492501, 0xace25010a4a250109ca25010bd92501, 0xa25060109a506010925060108a50601, 0x94506010ba506010b2506010aa50601, 0x9c906010ac506010a45060109c50601, 0xb5506010acd06010b4906010a490601, 0xac526010a452601094526010bd90601, 0xbd126010bcd26010b49260109c92601, 0xa4a260109ca26010bd926010b552601, 0x9a507010925070108a507010ace2601, 0xba507010b2507010aa507010a250701, 0xb4907010a49070109c907010ac50701, 0xb5507010bd107010bcd07010acd0701, 0xacd27010b4927010a4927010ac52701, 0xbd927010b5527010bd127010bcd2701, 0x94528010ace27010a4a270109ca2701, 0xa4928010ac528010a45280109c52801, 0xb5528010bd128010acd28010b492801, 0xace28010a4a280109ca28010bd92801, 0x6a883110ace29010a4a290109ca2901, 0x7a8a31106a8a3110828831107a88311, 0x83d43110b3943110b35431107354311, 0xb4163110b3d63110b3163110b414311, 0x728c4110b41e3110b3983110b358311, 0x82cc411062cc4110828c41107a8c411, 0x93d4611083d461108b165110730c411, 0xbc14419083d44190bb9441907354419, 0xbb98419073584190bc164190bb16419, 0x82ce51907a8e5190728e5190bc1e419, 0xbc145190bb945190bb5451907354519, 0x73585190bc165190bbd65190bb16519, 0xbc1e5190bb9a5190bb985190bb58519, 0xb3167190b414719083d471907354719, 0xb41e719073587190b416719083d6719, 0x62d06210829062107a9062107290621, 0x731062106b10621082d062107ad0621, 0x83d46210bb9462107354621083d0621, 0xbc166210bb166210bc146210bbd4621, 0xa3d48210bc1e6210bb9a6210bb98621, 0x829272907a92729072927290a414821, 0x9b94929073549290735872906b12729, 0xa3d483107ad283106a9283109bd4929, 0x729283906a92839083d49310a414831, 0x7ad2839062d28390829283907a92839, 0xb4149390b394939073549390ac16839, 0xb3989390b3589390b4169390b316939, 0x3a1820ab589410abd69410b41e939, 0x5a182000521820004a18200042182, 0x53982000439820006a18200062182, 0x64182000541820004c1820005b982, 0x659820006d1820006c9820005c982, 0x64202000542020004c2020006e182, 0x65a020006d2020006ca020005ca02, 0x4b282000432820003b2820006e202, 0x6b282000632820005b28200053282, 0x5ba8200053a820004ba8200043a82, 0x5ca8200064282000542820004c282, 0x6e28200065a820006d2820006ca82, 0x5cb0200064302000543020004c302, 0x6e30200065b020006d3020006cb02, 0x4390a0005cb82000543820004c382, 0x4c10a0005b90a0005390a0004b90a, 0x6c90a0005c90a0006410a0005410a, 0x3b28a0006e10a0006590a0006d10a, 0x5b28a0005328a0004b28a0004328a, 0x4ba8a00043a8a0006b28a0006328a, 0x5428a0004c28a0005ba8a00053a8a, 0x6d28a0006ca8a0005ca8a0006428a, 0x5430a0004c30a0006e28a00065a8a, 0x6d30a0006cb0a0005cb0a0006430a, 0x5438a0004c38a0006e30a00065b0a, 0x4a192000421920003a1920005cb8a, 0x6a192000621920005a19200052192, 0x5b992000539920004b99200043992, 0x5c99200064192000541920004c192, 0x6e192000659920006d1920006c992, 0x5ca1200064212000542120004c212, 0x6e21200065a120006d2120006ca12, 0x43a1a0005cb92000543920004c392, 0x5421a0005ba1a00053a1a0004ba1a, 0x6d21a0006ca1a0005ca1a0006421a, 0x5439a0004c39a0006e21a00065a1a, 0x53b2a00043b2a0005cba20005cb9a, 0x6432a0005432a0004c32a0005bb2a, 0x65b2a0006d32a0006cb2a0005cb2a, 0x5cbaa000543aa0004c3aa0006e32a, 0x240000000c000000040005cbb2, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xc4000000b40000009c00000094, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x334000001d4000001cc000001c4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x61c00000604000005fc000005ec, 0x79400000784000007740000062c, 0x7f4000007e4000007cc000007ac, 0x894000008340000082c0000080c, 0x8dc000008bc000008ac0000089c, 0x9940000091400000904000008f4, 0x9cc000009b4000009ac000009a4, 0xa1c000009fc000009f4000009e4, 0xab400000a5400000a4400000a2c, 0xadc00000acc00000ac400000abc, 0xbb400000b0400000af400000aec, 0xcdc00000cd400000bcc00000bc4, 0xd0c00000cfc00000cec00000ce4, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe2400000e0c00000df400000dec, 0xe6400000e5c00000e4c00000e3c, 0xf1c00000f0c00000efc00000ef4, 0xf8400000f6400000f4c00000f34, 0xffc00000ff400000fa400000f9c, 0x10240000101c0000101400001004, 0x104c00001044000010340000102c, 0x1084000010740000105c00001054, 0x1124000011140000110c00001104, 0x11540000113c000011340000112c, 0x1194000011840000116c00001164, 0x1344000013340000132c00001324, 0x13640000135c000013540000134c, 0x13940000138c000013740000136c, 0x13c4000013bc000013b4000013a4, 0x13ec000013e4000013dc000013d4, 0x1464000014540000143c000013fc, 0x156c00001564000015540000154c, 0x159c000015940000158c0000157c, 0x15c4000015bc000015b4000015ac, 0x1684000016740000165c000015d4, 0x177c000017740000176c00001764, 0x179c000017940000178c00001784, 0x17c4000017b4000017ac000017a4]
private def c_0_0 : List Nat := [0x73400003ba47120001f81d6f0e2000007342de0000e817a39c5e20703a001b30140280000399a028001c4389758074038971128100380003a01dcd3783406d420007000eb1e00070288e00380079ee21bc01d0b828cd001d, 0x80ec50dbb20a0ed0000076ccd9db43ad770eb9dcbba75eda5de3b077aec5d9bb476aed9dbc3186469844bb30006d4d00408640000481f4088e06643100001cd41a800001ce6bcf00001ce33c000001ce3bac0008bd180fa, 0x1a23e9dd1c601808d233bd00075d0105d7740004b0a2490edc0022f460301c9800720e4dc8b9000007c5285e340ed80036e6dedc1da80000ee29c6b8c6da001b4b6b6dadac000076ccd9db43ad770ecdd73af772179b4bb0, 0x6daed5b8bb617281045b9442484c70b90726e91d200000ee90e399e082e9000366768d9db436b76adc5db3b703ce91d200000e8e1023a474aef619ba400084068a194a8104279d386600003a3840816ccf9d30827bcfaa31, 0x722ed8003b46cc25db78890bc811b8000766d99b3b686d4db1b736f6e0dc5db3bd86625e194348630d4440963b08f027b6f0007d8ea03f86a000da9f102d0d000204470332198001d02f5023bd000ed1b30976ceda1b4b6b, 0x6e0db5c73b6146eddca20447022c700cd3f26f90a3ba3db0c41b00817e39d171cc0b600c679243ba7e11d8411387d4018004709591d050016420d61c948c79c1180339400c0023849016cec1e919e1412b431000e39c7b92, 0x1c41bb30ba73db336f7146f9c638d71ce3dc8b92728e54701d934c25c7401f0130d21ab9612c288f6a3c4228b923841366865b809c3f06c8de8c33640000509c4747e00b9f80008ec680543acdc000007768d984bba4, 0x766eb82f0526d286c20392000d99b3b6876adadc905e08086c29392000764d30971d0058f8b9200000d1d3b46ccd9db443206c6c8d238f1d086db536f6d8141b73910008107039476cdb5b54336d8db9c78000bc07cd023a, 0x12e3a00fb8a86ae31c6b8e1448451703f35c0dcde8c311c7d1b78006e2e48f6ba46cc1782120443625c284324ac95c049243f28f04b3af00001db33ad770ecdd73af772178213b0436ec4283b274800003b666ceda1c93ad, 0x6e80d8e39be082308cf1f411c678000071f26c8e38366e800003b743640d8e39be17cdbc001a036a108d9000006ed1b343206c6c8cf1a4722db5db3946de228d200000edc4d219e39ed98703923da2f8e3ba475e764d336f, 0x7180000a81e46ce000008308a771bf00000e330f88e86cc3b8621d7404175b780038e8a00f366000e01bf1a400001cd099a12e225021d90bc678003666ceed1b4003348da5b5bb56e2dc9b999e00600003b6f42484dc99b2, 0x3488ea19b8c6dedf9b780000ed98da81f06c6a9bf05d4b6df80000739e6a8d099a0828bd180fa6fc8b8fb021110709bf0006fc309bf00000e684cf4336de3a1b30ee1f28bd180fa77430907b7e354079c025b4444c865a11, 0x3b87586889c46c758000460c48b1c6000110258512036fc000039a1334dbd0aa32786679e323a78ef25e53cb798f35e74341d02f50236f00001cd099a6f2de9bdb7c704dbdbeb7f702dbc00007704684cd3796f4dedbe19e, 0x334680d3089724000039aa39e71dc68413688c01b845352e4400007354e35c680000e71c20a2f4603e9c680000e8e8019a1334de5bd37b6f8dbdbebbd6fc86cda9f606c2f0739aa39e80cec05d106e30d49d206e6e4e108e, 0x45e8c1c01ec1f410d1121c35232c0d3af198ec129a10046870000c41988b5298237600001ba1138008dc9a0f75e00003b74460e91c01aa39e1141b9a97000011d03670068077052470e000000738e0780aa19748000039a1, 0x35471c2e8c442075800007342669bcb7a6f6df1be83672420cf1008492928061c61d63b518a4900001cd099a6f2de9bdb7c6fae341b3921067880424a0187187d0ed462e00000073ac8e8019a17220781b39236a6c8dd083, 0x10905258a201626d0e1b7474000448a34228700000735473ce384506e718eb00000e6c0cd00000e00dbcb7a334685b7b7b6f8758cf089146925beb911102890880300001c01b6f3426691d1d6438221bf0a270092508a2e, 0x3b4078e8056114808ee80808ee910ca310a810cf723b1381580000710867ce9847748864faa310a81587d0ec38c8600685f47e8ed221070ac000448a540825c4c9df132000038033d47ac421b0110694ec0963be7580f036, 0x1cd80033d47ac4223a3a067ceb01e06ce484c9b50ac9047cba44328c5b78430107181b81936e95cf721814c32c11a443e08dc7605600001c420033ca079d221946210ce300d0328edb780045e8c021a41000210ec003, 0x7166840188438c6bccf85c12cedcf28ea342000039c703c864e301943017d18b6f04602123a2d4883b0e300012c2891ba4709e020f2b9e00001db339b00001dcf38d00001dcdb8000001dc523a00001cd83690acd9db4056, 0x1cde9a300000ccd0566f08e9c5b8974aeb1cd81e73c8641b231460f000c9ee430684d199f3746d02785b12e28d2aa370a03b0f31a1000de01b823346670d622d11817060a134222fcd180000e8c0e38366cc6c02b38a, 0x4168082e0ee4703b8003890acde1d299a474e2c01bac748e6d1881e06c865cf1a11f410d169b43e07d42d9d01727502805c4706bcd801904694cd080037068dc988e4286c0000ea3aa794f18bf016420e023b180068d19af, 0x6f0e71c4ba573ae351d38b0066847cba345e8c07d0451dc258df04f434289cfba2740e84d08003ca7a0041af37a6b81b8c23466f80000737c6f40000739e6bc000f96f07c8f804f3a62905c9d40a03b8450c24263b800378, 0x474e2c018f97468bd180fa38c6f8da1f01dc13c239d412e79cf49d92103b4068c440a68dc98c40008e9c5b7812c2890d04f3ca6f8239e912e024d01be000669c0378738e25d2b9d71a8e9c5b9f744e81d09c6000158cd380, 0x468b4609da17e7790885c1dc000039bc360000cf9d06f03e8fa8b93a81402e2381d4754f29e417e228069c142830077000462e25bc3a54607b47d22d3ea888da05b172750d80500b806811a531da000d0b890acde1d299a, 0x47081068a02010754459f93a013c62000712159bc3a53348e9c5803342311d63a47368c40f036432e78768ee09e16cf82371f4110763c03c6064041ee430910100a633829800219462eb1c4b7874a67c773c006e064d8218, 0x3e0d8de8be3aa84c048c24087d06888e3fa238000566f016dc4ba509e6691d38b12e28d1c2041da6f4688903fa2400000303c950918d13f2808458083aa3b4000a6712159bc3a53348e9c5803758e900f0364326d44b8a3, 0x40822d092137262380019a0ac8e9c5b6d11ce6dc839417c6f50581e11c0005319a0ac8e9c5803188238e819f1200d8da89714681045a124267687088e0006bcde83778068c61090000310533890acde1d280309e240da9f1, 0x6682b23a716db44739b720719ca3a317c6f50581e03c000cd056474e2c4709614ce25bc3a50062891b84f3ca3110dbb70a025c049a011c0005319a14607cda8c4000298cd056474e2c473a345e8c0e30fa3ec7c84b8a3, 0x11225d021a000007c0f00336a224529a61dc740cd3da0a013c1fa25338000f51eb108668000971122204b2071dc000740bd080764768001883b46200000ede87680000ede46200000ef6453000704e11c308e00001de8056, 0x7a27fd193bb77eef1df19c00001ddc1be00000dc388e03ce385336d348df1bd8c47b43b4ce1a03790cd0d9b58687d8048501982204b1de47813cce000342ef45e0e7378760de0007180fcf59bc000ef5170bc1ce80cd0800, 0x3b411cee9d3114264002582468fd1f1fc3f62684d0003aa4912c0150a86a8f180000e6a8d50004ac95c921d50002f0739d839e0000a0033346700f0c46f6df1beb7e3a0264fb1b537807ce3800706e14e30000ac078ce1be, 0x6fc3b61a8a3340264000400b81410d9e6000051b3b686d4db0e3b6e78af21e39e400001de19c7000050ce01e006e1cf599a188dedbe37d348df8e819f132750e31c777a3a05e93103e73cf81d53c62680c1af38005467a19, 0x3da0000a23a716db5db3946f0d9db41ff1d0e3d1c1bd3f60da191ff000050f321b3f70ca1a89676e2891b80909e794ff80002825ddba04116334e81f909e7ec00014132de0ce01e14607e1901f000050ce01e132790f33b3, 0x6078ce099474de1c5b676dada1db39472a07cff9ed4368161943406c754deb8f012e59110030007e51e0964440000a09776e8106688b3f2755028000288e9c5b6d76ce51bc3676d03a1c7a044706f45f8cd06c7b61908b, 0x4623e9e03ac00607d1425a04407c0000333ee21cd0f903eeb0dd03603e001c439a1f28c47d3c0088eb1c4bcf35000c1b3a535813c281fe03e8a12d0221320000a097146810d00bf6f00782da0d03e001092131c207800014, 0x3de29117b788663a80724247a029178004b08942785b6d27f928a37376140760cd3b28f40722f000051b3b6844a0000a097146681021bb17e888000073766ec003c038889c111ff000671140f9388000039c4338001cd0f9, 0x12c2891b851000e21cd0f94623e9e00447582641b81f3fe888dd22f43206c0c9fe43c860278206f069cf60cb084144df8bf3b23a80723b4880280f80000e69cd38007343e5188fa7800dcdd3ac3fe6d81102443005c0ca58, 0x40882428097444824000a70c074511000460f01138f90448a0ff80000e738ce8000c44c854a5b33a088548000288690184f110de0dd000710e25cd0f97588c47d3c003e2651422704407c000146fc145bc3a509e26400014, 0x42a6e854a5a006674ce2091f22a400014712265142313fe2581125a0064c5e799c06e825bc1a7340220211bf4062fd1120f41c30104800028e244ca280449680199c2628c4ffa1503e89427b69434890dda0a0322fc60253, 0x6c2a4003894146690480308420d1822a3507b0d4884350000039a9352001c4a0a06e068e29a80a608c302354683acd400000e714e280074a13d0500079e6741ba09000e244c8a97583e4ce2260062a40001403e259c4899, 0x3e0de0cd0bd3b210841a2a42c7b0d506002a21029a294a48d0d48220348611a8eb1d600001bcf33a0dc741a80803b4ec9bb17e7207383f3d26a0000e8006de0d3bbd17a178ec9a800007dc48a93687c104a0a3346a1c8b92, 0x283a00f8963d2760200886f02a4000141523a07589603ede05e88840e07c000141d6258549a81d007c200ed3b2db5c70a245480c5f81e03e0000a0a93503a00f9b44123ac200ed3b2db5c73b60b6e51150bf1d6000da209, 0x3707b80d10800002c10a340160011520d1f2108faa2d3a018c451dd1d6000d79aa03002c238634688b410847000764f837833e824659d51d69600a9af3540dc238833527d4e81e31722684d000412060679af3800d875800, 0x21007400014210060921c03ea4c811a5938228cdb9b8118420000143809691a8a301a6dce09b81187d400014016700841324b428cdb9f501a704dc08c21000103235118068dc1f5000050e025942e8d05190836e818460c0, 0x1523a1eabd37a811c003d17a43a0000077ae2a40001403a07cea0971467642020817e11c0019c44c00c2000002807c5499f412074200ed3a8db4f68a371c0740001f15267d049a81d0de00ebbd17a7c0ec89a3b011c1b0eb, 0x3ba18cd400006e8241b1c0350818069d846e32cd40001c2230f701a032950840633ba6a0000be1147bc8400041200d199e502a0350ca420443b4000401f2109d62313d47acff8431d60000a0037b0075c4b7874a11c2e056, 0x500f8f9084075d620908eda5129ea3d68c421bc01da3a8758a306c0dcdb89a1982fcd41da196268001fe0a26a0000374120d8e00423d47ac219d01f26a0ed09a182268000374120d8e01a80468600d0193e04210c8c1, 0x41207c2389a3a825c449d908e0000a01d41211db4a2500607c758a3134e69152163e06a0418523d874d209a9046068fe235138034f409a0007a8f5a413500000ea0908eda5128f9084eb1189ea3d610de009a43e8780c89a, 0x36e0000a04741200c0e81f12c268ec0f9110079d60bf06c810d30ea0847947580002882401bd803ae240f84712c7604401e6f0e94480361342fcd305c0ac2a4743d57a6f5023800028899cd22a144268003ac12024000014, 0x1d611c0181f36e760dc1d434c25c5fa12426834603c0046035231b70003e5d61b7712de1d2a3141200c28042470740ed0ea4663b40abc034642060214370001048361f200c0f0bf408698750424663b4e801534642070a14, 0x41e750459b70000507581d1dae68f82090068591504703eda4d02253a86a0418523d8904d482303494cd400002811d0481d03e3e5d623136eda4d02256e87a8f58437803b47543343e8780c8ed0000510481d1f2eb01b231, 0x6e6accf8961447a12385d1da001d61bd17c3ac0019c13400c4d00002867cd288808e0000e81f41200c238eb1dae69151a836e68dc9a144246c07002141c084003896f0e95cd1f23e082401a2a06e08c0d1b04a6e4c2820c, 0x4506acf28630107a00e80002807c1084734a0780e99f1343ac4b0971d4795ba19d35090cd90a21d40002025a1f2089141b20000500f82133e258239a503c0744d0eb12e3a8f29b201c7a1ba05d1da710d400002800de799d, 0x79e6741bb786dae380f896144145172030421086088d3e618c001a34286c07020e41e0802100011e384682143dc30c6122e45a4c4108003ec67c1f81f0000500f81d04267cd284712c079bc09a1f23ac5f8ea3b28102e042, 0x6f8691c10f914e180f61d110629c0000333af3d2da4d0ba05cd524e0443e4000633426d50d80379e6741b9f636c67c0f8bc378e305f81b1847b0220604563a80000333a17441a36018038f38c2000708dc88a17e0000a003, 0x3567a4071e846c1747500002806c2809609e1451ba224b60887ca4048c030750000286d50d80379e6741b8633423a84437e12c760530a707ef68e404f8663e4e59c217c18c0001b01c9007c800028258441d86fc6686237b, 0x19a05d2b8f90000500199c79e6741b8961d4de04437e3b080c7cbac3842f8750006f08546643300669cce19d036039dd23617c0882ea3144e83cf60c00c08387c8000282580199c712f3cce8376cee95b40506d23ac0d8ea, 0x1c91924020456914760ea00086c0d80334ee30611ec088181158c20006d50d80379e6741b863712670751b633e3e5bc0eb74a13c0d9fd21029105a540b618c0000379e6741b9b6338da5129a772206c843ba01d0cd02258, 0x44a66c10b7171ced5b582100005001bcf33a0dcdb09614480d1b82108433c469f70420000a21b006f3cce83736a18cd11bb37e220fb1b633e2f1b4a2572206c610ea46c0882e8a44587b0fe8fa19614d0e85d000675e780c, 0xeb0d504111a0000199c71208498bcf33a0dd12ba56d2dacdd8eb76a174529b53e206c2810846c8650a20b018038749d919a8ec0ba52040804709a542016c31800336dc42e80002800d0d85d12e68102378376db46688b, 0xde0f58473ac3a80001403a18c2b2154b296854bd51847a8f585f1d00000a0e87a8f4c610000280849880379e6741b99c0c6de0d399e0bc6d4f888d0362911b2193b2030208cc3ce7b10a8846fc67c318000360391b0a4, 0x6f02342383636a6984b8ee1067b0e985f1546a5140373806840400c4008185f0e14202a8001e83ae0345f20641a384d080002828cdac3406c8591988d012170ec99b0000500e8637b03a0519b58680d9198ea012170ec8f9, 0x1543a0519b58687c41b2164660247cba50b866cea0aa0000504b37e0a2de02804f3d266c000ea11a3e40001403a18dec05642a100548e87aa309bc08d1120d8da8e80000500e8637b03e4cd85642a1012ca5a152f54990c2, 0x280745521b0c6e2512ba50a0da5b5bb51200d8da9a612e3a1db88b4008490981e010769b88b93a6301c98411160010da313de30068bc0458808110c00000750d88b3f6dc44580012067cd289a03c3ac4800002807431b89, 0x76a3082eb720acdcc51375486dd9bb8c019a140689a61160000f0cd33648c521080480890a20f1c2344000144367c4518c000001c550aa000734e73d64b2968100aa0000500e86315422dbc1a036b0d01b2161d423445800, 0x6f0829d289015216c602511542a80005019a69855000028158550a9184f545480000e2a8550007b09652d1cd39c080550006f08200f05b41a2400001403a18dc488b33a671049ab15467cd284712c079bc09044ae95b5bd5, 0xc07b061000036864522363b23a429233184000202594b42341b3cf33a0802000002822c0e86336a2a9b49a01123b9128a334c6690aa594b420c991ec1086a4101c50887c065a0d080e441121017c8a05500011607431b89, 0x712da51299a080264603910360d9e799d338824da0c21982250fa581a21040b85219a7b10f20037e210298e9186748fea364182a02000033af3d2ba5602e34400036338674cd0401803081202245883c7d0c34568c508841, 0x24695d2b0170a60000a1f1198f3cce83749e961bf0173ec95c5e0cd37e14c0001d71218c458aa080de048225414e95b58a976a2642d8c03e0945cd0162463347599d0ba9508402404485108a0f1c21000001415422c0e863, 0x6f8dfdc08a714480d0e1e03a226c4d80042ae0853800028675e7b7803adf82f2594b40804c80002818c10931006de0d399e0bc6d4f88533b22904589611029d0185e000f3cce8373ec6d85e1bf17e22c001f133af3c66053, 0x1dce0a1a24c11a0004c99a08026846a4911a0000a378188dedbe19d132df44d09b132000cd04011a26c419ec3c4210061e11360000a3781101006237b6f8dfdc08a714480d0e09b108748f089d1360000a3781101006237b, 0x1f2924f59df0108e4f10150a895c0400000eea04d00008023524b911320000a378188dedbe08811a11cec20912cdf5bf89a1f2e05248a770e7acef9c60108e4f10150a895c46800028de06237b6f82640188d6fa6900eb7e, 0x4126d1bc04733af3c6237b6f82104c9ec02e1512c0990001190f2186fa39c5e0624062640000c01492c0a800028101bc0c46f6df1bfb8114e264cd38701071804000028101bc0c46f6df1bfb8114ee25d33a7134ea5d53ab, 0x3ec25c449a03b228c472594b4e1c2f8833d80540008d6f0100043cf33a824d399c08e6d0db39102a785250841327b0f0083082e49188ec1360384c1d93de3302a23f0100004d2350c41852389b0001542a2401340000a08d, 0xc49691aa421801542a1073fa7644c0cc1127e44cc341320000a0843d8669bc0c46f6df00437d03a178310611368a9168410c40000a378188dedbe0086fa39c5e2031360000a378188dedbe0086fa0742f1a411a67ce7a09, 0x6fa0742f0624b43004683602c85919a50082154d99f9130154000146f0311bdb7c010df40e85e3482344c99f39e824fb1f012e224d01d9146239c138749878c2923f11c0000a378188dedbe0086fa0742f08d334210f6083, 0x10df40e85e11a0543125a0187d8d00a30180000a00c02a210f60626f0311bdb7c010df47384613486006000028de06237b6f8021be81d11a2382a99d412030db1b91162e406000028054cd0843d820dc9378188dedbe008, 0x6fa0742f08d36870c7381640e8cc04855000050061a96f0311bdb7c010df40e85e11af3d04820368964738bc180054df9b511611811207148088000cc19a34423000028de06237b6f8021be9a0146054000146f0311bdb7c, 0xaa0000a00c3d6de06237b6f8021be81d0bc2342a8bc3ec7c04b815196765260520aa0000a0220187acd4b78188dedbe0086fa074d20550c408dc91b51368682921c3aae082a8004120dc1b1af0c40000a378188dedbe008, 0x6c058d79aa4669404180902e7652b0cc0aa0000a378188dedbe0086fa0742f1a4044f882a8c014ce08423db7c0f71efbdd7bc088000077c221000014044030d4b78188dedbe0086fa0742a8cc1126d61a0364ae958d7817, 0x1f48ac301ec106748231db3b823004000028de06237b6f8021be81d0bc9680a88d0aa22cfb0bc1ce6d46008404881c29853000090520840007cc221ec3a220c22000028de06237b6f8021be81d0bc9680a9b5180030f59a9, 0x152f682a8000110c8298000800541104408c000043ae08800003bad0440000636902a00004225018000468220aa0210499f0100000a00c3d66a5bc0c46f6df00437d03a17846a5a180054fb1b50882f04d8620aa6fc29a2c, 0x204608c000231e108d41267cda03f1180000a1c7118f09e21e4474e2c0eb6d1810d1db0a37288144680000ef0446000018021b4b6a6d8db9191e41160000a0a30c40002b05e0c0180000087a2180000080aa178000a6, 0x79e6741b9c83962f84d8000281001f8364126d04b01d0b6145bf0c045c6e8ea8900b8090669d9148240000083cc2680004635ef3c1b05338e22c4608e4746c12ba560c4260671ed43684d02899000051c5898000021e208e, 0x35a10c2180001013c5380008c6bde78360a600cd30971120882209d000050448890001002a85e0a2750f80901ce7a44b80002825c480000101542a8000281542001d07e16d0d22e09e754519e436b0d04809b0aa000de9bb, 0x6dae381f85b09e868548000101404e8000100fc4c800028870448000282882180002822011800010ee40d00008c6bde78360a600c30062132268d31ac13a22453a3a3da67c4c1c91207a473a2e08608c0d00d46a034001ca, 0x412da42383f36813c2821a1441592d3d10424c4770880a00000a096110df8d2a034b688844000018021b48034b4790f30cc34c7640b0094662fc0000c6d42e4000401522a8cfb8e0a22a4000146da2a8000140108e9c5840, 0x7e0681f80001016c1f8000802744b8034122a45c80c6d807dda85d03e0002001d006085e799d4122949882003e96c2881f0000200f81f0000300a0086d22fd0484707e6d04584f0a08680e8a27a2158060000180200a0bf, 0x36cdb47703700002046850000118d7bcf0060d8298600c40340d09009e0340001476e13c0002237c1100d08b04610c4d08902a0680001511608c1f9f103a2f4df1de034264538434340540008b02a330ef09914e07d0d1be, 0x8c2645388b3aa1404619d0b626c920194b0064000464120680e8990aa7301b82126216d0d05103e96d271320b60002309914e71c459d511c6ec4d8cd0ac290ec85b0000202e05600005001bcf33a0dc108633e228c52b8e, 0xc60002e8980ba0001fa3a0ba0000c84611611d048030c02682e83f3bc3005e83f0001185e05c0b61740008b196170000461320642d819000118f801a06e16c000500a20741b8a603e16c1b800010f682d8000bc14428000, 0x440000443511c0002308b1347785e05c3e0234000460061800d0160a014c2f0000c4241020500002300e8030bc1406004302c024ea99b02c000018094860240001412c230000630ba11844089000051db0880001741f8aa, 0xa63003109040a02c0580008c0340e8c003e268cd9e904467c738620308b80580b000118018600bc2351d09803a140554340442202209a0bc0010b0d1466755ccb950a27e5cc397088000231d411c2640e9f004429c2208b, 0x300fcdd89d0002582e89012e0004706303213c4b00008c068461e909e158278000c6119c70630002340c99f11c0000c20911a0000681f0540d80001833a07c0008907e065ca00b0300002305e1c000c3023a37a2601b01d, 0x20e2f8d7024048000cebcf366864451236e07e0120000288e9c585103a300dea1403609067a5814866c0d8000288e9c581d45c26c4209b000078e90ba11e7ccee0c11c0850510004068dc2e23a13007410a4848641c2e000, 0x43005c478001a01500ba014460287d23d3e82700b8000280311d38b03a6cc20845146860fa0171747e806000246151108a3000100480534303e822a23246941100240480002020908e2a9c71bb33e6940e8211da4c40d884, 0x3a7c40602002e1852923420e48db800a014000f42470c205c00209356675e7823080240298aa71c10c4d85103a090680544020291e80e01823c0b8450180010499d79e078fa0ba11e7cc60a14084228421b135c2f90c8a8, 0x1180e8c00420302a89a0890d0292093560300004604406846015154e3821a030a214c0b01d0428b92405c0aa288f400a24833c0600c0008e84c04013280c0f05c08405c61a18018000cebcf080230ec023154e3821890, 0x3b08240f00b06e0004b8460a6148000200460901f82112e238510440002340c9a50480000c023046000108190c60fc1120933e7302184f13608c00063042300110000ba0741080002a18c2b02000025c4485d0c627406015, 0x146000478440d82700005b040224ed88f0001704e8e01120000a88e07e18c120520361700005506e0906785b0001102901912c0601b88e0a8154000464120684600e014150001e835c038070000ba1181f8190b60dc7399f, 0x2e5fc8bc000fc4c39736942e4003536a85cc548007c6d65b2b0c7fb08a11c247fd0020240514c615a59716a6d50be1756b02a0003e37caf9dabbe814e001f8bf37eafd9a40a6000ffa000a5000d89b199714800205306, 0x17e00053c0917c00053c06150001f18a714e001863fd844ffa11c00849012028a614e2a0c734b2f4d50bf3581525d5b20a7000f8d863fd84508e123fe80101202bf37ea299ac8a86c4d8c54bf77f02f1a4b5530e5d5a50a8, 0x29a1dda9b0a1b41c06ca891d0000068ce27a341742ce30cd8db10a40681f9338e10005709eae81a00005396519c000290cb12c0644680e19a000118460ba39c6580003030862000032824d58c2000fc5640c10002a05f408, 0x1d6000478c419a1100c88d03e1704e8e11d400006b2a182298ad02a0d8385980e83283a5ab34b622550ad8a469452da9b392e2581b20e100029cb20e90005685330b6603a0a9b061d0000530831c0cc0ca356696551a514b, 0x2884f5832ff26c4dd7f19a000c2d8915c26400053983318c449880014c3a8c70ec69652cbd354210001f896f306cbc7c8002b42918b0a58050105f8c11d43ac76ae81dc00076172296d50768006a6d54c08ec0004f49a30b, 0x3440004e85c1be684000c419a200d000006e1548f19e0005681b09c6143b9a310833466cce00011a0653319b0000340f82d334000668440e44200015a614c1851b103303b87c908262cfc99153688668ae2e81dc000ad16d, 0x14e3e07c00003232d491ac0001748010000029c801000001747f8ff00006465a903540000a86324e6a40005d12c3f8d400011c2dcd38000282dc5b8000461187b9a400100a020bf14c639a597a6a8d4d9b98234600212c27, 0x1015c2b8007fa690d39323506a4d50ff2006b148a8035a6b82ca9d57847c631af18c0000c0d135e0004e8c618c0001b91f23e0005391f23e000318590b2000040590b2000470b835c0000a0a71702e00002308c3e0d6800, 0x4fa444000632504400006302a4bc7f80018c3fcd78c6000088888ff000088880c60001181c0380000201c038000ff4991a93503182b86e3603fc802910ae0006591f5826c00008e0c610c8f8000101b8370000c615c2b800, 0x65e5d0b7b530ae001fe8a5340684cc0a360d0a0d14263463e4d21a72646a0d4857070319598591fe441741113604d0d71285fc6d01c00026e51a141b284c30567951294cc0da00064cbf09a1b20002582e90125000010097, 0x2ccc28ad329634ff452859804441979882a0d585318e0b20018819c652c69fe8a533c0e02cc02220cbcc41506ac298c719c000538ba3546aa5e8880001f2164a832f0ae5d0bd3550b20005318e696d58bd1880ae16400160, 0x2d2671f897836ab34a0c25344b917a9607da6d8dc4282b25698f170308d48dc80036ec64dc00064eca0ad1b7000fa5f59b600029cc61b500029cbc178000cd19994d3380008819c22000053be633800053be42200018819c, 0x596b5cab13b686c2cda93d654700001ba65ccedaa9562fab2d872e426e6fc001ba7dafb8ccbef7e0b949c9bd676d54be9be0006f0b8ae637a000a697a6a86f00014d676d54c11bb000fc4bc1b565e6e8001101d2ff5a396e, 0x2ac5d0c12cb62e70c9b9c4001095769c3000c64acb1e6165719a14d292d50e10002b2c2ce033419c571891c1000534a4b54380000dc9ba376d50883e836c700df1bf37a4e5659572acd0cdf000374d50df1bf3026f49cad0, 0x2810a2153048566e400156694d40ac18438ec48e200036a55da51c20006e4dd1c1384710a6b54302714e3156694d40ac18438ec48e080014e634e38006866d4c435638c0018b9c326eb2caa1566acd0cda9c5000cb99db55, 0xbcce29855b8cfe12c2626e5021442a856714003635de57e12c2626f0a215304856714000e937cd1e0116e668ccca69c1000ff5ffc0137c000dc9ba376d50df1c12b470997b432ac71165b2d1d86049d1bf2e8bbe12c26, 0x2bcc2ce293a610b70a042537e000ad30b38a6e9aa172660618ac0a66866d4e280029a52d9db552f0714001b93826e8dd9566946d597acb272cb59a35537eb44be97438a5189d1c65f24f5a230b2b06fc004255f0bd4cc1c6, 0x700de9b72ae541a51bf000d50c09c060cc45908a437a4e56b93b64cc2cb39bd0006e4df9b9000704dd1bb37ed0cdab4a6ac654df800372704dd1bb6a8559a52cb65a6d49c9bf292605a81942b071d9fb12316b98de30d, 0x1162f4660c00060002301b41200c3005e01622c5e8cc18006c0004632c67c239a50342305538e11013c480530180382b01b0fa200700df1bca300d800680b74a01c5000568a813a628b9cc41c1680500e08005c0b74c41c1]
private def c_0_1 : List Nat := [0x60cc85a80032a2bed8a1460370957eb3c0162ac0005d07e1180cbf11ce3d07b1d803c00c05afb4123bccf85e0c022d4f00b0000505a88b000050588600000505585e0004fc9eafd5fc4dc0d80008c0640d8c200617805860, 0x59c4f49f93b5d830801afb1980005eafe28c308004255fa2f4003f138e2c46733016a000dcb2e6866fdf8acb65a4e4e0b1138a620559c7162d405580014e5e45880013a08d888a46c86596593937f008df3f164cba0ac94f, 0x2a06fc0015a274c9d6694737e001fb34c2f200188ae727439c000cd03e0342208f032234dc86d65cd0cdfbf18046f85595732ac45a00a416ac98ac94f60cc846615164e0a80db3a05a1c5330ab0005780dae80360004eb30, 0x6a03b0e08001485d0c2b642f2000559565966e5f8bf27e9008df1792a4650dfb50622c9805b061485200db27016000118ab2acb2c9c9b9622c98521592b0c85a235029053d93b3b26f0957ead50165d1b200b000fc4db9bf, 0x84ab688da950209b018a6807c1e837a6e4f82b81880002829c570ae0000205386f0de000040a70f41e80000814e0f81f0005d0bf0b913a148c64e4000694cb56595a2746dca832f382cfd6e42584c5021542b38a000ca179, 0x380c499db5532c5d1b200b0001106689d03e08c4705506e0882900d032234230970402acab00b694d50dcacb1ce2909c86d38a6f593321676cd1aaad12b0704ba3506c8720b90032684f5af2fb64ed10a30ef0bc0a87b08b, 0x156558058316a8d288d9c7676d40c080b0001106695659639c5206d6a8d28e3b501d85c8bd9746c82b8e2b21236000668c413a170ac8d51062b8000e01061f46f286106002010b537c0c4001b9156559658e714802c18959, 0x670291f8bf27e80c4b716064cd90ac19630ad09743f60362ac0032b5924fc0d80019a07c0684411e064469b90da02ca69bb65ccee010312ac538c11be622c999c0a42b256190b061985219382a036d08168714cc02c001b9, 0x626f4e295e608caca91c8001008df0315d0c489d93d5d87140019630aba00d9bd00029018bf17e4fd0b7160684d90cb1855d0fd80d91b000c457395a2783085ec262830a18242a8563300014d65c558059b929c60988b55, 0x5b04e4e40005cac3c9d1c50002aca6b2e0166e5f8bf27e9008189be19846cca1587ecd3564b262a10961315a36f0a08d80029acb8ab00b14846d9c14b38acc1841482b2c9c8d8007e2fc9fa1c87ec548c2b0438a578e2800, 0x276728002fc5b04ece680019cd099816e6090ae151a284c72c9e0c23980017bad42f672c0014b392339a13082dc7280014b29ac49919962f8d90b99c55cab609c9c900052ca69942b0298e3b26624c8ccb17c6c85cce2ae5, 0x39000190af72b5096133048550ac8d8000166e4a6b2e2ac2ac8db346aa330a58a4390728e7ad8272b7c9d94564cb6ce61521560009e1ce17ab44a31455be73c0013c184738000cc148535aa94b394564e61cd2784e968adf, 0x2c0d1ccb8ab272b2d75956680550caacd2e87316bafc1d80c4e80002764f5841cc000275738a42e2659aa031624bf00193b5f67280004419a274dcae71482ac0586d65c55965b2d2725b96c2fb6705d1b219615c46ccc003, 0x88334559b90dab9c521c8394741b217132c2b9aa3218046dcdf3fe800720001ca3906e5738ab016580e811b3a2548a4956698740001c8372b9c5580b394d90b01d05f65e8e895631cd30e50005c0d00c41d10006e57380b, 0x68660ccab56390000d14255fac457395a266c9e140ab0006e4059c83943309e0ab17ad90a31975d602c000a432c7205580b2787385e946596b4175956062589972e86245c4a7b366744fc558000166f9a3c022dc670e5000, 0x6e4e53111ce330e81ca000740abacb29a5399d9d0000cbda194e2acb2ce800001656ce41bb65ab2c9c8f96a8d28c1b2f686710761812e8b4578137280728670d0394001a23082b07280000b29a6ed9d96f37600005956, 0x328b7da913b2e02c5891d3000535699815aece89d95e2cec48ea000394d1ce916e338fc4059b927239cb016f306bc1669463a6000e500b2206e4e81391ceb987cb343806f0e89d2000fa1869d10006e4e83113906ed659d0, 0x27274d9694d296b54e50002ac5516e9d3000728e932e29a5c5699d2000558c2adb3a4000dc9ca7fad1ce91d3622b9cad1b72830a0d11ca00074ce53473a45b8ce3f168c02c881602de60d6694184abc0e1be83a8cb8ab2db, 0x686710c0b345a2729a215830871d8900b000338681ca0006e4e519c5ce330a0b47338000e500b2b6d1cb7141338fc4b798359a6700000b3722acad9ca68e7280004419a02cdc8ab2b6ff6129ca0da5b8b01c332c2b9939d2, 0x2742e0c419a02cce14d380d50c08da0ea711701b917ab40a319c000110668890401704e9ca6741c9448d960c4ccdb9b9000cbd663555a2558c11ca694d10ac18438ec48ce00037202cce1d027239ce41bb1f2d51a5183, 0xcbcce139390d54c12d0596728ab344696610e3ae86244ecce00013a170620cd3384e48800b29a701aa2d03a26046d0753946e56bb4428a4ece22dc616c48ad18662ebbd771973900005398d376298e200031e595a21bb, 0x3a4299a59945bed08e607205a9a4e80000461184705506e088220cd03e0340c88d27202cda9832623d8459505ce2acdb8ef0bc430ac93552ac216d9183aa469a107205a9a4e90002ac55da59313a0000ab15732a4c5ab1c8, 0x670e42cb29ad54a59d236a60c989505ce2acdbc2884c3096d9d02a4b30e80003387216594d6aa608a58a6182d2ca919439474193adf5b04d099b0b3a40004784419a07c0681911ad549c99c3a0b2c1787630452c059ca, 0x2aec50dbb422b2c219195f2d0b94e8000338fc4dd0b51f2d84b81842b8cc0ce000188110668890401704e80b338720e81393a429860b4a394535aaacc296608a91940f63756c3276844cc39306514364ce00036a60c739d2, 0x53d971562b0b7cec8002cc4f9731d8000b256998629a52d6f9542acd38eb800660b5cc314d296299aa9c77e4fd1933f62b0b256632e27c758000317e2568a81576286dda119731056572b416465a0ea00062239cad150, 0x16d10e80a42904e4ea15a37e55cacc28684c20d114029000185959642c18b315d5cc750003f13740c5a21d0148cc0059d4616564a432160cc9cb315d6c8b98cb93b3ac520002f232c758b91d73b0765930b11d8d50a59d6, 0x592fd8eb000290fc5f93f40626e8058a437e741859d42b24ed90b0664e758ae9976c86fc0015a36e740e80002b30a1891a284c61964bf63a0001f8bf27e86e8059393a8568df959850c48d142630cb25fb1bf0000c4dd3f1, 0x36ec18a400006e1540f80d11e1102e89602a18c0c0227e2fc9fa0313745208212e37ec45738e7156568db9d0218c50acc286c6c8e130340fcbf8eb1d85f43f092ab82323448d0ab0001104781f01a0644688106a9acec000, 0x29a538ac95a676cbcc41575b65496634e2885f16732338e764001592b4b2d699572ac525a89bf2e8cc18433a6aa5a1f8b2338e764002cc65c4e4a22d737e000acb2619c6fa014040042a2040be8145b59a14929ad5001000, 0x2906e80115a85068a13159062c8d8a3122c6354949017e2fc9fa06d5fc4f57d08150e765b00df6b8741671022545c961ad329c4040005d12c0543191f19656a141a284c0c4acb127e2290ec9022545c961ad329c764001d9, 0x83907e0f1010001106685c13a6700586d8046e8188a51565b4a41591aa008ad4283450988093a272bed7b8df156000668c40b82744482010037d438df0003342208f1120802e09d0ba2580a86323e32cce40214a02c5596d, 0x6460a8a5b545ae5c9b187e06899cee00027a511761da0001106689d0b802c6715962458db21c06aa3543695a850c8cd14263a0bf89eafa3325f1aa2d72e4291ae3601be76400139274bcd6c1743a0000539012020020d3f1, 0x65ab80ab1de000110668ce0165b45599c0da564e03126aa58db21d964c768ee1395985485333f36a770003265f4770cc974646cbcda9dd3b8001f9bf514c52daa34a7ee655fc3f93ba0004784403e0340c88d64cc497d199, 0x832788000ce0167789eae82c6d90f09e10001181188e04225c9d1393be3c46700b3b47817e0f8170a90f0b551d8535671c22b0b80f0800274740ba14f5b2784002ec5e64ccf00000282b4ef8002744e45e8c15a2500a814d, 0x33802c672e82c6d905596d3b8c18a415a608784ef8f15f83e05c2a43cad54e114e2e6cdd6cb632e4708001e5596708ab2e1696544e100029a53d6b9e500078c9994e182cbca81e40006dc9d3fd82a4ce0bad03c478c000a7, 0x57e798001502aed28f080011e1106681f01a0644695a3842ac0594d29cd559787605e540ab8a6182d2c9a194610d083902d4d2770000ab3384040596d3b8c18a415a608784f21c227a511682d129a7080004604623810897, 0x50a7780015a3842ac059dc3c2d10f40c15a0544ef3083b80002e89602a18c4784419a07c0681911ad11aa1332683f092b083cc299a51e7328605ab33a0661f03902d4d47a0000a6696650f38000ba2583181523e32c8212e, 0x883340f80d0322343902d4d27a80033c616538f4800596cb4a011a0001744b0150c615411037156d54e132f688cfcc11743ce650e390425cb318913930cb41778fc24a4315c1192347548c8001883342e09d112080380d9, 0x65ec20f53423ce540da9c7628bf19197338a5f08c80008823c0f80d19a3104e85c2b47085599c0161b4ee1b7628564e00d5850c21aa9de3450988c957234538f487605e5cd9bb632e4724419d05b6548f534b68471c41800, 0x36e7916bae02727700015a2ae7848d1b73450a0e800023220ce10ab338404ac9b73c8785a21512b079d701e5272724000832b47085599c20202ca694e65e55c8c95936e790a82d83ce4e56f91900023c2200d03ed5417876, 0x1aad54ef17d2e8cfc739865f4d8c408350fc0d135801000568e4b2323220c558016aa5f57e13a266b4000800384568e4b08156465aa083338404e01813c8b5d9d139281094008010002ac8cb54106670808a63ce650e0181, 0x38e4e49d93e64ec4d7414b3aeb5cb91190002742e0c419a2241014d29ed506d07551220c001c21565688c9c9610741a20010020006685c13a23c2201f01a064469c9106568e10ab33802c36b2f3b871d893230026dd8a1c0, 0x2000668c40b82744482014cd2c3d8dd514770000141242480009d0b8334621c23382ac00b0b2b2c18058701b220c8cb44660d50e49b5696d28ab1d4000c2cacb11642290bd9d42e44ed741c9000d54ac80b2b079d66151, 0x1c600000b2a6886d5983fd0166dd939c9296d50718000b8274ac8d5814778558000883106685c13a258658190ba1181188e04225c0586d3382ace1001616565830701b220daa919688750a5b271fca40490e33b83d845aa5, 0x2ca9fe80b2b2c00db8701b24c441b44308560e3acc5d04ec418000883106685c13a005951be7fa02c36c041510205f0ab6006dc380d961638c418e3000110668017fa1b405b2a37d0105440817c2acdbb0b600d5471919, 0xc8d7d1683380002208f03e0340c88d29c1d817a691c60002e09d19a1104781f01a06446801654ff40586d1c620d8595a36ec04e00d56aa779a307205a465a21d029c1d817a69106000c21c7624464000c419a1704e8e3, 0x68ad18168722b2cc59506d22070898a6665ecfc151822a50a0dfacc3450989c9443385edf42e30e40006684401a07c00bfd01620cb6b00380d55a2b4605a1c8acb312b50a0d142628038c8d15637eb30a219c2f6fa1719c2, 0x1106680b0da005fe9be82d060393f18046e87c9e2806c460d8a836f0760388317d0845596d00200053c20106000009be7fa02d950832dac02050be0e5012040a80e4000668440322340f80d002ff4058832dac00e0355, 0x17a304a0afb006c84db8a52a1009702d137a5c4ce000004564008e919c7659300200002cb6c0a2b2005f88be107008189be14ac4874963004768ad2fc850738d1426004001f8c0715100cdf0e92b63304180068cd14b7072, 0x3b4510523365965c4ab2cc3840000596d0021c8748cc2b6008ce30427a5105ead126e535681bf00002cb68010e43a46615b004671820ce5f8ba09e16317ad909b9975d66f40009d2da1c8ad8a419c3a4b03642c6ba09e944, 0x2ba5340095630a299fb33e2dcc10a5b557e4fd0ce0000282bc5780000202cb68721d2330ad8a4004671821bd27a510ed1bf182fc9fa1c229a52d6633530afd80100000202cb68721d2330de93d2b6008ce30417a4dd75962, 0x6a26d4dfbfd0e4c9c380d92b2355429bf0003a4df9c20003305215b37e0002302311c0844b94d0040040595d32c1c8748f215e330ad99c5986f418b55696608e3b511ec22d5299c000c497413b37a000220cd0da6585700b, 0x6845b98094b6aafc5f93f47ec1ec6ea8a338000ac194316c48531c72b0000009c229a6fc419bf00011066bf10040040586d7fa6fa0108317c2acdc1832ded44418000883106685c13a2241014d0040040586d6aad2ca5982, 0x54a670000cd1881704e889040670a680200202ce11bf7fa1c8ab1580e0365983422dc58580b632b452daabf11625c098b122b26e0b7b4d0f6375451bf0003346205c13a2241014d0040040599c384ff4390701b26fcab158, 0x5a24d09e1b75f6c84019d40005c4cb3f17e40c5fa1bd7ecb30c29c90001c874b5466c0c4b09bd6be5a97d93c286bacdf80008c08c4702112e0080080b29a670df95d32c1c9958f215e615661bd16ad55a598238ed447b08b, 0x15c670013303b22d5aa1712f6b319093936e3c4ef9e33c2b4151ae12687640031237a53d661d9000110668010165743906d32c2b8ce0e919856cdf971392751662d12ac5609e32d6a05b8bd91b3920004e8e932cc49741bd, 0x666584418002ac004e107200402c9c93e5dc585a12db3287240019c00202cae9960e43a46615b37e5c4e4939596558ec9e237e001661bd16a71da59e20001106682308c2381089700202cae8721d2330ad90115e3c836996, 0x4d0664f1800384ff4b73012864dd704255ba70d779883c4000b09756747640017729e605893541627240000137e709fe99c106b30ab2cb65a50cb72d86024de12ad5386bbcba083000004df9c20e4670059393924f841aee, 0x2a874cb59e35c0d59889c73083ddaf11e3d62b0f992423c0001185506e4907d124000490a310c1e0ad0920000aa0dc231e50462381089716e430f5aa81e02e8f99eb0003dc5ba963d60002a8372487940020933af3c40835, 0x2480009c8010167097707227c4780000200202cce1bf3841c8419c93b24789c93e5dc20c000cd01a07c0c01908823c230230aa0dc4702112e004df9c27fa008ce083392ce8b7301054568059d96c6cc0ac06d3c4b2d729c8, 0x2f672c76354304724001c731e298e40000023a4660832b6d90b02fc338730ad1bf000c997e13b3380004e85c03e2340c84419a3104791e27220c010010164d49f1450e4bc8748cc2b6d9175960278c117e0b51da385981c7, 0x16008dfbfd0e4788b59392b24ed939d72e4ce96c97f3ae000532dc36a7b00005c13a72d7e19c2766dcef0d53c40017b9c86605ece58b16a8d4cc11cb000fc5951d30004e57f0020023a4e72f737e720e4b3037e0017b8b5, 0x38e6f4eb986308b256dc022e50105440817c2ad939b7054550f1ada282ce4a5ad76747b4b58ab000c598a93b646c98ad1ed0001106686d016008dfbfd0021c8f11ec3326f8de9d7646619980ed8045c0eb8000883340086d, 0x1d875d939de2965b965b412a82ac000b16663b0a59de0001704e9591aa778eb80037e6f9fe93937a5c9698ed8045c0768001d83b4be3276465647680019a07c068180321104792437e74cdf3fd23c4e5728830040040586d, 0x21c8b32f66be4dcc32f55b85a4a1b3966652c9200037d008e99b5106b98058010e45987614b6a8cccc096b598bd8ab14359abccf61c123c000a694b6aa3b40004419a0080080b0da4e57291e2486fdfe872156cc0768b1, 0x27856973321330c99b200b2cc7080114b2e8b60bd14f656cd9981862d4d7c920003306f1aa9cd2e84780015a1062ad730010166f83916661a745909108043b59996b5ca4de1291e2483b4001d3004cc0e39b51062ad7300b, 0x19a2ac4180200202c3695a1da564eb8721d23319315b16ad91761c0278d556c1741da000ad083156b980080b1da3a4663212b6598cc3645d8c98b013c23cfc5f93f4248cd4bd3f6598638768000023b4418ab1d2330adaec, 0x54744883640fc0d13391e00065db21102b6744391661da000220cd1060080080b0da2ad730ed248c9dfec121d23320995b828d9176160278c208d91e1560002e09d2b2356141d761068a130722823a4e5af71be49000044, 0x3a64e4011e21de178de13b232c99981de378000108973a6a857d1843bccc0de0005fcbf49b9240003a5b01972b6d908f00015620c0080b1da478748cc1da0006688f08807c0681911a02c008831563b436bfd0e4c9cdb966, 0x64e02d7307227c490db9d32c465db20f716e4c4de0f81706fd669762deccc7b800046118470ef0bca80df80001a07c6688f0880640c02308c238008831563b48f3fd36e1b59382a32ed74f1b6416e3dcb100b5cc1c89f124, 0x59a2b07814b596b4cab3511b41d4c0a891580019cad22e45ecde8f00004e0861461f4c44780b83e62e8562a9158000a310c270c445c29756a2b07d1f31f4000bc17d664700003ed6ba6f000046046238008831563b48f3fd, 0x7fac9cdb82a1ee2b0883640fc0d1338ac0000340f8460300642208f0420dc1188e12e154f289d0b831066889040004418ab1da478e98f76c06d47c3fd370c9c1500b5cc1c89f0d90e06dc9c8020da744db1bc3c65a4911c0, 0x920001b90f1580001203718e2ac0008e3be20c000460463c436800004599823062b402c00001614c1cad0020001106686d016004010831562b0eb8721d2330cb95b6c8004000cd11e1100f80d032234558830021b47691e, 0x156000d71ad6101246705900025c10aa4092000a993459c3b0a517466e0e0001d17d10a1719a284c02c003100b200805966814d1477329634294cf1a3070690d386d106a64558ac0926bc01000330124630df09200062049, 0x220ff452c0280820c36c0a17e29860bf37ea4cd7b9ad35c0e02485919c2aca71743a0d29a48ec0661f19d0ac3343182c80011a065350c600023c22071158000478440f81f00000d03e0cc1980065ecdd9e1887ee3b1fcbf8, 0x1da620f095029cfcdfab495a8fddfcbf80b20005232f29c5d1aa0ed8202fc780ed0003ba05c0d1e00020540c81c3b8000ec182d29a48330f831c6715e27aba076800672ce85619a18c31c001331842ac0015a85068a1300b, 0x3c2540a70a67e6fd5a48ed1eefe4be2e51f4b52128270d043c8f0000322353110f00023c220680d00000f80d04e09c003f77f03e80000d03e0bc7b80011e1103b0ed000568059107fa2960140485068a13059156bdcf6411, 0x221008763548090460813917e3b8ab1c017abace116d2bcc1da1b5f23464477000672ce8a01c20006f1a2339674618b435f380000af13d5d06f0000ce38ed10ab0001d8305a53490661f0638ce27aba170986272000cb988, 0x3a078800020112a24e800013a1706c8d9000334620700e0000668c40ea7000005c13a3688f000004c40ad329634ff452997016440808a4804164f231f23ccbca71746a90b87733f5b90961342a8570b02c800652ff45280b, 0x596b5caa13669e464750000b2c28763536aa478e01e260c28c011973da440523167fa296020bf14c3041c0eb616b38671866247bc003e8016fa9ad836138fb0f69ee3da001f6b5a3dc00047844032060f19ed0001c06c96d, 0x620d918d110296745f41ed6a8b8ce1b5a84c4de14acb3147bcf814a26cb5cf9000616c98b61f00005f566b2f2d30ada2964278f8d711ef000165850026aa3b1a991e380789831ef6c8c68880ea7d07b498ae3386cbc9b976, 0x11c178fd00008c08c779f9001096134282964ddaa2d72947e0003066421c06c96d36a299ab1940f6374fb1f700008044a8a3ec0004e85c1ba374000c419a1ec3d80065ec2cf816d36acdc533f37ea3e8fa8001d416585002, 0x3ea7dcfc1da26c4d19e2cf294008003fd3506a4fc1fc294cf0941293607e00006302a4a49480065eb25aa2cf66eb50a98701b25b4fc9fa5bc5197b17e3b83d8459fb3f80004b82153e7ec0008e11622c0002308c3d87b000, 0x16660751500b2cbd743126c25389a3545a05e89d3555a25f4a2bed5de6d8f90007fa295f89ba16b0082cb611d4001fe95c2a0611a20590000087cb16804ff452802000165850026203a8f91972e87b597910310c59fcbfd, 0xd21a40015330cc34fb80014c684d018e3ead2cbd3545a8538fa8001d420c3695a22002ccc1a13407c8530c131c4cda5af35ce5e8d69ae6a8124a71345a87d4f900019a1704e8201887d4fa8001c019c69a843ea000ad110, 0x266298ad2f43f079cc31f7300d8d841e967457cfc0007fa33970ace3c255cc014e5bed099d9423f0000609335ce6b8d68a61061b4249345e87d4fbae159c784ab8ec2e6538768f75bed8c3497221eb5013c253ea00066844, 0x84a7d4001282527a0f400019647d621e80000543192e25c0004b05d208410000ea7fa568609f519c7e09a3083f864cf39803d2785a19e83c2001fe8ce660d10761803c255ca70ed1eed099d9ea3f8000751f5330ff4670c1, 0x686c7d6e18e3c800170b442887f0000ea1d8539aa15a624c8cb917d81eb9c781e43f00007515065e539aa3fd2ac296020bf202568a890425cc49919e83ea3b0b917d81eb9c781e43ea0018433a2be5a1b19c55ca618a02dc, 0x652c69fe8a51d47c8809e0808784a80bf65e558a73543ead10f22ce6a07689e9456862f5680ab5b8bbc3d8270d039cc71f88220ce0834f1e05f58f8020002340ca633f00007532f29cd50ad0ec3f0528f22e75c27f0be945, 0x5d851455adc5d2b3cc741163f040781e1000541979477fa55888059016ba189151268d10809e15b8b3cc717a65cb30fe1010004400593628a4fd68af36085e82b9e10002f46114628ab41689822f4d4c808006200098e95a, 0x65e790f942e2f4c35901f52fc66612c265cf0a8cb8ee67e7f4770008590acfe8005eec80cc9f50010a2050f034509a07c105b9044bd18e2cccb8f90002e85f5739e4000541979477fa296020bf2acc8ca8b4459c7689eb43, 0xc68a832f28eff4ab0a5004c42020bf3c23b8998c217abb0a31455d6b417d1973ea0d0ff17f06a7fcf080011a065359ff0000340f83506a000668441047f80000d03e0d01a00008823c3f1f5000cbcf23551dcd4c77000, 0x8044a8b3e40005e8ec6aaff4ab1512084b9921e82fc709681e10004cc9c0bd202000a832f28eff452802620c6880c043c22fc76174304781aa0ee2662f5681461dc001fe9561dc7c991b1f2a2b84fe145686b70c70ee, 0x235094770006aa5f87632f5e6b80c8acb3822919fadc379094e11c10005449a2ce402000771012a0cbca394c6a6d54e011e6205e8763fd2ac008f0ace400bb0880597d0745892e326c784002ce3f8515a1adc0f6374f9200, 0x8527f4e09c72326109b2e83840021293859cd3ca29555c0cfc3d8dd3e4704000370aa44889000004c41fe95065e558a38ee298d547635323c700809e1402c918917e0b2d90e0a002084b8f433967457cb5363686618c8adc, 0xc605492a040002582e8fc4040004b05d20a804003e86b8784000ee62cca4db802620708a632f67860caa9b55ce4e2128bd5b4729813032da5a8b634561ec90af9535e0b38a21c2000441aab5385c5e88f1c07d0b8e12c26, 0x1b60004e8d61ac0001b9d525e000290220200400002221a4340002406e3146280006e424848001fe8055c9052386bc8e8000444748e00002a18c2e82212c4148280020a4bc8e2b920a001813033d481c001ca2dac0d03000, 0x2060002e89602a18c7e1255543f000019196a50960000881e43c80003e0c01800017a4989605824c000318580b0000040580b0001408665104b0000080cc198002af3aa4b0932c624c0000a92c2580002dab03aa0004e8db, 0x6a8cdd012041da3de15a0640e5999d97e61e2a4e191d2123148681025eaac8e0d64d836c930306842b0cd058060000468194d2160002e73f40c02c1f60cc1b92e25d10a0c0000790b04b07e1030b00002e90320600053903, 0x116554daae72710945eada3f27e8f099831cd856e830308c90fd879302ceca216a6120c00035466e5f8b333b0f20018b32f3066d5881103c2661b08ff4030956d18e5ba681949a2852b9c5e9fa3f222c7b0ec00454ca51fb, 0x1ac000180a67e20098818e696d58bd3546a65f8c130f65e2e4aab1a0f2001880ee36eca58b1100606e87cae73c24e0cc0bd6c2610b8330394818df40a8062f85440706000077316220ca4891b7004c40e10ec298cbcc18f6, 0x5e63f08498621a3b0b91826a8470001d3182b399813d21a00186ae385109613109000fc46b0db6763b8760bc1f8001f8bf37ea2987d172178d8c5e0005a8cdc9f0ee00036cc08db000d505497e61e36c001d3182cf16c93d, 0xce000a613859a754000a65c2555ab07b1ba680e1000040225419a00002742e0d324c000620cd0ce4940011c0f20c0608a67e2009881867d0434880ec6c8c58f014c2663f08e8000f20c0608a67e20098832963402c99910, 0x30c650522e3212d58e54252aac249c32f3aad0cb52e01d8c3ca29422ecb5c8e8000f20c0533f123847571c25270bcca292524c708f39946ac554ea8ec6a6478e00d3238000100cd1881704e8671a6000702ef5e619c69a82, 0x60fc5880020f24708e90d1d8fcdfa9d3182298a632f2aafe5ab0fa0f6374d0133270c5a129105c6fa0e10006a8b52129265b06006d97e6c8c3d903243946289b3415bed08a01a000051492926340498001d3182299f89f7, 0x3a630453002620cbc8eb1a2aafe5ab0fa0f6374d01a0000cbdf88ec7e6fd4530db310b619dbf91dc3e88e800266ca58b138221095f42e32380003c830182fc401310238474868ec384ca58d00b26636cba1105b03f07e000, 0x16745f41552a6b8d97b435c0c498e309284514c02d75e85d8e1000060fc4868ec1f81e4e98c10046817a2f327a51577be8220d918b134638c245c95f682680000307e2434761a02985d18d1a00000c1f890d1d81e5f9bf5, 0x2a18c8311c00029c981060002582e8791f8000539060f200001310060fc4530c13a61e47e11c34079cca356384d918b0db3c0bd09e934638c245c95f6720c0003f11b6358e98a631065c52174272c3cbf1e0000650881ca, 0x6143b1a9b5523c700f10a3148c59fe8a58082fc530c16923acc42d72725196b2070003b06d9722e8b60771e0000ff452c0232ec3d8e2e83506a47e11c19c4c0d02e1684648e100038e79cc99e06ac680000cb23eb0898000, 0x3a654ce530b40e0007c9c23945b1fe9d36044c4b52e16484d8f0000616cc1a214a1d8d50768f73045f19bb0f856628f53423840001830a63a0098836462c290cbbfd14ac3c75c022d4708f02ce5b2680ba1b240e5fcd0000, 0x84c7ba149e03087097095c2d84d9feb026485a8f00002623e5041c25c25b09b3123c00001830a63a009881a022002ce8be87d4b8df642584c7ba149e0340000f0207410298e9953394c2cf000038e46574136410000c20a6, 0x2cccc086ace2625119fae031c828000ec294d519b9823c00001831061459851b16346ff4529a30000c18531d004c40d00bd1827818b2ec7fa2960140417e28c9f16d5eec2cda9513f8680001101f24c4059d17d0fa971bec, 0x418001982ce3944d86120d000599831e03a6cc49897a416cfda22ce31c5116620c0004c9923fd6045a905000060c298e802620680cc1a31f2828993247fac08b51a0000599831e041482ca993114c8280030667e54d05800, 0x1f2830059d17d0b8df542584cfb0a34293dc70906000384c2d0516c3840007c93641aff4e9b022d4be8b61c7384708000f941aba0671c238e54c5320d0003e4ae1c22a66105320d000660b33064147810620d41654c988a6, 0x2829c508a10000205385a0b4000100974f084c000080c8190001fa3f2c98d413435883d082114240004b821544844000460ba3990800014e398730000ba2550780002829c4a8950003f08e13041c0005eaeb28c83400110, 0x17e2981c00019c4f185a130006b8d6bfd1d67e4fd211424001fe9f03506a5072161843acfd2120c884d0aa0f2607c0001a835283a1293628cbacfd2120c884d0aa0f260858000150c68550a8000c41588305a1429e10a800, 0x61f009068eb070c199096d0e0364cca123e05197921614c619981dc1b60080015636a858004255ea7c00020c32e835879fe7fa296011f0424339098380e03650b15636a0e0000a62a6cc0ee0db42c001fe8a580501051838, 0x9e074600431362882a0cf3b62300719d1c24e184b112a65fd90062000fc5aa34a2e261db20530001191d09803a2a9c70c00a66983109a40a0e0003fd2663389e30b06000188002060c75851a0418d918b0a434665dfe8a5, 0x696d58c78510a06944400c0ac2882a0533045d5a9b395acd90af9462181884d31126653994316292030000461703e0bfa975ec48a1331f85026800046182fc59513c678cc07019f03411c5538e0a02200605634a1441c016, 0x1881704e80c018001981865d063ce3bf1182ca89e33c018bc8a3425344b597a8382fac44060002660581c00062a56993c2802c0002333030cba0e38c17e2ca89e33c33e068700470700585538e09e074600431363bc2f194]
private def c_0_2 : List Nat := [0x2ceb99989492f6cd16714408e00001001650c19fe83016a338759a83528390b00c390cc07614f2f6d50c133b0e0364ee00c000008009d161ac80881996c87c0a300c5bed10c900c000298fb9e75e453ccb80c01800046819, 0x6a8d4c2a07605e608168714d20b4003fd604c0ca685400074ce38022b2c2cdd1b565e11c282ce1d8608beb54292cd0b62e66ba4d4ba2e363c5c8298003a66d4dd00209ed0d9a15229206c280002d85117304f00074ce3998, 0x61684ce99c70a6c44179101f24c423be8016b8df542584c4d5f6146852b98f71c2686cd0a914930006d6700c0000644680d03e1104782f05e001932136160c01682f0006fa014046542a2040be1465b4b3b03668d1d90949, 0x3f27e86813d0a6c44178a42b26f1830540006b4d72110a6000060bd182308a31c70a62d4671565a0cc0988ec6c8834b980c000304010017faca0ac9350a6c2d732ec6225b07c931668b4197949304d4c2980000400406159, 0x6e4304400011c2d83b00011c2cc388002a2d107b08b3f6188000012b2ca05e8c1184518a8ad06603b0a79825a2cec9f056000030010541841597431227e5658305400000806054184571b22ec41a4d4cbb066325782b000, 0x134248328000ba2484900004025d3e09a000334328650000804ba760ec001733113f41c43b1460d2b790a988260d9107a103486fc388000e23b1742df5f4628ca876630b78b90886a8268be19e6ba1d8001e555026800055, 0x6222947cc020a800006002002c2cacb2860c158fc9fa4243ad88ae80c4298329863cec60a799767870cbb1465ae1580030b004004acb2860c158fc9fa1d61885300c424c84d49a821ad10a7b4b31c1ed730710ec194331aa, 0x6047c09c00b602c388815f62a1880009d0b83542b000188334358540000080080c0a8ff4e9b0265056585b26624c90dd1b5332cbcbfb54292cd0b696a68ab99ae95f26a510a12ee5ae5c8060000040042a30b0ac564dd328, 0x4005811d336acbc329c708e141670ec2985f405b0161c440afb150d6000ac801648664bfb236a8530a4b550ca001fe9b76041883293884a68971c297d0441b23152bf0ada2862000ff614301345098b41465ec194003fd, 0xd80ec0df6467c09c0a2000030010017fa6f8db9590a8158310473750087cb6033037c49000004ff4db8560a856400b023a61ac388471bec91b0076306cbca63236025a0238006c8c54cb876000d55a99490e2001fe9b7, 0x124338511332022ac5e8c184c518a8428854cbca3ad0304d55a9c2e3fb0b5828a3220164e89bd2f4b98490006c8834af8a30002486700c004004db9590a8159893242b8d918a8763ea0d0511ba0ca1c59797336a649a50a2, 0x158b90e19687d0c90e43301625ec38b542983b47b858170001b23152be2d800308271094d14298570b45194c65ecdcaac2f5b50c05980084b0b9690a3000248060020024cc808c12a0d10a8b09232c20518a200003001001, 0x84a151983442e055438ada2985486ab563ae6d4c1b2e6c036c5c0000184e2128921446dc0115916600584b2f678cdcaa9495b4ceca93565985086a95f638bb8b90d50006d5b22e422060cb41e16485ec6a8000025658499a, 0x2b2c24598ac3342d8880b8016354e43301625ec38b543043b47b858018001923232d0354000020022884900c36e565848b316c2e08cbf114c1c4a914c6accbcaa8b8000008060a236e56400892166c245b1102702e0afb1c, 0x648c8c1a8813322897e2f73424f5732fe0d209c5c0e000006446a651700001008950e2880008f0882044080085068a13159002c2598344610354a01cb1626d4f60712a4d59a5995292b2d6a18212400001001018248511b7, 0x30010017fa74c23ae70ec1ac238001f260c38b2f2981ac001ba0d611c000022b2030008921c0ff5808e101602c0000c0040046a8ce7fa2d88800b08e6e87cae7016001feb021c2002141a284c0082b0542b2030008ce, 0x2a10099787129811c000022b20300080b08ec25a2155682248a81b516cb9c3580b000299ab1521240000104719c248dd06565e554dab5614c54823800004564673122b803000ae75f81d85213d14a57860c028142fe02092, 0x85002c001ba38e6d432b2f0ca000058020ac150ac80c002b9c23c283450997b9c8624bf06fae616c4643b0a42a06196e047000004609d327a731848d516c000010477e224838955298cbc23800016008ac8012321d9fe8a5, 0x61ec80af9c862e6f4c3077000298ca35637479c6080200202d9400c2aa654c834a63ec38239c8310c8d7993429e6f56c98630434da991e0ca000668440ee11c0000c00402c239ba0e2194f3892292d50c132f5a855612c26, 0x2442b40002311c11849092000050568f1534248000a6328b8197b563740043b9822fad298fb0e39061cdeb1830c1dc000a6328b81a1b2f37479c00b287fa3b1a99c023c78982b040ee664bfb0e27257d8c077000c1000b05, 0x6a62b4339c023cce4f13050ea5fd87b202be5e9ae8650003b1a50330f831c3a8000403346205c13a19c33800654304530ce27a341742ce328619ab34b6c6d88520b930e2a56b34a1b41d4ba867270c658e9490ce0001b855, 0x32afe456800374194868ec1826b8d680200202d940830daff40613d394339743640ee125aa14f304ced6c0ee124001f88ec1781dc002e16884f43380014c6e8d71ad00400405b2801879cca3560cacbda1877224530490ec, 0xca19c869ae35a20c3694f30212584ad43310957335d24a64087b4104c2b02c026000034130260006e8760f71da030010012e6c3cc93425be2d99d9811b6b517342524a09c878b60005a8a12e616c001f9bf514cd51a50fa, 0x6122f16a1455ccb60c00260006047d33b5b0fe4f51553982f0000920180080080b650ff4608650ce6e8868ec7e6fd4530ed1ee2d9b21103a20999dad86963b8c70fa6bafe4c802600002db21103a224806002002ca1fe8c1, 0x3a77c78aa403400001001016ca04186d7fa030d69ae04c6d50b0492a219d7093b5d8bcc2c9a434e1941300012e085538650006e8d71ad00400405b281061b5fe80c14c305f9bf50ca434760671242b4c10ed1ee0989a049, 0x5d8b81689103a25e8c701b0c8000419344048100d0921782848e0c71b41900d0001a6bf1010da00006465a8f1a6000100974f431c00063142284000630b42f0000cb23eb00490000462584701a0340002301a0f224073095, 0x32e509790a1000ff4a81560c8000060265ce0080080b650ff40d0c12a0164ab151232c49760a428a6196e059000030132e700400405b287fa541979560ced10a38643f8514deb435b8b3c2c9791d8d54e011e400164002e6, 0x650ff41300c0b2bf05aae70c82846dace1d82b4c10a619c72cc411d6acb983d8dd24c380000a6390650e8b56220621b20db0000080080b650098060595f8190608a67fa338e5ae70ce710ca1d161ad0d7011030c4f9b2305, 0x41c164001317e2304e990d3943b1858ad2b253cc13066761c06c9dc04c0000600200202d943fd04cb9c2cafc19c72c5ac250c82846dace1d82b4c10ed1ee381b21103a26617335d24a5f087b0f04e6296f80b0000080080b, 0x364671760d0000008058266c8fc4609d30b23385b0590004f5740d0142434760776a82a4c136366e6f05b00014c618f38a46c6c6454949142000058c13a6008130017e24347636415a5cd8a8eb304031858b629e6a0d49cd, 0x1c02d8ac94f6503587597f5d0c3cc3176632358001d3182fc4058026164c85b36416c00000b26364565940e0000164059b538e4c4680d000002c0100104c164dab110ecff4680ce6166a0d4a0e0b200001001016c443b00c, 0x3a6304339945c0fc59780b004004671c86167dcac93b64274586b205e8440bfb642725d068000016030010010b2340530c13a6358671c86167dcacb281b63ad7a059000341f885914c651ab19569479ce98c101603001001, 0x3f838000312616ca1833fd2bc4c98c8a41ac00000959650ff4a89a8352d10941293603400005965e02c06002002fc4530c13a619cca356686b80680e016c6f4aca0b30c7dcb6966630c64cb9766ba1d4be8b60000302c8a6, 0x5c2ca02804f6220b5a18f92a4cd00d9490040000c88d03e0344784405a0b4000020161645b0d065e005933243745fcccb541ac1c4a48e02e8d91ae932414cd0388000040040585916c3406b312018bcc9aadc5de548c3343, 0xa0000100974f2164000630a01400001413c140000960ba118108971fc13c712a309e0000a09109e000470af05a000118461e406c000540021c80596d3ae030000e168e5b8058000040040600b0b22d86830b0e2338e3bfd, 0x2b61d8520a50da20c0d4020b23060215e17f028060002787385ec262710a0388000043a467050612b9d8896e278c205e9380a0000010e90360b4ad8ce0ec13c2806d1061642800012e085518590003387e20e35814037859, 0x18e9c43b012000050538b40ec0000406a0d40002303a0740000403a074000068290520000682504a00011052024048003fd1d2b9d8893c39c4045ec2685450615b040a0000008022b2150060e90360b4283266241c573afc, 0x268b641d0007e2299aa1852ead2c14800004004063287fa0b40d8e92b6d905216032e04812afc2764d1760120004f106825000c998906d106164af3042244054c2fc024069378bd182bac129500d0755960293f01e81d06a, 0x19c580cb825074cc1a08ec3105d16680c0000080080c650ff42815b6c865c1281219c0c4e38db074b34761740740019515b1483049e0a6660651ab03a6c8580c433959a5d01d00014c651a59861825c414b536a8c558e182, 0xb40002e896196064220cd610c989b8795caa48410590003a612afd39c72d932fc2680e80000162c3380915a0622f5759370240007493c3640c4000ce1d30a1839a284c768e72fc02400001001018ca1fe8502b6049b2031, 0x8043a41d15a850c20d142639c72d7e134182b3ca894a6600e80008e046118318151960642e8961e42bc278a58043a41d05924e16949079368bac9e1b2074000318c40883348f8cb0ba2582d080104b097287928cbf17b936, 0x24ff5818723a6ca58b1662b40a836110262fa171bea84b099f61378527ba159e32dc50572acd2ec5bd99812000110478016203a4adb6462c65cb00a58040481d06c850c20d142639c72d7e134182b3ca894a660048000a5, 0x61e0e800002024031883162b6c0c7096a05400000b100240a8adb6462c65cb003a33013d823072cc0480015a0622f57593709e00074b212364f09d2eb074001883fd6061c98b1662207441500003e0340c01908823c00b10, 0x5e6b8c9f02a0003a4662e70e2ca02804f0000081d15b6c85801502a0000080904f018c40cb85a61e0a9fe95b04a0a8000592e8b34c434138e64dab05a000ce4760b10b20000631019c5b1feb0309e000010127fa38415162, 0x540082803a1d256db219704abf00631614b0098801a182bb0a814559ab3d7b9742f4d542d000018c400131d09eff581872652c58b315a220189f42f35c64f828000018c4001198054c7427bfd6061c994b162b4440313e8, 0x28ab3d882f72f4d54ba2cd310581930c12a2d04ed34031ccf43506c35e200000222281b0000372261a8000020a00e8adb64018c5852c02054168188e932e0957e2ec28ab3d882f72f4d54ba0bd5d61a0138ed1ee43c31000, 0x32c8fa4316c0004b107168000220cd0c21840011f1960642201702e000f2a3515e0000f80600c0001112313c0002a90e1220004785509412800037230208000020a00e8adb6432e0940631614b0081505a0623a57e2ec, 0x6c8c58b019714ac3c12c023fcbf02d3260626a0d48bd182bb17595128a09c342cf5ee2e0bd3552e8b34c40f6116d04941293b4c1da01910c4d404029c5762082509125e6b04f00615e05c308b458e2d863802000054958c7, 0x28eb71679852e2cb81d00059a5419495a62a588c532d1da3dc878310002740182a0003387493c27abf00b800088334620120240003e87f6c60480005c13a378060001d2c4427806000008063100541400903a1d206c1695b, 0x661f0fc05a000c558b1750a0000013556a65c4670e917a13c9fafc5d0518ae2d05d65d42780039cbbd7495b09e000010172da33874ae75f856c9f8a45ee658152fb37ac941d04a0000085eafe0d009c608a406253194950, 0x940004f0605362d0000460463d04f0000480dc640930002746c09100008044a8c112000378740f4a4d3d87d1000002e87d0fa0000a0930fa000040a70e81d0000960ba4083100011c180300000c605495061000d3caab50, 0x4acb2809e000010062b6290061960240b40d8e919c4a09496d02e2f460ae86244fce72f75fc128150270d013d7dbf28046f5fa0a564a759949b730a568a9b2e2e21416a05a0c218031080112245568931681a8361af, 0x2b21c49b3295ee758ad0910d854d8a96268412c5a09355c1f4350c70e20004b82154a31c000460ba390350000941a85b12f65812c3e1f60960006204b0960002a83722a2d80009d1b81b00000232cc48279b7642c941505a, 0x30acb81681b0e21b0489000962d0498c825e328660d30de1e8fb04b000330682bd1980004b0fd1a00004b0fb1980004e8ca194000111171900001b916126000010062b7008528a432c2d5892e87e2fc9fa04a05a06c749b7, 0x180481681b0962243787409c1e84009a3f04003e83351ad04660b61902d02580011e1542704e0000080315b1486585ab121d30085285a7e2fc9fa2e826c758a984a09eca4923152c4d085eafe0d07397b82a64a4497d95d, 0x80315b1486585ab125d03a6010a50b44d8e73f105a2f0400922001380000200c56e010a51486585ab1209eca5740e90b44d8923157e2fc9fa1d62a6128b134231465daf0bd5fc1a0139ce5ee0a9929125f6574c2b2e, 0x32c3a5f8bf216b009fa2e86242942d1363ac54d9806209612c0000200c56c5219616ac4a010a509e575f8bf27e8ba07485a26c758c2b2e6527397b82a64a5682800c0245296a060096b49012045a61a0270891b41c48004b, 0xd043c28000004018ad8a432c128aeb2e30a298273120963a4ea05a268b44a29ce5ee0e8153250a0000748fc23871d9804e28ab449e202408248270001d2738e484e0000080315b14812daab532e212c00002094018ad8a4, 0x1485742519605a06cb8b2e30a298282e838e1c57082539e624280001ec22c638710000080315b148574b8b2e30a2982584a32c3a4273120a05649b14a39ccc17badc2a20a994b252b4530aab155b4588c4b3a5b63b47b827, 0x96141aa0f71da608250062b6290cb0e95d01f4e5acd84a2017916205265c4489300029cc616531ad08c51955ced049e1415d4224000270d043c40000004018ad8a42ba1289e025182588ba9c7684cb8c487d0000080315b, 0x3acbdca982a0e2c956694c0940000104b00c56c521961d2141aa1821261f45a13c39c094a29755a2140000025a85156c2fb2ea5f9af8b40000084984b0a0d507b8ed3041287487d397094a28805b0becba97e5ca1f400002, 0x2b62900b9440a00e80b800004b3daa9710a0000010a432c6f5893f17e451dfa05a652758ad1852a6c54b117666c5c4a532e66051025800004018ad8a432c0b40d8e909412c283f17e42d6013f45d0c485284f0b4ca49b1ce, 0x546597d9bd64ac482502d03612c0b83a2e8531af32914a4d0368838082f460afe17e54413868814c105b2980229bc160b807c1bc3d2701341d80880008c0f81f00001a0b01600004414808811000009aab532e20e800006, 0x148659890e95ee0a97d9bd64a0456a2cd02e304161500a016994bf2294555fa34f3ac54c0880017a3057f0270d00c416000004018ad8a432cc48250e92681699494a2b4c54b118a67c4f59815302e000010062b629074af7, 0x32c3a589011278738128bd26c588a0b05608004ad01764a0a808800004018ad8a432cc48250e90225149b2fb0b40a85293402f00860ad12a05c57032b30a0440000200c56c52196624ba074b2126c7397b8170000080315b, 0x84a05c531856965c5aa0293043b47baf210005c001c75c21c40b8001d20447e11c19c2d40b9cb28abec1620240824808800182b44e39806600b0000020222d4670062b64f0128bd182518272d02ea05c00002094018ad8a4, 0x17a05cba817000008e39465be628c4b1165c1909c1572c26dd94b092b205c001f93f47ec088000043a40d82d00c56c52196022ba0670b507405c9e02517a304b119728c71c44ad0684608ba9896a201800002074659741cb, 0x696c38c893864a09813000004658e41f721284c9c02d00000812b4a5be5d4f382c000008c49956ac094000b519c4707e0062ac71d0b0f61160445e9465a005d06af23068047f81b02e0006591f58a06c0000238e3d845811, 0x16a33803146036d10f399405ad0d791d92ea605aa01b0005180b8c114c2d4162f25ca06c169925be06c0000228c05c609fa14c2d48e0fc00cbc9729966c68047f81b3d667816ace04c3b05681b000008a32ce5be3b0bb97c, 0x640be31138a1280033b61453c188002aa2ae141b705a0000142514c720f39945eab8dab19032c0e8b8af115a5f01498838ac44148000042985a8ce00ccbda20263ceb8c1d171304d501300014e6ec1300000405c608a6, 0x6162d47635415a5eca52166420980000216a3b0e49ec36a2b4c12d43025eda5ae330a06c0000216a3380301714cfcdfa81b84a6881302959cb787619515aff16fb42304fedfd0fa66e0b5858312ba508b09c338c62025017, 0x96000011772eabc81600016ab38760ce00cd11858263040a4188290000080b8ce00cd116701b84a2d4761821da3dc402df32afe414a16262c445218a32cbc81480032a299f9bf5058d587d2e53223b8c92fb05200067006, 0xd59aa34a3026556bb3a686b80a10290000080b8b519c019a22ce1d806e12c2605212daa0ad302858322e736e60e1414a02c530ad3096765840b00084ab38763443043b47b8805be654abb41058ced6c1ea27cc25829e0, 0x58000dd0ec3ce608dab2f02e000030ce16a05c0b1c73ce298ca02908e138761810586087bad41010940b00000471cf397514c7219e182074165869096c6d6ca984b220c25f51687d8d69f684e000334620440b82747404b, 0x1d40b09c04e6520b00014729cca0160000040597418b32c018bbb2e2c605d7e02c7e25c201363148d88529616225ccdb84e6524e0ad4255a41400b800612544a53280a000000959612138000022ee658761e7308d8db1173, 0x182608f3b535acce42391e0b21c5039530ecc3c6a97f270bf00b800308298389536121d8000a7660611f88a6654b20a99e92c856c9e2e70e20018c00129cc29831e20b2000012e82eacb8b1961678608bb3555ac6e97e311, 0x32a5dd65b391726d57e31128d094d102d0580000101702cba0c58062b8611f88a6182d59a51e76a86541987c2ee0a4e011e65ed0c3ab3a3724210395318c5318419a052000010165d062ccb00602e0b1b195c308cf1f88a6, 0x68ba0c5996058cb59d1872eed39ab033616c458c9ba294d5016000004ba0c5b3a2eecb96603365e530283236125f4ec0e75f40cc0015165213c28000674cb4ab9500a0c24dbb362a64f964833000009741612bed0d97340, 0x1ec22d7e01128c2f4148000040597419600c62c0b829024d8c523620680b0b1b4365c5dd6b83304a6d4a82fc1ce6dca3425344be4169d85b4c90a9817000fc412b4a04a0000118b686659b10a4622c28dd1b51420cc00002, 0x4ba0cb363148d88161632c2d11a11b51ec22cc3afc6220456f1501844e0dbc268500b0000025d0659b1b62068290092ce2eecb99d9895be0a57094684a2f4d12f93f27e829b111ce76055b2436e52a142d22980b0001b5, 0x6c41dc08800004fc5aabf37ea2985698267658c14b371f4fe5fd1957f6ff0160007e2364381dc052000010165d005d6717700c0b0ae1706886d47b08b0524c57e0112a02f568871270ca408800182bf89895026a6dc38800, 0x624d7c9a14f2f8ca5af1dd310c609b4295dcbbcd114605800086bf11d8d10569827e6fd4530171f4cdd9d829052001fcbfa32afedfe017000008869770580580000200c0597419602eb38bb8117e2d541632f688608ae354, 0x940001110b0ee0001110a0ec000c411c1f8d8c8804a7da1c43a88884a719771420940000a81807e1d43a8004742600e840154e38602ba0ea484688750001d4832ba0ea000539200ea001f53ec0e2000013f11d82b4ba8c1, 0xc609f9bf514c05c7d3371ee3b4088c1408808ae9ea8560b07e11c09470c078755c6c3484c2685203c0008801e1208780f00023c2a8480900000685501e03c0011c1f8d8c88204404620252e75de641f68710ea1d83b9af, 0x5583141880001a0ac1580000c0446093d052d100b10d7e23b0568f71da60807b413342b02c00f000009f88ec15a5d4c10111824f40300f0585541893429eca407800610c70cd0ac1c60c40030b0620b0000027e23b056975, 0x30ad8c6e87b682609f9bf502e3e99b8161ee3b5022020b07d86c82c2aec6187b1c26c64971aee5a8244a31f93f470c158316c2120d219e0469b40804a00008c2308e1de1794b023000238240480002905b8480003f08e075, 0x1742f05d0000504a05e0001182e8e5046000fd1f9404120d219e04008c080c54da9853f0040400004b05d12e0802f020000a382f0950bc0014727d0f21780000221afc4760060223049eb4415a0a4ba8a601ed08cab56, 0xcfc4530c17e6fd4868ec27a8090234415a608768f702c05c7d3370525d407b4232ad58c287b1bad8c250660e01bc3702c2aec6187b1c26c64971aee5a8518fc9fa386081b08fc2381d49601018a08c2ea6d4c29f802004, 0x1163d8daae32f66601887566eb25aa06c122040440c51da3dd361a23862a5b1aee3064c4e282d2f8d057c0694b897c430160b07d8cd02b0f405da11ff01e058000080f005c000ac0ded092f00f02c0000f83201e00001011, 0x638440a53e836cd50be3ed5c80a4000b51d80449e8066163ac1313109ec559494b04c0000133065e6d41033b2ba585a118a622190ab9b7612780118000045d4c0b540400000893d6602d47611c1f87e8fca044040100332f, 0x652528ad337058574118000040449eb3000ccbc020b502c658118260521909c03102c000011b7652150570310006885a81127acc00200604c7141c02d052441a0b427d06d8b43ed5c80a400002344658760642ae7141c1b7, 0x802a9c705111810d0181d3e20244d899412038050cf4286ac0f03d0787ccd88ba1147d0618450846cc420090004154a92f048098fb029000310268260000dc120c90480000101127a019979b532cc49b093409e60c2d315, 0x2a06dca31a28510a47fa013f47e5022021163d8fe9661b21c217b541da3dcbe0585f00ac348290203152e2ab4be2152ea6d0120240004408c2581f88f11c148048090001f91d098120024053630120000403b0140011d098, 0x2081212f3ec0980e8000883343f80e0000080b01127acc00200665e6d411ae36c6bb8c19313a4519b095038a6dcd11c32ee5c016b3b682b6a180093c0c24b41422d4be0048000040180893d6605dd9d9706aa01197931, 0x684628ca989622d396615036e55c273096525289c33759270c6c8702e60d16986903aa54080c54ba9800f0150440900c0180000613a0180001705d824000334620410440000a9b302a0000a896044148420150001704381e, 0x26000478550980700000201c8110101018a9813f80515e0740e01f00a0002dab103e0000f81c0380002208f0be0740001f00a014000026600100332f36a060bbb613062900c0000040399800400ccbc458f636a0459d961, 0x306cec52023314585a10050000080893d6608110100400ccbcda9f93f40580481832c0318936126813cc51970b4ca5a114a2c2b259d82c30a5d410155270b75698610c4d056506915866802ab703804c2c0050000342a813, 0x120580c15036e4e2140050006d498b111480600000284a01997811018c2c161362bac180b000004658a80312700300000228a6d573afb5b060cbb980148c489a1360b4024000020224f59800400ccbcda805036b5173981, 0x17a0100332f36a0461314502cb9d7dad8306290cb17166e4fcaeb30058600a81b76244d80b0000042f5979b528c02498b11030bacc52cb2eaced6615d2c26159f016000540db9388500240000665e0100893d66001612c26, 0x64a6f4671cb0360000119805405800002306658a8031298568aab2c62ab28bb18a234014000020080440332f36a0140b0c25a8b9d7b983148658b8b3b5b0511981cb006c48de94a64a168a8003000274bd80300600001005, 0x3f86f40eb0a03e074000a42de3b0a5174298c5c0f8000047f1a181d6aa608ba3506bc625af8351022e00e8003804790001d0006b4d70650380000101100c06da22dc30ad0d7014403600001196006010daae75ee0140b2fb, 0x652c221404e0026886a80c2f6b8c060000040440313429413cdbb06614060ae81f0002783029e03a0000180400c06d71aef148120d21832ded10ab0675b8b3cae0bd5fc09c3401c03ab817d98e036000240a43480718916f, 0x403212c26008044da809262060cb01b16b009890a526c1680d80000803212c26012060989b528c00c088060746096835427a0bd9801f036000018040220180d8c227a7e4fd3446603d84581d1d8609aa01f616540a61b7, 0x23c700f9022000d4daa18203a0000101101851612803008018a301b6885589e81d5a0b44c117508e0e87635341a478ae0596244d80d8000180440301b6884fc0215684b098019ba03a4da143262700740030629051c0e800, 0x38200c0001f0060740d81101851612c26008018761815a24f433b0b2a0530dbc280080000181d022030a280400c4d8113446606040fad103e0000181d036044061450080189e93f5a2c18a41505c0cfc3d8dd30208811000, 0x37400ca884f0086dca4325642c28b300400000c089362a6758020000040440300c03600cdd0b55ce3e45240232c2958905a26c00c00002022030a2c2584c00c0301d03e011980ce27a4fc113125a30a0a496323c7018514c, 0x598cb8a216161203000002006019f89ba16a0108cb12025008cb0a5148d89b1834018ca5918013b0c9002000004018dd0037e20108c8b5624658522e76c6d8a010a5626c98089382b42f49e8b361257c060007e2fc9fa006, 0x3a420b533923c700e816803eaac112f85c04e00f8000b8348110000b835c0f80000401985b0a19c58d8901b0000080200300c0059401262ac708c95c3ce524bb81d6780480000200656000804022030ba9496a804800002, 0xc658c580c6865d4aa825680464afb6201800001012036ca40181100c3389eb1217a304cb15c31658c9c0a4686b9cda8220000080932900800c0880662ac71879192b88047f98b18279dab30b612809021772aacf1a194c, 0x745c40db5403ac70f4b2f002600c8322024000c39732becb40d800004c2cad155638c25a196102400001004006018093290365680f8226125840631238e298f39942ead0c1280c000008093290365680f82261258401811, 0x2201836883036068998c217a3061314501241097119598d0cf420d2ee7640d000004048cb00c0060440d2e71822908c81a0006b4d70490360000100c00800c08806624338e39c8616298609e72666500d356024c6d84109, 0x2706896542905a7f59f81b000799779831480680000c006044530c12a64d0db8120000080181100c03009196316068671c7390c2c60b56212b8c1815528ab800600000404801806034c2c9916306606800002006048c580c, 0x9e014089362a6308f62dc64abdc0c0160240000100c006044030122a26dc9b1535925280d8c23d8b7173af73062900b17100abed9e33b2880140000c006048a89b70224d8a9ac92941400200627a8090233c2980ea1701a, 0x6aace8c101f000008030050180440913409ec2902202006520ae8160306e1899ad35c798241a437e06c0000200a0300180618271ca884f614048a415d02c6e1899ad35c120c21a40ca048003256425980b00001800c60951, 0x6c0601126c00ca9ac929407db181a3080680000c0220489a04f00a0198500303654c0c33f26cb8cb33254048100d13d5925299e1c76bebb8bf99928cce97c142034000010110244f40333c00a0309a04f614010ec961, 0xce980500000dfe804000018088030080300913d26813d9480514c650a9b5665055025b4a1d852c018000040180280c0220489a04f6144f40200338e06c9b1535925299e01f0346581d15d6be60905b3a36a5a992805, 0x22000019663fabe0519421c2ce8a581a00000c3933f02400002ac9306b706114634470e1481165ecfcba1fd85c044001602790ada28110004d8a994a592030000050060108c84f60671cdbb00370058241a435a6b832806, 0x63800594b032b47b40d96d6602c4bd8ec6a852c0f80000800c00b291380d8ad3030e4d15a301a0360008419a3360680000300a011b19c7232ba1af84f0a0c0c031362a603171aee022bbdb08c228c6d4cc9a28520490301a, 0x4e0000a0b004c0003182504a0000a0a004a000028030086b8d681c0460283d0193ec0ac128070460001f80700e00003a7200e0004e8d404a000468194ce064000652220281180008c028050005e4bb89b02200000c02312, 0x3f27e8ef15a06c270a5853666809020610c408c2e82504c09c14ab61780ad5f06a206a794700802e9d40b80008c020040000100e4040000c60ac1580014e4b41580000a0a41529e052000230f3054000230f50520000a0b2]
private def c_0_3 : List Nat := [0x2e4dca330f0463840b80000a508b52fb36a5ada202300001001b030e05b46cb2984a68971aee85259a1581764a56870b0f2845a17c01700000c029a285309564aee5a470c5e811660d8cd69b56887bc2b96e5f0bbc70869, 0xc023632200440f84f02eca5819b7650c01869b802c5b4241a46600705897b1d8d50a58110000100184f652c0c110170e4d15a31422800698796a2d0be00b8002b40d84e01a0340000200304413d81b290225b59814a, 0x302701b16d01cd09983442a8779a0ae826cb8cb332535a6b8b48166bc0641a00e000120d206502c00001004006044b08e1002ca4ad16d370c4c030160906919801c3bc018000020080059489c06c568070a46c40641a017, 0x22584b68e1002ca40b806232c49981de00c00001804004014030112c238400b292da038e3953410ba16480c81e7659d0f02962f9aa81600c0000b00580701c5401600000cdf01600001001005006018089611c20059495a, 0x80140101100cd1580346814584af8be606d880b331668524030000080140181100cc0da380109e38405b122be71db11c3636030b3ae327eb3858b340400180000400a0059404f616d109c06b36ab9c0600000401002803, 0x220000200300a03003184606004058e109ed1ca000e1f26e8b82e7622d71981382ce3540700000801401802018018c2303002ca19a1492eed51673302ea4fd7700e000010028036060059440a17c05998b3429203000003, 0x15813c2c013032034038911440f85e07a56c9d40502a02803d59007000008080c54d89753000f03c9900a83e0489cc078000c60500a00002827c0a00001a0a00680001a0b80c80000800da3b03002384cd0ac0163b47b858, 0x3081582a00b09e3e4dd1705dec45673303f27e8a62042ced486f8f6116be0348116a001c050740104b006a0f04c9dc0380012e0855300d00023c3980a00000c02005606004058f9374c44a63471c257d8780c6501582a19a, 0x6c605cb08e101000001804606d1c008e100ed898a95f00e000020036060059400c01c68a144293fa28c03b34292075aa01100e0000180400a03806303002ca0d14288527f451b471c270cafb0f2d1095772e317a0187fa01, 0x1803400003856d140600000401002807014584040062c6611981701d84400081b6525680c1ed6885999296b5ca4dca1942386b34f22f8016000028020060100400600e58cc23302e03b070b3300252d9480a00000801807, 0x84cbb9841400120000100400a02d940070145840300830858c0680e5dd09a1480c2dcd100c18336a025738080000140100701458405b0f00c020c216328c08c070000080080380a2c202d8796a651094d12ee8525097c168, 0x160000400a81402c0000800800d8000a0000200d809000004030022ba0200000100800d81801000010008086500040000200e018570540100000300232c01c000020080180396301458405b28010ca40484f00c002141a2, 0x1400401006010014b0b1c62ac3c068162205a198be836c5c5f6ae46bc5007e11c38ebc998136288bf9662024086143a81211060cdaae7002000018722947819b8b101a034001782ded840680001000da280c00002c028be, 0x1000401b460020000200901600c06007]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 946323 636576 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1788 70 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 636576 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,1,3,2,5,4,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 441248) = true := by decide
private def ptags_1 : List Nat := [0x5a4710005647101404728b1402728b, 0x568710005e6710005a671000566710, 0x564810005e2810005e8710005a8710, 0x5e6810005a681000566810005a4810, 0x5e2910005e8810005a881000568810, 0x5a691000566910005a491000564910, 0x5e8910005a891000568910005e6910, 0x564618005e2618005a931000569310, 0x5e6618005a661800566618005a4618, 0x5e2818005e8618005a861800568618, 0x5a681800566818005a481800564818, 0x5e8818005a881800568818005e6818, 0x566918005a491800564918005e2918, 0x5a891800568918005e6918005a6918, 0x5e9318005a931800569318005e8918, 0x566520005a452000564520005e2520, 0x5a852000568520005e6520005a6520, 0x5a472000564720005e2720005e8520, 0x568720005e6720005a672000566720, 0x564920005e2920005e8720005a8720, 0x5e6920005a692000566920005a4920, 0x569320005e8920005a892000568920, 0x564628005e2628005e9320005a9320, 0x5e6628005a662800566628005a4628, 0x5e2828005e8628005a862800568628, 0x5a682800566828005a482800564828, 0x5e8828005a882800568828005e6828, 0x5e2730005e9328005a932800569328, 0x5a673000566730005a473000564730, 0x5e8730005a873000568730005e6730, 0x569338005e9330005a933000569330, 0x5a934000569340005e9338005a9338, 0x5e9348005a934800569348005e9340, 0xa9062010a1062010990620108906201, 0x9946201089462010b9062010b106201, 0xb9462010b1462010a9462010a146201, 0xb4462010ac462010a44620109c46201, 0x9988201091882010bd862010bd46201, 0xb9882010b1882010a9882010a188201, 0xa44a20109c4a2010bd882010bd48201, 0xbd8a2010bd4a2010b44a2010ac4a201, 0xb44c2010ac4c2010a44c20109c4c201, 0xa4a220109ca22010bd8c2010bd4c201, 0xa48830109c883010bdaa2010b562201, 0xbd883010bd483010b5483010bc88301, 0xa9ca3010a1ca301099ca301091ca301, 0xb54a3010bc8a3010b9ca3010b1ca301, 0x9c8e3010ac4e30109c4e3010bd4a301, 0xbd4e3010b54e3010bc8e3010a48e301, 0xb5623010a4a230109ca23010bd8e301, 0xa20c40109a0c4010920c4010bdaa301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xbc904010a49040109c904010bc8c401, 0xbdaa4010bd904010bd504010b550401, 0xa24e50109a4e5010924e50108a4e501, 0xb44e5010ba4e5010b24e5010aa4e501, 0xbd8e5010b54e5010bc8e50109c8e501, 0xbc925010a49250109c925010b452501, 0xa4a25010bd925010bd525010b552501, 0x925060108a506010bdaa5010b562501, 0xb2506010aa506010a25060109a50601, 0xbc906010a49060109c906010ba50601, 0xb4526010bd906010bd506010b550601, 0xb5526010bc926010a49260109c92601, 0xa4a260109ca26010bd926010bd52601, 0x925070108a507010bdaa6010b562601, 0xb2507010aa507010a25070109a50701, 0xac507010a45070109c507010ba50701, 0xb5507010bc907010a49070109c90701, 0xa45270109c527010bd907010bd50701, 0xa49270109c927010b4527010ac52701, 0xbd927010bd527010b5527010bc92701, 0xbdaa7010b5627010a4a270109ca2701, 0xa49280109c928010b4528010ac52801, 0xbd928010bd528010b5528010bc92801, 0xbdaa8010b5628010a4a280109ca2801, 0xbdaa9010b5629010a4a290109ca2901, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x56c000005640000055400000334, 0x7740000059c0000059400000574, 0x7bc000007ac0000079400000784, 0x9a4000009940000089c00000894, 0xbb400000abc00000ab4000009ac, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xdd400000d0c00000cfc00000ce4, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef400000e7c00000e6c]
private def c_1_0 : List Nat := [0x52a853e5e9b8026d379b002c8ab56002e4ab562b43cab002ad581db90029814b20010b53ac5928b7127dc8288a0a0027f6418dc800f5869c2e2009fd181628322428a009ad150a85, 0xad80028ab99d2e934a4504da264934b81b2600215141455ae9a20aa614214bb6c0707eeb688002a32282229800231c1a2d1002148c3d5d5280103821e6080042d1e9549a4802714c, 0x2352974a14f908bc986880209260a57ebc8a09d6d74d1054d2141c688003d040a2aeb6a14f9bcd25e763c5ec6506c3254094142ab60042851575d32572b32ead8352691978a474c7, 0x6c570008568c10295faf07a4d5c3216e769c9c84e6d5b9d4ceb80049a44643c63ce801399d4e401040a07a4d5faf22e921fa5a72b613ae0010a3d50a7c845e4c49800850f41028d1, 0xb4cc2196a02026d76db72d582651ca3a142eb08010a14ae8a2c707b058ac360002166c289cceeba004287a6d370a2ac3f4750a7e906d2f525d898a597080317fdc42d5c6fbac8c41, 0x2ac3c15ae4eac2004287a6d370a07d575cb033dea3d27d96df66b3dc08d68b4daad76c0b586c51371034b8fb77176b800021c6496200214296fb2ccee21e55ce83f67b83e2d00d, 0xba800361a9a5d000702db7ee6004293ec76300216c748a251e8742b950283630007ec0f5b90010aab235c5bf261ea2d3e2834cb4180d97d8c00abb0ccc361699584016198cc90561, 0x7927039770007ac363aed703ef54e04eeb5d002143d61b1aae808ba0d0a8744b8dcd3813badd9fe16aed74015d49a46742d114d1e236ae8027e934888078c7bb002e90a040241524, 0xbd87d26911b091e22b983581aca8991c280067878288a5d070b69f37b7012768b3c8257b0033ce179bd002f204898301b30bc8024916018362779000d85af1125dd3813bc000f224, 0x9dd6ba0042889904f1ec09be35234257e73ae8010acf7a93eb8000f572ecab00216c2ab0f58eba31a022d23411b50a8744bc33ef4701224eec14788ae2a1400412e21e0a2ad9e70, 0x301a1dd61002b2bb2c06849ef5d002b036167f5740174790442530558003d610a54608a53caaeba31a95d050f20884a60140005208ab0f296c28b488f0482263b20435c16d753978, 0xd85a14dc7e848c25377338c56300591590d0a078f27555d76c3309606c2cf23fc26c660460886ac9b080120e805171b88e77088dcb6b1801590d3a9e41a1294bc82d3441425b65e, 0x865e8016442d72c24f0a5ed75246218c12255bdd80085b22b0281e86d854a98b8d228e5b4802a4404919c6bb639a4b1d60d093c194f685530d0825da31b63f1612d6961002b03c98, 0x605d80085b22b2b9610a13d141c0f29531637904a60d73fbc4a77a865ec08c489b08536300216c8ac0f296b9610a13d141cbb028e17a91370086391d8ce363002b01470914280812, 0xbd801581b0b4caec00b221558140f572c24f45072c6797904a60d7089feec16bd45814756e424d453472184563002b008098e5e800ac3cbc8fe1109431e804049d222dc352384429, 0x7e1d4bedb7e002c8140f58eed33be06afa1c7ad86c200b22292126be8015964b1dda66140f4c82b7bbe2292126be0021812794281476925f000ac0a810130a6e04a606a470b864c1, 0xb084eea1e9337c14468d48808ef005915931b084eea140f58db2d172d8a40c20488224c906885e8e500364e0ef7e191cae5003660e646c801581e6fbac14fc3846a4404b1802c8a5, 0x4158427750a4c5cb026cb7dd60a77b4635220236400fc2eaedde0042d90361c9a209cb0277cc6df6109dd4281e6cb45f8b1282206ec79b5c26e64a5d25b2001008592fc005910aac, 0x1149800eb77c680164b0851a2f0838010b64564d2c2130a07a914772991beeb05488090c91834e2f07bb28f250a6261e2bb340fdb6d825b9400ac87cb8120d8639401645606c3934, 0x72b460e14863d008097e2d5825c1ba39f800b257ec304add7a0e00b22b2c2146fc1c1af48d411a2707fb440085b237c281e9741e3502384de4d36a7a2ea10700216c94d52d392293, 0x1ed1d3f4837919b8d90a0001009923640164428503c1b68a2afb740d13e66d1002b2c81bb0878261cbacd104d972b460efc06cb8c8a14f970deec68802c8ac0dd84261cbab666882, 0x68a95cb60a0246822da13c6863629d120573728015885b22b588ba129925c0c884be77399b2518e2a72802c8a24f905a200b0b44281379428ec09054902800b2215a2140f229217d, 0x1cdc0121911f24c00564c21b1501c6a262a8d000101c60c285f1a0051945100059028ad0e82014fc098462b0700591592456bc8f2774c26cb2e58a83226d3243f00164429e5309b, 0x47c405f1aa342c2b328e572922a63cda705b0fbb976612e3fa0e00b22b10aad0aa3e532727b51ac524326046354db789149002b10b645680e6ec1230a99f11381d54b460054e4cad, 0x83868391a9a075eb0d9582819298900dbb4b44a6c714d5bb5cc2467bc8ce54d0020c70b736a31b62c3abc69a0028959a74b0004c232b8d002c8ac428515a1d83c29b81308cc1006b, 0x1c536341d9753a3edd052dcc26d7ba7cb8647453c6628a854001640a2b60e1a0e46a5d4d0ec7dba0a5b984daf74f970c8bba800128336331c774f002b006088953801645621428ad, 0x542d6f3730cedd464838027e949f802c8ac42d360e145686839344187471500654e172604304543397c7636da231cd30fd24971b0ea689924c000183217530059028ad838683934, 0x8d0028b3514259149019991855523551840042d92391d4191a369c399c14b1a00216c8ac0a2b43b070d07268838d5364c8f9fa266c56661e54a9878905a28c6dce6c04a64b144a2b, 0xa598512b71c4d401042e1c9549b2dd2dd12b005915104394100085b21193c9c2b1c198a53cc9800ac42d9269070a2b43b2b8580c11378d53d8536accee5f5a9ca893e6e343b25a66, 0x2148d264e3c8f12b0059159070a2b43b348d044194e8fb76571a002166b2b2349938f23c4ac0085b21fa912191d1e8af27bcae56003c1dd554500216c90a8949a9123a3cade0f7, 0x56c2c18dd8cc92567d7e20e12db33c64010a894ad129b1c1c96ef730cac01128515890d395801596442ab6160c95c2a25268cc8c9e9e2b121a7190021657199193e8a9e79330ad2b, 0x4e228ac39662dcf26131a95dce20f9992330bc4d400ac42d915a0c954cc9e8a188e528c7154ac0085b246a0e145687616dd08c663d3327a791431488daee9878928cedb8c8015964, 0x179991ec2002b10b640a4666ead0400e35070ed3a140c424ae4d352795e63256653cf2c24c4c28ae252199c40042d907a424fd1400acb20515a1d83c64110a9bc6a9d2b93030069e, 0x9c091a286610015964838515a1d8d46406089bb8822c245271234f1b5e0491b6b260932500216c84f23495848b48d3e943698b080085b22b2cb67b45a6d56bb65b5856e9844d82b5, 0xbc09260f1164640164560515ac20a868220c943880085b241c28ad0ec69c411614aa668027a711431488d848f1610015885b20515ae208c666e0801c6a0e1d61279388a92cd83ea5, 0xb91080085b225921451ea19309f11981552600216c89e4e22a35360fa96702468a1a4a00b2216808b48d04494252d0ee7448d0015885b20515ac20d05665070e93d388a18a512236, 0x42d915814568760ec20ab8a332593109171a1eaa9fee8521742800b22148504a3a893f4837119d90d140b65f2d3310800859b5ca710400216c8ac4621884df2312ea93790c8eab04, 0x9bd40004292a8a0f2b3717ce0ec4c37e3a5da2b466afd6c47ca54d002b0073500216912b005928f250038a70a28397e3200b227e0e00b22894400b2295c40042cd98400b22b48400, 0x9a40d94d00022b323391f64359003d6953b4e19014dfac80145072e9b9d8a2001083a140fd36e65ba837d212305488e4f00654d9a1a7f1e930fd2953400aca9d4c00ac0603000ac, 0x5dbb9623e51000841d9302014ba9216ceea27f288008a9349801590e211393127d640132ae13d3813853c8100a3bc92b2004293c9e00611083b190a53602f57f86945729cd65b90a, 0xa05068543b9d129a00b2051e61abd075228b7d419ff4d2eae4762163be8008573ba0d83dbaa729a002107584148cd36b21f93072644f51372151c0984660d679a00d68f88524b62a, 0x835ce88a500590462152bfee74452802c814798683afaa6c154b5b3d39dd0ab791b15600b22b028f30d5e83a91ad175e0fe0698a28dc0456c00b96f0ec463563bf4435a005910a8b, 0x5910aa50a3cc341d66c160c9b7c87d57474fb46909838181be9f002b2e65b9bb7d212305429b91c099ac912947bb8542f21ac1560042d903a14a022d2341a150d56941db1d4b05, 0xd071e7340615a9d0869c7c907091a8800420ec9a14f2051ed74982db455600210764c1483414261166bcd3e1a9913d5608054553e00994c100dc8e1ae928f880a8b6b15dbb87cab, 0x32bb0001483415f50a794a0f00d6cb7df25b31a85d8657d002c8a15080029068286ee9007a2681a558434c084791c80e0fa002b00804002b01a0d00050841d514160c9b0fc993eab, 0x551e47226e5548e6a2da39dc2e1491160b000592a94700050229a4504e2c0a3837239233511d1cd4588a66e007d3b03884454c49eec000520d05853ca507806b6574f92d98d42ec, 0x6e51cd5552dba1dc5d315766e0045240b74583a60c0ec002883c1482c183eec093d1f21bbd4dd60902dd160e98302c000a20a4160c1f76049e9767c86ef5372784534ce09c5a5371, 0xf051c4a73a5d23684928014412580798414bd4de8ee29c29ea5258384656602fcc1c813141191460002148c46005914ea700592a3470028af532092c03c1f7604e61169b828e04f, 0x8ec9657745398000605104960140dc30080991496e37409aa656000a56438a9928002414995eab813548462935044723a00510483c600dc300809914943e707647438600028808b0, 0x3243a772b003c5b6699b80202df293c5b66995800c0b0510503725ba4d1eaff4d29d0455661e9e32b86378ba687349400b051079840404c89b45d759a60f39324ee5600582882860, 0xfbb130b00a06c39749a26904fd9596e0ea12051c00eb741765600302c1441e92cca14f2945e8f40d864ac18088a494009871571841454a6815243e4ac62ba62cdc6a8c349014339, 0xa0ac0016445a2c0164a028800a2581824a7a793328e1c4215e628a18980001b0a5d2689a2ad1c0125302883ce24c07e8f0a795224a000f050f0d95d268b7075090290005107a4ae2, 0x512c24b400a071093127a71147b71261e3442d8b4e1424d24d462b20455b649a1002c893498015979a10003d470e15d388a12260b2586c504016448a440085a1d000085a14940164, 0xa21c258000dbe824f4864b1092b409fe60fa00431e93496209032b96001e3093a4ac00600f246821b4585199427d5d2687a53a4d04f17ed34573195d70c92f97035f40030079228b, 0x4d1246c2d84b64013248c1ab47a31261ce5d7fbf49e36298d5691d003eaf53230079228b512c24b4009476581340d0a3490450f63400428f47a0027a28483678d0800149845822a7, 0xea4429067ca7cf6801b3c5f4003036528420ea4476c70a429e528040a819147c9dc1000b22512800300503cfabd46a14f294036191d3c3662cd90007922143d9e1c4986cc929b48, 0x843c043058326e01442b1c1a7242402000606ca50841d488ed8e14040454afa7f0860cf94fa0048367882000146c90822f366981281d488ed8efa3d08530fd293e800d92118022a5, 0xe0080085010080164a798000080a0d82af380030374b4d8d800ac0a85400080a109341a7a4001a502ab4c6c005605834000a181448b5849680d9212503a911db1c101a79844194e, 0x1c0ccc083a73743a366634cf4987899e0edb010f9b14525b7e481c3ba916e62010003ac28c8202ab5011c9161f2daec04000a0202af30607602f80e5824c8b000524724011c13d01, 0xa737405339a478388427cad149c338c518db158905a7d642fd30d4890b002d7008010a010080028080abcc181d1b06e9689011690c981180800582d360b4000d8501015798329689, 0x79cce684f0e21114f118a4d222b010003d412ca183600009083c36011e999412d218040004004841a0f05134982d34ca0f399cd0388427a29e23149a445602000d810140e855e60c, 0x908101a010361809024883c1453a6a0e8c1230a733b9e4f5165099cd09e310e2284800914f9823c58d29160004051263a638a464f3120001001210683c144d0d8041b6634cf450, 0x53a6880a10e16c7a6967808000147108101a0103618091b28ddc1c314d16e370e000100121069080206c303c1453a686c1b661e9304a6d90082a1774dcb63d6786c0082424d10800, 0x794283a773d48e48e2231c0149c01000101400808841508bcc0200008203412423d2192b409fe6002000d802420f09004864c504f4cc00800365a660d8100121068040d862125614, 0x79024f10c9203498d30d8001002210683c144d0060d007a140240d69bc8b07b4c04400080a05405000886804000a0202a028041a0af30880536605587c22000a0202af3088329c01, 0xd05134012806d521385024150c9203498d30500004140daa410420d0042413865ec26000a009340828108341e538043612865ec26ec0e07c3600b24e8380004008841a0a268030a, 0x808849a0f068220a7984c247f8601012dc35239ba2e608a6227424a6002000a029e61104008841a0f268030a79024f51e6f431304c24835a647889a118e1158f91c13000200442, 0x251a9b0dd2482000017a432547f95cd2664f010209ad82d35c98cb6e9a91a2e18255921911a181000011fdb86a473a45c446096852cb889d0100000a650e77173711c6a010002808, 0x4931109d1d0650c08004d5e69a538b88e9364b52c01200591401100004100d40012227d6e1add26a79c2cc2734cb2c120a00164b409004d2664f7a43254043f82019113a1f596dc, 0x6ec2c126743b4d6ce1128f07cb305000031e6f1f0ecf3801e8c48d13028d0b6158f1920a00445973504a69a6470500003349993c10800682a3cde35a3422dc179f223099a848ec99, 0x202a2412031d1304a04a650e261cad014000636cce8e158a58012004acee7d6636c9a676c374980a0002214f2053d218770400002087942a69332783414043b9f62300079d8f298, 0x460b036f34d29c564764325a9600d8000335389cd94982382510871d06c01096d9a0280005034108402448fb096d83cd0e933bce165e3b2619809098000208424d2664f7a432552b, 0x9a20212f109cae00736ec2cd48d178e45cc9098000284403c613348f378e66b79a345e39173242600042126933278281a138f378287c894d436f139a6892476902801350683cd107, 0x470d052c001000027f88832421b47221266a3294184115ace67d3b9e4f43800190d1801b005914c13001fe568202018fa748e2602a090102800084202826f4864aa567f040000284, 0x2f845d6640e800028195a0a38da3ba65fc0926975961c118d190c914070000190a196cc00b884146d46844614a5a07000a177190140000810ff2b4102a220c01025967a09871b465, 0xf0000282400365a04844442a063e9d1b89835948120a4d264c21e00021e90c0200a612f40cac3a063a260a44a6a874000140cac38150da391093290a196c94a9e84699432d88619, 0x25b583c0000a0900de35a35b82f1232cbe365b1f0fd242c000683c648d80001290259a993b09586240000410820ea001b2d0f378d68d08b705e30323258a343f2d8becb7b149decd, 0x43019bc5a35968000146b3510731bc91b87e2d000f27b8316000010e83500080f4ae12f193b78f41535a651a09691419a88398de48dc3f078001d06a00101e2c0122313031d13052, 0x181917693002b2988b00005321391c909c7081270327b000741a80690210473308100d0843054a0344418400de921acfcdc30800021e0e835000884bc64e152c26412d2283351022, 0xe83500082c04d3209690d99b0628420084791c90e01e000043a0d40078b09904b48105a414b4c31102378d68d08b705e365b218bc173d930e2f045a4c7a4e51b7c323600361ac3f, 0x402650e2f17321923013d719ef87a8d87366991182b1344168a106691e8a4f11b00159622d002c9651b000021d40020b4820f32ca40966a650e2517b25103013856b9320f000021e, 0xaa21342e3ca34266b35285dc0a2d8f59e1d00004c21d06a00101e1b025a5089381104de35a35ce2f170fd647b000043a0d400203c3604b48a1080211dbc6b468bc5cc330800020d, 0xe985e90c02079827d0dcac241b000050e09468202a88192683a0d0f378dc446c0d996225b1ce472423184000f15a186c0002448fb11600ac3c00008203a8006cb43c3604b2cc27b, 0x8630d71271619c1e8c0d800021b0e8203c87049841a297a43008c13e9de36f241078001d844a008848649c6c61000de50f206095341e00074101544268363712bc83600040551032, 0x2807508554ca1da60d7a4304d2b0232424671e01918120006c3a1e941843c0004155081d8449da60423b7a18b8340f9cc6100034190c47010cada0f0003a1b0f2201908940126a84, 0x74101b09079e43609000241b0e822147b06ca0a0d3048d9a43600004aa3743878001b0e8203c5009429e47b06b4c12d207a60b012001e8b058003d218773d80002080f0551c1b, 0x34171cc2d0004a18d50212a367a001606c8478848100f864c008060846e6e900a8b510c0190b400012c0483a08851ec1b280a86ca0cd440950e0965a601e3600035a609692601e1b, 0x440c86ec1190000c744c0b40001090206c2d2a8790e1b7a4c25e2664324501b000206c2d0f1603a0d0d984a01b00004b036423c42408668b53009438dd10157e9e81b08024d5bcb8, 0x3782000846f05088d82bc80fc468948ce26100221342028000361d19035ee1279021985566825090893810e20f4c218442c618d8001d0dbc810cc2a82508127a431aa04268b63615, 0x1407400ed770747add6c1243a0000bb5dc3d0da1c70375e07400562ab6036000095894994c1602400008203a120dbc998842ab34640d7b8d82a88280dd1a61024496a7d2e051b6ee, 0x67174ee9901070186550bb9ba3d2636004006ac2c981c0002034048da0e3877794201a02984bc380200004101a024201ada031f63812670b4ba09438e03a652e4c25ed57987990c9, 0xd012100d03338047d3a471fa8309000040404068391b031f4251c03000101a0c20ca6fe4c160380000810101a0ec6c30838e008a64d4c264b00200004101a0207636838e4201ada, 0x2b165fc763cc2996810e80002080d3c01a026d46c30830e471fcce2c2601287130100c2409001e70b3b018000c32a38523a6001000080d012100d010199c128da0e38fe3b8080008, 0x2c204becc67158160004069e00d013f8b0fd68070a4ce03099b8b93102c00cd38cc25ed586074a2970b00d5aae0580c001d0f20dfa733cc2598810e801fc763cc29fa8129b2c3c00, 0xd21d1a090506106987f160160084b6cce6e37bb8140000848101a78034053097c526a032382d0e8d0490da00a2c1b9fcdb4180c001204069e00d0145006479802d06387ec25b6b9, 0x4069e00d0182c2c831c3f612db5c960fe5f66338ac0300004101a780301a02993f8b0fd81860389867099726208b9cca8e128a4749a6314825017516c2c00278c56812000040608, 0x4c9613037128e9e67f33839ba9a23b4d5e290e00002db37046126898b38165d7413c72b405800020841b6c04385c9b823093400c345667174be0b7415c72b40b0007b376b82c0002, 0xf00002db848502c6e08b71ce1d791fd03300b000385c129d9701d004160c781396d741c00174dce70b00002030102034831c46e12db5c9b822164c96016410e32192398202c0001, 0x4101801068b098298a19c0d940bd726b08b71ce1d0e80004080d09972622eb9c50000082c06020406a37090b2e43d0a794a04c0d1202822e70e85801147c9c44800179fd0330, 0x4c00cb00300004168d438b406020406972443736c308383cc9e41235c119cb42e915d00300591242d000203035430a0006e379b5dc1600004060805858301d4c8250c351e0e9920b, 0x671110e368309cc6c54801c3a0001808b8254730c0a3600005308c04a1c783a648c800012c020341841a60125343b383a0d780740003011f0fd2405800020805a1d1a090b36c3028, 0x439599c21609c54ea90f98d205a001fd03302c800025804061e20f0d3f43a0b0180a2d24408400b0a1c21cacce1098982e42d18d525000004b01601808101a5c9883afd733c4640f, 0x3996e0c2400020340d1649ca00000858b01d2826118091da1c3a0000874b00b0102030f107940b30a1c1690f232b11836d86e90ca0000080c0a500396010187883c34fd0e82c702d, 0x8382530080d0e907327f048bb04742d08a500000972030406a62e609175ff043ab1474001e0e99228000042c8c8387532094c04c1603010203428119419c442b3fa151c121a9c6ee, 0x10b590281bb185314799cc1e0004060340d07c9c1a000087532090b00c04080d2620e8c122e45044169419c0d35ca107310941192c5111d60c24000042c8c120a05a1d4c8097244, 0x2808c101a0b09030e60ea64120b01809fd1c2e8855e5a719cc0a474d18400652e10d9a5a00004480d040682c18734c43a990980c04b922338baf07ebf81e127f87ceac5280000203, 0xd914aedf359d40e462ebd520e0b006c000112075321301808101a7f9d648df39814b69a5090cd60000820a038120359c230ea64120b0186db0436e9cc0af3470a582af2386c0001, 0x2cb8ddaee659ccb6618306c000112034101a0b061cc1d4c82426ce0db2dfa5d2d3b5dc5b22b3d38100d800022406b38a008308e0362d0d800022406b38101a0b061cc1d4c84c0602, 0xea6412240c034a01b784224e59791599c2122814e29a219548e8e79abc561800004481d0980c05239201c8c704e114000112034101a0b061cc1d4c824260b0180836442b3fa145a, 0x5b707028012e43483988458caf614e03ada910fd9c122edcdfe240000c0a0805861b8830d0748efd4d1c43a00398148e9a0e80002080c23416dc1c04590c91cc1036000080c101a, 0x2c8a5a636000041a02040611a0b6e0e172830886a10da1595932587e9746cf982c18ca292d89d7a2b00004101a6d42004184682db8385ca0c22ce2ebf4be0f1d0ac0001068611a08, 0x2b3391a1b1b80870b94184434712ebcdcc3a348f5ae3a0019c1c8e1ba8dd4102bb5c740000b3804080c23416dc1c2e506110d3c1fa5f078e81e000082c30dc4686c6e992c09596f3, 0x98844060d46219224124849b10425b141a000086c308d018141a0924a65342506800020d05861b88d0d8dc10830d090561d1b1581e711d3ce4e2906800020d0402c30dc120ac3a36, 0x921181e8603a7114701384c04000082c30dc4686c6e0d6ec2c10381400972830d025325812bf5e26773230ba0f8309c1e00018098a4b03a281e00008611a0805b707028012e43483, 0xcfd84890282c888d08ce2081fb00e59edc271f6480b0000406024ca1cb0276583a16150bcc5ccfdae17420aa058000287469101000011080600008200403058611adc1c0a01b23, 0x4dad83c0e02c2c2a17730fd5ed3153d228383ec281e0001808033f44b0810285b01416c94b01d8aba3e834889912988c7060580002116e4e2723d1b96d9f0b320ba1f3b068000403, 0x42060e8f417868180e89348901a0000e16550a8dd9ae65c198b8f00d00006cb0742caa151bb35ccfd5c1703000018040b23921180e9c451c04e130900002020182d32872c09876cb, 0x4d82c30230d2d830000126ce923921180e9e0d00004030782136cb0742c2a17733f4ba1800008060f058ed6c050906936263a32c3c0e7942c301707800060f2202c76b6029f5b838, 0xd1204800614e273600dae83a00361921f3b0d80005105216c7a9c0c00006016dad82e3b1acce682d188649e8a0780006010583c5a1802b6d6c171acce68310c93d140b000081e08, 0x8a866620c0705596d299868a21a0030a701f2dae8560001808168f0781c481202c362a190603a57136926c902900008020305a3c1e05880b51ac29c0600f243e8762a0c0744d96d2]
private def c_1_1 : List Nat := [0x1db181e07091f40a1065960e8311b16ee6ba1c83401061c3d2042f150e5eec4100d800dc850c0d8ba18800060205a3c1e0712048fa0588308561ab007574c406834000303815eb5c, 0x46961960e344c0d29013d815494130900001010451a299c04d84264a03400010102d1e240686052131302c0164540a40001148401acb099601a0001808171006a896125a05111e24, 0x12264429b5516d201f512529ab01cc95b8f2a01345e30a2458e0210000404031202c2c0d0c0451a5f65838d059983c8d2901e58128c61c085092a7e85442000080c040b0b0343011, 0x1785c330ca69820cfe2f081bab32608000020826cac847a4245e2a03cb974641b0000299068451b710c89072576796ce0ba18800029946b71e44d0f04a122400004040b0b034228d, 0x58581a110fd82e41aae0c433171200002024da64420b0b034228d512c24b40a20c420cb100c1e4561cd3604200000406020b26c1a11512c24b40a20c51a3b6326694366e3c8484d, 0x7508000010102c2c8d1da6c4211a848c9adc910d890af1b00002021002c2c8d1da6d3221068446230a848eae4dae372445b159589007423d15e14153ada84f18802c956180000221, 0x46842c0cb64892a12326b7244372454da4240000406100b034233b322e80e7084c182e192f3a8480000808069b4c88416160684440c29c8906210658da76645d01ce1098305c325e, 0x73ca60800d00002024c8841616068827e8f120c6e2191b069f61410000020d089c0563600004049b088c2a123ab936b8dc159580e847a050620000808060b0b0441b3f614e53621, 0xa0004c2f1c3c862000080d332b074c2161440055dcf27e978aacd0a00144b0120000202100841616068451b710c868b6701b2e92839790785f2b8b06800010188432990d33e1257, 0x6ed4e09348f9c8c8d27820ca2336e2ec9c3e6c06800010100c40991082c2c0d08a343430a8512474092892af5c2d8ac3e07909c828170cc2ea734074a5eed2418b8a2dc6493862d7, 0x406022fa3c2016068451a170cdce690118979baea9a814c82488b6a5e04020010a649dd62734f9b09000010100c16164688042140832cbe8f1da64235091cace8170cafa430e, 0x1854247572442e2b5c57854f02a6e4a5a6d42b810000302cc2e21903cd5811b15056240603800070b8a854e131ae01c00030281e2a0500004420b0b23440140832c340495c242404, 0x1000004044302c6a144c08d37276914434000080808864c02c469b2c26458597a3c8ac1400009128f14020160001808020b0b2341a2102161960e084c0d080478ec4c9b0281d7d21, 0x10056635c159d44800008110c0b1da342d0716a6046fb7a4c05635051d414000100406044302c768d0b41d30234d820b099099586adb0d03040157f4c9cc5aae3b8b6210042de673, 0x4685a0e141687c2b0b99d1ab82b05000040101884488402260b0994302c469b1d821bc4d4685a0e2d09cca395c9a87cb70b773ac684327acc3e000080c0886058ed1a16838b530db, 0x4d82028584c8325ad20d191bcee26920d5120a0000202018110c0b1da60469b04050b09909885bc4d05031a4489144c8c706782800010180808982c2650c0b11a6c760810b789a0a, 0x1a869e4db36081dc15733f8b40800008021402218163b4685a0e982c04c142db030a72234d82132de2686c3aee7590d9a225993c8c578c04c00020080c14044302c768d0b41d3023, 0xe019dc157eb9cb81b000242832460ec34000516028000102414894d898260004005320a00020028704800080904000080802000060200a1930584c82c762346a6c2c08050502656, 0x7106ec0f417875090a0e018ec257294966782a4083a0009850080a0490436de254dddceb5d1019a25599189f170e800040404828061447c4076261c0a5361829bc42081464282c69, 0x2dae1d64027b583a000981012020e868828f1da442d0b99d42b83610000260404808060a0d1051e1d980bc4cd1850700c767e054f132ae07c001409824040a02068828f1da444cd1, 0x130e0530a0c070ec0503c562e78ae01400040494c82db25048341f00010260204868828f0f874701d0000c121f100546e1d0e80028020980c081f4206882de25075a2e298c6eb935, 0x5893c020001010260a0480c28050ea3e20de1d89894f45b0bc2d0a0e018ec250a85d70fd739700c00092d81e0b05800081304928241200010261401024141d2987de28f8806c3c3b, 0x981082070001434060000428030204c160e0b105e20d0b94c31340c814000400808281304024141d028481616208441a8f6f018303b13211e8f1178400f218b922b8d31396c54eb, 0x69922230833855d20100004060c0600004076f02800040982c280d00818040505024a63878b70ce1c3b2e04a020002c14091301400050204c04d1010000c16068000e024782c0006, 0x5004260425004000a0100402000282416080983002060181de82f]
private def chunks_1 : List Nat := c_1_0 ++ c_1_1
private theorem chk_1 : checkSymLeaf 480904 441248 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 599 45 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 441248 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 499632) = true := by decide
private def ptags_2 : List Nat := [0x56471000524710005e2710005a2710, 0x56671000526710005e4710005a4710, 0x5e2810005a2810005e6710005a6710, 0x5e4810005a48100056481000524810, 0x5e6810005a68100056681000526810, 0x56491000524910005e2910005a2910, 0x56691000526910005e4910005a4910, 0x5e921000569210005e6910005a6910, 0x5e2618005a2618005e931000569310, 0x5e4618005a46180056461800524618, 0x5e6618005a66180056661800526618, 0x524818005e2818005a281800568618, 0x526818005e4818005a481800564818, 0x568818005e6818005a681800566818, 0x524918005e2918005a2918005e8818, 0x526918005e4918005a491800564918, 0x568918005e6918005a691800566918, 0x569318005e921800569218005e8918, 0x524520005e2520005a2520005e9318, 0x526520005e4520005a452000564520, 0x568520005e6520005a652000566520, 0x524720005e2720005a2720005e8520, 0x526720005e4720005a472000564720, 0x568720005e6720005a672000566720, 0x524920005e2920005a2920005e8720, 0x526920005e4920005a492000564920, 0x568920005e6920005a692000566920, 0x569320005e922000569220005e8920, 0x524628005e2628005a2628005e9320, 0x566628005e4628005a462800564628, 0x5e862800568628005e6628005a6628, 0x56482800524828005e2828005a2828, 0x56682800526828005e4828005a4828, 0x5e882800568828005e6828005a6828, 0x5e932800569328005e922800569228, 0x56473000524730005e2730005a2730, 0x56673000526730005e4730005a4730, 0x5e873000568730005e6730005a6730, 0x5e933000569330005e923000569230, 0x5e933800569338005e923800569238, 0x5e934000569340005e924000569240, 0x5e934800569348005e924800569248, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xa9462010a1462010994620109146201, 0x9c46201094462010b9462010b146201, 0xbd462010b5062010ac462010a446201, 0xa188201099882010918820108988201, 0xa4482010b9882010b1882010a988201, 0x944a2010bd882010bd482010b508201, 0x9c8a2010ac4a2010a44a20109c4a201, 0x944c2010bd8a2010bd4a2010b50a201, 0xb50c2010ac4c2010a44c20109c4c201, 0x9ca22010bd8c2010bd4c2010b54c201, 0x9c883010ac48301094483010bdaa201, 0xbd883010bd483010b5483010b508301, 0xa9ca3010a1ca301099ca301091ca301, 0xb50a30109c8a3010b9ca3010b1ca301, 0xac4e3010a44e3010944e3010bd4a301, 0xbd4e3010b54e3010b50e30109c8e301, 0x9a0c4010920c4010bdaa30109ca2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb51040109c904010bd8c40109c8c401, 0x9ca24010bd904010bd504010b550401, 0xa24e50109a4e5010924e5010bdaa401, 0xac4e5010ba4e5010b24e5010aa4e501, 0xbd8e5010bd4e5010b50e50109c8e501, 0xb51250109c925010a45250109452501, 0xbdaa50109ca25010bd925010bd52501, 0xaa506010a25060109a5060109250601, 0xa450601094506010ba506010b250601, 0xb5506010b51060109c906010ac50601, 0x9c52601094526010bd906010bd50601, 0xbd526010b51260109c926010ac52601, 0x92507010bdaa60109ca26010bd92601, 0xb2507010aa507010a25070109a50701, 0xac507010a450701094507010ba50701, 0xbd907010bd507010b51070109c90701, 0xb51270109c927010a45270109452701, 0xbdaa70109ca27010bd527010b552701, 0xb51280109c928010a45280109c52801, 0xbdaa90109ca29010bdaa80109ca2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x84000000740000006c00000064, 0x12400000114000000940000008c, 0x174000001640000014c0000013c, 0x554000004440000033400000224, 0x594000005740000056c00000564, 0x69c00000684000006740000059c, 0x78400000774000006c4000006bc, 0x884000007bc000007ac00000794, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0x9b4000009ac000009a400000994, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xaec00000adc00000ac400000abc, 0xbd400000bcc00000bc400000bb4, 0xc2c00000c1c00000c0400000bec, 0xce400000cdc00000cd400000cc4, 0xddc00000dd400000d0c00000cfc, 0xe0c00000df400000dec00000de4, 0xe5c00000e5400000e3c00000e24, 0xeec00000e7c00000e7400000e64, 0xefc00000ef4]
private def c_2_0 : List Nat := [0x3082813702841a91548ea400c17b4ac080ea04552321000191689101534ec024920f6e6781f13ba8879025c8744484a8000d4c6508852cbb5000562cca9a700525535f002a6bea9, 0x9f040091560a4242002a487527b4d305ed1507484012144a2e1e540344e2e877b6a4089056c545410954c4e643736a4005403082427b6045d0fa9022415b1515041f06f38be64200, 0x899fa8b896a8113ad3d41cdaa007241680350c0163b346aa35aa001022516e173818a9210d4c421a960810313e2a0020f31441ed811732295e73e486a400540322d130f90a9d5131, 0x41be62e9941801400a972fd4871383fa3a000d150400683cc5148c0822226e73f51428d58eb920a481529482ac5fcba065c6a800089d482d25cf324191591d000680d310841d148c, 0x32be49041561c3510396cfd0a350148196d33935400a0054b97e7f4b3ce5676d4001c2ed6e280e12e601fce8f37c801c2837682956b2282b1802d418009041152b22c4c1ac760650, 0x15228d5101860ee685be408b4609b8e0dc2410e8e3b0b2e4c2006ab8658103fa065d463003982f9003540ce196040ff1797260c2f830800a8200d355c28a83c5222a50c2d106c1, 0x102b1f20670cb0207f40bf28c4e072d1824424415dadc2e91000548a357422030ab1f20670cb0207f40cba8ca0073b56848308020ee624bc6923bc2e4f2f99d0613259bcf6733af9, 0x30801148c89a9d5128989f0e6883f470ba006ae8440612241dccf95451c2c3b5c91000443095228d503386584c082068c0e5a304d87088b71506d1acedf0f44b11000612a451aba1, 0x2455681098aa03d2e508a9ceab46141f2ac1500054485fab0d6707f0a8010b30a31ce6100354a8202222918e173c3c0c5d308113ab460cb890412cab230701aa85f644003920a41, 0x45040ff1440d181cb430b9d072e8bc152e2a0029d5111738020ee67c87886ac55ac8a061003574220030a91507733e43c43562ad6450150000c5430a74542a0001888d5d09504090, 0xb0ed722a003545547d0950408a8a185060683b99f2161dae4a800a3cb2767f40cd907197b988bd002720c00764ac9906002242c0ca09d984009d4fcec8800223574254100a9c32c, 0x24125e0f24ea406d2b9b2452e000821a86d500018402a59cc42c616525e934a25d2df14c39a5c00f1243c174044b800923b7898401606515000206ae8455472a3861e064641dccf9, 0x2917a145200469f016319b588c40051e011a7c059aaca80000ee969340000b37ccc42cca6abe0e6779534938da0012c9f496d3540147d088054b3033e52e106ac56870f52050eeb2, 0x2e0011c727530a92622e002bd570a8e8c4ae0a80208a04c3b65b171a0d00020152cf43474bb86593b08369400a8240188965fc98be9a60148e0b27f1209280749480050381c4b901, 0x2e000fc738d97000520d0a840061a0d000b31a29690192e65f3297473ab3434001483420152ce631a030d14b480c9732f994ba39d59a620032f24692712e0066855945c69269392a, 0x599fb13454329029035912092f21b171c8f003281c3046aa95bf28269d5e65c001513f049b29651484a0657ed166978e4f72e001881029068402a2a0d20e7e2e644680039971a49a, 0x7f000a41a2e41c0cc40808054b352861ab04a48bd41359fbb606a40a15c91176fba452515fb6801575cae87a4878b540128a4444ea19799989ac5809bd2e001a31020520d0805454, 0x627258a52861ab42a4d2b1794a5e569b96a7d44a40015080a41a62040685c83819c2976d625fc34001531532a8bf830d5a4d2b174ba7d35fc002a4a291113a865e71b66998e4c2, 0x29148005239c662507079f40c8e99148007239c48a400080d0402a59d1548141d4b00d07432c8904024bc2089d1d00313922a2cca5480cb3474f12412484f21d0029393250e95c3a, 0x600342201515166103f4b1f2062900156bf2412452f2210ae4e2b000d0402a2a2ce34101d030fd0703386589752861ab04a4d285ea0a5bb4a448213c818001032a214c251ca52c2, 0x100a8a931838e8fc3a00030682015151661a5407b4304159aca49a4c271f32a399480054601c2026a93c409472af2f4a4001a08054b306069501e820acd6f80814a2b2ca2a3d4917, 0x3040b38211c8c3c794b20432085181c805a0a80020152cca8340614874064bc114e40a43c5db49a502a96b255d30d45f39c05ce5106000b8a09f8092e00502627ed2471700052, 0x8b1a8bd3c29000745241d2074000d19c7eaf4180032661f2b8a4000c1947aad1d000540c1a0ea043c448d001024539e28831e00018200d296903e0caec740023918790244a29d234, 0x2f8f832bb18000181aa40607ab42f80259023f978000c2391860f25a4b07c180d5206000030d25c2a06081128b43c0a123a4b1488e46183c9e63e138964e52000297e5f5669e3b01, 0x1f0657647233c8fe00180304052598d0f8e6858a009155a0406346078c9765200229187c899ced6d23e000685e970d0000c23919ccf05a010550245148000c10018543497148605e, 0x325c6800100c0a4834c0d0f88945c860f0f5907860001803040b32a0a88e46733c0e604b5db2e2bdb7aeadb72b7260003010068ff4883a94f90441800a45f29000be7f2f8001820, 0x28000616b5e92df0103f46c6800060806830599508ee639dada4254e4a86000101f0600c83b983447142b22a524f9103c4355b88a0300004018e6238821737d38c41cad290006020, 0x233c86806152827e577c040a12c13868ff29150001820599188ef22a0c1ccf01a09c4b2b6024054606f92e92db1a0001820599188ef22a0c06850080c9f1222588d5234003ce2a3a, 0x29229190f2ea9d213e2e80020888ac5e5c8f290005430104b2045e081d234f86045cda3d00030401a2f9fc6948238607ba7568d0003006068ff48948f44ef21a002be30060816647, 0xa3981501e358ad58b92ae69cc5703002be2a180304034d08f40c5d30399148c87c4d504b293e00c00af91cbf97cce9740b9cd69b3d9bcee70c0000b0ed725f000d07a06150c23507, 0x6b641e1da20a8015f57ad8c64ba3c35508a87068015f0312d5ec339dae540c161e83eb271365a6094a5002000af92d867395349380c0057c400c180a80c5008469f01a31e872f99, 0x32a086301a07c1a2a6cb19560f38511f86a18000683babbc572471a0032f99d2e8056f15c91c6800af90d506335e5f33a5d02ac542b78ae48e300057f35a6cde7b399d158000c1f, 0x361c0dd486e18866ff2a8026307411480147934ec7a959b111414022002bf197b9887a000307db20302cd86200afc5742060d0c28f26318ed8757160d1e21f19b65740f18d186000, 0x2e00142a2a3154015f504fcaec347172e0310057c61150307c1ad9078c6044429156733f1ea825d360da9d2b485f988d0fc06802bf152babd868e91ca8aa2c2a802bec3632722ef5, 0x3408625c07a059ecd45170015f8a954880d18018bb2e9b4fd4e3c2b15e90b363970801d55970000d184540c44974d94f482e0f1664055825b20e044bcba0081224783c001a0d4fc, 0x34002be0d8a818b89e2ede6c561341565d3699815b204074be8ca73f51e4ccf1ea54f3032e002bf79b15840c0f6c8101d343eb3c96c3669f0d000af95d868eb5ca9a49c2e8001b15, 0xb87db2cb0c8a9190e880c0c65398a19e87a3c1e6562a002bd86243d4a86000b007d960d0b81a26c9454100f03153cc9e4d630a800068a8c01a5c98c1ca4683f033220d00152268c, 0x8002bf780841dcc2a06a980d4aa5d3048c333bcc60cf6b9c854000c83cab4418002bf60b0d996162b38eed1a5bbda74d6abb5c6eb73ba0a8001015150d08a08002be10b02c01a06, 0xabac2b159ad56c200d03141e6f133abd862c9523ab85c0055d600c5cad88e49788a8002a085742000083981b071f8a9e24953019721f6cb3974307999d86c6161363ce11b8d4b337, 0x280011489671a8009e02cf0b80006818541f6c8382e3007002be0e06818541f6c8669010283cccac62b96dd40e0055d6010068194c5c183643e1807031725d97ad88eea02038015f, 0x23b0d722006802be060803a954b0687cbb79bd612f785a60330cb6c38ec49888d0bc180006819b219282954d4806802be0d03364320e080c0a05c709aa08a09fbb4aeaf61890592a, 0xa58300d79bd612f77cc2d330d7dc3dfb117fc060705834930e344b17ad84000af83a984b39b0c20002a1a1140e0057c0d57582e41a4b5b11c92f10680018065783492f106802ae28, 0x70810019769495326d0057c180d0352a96105b1407797346674a2bd06854cd795865332736000489a691a0015f03036954b081420e500057c18061015d5ec31226ad6d228002bf4a, 0x6741ceb02708fc200003011b20c02a42800d0057c18060f836954b082d8a03bcbe673468619b0ae0402002be0c0f8181b4aa58416c501de5f33a515e834218368ff348da04300876, 0x2a414b3d0f802be0661860af79b158496b60235818261fae8401f0057c18040335932c3068409760659d604e1898e8f0535f8601c180001808d90bc5c60fb08860000d020300cb6, 0x81241b2054f4c20d3d079f54f4399cd146390057c300c02019acc32bde6c56125b38ea1f812796c998bce8c71a100e5d6300057c18040335986182bde6c56125b38ead90c87dc25c, 0x6b30c3057bcd8ac24b671d56d478798cf11a104586ef11d002be18060100cd66195ef362b092d9c750fc093cd91caa03a205c3ac80390057c08066b03186182bde6c56125b38ea1f, 0x3011b20c5406a8e28228eeaeb95d3c459161b8d68c0f1b4b00605770680017531402e00af810180661b583057bcd8ac24b5b338ea1f812786039878e9164771860015f0f8300806, 0x20300d79b15843e205b41c202822b4c062401802f2b9753ac060300060080c399dda7020688000170c0300c920fc08eeb614115d4200f800300c494fd40eb7188078a60f8002e18, 0xc4e5c2a0105cc002000be840757cbe63499f1580c001a0b860080c01c1e62103bb2e27023d2181af46094406000d05c41070800006170c01018064923a04d33b9d59c030057c2e18, 0x1860192c4903680d34ec10d41039a32260d00018086a0c0316cce838a0488b78c3c861000030309a01c5c0c046c9566019962481b409c304b29d5241286fb441a59d184382c0179, 0x14099780f00030309a01c5c0c046c83caa0d0000c18184d01808d90583c1a1993c1a78760805613354282c000303011b20d0ccf0300c492768015002813f40080000c046c82c1e01, 0x170f40800af81818046c86134030082c0a0d960664e0fb14fec2094ab44e4738a2d82a287080c00060236416050080c18184d49d1ad307b84ee156703c0089881d82a000c0101806, 0x5d82d789cb9c8fa3d03002be03033600a0b2a12984763934016000181816765f13898c50580006066a308e84e5f02c00035a811b00566a2515140300044216c8140157b5e272e23, 0x58360442165830ea0f6983c000d3b8916c0f001d6567606800060600b6042cb112fa2a4d633049e0c06000075f64584eb625f15ccf0706000075f03005b04a7b84d027da282c0006, 0x5555aa154a902c0003af818020bb0d8ac7646c04d020f071502e890a9d1a5653149c30e7a185400a55352030002a054e8c0263ece2708085c00035f47898c04e26e56150000c0c01, 0xd12df0143f5143e007341c7e1a0057c153f9a95c28f80c80006c858b6134280a889a473730291d3f0b802beaf5b12c2a00af80c0c0105d856162a558e97640a8f5efa5b293b4d4e, 0x10b5996751600006c35b0ae0e1a33aa85600af80c02d82bcfe6409504c040ea550bccf1a158008e3e770800003afb6162c80b87c2ac3238fc971a83a90af459a8bd40eb0f802be19, 0x121a042ce699d43e0001a69b022690d4148e9f8d4000373068d0b71a80006016c0b032307341c34aa5b99c76f8d28bf4c2c0057c440e25be0287ea28c00003af805b0c315a289654, 0x1e000148e9f8e8002218038e6390057c061f5f0046c376192c9ec81b00006d05f1cd90b0278915e370000c021f6836056b6120a96e110d47a6a961b00006016c07c58771aad850b7, 0x6c08832301cb41a49a0c80032350c80006351e3406a0001b6032e6838694caa5b99c76f8a10bc320001805b01f5f3406c391e065cd070d19d6ef80a0be8a1f0000db03a7306848b7, 0x5b36078d04d05da4216734cea170000c021f0c8b056b61e34134288bbd554640c800075f1256160b7ac86ab48eadd707800af80c021f0c8d9864b640b09ebe160006e173b8d80003, 0x110c01c7c3ec285600af80c20d8158d9864b64039144f10c29e6cb068340003083616c176187c568985410faa6584685e2b0057d9d14041f681082b8ac000358b20407d8307c0003, 0xf07691129487102d56462ce41f0000c02d8098665a1e0ec48fa8164064000300b60120a0839a181f40864000300b603213a2cd412100682a800815b9a0f0c0fa98fb0465a241a00, 0x15959ee8d6834932d3094b43c1c94048001409518240001d7c02d8980765a147c4e0ae2b0000c02d8048426c1f0000c02d81104c321f96d0414e683868be610c80006010ce29b022, 0x6c0881c4b0cbe1442b0fcfc3e00af80caa1f00b60440e25be056822b2c5f901161b97c2b000b050337c0b000e0138c9ee2c0000c1c736834934190057c06016c0881a350c9543f3f, 0x5f19cde4d8d41d5aa22bbd67e2d03b8c6a00198fe342b0057c06d81b30c96c80713c42be6b32cea1f0000ebe0d00b6044120712c32f8412c4661f1938094e50495a7e120000ebe01, 0x9e0400003510ce84b7178c4015f01b0c021f5b036591a83a8866575bcfc5ea0998480003af805b00d0907d6c17618adc2aa5b8d4cf1a83a885e312bccc1a0001d7c42ce6b30cd475, 0x699d4240001ad9b0331411da024150859c6a405186481740c4015f018043eb606c0a58d861848c7470e90cd6a818841dae2d1e8868216b338d47840441e94642848000300b601210, 0x65a04e44a7b8b40003afaa802d8090881b0244935665456b04922d76b00120a37c32024a168006314409d89cf718800ea8026bd8620001836052c00b603eb6090c56e24681a042ce, 0x6c0c5a01c73028753f9d95c3c1d7c52224a253a06881c0000c02d8090881b02680b4388959925da0905022801c0000c240d814b002d88a204aa440f072221c0057c1b02960045b14, 0xd1e885a310f18276e60503400030083659026c048442d8382a761da44494e81a21546200af865040e7c12c5a0001805b01211036052c55070324f413e0380001d7d541206c0a5801, 0x2337dd28926b34a8be250b058001991e34b9188d00003121a1a0310000e04ac59979124c73afa2e740e0000622814b03d479d858142d730ecbeb723848000300b601b2c81048441c, 0xb36042c762b08de765f0700157b05af13970a8bc76248d0580003814b024d8bce5c041629048015f01c0a580d11048a40a9fcec04571687058aa7692490df74934240001d7c5a34, 0xe002f20201000075f09035b2166c07c42b60bb3d86d70e2c4343f1591caf1a5ccc85e170000c3876272f83800af80c1b02093642cd80f8856ccf0e1289cb05f0c4ecd70900006d9, 0xcb9c8fa3d09000075f012c42e1206ad47c188823199131112cf8f81828865440100006b10b8481a1a01360440a0e4259b14458080003afb20384a61070015f01ac5904a392b9a027, 0x118b87a02000700489454500400018082e0d0e581b0222a07da8c23a1397c1c0000c3960580081a765f3409c235707c015f018081a4a611c8ed6b68070000d0104804000e582d789, 0x40000602058180276681c960235f13818544493158fc2ac541a652cc1418007eb78700d0000c1606009d9a0725f139b0210632d004d7e83000030685c38b50133444d8abdaf1397, 0x7000060803005b01d89441500d0000ebe0b03005b04b16865863006000100e2a451120b0000ebe0600b6016765f340e561b1234181340c781e792a22498cb5630052e204500145d, 0x8527816007ebf1460f00008b06f85404b40e0000c040c04451120d0581802d8073025a5804c28160001d7c040803005b089268383a0d8312cb50107000060803005b12d8b025270a, 0x6c1dc182210b0dac4b3ab2c1800018200c016c02c442106b0d8c4d8a1dc6e0b0000c055f03005b00b11084d44f2d8360e6731d1c1a0001808100600b6019144493416130703cb50c, 0x81024b504000060600b60100c8a2241a2205acc0c000180816be040322875551188ee6792484f2b05800060b5f02019143aa25540600b616c47142cdac2106800075f05af80c01, 0x8307c000300b603b1293aa038000181abe0164361e4ef6f02495037107487120b8000c030680922277284802c8393484a8f7703c000601ac41a000400db00c0002006066402c0006, 0x250703f2d4204c29460b800060d00b61eefa098c8de717d89400020181abe0d07cad32d400b21b0264839180b3d3a2c2e1f253ddf413191bce2fb0b800060606805b01c87c0c7c09, 0x6a0381c0001451806e3783a028b2d07dca0e0000c1a020baf9664773278b70a7d1684a0001034de5b563988e1c000080c0306d7c1f2b1326520d46039002d86405c8e15733c81425, 0x64341cc14051ca5a1d0f44814000157c065a09451cb0c830113c623336215470522c84e202002be0601848940164048015f0300c2ebe0e039f41225005900e0000e56175f4504a7b, 0x809b8b2c5560048c147200400060680c055f6402b4e4623b99e4925f340b28ec2659d99511e15ef94176482800010352428730380003030342ebe0e30df00e02404dcc5560048ed8, 0x691c081a1f96e25011f1b9ba12000044421672d80a1d0dc48211021a2dc40a0000abe032d04809060b33cc4666c51c3a040000c140e5f00408165b0a862010000c040d050397c1c, 0xa416c82c35d03848d0048001a06238140ee345c0e1e090881c000d104f03011000080a072c4b422137e01c000d0300802225b11c42ce02810141287a2dc6072c4b422137e0280002, 0xcce9735a6a95500a0001834040400b600a2210ad99c470501c3a1b08025c48b71a78b01a6e8184e8f9381000060183590d08a9c864f70300004036c0040a04112d842ce038748707, 0x19814000baf804960400030060d0402ebe010208842beab2d850c36b099754aa5d329b4f0298e0f1a2b8beab5300800060d0657c16080088408be112d850d6132ea954ba65369f56, 0x8f8c8120005019440c0002408f80500012010303060060001c02080c8240006060880e000282c2a06000200605680180a000680418041430df03019818000b02030020d39b0df039, 0x823140400028020b3f004000704010160d030380605af80819585cd648d5a7937eb63237166b8fc781593d360100012030434006000480d7c0e0001c1205060340c0f9589932f2, 0x4010464002000200c038f010000208c200400050080b0c0100004175fc3804000105e2002000202ebf8e020000805afe340800010172605000041192028000403026300800]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 480904 499632 autsM_0 autsA_1 autsB_2 specs_2 [] 9 9 511 63 430 35 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 499632 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_1 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 636832) = true := by decide
private def ptags_3 : List Nat := [0x5e471000564710005e27101000f18b, 0x568710005a67100056671000526710, 0x564810005e2810005ea710005a8710, 0x5a68100056681000526810005e4810, 0x5e2910005ea810005a881000568810, 0x56691000526910005e491000564910, 0x5eb210005a891000568910005a6910, 0x5e2618005a2618005a931000569310, 0x56661800526618005e461800564618, 0x5ea618005a861800568618005a6618, 0x526818005e4818005e2818005a2818, 0x5a881800568818005a681800566818, 0x564918005e2918005a2918005ea818, 0x568918005a691800526918005e4918, 0x569318005eb218005ea918005a8918, 0x564520005e2520005a2520005a9318, 0x5a65200056652000526520005e4520, 0x5e2720005a2720005a852000568520, 0x5a2920005687200056672000526720, 0x526920005e492000564920005e2920, 0x5ea920005a89200056892000566920, 0x5a2628005a932000569320005eb220, 0x526628005e462800564628005e2628, 0x5a2828005a86280056862800566628, 0x56882800526828005e4828005e2828, 0x569328005eb228005ea828005a8828, 0x564730005e2730005a2730005a9328, 0x5a67300056673000526730005e4730, 0x5eb230005ea730005a873000568730, 0x569338005eb238005a933000569330, 0x5a934000569340005eb240005a9338, 0x8906201005a934800569348005eb248, 0xb1062010a9062010a10620109106201, 0x994620109146201089462010b906201, 0x94462010b9462010b1462010a946201, 0xb4862010ac462010a44620109c46201, 0xbd862010b5462010bd062010bcc6201, 0xb9882010b1882010a98820109188201, 0xbd882010b5482010bd082010bcc8201, 0xac4a2010a44a20109c4a2010944a201, 0xb54a2010bd0a2010bcca2010b48a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd0c2010bccc2010b48c2010ac4c201, 0xa4a220109ca22010bd8c2010b54c201, 0xbd083010bcc83010b48830109c88301, 0xa1ca301091ca3010bd883010b548301, 0xb48a3010b9ca3010b1ca3010a9ca301, 0xbd8a3010b54a3010bd0a3010bcca301, 0xb48e3010a48e30109c8e3010ac4e301, 0xbd8e3010b54e3010bd0e3010bcce301, 0x9a0c4010920c4010a4a230109ca2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd8c4010b54c4010bd0c4010bccc401, 0xbcd04010b4904010a49040109c90401, 0x924e5010bd904010b5504010bd10401, 0xb24e5010aa4e5010a24e50109a4e501, 0xbcce5010b48e5010a48e5010ba4e501, 0x94525010bd8e5010b54e5010bd0e501, 0xb5525010bcd25010b4925010ac52501, 0x925060108a506010a4a250109ca2501, 0xba506010b2506010aa506010a250601, 0xbcd06010b49060109c906010ac50601, 0x9c926010ac52601094526010b550601, 0xbd126010bcd26010b4926010a492601, 0xa4a260109ca26010bd926010b552601, 0xa25070109a507010925070108a50701, 0x9c907010ba507010b2507010aa50701, 0xbd107010bcd07010b4907010a490701, 0xb4927010a4927010bd907010b550701, 0xbd927010b5527010bd127010bcd2701, 0x9c52801094528010a4a270109ca2701, 0xbcd28010b4928010ac528010a452801, 0x9ca28010bd928010b5528010bd12801, 0x40a4a290109ca29010a4a2801, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0xa400000094000000840000006c, 0xe4000000cc000000c4000000bc, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x334000001d4000001cc000001b4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x89400000774000005fc000005ec, 0x8c4000008b4000008a40000089c, 0x9140000090c000008ec000008dc, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xabc00000ab400000a5400000a44, 0xbb400000aec00000adc00000ac4, 0xcd400000bcc00000bc400000bbc, 0xd0c00000cfc00000ce400000cdc, 0xe0c00000df400000de400000dd4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef400000e7c00000e6c]
private def c_3_0 : List Nat := [0x61ae05706868d5c23fa4a1855243e18e1ced23905af88002029361bce170d87001207e4d70e1801480a614013abc85066850a0029357b8009c30b30d20006b012600400945210080, 0x722202e074225c4e6a5462800808d12170c3630ef1110858d49adc8344e4d793f9fa2989c5225d8659103022b0c4000d064723ca126f2d40dfc6ac5001003f33ba712004046890c6, 0x8c0c8987f42455fe1b032c13e9e0e17159180020293187611dae651827d08128c001011a243720d8926b861662c480101136e6223448bcc98fe7e8a625cb8a349a1d989002008e36, 0x20313888d1230c4da4a1a2d185bb89da9d349a1c6a0238702aec191fd08bf8a81c783b48a4400808d1209b1685b870d49c4e20c44133c3596a02dc602a1a584600080a4a810cdf, 0x2d3c910006f92910894b1bc4cf855ab01c8800019568837971e4ac08a20012894caa5000400f478c423ac96a55c58010091c4c6890b7714607ebb708d71400bcbb53a68503a42b18, 0x33ccd40810aa0401794360f0958ad572bb5eafbe1d2fb2d3e000a6b03e00080c5246f383c4e2234481faedcae11a93cfb8b6132502b1946102d2b150825910974c665349acd91064, 0x6f45a586b97342013015098c2b35ea58a25c7fca401570aa25403495a22509100325943c440002ab0578742a0040468918948de7078a445290d4c946129b4e96cbe63327c1f5c241, 0x5e9a2b8000a99cc2b7980d25c8f964a254000ab86166730ade60349723e5928948002a8f1a22122000152540150100122818d4a42b700138616610100122818d22468c3440e07928, 0x469034848ca1632b588023481a42465015014a4d6d0954b25d30988aa64b11a4cd064e5880102b761d710640ae9f8a4eb7fb48862358ac400de801a1d6bd2888da35d000e078de, 0x7099d3b5401001031a949a83ebaae34a0052ae000ec5f7fb78fd5c002dccee135ca4d41f624a800806a4089929002465015ac2a65b5997cc6644e5b96a09033a938003499a0c9c4e, 0x40469034835b861659a521a9820a6a158d4fa8d489c673137d410d5884c6430912c4008042ad81447642c4009daa13800808d20690020aa45634aa65349d4ea7d46a52a1a20eb86b, 0x3d846189a18d716e5b51991be064ca888406002153022ae00100f25484551540e268187b92216067680bdc989c6995932d80301c543163a386031002c15e1daa000e904819d64400, 0x4f112642d38a780017885873c004ee793b00202954da6530011e3d436487b58802a81c0e001011a40d200c31a71adc259a55369806003ee443100469034858c89e4a9aa070190d, 0x101930d08d520267a869ee7896a6992bad521bad7a3609800c84071574008917b0f0581582bc3ca4569629a0040819a07a869ee189809cf1ec6f6f990baeb1b2f678006f2e06c36, 0x10e0560af07431ec6f28000782659b48ae565b368605d00205ab3c41891bcb81e0997ab369174a0ff28000bc6869401d6bd28091a2240020480e22f115a53c004cd96b72d3540081, 0x8d522f498a7530c34270d027d3d9dca2f72cbe4bafb31bf4cafe2a09bca120a2803560af0f1bd80a45087cb4aa05001003e2c350de00408080c9870c2414f28d5221a50449758782, 0x59911b400443103ed500205301c5484ca021502225728588023481a40080c980e029f613283a5132b10ca1100a00204b4b771084bcd222a0ca0008240cea13002000481033416344, 0x6a8ed301c683683e8637b81c6e2122904c8e0f06d5f080684a1c2400098730013000ce2412001bcb81cb88008040ca63548589a9aa3b4c0716cba1f531414fa8d489c67122e078bd, 0x122250626284f1969506808008f44c69e4a93d1a83f0d8724d7464091613e26002040d298d521301c682c4d4d51d891e4963d4361c2f5c2d0ca565d2cda2251200103298d521626a, 0x478982c85100cdf722130011eb057879262454ab43e26001d244aa0f89000023ea05a0980b01838b0578283c265682c008941942789505002e00b03001031aa40080cd04c0701529, 0x102ec4c004002c047d40c684d540e2146ac32048862f219831930d1e9ec22c4862a08e234e29c0e110020186b740a16346b1021992591eb9588474e2c96a405f9a5c8a203900007d, 0x3e898280b0885960af0f072347458d3a986f452903ead55140e800189ae9cbba6164e8000a0cf07841534040311300130851408066fb08802340b08cea9357b85c4b22605802e66b, 0x239319117359cd5273001d102023e898280b0885960af0f07234b141a813a6744b0108951e2e16846448017ab32225400320fc05545044802512c37cb91530190a43ef3418010202, 0x132c4dea15219ca06a701cd140200388d0bd1e09568d12295d3673002b5545028000492254898006b2caec480040808280b3ec6822160e2c15e1e131d11273122a55a1f088010084, 0x501403e6a424509806002050ad00300a0c0d0e02a26af5805e4c1e6e18a340b419bd1ea4281a8e714088010084450f8160054ac4140a002063402058502286440d50a160e2c15e1e, 0x88811e881d940001c088811e881d85001225484400026e2063485030440c0008892ae1c1304401490e280cebb35c8952110020102850144e0d1a680181a1c582bc2e1e930282286, 0x4605c3d26480cc3f29010023481c2818051383050a1540614a44283588080861596620e5319d0ca7c52b9db01203a6944421400100db8911ce8007243cc663003c99c520d268a400, 0x2000100874618854e1ba136ea2800615300d582bd181e15242e81fbaca4660a00202c36b9fd2e95789f5de7b3bb65d867747a0a80c008d20405068981b0a28682601a2b0e2c15e0a, 0xf8a59e83002008e3e739e8000a140a000289d5c0542800200907a14103074ea60fdc26340b29928f1e80d8f09239516a28000ed1081000ab086300200918626d31c34f315449d52, 0x401207e7a946125883972d66255994cc9e00400a1a0f424136f34ea60fcf41740b29923d592d4aa2800200904dbcd3a983f3d60ef57bc25f2fb7ebfa0d644f93e024cb05785c2e00, 0x3d56902ca648f564b52aa1c0080010a0762b683d0904d1ac41f527931f9f66c5cc24b464743947e6c00018502800200503b15b41e84d1ade7074e93c9a987e27a3ea803064245000, 0xaa00cd800010a2af58361f5128c43564546c00202af8695a62500d46230007dabd6306ef31a19188706a6112004055eb0d07a135de87a6542a353273e0fb27931f8fa00401207f5b, 0x741f9f05e00202af5801226572840a3ea81c01a6172481fe19c2e5779a10ea21a8764f26561f8bcfb2f0010161a581a952b942051ec1aa00d12004000851573652e952b942051ec1, 0xe4c25d2c942051e90002011349435329c33a7bd2a22aa94924a4e3e1ed18e133a82a81c01a62224123b5d1800401dc9111949a91800400091357ac1790d5915341e87d268d64f26, 0x2d1dc0080240fd766c00008d8892f231205e002012128964ba602a683d30c17bce0c764f4800100909d4ed033d47cfaa81ca02628448c338689458dd186b4748001003fc2b413061, 0x7000bc6cc2a60388f440097604582bc3c7356aa8427300178d86fc2a6038025d8115eb00f291806a39b80e600401b30a1c944b25d3030b01761f14a0cee047b91d60af7307942ad, 0x4507c64d47011c94002f1b30ad04c1bc380e06ac15e1e5082d48623987d5aaa2d038005e36615301c37b400477479ccc324929f0f60e02318ba3c673e566c53512a220e002c15e0e, 0x4487006986f9209ac68b0e01c00a4a81735401a2400bb45810f6004003a934ca753ea35227218bcb057d503ca033aec904a3987d6c934a9dc7877002e168463b8015aaa2d1cc0080, 0x9a76572847a20420e00280ee5a3da753a004003aae5e4c22c906c631dd40385680101540100d12df0a8e22d27268e0006776bb8d07700200bc0207526994ea7d46a44e3b9eccea0, 0xb0d2e94ad58d50387b4c0fc1c0040586974a95aa6501347a2042b100202c34ba55e2d73fbbcfa7b3bb65dae89d3dac15e1e0587c642979ab400801f985a09d00178040eabab438a9, 0x35b94f468722883a8e5281dcec72c0f59ec9300406124880ac600052a5cb0a5002001c022f2ed167b3687160af530983d3f05aaa7c1f9ecec4c00400fcb28508870bc0040008bc0e, 0x184ae50815cb064414529b490a669b388e3e06381e04c488c54a005307532a221a9800a34d1154c004003a44e1729e8d0d3511143a9ac315062a5000384c50aa00806141020582b9, 0x100d82c723ad572675e4887e140eaa134762f959bccc2903cce0007098a1540100c283095ca102b952ae0da2272b2992681eb9144c70382c60008240cecb8002001c26285500403, 0x69a70245684364a46621801000e13142a802018c0b32b9420572c11f8517022653247ac723ad4ce99539588676383759a511b1921236002001c302ccae50265c08994c91ea04a154, 0x11801003607098a1540100c605995ca102b960c887e144ca9d1a22118f550c72191c4400400d81c2628550040318166572840ae583221f851948e1110c8e3e7013062fa4888800cf, 0x501dc460040072a814a552c047b429dc90c61c0880080070084c142855006301f966452b9420582b91b0883a8e1191c7ce063930723193a4428000ea699ed34e040ac456c378cc52, 0x400501c110ea7c3886ac566454aa59dcd08b150c490e41b01c8e970380220e7891946c00530c1a6310007534a62bb39b00f1800022310ac9a4e7e130010014a552d0c0e101ac44bb, 0x130ce166d24410b8de4f869bf013ba9898d303801000e08870294aa58740e0f42a48903803801000e08d50040303b7c3014448710d58acc8a954b150ea17202403df2523e4201e00, 0x42a2c7f4aa59210c1f353201c004a2b83e0700038053aa4d5ec22012008000e010510c23ac0444c07ac88866b8151b6160200200294aa5a181c02ac4882359aa070060753a78442a, 0x404a0021c0397a589d974c2df05b5dbada070061d4077038030e8001215163fa521a974c2453a9e4da8c2ea44027105965b0383a043226321647904b162aac4900432ab008030e80, 0x681bd80290fa0c8e0e5803c3caf0280148a13983c000406c381c004061c0ebbb15aef163b65dec976b2dd2cd67b45a40a7b56ac15e6d0f02d541f028030e028cda960af028140187, 0x7b1cf04b862d1ac2c0200004341e45d684b07801018702d2a974ca753ea3522701d766b2400438a0582bc3c4a3987d6c934a8f17cb4230380080c381d772800872592e02922606b, 0x9ecfa7e24363444ab3038030e800221a773d9f4fc486c37ad97447028030e800100438075d81694a0a5920d74c6853a9f51a91381c0406d560d560b32e532a2d07cd4965b3012a4c, 0x601a9c007071241ebe212f5ba37070010187008700e0e2b25808869dcf67d3f121b0de6a7023c4e397883c1e002e8bc1e004061c08869dcf67d3f121b1a4b4138380080c38110d3b, 0x47b001cd423b80994408ad073278ea445f1e0700101870221a773d9f4fe8142360901cd43791dc04ca2300021c4795ca6b3938dd231c8f0b422004061c0404434ee7b3e9f890d86f, 0x7274de010e23c8e57702cc98531bc9e389116c781c004061c08869dcf67d3f120393a6c37804388f07b508ee0260e64f1d488be3c0f002030e04434ee7b3e9fd028424361bc021c, 0x76bb8d0040061d1e88108100187400043804434ed1e889ecfa7e6c12340de0507ad11c0e6a1a80ee02b25936210f2bd1a0d128dde0ff0b0040080c38110d3b9ecfa7e6c0283d6824, 0x458fd0d58ac8a6954b944b65f319912083339a4d66d372dce00b123143a7205002000587008103885458fd0d58ac8a6954b2411cf2cf629c84aa8558740a00c3aa42604944ad405a, 0x3bd290d4b94564912d97cc66405642508e7904b15243c44ad71655998040080c3804081c42a2c7e863b815daee039a63015193b00a00c3a19daee34ba1d432038010187008103885, 0x109325c660401c00400070e023cd2a96471da803954433a5be3301b0878822581d3020912a1a67206801004820b840e0000bb5dc69342fd783b028030e8001006b0040e215163f, 0x702024df908681c0000e1d0c9810562b22a6da72449f4d2a0d25f4f34c20566c03800800080b0ea00e016954b432fd14ba1d8248e795927c1a3a03a613420541c99e0e4f374300d, 0x683890111981dc30b310aa48cbb9494b7733e231af0e238340187503a42b26939f82200c3a80380e078753e9a2303801874f264880f0061c020243280389810562b22a130cd38db, 0x69ae0dac4049c9500f002030e01a552c1a77430cdc24823931750a0756009590e0a9300f910c01e00c3a00034aa5a1840d01502a49253e0380001680ac140a0061c028002d2a9686, 0xa521a974c02836f583a75ef08047c5f2a815bee02fd7f028030e8000834ef4aa5a1866e12403c400e94828d50e4603400800080b0e0f4252a960d3ba1866e12401038a64c2d6443b, 0x4001657289dcf67cefa203a8343070030e80008084c0577a74081c4c4ae5081ac02d0e483d3856a352a3ea4d277d9fc1ac76f9e4125a7228dd46907000058702020e2a8068010187, 0x501870101416049587250810700f0c989103d6a1163ae412a64d2a0ac724cb3c20d830999ea0e0061c041c0412d3411002000a471f2e81e00c38040481aa30406788c80c0187, 0x12001eb50287012ba639e010111f92146e434820018701200380f5a81416790484972bf088fc90a3721a41200c3809000505824f21c090fc90a3721a02400c38701c054c298b212, 0x918180080c3d2c0cb1a54ac0728018001c05030140001c38184050018180001070141e08408ec40b2480a014b70b81c0a0000a030e0f070156a082823d200ac315706b2278200187, 0xac01b0c86030030e0301200081cac4884c06436180f5c8240d706e04131380967820018704a3420198382400051b8ba0e090061dfd01488200005653247a07000140359190cc522a, 0xa030e04aa0200d7ac1bbc157b31df1e87dbe8d6fd80bf8100003c3a0002067781038084c122a8864081c7ee11abea4d273f1fdf60d5cc24b40c7547cc00a0000d0187020701098, 0xaa072b93e4c50011421ad124d27781f8191e05000d62070a18b2080061c02800200e9d4cc19207ee13d01a76814781e7b541acfa4d27a01fa85448dc781806000100a83c20180003, 0x390003036180c000561d0c0e000330e1c06800158705a3c180005005020b0001802050208064330fc081400c38100383030284063680180080c381006010353a993b40a3c0f3d, 0xa01c022b00800100f7805000070681ab80f000200e011a820000a0381c000f0261c0203040200012068193813000400611071e8240007810066b088001e0407164200006819300f, 0x80008130082812010001c100f7e01c00050981015871b8651a070000c100f7f010000302038b0030000c20117380c00020200c14010983c107935025fc03000040c11019d00200, 0x10070e0a4700400010204c36010000408051c808000107821fa010001c027500800021201b4c0200008300c1006a9802000082d7201000040478]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 946323 636832 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 327 47 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 636832 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 1300400) = true := by decide
private def ptags_4 : List Nat := [0x56671000526710005e4710005e2710, 0x5ec710005aa710005e6710005a6710, 0x5e48100056481000524810005e2810, 0x5e6810005a68100056681000526810, 0x524910005e2910005ec810005aa810, 0x56691000526910005e491000564910, 0x569210005aa910005e6910005a6910, 0x5a2618005ed310005ab31000569310, 0x5e46180056461800524618005e2618, 0x5e6618005a66180056661800526618, 0x5e2818005a2818005ec618005aa618, 0x526818005e48180056481800524818, 0x5aa818005e6818005a681800566818, 0x5e491800564918005e2918005a2918, 0x5e6918005a69180056691800526918, 0x569218005ed118005ec918005aa918, 0x5a2520005ed318005ab31800569318, 0x526520005e452000564520005e2520, 0x5e472000564720005e2720005a2720, 0x564920005e2920005a2920005e6720, 0x5ed120005e692000526920005e4920, 0x5a2628005ab3200056932000569220, 0x5e46280056462800524628005e2628, 0x5e6628005a66280056662800526628, 0x5e2828005a2828005ec628005aa628, 0x526828005e48280056482800524828, 0x5ec828005aa828005e6828005a6828, 0x5ab3280056932800569228005ed128, 0x5e4730005e2730005a2730005ed328, 0x5aa730005e6730005a673000566730, 0x56933000569230005ed130005ec730, 0x5ab338005ed138005ed330005ab330, 0x5ab34000569240005ed140005ed338, 0x56934800569248005ed148005ed340, 0x910620108906201005ed348005ab348, 0xb9062010b1062010a9062010a106201, 0xa946201099462010914620108946201, 0x9c46201094462010b9462010b146201, 0xb5062010b4862010ac462010a446201, 0xb188201099882010918820108988201, 0xbd482010b5082010b4882010b988201, 0xac4a2010a44a20109c4a2010944a201, 0x944c2010bd4a2010b50a2010b48a201, 0xb48c2010ac4c2010a44c20109c4c201, 0xb5083010b48830109ca22010bd4c201, 0xb1ca3010a9ca301099ca3010bd48301, 0x944e3010bd0a3010b48a3010b9ca301, 0x9c8e3010ac4e3010a44e30109c4e301, 0x9a0c40109ca23010bd4e3010b48e301, 0xb48c4010ba0c4010b20c4010a20c401, 0x9c904010bd4c4010bd0c4010b50c401, 0x9a4e5010bd504010bd104010b490401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xac525010a45250109c525010b48e501, 0xbd525010bd125010b5125010b492501, 0x9a506010925060108a5060109ca2501, 0xba506010b2506010aa506010a250601, 0x9c906010a45060109c5060109450601, 0x9c52601094526010bd506010b490601, 0xb5126010b4926010ac526010a452601, 0x925070109ca26010bd526010bd12601, 0x94507010ba507010b25070109a50701, 0xbd507010b49070109c9070109c50701, 0x9ca27010bd527010b49270109c92701, 0xb5128010b49280109c9280109c52801, 0x9ca290109ca28010bd528010bd12801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x114000000c4000000b40000009c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x1dc000001d4000001cc000001c4, 0x5540000033400000204000001f4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x774000005e4000005dc000005d4, 0x7bc000007ac0000079400000784, 0x8ac000008a40000089c00000894, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0xac400000abc00000ab400000994, 0xbc400000bb400000aec00000adc, 0xc0400000bec00000bd400000bcc, 0xcfc00000cec00000cd400000c14, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xf3400000f1c00000f0c00000efc, 0xf9c00000f8400000f6400000f4c, 0xfa4]
private def c_4_0 : List Nat := [0x76b5cbad600359d8ee6c17a9e005652290009ba966e00964e2920084a2e70008c4aebe0109cb0004f1b04d201300462572c9c524020922929a601002414221048029f4900825ee01, 0x9642a1731a5d81bd339ec3295629fcd285639b50ec937a25968f66a4359aed80c2215eed3db5800ee6c16db000962c94cadb3b5ddcd82f35c012c0aa1d5eed3db5c01087635a9e87, 0xa140e7e00412160f420025d8616060f067029f8009e863d164e6d85cccd863c218a1c1364283d089f67958aece5a0c0600047a548936000e048ef99801c6c627360011a8cb5c0149, 0x5c4d81030004e09e30048d90d47a152db016102ca6c1fa78028503a5802704f4335e371c8e8c18ea19fd1e84d87b1c86000062c8341f083d40cb933d128e0052aa4db44004fc702f, 0x27a198ea1afcfe8f42a5b61ec165906820e07a9da7e009c13d42c7430da7d474152db0f60b2c83410703d4ed5f004b0610ca7802704f180d8134f639e8b2d85c9ce954ca6d38c62b, 0x6cddc00063fbd5a0f6691a6ec009c4b65cb2afab54c165018092b97f5d2ea00015cee8003a5c96173001f8f47479dc8007a3f2b6be00965249e904331e7f479ed09b0f63952c0138, 0x7d64ad53058c0b9041d1fd7700526592d9713d2086bb4c961349bcd6ec003d1cd725c7785964b00fac00149964b65d750d5d9737779de0fd76002b1de16bc002585ca23742c71, 0x526590a85c325b2e3daba9ea82db74e05e37dd8fed37b9a9c08944369b4005c3486b76004b03a1c5953c01499642a1686278d9214f96cba97760facabe1677dde64b09a4de6b4b, 0x9ecfa150b8653c2aae539754c1e0c5e5a0ef3b1f9ece4415e8012ca4c2a170c96cba7b3e6d2be9eae539694add0a9755a1e0c5e5c0d9bd1c5ecd33fb68002b34a56f400270d51f79, 0x33d4a42f650e4ca6e70b7110520036d76880b8e5b8aa5b1c072001116976ca003d598fa2b9d1967b78b28a452004e2886783a08c8f6969265d7c004e14aa9225ec012ca4b69e6ac, 0x9c1fce6d29e911230a9f42e270e8944198009c4ba012d40911a4bb00006708c4f2c83ea2275eca4e47b9d0b82403401947f39b495c440eabd505b2900002b20fa8af69e46042f8d3, 0x14803382733019427b1265d2d22255e2646980976cc004e09d427b1265d2da538e9d07a68429898199084eb54f95de20000ce1c8f7012ecfe7366349ed3d8a111829115cf99800, 0x2b00110877ea1c00e4311e802dc8318416afbe801c801693546a5c1eb720c66600007a894d3f42a3d000059af47d21065065b3006e1534abd28d52da50000c78df000cd412160ef1, 0x513912cd7d340d2cc0005436fe0d80002839c419b87035a99f644beb192800369c54c830014802cc47a82f8e47b9e8fc023cbcd5a064a300c57d43c15b683051959ea36a158d0c4, 0x7b808115f66349704e1ab1930321db81ea776600002e4afbde7094662b4e71daacba5a448e5518d1ba998ea1528cc6998007bb90eecc66001c87e7bc00e6019c21e0a1b579f15cf0, 0x4480a04d33520cac935c09cec003e9d9e4cb2840d12f5681a8ac0000ce0a4560fb30197c09139ece381924115fa54b9a72d3253a9b4c8cc6a371c8eab4faf257854a4000f80670e4, 0xd800221b8304400010fac8a53806049b07656a0c107269cba3b5596c72a8648dd4ea1528cc68240000ac8a4fb7b009a6835c0d53043212d5844b41800035f59030faf26594206f4, 0x650906110014803380fac824e47bd7c04086c04437764a0b59e8e421ac68a86098c5d0704000aa50673d1fc0a1aa35822d1680002b29c245309a2110570c14a1106eb47a1545ccf, 0x3f049f6f6be8f4360031b9864695b048000800ce1640208b92bea00593922d22202c001100ac8a5764a0b424cf0a82de80b005d802b20414a70e416d7d9ea06c1ac88a80900002b2, 0x1e8f4007035b51f6661e800021017bd5123b5b0b55344383706a0033b70726e16800041b06509f61b004000338721cc3695691387aa0831f9e6c07dbe9081b0039002919c1111ea0, 0xda5d23386c3d89c8f20dc98e101abd60e891d991b8f25b1bcc2db5505c82007b0052e9103401f635721cc54ac20aa4b8ca5707534af14904006d1ea1d13056dbd5a068208020cdc, 0xe80016060400670910da5c83361ab92e70039ab0485f501f824a92e3295c1d4d2bc521b0013888d22f80003389b20a84271a80020019c0d5a44450161cc272fad84e00008201606, 0x31483a350e800033d9f3d9042b725c8fc6260bf9e63d1b94048b51a80003380ddda150b0ecb65c0b030226473104d18e8f9a8409d377abda846c0626c5e2d1c860dca80e8021858, 0x45a390c1b9502d00006712d973da150b9ec3a7d10410ae24e489dd1fc3d608f400e400c562c411e9c5a9172e0f40037280d51c240aab082001b9416a350000670080dde6ec0b, 0x7b928fe7705ad9202816800100105b4dee11080741867a202c0138a141dec64bca443a00041480338058183776bcbd83aa0224b65c3d991ce68c79a842846c9bbd4182d1f8bd360b, 0x6c28cf0f27157cfc0e79b10b4486e81c012ca4c2a170c96cba7b3e57aa07ad830dd8fe787f90400827bc18fe6bbb0f4012ca4c2a170c96cba7b3e6b52db4f3bd2bd507d2f36104e4, 0x5082c7a00723dce62d004b292d6a5c2a173d864fa5b2e169069eae5381eec480f5e5ec2b1ea71b8d138811bab62d095e607004b14cad2e92001499653d4eae96cb8fe497bbfd0407, 0x69904ce5aa102db07231001429000b4dee48488b01351a816800642cd409151618bc48e524000662873120005400b4dee4596cba69359b99c8ecd42a0a0e41005240ed6a5928e67f, 0x512c83e660000818f866a08cc0000b91ee4d33400044c3a2789a00251cd3a66000189a774f93401490398a150b86c3dad4b168f62264698f4012ca4b580f32a5cb65d349acdc5a3d, 0xa6d38d0452c9918e07004b2934aa65369c6872084f4966c19856089b1a0012ca4d2a994da720858d84b080cd36041a000019c1509b2e96915a66626401020659031f0fb411980066, 0x864f61d1096cfa5d239292a24d37bc4d046252c9e2928954a482003391d9a620042403322092a5d4a96d308b4d4b538422c72104012298b787a006b01c0e00a4cb29607310f6954c, 0x8e989c86b264017877123cc820036091e6c83f1ac006235930d82f66c1d0a62002cd864336001f0bc179ac012392a08c44c802f1022f7d98800cd17a324e62000047b09851521641, 0x7cce5593b23ce896bd5f9088e0065ad4464700006703d20934a8662534c8a4778830cea520802704523ca9baa5350320f2392c9e512923800023d20a2d23198d1508b1b69a5a384a, 0x8bbc8b83500020a4019c4a88f4283b6247252634e8927944a498009c1fd032e804b4053c9b2a676589cce97a4221ad57e4b260000338065114aa9bda49a73c9b2805e7f409e4b100, 0x281f452b77416c6a007932d12508194000019c509b107699925a919742af22c249ca170347c3a2112898d64eac2e159c04b7fb083029578d400803c3e9964b25801a6358abfe2c78, 0x8d881ae2900020a4019c040983533b4cfe81803e5eb744136052f244a2208db328a400019c34cff2e96cd9027814afd6e2c370e4520000ce285076c48e4a353fa04f32e7a92e5b36, 0x94c5a55172580142909c1fd032e804b4e83585026170c1a802712e96af5ae288dbce391d1a800823d0402c52e47bdd0fe81800a400082900670295903284d83b2b4e52e8ecb63936, 0x1230586432b00273382fcf247259dce8a024799dc507e4c361406307b49ea192b0024e97280006aa1484e25a91974287e09a8c2e1d508848e4b128992ce8246093000ac93ca22915, 0xe2655c250e0015e9a1309800011ece09e86990c25a91970d813349acdd60c7a3d09b0f6390a4003d00ce0822948284b43526158e6098eb5e391b008027a569f5028343a2d1a9074, 0x9fce10c1f9b130541209002715f3f07de73620ae4f2067b3482412004e1221c0fcda7b3f435e0984399b0c98009c13d208650104beb924dd1764c001b4b8d9a20588200592615a26, 0x85c3a2112899c5ba5c8bab24f148ac5898009ecfe704f432443812481066c1e578a0fcf3121ed8650570f1c00d73c8e4a0d00219b13307b0c7828700a0002a21ccd864100071233d, 0x8007a01434e09e299ecfc1a36854f9210b91c324b2d874ba21128992eef750d0adb0f63cae4985c6cd102c0d004e2150b864f67c2b4a93172067ab40d22b00246a3509c4b65d0a, 0xf8408f0714802594903a44da4506871c8f73f86cbed25c24054d8500641ef5701dc2600a4cb01a0748b5e371c00c863e0100526580748b5e371c00c763d20068007a0106c625613, 0xf2bd56a42315452c93d9f1e60b005c8c2d5148029336500a82600965240e0d0e2448a13320a542520587c21073391c1600a4cb01a07489927b40a0d0e8b46a411438482e240a40b, 0x7706210155625c4428001f0f6f312002932c03834393d4882d0c4f094fd20419b07850af4d1f9e624618f1c00f198c5ec7f3c3f01600a4cb00e0d0e24416d3251fc365f48284d613, 0x6aada26d3c2e032003096d740d004b15ced7605c1600a4c2a1607004b0034996cc25d2f00802580706870020b142bd342476ab82f080a2b12e230080258010581c1a1ca7a655c24, 0x1400258af559783200a4cb002454828490605b1d4ee5a7e0e05cdf068025949122ba9e910e26846c31310a6c1f05865c00f6c035564536a85745c0580292429b07c474f0b86474f0, 0x83064000c74d081a0000d2658245753e18074d02de62661900fa1c9e83432b601af850a12a12990d328cfdd60300006590c038915d4f05bcc4c9a6183432b64b1f4eed31c4cdd686, 0xf4d9400d2a1118eaa2ead80806613dc1404001047c0a004b003498601c38245753d340b563ccfa266180c3f36501501a19050b98ae16785c2855843bca486018001adf748dc2c34, 0x79895861c0f37dd60b3f281de4e05800034950b908a2f4b02c012c79ab006af021f816e4790302adf02000032c564300e120b3ac160096524030c0380d5f4f4cab9e62561901581c, 0x434fdde7e020025801a482c090c0380d5f4f57265e62561ab02a38772409e0400524032c023cd590c0387006af0f02c2aee791f940542f9686a0b004b00349024300e0357d3d5c99, 0x1936020ea26bdc36790700292014b2408a1200006932c8601c38035787a6d4f5726408226190c9e124803400019600d5f4f574300e990208986250e3b1dc1805802593d7982c08eb, 0x6190c160d090388a66699280600a4806580357d3d5d0c03a640822618941cc40e07a6c430902c1a42292d4aa5751838012c00d2618070e00d5e1e9b53d5c990208986430902c1a0e, 0xa480e5845020c2c007252e5af1b8e47a412292498a03884068789805800072c00d263b618e35e36070000692453334c94040000618070180c014900cb0380357d3c3c99574d80822, 0x4b29201018101a0e5907e6c3f5c9cc0cc77a8401a009603434b20700006012c9918e0b0000c0349961140830b05a00e4a5c82ec5691fd8e6d640fd956566068100016b38340001, 0x9314008733fb1c1ab20f818213680c1c342703000195e068029203965a2c004b15a6c764b2d98160d698b4fe2c413d81cb206009f6020052402d30f81821367a8ed12395b370de0e, 0x9249aad6a2855ed758b6566db5ab756edf5cb85740c0d69ae47108b8869640200004072c021658e0d5907c21448399c1a0001cb292010135e371c8f4824556abd62b35aadd72bb24, 0x80e5804015563a07aa472c11b1854dae68a902ea002005240203960100430040b66c062f84540101006da61d0619e88020000e927224a800c0001d24032cb4009af1b8e47a4122, 0x2534c16000100c0ea12d1cc16000401c0e00034b2c008000065802018c00c0850968e606004b00601a481860452534c1000960080601a48c23b1c8db5c1268228180002090100149, 0x14b018d78dc723d20914924c501c421140d503bc3cb14d08c1a000081c0658393481a0000d240607034b01604109e826d76346c1f1c8f482452493404a08a99830000103d241645, 0x4a841a0a2212570050052408010380ca80d1f8158c58392e00a000700a92010202c8a54068fe6c1e5583163690798d70057a8f0a6b6621780a00034b2d00e000069203038100c0b, 0xb3018000705526ca07000200207b201c000aa4822c608000041007b10200001075a414000280692040580c0f2c0335d311b1e472111e1c480a12292498020001808080b00d240e05, 0x18140401598040001020fc020001524a8020001416041c01400050102ca20300004060204808000602d9c0a0002cb164050001e5806]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 480904 1300400 autsM_0 autsA_1 autsB_4 specs_4 [] 9 9 511 63 281 39 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1300400 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_1 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1374880) = true := by decide
private def ptags_5 : List Nat := [0x564710005e27101801b38b1001718b, 0x568710005a671000526710005a4710, 0x564810005e2810005ec710005e8710, 0x568810005a681000526810005a4810, 0x564910005e2910005ec810005e8810, 0x568910005a691000526910005a4910, 0x5a9310005ab210005ec910005e8910, 0x526618005a4618005e2618005ed410, 0x5aa618005e861800568618005a6618, 0x5a481800564818005e2818005ec618, 0x5e881800568818005a681800526818, 0x5a491800564918005e2918005ec818, 0x5e891800568918005a691800526918, 0x5a9318005ab218005ec918005aa918, 0x564520005e2520005ed418005ab418, 0x568520005a652000526520005a4520, 0x5e2720005ec520005aa520005e8520, 0x568720005a6720005a472000564720, 0x564920005e2920005ec720005e8720, 0x5e8920005a692000526920005a4920, 0x5a9320005ab220005ec920005aa920, 0x564628005e2628005ed420005ab420, 0x568628005a662800526628005a4628, 0x5ec628005aa628005e8628005a8628, 0x5a682800526828005a4828005e2828, 0x5ec828005aa828005e882800568828, 0x5ed428005ab428005a9328005ab228, 0x526730005a473000564730005e2730, 0x5aa730005e873000568730005a6730, 0x5ed430005a9330005ab230005ec730, 0x5a9340005ab240005a9338005ab238, 0x5a9348005ab248005ed440005ab440, 0x990620108906201005ed448005ab448, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620108946201, 0xac462010a4462010b9462010b146201, 0xa9882010a188201099882010b446201, 0xbd482010bc882010b9882010b188201, 0xb44a2010ac4a2010a44a20109c4a201, 0x9c4c2010bd4a2010bcca2010bc8a201, 0xbccc2010b44c2010ac4c2010a44c201, 0xace22010a4a220109ca22010bd4c201, 0xbd483010bc883010a48830109c88301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd4a3010bc8a3010a48a3010b9ca301, 0xa48e3010b44e3010ac4e3010a44e301, 0xace23010a4a230109ca23010bd4e301, 0xa20c40109a0c4010bd663010bce4301, 0xa48c4010ba0c4010b20c4010aa0c401, 0xbc904010a49040109c904010bc8c401, 0xace240109ca24010bd504010acd0401, 0xa24e50109a4e5010bd664010bce4401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xac525010a4525010bd4e5010bc8e501, 0xbd525010bcd25010bc925010a492501, 0xbd665010bce45010ace25010a4a2501, 0xb2506010aa506010a25060109a50601, 0xa4526010bd506010bc906010ba50601, 0xbcd26010acd26010a4926010b452601, 0xace26010a4a260109ca26010bd52601, 0xa25070109a507010bd666010bce4601, 0x9c507010ba507010b2507010aa50701, 0xbcd07010bc907010b4507010a450701, 0x9ca27010b4527010a4527010bd50701, 0xbd667010bce47010ace27010a4a2701, 0xa4a28010bd528010bcd28010a452801, 0x9ca29010bd668010bce48010ace2801, 0xbd669010bce49010ace29010a4a2901, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x56c000005640000055400000334, 0x6740000059c0000059400000574, 0x9a400000994000007740000067c, 0x9e4000009cc000009b4000009ac, 0xa2c00000a1c000009fc000009f4, 0xa6c00000a5c00000a5400000a44, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xefc00000ef4]
private def c_5_0 : List Nat := [0x36b0d2c1104bd2360053b75ba00351b1bea70000e22834180006a70980006a605802573e09c86360305bdc06009546d2c880f46c001395c8a423b2234e4200a3486362e2584d1013, 0x91164c0f110a1c7a4362b1400034aa8c7a432bb35864f3439244000187138dd34a6e42de353400c088237800034e374d28988ca252448da8e4259703b8b721001b0c0d04b0264200, 0x219113f0204164000934964b6f177180da9f81020b2006f07244951e8fd9acb1db4ca4e4311918cc6001a9a00682020d2592dbc4f0607127c220e7e48800696f071c06c680199ead, 0x2240204084a1b8e4c44e800ce6464b24009d4f85010d14e80006951fa9da0096ac11a6b162949c8647e0445a911709a0ac6003359c45628003869629a98cd004818b2951e8fd9acb, 0x181887710b890e434b30c22c6001654ed0030713a5b621e0c0e2072fc7e8712a3962094e801e2f23b31000951fa7486cd6714d3a004a8fd4ed06cb193a4267330acc972134a4d3, 0x3db09c85263001751b588784cc35e000ae6161ae800ba5e0dd4e004eb904a2162274002a16c2a167b4e80006de0e1654ed003275a8df67ab58c955190cae9661824d104723149e59, 0xf0998cc600319cd0a7d839e80682020dc94229218ec60034d8cf46832c1cd585808208c138ad70c6002c5a61c7a3401d0b3d995ace03c9a9ec8d1b32c00067e4101ce2393c9ce77, 0x964e5a452738ca1f103fb30008353b5a5d3a8a4be6131732f57c37738003c2672b9800838944dac004180dbc3b0e1651ad3589489747a4a754f48a5319980088c4a27145e11076b1, 0x20cecde1d870b28d3c095c4880702422fc5100106036f0ede8d007199870b3c15c20a2779d8ec0010b11c225192c5a4757800228d653885e0ee3b3b8008301870b28d6f330884a, 0x66255dcfc53b5a2b16634b272e79d12d98006f31a2ec60020c38cc4ab78765946bc1f60e033d1f80051070b28d10b10f025712c41c7579b4864fb0020dbc3b513112cc33b845c4a2, 0xa0b944cf80000dbc1c2ca35dca27da9dad158b4143cc43bb881cc69cbe2742617395440059af86f050000c385946b794ed68a4562cc6964e5cf3a172f57c377e00006830e1651ade, 0x67ab464d23cc12044a8dc1400034187144a32ca35bca76b4562cc69cd167544a1be2823b5d3e000830e1651ade772880cf43b039e0a76b4562cc6a2bfa88f85100006a782d0c3c2e, 0x821e58a0839348a89479114b4aa6c8c08a0041c0e00448d9d8001c2ca35bcdf829d80cd467ab4423262348f05737bbcde004180dbcdf1d870b28d4aa8caf054b30c0c117a41400d4, 0x3b3ccde328db4a04793b00106032287144a32ca35bc063b1be3609902392d1f0f47a391d5680208d3589e46cd23780006830e1651af81c289469537b7876574b30c22f4710181276, 0x8db49a6b11b0c0000341b50a8d07a4b28ab580bfa892ea1cbe8330994ce693566b49b2aa1bce061376d25c6c115a42cca3000134a6da1b2cd58376c8008e4666b3400cd6714da800, 0x5a381c8351b8c9a2ab70934a65a75250dc0200070b28d51255f045181d9c8d215129aab1378b40d0a658c000322936a207f3b00006450e1651af81c28946956f2b5e80e3b3506047, 0x2280006fc660700c087dc11471b18000061c2ca35f838012ed6a37482d810020000d0739963f198300e1651ade6b4ba7514978ba608898ae962097a342020e08bc2150b4a808fa10, 0x634e68b3aa250e82ba7334d10097a03822f085c18fa3272038001c2ca35f8386f0088a616b31a29158b00800035da406e6100009f81c2ca35bc307a038210b84984227e78239c836, 0x1a0c04160e27112dd34a6c31106c064962e44038000341871bc5946b31f8380103a38618ec7a3e459046c60d37bbd1a0660100006a377114008301809f8cc0e1651ade6b4522b16, 0x706e24552548d035c0188c00442593a1e539d800830e11404168820430d21835a2b168bb98b2d3221b5d8615eaf86e6e000852ae46a0a88ef330801063b5d16400a7308e06000, 0xf5293ea5131a4d65f6fb5564e426192144c000a1c8f60f9e5e304389300083018708a020b1b90419691d876502212d1d4986438749d0c29dac1ea54554b168c4648c86262aa3446, 0x35348f261813b19a754a8c000020b0708a462614220810c1d860d68ac5a2ee62cac5b609352b866385f11800820c9d8a0004180c8c1c228082c3b2234d62820c92c749da4c394e18, 0x9d2754e300000d060e180ec8d39960082c1c8839da6db408e13a8e04ab8d4d2252544275621300083018701c45235168939960082c508839d02181c1d8613aa1d04b2d36d82602ae, 0xa2bd9ff443250dc2f3835040c7e732b98033102f80c0001a0c1c3b0e0c122d68a2350e020b208324b474383c1852a7cbe6921391bec91f91800034183804469c8c0764c41064968e, 0x48914a00e0002c260203000061c010581c3043a3522d68a019a83f6791c8c19442583c0200441b6812bbd986682300106030707060916b4511a8701058765623441a6db40910946a, 0x228010603a0cf62f429e4e676300000d4ca80d85838160000c8b1448b58380001a814ca80da8d38992d858000301299501b0ca212c0e6b07a28a350264b69c070000602532a03689, 0x7a340cc1f000d93a3c0000c1c020b299501b6b4562c305e166733a1723962097a342021008811870b653d4c67c0a2288adf700a51a3c202a88c780fba83e004ab90a2460037dc069, 0x3d131ec3543b507e0800190d06285130000391a26232894c964d12898f24e3c0000e28a374271ae5d1e0000683070082ca65406c3f1c48a9e3a388f2ee3e379046c78b15c95c10c3, 0x7207c207c8587c00020a13ca816699b4160e601cde9010c011b9078119c8ed20f80006a65443e20140a00006a8070000602532a0360e0fa71123c90a65ba2e351a562d0044115ed1, 0x29a4d0a23560e51a451e130001b07838a0001707c26c385b2898950d83c1c4c0004da85429a4d0ac711835562846914784c003507e3c001f4f90b1700186020403816140da55a84f, 0x442c4e6270a86a1e1f0030c46e46113556c86a13c4eca23441c682113d17c298589c000c13af90c8c1c1091a27003509e4d29c3d94ac410ade84d0007c26c3261ed910a28255a854, 0x7124dd4020702c2c924206c203285b051a4d149607a1e552d002010000d224d00395a6dc83918e6e249808200e26001e8d032918010f881fc4e006187c264c72309a85427a4d0a23, 0x37940004532130000351918010a859ec7a00080081e138503452000702c36100007dc8c229159a6e51393d004c3f945b40139bd1a01023380c65a5f804010b6098cb8e008001004f, 0x589c968286c38fe0b000045c1f403d07c4b294352a150b82c16004192c960069b94e63e002354e566914094f469ac43c3a42ab8041942229483e0c800b4c01f0f800d246928f503, 0x2d9818839000643e851c07c00391c2f870001b0e84e8527958aace0f800a8562ab383200080082e2729069a8884b15126851182c001f008b852952b0f48c4c468a832c005804001f, 0x7b390e80c0000d10020b0e57457040514ca80dbdc230806424503e403887a956a13c7c007b391883d38b898104819398a3e00310ee3d001a11a2a142f4500001a99501b4e2647895, 0xa0594ca80d8e4aec30625822284ab507c4f72030006816a347c0001a99501b620f5c4c027211a821438a0000301058725761ae81014532a036881f02422f484061000c76bd61228, 0x532a036956a13dc8540634c2c7e60044da7380bd00818813d5b84733b482200018094ca80da55a854040509ee43f30018d34b025e8186e3b4b8ae1888914be1e0b51a110000c0408, 0x398e6683e9b4dc8872112bcd2b39c02c00f2769c0a3024a010880041cd47c0001ccc720041cbc620001ce4500001cb03e00419103000613903e02089484e4f192102800018081014, 0x2934c4e184013de8bf399c20102221c826002604d1a100783c002a16af57c370980002e46102c8c190a2349a45350f0a4d31386094800f8a1f4d096ce9cd2e470c4133009a4d0b32, 0xf9f832c0023d15cf91039d6e265f08866ed020000c010583c8a3f5f9f832c0384020472023b41c940114c848563a30406254b685e040000e46310020e481400018020b3f065800f, 0x1a405e001352840000f1342023012143e000c129fe140000e920f0004c020b3f065800f6986094d2229a87ebf021cde8ae118817c2219b8db86702000020b079147ebf350506228, 0x86408114284d1c38092348a3c020003201020450a0b3f3005a234b0491a0f2284c003c4a96d880f00018020b3f06580130212c1ee90a2c45a1f1013424100d8094a2f428880800, 0x188d240d30c00400060082c089509238fc0d8409822130f8805a100105046e2188d240d3368cc0003508c400838f8b400838f08000038e87c00034785000038e04c000344844000b, 0x4392c681086b882a2c173d80a078182c00060c00526310c9250f010d8153eb05b97c3ca505800f03d020000c01059f80895090401a1b4700a10260884c5e140f8805a334b29444e2, 0xc02960b722878b6c4058000c3a008101a930ca1c20d31a069c42c173d80a07818580001010742c4d468788ac42d834003a0082c04104f21d1a3f2da481600030e802044982c32d3, 0x6a5802040806c049f4c24c62400f058262f0f8805b2036b4c68e2680b056487e83400034d058003a008101a16498c43287052c08a5b62078dab70680074010202c1a93188650e16, 0x18398963607b4a90710c40cde0d0000e8e0f000041a2561b1042a76b0984540078ae2a308b03400034e0ac00450783c00039f888008746914780d000e8160d43a348a3c058000c0b, 0xf03c30b0690d81c0b0006c2a0e8785c1c00033100a718040c300a4b06000453503c0001020350e8d0c915263f2d809240d000044ac406914b60d000044ac410a9dac0d158722b16, 0x4685442c4368a2402d1004e74381905c4e0825820000b5a00408085624d16400400048357585c00130f84c00bd5f0dc2a000302d1cb1053481c1a068000c010202c1a10010c51614, 0x9004000605824700102035261943a381c1a0780016091c02002452da38041d4921c7e0d000201e0b472c55c8b04824000b588041a8d0a885e0c415020eaf6040001a2b0e02d6201, 0x5820003a1c02c000104870b2d6184562c0900004102b0b1b0120000808180415820869530310b6080000d32080020c760400004080b58a3810452db10ea091c03526194383dec29, 0x2e24c060001a6c060004018360600014020245a1428414b1783c31038000e02010001010038001005028000c0503838340500005a4f6340a40e00030400a070540c0a00040249a14, 0x50080926010001002032f0040004028048205000100416020000a0102010000602a200a00038180c000100c463103018000101878ae11030000a06008092ca5020580641]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 946323 1374880 autsM_0 autsA_0 autsB_5 specs_5 [] 9 9 511 63 264 50 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1374880 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_0 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 505760) = true := by decide
private def ptags_6 : List Nat := [0x566710005e4710005647101c01b28b, 0x5e8710005a871000568710005e6710, 0x566810005e481000564810005e2810, 0x564910005e881000568810005e6810, 0x568910005e691000566910005e4910, 0x5a931000569310005e8910005a8910, 0x5e461800564618005e2618005e9310, 0x568618005e6618005a661800566618, 0x5e2818005a2818005e8618005a8618, 0x5a681800566818005e481800564818, 0x5e8818005a881800568818005e6818, 0x5e491800564918005e2918005a2918, 0x5e891800568918005e691800566918, 0x5a2520005e9318005a931800569318, 0x566520005e452000564520005e2520, 0x5a2720005e852000568520005e6520, 0x568720005e472000564720005e2720, 0x564920005e2920005a2920005e8720, 0x568920005e692000566920005e4920, 0x5e9320005a932000569320005e8920, 0x5e462800564628005e2628005a2628, 0x5e862800568628005e662800566628, 0x5a6828005e482800564828005e2828, 0x569328005e882800568828005e6828, 0x5e2730005a2730005e9328005a9328, 0x5e673000566730005e473000564730, 0x5a933000569330005e873000568730, 0x5e9338005a933800569338005e9330, 0x569348005e9340005a934000569340, 0xa10620108906201005e9348005a9348, 0x9946201089462010b9062010a906201, 0x9c462010b9462010a9462010a146201, 0xa188201099882010ac462010a446201, 0x9c4a2010bd482010b9882010a988201, 0x9c4c2010bd4a2010ac4a2010a44a201, 0x9ca22010bd4c2010ac4c2010a44c201, 0xa48830109c883010bdaa2010a4a2201, 0x99ca301091ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0x9c8e3010ac4e3010a44e3010bd4a301, 0xa4a230109ca23010bd4e3010a48e301, 0xa20c40109a0c4010920c4010bdaa301, 0xa48c40109c8c4010ba0c4010aa0c401, 0xa49040109c904010bd8c4010bd4c401, 0x924e5010bdaa4010bd904010bd50401, 0xba4e5010aa4e5010a24e50109a4e501, 0x9c525010bd4e5010a48e50109c8e501, 0xa49250109c925010ac525010a452501, 0xa4a250109ca25010bd525010b492501, 0x9a506010925060108a506010bdaa501, 0x9c906010ba506010aa506010a250601, 0x9c926010ac526010bd506010a490601, 0xa4a260109ca26010bd526010a492601, 0xa25070109a50701092507010bdaa601, 0x9c907010ba507010b2507010aa50701, 0x9c927010bd507010b5507010a490701, 0x9ca27010bd927010bd527010a492701, 0x9c928010ac528010bdaa7010a4a2701, 0xa4a280109ca28010bd528010a492801, 0xbdaa9010a4a290109ca29010bdaa801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x134000001240000011c00000114, 0x174000001640000014c0000013c, 0x334000001a4000001940000017c, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x61c00000604000005fc000005ec, 0x79400000784000007740000062c, 0x89c00000894000007bc000007ac, 0xaec00000adc00000ac400000ab4, 0xdd400000cdc00000cd400000bb4, 0xefc00000ef400000dec00000de4]
private def c_6_0 : List Nat := [0x97cc6620063b40cf30130d196db324c400955110660000119dc0670034da86b97800140c744b80002023814a001b0dd4a360024122f10c4b400180ca483000482442ef1003c4ee77, 0x48a0420331b28d00a54d27e5d315a2fe604c424c8682299b2dd026980006822659741ab84310e66005100c867a990013530548d0aad064071965d06ae10c439800074a998cc40053, 0x8201c2c156ab2cc65105a6dace8141084ede03800a4645c0540092478566607038017ec130a640eda2e35cdc707301c01333f87c38d099800a454474be66000d875a131001d0ee14, 0x648ac54ed6f02c84d60f00090d548200621e6409c50ce6f02c84d60f001045c40a90302f400c6625c000d440a31786da25c001dcf6ff80c0a0674982086681520bc3090404c50a8e, 0xe061a2811107800773dbfe03028181cb88e8221490820f148c8154e08546800e04da2d03687800311a87d48d00e0840082039dcf6ff80c0a068547354910431945361e0ca450221, 0x6b0dc00270e0ad00120b8a12210158004e1c3b9edff018140c6e1f40b4c2f04480542032140ac00d1681b4500051a906e27001e8fe39108000e7b411710a8e240791e523f8854680, 0x1c3c7778841de372897056c76b3a404669937c540e40a4800cb5511cb8003d82ca2d67480ce69c75964a20005ba41e2c4094400070f3c420ef3d9dc422715a18724765ae04c43, 0x6cba8064770ac4106a222108800410ad1d2f0d8dc00a3520d4560082148c89c0f000f67703879e210778dca25c15a48149901b841070353911a640380138df29009685468b4cda99, 0x970d5009900110f6777fc0605030f0dde2210382d8ed601199b332712702c5940bb05492001eceeff80c0a061e1bbc442442891000073d9dc880a6b3a4040e992045444003bc4299, 0x340ce670001cee7b7fc0605030f0dde244492658f2f0532888003d9ddff018140c3c3778885329b01ad1ac540527594534c80138a22a009689b003c4561b65029ac666d858ec81, 0x7399c00072209c38c71319d0425653a850343b20662184011000270e31c4c6741095d428348c902800c0a0002a6506c40d1348004a2a748a800c77882994d975008ce7668b84d267, 0x14b65012e3380084f113910f677779704c516b218724721ae0bc00139100e773dbfe030281a086f0482c18cec76b06d94d242a3c846974adcbc3a6010800340b204d20013094b907, 0x4810800c76b3a0ca0d712400690001dc42760b3b9225c05b59d00339a71d85948800b8cb773bcec670024122192f00088073b908bc673b1a5dc862390800f113b2de0263ab59d002, 0x482006a8104375ca0e320dd20002f00c0adc72030c83748000bc7b222046a8006bacb2b801815b836000d86a350003dd8595c00c10dd220000e7b3b91084212f19ca20b48bc1a475, 0xe351a66d21000482675bb0e642001dcf6ff80c0a0607212404227180550c395c10486e4729c00e000e055a8d33685401040a854005e08a4016ea05208562548000bc3665b6dd403, 0x5f8000e423bb6de4f37a42a16413d178066d34234320844159249b752c57e487026c00ea589d090e15f8004a0a4ea38aa9b00371ba71393b52400109e8fe3b61b10c49100109961a, 0x38000b25d441bc0070379b9cc6e0001c84776da48c90b85084bc0372394e0920036c0e423bbc9e6f48542c827a2f00d368c0c815128d2c1a924bf128293a8e2ba4800ea58afc90e0, 0x379c0005e05bacb2bf60310a8cd661b580002c1899ac32a300000f2fa257e002f02ce0e56e83ce6eb6e26d38592fa24e00034014c88c4d800bc0b37391b87306bb0deb8041a8c88d, 0x46a119ac98743e23128ac5e311932b495a0100800366599194006b36354d600663214ec10d99664a7003495a4a60801d6ec39b00007703909229238248005e059c0069c601cc1aec, 0x3909225e4932c16bf00974c4c41d8654e6b66b255065692b4980100375b86e0c800ef0a85c321a926581c84915f97816c3440ec320d00b75b86e00800ee0721244bc926582d4e6b, 0x66880ae7d0080074b92a8f1066c003599691079cdb86e02b94825d32a5474ba2b8f908650006d98550e9f0ca00692b4905d003093a2f1780124cb3b81c84912f02d80012c8040077, 0x6682040573e95c005d9794cba0042841e0cf2317400033d21834666a34cda4300104861b17801c8e53706c00073b909225e4932c16015c00dac2f32b74326e04035c8412e9b12a1b, 0x301858a600001caa570d004ee5e01a5c74b32e97800cb43090bcc00595c00013ba44bc034b8e83641599752a642a95400036582caad242840aa002995ce6dc66014aa1d3e15400dd, 0x2b888281a46920012d3b92020b3450e070009681d70771790caad65a16874b15482ca67a434bc3455002e0aa7703bc9e6570d3d0bc611d1750ef12a80074b32e97400c362180c200, 0x451c004e62018d5c48001e90c1a1c0012e1b6b16d96db2a191a8d3368bc000103cb4eeb81790caac2628e090e137281c0314e9f8ae1f0906918120030a5ab8219d1c06e508cd3a7e, 0x968bc86db243d0288a7100898009681c8677793ce3ef490429142485809229a7302d7e4074acc9814199e028009681c86db091dc700b60164910a85920012d0390db6123b890b291, 0x2aa28c61016800ef0a5f432250d88c3cc6007a949eecb7c964aa003bbc9e72d7a22820f05f1185a962b951a8d3368b4004c3b81de4f39690c90f44504004e22400024013b81de4f3, 0x168480f2d3b8e016c02cc2a170c86c3a1f118945074b320119c646000b424013b81de4f396a5c363a2eacc70552017a14e38611a1b0e2400024013b81de4f39693091164b86e2a2d, 0x24bb9de7609000ee12008e4764c0080024013b81de4f3968b4902f21b6c8d1f7a48048913802d8e4c1d14d5a010030d8862260005a123b81de4f39692086467a17586c43112000db, 0x1d8065a1411aa90c5b08b5828002a351a66d118000f1f9013076778542c032d218b514025bb982040178505cb24b08c2800773bce82f004b40e433b8e96640730091d2f298b40047, 0x468b4002e0d44227111d00028613bc2a16079690d381a16a29760216800ef0a85c321a0103cb4983b0a0e21d0f08c4625158b45c87188cb1cb62f450e8b4b10a000040a6f8bc004c, 0x6b164869c16800ee01094b45a3a488502214001dc0212168500f2d48a7016436b0500001038b84927930e80014309de150b86434020796aa85b168a8e9229c0899136e03b384d408, 0x4234240096a402010001dde4f37a14938383201c007703bc9e60109051e82d55148349c1c19002003bbc9e72d8586e14f4018850c1a1c0025a01039dc24f279851e838088e816c0, 0xd3cde82a002a8032d3b9e80eff80c0a061e1b8405a0317809b6a65137c549915840001619a04560015ba4540e408a8001b5a08d38124d8b45a0070384282d001d4ec7478050006a, 0x1ccb4429c019043625000065a775504054ff8089e041c81a982a25182c457043237c501f36a01a2141a2950218080004e1c00b415614250a050006a34cda2b0009504f10509400f2, 0x373616c3830320f86b0ba103000658b528a1281b926326bad47060649f4d6830b86000180b85c0071393b47000268d1282d001dc54ff8089e05030a8c08e280a801dcef0a0a00077, 0xc0b44e5c94ca8832d088e9287d2818126325a9b9b038642bc5e8b478f83a791d0025acb3b99c22011aa4c9650421ad90386c2c0dc2f4c22d1e3c101e47400658b4303549a809650, 0xc0e82e1d4a0d5267c259816c6e6b8e192b017a2d1e3c101e420001d05c02cb3b99c60181689cb929951065a112824d063235b2470d7579b85eb645a3c7c1d3c8740001659dcce30, 0x130a606af282c01c415c11c6028070006a819686e089e1b9b8040e6ba7db23107000207779091e726923d1eb2791bde44f9908540001969dc20391285596672e044612913ca8822d, 0x49a80dcdd39b20d6842713d6618001f54260372d440000e8d528a137370e6c935a0c9c4f5987400a03e1b8c0b60e8025a10058544e36181a4a2180004002771c8942aff8089d0102, 0x3875003540870f4700583c22167481c001c13298380051a906a1d000601c77038a80e00070423c01969dd0c0b601663a184e00c36d6088d888f28e3ce36f57bbe9f6fc0e8504035, 0x2091437046c0dc040c4fb6466020011c60280e0000e109682c6c0d09845d0180001c2001969dc38213802c1a1308ba01c00038425a771082c1ac02ca7006056e00c001000cb41c18, 0x8542e190d8700c02894681d78324992d54224a1389eb306000c46003800842e180a006000180804000a89c0402000380e17080065a777fc050302818610c211c89858b0282bc38b8, 0x5c07ccc6850054000c3b80a150b3db2cae2420b01705b08002128907000047b019de150b86434022e95c3a58240605d108c03af45a34552503e932713d660c00008f62e95cb04877, 0x5304000033b808f6f279c2a16019690486643d47dec124dc81f0fa7dbf142a01a83000023d80c181503a21861708068562346ae0446635284060006008f603620382e100d0ac468c, 0x280020cb01004985b092c02a1857848000226041965b0084960c03785c1a89430fc30002713ca0b30a800044c0832cb6013997d7eaf072182e3d4404800030100418db4e130b654, 0x29dc050a859ee5a41218310caa0882dac070000cee028542cf72d0832c249c3f904860b029cc1add440200e89028025a106580c247f05808f6778542d384121b70320507a211207, 0x4e014043f26af416000100c0e9c26014032d2da9980540421822bf74851d06f0682000020181d384c2d8140277238215e4b1eaf010000100c0e9c2616d8001399bd60171fa241000, 0x5883400080181d3805011de150b86434f6f279805545c05c398cf67c3e9f6fc4a0d5264b1eaf016000400806074e1300a013ba98a8aa2e02d60385792c7abc06000ee082e2a80607, 0x20025a05019dc050a85c321a074e13016238711cf4112a030106d2c3401c145b035140a0337c0c000101406778542e190d03a70980b11c388e7a96844a8d009a2002ab06020785a, 0x8542e190d018140e9c26020180b119521c473d0440cac688591204450f8b4b1008025a05019dc050a85c321a074e13016238711cf4112a019a21400ab02aab2b2d5100c0402808df, 0x92814000302818b803000065005000080604028683c030001408068181400050201a040500006100600014020280014000200bf80a0000c24080000c68060000bf404003bcb40202, 0x100408061080400030280412010000c0a02120080001]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 480904 505760 autsM_0 autsA_1 autsB_6 specs_6 [] 9 9 511 63 256 43 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 505760 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_1 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 1552288) = true := by decide
private def ptags_7 : List Nat := [0x526710005e4710005a4710005e2710, 0x5e2810005e8710005a8710005e6710, 0x5e681000526810005e4810005a4810, 0x564910005e2910005e8810005a8810, 0x5e69100056691000526910005e4910, 0x5ed210005ed110005e891000568910, 0x5a2618005ed410005e931000569310, 0x526618005e4618005a4618005e2618, 0x5a2818005e8618005a8618005e6618, 0x526818005e481800564818005e2818, 0x5a2918005e8818005e681800566818, 0x5e6918005e4918005a4918005e2918, 0x5ed218005ed118005e8918005a8918, 0x5a2520005ed418005e931800569318, 0x526520005e4520005a4520005e2520, 0x5e8520005a8520005e652000566520, 0x5e4720005a4720005e2720005a2720, 0x5e8720005a8720005e672000526720, 0x5e4920005a4920005e2920005a2920, 0x5e8920005a8920005e692000526920, 0x5a2628005e932000569320005ed120, 0x5e4628005a462800564628005e2628, 0x568628005e66280056662800526628, 0x5e2828005a2828005e8628005a8628, 0x526828005e4828005a482800564828, 0x5e8828005a8828005e682800566828, 0x5e932800569328005ed228005ed128, 0x5e4730005e2730005a2730005ed428, 0x5e8730005a8730005e673000526730, 0x5e933000569330005ed230005ed130, 0x569338005ed238005ed138005ed430, 0x5ed240005ed140005ed438005e9338, 0x5ed148005ed440005e934000569340, 0x5ed448005e934800569348005ed248, 0xa106201099062010910620108906201, 0x9946201089462010b9062010b106201, 0x9c462010b9462010b1462010a146201, 0x91882010b5462010b4c62010a446201, 0xb9882010b1882010a18820109988201, 0xa44a20109c4a2010bd482010b4c8201, 0x9c4c2010b54a2010b4ca2010ac4a201, 0xb54c2010b4cc2010ac4c2010a44c201, 0x9c883010a4a220109ca22010bd4c201, 0xbd483010b5483010b4c83010a488301, 0xb1ca3010a1ca301099ca301091ca301, 0xbd4a3010b4ca3010a48a3010b9ca301, 0xb4ce3010a48e30109c8e3010a44e301, 0x920c4010a4a230109ca23010b54e301, 0xba0c4010b20c4010a20c40109a0c401, 0x9c904010bd4c4010b4cc4010a48c401, 0x8a4e5010bd504010b4d04010a490401, 0xba4e5010b24e5010a24e5010924e501, 0xbd4e5010a48e50109c8e5010a44e501, 0xb4d25010ac525010a45250109c52501, 0xa4a250109ca25010bd525010b552501, 0xb2506010a25060109a5060109250601, 0xb4d060109c906010a4506010ba50601, 0xb4d26010a4926010a45260109c52601, 0xa4a260109ca26010bd526010b552601, 0xb2507010a25070109a5070109250701, 0xb4d07010a49070109c907010ba50701, 0xa49270109c927010a4527010bd50701, 0xa4a270109ca27010b5527010b4d2701, 0x9ca28010bd528010b4d28010a492801, 0x40a4a290109ca29010a4a2801, 0x4400000034000000240000000c, 0x94000000840000006c0000005c, 0x14c0000013c0000012400000114, 0x554000003340000017400000164, 0x594000005740000056c00000564, 0x89c00000894000007740000059c, 0xadc00000ac400000ab400000994, 0xbcc00000bc400000bb400000aec, 0xde400000dd400000cdc00000cd4, 0xefc00000ef400000ee400000dec, 0xf4400000f3c00000f1c00000f04]
private def c_7_0 : List Nat := [0x5402010001ba40148580020fe9470210622c7540c200800029046680ad4fe03703b5081075214008442a220684002a9561a82002088944802440898802091344a0c007f4020e0280, 0x2c881213300022630405061121a06400fee4112491a5d1c282640098c101418449e0ee080d032007f44089248d2e8e140080026d50e042125d41009c0910003b880f131820612c22, 0x2bb00740098c1030a7520291292510711ebf8743c3d106eb8e22111719a24d0679e8440098c103089044ca66a74c889248d4b0e0a2361ab713eb0350f57008004cd4e222ea4a6600, 0x6001082c75354263a0002263040506112220d031229546401bcc18294ca47f83390f25d63a48b81c51c1c26d96b8b04400044c6080a0c22548a711150748f4687044002e8e1b83a, 0x47c5866b5333d082734d95c00a6540707a0098c10148f4a83a02605a80c0ef31d00068335f84c00223b9e011318202830890d0312295801660a7f83220ba920e41d4c3a7f05026ea, 0x83a8740098c10301c4d8f41489440e0c0a2802150a0044c54ff163545c831867c6458880036db86c3f80262890404c75058303045040c46e0f1c4f9fcb2915981ce2572b8011315, 0x8e80401040785c000f9503c00180603000170daac180098a26081805020440c1d2491a3847a7cb29159b701c07354056a250400018223b9e011318202830131d0f4ae855a80dda11, 0x6d15cd63d00349a66b35801b4ff3095c00f3792047a0004089c2787886006747e1bdd6582f34c740041820300c42044364a621e0f2a774050440081c090e1b0005e08f1008600001, 0x3c9d0069b53bf00a6f1d0f41ee87292410004182044e1789d030033c030f2a702bf0deeb2ba6c0210432999c5c51a84700f000041ef100801c2f876b35ee5843369fe612b801fe3d, 0x3cb81d087673bcbc674988c2630492dc1a6446304783a0020c10e1789d01e8e49908725e6888800743c08c1e0f0003ce0eb0e9bd720f003f1766f0fbac1e0041820181811385e278, 0x56214007459b3864740020c941b260bcd6843a0c9de856c164c8de3a000ce5d7021400832506c982f45145081356aed1a50013bd68f0339d0004e182b0d60089c9c9461002101078, 0x834ba332f84426150b86215de892cab49cac100a1823a004c1acd573394b2590049d123920359120041928364c30cac728f963320b068ac5e311984426150b8621ca0d572ab47c20, 0x783241259002f174022c801063a11210108e4998494511ca26568f3fb5a586a3633daa732738136c6120196e8c1008000831102074c43092a561b261d126398aa3d991782cb25b18, 0x7aa11e08c06811162f133f44c0056af85b270da90981d6222c00bc5a11516ae020fd22810020c74224208c6c376218494519406d1aae260bca64e452fa52422c9f0e2f574378e681, 0x39b11684a2eb95ac5413000262645898008345a300c924690471168ec55160045ac88e8d57018789145801168c239155c8b0001808964580026bc40a304c044b09800135e1f17a7d, 0x4286d264c179655a200020c442043a1010e83c1dd88a97498494150daac20260020c74224202040263c1dce2c454928364c17a28d6107cba4e6200020c4059098e84484130c1d079, 0x3dbf0b20041944740010200f079720980020400210822703c0f2734e1d19cef499a04400420210e224e1e0f2e8110010608251410a1b499305e325688800830408840263cb109450, 0x2e2cde8732c801008204099383a65144ba391f1a1409f0916400831c8e4008310208448028b28b2f423340ba391f1a1409f67010a20089c50725d0020c408028b0c4473671a1a042, 0x2100106421f000a69a2e8e47c7f4f8ec32c550960aca9130010480040884c9c1d14594596f3b8ee4654ba9a0152e8e4d0a00a801008204099383a6530ca222433a8b293683685646, 0x20c70380027d44542e0019c91278c51a59001082a8240239382b2704dc87210bd1167a3dbf0a2003b1d5d84e0005504801d328a69a0709884d042139fc42000e9943e233ede87b, 0x3d850008240211fc420ab809c9c0a030563009a58280041200a33102c11940a01b21daf2259f5e0fc3d01400154120019310741134a50500de44502bf0f4f02c8f13ea22e0e18605, 0x6e1807301472704e555b388460e00201041521014d00e47270564e48acdc85b10ac920040280105318202a000e301a1400e0001428d002800841540211c0f0272702e14050456aed, 0x6f939c0c32783c002207b401e0002838c61480982288f500951c401db241c0002a00c701304511e25470e876c96014cb0ca3327c32a1549582800029fc1c601ca70bc55710380005, 0xba0074c30724c0b011388d7ebe1b05c012111c8a4b2319c924c540ac7d68d08f1e8460041c8046000724e2915478504b2c1f4ada0150b801064a0a80107160a0001c9302a001ec2, 0x7681cfca57813d868d1707062bf0b8000a0e98c101501060951e231a2352438078000a0e4983d383a0b89446271a0a8a6c264889a03e23111f60e0020194ae150a800bf5f0d84600, 0x2c1015010785d6a604783044920437d8480618714a1a4ea889a661e3f9dc3112acc380002a0184df22b289e4778094006a11088006936b704400074c6080a02821bec20620006f3, 0x14100a070e9880f83bb0fe58078000a3a19a3802c42aa201e0041c181c0041c141400028801000400141c0898b09bf04054041e175a9822a140e13c4af0028010641128001d31, 0x891bc4af167a10400041c44380041c402e00028e98833470601eb50185cdefb7e1f41e00028207433470601eb501805884e8da95d91c0d01c48a4701c9082c2bb98962e278c55a17, 0x40e9880f86a3c702052bb0268e0c0684ea40181ce4fc3d33d082a2bb98962e278c55a0f0020c922a000221aa506069489451084b6b5138006e13098000b0d47c3a1e170e0e074c4, 0x40141e3a62238181800a4844385ac54061437a95d81a03a5948721033966161a95c7a97080040005040e9880f4703124225a80471150a1bd4a1a521c93e7a1fb08ce647a0800005, 0x900168f03385800080283c02361d31007150a095788f0ea949c32789c9481272ba0541200014020f1d31124b41281df80221a61141f03800100f5a2488e064d01c010d8d0740600, 0x16b81cc8772be4420440a59840d0200010051d3100203038e11e1d7607e2a14128481eb35d8fce0c2788590816000200a011b0e9880307c551e140e89578127337c542d0b3c59c7d, 0x4d9380e0002b8588150d8602204000200a3a6203c0203038e22a8f0a0744aa57607c2c04789c0fab15e085481950a98ac010001410161d3100203038e11e1d52c5428250903c9c84, 0x4724c902278b3d081100020024e4d8316822498446cae5e114220002804104e4d831682249b0d02216314c8a5265abc52ee26b7cce0d4884400010426d86c24d0341e00008201804, 0x94a694a50299b9beae618d812916419cc8d8088000a1170b1108610abc19f289586c444c0224c5e2335a2a532c7c8f8be7c6abd5a8fa32841bca92d0400008008149c9b0603c2213, 0x2822416000280410103f3c508c4021842b2b08a4c44261cc551ecc094b2311952b980c87282493ac21202dfc040020e2e12000141001081f9e2150d930c3284204c5e8d119ad1406, 0x4204d1a0c1187c5e1b73b742a32438252ae85508432ae4f1480c00080100800040040a7e788109cc34d818160355a9404090ebb4462f020000a08008109c9b0603c207e78a392615, 0x28100208033102a1b17931146194024268d012ec6c3257398a66e07808001b17bda52325f824000802004264e07818141d16839cd071921d66d5728f042ae0300010012703d8603, 0x87c482e1c010000a010401004e12730c06f109a354aec0687ce0fc58bccf4625a018000102810101346a100cc430856512b0d8245e239600968f02fc5425188ca95cc0d283080400, 0x8ca95cc8728361846c06acdfc2802000140304c6006000502c240a00028280b0002407150500006062e80c0003030e41200038091c060001c0493018000a0270bc406060e9bd1f0e, 0xc0319008000e010080004050081010ec8d46d1c93130e4fe8f1d96238e1122102ae0653983c5056ab1842800800040102820088d062392622130e4baae8a850243e8c3c50815, 0x404060a804000202bc40400058187c02]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 946323 1552288 autsM_0 autsA_0 autsB_7 specs_7 [] 9 9 511 63 190 40 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1552288 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_0 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 510752) = true := by decide
private def ptags_8 : List Nat := [0x1403548b1402d48b1c02d28b1002718b, 0x526710005e4710005a4710005e2710, 0x5e2810005aa710005e8710005e6710, 0x56681000526810005e4810005a4810, 0x5aa810005e881000568810005e6810, 0x526910005e4910005a4910005e2910, 0x5aa910005e8910005e691000566910, 0x5a4618005e2618005e931000569310, 0x5e66180056661800526618005e4618, 0x5e2818005aa618005e861800568618, 0x56681800526818005e4818005a4818, 0x5e2918005aa818005e881800568818, 0x56691800526918005e4918005a4918, 0x5aa918005e891800568918005e6918, 0x5a4520005e2520005e931800569318, 0x5e65200056652000526520005e4520, 0x5e2720005aa520005e852000568520, 0x5aa720005687200056672000526720, 0x56692000526920005e4920005e2920, 0x569320005aa92000568920005e6920, 0x5e6628005e4628005a4628005e2628, 0x5a4828005e2828005aa628005e8628, 0x568828005e682800566828005e4828, 0x5e932800569328005aa828005e8828, 0x56673000526730005e4730005e2730, 0x5aa730005e873000568730005e6730, 0x5e933800569338005e933000569330, 0x5e934800569348005e934000569340, 0xb9062010a1062010990620108906201, 0xa9462010a1462010994620108946201, 0xac462010a44620109c462010b946201, 0xa188201099882010bd462010b446201, 0xbd882010bd482010b9882010a988201, 0xb44a2010ac4a2010a44a20109c4a201, 0xa44c20109c4c2010bd8a2010bd4a201, 0xbd8c2010bd4c2010b44c2010ac4c201, 0xb4e22010aca22010a4a220109ca2201, 0xbd883010bd4830109c883010b522201, 0xb1ca3010a9ca3010a1ca301091ca301, 0xac4e3010bd8a3010bd4a3010b9ca301, 0xb4ce3010a48e30109c8e3010b44e301, 0x9ca23010bd8e3010bd4e3010b50e301, 0xb5223010b4e23010aca23010a4a2301, 0xba0c4010a20c40109a0c4010920c401, 0xbd8c4010bd4c4010ac8c40109c8c401, 0xb5104010b4d04010a49040109c90401, 0x9a4e5010924e5010bd904010bd50401, 0xac8e5010ba4e5010aa4e5010a24e501, 0xbd925010bd525010b5125010b452501, 0xb4e25010aca25010a4a250109ca2501, 0x9a506010925060108a506010b522501, 0xb4506010ba506010b2506010a250601, 0xb4d06010ac906010a49060109c90601, 0xb4526010bd906010bd506010b510601, 0xbd526010ac926010a49260109c92601, 0xaca26010a4a260109ca26010bd92601, 0x9a50701092507010b5226010b4e2601, 0xb4507010ac507010ba507010b250701, 0xb4d07010ac907010a49070109c90701, 0x9c927010bd907010bd507010b510701, 0xb5127010b4d27010ac927010a492701, 0xa4a270109ca27010bd927010bd52701, 0xac928010a49280109c928010aca2701, 0x9ca28010bd928010b5128010b4d2801, 0xb5228010b4e28010aca28010a4a2801, 0xb4e29010aca29010a4a290109ca2901, 0x240000000c000000040b522901, 0x64000000540000003c00000034, 0xbc000000a4000000840000006c, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x574000005640000055400000334, 0x5bc000005a40000059c00000594, 0x604000005fc000005ec000005d4, 0x894000007740000062c0000061c, 0x9ac000009a4000009940000089c, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xdf400000de400000ddc00000dd4, 0xe4c00000e3c00000e2400000e0c, 0xef400000e7c00000e6c00000e5c, 0xefc]
private def c_8_0 : List Nat := [0x49c59220d8240d56ac15c0000e77bbe0d6aa0024c0c0d7440e086e7781c888231185bcdf352a400934945928953e8a6070407aa0010080c08da93002a152aa1ca4800914924c3a91, 0x5424e2c9106c0e086e38a48890258080c2d08080150938b2441b03821b8da7149405ce44812c040616839c0044583a0c30200379be6a74002070436b9dd00b73801deee05c0400a8, 0x2883d3a7b190986eda5400150938b2441b03821b4dc2b5639cf8d67334048d700458ea92741453a32120d5b22400359ae276b00150938b2441b03821b8ea9210341ae5110a75a000, 0x3535c01163aa49d0514e8c84c376d09800e654458ea71492a9609d248c9a0d6004160d0737b40003b2bac154008b244ea714924d500d54c0e086d372aa00e7809f1ccd06bb59d07a, 0x65a0c52ef5d12086ee451700c9a790209ee4611bc1e008b1d5242010a74a2e1711a9ce008b1d5246e73359ae0f3d09040214e94516e23503c00d673458ea923d89840214e94518e1, 0x150c9a0cb7d9244237411ec361b002a22c7538a481e575fa74543217341967b248842682078001ea88b244ea718bc62331a49399acd7738904ce83d46e38510e87a3c9d44c806449, 0x1d298f8a70583c00a88b244ea718bc62331a4903c36e66b35dce24741ea371c288743d1e4ea26403224b2d062977ae8904345019e44f7f1c09cd9579a81e0054458ea714915d7e9d, 0xd85dfe0d0a3ac48008b2ad58393e1f41ea8489d4e20b4e28488744ba600e434f15d550229aec36e50689056e9329195c24003a8ce475789000928b058627d0d8022c0f3eaad5839, 0xc9e85422689fcda505c06400d2400aca0b71500022197e8640013053a8520007a48c2e810385c46a130001ea88b244ea713eaad58393e09136a0221d12e980390d3e5755408a6bb, 0xc8013a79038ac002407c59227403be44cb00738dd6290d85c5e7b6e8b44efe6e0d854001203d5116489d4e2923e26d40443a25c0e26552c01ce37586c2e146eb1040432b370527b, 0x3a03c0e2e132c01ce30b86dba20541c4eaaa620a4f66b749b822d23d19872d33e278bc0b728c400f77c1ac5c0007c59227538910762b7bbe0d62a0003e2c913a9c4322a220edf22b, 0x8c466349210ba236610c8022c753885128950f1d0f23b0a000480f8b2452419151d00e2e132c01ce31486c2e7b6e88062ea373a5a209321e9a6393e05016e50a00124248b244322a, 0xe06c00de6fb80d224000522c7538c5e31198d24928953e878488210899d11b108022c944a8783a0f3a9c62f188cc68883b8da25148e4695848000a2ad583a0d800280f8b1d4e317, 0xa42c320007c2828008b03c1e0038a441e140c86c0e21222c01c293d8e8f41104ba41e007c8b842000d864420f54458ea718bc62331a49208891b8ec7e404912081bae1711a5b88f, 0x103acb49b5f3006c527f2b45e3c4c080000f6eac126281308130a405920d081100001eb02d9b9262869199a6b36e168989e798d890fe4c0bc4c0008825d21b000641e1486064000f, 0x1f9e044001cba8dce9231fcc8226e2009cf45e82c8278128001edd5824c50723b080d8ea370988cb34b894d064403d1984b10001d62d4da5c7e260003dbab0498a1d2a23716dd4c4, 0x620d0a4fd568bc7898110001ee348a542cb0498a040394b889d69b129b1d46e2e2f50c332bbf5885e1000126e93716978851995dfcc42f0940039129ac8e8033089b87f263cd780b, 0x6e1409c343fbd1fa0b24235300117b4c0200139a14a250003d6093141ac8ee959a5cdc663408d9af33f92c460007a4c50eb113a8d8e91625d3641110001eeb498a0dc5c2ea6d7cc0, 0x398588add57148c6d2100018ac66397c160058015220e718a42e950d880e677008040001391d87c010003dc6910b37560931408846ea519b8ba014ba7882010003dbab0498a04ab3, 0x64878269442ba82c5b6ebd9d25212349a203018001e9314274ae0b71831221710268eec90f04d28850b16dbaf67494848d26880c40004995c16e3062442e5d303a90ac808879d295, 0x944aa5220002c0020300800060e018001c919d0301c0007a4dc60c142453a172b82c40032e981d485640443ce94a9ac2ca67ab746c5266b44c6030003d26284e95c16e3062442e86, 0x2f88c00198682ca6910b8883c9546058d4c47094844000cc34165348a51161635311c452110001c93718312217102fcc2290da31166a0d80028914995c172329c91d0ad92c9a4f2b, 0x298604221182412000522c121a780240065353c11870053c414000c88a1a0b2988d0a8b329a9e0e24614814c97897cdec31180032228682ca61e04a1918f0339a9e2e13794986c8, 0x718783495433c1b20d30155dec84036808ce6a829e4db32010004e0e2e50e5c05000289171835b2f05db42472492c9e5129954ac084e5cac8ac8708071fa04003c9b60402000281b, 0x18274a6e828c8e492593ca2532a95811288506950c0d958a19927078b68144c5cac820564387024fe020019cd40e21cb410003c9b666050001e010486dcc910bb40609d5d94dd051, 0x3002800944a879049029229103b048001e744107c512f9e4ec06000a00488047300c02000186c06000a125a13d0ba4408000086c12e6024f42a010003c28010d825cc910bb41c6bb, 0x14274760b2c8355a0a004f41a164a2543c09299e5141f292381a0084424e00d67b74a4c16215c1a0084c20e0535fb10c2526c03400145f8ec17221e96522ad7188012166e94990c9, 0x9ec35d0ca4882c1a10000501e1924b427b3fa41292340a4d068543a2d1a8e99068922b268a44e25110543a1e100005247259202800140080c880a018001e1405125a13da41292349, 0x5a04df6b60106c00e1711a5b88d0e04800c86498020003114d7e0300064280101841cccf30c0a1a0b29848a48a62321925f44b0c380100385c46a090003214078042074410c03ed0, 0x2904a4f2894caa581b42820bafb5b108e8b408be96a02010001f2242a4c50860f074fc387e0bc38187daf4dc087602000fa5e1b810ed0e0001e146824caf221416cc0fa432d48074, 0x2b8210a5b303e90c7009bec10000706822fa04000280f680340e000a00488074100c00140080c04444101c0a91010001e140080d9ebf2ca4c5057910292209033d94e16684ba5a10, 0x4b020010a85c321a622887d3a070003c020204024c45397cc13a91988c00e020014cc41f4e82400140780811229d4f55415181e410000a03c0401488255203039246082582741c17, 0xa0d0a8609678a018790100289218b02460493a02401440a82400190a03c02020581e1b0e87c415491018ad7e28182c1a004044202c944aa41141d47a24ac040003c60d0191286a4d, 0x1233c06bf0382e1c5787c400e006780d7e0448808025965ab47a8202a512a1e038000c167b01401229d15c08000a11006824881406000c8501e010102e1b0e03c3e20aa024f67d40, 0x1090923b9ec9814060003c280501090021f30a74a20b91028209193124e81765838b0ef032512a1e0080004240081cc2bf73144080b08244b2cb56814783d4a255081e028003202, 0x80a6a050000c330d02000060f9a00c0001014cc060000cc804000781402030127460d09ea442e82044202c944aa41141d47a24ac01000040a02032096004072459617010002805, 0x8000206078c002000083c081f01800020f028a0040001804042b0080004910100002210080008050a00ca2aa018000a039c81400050a00e7005000180a0f9b814000507cd80c00, 0x100c02cf]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 946323 510752 autsM_0 autsA_0 autsB_8 specs_8 [] 9 9 511 63 166 48 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 510752 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_0 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 767648) = true := by decide
private def ptags_9 : List Nat := [0x526710005e471000564710005e2710, 0x5ea71000568710005e6710005a6710, 0x5a681000526810005e4810005e2810, 0x5e2910005ea81000568810005e6810, 0x568910005e69100052691000564910, 0x5a2618005a9310005eb210005ea910, 0x526618005e461800564618005e2618, 0x5a861800568618005e6618005a6618, 0x526818005e2818005a2818005ea618, 0x5a881800568818005e6818005a6818, 0x564918005e2918005a2918005ea818, 0x568918005e6918005a6918005e4918, 0x5a9318005eb218005ea918005a8918, 0x5e452000564520005e2520005a2520, 0x5ea520005a852000568520005e6520, 0x568720005e6720005e2720005a2720, 0x564920005e2920005a2920005a8720, 0x5eb22000568920005e6920005e4920, 0x5e462800564628005e2628005a2628, 0x5a862800568628005e662800526628, 0x5a6828005e4828005e2828005ea628, 0x5a9328005eb228005ea828005e6828, 0x526730005e4730005e2730005a2730, 0x5a9330005eb230005ea730005e6730, 0x5eb248005eb240005a9338005eb238, 0xb9062010910620108906201005a9348, 0x94462010b9462010b14620108946201, 0xb1882010a9882010ac462010a446201, 0xac4a2010a44a2010944a2010b988201, 0xac4c2010a44c2010944c2010b54a201, 0x9ca22010b54c2010bd0c2010b48c201, 0xb48830109c883010ace22010a4a2201, 0x99ca3010bd883010b5483010bd08301, 0xb48a3010b9ca3010b1ca3010a9ca301, 0x9c4e3010944e3010bd8a3010bd0a301, 0xb48e30109c8e3010ac4e3010a44e301, 0xbd8e3010b54e3010bd0e3010acce301, 0x9a0c4010ace23010a4a230109ca2301, 0xacd04010b49040109c904010ba0c401, 0x8a4e5010bd904010b5504010bd10401, 0xba4e5010b24e5010aa4e50109a4e501, 0xa45250109c525010acce50109c8e501, 0xbd125010b4925010a4925010ac52501, 0xa4a250109ca25010bd925010b552501, 0xa25060109a5060108a506010ace2501, 0x9c906010ba506010b2506010aa50601, 0x9c926010ac526010a45260109452601, 0x9ca26010b5526010bd126010acd2601, 0x9a5070108a507010ace26010a4a2601, 0x9c907010ac507010ba507010b250701, 0xacd27010bd107010acd07010a490701, 0xace27010a4a270109ca27010bd12701, 0xb5528010bd128010acd28010b492801, 0xa4a290109ca29010ace280109ca2801, 0x240000000c000000040ace2901, 0x6c0000005c0000004400000034, 0xb40000009c0000009400000084, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x334000001d4000001c4000001ac, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x8a40000089c0000089400000774, 0x90c000008ec000008dc000008c4, 0xac400000ab40000099400000914, 0xdd400000bb400000aec00000adc, 0xe0c00000df400000dec00000de4, 0xe5c00000e4c00000e3c00000e24, 0xf0400000efc00000ef400000e64, 0xf4400000f3c00000f1c]
private def c_9_0 : List Nat := [0x402124b25801bb018cc5c22a95d92c96003a1e097190044222da894547ca48b00221116d4486cf68fbe1fef97ebf22a008cc5228003e1f62ed76c04a28006d46e251689c562913, 0x34ba46cea520f986eb783b5de670044235116d46e251c1f2906cf67c3e4cefa8ec78ce008846a23138c451b5121f2906cdb6e46e2d1f8137a08df82b820ce183c2096721c19dc467, 0x169fc8a0061b5c5e956b8005a336ba5c5ed70019e20d98d4446ca07b1a5f11b89be639188a3ea3a648f2a62a57801ca2a006d199b200099f02c7e09801b2d73230c011033b9dd066, 0x82be60cfc83bf610ff259d8b65f0db083c5d4799c01108d44627188a365b6dc8d9158664099a0e2196ec0977042fc14ed0684c1e104600442351133b0c8c138a9ac5ed789c622845, 0x7c3e5f4fc7ebfe3702824160d078412ce4768c9f0fa17232908a673401976c20a2a17460269c14e840e204768a570b85c0023442351189c6228d96db72251b11adc32dd813da08f8, 0x65034fe003f1f02c3b001148ca4339a2211a88c4e31146cb6db9128dbd9f0f97d3f204fd823fe0b0683c2096723e1d80d19040b8be990683d942e00442351189b65b6dc8c45224f6, 0x538008b106cc45b7126e1194867340b9ba5a4c8ec0c0d3f9f8067d0b9ec9218450b8000305320060052364fe7e06b114e7d01829907e0005c24be5613cea491a9c14e000b0201e7c, 0x3b17d76780a054107f6982c1cca3e001d65a5a8005d10361f4f8454c9fc1a6e62049b02c541d8f01a5400220c409915322e34b65cee874ba9d6ec3f3b96af031b555000172910ed7, 0x161e05800538b8be5e5cb043e96448b09ea2160001a03018008b1061b5c26685d0005d10361a5b2e7743a5d4453e1c550b53b1f000683886d5000881f4f82e34b65cee874ba950b5, 0x3e0453271018ec22001629cf910171a5b2e7743a5d4455ab0c2cc85db08221e5ca55501100084be97600799000371e042c30029cf82e5d440d2d973ba1d2ea229a076163700d6eb5, 0x3c1382c08531d8ae5b528b8002c08c40ce6925321844e0f2105c000891620062e9a0ce6925321842c0011620d91739dd06974ba94e11031a0e2b52eb218411000ec0c060029c8b10, 0x78519a070232896008836540f67cbe0ce0008916202c4c9c4760601834fe2e291c8e85716001acd5318b8001116128b4a016000581117144be5e533009c2c001145c681604620c2, 0x88b0964663148ceb2389282200880ec9611290345c67001197446000b02245883663511501a4cf1b6dc4c8cfa7e372311463409fa23823fcd1051dc181b078412cfa723b15e32a9, 0x63018764b611e09c163e945421205b4c9600630200cc428b28a2001d858fa120734ca2002897cbcc0531389600290345c4600398d2661b1a0e24a1611400c8610792a97198b00045, 0x451d4403a4086800763c068340073115480634999cee874ba96eb51602cf06e2f97980c10fa249a4f5312c00061d85810513e82da6120a3301600731a4cc36228ec8c99259288a00, 0x3898f4982e0fc00d067184a20076bbc96000d11548e634999cee874ba96aeb388f8920022a91cc693339dd0e9750ec0c4b069fc06c4371f4d8120b86866ac5abacfcbe1f1bcf649, 0x190846695178797a3300114346b248b07eb70d00022e634999cee874ba8924552068d62c388f8963f470a466c7363cde2f21f8008aa40d1ac922c38b98cc3e288fcc2cf458ccdc97, 0x3725c5e1e598b52c6c1b8d0480248275963d20208480008b98cc1a21a6466854b8bc3cb334b9dd0e9750b1d6b54b0d048934eb2c7a62402099837220e88eaa1b800362d5e0b4001a, 0x107cf02500045cc1a3310c4868098ed026d0b8b46e9f380943ab30e80022e6349988435518f4828d1b80022e6330688669419a86a2d00045cc660d10d326973ba1d2ea162d5d633, 0x4601400110eb98cc1a21890d03b34a0c5a35430f40a8c1280022e6330688624340ec3a34128b4dc170b1f43a0008b98cc1a21890d03b4c9a468831aa28d486250142e3d68338fa77, 0x421c180008b98cc1a21890d03b4c9a40c8765928087706000222573068cc43121a0263b4c9a42e054f83050c4598190ecb25170ee05000443ae6330688624340ecd2421aa8c7a05, 0x128752ee6330688624341a40a0c210d5463d46018c4876589c50d43205556752b8140011028943a9773068cc43121a026994f9c050205a0c0620c4633142c42a28cb2c12fb08f04e, 0x74ba96a2c0e9a0ba3b09b101a0500045cc660d10cd2e7743a5d499121a0260536811420c43a256a1d26b04be780a821980400309805f0e800944e61300be0c000ec0c04490100011, 0x2014d07119a5c5e1e132cc08000281034e6348ec264606a1c406e190a5a40500011cc3b06868261507b48400008811cc660d10c0a711d84c0c0d62014001102398cc1a219a5cee8, 0x3f80ca25a3c1d8be1000010461981c0812000800602e6341c432010042a1e0104b180200883d1cc101590cd0100006808056e068000402b6c3400023680a00730100800089983443, 0x4f1101e0002a0d283d128001271008ec1a2e29018067f391d0ae10000142201049a0760d170410e52103d83af77c3e5f6fd7f090a64c5c024010039090004e292bd6257100007606, 0xc08854b607800081102824e2011d8345c23293d9ee101288854c51e83ce40a0b26da2742b3513c440500022040280412711d8345c527b3dc4610128a844c51e94cae9b689d01ed4, 0x48d95eb12b8280011028100643520f9ef0a85945ed0c03434d70e1182400040d00412711d8345c230521c0c03621fcfa130905d58be0793ce8dd3f00c00783d83ca08a078000811, 0x1010c1a634d0e0e4b026af8f414072880e026480800110280c12367a83ce80a2a8b872981010c1a484d14d605826af8f414692b4ca0d0002812031e1581a0f00154729c068000a03, 0x341687616129f4e4180b930f2090000834034cb749407000440405218d98cf57b0f9ee030001406091b3d414392a83ce8020b1c870534d00800110280c12367a83ce80a2a8b87298, 0x26ab9822a0da20120002004325a4381c00020081022c6438ac0600010440a0300a640ef67bbe1f2092babc484e0ebedfcfd008000e0958824000202810069900938181d7b1d032f7, 0x1bd5ecf703874bb0281b79bee0708ac3c0905305ca4d561cc186147b89c6e404800061d2e87814c13024442780a2fd986506000061b2da3c140002804081115bd5ecf7038756058, 0x4060202bd9ee3e4c968121d57975081e35820f1196087112b127820000501805eaf67b81c3a5d049ac10782f979824d4487c389104800040305820261566020001a028102201, 0x3008440a430080002024c8040001012dc060004010020303866145135818020004069ba08003d41008]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 480904 767648 autsM_0 autsA_1 autsB_9 specs_9 [] 9 9 511 63 145 53 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 767648 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_1 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 1564320) = true := by decide
private def ptags_10 : List Nat := [0x5e4710005a471000564710005e2710, 0x5e2810005aa71000568710005a6710, 0x526810005e4810005a481000564810, 0x5e2910005aa81000568810005a6810, 0x526910005e4910005a491000564910, 0x5ab21000568910005e6910005a6910, 0x5e2618005a2618005e9310005ed210, 0x5e6618005a6618005e4618005a4618, 0x5e2818005a2818005aa61800568618, 0x5a2918005a6818005a481800564818, 0x5a6918005e4918005a4918005e2918, 0x5ed218005ab218005ed118005aa918, 0x5e2520005a2520005ed318005e9318, 0x5a6520005e4520005a452000564520, 0x5e2720005a2720005aa520005e6520, 0x5e2920005a29200056872000564720, 0x5a6920005e4920005a492000564920, 0x5a2628005ab220005ed120005aa920, 0x5e4628005a462800564628005e2628, 0x5aa628005e862800568628005a6628, 0x5a6828005a4828005e2828005a2828, 0x5ed228005ab228005ed128005e6828, 0x5e2730005a2730005ed328005e9328, 0x5e6730005a6730005e4730005a4730, 0x5ed230005ab230005ed130005e8730, 0x5ab238005ed138005ed330005e9330, 0x5ed140005ed338005e9338005ed238, 0x5ed340005e9340005ed240005ab240, 0x5e9348005ed248005ab248005ed148, 0x99062010910620108906201005ed348, 0x9146201089462010b9062010b106201, 0xac46201094462010b9462010b146201, 0xb188201091882010bd462010b506201, 0x9c4a2010944a2010bd482010b988201, 0x944c2010bd4a2010b50a2010ac4a201, 0xbd4c2010b50c2010ac4c20109c4c201, 0x9c883010ace22010a4a220109ca2201, 0xb1ca301099ca301091ca3010bd48301, 0x9c8e3010944e3010b50a3010b9ca301, 0xace230109ca23010bd4e3010b50e301, 0xbd4c4010ba0c4010b20c40109a0c401, 0xb24e5010924e5010bd504010b510401, 0xac52501094525010bd4e5010ba4e501, 0xbd525010b5125010a49250109c92501, 0x8a506010ace25010a4a250109ca2501, 0xba506010b25060109a5060109250601, 0xacd260109c926010ac526010b510601, 0xa4a260109ca26010bd526010b512601, 0xb25070109a50701092507010ace2601, 0xbd507010b51070109c907010ba50701, 0x9ca27010bd527010acd270109c92701, 0x9ca28010bd528010b51280109c92801, 0xace29010a4a290109ca29010ace2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1d4000001cc000001b4000001a4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x8c4000008a40000089400000774, 0x9140000090c000008ec000008dc, 0x9b4000009ac000009a400000994, 0x9fc000009f4000009e4000009cc, 0xa5400000a4400000a2c00000a1c, 0xbc400000bb400000abc00000ab4, 0xcfc00000ce400000cd400000bcc, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xef400000e6400000e5c00000e4c, 0xf3400000f1c00000f0c00000efc, 0xf9c00000f8400000f6400000f4c, 0xfbc00000fac00000fa4]
private def c_10_0 : List Nat := [0x91c924b2693ca2532a5a2d000b473ba1d4eb764ae5f3005098fa7919ad000c45b96e6000090a8fa7919cbc00e13fbb1d8000fb065c005fb04c6c1002896e3f1634a5a005027c5f2c, 0x388fc58b85b2ecde6352b1d782d398f0d47a648105a00709ecec994f0d07ca439800e2733ab48e200709d8f6e271b91cae62db9c005b1da88b6003b1edc4e37239640e673ba1d322, 0x163505a0016cb064e13b1edc4e3723943f2e732d26062739c4e43f162e17cb6378894ac7352653c341f2547c001e1a92aca1f1a8012c19384ec7b7138dc8e59687e5ce65a4c0c4e7, 0x500743ebf3a800d26735b30e600198ed506f000fc58d26a1c85800960c9c2763db89c6e47291868844ccb878e636001c27b3b1e8fc3435000dc6c680f8012c709d85a3e512dce43f, 0x3b1edc4e3723946646161bd50e639a645ec55193c4c6d4db20d026002d59a4c3a2b97a4f278005e9f19278d2674d8bc0030179d540274f1a4d6c61780132c51a04cf49e000985eb7, 0x72395ccb416b9d4498240b400e13d9d8de3f16800140d68145300302b181400709ecec793e8cc4e00960c85a271f1a8326c5189a5c62130025832350644c84130005b2c138f864e1, 0x1309c32184024c142d470bd300302b3076a26098cccc042884689a45938060016b84f62613861260a3b0cc5ea217800f6762b0ccf2190c239165017801c27b1309c3093051d9c4e3, 0x130785ab80a8347c1500384067f48a48346a181d8f68c130d05aa939a608c1e13a8988c13192c2a4d5f2b4e41500384069149068d47f3b0ac80d2699d05a003d2143c2600384f676, 0x3fa45241a350c04e15730b50a26248bd06a9388ae60b5069b8dad164298a23d4c29c0e354580c00e62e0bc00e13b1edc4e3723942ae61a0b478a916801c2033fa45241a350c04e8c, 0x47aecca160004c16b51900122920d0c0002d462fd801332ad5460b17800067a428717ec0328b4002701855ae270005406d61380006d50a801c20301801c40301801c6763db91ca03, 0x283093050002aee78bc064001380e41216c231f5007dbfdf8fe7e8bc00030a9c45a2f18064263251870c4840b0d60688811707699541682c0001854384919a6550731a8003416, 0x8bc66351b8e47a3e72214bda8942206c00033ca10361600054683c548340015019c42c462045e41188cc86351b8e0bde530119e464514c02922830681486c31e81400928e851a63d, 0x380f87c002d161623d0005406050dc0a1b158243a290589c1a250884c2a163d240b4687e12071701b000c0090c2400152c5290f4002701855b2db02b741a2d180642c33379f47e2c, 0x3ead450a85b97e5c972c95514c60d1a126cb088680015019cc78c4168fc50193c92400030a8143703810c9e4481e1705aa3180f833300b0fc36000a80d52c51e8fa605b142609000, 0x57a2986140a000f2840f87c0003138540a1b5fb00cab81f0685a4651361182f81c0892a91ec46202444a091c4e1088934210009c061b6c015182f81c097ec032ae07c49548f4320b, 0x88c40e2285f45ce5198fc6a3d1b8e06800a80a17d3814003116e5d0a00006270286db08c5fb005f0332c09703e24aa47a1a16884307d0a0a00a000a8f88ca25417c3e971c964aa78, 0x23214c82681c0876571b22d66384a0c440814ea3542062a03154b93081800873b8d83e001380c2b11883600a7d118b8f47e2328982630e9925c140d21cee370d8004e030ab620702, 0x4b3e018297a3ddea1f000540a461307c3089430e836001380c2ad881c08651188014363d3f0b84879230983e064b3e018297a3ddea06002e18a5e060004e030a815b01b1e9f85c79, 0x13855b0060dc46203d3f09207020287d24873b95c968b5103ca62162831603c61298820c0009c06d8148802ed3219054c21002e9584a100004e030ac4620246c40e0432028611257, 0x30849822428606e77130004ed802a251c4a1100162b22c884001570098781b1bac564590f800067e548a456d2699d036001380e23106c0147a7e120303cb8148ada4d33a0300003, 0x6e379be32028303e263f0b93073548a5e8f57b818f8f8030004e03131f8182e4c1cd522938c462024033600a22100600e926405c1e0e67018000313815b1038144620da6e379be1f, 0x3eaa0500c000f4aeb0060002a030cac40e731e0112ca77003150c41f08ca8a33c8788e384aa994225303180e00210a8247906000062154a6452135581c00270185623106c40e04da, 0x6e379be0711010320c8f808faa81445e3d198e46a3602000f4aea9551c404c46114c04000a864e63c02031840b04a8d4c644203950c429810007122b3c1c001380c32d809844400c, 0x1dbbe050d774121c33828fcfb061a8ba0ea34c94808001385406056c445b4dc81c4204de6f81860190380876843cb04c61d3212e5c230d05004001385406056c40e04061844620da, 0x38002a7a3f0d00c000a80c041623010663d81c0864f21fcc07ca32e07132040000c2a0401058faa8140b22f207946233211946a371c8f47e5e4239251a844020002a03010588c73, 0x1c0c1200020c0047a428140e00018700a000a80c040502064300781a260432793cdeaf67c129204c0e1f80800018540819010183807429180e00018103019010145c1c052414463, 0xc48030000e260f00056280e0000e300c0001c120c020c00c0d05038367721b49a674050000629070002a34060000e0204c08640c79024000a0592018000a90016000a8f01400, 0x8781400030101c20040000c0404008040003048280c850280c00027c82800030201c1a0b0480005160380005010200004ed0180004041801c12060282819158b838160f5c4480602, 0x1020098a010000c0a02040080002]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 480904 1564320 autsM_0 autsA_1 autsB_10 specs_10 [] 9 9 511 63 142 39 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1564320 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_1 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 768928) = true := by decide
private def ptags_11 : List Nat := [0x5a471000564710005e27101803938b, 0x564810005e2810005e6710005e4710, 0x5e6810005a6810005e4810005a4810, 0x5a491000564910005e291000568810, 0x5eb210005a691000566910005e4910, 0x5a4618005e2618005a931000569310, 0x5a8618005e6618005a6618005e4618, 0x5a6818005e4818005a4818005e2818, 0x5e491800564918005e2918005a8818, 0x5eb218005a8918005e691800566918, 0x564520005e2520005a931800569318, 0x5e6520005a6520005e4520005a4520, 0x5e2920005a6720005e272000568520, 0x5a9320005a6920005e492000564920, 0x566628005e4628005a4628005e2628, 0x5e4828005e2828005a8628005a6628, 0x569328005eb228005e6828005a6828, 0x5e4730005a4730005e2730005a9328, 0x5eb330005a9330005eb230005a6730, 0x569340005eb338005a9338005eb238, 0x5a9348005eb248005eb340005a9340, 0xb1062010a90620108906201005eb348, 0xb94620109946201089462010b906201, 0xa988201099882010ac4620109c46201, 0xa44a20109c4a2010bd082010b988201, 0xbd8a2010bd0a2010b44a2010ac4a201, 0xbd8c2010b44c2010ac4c20109c4c201, 0x9c883010b5622010a4a220109ca2201, 0xa9ca301099ca301091ca3010bd88301, 0x9c8e3010ac4e3010a48a3010b9ca301, 0xb5623010a4a230109ca23010b54e301, 0x9c8c4010ba0c4010aa0c4010920c401, 0xbd904010b5504010a49040109c90401, 0x9c8e5010ba4e5010aa4e50108a4e501, 0x9ca25010bd925010b4525010ac52501, 0xa250601092506010b5625010a4a2501, 0xbd1060109c906010ba506010aa50601, 0x9c926010b4526010ac526010b550601, 0xb5626010a4a260109ca26010bd92601, 0x9c907010ba507010aa5070109250701, 0xac52701094527010bd907010b550701, 0xa4a270109ca27010b55270109c92701, 0x9ca28010b55280109c928010b562701, 0xa4a290109ca29010b5628010a4a2801, 0x240000000c000000040b562901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x1ac000001940000017c00000174, 0x204000001f4000001dc000001c4, 0x56c000005640000055400000334, 0x7740000059c0000059400000574, 0x8b4000008a40000089c00000894, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xabc00000ab400000a5400000a44, 0xbb400000aec00000adc00000ac4, 0xdf400000dec00000de400000dd4, 0xe3c00000e2400000e1c00000e0c, 0xe6400000e5c00000e5400000e4c, 0xf1c00000f0400000efc00000ef4, 0xf4400000f3c00000f3400000f2c, 0xf7c00000f6400000f5c00000f4c, 0xfbc00000fac00000f9c]
private def c_11_0 : List Nat := [0x2311a4422a388800012c8ac16000081c0e001b4dc150b1bc1c0066b64040200350040719118c20200039d0ce43a7c7e0700039b20203a7c040003ba00e0060335d222070d0b20e, 0x593d9d6f046bbd34007b3b1da8d00231e2f246001d2f346000040e221991c1021a29168c08998008e21971162246000943b4e1702e6e00008d6661d2311a4522801349b2612d386d, 0x68110b4176a9b48ad625064766e0e9a8748e333d1189a4da710e484e820127e420b0e01b34854c4641882400703c13c66a1380002c221a16538000b0c868874d80004ea7aa693400, 0x14acd682a001e8f629151f052002c9843248000581c2b309fc7e0a1891400ac56940a2ae188002c026796888d068b4812592e0b8766d3eb4c809c18824009f4911862000b03804cf, 0x58154a8b12a00052511218800022d158b859159440002228a4bc28280000416228a582c20cb0cdac42331490000b2cc2eb45a91400592e0ac72000b038042b228e56a6d251a82848, 0x6532c36981b9544cab2e84d982d340240098401546eab1b8002c0e048e48a290c8a890873123c3e283e07944500413036914a924aa69529a0081b000f49273348002c541a19000af, 0xd8014ea827939521e000581c3223164da1914a70a8130d800a6112c98494174b04c000207058122a1c920a045438a582c2311505019619911e7c36b103e080f3158c845731d90c9, 0x59ad16ada71b6dc8e56e399bae76f37dc0e1710986e592e0ac4c00110742e921b8001c111309800050527c4c000b06cc264190d0a61e5213436000b00836d00f33c9a39229dc5228, 0xa15044292f0a0440007098c27f088291e26000581c02320d06d0212404fa29130980002072c966b45aad970265d401fe457d3e1eef51b8e414114fa488c26003f1fa45000081cb2, 0x6a9a0d8011d0340002070dd3e5358840de7201a78108608ac8263615970d0173611d4401339d82a0d0e2510458258e0be010007042274807000011f25002000e8fcea37000380411, 0xab118a1928828229f491182a000f890329223064001f1227c3200070085215288282214491a8da4a0a8003e2449064da15000581c02151d44c22309906853123d5b0b114bd9ae10, 0x449941e2100110ccbf1d07c00bc5d87000197c87032000116964b35a2dd721c003f16cb80c8002af97d054000267beda2d369054000275215d60d0a8340002070a582c22b16a06c3, 0x131fd323a4522c7e07001288c6a13001d2b1081bc2859309282e96108000eee7f3d8425308ac4202613970d03a361ac2e07000ec867f448ac4e000e970863f44898000743a7c863f, 0x498436641a0d8a662123d41ab159bd9ee105a3e0de6c0a86438bd5f07c027d5f820e49e0180400020b039eaf67bbe02ab35a2d5faea4681c0201003b9ecfe7481c64131083cde10, 0x4b8200002359b08c171d9d40e000498402920380400160101d9e5a223403a3218a1c800700058040e1521c64e3038a4505e3b80c9ea703801c807038002ce50eb99ce07000082c0e, 0x68345a4442e10cca8e28824c23a03820061001800040e7a230b49a59184643443a485c404e810060b2183406000727406863a2a90225090c0b60d00008845231a84160b0026468d3, 0x67910cad0218c808870881000020b0399ed07a230b49a4d984fe0a4e8c40a1d3a81000010705006000480402000b18402392e110862e019f48092320d0a6890080004160700472cf, 0x1e97c1a0007004101111024ea0b000382c054e829247f190d146090000c042a2219486080000c046f03800082a03a1c1004000041c6408820000e008580a320f01c0003010581c01, 0x2d83c000707020020b43824208b021fca40c41904405b060001c1602878643a390601a7106800040e029c8286f080349e0f0883400795308c220003124665f078001c0a50220182f, 0x69f45a7107818a40c1aa19564f20880e6060001c1c080082d0e090822d3205021fc14a049818343d2d818000707020060105a1c121045810fe0a3e8b532051618018a049818781a, 0x4841169902810fe0a069f40c720603c2252030013cab27a811041088001001038381687048413205021fc14a04993c92a60780046352b8300007040041c043f828168704841328b, 0x602008880200010210e0200008107501800060101008000e0a014041e010000426231b404000200c060000838fe0a1881806030000c041d1497850030001c1c080080c1687]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 480904 768928 autsM_0 autsA_1 autsB_11 specs_11 [] 9 9 511 63 129 46 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 768928 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_1 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 1022624) = true := by decide
private def ptags_12 : List Nat := [0x5e6b50005e4b50005e2b5000078063, 0x5e6c50005e4c50005e2c50005eab50, 0x5eb450005e9350005eb250005eac50, 0x5a6d58005e4d58005a4d58005e2d58, 0x5e4e58005a4e58005e2e58005e6d58, 0x5e9358005eb258005e6e58005a6e58, 0x5e4f60005a4f60005e2f60005eb458, 0x5e5060005e3060005e6f60005a6f60, 0x5e2f68005e9360005eb260005e7060, 0x5a6f6800526f68005e4f68005a4f68, 0x5e3068005e8f6800568f68005e6f68, 0x5e7068005a7068005e5068005a5068, 0x5e2f70005eb468005e9368005eb268, 0x5a6f7000526f70005e4f70005a4f70, 0x5e5070005a5070005e3070005e6f70, 0x5e9370005eb270005e7070005a7070, 0x5eb280005eb478005e9378005eb278, 0x6a182000421820003a182005e9380, 0x542020004c2020004c1820005b982, 0x53a820006b2820004b28200043282, 0x5cb020004c3020004c2820005ba82, 0x5b90a0005390a0005cb8200054382, 0x4b28a0004328a0003b28a0004c10a, 0x4c30a0006e28a0004c28a0006b28a, 0x421920005cb8a0005438a0006e30a, 0x4c1920005b992000539920006a192, 0x4c3920006e2120004c2120006e192, 0x53a1a00043a1a0005cb9200054392, 0x5439a0004c39a0004c21a0005ba1a, 0x543a20004c3a200065b9a0005cb9a, 0x4c3aa0004c32a00065ba20005cba2, 0x65baa000653aa0005cbaa000543aa, 0xffc00000ff4000543b20004c3b2, 0x104c000010340000102400001014, 0x11140000110c0000110400001054, 0x1144000011340000112c00001124, 0x132c00001324000011640000115c, 0x14540000143c0000135400001344, 0x176c000017640000147c00001474, 0x177c]
private def c_12_0 : List Nat := [0x77783778009b53530045825a45003133749400013a77784083005a30651f216e6c225a002c3075733130003a3e775a00830101005a93949597989699019a01, 0x2e277b5c4527002c76751025115f4500455381783a33652c66946076752827740f0e5f27002c9476752810115f66001f6c0823486d2c2266673333006c6e226c, 0x75905004f5d0303005d4f05090a0c5502065805004f5d050500015a8327334e533744542700783a33489b0c4b4c37370033653300012c272700015a94753274, 0x62030f470b00020d94490a0c550a005d4f0902128a4609005d4f076203176316044b090018196307005d4f0502066c236d572219580500055d4f560b08045503, 0x23570400012c3094753211742e0f600d00013a3c3f14793e166004004f5d0504020a65128a460200055d4f076203141765630f11044a0400274f5d0509650a07, 0x32742e0d12537c5b4d669c9d19000133651f6c2123536d201800013a3c3f798a7a713e400d70122a7e803817008485120086877b88890d0001040d651f936c07, 0x10b183a833c3f797a3e0d127d7f350b00012c3094767532742e0d127d7f250b00010b020417182c3094767532742e194525605f0e0400010b021718302c9475, 0x2b7e742405000231260324757629040f0e612d2f7b040002312603247529765b5e2d1110610400027d7c420300040b0202004f5d050209650a0762030f470200, 0x1c1b6b0500021e1d6b0e000207090e348b038d41907e91390a0a000264090507248b7d7f8d1c411b907e6b910a380e0092720a008a6f09007374320700024243, 0x347a14136107004865060600020607031a6c089b52060002411c7e1a6c6d23070002421e6c1a060350410c510600040504000205070a24037f4136357e290e68, 0x207040664093403411c7e80391b72690808007e80280800020406363f0334797a39073b3d7b07000204063f36033479397a075e16156107000204063f3603, 0x601033007000603180600040383170600030b040002040607088f090a34037e4103008a8c8e0a00020807040642397734037f25096a1e1d690900021c1b6909, 0x10602032e01000605020007010d0100020112010008027e020004024202000402430800]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 946323 1022624 autsM_0 autsA_0 autsB_12 specs_12 [] 8 8 255 63 81 21 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1022624 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_0 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 1046176) = true := by decide
private def ptags_13 : List Nat := [0x5e2810005e6710005e4710005e2710, 0x564910005e2910005e6810005e4810, 0x568910005e691000526910005e4910, 0x5e2618005e9310005a9310005eb210, 0x5e4818005e2818005e6618005e4618, 0x5e6918005e4918005e2918005e6818, 0x5e4520005e2520005e9318005eb218, 0x5e4920005e2920005e2720005e6520, 0x5e462800564628005e2628005e6920, 0x5eb228005e6828005e4828005e2828, 0x5e2730005eb428005ab428005e9328, 0x5e9330005eb230005e6730005e4730, 0x5e9348005eb248005e9340005eb438, 0xb946201089462010b90620108906201, 0x944a2010b988201089882010ac46201, 0xac4c2010944c2010bd8a2010ac4a201, 0x9c883010ace22010a4a220109ca2201, 0x9c8e3010ac4e3010a44e3010b9ca301, 0xba0c4010ace23010a4a230109ca2301, 0xac525010a4525010ba4e50109c90401, 0xba5060108a506010ace25010a4a2501, 0xa4a260109ca260109c926010ac52601, 0x9c9270109c907010ba507010ace2601, 0xa4a280109ca280109c9280109ca2701, 0x40ace29010a4a290109ca2901, 0x11400000034000000240000000c, 0x1640000014c0000013c00000124, 0x564000005540000033400000174, 0x59c00000594000005740000056c, 0x5e4000005dc000005bc000005ac, 0x8a40000089c0000089400000774, 0x90c000008ec000008dc000008c4, 0xabc00000ab40000099400000914, 0xbb400000aec00000adc00000ac4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xefc00000ef400000ee400000e64, 0xf3400000f2c00000f1c00000f04, 0xf9c00000f7c00000f6400000f4c, 0xfa4]
private def c_13_0 : List Nat := [0x114a006162343400494a1a490068373536381b680079076e00686e6f888907820700221b254c820007924e380107000182010010135492000716380700079207, 0x30191b4b1a564e1e4746311a003b4a153000575830150007696a3735686b496c196d4b565a14155f824e2c1e3b1400545a2c5a001718341f3b4a12565600363b, 0x323200475a46265f60323200475a92383626281c521d274d360064161f364700282b512b0064384e101e3b4600647183708485868782923831006e3735681449, 0x420a0a0007471b9c8b31070064899374949b959a96317073723100319997310098973100898a1b001464073146321b223b140064702b72527329745132320036, 0x7375767778810a0814402308006f3d14005055230a001a1407070007470a336331381017183b20214407006e1a144793941b8b6432823100890a0a009d616241, 0x6e1a646566076747083f3c171700793a65666747340a331700793a6566671b93081791900800648b171700948c8f8d8e1700536f377a7c7d7e7f803a707172, 0x120a006e171a6465660767083f41423c180e0a1b5214290c4f08000a6f2328403e0c2a4f1b006e1a6465666770717a7b384e131e54301218002d2f59122e4812, 0x8080041420f08001a6465660767080a2b5229510c152407001a6465660767080a2b522951173b541c1d26274d0c00793a65666770717a7b47384e131e54154a, 0xe0f452c035d0e003845020f006e0a2f401049110e000c08070a050d4e020101000143035b5d06542f2c4001000b0905065e0d000a6e430c0008070d0a00076e, 0x4122f400e01000a22142b0e00080c0a070506045f2b2504000e88040400433d06255f0e00010e1201001108074c54091f3412006e643511000a6e08070c2f40, 0xa000c08110713090900090b341f0d4c220f455c030900224e0f2c035d1300016e1107080c150e703771132c450e0013160934130010925405065f13000a6e01, 0x10c07060100010708050400040708020200040c0703030009044e040001040400010c08070d09000112010001150e090100090a0900100a0a006e0a493919, 0x30204015b01]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 480904 1046176 autsM_0 autsA_1 autsB_13 specs_13 [] 8 8 255 63 89 24 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1046176 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_1 hmB_13 chk_13

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
