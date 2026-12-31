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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 1534752) = true := by decide
private def ptags_0 : List Nat := [0xc01b28b0c01728b1005518b1001718b, 0x1801738b1001b38b1c01b28b1c01728b, 0x5e4710005a47101401748b1400f48b, 0x568710005e67100056671000526710, 0x5ec710005aa710005e8710005a8710, 0x56681000526810005e4810005a4810, 0x5e8810005a881000568810005e6810, 0x5e4910005a4910005ec810005aa810, 0x568910005e69100056691000526910, 0x5ec910005aa910005e8910005a8910, 0x5ab410005e931000569310005ed210, 0x526618005e4618005a4618005ed410, 0x5a861800568618005e661800566618, 0x5a4818005ec618005aa618005e8618, 0x5e68180056681800526818005e4818, 0x5aa818005e8818005a881800568818, 0x526918005e4918005a4918005ec818, 0x5a891800568918005e691800566918, 0x5ed218005ec918005aa918005e8918, 0x5ed418005ab418005e931800569318, 0x56652000526520005e4520005a4520, 0x5e8520005a852000568520005e6520, 0x5e4720005a4720005ec520005aa520, 0x568720005e67200056672000526720, 0x5ec720005aa720005e8720005a8720, 0x56692000526920005e4920005a4920, 0x5e8920005a892000568920005e6920, 0x569320005ed220005ec920005aa920, 0x5a4628005ed420005ab420005e9320, 0x5e66280056662800526628005e4628, 0x5aa628005e8628005a862800568628, 0x526828005e4828005a4828005ec628, 0x5a882800568828005e682800566828, 0x5ed228005ec828005aa828005e8828, 0x5ed428005ab428005e932800569328, 0x56673000526730005e4730005a4730, 0x5e8730005a873000568730005e6730, 0x569330005ed230005ec730005aa730, 0x5ed238005ed430005ab430005e9330, 0x5ed438005ab438005e933800569338, 0x5ab440005e934000569340005ed240, 0x5e934800569348005ed248005ed440, 0x990620109106201005ed448005ab448, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620109146201, 0xb4462010a4462010b9462010b146201, 0xac862010a48620109c862010bc46201, 0x9988201091882010bd462010b4c6201, 0xb9882010b1882010a9882010a188201, 0xb4c82010a48820109c882010b448201, 0x9c8a2010b44a2010a44a2010bd48201, 0xbd4a2010b4ca2010ac8a2010a48a201, 0xac8c2010a48c20109c8c2010a44c201, 0xaca22010a4a22010bd4c2010b4cc201, 0xa48830109c883010bd622010b4e2201, 0x91ca3010bd483010b4c83010ac88301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xb4ca3010a48a30109c8a3010b9ca301, 0xac8e3010a48e30109c8e3010bd4a301, 0xa4a230109ca23010bd4e3010b4ce301, 0xa20c40109a0c4010920c4010bd62301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xbd4c4010b4cc4010ac8c4010a48c401, 0xb4d04010ac904010a49040109c90401, 0x924e5010bd624010b4e24010bd50401, 0xb24e5010aa4e5010a24e50109a4e501, 0xb4ce5010a48e50109c8e5010ba4e501, 0xac925010a49250109c925010bd4e501, 0xb4e25010a4a25010bd525010b4d2501, 0xa25060109a50601092506010bd62501, 0x9c906010ba506010b2506010aa50601, 0xbd506010b4d06010ac906010a490601, 0xb4d26010ac926010a49260109c92601, 0xbd626010aca26010a4a26010bd52601, 0xaa507010a25070109a5070109250701, 0xa49070109c907010ba507010b250701, 0x9c927010bd507010b4d07010ac90701, 0xbd527010b4d27010ac927010a492701, 0xbd627010b4e27010a4a270109ca2701, 0xb4d28010ac928010a49280109c92801, 0xbd628010b4e28010a4a28010bd52801, 0x240000000c000000040bd62901, 0x6c00000064000000540000003c, 0xa40000009c0000009400000084, 0x114000000c4000000bc000000b4, 0x2740000025c000002440000022c, 0x2d4000002bc000002a40000028c, 0x3540000033c00000334000002e4, 0x3b40000039c000003840000036c, 0x554000003f4000003e4000003cc, 0x5a40000058c000005740000055c, 0x5f4000005e4000005d4000005bc, 0x62c0000062400000604000005fc, 0x6b40000069c000006840000066c, 0x714000006fc000006e4000006cc, 0x77c000007740000073c00000734, 0x7dc000007c4000007ac00000794, 0x834000008240000080c000007f4, 0x8d4000008bc000008a40000088c, 0x9240000091400000904000008ec, 0x9b40000099c000009940000092c, 0xa14000009fc000009e4000009cc, 0xa6400000a5400000a4400000a2c, 0xadc00000ac400000aac00000a6c, 0xb3c00000b2400000b0c00000af4, 0xb8400000b7c00000b7400000b54, 0xbbc00000bb400000bac00000b9c, 0xbec00000be400000bd400000bcc, 0xc3400000c1c00000c1400000c04, 0xc8400000c7400000c6400000c4c, 0xce400000ccc00000cc400000c8c, 0xd4400000d2c00000d1400000cfc, 0xd9c00000d9400000d7400000d5c, 0xdd400000dcc00000dbc00000da4, 0xe2400000e0c00000df400000ddc, 0xe7400000e6400000e5400000e3c, 0xf1c00000f0400000eec00000e7c, 0xf7c00000f6400000f4c00000f34, 0xfbc00000fb400000f94]
private def c_0_0 : List Nat := [0x4250812de4000a32892078c007809b268c43f0f7064a32b0c00c1e12b52b1a9252a8a8445e20009323d0c78400779df0b02a33de00009a26cd677c000b42b33dde001dc4001d104af774000603c2b1dc, 0x15457968649ab72189555566295762d58631596355a6395b63d5c0b95d798007809b269e278de54ade62b4343a044444aa2a525788001b1252a4a7445e6001e424ce47940024c342b4b3188581e8e5, 0x799df79cad1c473160b6130eb7a44b7a908235ea000e21c4582d84c12ceb4200b365ea1992308911484767a8003e0db1d846445ea0004c46d09105001703c36de9001e7368290acd97a0000b02a365e7, 0x1d91b0802348d11129ec000343882b2b4581c5eb3ac2e130e503dec4e9535454f52d4d531eb00104428661d91b3cc197b0000d02b2b4581e85c3950912c2008d084448d1d9217ac000d0e21e89a26d28, 0x26c9a7b8f23e0fa7b0161d85638d1b03823415ec0002e3ac0c234e54250812dee000343887a2689b4a0da308290accb2b4b71c4581594651d482d149529eb7b02e3ac0c234e54250812ded000f23e016, 0x364ad2cc7a7a8f7058193f0701c9003cca51d9e14ac6a4942008d3d7ac002689b4a1e67a1ea791ea0009a26d28798343887a7a82932cd97b42a2b4b71c45851947521ec525eb529ea000340a8ad3887a, 0x5fd545795f58161589635916559947521495294c5354e59cab57c000d1142689b4a0c43f0f77adec0b42b33dec000ad2ecd71c82e551ab721894018a2858b6458c6418d639ec0009a26d280d1e60a5e8, 0x390e80c0ad588c43f0f71c81e401600009b2687340161078a1295df4c01d2351e5880046d201b0a44ad610007a3cc767809a0d1ec7a8ad2ecd71cc580b84c57d00394381711e4c0a458000721926ad68, 0x26c3013917111064ad6459400590c43dc14214e5590001c46946d642141439564000c124d2b59164000ad3043f24cb641885590001c4703f163001e23cd60784e20d0303a162001e026c9a3cde1580b5, 0x284a577d300748d479e10009a26d661d8f345d671a52b46c3f59164000c43dc140796641967500aa2a5255980029ca8495670008a1d8e5425170fca84ad660009b269e0589632b4342d4e43a16559400, 0x3d41a598005949b269642b4b358c763cd640016526c9a0d0b539166591067886c785640009b2690659de1124aa501e24801d77c140a4e531ccd149e2000a1294fe4f466788002689b59d2546ca95001e, 0x50087079092f40f7bc0059d2a311e23785517cb6424497b400311671bc73168b61252546ca90fd403f8a178800590b50b02d77d640009b2687a1d9643cd1759d2b59868465250686977cf7071e1000c2, 0xb259d057bc0f124e5220cd438207bc00785df0b02a2f5ed0002d0acbd7840026c9a784e24183459d174a830591ed7bc492a9407c0e521cf716855379640000f2b0bd17c1e3ddf0001674a92546ca9, 0x2bd2d07def000e44c8ed21c4e2d9ef0008f0c0ed7880045d2a23d650009b269645947a389060d167415170c1ed7bddf311e2378af17df22d90912564000883350e399f15001d21d207c80007c422bdf1, 0x2789d424e54346908c4e3f0b2151f3000e459c8843df21a4a63dd2d21df2000e44951b1a0873f0c24b45a09caf7c800590930d1e23cce41e89a26d6559ddf310694951b089ef279092205a1548743ccc, 0x23d327d0462d8e5049f30011b424a10492f3f4c4171f4001f3495091a045278c23d5320408638df300069118c4394127cc005916524c9b268343907a788f37bdf27cd323b44e134e9218f5464687bc00, 0x21cc831908195f5001ef2cdf22689b5916559d0f7ccc43dc1c2853e7d0007a8522fcab0b9f3001ef2689b5916559c933907a2cded7cc887c90f3cc8f4c88746cf7168662bd5f0b0d87a1f2001657ccf3, 0x581632b5f55916524de0420553f0681512541ca6275f44c9f40007a229e07d4007d47a5808a580007c9ef268b37d5ea7cce70b8bf3506f0b02a321f50016424cf323d327d1ef2cdf226cc43dc2d0adeb, 0x4841395f70011b42441048b67d8004b532279093944b7d0007c9ef2689b5916559c93581632b5f57d08843ce71092d21df646d60001f27bc9a26d64595672208743ce73dc2e199ea2fdf6001ef2689b, 0x9b2696424d657bdf2581f47d87a7dcad795637b0f31d9600009b59093595ef7c9607d1f61e9f7780f31d9f7000b37d9f77e0b6394127d800130411184b39cdb3dd081d07e199167e0007d869310f7, 0x26d6078d2b59dec591ef0651b584aa2b4493940f4dc64050af5840026d605909a78ddf2d8183d5194806a2843c3f8de1bdef0016026c9a0d0ad2cd631e9621d8c0591e558441064b67b000310f706564, 0x5901946caa124e503d377bc642bdf70009b2c8bd7c8ed7d81e7c11b394497c000310b617c49425f60009b269ef77c1d04cf54645411ce37c8000781446ce5125ef001612b0c00c0b31e876589610009a, 0x394e92784d3b5ef001ec2689b581e34ad6158cad7c04e134b6394e97bce4218f548059078af584002689b581e34adef270b54c07a1f90b7bc002689b59d607c1647dcb67d849414ed425f2190af7c000, 0x9d3e490a124d2d7e40024c0b3d929055f8001f227c9302cf60541d4c5f700029369df5515e5a17f649ab6b1c83d9ae055b06ddb16d9b36d5b47c800218f548059078af7c0007bc4e3b49e2750d7bc00, 0x248f60541d4b13109c5c4210921dfa0011b0b029494274b50821df8424ad189fa000b61404e7e1092809e3b5f8000501bc4e37866124697e0ed2788f275177e50d2c854204f57e0000d517061204643f, 0x439f80006f7c9f77e8660b0290541d4a53f17027421fb4cc92275204dc991a4fb26dfb000a521d3e2d86c124ad7ec001bc2c7e89426c994252e3d8fb1ec87154b33910c0d44f274ee7e8001bd1b7e89a, 0x138de479631d0fe335e4584001bdf82bcc32689b4a1e4798d90a82b369e40006f7c82c7ddfb3d92d26827465f8400182b0c00c08f2cc7a1d90c7e0001bdfb3d89a7c9f77e8660b0291c4692b5f814855, 0x1612689b581e33912d1e8b3139ec4aca9125257b0003b4e41e89a7889e424aa2990f1d123485ec0a0232f5ec0009b77cc409c6e2bdec0009a26d6078dec584933907a2cdef219f03d520310b6164a1, 0x24c9c051302d4af1e86442cfc3dc511c81631df00009a26d6078dec24d2b7c0492b5631b0fc1c8f73783c7b0002689b581e324d2b4951b4243c271300e4eb3a8473b1f077df6038ac7c000064142f5f0, 0x795ea4acbb1b04c46cb6065610016126dec2d8e57c12d7e91b3dc281b8af584007c0e41e8b32689b7e1067896078c19301637e829030162bd293f8657e800334d21d1fa000a92a9257e0002689b581e3, 0x235237c0005856026deb77cc42d82a7a84c0f0ba7ac00585600adeb7b0e51303c2e9eb001eb0d09a26d6078c124ace27e0261e9084949c090eb3502e7b0002689b581e3584342b4b358c7a5887630164, 0x48e27ac005849a26d6078deb46cf77a9f00b42b7b026364e54ad5f1304b24c662c5084b53e1f9ea0009b7acf77a91b0d16177cb679c4c12d5f2c4667c1084b4741f9167c0002689b581e324d2b3ac24, 0x26cc41bcaf5845277dea2696078ce47952b59df84448a3350b02deb001e70b15f2bc6f7a80026d617a9eb77cc479c2c57caf1bd61001617a9ed5809b2682d0acb52bcd91e95f1bcfc3dc590f0e93944d, 0x500a20612b11c4938cee205052c85f0c0c07c0005849b2687a221ec7b52d24c0b42dec001f807d0f7b40021c1d481ec001df26cc47a9612696078c521bcaf7ac7a335e44ad0b7e00b4b487075207ac00, 0x57969649c85bd6a5b96b5b56c44c005849b311df2d4af169df001df26cc47a9eb57cd75849a581e37b0e47941302d2b4c1677e015444822291b480b37c08141ddf001f01a4222b0c00c1f00012d46893, 0x389e024c824211b3ddf8299f343c93001612689b581e377d130b42935d5f794e424d2b59df844482228f73345244c0077d130a42d5847a220cd79400585602689b4a0b52bc7a2205a44cf759082364cc, 0x32034000cc3502a7800044c3424c7a2cc9a26d28799e877c00294a1074872bcc830c930a8183d118474fd1602e148b338048235085880044c345849b26893229f5588ad58c93001130d1615809b268b3, 0xd0a2060823d118320ac1602c0ecb31107a12093148881fcc63c8e407c8d4a47a000cd4381f24c001612d44413220ee1889c42c7a0009a26d60585130d0931e8882cce70b9df351e00b02a208f716855, 0x2cce23901144c001e8da5fcf64009b0f0de131e60dcbc3583626c00400a23d8343d07a369c85fd92409685a56a5ad6c5b56e57cb62c0be148821603b5bcac378e13344f034e226c00774b62c1623d900, 0x369545a17f649ab7215f6b1ae6c1b16cdb46d5b626ca5285b76e1132d8b02f85221c402c4e42d4de6e43b134f3004d6264f4160b3388111e80026ca51e8412bcde0f04e3cc32358980c4f42d0ae15886, 0x6ddc36e0a55a56a5ad6c5b56e57c7a2d8b02f85221d702c5716e5c4018fb2342e39006001020189b260313d0de1604f108b33890804406000af30c3626c003695f720c235919264f446006018004087a, 0x460f41e8be2d0ae0f0561a8de4b050180e244c001e8a5018413783c138f30c8d6260313d1182d0ae1586a3892c18006000da551c86ad925a17f409bb6f1bd6f9bf701c1709ac6b9b06c5b36d1b56d8a1, 0x2b458580000b02a3211300102369685fd927215f5a56a5ad6c5b56e018f64003428cf446113580b62c052160825bccc334214140d3884d13cde0180044c06400f60f0de0dc363596000006400a33d834, 0x4c1620012b4f8621990958800019131e960584ad1404d37961001613783c400f3294313d5191146a4a9184ac8f58400104f6400340d8a3460f54646a5840044cb62c16013cb32b45858000379ea134b3, 0x2bcde390442209324c003d5191a9b9000a3295006e00001913588de10450130f6400b32b4340dca3460c41b058425e9188eb58800019130f04e400f32ccad294a10c8fd3105858962001621b1091885c, 0x3b931271dd001b97749577400420e4121df001622d8822c0585840644c7a3d834461b924ddd25493000b03b92c1889c1a9dd3d5dd000a31cc714c1dd2d87f1610b774000f039378ec0d9dd000b34b448, 0x24d003cca121cfd148cd775b977c98475e04c00b234c324c001889f3b9e0001184ade47740001913588b02d8582cc8224ca121ddd4612b0d0fb0c08f384930000644d622c0b6160b35847a77ddd30c13, 0x588003d0a71a12b308110ccad5880009c2244561001e402d3024c002f81d04cee4c49c1e8001e80644d61588b66e093304343d8c33eca121c9846427420133b931270060000644d622c0b6160b35847a, 0x4b0252492b1e8002f8ee0b09d2b52b77d620001d100be24c002c0fe2d852154f41e89333162100e8134ad0452b084254447a000f4331624652c0cc9204ce2338795880058562444a91292b3a011134ad, 0x3882c22889341e4000fe3d011280ad0d4c415509198494f9dd000e43f8f40d0c33a04e2b42c045f24ad3038825271112a021424cc1ec5231093000a13d0b62c05521c7a420e44305f24d6213c4a2b519, 0xd1e5775e92b42c34086150f5324982493117109198694f924095dd00035138c43b45f7d9094f8667a4003f8f44ad30790490d5093105c794003d03430ce424ddd4ad307904927035424c415493000ad, 0x3d85c075094b06909d24268002f0d60cdec00087104a10b01134086794c432494425eb2740d4b0b21a03c595e5000ed414467ac00045e54245f170ed4bc3c794000d0661a53e4142523d24794003f8f4, 0x139e9310e1281f7269f6424434f89a0006f2c4d72ec52579682d850138af378ba1c4c10d5ec269f0198491a5f923d054a9343b4181709f3d50d00c9a0012542427088a0279377c0001bc3326892260ec, 0x5fd92579685a56a5ad6c5b56e340883396f26800358973518824c00018f40d0f630ca11e84124c877749a4ade50d44e7d8e11e8002b4e20b08b341e5000063d0343d8c32847a1049321ddd3f9e52b435, 0x648a3295435517f579806058260d846158661c93620e4044967c1f0000a32d9090fde43a0460c9177c000214e20fcb02f855134e87b000775e8391e90000b66de8001e85fde6774002687c62000369c8, 0x28ca550d925516864d946559665d986659a6018160983611856198724d887a55f390117b0b60fde43a1f0311f34245f7d49c0e52f7b000270a03adf5000661a5174f4310e4bc7cc000d0c10b0da5a1c8, 0x5fd92721806058260d846158661c9326cbe2f04c7b0000d0c128ca550c2c36954579685fd927219360194605956099660d9761198615996199a61c93621e97b0362f8bc131e9000343042c3695e7217f, 0x7e8737ec0058d1b3dd201b11878ca4401fa001926ad685fd5e55147521495294c5355f0b94f54d517e4007dcb62c0557dc00294a30fc37130c4155f34244b1a5407dc0017df54c9f3000af3695457968, 0x1f10938c4b2552d1e8000d1fb310d60b1e70a9ea57ddd1bcc858cf4599e32941a465fc128684a85e17ce33b85412ccc33d09221fd00119599e34814007068311001bdfc000c4359207ecc13d01a7ec00, 0x7dc001c0f50b1097ad2c4353109df30d449461eb000b32ec8b02d087cc0004deb174904ad1719deb000410dcf67a4000187a28ca53d9430d0c17a4af775ec0a9e77dccc33c887e4b60fc37311fd7cc9b, 0x4c49d7ac002c0c40bdf3000703d42c7ac2f475162643510d1c2cc3c1e4b244827089247ac000b1eb0f0b23845d0392b4c12c19ca9490914250d125f37ac007adf74bc8e4711d265eb0005d2452b45c67, 0x187a1c071324c42c1e92bc2c3d8a1075eb21ce404d2c4c40b7dce858432330d21d561000531e0823351c1d5f7000061e871310b07a4af1c0c93d81d284a50b1eb14cb30d44e4611d125f34248e4c0ea, 0x7dc000b1eb0d09734c707dce82c8e11740e7f917484a30601f474f52847c4b50d259f7000670890641c8b7f80025c340f11747067118a14890907c964b5f7000341f4e80f032139172cc67215187ac00, 0x258974b51d2847a000061e8701c4c42c0c97a4af0b1610d09734df714cb30fc4e4611d19c49285ff45d212081f4252d258060007842496244ed7fc000b1eb7dc323a0b23845d038914250d22cb341849, 0x28441475e97ccb3125092448e3aa00000320ddff7a4492cd6100053584b33882c0a861174d525d1c0dc3c7a51c0002c0a8bd7a400471322851c000350fc7a4608219d17584000d43f460671246b42524, 0x36a0257c6f80c00324d0152020002a79de95515e649c857dc90dc4c7291a2e9cb195cc73dcd73a01000061c07114cc42c0c9470780ca0028ca50fcb3389e9185f4470002c0c40c878264064606b5851a, 0x11c018551bcb657cda79cc12b4341403f138fe2851a1b9091905f3b6040011c01a03310551bcb657cda79cc12b434260500fcfe2851a1b9f84252b191e280c0047006264783d0c12d8a32943250e01, 0x426031044b46a04000b53901180c001e0823ce020000647203810c42c20563e0232482151172686841c63178e44c8414700079c2c0a9545a17f6adc8624d56289762cd263d8c6398d63c00304ad0d605, 0x238913aa07000b047006810723258f0a8322b204000b04720201a04264323d0ac28ca50fc2a324d02245938a0381a0400037131f4469f512d09818002c11c808063cd8f28cc9340f4224590d03538894, 0x820577cd0836c6116d30584000c8998160281e084692d25dff184968256115c892d50d04d61001184883f10cdb3ac5b824001ad180fcb315c892d4e409c1341e0800032264371311a36c6b1944b48909, 0x325613cddc28ca1104ff7fc352cc573906116d307fc002c0412851c584f30f006812051c8c9770a3302024611d821f325d2429ca84b1090388e3a9ff000062c204814723251c26432584a5284418011d, 0x5840047202018b0812051c8c9584f328dff820374686b12d184ad0925161000f328e0580a00462084692d25c61258f84750916c39124eb82000814340d51a2cc6b15d2b3906180000470b001a0481472, 0x3a0e11204f1080e43cee2149e4ad6100006471613106f1cd5f369e731cc12b4347fcb616882228f33f4980c0a11fcdb469ed7e0b543c42470000fc4e3f8db0e5ff0011c01a02584b61bc7357e05369e7, 0x260307e0e14188f8080057de72b4c1584fe3f4a3584000d0a14696136c30134f3300dd0606d4b0630390c584000d0a14687f584303ccc0061ed2d4e409c134b161000481090f43822465101e5ed000ac, 0x808fe2847f46a0447e0813562364b5061ed120dd4ac6d4652c24961000187b4b53902704d2c7b4002c01f4100b4316217d62000e82c8e6061ed82000264980c1f83852b23e040003428ca52151f46899, 0x848e4840d0016101839131ff7cc6f7a95f36a08000f2458657fc00369e77b4005851c018500fc4e3d0e8384340d4c41bc5a7fcfe17ca14251a1b9620011c018b62c05a1bc7357cda79cc7304ad0d161, 0x351a294a1104fe1bcc42658f324d0166033913016c0d001622b406820dc0346f194a5284c44f9164a4aa23909034000d1622b561470063706f194c42658f47cc9340a30f0592c8e13a00d12d2b3ad09, 0x3ac5b430e40dc4b47d092440d0020381a090000d3d0a5019622b5ed57c6f311614692d16c377c2092d439144e07c000034f42952d46961018970ddf0258f9458b54245b1444338209001622b56101834, 0x19622b5ed57c6f3116129485389f04687d0de037fc0003406588ad7b55f1bcc4820e71fc757fdf000006588ad7b55f1bcc455192721c97295e5851c034f428ca550dcb731cd7c06573a0873cb114609, 0x1ad182647b63cb358800589eb1f51a1ad182660063deb000e82d43c0c82c3cd1f7adeb0004121ce83903c0c8613cd174ac675880058406588ad7b55f1bcc4035ff3d0341ece27c11a1048780c0d0000d, 0x2cc577c1184ac34800944690912dba0006b4692d444962a1097c0000d5181ac494692d424966e8000180d1cc72324c4585ed7adba58800588a32943f215432cdeb50c008058f0c9eb001627ac371411a, 0x1e9f7000990c918385e9244b3424497c0003a0e40f032184f345d2b19dba0000647161034733107232543589ba28c3f2cc577c0327dce846837588000c8e13a09112d097dc0047cf30ddf72d5f0001ba, 0x4603d399f310d223980039851374e60000e3cd17175fe1e8000c84e63cb3034000191c5840d1cc72310c950d62294a1105ba15df063df72cc3c0d47a2c8e14611d7700e1ac974b124088060018f3ccb3, 0x2a1f54b943000b2384e806037470f345d1f174672912b470003a037384992452e12d1a444a42a118470001cc72324c4034b20a8b3140e63a0e600073310723240d2c82a2cc3501901060e11e8914b849, 0x2b4e81411c000061cc7231101324e615d1c0c84e588e42d461074136e92b1ad1a444961192e398002888345ce341c456e8001cc724043713143584a42891f588004612b250614b90812d610006b44508, 0x20c001b51a44437114e8770007b55f1bc060d0352647b63cc9340795886316d9b351f37d4bc3ad2e4ce0312c404696200035420e412c651b44c4b9232508e3ad62000e6018c446c6f1b95f444da79c46, 0x2d46306d334b0961b51a20c001404c7710818df54cddc0004b1b5417700039a057b55e7217f6ad925511464d946559665d986659a588f457c6f0181a290a220cc92d1dc41c63420e44304b0dd2e47c91, 0xe60191c814837b55f7c0e880c4e38883000371404c3896212d2e279f5431f0001084685b7d49f3b133101620011439806815ed5515e5fd926adc857d931bd946559665d986659a588f420d01770e4, 0x753339800018e620d1c814c12b4c446c34138491bc5a1b8b23855f468da039f022c864193327883000e343433279204aca47c0007b55e5a17f649c857d691bc515a96b5b16d5b96f3302a3249a1651c, 0x12df74349d0392b3208404d2d7f800189f54ad2d211f70006c1c4de2c8e11300e36d0d19862171357cc001404e379f0000c420c06304ad0d050138f630cde2c8e117ce63589a0cc862b9331791c0000e, 0x646cc444cd6620f630cfb06c983d1181b1f70000646cc420d1c1c46c7c0b32308b341f3119057f8af7fd0d41c6209d2b7dc8410d2d4d49c470002740e4acc021090401e37fc0022c8c1c5f01b04c, 0x5fd545a19e67da0685a268da46959365195659976619966947521495294c534a205d33270a066da67945f1a5341994e2ac17000ac3183a198eb69de5000887b5925fc7e4a5161d0c3491e506c093d009, 0x4f88b1f90f7d8002bcc30dd1c00083018c446d1c7b55f199f71a50543809794f630c7e06d3e024000d074489e5000883100646df71a4717b55f199f62a8093d92d500347f49505cf4024007215e6ad92, 0x38a004b9332a09d415f700062250f4800000d5f03d0717fc0024d887f8000b09a22d06045f73d92d7f5887dc000d02d094d625cd44881f7f4000b09a22d067b55f019f606c664612e251f70002c06c9a, 0x2051c5f02cc8b2311c2101d7cd2b1b12e504a7414913ec3425cd3474157cc008012e4cdf327446415f3000830251c019ed5515e5a17f649ab721806058260d846158661c2c2688b7ddfe3d81b219ff, 0x2440e435ff001171e846385ff000f60dc977c0de0c846301054840e298434352d7d5f7000830251c019f7814717c0b32308b341f33d9000d0970dcde0c8c03e0187fc6c199227cc004b941258274b5ff, 0x1f49734df74b8964b41f488a9449231f1f7000833d8340249734e057dc8b2cc4e125f038506175f70000920cf625c7d7cd1c018d07dc70405ff2c8321384641521174a610ceb4b40b7dc00061ff0c8e1, 0x7c208389181806a4b1ff001f320c0947006815f77fc9a075011c1f02cc8480608460a86e46a4152c03890301f700034264fb820004b9411a9184ac948040022c862cd017c0707fc0020c09470063d834, 0x94d0445081e4a83512e0bdf51e40080c11251084b84b7cc0020c060251c7cdf77b42c5515e5a17f649ab721803249a6048b6098361185619877f8f606c867fcf40d4e22512e4cc9d385051180900070, 0x460254442119cb23ec320840020d1c0251401a057b42c5515e5fd926adc8601816098361185619871e4f406cf60dc933a0e480c3213895258e24cdba1e40020d1c0b009018340d5f23d81b7cce24ac7b, 0x24c4e3882100083470090192e7dd1806c933d8e40dc93001ed72009451926ad545fd5e6018160983611856198720d1c0b00606cf60dc933a0950c9336e893000252a1117dc000dc96391f20011c3d81b, 0x25140192e24cf6600b2384e839850130da3bcbb5755e5fd926adc85555c5595b55d5a5615924c0024cf60c8463ed111c4702a901460a46000025c373a03211911484a624c001e40920c210ddf23a203, 0x6e034ac93000063592007479000830191c1e4210d2083d8711c1013241d084001e483470090182124df23d8e60c8fb1c470404c907421000e13a09e1404c3acbb7d48e055084581f398000847920d1c, 0x2ecdb4201502c664a514000060851b3100920cf630c7924df03ec983986c460a43bc46384e82404c12d337d5083bc001b1054449012ca64cce41889c4d4ef000ad3d01b398001c4694444b2a8e8138ad, 0x1c4a240009001140d0501304b445082a069255f5461004cca2600000d1142bc501304b445082a0957d5184cca4450000d0937c0e61b11806ca4450464444b298e448895235334d4624500024ce81304b, 0x8483200e241849084003d834019fb46cc4400551c469305170b07734083000e43d83480ca0305331c4a2400210000620c09084c446cef0d1fb451803a0e411895415112a8a6461222353580c9e30533, 0x20083000f60d009018c446dfb085881f0ef2bdea20cc1200712cdf00840012c364b4e3254ef000f60d0067ed1b31009084501304b0d908255f538d332050050069084003d834019fb46cc4024af39095, 0x25d1c0d009019147c8e425533601812288943514000b338a0360400390490f52238c43224ec4180b80cd3600003d8210dd1c024061f5881f02c814831c47014d012cc490f50638def27d14001f0400b3, 0x500802cce204584000aa2992260c00450f60849747034024064b9f22587d4b580609fd30883151820002c09cd348c1f608002691209d8000021470f6019144b9f22587d6207c4b51209d14000f608437, 0xf60d0090851c25d14609834b584488434ea0534c831c40b1c053325060345d3a8210002c351e802d3a4e8000b0da6adc84e93a000110b13a36954579685fd9366994665956619665d3a0012d124a8, 0x57de6130662f0b10912c4fc951f90808400018f60d0213d11807cc446c6c07c003d83408518470970dd143912d1f4aa600252a47c34d2307c1f00009018964b84920cb33881145000228893410d04c83, 0x304717c0b3211803910812c21000954cdf52809c10d356000007c3408518290067ed1b311ed06d5f2bc661404c12ddd488b11d1087d4954cd3a000060d1fb46cc407c6c2a8493d0c1398a47b4af26d7f, 0x9d850012b4188061000790ad80df660800084c30191b3101f6086c124e639800084c30191b3101f0251806cc11c5f02cc844e8837d4a0270434d582000e44204b4e8000191b3101f0d1fb085182913a, 0x2ecb3054844a53a02d82000214701f024060d6082512e12caa299821c470404c9074e60001f024063111b084c31e4e6260fb1c4694911712caa299820cd84248e3614814e93328021000e3218544b0ae, 0x4701f02406399824b9853d118800252a541074c91807041df0224b3398000181f084e66092e470092901b5060509c62324707c0b322889341850011c2a8a660d180bca406e05609f01c470405820001b, 0x6190861cf4461881b12c4046061c003d1181b06a405880011c06c84814b31404e7c0ed175870009f2813361800398214701f0192e2809e421376094129d1806c842cc50138ed61400074862698200021, 0x470090d608790e214c68000214701f018e60443426608251244b869615824cd01248684641100006084112512e0d51c0253a7cc832cd85000e60851c07c090198561ca4609184e849044a02cc8304400, 0x1b08e4b92c0001f0851c1a0e60440901982615f03888a22484341180b12c4046c4b9870bc8e3ad880011d34c1561c006e5851aa014b0aa2a0134dc90038c04b0001c47040585002053d01b3980004421, 0x7c003695f1bcc926859044000240607c21470111a0e66200b340e27c0711c0c902c0022889340d00011c3981d0b1857c0e24b0803cc323784c2eceb02d084e8275040b0002c074e6461874b02f404eb, 0x3001807c0002c09018da3415f0441f0d035389812504c4b96212c110000b044da57c6f32472814093400607c212d4e480d06095144681f0001f1c8f40dc50770e228a0647c78084001c8f4398a42d5dc]
private def c_0_1 : List Nat := [0x724ba589ca195cb73dcc739cd07c001401f2644c1a205370f40686f40468000891401f0c8782644c1cc534060736cac29040460e31ac0e420ea16c6800072772053d01a0840063e052cc731c853404f3, 0x440b0240607cb53902c04e051cc7218501074214188920d077c8274681f0001107cb50180b0b2051c8734041d3906b4511a084000440b024060dc50130f05181f2643208468388b37b42a649ab7215f, 0x1e80016c6142cd0000651ad0f324005a17f649c857d691456a3356f5ad6e5b16d26800044210341f02ded7a55f1404c144e720c0007c1102c0915e057b58f0a9ab264327ac212b0210008414cf408400, 0x3b52d1ad184183d278dd4b82f60c0d000614186b1251a4b896398001c873404351400d074a42187a365183b418124614a92e29c9c4490b2207a00051324d03b52d1e8dc0001d218d90607a038782450d, 0x7d06610763cd171a4090006e1cc6f57de730434468ad1385007d3a2d5860741f0005a0446427d864348607c003b5ef2789d219330440002c090181107c2103483814b31cc721403540503268dc1e8e6, 0x744f2d4210011b4b89407c00024b01cc6f57cda79cc10d0ad35cb6168062287b46c6e44508468a81900b4acfe27c153b8b513c0d000a40f9332d41302c000180902c0d3111b1bc7357cda79cc12b449, 0x1cd5f369e7304ad0d00d0850677c644b86e2a11a4452402c5526430260fe36c790e0b502c00024b01cc6f57cda79cc10d0b61680607c6e4211a08421000092c0731bd5f369e72b4b6168061909f618ee, 0x398003d0c106cdc000092c0b61606c418830000b024b03d8c30846c3d0c106c7a0000b30cf6024b02d9184181b160c10840002c343d8c303499260790340002c092c0fb4906903400024b02d8061686f, 0x1e0913850511114000f64b4963c0001f496420e7000092c0b60180d1e8833d0c17b55f14866410e64b48d488a85010e484a205c787f09505c00304f402c092d806370a42bd440f9dd389ec2288c0a8cf, 0x3d817024b02d8061e821370252a4581c4b3504fb1201d608783a0be134210000b024b02d80605d1b4b8e7450991ee08490e24185517c44384170000b024b60181746d2e39cc33c0b0084dc16071388fb, 0x7742e148b10840005c0b024b02d8063d8c30851b1e4aa20c7a261064acfb2288c06c692b5170f83a3a01b00017024b6018211ec254192e2a8210000b024b02d87b820e24185517ce1414440940002cc3, 0xd02146d2e1f496094a977d413888a1610c3d0e617ca240017000092d81b0182146c7d4b896390970d0172c10648858108c13e5dd148b10940006c3405c092c0b62a8a620d83419353048d231ed3915f, 0x4b8b6160521990f0840005c092c00606cc11b0624b81b0000b024b02d8067b55e5a17f649c857d691496a5ad6c5b56e5bd705c572171734b8a81990e5d05548513338d41dc1b0000b024b02d80605c1b, 0x649c857d691496a5ad6c5b56e5bd705c572171734b8664897406c0006c1702c092c0b616071189020855f368b958147521e03b860274dd4ed4e095e7344ca5254a0840052d4d5302500006024b005c62, 0xa4d702400018092d8b002c1706c3407cf630c0d298211495f369e70742735d3f054060000605c1b07c0d298aa02c3430cf6024b02d90f2287b438791a4983ec21000092c0b60181b084c17b55e5a17f, 0x540b4180b000060d00b57c731b91a034550542b08cd72cd6549029264980c0b578cdb0e0fe054000195f364c60a415000067791135c230a4cf034000195f22858778c70a4c33646e08d1102c000182d, 0x3642b2b4d74240c1900f1e41f058194bc7a001064ac1b085321e4004ad840e8e1084000f8842d41b0000b05d1b07c7b4180b000060d15f024c31ccd90acad35c16064fe3f602154170003457c0930c5a, 0x364230d11a490841d80d2c000018093642b06ca5290ad404721e8000183457c0930cd90ac732b40b1e86e08d1a20d064ac1b02c0001834490982656523c194dd054806427c8143483000060d00930c73, 0x6d350d0c32e4422d41b000064240f4ad060d02b2105722cad448211b52a47c22260c22e4000d0ea3ac3a0c01b47c1b000064ad060d00930cd90acd708135030e52c04b2d4572b6050fcf72c00001809, 0x30cd90acd71e8b9214160656547c2323d094bc0c23c003dcb02507b1c8e5814b9000343dd01264a247cb0001064ac1b1ec853dc1b00034024c34192b1e91a2c01b06c00018094192b3642b35d090300f, 0x8c2025099485242f87b3944b814b515cbe000b343c351d4e52f8000181b0d00930cd90acd723cb32e41f3dc2308094264354850f3947523c0001834064a55951f4682326498494fc1b4b9000060d009, 0x6c000180b0d15f024c33642b35c16064b93f8fd5946706c000183457c0930cd90acd702c1b23cbe058193f93e3f4721845d080ff4bd320310921cb542042100dd02c000181b0d00930cd90acd707cf7, 0x35c16064fe2951a47c6e2a4992612505c000183457c0930cd90acd706c730541f0581905cfe424a51900f4c8150000606c3457c0930cd91b82320c5a054150000602c3457c093641b07cf708caa26524, 0x1900f77c5a06cfe0e8a920d414491f218640000677d2e03ca912141448ed06059134ae20c00469241f8a742d1222c3a001df06c3a3b4480f91a06c0047d2f2107e42c1b000060d15f024c31cc0b3642b, 0x81340c0000180b0d15f024c33642b35c732b4171906e08c201251a4909926030480a43f85a3940c03d3405c001b95f0245a2d40d0e05536c5a0000605d5f024d90ac3430c732b41502cd746d2e2640c, 0xc0093640f0acd70301502c6429c443a88323cfe294a4504b9000340e0b51f83a42c7b23c002649859c83000344912a265641900001830024d903c2b35c0c5911b4bc1616800018093640f0acd703023, 0x4c0640000657c1716899024d903c0b0d0c32e4351c86b37c640cc676e4c23cc18190000195f05c5a0c0093642b35c0c0540b2e4a9120b5318fe0587e5050b2187b448b9000a529141318000195f05c5a, 0xd15f024c33648f2e4f74b89908d2423c000195f024d90acd7058a53f8b9000341c88f264983f08f000064902319d2e3cc1923c00018170540b0d15f024c33642b35c0c0c05a26464388ad3ac7a1ac8f, 0x657c093642b35c3430c0b054171911a2a8a91acad120b523d1f065644b9418140c060b94485937cc20cc0b000882310b2e400264987e08f0000b0d15f024c31908f2a86b4b8b9190000186405c0b, 0x195f024d903c2b35c0c4e40b344c122cb33290b0545013cf151947521495282553950375521c95330c7405c000195f024d90acca2cc0f35c0c4e40b344c12bcb81c94651d485254a0954e3a8dd13415, 0xacd7031390c0c3314180cdee388f2224164311b258640000657c0932cb53642b02cd11404f3c4dd51d48539490954a0cc000195f024c305c303642b35c0c02cc11c056418b377c9646c166e13006000, 0x57c0932cd903c2b35c0c4e40b344c11cc7240c332dceb51d48539490954a31c000195f024d903c2b35c0c4e43002cd13051205ccb190731c9030ccb73ad475214e52425528640000657c0905cb53640f, 0x31cc52d4183640f0acd70313902cc10cc6a1c1180843e400210000657c093640f0acd7031390c0642e4c730cc5369062cddf0cc960612541c95060000195f024d903c0b0acc1228584305a258da00006, 0x35c0c2e4af314641404f3a417000060841757c093642b35c0c2e51503d3902cd12dceb51d48539490954a190000195f024d903c2b35c0c4e40b344cb31cc5084b73ad475214e52425528210000657c09, 0x2cc572d5084306b229181e8807d0150000602d5f024d90acc105c621c90303cd7031390cc570545013cdf054000180b57c093642b30418084171cc7215d062cc1511c5037c17000060841757c093642b, 0xacc105c621681530c97470af280300607d22d123a49b128fa4b46a21118060000195f0240b3642b304171885a0551c2bcc32803003d08430da225123a44a060000180b57c093642b30417188a003c15, 0x84000181557c093642b35c971f4f23e0161e12e03418000731c8df05c000195f024d90ac0b344c135c0c03d3905c62168152bcc5470182ccca13cf137d4752060524ec5294e094150000657c0b024d9, 0x5254a054ee30c182b8dd0394e0b8253e93b254180000657c0930c151404f3b8e502cd90acc135c70181061206a06021255df4b47c220874411b080180000602d5f024d90acc135dfa59d25058194f420, 0x3b539185061ac494b9090cc873c91a234330000c0592e0cc000181502d5f024d90acc11404f394ee05c182285837c70158b403905384231112e461b8060000195f024d90acca02cd11404f3c54651d48, 0x1252d4b90921c560000657c09060af02cd90acc12d457054d7185061ac494b909058872e4f24688d158000195f024d90ac182bc0b304b515cca344b8519475214952872054d705cae3744e538254f00e, 0x1903d4606b05456394b535c16064873f54019c7a0000602d5f024d90acc11c87335d013fc16190000183302d5f024d90acc1060af1c873159180f43f40456000061595f024182d4af0540b3642b3046b, 0x8020008a23111158000195f024d90ac182cc0b304af2d4570cc000181502d5f024d90acc135c182bcb51cc33158e5220640f5181ac7a4b8f708c201f50e49078060000195f024182bc0b3642b30433, 0x3cd2a500900c8a44800d0000602d5f024d90acd70552e0800248823060b33048a1610e3dc75190000195f024d90552e08c2b060b72cc0b344c11b0aa3dc563951c1c8572d40d1303714c683752436cc2, 0x3641908c4b5000d000330552e190e50084b00800018153940b0091857c093642b060b33040d15c8b210c34710d4b4957e80200006054e502c024615f024d94b8230ac182ccc12d40d130532248036d0d, 0x2cc3300816064f23f4711c0ff034e537c851011819d401acc326c9758c020000602d5f024d90acc135c02058193f4700cc182cc15130413740d42485460675006b2a51c26c2103400018330084157c09, 0x84f42b604084000188c229de21458084994606b3d89734d1d0582100018400f61c16337c36084000086b0551826018000721bcfc054003b9381280d0011b3dc6c02c000195f024d90acd702cc105418, 0x608419208a34149d4ac483888c778cf2b4290246b330bb3d9f9084000192a45c210cc641e8b33881c175184006b084001204f418ee2747a000063d0c1070640011723d6541833000062288c215de, 0x229de33cad0646b19cc33cc344748d25d0c59c902e000009184f834194c32dc000180d4b82121ca52841e0cc21000332752a414820cc000192b120a93888a415de33cad0646b45cc32408f4951d25c33, 0x2749f31d0c4c8822e000018022dca9121422749f4ed0c228b30ac1036554579685fdac6edae6f1b06f5b16f9b36fdb4701b5705b6709b770cc51953f710402f0c7000c33203419cf431400018b738930, 0x2dd7f315e61acd51908319c004ace2120b80000619c2d0a41e31d2b120ad2ec6b3d8340b8d319c002e0a131c674ac6700006120e2229de33cad0646b19d0019c002749f43132208c7000b7120a9514b8, 0x1e8881fcb54c42920ce41e8000085b3d834234d320c00018023350f0a4652bc7a0009d27d32084000192e0342119c1c214a528cb31207a4193227c0d0000619c8c220872e09d27d320648233029058d9, 0x208cc0a4af1ac640d08f3547a000060080d4b87a2742d80caf230881950f1e8000189d2dcb50587f230cd2740001802460340a41e3d8654f87f335042305b3909d000060352e07085294a32cc213b83d, 0x2e0e420d715c07f4c129214a3195814bdb83d8c54c4ee0f40d0001317895308c5000060a42d23088334b800002018af2d48c22087418c91903423cd547c19274000180d4b87a2a53827ce42208708419, 0x48834264d548423034000180d298aa0a0c51e8b51fcb707085294a32cd060844f3b8c7000061e90f228cf43823314002308843c7a000060092e0347a2742d0a41e0255e5a17f649c85a56a5ad6c5b56e, 0x27d1a30cee1005b4c4ca00006009082d50627cee13cb3071180d11a30c4016d3132c0000806220524b8f71d4c74882034c2b778d21e0ca000060d0993552408cc7000060080d298aa0a0c5148c73dc75, 0x34881fccb0d064329082d45227c613b89b13db9100da1d51d070852ccda0016734511208da001001c16337c9b34400009082d51a30ca516d3027cee4c44032c000080d221082d4ca1fccb215184ac34, 0x30cf7080971e121368000080603452220ca3692e3dc262a07531cd3444201e12132800008ca03488420b51487f32c34190da36c1737c706e11d4c08d368000d07f13c36388851591d59c7536c0000806, 0x986c304a8000062307d37420314a8439241e0a8000063342b330d51e0dd000020192e420da31518198203dcdb25d1a30ca44053318cda0000634c2b778d21e0db0000201908098a830456444d01b0cd, 0x27c7042db82351d368000b88d380cb000020186f2bcc30d06416071321b80ac193350005887475080b88d380580000d328a846887284cb314000092e2a03431cc33dc6f2a000008064b8da2a0f7198c5, 0x3412d398000180d328a8190582bce621c7d4b4d136819209dd330da000062bc0d328a819058420cb3682b071de774d2474821e0a1344e600006328af32c0d2a05834c163691d214da000642cc4f3b8df, 0x4946c2a12d5008d59171320ac5c0140f07439511208c50001e2bcc80b841100192f12a0380f3b8a8000c50d0581600000806034ca2a064160da05c72398b542036340cb3f08536d1d058580000223087, 0x364f457d63054c81a8000d0c135d6357c151a91878ca54006a001677e0343056334cc51a8c23d4a84b540064c82b01404c3c0ecee1a80059df835dc84a192579685a56a5ad6c5b56e57c343056334d19, 0x6316d6356e639706417164438114e52712d10923488240a8001e0451bc55320450003b394521143b000c43f0f7070823d1631c900114002a0455003c0ed200ec00465250ec46500a8000341a82d0ac1c, 0x3502a7e4ba57dc8578340b1184896606865464c812805150e33a45e0dd2a78c05001f8090aa12032449092d889048e20b0000d0b11302e49cd42fc2c79c2a5515e5a1926adc85a5893496a6296b62d6c, 0x114551787e4202c0c8050011d4781a178000d037104f74806f290c83d163154000d12d0b032141f542446501e30f0f4460f71b045000b639412270eb13ce9225060902649432000960c8e50b000774d2, 0xb89757cb12f0d61d04f0b42b779087d4ba234eb27c3b01440481311fc05001dd0a8051d0977e4ba57c34154e50b0bc134407d5194204a014000c9087e118068a54802c001dd0a9f92e95f0d0d434805, 0x17500068000d06a46cf748005305fa1cc05000340b42b098d94615f068a41bcd42bc050b82a12c0500034774d42c4ab2f09713c4a359f84642d0ad182881c3dc521bce5321f517d320a8000d1dd350d8, 0x8521d4f70a800008061602d0a4d330409551c86ad686497f579bb6f1bd6f9bf701c1709695a96b5b16d5b80d2e10825c8d01571255703b85271c363ddc61fc1e70d294c5c52ec4d0f4e83a93020861, 0x239705c41a000062e014391082507b418e21201a000060080d1602d0a41a0d11a0792e0b0520a8f7264d24902303400018cd22856330230b000018580a42d034d30691a0792e0a8cd228563302306800, 0x5b16d5b8b8050e4420290b4c134c321487f70c3b2ec4813d1805cdf6e0700f400109c40ec00008b15c0425c5745c9730c800018020257f72192579685a56a5ad6c5b56e2e014420280a42d46c1a34c2a, 0x6adc874908391d3751d5759d7761d90681e0f4343d8657684576c7f3348a3310c03c3d000b12ec7f1213e214a34193227845000060080d06809551c86ad686497f579bb6f1bd6f9bf701c1709695a96b, 0x72d4a730257354f73951741d1270553347f54c2a16000018420ac1236554579926adc8725ca72dcc735ce741d127055418e212056000062288c33d0c03c55000020180d0b429024b805154579685fd92, 0x2158bb120b12dc3e1146530c34304d31c02a6e045000b1459290a89c11445000427105635c585515e5a17f649ab721bb70dbc709bd705be701bf15800008d75515e5a17f649ab721c951d4872949, 0x4b4873dc7d37456000020183d034452bcb51bc65230881e8cd2a4127851038859134df114000183d034562c488114127788a3890612045000020343d158b1148bb1204f37c451fcf70a8d31ec9441845, 0x4a5a9214a528da8418e24694013ce759cec25458000060ac1215888421de270581fc1c4c05600002148f70a87834858000023655e7217f6ad925516864d946559665d986659a2c59d3319c2285c27108, 0x668582c4cd674556709c1580000806158d7579c86ad925fd545a19e67da0685a268da469452220b5420a0271a6160f70a8e734d1a1ec99418e2355240f80f111303a83816000008884209c2807f6a930, 0x39c5a5fde617c000180d1140c0f5040805828012279084b45521cb346c1f1f4c130c1713c4d3b45e000062e50b228cf4280f160000f40d1145611400158d75515e5a17f649ab72193651956599766199, 0x1697f7985800002018b9195351206b388ad229de17c0001802034450303d17852220b5420a017d1a30c6a1b0387d44f18cdf1780013d1a30c3e18d303b03818c004c0a44053118c6c0007f295301a800, 0x1145e160550305a048b32d44f17cc31bc6505d2930416250f70f4000180d0f445178581540c168122ccb513ddf0d0c1188df180ec1082e4885f000b9418e277c5a000060080c280b9160b51485f30c96, 0x22d06120a92bc1e21941154000080629865034297c4af30c34774c10f4e91148b418e21203d0000d394623b0df180450004a13d122cc8b0f40000806034450305e0f48838104195f103400008060343d, 0x20183d29865034e52c4470489e2ec553a8c33d84d0784507cc111c00008060f4b11940d3ac473d8550b4af1204f418e922c47000341d0d3154002980d1f8554c0e94488411d0611c000080629865, 0x343d411291447e3d9e51d0aa2a51248c7c0f400018025c4650f447108af0b4095515e5a17f649ab721696ed47521495a9bc5296b6f4255b1be53d6d6fd515b9c05c1c171c5554dc23d9c61f9c570c3d, 0x3046a00006178974a41601434190360b8453ad351205f000060d03d034e5489832a5124d923254e477c581682d0a4d3178000d126364cf798773485a000060ac0f2cd0c22458000062d4e40504700002, 0x11c5f2a8a91ac48448ad049de3888917c00008061bc5e17c0d3943d11d35048943051805c72129014d8402882117c000191b3dc281b8c317c00034e50f4470d05e17c971a85e0000646cf72a93504862, 0x192917c16034e50f4470b4090a154579926adc8725ca72dcc735ce741d12ec4813d353b0bc1142730494249251a8000185e4a40d3943d11c5f30cf60b4290a0382ec480f9354601f17c000180d3943d, 0x3943d11c42294646e0a31c071344df2584f7d0eb1780000806034e50f4474a45e17ca13d86f1a86e4d4a00489e7d10c28c19460d525098060fc2b46d13d193a481060000186b120642b48f0acd51b800, 0x17ceb1a8453184a1780001818034e50f447108eb0489e7d0b3430801a800008060606530c0d394a60d1181791b2583d11c4213ce9115061e48903ccf17c000180d39412114c11140000818194c30d00d, 0x24c30d0d90acd74600b47097034e54740c25838178e04207e17c0000806060a61940d3943d11c4230c34178a9121127d4eb1601233cc8304b314c5e000020606530c342980d3943d11c424605e46c96, 0x2247300006024c30d0d90ac5f2903e2cc841cd1c46dfa02d3a6005f00006024c30d0d90acd7034e51a80c7e85e259081cc000340930c9b1a86a00006024d90acd7394e90c00c1f11b179082586a00006, 0x4600f7d4a24c87900006024d90acd7034e505c0c1005e4692d25873000021bc724046a00006024d90acd730c3417c73034e51a80c7e85e3c05f0000617c0930c343642b4705046dfa2cc2312cef22d11, 0x35c5f2b4c113c500d00d394c33a4300306f07c5e2f8df1646377c5f00006008093642b17c6f1c86a3dc731404c2cc571e4a4101612b9431a05f000020185f1a86f3dc73130500dc093651a12c6b4b8be, 0x1bcf70c0571a8b3340c94b4a42183a138353b51803c494b83000006034e57bc0c42c3a000020180917caf1bcf72d4513642b35cc1814342f899034e50c00c2505e0e90b469302103000006008093642b, 0x3409364300642b35c160e8b510450500b3214b70cca94e0330000600809364300642b35c164f40d230872cd40140652bc3a00006024d90c0190acd70582008d3d0800000806024d90acd717cb52bc51, 0xe8b7274a9085380800021c88468e60d0640e800018330810903430024d90ac41140b32143a4692d0d0374616729c954e03300006081090c0093642b034502cc850ccd7058672dd382a43a0000608109, 0x6c9b31cc00025541a0000245f6b067000096ac5f000095a033000095fc3000009578200000908009000063642b35c30058190800f0312f0800001820024d90c0190acd705909034332d4af230872cc3f, 0x1e8730cdbe1e8001e8200c1bd1e8001e8791a1bc1e8000245f6ec7a000671e4686d86700009720790006717c336d467000671cc096d0670000964873000670cc680807319c001cdad1cc006b9af6c1b1, 0x29c224603430c9a1448b3388000020025122188b4649a1f0c3200001e8676ddc311d080ecb72ec481f40003487104471ec001e8791a1c21e8001e85f025c11e8001e8730cdc01e8001e8200c1bf1e800, 0x850803368085000851e46867c85000091cd9e214001f4a0271301f400204c332034154c1334cc14c8100020024022685115ccc190760d0d52040019c0608009009b703d2a4bc23271322947b1f480, 0x248790c16e24800248201cd6d24800248301e56c24800248330256b24800248201cd6a24800024335a492000851e420694850008517c0969085000850c07368c85000850c068688850008517c3368485, 0x67019b70eca30647d2043b0007a19db770c802044733c7d2949d4c9082783b2ec3f77c4f035063a4890ec0019c8524802295b72809c5c529699706a9a96a1f52e83f13c0d178e9500891110627400, 0x1b8654d49d00092008090186f271715c034259f9304057d4720d85037c8100002248090189c5c57030d000d0967e4c1015f51c07126c5037c8000006248020eca10588103c194c89c5c5701445530c7d, 0x8301cc7d201081943b285322789d33c470591f1b8914193522476304d305453028ac38c3102800018021f4470eca1058a0270802051a1b8654d480000060087d11c3b2841603c194c8a0270802051a, 0x1c45325cfc2cc9b140df200001f49d33c3b284804c89e028c340034304532cd0677c0a00006008920eca1201322787d4209d33c470586f02834304d31c86b25c320b8fc4187f2ec36224503a40a00006, 0x3f125284246dd3027108144593383b0003317c020183b058a11f447274cf028a3208801bc81468d51b92b460941d898334b33f04f1406d3a5190200a000470d081305184206b2040030cc80d0c134c70, 0x92b0d0f41ac5115d6f388d02c52d2851d0b8bd1384d05c3b0000619c020281c0492b0982b3543b3d06b468a11edb74c11d2708e42015144cc1dd123382409000018670086f070124ac2623c982651a, 0x712b098242bcc3321e60d0f41c0710ece214ccf3307422c8c7e51d449f5284a94b40a0004f140df0ec000c002018920240a070124ac2b090343d06b0ec47421e6270965c4055c036255f93b02400092, 0xb4f60d0d3090470b8042ec9e12132460a30100001892080020cc3434c97014c10b8320d8bb120504ad06034e96e0041c4df01000018290b43434c97014282e0551f1123382709000024300180a0ac12, 0x680805352053000680814714c00134091e5ce134001342017dcd13400134731a1cc134001342017dcb13400134731a1ca13400024797244d000021bc34304d31c82e0ecbb0b8000180a0501e4b429, 0x430c0150070004d018250080a0b4290102e0501e4b465740282b4bb2cc6b53dd1130575440d05c4a448891610c2c8cc279534ac8e28c1547c310540014c7309425000530c033528530003014c3352453, 0x806028140792d010651bc290b42e0544f1403b05c6d1900748c983491f0640700002248330c0060106f0543b13c50034e9164171900a0501e4b46d194181202d0a42e0a08e0c92501c984191f27819, 0x1c5f0c19901c0001c730259801c0001c5f0c19701c0001c331a19601c0001c201e59501c0001c331a19401c000247364c0700002024200180a0b4290501e4b42801007390b82685122d123382701000, 0x14510218594041500002018470100a1bc651440c3dd044408e22d233347c0b42b330d51dc0a000022a4041bc651446d3dd04239222c0944ac0c000af3d8240280001c0666c0c01c0001c790819a01c00, 0x1bc65144f74110f238844892b2500a00006028152a4470102846c11211184ac9404400018040a11b068140b40a054a911cb34181f044d31388e0f4110000611c04054af068284494121815000021bc65, 0x784d2418e2110914dc15000111e4305f011000110805f5ec110001117c735e81100011024305e411000111e4335e01100011080685dc11000111cc685d811000090cd7504400008470100a054a9044af, 0x180a11c041bc513dd7d2c57e2708e054572108c3d0190d0992502d349244acad03c443b41500002144572108b3d0ce0d09931cd5491120881900011008060106f3dc47144b15f57e2389c028cd0ac12, 0x1f8b30101a050947bcc134c861888e405311801a000062149200804054af068140b40a11c8422c1f23971699701f9aa4c1296a5ef6a0bb08800018040682d34c3426494349244ac2329d1207c0000811, 0x690606c8e34c993492403c443b41500002214060881a418152bc2d334471f9aa6a4552cc1402804699304a4a46a131090dc2652406c4403cba06c00615b93ecde240444dc240000611c152bc2d088cd, 0x33c1b001063884806800034e94484a05400008060105c3dc8e01c0f244d203c00018020100a0552d46814258af3dc6f02800008470101546cf71985c411291f81500006054af0502d02847088cd2cc55, 0x170f72380702822349210ac2334c9406984228892a51208800008062712d06cf619404170f723807028991e0d360d22048a906912224220000201804170f723807028340dcd360c2d0ac120541a2248b, 0x8c22064b34184407c000080c0105c3dc8e01c842308b07cc3064190001a2108c22d2b448a908800008060800903c9c01d2d06cf61942243051030cc4402b22c9a03000008062700f4c92d06cf619404]
private def c_0_2 : List Nat := [0x7c0008983064000080603004170f7238070282b34c342501f00c840652b088aa00c00024020cc20010f701c0a334b32688813c500ee083a40300c00008060105c3dc072382b34c940d00c03c0a414e1, 0x2ec19000060089c00d0806c0f43004170f7238070282d0ac1230cd206865264782252260d122a40c000020180c03c04170f72389c01c0a00cd2264d30b412065371581f098a744941218030011841884, 0x2480200c19030075c5706980a011084b47e6a9296a4666a0f72ec3e13d302504503c000185e0a00c0000201807028041709c3dc8e03c034210c030d3264943481a22419054a608d2100c0001c0a13050, 0x4206c0e1f50ec6303c0006403178040311b01c0a34cc125d1a30c171a84003c000180200c0403ca00500c3dc6f198c34d43402cc1030000180f050030640c01c0a0109631d1a30cc105c6a1000c00085, 0x1f9aa4a5306a5a80f8bb060000d0153d8040311b2501900c0702818108bb0f8484ac18000920180203c140640700d715c051420181941500092008040311b0640700d715c00a1780f0d094468c31bc51, 0x60d325cf60647e0e1082ec3e1211803000248021e8150100c46c07060d325cf600d715c1c771819029c34a5c52ec3e13d301141900085248060081503c140100c46c0700d715c1a602834250f606108, 0x14130460f41787e02c17420c32581400006030120b40301c0a03ceb13c503b05e4b51a254960140f00002248060240c0b40700d715c00a7e44c4685e03c00008920180700d715c00a0100c46c0f05015, 0x55807000091a15501c0000c0d3940400006008040302d0ac0f00c3430cd51bc993dc0300085248060080c0480700d715c1a6028143ac3869daa6a1a900c00008920180c0482d01c035c570028040f84f, 0x2c4bb0b42b30cd52e86f14499261de3dcfc1d8410f0e24682112c6d4e00a000071e45f570070000717c3056c07000071e47356807000070803056407000071cc3356007000070800955c07000071a033, 0xa0990bcd54842303400030091e5d9030000305f1a1d803000030201cdd703000030300cdd603000030300cdd503000030201cdd4030000306817dd303000024797480c0000700806010030d04c1415d, 0x24d0d0200f00007008060115d2c40d0286f144b50b41e2ecf70d40f0004d0080600c0a0d0f64686573c0d2c4512d4e40b42820d2e425291fc0d000021340c00c04018343d91a195cf7686f76c394b8f7, 0xd04e7c0493a069490981d9204189f5950d02008000030180d0292e4241e21cb50480001c060080400c5f0cc0d02834574b103caf0b41e2ed2e0d5f0124283dc661486949098480a44f92b1f9e227d65, 0x434ce04c15000043a11111814000250080301804028af0341e4b8280b40f53d510d1531f82f3dc08604ad1c4fb378761191102000094020180400c5f0cc0d028af0780f53d5154c2f3dc7e3902a4b828, 0x343410dda76ca13dc990bc170540000c060104d030920080f0340a0d0af0b41e4b82810dd0769d176c085c0cd5c9735d01522cce07417264984800800006490d208c170000600c280b42c334e405089, 0x134060200412d830a0a65d0b52bdcf14570411735c80a000041340f04843021cf02000030020100603c1210c0d028340206f055da0a0aa76cb5284513dd0f2643515cd52b42b020000080c010081bc0f, 0x71dc34a5c6195c52ec4e7c03f3a9301740c00004130502ec0d0000401803029094b80c13050104b12ec7f221de070b7228822a4e2085380300000c080080a4b864424b52bc51230651ad0f0300000892, 0x44515bd7d2c5705f9725cc09030430997448809000030292e4243a03000020090809a304570240000c670180a4b80c6dc160280000c06020921e8020100a4b8644240c0b41e2e0d3034e420d715c07f, 0x588370140001c0a0100603d080304c574502ec2b30d1c01436254ec38c8d168050000701803010080304c574502ecb10248830d1c42405098361f0bc434ef0401f03c002d4af0240c000080180400892, 0x48000089201c0c014040280600cbb138ba5c5703dd640783f5013008c7f4241100007020c10400001c08030d303c00014060a40c000050182d01c0002002028040304c1400f420051bc5b3ac61190f7, 0x10da84b9a90e5aa05400030070340d00010214920080f0307a0106f16c615c5a65c1c7718120bda7714f770c39048000089201c0c03c030280401805020105c5701bcbb0447525d0946849079181a8a4, 0x7c01e4b985124a44600d0000703006040080340f1a030010030140a420120bc15234830792e3dc0b7e8141c5183ecde29077004464ccb403801000134dc90038c0038002149203003008045c5a65c1a7, 0x4171055702ec55139f0124f63a81f1740200001024090000d00d0900c00004052e00d00004028070300f04108048012ec4e7c0710351a20c973a811174010000c01c0a0180500c100100842012004bb, 0xc010211800400008050040100001040070240429084614b37c0010000500c030000c01c0f010030400b1242f2ec030000201406078050000a01c0c0092d20c0200002248070300400c0902001]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2
private theorem chk_0 : checkSymLeaf 946323 1534752 autsM_0 autsA_0 autsB_0 specs_0 [] 10 10 1023 63 1080 60 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1534752 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[0,3,4,1,2,5,6],[0,4,3,2,1,6,5]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 382384) = true := by decide
private def ptags_1 : List Nat := [0x5e2710005a27101004738b1000f38b, 0x526710005e47100056471000524710, 0x5aa710005e8710005a671000566710, 0x5e48100056481000524810005a2810, 0x5e8810005a68100056681000526810, 0x524910005e2910005a2910005aa810, 0x56691000526910005e491000564910, 0x5e9210005aa910005e8910005a6910, 0x524618005e2618005a2618005ab310, 0x56661800526618005e461800564618, 0x5a2818005aa618005e8618005a6618, 0x5e48180056481800524818005e2818, 0x5e8818005a68180056681800526818, 0x524918005e2918005a2918005aa818, 0x56691800526918005e491800564918, 0x5e9218005aa918005e8918005a6918, 0x524520005e2520005a2520005ab318, 0x56652000526520005e452000564520, 0x5a2720005aa520005e8520005a6520, 0x5e47200056472000524720005e2720, 0x5e8720005a67200056672000526720, 0x524920005e2920005a2920005aa720, 0x56692000526920005e492000564920, 0x5e9220005aa920005e8920005a6920, 0x524628005e2628005a2628005ab320, 0x56662800526628005e462800564628, 0x5a2828005aa628005e8628005a6628, 0x5e48280056482800524828005e2828, 0x5e8828005a68280056682800526828, 0x5a2730005ab328005e9228005aa828, 0x5e47300056473000524730005e2730, 0x5e8730005a67300056673000526730, 0x5e9238005ab330005e9230005aa730, 0x5e9248005ab340005e9240005ab338, 0x99062010910620108906201005ab348, 0xb9062010b1062010a9062010a106201, 0xa146201099462010914620108946201, 0x94462010b9462010b1462010a946201, 0xb4862010ac462010a44620109c46201, 0xbd862010bd462010b5062010bcc6201, 0xa9882010a1882010998820109188201, 0xbcc82010b4882010b9882010b188201, 0x944a2010bd882010bd482010b508201, 0xb48a2010ac4a2010a44a20109c4a201, 0xbd8a2010bd4a2010b50a2010bcca201, 0xac4c2010a44c20109c4c2010944c201, 0xbd4c2010b50c2010bccc2010b48c201, 0xb4883010ad2220109ca22010bd8c201, 0xbd883010bd483010b5083010bcc8301, 0xa1ca301099ca301091ca301089ca301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xb50a3010ad0a3010bcca3010b48a301, 0xa44e30109c4e3010bd8a3010bd4a301, 0xad0e3010bcce3010b48e3010ac4e301, 0x9ca23010bd8e3010bd4e3010b50e301, 0xa20c40109a0c4010920c4010ad22301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xb50c4010ad0c4010bccc4010b48c401, 0xb49040109c904010bd8c4010bd4c401, 0xbd504010b5104010ad104010bcd0401, 0xa24e50109a4e5010924e5010bd90401, 0x944e5010ba4e5010b24e5010aa4e501, 0xbcce5010b48e50109c8e50109c4e501, 0xbd8e5010bd4e5010b50e5010ad0e501, 0x9c925010ac525010a45250109c52501, 0xb5125010ad125010bcd25010b492501, 0xad2250109ca25010bd925010bd52501, 0xaa506010a25060109a5060109250601, 0x9c50601094506010ba506010b250601, 0xb49060109c906010ac506010a450601, 0xbd506010b5106010ad106010bcd0601, 0xa45260109c52601094526010bd90601, 0xbcd26010b49260109c926010ac52601, 0xbd926010bd526010b5126010ad12601, 0x925070108a507010ad2260109ca2601, 0xb2507010aa507010a25070109a50701, 0x9c907010ac5070109c507010ba50701, 0xb5107010ad107010bcd07010b490701, 0xac527010a4527010bd907010bd50701, 0xad127010bcd27010b49270109c92701, 0x9ca27010bd927010bd527010b512701, 0xa45280109c52801094528010ad22701, 0xbcd28010b49280109c928010ac52801, 0xbd928010bd528010b5128010ad12801, 0xad2290109ca29010ad2280109ca2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x1dc000001d4000001cc000001c4, 0x5540000033400000204000001f4, 0x594000005740000056c00000564, 0x5d4000005bc000005a40000059c, 0x69c0000068400000674000005e4, 0x78400000774000006c4000006bc, 0x884000007bc000007ac00000794, 0x8a40000089c000008940000088c, 0x904000008ec000008d4000008bc, 0xab400000aa40000099400000914, 0xadc00000acc00000ac400000abc, 0xb1400000b0400000af400000aec, 0xbc400000bb400000b3400000b2c, 0xc0400000bec00000bd400000bcc, 0xcdc00000cd400000cc400000c14, 0xdd400000d0c00000cfc00000ce4, 0xefc00000ef400000dec00000de4]
private def c_1_0 : List Nat := [0xbc61f6d77dbcc223b862ddc008a111e2c96562da6cd68b3b14008a4b23c85b80065b6a03986dc01b0b20586d5547ddc008a2b5540155bba291400d1de2c86cda8b12db60068c1bb5, 0xdb18c86a671ee8dba3dd8017cbf106e8008abc246f3825f2ff0d7ac1882f784be616fd7fc06076c233cee597b600228467933240ae4698b78e1b9005e17cbf102bd5aba5e1a36c00, 0x58accef70005c37596d80102ef70b80162b3b82e97868b800114b159ef12fb611d92ca994dafacc41b3b2ad169b51e4f04cb63dcaf6eb85cae626203958460b800150aa246f0008a, 0x295c40a7b3287e3597d5c008aab55eac004505f0eb65c5c0d093568a2b09bab55c2e004505d71875b2bd2b5814266ad57b8001718c5c00115b6dd85c8570316e94ae2d18342e00, 0x5ad144172c61089970802a89b700061d6ae2ab9b0eb13a903b18004561d7eb51005c1158ab26c86a65524080c8355c084e23644e2a0eb90011408a2e1d6b57263d8be56a04783170, 0xc436e0004505f0f8e5fdc1237985e3ead7a32d696b63ae082bd5fb0915544d23589f80e37820fd37230021ade23169ef6200582c561b080115875fa0c2f58ab26c50dc63894107e, 0x3655c98f6650d47f2fdd8002f7848afc118c5c82b6d1816328eb37b12a9e014dd001144db1588008a37cdd0cf09c9376c0045082e18c86b78b2aa26d8b1800071be6f8c004be806f, 0x650f77a004520c2f8c22b79ca6f2612dec5f2b4bf787e79e3001b0aa2fc37bc0020c2e8e1431cfdbad1afc118cdb2e6a31809e30008a4705f75bb8c38a226f211325eca1fee8008a, 0x43d477e004542eae4c213287f2f178d6315700295c5570e9d6092f1cd5c0017cb5157e08df0002f8ccb2ff7c8e1431cfc08a2e30008322a85ca4bded141005a26f8007e2ab1de6f6, 0x5e90f8745ae9345afc9cc74147580708000802beb8600492e480d8043cc3b23940eb8400b226f820041f01ca4bdeef4004f3f3eb8000c642d0617143318e7edf55e47111ceee5e2f, 0xe289f80004542d98406710cc6c1751878a00452382e9f6d13408795fa6dd4e3101309614583d9951b09874ac2ca3f10010be0d5ab35b0b88f84bfd1ec05a3789708008a85f0840a6, 0x16b8e3a43269b058fc806e015bf0027db4045f8801692a2b6049c4020032c0402000fc7b7d6f4004641e337e8edef093fc06d2ff2c04c60037e8ec6119069f1028780da05d15b1c4, 0x4933083b866908d6e23604ceba3a8d497e0ec60010646c61977a041409598460022a17c1ab566b6170208f7fafa2efa89ae423f32e04007032f97006633237d6cc7566de0001155d, 0xdeb1f7d5791c4473bb978bd0f51ab80083b8deb2814f31e4bc642f8bef4008a20ee084e2099d61d2f1e6f4008a8585d24cc20ee19a42711b02675d1d46a4bf07330008a0b9944b0b, 0x1be311743f0000c7798f25e6f1945f7e00ab91b19290b8acd69665028f0f3cb516881d5fa1036fc841db7a0023632521785d5cc42b656e19a0a63bcc792f190be2f570042c2ecc, 0xdb00318460bd5f7bbfdf7036d0edd2fef1c4ab80115a3d86edc5112b710000808cdf7400e04bf7c1744f122edf2e6eb6da3042ff6c00454477c1709a9498f62112ef1ba5fd4823c4, 0x8706c10c71e5350d199b20326000e9754b92004a42f8d5f847201ba6cb8780863e44001179c890a08974e030135ce400164bc63747b0c86472593ca655721606c471a00159ad02ca, 0x30d5c00460be325357db6357f95666f723176fc3b241b91c987393a6d050c0e42cd942fa2813de0cc000be311743ef40194e06540129c6afc2f918bb7e1c1bc949b272e7a1bb2800, 0x662388c17c6194f70b7d214a4fb6f9094ae209e3000cc471182f29c6afeae4527e31c8fa6fa141191c6000233843e44018c6fb9023902786de54d2cb90006129395f44fc6001cae4, 0x66706ad5735e32535832c2c8c00450899496409e01545a23e509af6d3f35d97c600114cc4711b199394d5f1a455ff093eda05d14f24d733a8c3570063199c1ab1961604ac64c008a, 0x5c05eae62dc328f00acb511e6bf0d87718df2e495047a5e4665c14c68002213a7630008a232917017bc5e57f7a3c328968f663ce1c080884e715700076607509c41be5c660002e46, 0xcc86f6d2e879eb7e000b86f82a4ca9736c2d0a27f6c00454d9da7c2bc4b6c004549504bc93850aee3ca8011446522e02e7f651889778bcc2d7f7a2282180d92036d884dc98008ca4, 0xeefc27303c6597e1bc66fc00465c70444a40b8777eca981889675bc42e20bf2297036c075d0411c4172198536769537e00a943d04bc8e02c5adbe200382b80b9e01596cc51264bf, 0x522e02fc5111058b64b2a45b8c75fd98c408b3bdad03fb4daa216c17e446b519c5bb2a560dbb294450c2c38c0047a5897c50011948b8e088b7e8f4b12f7e00232e38222c6e4de617, 0x798747910e41e195303ae340017de65a88bf0dc972a7a97720008a5c05ec96548afecc62b3da2d36a3c5b194f6208747ec76e440102fc88d6a34a9c5bb2a8893c18c7c70022b7e46, 0xb87598780565a88f95f86f1932c9a11f93636b3001459713d42de0764c0046527142e1d654c19875c9c418e3c660008ca4e2ae02e0ac9b2aae62ab8008cb80beff8dc71163726c7, 0xab80114c552930aa569e330018d232917017e2d5de6cce0e3326bfbc65806626500c008a7986c40a122c2df46227b28f1afc9eb816fc6d65f2600e0ae1789f11e300046527171ab8, 0x31105ecc76e0fc11101a8be1ade9a9149e9ba02224f063180c008a44877785652a6d1e2231591229b0022913bc2b0752cb01eb306cdcb226d22bf1a8bc40ab9ad5c869b002d20007, 0x6e59acf68b4daad98d051314b8d003cc118d88bd8ea6c88548721182528dc2e64634008a1fc406a2fc8b8aa256b7634008a0b8290aa5df1319800232917017c680c44c5b224782bf, 0x453cc2e0801b308cb8c6e4d4ae2098d459518854a8e861fd3282571b879218d0000de6cc23291704b7b64c7e36aa54d11278318f26004505decca2b0fe03bcc9801144179d92ca91, 0xb0002e083eafd77a3d80342d1106800078d5fd9347b0160da238d0000de6cc23291701704637838cc992dec5f1b552021e93c18c78d00295c4131651c6cf6a09d43d52a60532600, 0x716d57e1b931d6205c09915d6e541191791c7a02ce0087e6340003232902ef36663595c525b88ea1387035b3b55f858d952a88385c92601142c0045328977985de88ac02036d884d, 0x22b8a13a886c3acaa09d41110a94c8b88676cd89b960005806465205c96a57107427b53aafc378d859b326cc045071a00454caa310a91710ced9b13726000b05c06465212d4a1d, 0xb8740711daafc372609919498ccb88142eb3d1725dbccae8c000323291704f2c81281c24236b2e00232938a030b05c3b11daafc26b8a8e581532aee4cea6f85b36b62facf06ad96, 0x2aa1b6cea9b4ec9a04000582e46527143a0388ed57e1b8449b46453237b4600232938a17018583b1109cd18f96daafc370b82e8c79bcdfa11f93636e8c00a4975032a4f6f6fc0016, 0x531c2c1d01c476abf0dc9a11a302440798c104edf5052ca85047a8e4b8280400114c8a19d8011446527142e0acb0583a0388ed57e1b9304d706f7d3360a2fc60832ea1411e8092e, 0xde5808caa092cea6c04441230b639707845c63adca0be24d90c040022b2c160b91949c50e80e23b55f86e4cb8c3028084b36247050b7ce0c8b8472e1505287515c0800232938a17, 0x1801378d02058064652445eccc6390467c116547266f020031a040b00c8cb885a6e22f66631c8233e0d5859599956eba9b00291701744a6e209b0005806465205f8a1d8884f6abf, 0x27b94002b20ae14910110d5b82f9abb09e9b00259940a2300114034a85c3a89de1594a8f159046cb88831ec8dc628d57e2f0d8226bbf0b002f0af02001141701858081d44a977856, 0x21388270e141f9b825b91019cf9000112a1772e1d70bf15a0c11b88702826119c39400044a85cc4461f889cb645fb94001704010c4957aa15942b20a6c44a488185b835c88be6aeb, 0xd86cd7fb40404459389d8002c034a8fdeaf33f43882e50bd91b8bf12e4276000b3cc06044aae2b1567c9047edc7a894fd297c80114167985f0ebf0400c0958ab2e1cacc4aee08cd9, 0xdaafdacc027965fb04371da5cb38307af0007ac405ed66013ec800178baa53b00229f2030b3cdca044a8fe77101ab88ad54a9a224f093195800034a8fdea1679b9598173f43a7636, 0x146f9b95dab696b7590b0011403022542e1679b9598f92b6e08c427104cd90ea8835b33bbc1f851be6e576ad5bac834008a01a542cf372b30ac040b91885b87104cd951525921c0d, 0xdc0352a177b4c08413da9b17f510b0945f3ba9365840e4302142b59b4c8c00b3ca982c0001813701706cc026f6365476ba45fb582c1ba08200a84493f26c700b00006044abce1c7e, 0x5f86e0e5672cb9f3348b9ec2c00071b924f9003cc0695638f02e1b83b90ec92e1b94000359bf016e40005de61b01a558e3c7a8a04bbd8bd37280e43391f4a19b3c0a056002280604, 0x91be4886470058008a01a558ef31e4406417de3d4081b83c94ad2e72394866a17b8ea26d2b00220a4ca95a68de27958002f7c9580003026e01a950b85814c7798a078f540c4427b5, 0x1a9b0375208d468e86a62203c57822a9da6e293f42c0001a542c4163b3056c55c158008a0680c08950bee02cb8526dd7e56230281042314c282d9099b03751b24edacc027965fb04, 0xd9059c4c55c20e3e89de034008a2605801775f80c2f1162ae2b02b41abd1d293b920cb056fab02218a7034000302034acf698058d8bfd500c008a01a542c416385c100d023da6141, 0x9c021c888aa0fcbe8e01002493f4039001772654d7e0334254083f21551101884ac17243011b5c602002288643002288442005dc07588fabcd0560005d13bc26002ef560b8346db1, 0xa49ca1263938ac4ab926001156892801156772802eebf06cc06db1d9132a6025c29044e22fd51101893ae446796598cccac01002ee0d980d89953d9ed2acbf0b95844e201438231b, 0x6e2fc7e4c5c0ac4ae25cd56a91e0c1300177017047e91b2d99cb2520b700769b55b099557131456624da9220f5179c9d95122ddadeb0badc6e84c005dc7ebf01932a96ea9d1d1018, 0x8c4945f69b5526d96e8f802ee020b9303abf5c47dc5552b54eadc1208fdb954128616a56002e05683e0c7c6d1f004c2220d62f05702b2600005c1264c222c515ae00400bb80b8241, 0x6ecb693f4922cb1643419631c0b3960014f431c1dd0922d9c00048498cdb12b2002eebf0c221c41712a86305817d3d0c30774e0c20860b5c9b3f002289a4d005deca916e5984ae5, 0xaa441107296d3010149c25400562c08857c12c002ee020b9303abf01b8aab532c2392bc12f9a01b5487220231b9c021c858005dc041726075c555a9ecf62565f80c823faa220311f, 0x2b95c01273c98deee4005dcb04c4a8fe20560105c3abf018346dacccd4ea9abcc222c9273b9c8467996d3196089c3f8e80d005dcb0a42b0082e4c0eafc0695e0e301a361154dc45f, 0x92da41ae221059944c001e0c4ca06802eebf0185c044c0e958b095208fe200db2a45b96617b964b697247ea955713166a9bdfbd410729680801775fa203d5386af0ae264847c008a, 0x6696001775f80898b8e0b89072912a6040dc2b20523b80b829eab31e10e5af1088c8db522c002ee02262e123b8e0afc2f306507484e241ca61c2508b59313802958017748d96cce5, 0xbce673558215552b9d4db486f0a8f800c64336b8d3600456712a00455e8b000bb8097e1748f07704c5c15814580b511a62894894f698a2814ac000113171c101b89072912960ee65, 0x313880400bb95aac025f80e3ee29fde55e583b9e31cb8ad63d075c94d78cb5f56336c02012a7c5a4078b08c09f005dead583c18b3199cd2573a9b690dc5a23894fc0177ab058b198, 0xb4da82c78b6295996e09cb6de1d0ddc615262bba8f28265c8c7498b99580177011b13700653d85965e0d986a3f72c424a2bb4da8f24db63aadd550200006022b5593eca3b812b042, 0x9cb6a21d0def211487c9b873054f802ef9daea57316995c9734e5b2d98ac00bb8082e9b36010ac2c8fcff70d22304c5a23894d9d43726e673004005dc08023626d7e17b2d99cb25, 0x9d465a1d0dc9a1067b221aa43517a619a20379d96767004da3279b2002ee025f85d94f61a8feab52884bc222b528765b0e3f52000024fb29ec351fd253e00bb8097e170b1e14acc, 0x45478352975d06a2f87365b6dc4c0f850207baf0c6bc005465b36ba21aea00bb85d7e1be0d4a5c2f6e260782002c1d66c63b5d0007926baad000bbf0404bf0185d3f480b1e198a5, 0xacd5acbc1b33964b69b39dce642315454b68ba82198bc07219313117ce6e81d0dd0408008751cfc57523b4a574005dc0856add66ad65b33964b69b39880677011cc8568bab317e17, 0xdc4a61d148c874366c411f2104687cd1f20a005dc0958ab70570025f85e6c08b3ee08c0a3636629519d8a1b80a001046adc9c894fd29b3802eeb54c0957800bb8097e030b810ad5b, 0x94c504a6c36b71664132b355400bbafc08b8ac55b82bc1000c142594a0cd0b321bb554f99694ae40a005dcc2a55f80c2e1d0d9724d0733be4017705012b156e0ae004bf0bb708228, 0xb3d87f55a6d3e3c8802002eebf022e2b156e0af04003419a0507e59b72e42555002eebf022e2b156e0af04003052a8d02859b70866d48544600a005dc14bf022e2b156e0af04002, 0x4b1183b648421954b30011c90ee55002ee03022bcee91012fc2e1109a1d2d521604c008abd8280177012fc0617022e2b156e0af0400a398442687dc2d2a441159b5b8a512ca554d3, 0xbb84c0604579def25801452a29fa41e19964435486a6f66a7c0177018115e6809de4b00abe1dd220212ca6fb1717acc5822a95210cccb23e401770bafc270e0db7c0604579def258, 0x1002ee13018115e8e52121beb83bde4b0bf0b919952d3c06d13268419c2e00455fd3e00bb84c08af019a1be484fa391c00bb80c08af3404cee91013e53e2c669965317599bd3e00, 0xaefa48b696540f4c2d45e246e80c0177025e4b00abe239717dbf27f0002566040400bb80c08af4729091792c02af8b8be84cee9101115d66f8805c58221b549ec860b3326d68, 0x3b3451d155a9902e00473142ca547001ec3d80134f2e318373583647000041c83ac836460000aa3108b386a4868e010260942949eca24607cbe295285c01339c9e4260070cb72604, 0x560bf58766888c60378929001770154621520221a381304a157c0e0c819ad3e1707d3c8e0000aa2174b3282a0c8b5490d1c0985c0002bbd475617078d42abe581bd920996cc88c6e, 0x522ce20e1a90110d1c098250a525f2891819030a67c1f2fa942e00015dc1e353a8557cc904cb438af48c3159033b346123759800846252abc0002bb85ea3ab4703cea15dc271230c, 0x4617c52e201800057707af842b34c2fc5ecc005dc040f5f086ca914c376ccaf20395612537da592d1049c170bf004d89a7971ae001ac5223e3f55982cc00221b4454800bb8082f51, 0x2623a61119f9e2f2580b800041f2fa3d1c00bb809c310020fcbe89714b61c2214b7532dc048ba35373e85c013088b140800bb80b57510185d991070d48088e4347026094294a60a2, 0xb65a2dd6f9cdc461737c802ee1766328f0cdb4d952325b33959800bbcfcf1792c334000270c40066c6608439c596c3a180934c2cdd1a9b9f59800bbab4d2a2871719800bbb862017, 0x1099173480000aef8699246f3828f96306a5055a27621065f273855f5f85a9f65e00e1819900115849d8000577dc26cd821063497cf992b962a2d11c726400bbd96cd15005a6d416, 0x7c802ee1701b3058918ab964b693626e38b83cc02728599002ee1770c40068e664c9ec6c48de4b1488e08cf2db66002ee02bc961231070a39ec2d4336e347926da14c4b084317cac, 0x2e18694192caf94e217c80198eb2e14a5acc001649f2c66002ee028800c2ecc162462a9b363964b3243469f2f60fa25692d87040fabe9b8242e00015ded2c50b296d0210632d7cf9, 0x666e06a2c62b554a169900260f6363300002bb8717c0f4486696159601922ad162591e7524b25183c2c800057701c41c217663e5d659a5071128c1e3269645829b0eead0b802ee02, 0x805549bb16aec8b400bbba586236ea6081650000aeebe0480dd65a61bb45add4c101ce002d181eee7269f68a5a003e48aeb7c800040f0cd2a9000bb80838895f03c332ca58182a59, 0xc2b9d2c8f4e47eaa3998324ea5a005df0c91bc96305839de1458a473802ee020b80e65485f087705a1a8fc085a0000aee1701cca90be10abd609ba54b4130e64be5cf652d29ca6f6, 0x6e31c0822c92e636df0080401770105c073296d217c2104969f3b857ac0dec91a8fc085a0000aeebe10ab1ce6f4e3245ef90000aee030bcca5b485f0244386a51692379c1163073b, 0x1d98582f9005dc040f5f0840291bcab1cef92c1bd38095c0bce02d6880401770103d7c214dee15eb037bd412015fb445822118b63a01005dc040f5f0855eb037cb48c6edc0bc8235, 0xc000dce5a0ba591f1faacc0eb0c7abe702063b35a7d090d0e92ef9005dc045a01b9d2c1748a3e3f86bc96305839de16ab303abd618015f2b0127696cd171091695d96843cb6682e9, 0x3ca9a7800a40118ae20b5567965001323ecd715200002bb80c2e5a00de5ce587c8842aad993d4eeca3c059c4f9005dc04215f0300d3599002ee02c3246f258c160e7785055f2fc9f, 0x75b78c27c74dd0017746a8cc918868887098b9000361e0a53298005394088f154850a000015dd3601108557d32b2b326b3c7118acccab3802ee224c8a47b0eb30008555804f00e4d, 0x1a8b22ae592da6d4e4269e6d8e9b755699570d4b1c800bbb756098539008ad1a6002eef90185cb56757a6e00cc5a6e00335aba117cb09c3f8a155aa532e44475dd08e5d2f419d600, 0x58260c82459421a81b044b5a8000103ee74b2d10cdb500d0e920e4002d2141a2d002ee030b969f367dc3918aa50b662d32572c5458a4cc85c00037ca6c2e5ab3abd69b800b3200eb, 0x148189cdf87500b6f9000908129338a59cf9002d1564375802ee17952f96ab04c19048b26eb205e7a044d1c800bb85e43109500eab300b162f3582155a2ae592daedb6fb8b917cb5, 0x7626840145abbd05271d07a592e270e800028805e54ce3b9a5ead1948245e829a3b1d24fb5800866d78d4001770105eb1566a296212a01b901eec7588152b24d110c0f136be5b8c6, 0x410929d194c13868a94b8807400bb809a8a58805e54dc4c0a41f0e94bb07a823052e4eab0d13801770105e432a4c8e8aef79393500d3a28247400bbb7132d45285e54ab78dac6040, 0x1bbc5d2c127430ec7485bbc8ef9005dd221790c42542920b7e528293c64ae377493a18d13b1d216ef23bb0004885914deec27002eed45285e5403ac559f3501d0a4830e94b747a3b, 0x950e92236983b1f34b4149cae3755ba59cc127430c847562a4403a005dc05295a9fc1ec7869a4b54b005dc053090c4254f93520a18ae94ad4fe0f63c34ee18843e4017748c424e57, 0x14b718ece3f90198dd1fba401770bca806912ccb61cd43fc0660362c8025b0e3e9fcce697f3500002bb870b2b6708a4b88c2c802ee02872d8384e00350748f1d002eed45285e4310, 0x98226ab2d809f4cf0c7f1dc74006a05c744eac6e2acec984442c7f14b4dd8000105eb1566a1087489aa97ea6e10cb91d800bb8082e3a274a806a547966b150ab0a5d2996a071a800, 0x3ac31d8df94924c90b3a802ee028605e54d456c2cec645abb038f5880240c0f9a3b0017748cb4fad913c060cce1bbb000673bc31a8004b1d78ae13a802ee17950e89cd4765e4b016, 0xbb80932dc63b38fa0920515bbbb1aba620e90010cda6a71be400173ad62ac3a019b3712a874a49c82324424327580d4aedd5309034dc828f5d800bb8e82f2a01a46f22c2c2591e16, 0x590d568205f2d530e412441901c044b46a00bb8e80675363a56417ac55b712a219b5dae3412d440eb4818454e16e8d46a000b9d6b156dc0ea54037619df2e974801d24113b75d200, 0x48af806c868014fa2c9a03e201f2cc44b200015dc2e3510ad97d2a01d62ac9913b753441100e9624336be54cc8401f66c690019da06c211a5c43a005dc04179500c7475ac1b2ace9, 0x13ab616c710994fa095cdc02e350e528b2000703e6e350006033400b802ee020185e543510af96c6948ab4ceae101644e9d168aa24371f4080600bb808d217950d442b65699d5cd4, 0x56084cb295cb9cd6963a802ee022cc395d0cbc961222034ad974ad73a08f2233ba5995174e8301e0e3ab68ea001d8f29a7500008381b7a0200b340783a9a69005dc04ae8600d0668, 0x85b188e7b3d501ea1b3baa42c5d7b27400028707042df94c5dce0f4b23e5e4904c2d8e6e1dd353a00bb80a1cdf5f2b0421c324a62ea173804dc4447bb8c201005dc040386164eabe, 0x3b19012ce5c8b454e326d8a720f2e002ee023ade4b00abe245bf0e00a756cad73df6fc474fe0302763245c1e6e772a8b861848dcaec42e002ee023a8061cdfbc96006210e274c824, 0x2c244068333ab616213b1914ab90b276302c4f36410059a2740177012b6f2584883d3a2d0825d3a003a935e0ed30a7400027e4e41275005dc05792c24406752e20c4e6756c2d8e21, 0x2e244421c5542c8e8d0d882a8e48ba0a322d4ba80e82c1b53802000103c1cd972001a8f20c0669ad9000180b376a000049d8707042012e19253177383cdc9ea686d5400bb808b979, 0x6427506683eab6172d109a4cab900800057757430070e4e884d2ac32ca572e735b413a00bbc316cad739dda09d005dcb9792c275be015b2b5ce476105892ca00802ee024e8061cdf, 0xa91b8b800bb8080351571661c5c5f03c1d522c802eeae8624749a5a8de4b0690dab1e86f0454970862e002ee025743006832c9a190ad859f4426596ae4d259005dc04032e00618ae, 0x5f9640064582495e2512561bb5617802ee0201a46f258055f003a4d5d474bacbf27f00592e2f958213b190dcb9a9088de9c478bcc2830080004df8707212611b95d8661000081f81, 0xd45f22fdc00cc9176f43506440ca963042162d0b420aaa36a8271c370b200bb807700317ae56a8315abd8a226fc39ecb02e9da98598b8bc00a122164dcee2c802ee035cad45622, 0xb3eeae590000803b801970b442528acd6dd648900cc62d002ee01dc2d0409a308921cdc1ec14b45a0009c48dc3080005770080e2f0d418654a425a16841554d5504e386e1700002, 0x269d400821532cd5293389d9c6f005a4f26a0010cd4a671840b800bbee2ad58acabc455b52959f22c5a29021b18eec8f2169d16801771780771517c964b556165615e225229763b2, 0x8aa65ca4192b74de275d464205a00008020310ee05e592d170eaaf21295062b35ca5bac9320900cc6178000577008845e592d455cb2507ad040104d1be32e38919cc2570d1d63d69, 0x82c8cc87500562b35b2b331945d311b1c475005dc045a17af81e0101a64dedd4d104500e872daa43c264bcd80c651bc017700c55cb2517a657c6f13aea321037802ee2f5f007705a, 0x118323eea9c9504e5a00235b0542a00290e2651093a00bb8b1491dd888f64cb3ca48017700d5ab159ad9585ebe6fc38ea221638a225d3a8000556ac566b6563a832913f979b0321f, 0x1a0cce93588a04e206e9505acb03cd0fa7e6c15000026ed5ab0924e854d8d26508c191f754e4a854005dc042f5f004060f2d1bead58acd6cac754199d26b11408020924e9b1a4ca, 0xbb8045ebe2a3e4b95117802ee2f5f16aa2548745d04ba8c880b27a03b2c5a994d0ec692e2a002ee022d1522e6417ad8b3515f004072c630644a24b3b74ea59005dcb459a88bd7c01, 0x80c846c2d389066b6fc389cb634c1c425b549a80062211b1c45a0022b1459000085e01a883ea40e432505c542b56eb3568ab71ca2792c64d4631532ca800bbe934b146e09ca800, 0x68104de0087150026f1d9d6ad582d2012ed208089246f000b4551940002ee02870bc02996e084d224594a55e750000a1c0f17bd0df19430429aba0e1bc002a4032cde00bb808a82f]
private def c_1_1 : List Nat := [0x4ea5da410492480002ab560542d71c4924571f6e2a9080fa74017701a0ca82f00b2128d03e8825a9734ac4d0cf20a66ac2dac248ea00bb9505e01871bd282034ae92eb611969ba99, 0x728ee4b08b4d981aa0005dc042f37c5d046a4908574204a2d8a880113494000592d0409200150020337a0d244236388de00bb808066f419505e013a89d249910ac9682049002ad58, 0x35248426f2a005bf0e8ba096cba1025140aa403485804711750000015dc4094490862a99728ee4af4845a4f45db44b1ee1a550000577179be2e823524842ba102516d0e00a822a99, 0x2c9a8de434d9b5c788411d652804c885642034a425a2a3eb205400138a1ba800022b12750000aee6a2a0bc020337a484280419d44e99462752ecb6901c59349ab88a66f0000aee2f, 0x2a438380110ee05e03414648c4257a96b114358aeac6d83c25bad11f1180177012f842b0231948c00bb80854be108bc020341ae54a42581948d2d3e825fa54005dc042f00e2c0654, 0x48c30446b4b0bc0002bbaf8420101ee0b22b1106dba98878b85e0087b80b62a0000aee03008bc54be10ee0a90e0e11972b58b8ac44bf2cb75301b175340200592bcb200bb80854be, 0x2d951e86e239a40cf27d064a554a7bc0ae2f004e68a79348000317874a45edf15039468628d926d44421500002bb8057ca110ae45e46562c15e2f001b888e02300005775f084062f, 0x833400b96d46170000a322f00b7e1c2a0183c1c695196de86e23bc98cfa0c8944c52aa53d865734800041c04d00b61b519a80164a2150000200b7e1c2a94c5c5e0f072194719, 0xaa50af313c962f26357ad0a400bba4156232ea4598940053de0573a802ee022a439be01352f8d32c0c85ca4859a9d4b618519a4017701552835537a3c2b4f7815cea001e8d9326f, 0x32a8d8c140409574264ba41b4433cbe02e003514410a32a002ee0217805bf0e1500e32543494546085f0801d51960643154293d4cac6128992e906d10cf2f8290000577292166a75, 0x15dc02df870a8a486964d0a8be0cd442e8534a8c31540a00cde5d61329ace820188d697861d0d400bb96ca2f4aa5048e6f56b28b4690000802df870a8a486964d05e030c85dea51, 0x518800a355d516a27c0b9e02ce80b8002e632d4002e00bba45ce236d85c0002bb805bf0e151490d519a4b0a8be0c85d0a6951851746a661d5230c119d12e14005ddeccc569dcea00, 0x801a400021780c287b00b7e1c2aa8a181f190984c0052029a4a400349a8d200bb9e18a58b4b36f3258ab94d400012ee4c1f97d942a6900516807844c98a400bb8097c2f01850f601, 0x9a6c2600015dc062f0a1ee1c170e3d4caac8584ceee76514801771780c287b8737c02be0b96ca4133aab4f04702bd02e00bbab95a473c00004692d26d988403ad03f403a800b49b, 0x9a3e8dc17005dc04df8700426b62a0856e1b270bc068197bd6806535ac01e059a05c01929305000028737c02171084cd5925dc98361300008062f0a1ee1c170e3d4ca21292bd6157, 0x5dc040101b7e1c2a1784c9cb75b06c4254900502e5d478ac7a366e3745c409a35cf684a004c0002bb805bf0e09ad96e1b0a05ca821274505e2a01cc198f6489ac590c7aa3cf649, 0x7385000020184d06015da94bb5596d4ca614650ad72190c5505e000104c072d3f20d4b55a985c32b0328fd922b0004c072d3f54d06a500aeea8f50c1a0cab0809082e00211260214, 0x2f4c5b63017800061341ae2d0306d8bc0002bb80c2683008bc421f5f051c415979f80d2d9a5105486072e16e140000aee2f10af83e130080cbb5596d1ea614aa1f8a6ca0c4bd6f67, 0x5f230502faad506042274b68f533f0625eb7b38bc003d1db29bb1f27002ee1301ab606681800005770a08518be0f80c268300ba1c415979f8180696cd2883d6b0bd6e20072a21e4d, 0xa000042f0184d061452d5513530cae770421585c000309a0c5ea5aa80577540a06ea6170c2e42800bb80c268317a96ab5400aec28be460c031b8a98f42800015dc28130080c421f, 0x5dd589c32895922f000040613418524c2b0c0ac00020980e5a7e0a4fa94051a8ac000309a0c02bb0a49973230c05c00020184d062f52d54288996d4cfc195c85e0268648947e9c, 0x9308030b45ec14cc17005dc2e0309a0d4a015d8524d791596036165f2b5ec18341267c8c3d8a1922b005dc2603969f906a500aec291148de4b01615ab05e6516431935112919162b, 0x418064c1710af8312396d28fc3507391c06528b25182815802ee010184d0614932ed4a2b0baf8372d3f0bc2e00bb909ec530b51410be102d1504317800061341a9456420b8057614, 0x100040613418524c302d8a86ae80710a68f60285a8a2a000040613418524c5b74108a6f61a80004171084c068c540a086c9589a06000bb8082e215f05018069f0bc0177010500613, 0x3c2b4b183461a0153b145f30ac9bf1f80c2f4fae2681944600210994607722b0000aee1710af8020309a0c29260c0ac5e2abcab4b068648a1185b741242cf61500005771585c42be, 0x2f0f9d49a118c001771580454b70184d064331ba86000bb8085601152dc2e215f00c26830a498fc0c030bded444410a876817802ee02008a96f865185c42be0184d061493246f382, 0xcc666579bd12573d9fd06840600015dc060109a0c29110b85454b7158bc619899da4d89b92c29cb15cc8b06ed2008005614181082cf618002ee011528d6e0309a0c2926b40c196f7, 0x1004b179ac5593214090540001bb808b179ac55932dc69827752fa2b556e9a0e0e4fa24910500002bb804b17935562adb8108316c996aa0cfe328845a543c13bcc7413005dcb179, 0x15562ac1419ee0420c5f2da5f456a8645123951e8fb440a002ee58bcebf316915495cb15cceb63fab160a8008ad70a8017701004b17935562ac130a90452d55b204aa127085c0177, 0xab05428a571084188719af96cd597ccc5019364aa470513991a0170000405772c5e6b1560a84c82296eb5652b61882502128d51048064c04c00030bd54281400006ee022c5e62287, 0x4ae6a2ae592da42b16198c770dd108a16c14005dc020201962f21409da4d52552b89ca0c43c565f330f9b0589b853486e1300008021409a95c4170f8310f2f09800037701162f358, 0x438c81ed599054017701050421f5f2da5f10031fa882a005dc02022c5e6b1560a80c295509a977033208a5bad594ad862099c510f67a9505c0001015dc26032c5e731306621f3b52, 0x115a02a0000ddc04125f03d0f359659432140000c2c6a7104c01772c5e406130a056d3a99285dca2a8ae986da46516806004569c5400456a02e00bb8040458bcd602b560b88454be, 0xaee014384e60125f03e64140fbd4e4ad49854083279b7463384236a843e87d504f55513bca214001307a0402002ee010100eac8709cc03e125f03e6414acd6cac5a4d9a5953c, 0xbc82af97d48cc1495547850000101ddd0e13980500891bcacc15abbe39efa8faa81001770080824be07a1c2735030515f5721a6cc6a6d58800eb359264ec0419324e5040c86a8404, 0x56a458e09dd4bd5c1c3b4199c3715000077700c2d5b79055f2fa9108ab93c7618b3846371a448460000ddc050b56a445833a931c2209574bcec1c833386e17002951e220a8000777, 0xa00194f61b05c000301006ef79055f2fa91020502b557b1cd5b0b0b88c542b7982774ae3b4186e571785000db7b4be6e849f35872c96192c5e00010729a1b1da78560000ddc050b, 0x80c2930aab88c41706810421f5f1bd332f208a40cdd510c6a538779a4a2799ec91741a068000777008092379055f2fb7e4fe0028215f2b70217399de60a48607eaa76848dcaec4, 0x84422000a4c2aae231035d604039a67500a91d00e0011bc4548403ce16050038026afb081114e2a0000c9a23002c82e200d05c01775f06800010a01164fe0882ea4690b802ee02, 0x3cc0081575c542ee592834556ea4d487e896ed4c5e191829d6011222a42a00bba646000010643200008c45e0001db0540001da81a0098052aae231035d61703bbd5211100680e00, 0x1100028af8055c46359ab8c20360000cf235000515e170a81e601a581da0023110441738110015eb0dc011468d322e4451518b948125068aadd491f97d8622005dd3031000515fb8, 0xb70f8544606d6e4b5972d5a2a150000ebc460000ebe3e000fa9352da0fcbe112130c6834005dd3442005df663e00010869b31d49c6741b80028af0b81c08221028c6c9b2e5268c19, 0x180880001198540014024c00e151087c352fa4cc8d2231ab8d4c1003800041f0f80004211080028af0aad086635305400150a2bf7007980102e221bc006c231a86960e32222ec034, 0x1c282210ee02a0419d4ab611ac966ac371b37084ce2010c0001388d800070a010342219d4ab759ab0c05e152132840345898c86a61100002731a000075d198000e142d3285815, 0xed0140000c2c0b000500e2210ee15e157b10d3669162d046358a85dcb25068aadd552492c400b53ac25c440f06dc1248319c0e006e1095240673048e4b003702236213388049, 0xc852720d19d4ab686accb2ac30179084005640dc6cb1068000e0b35294080c9787c421a0cc8c2939099693705853fd966516b862a3022b942ac0928981aea1515edc0d00008180c, 0x35294421a020325e190f84c1a1e1a41646149ca186d2c114300a65643845e48460140177570880177be02800030500c0177568780177bc85c0177488580007059a94a210d010192f, 0x4e40d000d88e677002800030f0100a223381c01775b81401775b01000040382cd41352850420c0d4be721f0cc8c1a160b878063405416fa05a939c5ac46595ccd28018000e0b, 0xc1a0d005df1c0d00004041205000061a020780e20052a0460d1b19dc10f25179ee070000c148c0f012180d3b9a254e18809da01514b8a225f06800061e0202a1868243841a0a, 0x3018000d0181c1416c7d5ab55c230f80ae08786c2e44b022c3c189e8244c2900007742600008120900009a81e0001c14130a05c00026c85001775604c000d038842d8f160d12c12, 0x411163960458792419961c02600018480e211b0a4cf293205c26a94682c4938631e824000680c6c2933ca4c8134101c1416c7d5ab55c230f88ee61198094cbb00b58d390304c0002, 0x18340e0a9544024f3049f66e130000838120003406070505b1f56ad5708c3e0908a18110b84e536334585c245068001a0309430ee07110442e0a1085b1f56ad5708c3e32ca9c310, 0x504c2e22861962012798244c130004c1b0b149902e00018340e0a10ca426830bcbe9a0963bcc382b8885426000e86c7a3b4f0700003038854a1606848330191d542e00bbad42c00, 0x140bdba1c000050e01000341c42178b9b80e0003414301784dba1700004641300036ac0d0001c07580680006070503616130881444643705a1ade0c9125e8d048bd8e07000361607, 0x1836530d0e00415181820c272a6e89c3a00018342c19074a69b100c01484801c37038000181c2d290b83a1b130cc4038363441d114f849b41c00018342d0d0cca5071800cbcfcc7, 0x7800060d078c254160e8081d29049f66e230003406160e80a200f18048380e0f4f4122611000060d038583a0270c42541c0754a5227213743c411e23a7acc919fc1e000103c0400, 0x12831b9b814084080e000081a4112b7018000181c1b290b0383a02a90723c0f41c8eaae2529b0421f184bc2a0c650080003068583a020e03a200f18370242221100473d6b8190937, 0x18081e0618af0484002c3c373d3dcddb4840d800060d010540a246e05a7a063d4dc0c00090ee9a160007a7a120dd342a000680c3404180a100dd02c3c761e0c4f41e000181c1a02, 0x1c0602078841218dc4dc4c0c02b24f46579030000d0383c43b80a831ba18078000418120e21e180000c1a0218b703216a6861100530a0a48180000c1a0f0d909ba155e054000d, 0x1834040c9520a38053089008316e0602c06a9c9012579ba98f41096014000d07374180c000300a0c0000c040d178c1b811120140a000680c040f060680830309f8500564850ca0c, 0x70c425421dc1047edc660e41608644dcc8147929c9e070000c0e0d01015ba0c8808770416e0e4244295020f53d0400004030681c0add210322d2a41470da1a020c04041588e80c00, 0x1000040102c6c02000285c0a00028040200038101a0230808000601810080003835ba070001c0a13038000c0d1801c000505018000d029080c110381400030681c04056e9081916, 0x101011060100008072a]
private def chunks_1 : List Nat := c_1_0 ++ c_1_1
private theorem chk_1 : checkSymLeaf 480904 382384 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 748 45 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 382384 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,1,3,2,5,4,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 441248) = true := by decide
private def ptags_2 : List Nat := [0x566710005a471000564710005e2710, 0x5a871000568710005e6710005a6710, 0x566810005a481000564810005e8710, 0x5a881000568810005e6810005a6810, 0x566910005a491000564910005e8810, 0x5a891000568910005e6910005a6910, 0x5e2618005a931000569310005e8910, 0x5a661800566618005a461800564618, 0x5e8618005a861800568618005e6618, 0x566818005a481800564818005e2818, 0x5a881800568818005e6818005a6818, 0x5a491800564918005e2918005e8818, 0x568918005e6918005a691800566918, 0x5a931800569318005e8918005a8918, 0x5a452000564520005e2520005e9318, 0x568520005e6520005a652000566520, 0x564720005e2720005e8520005a8520, 0x5e6720005a672000566720005a4720, 0x5e2920005e8720005a872000568720, 0x56692000526920005a492000564920, 0x5a892000568920005e6920005a6920, 0x5e9320005a932000569320005e8920, 0x566628005a462800564628005e2628, 0x5a862800568628005e6628005a6628, 0x5a482800564828005e2828005e8628, 0x568828005e6828005a682800566828, 0x5a932800569328005e8828005a8828, 0x5a473000564730005e2730005e9328, 0x568730005e6730005a673000566730, 0x5a933000569330005e8730005a8730, 0x5e9338005a933800569338005e9330, 0x569348005e9340005a934000569340, 0x990620108906201005e9348005a9348, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620108946201, 0xa44620109c462010b9462010b146201, 0xbd862010bd462010b4462010ac46201, 0xb1882010a9882010a18820109988201, 0xa44a20109c4a2010944a2010b988201, 0xbd8a2010bd4a2010b44a2010ac4a201, 0xb44c2010ac4c2010a44c20109c4c201, 0x9ca22010bd8c2010bd4c2010a48c201, 0xa48830109c883010b5622010a4a2201, 0x91ca3010bd883010bd483010bc88301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbc8a3010a48a30109c8a3010b9ca301, 0xa44e30109c4e3010bd8a3010bd4a301, 0xbc8e3010a48e30109c8e3010ac4e301, 0x9ca23010bd8e3010bd4e3010b54e301, 0x920c4010bdaa3010b5623010a4a2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbc8c4010a48c40109c8c4010ba0c401, 0xa49040109c904010bd8c4010bd4c401, 0xbdaa4010bd904010bd504010bc90401, 0xa24e50109a4e5010924e50108a4e501, 0xa44e5010ba4e5010b24e5010aa4e501, 0xb54e5010bc8e5010a48e50109c8e501, 0xa45250109c525010bd8e5010bd4e501, 0xb5525010bc925010a49250109c92501, 0xa4a250109ca25010bd925010bd52501, 0x9a50601092506010bdaa5010b562501, 0xba506010b2506010aa506010a250601, 0xa49060109c906010a45060109c50601, 0x9c526010bd906010bd506010bc90601, 0xa49260109c926010ac526010a452601, 0x9ca26010bd926010bd526010bc92601, 0x8a507010bdaa6010b5626010a4a2601, 0xaa507010a25070109a5070109250701, 0xac5070109c507010ba507010b250701, 0xb5507010bc907010a49070109c90701, 0x9c927010a4527010bd907010bd50701, 0xbd927010bd527010bc927010a492701, 0xbdaa7010b5627010a4a270109ca2701, 0xb5528010bc928010a49280109c92801, 0xb5628010a4a280109ca28010bd52801, 0xb5629010a4a290109ca29010bdaa801, 0x240000000c000000040bdaa901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xc4000000bc000000a400000094, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x55400000334000001a40000019c, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x62c0000061c0000060c000005fc, 0x9940000089c0000089400000774, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xab400000a6c00000a5c00000a54, 0xadc00000acc00000ac400000abc, 0xbb400000b0400000af400000aec, 0xcdc00000cd400000bcc00000bc4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xef400000e7c00000e6c00000e64, 0xefc]
private def c_2_0 : List Nat := [0x563400a8548683400c5874dec78b8784effc600185190e899fb8b002a15378c5000341b555e0013241a0c014fa85e0038a5a98874cd00802fb78a20945cf8c5002c94f218053201, 0x63b0c4d2d4a2952c0b211550edc25250001b46a49286499064744c743bcda9400335f0013a6344c2296ac84e424286d1a94348661f8d0002c36a80d80002c713cb5fe235917d181a, 0x112cd18c7020e162a50021516424a0016a017c337178c7ee35282796c684ca549909940f342312600743281e935506410dc49800aadc039250ce8002594a422a829b88624a9400b5, 0x3a329ea4f27801260152a2138117801e48c2040753cd01e361a43b3ab75ea17740016a831d294ce6d1fa7193782e2113a1f6131c0e385929400831d26ef0944e1a94a4265294005f, 0x2205b6a80000526a5442d4ce6d4e3c09edc0caa02f1f98a05e90e3893c0001bc2a1549d0c16a62d082ba15000090bc9a8674001260152a216a6d4e046f067742a93a082e4912af4, 0x27a6ef09c35295100e5443dea772f9d1e8dd0a2a000935a8049e9bbc270d4a544039dea8403d1b6770225a48c2298143ad84f34078a8002a104f46d9dc08c2880744cfc540023f31, 0x95ca8ff320020eeb74bdde6677abe4d2e536b84e274a80000526a55aa0ea352a9d509eef4dde1529c352a1549d2f96944967ab41f955ab10017586c564a95c88d74064f0024d6a01, 0xab562b29305cb152634d56c360013230340a548013caa0d02ab72c3224c00015aa4c9e62544c8364f0006d24aa1386a580a0d800161b96244340a0d8004d2c0586c001b05aa41600, 0x27e29062654ce8c6aa4882c4b1a7c334060817489c7571d5680083a8d4ea955b955eb15a4d169e2a9324b6ae004d56d340084424ef7200068153a0020ef37b0ddeaf8a8a8d4aa754, 0x88244be120a3aa065aad000021b27e2af15aba895128f310a9be337a438ee1f38a4567102e0482ee98216ab40000e2906f866cb6324c1382efc8d492aafe640155dc63aba800021b, 0x34ca4478762c00700f306ea0095ca8fb5a0013c038a4186eb42654ce8c6aa4882c4b1a7c334062e71df8757fabd5c015a0086c9f8aba8951290310b472df478da1ef53b9d044b3, 0xc6a42f00f47a443f7500007198d3bb29ea362aa413219c600002c97a0cca48f4c85b1a001523ef00c482446c227ae30015700e29f0cd7ec5c3a6f925d4069822e2cfad42a92a1f75, 0x47de120361143e4c913a04a204f0000594f51b15520990cca8007f92c94012a00e284a2dc6a42f08f1987e1d25489c425109280232fd8b9bf1800ab93c035aba89512626fe30fe2d, 0xba8000357128baf97bab8000283951df1a2a47de01c904c8d8870f5d9f2ae0000e29070517c42623009aa90e02273408721911f24a0000e289f57bae32642544989bf25951df1a2a, 0x2b15db0570062906ca6a1df1882c79d22c02221bd54867984c442f42cc0324c44630018a41c41d12e799303a88572cf1c5a1eba71e0064a541d8e00351950f931d1d110c6002641b, 0x4cf13349e4da77389b00107516cd52a791002590b90c800044c71388c60f7c8000320987e3c004fab807198f87bd496774415f1d8c001551057c71ddf81d5714e204937c5b1e00, 0xc3e4a21283889c16db87234cd87000bca6aec9000a8131821f0e0000dd49f57c520efd88bf90f0088c0e0b0784c2e1b0f8fc815f1c775155723369eba271305504f0c000102a2138, 0x3a229663dc30009f574463c0257c71ddea82c3e4b27870064ca8d8692bca61e88340e2448e64c00f794444a6726c2ba38450eb432600c509c16af63a35546420b6917381a648018a, 0xbae330c893123b1e908db28ee22c731c4e3811bdd1ecc288380d0e8d803184f00a0f0e4326154971b8d8009f5700a0f0c4c4463f0e96429dc458e63ab84e231c349ee511abd21e0e, 0x2b859094d000749e0192b6618cd4c9fc231b2be383e840b01a1d4b002590a228d8010643265fefd0c0013c02838db34864c6cdc2194eb8dce8b46ba51eed48bbd3696d90013c0357, 0x70a0ca8aba000038a278769626643cc5f4d864c460132721e96007ea669b737e038502245210ce652bbb50b8fa6801f8fb3bdcc007d15845f68b351a1dadda6d3400773887d2d0e, 0xbb802e58a41cc84aa521d4acb70a8d9ae262b3a39dd68b4daad76cb680e2377b98385066455cc002b089a5177700629073109aa8153212a948752a89891cedba5cc56113422eec00, 0xc23f70b3a5504c17868d2c0c6e5bb2f850330fbd2e60038814f4955f9605622655d8014b00e2906f882dd824aa09dcf0cb031a7474df21c86447cb980315775502c0711c30027012, 0x172a93d05bb991617f005ce9601c53e25afd8602e32aa012c1806446dd808713d2557e58110b1957e002f86629875d80172a58071483b9c30997ec4556ff80c4e47023ac12d70625, 0x5290e1952b2dc20b51b88e951664759ed169b55aed96dc02a8260398c1ddd8691c4703827d87cbab1b98001c664536c638200120e38ec08002402886000001c5096f732544b2f80b, 0x92005f1199d62cfa286a2acb1830000506b02d5fb0317c1191e4f11d604000141cb5ff3a2da75e43ac100314a512cc9509d78828c92cc08008721911f2fc00a58071483b95cefd7f, 0xa89c0063a542614e2522ae0b4f2c22af0a58bc46d4e0055a287d85000dc3eacc71630800b9d2f026f00e2907243800d48985511706a512dee64a849df01551acc52a758aa55b0600, 0x63a0651be0013c3c783bcd97b0020ef7325424ef951acd4eb154ab5cc018a4180c8aaa522b40425bdcc95093be02aa3598a54eb154ab450014b00e290773c09bf06438654a46f8, 0xc19add2b61946000ea5b8d70600c504cb518be1723000c504cb4f3be18c161f8c2c4e318003c9e2a8315ec0114c52a948029248ee62556decc4b81e391bc5a275f03e5c452c40ce4, 0x6f4609caabe0083e5c922296206be0019a01c20f0b6d08a0014e9966d2c038a69451c918c20f1a0ad2d09664a805a76580a7200306f0779b3080054094c4b8c180314b46f04ef718, 0xbde10b6d0223749b05c29de081929c6dc800c740ca1850029d9b4b00c60b43b685f00183783bcd718003914e9966d2c0314bddf0b470c1c613d14000054ecda5b92297b4ce29a045, 0xe2a283c5689664a832276580a8a001609966b61a45b684531c578d8470eca26889babf3a450010581e1504dd82474e9870007cbabe451c40c729245000a74cb36960172451b17c, 0xc552d4ecd4cb916114bd96ae4d0aed72aca812b02b18e2bc6c2209652fc44a70007cb8be4501ab00041d46a553aa556ad59ac558014b722c14f14be169b0d01e450014b722c14ecd, 0x2e3f1c2683db89f80079807158088364fefb8a9c6b00098bb461057596a96001d807140a13c520ada9c614ee5c823a505280013461288a001a0cd00c60768657096ff329d3900001, 0x1852dbc037e451b22c08a2d0a406c8019a01badcb14d01dd6eac6227a6650f3268c296deac3f08ad2ac970e42058ca0018e7d95cfacac788d0b59003f31cfb1e9f5c3163dbf00077, 0x4cb42f6e427dd44ac7570eeb756314a154d913c51dcde7b80db558c815f1c5c39385b20008e3eb00018415f98e818f42c324545000772e411d2827e0000375b9628775bab189e64d, 0x64300c77fac803148309aa93c8d090e9bea021df80538c048d90454c4a31cfb2419562db19564005c3908163280036402832790e19527c416a3751d09574ee1845001725380714cd, 0x26557223a5ab99e55b55234240abbcc25b763dafc6a2c87c50018a0182d612d31d6c00d900a0eb30c262971025c4d6400018a5ee30d953e2907597737a623a095453c86a900c7643, 0x3be3a06570b2147023453487cfc003cc3282819dd2c537e231673838c71f8001dbf1f80027b018444978025d2f41450000141b662905264ba5e826c80228d9b90071483acbe1fb0c, 0xac5daf95942638702045a15a441c38001c06875f0009966a082d59c7210ee38100c9ea8b7b9a6ec002ba152c3811a29a43eac801b2a700e2907058a1305ccd4cb418eae97bf2b104, 0xc900002259906f097f9d18d1990003f1b372538071483c6430984fc455713911d2d44afdc82a9180badc6b1800055de5ae33264000d9538059ad0c38945d89c4630009966b1d5d2f, 0xc63e320c752ab9a04d988c026e4c22a972b301576b956541894a0063e2906a521dfaa5511d2e51d92095dc058098b22461327262518e7d920cadb588c94a00c52a90c1398e189ac8, 0x94c5b2e4012ccb5187e00002a76ce2826a5723f15ab01296e64a849a92ace400628277b4696860b07e000038a09939b0d243879603b2ddedc800ba8c04ac76c8014e01c55c9b2fc, 0x5c8010728599befd1e7e001f0a55380507339a629f960942cef66f6d434b75f05191a52c1e096bcb956d70c53da8d5aa5379ccf276b90016a30ebba989e0ef35ca000f852a9c038a, 0x70e38ee9620129c4e1000f48ee170801720186266b0a763e1eed7caca11a6297e0014aa700e29f0b955230b5288c04eeb07128798eb9003e14aa700e2972fc094c5b381012ccb518, 0x2e54aa700a0e604c1731f0ead27879ee277e38800b952a9c025a8c13eead98609532c7575603cd27b89df8de709160e167115c7a85450e1c200be3887a476dc1c00d3420a5c400, 0x15080ea2a001720141b86284c668b94aa756e1ef65a8c38800b95280714e166c309f8137c90e0034c3fd5445bbe2cfcd42a92a1ee1002954e01c538518b3bd848dee26cb9302e1, 0xc7210ee384b22c8254005603d7b2d151bcf713c1d04ea2f9012c54001510a961a97dd454002e4028370c5098a71731d4ae20f3499a9927d615d87bd969b4456f1510a961a97dd4e4, 0x16a94005400a458c9966a24ee3862a409f7508824c50fa585cee002a00522c64cb3512c44793eeb7c3105296770000506a752ae5c314260b99a9963ab9c44f0f561a4e42a5daf959, 0x53d61203747df02c77001dca8a50e93e0b251789a9aa7003118a375280132cd2a0058c7752d6120384785af877001dd4aae27cbd5aa5001514a4f6231472a5002659a5400d62ae90, 0x1d131be5400005070c21be2a425a8aa072001c8e18e38001509e772780188c5528e18c77001dc025444a0e8b46a3d209e1d2193c0149b90757a6f90c88f81d0015002cd4c9dd4a4f, 0x4604e604d55cf87b3f5b5028263a145e86390013dfd0b00e2814fd8b9c004c15c8009e01c528e04125380002392a20df0df128eaf332bd55ae69a05cb0c73a462940083a95c2a371, 0x6011182006693da22d653d46c53832e400ad558b4aeca5b000ee01638e59a25bccc9517aab24d340b964e8c68c1c8018e772780714831c9514a4cc445312257f29eab919b2e52eaa, 0x830518a00418e8849c69000ee4f8580506c459dec89842ddfb20c062800b0ca4b0b6f011452387ec10013e16381c88c02d166a656cb960b1166445f0188c845b000ef181db1000c2, 0x418e072235b315f0fe8613228a7aae4474b51b3d4587d8d384a48464858e4a65f028e0fd1c801e90e3938400b627c2c7039119dc038a60a11577862a590ccb054c84ad25aa3a197c, 0x91c20ae2002c916095b000ee4f00e290699532d91cc51d10ea3525300184c00131400b64c80506a51293313885b0009ea64cc2c038a7c3fa180a7ec5c0470922d8007727c2c038a, 0x8580714ea620edf0fe582dc32682232a1f243abf000a61c9dc038a5b391d44056311f0cd86390008c59ba9d400012fc920742ba8004f43345c4e40013e1601c520e197e21c180523, 0xad095fb173806a481a00008de1aa7d42c97d5334474432637c3400b2586a1440e164dcb553001c8a61c9dc9f0b00e290afc4332da2c507a9594198781ceb24528007285563914c4f, 0x9213e1675250e5164072b75285366bd4d4390013e1601bc0212a8443880720027c2c038a1cb914a1a7515880b25ba2c923bbc49156952502040870d001c87727c2c038a4332d8a0a, 0x3dac57c7001aa94ac472decce5d648e4004f00e29fcfd0529400012b0687237425e1564220311b8f866954840000b95bad21a335b90f35108003959101cadd2114d9b0f350e40056, 0xe2906e56e959f0cd260ea289d09158001a3b93e1601bde10b6425633c687530370ac0027c2cb6014193479058a1305c9957e1440722eac4840092068ee4f8580714561c8dd5642, 0x230f56256000689f0b00c907256393115837558f5628a23de00a874b08c72002b0e6481a27c2c038a41be19afe26450e53009aa94b3a3845ce400c513424ac550aeb6d4390007324, 0xbd894b732545fc149d6280034392b1dc9f0b00e2888b0601caf6252dcc9517f05274e4002780714837c335fd172602a28aa2684e60720015876445815800561bab092405915800ab, 0x12a8069d27c2d06f866bfa343a05b99905b2a8dc56ab6a160aa00562dc925534c3caa003b93c038a41ac180c57c335fd1726150158851aa93a0b9b60a7d409fac0007727c2c038a, 0xac2c06ebe03119081a002157e49580009f0682935580000e2906c868432fce282aab0c133900002f866c30aa000d1dc038a1c958e4b0012755055129896a39000687256392c0038a, 0x992a2f55649a6816c59618cac003b8e4aa01861355a2517627104d001dc725500c3133580d13e16c46edec9b842de14f0968214c9a000d158727727c2c0283bde10b672225f932ac, 0x830e8999153d5434003b93c349768b8a1601c5008e12426800eec08b89472003b93e16011c9549a1a622b2f7842d86800771c954ac1a27c2c0283392b6fc433848c34003b8044b79, 0x1c800038a01a7912a527c2e717721615de5d1c800038a418c2ef058a130600000e28061a27a0de6c8179160c87260c260300013c038a419dc34cb4bb4674e2ad0e49afd7995824b5, 0x36b393820bc210ac0053d549a0000a0e0b1426108001a2780714831ca5d54039230c88c86809e221382c509839002d4344f00e294a02ba98985241834532d01cbcc5edd1dbc1de6d, 0x1c801266d4e3c022191dc3dba9d03a4c009b7785876db6ea740893002d4344f00e29063a44d44a953aa1089a4c833e05ee80931db2aa90159377802a5162382b00002831d13e163f, 0x54aa8c61371e194a000d00437757e86c001a27c2c02d166a65a17556094ad8d3c2e6549008ab0002a0723cac000d13e1601c52d4725668b3532d0ba989595d49ba30ada3c5721356, 0xf419be62448958ec3179c23c39000689e01c520c72ac2106d4a4c833e0242f12a4436000d8e5584200a0d4f55c88ea9ca512d168d47a4526954c5280072ac210689e01c53f94afd, 0x17935ec4c1334532af49cf6793b56559345bbddd1a71523ab001379cab0000141a266734a8d48357527c2f1514b0368995f2db46f63b9ed7a795c9dd5a7337528003401ba93e161b, 0x9cc0ac000d00507751cab04a89a2d18ad474cd20991453d3a934aa60e4004f85804acb0c6ca8f056000b4229058000721a00dd49f0b0d87906b563b0cc47044d4667529a54ea8a5, 0x58a280c390006c9f0bc71e0ba9620ad86e845881872000d13e1601c520c361e1cbe19a4cc44514e4dc8958a9369eba260132721c36001cbe0028366932284f85868361ec5319242f, 0x2a93e160183431335826938a8574b214464d0063908202a002f81627000365527c18030c4cd61a2f60d5d44ac757898737b5d1893893201349a006a214564d0026436392b8f90a37, 0x46ad0c40352958002f2686caa4f85c1484d14ce16b07882258a642000bc9a1b2a8689f0b0f41484d14ce16b04e3c1512c572a0009a1a0086cab751293e178a17ba18e720f0bc001b, 0x8c3c68535b328f060c75ed743d3126c72002a068021b2add44aaf27b458e2f26c2f1439bdae91ab43100d38404b214ea348e8e400420d0043655ba894a8c717e2a189957d6072ba, 0x44a0e8b46a3d20364f85e2afc43a4a8c04bd918c0e0300006c344f8580714832add45e542115872e2bf10d5403a92d2a25b313ac5e000d0043655ba894a8c72693e16d14c8e6f009, 0x310e20c391ba416c0908c3ca617652a8c01877004004f1c418022f4486aea6218265a21b85a3c0d7c58940298e551742aee1c80060991786c0358272411e371c0006e381b800022f, 0x1c0005e1a0090cdc88508846000178680289a2d1a8f48481dc3b495e429467c3b01e4309919c03a000d20c5e000d628360000a983400180059a01000c1324f688045e890d86a1775, 0xd492340205c5c72000d0045f7844a84f2211c0e56a3a44109f4f5310662438000043490bc074dc305082470392163e1e170c4c43a00088401f2d2100034a34887c72000d2494820, 0x26874004d3e9fa5a4d000bc344d55244512d8c82e5717a7131aad622134001a0d8bc729214c6a5a0a144ae2f4e21130cad76d91c9a00462cc044200068363901c5c173a968e4001b, 0xd2d62459a8d4aa754aa930ae85bc26cdab2150a4ccc34682070000d5e1371a6b8207c9e15000021c170860021000685e0144d168c90a3de2901d1c5269459a62d5be2119a55e82a, 0x10ad49e59a8d4aa754aa9310a8b36a6db6548d4b40a0c55150002906abd1a412a00034019a936f08b511849e00178696a1d99cd0713526de128852b8e0001a00a85365e26800022f, 0x1f4922efb4c1c066001988442001786803120ecce685419ad4704f2cd46a553aa55498880b26d2a5e1c0005e1a00c483b339a0856a3827964a9784da54bc54000045e1a890766734, 0x42a2e1cf42b9580a3b8d154001a1c82c0a9d69c9076714b8ec001a872a93c0420c9130e12b000021a4d978da954e2c854332a02d3ad57d8ecb4972a8000e0892150001a552780e64, 0x2bb28226400068a8aa4f01c7d244c1d4a8000d150109d920f4e8972a00034a8310956a38000bc021d99cd2243810ad4aa4f2c884002f0d546a553aa4496a4fab555344c44156f016, 0x4350e7a179377842a2cac05921c408974e900e80000ad4c88b309a9ea72402066272000bc021a5a93110164d978da954e2c8ae1165150e4000d0056b784d978da95590fca888, 0xe886a3523758ac7339a13c8625472d8e49bbc21544573ce38e4000d1b0d77b390005e010d0766734108e0c81c12deaf221000bc3551a954ea8b527d54c89445a20da9b39038e864, 0x7680a1897222b5aa2636000d86b791ac002f0d086a3523926c60b6361ade230000bc340139086a3523710ef08545a88ae79649d25a28062310c4039000520d46a1c8274000bc3401, 0xb5db2da590e2396c6b791b0e4422b9450a51001ae46517a36c50466b14400f218bb71e696bc44a25100068364201aa804dd090c5d3036d96c8e9839000021b0d108e61f6d8c5ecdd, 0x76b6c626c000bc021b0d07443339a0c26a6eb85c55165b359ed169b55aed96d21164388e5b1acd89528c3090ed6d8c4a20017804341b0e8866734184d4dd70b8aa2cb66b3da2d36a, 0xb55aed96d210711cb635a54e523012a8d85742826b01176b2a1e3130061e8db7b918520b6c350e83cc1980017512e290752b2d46cc62b3aead03cb4dbed56bb65b6dc740006a1848, 0x9a9bae17154596cd67b45a6d56bb65b484590e2396c6b28980e61f6d8c5ecdd768a0050cac25d0a442bab5a626288005e010d868a2300ecce69352cbc8426eb85c55165b359ed169, 0xe2396c6bbc0190adb0b0c66215192e90e4128800342f0086c601d99cd26a59108711cb6359bae17154596cd67b45a6d56bb65b484510336c2c3176908002f0086c341d10cce6830, 0xd8c4a2420e8866734184d4dd70b8aa2cb66b3da2d36ab5db2da590e2396d31408c97460428261e11344a4c0000d90082d84396006959187c0497300005e010d0c03b339a4d4b221, 0x7a1cc62001786c3401289083a2199cd06135375c2e2a8b2d9acf68b4daad76cb6964388e5b0c4c10c411b10a402ba54f21f7ab2cd01f0006c3558c79a25b1008009546c000bc021a, 0x210c03b339a4d4b2210e2396c6b375c2e2a8b2d9acf68b4daad76cb69443e316d8a0e67c4a920ae85301c9950f2f85d96aa2300e461f00044fd2d39001ec6c2fca5947f30000030e, 0x17804361a0ecce68309a8703ec721164428e5b1acdd70b8aa2cb66b3da2d36ab5db2da316d8a4e6064a920aeae4291a460323aa930d7381feb103bb849a93162364500017804341b, 0xb3da2d36ab5db2da420fb1c503214a1480865700a185891bba620320851309510074001a638c91d7814844d12d34841dcde861b15c504a881304556b544e29000261f8f404c45200, 0xa89645200008685e73bc4d54551a910caec9140501804880a4001a51a74be28000756c1f10084006d35880008a588183e000d8685e010ecce6821182a26a5937072cb704759ae2b6, 0x5922cf876bc2c51e8499cd0601cb14d61363a8bc04b522195d943207905ac50148000e0f88104001a51a74b43200239103f180005e1a008843a20452c6f09042cce682937072a48e, 0x14096a40c0210e5b106b1f8a70f108005e1a009b8395247544b24200004342f148c4421d5922cf876bc2c51e84998c2681cb14d6c75112d488657651f4fd2d18000021a178843a29, 0x5a964c855140a4001a142a80a0d8d0a000040646450001780437339a1856adf0e0ba6b141404808dd8117c24000d0bc3a21148c46020452c6f07c4821667342158a6a4f5158ea28e, 0x231987d0e29355b044180005e1a0087453784508164219201d548f99cd108e66f13cb2182a3d48c000d07453784508164213d1ee4830000bc340110875208b99882688a58849441c, 0x230005e010d074537847cce68211c1903825bd5e4700017868021d14de114205923e6734420864807180e1e0642a072123218000341d14de11420590864807550c109128d0401717, 0x1f985149cbc074002f23130a40a5a8e87ee70e8000e010d0206c244b406f01c4782800071b820001a0d8744229bc2290820590c010aa038e2320f0545c8cca6a1d48a9803800ae58, 0xd8682eaa01861dd113305c001b0105ddb103285c0001101d9b821188a45200038a46ac71a089daf6328a40007774c4cc347bb1c4629002050131108003408008bc0e1d8937d823a, 0x17cce68300006802070405c8c8abc25848880f83a241d00004101a18bd1be792f25915780c000101a178048c1dbf10c91525dac6a333860807f349a87084294b025b8210b8c42e00, 0x23084301d33c4840761fb81386ebc1347e00008680e1b0b8911046108603a6789178b33550818603763a4870348e4c4263f000683617492bc063e5a0e000070d08c6aa47b8346e00, 0xbc2289e0000868ec9c2a13400012c989f248000047e460e91e1eca3b449be670e800020723084301d1fb7c8eca120a47e003f9f4fd2d238008c210c074ce3f651f4fd2d1f800021a, 0xe93c5296bc22840dc478c03009212226b0916bc0640f20b58a00f000040e0812220a2df0f8a4520000868f2616e1da241124270a20000868101d1f91a1eca3c9da24df30921384d, 0x47a28400a4404032096e02400080d0048c96bc22840ca2383c2e885a864225e6e284b2f01504066100003c8c2e0502800070b9187e1d278a52c0f890b42288078003408038fc8c17, 0x2ccd54230030dd8e921c0d238ec0982800010401c1e1704891101f101d9b882188f4caae658882000008200e0f0b82448880f880ecdc410c47c6657b30460a00068100f0b9192d78, 0x231666aa1840c2f0118da458c3911a9022000d1de14a30f0e524110001c021a0489014b53085d100f4e13432dc0800010010d01c36170489110790787cec206e065049c1882820f2, 0xd0040e3a2ca21442408000141abc03c000904210140003804101a0b83c12791222014b53084115780b271e81107024000700824480a5a9e420112419c20000081c3409120296a79, 0x6e0640aaa02465ca680c80234e634864007a3dc9030000483c34010384592733ca88b2df5a8d85af50b800140f03868022f23838208e123d544360e37e8b463751e9348088005e0f, 0xc70a03e00040bc1e1a0081c3b51a92243e4221a8910240f000120a0401c1e010d0bd62170cb24501f0823848a2211ba8b46a4d1e901d0003c02070d0282e733cc4944595a8d9ea18, 0x44ac43c124b010e29d4b90008000403c021a0507c3a894e2c43c12510712cb569221df1214058ac221100014091d8163422000201e010d024141d44a71621e0928838965ab4910c9]
private def c_2_1 : List Nat := [0x4f82cc72d0900002042f281305d090000a1a07a701c00020800a0004004340f03829621d44a703c1809259441c5ab4910223503a1e04923080a342b47c2c04000201e0a0d07c3a9c, 0x78040a0a0d01c08792f0652ca26fad46c1c7ab708e2d8705825248d12458c6490ac72cb4f9702400078140e0e05010021b0d179be193cad46cf523c382c2d6e2589412018e5c717, 0xd010100a0d8a0301d5500c1b175f4b4caa90c0001c090506c08080932422281c832332d0119a2ebe4689c3a000702414040d06c10126484451248d034ccaa4680a2ebe13860000e, 0x4606007110a84e5c1d131dd56309a96438f25c0f1985b2ec0c2600038bd192693bcc684c6eb54de444b87400040403c3412009948f215f1b952a28b1d830000483824c9088602400, 0x5100cdcbb91908881643085eadc1592dac13000282409070125a130c81992104f9942600048281e1a0900436aa09b2462790aa8a226e01c8426000d028360804838020496aa88e65, 0xd8280a0903848340e5504c2217648c4f2154b288dd705dc86277112908064e88b78420b7ab71a62c25abce83cc182c0009078683601040280a07092a8260d05b2462d3399e62a96, 0xb48da62101915eadc4392c58d7018001c0f00820160a0486c0a07090682217648c4f2144b288dcbb9090805382748dbb1069886620322bd5b8981592ce0d879b11b2110003c0208, 0x56b544e0100010140f070040e080586c34120880c192d069991a474b289ea59370d577217700a19106b14c040007868020805828121b028480e11648c4f2144b288dcbb909080538, 0x503404000180808660200006119680c00020582818030000812c901000020e0c808000b050100a0707004101a09044060c96834cc8d01090ec236e29130352c9b9dcde5dc861845, 0x20080203500040001070400600008481406008000602]
private def chunks_2 : List Nat := c_2_0 ++ c_2_1
private theorem chk_2 : checkSymLeaf 946323 441248 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 530 59 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 441248 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,5,4,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 1676960) = true := by decide
private def ptags_3 : List Nat := [0x564710005e27101400f48b1000f18b, 0x568710005a671000526710005e4710, 0x564810005e2810005ec710005ea710, 0x568810005a681000526810005e4810, 0x5e2910005a2910005ec810005ea810, 0x5a691000526910005e491000564910, 0x5eb210005ec910005ea91000568910, 0x5e461800564618005e2618005a2618, 0x5ea61800568618005a661800526618, 0x564818005e2818005a2818005ec618, 0x568818005a681800526818005e4818, 0x5e2918005a2918005ec818005ea818, 0x5a691800526918005e491800564918, 0x5ed118005ec918005ea91800568918, 0x564520005e2520005a2520005eb218, 0x568520005a652000526520005e4520, 0x564720005e2720005a2720005ea520, 0x5ea7200056872000526720005e4720, 0x5e492000564920005e2920005a2920, 0x5ed12000568920005a692000526920, 0x564628005e2628005a2628005eb220, 0x568628005a662800526628005e4628, 0x5e2828005a2828005ec628005ea628, 0x5a682800526828005e482800564828, 0x5ed128005ec828005ea82800568828, 0x564730005e2730005a2730005eb228, 0x568730005a673000526730005e4730, 0x5eb230005ed130005ec730005ea730, 0x5eb240005ed140005eb238005ed138, 0x910620108906201005eb248005ed148, 0x89462010b9062010b1062010a906201, 0xb9462010b1462010a94620109146201, 0xb4862010ac462010a44620109446201, 0xa188201091882010b5462010bd06201, 0xb4882010b9882010b1882010a988201, 0xb5482010bd082010b5082010bcc8201, 0xac4a2010a44a20109c4a2010944a201, 0xbd0a2010b50a2010bcca2010b48a201, 0xa44c20109c4c2010944c2010b54a201, 0xbd0c2010bccc2010b48c2010ac4c201, 0xace22010a4a220109ca22010b54c201, 0xb5083010bcc83010b4883010b524201, 0x99ca301091ca3010b5483010bd08301, 0xb48a3010b9ca3010b1ca3010a9ca301, 0xbd0a3010b50a3010bcca3010acca301, 0xa44e30109c4e3010944e3010b54a301, 0xbcce3010acce3010b48e3010ac4e301, 0x9ca23010b54e3010bd0e3010b50e301, 0x920c4010b5243010ace23010a4a2301, 0xba0c4010b20c4010aa0c40109a0c401, 0xb54c4010bd0c4010bccc4010b48c401, 0xbd104010b5104010bcd04010b490401, 0x924e50108a4e5010b5244010b550401, 0xb24e5010aa4e5010a24e50109a4e501, 0xb50e5010bcce5010b48e5010ba4e501, 0xa45250109c525010b54e5010bd0e501, 0xb4925010a49250109c925010ac52501, 0xb5525010bd125010bcd25010acd2501, 0xb5245010ace25010a4a250109ca2501, 0xaa506010a2506010925060108a50601, 0xac50601094506010ba506010b250601, 0xb5106010bcd06010acd060109c90601, 0xa45260109c52601094526010b550601, 0xbcd26010b49260109c926010ac52601, 0x9ca26010b5526010bd126010b512601, 0x92507010b5246010ace26010a4a2601, 0xb2507010aa507010a25070109a50701, 0xac507010a450701094507010ba50701, 0xbcd07010acd07010b49070109c90701, 0xb4927010b5507010bd107010b510701, 0xbd127010b5127010bcd27010acd2701, 0xace27010a4a270109ca27010b552701, 0x9c928010ac528010a4528010b524701, 0xb5128010bcd28010acd28010b492801, 0xa4a280109ca28010b5528010bd12801, 0xa4a290109ca29010b5248010ace2801, 0xc000000040b5249010ace2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xb40000009c0000009400000084, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x8a40000089c0000089400000774, 0x8c4000008bc000008b4000008ac, 0x904000008f4000008ec000008dc, 0x92c0000091c000009140000090c, 0xab4000009ac000009a400000994, 0xbb400000aec00000adc00000ac4, 0xce400000cd400000bcc00000bc4, 0xd0c00000cfc00000cf400000cec, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xf3400000f1c00000f0c00000efc, 0xf9c00000f8400000f6400000f4c, 0xfbc00000fac00000fa4]
private def c_3_0 : List Nat := [0xb159ac99c383f60c9d0a872619f0c88139a2d180180c110e88019e7922ce7a002c4b420039834e99f45c5c527236ae9f225d0000f6801de7c00d9869733c001d90db39d004ccef9c, 0xb359338fa824142da2cf8c9f40076e1ec566b26733b9e38e8746fa8241745a436e9506a4118c505316b85cb25873e940187ce05439318ee7c48c25f8d34a00c3bf53a15d2001db87, 0xc3d8acd64ce690ec16d3cc73e8b60304985019a99f837d108d06f7953341837001cc56f77b801db87b159ac99c3b0c9fb9f0f9c107a66417022af858274e001d90d5fa6003b70f62, 0x983df48c2418cc38824585c323b4b3f750504daa951a92d95d8e37002d56640d480069a82dba1c854d40006634413c42e224dea0019c1c87f3e9d0e69000c0608cdee00d2beb46ed, 0x9483821137d001db9ec3d8acd642e3e9f400769ce198740a69f4700fa2d060908c5df400c3a8d02fd8327433307e39c62566139842345eafc10fa003b70f62b359339a57d68c6f2f, 0x7d0030efd4ebeacc00c7855f40076d330f62ce59ac943a25168c37a4d2c6e00c38dd44a37d4be60171b801db87b159ac99c40a6944a3d3e773c717d3c8e069103f53b21cf8641206, 0x8e2f00d6800432504208346cc00341b2392138d9000a25185eba00c3cbe618f5128c2f5a0061f383769d52ad57ad56eba7c76d8ac968b4daadb88c562f198dc759add5e2a38528fa, 0x3989d000908c5dc200794a4d20e30c84d40889d9001877d575f8a3512686e9176e71a67cc462b178cc6e3ab4702a3852876791cc4f64568c446786192ecc34b41c4871745845c200, 0xc3e71a754abd59a600c38ddf4914d28dc3316f865289d2a0dc003770b7df6fc70159be00c3be946a24d0dd22edce34cf988c562f198dc756abafc70385fb064e9d8aceb32b64e364, 0x7699569072c3b400d31be1f39902a1f43e833ccd26b9125cde7d399ecf1da00698df0f9cc81e0633e41cd26b919bcf6733c70801a637c3e731147c4d19bf457000287446f8006f58, 0x698df0f9cc86472597c9e5b299576801a637c3e7320a251d76632f3b065c24b449e4623540b0f221d1331ddb9e1d109bc72909b00cf884839c200c3b84967918a0586381b874fa89, 0x7ee7c9850190e14cfb001ed161e7e801c387c81d82afbc8a0c623560bf00187ce34f3a37cf1c4cfa17d801a637c3e73118fcce3b30eda6635f146a2b7f158cc5be80147a5521f000, 0xbddf5db81c160f0985a7541c330a8e19f5230a8c506fc0003050837d002ff7e76801a637c3e71c2fa7e4c5f6f76fd168cf8a648ddb98cd66c182841b8400fa698df0f9cc8645f616, 0xd3320b8af38c88e6370e8d18ea72713800d88616e44007c381a6373394c3caf7e001c0e1698df0f9c6fd168cf8a6489f8a251a041d2d958a020837c0006f87ce34dbf45a33e298e0, 0xc8645c330698df387e3c92ca23c98b204e5c39abce3220c2192a1d1d31c96007e61dc0f87da8b219170cc1a79c188e663a6641715e71910609cae3d0ea4600c3e41f19169b81f99c, 0x703e1f7233c38660d3c3e70999d26001c187c83e322d31be7269359bce6793d70cc27d2325cbc999d91801f987c83e322e0698ddfac80889cb873579c4131797801f987703e1f6a2, 0x381f187c8645f84c6409da65c579c5f7233c4bc9673708df390273be4e92e89184587261b783a3a6392c00e07c61f21917e1319027699715e7139c8c6f1739485746c0ebe5f200, 0x3b05a3b0348a7812544a130001b3acca37013b476066c258003742a90506e00250c0287b0a0030e1b0d803203769b81c3307c645f6fc91931fac8139715e719112cec1b98a109c1b, 0x3f938017140ad80ad30006cea4ea11dd024a458580b18270003675864cc6014251ed901239de6f44c0eae908052700036756c228744b26461fe7202c7522a30ca514254260003675, 0x271d4e26eb8bc73955aa34dbeb6a29a68d07a3e8a08e00006ce371ce556a98076928617c3ddec14262d9fda6000d9d49c71b8e70955545b22a80ac03b5a7349adf26d7b39bc4a41d, 0x3dbe4cf72ba5ceeb22bb5dc9c00b158c4cba3481534f90006dc04e3ad08f88160489c267b1596cf69b5db2dc7034c1a30ba3b08a06f800508ee7c6fd168cb6a39a60905d1384001b, 0x759d82ce851278c66003c51f2000d8c15e7578b60c64b99cd26ae0251ec29077f9d82d1d81a89475d4f164d80f4a45a4c1025802bc7d7c0026c537000036752738218f8998c0284a, 0x75344b04065c04001b3a868232a7e000364e182be664a3d8526935703e5f61c48a68aaf9002513a597d80037330a4d26a4e182bdc154aad5aae4a3d9d4df5978d6eb8f82a995fe4b, 0x64405f1372e4e6f73bbe601da140006c9c3057be6033325320f6143ad52ab56abd66b75c7c195281a7e3a0c6f80006e664a640c0f6149a4d4eb629b58ea873aac3084fc4a274ca62, 0x85375ee5872ad4c0e5004ae582a9780036751b09207230006c28c16050902750b0701b3292a0dee731b0b64d2c153e4006429b6116423331d14127c000364e99cd26a300a1295ef9, 0xb2cbece0d3a5a516f4b59c2d96e980003614a11dcf8dfa2d1894c160138eb477c2bdf28b37bc4e62e91a0e5e74729da64ff0c9c11ec627b9400f1819c1cb077280182c096c2c546c, 0x2530580813e139cb302e1cd5ef9458d85a7441cb8209cd141a08701b0003614a11dc944e3e20580c172cc0b8af7ca2ce675951d86d3241bdc328f4e13f44c67f1c06c000dd0ac47c, 0x729c20c9dd1272870378040192c8b3be44087b9ae32f70006cea760ccca860060b028481863c4dee5384193ba235a7228f9780a8332898800192e083e4010482e89ca000d8528477, 0x85cbc194c003a1ae5b364be2c0c154b694000d9d429423b9f1bf45a33de8f444093894366414d5e6f91a0c3903661da87324793e90001d109b1440006c29423b9286cc8409f09c75, 0x27003387c6fd168c704d51ca667578d8001b3a93829423b9f1be81603049545a30d991317bd1ca66f57c8d0744a41c20eff64e88ed4a2c376986c1e42d540c15bd4280055bb0085b, 0x3a9c134673792de29e0903c0f1425800367b3acda6f396eb21c06f57bc4dad38eb7400fc089ce5b0b9d838110f6e80036a351670947b3e0d990fc089cc252d85838132c57990bc95, 0x73dc001b1be7095349a8c0f61c5128dbb5448d5496c87e044e72d85838132c57979ba000d850659c251ec2ca25193a69356ed51235525b21f81139cb6160e04cb15e5e7000036a2, 0x8288466000d8df384a0a1d5c0dd3e138399f458e440c27fbb8de257d4120aaa85886886c5c374001b6e8ddc0143aa89464e7b88134ff37938001b1be7094146422df811398a65b2c, 0x3b3b85075990d5fe3752670f8df415142f467f375c144a3bde0add002e0d86a903dc00d14803dc00096c26446b6e8003637ce12828756e9d83543991ed16301c88104c27f8ccdefe, 0x643617a0d2ba8daa068780036331b850f2393b1d43eff77375f494990d7384a3da6a0a0d2c32168fb7e0003637ce4d26a4a3d9d66c6f2907590d8721fcbc0a57be8001b199e4281f, 0x3da90ea2806caa16a33984a5a7f30038c6af699ca426c033bdab5d778003637ce12828333c8e4f61f521d4ed327fbb86add7d552aafc37b201b5d7f43dba000d8df384a3a9bc3a66, 0x1196169017dbbc001b6e8df384a0a0ccf2393d87d48753787590ef7705946fa074adea7357ca8b8624a3bc012b7a9ce187135c4640727a802592e39be8001b6e8df384a0a0ccf239, 0x3e37e8b466eb21ea9a2951db0666e8002c0d773d4001b1bbbcf8ddce12828333c8e4f61f521d46c6f0b4120b327708dee28415102ee0933740014199e43e391be72693577cda0a94, 0x78bfc647b0b0d89772ba5ceea53bb2beeed39112c001b1be7094143a8ccf2390f9edbaf17f859349e093206c4bb95d2e77529dd95f7769c8866000d8df384a0a0ccf2393d87ceaef, 0x10bdd0544a1aa217a9021b4b4578c36cd64b0006ce04b828dd3433ce128ea1c0b4c9fe796eabcb25a3f3a0464f549e4001b1b850603941b74000537460f2000d9c06f9c25050ea6f, 0x76df0f2000d8586f9c2512d164e0d138001b1be70944b45b2028757a83438160fc21bb253f0155e5431b902c000d8cc6f9c25050ea7025a6a09053c9ec60321cb74f8ff773084a0c, 0x2705866370a1d4f21f43aa1b63c4a3a0c8790006c2c37ce128968b641d5226474254c4129536c001b1be7094753b4c89e3554aa0001b0b0df384a25b20ea833f404ca917c173017b, 0xd8df384e0b20e69353cabc944b459d4e20a69dc90cf1b98766c330006cf2af270586f9c2512d16c819850ea1f542690e9e6d949b0e8050f12a1600251223c6d801e29e09278001b, 0x14000c4615a12c001b1be7094164e9bd90dd3d9d5061d4304a1866055cae8afb9dd4b977bb0cc004e0b3742c000d9386f9c2512d16c83a9e55e16418ce1873095e49886bd0742c00, 0x25374f675143c42ca10940d12769913da0a83f3fd90a407a74c2332eb91a8ea321a55e3300492101734a4d5e5319800361644b746e9dce128287537b2066a8780a1f42c25a51d052, 0x6c6f9c250a02c1a78045907581824dd1d1980036161be7094754ea91ba893d8a1e2a1818481ea8641f8672d25d52ab5633d5d5f5932d6d235caf0a00053912bc144b0006c6f9c, 0x6c28331c8c18432140586e75103b9fe6f4d4120a0c10bc105430a00036280b0df384a3a9ec381a5128e06f008045a0c837a6866af8b168aa08033a12aec8a482324007d76cc33, 0x3e28b3c6496a541c5e7d04c001b0a42c121c7904c24a251b1c30088046a4c6b0745426000d052a771ce8a00133a91dc34000a3c82c001be7028140006c941614051908b08869e014, 0x48d7aaf5cacd6c9400a9810d091438f46e000d052e3558fd50e43b6c8cc00083628064000d05216f20e02426d91804c012a0918dd095328c0001b0a42c12d90e3c892133d2945f42, 0x11c1e0a6609800341b0a676a67c21b64a0f2179e954415a98d8e662bc01361826002544a25000341b28194bc3d66b10946317ad54c1f25800361a39de2f23b319f2a8e8bd554cb56, 0xa069e4113a3e820325022ca19f4054d266251ab5d6042f95a57114fb14e63e892380e37001d1f42d1621464000d051e4f08584d16321990f3ad9a99f06f2125ba5564a2607c72be, 0xce8eee2d94c399466156ac4083324478d8cc551ae0c34293a098000a0686ef2089d1f4101928116502567477714c28cc25f2b2b53ec5020fa3c8e0392c00faa99f126272fcac9400, 0x51e413089d116fa080dc9632251302600a9a4dd66126000281a089d1f4101967477714c28cc2ad0243a24731900028f209844e8fa080c9408b25932a6937598496000d0502050, 0x281618c5120348ba0014289464a6b12c100648c4cbc0e7d138001a1d92c0014739280014810dc001409bc822741ba2df42d080c8944c19000281a0867477714c28cc21556c200832, 0x40cc002750ded4a000ddf142000d3b512000a06b3a870006b3e7e00174515448bacd0753b3e8ee5e3c80028d93b80034433b00034502f95a5ac5398f9a2d2289d4001aaa9a0001a, 0x96864e64e3c824e31754000291c3c8001006899380016458a0664eaa2512268329d8ee33000a0fc87c02254a81418e49c00458a14616098c8323727174f27e43e0112a5408e55a33, 0x17aac0153aa1a0669151a895077388582632048662e37251cc252d074280caa2c318787846125b132300c558bf159e0001b0d124920075b78c0aa0054ea8680b178cafa4a0401c13, 0x63b156a57420002900628002d533e0cd22a3512a2a8683b9c562af3c2521873094b50c84302d6ba37254c8b031782100014732d400af558e218739698056b258801b0ae55abc001b, 0xbc02c16000a00c16000182e1a03000cc2d533e55122a3511a15077389e128af421d1f40e30cac9473aec318ab52495d8e780054cf954340cd22a3512a0ee71578596284249e82418, 0x5483858f6650015f42408e46e786fb21a01f11a6a8e87652a47c4a6b194d8de69800354668000354564000b85e95be81ca800124f0522bd8535064db14307a558d102c20fa100171, 0x76019510969ad01c357d33c27193a11dc047000dc94566980092c7422be84a251ab8f016ae86068374ab09504a6515994000b1e15f4251a89504a408e5bec86834e0d4743b287ccf, 0x5a860f4ab1a50902c2590e5940024b1cf084572be848151a8994c51130872472b33cee4b53b2c7c47002bcac61032dd0ea7658f99e008ac84e5176f184c20057b1d5cc5113082cdc, 0xa3a68c2c5830d03ec23e800446b5b98400473c059945cbc1854647001e08eca32059506176184004724b1cf016322a15caf3ea5430c56ab88440661454c239188397d26161840049, 0x6d8018a6b30af8e2cf00052d07d0030902a251d1d6e9a0307e14b87a0b08e001982d44a33c0588e7d3b99150950c01d7c070005234be000cc16a2239258e7838828f4ab6fa0590d0, 0xb91d0ea7611f5b68a46370a49554328943e548b18c3c4cb78127d001d058fa1600016f44e845b8003c0cc16490b01c247a55b7d90d0408b914a251b3c2e343eb08e261a3c19341f, 0x5128cf016322a12a7d001e0660b248580e123d2adbec8682045c8a39a8946171a0dd844743a9cfa1f11a6952524aaa1944a1f11c00070b12466123d0b86878059cd56df6434144a3, 0x1982d44162481c247a46229564762889847d65211a6951f0d426904c8f00e00198580e123e925147a23b14442e5582d44a33c2a10ea7548f87c00652d07c3e002dd700654000660b, 0x59180fe954a8000e330595da6d8aeb3d2a000b0b06f32118c5e0900002c7c479b210e68c913c4141d3f9483a000a67918001f11e6d379cdee76a1c022508000d4d48e000d4d07c00, 0x3c6180b0b075bec86817118710551cfecf3085e0c3725240b0835682494003d1fd2a7f0006874950001c660b0b205842c485746ac5953c24c1f4f2546030000cc2c1205a058439, 0xc02c333c01c3a0b5128ce6123e9fcee2e250ad50b238981b05c004ae5a7425000660b0b1e00e1d40a894630251cc252f3f9d0572d180002c1d0592a5e74954b41d281a865064a, 0x40244aa5c00585343003a94408119800357e18001e2c72482c0016199e016a35101c3adf64340605c863c4fa171bca01c4a46028e27fa3ae0c20683480d807003159e6b3faf8147d, 0x5103c667f420b9be7e1b321b8d029d1cee67088002273bc28d444a073eaf2073e551237a34178ce77198000e0b37d8534704e8ccb8dc08984ee8c2aa442200059b81317308000e7e, 0x3184d80e0813812000a4a4d80051d743319308023f1e0311c003e238f800111981cde6705d1da0c86fa103c5b131f95c7f0517000111981ec371338d80014868cc0007089cef04a, 0x381b609052c2d042235d8440007529ccf60d02c48120003844663651a8813543419ce29a381a53b2103020c26c070409c0700044660751a88b89a9b1c0d29d1f204407e0491ce321, 0x8241442ac2b95816d63005c6c4e00550d0713e0e09c2436afc9c003e0e2a86838abe0c9d042fc72c35d1a60a215615c16601b1382e10361380014938d80007aa1a0ec7b0e2513afb, 0x20318986c8a9346ace8e83c927a30800d2205d138015434588f9631f4e2753c9e9c422382724d385c34881741100410ace95650442c39f4fe805c001f02238aa1a0e2af274857a69, 0x341c55e76089840d21029c8f6380b8d81d15302a9d2b53281800178d924307a0b8000e11aa1a0e2763e24d38613d871289d2c18400071c13a0856353a5d7215e994b005392d51ebf, 0x388240c16030000e303e58ac754341d8e2091f4e2753c9eabc0c924da90ae1c059ed1a26300fc9cc98295926eaa084574725f891983c6b864d8d6081aa2606004fe80110001cf954, 0x44134a4466aa5cbe17005e022673451ea8d042321be110001ef179b101af56504da6d610b75bce0694ebd0380c3f44a5770270ad80110006ed8100006ece0900588607caa58cd076, 0x533006830000503553aa3a5d6a3aa99438d94590c48000a0714771bc00c0600038442c4abc211bec86851d0e8b0e0340aa441cb225089083c1c7f410b8562c53b0062f00f88c6f07, 0x682850cfe7476d918344e62e969e81e0f000685098498ec70000d050483209bc916a0cf9433a3bb8b6530e64b28c2a5d18344e62e969e81e2400068a0512434a20ad2789c7332, 0x5687c727331bd178b30080400148027c300f00068283209bc8068b5009050a30a8e0ac5d3ac013efa079f2a955ab10eaed92f352bc04568bac506b188c4e8501800361aacd72b62e, 0x170340b5e9644a1065af8382460b013188b12a2e90cf01884c001aab03c001a0d852a754aa9f026030cc0864f20e05517322810c5ed98e1e8100f3546830922b38cbc3d32bb94ccd, 0x98000f78bc8442c4a09d880d7ab2826d36b085bade15459f90e17b80a42200602d9827297c40e8170001c1a05895c174c01585400070885895780b9f2a801579a14894079daaefd, 0x6c340380d24d1d488396039052f16301c03953af004c4770c5e10b119111121230080033161243ef0188d610373c8088cc547060040003de2f37a3e12d161c06b7106f30fb018330, 0xbd594f86404da6d610b71c0aa9d7a368c4046f0080002089dc67783794c167c31abc1c0003844ee33bc04c0484aa004d09407996af5e170080007088ccee13255e0f8df25991908b, 0x6b401f0001d0ee10cc481a293f0640007911242c0e39a1e934b08856a21989034527e0d8000e05229f99a290c800374f0a800374d08800281ad08380007bc5e422333b8081d62, 0x591e8442800160b2b41280040398241506c210a0810bf128d016361589000079b0f8d20539394fc395fb084a34058d8561f0001e44499b0f8e60b0c87e2469029c9ca7e128e57e19, 0x34d87cdf64342441b0c87c28ba6039468701b41856220585000070348a6c3e6fb21a01b0c87e42243f07148834ee90db048288c4ade3205028000a06850140016c750c6395dcc18, 0x55948f553aa004d0a44a03c3157628b8af5e5a9941c000386405423e37c1cc843b428e0e00008326f059cc6667b89a28f546816d90af6f8640002b08506677461ccf80b579683200, 0xb0fac73639d500c01341dd289d07194c4ea68960824065850001a210380007010642c7305c30920eb0850ee8c3e0055eab52250f41832b15d257010000e020c858e70c2482c1caf, 0xa5834e61105856a203d20e6087e358163c03000080e1338852c2835c80c08088f80c0002039c6c27cb15942e09b4dac216eb7dc01a293f03401610a1f02c774604c26000380ac362, 0x80e030254ea8013403d2871ab9dc5c65af004000201858088733039160b4504808000100c2d71a3e01a0896437d4a843f2303a0a559fc08000101c2d610a1f1bec86804ce349, 0x3f0305a2096309822a048000604b10280003b08100001011bc1603299dccf71a3b4190df0f210fc26051fc06000101c026f05d4cf9543403cce0eab8ccee8a1704abcfd2a8f59203, 0x28140001018126c3e70814fc201cc120a83612e442825c0200a000081c08039b0f9c21c02a91071f8f11f489c821a80a0005010060700cd87c334612aca09b4dac216e38275b8f4, 0x34044000502550220005804105a0800010050080c08fb07800180b05800180a39830000a060244e0d00018660c000241563050000a043e02400063b8200005018100c06000081271, 0x602414702ac19d4e935959789c113e560d19f144020005034f60a0003c0e1c05000120a08cf4120004828233c04800120302ce812000480c0b3804800123e048002202070380011, 0x81c04105980400060202042020001c0208010240a032e004000101c14100003010162203800040d032f00c0002008166b0100002038201000080081404060680c080b0383c200e, 0x0]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 480904 1676960 autsM_0 autsA_1 autsB_3 specs_3 [] 9 9 511 63 411 49 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1676960 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_1 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 509360) = true := by decide
private def ptags_4 : List Nat := [0x5e47100056471000524710005e2710, 0x5aa710005e67100056671000526710, 0x5e48100056481000524810005e2810, 0x5aa810005e68100056681000526810, 0x5e49100056491000524910005e2910, 0x5aa910005e69100056691000526910, 0x5e2618005a2618005e9310005e9210, 0x526618005e46180056461800524618, 0x5a2818005aa618005e661800566618, 0x5e48180056481800524818005e2818, 0x5a2918005e8818005e681800566818, 0x5e49180056491800524918005e2918, 0x5e9218005aa918005e691800526918, 0x524520005e2520005a2520005e9318, 0x56652000526520005e452000564520, 0x5e2720005a2720005aa520005e6520, 0x56672000526720005e472000564720, 0x5e2920005a2920005aa720005e6720, 0x526920005e49200056492000524920, 0x5e9320005e9220005aa920005e6920, 0x56462800524628005e2628005a2628, 0x5e66280056662800526628005e4628, 0x5e2828005a2828005aa628005e8628, 0x526828005e48280056482800524828, 0x5e9228005aa828005e682800566828, 0x564730005e2730005a2730005e9328, 0x5e67300056673000526730005e4730, 0x5e9330005e9230005aa730005e8730, 0x5e9340005e9240005e9338005e9238, 0x910620108906201005e9348005e9248, 0x89462010b9062010a10620109906201, 0xa9462010a1462010994620109146201, 0xa44620109c46201094462010b946201, 0x9188201089882010b4862010ac46201, 0xb9882010a9882010a18820109988201, 0x9c4a2010944a2010bd882010bd48201, 0xbd4a2010b50a2010b4ca2010a44a201, 0xb48c2010a44c20109c4c2010944c201, 0xad2220109ca22010bd4c2010b4cc201, 0xbd483010b48830109c8830109448301, 0xa1ca301099ca301091ca3010bd88301, 0xbd8a3010bd4a3010b9ca3010a9ca301, 0xb48e30109c8e3010a44e3010944e301, 0xbd4e3010b50e3010ad0e3010b4ce301, 0x920c4010b4e43010ad2230109ca2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbd8c4010ad0c40109c8c4010ba0c401, 0xbd904010bd504010ad104010b490401, 0x9a4e5010924e50108a4e5010b4e4401, 0x9c8e5010ba4e5010aa4e5010a24e501, 0x94525010bd8e5010b4ce5010b48e501, 0xbd525010ad125010b4d25010a452501, 0xb4e45010ad2250109ca25010bd92501, 0xaa506010a25060109a5060109250601, 0x9c50601094506010ba506010b250601, 0xbd906010ad1060109c906010a450601, 0xb4d260109c926010a45260109452601, 0x9ca26010bd926010bd526010ad12601, 0x9a50701092507010b4e46010ad22601, 0xba507010b2507010aa507010a250701, 0xb49070109c9070109c5070109450701, 0xbd907010bd507010ad107010b4d0701, 0x9c927010ac527010a45270109c52701, 0xb4e47010ad2270109ca27010b512701, 0xad1280109c928010a45280109452801, 0x9ca29010b4e48010ad2280109ca2801, 0xc000000040b4e49010ad22901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xa40000009c0000009400000084, 0x114000000c4000000bc000000b4, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x1cc000001c4000001b4000001ac, 0x204000001f4000001dc000001d4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x7740000067c00000674000005e4, 0x7cc000007ac0000079400000784, 0x82c0000080c000007f4000007e4, 0x8a40000089c0000089400000834, 0x9ac000009a400000994000008b4, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xbc400000bb400000abc00000ab4, 0xce400000cdc00000cd400000bcc, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xe5c00000e5400000e4c00000e3c, 0xe7c00000e7400000e6c00000e64, 0xef400000e9400000e8c00000e84, 0xf1400000f0c00000f0400000efc, 0xf4c00000f3c00000f3400000f1c, 0xf8400000f7c00000f6400000f54, 0xfc400000fb400000fa400000f9c, 0xfd4]
private def c_4_0 : List Nat := [0xd26f0c00bf0530a00971f2173a9da8881845c830f09b0d01d23001c0fd14bc299992b84004b8f93a9de0ccf84004bb049574064e097c18025c6f74a5ca8d32eb5d6c383c5f82582, 0x3da304584004ba5e7c85cea77319928b0986c38b6e133b8e0f1183004b8f825c42e70a2d3c26c961784620012e3e095b41cc1255d0193825f100063bc0bf87004b94c5f323c12385, 0x9f1d4ed089e8025d2f3e42e753b98cca66cd7114e7c00971f2753bb85c65f0b98cca673d9f4fe8141a150e897ea29d59ae229cf4012e3e42e753b20288f68c0e609d06cc22af0400, 0x9d9e136380385d14ec2983d2ab933d0400190d26e8000974bcf90b9d4ee6332b85f66771b95eeeb7abbde67e00971f216a2c1e0b0f3d16920f73e004ba5e7c85cea7731994ce7a95, 0xa024684675c8313607800fcccbca0802809729a55d00c3836a8400971f2173a9dd048048531919a753b4228200971f2753b3dd0122645350418b933a5ca67074504012ea0244f93a, 0x4f2270942005de149f275e4010a840b2ee00299c1d145001e12a3829ada8800971f2753b85a8a7d3fa08b70e40462e6800c489e13638039e95635a18025c7c85cea76a2a0e1c807b, 0x9fd045b872050c39468844a8f1412c5684d32f2fc73188d46cde5474cf8012e3e4ea7746a3c2e190d8844a2915c3900ba64a15128ae94bb5d6c121c462351b2a341280b5fde49816, 0x363c284000a1d4967b16c24264a46a340054a0d040040258e98f43004b92340699f2173a9d9e168122a33682402431caae64d04e84003da30386f74d04012e3e42e190d9d4ed453e, 0x3de4012e3e4ea76e87519836aca2001452e3e4ea770b9f3ae874232205181c6da55d02546e11e0ab36234013e75cb8f90b9d4ed44d348d0285433da303946a3896829574611568d, 0x63b40269b0b4f41a56003cdac6c9e8025c7c16a3576009ecfd1a001c951766a0028a5c7c9d4ee173e75d0e843832236808a3d510e056105e572a363a98d47515bb4ac002b081467e, 0x169a800a2974e8f93b9f3ae84642b1e168533505176812b00216c7201aa809c4b84cced073150d400a0a51a013350014542324f9d72e3e42e753b1c50cac53452d8d5404a20518bb, 0x8f1dd631f190d640b24238953260035d7a4846611ac0d3a18052894b3117e67223ddc4007148a4724934a17a0016dc2e372562b0010bb8dd17a244fab07eac002f5e83f5e802395f, 0x51498a6b425a30e145943a9526628cf997260019e8b3e003acea6a2b28a4c3825a2919288ec78eea958cf63e321ac8164e29300105299e802170c868721d28001e252eb3a959591d, 0x514763c7754ac67a828f8c86b2059211c84b242d212bd099bd289a2a39000eb5123308d6150a57f425a1bdae0d44a58cef722401883f330f13ee4678cdc8001c9299f42003ad0256, 0x71c28de476fb053e54220cd8c8e002fe0c813523250771ca51c9087e38e146f23ad9808e1c16c30a4631c810cb0c000ea4a82390008135159d6e4564a0968c560024ceb3aa04d456, 0x22310da002b288a8215d3a1d43c2888d9c9f27138000b2f2511c0056204d45651232507754ac504321ae1164846b02854295f8611c756bbb4de6d5d3a1d4f73311200180028a10fc, 0x5623a081383061026a2b0c86a4e402ca170c868b6510e87d813511b0952291b8ac6a304e003b5ae7840a8a08134a13916be2a084a0ba270009c9a381b5ac2a27000de6d382e9ee3c, 0x169dc8a000c204864519420902d4e90c00b358a7aee4d22800f0ac409a9447521828ba9c3f84c6b09588b486003aa8958784706102ed8313956b14f11486257baf88843001e0eaa2, 0xa00dc287f7597d72522aa5dd02027000aca20c10e3877588df088c29155d0180042e190d1bc39185221800ac8135060864b22dc2103259ac6170c86ca2e30e1209436e00c000d448, 0x385c1eec40001d6143f89412a64d81c1ef33f801e3133f802170c86c3a1f11abdc6b513b8572bd5d36800aca22742e190d1bc3a1e5288ae4be5c78c4c9c005119030568e1dd6282, 0x369fc915f475c2c372baddaf17abddf70a784d92c2f084f002bf6047002170c86c3a1f11369fd73285319e94fea001cd8724e22536ff0a111d6bf059fc007f40030fe00128254c9b, 0x1a938ceb9063ac26d073151683950085d45111aa09c00a025c40e84b1bc0eb90603de64e000609c9e8e1dd52b1415002884758d418a6202e4ce9737881d01800138305685c321b0e, 0x5d000a223542b000abafda15600b359d560036ca04ada5480030c72b28a387754ac5044027207088c1a99d08e84b1bdd2544a340261675bf0160a39019ec9e0031e3877205013884, 0x3310178ba001593c6d0c2a502da04d01390b864361ca2aa031d61368398a8b41cdbedd6a55d95754baad36ad4ea9d3ea550a8ae800a985c321b0e36b1c81645058ec48e562f1ce47, 0x51148ab3c43ba06e704bd00878458a1c00182b31d3d0b86434db0e54a057467a53fa975503d36ac9ba75529f53a854aa29e00158309e54a06170c86c38dac76d025749b03c01fc3f, 0x19ed60042b00144560c278c8876d17cb8ebabc14da623a1dd6282830dc54294628164850784dccba44b3872545a06000cf630c488c46700040d75b0c492c45a1aca8c65d0013c56, 0x87170a4b951000311c3b9f162821b9593d84a02104097292e4b80c43c153c004f2e4a4e8349bde09774d00d07b7b8c852d64f000b88782b70185246278007414c190e008e2c90a35, 0x63ae8006432b48ca00514b8b28c0ca44c8656916400a2972e8b340011ef083574290aa6569164012e48a5cb2590028a5d2f85cc263320e4ce687b9b0666e919c991740085c321a6d, 0x62a55c212670013c593c1f4c83a514b9a691a01ef088ca0871d0590027a16182c8de5d2f98100ca91012918a1218c22ef0a2411d3eba27b499cf02c800c5036b1cc40b6670007442, 0xa32cc36247027800184f42cb2b3670de5c6548b71c8026285425772c800309e2cacd9c783e8e9c80097240f23d6e00216a2974bcca9198500f68c0e51a8e25123007ef8779c4d22c, 0x22c2174002c860041909206fcce702c46aaa72470eee0001018e483b421c800548b4ed08700025d3a3e4fe770b241018ece0016430783e90974a65d92cd44541526106d945206425, 0x673808aa963c70eeb1200d554ce001653d7e672e83002768283281afc21f501702a58e7720380009e5d06004ed0516432811913566b13c8901b0770000b218701e0fa425d2989676, 0x22c242618013e9da0a25ad0d5298ec78ee7c58a163e40194817a6f4d1a042d63a0a5eee0002797418013b414590ca058e425a1a5b42b3a4144b1c3baa8802b001653c1940860057e, 0x7fa70064b0042d3a4b00278b2185d00832c576a0414ce1592cd4455a5c212fa09b82177120095c907122cd3e351fabc560006981207e940d53468573dc52e4003393cba2c865022b, 0x1654cc7350ad384b16d6eb4255cca1767d6627496002ca998e6a58a106a4b001653c2b25b1d4caf15800d4454e27610761913612790b2bc007509c253a0015a7830712112c814a, 0x11158052052359542a14bdd7e414f2e8250a7191cd09f6c0cc4400a03b5c40a37ad17400841d5dabd051bd689e000acb2a6639a897404642c5b280e4bd76c2989f673329c4d66c9d, 0x461a6501c97d19d130a3e10d87012acd46e91215d80941f80ddec6528cc66000c088e22b58a086a0455233086933ba054001596430c7531a89740462763b1e3b9f1633d4147c6a32, 0x59a85d84718bf46a002c8a90222a50046600154725c6a548a800221596454333ea6c6a8c5c8681e0712a71d9050b05ce6d0831785400198a84418348712a35000aa1622159643004, 0x4142e190d4d81e809c3e9e0570e33ae41eec0b399a0392a28158bc750fc6c57650e000222c8a90218020cd36074142e807d3c1c4572f48cc471323d22af33e29ba1d4b99986ccc0f, 0x2f41c48104312c00220c1645481020cd050b1acc25e6d3c1c5fe414d81e809c1585d00ec5f838700011060b22a40810668285c321a2b1a9b61c3833a017235000883059152040833, 0xc1645622388a902043c0ce80824da72170c03c346b307fcbc830e500e096bf5b83d5868763a82c216828cae18000e044182c8a9020419a0a1635984bcda9b03d01387d073b02cd0, 0x47c3836b86c9187e2c7d8ac00ee6c118dcb81500142a81f08800a01088400181089e0e2431aa042000c206809c4dbb02cee5b8792a225416930ea040855a210009036f54c0204400, 0x46010320c75a720a13079d1a09083184660063c2c5757ac1b5375997a3e6067465000e0f4e3b20a1639b420c5e158018f0b864344a8104d01369c0383dd81668084442483bd4545e, 0x1118d40b777078d65a750640018758950209079d036d8820b8f4495a0794022123d0541b0042e190d30a40fd0e14a8044240dbd170d9230fc58fb0d80056c785d5eb06daccbe6067, 0x102d1d4516a19284290055dba961009000183da3036282936c44000c065452e32a46807b4606c50250e36c32003da303e1b000618e2b1989502040c82418eb4e04da01b79c1c48a8, 0x7328cae3c5a8ac007133ae518730d3b5083116000311c3e1de3b1e8fc8242c31712a122a5e39c8e2b00144ccc915000311c3e08a80841a414c40f3a1f93706120a4aca0758b9ae1d, 0x6b9485cc319818d0ec7305844000c470f8778ec7a3f2090d0108344e2c14a0776058584c7328d6a5719800311ca021068a04da70f8778ec7a3f204aa20a5211590560a503bb02c2c, 0xc0898e198e1cc51064089e800c53ac90aa04d9781e07763c82c2c4aa5c3a33003b23867730ad46c8160b000571e2d456000c066387c1150138841497c18734dc181e27158752e8a, 0x72a8cae1200484ce2400060331c3e1de3b1e8fc8044c719c14e82443a0c1e8c0db6e426711000310663c70f8778ec7a3f2059214680e40a9d069b30890ad212719da82a1b2f04800, 0x1250108344e03c0f077616c2cd1543988e235e08c00188e50108970ea55d00c02081060f03bcc40000c066387c111718e778ec7a3f2040a3036281a355082f680912ae8091b0e184, 0x734103cac18ba946570900030220cc70f85c6384840778ec7a3f2090c8a472492c9c482341a6c092a7593a562f96399681e1180030220cc70f85c6384840778ec7a3f2090c8a4724, 0xc066387c3bc763d1f90088b8c7092c868811009242a053a14189b0781dd816730b072544408c00180cc70f8222e31cef1d8f47e4012a0271083410090467313831360f03bb02cd0, 0x2e31c24b21a204412191092472411a0d3656270a978e723848001811888331c3e1718e12590d102203bc763d1f9048645239209140a74283c0f077616c2cd17311c56bc651984600, 0xa01c12e0800049e0b933d2a809b4e011fc72363fd12445f82dd61304264205228b403208002252493308edbc8a37864014aa59f298100002020f40400030198e4763c773e47e4022, 0x4725d280d00024f00452802080002034127801d729c0c890ce107f148086938a21fe415f839d8f20b34044218ec78ef1f9002000181a2a508220025cde707406400125c8227896, 0x381b228a374c54b0578b45d28d08c84e36d561828160338bd810000c04972083d868681b78089531d8f1dd651f900912ae8c21c0d88351ba4b0574a3405e166abf01427019c5ec21, 0x85188e847692d874506082c006562a902a316e048001832a918a2e6997ce68f6930c7a625a960ae9a0580dec0b0006024b978020f61b0d084f81085c303959868652ae88844ab184, 0xd19522d3311d120d20a8e9aeb43795134e60b05400ec62188340004040f90b2031cca9169bc00a9b480087a892c15d34e609bad865f090003065489f216a4628b816d50e84a0708, 0x20f810859018ef032b4d220b0917d1ed2010f4c4c35a960ae9a7304c040004040f90b2031de00b09068ca9169855e60247a6c74b42a95134e60b0480008081f2164063bc01612, 0x34070d2120000a809c6d03dd8e60b07000feaa01d3615001c4e4fe098001040015023b1e8fc8242200cb682400859dc16000c020040b63a0468a93b9015471393f80400218dcee0b, 0x20051c96cba9557548dc028100800020978004000801500161208244806563808000b040dc24c70900004082052eaa1286534db5686d3a1d4fa8546a55309bfc2a042126d1007, 0x1ba8813404e210680b5c970520c1326e0c1713ac034060480004520c82c0008008606ea23da3036301a149d0d559610b0701409d46e97b9ac12000102c100000cb6be6a08920f602, 0x87d8e23648a5962aab8b5a6d64fb65b6de055195d6a0d30af9ee410a8003005768356a6b7bab84e05001349108090003001010d06140421b6502d12c21721757a6c2200040080218, 0x2284a10323b1e612164e25134158ec79651f0f481aae11401642a39115e46b59203604150000404080c0254c11182302445840c8f2768485934944e5251c34861b6c34886896c546, 0x53056511d8f47e40300fb5450345909dee84089142570843846476909e613220b48d2924b9c0aea0a06dd910b5bc5eaf97dbfe03024145814aea30280002020406012a6088d0608c, 0x301400016a8291041618e4ba94033f0ec166781800016bb7cec0301800066b0180146577e25006414400c00180102012a60aca23b1e8fc803ee875484cc51658340001040083009, 0x3040807ba019c3209000081001028194c6548d00f64804814000166a34eacc048000418009f060bb16b300c00010600209530c068110a87e50d5422c850277b8157e0dc21c00683, 0x408dc22000c031d6c31417d020f000080a0d4d81018eb060000a010385c1eec068001002028042006201ec12b906a6c0e1707bb00c0004014204004ae40c7b02031d60d000200a02, 0x3828dae583b00df8f63880c0018008200a34229011c135558424000c0040a080304468eb6a9c43645202395561078003001028200c0c079c4223414354364520239556106000107b, 0x10140203a027018065c82c322433c8026ff8f828fe0434a6d10070b905d8bf0700c00028ec7814000c0200401028300c111a03c248c0dca23b1e422ca3e27902fc48957402b086c, 0x76b14c0060000c02750580008010182004053e028231fa0052409b068197219120280003010040a080a26c2e0724101f2060000c02181801000080280406482042026767d00c0008, 0x406024d80400030203406000181572030001812030001006010a0040005021ec0800038200a40028000c100380008030100414050584428064da880e173fbb18871]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 480904 509360 autsM_0 autsA_1 autsB_4 specs_4 [] 9 9 511 63 279 57 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 509360 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_1 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 765856) = true := by decide
private def ptags_5 : List Nat := [0x5647101001738b1000f38b1c00f18b, 0x56671000526710005e4710005a4710, 0x5e2810005ea71000568710005e6710, 0x526810005e4810005a481000564810, 0x5a881000568810005e681000566810, 0x5a491000564910005e2910005ea810, 0x5e69100056691000526910005e4910, 0x569310005eb210005ea91000568910, 0x564618005e2618005a2618005eb310, 0x5e66180056661800526618005e4618, 0x5e2818005a2818005ea61800568618, 0x526818005e4818005a481800564818, 0x5ea818005a8818005e681800566818, 0x5a491800564918005e2918005a2918, 0x5e69180056691800526918005e4918, 0x5eb218005ea918005a891800568918, 0x5e2520005a2520005eb31800569318, 0x526520005e4520005a452000564520, 0x5a272000568520005e652000566520, 0x526720005e4720005a4720005e2720, 0x5a2920005ea72000568720005e6720, 0x526920005e4920005a4920005e2920, 0x5eb22000568920005e692000566920, 0x5e2628005a2628005eb32000569320, 0x56662800526628005e462800564628, 0x5e2828005a282800568628005e6628, 0x526828005e4828005a482800564828, 0x5a882800568828005e682800566828, 0x5eb32800569328005eb228005ea828, 0x5a473000564730005e2730005a2730, 0x5e67300056673000526730005e4730, 0x569330005eb230005ea73000568730, 0x5eb33800569338005eb238005eb330, 0x5eb248005eb34000569340005eb240, 0x910620108906201005eb34800569348, 0xb9062010a9062010a10620109906201, 0xa9462010a1462010994620108946201, 0x9c46201094462010b9462010b146201, 0xbd0620109c862010ac462010a446201, 0xb9882010a9882010998820109188201, 0x9c4a2010944a2010bd082010b4c8201, 0xbd0a2010b4ca2010ac4a2010a44a201, 0x9c4c2010944c2010bd8a2010b54a201, 0xbd0c2010b4cc2010ac4c2010a44c201, 0x9c883010a4a220109ca22010b54c201, 0xbd883010b5483010bd083010a488301, 0xa9ca3010a1ca301099ca301091ca301, 0xb4ca3010a48a30109c8a3010b9ca301, 0xac4e3010944e3010bd8a3010bd0a301, 0x9ca23010bd0e3010a48e30109c8e301, 0xa20c40109a0c4010920c4010a4a2301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xa49040109c904010bd8c4010bd0c401, 0xbd904010b5504010bd104010b4d0401, 0xa24e50109a4e5010924e50108a4e501, 0xbd0e50109c8e5010ba4e5010aa4e501, 0x9c925010ac525010bd8e5010b54e501, 0xbd925010b5525010bd125010a492501, 0x925060108a506010a4a250109ca2501, 0xba506010aa506010a25060109a50601, 0xa49060109c906010ac5060109c50601, 0x9c52601094526010b5506010bd10601, 0xa49260109c926010ac526010a452601, 0x9ca26010bd926010b5526010bd12601, 0xa25070109a50701092507010a4a2601, 0xac50701094507010ba507010aa50701, 0xbd107010b4d07010a49070109c90701, 0x9c927010ac5270109c527010b550701, 0x9ca27010bd927010bd127010a492701, 0x9c928010ac52801094528010a4a2701, 0xb5528010bd128010b4d28010a492801, 0x9ca29010a4a280109ca28010bd92801, 0x240000000c000000040a4a2901, 0x64000000540000003c00000034, 0xbc000000a4000000840000006c, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x7ac000007940000078400000774, 0x8a40000089c00000894000007bc, 0x9b4000009a400000994000008b4, 0x9fc000009f4000009e4000009cc, 0xa5400000a4400000a2c00000a1c, 0xaec00000adc00000ac400000ab4, 0xbd400000bcc00000bc400000bb4, 0xcd400000c1400000c0400000bec, 0xd0c00000cfc00000ce400000cdc, 0xdf400000dec00000de400000dd4, 0xe4c00000e3c00000e2400000e0c, 0xefc00000ef400000e6400000e5c]
private def c_5_0 : List Nat := [0xc1800722577b35145bc13f307846e614f4fc000a0cabac2800422054610006325ae97808c180072257de08012299604012298e00012f985fc004021322fc0091156fa00914f91722, 0xc20844011361cf069951335dec82096d79042961800905009706001b5f9357d4c3204220128e544b3760bc1afc40e0915836d61a38d82a3f001222a150000e171a92b86000340905, 0x4b36e060e050816498020a06514c16199276184301c0081b6d412e4b2cd44a8021b09114880e590b9140cb0c9e3b04618ef3e9fde8d08e038d4aa0700238d82b470012e56400feae, 0x9ccd9e800a6ab1580006ac9662068002fad676c01f66099a20ec0e86415165008a781c006dc0cda8b00415ba6d368012c369722caaa00721106084c0a1db8219326183007001412e, 0x2a35400ef829ede800be8dafc9a07280421f590380036bf269237fc0606fafc140f1db821925d921f9e8c1ac0e3fbd1decd4416cbb044f149784bc2394c40e00340231f564ee6734, 0x17001237fc0606fa0e482c9669710a685a2e57254fe2d0053556950018266765e8b8017d480719e1281bb412075eb1cd11e358b5e8881eb9208dc31b4490d5171c028951680234d5, 0xc06045a1f0ca685ccf07a5dd9024c01882bd4cb258eb66a8923d1f4fa1cdc5d291e028a15390c28009110c860086bd8f0780048956d5001a088cf5580038128c25c002e57204ff00, 0x10870250304af620a6519c92e00beb3c280e4807c320f8125c0cbd8829948744b8005aa192bd9ab5b9456aaefcac4400122acbf0012693bd80122922840122918b4017d07241237f, 0x8e070287604c9ac3146dc0e81623c819041293a75666db204110d67da053e5b7718dca4527361702b27000864e709380122b1c9c0122a0c9800ae409fe011c00052fa0e4833d2eb2, 0x305c2aebd9cd600d6e7e582d95a9dd72bd5d07002455f9d802456f9c800ec23302f64e008e5014d265c1d97ae10025efa0e48086384e5e98170a627000e47474ae00097be8392021, 0x4bb8540fc4d3dc48c8649052e004abdc32f7000843eb27e002444d708026f354b8001c14b9139f4813fc009c003b4cee781bfe009c004422a4014005f41c900a25c9cb20fc71c327, 0x4d6049d349b4e22f3a684f22d3d1ca5c00b2598809c00075c89c977bb859ea00e070001c590640c0f81070001c0484a061c004cee781bfe01ee002703aaa14a93adf5549c5ff0181, 0x82ce6073a194e4010c7a9f674001e40e40301cb267200911126e000e03828cf504d5f8d55e8b1357e9a8022e8742c7a6a00070512efa409fe0097000701c14b93dcc1275edfefd80, 0x811b05f0c1f00196ed2d2dc000e75d56a5540e25e6b375edf9344e7e051f480583e440981e480ae3964ce5a0137ab5064d381978a10a0299c871a5b8f87c00712a80a05000f028f4, 0x2800be6721b388600bd46a3400592cef1209086a3400915ddf20094ca9f000915d5d6000e25e6b375e83aaa14a93adf554bf269f84e1f2dd58f810610223c58415907d0401072ba, 0x381500a550016f037a19c005a1e2d0780076328ae3e0003ae43e7b8712f359baf429389b4d30380bf8b6e8a175bdaecf87cde634571ca3256199610dc4aa029d430b97f39e5a61, 0x9119cce00a050e846700080220859c240844004fa7f56b89109a556f0f8003e2baf4728c0c8f1df053381154b936185b6104184001026f221bb0a7031860c53624810104a2c05210, 0x8b6e1cb033cdd500255278040028121b6aa0034e125a76940f4d45804d28008fce28971b943dc2679b4de6896c0e02fe2cba3d618ebbb3e6f31a1c95da83c459e8a0ed4f0451600, 0x699490f0c1e0007c0206ac9662001002fa3e222c8090284c50ae8743385953a013e80400a25c5164459012050a2ba0e28679ba5804391e0080144b8c8072574635008b985251060a, 0x2204d64048145472679b31a6f3470607017f11ac0c6264900800b71f00a0628409693e8d2200800021e21a07092d34cb8574fbb0ee02000f11e9f1a100853a62a08780029978b8d4, 0x8524c2a3a5008010080a0020009151c0a0007052f61c4bcd66ebd02c5ef97e4d3422d1f0100800575e8e518190804d0ca8699bcbcdd0100800868f5f670b71f00908833dbe93f44, 0x50240fc2877a611a864383646d685490900a92a941a004102e284d3b280720083378dc1c00185d2ea3985001409319e88e37d518200530d25474a070001c140138db267a2519f405, 0x680082305e02008db8506cfaef06800384a698280096503a572da0e12996803dac1fa0b100291ac70080401226dc0cda1c4102e284d06a80227e7782c006d414501639a6ab09ab2, 0xa8e40091a954c1d4093008207f780b028a66ebf008a04b384024735829480d0442402000921d20961f4ddd2723591d4cca1018960a559a701aba044157817148f605193c0cce0c0, 0x808a0f86305b9b08a84684cb0d605801a0fc48d4aa740930094820089114add5c1bc2ade4b38544343cc00507c5d0540109851f0a0cb1a00072f00a9c52cde160d1c2c40a80140cf, 0x7e3402a0b83378382c5c241ba0a2392808ea65c24c68356c2826010038540901602c78658002c00623c895723c00241400b1cab04011c2289964805800f225141f18a39002414100, 0x1621d2cbd69c24324d3b124ba0968b516c9237899cced1d04c0001075024c67a2816914aa580a0cde5c1ad4cdd7e01298ca3128014a4042ea12320682c0140932440552a98055cef, 0x8180400768e04c00de7302cd26f771993e4525b501c0077c14fc667e82c000ea0498ce91010068a05a452a960b709d9e0a07e0181ea6a62e1941477a7d0e138f00401220984c0102, 0x3227c8a4969854001204c242800a0499c21350009e0a600ac966a309026061a733f4e6665d27cb24525b2d18d3130bd6c0e005024c0200ac966a32729970de708383413782802409, 0xa7d38740091134ec9051400ff8366bc9725b3139b0c6c1646c5e00910bcf8ac3b4cead41595003e609925a622397cc03e00781b8321f062c85e0006594180050258a2324686400ed, 0x7d9342e4d00255672e9f4fead65b8c9d40ab26955bc4d004890821088e9e0a0371352d84840c8e62c5e320803a00488222010a10da7c17d5a830859d002f517db6aa0624b0958623, 0xaed66b95a1f8011488900fc6d2e4d07c0122421b43e884507a405550240f83f1b2f07474c3078007611b107400421b43e211006c744d78280dc4f28e112c73192f168400f800f879, 0x6096c60266607c01220f210da8845480aa1f4805812b21f8199f02078780122421b51488901543c1f480242cb23e3ecfe794fc095c9eb003cec492ed7dad57532d90c3084262bd58, 0x4da86cb7c841400d7b942d5ed4c33d2e8b480281400c1730f47e00399b83c8443c14922619234600916596116670d9d4076130025c98641013421102a060004b0253c8d0f89800e6, 0x700281267080404a609bc1400e0781828a439b99d4890a814328f1f90084c502800e6494f2343e320c801088782878dc73730991e9f1f8f454641910126bb64afc0e2d160653cac, 0x16596116670d9d40760f000040102bf01d40933852091501daa55316056366c0c8e4c7010a80158ed0d864000200815f80ea0499c2a03b07512ad31c0158ed3c8445e1500399501d, 0x1015f84e502402e76a954c580e0aa91d2200da8a40db3e2109b0076c08fe116692c3ebc2109a3ad82a014002b383004c002596d78ee8dc10d67a6f3b43c1f0021d0832202499009, 0x199c1802a004ba7f4dab0fa4ea013002312043bc19f7d0e801bd0631ba8d6470502800fd580742a0032ba4d662760380140933840ab8533f140903b0f201853e0140140933840291, 0x5985dd81b720aa323d5e1c8c3846692c8ad41500174088288042265985dd9020db905eb03f988f184150a800ba04414362010c09c8ec17e10c4a01f4dd4a2f000a8f029332f05e00, 0x58038007f30ac1e0bc401addade0f054011f76464585b78334fe0e000080ade5c298024e0bbf20c0e50055000a523a4401b35b6e301d3d034642a66c491c5b050017408828804226, 0x2705e0d409324548e91006cd64752c81b6ed0e8201a32152f0580e2059969672f05626ff3a83400352a301ae700a800409310899328e4e02167050d85e40e41b0383ecd0abed0081, 0x1400c5831e2fa0c32343c40a000124402056f2e14cfc2705c140d07291d21b313ec02006f07032cb11929200e0002804056f2e14cfc50034384a65834000202b7970a67e2801401, 0x500004de00a59f8138e0bad6f7c0822e580055fed16621ba1843504002456905002456a0400002029b982a51c7e2400a81c28a0f89283020d153795f8e2bc02800033730471f890, 0x681100a00572684611000141001013781c420503579258e40158fc10610fe7909b11c2a225b35a011378d01a0016a842600052e9080d92c004ac816a841c00118eafc0d001f050ba, 0x32a42017e3109578b902014011c7e0064a1302809bc08054001a253cb85860a002b30c20c232d444806800503918404c60a0000404056f020140e2103504843f451b6113b2b036ef, 0x7e92052b60700004057828014fc4d5f93e492ead88298093b4b2ef6ea15041406801969e0902800c8649041000008080a606f020ec2399dff0380028000a0192c7026fc2702a6e74, 0x31bf42a007e268117e013780af0592600c0f1390604c11b9cddedd18a1212110001540fc4d022fc026f3c0140d12038229820b056c4807000040578049daf30d03d66110001404e6, 0x1379e00e0882425030a85c52647ea2434dd59a081e14070000aa00137812f00940c2ee61f869deb34281828170001540fc4f809e06339b45fa5b77b750a820a05c000501265821a, 0x1499a273ea79fa582436c2a000701540fc4d022fc026f3c022b24c0181e2720c093ec15b0dc96ef6e8c509090880012db5d09c823b4fb056cef25a15ba14410440005503f1357e, 0x411f41edf88a742e5f351199c0e000080af06f006ff80c0ccdc2a0088281cfc4d022fcb24c0181e41813056c372ea7c48f36521e0a846db7c2a588205cbe70233382a00743087017, 0x782581eb259824241170ca086c2110ada50b0a84401222605401148a81c2200013780af000dff018199b8540fc4d5f8100e088282a090936d743b20a6582b60d175fa9f33091baf3, 0x110ac6ace85dc82b730a800020e09bd804de02bc10a1141064584374308442b1ab3a1b720adcc220001015e0850083826f66f04459280ca122811004225019000041c137b009bc05, 0x885604191610d2ce86105df814110ad72b267060aca754abd62ca0180c01288386400110083826f6013780af041054591e0ca1c2a000883804de02bc00296032c812128f10dd0c2, 0xbf35404f0448edfa9809478d60f72acc1b1203ae8c60a2c9213eb614834000e4c0140337503f1357e013c012ba318281a4814ad81a0000815ab6c885b41c0001015e0016f03826f6, 0x30f532b62da7c48ec3583dc8b23740c120763818000e028066ea07e26afc02783f4231288819641204c0c0c00089b824db491e8820a5b140220081bb4f411000380a019ba81f89a, 0x77818000202bc002d59ba81f80e4d0200c0d429ac1f056d2c966820d449fa1106801df053e84400073721db6ef7a091f60d0040e3ced42bd00e00070140337503f13408bf009e00d, 0x781b90e1206aea0aef5936c82271203d6c0a65161fa1189371040b6f850be466902c00e75486028003721c249282905088363834000e028066ea07e26810d5013c00c0d8f3b10e24, 0x80e4a1357268200812018000202bc002039bb5540fc0726afc08030dc171e03a14d60f82bbd64b30d3f500111482a24dc5b20812486f80c0003070140337503f13408030defc02, 0x200401710201000161301000030083006000089806000100c0805938080001a681400019701000019f80c0001ab008000200814072509819f84e504ddbc9670df98804424500200, 0x80601780040001]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 946323 765856 autsM_0 autsA_0 autsB_5 specs_5 [] 9 9 511 63 276 47 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 765856 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_0 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 1291936) = true := by decide
private def ptags_6 : List Nat := [0x5e27101c01728b1400f28b1c00f18b, 0x5a671000526710005e471000564710, 0x5ec710005a871000568710005e6710, 0x526810005e481000564810005e2810, 0x5ec81000568810005e6810005a6810, 0x526910005e491000564910005e2910, 0x5a9310005a891000568910005e6910, 0x564618005e2618005a2618005ed310, 0x5e6618005a661800526618005e4618, 0x5a2818005ec618005a861800568618, 0x526818005e481800564818005e2818, 0x5ec81800568818005e6818005a6818, 0x5e491800564918005e2918005a2918, 0x568918005e6918005a691800526918, 0x5ed318005a9318005ed118005a8918, 0x5e452000564520005e2520005a2520, 0x5a852000568520005e652000526520, 0x564720005e2720005a2720005ec520, 0x5e2920005a292000526720005e4720, 0x5a692000526920005e492000564920, 0x5a2628005ed12000568920005e6920, 0x526628005e462800564628005e2628, 0x5ec628005a862800568628005e6628, 0x5e482800564828005e2828005a2828, 0x5ed128005ec828005e6828005a6828, 0x5e2730005a2730005ed328005a9328, 0x5e6730005a6730005e473000564730, 0x5a9330005ed130005ec730005a8730, 0x5ed338005a9338005ed138005ed330, 0x5ed148005ed340005a9340005ed140, 0x910620108906201005ed348005a9348, 0x89462010b9062010b10620109906201, 0xb9462010b1462010994620109146201, 0xac462010a44620109c4620109446201, 0x9988201089882010bd062010b486201, 0x944a2010b4882010b9882010b188201, 0xb48a2010ac4a2010a44a20109c4a201, 0x9c4c2010944c2010b54a2010bd0a201, 0xb48c20109c8c2010ac4c2010a44c201, 0xace22010a4a220109ca22010bd0c201, 0x99ca3010bd483010bd083010b488301, 0xbd0a3010b48a3010b9ca3010b1ca301, 0x9c4e3010944e3010bd4a3010b54a301, 0xbd4e3010bd0e3010b48e30109c8e301, 0x9a0c4010ace23010a4a230109ca2301, 0xb48c4010ba0c4010b20c4010a20c401, 0x9c904010bd4c4010b54c4010bd0c401, 0x8a4e5010bd504010bd104010b490401, 0x9c8e5010ba4e5010b24e50109a4e501, 0xa45250109c525010b54e5010b48e501, 0xbd125010b49250109c925010ac52501, 0xa4a250109ca25010bd525010b552501, 0xa25060109a5060108a506010ace2501, 0x9c506010ba506010b2506010aa50601, 0xb49060109c906010ac506010a450601, 0xac526010a45260109c5260109452601, 0xbd526010b5526010bd126010b492601, 0x8a507010ace26010a4a260109ca2601, 0xba507010b25070109a5070109250701, 0xb49070109c9070109c5070109450701, 0x9c927010bd507010bd107010acd0701, 0xbd527010b5527010bd127010a492701, 0xa45280109c528010ace270109ca2701, 0x9ca28010b5528010bd128010b492801, 0xa4a290109ca29010ace28010a4a2801, 0x240000000c000000040ace2901, 0x6c0000005c0000004400000034, 0xb40000009c0000009400000084, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x78400000774000005e4000005dc, 0x894000007bc000007ac00000794, 0x8bc000008ac000008a40000089c, 0x8f4000008ec000008dc000008c4, 0x91c000009140000090c00000904, 0xac400000ab4000009940000092c, 0xbc400000bb400000aec00000adc, 0xc1400000c0400000bec00000bd4, 0xcec00000cd400000c2c00000c1c, 0xd2c00000d1400000cfc00000cf4, 0xd8400000d7c00000d6400000d44, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xf0c00000efc00000ef400000e64, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f84]
private def c_6_0 : List Nat := [0x9bce2753c9ecfcaf6d4a2793e1c4a002816d58886827f07db400243f83e0101a08b1656d004bd2f3f9f80186ec2f5b000944f27c3908000854e3a1e2c54e0083c220e0083488f722, 0x2cdc2de00523046d70001a8aec5b78025e723a3e5486a1225cfe06b70002ecb651e994002acbd163e3215d4e7f8421962b31039cb2a404a502e19655b4005597a2c7d34765b1a535, 0x838f8c857539fedaca73a603a831da1ee2afb92c840ca00221600ab9000ab2f65261163e3215d4e7fb79a812727cdc4005597a2c7c642ba9cff082cb29296eb7b2800a5615bdca6c, 0x924948c8d5c07410403fa90480800156467b92494d16f3922c01063d9ec00642acbd17091f41d94e52cdb5296fb715400e538cbd2edd0b9fc483458db400dd709e1ba002acbd1709, 0xfb288c0846ad9716e76130f07f708742e9b4a00246800a1de0cb4201099f6e001fd1c1f830014ac218b28005591a0268e59fcd66c0852b0863399f4ea769400154b2cf91a44e27b, 0x9f4ea76dc0043a210f4e000ea606e26c00554a1999f2348972487b92c9a4e80941a03e9b22918967f75b843a634e3b02e6300235701d2041936002ac8e487b92c9a4e8045a52506f, 0x2e19922d167c44c73485395cc979fcd6160886435369c6e4195cb822ae9baec04000d806521fc48dd003742e323fae8012346ae0383f492e8b4b8000c450eb830024734404d66d39, 0x92c9a4e082ba425c4567999165926109d8b43122800987398c3a1c5b2293226129695263001ee68989a874ea7f76130c60022ca6592b2e002512a96cac8a002ac8cf72492a020e94, 0x7599896913f07410002ac8d01243dc964d270415d9ed048164cd2e45a9c8aca23171ce9831a0d1a3165a28fe17760481ed35a10544265aa6430f603bbcd2f1580bc0e002ac8cf724, 0x2595c0142a3954aa0002035d855000207c4791c924a080001d1c08a1010100003a396e0817c00ee124f019daf0390200007472dcc00f48420c82f0001d1cb72f1d50124929c99506, 0x6ddb0ea809215d952533b9d30560ea5906317eb342c9f0c3d9c46d18800aa593196400ec8403e016c3aa02485765494ce63002d1d92f4c3603b6c3aa0da05720ae544262c801acb6, 0x18964fe5503addb1003033cc6643d8007c4c29b3dd860202f4ea778016400313f93084ec5a1886200038c498153c2dcc4d30ca781e17803f4ea31001980eec3134d68422a964c100, 0x4f03c2efd278000e312cadcfe553d9dc245748a613c8246152d80f808b144af253049ee236bad4b702500062593f9540eb73ddb0eb2468b3caf253036cacbb738fccebd7592cf600, 0xa8002a317601d6842471549500b60a50055000acc00f4092800422c9080007260c8f0b747449004f2f34e001907a786200038c4b27f5b9282a7827b4c32914f1781f000a800ee12, 0x65a802c0e7f9540008263b07d23189801e90188001059330fa468065131d862210540f005e1d4805731a40d67077ba9c4993c86196a00b015f0310001c2a3176154c42e2ca091c12, 0x2c90a468076198c4ca1895600bc3a900ae90359c1deea71274f21865a802c057c0c400311f48e49259349c105933201944c761882a0730241a12e2c171c49d9a4d4ea5735ba8f218, 0x2ab88b2ca833accc4b489f83a59001c0d66777ba93218500680af82c800f0177e9540007472dcc412489280007472dc9442801785280210000e8e5b9885c124110800080a81c7c4c, 0x311dc2457411c0462c41a955e0b4ca1ccf44a182000311781d1cb704055004a80164ea9e4f95c3a702e1add4190c3889400833acfc4b2e0024925400c45e07472dc1015801d4ae70, 0x200c4007c8708c0122acc91812693ca1b93f22cbac20d0b24d34560a8024559923024d27943727ee0649581a00038c56e8e0451c1a080001c628e5b8202a4217928c85ea34060145, 0x3316106de5a105442646b58a04a0024d3456228024559923024d27943727e455027a5d610b3819256210024408acd8ab43e404918107b1c9ab927aeca2bd0aafc2ec10c0ac352023, 0xa9c02a812aaa7aad58ab8200152a8928012204566b4072f1d501246041c5326ae49ebb28af429b95f85cfec10c869083a154827c1a450d37d910411848804d252eda256200024408, 0x1d0d112310048ab2c09249a4f286f31cb02f0001e447514a114c123911c12eb51ba866891b5c15a5832b9cac6963020000718add1c08038024408acd8880d27453ec680a80f8942f, 0x1e94d063c5128d54430a800662070034012203d66b480923020f26ae49ebb28af429b95f85cfec10c210561a904f88c1a450e069bec882134102f1891c9cc30400038bf09bf8327f, 0x6f08d0a3419aa1662206802b20d118bc6305068000e19420dc68b1188000ee0671685e000b221343312ac8460003c8ab29f42a5c380d59855ce5a550f1067e1e8340122039c0448d, 0x530d06a00613acba31004663623005641adf4c8620b030d2207033590340159068c447030c21c6a385983400234fa1434334408c015982b803087128d566310001eb30406b306305, 0x89c522b1606a18462f8240cf2313930d4c370680244078e022b333994c263138a4562c2306a193ca04c05a0a356f8896434390c4f4cc178bc000761a9868340001c6a79590c4e4c3, 0x508e8000791564111c068be2d151ad68e44633b0d4c8d5b1d43f5c1d2debb5eafd80704e1a2847000acc0c6e513e8713f611c00227141a8022f1a8c0bc012203d641133994726131, 0x281e9c4cc2c820005104ad11c6c2c802443d41b0ae0502c2d0a20004849d44e001f96c1e210000c0f78100000791022b35a8e0345f168a8d6b63818b0d4c7a0f8a475035b8d0a64e, 0x458d00e86953ea04aa9d52ab56abd601e2b420e001220434ab362b1a006b158b0be3d2042c841a009101eb35a8e0201a2f8b4546b5b1c0c4746823a396e75202793e1d091089c18, 0x5653e9e06d8811630c41606330d2207400910e010e8691a08eb71c0000e0d04564709e4f8e9082b80c00203800566c408b1849f7008103d3e850c0a9f888098e8012203836b362, 0x510ec7000803a424064f0e800079102186a6261e01ab7470ac9f001c0000e08619e14c2137b841a00ac82010009158810d27458ec880b2d9acf68b48341000b50347034825ac740d, 0x4003d3c9f0e8489c0981064302a7133166aa51854a25a5a23dc803018020300091d93c401d0024407400e0d07223add1c3a078ad3c9f0e8489c0981064302a7133166aa51944867e, 0x3f304220b46254820b00489a6a5570f4c27e50b04220246008000891130a00003a98940003b0c8400911a0e447472b80c38004887034341c88eb7470e85603018000e08912396e34, 0x1000068558ac87638212001617250dca06f12131a6763bc05e4be01118e67e7a075400e02bcc0400911188c0004488ae4c0002244075330c6e4c471bc4857699d8eef25f0088c73, 0x470e0740f482793e122740832182f919a265010000ecc2300010ca1c002444719000844a0b85c00081905c0122a582c00089152806004000d0ab1590ec70422514016025b8b81f00, 0x75900744b4f27c3a1227024a27e4786100851b5c1c4462a2ccb026842d082a215b6de0205d8fc90c62080244082e14400083c12c00089112c7400a75369002a480c1617341c864b7, 0x1c20c181f0001d082f0048a4a0d0000882420b94096801a8c490672b9305e752cadcb80d42c8404001a0341a000447cb80004474b20091458ae00914549000011a0e4325ba38ea4c, 0x1b1c166e71007800750100c530917c901a72201453c1d05802450701800040da645e4857059200635a485e901f209d4524c179503c831c03004005bb5ca0410005cde1f260bcba28, 0x9114ca6002082d00352415cea02188e8965417a387c232c9708e2b42c848e00782f49247004887c3e000f88ec31f000820b400c4963a3a808809e4fa5d0a1d2707830e22a000fc8d, 0x428749c180f3883c00302781e0676980001204bb8c000044f4bc00044e0a80020808ea4c0591ce474563e5f454032793e9727060d2197139ce047001045e8e1e14c92a15e8aca800, 0x4714c4a264c2810c701736604130980038103f0ac78b11300203000804000024ca1cc4701316dce5a12aa44a0003a54c400014d08f35404dca93a9e17a7e41301c9d6401d12d3c9f, 0x25052000f0a80005349aa793e85080ac28002080a68479aa00267780409b01e0a03d3c9f4293854190c2cdc4460a84c004117a38602b2814c7cab509243c00014d08f35209303c2f, 0x9f84c42b1120f130d80f044384c1287456003f20c2a1e004887a150010426420b940968e0a9d43c267ea14681300020aa260004c84504705c94411583d0a1e0004c845047104964f, 0x907426029a4d428d840128e260469c87415610500013180984c00131d4ef00130009826211b880260004c049e4fa5c24103a930e2d30c908126a778c000029a4d501372a4ea785e, 0x9acdd00549d4f0bd3f10ac4482e6c02c000b1784c04751493100711289d301c3f20c2a0f0004c042607a792e1d09050ea4c38b9da6192102cdc80428c4403a599f86c0b000981e9e, 0xa08b41d02070000ea80380005349aa026e549d4f0bd3f098ac946a17874189850278e26ca0130242d804081c0c002b94b4107409b461103101e56090000eaa0780026029a02c5e0f, 0x600005349aa026e549d4f0bd3f098ac946a1782c181e1dac90e070702420f9192882443078a840da060017ea31504800029a4d5000c0f0ed65372a4ea785e9f84d30a04f1c6804c, 0x8583618721943470a3870fd9ed032838001310928d4e9178084033739c4d84c71be548ef1d1c8c28d1c0750c0e0004c05349acdd00549d4f0bd3f062c5662073b68e22a264020276, 0xf1644615211286e2469a603a110e0949811001a8e4ae0a80018130100c2f09354901a72082b828000604c1cb10b9a95a74082b81c000441820000604c042125039660f01c261524, 0x30a4582010e81d447e22004002216350020100020020100030ba1307044424a350bc04e74c080120f77958c2cf04800942f09808d8094c054000c0980828801aa156448908ecae5c, 0x4c424a35055f27217830044c759c474e74c0803a0f289f8acb31ddc18a0732824001307044424a35055f2ef390045af000800260e08884946a748bc1872193c14a5d40024d8ef, 0x469c420000482c262100928d4157c8c824723b2f81c3852b085a4b59bf8402a293541c000584c424a35055f232049d97c01090bc18022e9859e9168b04be452b10c32d523248340e, 0x32b40143f1003c0200012682af906200070a85c321b0e059286412682487e0f153c5aa0a0d135ea0a0033da23f0c80026210a839d44a353e4e42f060082080188e86cb3430803ae7, 0x4374ca6149119d4790c385401602bdc0a00042e8100001005cce558ac844090000412010005022b104800020c0584c042125054d4f9390c82409070414a5d4000e150b864361c19, 0x1a00ba31528e8968d2306c728704000060109808a16d028000a0106008061784c2a490b06c30e50d1c27222cf6819406000980802e5389312e0c0480c2e28849b2480d390c95c38, 0x6840200008260c00b95cc973893006802e814846c03961482417819f27218a96e0010000802e509814846c018200e725601c000200b99ca13110900e070004c0401729c4980c, 0x10040147004000501818021f00800032f0080003470300003230280004051900800020081408040000c2e05000062403]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 946323 1291936 autsM_0 autsA_0 autsB_6 specs_6 [] 9 9 511 63 266 50 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1291936 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_0 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[1,0,2,3,4,5,6],[1,0,2,4,3,5,6]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 233248) = true := by decide
private def ptags_7 : List Nat := [0x526710005e4710005a4710005a2710, 0x5a4810005a2810005e671000566710, 0x5e68100056681000526810005e4810, 0x5e4910005a4910005e2910005a2910, 0x569310005e69100056691000526910, 0x5e4618005a4618005e2618005a2618, 0x5a281800568618005e661800526618, 0x526818005e4818005a4818005e2818, 0x5e2918005a2918005e681800566818, 0x56691800526918005e4918005a4918, 0x5a25200056931800568918005e6918, 0x526520005e4520005a4520005e2520, 0x5a272000568520005e652000566520, 0x5e67200056672000526720005e2720, 0x5a4920005e2920005a292000568720, 0x5e69200056692000526920005e4920, 0x5e2628005a26280056932000568920, 0x56662800526628005e4628005a4628, 0x5a4828005e2828005a2828005e6628, 0x568828005e682800526828005e4828, 0x5a4730005e2730005a273000569328, 0x5e67300056673000526730005e4730, 0x569348005693400056933800569330, 0xb9062010b1062010990620108906201, 0x9c462010b9462010b14620108946201, 0xbd862010bd462010b5062010b4c6201, 0xbd082010b4c82010b9882010b188201, 0xb4ca20109c4a2010bd882010b548201, 0xb4cc2010a44c20109c4c2010bd8a201, 0xbda82010aca22010a4a220109ca2201, 0xb5083010b4c830109c883010bdaa201, 0xb1ca301091ca3010bd883010b548301, 0xbd8a3010bd0a3010b4ca3010b9ca301, 0xbd8e3010b4ce30109c8e30109c4e301, 0xbda83010aca23010a4a230109ca2301, 0xb20c40109a0c4010920c4010bdaa301, 0xbd4c4010b50c4010b4cc4010ba0c401, 0xac904010a49040109c904010bd8c401, 0xbdaa4010bda84010bd904010b4d0401, 0xa24e50109a4e5010924e50108a4e501, 0xb4ce50109c8e5010ba4e5010b24e501, 0x9c525010bd8e5010b54e5010bd0e501, 0xb4d25010a49250109c925010a452501, 0x9ca25010bd925010b5525010b512501, 0xbdaa5010bda85010aca25010a4a2501, 0xb2506010a25060109a5060109250601, 0xbd906010b5106010b4d06010ba50601, 0x9c926010ac526010a45260109c52601, 0xbd126010b5126010b4d26010a492601, 0xbda86010aca26010a4a260109ca2601, 0x9a507010925070108a507010bdaa601, 0xb4d070109c907010ba507010b250701, 0xb4d27010a4927010bd907010bd50701, 0x9ca27010bd527010bd127010b512701, 0xbdaa7010bda87010aca27010a4a2701, 0xbd128010b4d28010a49280109c92801, 0xaca28010a4a280109ca28010b552801, 0xa4a290109ca29010bdaa8010bda8801, 0x40bdaa9010bda89010aca2901, 0x4400000034000000240000000c, 0x94000000840000006c0000005c, 0xe4000000cc000000bc000000a4, 0x13c0000012400000114000000f4, 0x18400000174000001640000014c, 0x55400000334000001a40000019c, 0x594000005740000056c00000564, 0x69c00000684000006740000059c, 0x89400000774000006c4000006bc, 0xac400000ab4000009940000089c, 0xaf400000aec00000adc00000acc, 0xbcc00000bc400000bb400000b04, 0xc1400000c0400000bec00000bd4, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xf1c00000f0400000efc00000ef4, 0xf5400000f4c00000f3c00000f34, 0xfac00000f9c00000f7c00000f64, 0xfd400000fcc00000fbc]
private def c_7_0 : List Nat := [0x450acc80c3018c5a64002311a2b15800ba1f11098b67b258b15e8a00389c6e42d96c00894522c5689003158cc72cb1400e57316cee007640cba5d0039dd0e92e1d800753b1dc2875, 0x323b5dd1177875150522c18688b0bac0504f5798c2028001dcdeac0602c50001419c240b7082c002810b8450003d1781860318bd6000159ed1600582c5645145000bac587a24c217, 0x3c850ce002ec3ceac5881dc1e761d240c8890b9ec562232000ba3a8888c3a7b15990010f3ab14eeb86695050cb3202450003b279964526abcc61f12224c8002eb35710f3ab162077, 0x59ad0a2c6001753b261a2c4588a30c285ced7742e18f486bce1cf2783c5640050a004ab100176052693a7627288abedf9167ec61fd19804053a002e99cbc223018c5a4f37ac00078, 0x83c22126111855706400174ef0f3a8a0c8b0060258c5e359d0b6221d1d9648976bb9de6f27b1d06200caec50002393976c7001761e7562830126b2d8e8ecb244bb5dcef451bc8a4f, 0x310544a8971000ba3a70a2c46897d05c4a755a824c66016b84005d1d088f6234485c4a1f5ab84005d141de09058341e110932318a4cd1d22cf62232000bab8480e98c002ec120b06, 0x934a594751a03d62b044832547025944500059ad0a25100174c8283b90dc4cd29449ff207f47dfaca8f38c2b1d7246c9628002bc488472001f6fc71801949d6500086e13b498ea0f, 0x71bf9fa9900361b2da2d360005d1423d323466b407476934a478754b19254e2690d4b09172000121d5818d144d71000121d2598d60002ea24c2b116190005d3b99050b8483185876, 0x21a00c4026c800baca63448eb0682b60508971bf5fcff6285ca880680b132dc2a80c706a6c800b4376da707099000a132280017532e48344995053ab18742c66b600454313142aff, 0x143699ad0588b0869987b15b8751a954066a58800bada403902a897d2c4ea761d265b8352980cd4b1001758aef0ba25daee72000a45462b68005d8344994d8829d58cd976bb9de15, 0x7839564f1583c9f2f37c3d5eef65e000132a582283a4d31ac0005d76bb9deb0692f0a6b000175b2b15c24174c6160d0ed2694b40c875953941e4b539c406b100349785872800bad9, 0x4e10962002eb36090583c20c2ed771d5143a3b4a6123c95315e0b278bc9e6f57b3ddf0f9713486a55019a9a4002eac608d982c1e106176bb8ea8a5c24174c61a1da5309680f254c5, 0xa8c4005d932f20b07844258a31228c4005d820d5a4723796062a61b95d2831000c4909418800ce0669001b8db2d2f0005d4cb706a9b4e10932002eb6450b15e369a0d24cb706a9b, 0x3abbdc85f2ba25280f6f8b480a24a000bab16c9d996941a8ec5aa24a001347e0fa50005d76bb8ae004da7084420017562d914335a0991d1da4d29321d654ed07ac9dc7f188b1de80, 0x3b2a01e400299d9ccf048140061211d480ce5138864cb3783c24d71b814da05000fc246d09000ba231da099c2b0ea98003228a6800286f901d4eb2e264005d6c8a06234210d4a50f, 0x65014ee353003006743f848b05323219de6f63a0c40195d86400c86496424002eb640a905d0d1a0bc2c321925902800bab16c8a062521a43e20c53a9086a94451848b114ca68dea6, 0xa99062002ec4994d83a8e804cd1880018053b9c09e51060000a770619c18002e814eeb8631da4d29650f0ea3407990aeb095239641d0ca04964f37830ce19001758c765c498ea0f, 0x10dc83c0015c2ac577915143700014eebc53a909e31001743231454120a378341c1834841159ac51d42432002ec120a75830d19a3a079d86e002e864580c188d19a801d390ed26, 0x1fa049acb07ab080ea7597018002e8a03242480d4625262b6878454d43e20053b88904e430c443a3f001753c8a3f8b502a2130f0001948014eebc188dd1087110c400371e3e8c237, 0x2c1a25053a8b0945f2d820320002c12344a06000ba28029dc32420641a2513653620a751d8b544380198c44850ec522f1602800ba280c90920053b8d462da2943d8a751e114189a, 0x1aa045e8e23321921b0d800ba0506064ea2c251a4b608140000a5d1b9d432082617d142c0c8000a5d1b864b64a451860a4583b151d08290ba1228441f86a190007448165c8a0005d, 0x3095de0f1793ccec193a848e4bd0582c0010350f480f4479e8522b0e02c1e783c85016000286c182830a28985b0e0652a423da48342c00014ba0c14185144c2d8720b060ca311a7e, 0x2d830c21b0eb38480b234160d0784424aef078bc9e67613070323d7abd9eef87c85184a80d1ed0c2f498d860a5178008e56528bc0040149ec28002e814508a2616c19058341e1109, 0x442f03a87670a448d43b03c580002974500c82c1a0f0845130b6610d8745835670bc48c58486c000514228985b06184361d0e064eace121d81e0b17908f6920d0bc005d028a1144c, 0x48954a6186583c6024753acb8d4611603600183a9d65c6a2f4b030001d4202f3d218b0725e8c1aa041b1b060001f044d830000a434bd178000a5d060a20b060d8d0c28a2616c3875, 0x144160c6145130b61c0d97c682b341950e06030000a5d060a0c28a2616c3905831d458350da311a6001b2c1e10753ac541b00014ba0c144160c2c1aa28981b17238685b30864ea1d, 0xe06cbe340ca1c34720889ccc1100014ba0c144160c3545130b66103075221c0d97c681943868a6d45e8e8540002974182882c186a8a2616cc2060ea44361969160e81900014ba0c, 0x5e0750ece12424162f030000a5d14228980c3096c381b2f8b91d05830d0ea35030752255298650ecf0d1c99667080a822e005080cc0600014ba0c144160c3545130b661030752253, 0x13a6d383914000ba2d138000ca70e0000c800d8000a080c800ba3a088024c75949d81e0a12a26540b060000a1c058000c62050000a5d060a11461829320c5b83872101b2f8d00c88, 0x5f0b8685634a801e47560b80006879d4ecbe2b2808ea8563901e62170000c5d6627ca24f24b39223b16af95247168022401160000ca1150001811069d41e1965808361c6e36c4661, 0x6b15988732491808aa3803c08002e8b87608040021e75628c01010300904c8904000ba05879d5b0cb698d01056211ace60404000ba0601150d23a562b5864718000ba06879d4ecca, 0x32d07400032cc6e00171855024118c4227e1b000ba3b18801f51293004460a180000cac1700008a275358acc42212608615408c2c08158b4000641020000687b14ea2d5e02144ea, 0x3b3281e34291a434002e8d0680018845369c210cc744409244d4e104841ba1f000b96e2d5e010ea360d048a4ca6c0c4a86a608403400220dc7481280682cd1042244a1f0c2d43400, 0x84c16101f02000bb070f80008bc16868aca0238b860751b07cecca078d0a4690d0005abc0206876490914a24ca6c1d4625435304201a00018a23b000b57804170c0ea360d169401f, 0x169118aef2315d121830041564e6f0643c0a168000a1e0f0003e313aa28c24612300c01016800ea76652f421090d09c886a0f8020b080f86800040d3313e3b2493d9c911889e4cca, 0x21249c2911e225c63d1f0fca4ff1e0018ae40c1f87e002ebf87c002ebf47a00030f078002ebb5dc24779102a841e00008b61d93d9c2d7d4124c2413838c02d002d8764f3a87c6291, 0x459ec522d00108802b001d4208930899026013888000416a7c5cbc181d44476652f41e34291a408001727d78305b0f0c23611b38102b1108800111e339442721249c23c000446031, 0x158005aea188a808341580460600704cea6b0c809960e000ac482944be8f65e0f1d426676580860001a0c4606e300044822008001c103a8c000043b4999529060a9d434110ae540b, 0x6e36c466113a6d383902000220a11a243c2504ad41c002f9a42e09000b4082a750c41c2b893620a75010c06c3b1e244d44b0496c08001d91092721e0000c701b000266718000bb06, 0x98cb65e05001753b2694986150b864ae650d964c61d2e98014002815010b6053a809b0cb1a0059ca27592cb8611702c3a7e458c802000281c0a0016810220e069d41e1965808361c, 0xf8b8641c1010442bf24070000657084007b4b1f12e2010000f6963ea60421c000a0542c3a864b60b013606804673ac3a5c458b80e07000193407001740a9d934a5daee95cc9df2c, 0x170205201000a0542c3a86404cb0096c0b339a4d66d37471fc16d81a118087e488740200140a858750106596012d81667349acda6e0b6c0d008270d4240e140200038400a22c2800, 0x7060c005098b98449028006c3c02800140b8d46e431c9148c2a0e021a4543415c960a04001764804000a0542c3a864045b65804c222672889601000a0542c3a864b60b008ed4481, 0x628248c554f360c8340200002047d1d414890f01c06cb128400a05000195e050000408fa028ed44071b0882676170380200031c40e000082912fa308784e5b25b392222221d96ae4, 0x448585e24038000801150b0ea026c014689c4dba9d641040000801161d404d8028d084192d82cc24b489118ae423248b0495181c005d1a81400010501112fa30878b6051392d2244, 0x65ad406022a86c0c6a058e11217490480600032900c00038ec1000020040e0c069d4320f2db2d6a0301154366a0589cc20700010022a161d432026c32c68052101cfc7b040404c6a, 0x38dc0800038e8040000809360100004049c0180004031a00800020081402000136004000300c0802010000c750300006041601800031500c000c0180c0001040101a113a8641e5b, 0xc0202020cc0200]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 480904 233248 autsM_0 autsA_1 autsB_7 specs_7 [] 9 9 511 63 239 45 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 233248 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_1 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 252576) = true := by decide
private def ptags_8 : List Nat := [0x5a471000564710005e27100c00f28b, 0x5e6710005a671000526710005e4710, 0x564810005e2810005aa71000568710, 0x5a681000526810005e4810005a4810, 0x564910005e291000568810005e6810, 0x5a691000526910005e4910005a4910, 0x5e2618005ab21000568910005e6910, 0x5e6618005a6618005e4618005a4618, 0x564818005e2818005aa61800568618, 0x5a681800526818005e4818005a4818, 0x564918005e291800568818005e6818, 0x5e6918005a6918005e4918005a4918, 0x5e2520005ab218005aa91800568918, 0x526520005e4520005a452000564520, 0x564720005e2720005e6520005a6520, 0x5aa72000568720005a6720005e4720, 0x5a6920005e4920005a4920005e2920, 0x5e2628005ab220005aa920005e6920, 0x526628005e4628005a462800564628, 0x5e2828005aa62800568628005a6628, 0x526828005e4828005a482800564828, 0x5ab228005aa828005e6828005a6828, 0x5e4730005a473000564730005e2730, 0x5aa73000568730005e6730005a6730, 0x5ab248005ab240005ab238005ab230, 0xb1062010a9062010910620108906201, 0xb14620109146201089462010b906201, 0xa44620109c46201094462010b946201, 0xa988201091882010b4462010ac46201, 0xbd482010bd082010b9882010b188201, 0xb44a2010ac4a20109c4a2010944a201, 0x944c2010bd8a2010bd4a2010bd0a201, 0xbd4c2010b44c2010ac4c20109c4c201, 0xace22010a4a220109ca22010bd8c201, 0xbd883010bd4830109c883010b522201, 0xbd4a3010b9ca301099ca301091ca301, 0xa4a230109ca23010bd4e3010acce301, 0x920c4010bda83010b5223010ace2301, 0x9c904010bd4c4010ba0c40109a0c401, 0xbda84010bd904010bd504010bd10401, 0xaa4e5010a24e50109a4e5010924e501, 0xbd125010b4525010ba4e5010b24e501, 0xa4a250109ca25010bd925010bd52501, 0x9a50601092506010b5225010ace2501, 0x9c906010ba506010b2506010aa50601, 0x9c926010b4526010bd506010a490601, 0xbd926010bd526010bd126010a492601, 0xb5226010ace26010a4a260109ca2601, 0xb2507010aa5070109a5070109250701, 0xbd907010bd5070109c907010ba50701, 0xbd927010bd527010a49270109c92701, 0xb5227010ace27010a4a270109ca2701, 0x9c928010ac52801094528010bda8701, 0xace28010a4a280109ca28010acd2801, 0xa4a290109ca29010bda88010b522801, 0x40bda89010b5229010ace2901, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xc4000000bc000000a400000094, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1f4000001dc000001d4000001c4, 0x564000005540000033400000204, 0x59c00000594000005740000056c, 0x5e4000005d4000005bc000005a4, 0x61c00000604000005fc000005ec, 0x89c00000894000007740000062c, 0x9cc000009b4000009a400000994, 0xa1c000009fc000009f4000009e4, 0xab400000a5400000a4400000a2c, 0xde400000dd400000cc400000abc, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xefc]
private def c_8_0 : List Nat := [0x951065c0076a1d0c6a773bde0f1794b25b2e6782414d0050000e06684b800ed401b8e4830ecb4010e38cad2c9419cb000ed38a0842c05f1865600953c5e200953c1e000703f8cb2a, 0x629426e00769aa626e43a19012d994ce6ac208cda6a0007841b536000626935004a82edf208666534004a80e06688ec113299800d2760f4c8012e984c4012a97cc0003b1a29a5e00, 0x3b4dc86354e27619174f11e502426a76002c82134c208cf000ed3721d0c6a9ccde74500896410a95db082ea85d13a7600320b1be710d4e800b3629667200349d85c599bce000a6, 0x23b29403fa0000d276131658b3f003b4d5319acecdc87434f4a13e0b865be18390cc5e959e800233c6a23c4d3e003b4dc87431a935392c920328f0f2e04095199ca6cc20301da33d, 0x1a23daa0070194ca006db723e864385d9400769b90e86354c66b3b9ecc8d276579ccb2269fd0170204a8cc48963931d3d361e3558431033292c00769b84c874305c60951231d3c3c, 0x6c03c20d96f001da6312364e2124b001da6e43a18d4ee77bc1e29665195ef3a79b765a170c378ca007a3d5e6f3003c9e8f67a0023e654321cdc2e6a9a432dd320b1bc710d194003b, 0x6b83cdc00053b658650d9c906330ea557a1f328021d2c0da0ce4933287d7a65003b526949586ce4830f9857e65003b50c8705194dcd66b83c14004321cdc966f360e40f12b64dc00, 0x1d964ed2b0001da2f52c820ecf6004a876f5004a9bd2f9ccfc1cf4000585c69368d1bc00053b4dc966c18c18246c9c5282a4b000182438890006e053b41ed9069c8502549a5800d6, 0x47151467d64cd4a800950d26a003b1f490c900046721964cb408c8518004e2a7b23a6a5461a8c62310009c548e2a28c62b19a810c0c9590626a0068b125a1864cd4012a95cb40005, 0x3495f3199150001008ce42cc196811901000029da964486e5871381a81ad9153604e937a0c4a80762061b7313b82022c818800d2763b9e04c591fb1cee00769c04e0a4486e586a, 0x388b000d86b0306200053b4d496382243671960c5acd7138a926102a0ec58d31500254771d964ec3b004a8d47720b78d27649a506020580a44eda6b8a01a723b802552f531d89077, 0x49068009a4f27cb2c8639007600768a8de0a4406ce4286c89d2889091a876540d4c664693b4fc40305c08000d36e0683400768a8de0a4406ce4286c89d2889090ec58d31d800282c, 0x34880000a768a8de880d9c8621a41a043e1a003b4142a4406d1272378a1b21213a50342d1631164b1619803400103b4142a4406ce46f143644e9419a24246a0d4c4760e14b065a03, 0xd9c8669544cc450251db68241200254141a769a9dcef783c4caf37bbe1f2fa7dbf2625014a40da8b07261fa3512801da0a0d9c8346a773bde0f132bcdeef87cbea620c128ec1c26, 0x79bddf0f97d06ce4120e8945b375e1643e001002834ed353b9def078995e6f77c3e5f41b390cd2a1257ad04a2d0fcdd78590900254de12800141a769a9dcef783c4caf37bbe1f2fa, 0x5068d4ee77bc1e26579bddf0f97d4c53476284f8321f0002834ed353b9def078995e6f77c3e5f5310d9c86695100483ec19680e6e9218079a89a14848000a0d3b4d4ee77bc1e265, 0x431814000b0166e20003b4d41a773bde0f132bcdef310507cb32d4d1d9820e0f801da0a0d1a9dcef783c4caf37bbe1f2fa091c4667298cdc3e48478795e0d12098761f003b42488, 0x15cb91e50242683e00954683400954502400954042000768281400770281400779a9e0f132829e40a003b4d4ee77bc1e2657982834f77c4c5f2fa091c510333907de8259c0802137, 0x340743a00050a84ec29b0b000180bb7c5400050244808128a1845c079cd6a3c2f9d0520012268322714000465008a3d840813802542b20864d2250046c4020001a4ec1c120001537, 0x66989a009160744ec25983cb8b54e97c7e74188002e259b87410060f3383a00954dc48341e9b4e61e11acc3c006fb3d9a62680243a731e19ce8332f9a172420e800b45c3a2ec8c75, 0x3337c78423a19cea68110c4000a13b081eda4e98c7e9e0780014240433d9a6268024522c18998803c3a19cbeb507b082edf5d10838754608852001e188b4d03a02480000509010cf, 0x209a450082423c3c009b878101e0002a5ccf668f4cc730f17058b31889c6200054723a108044a26128ac5a2f188c86848204321c10cf66989a029078945431148001462680243a17, 0x682bc1e290046c0a200002a391d084022513094562d178c4643429974d43c203688c38b30f00014290840225138e47425158b2190e1e0f0001431030799c661e878012a033383c2b, 0x79d02e5f5c824000a0f89010cf66989a009162684e170eae8cc5f1e1d06200054723a108044a26128ac5a2f188c8683e24102183c29140a4000a8e47421004321c4a0867b34c45c, 0x1e99812000504200099ac723b128984a2b160fc5e31190d070da20430219a3d2e1cc1e0005042011c8ec4a26128ac583e1e8bc62321a120810c87148219ecd3134012312e1cd5e3c, 0xd1ac6ea61590d9412000283539158b9941a0002846263706800f507a3cf2370900254d50780014108947201138e84a2b168bc62321a0f8265d3507acc466d102190e0813b34581d, 0xf800128643848cc1a079e5ea8f800760704974e4a6730f4ccf858568e8229c0f0010e8604bd41e8f801e43b03824ba725308b09382a1d1f15a580f00255020e800148743025ea12, 0x824160e2c1700255061600201030e8a4000a984c487289049c412613001c12990c9645249188000097aa190e12331cc340f47c00f21d81c125d390f07c553361288ac1e001f10a4a, 0x800760704974e54c2329b5930560fab436494207c001e04bd41e8f80076070482cb8593983c20a6980f86cf6842483c000a188c4012a70b88620004bd44c29820ba5d08530dc4c00, 0xfe6e051e964ec3d0005886693b0707e00181151437000c4141e0487dc83772bb1cce7743a5d4eb0f801c037368707e1b3f2109237001fc94851f800684b3b0dc000a0787812f5, 0x74c9c6e8d6e8c028643f210680d023101e00429fc9e34003807a9895cdc2c241a1b4461c1f991ba3022a2860001fa14fe5b30b116c842b80c28a41f800081b52b10fc842b9698e3f, 0xeab4f45824844f8bb0f991980403b183a000730436044433022186a07c00561d2703a000f0243f0807c003b03824160e2c07800620a0f83c3c09724d6613172ca240e673881d126, 0xea3c3c123c9cc960f00028120f0e8a6092e9c8b9ea1c4789a104b29a603c002c920388f0e80014090f0981e1d984c42d289049c4126078003c2607825ea29820ba5d089ca981c98, 0x4d044e66643824a66e4e14053040e4f03c1e00309600699b447c5d3a878000a43094381c001cccc87430aa687c22128ea1c0002812864399834732c8751e7925848000a04bd41e1c, 0x58068000a43a181e2404999d21a09268221e47cf02e19152a17420130a4f27c8216038ad4c930240018b91ca2600399cee810000620f09268121e3cb90a0e573078000a078910c12, 0x151f06c583aa815a4a26a65683829aa032000503c48860d044f2124382678c258019ecd13e1746c750e000140914c10f21243a181f391286a6cc2033d834003e0d8b0754fab4aa4d, 0x1409e6e1715021beba54004d61a3425c8e8b4d8840200178cc5a8b48a84781a00068d82f47131324400a8002009500402001b160d0a9480c83400050490e8607890f21a088702e19, 0x730801c5011a3c0ac10b049101b0a2a576170cba5308d2485c001921234ea681a889161900054842d3406400aa5e13c2e00088218c12000281e2404a190e120c8744c9a73044a023, 0x3d220ac1b4e1f0724a3a864000a08895a81900028020f12038121714c10322b0b23d8205028001401078901c090b8a45d085301582124406c287c549603200050041e24048744c9a, 0x19ecb07c0a81198030000c28cb018001419028041e24070242e291742212af60c365b0c0fc2cf858252b4ea561ca70340005014020f120381217148ba1109820595ec186c321619, 0x78900a0308958f40300028020f120381217148ba110901c29301a0cb1938040d8511012018003615443300e14000041217148ba107c2c1295a751c810001a0c8041217148ba112d, 0x2c00c00c05f1840600050241e240085c53041742007394d0ac2c594792d5e043d960a27c1d83402000503c48010480e72160b8a45d084d41056594792d5e1b061f07652020001417, 0x612c00e0668bd4bc9a04800143100b8c06040d9e50087430a830250281400b7719294e05000c402e3419f008ad26afd7a610200062e32c13d56bf26810003100b8cf682019395cac, 0x8701000017f80c000101804000a87c4006040da180a091181984a208958da03000c4140187c4012230181036874338e001003819a2f5041a40c001881406040da1d0c0171c002136, 0x400808ec01000180a039880800070080802008f444040b6280800010301c0e00873f9da13208900e0000c7c0c00018100a0a0e8100001888140001]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 480904 252576 autsM_0 autsA_1 autsB_8 specs_8 [] 9 9 511 63 226 37 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 252576 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_1 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 1552288) = true := by decide
private def ptags_9 : List Nat := [0x5a471000564710005e27101000f38b, 0x5a871000568710005e6710005e4710, 0x5e4810005a4810005e2810005e8710, 0x5e8810005a8810005e681000566810, 0x5a491000564910005e2910005a2910, 0x5ed210005e691000526910005e4910, 0x5e2618005a2618005e931000569310, 0x526618005e4618005a461800564618, 0x5a2818005e8618005a8618005e6618, 0x5e4818005a481800564818005e2818, 0x5e2918005a2918005e681800526818, 0x5e6918005e4918005a491800564918, 0x569318005ed218005e8918005a8918, 0x564520005e2520005a2520005e9318, 0x5e652000526520005e4520005a4520, 0x5e2720005a2720005e8520005a8520, 0x5a2920005e67200052672000564720, 0x5a8920005e6920005e4920005e2920, 0x5e932000569320005ed120005e8920, 0x5a462800564628005e2628005a2628, 0x5a2828005e662800526628005e4628, 0x526828005e4828005a4828005e2828, 0x5ed228005ed128005e8828005e6828, 0x5a2730005ed428005e932800569328, 0x526730005e4730005a4730005e2730, 0x5e8730005a873000568730005e6730, 0x5e933000569330005ed230005ed130, 0x569338005ed238005ed138005ed430, 0x5ed240005ed140005ed438005e9338, 0x5ed248005ed148005ed440005e9340, 0x8906201005ed448005e934800569348, 0x89462010b9062010b10620109106201, 0xb9462010b1462010a14620109946201, 0x91882010ac462010a44620109446201, 0xb9882010b1882010a18820109988201, 0xa44a20109c4a2010944a2010bd48201, 0xbd4a2010b54a2010b4ca2010ac4a201, 0xac4c2010a44c20109c4c2010944c201, 0x9c883010a4a220109ca22010b4cc201, 0x91ca3010bd483010b4c83010a488301, 0x944e3010bd4a3010b9ca3010b1ca301, 0x9c8e3010ac4e3010a44e30109c4e301, 0x920c4010a4a230109ca23010a48e301, 0xa49040109c904010ba0c4010b20c401, 0xb24e5010a24e5010924e50108a4e501, 0x9c525010bd4e5010b4ce5010ba4e501, 0xb5525010b4d25010ac525010a452501, 0x8a506010a4a250109ca25010bd52501, 0xb2506010aa506010a25060109250601, 0x9c52601094526010b4d06010ba50601, 0xb4d26010a4926010ac526010a452601, 0xa4a260109ca26010bd526010b552601, 0xb2507010a2507010925070108a50701, 0xb4d07010a49070109c907010ba50701, 0x9ca27010bd527010b5527010bd50701, 0x9ca29010a4a280109ca28010a4a2701, 0x240000000c000000040a4a2901, 0x6c0000005c0000004400000034, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5dc000005bc000005ac0000059c, 0x7940000078400000774000005e4, 0x894000007bc000007ac000007a4, 0x8bc000008ac000008a40000089c, 0x8f4000008ec000008dc000008c4, 0x91c000009140000090c00000904, 0xabc00000ab4000009940000092c, 0xbb400000aec00000adc00000ac4, 0xbd400000bcc00000bc400000bbc, 0xc3400000c1c00000c0400000bec, 0xcd400000c7400000c6400000c4c, 0xdec00000de400000dd400000cdc, 0xe2400000e0c00000e0400000df4, 0xe6400000e5c00000e4c00000e3c, 0xe9400000e8c00000e7c00000e6c, 0xf0400000efc00000ef400000ee4, 0xf3400000f2c00000f1c00000f14, 0xf7400000f6400000f4c00000f44]
private def c_9_0 : List Nat := [0x7e1f1fafe7fc010101a5094e74b1591298ad302869c842e53ea0005f2fcbd4f00534314e00269361aa6801f87c400ac887ea6001a8c43052c00c56a9869400711f0f800713ecf949, 0x50d44c75250159a4144d26c32914c13c28003fa303f520033da06ca8801f87c7ebf900e372541cce7743a6a2c5369a9a06d003f29c80129fd094f2b97074ac50ba8c47d69052a200, 0x3f29c7c7ebf98ad5a89b88063a9351687f50159a46daa25c320f4d35c26076d01c00a011d4d535400144d0b5a9801f8914c13cda007e53aa07c7ebf9002b221b55a7362b54dc40, 0x39b51886e1f9896a7ea795c3c5c36b4828133ed34748c0a0019cbc2785000fc3e3f5fc8071b92a0e673ba1d34e0a01c4a733fa11a8c4a795cb83a752b0fa6a311b5a413672f09e07, 0x7ebf900e372541cce7743a4286a45b107e735a354c63959238b6be5f9757a9109850005b2fafcb6007e1f1fafe1fad1885c2b1b472d2751f426cd5e93c720003d32a0fc3e3f5fcc5, 0x2dbfe010281c120a6d09ae9944f2f8025d3870b81349b0b16c01319fcd667341c8012b170a002a0fc3e3f5fc07a60519ed04ad44d6c567260e6136a304dcb5a795c0e0003d31f87c, 0x5f000fe8c0e2fc014d3e3b1da8577549de40782f8009a4d864f9074c4210a870e87400b56a95578007e202a10c8701e231289c58285f4d26d1c193681c00fc3e3f5fc809f4bc7337, 0x714fe814101534140a000299a0a0001418d5668000b2b5ab559a0a2ac05fb007f828013675bedf9068d482432a924a64b289349d9a0005009aa020000a3402001f29a1d5f4c17e40, 0x98f40018971f07e3d211757493098f4008f5b03884af210025c7c419f86c3d5cb68007f4609438d5649a046a934000f880763b548ee79bbde2cd0000a6d3e0501500b56a9541400, 0x1012d129300146a6b564984ce003e9a0312e3e349409d54b687b430da2c6c3f21315aa6121000aab5049c504d65b1d41c3b612240242000625d455cb26a6ae1ea2ca067211757493, 0xa2a3d2c521d800fa1850094e6102d1d526b557818408a258ed3e811a080002063140448310000a420408800068691f540675709526715a955723d2d2c07a006b2a0ea0e1a2c1849f, 0x31fd181c119952ec84b0580c003e0600c42571cc20d418a0cfc50240d9328a47a40a406001a8ca992100152d76b2a0523d004b8d0421eacda62062b54c343648ec0cd6540a44000, 0xb0180025399d4fed4580601c09241f916310da0a86971d83800b56a944aa594623c1c42001c4e0b56ab6caa13a2a45304f1e8025ca06baa47a065ab54a2552d2312010030025c6e, 0x9d33660067ec01fe020000a6d2f7a82a6e5b9cce99b30989f27d40a14ee8946a3af080615703278ac0301800d23ea825c7c995069020030f5aca8211b81cc5a99852e093f8859096, 0x5f01a0f08502a956351a21c14a327b2826e1701e41c0003954a2c505000ff52552ac6a09001f00e02763b5dcef783c5e6060001d79301c90004bf01000047c9b4dcb72f80bd6720a, 0x3e01e170a9f4bdeabc5f01a0f08371001218028382cca052c8400a00081067e1b080001e1722d68361000014bd27828012e0b0b426870b001c2e03c858012e3e01e170a9f4bdeabc, 0x7c059780a07112a437420cc3ea162950403515299b071100014a9e2188000857d05800d45a1501c00379c9ba0a0001d792e9f4bdea7c85c297c0683c21d8ed773bc14f27a018012e, 0x718adc87e728469cbf088000c075e46a170a05038882115c214307269515a21000180ebc05038891a763b5dcef783c9e8f67c0584018459f83c21004680c07763b5dcef783c9e8f6, 0x42040000603af020218d02a174d0742840440e8ad424d2a2b40c00371001c11758269a21000180ebc109b8800e22045d6090c015167e350798a1655be062227b3099a104b8400044, 0x3703880e308b925d3e97b9404bfa6808014903af2351b0542c1d0a084705708222860e4d2a2b42000a4c680c07763b5dcef783c99ed04ad45e86b62bd5ec9867155f0130b3041828, 0x773bc404410d28c211463da9a1802831f07e690585c020052404eb03af020400333da095a89ad8a8c4c3380a0c09b4842007a8459ed04ab1cd6ca4c04c400078bcc2200a481d7810, 0x1b2d04200014800d4a08534401000031bcdf3a8800149010180eb51b93918100052480614601c01498fc7a40d18dbc23aef763b5dc060001c0402005257806081b8800e013add8ed, 0x5aa103ec5142a956350f802322814000c61f5207c01490148020c09148e190f8844a29150a08412401bad44200a4840052084b0245238643e21128a454281d0c0818ad5351b91644, 0x52405209104101237ebfa954d10074014901426412208302192387c4225148a8503a210f88050d5080000adc6e9c45000a488404106048245238643e21128a45429090ec601237, 0x8739e22e8893a626ea8b1f4285f0a001c2e03d08400fb971143e00a480a412c9148e5abf2287400020384000773c1edc20700524052091041fa807f48e941d03ad69e576f37cea02, 0x568b401455cae192c8290ac0047182705400971f00e7f421706e2a5c9787cbb582748eaf4e0a45200039e892bb5827478af4e0a45400015248a212307e5f3071b91faff8040618e6, 0x8025c7c25101402ba18b568bb302b59808262c13a0f1aa295001322cc0200691f540af4e0d53aa9170201a8204000b05d612dd28660084d868906834012e3e0dc7cb917000a054, 0x4d26cda1900801d7060e010014908009c6e40e87c8a4a9f4bc43409811a8414073946f44a59810824458bcfa0405804020001005580100280fad20a8a65c7c03928fc2a00924649d, 0x25195134818001090075000404a32a206a59d0ecdf02002920222811a20400524044510b0240801bbb1daee77901441117bdc2cf902002920271b90028c3fafea22c02394be8e, 0x20810014945a0c6c0d0000864236582000aa558d40e000104292043981dc625721fd08451bd3d623a2bd2c52e67539dd2e802000214901010e6c475a00aa8403114422f552ac6a07, 0x10180c00a68100c00094f40800a480802eb400108a3710a105e0700802921001005d680763b5dcef02025187f0354588f0271840e3317b0410860682d109a0ca1d1a94130e1b2b2, 0x661b02400042652453090000c0107840182757312a26a0880008800581c66070003405492283c0009010841a0004524fc831b02c0006008082a090000404040200002060c0200001, 0x68030d2ae05002920404024208005bb1daee7781d161e6089c234b7801c000408524120f030040e8005bb1daee778d9683f7802944116087824ae101540e00010040810090682e97, 0x781802205748a46283081c0003068085802000101010a48190007552ac68870522c6cb41fa914e0301800080f03004200903aad000b11028d4ae100301cd2310280009030041ec1, 0x182c0e000380c0600048040c0f0800c081b8643448d4052b818c16918806000181c375135028000803004060f0101021496222c49221048d5c075113a9e5c7ead1fc3f038000803, 0x82806560080006106a00c0004a480c7e030000c107e0180009497f0100007023f4080000825a4010000412b20100004010301402000580944020001c154f2e02c00030420c1400, 0x2]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 480904 1552288 autsM_0 autsA_1 autsB_9 specs_9 [] 9 9 511 63 183 39 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1552288 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_1 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 759456) = true := by decide
private def ptags_10 : List Nat := [0x5e471000564710005e27101c00f18b, 0x568710005e6710005a671000526710, 0x5e481000564810005e2810005ea710, 0x568810005e6810005a681000526810, 0x5e491000564910005e2910005ea810, 0x568910005e6910005a691000526910, 0x5e2618005a2618005eb210005ea910, 0x5e6618005a661800526618005e4618, 0x5e4818005e2818005ea61800568618, 0x5ea818005e6818005a681800526818, 0x5a6918005e4918005e2918005a2918, 0x5e2520005a2520005eb218005e6918, 0x568520005e652000526520005e4520, 0x526720005e4720005e2720005ea520, 0x5e4920005e2920005a2920005e6720, 0x5eb220005e6920005a692000526920, 0x526628005e462800564628005e2628, 0x5ea62800568628005e6628005a6628, 0x5a682800526828005e4828005e2828, 0x5eb228005ea82800568828005e6828, 0x5a673000526730005e4730005e2730, 0x5eb238005eb230005ea730005e6730, 0x910620108906201005eb248005eb240, 0x89462010b9062010b10620109906201, 0xb9462010b1462010a94620109146201, 0x91882010ac4620109c4620109446201, 0xb9882010b1882010a98820109988201, 0xa44a20109c4a2010944a2010b488201, 0xb54a2010bd0a2010b48a2010ac4a201, 0xb48c2010ac4c20109c4c2010944c201, 0xa4a220109ca22010b54c2010bd0c201, 0xbd883010acc830109c883010ace2201, 0x9c8a3010b9ca301099ca301091ca301, 0x9c8e3010ac4e3010944e3010bd0a301, 0xbd8e3010bd0e3010b50e3010acce301, 0xbda83010ace23010a4a230109ca2301, 0xbd0c4010ba0c40109a0c4010920c401, 0xbda84010bd104010acd040109c90401, 0xba4e5010aa4e50109a4e5010924e501, 0xa4525010acce5010b48e50109c8e501, 0xbd125010acd250109c925010ac52501, 0xbda85010ace25010a4a250109ca2501, 0xba506010aa5060109a5060109250601, 0x9c926010ac526010a4526010acd0601, 0xace26010a4a260109ca26010bd12601, 0xa25070109a50701092507010bda8601, 0x9c907010a4507010ba507010aa50701, 0xacd270109c927010bd107010acd0701, 0xace27010a4a270109ca27010bd12701, 0xbd128010acd280109c928010bda8701, 0xbda88010ace28010a4a280109ca2801, 0xb5249010ace29010a4a290109ca2901, 0x240000000c000000040bda8901, 0x6c0000005c0000004400000034, 0xb40000009c0000009400000084, 0x13c0000012400000114000000c4, 0x18400000174000001640000014c, 0x1c4000001ac000001a40000019c, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x89400000774000005e4000005dc, 0x8dc000008c4000008a40000089c, 0x994000009140000090c000008ec, 0xcd400000bcc00000bc400000bb4, 0xd0c00000cfc00000ce400000cdc, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xefc00000ef400000e64]
private def c_10_0 : List Nat := [0x2d8022e1d32c5c00ac49c54785b670ee2a003718229150e1d62d178c00038572927054ce5796a2e001890cd916002b1262a1e33a2a0066b3a127b3e0559c003217c631400348b6d2, 0x2d970d1168c1922eac1d8ad9c5b00348606e2810d583b67284b5180017cd81d8b001a5182d8c0be6c209d62c1d3096c0118324562e750e37dc0652db845ce247b8c40514e0ac5ab0, 0x6945634683a871bee030385c4e328a70783b67468001d2e464783b6746800812b90d38868c80232205a070a28643001108d2a87169190034959151d9719c2b8a80184c302c5c00d2, 0x8c45460688a1b8b6002dc68d075209b8c1140e468005b8c10e2c618d000f67c2dc5cc91a36470eb162b996322a8dabcb45b00070a2654e0ae371c003385465170751e2016ac23600, 0x3b82424120004830c8068417a12002e580100ab20240061310b00a0042404020004804020040014025d008000a80828005b6f3adee680e104c85b00425d4ac498ecd0006916e3493, 0x1a1fcd4222120cea0a28818005b011ecf8126105c0e055f3141a0655150f07a2b81800170cb0984006101c0abe068418ec2003016e09040357cc20016c047c3dae9580705144ea57, 0x1808cc8740016ce43b390019ccf2d1c800ea6916c00de75c0404491199024002d808f6d20905c0c3b6733cb4060016c047b3e04984174981934b706b312e0e261c8c674131415032, 0x2e2e0c82406a54b8002d9e8c89c1b19c14670016c6c7c0301472c31b9705c2433a54460d6519c005b181b8e2503d000b67c390181eb70381538c118060dc71281e0005b6f3ae0202, 0x31c8e85c140c0dc31251414e4d19a5450002d818e87c4e0da2e0a2c01c0ab933990501043aec4628001c80c7c3c19c305c4e3040a9a5b934b8002d9f00c3676c5c14ec1b8147230, 0x5397c321826adc0a0760814006164b2cb261001341e0d2fb284e4a12210c2003e0a00c11249709a0f06a8cbeca28090c2110031d92592e0000c6e281c54e4d5531c8c1136044005b, 0x321b04e67119951e2e028000d0265090ca1c8199c0005032dc221911b2596590c8000ab708aa85006328905cc6478ac409c3601c32003220c0e11001f0500608984926e301404671, 0x5e8240028410b120800f0f9242c0011124321f26050002d818247c0285432238241454d10b0e8525e0c800b606091f00a15329805c8f16b442c2c2f18c5e19000a00c7c028641e0d, 0x2858d65e36864127c0a984521b57354dca01894228a7078a02c0069b50c2002d8641206091f06049308b0005b03048f8050a99106110785c14d1520d858b1289d4a4575e1dcb209, 0x2808347d030000c12029ec0a002d818247c028543209161b8a01668b402e5a2fa8476050016c0c19048b0246e2829c9aec76bb9de603e0142a161d0f9e0a0492b888160016c0c12, 0x87bf220fd0b3f826197fa8484190016c0aeb763b5dcef300261512783ca19137c3ce1afa7ac39f6f687bf220fd0b3f8b4197fa84841b001dd5e130c80222ce0b000b62a1d97c1200, 0x81386497110000a1a521cc7a104b840004627ab0500011121586c2693c66354b08800644e08d58202a888ac8911000b60575bb1daee779821512783ca19137c3ce1afa7ac39f6f6, 0xe159f07655a19f2208b08cbab30811020000296dd67d0c86836ec76bb9de60113c5e6f47b140c89c0e0d8d82200014b6eb3e86836ec769bcc0f83b3e444ab1419138231b2b0405d, 0x2306836eb763b46cba268cc0619302f12a315320488b15a9e4021f2a021143a003259659160000aeb3e868de602f9b038463b0a400052dbacfa224d80c341b763b4de60322706c6c, 0x220a162794d860440002918341b2c9294c992200d62795c86032000296dd67d0c86836ec769bcc0131126c0610148d866ba2e9a49a461608c744a5320488b13c804108b00800b605, 0x2d95252080000a5b759f4341b763b4de6000888c89c080d8d81c3b06088b30e94a32010001434a43986030002d815d67d0d06dd8ed378a46c335d1a49a460ca556c312000d4c96, 0x4a8c54c445a87ca88c00800b60500bacfa1a0d980c2ec769bcc89c1b1b038f86b1d9f2d710155b0d90804d800344459b4db59b7088dd5304000054e1557e102c14816b9598608810, 0x66b3cb4220016c6c390507c005b03040c80110198c21c6a860005b008c0be6c20bddaa7630880cc100016c0aeb76180de7d768683601080a444361984d745d349348cb72e31c460b, 0x2d020005b028880c6c0819138ac1b07c4e0a71b91ca2c7339dd0e9120b92a871bb0c10533c820000636040c8222e8255823138b0440003040c80916b359e5a048000c100fa70123f, 0x1d9b0a22912a3857165800400cc4baf8709a260c95029003359e5a14000b608349d80c10320043e6c0e145bee071b85c4180016cfa0608190021836089bee033385c408168ed9acf, 0x1442e19131f8b61b0e87c402c2b1e1f81000091a00c000300402000819002de7b8704401000182064041d8309c00998382200800b608349d80c10320045a095537dc02770b89c628, 0x4800b605008d8d80f060100ebc06000b62d140ecd8930b0580001028501e17063182c0046a3c5c1000004b6060408e082c8283c5506362720e3676c21d8090016c0cac498aa1512, 0x3025f0180b04010f911824005b0280412064e2b018ed053b00ed5361843edf70041c227710b124e472b99cee8748912a378bb0cf2530c000b60604b7dc06070b89c6100b271580c, 0xc40858270807206180016c240811b7dc0600838492207127012b45915c30007194412000302410ac0b0b092233002000012d9341e6c1829d4a500b0000c1608020462a89c481000, 0x15354501b0b834005b04061740d0e025bcdf70181c4e104800b6010f86174087b888405508208c2466aacc88a4541c02ab726035980d002d164571100030ba04074a5190f8001012, 0x25a5c1c00008210611288281a002d82036642f8c012000096c100906871bc60080805aaa138611c25660384c5e318bc1000048201a1c080b4402b0eac030002d8041208110802061, 0xb8390611022fc1c000280410090b868280207119449a2810c0e7131104eeb31094d160e00014025b11034821b0a05d9ab0550ec1c0e0000410052f868ae6a07808824338a954c34, 0x416c04040397c603675bb1da040016c100501028a2367b888be460d0113a77281593e04000040a083220c220d0106844772b15d6610429108e9f010003c21448400001040141214, 0x325088475681800321a2580c0001018080004014020e0101174120397c340f16124e250279214aad23008005b0701174021801d4a46268cd24070003808ba0110c624a4881c0001, 0x531116a452a27806002d8080c09560595404360c18c4a0ca940e0001014025b0d01808ac0a05c76cd03000085b0101860712829466350b13d2c040001004930b0b092712813d4aa6, 0x31b006030016c600353a94a0030016c0403030255816360c0669222298624a4a80c00020080c0c093cac42a030016c0a020302558040b1b060aa5b81c26c70593d4e9b1980d2a31, 0x10020249804000101808180100004b6031b01000010182802000182106030000c1001088040002]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 946323 759456 autsM_0 autsA_0 autsB_10 specs_10 [] 9 9 511 63 171 39 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 759456 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_0 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 774048) = true := by decide
private def ptags_11 : List Nat := [0x5e4710005a471000564710005e2710, 0x5a4810005e281000568710005e6710, 0x5e2910005e681000526810005e4810, 0x5e691000526910005e491000564910, 0x5a261800569310005eb210005ab210, 0x568618005e661800564618005e2618, 0x5a291800564818005e2818005a2818, 0x5e4918005a491800564918005e2918, 0x569318005eb218005ab218005e6918, 0x5e4520005e2520005a2520005eb318, 0x5e2720005a272000568520005e6520, 0x5e4920005e2920005a2920005e4720, 0x5e2628005a2628005eb32000569320, 0x5e6628005e4628005a462800564628, 0x568828005e6828005e2828005a2828, 0x5eb32800569328005eb228005ab228, 0x5ab23000568730005e2730005a2730, 0x5eb238005eb33000569330005eb230, 0x5eb340005eb240005eb33800569338, 0x890620100569348005eb248005ab248, 0xb9062010b1062010a90620109106201, 0xb9462010b1462010a94620108946201, 0xb4c62010ac4620109c4620109446201, 0xbd882010b9882010a9882010bd86201, 0xbd8a2010ac4a20109c4a2010944a201, 0xb4cc2010ac4c20109c4c2010944c201, 0xbda82010a4a220109ca22010bd8c201, 0xb9ca301091ca3010bd8830109c88301, 0x9c8e3010ac4e3010bd8a3010b4ca301, 0xbda83010a4a230109ca23010a48e301, 0xbd8c4010ba0c4010b20c4010920c401, 0xbda84010b4d04010a49040109c90401, 0xb4ce5010ba4e5010b24e5010aa4e501, 0x9ca25010bd925010ac525010bd8e501, 0xaa5060108a506010bda85010a4a2501, 0xac526010bd906010ba506010b250601, 0xbda86010a4a260109ca26010bd92601, 0xaa5070109a507010925070108a50701, 0xb4d070109c907010ba507010b250701, 0xbd928010ac528010a4a27010bd92701, 0xa4a290109ca29010a4a280109ca2801, 0x240000000c000000040bda8901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xcc000000bc000000a400000094, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x1b4000001a4000001940000017c, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x674000005e4000005dc000005d4, 0x6c4000006bc0000069c00000684, 0x8a40000089c0000089400000774, 0x90c000008ec000008dc000008c4, 0xcd400000bb40000099400000914, 0xdd400000d0c00000cfc00000ce4, 0xdf400000dec00000de400000ddc, 0xe3c00000e3400000e2400000e0c, 0xe6c00000e6400000e5c00000e4c, 0xebc00000ea400000e8c00000e7c, 0xf0400000efc00000ef400000ec4, 0xf2c00000f1c00000f1400000f0c, 0xf4c00000f4400000f3c00000f34, 0xf6c00000f6400000f5c00000f54, 0xf8c00000f8400000f7c00000f74, 0xfbc00000fac00000fa400000f9c, 0xfe400000fd400000fcc00000fc4, 0xfec]
private def c_11_0 : List Nat := [0x1b8a8772dc5c246e001a8d6138b800ec223b800ec77121d800fc7ec5800b761b11aade6fb91051289c50dd15000682a1d47450001c0a0651b13000b04e2f41c48002e158990482, 0x210d040835f8005827419c0408200165845900140aab85cae976bc81c022c607b1b8dc005c2e4a0ba5daf1f6bd7caf97e6e00140aa8289180c00037180b67611980011708848c060, 0x8849206c099988c474a24c882200354b6673b08846163c24c301600454a0555c2e574bb372f20a605ec1d7d0960304b2c21196d84002815570b95d2ed79178504904bf61000be54, 0x131e84c001d09c687b398022b170908c011528154b05413818011561058471708848d8132d094e6020327804008a954a0168b848226c09998b4172f89cc02c1120d462111801aa0d, 0x1196c2c77372f0f026300920e5a84a78366b50a88140a002dd2a8b2815570b95d2ed7abe60304b26a3583c265b0d8793e1b0028c1e0f00291c86a3583c1e008542d3c00399c86639, 0x30283c232d858ee6e1341e121b010016eb85cc1610502aae916955daf57cc060966181b852097e0e049ed34420d8022ab85c954a006302e846bb0b2f03c008aae17255282e97606, 0x282b1c0ae70b8dc4500029a2714133158cc76432998cd0f090a000120f8c71708848ba2400160e43d31c5c24240033cc21e0006c04165406c00020b29c3600012982c008a954a002, 0x8848ba590005484702b800051508848a66c2c174261434188d2381c0022a156a29a2e11091a4be142b94c66c568319a24116349a61d17274a6008ab1590c72a8022aa653aa152aa, 0x170022a16011418ac62ab2998cd0f0e0c63e1ea287e590e8b90e2a0e148e2251c0010e83170b1002e0045404161c18d143f313158c572c1c0b22c02850f884159640024442247e63, 0x5499cc635170022a020b1418ac62ab2998cd0f0e0d517318f87a57450fc5c58380900a2c0a210f82b120022a1601140711731b158c55653319a1e1f0f5143f0e8b90e2a0e148e225, 0x77bb84400533ddceec753a1d221004554ca7542a47011091b026666b35c34174707442225185c00028a890a06323221123f290003715338b924932311800c4309a8d6651704c7000, 0xb1418ac61235870d729044241736174b05409870322f31264b229158ecfe1300455acd70d2994ea8548e022123604c2e5c11074b2170007032a02c8022aa653aa15238733d84421, 0x120022a020b3d9eee673b24aa730b83cd4241486816263806428053d270562400070f630148022a16013d9eee673b24aa730b960be1a18070480047268841c000d0ae170006e2a02, 0x84c18770362b1d90c97f40414007e45a003b81b7978e75dae172ba1d80205041d8014cf773be1f638003bde0290006c48a91c09001150105836f67bb99cec92aaa958af580916251, 0x10bb852ef7bb9c145220039e26f2cc38121c4719c5c47490b8010f8816400040720d343a280f88088200002c582a09ca0401f220a4006218dda0d4314001157b398149e5339dee38, 0x19124bc7522061282500190d2361c8022a020b3d9ee1a73085dcef7385592553982056003da38662c07214c82b20820f408000cc728f1980036a92314110891f91800020dc55ccf6, 0x773ddceef170688cc90e0acaa20070a838000b0084a73150002ea62f960581a418cc6085321e42203128012c5137a38f64e071607211128d47a8c2f228782a3f04400812b094da74, 0xd8004013010703c2200455ccf610bb9dee753314a0c76432596226619d9c240f07801111a89000131208000130e070011501399ec2177091de1c09088a4530e0022a020b399ec21, 0x773bc3ca90b9cc4c142c0651e8d0487e1c14000ec409e20800731509c247600190e005061c80054027b8e00022120b87632000a804241c0b800138abd8540009c55cc240008836a9, 0x413c57e040c8001c040200008094d010000a09c55dc130009004e70a00054021208414000e04c401b20818570c870180115050500c232d9da190d030022a0a7b3994ca773bdc42a8, 0x2401416984b9349c4f5281400ef07bb43cb70087c181d2a030000c51b90206a06001da0c06001bec441a68741f00379aa420097c020076b11862d0f09d061e003b45ec30f0021429, 0x138e8f60c0005d4c042f8b04e700d0cd0a64018100013103bc160009880520700018441b050e02802098ec8205028014ca7542a958af5805e18b10cc3c18825f9ec344b1d01ce06a, 0x885c1b7e82000051108014141c0080e0b170183808038014cfc0b81010402f8944e08003c9e90f79820001753010df1106020120f020014c1a2c0307488449407e0f000dc7c50, 0x54b598ad863b6590da65b6d98dc673759e0d1b80400452bb54ceed06a401a00168c1341300160a82813a2112501f840001e008383a5400801da1e0f804020004b91ca0900421cc09, 0x8280402005329d50097390002f53cad820fc0189c685f00800800f53034f62c19a14c8030180188c57fc218eab56b215ecb5833164ce59b3d68b50800002e45329d50100d04cbe15, 0x10e1f00200014441b05080280b010e03804020000e14013a80e00038e02ce90380048020a3a00e000081a1e060000c39110180002053780c00071c02c0a0a100b810321c8040200, 0x8100a0a010c8100100258a26f75c15f40c0684434583803824082f0249a8c059307a7d450c4787e04001028c25131360b002450e3604800de441aa45285626861027521820002a, 0x18187007]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 946323 774048 autsM_0 autsA_0 autsB_11 specs_11 [] 9 9 511 63 160 31 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 774048 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_0 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 1566640) = true := by decide
private def ptags_12 : List Nat := [0x566710005e471000564710005e2710, 0x5ec710005aa710005a8710005e6710, 0x526810005e481000524810005e2810, 0x5e2910005a2910005ec810005a8810, 0x5aa910005a89100052691000524910, 0x569310005e921000569210005ed110, 0x5a2618005ed410005ab410005e9310, 0x526618005e461800524618005e2618, 0x5ec618005aa618005a8618005e6618, 0x5e481800564818005e2818005a2818, 0x5e2918005a2918005aa81800526818, 0x5e691800526918005e491800524918, 0x569218005ed118005aa918005a8918, 0x5ab418005e931800569318005e9218, 0x5a8520005e2520005a2520005ed418, 0x5e2920005a2920005a2720005ec520, 0x5a2628005e9320005e9220005ed120, 0x5aa628005a862800566628005e2628, 0x56482800524828005e2828005ec628, 0x5a8828005e68280056682800526828, 0x569228005ed128005ec828005aa828, 0x5ab428005e932800569328005e9228, 0x5ed13000564730005a2730005ed428, 0x5e933000569330005e923000569230, 0x569338005e923800569238005ed138, 0x5ed140005ed438005ab438005e9338, 0x5ed148005ed440005ab440005e9340, 0x5e934800569348005e924800569248, 0xa10620108906201005ed448005ab448, 0xa146201089462010b9062010b106201, 0x9c46201094462010b9462010b146201, 0xb4c62010b4862010ac462010a446201, 0xb9882010b188201089882010bd46201, 0xbd4a2010b4ca2010ac4a2010a44a201, 0xac4c2010a44c20109c4c2010944c201, 0x99ca3010b4e420109ca22010bd4c201, 0xbd4a3010b9ca3010b1ca3010a1ca301, 0xb4ce3010b48e3010ac4e30109c4e301, 0xb20c4010b4e430109ca23010bd4e301, 0x9a4e5010924e5010b4e44010ba0c401, 0xb48e5010ba4e5010b24e5010a24e501, 0xbd525010a4525010bd4e5010b4ce501, 0x9a506010925060108a506010b4e4501, 0xba506010b2506010aa506010a250601, 0xb4e460109ca26010a4526010a450601, 0xa25070109a507010925070108a50701, 0x9c507010ba507010b2507010aa50701, 0xb4d07010b4907010ac507010a450701, 0xbd527010b4d27010b4927010bd50701, 0xbd52801094528010b4e470109ca2701, 0xb4e490109ca29010b4e480109ca2801, 0x34000000240000000c00000004, 0x11400000064000000540000003c, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x334000001d4000001cc000001b4, 0x5740000056c0000056400000554, 0x684000006740000059c00000594, 0x774000006c4000006bc0000069c, 0x7bc000007ac0000079400000784, 0x8b4000008a40000089c00000894, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xabc00000ab400000a5400000a44, 0xbb400000aec00000adc00000ac4, 0xcfc00000cf400000ce400000cd4, 0xdec00000de400000dd400000d0c, 0xefc00000ef4]
private def c_12_0 : List Nat := [0x711cc38e3721d5ca14732a0d81400334e673003b117110044528940044868354a250009a4d8cc7094890006c374a444007238aa220002c16574505c43d986d372a21e00379c1510f, 0x19c34f4938700c4aa45f92c96002a159525400352142b28000aa575485000592c43e20b8280519ae44723e140f078002c174439000190c2219a002c96128741e2708f1122384ee86, 0x250a6e142a189a1826801c286470589a0049288624b000e46a374d8e4000f0a24944502a252204b5c2399a7d158ce1a7a49c380a25602949a0f0003d24a22805129105c390fa2b, 0x2d9208cb409000e64b2694d0a12470442e135d330a451379c19011000c42675400f46e760980096190914062131a9d4223f658480031099d4fe3d1a9d86a005d330a451369b99050, 0x2685c06851d04cda6e16a5c62ba28ab990480720c26006127d6c723893016c8098018ca14892c24ba619bce02f54240a2ae5c96c90465a048004b631c8e231542605ea05b9395cb9, 0x1d83c00381a0d936090003d223902b51c0e17ac12141109004f4050000412bb00800a61449289429118848004016040ec110003d223950844247a4984c0a8e028002239499e8e64b, 0xb000241300a14e6091c82126991d81cfcce67b41a24569274950369ad604ff8084000f5824282001008002e1b0ca3c2600048e4f476079cc76854084424000d058308f08801c0e1, 0x4280daad63e35db0190bb65266101801168a1006400730b3399ed00ba4c06617f3d9ff097bc0030f87ec19f3057d3f1f603004220e1800058a63b22a1d3a4f2502d92170023d1c15, 0x48027309a161218018260ab55ec18fc96022f12a2905800240102858060b018002413048e40a080aa4d32734281c767e6733da04568a75a44a05839a6ca5e9a416000904c7273, 0x18000a1209804e610010f8ea832d0891602000142003090042685781cdfe0b77809dced0220c747912c007eaf01000881c3c810007304b55ac7e4b35c08d862b64048b449ec3c02, 0x158955e040000922103e9cd9ccf68345a47401814c23e69a4c4c1d4e908869e0a001a8ec8242802123d004001d1609960120002c061308a2020000100d280b01000b05405800b214, 0x71185c60400009220b01a99469302bc8662c799e5e80743048000248840fa7301815d6047139dc6e830ba526a3750b0080001244207d3980c0a147fc26001883414247a49820f204, 0x9220300840fa0b02a4d46a61601e1686860500e003b2103a160000922103a00c02041e1f4ea830e054000248840e80300810784221a782400012442005399f59ccf023c5a012, 0x28e41299040000466311918c050000808040018cca6763010000202008009101840e801020f024054581c8e844ea0d380e02000bc605981c0012012440601081f40a150b01c1005, 0x81207588400c0d5d0340075418902000020ec80a3070000405763c5e47755208823a1f8254413088187c76421f8f2be120a95e090001004ec411dcfa3a1c8254499330240004, 0x65848006c392c8200002025d8bb06898ee0e0028d764a06800100202811d88278aa9e4093b9f41c13089d9080d3f040d80651b10a6324902400ec412a9e2f23b838ec840681d160d, 0x4e1244679490180e0003c44260a3b3b1044009030000788bb01c10090b028ad050b9343010ab1140c050000e0e080515a1216445d8cc182683eab448281400371c19814002c8dc70, 0x4110014031da9c180039050140002014040976209760d05038d013089d9328c431053823241d524060480008a30680d0a0a00014080204bb104078884c228c051e8ec99208317668, 0x365b6da060001007019e0261642350ee450480010ec03825089d09830fa0700011d88278b39e42667a4da0034283000040282012ec41100240c5302cf01146174beb30480012ec, 0x398240004028200e0149a8d4c0a059e026110b210eed56b1f8b8d76c0301a0e569b15e10068000805359a982100001408dc6eb781c2e6389c50c107000f6df070000e5c30179680d, 0x510ac0400048200e0202810029351a98e640059061a7808828661d871d51a2603305244828a70020004814080803a98167808a8c1401399014e936ab58fcd707360180a00024020d, 0x3c004000109804000803804067808808b8064680400080481c1e731db89c6033c0450c772d070909203000100704810040f398edd6777138dcee874ba880bb2080cf0834e018a492, 0x20081408a600800020300800020b010000208]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 946323 1566640 autsM_0 autsA_0 autsB_12 specs_12 [] 9 9 511 63 120 30 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1566640 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_0 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 1567520) = true := by decide
private def ptags_13 : List Nat := [0x5e6710005e4710005a4710005e2710, 0x5e6810005e4810005a4810005e2810, 0x5e6910005e4910005a4910005e2910, 0x5e2618005e931000569310005ed210, 0x5e4818005e2818005e6618005e4618, 0x5ed218005e6918005e4918005e2918, 0x5e4520005e2520005e931800569318, 0x5e4720005e2720005e8520005e6520, 0x5e6920005e4920005e2920005e6720, 0x5e2828005e6628005e4628005e2628, 0x569328005ed228005e6828005e4828, 0x5e4730005e2730005ed428005e9328, 0x5ed430005e9330005ed230005e6730, 0x5e9348005ed248005e9338005ed238, 0x89462010b90620108906201005ed448, 0xb988201091882010b4462010b946201, 0x9ca22010b44c2010a44c2010b44a201, 0x9c883010b4e22010aca22010a4a2201, 0x9ca230109c8e3010b44e3010b9ca301, 0xba0c4010b4e23010aca23010a4a2301, 0x924e5010a4a240109c9040109c8c401, 0xb4d250109c925010b4525010ba4e501, 0xb4e25010aca25010a4a250109ca2501, 0xb4526010ba506010925060108a50601, 0xa4a260109ca26010a49260109c92601, 0xba507010b250701092507010b4e2601, 0xa4a270109ca270109c9270109c90701, 0x9ca290109ca280109c928010b4e2701, 0xc000000040b4e29010a4a2901, 0x540000003c0000003400000024, 0x554000003340000011400000064, 0x894000007740000056c00000564, 0x9a400000994000008b4000008a4, 0x9f4000009e4000009cc000009b4, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xdd400000bb400000aec00000adc, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef400000ee4]
private def c_13_0 : List Nat := [0x106364332c00a01b7c0e061c1e0600595a5b2c1e00a01b1e7c7d5a7e2b291f4168020622672d3706007071382d002d2e1e5c531b1e004445460e0e00737b3aa0, 0x3b44000944450f4400463716233b534600530944450f530072940c4453000b23163b4600380e8393010568380003076838003b402c187a4f3c1225632e003b40, 0x3c00462d44093a224503070d50470c6133643c1549252741572b3a003c3e2518493c002d3b4015184f1217614500733a3a00097a7b15223b0900440e7a7b1522, 0x39463d402c187a4f3e0e12023c634a552f020039383a3f033c494600062e383a273f39003c3b070d0b502d09470c6133276257392b58270016182d4509150d3e, 0x2000440e9d3a003b40113900a0223e940e21000238553d30145f200039023a38203d140200a0555f20351f6d213151200002393a3e3f3a00a0222d160b3d3e00, 0x60016394520003a160b3b1600a0061b221e2d2b375606003a022739070b505426060002200639383a070d0b502d322609431e250200022021393a0703504911, 0x283b93070e0200a00227341f020002270f3940332f34006364333300010e070d50472f0f4243340f006b6c362700023a0621162d0920070d50470c6a0449113c, 0x320d4306007c1e0e2b0d413400a01b1f7c7d7e2e00a00205061b1e1c2b5c2a1d521400392e0600050e0d47086f281e412b050093050500a00602556814291e1b, 0x8f7586768710885f130400a0020655011f3940332f1400a07a7f8393101f1350040004830101000e0d0347270469085f2f3343320400145f682e0634257f330e, 0x70500024c4d4e19040002043a0616202d5e660d0903470c6e08501132494334250200a021221b2d1e372b560600a0020655013d1804147e848e277d354a7485, 0x340822073b0600061e2b2d56370800a0023a1b08942d8206373b40722517805d4c810600a01b3a09063b07080002154c4d1a0700a01b0d055025334332060005, 0xa055681b1e1c2b295c1d2a520700023a06072d370b723d1708232448060002063a072d0b3d3772174c402c1032600800a0063a22073d490b0366270f0700a006, 0xf0100065568050500a0940e9e9509969f0b971350981099339a329b43609c0a0900a006949e95969f1f13680b00024c4d1a09000804a075080004a074080006, 0x4a008092e1f277e838e7d0e907603913d9210135f0a0094090900a00406959e0e09969f971f9855991b9a1e9b2b9c41560a090009940e3b0503012709000601, 0x260400010655020003040702013b402c0a32306531124b01000804a0097e83848e7d0e90857691869287898a8b8c8d0a0503030007043b40100a00070a070006, 0x10203790100050402780200040802770500040876020004010228010001066801000407021e34402c]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 946323 1567520 autsM_0 autsA_0 autsB_13 specs_13 [] 8 8 255 63 97 27 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1567520 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_0 hmB_13 chk_13
private def autsB_14 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_14 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_14 : autsB_14.all (isAutWord 7 522400) = true := by decide
private def ptags_14 : List Nat := [0x564910005e4810005e4710005e2710, 0x5a9310005ab210005e4910005a4910, 0x5e2818005aa618005e2618005e9310, 0x5e4918005a491800564918005e2918, 0x564520005e2520005a9318005ab218, 0x5e4920005a492000564920005e2720, 0x5aa628005a462800564628005e2628, 0x5e2730005a9328005ab228005e2828, 0x8906201005e9348005a9348005ab248, 0xb9062010b1062010a90620109106201, 0xac46201094462010b9462010b146201, 0xbd4a2010b44a2010b9882010b446201, 0x9ca22010bd8c2010bd4c2010bd8a201, 0xbd483010ad222010ace22010a4a2201, 0xa4a230109ca23010b9ca301091ca301, 0xba0c4010920c4010ad223010ace2301, 0xbd525010ba4e5010924e5010bd8c401, 0xace25010a4a250109ca25010bd92501, 0xbd926010bd526010ba506010ad22501, 0xace29010a4a290109ca290109250701, 0x240000000c000000040ad22901, 0x6c00000064000000540000003c, 0x334000001140000009400000084, 0x794000007840000077400000554, 0x9a400000994000007bc000007ac, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xcd400000bcc00000bc400000bb4, 0xd0c00000cfc00000ce400000cdc, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xe8c00000e7c00000e6c00000e64, 0xe94]
private def c_14_0 : List Nat := [0x7082f0800081e48491f080046471f0800120734350807003637081200113b3c2b122d0736370811002c112d073435081100113d3e1211002c363711082d2c, 0x3f171441380b0b003435091d00433a0d1900121d19134013001f13522413005c5d131f006d1212006e7011526f087172127312006d115253546e6f7455575612, 0x5a054c0f04160e2605004b441c0f00111907310b1d0239425a050f450b00061810280f0005170f270500120729115231191520401d0c03024d0645214b441a, 0x4c2109001211526261605f135354555619056465666768696a6b092a0c0d0a4a05001d026c09001211195258591520400b2e1d02034d0605391e440436370905, 0x7d0404005051230b0032301c09001d7d060600433a100d4e4f230300121152767778797a7b7c15202e401d03027d067e7f8039813f09452150512202001e1b44, 0x102080100015d0200025b5c5e637513191520012e0100121107625261605f1305767778797a7b7c0203433a0c0a40063133090b0425184e4f230200]
private def chunks_14 : List Nat := c_14_0
private theorem chk_14 : checkSymLeaf 946323 522400 autsM_0 autsA_0 autsB_14 specs_14 [] 8 8 255 63 37 35 ptags_14 chunks_14 = true := by decide +kernel
private theorem solve_14 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 522400 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_14 hmM_0 hmA_0 hmB_14 chk_14

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_14 G hModel
