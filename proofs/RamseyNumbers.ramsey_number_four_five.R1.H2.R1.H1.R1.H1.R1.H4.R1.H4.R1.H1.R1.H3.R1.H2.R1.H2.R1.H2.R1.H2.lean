import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[5,4,6,3,1,0,2]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 366512) = true := by decide
private def ptags_0 : List Nat := [0x526710005e47100056471000524710, 0x5e2810005e8710005a671000566710, 0x526810005e48100056481000524810, 0x5e881000568810005a681000566810, 0x5e49100056491000524910005e2910, 0x5e8910005a69100056691000526910, 0x5a261800569310005e921000569210, 0x5e46180056461800524618005e2618, 0x568618005a66180056661800526618, 0x524818005e2818005a2818005e8618, 0x56681800526818005e481800564818, 0x5a2918005e881800568818005a6818, 0x5e49180056491800524918005e2918, 0x568918005a69180056691800526918, 0x569318005e921800569218005e8918, 0x56452000524520005e2520005a2520, 0x5a65200056652000526520005e4520, 0x5e2720005a2720005e852000568520, 0x526720005e47200056472000524720, 0x5e872000568720005a672000566720, 0x56492000524920005e2920005a2920, 0x5a69200056692000526920005e4920, 0x5e922000569220005e892000568920, 0x524628005e2628005a262800569320, 0x56662800526628005e462800564628, 0x5a2828005e862800568628005a6628, 0x5e48280056482800524828005e2828, 0x568828005a68280056682800526828, 0x569328005e922800569228005e8828, 0x56473000524730005e2730005a2730, 0x5a67300056673000526730005e4730, 0x5e923000569230005e873000568730, 0x569338005e92380056923800569330, 0x56924800569340005e924000569240, 0x91062010890620100569348005e9248, 0xb9062010a9062010a10620109906201, 0xa146201099462010914620108946201, 0x94462010b9462010b1462010a946201, 0xb4862010ac462010a44620109c46201, 0x9988201091882010bd462010b506201, 0xb9882010b1882010a9882010a188201, 0xbd482010b5082010bcc82010b488201, 0xac4a2010a44a20109c4a2010944a201, 0xb50a2010bcca2010b48a20109c8a201, 0x944c2010bd8a2010bd4a2010b54a201, 0x9c8c2010ac4c2010a44c20109c4c201, 0xbd4c2010b50c2010bccc2010b48c201, 0xb48830109c883010bdaa20109ca2201, 0xbd483010b5483010b5083010bcc8301, 0xa1ca301099ca301091ca3010bd88301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xb54a3010b50a3010bcca3010b48a301, 0xa44e30109c4e3010bd8a3010bd4a301, 0xbd4e3010b50e3010bcce3010ac4e301, 0x920c4010bdaa30109ca23010bd8e301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbccc4010b48c40109c8c4010ba0c401, 0xbd8c4010bd4c4010b54c4010b50c401, 0xb5504010b5104010bcd040109c90401, 0x8a4e5010bdaa4010bd904010bd50401, 0xaa4e5010a24e50109a4e5010924e501, 0x9c8e5010ac4e5010ba4e5010b24e501, 0xb54e5010b50e5010bcce5010b48e501, 0xac525010a4525010bd8e5010bd4e501, 0xb5125010bcd25010b49250109c92501, 0x9ca25010bd925010bd525010b552501, 0xa25060109a50601092506010bdaa501, 0x94506010ba506010b2506010aa50601, 0xb49060109c906010ac506010a450601, 0xbd506010b5506010b5106010bcd0601, 0xac5260109c52601094526010bd90601, 0xb5126010bcd26010b49260109c92601, 0xbdaa60109ca26010bd526010b552601, 0xa25070109a507010925070108a50701, 0x9c507010ba507010b2507010aa50701, 0xbcd07010b49070109c907010a450701, 0x94527010bd507010b5507010b510701, 0xb49270109c927010ac527010a452701, 0x9ca27010bd927010b5127010bcd2701, 0xac528010a45280109c528010bdaa701, 0xb5128010bcd28010b49280109c92801, 0x9ca29010bdaa80109ca28010b552801, 0x240000000c000000040bdaa901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xc4000000bc000000a400000094, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1d4000001cc000001b4000001a4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x674000005e4000005d4000005bc, 0x6c4000006bc0000069c00000684, 0x7a4000007940000078400000774, 0x89c00000894000007bc000007ac, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xabc00000ab400000a5400000a44, 0xbb400000aec00000adc00000ac4, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xd0c00000cfc00000ce400000cdc, 0xdec00000de400000dd4]
private def c_0_0 : List Nat := [0x22f159e00566b55b0056ab75a0022eb99d0022ebb9c00566cf99005670f8c0059aeb7db28461f2b3b564008bccd64625208a402200c65644e690425eca0045da29400a5595168b, 0x204b9247a0f44c10002d971cfa40043dc255d1801108991688008543463420045de2f3780059957a00062f3d9fcad2f134ec6542a54c0052e994b0022e994c0022e974b00567299f, 0x8e17b4b26a0e99064879bef36353e34f4a00983f8f9a60021e2ae1d0e8810f36e3a74aa12813261a5001dcf52ed28034287a3689e7a3d215548e708020289450aac5e2e34b2da283, 0xa1099a6da3a8796d420022d6d760f5dd300f000234287a3689e60f4a698d3665582000e96e0bd2ecb08051068c9707898a1d3000200f5e03c008b86a1f43229268128e18a9487d9a, 0x96d7b0f5dae568398869148d2e1a100117228e14948035a03e820045c8a490dd05e929a1438ba8d79d28205e698549a829765b6c06835e83cbcb07dd080c0800251e635852c1f617, 0x5ea602e3a1da6c1b278588cf4c16f1334a000a02e4d790022ceb3c421f00d365d2f4a41470c98176600680bc9479bec7342a1000112292682f5784a20de639a097a84fba08011675, 0x4a2f41e5ea12c2cd3d7f3e509a51f1b1c3a6004ba5e0ed2801680f078011608914921ba0bd5e12941d2c70a4a470de5680fa080117a04a1796142b33d5941cad572bb5e24291c379, 0x6b696a21c700104776c378785d60e9c008b91491e70c411de7b3629291c21405c2b4c008e4d8eb360022e82089149341a6bc9487d1c2f50960feb359800a470de6f20045e82f578, 0x6d5de6c0045e82f5784a4924408a0d9b1cbd0797a84b0414f66c063ad7abb5cad07062db6b0f0100045d9a8208914921ba04a6987289658f948e1739a4178d8551b4f425b2df1c1e, 0xad12f1166628704ce09b001163d28c26046bb30016e0f05508000886e82f5784a505e63965cd8beb70780a6c00414d84a39860bd42854392660e926504008bbd5e196d82f8e87976, 0x401a1bd0c278e65acb3b598008b2f9787ae07338cd05b6f09596763f4b71c00633c4768965bce187eb3001160886e82f5784a4d8f283798e5130a42d08ec5f96d7b0e97ae80eb89f, 0x5b4701f421294a4c900a21c010dd0250bf6693225e78e65895430c438be5c4c74ba8aa87001d8fd3c50c309850438b9d2ea2d8bd898e0022f405f86a510b6635c25e85e1ee39c0e6, 0x6921c008bd00210f498e17dec76af61f315dcbd72b41dc46586051ca348bc6870020008b04437417abc2516d76a12004b778548c42da193ccfc7a6b470008b04437417abc2526c87, 0x75976cc0045e81285f9b0ec4a1d6d569303cae26eba13af1d9ec3979c305e2b98212660aa0c9a82004597d9676af61f315dcbd72b588cb6510f1c70438a3360017838d28e000d026, 0x22f405e4a470383e6db29c2c51c1d4d304929471c0045c90bc3bb30719475c3e231231c543f1627c500117242f56930daae0f2ba9baf04ceaf5650dc474885c7ca451158b5cee4, 0x4ceae151dd09e9d7270768400142a27f560011c2c562d75ea8003a6da6f50c1d4974a81350a7c3da90026582162ec7d427a9ccdd07a90008c6f1fd4001c8c111e9c008b1f121fda6, 0x5c3e680052384170a9307804036d36079660022c11a04a506485e5862b1d5ab3570755d6dd78eaf57de9948e7d3e87525d2b94543480f6ae82001d36e48a473ea74e5d2ba843daa, 0x9c6d002591c2843424cc482d8ea382cd2970400340685803a4e063d3ef1c0045a53417abc03c2776bbada683b6d08646b50b46e3e39295e5e6778d80117661f32d2e4801cd24c52, 0xb55aca4900d2a4c4404fd04010f959da3600aca2ced1bb459cec00aca2ced36af076bb5aae46c01590c86d7a11006801175bed94230f959d8100045e81297abc02282b65bdd81f77, 0x71bc4a8d678b51a0078b18698e00101e2c6badf400142a8d12175003cd9039b2802b2114daf5303a100d1909f8501052fa9851c1c6f58ab881420022eb27608a4559670eda19769, 0x46802b28b8d844ed412fcd83b5aae576bd5fb050834b2b2806fb8e46c99b8891a202c90cb114ac604064c11a0057a98876300586c563b1000221a5f2c8126ba3ccd084f7d4c1bc43, 0x565168d040456f245e040313f79bfcd2072f32dfc273ad6abd5caee840159a0cd83a98100d0550aa1002b28b040456ea28da3648e18c2f0a4180d3cdfebd039787c0484bea606e, 0xa245ca2236045c0086064ba8400aca2d1a0808add44bda149179a108060a50c7981c09a96b6ae085e48d9c39686c9d5ac00459458a37d3c9cba2d75eac015918a60682a85498efa9, 0xed96b401ae5f6bb5eafd822f62b208054dc6b002b28b04045ac1a5e2dd45419b594038e2facafa1d4d9d97c8d2958c08fa21d0a2e890acde2e0045c3100dc710a8d6da868da4e0e, 0x2885d4ab1571014a00acb591a0808aded6f08baf0217d79cfc0e697b5f4015908af034bdd1056917d001d8bef68b802b28bb3bc2d56978002b28b4682022b75135834bca097e6cb2, 0xb4100ea8c4fea5e70c0387a773d2893d84a50056434bd0a96742de6407b5200ac82022bc0d35a4524beadd445e52e85e6c81c62936db0e29401590d2f40e049ce84015945af51504, 0x7b2b0ce7122b791a0045d641011512dd1ad6bea94ed177b2b2cf68b4daad96db74eede40311b1b8080056552403127e7600aca2efad64682022b75149244bc080694a915659d521c, 0xb75b2dad6000211ad64680117596b1da2ef6b39ced0a9b7da6d56bb65badad60022eb2115b5d900679198d4b7abc5dd342510b39ac00acc0e10aa3905a0ca50056410a25b9da3717, 0x9dad901235a18e10aa395f4fda902bd0271a850c4146a6737e50212ca38fc000418c22f263858430d470287edcd4801f4fd02df400760eb2e7600aca2ecf68b4da8ce735b2a6df6b, 0x22eb27ebd5e0228d041c8e7091eb7d35a95b284ed362f0fdfa391db99c04f94369805d169a9d2e60056500259b48cc7a9d48004a21676a4008bacdde77766f802b2114682122d6, 0x250f4bce372a02c600ac9d9ad3b65a69363b1e369cc002fb59ac00aca3410113f5eaf0e6d5b7f529a3f002b37abc045bfa95b1da6d8e1c8ee18981780a66fd386a401593397d6dab, 0x99eace46a84ac87a5e0c069471e942f42e840749cfc008563894824f86812b2941d11501d5802b28b73504bf3bad572bb5eafd826c764c59035625f2c8a4723a116c78e7d01a7afe, 0xc802b23b849c8e845470697aaea085e0f021a58c0103808d28200aca499acc0d0711c9b1e4cc0159561c8e90846801175904234fca25b9d9cd412fcda769bb1880690a150a68f0d, 0xae576bc757cbd5063780c2f442b942880159459fa4808512dd788d2f424e47422ccec71c65b499d5a4d88eb83aaea3abc070c9d650f50c6a032000caf0341056c5418190006436ad, 0x9217944ad472688a1c73b28eb87cc6232e52cb43f282751002b2083a420fd242f0ef149266b19990d91070043c380e5ab283aa0e7aad0056517083f490bc1908c7196d2675693423, 0xbba681ead998ef1c398c33250213bc8d44003f0205e708c460015908a692f340a4cc008bac86422a2041d2117abc5daee9a079fa44f68184c2cf15780d5a0045d64107484064227e, 0x2432eb40045809fa0324292b80045d6545090c844fd24bd17af0b6bb5dd35338c6399202ad000763c6d460008bacaa6f45ebc5d81f774d2b4008bac864227e041d2117abc2896d76, 0x9c3c10a2394242324bd17af0b6bb182ef238526a682115369ee0045d6432113f491450956d6a44f609bc4055c01b25ee97bd17af176bba6a30a20056516a20c9fab567b4572f38e, 0x2f5e16d76305de469a9988476da7b80117597b82144720c844fd67b45a6b96abc94ad7005b04cc11a8d002b28b04288e4193f43e44f609bdecf68ae1224ca405bdc008bac864fd22, 0x458203211513dcc072849fa485eb3da2d36ab59d5221c290c5cecb68b14a31a1e239afa427a0d18f49c0cdae0067304891a005656cb430180008bac821447284864227e923de357a, 0x566ecd70022c7c3e00566f4bc001f8221a5e28801593f49010b746978c000ac82032733f4917aa95686cbcb70d802b27e920203211511ca12f75e980bcd752c88ca168f8640159, 0x5911d66fa309c4cc562802b291488008c4272118001b511fa48600caf0bc3ebc35d6ce15239cd20b4d44a8c0d5aa6442f7005653299005656ab500565349a0022eeee7005656cb6, 0x51020fc19232851c7392456167175c68140b86ae82d1a0044e8d12138996ad93ac6800740f318047764bd070169442cdb120022c904800020fc1939bde112432919221b70a91c871, 0xb4ab0015956180008b1e8f400083f0643660921cdef9984528cac5244688e449eb75400206bc61a130d801164723801ef99a531490083f064e708921948c913006e346d37bae3400, 0xfada22da0d0b1654734ccc00a0703ac361106bb0b6e23fada185e2ce66534a279d6631a001bc363d22664c0a0a50441aac23b166531951f4a2b6b5bdc008b289440159b5314008b, 0x45e46ce00ace4ec600ace36ba00141a98d5a0023670a16f06812b2a30f8d268774e000954686cfe2491a38bc1a5919c7ce89c000e81b369bdeeeb7010a348d4aaf0bd786bc8dce7f, 0x1248e26c905008fb5a942286b5d80247334a56316d963b75bce7069dde4a5000022ca4520022edb63004a0bce0345765b63a064acf68c7b6876329b4d2ba00accda6c0045e42d000, 0x3a29c84dd37bde34a700044e81b4728448c93eca14e6f7bbad4e000d8451ca1121fe00bd3a37616440b29c2f49448e63cd1569cd4e00acaf57a003a06e66dd85908893808a39427f, 0x36ab6171a7285cff1ea32e0d5179b24868ad0021813155c031700047284491a0035d68e70fa61ee00aca613000acad168008006c22a736ab51ca13fc4c506a4929c004236b755a00, 0x2b800ae5d2b3be19281f1f4a0fd2b801bd1a0aca0fa047a31c6c570006ce9005ea9d1a955e0f6f0f72f380d0ad37b7616426f4682b283e811e92c2bbbc7c487e90800a35e5e1eebd, 0x1e0b5845d77971c6c00fae0008d4a95c7a1b6ece0baef1f2c834a72f399c1153402e8cad0048d6c7f5380179781e90836bd7b97946e0071a1bb0ba305cae863546e2a929b07c691e, 0x5e5e1af235aa9dce9b7b87c34da632f8f0ad858d82b29861c15a00060b01cde761155a00aca6d3600468f4841b4a95d5ab82f48d6aa73f830350c590482a738095c00a37003926a0, 0x331c94245778f9d8b80730d262d7e80022a15e5e1bb0ba315a18868dc5752df4d3b00159ba30800420da347a57331c95a5e729151eef5c171bb0b719583f20663006e57001c8cc8d, 0xa34cd425d2b3be183e353b1d8003fb8e665d2e3be660008c691cc93ecce503563a4c0b3300568d4280124a66007028d700e64a4d402d619749ae5473c8fa2b1aca200007028c22a7, 0x391ce677d52ceee64818b91a2ce8d0f0baef23946546a070b53a42001ca16162b3d274053ea0a5d0c351a8008bb94cc0159552a80159b83f4001b2b8454e421e979c0687ec01bb0b, 0x8615c019f5184740948d395927f3ebcd1435354b2a550a752d32da0b8ca3c6a000149a9977e547c52831a80042d00f436a72f380df002b80036422b8454ec27624732fd842aa9571, 0x4d84a2500141ca6a744d84a50004b07c487b32e605217cfcd4002ebbc7c5c2838d97303f8be18500010823a01e86d4e5e701a128576ec2cd45d2b3bde63e2e130a0e365cc0fe2f, 0x28c22a7d0251bb0ba31411456729fc4ae88a8f90c6aa04a4a47d7b4b49050001ac14bd4905c651e350028cddd062f3ca74a3cca04c42469ca25744547c869f949ec48c63571250, 0x7006cdeb835000783a6d15c003d25908369453979c068a626c783a6d14000420d84529a0538f4bca3701a0ae503783970a0498b456db618ecbac0729004ac67412c7cf6290e67e4b, 0xb18c2b2310f94850001407a4b2106cbca3701a2989b2bb20d4dd85d19141f14b8d3b293eb94ba5c779a8003619a663c174e80130da00b186c09451f5e92935a2800e52b4311400, 0x35244368a91ad6f8614ec2034a747a7886276e9bcdd4737800c21f63004f0f364054710b949b94e00acaa53a00acded1400acaacd4002590836bcbc140d4d791b9d36f72b87c34c8, 0x222e40ef30a8620644003d996315c802541a5ec4e140e5c871383a19b22920718b65380024149ed1b209b1b8b80023c80dc4f8693c1d18a921e48363d956004edbd520025940c042, 0xb1db9526155910809c4f908006135101c4dc21974126b5537848c8021f58ef2948d9380028666946f56316d76cb1db9521b25980c2b848908d4ab543bc344728af5386b769b276e4, 0x298b8001b2120740a11e971de50001c9b89f3592c3a525c46e946ccca5e98272580148900e874001a05e828f4c3412c003d2f531c0682200036422594123993518294ac629bed76c, 0x529b5110c28000168c0f8a9a24b00113334a0d90902383004571a050874e63f9db713ee1058e0007225900a02e08a3c700039100a01b21191022263a4cf60479b207129358ba14de, 0x2443e9b08a6876d19b0f9d0500038d705b7792c001b212048999a50e0c26008e8142731fced72480eb849650ae5e64d06098e0006008e80364240af5181f64b44f00518c9a5d06, 0xce57ec16225941c65c2dbbc700030940a0004c59096000d909023848d6c7a5eceb97395e25984a06b1c001223d0d90902e570368449b64844f69a35b0d805b358005b271a8de406b, 0x72e70d15e2838cde884c3698c6b600885a783226e8c110526a5213808d46f202f0003e3b4da682288004d9d03e2432cde002e16dde500006c84811c5ade03d2f111c0e5ad9a33b25, 0x452473260a5df29464a7c22a261a9d62a82eaad5aae2e0006c84811c2d8226032420c2401723c5c00610e0bc44ccbf5534ab8ab266c5b9db2dd631c000701b21205235b1e97b3ae0, 0x1e8e16c11a6d2d36226d07c88654caf2f0f785404121586178003817536961b212056c114d95c44991eb683e4432b1c08c85e5e1ee1a391cd645e0038dca50220003642408e16c11, 0xa5666bd9cced6f114c174710ed2870c070001f52e9a5fa6384d22e0006c84811c2d8222e5e0f69b78a5a6dee5711265b41f221958e7b02320bc1219c31e9293806c005e2106d022e, 0x2100066115106824be86025b975a48f42eaf498f844a491c5c7a005e5e2063e5245daf238839c44694cd0c183d0006ca2477a8e0014ac657b339cced6e99881c0c44f1b18800378c, 0x5eab82e5e0006e103d5eab9689f21178a6890ab7a2f03082907c3d00420843a861782ef202320e210a0a5cbc000d830670482bd6927003154690d63cd920228a840bc008de8c6936, 0x294d4ac000182e569c00567068c0022f008700566fc6b0006e0433a4a24690c904da383e38b84d0000dad92cbb0e194001b840447b0285404bc1a04afa18de0b9595ea61f0f4001b, 0x329782e931bb28ac7523910ac001d268ca175b53128a135e32ff88439470250c13711829c215917862b00117854580036a15b24c6e366543652220120940e62e958b0ba223bd3875, 0x791380cca0e0990f168a27d0c421e80036f280c217a870e328ea7cc6283105d273bc7c5281938001ba6110a26bcd91f4cf9650744c148a2710e00ace68d6000dc207ab61d2692868, 0x9197cd000840e8ad01790ccca04421e92729858b0ca00641387c67709c65089d147d026500269294ba6d309cd61f1a5c2560006c330933138001b1d4207ab650a69294c329a0ad01, 0x331d6423d000fa4681161f9c22c002d0d310058b0001b840e87a56329a02a67023e18e0141a086cb44f979f529810a45842a31a45200644a09c67388f9c267002f526a20d0895eba, 0xdc20be2e4d845343b1f0586502b31782c00840f920db1726c229a2f8597a939a0506e13a4858001b8456f3b9caf36d36114d0587a5e0b8de68145831e4405333242c000dc11eb05, 0x670dc7a000dc05e54181a5d96890a3cd7aae41819f216000a6103e1726c229a1db11202c2fb84d21680bc86405098523f2240814001b5eab93e050315252d87c8350746942140a00, 0xb0002d0181a242c000b420bc3d1d99434b650a6a774c13c6dc25a0b00036b35785cca000dc0a0e890b0003629029382d048141d1205001382d082f0f47656088697caf0b85800db, 0x1e80188e1138ac010c1d8a1b6ce853705713a308e41141e89a069b2a84588a12d8a0003e1726c22a14d0ec50c46e16cb4000d81453080b0f85c9b08ad9345f19291c30285404165e, 0xb00210290285a185a140f4229ba5d36986533428841013a5c0a000dc210c09212f55d028085ccc006e27c12650006e12b650a6928459dd30e02b2e3710d1ba39484c6b6530f3647, 0x50264b01ca63804c160006df2bd2f01a173c0711ceae01e800370278c74065e1480034075ebcc2a328e8a0001b849d032644a320228f21b8940dd2d9b818de3eca4a90278c74025e, 0x142f55c298ec2c666e074a68a821e858001b5e9782b0414800361a00acd2ef11a0ce92f63b2ea3e1714000361902c24c9233a05876db4bb2cec28d02c0523279c11063d0a47c2e37, 0x2f8f9c2691727d5cbd02c76171f07224682982510e2290006d7aae070f4526d063cd34832b8c85200623609432004a27e4928bac5200239d5d0280006c0a1984990e9230b0e928c8, 0x352d8c6340006c2cb44e97c7c2eade77395e143d4525e1480036b40b274be3e1756f3b9caf0a1eaf970a7c0a29193f1044a7dbbce26328ca1bd48298a400643a02064000d8593ab4, 0x11ec346058a55502e250de4e2232a66620e1e8006e174c8dc005f488c1e16b1800036a470868060b9eb710402253ed1e8d1d0b9343d0066694ac628d2d76eb658c6800918c8c011, 0x88bb8d230000bab79dce108229a1da4060b6160b00030af0a060001726c749a510697ca41b97e4681112640d27698301c4788bb8d2420006c521602be5943d3f0c2463240bf16c82, 0x2fd78503d000a42c051e8c06000180ea463230044d4b6318c00199a52443a280d358d43a000bab79dce0c0bf5e140c0001b162585d2319340749a67a88c6224c85c0d27698301c47, 0xb14f5b851253bc60004931806420048c64290880934c92b8c0009b0b0885200acadc2c0002a4adf081a04c001b02858536f1a0f85c307ac087b231941426334d814002eade77383e, 0x1a48c4229000a4229a5b08442000d8c2102eade773805495918c5faf57c7aa470d81ea4205d8a7adc28929de340006c0a92b7d918c341756db59dce0c0bf5eaf8f548e1b03d4840b, 0xce57abf60b10e094757f108eca402801d0441293934c8009280034ade77395eaf922c0f6b114886009dd3038268cc504e0b4b8d000d791b9db4211800026291f0a4000518421982e, 0x70a91eaca7c815064201bed7aae2f1c651310742e8d27118a9824d2ebf1bc743fc0744230006c33097f1fcec8352385f6456f28420130006c0acd6324ac8135e5e052301a10eb79d, 0x54a414003f10c404a001e03ed82180036057ccf4f02a0006c0a757cb29ea1c48e99de132fa91c26911cf4f082041c662295eab9245e0751a4e2a26e9c46000d009349b2b8a4001b, 0x72898b8cdaa88c00381182890527b0fb32a9565b98b63b602800e002bbdd07e3b201ca2a0531840cb9b274740a0006cb65d02a00ec7e3c1299a925f8b5d2dd752181622860753659, 0xafde3399dad8ba98df0c88df2fed304c3a2b2107c46000d8c4156b782f2f00517531be230cbe5fda60987456420f898001b055ade14ca5d3aa153aa0145c193faf2f0df141d48ee0, 0xd1028001b1882ad6f0098f5eaf92f8f9c2a41356f3b9cafd82c28301bed7aae2f1c67d310708c001b1888c4c4b055ade0050c87d10cb9b12050c47c84c26000d814156bb13c2c0bc, 0xbe04e9e7f0fd456d530886aa89eaa89c41a3118001405041f82ca25b18d6b122323826001882814000d82ad6f01356f3b9cafd82c2131f17c7aa470be5ea23154f410293897a7f48, 0x2b18469d170996c114d8583e23002747c0a029fd000f7089800695e5e010163884622560783c01590783c00c605014463e100696c560f08c009052080400078b18148a02a46114b, 0x2bb35b4c8112d55a067a0da4e0c16c45dc6906000360a02be4553d0b00822924ead8ac1e148001405492744e261f1e56c20709a4211113000140549274943e173841e882189c000a, 0x99fcf0b608868026046af864f35aa9c2a066c4e6ca020006c14051f0b9de0c041f82d245138404b62b1c4ee570f4a192cd6d0d48baa01000362e1f0280a7f3c2d8221a00a6d7c20, 0xd00567653a04d5e03003f9f40609800140549275114da5830000a02808327f5b044907952108341f4ea6e9b4b018000a2313008f203521200400118a4044701000520a0289c0508, 0x2b878e2696ab1a5a82018001402a56669b4b029fd6c114d95c3ed46300406000501404193fad82203633c43e9ba5d353a8d0d04840ff242e404000d8280a020c9fd6d0901bd9960c, 0x421b34a080000810193981400020d9c8e709018001402a566406053f0641e3e7080800030500a9599a6d2d7978029fdeeb64d8440a000500a9599a6d2c0a03041f832a21f2d8ace1, 0x1c9bc18000106d7a085a0c53ea11f940b85bd025160471c3d5f61724d20a70c053f8ece1430bf4ac4260f1820a000b930572d028001b02808c27f84ad8e662d02c07a3e7dbf1c278, 0x5034e641d02507a2e123ed307d1db25884005000041b02a0462088493881a04a2c04a24478302f1d8fc2c1e892a8381b28144c8fa0d004763fa32a8bd880f0006c62f583c10ea47, 0x641f41d3d3b1200ea4070003631052f4ea477028c1d0b0b856080e00008360584980e63d643f0fa12000091e952003c00020d814141130c24c0951707d300d0006c0a025e821689f, 0x6dea3108bbd503803dadfcf02fb91c25808686181808000041b5e828089f5a0c4240e08900b709303f1bc5f41509c213000083641243f824000101414114f83d6831408902472, 0xc4ea4722028000d0381c00b40701c0e00038346275239100e000d80c1afb0381c00050d8093eb4188481c0a0883d7a0409bbd50101c01c456b9ebf98ef04117c64e1589b34a07, 0x380c3631d33edeaca84bf8687641a92f21a580de3f0319034001b0101c14ca189103891d33bc1b097f100ecdc52384160b0006c0e02050c594440e2474c5f52384346c50b70a00d, 0x10a6c61184cb219e010231c64091641608330acdc02000d81c0801088697da57e0249ede0480036070100c620a058e2d6f0d3034be2e52384346c4a28614dc2b94cb70c620bc1400, 0x192bc08f20b85608010001c3603088697c06023ec08000380814b60d045155800a473260a5df2954fa8d4ea80920901500100556ad57048000e030d8296c1a08c8d783e175e120a8, 0xa06463148e643aac5c316d60600014041b018050323020c612b37f3d8ea4771901deb82adae3d487805d78babc37c4a376781000313b12148040006c06070548d6c110d2f80309, 0xd25048b040c8c62171ba8194d02c1d586e32002800050386c06040d253400140c8dea0c1e82400030281c02819181035a04a0963b1f0a018000500a064604030f8bea4020000a02, 0x58000c091f02800040dc24120001810d46008818000101014c2040000c0a070d8080281918c4081ad02516024030242e0a500b868588483586752038c02000380c0a1b010180204, 0x50001402049b00400050240c6905800140b7082800080626410000380410080000c081b6803400030615c0600030245c0c0001c06940180018070d01c000a05a901800048040462, 0x20060200cbc0200008240c3d008000e015b0040001029fc02000181402780180006046480c000d040285a080002c0546]
private def chunks_0 : List Nat := c_0_0
private theorem chk_0 : checkSymLeaf 946323 366512 autsM_0 autsA_0 autsB_0 specs_0 [] 9 9 511 63 526 40 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 366512 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 1566128) = true := by decide
private def ptags_1 : List Nat := [0x5e4b5000524b50005e2b50005a2b50, 0x5a8b50005e6b5000566b5000526b50, 0x5e2c50005a2c50005ecb50005aab50, 0x526c50005e4c5000564c5000524c50, 0x5aac50005a8c50005e6c5000566c50, 0x5a2d58005e9350005ed150005ecc50, 0x5e4d5800564d5800524d58005e2d58, 0x5a8d58005e6d5800566d5800526d58, 0x5e2e58005a2e58005ecd58005aad58, 0x526e58005e4e5800564e5800524e58, 0x5ece58005aae58005a8e58005e6e58, 0x5ed458005e9358005e9258005ed158, 0x5e4f6000564f60005e2f60005a2f60, 0x5a8f60005e6f6000566f6000526f60, 0x5e3060005a3060005ecf60005aaf60, 0x527060005e50600056506000525060, 0x5ab060005a9060005e706000567060, 0x5ed460005e9360005e9260005ed160, 0x564f6800524f68005e2f68005a2f68, 0x5e6f6800566f6800526f68005e4f68, 0x5a3068005ecf68005aaf68005a8f68, 0x5e50680056506800525068005e3068, 0x5a9068005e70680056706800527068, 0x5e9268005ed168005ed068005ab068, 0x5e2f70005a2f70005ed468005e9368, 0x526f70005e4f7000564f7000524f70, 0x5aaf70005a8f70005e6f7000566f70, 0x525070005e3070005a3070005ecf70, 0x56707000527070005e507000565070, 0x5ed070005ab070005a9070005e7070, 0x5ed470005e9370005e9270005ed170, 0x5ed478005e9378005e9278005ed178, 0x5ed480005e9380005e9280005ed180, 0x521820004a182000421820003a182, 0x53982000439820006a18200062182, 0x64982000641820004c1820005b982, 0x64a02000642020006d9820005d182, 0x4b282000432820003b2820006da02, 0x43a820006b2820006328200053282, 0x5d2820006428200053a820004ba82, 0x5d302000643020004c3020006da82, 0x64c020005d3820004c3820006db02, 0x4c10a0005b90a0005390a0004b90a, 0x3b28a0006d90a0005d10a0006490a, 0x5b28a0005328a0004b28a0004328a, 0x4ba8a00043a8a0006b28a0006328a, 0x6428a0004c28a0005ba8a00053a8a, 0x4c30a0006da8a0005d28a00064a8a, 0x6db0a0005d30a00064b0a0006430a, 0x3a19200064c0a0005d38a0004c38a, 0x5a192000521920004a19200042192, 0x4b992000439920006a19200062192, 0x641920004c1920005b99200053992, 0x4ba120006d9920005d19200064992, 0x64a12000642120004c21200053a12, 0x64c120005d3920004c3920006da12, 0x4c21a00053a1a0004ba1a00043a1a, 0x6da1a0005d21a00064a1a0006421a, 0x4c3a200064c1a0005d39a0004c39a, 0x53b2a00043b2a00064c220005d3a2, 0x6db2a0005d32a00064b2a0006432a, 0x4c3b200064c2a0005d3aa0004c3aa, 0xffc00000ff400064c320005d3b2, 0x10240000101c0000101400001004, 0x1124000011140000110c00001104, 0x11440000113c000011340000112c, 0x116c000011640000115c00001154, 0x11940000118c0000118400001174, 0x133c000013340000132c00001324, 0x1364000013540000134c00001344, 0x1584000015640000154c0000136c, 0x176c00001764000016540000158c, 0x178c000017840000177c00001774, 0x17ac000017a400001794]
private def c_1_0 : List Nat := [0x96ada5c1c978018ec516cb8009b5b4b00f2d0047d4ca80b4b000a68fa98005f313a9d253944a6560094978bb2a5e07036c4948004421624a800f15a960ae2210b1252002f935d328, 0x265105999000f47c771f0008a6705c640c4f200012c0b85c007e4dad8ff2c03b1e447f000b46114550d64ade3f800fc7f403dcfc002816e60b6913158e2d98800a05b0fada6000, 0x13b116e0088c4e26008a4462d14004522b14001643ab39a002632262b1e491116c496c7f8aa00d47c99b8cc9177b3a89e7f00405c6e3004c96c59598204089369e534ed3b8ad8933, 0x3f4d1b06a4505d3288399fc01348aa299d2c0b81c2499442d900de6c0d01e464bb44e1028221a0cd8001f16f328a8002e9b3e38cc8797b3b89e6773baa2f1489c496eb91300d2e71, 0x15370fe007da59600c8f47800753e38cde797dbf5feee393be0136001fd07314cacc2e8a3a9f1e06f763b602e3392143b2262b1d620116880ce6644afc5735003ede0f0004c4ff2d, 0x9a8f26f2d3f2027000913166e0096049bca989c581e4655075a3177e3fa623f968d0faf79a8012f0098802627f9a93a6c8a6705c848834479023c88b795325079187f2351aa98215, 0x772b000336eabccc2b774e800175b1f93288649c200fc7b27a2e660b3a9ba5a6208512d43b0e534fe003f1fcfc004b02434562b000ce9c44479395b4b45b2263ce0007e404e400ce, 0x3b03134af1c9041ce056000ff383096e23128a2b03f2d7f3aa2e4a56000b41e623f80111894502e7f9c185105b964898ebb920b56c7e26a64e6ac7f49674f6503f023006eabce02b, 0x75229364a8bc52264d3f3d98841663595e74331188eda6b000823364b80cc3b1ca55341420800ff2c0bce0b661442b26e1f96bf8fcea48a64945f033d9ea9e8bb109a168a2251f13, 0x1a3515000088cc72e04e801145b4d9f8c2fe75128bef67ac5c9b1489b5882a5032763ea84302cccd4660cc820045185d45b4d92a2f1489934fcf680c0a0841661d0cd0b854208200, 0x2b1145b4d984fe419131e6ebb889355032251f5d45a52b10122144a3d342b1db75a80e6b00223128a228b69b269f8c2f68bba8b4a56202442894788c571f718a966764d275ba45, 0x7dbf5fe967aac201118946a291b8bc723ad68f0099c5b30ad9c67e26bc1c27056001f6b088c6a37128a45e391d7ebfe008a2d98536e33f135e0e13835800ac453583f2263cdc5aac, 0x3e000fc173da2258813a9bdd90142bb4e4164d145126c4b2fc04079ba58002615b052c003f05cf6887dbf5fe967aac2000288c4a35148dc5e391d25ad9c2723e000f67c3d800feac, 0x32368007c4da59587b3f4c8ff377f4d1d4e381410c8f55c99c0b068fa19ac003f2b0f6969b8be68b9719912c00561ec482d71cd244c74b001587b3f85e647e3e2596d2d9131e6e2d, 0x37bb0e47b76cd8ff34912eccd007b3f234005625a6c7f3f19e68bb91358007c561ecfe9b3f4c92cd688c4a28da912ed8e6799b8d96647b45dd44c433241a96001f8f6fe9a3a9c717, 0x9b1d4f87b3fa04df0142bb5d8c83935a34bb0ea50ccf77a944d831669f000a14a3044e265fa5000945fb185a94000ac0c094a25001229baed8e66168057e9a1594512bb002595875, 0x431bc48b66d1f8c8bb7b3d62eea262ec007b5b1fa645999acd8e1a01a1976008141158007dc656111894522f184b0023f203f800feac4b1d4f8fb7ebfdeb00393b1dc793e0015896, 0x9696570ad4cc1096937b98e30004dad815040016d6d2d0e31604004b1f0fe8690c4576d66d16c78ce5d802229b5b0b65ac70e338244556b68013926bddea7d6b00223128a258f87f, 0x18851a4bb001ecf87f909f8c9325c2e40b1a002ed2c7c3fa1a30d68c935eef53ec60008a674d632005da58f87f4340914ce8c4d630005d9f0fe86832b12d21453382e1222830788c, 0x84c2e190e8c1e9ad1a2dc09b47a00405908545338191a0038e2118001f0fe86832ee030382aec007c3fa1a0c96562ee307b3c9bd271a4dcb608170b2e18abd444c94e1a28b199a1b, 0x3f1e990bb3e1fe42fe624618ebd131f4a6f57b23d3a0b6eb50691800004428f8c00202852dc30c2ea2d1e8f87f0b0091efe6214c42bd8700136b601430010181c1590bb3e1fe4307, 0x3d214f87f8c23c2c9b3eac1701f20ac00053293d2300080c68c2ea2d16cf4c842aecf87f90c30fd0e52c605a1f5e9f4a6f57b23ccc9d05b75a83487002345b80985d45a872950b0c, 0x7e8016d2d8609d8ab0001ea02853e1fe345b30b8dd45a872c2388f8ebf988bd109e8001f112f63a002d16d761652c6c3ec55e89412c68e000b4fe622f4131b0043a031a30ba8b45b, 0x3d1eddaff872c0e4fd0525d46660b2fd422604b041400139d4e4fd4bb05466733004143062a501400339f5eb0e003dcce66581c9faa35a85802a104afd8c307f80102727dbf5ff31, 0x7f800fc7d7b28dfa2e5cc45ad390c94d168f0102d2ad44e8d1ba02001f9fac55c8bdfa00888b672c70fbf400f77a9f546003d19e1cf74a0012c6f96ad84e24629e800bb3e1fe0285, 0x2d8fc174f45c2cea4796842c47f801467e5d829287c3fc84faf633009feb85ccd00a998720dfc0200245989d87000fc7d7b28cff2188c49ad398a14e2e8f4585816956a27468dd, 0x16ce57a1f54000fca89a35972b388c4907147f45dd4a800008fcbb052512c7c3fc84833402a653c830b3f934ea3715112d60000946bb05250f87f5c2f623125435a73142d985fea8, 0x269297aea2d3114a218da3c040099264e0d600008fcd6598bc60bd17800f87f0525950fc98809467e5da524259384c99617080f514e08e934268f6b000047e5d82928a87e8b97311, 0x31b35ac00969fe42b888c49b50c8a22e2ea8000bc2e0205259767c3fa65ac8398cb5f8b84f4308200012ec14944526cb62f002ec14944b1f0fe7e5180950fc988bdac1745104b661, 0x67464190e002da5ac51725916fe31925fecd550e1fc001898c92cd7f8025abd822691e547f0017602969f014946b3156c2e6309a041b743f400a85b4b4ff2188b6a182d45af49231, 0xb848789988c4e2cde270fc8d3168bf22e0a002ec14964a008b6ce1e4463202001045e17012ec14944b1f0fea86b3f5fc1647c38c25f443a8b51b01000fc654dbd1ee162923e3600, 0x30ba89e5a7a104000a011f0fe7b76b8c9c599a2cd32174d9a9d8674b9c45ec7184cc820013899882f00008f87f90a0cb60a8d1eceb3676bb09c72784c52efc333d814004b1bd14ce, 0x7a05c9e8875245585b744b950868316c00665425ce0a8000b84cc354000044f052da5a7c3f864bec58123c5c86823184ccc1b0515a5b000089c5930a6514172c8001402809063450, 0x4dad82f2e0ca445c1c6323c4d046604428ad2c80114e80ba20e3314bbf0ca667b2ec0086832a0000a011f0ff212d9f8a0804533a22170922132a939b60b60020828047c3fa6e5ab6, 0x771a93617444c89c0200104b2793d828047c3f9e8fc5035190ced899455ec970b93d245a661c45ec7974ccb6001b37028394f96800414b028047c3fc84b25b2d3a958a85d942605f, 0x4b1bcf32d5b0925cb8020b9f88649cc608565ea64a2cd1c0c554410005e587977258de6a96ad8492e020b90c93634102c1b5382998110a2b414003a1a5e80a0000814412c9ecf25b, 0x20ca1245b088393ade6da6876410035c68c96dc188aac6916c004c293a5345420800f27b0ba2014413f19146997b2782c9344970c49a29165b60f19b5c14001c8e9ae59001ec2e88, 0x11e4deee0526cfc6a3228dec4114bac9a4c3a02800794b1bd36ee3528cfc647b1065074261490cc974c7e403419c5ca9145ac4e24219babc522900248b61419b6ce8004b24d131f, 0x39b290eee1b9b93aa07b044fadd78ad4ae2b5a2e000366e9b16a2a008ad8c9d0005c2c8c40000f88664ba4be8a6703cf800832b0825331135d5293e000fc8a672025812681040096, 0x6c25400141b355b0006b1a5dcd600258dc6c5a88c102b63358004d3f3d8faf15a960aea55a025a4004b1b99a131db457a001bb55a0455d8020cac01028826075135467e4b221328c, 0x328658075c000120648018009a5aa0142095fae85a95000292c023f1f1d69583225586e20a689a7d51bd9766c6e8d872d53e000140275c1958412698146ea402e176bd693592add, 0xdafd5e394a800c6f54abd8d6cb1a8e1aa35001b1ba361cb552a004b3ae5e812c181d44c803f1ec955c2fc36c15d284120644b1446060005d0088449ad740075cbcb01c60cb85aba, 0x263617e220e3057a000d88582d8004bcb05f313aa52b12907036bf6b000f80a4b009d706564bc0c95210f1a0bd003ae5e964aae12a002c205e2b8003acc0ea1ab3512804d961621c, 0x712141475581d4000a80c0dc305830280002051f17a8a6736d0cc907828008a963382496832b1a0451e3825ab66d03e5cad174118c930d8add0db001f004bd2f989d2ea97960bcd6, 0x30135c6ea39acc4a2858b1d8a582b804552a449f0000280ba5900a3ac68c12f71ba906583e0f17ab858b5838250dacd7eaf358e59a750019499007b3f17a007dbc1de653e0000501, 0x4fa64a2bd00009d275051f882a33d9e4c86a7b3290ee61b8d9ae523e2e162270dabd7a002b2cc34205e2e0008865840f8000500a02e23a9f2346a33a8cea003a9f8050174b890a0a, 0x881aa1f0d62800ea9605008fc7a4533a581228b548b1154b7a5a3f6280258123f150a2b54d4102a3f7014400754b02804e95e9e914ce9605c24d006114788c6ab825a0f56a5e0856, 0x628023e8a6703c2526778017a7501315d88a674b02e1244328e6993f1a1eef57fc4552de968fd8a003a828047b4a1e910cb353290e107600014755641e12022b3153217451ed287a, 0x58bc63f2024c89eb178a44e24833f1ea5ace1e20c011f90488eaf65c948069941cb672593c9a9b8371b35d06003aaf5580a0149e0f0962a5d631f9048a46ef3da50f4ec881aa1f0d, 0x7595114ce96049a60f1fbbe5aa9061155b044d27092830044552a9003398a02454b024d3233282ebd3aa59d6543f4e5331189c5954738ba20fa205abbc00bd3aa5804c5759501497, 0x96338249601446271668379531796bf07f0062800ce8a674e658121a3797a003aa5814025eb15d65441a50f464761a8fd177b32a28371b44e24d75c94840b54180106bd3aa5804c5, 0x1e109a0060020d8a603aa5a5e5575204b0d66c1317e220e305820041809d6e92fb1400754b02804835e9e914ce960498a451e3565ab656cb85c2d6309842e841800147541af4f48a, 0x3150606269f8c00293a5e3f209148c84b34a9cd10cb3e0364c42000198a8326a8cc0ec3aa5804ca730dcdc3578a54008362980142501a20840062a0cea9605008f52f2ab040c95, 0x62a0c9aa33f181d8754b00910cb202cc06736ab346e7c370d520b5041cc00c5418189a60761d4044809a253e353980106c53032d100626bb0ea96011007ad56f120761344a686a40, 0x100014c5418189a60761d52c0244a40dc7c4d35474354a8018a830313484b13f02804704cacce60a001cc0ac71502112730021d20280431ce600031f81442399c04ab3210008406, 0x7485a0c4b5e99936f6393edf90005000bee995cbcb05e0302000027d0180083629800c4d0114cbf2975008000662a0c9aa33f181d87501109620a4432c80b34a82026bc6ab346a37, 0x1c80cc240b1400027c308009637cb4ea83548ed8200519a92a0005258de40969d506a91d828012d822b5060096c108475000098442001f8ce641485c2c9e20002028581bb5c705, 0x391e1f49d0038d10cb3e1e42e478fa99148e2fb5820ea470009aa330258dcd21b275bacb348410e10003158296379bc010181c15c30660801940a4ab06028581c15d2168326d8a0a, 0x3cc050b0371ba60a16314197a9b391e1f4660011d966209228f30181bb5b2e98292e0cbd3326dec3c7d91c012c09048008e3127514ce960491c00011e6028581b89d3050b4192a9b, 0x3c274cc470033a348a4b1b82e160a81910e0230fcea7e9ca7a227d552d4407800008be6274ba9c696373e8b057954616a72000091c4733338be62943a500e34da58dc587d11c0002, 0x54052c7a4a150fc64200dded17438da287c6bc4e24525cad44040001bc1447773052c299605c2c123e29c22d7201d4cc547491c012d5b1d65c5c2e86836c3330012a40200008e72, 0x450563c170b049c08823101067e20ce53c5488aa8fab51002800811f8188000051bc8e400d2c0f48505001d27e33a554687710dcf8647b0d9ae520d06800b8032c4b81a598680047, 0x8b92492000411c152d5b26e5c040b8b910276719a3ce92a0193442289245ab9288008eb696cb85c9b96469b4db6309836e8330004ec1499e44e0037b39151e1e10024de2380014ce, 0x6506a02962a19134f6291bdae3705001822914800100a28924fc1744264b8064d158fae98bbd93d018a14a260c6b9bd469419b24e400350d9946f000219c8a20ce63c5488c4e2c9a, 0x6e12400a34a9f814963c991ec4f14a482e884c97134596e0486cd714801461a6b9686c0e6e378723b4d0a400a31bb7090451d379be9f07068000805028000a289f892721499d2aa3, 0x2494524720d1b5345c3bacc5e205e068007e6ba48de9a4f9723e0e7804476e03900146953f1f4daf61b165b86f001f89ef63ea68b85d79944007e0b831325c4d1f4daf627b5cb236, 0x3a380980d4303400024c0a4007e050698279320a526ee7b1a892514432c1ac926419d4ac0d001827e0eaccb8064d158a4c92d8cca200012c892003f11c14674aa8c530142bb5c6c8, 0x2796c8e1d10109785c91264fe174ba48b4cc388bcb400442dce40060bb8f25b00068fc0a1492546bd609e4c8f606875665c03144ac526496c660d00009e451002f58288659f02e13, 0x5a8051a9c048395c6f000dc6cd72d000da592c800d45b339f8f2647b0609e590c000d45b33964dedc6b8dcb2007b13cf25b2396966b92e0900cb5008611a09621c598141b3703000, 0x8800b6474935c1c3608c7cde7117ad178090700004a237800b6dc700392e7117af0582b62038001880b210a0b3516cce7e7b13cb25a701bc3a205696400b35c9722312034507b17, 0x270308ab34f20cb8064d159fe8b070008e0a06cb56c9b24cb85c17022204e4e3aaccb80d0011c147e0d034d45b339c8310142bb5901605964fa320713c22bc5a8bcba0d0008042be, 0xb845365e0c068842210afc14000f8797e1a0013ca4510c000c25f7514ca11d28924bc5d0f31022000511c1ace8d22824174403a73116f2a48c1d550340017094b56c4954cb85c04, 0x4432d2c174d95502ea031601a200fcb85c42630b440000ba6d0206412fc9e29249440ab36330c71116a0f07caf100012c9b40878924227a8412894788cff3706800140d3097d10ea, 0x3c8809aa32805cfc136a9f06ea6438e0204a73bd8d210003ac8260403a89aa31c3559a101b8e0000b09b44700066a2426360002840eb19080012f138c8005803309022700028c2e3, 0xa35dbe450980014203f041d6612838d10cb149252c36029b8f2b3031447a7d6a3d8903936374200010028c04d71a2196a34b1406c6e3c841209a3e0d5aa4808000c0e3052219636, 0xba29363876b04ce3d368b05e00161dce206160005ebc160ad882c00405908566a24163d000408e174d9f9140a3c9919a891b3d826203513dcc38001f8c8f63ca8d284c728800092, 0x3f4e4751154b55721d1d000202c4533a3d1a370485e38238296a9a11c102c159ca9daaa9048758c4e000408e7980a15dac1582f4da2c16000200a71a2196171b228f238000408e0a, 0x88c4e2c200a1f8c9171ba81a04f09800140c44b3420ce4505458001c0408e0a1633a348a8f048dc4e318ea5ab63a909532e170105a0c47a71724b06000202c8d138c68a67048700a, 0x60f5121023a6cfc647b0ddcc6a4aa5040741c000700a06335123d161905e7e4f02e22b989c5a2e377b0403a492d13c6e0054b403a37000b0140c1ea259a2f0811c90152284dbe9b, 0x6b8806f2d5b1e8eb2e12394761b5582800100982818cd448bc701653851ae2c1ea588eeb730825ab63acb8483b0daac40000804c140c66a245e380b29c28d7160f4406a10000580a, 0x632cc9f1132945ea310800014492113cd0bf5f0c026000503112cd4dcb56c170b054932e53b389e680e0b828be72b744c1000028f60c000282047178319a891ea5858131c0594e14, 0x409840c8041034261b05a306c1c57ab83f2e1282c00145093c72510e00112cd88b3da2ab1b0507ca40d8008e55138f080cf09800148966a5820471395502617281900820684c501a, 0x2858000a1508d8c150005d00994d2e826000326e5ab63a9265c0427a3de85708000189666a2420ee05a6e5ab63a85c2c15970ed4e2e888518cdd1302c000a083b912cd4b11c4e55, 0x404b8089f08000140b1e834ecf04ca042e9b06800180a058f5831a031c132b3151083405278a41a0005258166e030408e272aa08c213068556a6b0b26416000518cd6f65993c5249, 0x974172d7a1249e0b001788e0b00028180b80a1634c8608f4c232069accaf72786820134d2d5002a00a858c0900800140c3b20584f93b84da845223742600060fc7cdd0980136b6, 0x16a3d8c2b193a01a000691cbe6275034000c4dcb56c75214b8082e110b58ce815899260d0011cc2ea809552c0b00004160d23cb56c42970b8422d6300400010c068842210afc1a00, 0x370ed9a0b00004169b96ad82f2e020b81a0e308c9d49143404be194b23d8c6e133359814008001801058365a9b6746a3c12372a48acd07151d40e000325ab6970b93604069d48489, 0x4bb7d883e03800180a009f81ace8d22a72120bc45bca94c8d01e464baa8e01d543a9580d00028027e3094022ea149254701561289b178a44e24b9028a1330b05818e108850340096, 0x98595e0e4cacc0a070011468d40b000187e0330a003b7e335a8f63b8d066dd09800151155b180a9907018ec4466840000a380f9920e000301a016722a7212963795234079180e1e, 0x612065a057301c500d00028ec3d6682c87115501c000c00b080c54041040a00038040a010021104060280002072394092293f2656605008001a013f01ca01114925461f0f1358810, 0x180014063b0349202911fd2e05329a1dc050002818c20680a447f98bf12f2124818ec817b0380eb92a01618da45814000a060b84ab677218d24d263a01c00013000400008280c76, 0x1381000470180c000113821d60300028020661204067e014b4dc49809a1c402000280cc2409f9372d5b12404043425ddc6501000180a008140cc240a6566174526c10eb399340697, 0x80814058d228cc1720a65587083018000c0080814eb04339141709265a67007a180a000500c18013f1ac08657b9a1949b09338103275810000a009acfcc14b1b8a29a341d5c847, 0x182802704526c107e4cacc4a7304800020c330c80e00010280204030200e704cacc4a730200018010100c0805030c89aa33002183064b1b958bb750d4ae9a5aa002aa50481c000c, 0x203114040001018ce03000080104010000200bac08000200404030601cfc0604134c03d66a25cca304c1958bb75200aea50a374d2d27982c86d101000040a38025321704800040c, 0x20301028d0010000c920300010072d01800047e020000405010000801650040006020480800]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 946323 1566128 autsM_0 autsA_0 autsB_1 specs_1 [] 9 9 511 63 434 38 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1566128 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_0 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1436448) = true := by decide
private def ptags_2 : List Nat := [0x5a4710005e27101402748b1001b38b, 0x5687100056671000526710005e4710, 0x5e2810005aa710005e8710005a8710, 0x56681000526810005e4810005a4810, 0x5aa810005e8810005a881000568810, 0x526910005e4910005a4910005e2910, 0x5ab41000569310005ed210005a8910, 0x526618005e4618005a4618005e2618, 0x5aa618005e8618005a861800568618, 0x526818005e4818005a4818005e2818, 0x5aa818005e88180056881800566818, 0x566918005e4918005a4918005e2918, 0x5aa918005e8918005a891800568918, 0x5ed418005ab41800569318005ed218, 0x566520005e4520005a4520005e2520, 0x5aa520005e8520005a852000568520, 0x56672000526720005e4720005e2720, 0x5a4920005e2920005aa72000568720, 0x5e8920005a892000568920005e4920, 0x5ed420005ab42000569320005aa920, 0x526628005e4628005a4628005e2628, 0x5e2828005a86280056862800566628, 0x56682800526828005e4828005a4828, 0x5aa828005e8828005a882800568828, 0x5e2730005ab42800569328005ed228, 0x56673000526730005e4730005a4730, 0x5aa730005e8730005a873000568730, 0x5ab43000569330005ed230005ec730, 0x5ab43800569338005ed238005ed430, 0x5ed440005ab44000569340005ed438, 0x8906201005ed44800569348005ed248, 0xb9062010b1062010a10620109106201, 0xb9462010b1462010a14620108946201, 0x99882010bd462010b4462010a446201, 0xbd482010b9882010b1882010a188201, 0xbcca2010b44a2010ac4a2010a44a201, 0xb44c2010ac4c2010a44c2010bd4a201, 0xa4a220109ca22010bd4c2010bccc201, 0xa48830109c883010b4e22010aca2201, 0x91ca3010bd483010bcc83010ac88301, 0xa48a3010b9ca3010b1ca3010a1ca301, 0x9c8e3010b44e3010944e3010bd4a301, 0x9ca23010b4ce3010ac8e3010a48e301, 0xa20c4010920c4010aca23010a4a2301, 0xa48c4010ba0c4010b20c4010aa0c401, 0x9c904010bd4c4010b4cc4010ac8c401, 0xa4a24010b4d04010ac904010a490401, 0xb24e5010a24e5010924e50108a4e501, 0xbcce5010ac8e5010a48e5010ba4e501, 0xb4d25010a4925010b4525010bd4e501, 0xaca25010a4a250109ca25010bd52501, 0xa2506010925060108a506010b4e2501, 0xb4d06010ac906010ba506010b250601, 0xa4926010b4526010bd506010bcd0601, 0xaca26010a4a260109ca26010bd52601, 0xa2507010925070108a507010b4e2601, 0xa49070109c907010ba507010b250701, 0xa4927010bd507010bcd07010ac90701, 0xaca27010a4a270109ca27010b4d2701, 0xa4a280109ca28010ac928010a492801, 0xaca29010a4a290109ca29010aca2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0xcc000000c4000000bc000000a4, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x5640000055400000334000001a4, 0x59c00000594000005740000056c, 0x5ec000005d4000005bc000005a4, 0x69c0000068400000674000005fc, 0x78400000774000006c4000006bc, 0x894000007bc000007ac00000794, 0x9ac000009a4000009940000089c, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xacc00000ac400000abc00000ab4, 0xb0400000af400000aec00000adc, 0xbb400000b3400000b2c00000b14, 0xce400000cd400000bcc00000bc4, 0xddc00000dd400000d0c00000cfc, 0xe0c00000df400000dec00000de4, 0xe4c00000e3c00000e2400000e1c, 0xf0c00000f0400000efc00000ef4, 0xf3400000f2c00000f1c00000f14, 0xf5400000f4c00000f4400000f3c, 0xf7c00000f7400000f6400000f5c, 0xfbc00000fac00000f9c00000f8c, 0xfe400000fd400000fcc00000fc4, 0xfec]
private def c_2_0 : List Nat := [0x6db70de6f0000e50980000e489700054341b0000c2a150025d30990d854011291ca8061532105160300056811360b88b015000565403063880600065001800a3c4a0e2d0a91d0015, 0x6e001def0789d9b6004ba6158ae65ca598da4c00195266d00007276600195256580006f53e3280003569bd288f292b800ca65b30c4ad0000cde99432503cac002b15aae1b26400da, 0x8948c00511cace24000a80d5a1a02a3d46617a0003a1f4cbcc00ca23bc800f279bd0f47a000542f07003c0b0a312a65e235780000686788015adc779844aa378000068f778000681, 0x1750000ca20ca800ea75bb0e6ea000540b270000d29260006e49257141cf4f259c99461d4cbc46b240048d5aef30c98001507494001b6dbc1c5073d37d9ef259bcd46f491c9000ca, 0x27add749f1b8d152c905208025d6800400a056dbade000a894b08451816dc000a8384a84b6800c81d51db000ca28a12d600288e516510020c5c1e60344ea78725a8001501a642c86, 0xb85c55372b98287a82008016e9f125cc00c9528d2e4001b8c93aa5550f48abfb8801729c0988913700022d66df3c805729c098dc64894ea95544d6c958d2bf0080116df3cb05404b, 0xba13c96e44f82aeb76002e49e3e5ba0842d0ba8002a0e3c04da371278f9749f410aae80059ae538134493480b74f886e20064a949a21152c49a003eb7c2c796099082b345894028a, 0x56decc2631f1f9124dbe000068dbd802f179bb3e600fb7fbfaf400653def200653daf00057b7e80ea77daaed770005594f67bbe1f2fb7e9604aa320dac356cb6dbedc013fa0ca571, 0x1f60c009f5290304002c1855b810037d8048bbe00017d6e3c6817e2c3006e9f52902fe0001a16fc0012a65e235be800368a9349dd52a322ce4adb6fb920e7809b46804812abeef7a, 0x8a082200298e4b0b3c3001b64857deaf4000dc9a4927754a8c8b392b6d157c3ab7e0f80c0df41584bd9e0c63e689f9124dc28002a030d23d5a3a02ae5c83e052370800c10dd047e, 0xc4000c65e62a45c0450a2eb0e00519f5bed20b9e566a01c271524c28045c2c02922b0e8231b1522450a2e822000e049229668180d2e7c38014638549d1caaa628b1646a123412c5d, 0x6f85cf2b94e0cf107405afd229636159a2890962400e5550ab1000519f5be173ca80a4d1c3ae538772f0cdcebf399d1c6ab1438c004c281ff0ebfc4181ceba22e1c00c54891428ba, 0x2b000faa0c35b022254206906c00085000df3eacda4413c85d461171a0d818926628e80972aa98b8b681a9a2144b158428208801cb882ea0b16005fb81538805a447a5d5d628007d, 0x6536f0c9912a8c836e6fbd9eef8b585c356cbb158f0d170948ea8354dc2e64f272ed3c28718002aca51905ecf77c5ac356c7cbedfab9721d4141470949144f1f2e93e82305d462c9, 0x1b0c104c9318c0001b9322a4927be3a8ea0a9519167256db7e0f7dbfde2f380c0e0f05857cbedfcffbd387123a619cdd2ab1b0c104c931c9800e56198186006dabe016f71e240015, 0x61d82ad5eadd700153ac56c0158ad572b000abd6eb00001ba63d5940c7e44f590486a600abd61d200a954d86000dc95b6f093baa557d6fc1f0181c10e890e13c30dc873053a706ab, 0x864370b0f6dc461a0001855957f37e0c1c170d349286ec280195821c906f98300201161fc10002b7f0705e24d260992fe0028a12f82717991a57f00305082fbe00006caa8d269552, 0x984c665339a5ba250f4228c0b0f00055940395cb26b379cce9ecf77c4b65d2f984c665339a5b83a2d6943c000365054f563b157103084cc26150b86b38deac8886b070e88438007a, 0x5c828a04f1f2e9046064c450d0f12db13f7518c4400351627e22000185594f67bc3cdf287c3ea52ad573f034fec13fc8e418030477100000d94157b3de5735964de5af89ccba752f, 0x6fbaa4caf96149df6a71cb001250db6de127181d5c8136fc9940c2b515c7c89960024a1b6dbc24edf83baa4d80c08c15e5256a82c81e873c6217a88b8460000a80d82056d868f0e4, 0x725ccf04e5da78ec2872aa4d81e699b4001b92b6de1270504dc8c20006e4adb7849dd52abec98607536b90272cb120c74c22b8f91230005ceb84fb1000fc891157001250db6de127, 0xc40dd132c52b647a4a5fd8800e1689b258006de05d52aae1b6587872589ca454fac448b10018058a5b1001bee1175c8c682190dd7e9f69cb0004e22aed3ce5550a5a600754a8ea6d, 0xb9888f0e43a8298172ae1387a454f2095436110002a1a41a65b625b9b7c2ea3b1122e4320534cfc891108800e45484c443244afc7a320005434836f85d32db12a8d8075722a42622, 0x1c8860000da60601b004906127750c0001b4c4906064952cc60009306e4adb785f64eea6fcaa0e303fb0ab8b136bbd80cc2c5005d776d08996644b8c000150d20dbe174cb6c4aa3, 0xafb4c00036558598bd9ad29bd389fce6773c9ecf97a006651e90cc00526c2cc00130669c2600195566580006814cd930ac20000ea2b100389a4644b800372a3222cda00651446400, 0x4228c0b130044ad8b3691260e00afa65b77f6f000076166569bcce78338015fa7d2e9d4c780002aad6d5a5bc0089d6aa0c62935d28166d00226c6478598c0001d56947c3e0018754, 0xa835a20b36258160073aa854aa0027152503a39cec77732ec8727000554124703424a6a3a345540d2c8b107260039dac6992801c2c02cc9000150705e24d2b64880015b3c1c4a58, 0x2811800763bb99aae16880a76000a80c8ce160034ee5e4d1fdacbf281a4e6897303c8c000a810e87f41afc8c5e4eb44546c6b118008b6913141699249a4e385502d06522cb467000, 0x34b85cc96068413469000548c9c2819cd0d696035146c60490bca43380276763bb99aabb221a16a680039d8b3b2eda5486700055a44c1c119cec59d9d8ee5d73355c2bf33811687f, 0x320754ca600141795520aec00157b3ddf2fb7f3fe012228db2da8445b488279264e0cee068494d2c55a834c0bb41940709c338002a0d30229806a5d801c2d1352d4001501c94e873, 0x2830d6c0889546413ea1034df0b9d4141429299a28a3c2e49e3e5d27d0460bab246231001f5be163ca80a4614530576a6322cc4b711f12c9ebf5bae93e0a410a842d053001088b, 0xaed4b0d6c0889508170d0c5c8a93c62056a6418046ed14ea96e06c1eb657e4a088014052533454c005061ad81118b90f01470a9856005057e998618d2ed8e454844568406526a00c, 0x1001a4a319acc6e364d844542173ae9884410801a4a3198a9ced65d0849c3c2222522e60416d7e2100055c0b92810cfeab0204400dbafbd6aadf3ea81b5570604418006f9f5414d, 0x482080c060028d336c692cc66211c2745602702e5a0502711440885c39d6c10382580400578a1ccb8010080099b62cd5e9b08809ccab621d8b6e75f9d056002239cec776ab85a202, 0xa93d9e1137bbe5f6fe7fc00ceaf065ba256c692ccf21720809089c26041749d9db81a0205a8a4589b0883000e65c10c4000272e00cbf700f4b6c548b112007080008ae7629707ac4, 0x8a5c5a4740040016d2d04400150705dc4d232040000365586a2bd6130ead5b06578180001b32c351699f2bb56063a629598b4622e0c0000ec351661f2bace0603000153e576aede, 0xd23cc25260a280a3a531e172e41f0291a2b0005406ad42200a6614785980041097cf08d048715296c44b052000a80d5a614781076b9720fc128d108002aca0b8b48e80100019410, 0x49071188e22981ca440000c248d49178a8cd1e802c8db1489478006500c2af67bbe15b28949bc22d2372501a16688c400ca0a80d855261d82ad5eadd61d2adacda421641025c4a29, 0x722a6e64e5c27850280032984f67bab5f2fb7edbec98525001941501b09ecf737be15a3122069288f2911000ca0a80d84f67bbe0de3c7134882663759d28dd0b3447ab9721d4d6c0, 0x5410c14006500d840c15d44404427150a2ad47da4a44e0032ad8c145904a80001855840c15d4440444b83ac8dbb7da4a428270002a03651b92e0e6d8951e8389962dd700a304ea41, 0x15d4440444b92ad24e0080400036522984202225decf70523d06f97dbf421132c5bac8010a305a2753c3900200650552e611d5b18254029041d646d896e8b97213c7c0a4fa086c9b, 0xed0da4250600006ca0ac5629084cc26c90a85c30de0a0b0681ad1709b8080b7602800034ca1ac82e0f099a20a0000c2aca063085751101112e4ab480434542896878010000d840c, 0x2896dd6f51a3cc20c0000c0335054d818010000d94158ac526b2b7b4b441377bcba72f897ce8193098cca6734b7015c40c0032807158a51a194528c2d090a06422120c0000c4144, 0x6f835a2b2159ad241c46238802e003a1524b0c88d122b0032908802991da414003282a037b3dc340c081bdf09456a3ca40c0032a1e9723aced91256da4a61000054061a0737ec8db, 0x7b3ddf0ad378505a36691b86c0065054062e7b3ddf0ae37c3c5ae269104cc1fb3b7c1ad1590acea6b51248701c4e2309e36003282a037b3ddf0ae569be1e5230a105ae269104cc1f, 0x4b0916412090000684569851e801d969729c2f8dd1a870e0dc00ca878945adb2a168a2ad21801940387bd9ee6f943e1f52956bf1fcff1b0444adfb24190880828ee0901810f000ca, 0xfa1ad21a06af808a2709edb0c71198d0a910e0f00015650384e514204800ca00830781021a102451b4ab41800650540684401455a5a29985bf644781180a21b8fca08d0c871da87, 0x37e088e39423046aa7021d5d60c00004187a0080006156500418814cd90786f5606b041f1c89d080c0032b04471cb49081f0f801941501a0611098542d330c094492e47599914635, 0x2c3040a41b3abc3c8a689e1724f5d27c582f0000c2aca4ca04340cc2e0d5e6fb38bca242608bc004239609008b1a9bc3a64539080017248bd002f0000d94150d20611098542d330c, 0x1e1bf04471c905822f0000c2aca210303499408f0a2cfc111c82c11e0000615652650286560d4796b6fb6c0aa389160840001855948184426150b4cd005e86560d619856ddac2e97, 0x43a58546c72884001501ab5086166a3ca65ac137c08a260078325f3c234388747258685577350ec340005406ad30a3dbe04600eddab90c8fd1a190000c2aca00c39029917908340c, 0x7f5b9ff67800a80015018061c2f880415b69108681c8f6d948c2254528f08053c04dbed146880c63e3f2249a2a0005406ad8860886842d14cc28f1a05980041097cf08d6882438a1, 0x1e1047e000a80c1cc1c21e026d146dc47c3c003282a2a17bd9ee018743df0f9083edfa25b7162df6bb3db6d21a6f882ec563c344505214001942f7b3dc030e87c40202a7c849f6db, 0x6eb447ab9721d4d6c049071188e22981ca2a0000c2adb568947ef414a11001929984be7847a34081c5121d2c3712141643f0005406ca6d8955b0fb3b7c40290d2b91e5230a2ad8a3, 0xa95050951a110c220001854030e178a15a2a1b0441c5aa0a128443008002a2a140bc030e082b83436100c46c000ab28062856da45401870be1e3f082b8343610059c4d220998dd67, 0x728bc0164b30a800ca0185629158b45d5b69408a0f4c68c0c4a4796b8a0001501a055a11b484220ae0d034282d713486266370b9bad159334566b490711c932a8a000030a8441c5a, 0x1e80203021b00006155706902200b0bd800414b89a47537391bad11e8bc00036da044a29148002aca01ab834db8a45502ad29185bad1423047a2520b48cce435a49601c462388a60, 0x17c522b168bc66351b8e205b6254228ed81a7a1051edf8e948408a1e0f0000365055b6817b3de291556be95cfc0d3f9fe2f6fc1a0b041b0f50825168fc5e0071348cc3f0014c768b, 0x8094421a7a23dbe523088114a3c21e026d14698c7c7e4493426000a80c022815439b6adb4a045e10128f0a6614786852806f864085f3c2891a370e1410e965909078000ab2806ad, 0x2137e216e080140015018682ec1028a1a46e4a25dd4050005406ca0bb040adb0d5a8a4204a22a011168d01ed0f7bbfdf2fe7d8a000521d22840000a80c02ad40da450db154387910, 0x70140003655a4260102a1304350bb6c550e0f91c4ac14310418050004c036513c383e17000540769008680b65074382e86215003c266881401100805c00150d5a426016d8aa1c05, 0xda40a997b3ddf00e6d8ab0d0e87842d825b75ad46df0d105c6201122890c0689d4f0e40080006ca0981532f67bbe022103d526a34aa941cce0e003282b69098170c3929b6f04b3, 0x580036051384908ad2d0140099500440a000da2dd46d4bbc8f4b1871e492c2bc549877965d4eb523b5be6f8fb50131fc017fda06c2a81c924d27550e016832c949a201000559413, 0xdba80adb6f84c64dc0909500050006c02ea36df2d8990980036ea36a2c02056db7c2458b5df04a990080036db5682db80e1284109181dabc4229090000717080019516070000714, 0x6faf86af1081c5b07b19c92fc090e28522633132120180080036df4c8d5e20d3d3c964d13dba1b023bf02438a2462448010000541a0d0006dd4054b80416dc0707420808c3c81c00, 0x2a641235073c4200486c31446d60df1e48bc133c1ae13db60e223595f8388c489000a000a81008006542c2000654281c0001c24120001c200a000dba802054b83a476bb604de699, 0x70b002650451fc70a42f15da0130006c64052a5ac3a8b791e8f2c070806f1797cbedfb6e04abcdb7c26271684670494d2606284c00034d040000406b841c006541c12000ddac6401, 0x3cde2f2f97dbf6dc0957838db7c7f3fc6d032605c8ce0681d24ac53005c009c52140bc8a70340d4170006c023202952d61d45bc8f479bc5e5f2fb7edb812af071b6f8fe7f8da064c, 0x6286000e76b4b02e000d84c023202952d61d45bc8f479bc5e5f2fb7edb812af071b6f84c0ba0c709c2822830d03bb9dac6c09800d47070358ee180006c260119014a96b0ea2de47a, 0xbcbe5f6fdb7024db7c261e55e0e0804da2170c2d4e0bf70258ec5d733140e070006ed6050e9b40378bcbe5f6fdb70c8a88b791e8f2130bdf1fcff048da06af26341684628290ba68, 0x5a9800c000d8c80a54b587516f23d1e40378bcbe5f6fdb7024db7c2601e76e0682d4e87334b01cc025c81b0e9d1601800c002195068a1c141380e0006ed6050ea2c6454791e80378, 0x7cbedfb6eb58740cd636b9d16322a3c8f4093cdf00e0e2618d7f2539b41ccc42aa541e82011181e000d806d6050ea2c6454791eaf1797cbedfb6e049e4db7c03838993b03381a0c5, 0x7cbeed61d458c8026d2a3f5e56e3d026f84c03009c0d092808001b1903d236b02874da01bc5e5f2fb7edb8a88b791e8f2060bb9c137c03838985e5f821040223008001b00816f179, 0x18370160602c7c0f2136ab4028b79388a8112198424cf7786468043c17d457b1b870a0874b2c848010032a40070032a2a060000e3c0500014040687cd8040001cd40c000d816f179, 0x690fc626e1737564d1668acd6050e018065501800069301800068e03000069202800026f020000298010003630012b416056e01a3e6d03c84036c0e94d00f21db895e11008003602, 0x286c09820200006050206c027a8760c140600005320500006f1790080006017c0040002020055a033d0140c526b80c00150b01800156301400040d80802dc56c405e11068505ae2, 0x140202608040004018080400650e40400008125401000180202060040006023c80a00]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 480904 1436448 autsM_0 autsA_1 autsB_2 specs_2 [] 9 9 511 63 356 43 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1436448 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_1 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 372640) = true := by decide
private def ptags_3 : List Nat := [0x5e4710005a4710005647101001738b, 0x5e8710005a87100056871000526710, 0x5e4810005a481000564810005a2810, 0x5a8810005688100056681000526810, 0x5a491000564910005a2910005e8810, 0x5a89100056691000526910005e4910, 0x5e2618005a261800569310005e8910, 0x526618005e4618005a461800564618, 0x5e8618005a86180056861800566618, 0x5a481800564818005e2818005a2818, 0x5a88180056681800526818005e4818, 0x564918005e2918005a2918005e8818, 0x56891800566918005e4918005a4918, 0x5a252000569318005e8918005a8918, 0x5e4520005a452000564520005e2520, 0x5e2720005a2720005a852000566520, 0x56672000526720005a472000564720, 0x5e2920005a2920005e8720005a8720, 0x566920005e4920005a492000564920, 0x564628005e2628005a262800569320, 0x56662800526628005e4628005a4628, 0x5e2828005a2828005e8628005a8628, 0x526828005e4828005a482800564828, 0x5a273000569328005e8828005a8828, 0x5e4730005a473000564730005e2730, 0x569330005e8730005a873000566730, 0x8906201005693480056934000569338, 0xb1062010a9062010a10620109106201, 0xa14620109146201089462010b906201, 0x94462010b9462010b1462010a946201, 0xbd462010ac462010a44620109c46201, 0xb1882010a9882010a18820109188201, 0x944a2010bd882010b5482010b988201, 0xbd8a2010b4ca2010ac4a2010a44a201, 0xac4c2010a44c20109c4c2010944c201, 0xbda62010a4a220109ca22010bd8c201, 0xb5483010b4c83010a4883010bdaa201, 0xa1ca301091ca3010bd883010bd48301, 0xa48a3010b9ca3010b1ca3010a9ca301, 0x944e3010bd8a3010bd4a3010bcca301, 0xa48e3010ac4e3010a44e30109c4e301, 0x9ca23010bd8e3010bd4e3010b54e301, 0x920c4010bdaa3010bda63010a4a2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd904010bd5040109c904010bd8c401, 0x924e50108a4e5010bdaa4010bda6401, 0xba4e5010b24e5010aa4e5010a24e501, 0xbd8e5010bd4e50109c8e5010ac4e501, 0xb5525010a49250109c925010ac52501, 0xa4a250109ca25010bd925010bd52501, 0x925060108a506010bdaa5010bda6501, 0xba506010b2506010aa506010a250601, 0x94526010ac506010a45060109450601, 0xb4d26010a4926010ac526010a452601, 0x9ca26010bd926010bd526010b552601, 0x8a507010bdaa6010bda66010a4a2601, 0xb2507010aa507010a25070109250701, 0xb5507010ac50701094507010ba50701, 0xbd927010b5527010a4927010bd90701, 0xbdaa7010bda67010a4a270109ca2701, 0xa49280109c928010a45280109452801, 0x9ca28010bd928010b5528010b4d2801, 0x9ca29010bdaa8010bda68010a4a2801, 0x40bdaa9010bda69010a4a2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1c4000001ac000001a40000019c, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x68400000674000005e4000005dc, 0x774000006c4000006bc0000069c, 0x8ac000008a40000089c00000894, 0x8f4000008dc000008bc000008b4, 0x92c0000091c0000091400000904, 0xab4000009ac000009a400000994, 0xadc00000acc00000ac400000abc, 0xb2c00000b1400000af400000aec, 0xbd400000bc400000bb400000b34, 0xc1c00000c1400000c0400000bec, 0xcdc00000cd400000cc400000c2c, 0xd0c00000cfc00000cec00000ce4, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xefc]
private def c_3_0 : List Nat := [0x801999a5e860440e9186000128b303990a588600172e22f40000090985d1c12004b272090933dc86004800d95b8611c242e3804801008d1b0d800a346e18092b894ec09000269c09, 0x431fcff35bddc8cf6bb0ccc5580319ae005c25c243037924faac060a4f91a00025eeff7f3919e63862e12e120f0c0f6ab130a65ce696982180067b90c6fe7f9adee516316dc212, 0xda09aeaa804f67c26a0c6a360036502340004c72000004cf1ae00364750400863ddfefe72469ae123e2b0844937a086003399f0011a091f0e60306244f800180a4de7c24830fa7c, 0x9eaa85e12001ec373d558be1e00049ecf6003643e180036441ee007233dfcff7b9ae187c8d96d8d1c6e9809c82801f000662aae63800662b02449379fc60335446db8dd3446c0060, 0x6e374d0668e43d72130b94dd4870184800094643c000944a24006b30209af11803de18127ec34362f872ac66120006c5eaa870021b0e86800130e87000130d86800250f180cd501b, 0x7233c24f58818104d788c01ee4eaa432370d0dcf6a22f87471569f15961f612000269f1c001b2a71b00225b8dd3443c26cc6a02890fb06204e22f148915310001b09048001ac2489, 0x2cb11ec0004cb61c003e3919e127b0ad12dc6e9a1ad0f2402998ac0abd5027117891521200054644b38bd400604135e23007b93aa90c8dc34373da88be1d1c55a7c56587d0ac007c, 0x20100006c1c8e400f667b9024633e47464484bb58a2506247400cf72048c67c1925cf0a0288547ec440ad96a521eb263a00360fc7e00049e0f000049c8e4007b33dc81231ae1c251, 0x8acb1081a46474000946218a08c000250884001b20502001b20301003d8247c3943618f78ec4ce2158acb0f01a879ec3b13000251f2c000251d150012072cb8b26c81138ac4c006c, 0x46029f60c1316cef3900438e52e8020a030282c1e130a8e84d18977ac2e26008733dc812319f1ed1380cba05038041505071fc26151d0acb4e2b4133d8004825b05ad0b2825e5a00, 0x409602b2e3c50400138acb035400018d70e128cf194502cc3e7d159606a7c0070ae1f60c2d9dd92ca149415cd31e89952a01b0fdfab5244f800392916d613c00438e51d9744d70e1, 0x3a58fc453e000132b158019ee43e048c6f6300ad0511773b5f7007b9a49d0c73c34b01b1327c240067b9024633e439ed399f5021f414b878643055bd801402894194751c94860b0, 0x541504b65651147048589180009b21140061773b4ce083f1148c435a90c00aa558849e9f4d95c70617025890cf001b0703800379be21108009c606bc45dcf7334321a1b9e9d8902f, 0x32594542a0012eb819390003927ac162581fb9a78294ba74007c67918724f582c4b03f734f0509723000f8cf4d9dc86de6f9193c502a25d92282b8e1ccb12011800df6f0843a9d, 0xa81f0007c23275cc1c0fc3540a9541e2183f1b09232f740336240b15451f1168bc608c0072379be542b8e238b124541c1528dd55cd577b564b4e1ad0c8f0e600026b0f6001b2ace6, 0x7cbe01a0d002124d18001b24717000263f16001b25314001b23d12000264ef6000488cbb2b93870803e33d3af92d0a12ee600040ba2c3a274011c72169c2f97c0c8205d3a0a9502f, 0x4db98002b73401ec72414a225148b4aa424817c5e49188c8fcc0b130949362b00398567280209ed288a4aa251690c5e491817920e2125d969c2158acb01a2553aa95661109463200, 0x12c72a04838ac408423690800512d37cc4504c88554257c974589d4c1d11a084e80056e60929976f028989bea600398c6df311414c21550963950a892236b11fd517aa600070a464, 0x205814cbd470c8966d0aa3576f028989be420018c068d46800128e47002c6fc7ea391e164700013625e800d96153000d95f4e800135c4c80056e6092993abb31b7cc4504c8843aaa, 0x2787d368d000ac847286c31ef1146948c89b0faa550781b9ec04f0318fc0680210011a631fb7d62622810072bf4680176511c37d6262203c11a0015b98842f22a66cb5d13579609d, 0x1c2198ec82fa70000943218008f46ad49045903d817122795d37657c87cf65d4e2a06e9c004022d128900100702706ce4f60018c063f40398008288c01ee4f8626e1a1c478010873, 0x5b95e280047a7004f03180dcc80410e2008f00456581a4e0011a382b93962f68e37c9062a83c0f6030e9cd1e004331d905f46800842b091911a8f732ede0ef31008fe444e1fc009c, 0x8dc321b3d17d4638254f93cb0b021000242b211fd1ebb31b79be548a2c1623f4144600f72c552191c7046e1b51158009039902de25140023e288158012581104065c48f0012080e0, 0x2bb8000388020a252090c5e49182d0ed588f000ac24bb21401043f3044900b6904862f248c1fc74c44350138cc05908007d5602cfe00210fcc0b55b2c49eca648f484006bc46a8f7, 0x3f905080305bad9849420018f15961cd380d1433c38323db084e4c71a10007f5d330b40b5c210e69c2095c9e755f89cc2e73a80092ba20911da61701c5361527a710cba00070f872, 0x96058960027181768400446baf786c30ea005bc48860015848848f2193a00724106e2496900bc8400210ac24b57b2d9627f3a8f474c72b93d08e45c2f8e29b2491086eb21800242b, 0x3c2a42a367eadc00896a12c2a8842001b8dd6a1a21ed6a01fc00cb21265af445bd767f438d508840004d148400090ac84484cc8086754212d00381faec5600241fc96cc7e3f41715, 0x4c8c8e501af096049d3b416c04b83a9a3b095e80e148e89cb46400211007ecb870e662ca64a6e5e5f422dd74365cbf5aa323309150de100c8007a4c01d7400049e8f400401c1101e, 0x401c03c25548b046ad1900064845baf908005f4b0060b0ab857c00080640ee25f00102710faa46c246aadc0032210fd970e9789662968e898060b58391c25289b29ac504200084cb, 0x8e85508001584932cb211fc64bb2b9ca255e912762f6092a9a30bd4623a80d66094064003f90996321f95ce5128e89644e63845c172570c6226d6609406400191087eb65a9359684, 0x14ac16e00879ec3aa9540dd5a0004ccd08005d8c8902b09210f0eba01ec60a9540dcf000391e21e9c01054f878001c8c47c0aa70f07b0e9e000382b9c5067c3e000910e970bcae71, 0x15c38247841cb84a2f2b9c54f1d02385705a3c0021c722b8e26132424d26aad4e4dd84a95420df0f91520c009c2d02d708301011e083004e16ec2002dd7eb70007850af5f8012c1f, 0x225b8dd3443d840b0520cecd31409552a8103080048662b02af5409c45e2454b080032240ac24bb3c225b8dd41b31a2152b9c4e42f3c000d10f2d029a65763b20a683002ec6448, 0x1584864c25682cf0a95408114d73188d40701fa28001205a01b03f0ba81aed70000814e36b800128a450021d01970960470818fe76d56a800133a6a8023a9c81ab59ed40040a02cf, 0xfb9280a0293107ec95aad87a7c001205ed538af9b000090ac64c23c02daa7256a29161a480659ad7140b1528a001d8e0386b800128b45800240b158c98448392296e281c1d91400, 0x518e1881d6cb7c3e9b29380f41a0c9e50ef4618ccb8f31580012793c80058347a38000a9540dd880056a04e2900f869528b122f8002b090c984786c2b4e4d4451217c03409c4f8e1, 0x7f05d38126ba40500866385d8e61900056ffa0271fc6b0902c20f403000f42b7fbf94405199ed460602800f2a1028140012158c890786135114d8392b4f8d75f055c263013980880, 0x390adfefe35848f4a902818f6333c8c8ae38068a0e0aa080a59ae272b40ce05000adfefe5db187e395aad89832000adfefe3584939400335c64284c3a9c4cc2eb997606000adff40, 0x14e42b7fbf824322b8e00c2c38042580b7c0a8d4aa498b498e5599001a00390e0245715bfdfc6b7cb34b4063da72800b61a00aa060001456ff7f04988331109c50ae499300c00, 0x6d890ce7172961f20c1101400896a088007286c31ee0d8881456121635c212c4585caebb6300cb0ee72b40ce1700048e4051635c212c05c3618f706c4456ff7f3e1a22a569e42e17, 0x128184cd00bb94ce244c174acc61900056ff7f1adc4cd02b3e061233af1d8566a8340e17000250a0d000adfefe552ac6606000adfefe359ca1b0c7b8141b110bb35c4065db18cc39, 0x13472a1518db6c3612192ed8c76301782154068c80017091749cc806944208f7b0c80005678adfe128740e5c2503099cad00b8c9ba8b0f99020973b169c28ca005c002b02c3a5c12, 0x4004056001585c0a320306db61212bfdfc6b66b89f2675e3949e562db20ac0036524980004d1c66000b81456ff7f1ac241c6836c4c3266b89f2665d938aa5a640c80017028ac38d0, 0x5902400af6fb78705404800c24f5e01800120285c6406128ce3948a8132a31b1595aa80902802980904800134d04800d94a2b000ac2b0b81464060db6c25004118578e5761787e0d, 0x2f85c000503024b039842060c11824b0e8cf060b5f02a542a8622c1abf598120f2bc12003611c2400028197840408465874060105ae10a35c622c4b824364e5431194c915254743d, 0x2818e512900485c7004af1ca5e0684030af5c981e0ef348180005031ca252017048c240682052cb55b0445a4d37024000503340125e5e10102119603008e10a05c70f60300194c9, 0x240bc242e4b0c800050345056b0279ca241c900485c96158000a068a024bc119603418152796198f170849cc195aad9e0ef220ac008158012581104065c41900204e24f0e1c81200, 0x302bd001025cb08ce61200136e9603c1de5d34a6172361b000703f601100006190ad6061120e07ec012001602b30a6c38b55b2d09a2408201ec6060090007a3f0904800029ca2520, 0x15ac500610826cdc2d230006c2403185021908cb01815708640024030c856404d9105a36603c1de4e34abd305d1b000560619100886057a00204b96119cc3600018642b121008836, 0xc800c04e600440006158c83244089195e60030005606190648811602bc9c11000d84806190ac8c382205d346116204e811088006c06190ad6ab62313994c91e91800365aad89a24, 0x309012d24682d902268c3e4520c4e1b50c3a088002261202d56cb127329923d088000c1157a0032110001432079600c161470864000503861c4070001580f07795cd2f97102c312c, 0x3e9042200028440c72890ca41211745e49180cb94b6f91329d2caa55980782156148320002c4a41218bc923072170c8220630901a0962d899f219000140c1139448652090af05d17, 0x8040005712606a1600014223f0948086384d1140c4f1c82560587cbcaca0c1aaa62b2c18859f809000140c110c93c7209582d9625830139f29a2d830369c399ec4e2818879d0b8, 0x86436903309138aeaf04800034b41400ac754c93222f78643690330e0985ed0030000a06088487f20218e134092232992173090160810b0225874060106ae1668c494234bab1bede, 0x8c0ee16a4490207c0d068001201552ac6e04818e19e963d10010ee08800022204800030e030000a014144600f73ac31330d090b80c96048e53e0100014034b41400ac754c93222f7, 0xe00002975494446dd0d8000a0900c00e48217449327f9157a2e9d92d8230a6462f51c15a03598a500c8001205009dd3604552ad3e3708c00e4826790225054b41c25099142a2f25, 0xcc0d9e1c6505c100d000040a1618aa550355c82116231019dbc08000240a0470ae018597d8a152a0160d4801666ac0ce1600014020981b3c70575786c621e70b71ba0c343ee1e0a, 0x140206048365c7265cc264849a4d66c123ba6c081b652782cc470afc2c00030040a0906b2c252e3ba6c08080b859c2b806168b2fb0d80012050a0c5001b0b00012013ba6c080d, 0x6ec40d10f670282c000480406f07780a1ead32b7022000282402721c050180401bc1de0287ab4cadc06000120170ae0185a7dabc145187b71ba68060000c774d8365c720b27c220d, 0x1230de855459741ee8060000a340c1e8480000825b8dd6620cd10f01029d0220000412721c385705a57945b8dd3443c14fb14aa550200d8000a01049c870145e045c2b82d2bca2dc, 0x48041a726b850189a653242e035d385700b2cbec522d5031150071fa5116af1e8816adc204f978070001412013935c280d060583603112b4c80240a9480c42107490df68368a229, 0x8189a00828900ce0124c9fe455e8ba764b608c29918bd4750182d62801c00050480600820a030069a1103de0023143c06000481080644083c000504851c2b805bec1459430300005, 0x732c248011b48582a7d05400050082606cf038c5887ba02a41c155e31408080e05c1c000081d10901c15c34af4588c1c000301ce52e0c89522907d3ec1c0c000180a010681d9f2e, 0xf07d00df6f0e0a816000141c07068d45afd6684846800b0000d2e130540006068541c72970981c00008142a0718836060e67b2d52121a8b500cd1183800050081c620c81b3d52a8, 0xb02741800008140e0e0b03206cf042002ea9540d446cd160a9f40800004121e6e37598681443df60a0b8000a010b03206cf0384870426505d104404020000e038342a720b2a452cc, 0x578400005048202807072a4f4170c2bc16107a03800050482028071a8395e0b163d01c000481402071a820281711aa116cd080a9f40e000240a06008202963038ba5c99212f54d5e, 0x3f9607ead5814810b84b8c418000483c04f004000120503820280c06849fa350c1e80e00028241014038341c101a8b5e8cd0588d5e0d000240a0e040500e0d549e85218663d03c10, 0x568201d3c2938560312c2a550f97c0a8200002ae12e310700012e6040200005048040e0c390e5b8dd3443c1a31660a014b4699601a0000b75b8a9540801a000081c0a721c8499642, 0x4c908fe43af4893b17b04954d185ea311d4060b58a00c00024020d5684018c45028c040c0001c1a0c390e43c0e402c42264060000a0718830e43907384b6285a03800010281ce439, 0x4600c0001038319f03802092e520680d600e381007ef0018000e0c294010403581c0ec401f945dedf6f1941c0003814120c2916c2ae1552ac28213b1441a0002818020c678ba5d03, 0x6b8e42803092596e1f70a04220401800020702824fe721cb2cb0b02910828b80883c0600038240a0c019c9ae140125dc33c01000020901b115a080128c040000b3e07004100c108d, 0x2848060001004fe030001802090380806cf9740e0b0083a0a130a858101c085c1481a3c58008000101b3e068d4603800047abfc2831251c00800098c0926f020000e05060240472, 0x334c0200018100e5b0200006087d80c000404024140800018030f040000a0234018000200b74040001005b8050001006090580c0004013300800018240a1402000060c3800c0003, 0x3008080a5300800080164004000400b1c0600018040e58008001001]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 480904 372640 autsM_0 autsA_1 autsB_3 specs_3 [] 9 9 511 63 367 41 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 372640 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_1 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 898720) = true := by decide
private def ptags_4 : List Nat := [0x5e471000564710005e27101401728b, 0x5a871000568710005a671000526710, 0x5e481000564810005e2810005e8710, 0x5a881000568810005a681000526810, 0x5e491000564910005e2910005e8810, 0x5e8910005a89100056891000526910, 0x5a2618005eb410005a9310005eb210, 0x526618005e461800564618005e2618, 0x5e8618005a861800568618005a6618, 0x5e481800564818005e2818005a2818, 0x5a881800568818005a681800526818, 0x564918005e2918005a2918005e8818, 0x568918005a691800526918005e4918, 0x5a9318005eb218005e8918005a8918, 0x564520005e2520005a2520005eb418, 0x5e8520005a852000568520005e4520, 0x5e472000564720005e2720005a2720, 0x5e492000564920005e2920005a2920, 0x5eb220005ea920005a892000568920, 0x5e462800564628005e2628005a2628, 0x5a862800568628005a662800526628, 0x564828005e2828005a2828005e8628, 0x5e8828005a8828005a6828005e4828, 0x5eb428005a9328005eb228005ea828, 0x5e473000564730005e2730005a2730, 0x5eb430005a9330005eb230005e8730, 0x5eb248005a9340005eb438005a9338, 0x910620108906201005eb448005a9348, 0xb146201089462010b9062010b106201, 0xa44620109c46201094462010b946201, 0x9188201089882010b4862010ac46201, 0xb9882010b1882010a9882010a188201, 0x944a2010bd882010b5482010b488201, 0xbcca2010b48a2010ac4a2010a44a201, 0x9c4c2010944c2010bd8a2010b54a201, 0xbccc2010b48c2010ac4c2010a44c201, 0xa4a220109ca22010bd8c2010b54c201, 0xbcc83010b4883010a4883010ace2201, 0xa1ca301091ca3010bd883010b548301, 0xb48a3010b9ca3010b1ca3010a9ca301, 0xac4e3010944e3010bd8a3010b54a301, 0xbd8e3010b54e3010bcce3010b48e301, 0x920c4010ace23010a4a230109ca2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xa4904010bd8c4010b54c4010b48c401, 0x924e5010bd904010b5504010b490401, 0xb48e5010ba4e5010b24e5010a24e501, 0xac525010a4525010bd8e5010b54e501, 0xbcd25010b4925010a49250109c92501, 0xa4a250109ca25010bd925010b552501, 0xa2506010925060108a506010ace2501, 0x94506010ba506010b2506010aa50601, 0x94526010bd906010b4906010ac50601, 0xbcd26010b4926010ac526010a452601, 0xa4a260109ca26010bd926010b552601, 0xa2507010925070108a507010ace2601, 0x94507010ba507010b2507010aa50701, 0xbcd07010b4907010a49070109c90701, 0xbd927010a4927010bd907010b550701, 0x9c528010ace27010a4a270109ca2701, 0xbd928010b5528010b4928010a452801, 0x9ca29010ace28010a4a280109ca2801, 0xc000000040ace29010a4a2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xb40000009c0000009400000084, 0x1240000011c00000114000000c4, 0x1640000014c0000013c00000134, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x334000001d4000001cc000001c4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x89400000774000005fc000005ec, 0x8dc000008c4000008a40000089c, 0x994000009140000090c000008ec, 0xadc00000ac400000abc00000ab4, 0xbd400000bc400000bb400000aec, 0xc2c00000c1c00000c0400000bec, 0xcec00000ce400000cdc00000cd4, 0xd2c00000d1400000d0c00000cfc, 0xd8400000d7c00000d6400000d44, 0xdf400000dec00000de400000dd4, 0xe4c00000e3c00000e2400000e0c, 0xef400000e6400000e5c00000e54, 0xf1c00000f0c00000f0400000efc, 0xf4400000f3c00000f3400000f2c, 0xf8400000f7c00000f6400000f4c, 0xfa400000f9c]
private def c_4_0 : List Nat := [0xa5596314b8d53237688c002147337c321d0f88446cd68b485018e36798ad000851ccde723a8eed200140c59ee3315a0010a3b46e3600aec46bd62b0d7400934a06ace007dc70df1c, 0x5795a75678643a1f1088c6934b3a2138f2192d3ddea0ba3800b40e4416800190da5032001b8e55544000ec84465dc68011c9d50685586f512190eadd161f5ca3c42915d89526c914, 0x3a2acf233a3bc1e20d6f0002a167d51c011c1d1fd5e569d59e3147174321d0f8844634b3271893f44559e454f77a82c54008e0e95e569cce275477e3f66eff9ac06074700470747f, 0x49a50347f47bc0748778864e4751da3c00914493de20049a50348f423c0327549141e000432449ef00042926940d328e66f3cb78367f41934768a6f001bd0a37904e63a5d24d281a, 0x789e292241b02d98f735d2800f57b0a692008e05de2f1004705445171fe190e87c42231a59938c4be4fd1156383c05de3480018482af3f84010e078802393aa0d0a30de47d11bc00, 0x269443aae8029842312cdb445ad80176e32bd30003b2715d614b0047275399c37a94fc7ecddff3580c0e94008e4e9bc453fd9c55484f2be190e87c42231a4d2ce884e312acf2bb, 0xa73c400fb9b50ab1659ad06b563ae588fae874002c36074002bd228f486407d004321c6900472954b15116915b8d1fd5e9eaeacde22f311e288241b285327d660f8d62d5cba0d22d, 0x741d145670e89acd4267d20634e3e802c0fba6538294e00538e4800ed3801601d9d44c1da72f8c24169a5c4b4e00134acd3a70002848392003b48003ede342a7d04842658508014d, 0x1185e7205000240201000040a71808011ca552c542d8b4522510879a4fa25579057c6221509a68074030094816800382559b9c8348003ed288f0e134e8930d3a0011cac56ab87d, 0xa152290002e10169480021410175cd08001d1333dd0008e1185e9a698010928168023d21900a8011c1552a96129a4d62310879a66c2e510bc3a2667848011ca50b6154d0156c1412, 0x7b1ad6a4122bb27600a70745e805d864bc86a70013e722f0650d4e003ee3f358f4de7139a61185e9f2715d614a00470251d8f47c552291c964c2d229fce62e7426884bb71aa0b23d, 0x5410a76008e59e7662214f19e809506418955abd41d3b000108462404f0011c094763c738f8aa4523228ba4b2616b4e913b3110966120052a813f7dcee793d9f5388ce35d9647af5, 0x91849b4b5f18a25148b46900e80259d0f3d00134c2bc7400238129d934389e30cd68d36a291686d3a0d2dd0a26980238128ec78e71f0e0a8c322919164a7169c9ace2d94cedd09a, 0x8d2003279a225560454f225043c478327eb53c08c6a2c664f4013e06a7e973f003d5ec0d06800840404989ccb008cf800954a23c344d30a250eba1e115028f0047276d334c3e2111, 0x5f520001230cec9a4e312fa80008e04a764d699a61f10889853d128a52e2cbe8d18900b00ca567b670d4f01878738d458cc11cf4011c9eb4e766987c4222123093696be3144a2916, 0x2eba10ef78c0308b3f7b208f029162614ce95a80402008e4eda66987c42234009134c348404f53d6711c608a230059c32953c868f0231ab30582b5bba56c0c73ad48623004707642, 0x268ad0e895f1784e002118812b008b802a186c124cead1580238193cd112a6987c42220c9e4fdece73c0b052008e04a764d699a61f1088d00c3484006446893cd112ab09ea793e5e, 0x11a2402293b2510e0d08824f8e01e0d4fc824e14c94ad0080214193c878fd444a9ccdf0c8743e2111894512827478362c0d0042926940d1ccdf0c8743e21110c9e44e1e3f2459a61, 0x1b3dd986b1480162d71e0c540270047074563fd9cb4f77a82c460000934c2ba090003a4e3a834011c9d806693aa680a811a40004011c094ec9ad334c3e211130a7a7b40a42016019, 0xa2428d2ab3cc3e2111312ec24ce1189c70aa148c5ae23001c9001f1480238015d1059d0aa21e542991387d40291380152aa1c25e147639866d3444c8f098a1401589c6212525760b, 0x86834011c1189e210f1d804d20d15b39b42c233c5bd4f2b1f41a008e00438256d3788c2c004704f10879a47601268498d35234d856008e44624128d4522cde138023801401c89c0d, 0x78d629f590952d9c56129f44e008e00476278843c462b34b3858f16f53cac253e88c011c0089e210f118ad9c691dc688d4663514ad43a08b0010a85c3446008e08c4f1087836150b, 0x884441a193cd109c624f8ac000d0ca54022715b899c61268729474b381808ed1380238271180457359bce2734b2b0958d5d178ac011c7e3f5ff011184a074bad8945f5d158023801, 0x4aac128847806812112f071c0740c055b0c429048011c014763d1f1548a4725930b4e74e5d9181a000684a693aa680804008e08c022734c3e2111090ad663a20ae824008e09cd30f, 0x6860c2e25d1cc3842312c0249a94cf0192a9f214b63f5a048011c014763d1f15488e601313685e120c08c30007d8508c2f3908c0042314f160806f83030007dc7a3e62212003286, 0x76368c21200470051d8f47c552291c964c2d3980432862f034c4420c2c03861710484c2715832ce7a068005e1d1433c56007abd8d6270047002028ec7a3e2a9148e4b26168650c5e, 0x90018ec83017d0cc5098480001014b01a0000cac04008e004051d8f1ce3e2a9148e4b261683414120e988ea72760f4a06120ac402008e00a3b1e8f8aa4473068280280091082400, 0x8fcb25af1ac06038130ed5c30000ed52aa1d00536ac1d003eeb34fa9d4aa1510e001f6fc7ebfa58d68f3025d2097c86612498c96652799ca09e180000908120900004c764048bec3, 0x8e3f1fafe8f47e5b00814120a3d2f41838860c1145c970e8020c700e0001a0200c71f8fd7f47a3e4296c020504828487a5e83218e0180538dd85920ad52e2509002567b7e3f5fd1e, 0x3f91c8627874005e3032024000680a38017e3f5fd1e8fcb6010282414ea72210483ac764210be27301010c18228b814a050b8e0c1e2e131baad5919c14006db70a227000340401, 0x2108c3a8b6e010d05358214180908b98140006c7002027e3f5fc0a0ca18249f8f47e5ac764210be0415289702e11b1846007dbf1fafe9647a5d2097c86612498c96652799ca03a2a, 0x8e36db867572c8164565b64262d0041a0f08160004a2e7a0ac00806791846008e0340202968284cfc7ebfa3d1f4707516dc151a05ecf090023801013f1fafe8f47c141943238249f, 0x8021c00e00318a45f6ca142616043ac5c0064a207806072b9ca0b07000051c068065a0a13048302f7186446fc7ebfa3d1f8040a09056e424d02432a704ec9160b4783e4b0b00001, 0x49d1daa2e0003402028e59d172d05098462b0f9e8560006cb41426178ac560006c700202090665a0a133f1fafe8f47c302f11b8c564216190526652b7482835ba5c1c2ea11451a17, 0xad2fdf35c2f9506ac9491fc9e3c0f905acae3d1604a1b7383800fb7e3f4d8471f0fc361d3f20ac0632790474bd0d801f683392008226323a87e001e911763e003fabe35000080294, 0x509824190706c302c119401c008e0340401074b414267e3f5fd1e8fc02050482a2c38501eac0360006c7002020906414fc7ebfa3d1f96c0205048283916934a59c388a15d628e2e, 0x471f80a0500004018e035fb2d7f47a3e0a130398ec84209c248e151985ecf050001a0200c71f8fd7f0398ec813a125a0a13064302f118483e9b0900046e332048000d01006392d, 0x401589c24a4aec16367bb30d6250027d503b20a683a000082824180daa554380e002146f399d0e23a0d8025679470783000852541c1a3c048010a4a9e51c1a112341c0005008e60d, 0xd02056130b308c05f44094002a05d24c94c1b03dc02b00335c263150021419b4a8d54031ca904c0054aa8710a3b1ccdf0c8743e21119e07688790c80d3aa7209852e99578f098a0, 0x42834084aa4ddc1901da54944170000401052551c790c0b1541800089aa8d1a055f42c000284a9b158004aa9550e21476379cc322601da6889d539052e714c8f098a040091b88d, 0x4008076906eb6c0c4f1a80dde425d8c48c367c81800b8768c484bb1a800370a379cc749e208b8f08d4a0383369a20914880018bc6800398ec3369a23b94807351e1763618919f22f, 0x2b345a00b04000681b851bce69e03068102e3ba312a19b4d1142991a8a5b8204e09cc0880300076425d8c48c4b6a3e5f0d6279b5863500278370a379ccf08d4a0383369a209156a1, 0x1a0183a120cda688a4b38205e0303000690a379cc5c9a0e9083a00030d0370a379ce88794c820764c212ec624625b29f2f82b0d8dab53c3cc340b498b80019400a516db6e19cd0af, 0x18919f3470e80076425d8c48cca6a3e5f06e36b599c0b2b30c36002798c3c9d058023802008281ab0678ec8cca0c064eb44558ac62067cbe170333730c545605bc81000851bce61b, 0x212ec3000959ccf70c8743e21138ac5a2f198dbb5dcb802866d23718a92986a0280256953ca380a78468880a00050081b1c008dd56061c1e006a42106c3a2101800328c6d8a476bb, 0x3384c62d966b8c2e0f32b801e0001470321b11860000205070322bb487c10180d82000028e034020a0c8aed2801400e34e40286c000d01004151c0432830570c8acea8001ae00a31, 0x30e010dc6d99c1e7f0d8e88ae3618c41e00491fc3e3a6e228ca554e06c000a010043369158dd56061c1e010dc6d99c1ed71985d82c21383c000a01005b8680cda46eab030e0f0db, 0x47048d07f490e88ac36d0501e0001028020d04371b6670c8aed237032ac70780c03c50d0692b196572b06d14bb63040ca177003c0014240c4e41b00008140106c703019b48ac6eab, 0x559a066da02000040d0082a38ca4aa382479161fd543a022f00a410200256733d9e51c370f5a516040827c760400428e679470dc3c9f6e15cd0b008000040a0083638086e36cce0f, 0x558115426128e040a56d9040a08002a5543838a5e140e0cda688991e1313aa140140cc246ea3434074417ca4b90b05db2050002802020436db86707b5008191584ed237030c5acfa, 0x28051c068043369a22ad94040300c702f3c108341da6038629c6a01c9e9d070001cdc13a2076554003800291da2176512f8c48cd55c3e0dc6d6b3149e0e0000a380a00866d344, 0xcda688ab022a84c25040e14adc208140a00010041419b4d11560f6e235aa166b3e8cc3249201540e07000040a00866d344558200c383c03dac130b3e41e00010203268492001c0f, 0x4aa38f21c16511b8d4551e2d26818051f54c678541211700200002050040819b4d11560e0281810216e820000d0080a380a0cda688ab030e042786d8741629210bc1000014701401, 0xa62edc6d12e82c000d0147014090cda40a088d00c5e0300008020a8e0211c123c87288db6e5a4ce6811024feaa5632c8a1b6d024010a37864188e342c19e46048000202050359408, 0x83638090c816d237032ac707801a0052db6e084089c13955101a3fa28740300028040d00c70120802864062940370d02d035a46eab6d88470780201cca9d058f062b16b9140800, 0x108180009050040c060003814ab07000100aa2038000b0601d240b0000c05670600010040487c1600018081476048000e0ab48200005010640e00020700a0001804048b02000040a, 0x8000203021100200038300681018000f1c068e80e000401c188a03800091c068ec100000c700842030000e04048a408000302c120500822380d01074020001809280b0002c1c06, 0x6008100a0905470042f]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 480904 898720 autsM_0 autsA_1 autsB_4 specs_4 [] 9 9 511 63 255 49 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 898720 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_1 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[3,5,6,0,4,1,2]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 775600) = true := by decide
private def ptags_5 : List Nat := [0x5e47100056471000524710005e2710, 0x5aa710005e67100056671000526710, 0x5e48100056481000524810005e2810, 0x5e6810005a68100056681000526810, 0x56491000524910005e2910005aa810, 0x5e6910005a691000526910005e4910, 0x5a2618005eb310005ab310005eb210, 0x5e46180056461800524618005e2618, 0x5aa618005e6618005a661800526618, 0x56481800524818005e2818005a2818, 0x5e6818005a681800526818005e4818, 0x5e2918005a2918005ea818005aa818, 0x526918005e49180056491800524918, 0x5aa918005e6918005a691800566918, 0x5eb318005ab318005eb218005ea918, 0x56452000524520005e2520005a2520, 0x5a65200056652000526520005e4520, 0x5e2720005a2720005ea520005e6520, 0x5e672000526720005e472000524720, 0x524920005e2920005a2920005ea720, 0x5a692000526920005e492000564920, 0x5ab320005eb220005aa920005e6920, 0x524628005e2628005a2628005eb320, 0x5e662800526628005e462800564628, 0x5e2828005a2828005ea628005aa628, 0x526828005e48280056482800524828, 0x5eb228005ea828005e6828005a6828, 0x5e2730005a2730005eb328005ab328, 0x566730005e47300056473000524730, 0x5eb330005eb230005e6730005a6730, 0x5eb240005eb338005ab338005eb238, 0x5ab348005eb248005eb340005ab340, 0x99062010910620108906201005eb348, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010a14620109946201, 0xa44620109c46201094462010b946201, 0xbd862010bd062010b4862010ac46201, 0xb9882010a9882010998820109188201, 0x944a2010bd882010bd082010b488201, 0xbd0a2010ac4a2010a44a20109c4a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd8c2010bd0c2010b48c2010ac4c201, 0xb4883010bda82010ad2220109ca2201, 0xbd883010bd083010b5083010ad08301, 0xb9ca3010a9ca301099ca301091ca301, 0xac4e3010944e3010bd8a3010b48a301, 0xbd0e3010ad0e3010b48e30109c8e301, 0xbda83010ad2230109ca23010bd8e301, 0xb20c4010aa0c40109a0c4010920c401, 0x9c904010bd8c40109c8c4010ba0c401, 0xbda84010bd904010bd104010b490401, 0xb24e5010aa4e50109a4e5010924e501, 0xac5250109c525010ad0e5010ba4e501, 0xbd125010ad125010b49250109c92501, 0xbda85010ad2250109ca25010bd92501, 0xaa506010a25060109a5060109250601, 0x9c90601094506010ba506010b250601, 0x9c526010bd106010ad106010b490601, 0xad126010b49260109c926010ac52601, 0xbda86010ad2260109ca26010bd12601, 0xaa507010a25070109a5070109250701, 0x9c907010a450701094507010ba50701, 0xbd907010bd107010ad107010b490701, 0xbd127010ad127010b49270109c92701, 0xbda87010ad2270109ca27010bd92701, 0xbd128010ad1280109c928010ac52801, 0xbda88010ad2280109ca28010bd92801, 0x40bda89010ad2290109ca2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x11400000094000000840000006c, 0x13c00000134000001240000011c, 0x17c00000174000001640000014c, 0x1d4000001c4000001ac00000194, 0x5640000055c0000055400000334, 0x5940000058c000005740000056c, 0x5d4000005bc000005a40000059c, 0x7940000078400000774000005e4, 0x894000007bc000007ac000007a4, 0x9a40000099c000009940000089c, 0x9fc000009e4000009cc000009b4, 0xa4400000a2c00000a1c00000a14, 0xac400000abc00000ab400000a54, 0xbbc00000bb400000aec00000adc, 0xbec00000bd400000bcc00000bc4, 0xc3400000c2c00000c1c00000c04, 0xcd400000c7400000c6400000c4c, 0xd0c00000cfc00000ce400000cdc, 0xdec00000de400000ddc00000dd4, 0xe3c00000e2400000e0c00000df4, 0xef400000e6400000e5c00000e54, 0xefc]
private def c_5_0 : List Nat := [0xa0d4ea9429144a5f55a1c922932ab5124b1699d628b268ccd2b34793c6a6b5aa44a2375ba4dc23a00b7dc2e24125346e00043a6041710001018f5b80002a5219a1ede00884a5056e, 0x54a4fe158741ee22827afe21100047c141387c2018293e5c5808d838e0288b4291a52008eaa816140cb812677148cdc51f004410482004723b1f94caa57369f4fe9f50b0c86232e, 0x2111243218004a2fb6db25200884743c316fc7e1eed3b881d814192a922852895993292cac04a2fb6db06200640345484948023a823f8561d7127c7c01100f09c62df880023e13, 0x9c3e570e274bc741f60295c02f1d8b5111e9023d96c490842450a91990deb47c81196005fa2d0a2f60081c426850b020439780064bf45a14a25664ca58086103884d0a1610c1f2b, 0x4308034e2134285884449a884d89780196318ea087432600b4328d498f826888fc3e1c2f16800623a600c83ee016b2e211d412a92e132bc7e1f0e649385a0018c423a82b885432aa, 0x8ea0a2031658b65eaa45a1426572c91a3f0f64346564d873d09c7d648b4003116afe20199784d149355880661a7109a147e1642d126897800283116afe211d4147e1f0e270bd5cc0, 0x1e2b8010f26db21c59600e17e8594944acc92680058be135b4b2003f43d5482271195cc0162f84d0b06a11126a213609a0017a457c3b23001eae23b9cd4a70a52de961d17b006200, 0x564a52e0001400f20481a1c90c800029e70801031628d33934011d5504e1e2d18918187c053ce1602572c51a67188021e4d852b98046644388c001c2fd0b292895992c80009922be, 0x16a089ac858a5cbcc97113400c965b2400822f1b13e3e322621410151a912cb002a904f36f809626c2e22d3ed71c0f8c8b05d3d88ec9002c61ed16c171da7752a5dd870289596ec9, 0x5504c627f0ac389e87182457c3c188023aaa09a086202801e4e60481a60903100134631d5504c5ab164b612e5c6f8c400130537dbe002f1b1c48b5719c5ccb85b2400318eaa8270f, 0x2e08562de741c4582a91bec9011001dc46e06f044fc2a8604400ab4113530873bb81d2110eaf920231bb78fc2a8625c004f4c21cee30702f846371e3797e7e3e8aa184d000b63a82, 0x42224aa45501a0bede088004c371e2ed7600743cd145c5880ce2bb5d800422a6f3cc010c7d894e2ac7400158ba23ab000a45387592004baad044d4447a40be480fa42375048822a7, 0x4984e1d0f640bd62ac20a5c0087412347cab498693a4542258426053a4c00310c8505b1d411361c13558692e5208a347c9d6a1b822000ca5d561a41136d96308d92da4813325d0bb, 0x382dd48000c80d9ef405ba0fc6b17429a22639a61704817001eae239ba00011188505a135db51625c6c35cd8bb0000806ff6a001d8ed3baec001118864282d8ea090e8d1f4b1112d, 0x7b4289059665b09c820053c1209005b91a98244b67d4a960b57cb71e1e57031005b84d4ba653a9a2d00475042d1885032114baec5cb1521794e982e0f93c11002c5a2a02e2914ec9, 0x1795d6026850405843218006451428fc016e68b8822310c8101809552c5821387b607e824bcb694b77b4b2234b17c489cb689968c6c418802dc48661388f0e5d14470854b802dcae, 0x5b862d17104432040602554c109c3dda3f87138863a2895e222f892d9604896bda586389b94b457005b9111e47c807721602c24421243ba4657000400ef828802dc4e04a451685, 0xb70c5c4981f15cceda229b8d4db6117dbea72b802dc314c0fa54887104582416d1b8d49f6dc29c8262fa4dda132b802dce208b44625746a60523a243065b3ea512a5902169ed7031, 0x1f8014aee3c13000488101c98764b118004336188b6a5218013e5b52bb8f04300045c4312b864180955304270f3619214103f1aa1689160a88cc01f8ee0a43188013e6c37368d800, 0x7a81062460c84554432604db0708440814073d9da06e44b1a09689660a8b0af568f0ae00b706462110602582aa09c3c86d102118a24c3852a047b3b40dc8963f12de8cc1f9396f4b, 0x7002dc5b962225c1d9821e633299cd26a6720b04b000771e1c00b35b8d9e64018381c001f980f09d700380c0b7c03801369f0fce0d12b80255362d8fc003f7a95e7c0100802dc3f, 0x7721cf07611bbd64602fa81b013008001c312b804225877130f0760a382040b3cb06064a011253414005ba5b2c2dc8d1b220ec863d202c002dc312b80422f56890c280e2d962592d, 0x7a0cc3a590182158be7e0ac6200070042a7f089e1c01443a34a43f21b041614000cc3a235f050016e00854fe119b3b89878703a4164f60a1ede23182f81c00b7044620107050e048, 0x63378aa3f00165f82515af86200b70042a7f0705062871987638be1b8f1bc915f8b0550c650acfaf48380ca0ac07002dc14071c002153f844a44f60b1ac36c8715426de552ac1693, 0x90004016e074fa5b2ca50042a7f0a2609e3e8752d1a13480cd4e215f04c016e00854fe1107260a44f24306c36c8704d54ab4982c66f4704140608560c47e573a03800f25c8dcae00, 0xa80022874c43502378704c2c8f518742800552ad341a29a582600b713e1a812ac392c16552ac3411005ba3961278c10e0e005b822010a83a5b3ea54b026ee9196244989093e971e, 0x108add4aa558dc348f0880002114385060216eba81437152fa0e3a05a4456001b8591e2a005bae24d1080022870a0c110981ca057ede755c4eebe160aa182b3eb9a16635a978b8dc, 0x27a061c55072207c8d1b8a908aa558682800070440298439e046144423d7c201d37522bf058a44e1a7030e170c4d98caca175b40c0755904400300ec35d2810a0000211438506015, 0x2eb149821005bac76cb5592db65b459ace15005b89f61b643502550c4392c841b8d180221d8d922e1b68942800b08482400b7006d60e0893ec76c86da82964b6d96d166b3844016e, 0xc850442a96d025941a150e8946a3d2292045a16cc8c515002dc0108864282a7089560477f2f4082a00004386f7f2f4082a005b89c2f5808800010886428a589a7cd8b4023c59a0c, 0x1b80022120086428dd260318a31000e878be15002dd118900422190a5ac2a30108aaa35ca9d7aa95f15d5ead55362d0087078b141821005ba5b60960ac016e88c48036b0a8c04211, 0x2dc958a391d0e4016e08848322148aa80214063c61402084111e471e0ed603a0049a4e391d2d0b664628e4011c474a07200b704424214447a41219106522aa91a94621f5b808e503, 0x88002212008642839020e9e2a518830eec51880002110c850087078b14183a0004424210ca445488008516839528c4eec5320e87200b704424210ca4454b44447a4121910042924, 0xa806d71ca7d8ad368b2d9ecc2100044036bb0c342a1210a3c2caa0c8695615000d17e2a10884003b1ab021c34108021f0e400480001088642421488a86e3186a04310e478d076c0, 0x10aa8721949d5c2a116489aa352a9876ad544c554909e4eb44be454b0e8016e5524deae22404d342329a1026000c869563900084227c058d46e007ab88e0311a8009877528c4016e, 0x3e42c98000a84402c0178ec981945935e2cd06028cd0985894760002009784d005b8220143a3490f55e009e2cd33930008f1a2fc543b600fc002108aa83239098e9208f1a04c016e, 0xba185e231a3c590d41524472000882a11073e0d000aa1c88c016e0884c2c2344a10a634661208ad109802dc5423911a0340008426161f844683b263d5c47011a8c4600130b2140a, 0x1b21868aa0ca4c5c0b83bd0060866ae8ca2745020016e08805e2dd170b8016e0880468f16eb21a8e81e131223400225083b66109b0d7370ec016e24115a23b005b8230f400549c01, 0x20030610aa826f108b75d07e013e81ad13535512cb162f05800b7005baf124010e6981700002f108b75d00883084067955344046a82338f413005b8421508804270f27200723b, 0x5b8902e005b832131b820421100bd5a22c66b54066a6f181303e440e8040a7d0b000f56899c5800b7020421100bc5bb06741f8262e688b0d4196ab38bc981f2213a3a02835f413, 0x16002dd2d1080022211b8215435050321623689b0c808000b930313808c000810804322c17260e0347e9ececa36f08c0a0d7d02000190080ce6ea3b1e19cef3017db8a036809a434, 0xa62456e2802002dd4d0600022089f08658aa050b02a0c7143062632d961b2041a4086ccc3d9d80f034b12c0800b71186c00b71386800044f8432c061911a295703000f5689f0c90b, 0x44f8432c020646c0b9d844590b1b8e454b8019ee040b004f8432c1b5285a39714dcb039005ba7039005ba74370021d1a0c1b002dc3e06000113e10cb2941555028094e85bdc1802, 0x350407ece00802dd5f0400008139f086594a00bc422dd740640636168a970030004410219f4b276040c828720b1b810016e9c82c000b050227c2196010323615241702701adc1400, 0x6b1682600052d05c7062844000c2db14140000c711c9152a883e04005ba4403005ba4202000042215023c5ba13740867c2b9600d5402819e4e4d1824014a64061e8b608ae429315e, 0x807c26155a192142833b819a3209800200728bc850160c3821e800a8006c13171e4e60762841e4160c3b61e71403fc26000f8d9680c2db142064850a0cee0858c84ebc601c470f0, 0x470145c0738055e4160c04a1e345831c480500006388848a3952aa150123d200100e46134a8d822105a0308664850a0cf0b6689c64af5e301c1052801448f263860690f028006c11, 0xc71111e48a3952aa900a804360181246110804d2a050aad01864850a2162757af09202000b8f207790583012878d100cc7f9242a0000c715288488a86c048f48004039184420aa, 0x4c2a36469b02e00954da7c110a800020202aa5540846ad02007790583012878d05e174304c000201810d9138a1922d5c8c576bc2b04020012a048d80a00b74480800b74440600, 0x8101c1a000085c2615552a4052c360856835038601a0d0000426020181152aa07ad0d9130503c000706858300f0903c00010b061d10f4a888940f003c99c0d861f41e6985a304a0d, 0x4229c362a9520d01098215c85574f83085b44ca076c3c82c070003404030244e281d8b03c5a26a5460220000835c4c50a14866830780002020181026155485c1e0d8982822b4, 0xae022ba30688e44602000340409078c43a090000412aa5481c1a024c388600e869486683078002c818703800070680a6c0e0eb881200068080f36048741e07000340407078c43a07, 0x380002025486c349854031425a04289321e779856672033c60452173440c00b70f41000010044d4f05d46b8a9a9574341b0e8c150981c870de2e434046807000081a070489a9e0b, 0x3b898a30b0aa4341b5583a1a332920c10000081e3888152397e08100780ce713818000200c71521b0d22144a60516942080000404078e220548e54afc521a0d81840a253168b6a1, 0x9e44d44a99ecb138203b868362141a49de252e36c80c333025d0f57c8b8149b03002dc47050000202030203b365486836a201812269c2f284eeef2e36cdaab1834c1c09000080206, 0x1c0201000080c0101810341b4a0d90e8d954b1384110a0d2b1b2f2a0393c8ac5e7b198d0040008030d810000380836080001402a9038000c050a81400020081c0c03020203b36, 0x8008151001]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 480904 775600 autsM_0 autsA_1 autsB_5 specs_5 [] 9 9 511 63 255 49 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 775600 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_1 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 1039728) = true := by decide
private def ptags_6 : List Nat := [0x5a471000524710005e2710005a2710, 0x5a67100056671000526710005e4710, 0x524810005e2810005ea710005e6710, 0x56681000526810005e4810005a4810, 0x5aa810005e8810005e6810005a6810, 0x5a491000524910005e2910005ea810, 0x5e69100056691000526910005e4910, 0x5ab310005e9310005e9210005aa910, 0x5e2618005a261800562618005eb310, 0x5e661800566618005e4618005a4618, 0x524818005e2818005a281800562818, 0x5e6818005a6818005e4818005a4818, 0x5e2918005a291800562918005aa818, 0x526918005e4918005a491800524918, 0x5aa918005e6918005a691800566918, 0x5e9218005eb118005ab118005ea918, 0x562520005eb318005ab318005e9318, 0x5e4520005a4520005e2520005a2520, 0x5a272000562720005e6520005a6520, 0x5e4720005a472000524720005e2720, 0x5e2920005a29200056292000566720, 0x566920005e4920005a492000524920, 0x562628005eb120005ab120005e8920, 0x5a462800524628005e2628005a2628, 0x5a66280056662800526628005e4628, 0x5a282800562828005ea628005e6628, 0x566828005e4828005a4828005e2828, 0x5ab128005ea828005aa828005e6828, 0x5ab328005e9328005e9228005eb128, 0x5e2730005a273000562730005eb328, 0x5a673000566730005e4730005a4730, 0x5ab130005aa730005e8730005e6730, 0x5ab330005e9330005e9230005eb130, 0x5e9238005eb138005ab138005eb330, 0x5ab140005eb338005ab338005e9338, 0x5ab340005e9340005e9240005eb140, 0x5e9248005eb148005ab148005eb340, 0x8906201005eb348005ab348005e9348, 0xb1062010a9062010990620109106201, 0xa14620109946201089462010b906201, 0x94462010b9462010b1462010a946201, 0x89882010ac862010a44620109c46201, 0xb1882010a9882010998820109188201, 0x944a2010bd882010ac882010b988201, 0xad0a2010ac8a2010a44a20109c4a201, 0xa44c20109c4c2010944c2010bd8a201, 0x9c8830109ca22010bd8c2010ac8c201, 0xa9ca301099ca3010bd883010ac88301, 0xad0a3010ac8a3010b9ca3010b1ca301, 0x9c8e3010a44e30109c4e3010944e301, 0x920c40109ca23010bd8e3010ac8e301, 0xb20c4010aa0c4010a20c40109a0c401, 0xac904010bd8c4010ac8c4010ba0c401, 0x9a4e50108a4e5010bd904010ad10401, 0xac8e5010ba4e5010b24e5010aa4e501, 0x9c525010bd8e5010b50e5010ad0e501, 0xbd925010ad125010ac925010a452501, 0x9a506010925060108a5060109ca2501, 0x94506010ba506010aa506010a250601, 0x945260109c906010a45060109c50601, 0xac9260109c926010a45260109c52601, 0x9ca26010bd926010b5126010ad12601, 0xaa5070109a507010925070108a50701, 0xa450701094507010ba507010b250701, 0xb5107010ad107010ac9070109c90701, 0xbd927010ad127010ac927010bd90701, 0xad128010ac9280109c5280109ca2701, 0x409ca290109ca28010bd92801, 0x4400000034000000240000000c, 0x94000000840000006c0000005c, 0x14c0000013c0000012400000114, 0x19c000001840000017400000164, 0x1d4000001c4000001ac000001a4, 0x56c000005640000055400000334, 0x5ac0000059c0000059400000574, 0x774000005e4000005dc000005bc, 0x7bc000007ac0000079400000784, 0x8ac000008a40000089c00000894, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0x9a4000009940000092c0000091c, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xbb400000abc00000ab400000aa4, 0xbec00000bd400000bcc00000bc4, 0xcdc00000cd400000c1400000c04, 0xd0c00000cfc00000cf400000ce4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xefc00000ef400000e64]
private def c_6_0 : List Nat := [0xf2744cc36590e8400522ec4c1f4ed04005e985a170a8234d5cd36774e2733b9ecfa80610629176260fa7418000f504189da130d96430600260b6a0500008241be2d000884953125, 0xb4800ec857c440001e0faec3e00391cdca730044130980017a6131544d08d685c0326732a13e16c85328793a2865a957e400301d8eab25818005e984c55134064ce65685c118c341, 0x2ca747e2661818004a55334da0f7f339d2592c8024c735907d31279412e200767aada56a0380090e53292954cd085a801264c49e504b4f5a53af81f8a0ca9b5fa7c0e07002755a24, 0x7f1a4b20060364b2f83e9947239002fdb0391c800f4616e16400063080ce342038024c7372ac164756e374060300018e27503b94c2060001a4c9e93a62508739ac83e0741185ca65, 0x806dfcd8741f4200003830e639932c83e980300d3c3f19275b25b24199a4590049a4e98944a654b295b856cf00b8e40007031c4bc0c6036660a81cda16cb82c9183c3d4e83000db, 0x932c00e000301c19264f1cc06b20f840b2a95b122d20600018b2c03301c18731cc99641f4c279f8f43785e0ef53f5a1fd692a164000c93018b2c03aac4cc07398e530932933d566f, 0x2a1adfc10004940c0c08118b6a9572664c7303ac9761f102e84a6051030004624499601000019a2ad061c8d6103482d641f06002a10e5d8482000032b5a207389a5675010aec1800, 0x589d494d971a690c172cb287cc41c43ca83384088003f20b10b20055a6c7c3f1132a6a869b3f05222004955a5b5d0e47200302884a3e5e8e401259349e5006392c83ead2692072cc, 0x494180639088e2466cb8da2ad071a43c4a872d1406d09244149f7542c60381ab61147b652a884515eb54aa220023d1d0e250024a720601a4c9e93aca501f5696c904d080e44420, 0x974b406009295125080f00018220cc98e6b2729d5c4e30b8640125110300c7123389a2ad0c838d21ea8544950e36849229f7543060355f169aad42a8640042618d46ca67bd490035, 0x9327a4e73594a03ead2d9340610240e444320f26d0c20602c4ea03004964d27942c93d5eb3386c1670bd86cb62b258c440092c9a4f28031cd641f56936532a0c8325e034307a572c, 0x36a7d22710c9085ec07e92d24cf731d83200928180646688315a0e34c38246d4f8c0e286263017c420f0024a0601919a20c56838d30e4892832ff7cc00a4d56a1382000928641806, 0x60024a812e1d900c00334c8ac16d0f00c009280c9a06610f40c0023135b606004940c0c01919a2ad071a61c6d0927c60100f0657cc12280c0125080780c03233455a0c071a61c12, 0x7eb412c5d78a119e8d6b4149a140000ebadf60b6818874b26e1e1d1b2d5922102aec200060b68780c0000e4b5db339ace9e0333d560c6fb68f04d4b3461491030024a5d22b415814, 0x789910af7110012f0f703c528f2709883c009280ebb2794caa569e88c4a29158b45d2d0f703c432db4a3c9c2620c8024a7443935803f148f19ebe1395892bc8c064012508018d045, 0x92d76cd672d2dde2962c3f59a2a08a70200092d740c100a27a4f29954ae593596cde5d3a9dcf27f400cbf518cf0f4209a2213adc369b1fa743eb25c17e5e070300108857b89c00e0, 0xaed993d27b3ca6552b9a87a6edb9d4ee793fa0040289687b80323c1b0a980c96b1d1107a46c0dbcad099897010003057c741fb00320001b6db4fd152f87e2b603ace87d142fc2800, 0x69da0f4b87b3728217353e82000929149a5d3c34c180001c940c4b2d16c204460030266873175a6786db087a0600031fad04b0f0bb0f78a71081d0c2e56660098024a030316cb44b, 0x9280c0c9329249b6da7ea1c9a0c93278649b601d0dce5589a840216a2bc8e060000e4a936d9350e9238114d0c0a80c819359c4e6773d9f50020606e220f4d1569280b03598541800, 0x9349e532a4f44624066cbf0e86e72bf48e53b34aecf1414c557b168c45c200001c964d2794ca93cdb610d2cd2bb3cd6593796cea5d3b9e4fe800c79384be079783000944ac3c1800, 0x7e0402751a95a4f0d169a442a23872f81c2e1fa9c200046235ac13004940c0c43bf09b2693ca6549e08305b43e29d9a57679aa366ed19d5a276b89e07e7e9da01e84cc9080024a5a, 0x734e03d399dcf67d400ab59a290189ea1cc91686c004a48bb9da8256b4c2a845585401252987800190a170f0ab68ab42a1d000ceb01b004948819004949a14004940d264f0310e4d, 0x18341ac5d3012922ed5b3b1dc0e41ab46200481aa1c30003886ec36590c5a0092950540092914520001b7c460001b08440001b6c3a00080190e146cbf0327033b05b550ab86c3b35, 0x1108ce029089a1a1052ea3456ea16a10c0f803000e0d914d42ae11ac3985a762eba9a03008802a0706c8a45434168c5d4769ace2733b9ecfa8060682b1a66a42c396e1108802a029, 0x56292d0187b08c0006a18424f1a8d8ac651e0e8884670168a5a105303e108ea46be4622a188024b1d190024b1c15800441d1a53c3600928442200add68220092ca0200003040361d, 0x31e84cc518801f32118000460644226122d0001a861093d383a1b8d46c462b498c9f31e8fc8640230001a86109388c527011076351b168ac651e189a0d4307cbb2162a300dd28d3, 0x849db4fd340e00006a18424f5c08d386b4f49565b4fdab9a06a001681a861093c6a362b1947a3f35900c126926d3f4d1389ccee7b3ea040094ebb40c570340f8d40003518d00023, 0x900c2441e91b40782c1b095ce1e00292483c0053c66330001a861093cd072351688ce02934365a08b2ec26623c63b1882340f81414b85a2d9665f1c8024b321e0024b331c8000d43, 0x158ca3d359c4e6773d9f500476818ae0681f030003c0616c0094f975b445423000d44606a1d387039608cc3c8c7e22d8c2f1d3ec3c0016c1072c11c01a861093c6a36c7158ca3d1f, 0x67bdc4e803cbe04a009294846000354095000b051a6ad3b9e40ab60f0024a4c0b0000c894524c55074aa520c115685812055d844007a3ebcc2200030428727ae0443d577cd66351b, 0x160ac5b538d46c1e0092d505a0092d545800a85a1dab75c03c1e00801e2d0ee128000c1144a29d62513a35224a8005828d33e1ddda110040e048e138000c1175a25141e46bf04692, 0x3ea281f307c2dc1234133247e436583c0089089f41e780850e891e938c85625a28905834a382690bba4d32942d078024b4b168024b4616002351b12802a1511283cf0108f55a4e32, 0x89f4f4f816801cd21aed79af5f900963e2b190b0015daf03e3cd7af8c84a2b088000c160a03c1e00031e0eed307800227d079e9f0780850e3d27190ac4a241a0240abb048000c11, 0x8683401305b2e1e4f00b868000684a1990c921844000645224135d08b9858160a04c5a27689f6d0f15bbc9701a048000c8945024222c0a3982c13818b5a2d347a38f27c778b40009, 0x984d51a15734d8469e6c8642a00034250d0280a442e00982d81cec8104c2600034c21216435a1701f1a2bc22267c2d850bf0d0346e170c09dec640880006e4138020cfa4924c5c0d, 0x1a2b4f40e07ad9f00442abc224f6903801252d0440034568381f698f2784a321583c0119980901c000302612860b03e601168b4d5a130b83976127d8702afc4b09cc0076e1c00e00, 0x4382a860b08b4cf40f010000c7f3cae42200030449eae058000e05059e81f430100800bb5b08502b9078000c0702a2012d10f23416fc81aed1e217d8712cf73cad97280058000c07, 0x101c2810a1c264e5002828080314ab0f25d693e108020000d6a03000180a02048521250a181d5cbb54880f27a5d0280002048521250a181c0aae5d8840a009296c0e00038380a02, 0x853a4e1b6310d36a10c82800021102400060181c2c09a681c00060b0a42127048000c0501abd582a3c8240e0a7815c0e00031e5a484403e01400031dcbad704800041d028000c09, 0x4d8fc86a5050000d430080400070201c00060203808000303a8601070000cbb04080140e000240a02030290c0c05865569b2e10c7abf7e18cd86776828000504a85b23d058000409, 0x3801410000481580d91e814000203014120e0082a9d090da2810a5628ec6f0f06804000604814020e43028400b648de0c0d4bc3c1400048fc86a5058000406048310c010502c1019, 0x31dc04000100e61130f8141009010024b12048024b11040000e020600801430381c000201d383e1b0281c00095310480cb028000c070080c1010a1c264e8a380140600030090c0c, 0x20180402000101006000100d58020001c0c16018000407]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 946323 1039728 autsM_0 autsA_0 autsB_6 specs_6 [] 9 9 511 63 213 45 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1039728 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_0 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,2,1,4,3,6,5],[0,2,4,1,3,6,5],[0,3,1,4,2,6,5],[0,3,4,1,2,6,5],[0,4,2,3,1,5,6],[0,4,3,2,1,5,6]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 1684640) = true := by decide
private def ptags_7 : List Nat := [0x526710005e2710005a27100c01b28b, 0x5e2810005ea710005a8710005a6710, 0x5a8810005a68100052681000564810, 0x526910005e4910005e2910005ea810, 0x5a2618005a9310005eb210005a8910, 0x526618005e461800564618005e2618, 0x5a2818005ea618005a8618005a6618, 0x5a2918005a8818005a6818005e2818, 0x526918005e491800564918005e2918, 0x5ed118005ea918005a8918005a6918, 0x5e2520005a2520005a9318005eb218, 0x5a652000526520005e452000564520, 0x5e2720005a2720005ea520005a8520, 0x5a2920005ea720005a8720005e4720, 0x5a8920005a6920005e4920005e2920, 0x5a9320005eb220005ed120005ea920, 0x5e462800564628005e2628005a2628, 0x5e2828005a2828005a862800526628, 0x5a682800526828005e482800564828, 0x5eb228005ed128005ea828005a8828, 0x564730005e2730005a2730005a9328, 0x5ed130005a8730005a6730005e4730, 0x5eb238005ed138005a9330005eb230, 0x5eb248005ed148005eb240005ed140, 0xb9062010b10620108906201005a9348, 0x9c462010b9462010b14620108946201, 0xb1882010bd062010bcc62010a446201, 0xbd082010bcc82010b4882010b988201, 0xa44a20109c4a2010944a2010b548201, 0xb54a2010bd0a2010bcca2010ac4a201, 0xb48c2010a44c20109c4c2010944c201, 0xa4a220109ca22010bd0c2010bccc201, 0xbcc83010b4883010ad222010ace2201, 0xb1ca301091ca3010b5483010bd08301, 0xbd0a3010bcca3010b48a3010b9ca301, 0xa44e30109c4e3010944e3010b54a301, 0xbd0e3010bcce3010b48e3010ac4e301, 0xad223010ace23010a4a230109ca2301, 0xb48c4010ba0c4010b20c40109a0c401, 0xb4904010b54c4010bd0c4010bccc401, 0xaa4e5010b5504010bd104010bcd0401, 0xbd0e5010bcce5010ba4e5010b24e501, 0xa45250109c52501094525010b54e501, 0xb5525010bd125010bcd25010ac52501, 0xad225010ace25010a4a250109ca2501, 0xba506010b2506010a25060108a50601, 0x9c526010b5506010bd106010bcd0601, 0xbcd26010b4926010ac526010a452601, 0xa4a260109ca26010b5526010bd12601, 0xb25070108a507010ad226010ace2601, 0xbd107010bcd07010b4907010ba50701, 0xa4a27010bd127010bcd27010b550701, 0xace28010a4a280109ca28010ad22701, 0xace29010a4a290109ca29010ad22801, 0x240000000c000000040ad22901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0x13c000001240000011400000094, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x5740000056c0000056400000554, 0x5bc000005ac0000059c00000594, 0x78400000774000005e4000005dc, 0x7e4000007cc000007ac00000794, 0x8340000082c0000080c000007f4, 0xab4000009940000089c00000894, 0xadc00000acc00000ac400000abc, 0xbb400000b0400000af400000aec, 0xc0400000bec00000bd400000bc4, 0xcdc00000cd400000c2c00000c1c, 0xd0c00000cfc00000cf400000ce4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xefc00000ef400000e64]
private def c_7_0 : List Nat := [0x968e06c0063bc25a00730a8d22894ca8266232b9dd0e9750f8586c44cac68eb96000322a62b0d30960b4ac00813f84a540073194c464338b25200144a054984b0a450004ba545328, 0x3985469144a65413958d8d83600398ca62140ac7c851b0cd4a221c0d800904c25a5c616c358442200365ae22970004c2a6ba5d2ad91124000e63119456e7743a5d490768d9dea5, 0x355a65e0f000264227a6cf04827351aa0a068006d2c730a8d22894ca8ca0744909364806b51aa0a03800512903cb1cc6232b9dd0e9753aca65b4d8359a1e2eb500e0075bb9d890, 0xb0d800eb48149e0c82f8995e3600215182f0900104800903400e6144a6546232b9dd0e9750a8d213960d9d6900383512532da6c9cf02eb204a5f1c300d819038003c0a6a348bc4e, 0x398512995034266c5b888440073188443811000b01a62318b24f000a00e8473195364845848ba621b278346c5b88870360001c508b4aa5dcc6232b9dd0e9751005e6c0d0d98cc4, 0x3608880855107c44002c240b4c662058f0001401d08e694ca81a134aa5c6c7842900d858481698cc40b0d800c5618592000730a2532a0684c6c074213cd822201e0f0002e87d4478, 0x163c9e63464971341c0f8783e0014034d6070a068f65c003c60e221b000583453088002873188cb299501c1a2216224688f02345a05c03801cc2894ca81a1303a552e841b1393678, 0x2a000266c5039412875195064a9521587ac06084064001f1405ca02502570a31c8f55a6e001c8dc2e35800ea711917000076d0f83e398ec98b9274d0703e0003b687c281b034ce6b, 0x7c87c64130c970d6c561be8b26e2a0000eda1f36db828099b028fb82b760cf26f871e6e11a38d129372011284f0d319885c359b962b2288c8a8391d2a864000d13d8226082958056, 0x3850327a2e0000eda1f4764d270e26828542e1e832540001db428354aa0f108e838065c0000c10c9018007221071901c0003b687d1d9349c389a0a47a3e281a22458f27a3d5eef8, 0x102f0640003b69b6dc140f83e54100e46c5c1904c546c0a0660add62b0e0cf22c871e6c0640d020946095c3e0003b68a8391b07c7c289519c58f2798d1925c36268181c0f170005c, 0x633117a59130413cab1784968b22804800070a4160c1c1407cc92a068d926044a33c9e260832180561b0000e1482c1838280f992540d1506528c5618c8085964338ae10608d80025, 0x3500128ce0217000076d36db81482b760cf20e3cc6c5b6415032321b0000e206d36db8146e8a03e649503508120d1690abc082b05eb345ac4a0540001c40da6db71ba280f992540d, 0x353d178f57b1a800f255ab1e8457aaf5ec6a0001c412693c7a3e280f9901b2a098d8d8da6db705425428f0b86a29b7464bd55ab08a5c0007c509b60b00d44555ab8906a002b11848, 0x8345c9d058c26d931929971e71c790d8011b8d17000280f9901b2a098d8d8076d36db8208f49a3f272e210803b42898d46e4da79804845abc8a4000374d653370014cc9241ac00f2, 0x3700108344a24c08500007c50854f06834005a2c8a04f002cd6250200000e141413d285763310b2360000c0eda8e8381c001407cc83683c400603000a03e6403b681b2a1b1016e1c, 0x2882800280f9901d2a0681db4db6e2dd90142db7512362013c342f0221054040014032042c0513ae6328d0588902000a0194c8298ac32ca746894021b84a10642d8ae04002f19c39, 0x150950a6a1e0a800070702a4d270fb69ec1a4d921e4f57a068000a0701db4f6213d5e4f40d0001d161407cc80d9504c0eda1001039068893a0a9b0a448a7153644d1314199009ea5, 0xd0000eda6db7034dd2013c24190001c1c0a9349c38041407cc80d9504c246c2a06464120001db4db6e3741c0a9349c38040f8a054841d8497845090000e0e0549a4e1c0207db428, 0x5b87006001407cc80e06ca826030382a4d270e0102414360644c3c4280c00d96b98032000c81c1c0a9349c38046d36db8286e86824ac4609824000c81c1c0a9349c3804142ad1625, 0xa04e541273ba01400069a4241400190da1509000150706ca8260e0000e0e0779bc8c6661582800da3101c000373194c463330ac080003b69b6dc0700de7087942614dd10430290d, 0xa45dba12160e4ce1d0aae038000741c0ef379470b80a160e4ce1a8c8522edd0e855700a002612c290d0001d0703bcde40a3237428984b0a414006db7028000541c0ef3793add4e9, 0x8381de6f205071cf29744a1d2ea7587c3059368b0400a0000c1c1c94c1c0e3e1ca98402941a386a200000e0e071f2192237100018cc50c06000c3620603e000741c0ef379470b919, 0xc164386b1116cda8806ca8561331880001912361ac600e00008e606ca8260e0001c06e632988662b4402801070381c010803bcde40a84b1e5ae785ba218e9873aa1eed7781c000e, 0x7081cc65310e444220001dcc62120d2526d1014c400003811cc6531090260d34ca650200e0894c6d21090000773194c52a344a434200e0894c6d21090000701ad5cc653106a501f, 0x3b9c0de761787c000e94ca034280f860b21a0001c06e60204cfe8107028ca5321160ec9a060991006661743c28001308ed4690244c000394c4a0007088db29940683e182c8900007, 0x1017cb0596109c141714a7c347738188542f008040003468bc0003450a80003418a40003440a0000a07088da242c26834e632908ee804111c9ad569824120007088da1a731944842, 0x19981c0003b88140000810280900005b40400398020100194080a074a44022368904a422c299345f0f82c1228008157ecb3008cbab015351a449008001c2236b98ca24210954d29, 0x3bd0400004811bade70028402b2091d340a0002408016eb79c00a070a0281a0107cd69c100481b2a0988000041c8e832bf6b1844000039483e00038080400038cc34000396c2800, 0x808c8000400829e2f2103d5ec271f06870126408cba9b12961927c5f83c5e0000811e2f2103d5ec2211848722464a98ba4027a68a21f1409c00071a090000d9504c46000198c4400, 0x61b10b43e0d0a070c85f974660f1a8c098a11a8009ef13a1cc6835002b95e101a0000221079901e000206850311f1749aa219800080178bf1fafe7fc020632198c80007810cc0007, 0x2792da8d22f0bc0001053c45ec3621e4b504190d4449a4e08cba3722acd62401699d3e361086d701b00005e2221193d68b2338b4429f1b2e036370000d0c3600010142f789e60832, 0x6ca8464e0726c5e2522224640058ac8a22f0001e2a1b0001e2c0f00004080a7886e0d1782c605e1206ca8464e1126c70252c2fd927c07828000102029e21b8bc60722464a983c40, 0x8841a231707c1625180dc4e28321a8786e1212298803a2792c1e001ab51a45e1d0006b1006ca89c370000465108341570c9128d400040082a200f8341437178c44625138a0e44212, 0x2e874a20e14050340244a68461f32079403f170d85416483188a0200024080107874501444920ba1a4d07dbee10906c1c0211990945e1528dca3f0f0000ee40d8000ee3090000204, 0x83c08022e8742c6744a3116080a08c1b2a6408868380e034000107810145d0e8082c6744a2c10141208c50c8110ac7031792cd0a205890dea187b008000f241002c000083c080a, 0x3045027f143204c06000042a25448340002020249edd1610936080003c04082413c04000083c080a06808ba1d33a2518080a090462864088602b1c211e42f5a08086f50c3d81000, 0x4d835e27464a24431e562f82a6090b580e10919fe4925038000f22038000f200a8001e02020f8482764b198a392d2f93e3d08800120202021ba0d4dae07c241c86444a88e88cee13, 0x59ac40e430a091360d2a80c2e8c458600600010241e0a0401968b221845360d6fb198ae12d04836070a15450030bb95182d0c27d08300300006920180014020083c0808592d08611, 0x581c000901004080307b25ba0d44a9d36211f47444233b04c0a7e141188e9a0280012040137458424d818000901010100601b741a9b5c0f872228e88cec770980c0004010280c08, 0x30000c0102bd40c00030104006000040af20300002f1028001202023740c0d4d804480100024080101809ba0606a6c7cc94481442518e83850230fa680e453f2e8180100008fab9, 0x18180a022883850230a0681059039f9741325830f4cb4d1580a0002810140301020b25114068280e11915720725a699857038000c03633148a08000040c0f018104ef60d0cc70c8, 0x401c0c9f16b945206000181e1b030000c0f09018000903005c2060001802096f824000c069681800058198c0d0002c0cc5060000e0a0410c16000280566080001402b103800080a, 0x201402ab008000606020e008000182190030001c120a2a81c00090126c12000580422090001c06086501c0006020681000048200e4903800060b062ec12000300c1e3301800160c, 0x380404c90080002040c8040001019840200]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 480904 1684640 autsM_0 autsA_1 autsB_7 specs_7 [] 9 9 511 63 231 40 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1684640 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_1 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,3,4,5,6]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 1023712) = true := by decide
private def ptags_8 : List Nat := [0x5e471000564710005e271000562710, 0x5e871000568710005e671000526710, 0x5e481000564810005e281000562810, 0x5e881000568810005e681000526810, 0x5e491000564910005e291000562910, 0x5e891000568910005e691000526910, 0x562618005eb410005e9310005eb210, 0x526618005e461800564618005e2618, 0x562818005e861800568618005e6618, 0x5e68180052681800564818005e2818, 0x5e291800562918005e881800568818, 0x5e691800526918005e491800564918, 0x5eb218005eb118005e891800568918, 0x5e252000562520005eb418005e9318, 0x5e652000526520005e452000564520, 0x5e272000562720005e852000568520, 0x568720005e67200052672000564720, 0x5e492000564920005e292000562920, 0x5e892000568920005e692000526920, 0x52662800562628005e9320005eb120, 0x5e28280056282800568628005e6628, 0x5e682800526828005e482800564828, 0x5eb228005eb128005e882800568828, 0x5e273000562730005eb428005e9328, 0x5e673000526730005e473000564730, 0x5eb230005eb130005e873000568730, 0x5eb238005eb138005eb430005e9330, 0x5eb240005eb140005eb438005e9338, 0x5e9348005eb248005eb148005e9340, 0xa1062010910620108906201005eb448, 0x9946201089462010b9062010a906201, 0x9c462010b9462010a9462010a146201, 0xa9882010a1882010acc62010a446201, 0x9c4a2010944a2010acc82010b988201, 0x9c4c2010944c2010acca2010a44a201, 0x9ca22010accc2010a48c2010a44c201, 0xacc83010a48830109c883010a4a2201, 0xb9ca3010a9ca3010a1ca301091ca301, 0xa48e30109c8e3010a44e3010944e301, 0x920c4010a4a230109ca23010acce301, 0xba0c4010aa0c4010a20c40109a0c401, 0xacd04010a49040109c904010accc401, 0xa24e50109a4e5010924e50108a4e501, 0x9c525010acce5010ba4e5010aa4e501, 0x9ca25010acd250109c925010a452501, 0xa2506010925060108a506010a4a2501, 0xa450601094506010ba506010aa50601, 0xa45260109c526010acd06010a490601, 0xa4a260109ca26010acd26010a492601, 0xa25070109a507010925070108a50701, 0x9c907010a4507010ba507010aa50701, 0xacd27010a4527010acd07010a490701, 0xacd28010a4928010a4a270109ca2701, 0xa4a290109ca29010a4a280109ca2801, 0x34000000240000000c00000004, 0x840000006c0000005c00000044, 0xcc000000bc000000a400000094, 0x13c00000124000000f4000000e4, 0x18400000174000001640000014c, 0x1c4000001ac000001a40000019c, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5e4000005dc000005bc000005ac, 0x7bc000007ac0000079400000784, 0x8ac000008a40000089c00000894, 0x8dc000008c4000008bc000008b4, 0x90c00000904000008f4000008ec, 0x9940000092c0000091c00000914, 0xaec00000adc00000ac400000ab4, 0xdd400000bcc00000bc400000bb4, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef400000e7c00000e6c, 0xf5400000f3c00000f1c00000f04, 0xf9c00000f8c00000f7c00000f64, 0xfa4]
private def c_8_0 : List Nat := [0x479f839310034c300a0d240181b668115c54441756a962e0c4fd300002834900606cdeb86434c101457150f6882ead5625c3f0ad5ab932b4c0034198d93f2f003c8ed2e00364ec76, 0x9933660045cab8c25450220825d3ca584531004c5a61805069200c3782264ae2c15111320019546b95f12cc6a766106640069860361a378299330042b8a87b44160bace5a98cb88c, 0x1bc341b6986262a25eb26604b042195c49212ad8e585e80262a269860361a052f4104457218a849212218e585e800141a4803262bd37b3660615caf400d30c02834900606cdf31, 0x3b0dca86f981c4209140864182a3f26008c666018da8a40348d6c91891d58a61da0c44205f0a8006f052f522810c830fc364c0118ccd371b592cc1883970d3980005a224da3c40d3, 0x3b1be00541bbfc54257f261fb305ea44320c021f98ccd0e1b8dab9662bc8e0e53a3c96b869940fa2a001c420910c830087e63330380636ae57c8a238b54c9c18ab0a03b41cc0000a, 0x46ca6552c96c9991271f91d9ca6539088e00422a044653c3388527000c4f04925aa24c006cbd1ecf791be24b289349e4a0056ae5a83f2faa11a22329e1904998000205a44b4c000a, 0x46a600c1945230a0d90002854767a3d5ecf7378fd92457c1ec4abd4891d128d0626008cd36b315e0e28231b20005150f6d97a3d5ecf7699bd12912e978320c441f81d3015be24ab0, 0x28ec6f151ede8257a8fdecc97b915f0f97d3edb3265ea45120c7e0f472a715000e21069b39128d4c019108c28498000a151d9e8f57b3dcde3f64915f07b12b64e21069b392289, 0x1528c14763dbd04af523841a6914c064d679930708e00051d9e8f53d894de2a51af522474486418983c9ac081c64b351a6d939495e0e6c91c007942219b231112e1b2003c1f476d9, 0x61e4669802334dc6d64b301cd94513dfa8d7f089020a000cc6c81198014671082a12219061e55e98198d90210002443204633300c6d691ad922d4e0c444ac46a0c9e3b452bc006f, 0xccec783ea05b41c6da35b86a7a291ea3e2026024003b0683690432101c1007000d067621a82000522e894460a35c1c0088460041265008000a379d854a323c00a8ff082f52219, 0x17a58b23d510cc00b8561645400011d81cad1b93548105ca351266349647ac846308f00617a7444001f9b0dcd20e00120910d0480076072443279420482022522e906460a131b00e, 0x321a59ca22ba211437198008aa98d33c6e9a4b8c44400050081c760dbd5e837569b0dcd20d80014023b0389aa4082e47e60568dcf6241106810330d86c00ad082e51e82321a5a02a, 0x11d81c4d5206c8b190e088c0120204066311b321b0c0120b4d28c5f0184e9b168002031643618029169a53cbe138d8000209010ec0e0e114324d520412c9c16b618c4b131e0348f, 0x26a902022300b4fc373dc9467298ecaa3d2c8fcb643224e0191e82321a5804b17a898e2703000047607048327e1b8709aa40d0191a894e9a57e2f641644ece0300237248e0cc000a, 0x2aab4fc3f12099322200018ec3f568dcf72a94c9458982e1796a1b004ae5808001c8e6756c018000a01048ec0e26a900806041b4ccd14698008000500824043b038381b22c8e3219, 0x1239dd09a748a5d4c875860e88d611a4040005008ec0e0906408ca030509aa4082e444f57a0dd5a7e2210448e7743a5d4eb763b5dcef783c468264c29c52810d23d14510d0018caa, 0x52328d28c6105818003087932140045622c53b3d5e91489c4996d24d18452b905000051509010180800355ac710200014023b0389aa40804832046501828b99682036f50d3d06e7e, 0x8a44e24e7743a5d4eb80c120d088542e1a19569f8141437210184d05000051509314ecf57a44629138939dd0e9753ae030483422150b86c39720c14a7c4d0f06000051509359780c, 0x3f10e080000a2a76040389aa4050fc18ad0311594b630008000a0400a2a760713549161b9ee2e600ea60b85e5a83000028a8201c767ab15e8451b82814000145424c53b3d5e911, 0x1fcbd2e373d875b4db6eb79e8f67bc040c458cc8e483312c7595038f3e60edf8fbea10e07dc2618081c82818e1050025e77904342662498d4469b4123580640aafc1800258f5620a, 0x7d3ec10392ab85c4a071b91cae6060f512b107085249b09109949c1902000104926c926461048008c610541c00082e65e93538d4469b46b001e32413282a646103000023b1350a7a, 0x46048c4952a84d1a0e152e0da0d6602000023d214cc234e04c007a4287c2400011ea5e85109913a0c00008ec3f269ea5e971b9ed0a1d80c09b4db6eb79bee01284014b97a3d9eef9, 0x5c9ea5e087abd06e7e4bc01fa0d48a340623691e0880d0001c1ec8658c9fe9a7f03400767abd1d61d7539dd0e9050000476269ea5e85080fd2e373d876020a812e44a081632818c3, 0xb838005b2e1796a09004422b180082422c90080010790680010f279c4230371f9155a0800008ec4d429e8212f043d5e8374b870140d652b8a8b602114e0b904000047626a142006, 0x4eb385016000225ea84a0a02c00361b9a41400020052f3c8041c6b652b822a30817d0b011c1ee042507000de70020440008011e4029704ab8800c42840c0a361848c4134683d700e, 0x464ecc554c69dce7743a5d4eb763b43200012142c00044bcf201073d5e81608b2974140c0292e6229aed160b07001a4d1368600008014bcf201073d5e8a3082e90a38570502c43, 0xa0300008014bcf2013b0381485231018aa90a14d2e0a00020052f3c804ec0e0304014403598018c361048c4741804d809e160280008979e402767a850300a7a25cc4535da2c160a, 0x6b9205c774980c989c601941800044bcf2013b0388c0a1c41606121a8c13ed7060280008979e402760711814944f12818d7090015c98170300008979e402760701814c906028006b, 0x4980c16324da9c1e8331ab0b25059850000851830012f06804ec0e080588c192fc056c0a0604c9c4a582fdae481724c64c0589401400042502600978340276070402c460c97c6a30, 0x9d81c0618085841800028192f06804ec0e03118283518309ae48171dd260305938989c5301cfa185c164aeb30a000c65055860012f06804ec0e2302818060993894c26b9205c77, 0xb028180d009d81c06611a4349e1707d6ec1058c91c0707a59443b592ccaa1a000502d2f06804ec0e0302984690c04c18da16075b6c06e23464b00383d2ca21d86800140b02a5e0d, 0x1804c941601a74e80664908140f02ae100690ea3028003c20c460a004bc1a013b038140c0a05830130d1d036910182d8c2e4f26c581d6008cf09c2100c000707b203600978602614, 0x109a426a21d868f69e298b9acb22a868001497834027607368581d6dac1b81a004bc1a013b0380c0364a5d58c82c860012f06804ec0e0300d92973a05158c82c850012f06804ec0e, 0x6804ec0e0300c28d064a5cb21a0b119ae48171dc16a72713170632906c34000429436000a4bc1a013b03830324b0682c462635c902e49860012f06804ec0e0300d92972c85020c2, 0x990814a207804001a0a4bc069704834027607019924691b5c902e3b82c38a74983c6a890914e480b004bc1a013b03828466b8ba461a0300d92972713026b11a94d3f240e000312f, 0x4120900038072e20040000b973d41c0001029e80b00009e60a004b806011c00800010100400023f80800010180c00023d00c012f06804ec0e0300d9214680601616083084269, 0x1028f61300024021159b50b012004b8060f2303c0009018040d1891864ec383dbd162895ab6a48f63a13074db7bacdf03c5fb75bcdf703852692102884e12078901a0f000215012, 0x285598b838810000101824108a1e020000843020000a0a0241c100100c02b51d03d94560204418ad2fb75bcdf703842489562582a2f3e248780400050272e6d8500013973682800, 0x380008012e814000a08008028907b2808075885c1a08188552cb0029618e0400008141304a24560d4b81c2eac0380014100100c02095a8e81eca2b280220c44ab424610201cca08, 0x101dbc020001c28026e828000403be00e000380814f703800160e973d80e0000cb8064602000021065004000700810100c2b1694e010001006011f03000070180474080001404b4, 0x280004080624c0400008100ec0020000a013a004000201821240a0001406012500c0006048156605000040c060000810e101000040e0538004000103814df0100008075b028000a, 0x20180590010000c08053280c000604ab40a000280c36030001c040a13808000501a840e00050100420]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 946323 1023712 autsM_0 autsA_0 autsB_8 specs_8 [] 9 9 511 63 187 52 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1023712 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_0 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 499360) = true := by decide
private def ptags_9 : List Nat := [0x5e4710005a471000564710005e2710, 0x5e871000568710005e671000526710, 0x526810005e4810005a481000564810, 0x5e2910005e881000568810005e6810, 0x526910005e4910005a491000564910, 0x5e9310005e891000568910005e6910, 0x5a461800564618005e2618005a2618, 0x5e6618005a661800526618005e4618, 0x5e2818005a2818005e861800568618, 0x526818005e4818005a481800564818, 0x5e2918005a2918005e8818005a6818, 0x526918005e4918005a491800564918, 0x5e891800568918005e6918005a6918, 0x564520005e2520005a2520005e9318, 0x568520005e6520005e4520005a4520, 0x564720005e2720005a2720005e8520, 0x568720005e6720005a6720005e4720, 0x564920005e2920005a2920005e8720, 0x5e9320005e6920005e4920005a4920, 0x5a462800564628005e2628005a2628, 0x5a282800568628005e6628005e4628, 0x5e4828005a482800564828005e2828, 0x5e9328005e882800568828005e6828, 0x5a473000564730005e2730005a2730, 0x5e9338005e9330005e6730005e4730, 0x910620108906201005e9348005e9340, 0xb9062010b1062010a90620109906201, 0x94462010b9462010b14620108946201, 0x91882010ac462010a44620109c46201, 0xb5082010b9882010b1882010a188201, 0xac4a2010a44a20109c4a2010944a201, 0xa44c20109c4c2010944c2010bd8a201, 0xa4a220109ca22010bd4c2010ac4c201, 0xbd8830109c883010bdaa2010ace2201, 0xbd4a3010b9ca3010b1ca301091ca301, 0x9c8e3010ac4e3010a44e3010944e301, 0xace23010a4a230109ca23010bd4e301, 0x9c8c4010ba0c4010b20c4010920c401, 0xa49040109c904010bd8c4010bd4c401, 0xbdaa4010bd904010bd504010b510401, 0xb24e5010a24e5010924e50108a4e501, 0xacd250109c925010ac525010ba4e501, 0xa4a250109ca25010bd925010bd52501, 0x925060108a506010bdaa5010ace2501, 0xba506010aa506010a25060109a50601, 0xa49260109c926010ac526010a490601, 0x9ca26010bd926010bd526010acd2601, 0x92507010bdaa6010ace26010a4a2601, 0x9c90701094507010ba507010aa50701, 0xbd907010bd507010acd07010a490701, 0xbd527010a49270109c9270109452701, 0xbdaa7010ace27010a4a270109ca2701, 0xa4a280109ca28010a49280109c92801, 0xa4a290109ca29010bdaa8010ace2801, 0xc000000040bdaa9010ace2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xbc000000a40000009400000084, 0x13c0000012400000114000000c4, 0x33400000174000001640000014c, 0x5740000056c0000056400000554, 0x5bc000005ac0000059c00000594, 0x68400000674000005e4000005dc, 0x6e4000006d4000006bc0000069c, 0x774000007240000071c000006fc, 0xab4000009940000089c00000894, 0xaec00000adc00000ac400000abc, 0xcd400000bcc00000bc400000bb4, 0xdec00000de400000dd400000cdc, 0xe3400000e2400000e0c00000df4, 0xe5c00000e5400000e4c00000e3c, 0xea400000e8c00000e6c00000e64, 0xf0400000efc00000ef400000eac, 0xf3400000f2c00000f1c00000f14, 0xf5400000f4c00000f4400000f3c, 0xf9c00000f7c00000f7400000f64, 0xfd400000fcc00000fac00000fa4]
private def c_9_0 : List Nat := [0x4924c6aa8468114ac205955a6d4142a0013624a8110481c3695212189d9501f588a4b29f5400072491f29092001d1287ea59b000d4da090b8926b35000222d241a8d40041a103135, 0x354dd4b385a2e84e2a0d8856aa8002a26cea33a4c5e6a9ba9670771f9051ccd324e400ea339b5d6ec76bb83a7e7797a7000751b4747728938fd37001b0de3a9b001d46d33cd4266a, 0x6102caad36a0a0e000751b4ce701b9dcd84e9bad43a7e3800124931acdc006f382d524931a9c0002f352d4006f7519d0684380bd4b383b8fc82cd67014e000544da7235492505e2d, 0x3699c6e7e5425c9cb528a880891400602e85590081cc73f0003cbe2f8852291002f17a635a80168c22701112515e2f4c6a80002caad36a0a0fc00751b550709a84cd49249a2408a5, 0xea2c08a2600c102be0498d66800b02196300006c9e8c18001d53533a4927373f22c088960234163f4b9796a30400797c2127a303c009a81030083fb2cc430650c0013749a49d535, 0x6002d2eb4238fd9230000c1d5353f02d800452989a42a079c8c4007519d2eb423989b07e00079d46736badd8ed770c1de5e52a2c3a625c18d6e320a9c46000750d02e72310026ab5, 0x274dc3ab518001d46d33cd43c301b9892e4e5a94544043f075181e002d5d4803918d22be4a06d18009a81184183fa14c602638382eb23f00016556a34cca62003aa6a67181891604, 0xf0c0df377519cdaeb763b5dc1d582d44eef2f2944472102504a343891daed80a08000342028868004f358705757100009e639006800190816e20000d044b811001d46d338dcee6c, 0x22a511c3515001d41b40ae82c33390cc00209b89d2aea339b5d6ec76bb87eef328a936724710d9e5f03a0454007519ce01e181be6e203b8894ab42089d80200011daed8330880070, 0x4d0a800b4610756aef2f0940020751b4ce1e181be6e2a0eac0e82712b584c0a371ac6c1e003a8122539894001e181be6e207519cdaeb763b5dc7711295683f13bbd2ac0153493833, 0x550f8242e358cc00ea368c0c5351a0026e1e17ba8ce6d75bb1daee778a86e3f528a800ea339b5d6ec76bb9df37100785e2513a543a2a198f8ba9a1500114a4170cc00ea3699c9a36, 0x370d886000f3a8222d398cc01370f0bdd46736badd8ed7709468a51009d2a1d1f9de6a331b268386b09368222d3987000ea9b880ce6d75bb1daee0f0bc4a274a87468a51f9de6a33, 0x7519cdaeb763b5dd37178944e950e8a838434206d02ba16a511e3503a3836007510d081c104dcce6d75bb1daee0f0bc4a274a86ce68f0397d9c1b004dc3c2f751b4ce336d0485c6b, 0x1899db2463b07d726d54309520427a244e007506e6a1e09071246d338d8d6761887c9a7f58af01a505a309126112801d41b9a878da6719b68242e371ac6c1c0006c606f0d8003c20, 0xdcd43c2033b682425370c5b2463b07d72271a02d4aa94a8109e890f800389349369d41b9a8782425370c4ced9231d83eb1140a53a204f89c989813801b41c493a837350f0484a6e, 0x204c2a0665078000183804001b6d87000ea0f06e6a1c0986c00ea0dcd43c1c4987c22853986040b4610111a5e40a00421c003a837350f07c22851a02c1aa50201988200007124ea, 0x2201d48781f07c001b42825ac0a2b9b8470e883561f111486456693b290841f0044820100007036019a84c0822513012e1e42825ac0a2b9b84626873561e292f2419c640f0000335, 0xd871ba200007036dc10000381b084d426224b87944c00f8602ad71622ca2b55b938c6523d9d55a561e2783e000d870213509b0144220f2143e0965335ac9e6399814576c32cdc2b, 0xf8550a026831c060958180ec3e79c21e509108b116150007036109a84c44970f0602ad71622c427b2e29ca22558054009728ad56e4e31948f67556958789e1280040de270840020, 0x8d09e541f089f1024f13000a8364b09c010d78bc04c541b2584c0026c9c4c0078caa341f089f1024f128016d2727a983e0098b5db0834205028008944c3c000d8703c109a84c4497, 0x57bc9421d8ac91e916933d62f297bcb1f12d7ccbe6014129e4d01f2492140140007232257d094002593c625d25130a15c4f0cafc345e4589400192ea283200289546e97140004c50, 0x7cb965a25731a04a000d880381e8a44a45239249a2b168bbc9f6f47e3d5faf67bbf9c0e294be1fee4963e600e596c05cce7811a1d10312ba43e001006c38773606859046f2d43d22, 0x6dc9c50260c89d7eae278a000500c86400298947052008d46c52001006c3d1412b78422612800345e45898001b100703d148948a4724934562d17793d1eaf67bad5c0e294be1c92c, 0x73c7a60e8990a92ae9448b5b2114300c14c8018003822179289632438b4001b0e0a1132115044042d684ccc02e150007c764b00c151f9a4805c0001025822d0021904032fb405400, 0xe44a45230f4522b168bc64533509c742a000e06c2a141111c941e8a07c7e0301800401c0d8542822239284b129148c3d148ac5a2f1914c924cde6f8de50e137cadc82f96b94d12f, 0x84d4260b6001116620a9ec1e176900c001c0d8505847360426a030982d800445988b65c691e8cc0d68854001c0a850441e25050001b0e00e2522918903d14110fc3e8b1b878001b, 0xc0090a116d0502a1f5312470a001000361c159191015000e8769b0a0026a18012140400019601ec069010041666008006c9b0ed36130000d68c2289796a100006c38030a0b08e6c, 0x3d0600a0c6a0926c952893d7eba410642ce071349c811729a1cc020006c06182c34c486c9b26d2a4c2893d38ba410382ca30281d8c050006c061c563c5e4f308160f659698902735, 0x37cd40c0462014001b0e3c5e4f3011715aab3d040b05b6a0900a0d038e870a024ac0a24f4c808009b4aa70a24f260f13207001b26c3d4e014001c0186c40f1793cd587b0816004ad, 0x7810f6c008b6952152d3d9668029814001c0d80de20541a15e4f3012947ef47ab50486f023018a1104369527b0abd900b629818001b010141a6537b5048050000c360252bc5a624, 0x52bc5e4f3132d4c26f0ea240ed604958f80700028ae7d03800061c0dbc5e4f3012947e05031bcee1a1243e1c05004d4160600070360378bc9e602528fde8f502a15060632b4c486f, 0xdbc40f35013c9e6055a09a0b06043581457119b810007881e6a092b1f010000e06c06055a0094af1793cc4cb5308fcde1d4481cd008038008056570e4ae9f04000381b018156802, 0x3e2049e0900080381b01815680252bc5e4f3132d4c207604160ce071391ca893c9a9cc0800080381b01bc404f279815682682c19c0e2723954ab53081e6a0851224d4e603800061c, 0x798094a3f02ad04cb53081d800804cd4de1d341254038242a4040001870360904015680252bc5e4f3132d4c20760045b4a90913d6c46159ac12000e06c060802ad004f1793cc4cb5, 0x20140a0001436030d091680a0007010021b884aa97048021a080400036020e01e20e386446110b85020000701015c207000080a206f81c0002103780a007880804000187036f2, 0x54ab8903626a804e961f904aec30900012030280954bb26844001003821c807000381e10000319ace3203c000d05830080e0002c033506800160c00804000901a94180004828de0b, 0x800020273004000206804066a00800020e51004000107224040000808020002830060b05020041b048726a04078987eb4033002215914924c284a84870495000800030280838a5, 0x70082020e5]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 946323 499360 autsM_0 autsA_0 autsB_9 specs_9 [] 9 9 511 63 173 50 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 499360 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_0 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 1548208) = true := by decide
private def ptags_10 : List Nat := [0x5e4710005a471000524710005e2710, 0x524810005e2810005e6710005a6710, 0x526810005e4810005a481000564810, 0x5e8810005e6810005a681000566810, 0x566910005a49100056491000524910, 0x5e921000569210005ed110005e6910, 0x5ed310005e931000569310005ed210, 0x566618005e4618005e2618005a2618, 0x5e861800568618005e6618005a6618, 0x564818005e2818005a2818005ec618, 0x5e8818005e6818005e4818005a4818, 0x5e4918005a4918005e2918005a2918, 0x5ed118005e6918005a691800526918, 0x569318005ed218005e921800569218, 0x5e2520005a2520005ed318005e9318, 0x526520005e4520005a452000564520, 0x5a2720005e8520005e6520005a6520, 0x5e872000568720005a6720005e2720, 0x5a492000524920005e2920005a2920, 0x568920005e6920005a6920005e4920, 0x5e922000569220005ed120005e8920, 0x5ed320005e932000569320005ed220, 0x56462800524628005e2628005a2628, 0x56662800526628005e4628005a4628, 0x5a2828005e8628005e6628005a6628, 0x526828005e4828005a4828005e2828, 0x5ed128005e8828005e6828005a6828, 0x569328005ed228005e922800569228, 0x5e2730005a2730005ed328005e9328, 0x526730005e4730005a473000524730, 0x5ed130005e8730005e6730005a6730, 0x569330005ed230005e923000569230, 0x5e9238005ed138005ed330005e9330, 0x5ed338005e933800569338005ed238, 0x569340005ed240005e9240005ed140, 0x569248005ed148005ed340005e9340, 0x5e934800569348005ed248005e9248, 0x99062010910620108906201005ed348, 0x9146201089462010b9062010b106201, 0xb9462010b1462010a14620109946201, 0x9188201089882010a44620109446201, 0xb5082010b9882010b18820109988201, 0xa44a20109c4a2010944a2010bd48201, 0xbd4a2010b54a2010b50a2010ac4a201, 0xac4c2010a44c20109c4c2010944c201, 0x9c8830109ca22010bd4c2010b50c201, 0x91ca3010bd483010b5483010b508301, 0xb9ca3010b1ca3010a1ca301099ca301, 0xa44e3010944e3010bd4a30109c8a301, 0x920c40109ca23010bd4e3010b50e301, 0xba0c4010b20c4010a20c40109a0c401, 0x9c904010bd4c4010b54c4010b50c401, 0x9ca24010bd504010b5504010b510401, 0xba4e5010b24e50109a4e50108a4e501, 0xb51250109c925010b50e50109c8e501, 0x925060108a5060109ca25010bd52501, 0xba506010b2506010a25060109a50601, 0x94526010bd506010b5106010a450601, 0xb5126010ac526010a45260109c52601, 0x8a5070109ca26010bd526010b552601, 0xba507010b2507010a25070109250701, 0xb512701094527010b5107010a450701, 0xa4528010945280109ca27010bd52701, 0x409ca290109ca28010b512801, 0x4400000034000000240000000c, 0x94000000840000006c0000005c, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x1a40000019c0000018400000174, 0x56c000005640000055400000334, 0x7740000059c0000059400000574, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0xbb4000009ac000009a400000994, 0xcdc00000cd400000bcc00000bc4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xefc00000ef400000e64]
private def c_10_0 : List Nat := [0x3a431370d8725a230f881d0008f26a4460973fb20b0250532d047c7789400a64c8944a0029161a858001f8feec3f8011e924abfd1e003fa08f8ef9c80068371d31e7000804552d15, 0x1f83f395332d9a542ba5d700a113414a0e2a800aa58290004af43a47146522287cef1861c5e03038109400e47a1dcee009cc71deb151a04f45222acd4cfa0104426857c148001e, 0x12878e8297a0d86e305cb80a6d35d0a04a008631d42391d06544b90b94d5229004e596a68e3bd628105335c04b09bb04a009c894a4a665955c00a521519a81123bd721e148e98e24, 0xb83952a52b094011c9cb2d4c1f3f25d9ab30c8282ea92b2e1a022072c89600523201428004e54c241287cfc2966878a71c59b3850190baa44a004e2dcbc5c0d8696028004e54c24, 0x899d0013971b5c50440fb0d2e032c00136a11da7d7e4401b0caa0012878e90c4dc361c967a0ee1e8f6bc4089112580049395332c4a280f9f8969766878e8198631de8221c8cd44e1, 0x51f8fe7759bc422110047147018140e3b1e8fcba6d201d48669229ac8c27243f1fd661109802013797cce6530988e8011c51a6e1b0e1dc3e205824b7e2874222fc6e3a638dc0112, 0x224093f0482c1a0f084bc2614133f2cc2eb45697178770123c5c377c00800914a3fc6e0077c2c44c15c104260025c71471d12ce46f018f40a0727824164d0683c212e1317125c628, 0xfac5de81598602ea9010455ade1e808004b8e28c4b382ac0605038b80a30445f8f938bc6f10422ef649dcd28f7984c011c40acc2eb45698022000892e38a38e8962e9b8c404691e, 0x5a0896e147f93460971100032e41bba91ee775ad8121278ba006757c088007d403bc26001712a189608802702525c7146130fbbd6222010ed3ebf2200df44602a6004001212e3813, 0x123fc9e339c149332d5b87044379723dceb60686828c9768946ca24f4bcbe735ebe0f00d00271432f39afde65d333804a0001391984d1825c48000139198111bcb670524cba826eb, 0x6bb1c4251b2e4a8a41a32474bf2e984b2de06800ec0539be8740007031e6a239cbc680001331c811123fc9f2d5b88a5d38292651e0d3ea0148c92a03972cb1b0941a0001331c811, 0x6e00de24d180d068004b82806c85e16c680001331c8111146c480d96cba70524c9657e0339cbdeec318094012d8ba6dab1a80464480011009c8cc088de5b2e9c149328f5b891fe4f, 0x1489acb641744400052251cfe05001128e45bf81a009c00998e42923c22991b88a360d1209596ec050d0c8fc7dbf89a8c6439cfa02004e004cc292641a2565829c8111ba3dd8bf, 0x4da58760a0000d1e020522854fd4e25c6e3e1704452030023dc6f3053c5c07605000068f010c1229c4bbf4443e468a5fc27050011e020c829e60371ce54e111bbf514f1110c17803, 0x162e4a8576800c00190e0596e0b004e0069f478081ae39ca2854fd1b8b8230c50a9c320a0023c040d71ce670034c9494e0a113f8162a4e25c7c03000081e2b4c2748222000084e07, 0x5344a85764341a82b5c2606c055fb14ba486c1c878de02800042b0694996033b0157afa35115b005001480538468b172542bb40140001036708f71ce4069f0502d4e52088ddfa8d, 0x5b05c129e6910ca0d879120120001014548a0583670cb731494e7e40bbc3d0c4b1541400058081b3802a9e72cb718283e7e73235fc2786258aa0500381904c05000060206ce0a4cb, 0x53949a2542bae0722b648250020712e8a0116c3e486475f00c0002028a8160a9ca9d140d29344a8575c0e5a845243d588270880004051502c153953a281a5268950aeb81ca5c06ee, 0x66035ec8a4684150b309b3ca65668028008443b6412000128180bd4e8180a004421506fa018022b380103406994f8ee2d174dc604e4495bce584901000060206ce01605450a81539, 0x4d05400995317442ef2c8762c9b0880005156000d400b6f0ed4d392cc70120a2284150117b3d4c80a00150ae117223ca2f808801148d6804400180dadc200001471400b534e58003, 0x21254d3910b91c20d46bd8080001029800302a80169f6b8c9ac876d0191f2d7fadc5e045e1b55edd0901000028a815400b6002822521dc595610032b1ac6d0aab5ba14050006615, 0x5002d4c990230006d747816022d0ec0a5b03082b966702fab5bab2748500c0001011400b860415ca2383086a38638140002503024a010080005156000d400b028293ed7478c9ac87, 0x663d8f60a000080c520228272616603c14000100408c001a8016a69c818c20a6483cd2e479a3c0c0052b241e0f000080ca005a9a7204082a0ae56202ed9e9e5608cb2b3050000515, 0x940010802c149f028456ab30e8140115010280aa005a7c02066000dae499b4dc4c1057148085f6483cd0cc7b1ec2200014540c525000420046000c163b560296a5f6483cd268, 0x2b057a35433180c00010c870d6632180a008a8062d1c9416878656601000010180c006f361c9bc030000a2ac05002c0604008400c0520a7daeae479249c706ebfd5e2f260492e01, 0x64020140001c54029f9cab8e26e6f0f1980d359965129034a9bea2052cc26a86795814008a925e6fd232f5ac3105000031501809bd391e330cb28068761b0e5143e211139b5dec09, 0x3f1f56c0a0000a2a019c828169a2915c78428b379566e1fab034b65697050c85234410080000d3e0a864703a0a0000c0515008293e104d15c78424db79561d1f86968ad0997194b1, 0x8e4a0b407660140002018062a0805298a49a4f8415cb5319c4dccc6f034d66571cac924e963c1fea2220bdecc7048140a0001454020805a68a4571e10996cd8b379566e1fab0501a, 0x3ce53eae389b9bc3c4d3301a0f35994420672af4f2787b018011500814060401298a49a082b96a63389b998de0683cd66571a011e49773f126906d81c00020082014a6292680b16, 0x8f45e3101814120b0683ce47f0884a5e141785ad95a5c0480006028a804080608268789b03a7c3b1d8f45e3101814120b0683ce5bcab1f86a11095b2b6145c8582000038a8080a01, 0x8f010000380934020001816070000c051502014029f03ce40c104d148789b0ec763c260402554175b2b4266052b24d40c72345c4510300006028a804080608268789b03a7c3b1d, 0x20020a02819bc0b9c98996a5648381600040100e050300414025505d5ade5b1814ac9071a818e468a3ca2fd05800045205000131501114120004c563009000200917048000515, 0x821bc010000802710080004013700c0002040115802000081205008101007059b87e0601bd0ced0641a9561a56ad8b80200454040347929b837018000401050187f392f32c5006, 0x3]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 480904 1548208 autsM_0 autsA_1 autsB_10 specs_10 [] 9 9 511 63 135 37 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1548208 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_1 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 520096) = true := by decide
private def ptags_11 : List Nat := [0x5e4710005a471000564710005e2710, 0x5a4810005e2810005e8710005e6710, 0x568810005e681000566810005e4810, 0x564910005e2910005e8810005a8810, 0x56691000526910005e4910005a4910, 0x5ab210005e891000568910005e6910, 0x5e2618005a2618005e931000569310, 0x566618005e4618005a461800564618, 0x5e8618005a861800568618005e6618, 0x5e4818005a4818005e2818005a2818, 0x5e2918005a2918005e681800566818, 0x566918005e4918005a491800564918, 0x569318005e8918005a8918005e6918, 0x564520005e2520005a2520005e9318, 0x5e652000566520005e4520005a4520, 0x5e2720005a2720005e852000568520, 0x5e2920005a2920005a472000564720, 0x5ab220005e8920005e6920005e4920, 0x564628005e2628005a2628005e9320, 0x5e662800566628005e4628005a4628, 0x564828005e2828005e8628005a8628, 0x5ab228005e8828005e4828005a4828, 0x5a2730005ab428005e932800569328, 0x5e4730005a473000564730005e2730, 0x5ab230005e8730005a8730005e6730, 0x5e9338005ab430005e933000569330, 0x5ab248005e9340005ab240005ab438, 0x8906201005ab448005e934800569348, 0xb1062010a9062010a10620109106201, 0xa14620109946201089462010b906201, 0x9c46201094462010b9462010b146201, 0x9188201089882010ac462010a446201, 0xb9882010b1882010a18820109988201, 0x9c4a2010944a2010bd482010b4c8201, 0xbd4a2010b4ca2010ac4a2010a44a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd8c2010bd4c2010b4cc2010ac4c201, 0xa48830109c883010a4a220109ca2201, 0xa1ca301091ca3010bd883010bd48301, 0xbd8a3010bd4a3010a48a3010b9ca301, 0xbd8e3010bd4e3010a48e30109c8e301, 0xb20c4010920c4010a4a230109ca2301, 0xbd4c4010a48c40109c8c4010ba0c401, 0xbd904010bd504010a4904010bd8c401, 0xa24e50109a4e5010924e50108a4e501, 0xa48e50109c8e5010ba4e5010b24e501, 0xa45250109c525010bd8e5010b4ce501, 0xbd925010bd525010b4d25010ac52501, 0x925060108a506010a4a250109ca2501, 0x9c906010ba506010a25060109a50601, 0xac526010a4526010bd906010a490601, 0xbd526010b4d26010a49260109c92601, 0x8a507010a4a260109ca26010bd92601, 0xb2507010aa507010a25070109250701, 0xbd507010a49070109c907010ba50701, 0xbd927010a49270109c927010bd90701, 0xa49280109c928010a4a270109ca2701, 0xa4a280109ca28010bd928010bd52801, 0xc000000040a4a290109ca2901, 0x540000003c0000003400000024, 0xbc000000a4000000840000006c, 0x13c0000012400000114000000c4, 0x33400000174000001640000014c, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x7ac000007940000078400000774, 0x80c000007f4000007e4000007cc, 0x89c00000894000008340000082c, 0xac400000abc00000ab400000994, 0xaf400000aec00000adc00000acc, 0xb3400000b2c00000b1400000b04, 0xdd400000bcc00000bc400000bb4, 0xe0c00000df400000dec00000de4, 0xe5c00000e4c00000e3c00000e24, 0xf0400000efc00000ef400000e64, 0xf4400000f3c00000f1c]
private def c_11_0 : List Nat := [0x5b93070a79b00180d125204007c3e8a868993f27c3010680ed6e8b2c0a8003b27a04760004b9c0f34722d93a1719cd4587d72001d2ea374d4000404b566800759c1d00073ba0d6e7, 0x148a4002944a20b28a5f84052005b1adb668738a9d6ec133b5dc81363417f361a0a452005b1a16eb33b8c052bf6b960d2b91480076593c0d044a164a6468004cab03a99002653e3b, 0x2ca297e101a001026c08b417e3b27a2c9436568ec00c849190760047a4060651a001a091080c000097381c25359a38d3a15160c4f82a00025ce077402cd6e4092d808db34019c240, 0x908981e00148aa480107ad802008a80402004aa58342a000a552c7094d4880f759c0520004b9c0ee8148a96c3402101b4e2340a4002904b9c0ee85b01268da34015b60e1a0ed1288, 0x7e1c0d200009e9083b278ec004f9a91058fc3813c0045179c49e00009e908b66383dd0292024e2cff7f0d1eef83f1edf21d7d239f63b0003dd0268bc6e311a1a0012a960c8a400f6, 0xc2511a4a1e80002843d1a66a45178d530494624cb6aa7a8813c731e8f4000149a31087a34c91d1259a8bcd726200ec98644da79285b01ae8b600238cd3047002954c3535800882c, 0x763b48e3b0c041288d2dbb89447002ed78bd2c96c00013d210d335179148f241d8c47abb5e16514bd080f400013d210d335179ae48e8763b65d2f92c988a3b773bde0f1793cde83d, 0x1a3ddf0f97d3ecd6933f075a4d332874003b009e90869924ba6a45179ae5e261ea5c924623a4c94946504410cf571941a8206800c867559280001421e8d335228bc7a97231ae48e8, 0x3a10c3c0000bf6420d29aa43a007e3f46e0d00005087a1d8356cc707ba081167fbf868f77c1adf2287d3ec3a184a2346c740f311a4d318194020006ad802843d31c1ee8203fdfd16, 0x3a08c56e031270ae5a1f145ac88392f8260d000fc86e01d801981074ba8da3400035d0290c0dcecfe7fc02021e69a40c8194416878c2429347eb521b2d98160b00081022e06c88e0, 0x83ca6230895448992c5ecb42013003a002377f3fc8076068a830446c8ec12833a058566718311aa1309801c0d12f84c000142035d0291b861fc764a3fe0040808782c671a111b23b, 0x25ce261f90db0b5128e548a79a13424d10b0001a2a0c3a002377f1d9ff002040427020f111063b09801d0011bbf9ff00809d81a2a8544e171486434272587410692787c165110, 0x332a47a001e3a0ed0a85c321afe7fcba4b0e9849e1f3194442652988caa252c03cb40e00272a508530901e672b1819098d15e9b00e0060b08b43c002a6050382c1a1016569d03639, 0x6934cca1300034022a7406026a904b9ca6fe3b3fe01011c8f00e300b034002a742a402097394cecfe7fc020239569d04a2b6c0f824303219da630000f5aa5f1f00212c46934d1c09, 0x6983400010994c3ae87f3fe01011e03514582b1d84c3a2029c989149c0854440b07806b5689700600088adaaa40180c001e41878001d06ba002a9638dc88fe1e229630080c09224c, 0x7401c00017b3f613150e12cba9d01800021d7404c06e72b0f06e8415024020009875d00129bf8ec3c7fc020203420a81a1603c0806000184c3a01299d84c0d450f15a9a0da449867, 0x4938781d00034a61e048c0000106a74f46015024608f332400c0e6d824000505b686000008983e6b0f0001b137384cea1635c503a003aa103e16000a8121300005a4d3330340003, 0x4e92dfd01800e400010e1d8d64b142d9882f22800024e4e8703e6b2000002c3068789c091f00072c306878123c298e400012e8c16c9d9a8705e6b1c800024b1e0c00001068743c30, 0x7d3ec36000087472751504c36534e97408e1711a03600009d454e87f1d9fe5d4e8f09cc4090ed34250daa0360074494731658b524d199046a391d8f47c720000ba0723e2ec088045, 0x711a012000087436531e13874a70d8003a133d14cac3c0980036e89139c261d3d1586e3c0e800022835c8c381d000043a1b7384cea1c141ac360000875d01b0e078ecf77c115f25d, 0x221d454126203dbaa42a8ad6a130001c123f2e2c106080780002097ec262b210794cba9d0480002e80e8244c1e3b3ddf00d22be4bafa7d82400130d8241200008253a7a2e8a808e1, 0x4fafc5a1e00004061b069809cb82916920b70d1851e1d0000406630324036000184854120000c020709bfdfc4b4e9e8540470b88d013000040e03049753ad9258c1fc76274020302, 0x184c1ad93027d7e1016a4544221300012030084c1ad93023cc21e1296180a0088b916a22c8c968250002402036c984260d3027d7e1016a45422012800120109835b2604dae16e59, 0x305dbe0600424ff35221d5082c0f2942cd2699982c00421d46a3110a999a160f00012010181c541306849b2600d8744a050d07920262c13180a0488445c345108c8683088001201, 0x292240c000b012122a3fcd4883d332403417630380a7c3b8b0a09d028021266480853a4e59009b8a306244400500424045e4880801093fcd4882a024d15206481991e050ab780800, 0x6f8100a00048117e6f60398aa0400024b05460394de04000580909151fe6a441e8151e150d315200b031f4489d272c804dc51828449101002121602a3c3490024d4feec163b53aee, 0xca310c581c2e9000f05800140b050000601029381a1c259d816001e0c00c0a0001c0a01770343e6b763b40c000081c260d029d4f44e1b8f00a0004804260d08809b2600d875aab2, 0x38040a0305070ecf77c3e5f4fb2e9ac5f352207d880b6719848cd3e8c4f81a0ca310c581c2e9000f058000e050080c141c3b3ddf0f97d3ecba6b17cd4881f620ccdc7d6685c427c, 0x18200c76163f9ff0080c120b0743c2012000181402090501c38767b9adf01f17be66ac47d111f65d05ac8188007b757408138d8e808000315e6a58374840c0010490dc581a81800, 0x181c385d3b3ddf6f87d3e40e00050096c08000040605050201a020f848120b1493ce28c430e004000080c0a0a048200c7616008240d05a317a10058021258262352218058000e05, 0x6f9a1bca10a0851e0100024040a0181c1c0d2c13180910c0d0f22b048000c033b038000a018a8528c06a44980d0002402050f830000703018000904004c00b0001c1a09000140208, 0x2c020c4d804000605008100c0581402070183412bf45041aa04]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 946323 520096 autsM_0 autsA_0 autsB_11 specs_11 [] 9 9 511 63 152 37 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 520096 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_0 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6],[5,1,2,3,4,0,6],[5,2,1,3,4,0,6]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 1542064) = true := by decide
private def ptags_12 : List Nat := [0x566710005e471000564710005e2710, 0x56481000524810005e2810005ec710, 0x5ec810005e681000526810005e4810, 0x526910005e49100056491000524910, 0x5e931000569310005e921000569210, 0x56461800524618005e2618005a2618, 0x568618005e661800526618005e4618, 0x564818005e2818005a2818005ec618, 0x5ec818005e681800566818005e4818, 0x5e6918005e4918005e2918005a2918, 0x5e921800569218005ed118005ec918, 0x5e2520005a2520005e931800569318, 0x5a2720005685200052652000524520, 0x5a29200056672000564720005e2720, 0x5269200056492000524920005e2920, 0x569220005ed12000568920005e6920, 0x5a2628005e932000569320005e9220, 0x5e46280056462800524628005e2628, 0x5e6828005e28280056862800566628, 0x569328005e922800569228005ed128, 0x564730005e2730005a2730005e9328, 0x5ec730005e673000566730005e4730, 0x569330005e923000569230005ed130, 0x5e923800569238005ed138005e9330, 0x5e9240005ed140005e933800569338, 0x5e924800569248005ed148005e9340, 0x910620108906201005e934800569348, 0xb9062010b1062010a10620109906201, 0xa146201099462010914620108946201, 0x9c46201094462010b9462010b146201, 0xb5062010b4862010ac462010a446201, 0xb1882010a188201091882010bd46201, 0x944a2010bd482010b5082010b988201, 0xb4ca2010ac4a2010a44a20109c4a201, 0x9c4c2010944c2010bd4a2010b50a201, 0xbd4c2010b50c2010ac4c2010a44c201, 0x91ca3010bd483010b50830109ca2201, 0xb9ca3010b1ca3010a1ca301099ca301, 0xb4ce3010b48e3010944e3010bd4a301, 0xb4e430109ca23010bd4e3010b50e301, 0xb20c4010a20c40109a0c4010920c401, 0xb4904010b50c4010b4cc4010ba0c401, 0xa24e5010b4e44010bd504010b510401, 0xb4ce5010b48e5010b24e5010aa4e501, 0xbd525010b5125010a4525010b50e501, 0x925060108a506010b4e450109ca2501, 0xba506010b2506010a25060109a50601, 0xb4d26010b4926010a45260109c52601, 0x8a507010b4e460109ca26010bd52601, 0xba507010b2507010a25070109250701, 0xbd507010b51070109c907010a450701, 0xb4e470109ca27010b55270109452701, 0x9ca29010b4e480109ca28010bd52801, 0x240000000c000000040b4e4901, 0x64000000540000003c00000034, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1d4000001cc000001b4000001a4, 0x56c000005640000055400000334, 0x5ac0000059c0000059400000574, 0x674000005e4000005dc000005bc, 0x79400000784000007740000067c, 0x7f4000007e4000007cc000007ac, 0x884000008340000082c0000080c, 0x8bc000008ac0000089c00000894, 0x91400000904000008f4000008dc, 0xac400000abc00000ab400000994, 0xbc400000bb400000aec00000adc, 0xce400000cdc00000cd400000bcc, 0xdf400000de400000d0c00000cfc, 0xe5c00000e3c00000e2400000e0c, 0xe64]
private def c_12_0 : List Nat := [0x221495c0a00480b25b2eb0cba002d9758520001fd460a8f800241448ba4001109a44220035b85c20035b81c0006b10486002090d5641001ac7ed600359d26b35800582e4fa80551e, 0x490a9ba0a3c08cdc11749c6428a2ea41785a2e12a44291430986d4221a1664a001ac7322001ac61210035a3c43490a9ba716f37dc0e137045d31f05175529012168b8bc6130c52e2, 0x5712800d68f10d242a6e9c5bcdf703841478119294e1d5e2cc52e2221495c0a0028c72bc32acc00b332994006332194006432b4cc80032195a4b3001ac72be341a9a8390035a3c43, 0x3282a3c6e5197502e9878187a008f35886920519448a905000151e219b9ac921537422e92517520bc2e0f41400512e47a3d0035a3c43490a9ba716f37dc0e15387578b314b888852, 0x10a85703a0f801409f150c800650f975743d1186d723c5108c003d054790206749e4e81f193481221391b0621f004781481033a4e83d2508cda73190c800a54082c9400878180c00, 0xc96d40be4686c20bd39800d6d76c1b400230507d4a91369e08416550f4108304002408d1e8487a0045a44b614468f400a15c0e878000507d4add7b0584600328f43e5d5d08c6419, 0x793f634fe8dc70b67351210b60035ba9e8717ac0604f77c3e5f4fb7e3f5fceb76bb9e0f1791cd16910a2191a4651002001279bfd0c8d231cc0070409cdff1d2daf91a0d2d8011691, 0x4000460a0fa94da1615364b6eb34048d4c82f270006b761a800a590235848b091c04c1b64270ae1200198d06a6a9a0006b751c603027bbe1f2fa7a3d5d6ed7745de0fb8c3c5f919, 0x271416a0d000283ea50c88cba085d034da16152f9b226093ad905e35020002305478f2780a04d06403f2840e0d000283ea50c88e3c3c04270f2140804d067a200f8407e68834d0d4, 0x751c603027bbe1f2fa7a3d5d6ed770d07e2a0f1c18e38783ede2fc793f5fc734222d2214432348c14000f4e01d90234226d6ca1cb60d13320b01309258322e500740060313402600, 0x8fc78dce908a0d46196122d1c0750ae076276415d94951b1255a070008c141f52974da160eb654e1209000d6ea7a1c5ea341fc0604142d8e18e63528487a7013065909b2a848006b, 0x70385c4e329b91902860199cae67382000190386d84c32c81c00230507d4a5d04048e2de6fb81c2072cb894e530a0819097570a40e00358d04000358bc2800040283ea52e88c2478, 0x61234228e09250aa546433050165c874447a03800100a0fa940e320d8a17ac0330580023040283ea52ea34228e038c836c21e91c908a09000141f5281c641b119642c716f1ddbee8, 0x4dc504b125d878360035c54320003c848a707b0f42c0003ba9d66a051c07ae929a193012050009e515a848005d6b10c10a353994b2c81c828006b1a820000a0fa94ba23038c83608, 0xd8f5d20330164fe6c111dd2cac21902163a49afc5a255006c0072360c44400038282c983b004a63d0f8000e163b260aa1b848043a000385930762e8f5d25929a3e15164d0161619, 0x4d00c5000849a9d7168538832e1700761714890994abc9109800233189900bb13898006b1c09c00440a9d44c0002830262211800c8cb11001bcdf0e8000e5d050583a764c07e130a, 0x1ba98620038a1a2612069a04ab43499daa2f004403511388a800e946b64da791502603035bc120b0683c202ed24f82c348c0d000ee8b0b8a8009b3d80c52000d9aa12eb13364da77, 0x701e926d062b841e0e71b05c8310589dcce70580100820590016002ca054aab2108550630643da46f7482c2a243c9e1262d05800640936084309310800fca1048c800ae670508856, 0x49b48944c4403150a9200240112899c4ee1d74381cee17338dc828002182421004850c12070000e1b14004105e74a94266511b18442931c49b82a17b6db46d3ca7cee1d16ba00609, 0x30000e0b4c06dd20e52884961a87025c42785311c30c70074120035c344e000382d30e910934360e52b705428048804eae048000e1b05a61d20e528a8cadb26b68da794f9dc5a09, 0x209955263811c434303b091242c1727c160003818ec1b40c85d4210882520eb3502ddc1221bbd64b307040b8bd048010a8c24838006b7682c00ea4382400070d82d30097501a42a5, 0x17c48120003819d66a051c5ac430426042e908a40fa2b0c248121559b08b8090029d865c048000e1b03204ecd621c85d47110845207d04c89786505a8cb45c0e30d241503000d701, 0x10201480c06001925f30b3c1600039c1d2093a1e4dad96d36c14982693ca2b6050000ea538099b85e3184c440a000180eeb051a8127052ba4ca21432601a5e11a64262b63088f863, 0x118100400022242882201095604001386650412d828040001dd209268093c234493ca2b601000124b15134ca0b6e36db46d3d0301a022fa45620428ac0040057b409e61588340052, 0x10000e090105930762eba47a5947814267f21a4d3240210cd56b10a00c00070302404d621c84ec9874820fe6e410982e2345af0072207b3404000301c127052ba4142b498093099, 0x180002049080400010200896020000a1e0200009d4040001c06023b26002010000a12030001c0c09011743e1685458ec98748f4b2e20ca3dc2057004c3b0b8a448062b4e8943cbb, 0x100406a500800061f]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 480904 1542064 autsM_0 autsA_1 autsB_12 specs_12 [] 9 9 511 63 136 46 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1542064 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_1 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,5,4,6]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 2070176) = true := by decide
private def ptags_13 : List Nat := [0x5e2810005e8710005e6710005e4710, 0x568810005e681000526810005e4810, 0x526910005e491000564910005e2910, 0x5eb410005e9310005eb21000568910, 0x5e2818005a2818005e4618005e2618, 0x5e2918005e6818005e481800564818, 0x5eb218005ed118005e491800564918, 0x5e4520005e2520005eb418005e9318, 0x564920005e2920005a2920005e2720, 0x5e4628005e2628005ed120005e4920, 0x5ec628005ea62800568628005e6628, 0x5e6828005e4828005e2828005a2828, 0x5e9328005eb228005ed128005e8828, 0x5e4730005e2730005eb428005ed328, 0x5eb230005ed130005e873000568730, 0x5eb238005ed138005ed330005e9330, 0x5ed140005eb438005ed338005e9338, 0x5eb440005ed340005e9340005eb240, 0x5ed348005e9348005eb248005ed148, 0xb9062010a90620108906201005eb448, 0xac46201094462010b94620108946201, 0xa44a2010944a2010b98820109188201, 0xac4c2010a44c2010944c2010ac4a201, 0xb4883010ace22010a4a220109ca2201, 0xac4e3010a44e3010b9ca3010b1ca301, 0xa4a230109ca23010b54e3010b48e301, 0xb4904010ba0c4010b20c4010ace2301, 0xb5525010ac525010a4525010ba4e501, 0x8a506010b5245010ace250109ca2501, 0xa450601094506010ba5060109250601, 0xac526010a45260109c906010ac50601, 0xa4a260109ca26010b5526010b492601, 0xa4507010ba507010b25070108a50701, 0xb5507010b5107010b4907010ac50701, 0xb5247010ace27010a4a270109ca2701, 0xa4a280109ca280109c928010a452801, 0xace29010a4a290109ca29010ace2801, 0x240000000c000000040b524901, 0x64000000540000003c00000034, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1b4000001a40000019c00000194, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x774000005e4000005dc000005d4, 0x7cc000007ac0000079400000784, 0x82c0000080c000007f4000007e4, 0x8a40000089c0000089400000834, 0xabc00000ab400000994000008b4, 0xaec00000adc00000acc00000ac4, 0xbc400000bb400000b0400000af4, 0xc1c00000c0400000bec00000bd4, 0xcfc00000cec00000cd400000c2c, 0xd6400000d4400000d2c00000d14, 0xda400000d9400000d8400000d7c, 0xde400000ddc00000dd400000db4, 0xe1c00000e0c00000e0400000df4, 0xf0c00000f0400000efc00000ef4, 0xf5c00000f4c00000f3400000f1c, 0xf8400000f7c00000f7400000f64, 0xfa400000f9c00000f8c]
private def c_13_0 : List Nat := [0x22832d23276b13008362182d00142e6222001340438a1300c6aeadc7c9cbcc9798998b414248222d13611300824922766a3b2200494c92944a49004487884848, 0x626d1d494a1c1695694b178e17008349236b48621d4a127d7f3e3e006d621a4a0067681d1d00424932703336734800494a4d954200c6aeadc797c998cb99cc13, 0x200c6aead13394d408b6441631e6101025d020050521f6100898a414d00c6aead139e9fa0a1a23e172e32484c7331908478458579393900836d2f8f90464c00, 0x54e00d5c3c2d4d0d1d2d3575d5e0f414c3721564d002318504100f2f43900e2e31e0096ab4e1300c602964e0200c6c7aead0281c8a7ca9e9fcba0cda1cea4a6, 0xd4d2d3adafb0b2b4b54db70b61758f904663832d23286b0b00b7618f904663830b2318500b0037216b63004e2f6d621861002f338372494235702f0037216b56, 0xc8d069115085406000c9424190d4f0c0051535d5e0f4d1f21526d1a1a005056124d00f792935d5e0c4600e5eae7390039e5f3e61e001ed5e4f539f3c3d0c2d1, 0x800069dcfe5e706001ef5f6e939519e9ff2a074d6a1d7a3d8a5d9a8daa9dbdcdd4606aade4e4a271f566b0506005174d6d7d8d9dadbdcdd535d5e1a55e1e0df, 0xa0a000c836d2eadafb0b1b3b4b611336f59720a345e6e0d0a00b7571100979808990c272e1f6b0c004a6214111b6b2625600c0042944bad6f6eafb0b17c7b2a, 0x45880c0004213f9798636b99b9babbbcbdbebfc00a383c0c8c5c103a5b0a00501b4d650c00c15a0a00b8046304000ae2048309410900ac14042e520400f5f646, 0x3d0a00015d5e0f0100061302efa3eea5eda7ec090002060600f0060600f10606000b0606001e06e8e5e6090600093f2104f50a4414500c015d5e0f09008c8643, 0xefee060013e99e9fa0a109740d0f8349424894624b1d954a0900172e0f0013023f210a8c0b035b3a6b440c0d0002132150561d3a12800b000213210156387f80, 0x1d4a127d0d0002133f210d37635644010c0d000213069798999a9b9c093f2137635644010c110013029798999a9b9c22832d480900130206e9c509eac4ebc2ed, 0x50561d371216770f00130d110617321f484c73319045910f501d16060005075d0f00131106833e4923486b623b1d4a127d06001311060d0f833e4923486b623b, 0x730b00042c357e722b0b00040651090004ac06000213069dcfe2040904001302110d063f210f636b0a8c0b033a5b0600023f0f018c0c03475e8f050f00130221, 0x445626206c04003336731100040b0d34303529732f287a0f00047271330d00626d0808000406130209180808001309040602834942082d236b0b0b000b703336, 0x408018c03010004060b13020305636b5b3a0300060408018c035e0e5f0c0507448f0500040213210b0004023f08000604130b080d0f3430357358112f598f10, 0x102031c0100050208660200040840438c02000501086501000104060a0100010204370100010b56010003091b0500010b50030006]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 946323 2070176 autsM_0 autsA_0 autsB_13 specs_13 [] 8 8 255 63 104 35 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 2070176 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_0 hmB_13 chk_13
private def autsB_14 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_14 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_14 : autsB_14.all (isAutWord 7 1021600) = true := by decide
private def ptags_14 : List Nat := [0x5e2810005e6710005e4710005e2710, 0x56491000568810005e6810005e4810, 0x5eb2100056891000526910005e4910, 0x5e4618005e2618005eb410005e9310, 0x5e4818005e281800568618005e6618, 0x5e6918005e4918005e2918005e6818, 0x5e4520005e2520005e9318005eb218, 0x5e4920005e2920005e2720005e6520, 0x5e462800564628005e2628005e6920, 0x5e6828005e4828005e2828005e6628, 0x5e4730005e2730005e9328005eb228, 0x5eb430005e9330005eb230005e6730, 0x5eb248005e9340005eb240005eb438, 0xb9062010910620108906201005e9348, 0x94462010b9462010914620108946201, 0x944a2010b9882010ac462010a446201, 0xa44c2010944c2010ac4a2010a44a201, 0xace22010a4a220109ca22010ac4c201, 0x944e3010b9ca301091ca30109c88301, 0x9ca230109c8e3010ac4e3010a44e301, 0x9c8c4010ba0c4010ace23010a4a2301, 0xac525010ba4e50108a4e50109c90401, 0x8a506010ace25010a4a250109ca2501, 0xa4526010ac506010a4506010ba50601, 0xa4a260109ca260109c926010ac52601, 0xba507010925070108a507010ace2601, 0x9ca270109c907010ac507010a450701, 0x9ca29010ace28010a4a280109ca2801, 0xc000000040ace29010a4a2901, 0x5c000000440000003400000024, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1cc000001b4000001a40000019c, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5e4000005dc000005bc000005ac, 0x8c4000008b4000008a400000894, 0x9140000090c000008ec000008dc, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xac400000ab400000a5400000a44, 0xdd400000bb400000aec00000adc, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef400000e7c00000e6c, 0xf1c00000f1400000f0c00000f04, 0xf4c00000f3c00000f3400000f2c, 0xf7c00000f7400000f6400000f54, 0xfa400000f9c00000f8c00000f84, 0xfbc00000fac]
private def c_14_0 : List Nat := [0x824c003936cd3b0c48453e0d1244cd001b2638530c24456430cd00cb1b263802683509cc0070713535003b4b02cb0050511a5000b8b9b900acadad00738a368a, 0xb7adaf73ae51af004cac363caf89af00acb7adbbbc51397d7ebd7fbe80c082c284c38788af00b8afb2b0b15100acb7b936397d7eba51503c7f8680cc4acd4c84, 0x8f9095bfc196c298c4999a9b9cb23b0c424523b10029b2420cb20024293f1b8b42c60858b2008b424200bdb0221b2653b1003b4b0c092b485d0305066bb000ac, 0xafb3b44c73adaebcb7b84ab11308bd0f5d533420721821494a00acb7b8adae738c8e8f90959698999a9b9cb2085861230800424523b200acb7b8adae73b18c8e, 0x5861232300c8707146470a0a0046470d4900adae73acafb3b4218c088e948f9091939221004aacafb3b44c73adaebcb7b8bdcc0f135d533420721821492100ac, 0xaeb8bc2149373a0bbdbec0c2c4c70a20383f0f2000201c1e572000ac4749b7b8adae738c8e8f90bfc143c2b2c4c70a23340b602f5d3f131c3b0b002f30652f00, 0xbcbe21c5c70ac9ca23143009055d09003b381b300014175d1400222b574b172300c081c22100ac4c2036397d7e3cbb7f89bc80bd828486878820004cacb7ad73, 0x800966818386850900ac393620090d30195212351e1b5709003f3411633500383f10340020351712000c48453e0d443d120d00ac36397d7e7f8020b7828486ba, 0xb98e75bc8f0b907b777a78790900acb7ad0973ae51b3b4378c088e948f90919392080020acb70973adae51b3b4b5b67475b876cc2313125d3700ac36397d7e7f, 0x1b571e8385080009ac0849300b7d7e7f8020195212b781828486babcbe21c5c70a235d14156d0a00120997acb7b89613955d0f0b000820acb740398c5673b874, 0x5312008a087c7d7e7f80815019523e1a3d0e090a1f17183f3462110b006857260a008a1e2b3f0900ac087336080009ac0849203019120b7d7e527f800a5c3586, 0x480614008a7c7d7e7f80810b09224b57501017195218116210008a1e2b095349050c6d480609008a7c7d7e7f80810b304912cb4bb0671e2b05530b008a221b26, 0x97c07141b1f575d1e1007000d326f6a33316910006d6e330d002f5e64442e455f0707007c490d0b008a087c7d7e7f80810b0910141b1f5709003f5349050c6d, 0xb008a0807747576160f5d13ab140a008a07747576303f0f09008a090b30501952073507008a08090b305019521a07101f0a07008a101e10004e314d1000088a, 0x769e9fa0a1a2a3a4a53049cba602008a07747576090a02224b012b490ccb486c030100019d01008a0a0907747576530b12044b49020c056748b0036c0200ab14, 0x1e6f5728275909000102390700048a8d040001028c0400018b0200088a07747576011b1f571e9da7a8a9aa020f135d0100088a07011b1f571e9da7a8a9aa7475, 0x8a0402090b3b4b491e0ccb53480503066b030001020a295b422a410b0e3f0b00018a080a295b1f5d271c1d28550b0001595a2a0a0008078a0401165d130d0b32, 0x8000504290600040a0500030205062f642e0445080e0400080703052f642e6538341116572c2d4f0800088a041f1e5704000302442f06000704030f2b4b0500, 0x104051c01000108041d0200030138010002010e0100060142010007020141020008042a07000b07030f0300090a630b00050403240a0008040325090006015b, 0x2010a09540100]
private def chunks_14 : List Nat := c_14_0
private theorem chk_14 : checkSymLeaf 946323 1021600 autsM_0 autsA_0 autsB_14 specs_14 [] 8 8 255 63 106 31 ptags_14 chunks_14 = true := by decide +kernel
private theorem solve_14 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1021600 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_14 hmM_0 hmA_0 hmB_14 chk_14
private def autsB_15 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,2,1,4,3,5,6],[0,2,4,1,3,5,6],[0,3,1,4,2,5,6],[0,3,4,1,2,5,6],[0,4,2,3,1,5,6],[0,4,3,2,1,5,6]]
private def specs_15 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_15 : autsB_15.all (isAutWord 7 1046688) = true := by decide
private def ptags_15 : List Nat := [0x526b5000564b50005e2b500002e063, 0x5a8c50005e2c50005e8b50005a8b50, 0x5a9350005ab250005aac50005e8c50, 0x5e4d58005a4d58005e2d58005e9350, 0x5e4e58005a4e58005e6d58005a6d58, 0x5e9358005a9358005eb258005ab258, 0x526f60005e4f6000564f60005e2f60, 0x5a7060005e5060005e3060005e6f60, 0x5eb260005eb060005ab060005e7060, 0x5e4f6800564f68005e2f68005e9360, 0x5e3068005e8f68005e6f6800526f68, 0x5eb068005e7068005e5068005a5068, 0x564f70005e2f70005e9368005eb268, 0x5e3070005e6f7000526f70005e4f70, 0x5e7070005a7070005e5070005a5070, 0x5eb278005ab278005e9370005eb270, 0x5eb280005ab280005e9378005a9378, 0x4a18200042182005e9380005a9380, 0x541820004c1820006a18200062182, 0x432820006e2020004c2020006e182, 0x6e2820004c2820006b28200063282, 0x4c3820006e302000543020004c302, 0x5d10a0004c10a0005390a0004390a, 0x6328a0005b28a0004b28a0004328a, 0x6e28a0005428a0004c28a0006b28a, 0x5438a0004c38a0005d30a0005430a, 0x62192000521920003a1920005d38a, 0x6e212000542120006e1920006a192, 0x5d3920005cb92000543920004c392, 0x5d39a0005cb9a0005439a0004c39a, 0x5d3a20005cba2000543a20004c3a2, 0x543aa0004c3aa0006e32a0005d32a, 0x5cbb2000543b20005d3aa0005cbaa, 0x101400000ffc00000ff40005d3b2, 0x1054000010440000102c00001024, 0x132400001134000011240000110c, 0x18740000177c0000176c00001764, 0x18940000188c000018840000187c, 0x18b4000018ac000018a40000189c, 0x1bbc00001bac00001a94000018bc, 0x1ccc00001cc400001cbc00001cb4]
private def c_15_0 : List Nat := [0x497670400a068910097995b5b009a5b5b000ca55757000c910c00038950408281425d0086878850000350a1a20300505da1a4030300949e9204939200910da5, 0x5b57a5525d430490408a5e814520197d6e8c262b760400049094a54a8b33798c00196d3e337a8b005d282d6e6e00405d43427d8245508c8a8b8a009e9f949591, 0x2b755e2f19005d2e2c2a752b005d920494a54a8c3a190094a5525d5795a10b9704394f353d624237807b330400949597a552046242808c2a2675773104009495, 0x76324300190b949592972b3f6280412b008182412b000389503f8281410d00949ea10b0d540b00192b42808240190019949592976281402b005d920486192e2c, 0x3b002021706d3b2f482000383c7b430003192c2f27752b00462f83772c19000ca5540b0094a59204190b0d2b86434a383a797a3e04002b86190b0d92042e2c75, 0x434a6d51601e0905905a2b000340345545835643202b4a6d111e9059731a48009697110617641100583b640f1315496c6608225c110096970f114b0f00021669, 0x410542566511086414164a5f193008000f15136c5f22085c080017186417003d430a0056516005650f13156ca408a35c0a05008788340055465683033f342b48, 0x91e2374090054520c4e553c194a08005d0d0b55057e526145561106650500038955964683562b3482814142050a205b1765081154050055462b038983348281, 0x453b650900403f472708a54e55090a7e0f455608007e6145066665160f003c4619856d1e2173711a0a00084e5558097e614502560669651609003c461983566d, 0x460500040303000389505d0d0b559658054e470882813609175b971c996f6b9b299d030009463c836597980a216d193109009a719c1e9d6d2f0a000d5d7e5261, 0xa5965802081867970800040552a5580261683b080052610202000508050003082e2c7576320800086d090800031e1f722571090003383a797a3e080003448485, 0x55261a506120202005896976790020a400b3507284b2a3281762602004a6d070700474e0b0b00400b8182420b00288b0b005363420a00757632090004055261, 0x20602003106777832060005020661100e67681806000226287f804206000405034709024b0ca5575239264f357f804202000409324c022a267f8140020004, 0x4080b350500040853033733797b3d030004085380420300050357022d0200020ca54d02000204086d4aa5580706251d72531b060004024aa558076d73712406, 0x10002017b010002017c030001063d01000206083302000208807f4202000106083502000104470100080406020335054e8f903e017a8d8e0100086a01330100, 0x301063e]
private def chunks_15 : List Nat := c_15_0
private theorem chk_15 : checkSymLeaf 946323 1046688 autsM_0 autsA_0 autsB_15 specs_15 [] 8 8 255 63 100 27 ptags_15 chunks_15 = true := by decide +kernel
private theorem solve_15 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1046688 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_15 hmM_0 hmA_0 hmB_15 chk_15
private def autsB_16 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_16 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_16 : autsB_16.all (isAutWord 7 1033648) = true := by decide
private def ptags_16 : List Nat := [0x5eb210005e9210005e2910005e2710, 0x5e4618005e2618005eb310005e9310, 0x5e9318005eb218005e9218005e2818, 0x5e2720005e4520005e2520005eb318, 0x5e4828005e2828005e2628005e2920, 0x5eb328005e9328005eb228005e9228, 0x5eb330005e9330005eb230005e9230, 0x5eb348005e9348005eb248005e9248, 0xb946201089462010b90620108906201, 0xad2220109ca22010944c2010b988201, 0xba4e5010920c4010ad2230109ca2301, 0x9ca26010ba506010ad2250109ca2501, 0x9ca29010ba5070108a507010ad22601, 0x240000000c000000040ad22901, 0x564000005540000033400000034, 0x59c00000594000005740000056c, 0x8dc000008c4000008a400000894, 0x994000009140000090c000008ec, 0xadc00000ac400000abc00000ab4, 0xde400000dd400000bb400000aec, 0xefc00000ef400000ee400000dec]
private def c_16_0 : List Nat := [0x246ce310c0010e08140035a54b2e0800b985c0c0367484100020c101000a90200041810014184500c0270a194050005dce58cc9810006401, 0x3cd4b003e81a9600d909500ea791260009226480224a285aa0ec0d9c624c0224a20900080520600042844a18200241981934c430002102a5, 0xf35789060088e78f483306b4794560c011a14e8d420b073c7cfe0414d0a3c38d122950004a92463920a16a898026548910044b110059a1d, 0x61948c1aa8180240c28300041032445624202050b7b224af54f254b133268300488837720710580c00124449b770541ac4841ec9792dccc, 0x8041b1020010136040020270200040d80200041860e0c00104080030c64d07620800108181824a4562f2025ec892c9e4b9b30080]
private def chunks_16 : List Nat := c_16_0
private theorem chk_16 : checkSymLeaf 480904 1033648 autsM_0 autsA_1 autsB_16 specs_16 [] 7 7 127 63 40 22 ptags_16 chunks_16 = true := by decide +kernel
private theorem solve_16 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1033648 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_16 hmM_0 hmA_1 hmB_16 chk_16

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_16 G hModel
