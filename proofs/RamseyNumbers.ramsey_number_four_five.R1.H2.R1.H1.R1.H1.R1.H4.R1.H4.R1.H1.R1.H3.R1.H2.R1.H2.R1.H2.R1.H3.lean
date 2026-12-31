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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6],[1,0,4,5,2,3,6],[1,4,0,5,2,3,6],[2,0,4,5,1,3,6],[2,4,0,5,1,3,6],[4,1,2,3,0,5,6],[4,2,1,3,0,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 779380) = true := by decide
private def ptags_0 : List Nat := [0x5e471000524710004e4710005a2710, 0x5aa710005a8710005e671000526710, 0x524810004e4810005e2810005ea710, 0x5a8810005e681000526810005e4810, 0x524910004e4910005ea810005aa810, 0x5a8910005e691000526910005e4910, 0x5e721000527210005ea910005aa910, 0x4e4618005e2618005a261800562618, 0x5e661800526618005e461800524618, 0x562818005ea618005aa618005a8618, 0x524818004e4818005e2818005a2818, 0x5a8818005e681800526818005e4818, 0x5a291800562918005ea818005aa818, 0x5e491800524918004e4918005e2918, 0x5aa918005a8918005e691800526918, 0x527218005eb118005ab118005ea918, 0x5e2520005a252000562520005e7218, 0x526520005e452000524520004e4520, 0x5a272000562720005a8520005e6520, 0x5e472000524720004e4720005e2720, 0x562920005a8720005e672000526720, 0x524920004e4920005e2920005a2920, 0x5a8920005e692000526920005e4920, 0x5e722000527220005eb120005ab120, 0x4e4628005e2628005a262800562628, 0x5e662800526628005e462800524628, 0x562828005ea628005aa628005a8628, 0x5e4828004e4828005e2828005a2828, 0x5aa828005a8828005e682800526828, 0x527228005eb128005ab128005ea828, 0x5e2730005a273000562730005e7228, 0x526730005e473000524730004e4730, 0x5ea730005aa730005a8730005e6730, 0x5e723000527230005eb130005ab130, 0x5e723800527238005eb138005ab138, 0x5e724000527240005eb140005ab140, 0x5e724800527248005eb148005ab148, 0xb1062010a9062010910620108906201, 0xa94620109146201089462010b906201, 0x9c46201094462010b9462010b146201, 0xa988201099882010bd062010a446201, 0xb4882010ac882010b9882010b188201, 0xbd082010ad082010b4c82010acc8201, 0xa44a20109c4a2010944a2010bd88201, 0xb4ca2010acca2010b48a2010ac8a201, 0x9c4c2010944c2010bd8a2010bd0a201, 0xb4cc2010b48c2010ac8c2010a44c201, 0xb4c83010acc83010b4883010ac88301, 0x91ca3010bd883010bd083010ad08301, 0xb9ca3010b1ca3010a9ca301099ca301, 0xad0a3010acca3010b48a3010ac8a301, 0x9c4e3010944e3010bd8a3010bd0a301, 0xacce3010b48e3010ac8e3010a44e301, 0xbd8e3010bd0e3010ad0e3010b4ce301, 0xb20c4010aa0c40109a0c4010920c401, 0xaccc4010b48c4010ac8c4010ba0c401, 0xb4904010ac904010bd8c4010b4cc401, 0xbd104010ad104010b4d04010acd0401, 0x9a4e5010924e50108a4e5010bd90401, 0xac8e5010ba4e5010b24e5010aa4e501, 0xbd8e5010bd0e5010acce5010b48e501, 0xac925010a45250109c5250109452501, 0xad125010b4d25010acd25010b492501, 0x925060108a506010bd925010bd12501, 0xba506010b2506010aa5060109a50601, 0xb4906010a45060109c5060109450601, 0x94526010bd906010b4d06010acd0601, 0xb4926010ac926010a45260109c52601, 0xbd126010ad126010b4d26010acd2601, 0x9a507010925070108a507010bd92601, 0xba507010b2507010aa507010a250701, 0xac907010a45070109c5070109450701, 0xad107010b4d07010acd07010b490701, 0xacd27010ac927010bd907010bd10701, 0xac928010bd927010bd127010b4d2701, 0xad128010b4d28010acd28010b492801, 0xc000000040bd928010bd12801, 0x5c000000440000003400000024, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x1a40000019c0000018400000174, 0x1dc000001d4000001c4000001ac, 0x3340000022400000204000001f4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x6bc0000069c0000068400000674, 0x7940000078400000774000006c4, 0x7cc000007bc000007ac000007a4, 0x82c0000080c000007f4000007e4, 0x89c000008940000088c00000834, 0x8bc000008b4000008ac000008a4, 0x8f4000008ec000008dc000008c4, 0x994000009140000090c00000904, 0xadc00000acc00000abc00000ab4, 0xb3400000b2c00000b1400000af4, 0xbd400000bcc00000bc400000bb4, 0xcd400000c1400000c0400000bec, 0xdec00000de400000dd400000cdc, 0xefc00000ef4]
private def c_0_0 : List Nat := [0xb3d56d157b4e3dba5ec811cb2f5c78017b3bc800044664dd631e00b4aded2004acce974da7565355da7d686b5cadd3000952210cc4e2a58003f33a5ccc001f31a6a660099d312a95, 0xca1996f77c900192f81c65001934a445f468c98021ef83364c002f3932c7a3213c0b24006ea985e0f506440095af5aebf349a8fed9601acda6e2ab13aa9d38b25427365a8ceacd54, 0xcb249fe6e36c9a9800c989f287965be8759600256bd8f4d111baa6373fd2595194b8741750654009cca048e12e962532a004ad7ad78f4d110ed91c9498daffb724ae172ba5d72627, 0x64470c61a5daec00bb88af02ebb00220d0bb5787176003d989e986000f87ec3c28012b81c15069f878b53b0d40c2cff093d9f61000db5263f24006e294238f00532bd8fc9268ed95, 0x643be043dca8012a8dc21f10c63643bf0cbc5212c84c6768f70e004a8471ebb21ad978004ae3d1b84266071011092edbb042695b129a21911e8bb00254987c5d87d344331bd17600, 0x6525c941d4b1962d22afb32004ab1c86983b361fe6d8dc99cc8ecbcba04941d09e18f8658888abecc0007a194e65c00953b10d0c626e648da5ec265496c6cb0010d859e268c787, 0xd87158b55c97cd2e1cc802bcb7bbddc00d863d7ad7981ae64db06b7222e0b7b95dee975cc0012b984931cec436c499cd99cc803323213c0b3200ca6651d06122219705228b57d99, 0xcc535341f1adadfe2ab6c9ae372b9ddaee224434e1a3a6aa2e4af339a2c009563b629843cb663326d932405ee490b55804ecc0012b5eb590dff6cb715ae172ba5d6ee224427d7cb8, 0x8dc9ac197475c540c0b9cb82e5b535cc0090c8b90c173000bc752eb88012b5eb5d39354f9a0fc6b6c9a8aadb376edc6705eb94e6e73abb642ee59303d57e3a86bd8c8f50031db14c, 0xc91e8c2edcc0012e116d9e8c2c6cc0006b89bb0012a8b6c31ebd6b7a90d31737fdb2dc56b8645bb72835d2eb7743c1d7210919f642d316dcc009563b6116f521a62bd633b57cdb62, 0xa915a38efcca143c7b6da9130d83a8c8239a733005f9800254bc493032d7a41cd0012b98a6d3aa151a9159345e6e29724860e9ea2a9748846359900254bc4d2261990ef6e297303d, 0xc69552398533890b023a849394b003618e8bb9dd916004addb354da726a9f501ad46a57600664db9a0025486626e6640095c0e2309764d10cc598715d800952697b314da726aa151, 0x77cae675eb5e6c5e7265a68556c6580266763732dfe3213a4604cb0057a0c2a3726b3600af269ff6bb75c2e574baddf230643c517218bb000556cb98012b33a5d369c9aa78fc558e, 0x998012a8b6c231aa2f20c793e4d02299b0004aa2da62d20c75aaa0268194cd80022cfe2269b2c009563b61171c77cae975eb5dcd3444219b930ffb75c2e574baddeec8865a2c011c, 0xaf57d16c7219dac73336d8a37609ecfa7f40a5c11d2cb269796f42a1d128a91a33b68e8420b79806099801174b4634e422da5801ab2317d2c015eb5bfed96eb85cae975bbb2db104, 0xb4440af6589092200070b004968000a91ae9b38012b5e65add8e5d2ae42368d6d9aa2165122e22413b300116d55fa04af12b28012b5eafa6ac16bb658ac94ea7d96d166b3d900095, 0xc21f208d8880012b1045b1c3e3f825cc554bb5623098945318e91a2a245b71542ccc009545b1ebd6b99d39354f9a0fed97326a2a6b04634dd9738b4ce67564b359e345448e41b66a, 0x45936d576102e00c0fcdc8cdb6a000181f1ecd8016ed906dd800956390ecb3345940c166102dc1b05909b6d4005c3681f660022da6be28594008b6ab00a5330022d8f1099cf1359a, 0xce140c19d998033a060e2dd10e0423c1e478ce80170a940825e4f03c6740095639d8868bce2ddbed90e1a4560c5c41d026d91e70007f442e00c1c53825e0f23c67000956390ecb33, 0xaf2040cb8b50012a8baf4d26b36a753d156bb6595da2819d92d27f4434e40b803356442b140018c9c04d9400958822d8f3c9ea6a7c433b4fd87402697889414f4ceca4050b36d504, 0x4aa2d8ed33e53ef184a7669a6004acce69358822ebd6b9b4ded94e9c53e724d9d0a2d4d5251fc08b769801a64a9d928009569b0cba8b63901844a2fb34d6db702350321918ac9400, 0x4ad7a9d4f452300d205c2bc1a645756800952a8ce2ac63556400958202b0388c26249ac32e9562a856da90240a00256099a0523a9d59aed3eb44d4556d871aae17522db8aa141400, 0xb25a620004aa653c4d2b111d4d3002551710052653c4d2253ef14e050012b339a4d6208b63b4e080aaf5ae6d6ca723a9e4d4530e345d6dd66c969ad489200f902e15e04322b81400, 0x2b299968487a52222440b5620004ade2f316bd66b017bbfdf2fd7dae0012a8b0534d8f103b4cd14434c24b2f168d9b6b600633b47b3300255160a69d369c9aa7d406a4da8a9aa4cb, 0xa93d6c8cbb4b2c00950522d8e433b3609a8a61ccdb0004aa2e20c73b594860abc570ac9261e15db5b6ed2db06d6c001171004829968487ae82b5b00254148b63b4e207699a2ab75c, 0x451353510c6d4b1d64b48a1ba8ead489200f902e15e04322b850004ab629b4ea7a6b1b8ea8546a5349acde71399d592d2cb459362028b51fdaa4a140012ad8a6d3a9f50a8a681435, 0x254154da726a9e3e1a2298d1b771d0531ac1248a9836d9f03d5971128000a9e60468298d8a0009563a2c14d8a6d3a9e4d4532d862849155db1a8d9d014004ab629b4ea7d42a28b, 0x70091c000111fda5100009864a44c849b00005319da311e46daa004a928151a4915122db8dbb8da76630f84d154309ed699b75aae0f2915cae975bb9fde12037b2c009521955dc8b, 0x211d8d8ee1a155234b18a5c22ad093770f6bb55b9a928b85cae975bb9fda5271b32c009536109b8e96c25c24a64cc429661b5ddedd75b85d2e54b00441c10f6f15e232840d2c00bf, 0xc25aedd70b95d2eb773f8899f5b00255149704a993284705667b3e9fd02835b67a7d7a8c2fb4158240dae1c0004ca988222503796e1b2fab2b6004acd03f359b56400952502996d5, 0x4ac094854ae8012acb45128155b1f0c67b1b9f155233f6e3a6802647360654121266d612cddb970b3b85cae975bba1cc8b989ac5f014ad8012a8a70174849cb2a9932adac845d28e, 0xbda857221be0001c0592dec00921f0a46b824ce0f081e659e92f025dd6c009525b2c00ed8d1d0e8002522c14cbaddec94004aded4c848136ca97b00254135d423884ce0b290af600, 0x3c2f2ebf001dd1b4d1b656dd442e20c1c0ba7e537b50ae4432900610f57d003ba36280512a56923a56d346d3b22c629cc7844c4adb584adcddb85cae975bba2171060e05d3f29, 0xada68ec6dbe40afb6b39db94c99b85304f94b95d2eb7744089709f0dad5726539800504a95a4af9027746c1474ada68da7645daedd70b95d2eb7794df9708843b8a0e26181cd9873, 0xcb18de97d0026a7f400da85734c12b731e314ba72b77c00254855b00285723b12cc1b830a600140b812500009f5b88a7e004ad0252004acfce8004a954aa0014128151b774ad2474, 0xaa4e289300268ee6e050493826c0a8170b343880c8b989a7df0148980014124e0c4380f58c8e0c703ec870200a0dfdbae242e1a0477093b548cbc00032c637a5fc009a05299337c, 0x7a1db0212192712600b8df94181001ccaae26e8a09491050d1353d9f1d2537dc05acdd6eb85cae975bbc4e054c1324efc0f974182c878a24c009a3ba8170871041d3ec9061e658fa, 0x34b319200075edd0d02fb2d7f7b002857225ca000500a398d1344a2aa467b3e3a4a6fb8049df19077b59b8256e4e5c063726e5d22775bbc4c0028251cc14342aa46fa9a6ea4d90ef, 0x2d2a818000e05d6f2e33039f13074060b0a82c000e69114028689a251567b3e3a4a6fb8049df1907776dae272618a35396ec7846e172ba5d6ee88332e20cc90e2a16594075ee0e40, 0x2569e5800254ac5600254bc4a000a0144a398d0aa919ea6a7c7494df7016b49df1907764d30186eb75c2e574baddd10b88303c18008e03018002c2e110685bbe82b2c064c1d018, 0xc4c1d00005030ac73223beca261f13450ee8a9b5096a13e6e0ef2682e0466766b3001414321653153a0d126c9004fa7a9300254884400030ac280553934581a1365673002549a4d, 0x7016460e001294a268986d3ea8209817f2b0012940aa209817b1300030ac73223bc94e83b3b9231a04be0c0e55483dd00071a9c1af80003094db2b1cc88ef055944cdc528419891, 0x145ac184a6d958e6447793414e84f5ce560e8dbb8206db747e0f70b95d2eb77439fa0d1d48038000a145ac1873223a13d7348df0acef268626114083704ad107281702f4048c1c00, 0x635b2dc27b827ae56aba489a175bb9fd9f1d1583800739b03998e8070012b35740012b34660001c0c2536c500a50e51b83066246980e00030ac73223bddd153b21198c64f09d9800, 0x3fb3e3a2b9e800185639911de4d1424ce929a0839160a8dbb862764e5971e114f652273f0dcb80097520c44cdc64800e68b0615888ef26928500a6db26d60e8221234918dbb8ec6d, 0x475aedd70b95d2eb774582894c9c7c51fa2534995a2f13f4f8000c2b1cc88ef268a1267494d041c8b2502a5c91be27ad53d363541284524b800d0499d25341b5dba3d70b95d2eb77, 0x9b030007345838140c253271e56223bc9a28499d253419741025944f0ca7d4c8d846261b4faa082605f8a000181dc4da21b02a7da041a6000185639911de4d1424ce929a083a5d04, 0x4a9762600c55990eb98717030e65503d500005033158dc70a6361e128ee1c8b004989a8a6ec40fe9990b4ad4d4918ace6004ad5450004ad401c0005030947345839938f143303ce8, 0x25486430050a868b00033158dc5829983ec607b1ce8b58a66d378dd3ac938075a673519d550515739dcd17212513720c823abab01e0026584a82fcee4321002597a0d89b924200, 0x3b9d9dc195b068150e7e89582d695dd88c4f7889400653f3c65600066283c9a499d252ffa222df84d7e000198a0f268884a05651fec877bd0ec6d21c6e4c8e6dcac3197873f0d2fc, 0x7746832b612b76d4d491170fe045b89400d2900acb800066283c9a631dced5b4bbb9fe6c8d0656c0a128ed82d62e3c41e905538cbe2500396445178800198a0f2698d5b4bbfcd91a, 0x37471bb2b4c869290d7d1a04a00c505d28b8862212800063ff149a643bde86d9323a56a60d6065c00a04fc372b001d8eef455001f80cc507934933a4a5ff4445a298d5b3b1b0ee97, 0x7fe52888b7e0944cfa454b8791a769b04a008dbb8db2e00031ff8a4d3e9ba8e3740990ef1ebe8000cc526954ff054ad906e93470db93770f1f4007e028198a0f651fe9a12aa9392e, 0xc507934933a4a44b4105108624bc349888d825800844d3e361ba4b00254965e2ee16789a213b4c6e23d989dcc71e10800952f1770b3c4d1f0c795c3370c600066283c9a499d2520a, 0x3a094000cc507934933a4a44b414292db75b659098c1e00033141e4d24ce92912d04965d26a28f8a66eb18255b4b92c004b066283c9a499d25225a0aaaff864e1114cdd09174000c, 0x5e1e8001e0662b1a0ac70a51d0b318003c0c6dc0a264a52b8896eaae56ddc9c0c988007a30b19da3c2f00330e22e8029d5107038000ca9628f97fa75441c4b0062b16eac65052729, 0x3136d483131c2c884d193209600533742463000304a4bc5188c67a4d188006206094961e3d2f1b99989a5c24a622135e87a002f1c4a689aed2ebc0012888975e2f0010b6e9288897, 0xc526998e89bce2733ab58287d64b49cee71b2f1353321ad0ee450e07a1d7063002bab0620003096ffc50291a8e93229aa6c4d5907d6939978001e0662815521292c1c5d8990ddc5e, 0xc8188c6c8541988ea61f0003cdc89828198a4d0f92e4bb25a6367a608ed510e0d21efcb854000198a25d92d20a1dc39ef2a10994fcc454002364b0617d507a00228c6630003096ff, 0x9322a343c4bb18e61935add6c1c025a941222e1cc000c25bfc3d8a0536e051365b70529a9756c78c6318003cdc89978184b7fe2ad60a4d5901ccc1f5a6a8e8398a26f73abce2733a, 0x4546878970cad876b78403476000546e343c0f372264b06628f4c1738ed510eb321c7600543509d20690b15000203489d22172a0000cc512ed6ff1f5beda1e6e10e271b2f18c150b, 0x71a5d7a900cc896d760328170201d800bc0c25bff156b0f02a36dc898fade43b69ccdc3b7a38c9a8a4846a470a1e2057aa6bb01840a00f0003cdc1f10e271b2f03096ffc5028dcf4, 0x50a5346d1f3d238446ea521a88862dc2a3e000ec184b7fe28141e14a6a5c5e26a29bb1ab50f1a922630fab63e0038d7a2b1f0003c0c25bff140a14a68db2e2f1b9e88a8d0f18d5b, 0x7f8283c294d178c63b1f1cc9a8a6ea644f2ba04fe20c650ab1b35b1802e48f11d8007c3b0f03096ffc5028529a36978c6aa7a47088dd4c89e66cb5e888710c39800761e0612dff8a, 0x14a68daf48e111ba9486a2218b70a98c003b0f03096ffc5028529a36cb8bc631f2a9e91c22375322795ccd58cb2fafc483a868f8004d45375331a13b1ab66b4bad8323e00033144b, 0x373d1151a1e31ab6970cad8c69f5bac88a0f502e0400a003964445032d08a000681240630003096ffc50283c294d4b8bc3e3193514dd8d5a878d491170fe045b8f8000c25bff140a, 0x740f800b74f88076005c2804020002150d15128012a540f002f058a75e62c25bd511268b3a4a418000662b164b7fd1014eac622d27293a028000c25bff140a2f078529a971b4763e, 0x4ad84e60047613363e2f000140cbc1629d1a4907922db12adc7c0622c8a09323fa22408f73cc6485325a0973070b01cdafb591bca80089384b44b0003c0d2222802f058a74d876cc, 0x150185e39b7608562f000128439a92264a749cc000cbc1629c542f229da6cc1613063e034a27a1782150000c49246093239a28000cbc1629c8dc39cebf6a3d4f4e6004ad80f400, 0x4800141c31826ba8441c54aae2253e152602f000140c2a024bd5d4220d51048a955c44a53981caa907950000a2a024185eaea0d09782c53924566eb8afd131f382821d94a4ce8a8, 0x24187382374ac2b00024a804470363a25001501809491582b028d4b1080d6e82400540207019782c538bd0404c82341e48b6c4b36b548856cc74024017867a80562b00025095d, 0x26f01c12a381b82c24760b835c1f540878f0bd7307018b9ae2500032f058a7471245676b74d877c16119183a0094000cbc1629c54020244a8a15bb64e6c0ae0b0904c1daa7a09, 0x2c53b0584c1adc7d3f4405d91113b99906b18963caa540002419782c5384a2b8e248aced6e9b0ef82c2323073f1280013784760b09835b8f93e0f8f418fa878eae60e2d028b1ae2b, 0xbc1629c8d471b238922b055bae92ac0d079387b21103588a807425000284a09065e0b14e15c7124566e9511a6c749560683c9b206a939f9d2832915800142b0602638566ea484b78, 0xc1dad70a0b75c2e574baddc408767ae60e7d01c79a22e2a001b7020f0ac000cbc1629c2b0e0970584c1dad70a0b75c2e574baddc408767ae60e7d01c79a22e12800142b0e094120c, 0xa758c38542f1ccf55fcd1850a1d63270109d148d2068a00028a80cbc1629c93501d2534145ae28b46a390480c850b44886e03b09ba53343a5686d398012b622f00019782c53b0584, 0xa7249511c372a4009248bf9500030a44aaa752a9c0018084c14e005ca84428500372065530800140cbc1629d41c2668c285949d1261d63270109d148d2061d00028182515826f058, 0x4aaad89f42a9d620f8f4180a7d8fb463a2c5380238560bb76248858800186145094561d1f5e16f5f049629d632f1e93e6d42a9d52aa8e1582edd892215400375f9deaa00032f058, 0x2c538886e53266d93f53800120c53410ac8a00026f058a7279324412800140cbc1629c09128ad141d5b8f94e838d24a38ef079dcdd22831f63af038024008a06094561d1f5e16f6b, 0x15876d6a70daa9de443b9b94c99565b04ea163271060830ab486534ec7c6030005e0182b0edac12922b266e771680099e3816cb15400bc5ac120c53b21df739f9594ca7005e2d609, 0x28802f058a70c0bd84cd0751ca9810c001782c53ac75f1f150e65e3d178000cbc1629c304760b0983b5a9edc1bb82e54372ba5d6ee8710c199e023f3423e2e180001409065e0b14e, 0xa097a573f5ca85585167809a0241d4a22318418ba25252a9f89edf18000140c18470ac09bc1629cdd4cd65267494d0656ac50ae67e5e4921482386843e00021649e4a8329a00a2e1, 0x1bc9ca60018340a30498a1073282880060090634cac3a6eca10851000c10809065e0b14e4934e34edac89cd93f884167a0b40c189e000502419782c538611c49159ba99aca4ce929, 0x45094600cbc1629c4f28a104e916314c9e003b9d9fc53000c11484bc5ac120c2c53a34ed361ded93d4f4ad18a167c74a22c2880060090614518cf29b4cac386ec9d0851004126284, 0xa72284b59499d2528b95a85733f180309e2b28d151b4630d1d04416823102528b84c7111992449e0018024162c6d40632522d2b0a400bc1629c25accfc600c9ea31031d8302ca200, 0x26f058a72d56c4334a94860027894600cbc1629d59499d25341a04fca28e15aa9082763468a691288004b782c5391559499d2524fa093c01782c5391425ac93e804f0002af058, 0x5c9629c933a4a5160928a98943006118a56eb85cae975bba1c430667a40a0e3230028b462900015782c53812515311172435a8949f6bb99286147a40b50b496c9429520230215646, 0x2b0c010b74f8b482856801518d18b8846f1402800142527de2d7732c538125153110940c0dae542b5219191c32b725ee00808dc98c61ba1db2975bb884caca04002f02527daee6a1, 0x5d8a2ac623c9995eba0e00400050502412004a9301200028291208000309e05c20751c2b028009e25065e0b14eb5dcd267494a2c0aa01f104a94729014002527de2d77306024a2a6, 0xc81acc1155fb95042e92084000c0280572b007592a96914196af580f800020cb58740001af030000a029ec020100014100a0497730866e6494a7c210058d5b4d0383f52642645753, 0x5659dd22b8d0a43ca8c81a8bf680f8003a0804db042a6c2a658d67358ac4200008300a1d5c934ac218e28ae621000043a05050209a4ab6331d1369bce2733a2b4711c2b8d24466c6, 0x144a4d2b3bc4a000e80418090407d716c10a7986c814ba51c6312800121d04616e6356ec7102246a08400010e8141009b6331d1369bce2733a0e06c3e214f5cc6a3f8e4118c4d, 0x3255eb00e000741808008243eb8663a26cafb6094d03010a99bac3069c8523496b925e372b884014d4d5aed88e732401f2051abce4c8022b96e641b8000a4a26958931c471c9ca30, 0x6f37d7c260f8001801028201ca04d0810e8832311727d0187c9a44643bde7331d1b231243880c00080603934a66e8111c6e6448b221f000300a01663a26c0e0fabd7021b2552d228, 0x7eae42803000214cdd0aa39de631280018010726940ff01c303e214f32008c4202859a1433c384200060041ca0a01054cc402055de21001b8d0dd100000a092513488c877904b2bd, 0x1800120c00a15729a5326558145a9e090e1ca1a5941400020ee6e3cbc2667f8e050000c00bfc1c9a0187036b933ad488200180018017f83934a001c303e20109e04a244f3342a23, 0xa2654d4099d6cd8e58d02c7b205f80874ec0a8000a082513488c877cccec6c8d0f52e1a5b065f63a2dafc28000282418017f839340386ae0261c0dc30284d22321de3a2db01c394, 0x7784de4c5ad9b0a6418d2f57c3c09800028c40c34270c75994260006004120e4d3fc06144ca9a56a15c855de1b62b01039470854000111c35b439178ba621b00004180807269fe03, 0x4d3fc0614a03744b91470361922901f42a0000830100e4d3fc061453266812b50ab02a5f09cceb66c8d38c7a0b5ebc4592409800020c040241c9a7f80c2899534ad58152fad57340, 0x4030020e4d3fc0614099b9ba77793b4396a59c7034150003012010403934ff01850261c5005586c80206dbae9b5234daec91469285c1e3f8260004238c61b00030020809871700e, 0x7482eb6773b2a234115225c4e0b000218ced13879482b0882c000c028081c9a26910acef01800120c008201c9a7f80c28133b9b98cf26eba51a154cd02662701472408105c240400, 0x3b04d51108d5dd1d75b75d2e17205800101d04830020353039332b5c82c049a5abbd25338d56cec8e195b92f70c7dcb2974baddd0a656504c0032138ac2200060241002072695a99, 0x104dda910f2498c0b0687170030726986151598c4cc88a9b911050d000121264854000c0402416020726ab6773b2a234124bb2464ce09800101d060040602072694c99058458c77, 0x6b75d288bbdd4088db75d2e1720100018010400c1add058081c9a8d249231c29812d4f0903ca446f0200018080702c38a00103426c676878342f19489cb20719381a00060241001, 0x24681a8d4d5b01a000e8080a01060240608769dcec6cb627e7ece64136d54b3fca063276a0d81a0002934ad1c05801bb042b0100002008316e03000243a0c0083934020182c38b8, 0x7000060c008281208022201a920f2441d1c15da8ff229023e48e79892d04b903a604c5c6a03400050e83004010482124918e412644d46db1353f29b0d8c310700012080607416e9, 0x4883a2a13543bcd445630ec660e00008020c0e84c340f390ed5f6c3704c000872c8a40e327068000c0102012705726cee4416b1986260980010010183004885c1141eef83198dcae, 0x303a0806839251a768491c75b6268ed5b0aa5d9c32068003a02060040608048341c8eb62693e3b4283e0c87444502d18033bcea44633b4641e618541c00040300401068ae341e, 0x7000100c01074251a0f034229a575cce0997191c22000404a349149034a644632993211088003a0c040351d6c4d038ea4463264641200008060c008153e8506a7a56a626959de0e, 0x11440530d6947074d4601381a004ad369d4fa854535349ae26a5889b8aa70e99c8a674be9d834000400bfc16000600802090400c1a0e0202d333fc28d6211c020003a0d08a781d73, 0x25135df331c1b0ed1a5b0f40e97923583210164b40e000e82c0a0302005996db98fdd16f9bce2733a069289b908e181eabf440ea1a0d00074060b020041009b6dbc7f73533a41a88, 0x602c103b4fa680f3f05377228e1691434efadccc14000601416080181002024fa14769a0393428ef0bccc710d3b21cc90e593e4300a00020140b02804040c01a781a9a4fa167ea6, 0x7000180200ab95e0a050016eb832028000c0281002030482c04074d27c7685053209a060705c2d0e7e99422e9989b420b203000160847114220002004070d8c2201edd070000401, 0x3044dc0a070000a03060200c4d6e840fe664d3c0ee070007416040281c0d6db78281c4d080440c000400c1609c2b75d31014b0c20000587408010181adb6f0501ddec80bbd61a88, 0x408060702638030ba5014dd2200c00010183004040343510dd222b9ec7901800041d03020060c0082c128e372695c0ab99c01f200d488fa4ab330c9c2972024000707038000b, 0x40300c7002000081c06000082c0c6e008000202010000c08019dc89334c808000c0181802020282d34ae66035d0999b91e70969ccee7401]
private def chunks_0 : List Nat := c_0_0
private theorem chk_0 : checkSymLeaf 946323 779380 autsM_0 autsA_0 autsB_0 specs_0 [] 9 9 511 63 471 48 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 779380 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 179104) = true := by decide
private def ptags_1 : List Nat := [0x564710005e27101c01718b1006a18b, 0x5e6710005a671000566710005a4710, 0x5a481000564810005a871000568710, 0x568810005e6810005a681000566810, 0x5a491000564910005e2910005a8810, 0x568910005e6910005a691000566910, 0x5e2618005a931000569310005a8910, 0x5a661800566618005a461800564618, 0x5e2818005a861800568618005e6618, 0x5a681800566818005a481800564818, 0x5e2918005a881800568818005e6818, 0x5a691800566918005a491800564918, 0x569318005a891800568918005e6918, 0x5a452000564520005e2520005a9318, 0x5a852000568520005a652000566520, 0x526720005a472000564720005e2720, 0x568720005e6720005a672000566720, 0x5a492000564920005e2920005a8720, 0x5a892000568920005a692000566920, 0x564628005e2628005a932000569320, 0x5e6628005a662800566628005a4628, 0x564828005e2828005a862800568628, 0x5e6828005a682800566828005a4828, 0x5a932800569328005a882800568828, 0x566730005a473000564730005e2730, 0x5a873000568730005e6730005a6730, 0x5a933800569338005a933000569330, 0x5a934800569348005a934000569340, 0xa9062010a1062010990620108906201, 0x9946201089462010b9062010b106201, 0xb9462010b1462010a9462010a146201, 0xb4462010ac462010a44620109c46201, 0xa9882010a188201099882010bd06201, 0xbd482010bd082010b9882010b188201, 0xac4a2010a44a20109c4a2010bd88201, 0xbd8a2010bd4a2010bd0a2010b44a201, 0xb44c2010ac4c2010a44c20109c4c201, 0x9c883010b5622010a4a220109ca2201, 0xbd883010bd483010bd083010bc88301, 0xa9ca3010a1ca301099ca301091ca301, 0xbd0a3010bc8a3010b9ca3010b1ca301, 0xa44e30109c4e3010bd8a3010bd4a301, 0xa48e30109c8e3010b44e3010ac4e301, 0xbd8e3010bd4e3010bd0e3010bc8e301, 0xbd243010b5623010a4a230109ca2301, 0xa20c40109a0c4010920c4010bdaa301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xbd4c4010bd0c4010bc8c4010a48c401, 0xbc904010a49040109c904010bd8c401, 0xbd904010bd504010b5504010bd10401, 0x9a4e5010924e5010bdaa4010bd24401, 0xba4e5010b24e5010aa4e5010a24e501, 0xbd0e5010bc8e5010a48e50109c8e501, 0xb4525010bd8e5010bd4e5010b54e501, 0xbd125010bc925010a49250109c92501, 0x9ca25010bd925010bd525010b552501, 0xbdaa5010bd245010b5625010a4a2501, 0xaa506010a25060109a5060109250601, 0x9c906010b4506010ba506010b250601, 0xbd506010b5506010bc906010a490601, 0xbc926010a49260109c926010b452601, 0x9ca26010bd926010bd526010b552601, 0xbdaa6010bd246010b5626010a4a2601, 0xaa507010a25070109a5070109250701, 0xa49070109c907010ba507010b250701, 0xbd907010bd507010b5507010bc90701, 0xbd127010bc927010a49270109c92701, 0x9ca27010bd927010bd527010b552701, 0xbdaa7010bd247010b5627010a4a2701, 0xbd928010b5528010bc928010a492801, 0xbd248010b5628010a4a280109ca2801, 0xb5629010a4a290109ca29010bdaa801, 0xc000000040bdaa9010bd24901, 0x440000003c0000003400000024, 0x840000006c0000005c00000054, 0xb4000000a40000009c00000094, 0xec000000d4000000c4000000bc, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x1c4000001ac000001a400000194, 0x204000001f4000001dc000001d4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5ec000005e4000005d4000005bc, 0x61c0000060c00000604000005fc, 0x8a400000894000007740000062c, 0x90c000008ec000008dc000008c4, 0x9b4000009a40000099400000914, 0xa1c000009fc000009e4000009cc, 0xa6c00000a5c00000a4400000a2c, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xc1400000c0400000bec00000bd4, 0xcdc00000cd400000c2c00000c1c, 0xdf400000de400000ddc00000dd4, 0xe2400000e1c00000e0c00000e04, 0xe6c00000e5c00000e4c00000e3c, 0xef400000e9400000e8c00000e7c, 0xf4400000f3400000f1c00000f04, 0xf9c00000f7c00000f6400000f4c, 0xfd400000fcc00000fbc00000fac, 0xfec00000fdc]
private def c_1_0 : List Nat := [0x5a30b0e07097e8a00b7256ed19bbdbc1896b85e2eb71b95ce348d70384c12300254185946c68016e4ac641880132c564354b0012a960d06d2e9500466346d3746e320091d14e271, 0x171d6ea00098b48e74b900184c9201000113b7dc0006b36452de00bedfadc00b75be337691c6e8b97b85c6eb7391802dd77b7de2e372b8802e171b88012a0b3f89562b21a65c0095, 0x678eafa00b8275597dbf32870482133d5800bb106fc005b999768612022f072be80068355ade001037e9acd840baa76ed7765120800086b3c8e38655dc003723b3aec00b94342848, 0x91c0ee03d2041158c2649389aca56002e0acb95f595985b906fcce80175a4ac0019976c1121a938fb0f6600048910b2fa9a4f93878b767b74ca662ebf20064be800ec08bede08478, 0x4ca70c21e60df800c4648909a766103ce48abc17148602fb8b3000655f5fa47bf410d66cbb5d53b7e001b8dac87440048643b2081f7e003f49a4164dd88e9d805d4da6c825f400fd, 0x1387d7227003f49170be91e442c3b020e5785a26b369f359b2eb7d000f076ddcd8016cc4648909c764c83e5a829619a5799cc49a4f29cd001809b0ee6401704ab2afcb6626604926, 0x55a7973721d169bb9d004062e4536c1338005a2aef19a00090591c8c1bafc004aab1fb2492c8ee03dbf668917dcd890591c8c1bafa003b26c102727109350167de0b678cd800e482, 0x93ca64e007e922fd9ab96733b018bba4db045c1a2fc00ce26af09e7ee6ae476241b8b71cceb741e393967400fdcd5c8919c374133a45225d738004d9d9fa488e03c4e4e4d2e2f022, 0x12071779c003288e9ccd0ba5d9c98670019a4e288c2c10f4c9f6d171958beddce000ae4f5de6000c4cc0924e9995cb6597e00256fcc4648909c764c83e5b2c95c9f309b13ca40126, 0x91ab2fb291e91a0ad01215cb89e455e01e810d06d2eac003f652cabf11f399d121d9399a078b9159e5d4062e1e36bb6086894800505b39374739e00471906ece8024d2795cb3319c, 0x860012a814b8121d2909c85020002ac21e1419c8502001e91a05236815d2a5c4503c3481bc27adf0c948112e0587df4b8001e919610c19df400af870ca52000d06d2e1a004924a95, 0x87ca43af5cd000784545b343129000f08a4c66c3c009502452050e1204d02e54d2ba1845408000a6342c300095918f48d021217102aeb7bfa189702438266f90970000587850e121, 0x9566800b6918f4c2c412267330e00254091402a0458a257e69cab6098fd9d00872710b9c7dbe5da4f2eb8502003408d5d9c0001026ce870dc8cca870012a0531c31283fcc325328d, 0x92c8c26ce87436ea48655db38a3936621c00924952b2302e787eb6bf18e1c94870026b0c652daed3499e724d27cc4ad472c984bb3c0070b80bf9c004924b23bf2665b0e9649a512b, 0x5de7a9a57a651e9549cf000ed7571e78be3b6ca682f783c67800e367281c8606c8545e78cf0006ee41c14583750053ea152a9002a554badd9943f245dea40072d56ea00cd2540924, 0x87396a4e1650fc54e093660c2a3ccb84009b6539470cf50b54a0b960185f41e5a0cc551515001cb9e933806ece5038870514e2e9f41d5a0c857157080338e170388c0e00048cc34e, 0x702540923870922c13bb489944887002a4e04a8121d21150dd9ca01912d350e00328543f150012a04924964726cc1857624cd439cadbbab28543fa900246ac2e2052a0492494599a, 0x166aca1539428cf1c382692693e62672b51cb25d301500108e1310a9c0a393660540002c505414bb8a800b6625f848e14cc38007442075c20056172468170c39899a122040152, 0x870a8482c8b47176140e4059f262f0451681002552e053b0a87d149739660e093661b6e36a8ecbe9a6cde02e78150019ca06a981b217179e1aa001ba324d9830dd660000a11e1b2e, 0x65271750c1ba82603211bce66004d12de6563427e60004ac592e13874b800050605203160001017008700048ac5d8724ce08d35400245dc743945932b0012492a5646ac2e2052e05, 0x19088b2da7e15aee001308d46fc2c889c89b1bd4800b44d2904c3c3dcd400ca4e2144cb45188eeafb9a0020c3f8632938ba7d88d3530520edc930002552f0e0202e5ce046c687106, 0x9366144619a4d6a49d71b2c4d725a9edd03c112fe68002cb914c37a9301f650a9001c11a998012a9787010172e3b4ce4d985118577309a4d6f1775f938e40807855fd30005496a7b, 0x72160bf77a9002a476305dc717e656680038bab05f656bf001b6a36c8942eb53c0c2ee0071a90b0e41c32938c1ba88df752004d12a979802d96138b9205c9c9a8012a0c4bcc01733, 0xa2c18083e4621338ac00142ee7079190a4ccce0000a0c80c9b30a230d4a0c041f3293684313ec44b44d293343c7254800e14231aee700c931e48334e6800f3339559b77001daa59a, 0x7208c70c1a90017ea46526d803811391f6509a8017e37bf3917e006530070e428155f6bf00356689551b8e6aac65852e4e98b82c4a743d2d4769a5f88d580097254180580ab2a4e0, 0x7daf4c3511fac22d0119bcc36005a5e12f1d452780f0183058d77d4c9daa23e07a11cc64be80169783a0dd32981e8e55e9e20a6000d55118558bf524d46f527227070ac005d46efb, 0x58000324b649cc7a33582c0014fa85446f1602b850874634060c3850a62ee19261cd3000110cde698002312e95a3d26954ca6d3a9f1aa2d4169784c5f4be8b0d9c8728463140444e, 0x2aaf476456315400954b81518ef423a2ee4b648f6260a3420dde004a8162c2d5a87aeecd898ec7ac9bb800146845af477770055614f334458010183053359c742c24246648ec88cd, 0x84a2cec8c2f85d148a003892a0564af8c313360288a8b63180888a663382a8c0004c29172a8012b47a4d2a994da753e3545a825d181b4c2c00b53aa3bca055898f4c2be0d800148b, 0xa8d4ea9554644e166b234259270223cd7267450007a615f23000952ad1e934aa65369d4fa8016a353aa555143d30af914004ad1e934aa65369d4fa8016a353aa156ab13859b01446, 0x4c0f4c28c4cd54a2fc748745cb54c0011a9589ac0270074025306741a60011346c2c8cc94c402286c22c250a6f8b2c000092222d8c3c4c0012b47a4d2a994da753ea055454060c04, 0x77802994ea6b8800819249646d59a2c24ce0a2bbdc4375c941f2f834ac000385d145f2f8353bc01239249502d59a2b331450da29313058001148d4ad1e934aa65369d4fa8546a754, 0x56801608192496463d23171a1021b0928b3356cb6592b71260365c004a254e2002052b23580f48c5c6842e05511b0928ee0a2ccd5b49a85ca951771051deb0003811a9428be5f06a, 0x2e0012b23be492f72540ac0b8d564a665b2c95c9dc4e0a2ccc368a4c2365c04874195b2957a2d741b0014516682b2b99a32458017af30c12d16c61e22c00611ea3132637e074a0a0, 0x1f358b800455d46e617241626382890174852d83852784580144619add514006517070e428300c2d71fbf62772241008af536ae0d05c0065cb8377216470515d20400ca5c8e0a0e4, 0x149f41e1a4390000bb434d5f6c034bb01e293ea2c00e51bdd9c83e1c204c2bb432fdf6c1353b01e7d14a92f0810025545058990088293e83c3487408012a812e170005cba8dd1661, 0x5c8e10261434d5f669458a41e7d40801ccb72537c62173ea2c00e45135da03f89dc08a817f0c4fa9e0d05cbe8e40800527d078690e8100255ca81650e090cf1fa2cc2a282c4c8045, 0x3ea7834173023880001bb9070ba5fbecd4e65b925d1008b99ce0cd568006ee41c2893861a92fd48980022c52a2bc18548bf46801c87d078690c8f47184c0d64f01916002065d94c7, 0x2896d9726af0427d0d17076e46b164c03c222e93d13351925cf37412d020068239a817b7911fd0707970014420100005c201000040cba046ee42cc751a9856985acd01f5c1fc31, 0x468024677cc2566f389ccea793d9f4fe8141a150c80c95b2317d975134102ca63ae49cbc109a4fa1a46a39a81707dbdfc81001f4347e1e391ae5f22a7a266503cb900f3130cdd28d, 0x3252aca709391a3c7214172c00598588c251034527d4680192ca2723588c2529f44e294da34001a07a394a0070e5d72500eb9166a550164a262749305d21669ac1309470c42e7d, 0x1ab053e4522419600059a003a347e1f93e51052857a00cba54531d1403100b000292f0af0025418264009800c461294fa29bc2915c006493476e4288f182ba3096544c4610a516ad, 0x6ccb988c207a040086481840ed7408024677cc2566f389ccea793d9f4fe8141a150c80c940a349aad5765c4cb08e9f434a52e23810fe0bb7096708b9700026cb9355eb05b8857a1e, 0x3ea05943b45b916c8c3034da0d697011b28f0ba0400e36493476e41e23588c245a2c00e3721813c7d4ae5c4d1d5d22c3cb74019602140b3651a0071b249c3c7217d3c810434da017, 0x3f069c6c96513476e43020918206098442a24600192ca26a2cfc1a412cd381f10aec52c2cbba05a2f6ca3000351a2cd1600919df305c71a566f389ccea793d9f4fe8141a150c80c9, 0x200000a656889800779bce2733a4ac8f313c9ecfa7f40a0d0a864064971c681459f8348c270f104e41d97d1abb5f66580290eb084cad598740020748b860d956800c22151234008b, 0xfa4df46a7c898805372284be0a4f89800572a2ec80000f898a2a10299414cc17ba0161082098001f13100085c6c8be1ae80c8422b0e1300026148697000cb098521ae80482c2104, 0x66280c8090003022e70cb3c0a0a82028001f201a412a0282b418118e2e0aee31e0ed940900080c809313313ed1183a4b25e82024004029391406004a7c8000459f834913ba556680, 0x6d100000c15c70a80050188cecb6904c28606e90000e32f981c826002780c0750170a0d90b0561a19001a8d2fa05000ee9545ac8fc1a4889840947d07cd27f7c900120a74ab46050, 0xcbba0aa32851a00c000201881037e834aa54000301d0320000fa1a49029f07e589dd2a947d089667f0c900a0a031018ce54748301d030c800662e8515000221315c805f2a3a4662e, 0x730341cb98e95d4a0f2b21dc83b0300100b30d1f92a0603815425c86944ac326d018005406101fa072e01c0022809a00e54058360654003a0aa3285150001a3f0892a04031020254, 0x5e6f41b002543677030f46cd02301c3a22174805a133f818001d03a556680168524022002c5648b0e8023d1f379c24007001de461d04ac4fa1a3f24814f80c87966801124c0c16, 0x9189038bb200025b7216800e323035ff0181c14924b277151e9749a508800719181aff80c0e080e95a3b82934aa5d5ddf580a565b0f1ad146b75dae06c016e0301800069b06ef806, 0xdc9a4780c0e080e3d1b288481c773ecb32e80c4cd054001c40d7f92494372691e03038203cb96c2a1e8d944240e3b8540038c8c0d7fc06070407974924a1b93100542a001c40d7f, 0xdc9b0784152770c546795730404cab30e54001c40d7f924964c3d1b28a261c343ecaa0038a564606bfe0303820388a572c900b649250dc98a998202653038651500071035fe4925, 0x4bc924a1b93150ac3d1b288481c2ba75c72e02c719f012f150005167b900a5082bc0b057001c40d7f924964d23cc10132a34515800714ac8c0d7fc06070407114ae59201684e4925, 0x1c52b23035ff0181c101e40134b951d20c924943726c4627158b2788a572c169587a36510920a0531450ae007d3f3184f30871444f001c52b23035ff0181c101c452b964805a13, 0x840b400711e8d8aad72b800e206bfc924a1b9348f30ac2a0016d8716800e323035ff0181c101d2a1b924964d88c4e2b178dc763f2191114ae592009a5c5a54748332657152db282a, 0x1c40d7f918f46ca271890bb1c16800e323114ae5806bfe03038203a570784c2a76642d98cbc440038c8c0d7fc060704074ae0f0985c30b53a2a0a06c90852a0f46c552ba88b224, 0xc4627158bc6e3b1f90c8cb8099267400ac3d16c50a063278b400714ac8c0d7fc06070407150512e130dc924b26c4627158bc6e3b1f90c888a5c04c964d6cce806572c2dcc1014622, 0x6806c004616048ec12001c64606bfe030295c101f07840d8a82897110b70a561e8d944d0b809157051882dfccc8e8a0b67b03800e2224ac8c0d7fc06070407150512e130dc924b26, 0x6dc8498df74964500003254440001c4222120d800066b3644824000381a8e07001c4074803800075e03000e323035fc0f46ab5e4241bcc101a0760180c0071035fc0f79095187a36, 0x6dc84a24c5d3041c66410f4001b110159ea17205077214f8cc5a00018183622094480a63861092e3f648a184c4151321f2166bfdc8132ec005400033ddbe661e2094a2a00018372e, 0x2896dd240001c0df221e8003606110a8c404420f882c91eadd8466973da424b150000c220d8a80862420f99297028487b228092cdcff1e8000c1b110485404312112e3e648b48214, 0xd988083e42108001b018880c4090b7084970285225016f988bc847f91080000188836dc9081027128037a18452ebfc84001100c363d7f330804c8632a244b31379d05a200004cdf, 0x1f9d52e13bb4884c9e660c0a8000d81844041f25d94742036c4c144f332442f278000c1b110112e051f21070cf721233840000a8802a0010192422000036220190a250c1f9080022, 0x298a000060d88a5d218702c96b96514850e4298a0000303088364f891540a3f4bb28a8e590c38964f0000c0c220dc480a3f4bb28a8e56dc861c370c280e6322a8000c030d88a2405, 0xbb44a4500130152e75068cc5c785a0a45c00333ecd4697e15000f4909987af2278000c1b5b2fa5c6690bc87a2d0000c441b0313d6cc9974847acc790a12e050644a024c652e8882d, 0x1da454000d8185428090b49f2e2a3b05cff371b4aaca1f11e002800018061b110a8504f974645a2e1f920ab12911b87d728e66c3a24170007e488095400031106c0d2e656747c47, 0xc441b03151cab6760b638ed170fc90558933c083e2da5f360e149e05a00018883606650f88f768933a0026718147697429d41a233c268522e0006cdc6d2ab287c47800b40006, 0x30b484c98632a244102208340847a38762e00018365416cb9e42e64af09c4d650b4001b11018062e650fa24054ba261c0824a085c000186c0c221fc48083e4ba20180880a08942e, 0x271c88e48313f0c6205094478e323800061b8918df81f500eca0e324000360315300c41f4daa6d42c238000c031106c5a42648b89c820d0211c3c483900a3b89220082e0000c441b, 0x4b8147cc93124ee9731708532af1d9e9c8601e331383017879ea1e0000ce2bb23bf040aa4e5c4482e000883603150a05a2e332181047863298312209c840aa4e5a8582d0006c84c9, 0x3088083e4bb24881e0b0301cc20f00036220301602167f3304aa566b209816000ecc0e412800441b1f32408720f2d97c214cabc767a7207c4a60743305e1e000883606019c40e04, 0x10c317c47000ec4aa0660bc8e000d8880c054b8de1c0b0a92dfccc12a959b1d229b90ae73510400220d8180ab66230a180f528f120370008836051fa14ea204f098a637720b8001b, 0x80930180001888363f8901080843a0983e9e14800061b0f135923e174483c000187a242e648a43c0001818441b890152e413911e1cce623087629578a400031106e244b23b355e45, 0x5b086e7213885360c0000c3cca14b241912228b8a4ce72060c0cd0c000061b1101a24054b9bc30cc29281c832301e430004f3303e314d8b800060d888089742014c4695b4b818f3, 0x1a0c5340b002f104400b8999817000883606650147e976493904b706b1d4a0f1e24030001100c36ca422e4080b890fd924e410dc16001101836030f32852c92703224054b86180b9, 0x79ce3ac515834000303088371202a5c9a825b83600132585598f212c319a450a800441b030107c976493488825b8581c0e0000c441b06328161889010c4883a05c9cc9200993ccc, 0x11030160e890152e15649087ef8429d5133b9d4e41a160d05d3418b50b01600034de70180000c3622890147e75429086a233c098737650339e6320b800e683118580006412dc340d, 0x301ce21b01862733a9da2cfa1a49029f01d318055401001c40e0353862733a9d8241200030263296cbc6c1200151c40f24b55ae4b6c935b7300c000a05a0b058005406039c4061b, 0x6341440b00800556a1602c007103818061b008601339b7ce9513b459f41a1a4902846f85518c12000300c0e710583030099c84a74a89da2cfa083b218020d008000c1975a581a00, 0x2fb702c0001824441b1318ca31272010c4394205400093017dc80e000a8e2090082cf96a233408608390300001151c40f6ab5db2db2492c988c240e3a816000081ce236048000209, 0x6e2dd78171e83cb63879460ea140a800547100824440c4f02ed4460a85d6aa6300e8a6dc3a8f464f2910502a0004818441b0b180a6dc1e8cdfcf29116c27014b8142e0004b7dc833, 0x6e2907a157f058b6e95d0cc74b5390c81ede8e9681800151c4020905839496a232982c16000a8e201048313c0bb51182aa60b054002a3880412220a9c8189e1302cf96a23180a651, 0x8800120f018180e71150883601b54924b26b5db2db60b0d8ac764b2d9ace0b065e169683e119a04304208cc54103f0c81f282802a000300ebe0f000a8e2010482cf96a230313c0e, 0x65e16968579187a2f90c8a5c144b9d408381e40020040030ce610080005471008240c220d82c19785a2bc1d6a23055983d18486452e0980ae4973a1e80a3b808440400618ac2273, 0x924964d6bb65b6c161b158ec965b359c160cbc2d2d0af071f08cd05a811984304208cc540f945f80100004120f0181ce22a03088360b5adaa4925935aed96db0586c563b2596cd67, 0x1a2cfc1a4882840f94a3e80a6289014000401cec08000201ce33a02000080738ce40800008600800018040c220daa9000501000120b012980201000241e030301ce22a1106c036a, 0x300c0401118040005020041a010001c06015400c00070901c0005018054e070001c0c04490180007030680e0002818027d03800020203010441b]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 946323 179104 autsM_0 autsA_0 autsB_1 specs_1 [] 9 9 511 63 411 46 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 179104 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_0 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 391840) = true := by decide
private def ptags_2 : List Nat := [0x5e4710005a471000564710005e2710, 0x5a871000568710005a671000526710, 0x5a481000564810005e2810005e8710, 0x568810005a681000526810005e4810, 0x5a491000564910005e2910005e8810, 0x568910005a691000526910005e4910, 0x5ab410005a9310005ab210005e8910, 0x5e4618005a461800564618005e2618, 0x5a861800568618005a661800526618, 0x564818005e2818005aa618005e8618, 0x5a681800526818005e4818005a4818, 0x564918005e2918005e881800568818, 0x5a691800526918005e4918005a4918, 0x5aa918005e8918005a891800568918, 0x5e2520005ab418005a9318005ab218, 0x526520005e4520005a452000564520, 0x5e8520005a852000568520005a6520, 0x5a472000564720005e2720005aa520, 0x568720005a672000526720005e4720, 0x5e2920005aa720005e8720005a8720, 0x526920005e4920005a492000564920, 0x5aa920005e892000568920005a6920, 0x5e2628005ab420005a9320005ab220, 0x526628005e4628005a462800564628, 0x5aa628005e862800568628005a6628, 0x5e4828005a482800564828005e2828, 0x5e882800568828005a682800526828, 0x5ab428005a9328005ab228005aa828, 0x5e4730005a473000564730005e2730, 0x5a873000568730005a673000526730, 0x5a9330005ab230005aa730005e8730, 0x5ab438005a9338005ab238005ab430, 0x5ab248005ab440005a9340005ab240, 0x910620108906201005ab448005a9348, 0xb1062010a9062010a10620109906201, 0x994620109146201089462010b906201, 0xb9462010b1462010a9462010a146201, 0xb4462010ac462010a44620109c46201, 0x9988201091882010bd862010bd46201, 0xb9882010b1882010a9882010a188201, 0x944a2010bd882010bd482010bcc8201, 0xb44a2010ac4a2010a44a20109c4a201, 0x944c2010bd8a2010bd4a2010bcca201, 0xb44c2010ac4c2010a44c20109c4c201, 0xbd8c2010bd4c2010bccc2010a48c201, 0xbd662010ace22010a4a220109ca2201, 0x91ca3010bd883010bd483010bcc8301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd8a3010bd4a3010bcca3010b9ca301, 0xa48e30109c8e3010b44e3010944e301, 0x9ca23010bd8e3010bd4e3010bcce301, 0x920c4010bd663010ace23010a4a2301, 0xa48c4010ba0c4010b20c4010a20c401, 0x9c904010bd8c4010bd4c4010bccc401, 0xbd504010bcd04010acd04010a490401, 0x924e5010bd664010a4a24010bd90401, 0xb24e5010aa4e5010a24e50109a4e501, 0xacce5010a48e50109c8e5010ba4e501, 0xa4525010bd8e5010bd4e5010bcce501, 0x9ca25010bd925010bcd25010a492501, 0x92506010bd665010ace25010a4a2501, 0xba506010b2506010aa506010a250601, 0xbcd06010a49060109c9060109450601, 0x9c92601094526010bd906010bd50601, 0xbd526010bcd26010acd26010a492601, 0xace26010a4a260109ca26010bd92601, 0xa25070109a50701092507010bd66601, 0x94507010ba507010b2507010aa50701, 0xbd507010bcd07010a49070109c90701, 0xa49270109c92701094527010bd90701, 0x9ca27010bd927010bd527010bcd2701, 0xbcd28010a4928010bd667010a4a2701, 0xa4a280109ca28010bd928010bd52801, 0xa4a290109ca29010bd668010ace2801, 0xc000000040bd669010ace2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xa40000009c0000009400000084, 0x114000000c4000000bc000000b4, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x1dc000001d4000001c4000001ac, 0x5540000033400000204000001f4, 0x594000005740000056c00000564, 0x5d4000005bc000005a40000059c, 0x684000006740000066c000005e4, 0x6c4000006bc000006b40000069c, 0x714000006fc000006e4000006cc, 0x894000007740000073c00000734, 0x9b4000009a4000009940000089c, 0x9fc000009f4000009e4000009cc, 0xa5400000a4400000a2c00000a1c, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xc1c00000c0400000bec00000bd4, 0xce400000cdc00000cd400000c2c, 0xddc00000dd400000d0c00000cfc, 0xe0c00000df400000dec00000de4, 0xe5c00000e5400000e3c00000e24, 0xe7c00000e7400000e6c00000e64, 0xefc00000ef400000ee4]
private def c_2_0 : List Nat := [0xcc00244f833894e2ef8397f2e006431e231215e580166ca5980163c1e532a12c8cad1b940021ca12b004ae968743802798317e440012c8848010f7c1c72a00bb532780a139952994, 0x15a1b2e687799dbcf730c08019663b2074bc860ce2f981bc08a657443782a504d4a434354cb7800f746aef32882cb7d745a1ab46047d810002a0d9166400f791466066838bbe0c5e, 0xb182cbeaca5801328829aecb23e5d3105a686e26400154a268d01a932645a990065990c75e472050c158ba4d13330b5240b082da9763231c5a7020065990c75e470663770c2e332a, 0x6f1f0c2d1621a2445746b4f32192fac53200640e97918714305699911a1de6e37bcd32008131d903acb2f23918860ad334ba580296684a3041a1100ada96009344df066169c524c3, 0x4ca20a68d0cad82499002c590c7a58ce2f021d6582a9a060513299003218f4b19c2e043acb2f239199521932676224cd00c07be16a71b1ac400f763b2075965e47132338bb86162b, 0x2bb7dbc0067b0c66be4515088df2daedba298100072662a15dbebb2db78008a4e8d446f633000500b332485000092656ab60cb8a180e08c464c283584124b10031d9102a58ce2eb1, 0x151a129020063f1aff0021c648d4a14ca03c9b60f254d4764e9f2c96cd6a134a8cc264b10026424b10ab8215178c03432286f0dd14962b8bda6200ebfc24006f33e04335f228a842, 0x5b058240043a35285028000a03cc1e17258c4761f278ac4624a00009265c1178c0a10aa36f059701a0c435ec7a1499d262800439ee7a3d001bc8a1bb7800542bb7cb6dd518314600, 0x21e1ef89111840dd6814946001543df0711041a0eac3e2c018149114000124cc71c10a8bc62048587be24471cb880cf075f3bcc62800267211c092c5c10a8bc61ff021414322b5, 0x46a8040500021c251c1423528461e43e3cc9281a1cce7521bcd84454344181a31acdc0143d0a00111891b056be2800024998e0a0a11189209462e5f1b0d2e1733cd526e77aac2e28, 0x428010e015aad83646581c5a70508a12192a429e8008709266c5908e0a2794cab58eed83964b65f58c24c6b3879a56b11899ad771536af62e6f5f7fce6c18eb0ceca0461e3945000, 0x70399ce0d151bd6a9b0d8592719950e48c515d28c0087231180028092663811894301a685a8042d17008010ee5230056ab60d9e90aac38b4c230c0b386550343185de01001783e93, 0x85444280f9137800280926638a35b036151189341bcff811b0d2ef799b946005f388562e64b3c8c3016999732a2a408011288b99ce697f800285218a31bc0014049331c08806250c, 0x73de045e363be60005aad836de0004a39955637958006f2d56c1b6f00034de5bb7800a34cac10a1f7339d266f56000251c51e560d07561f1601a5bb7946006f03244170a45dbc00, 0x926638a3564c10a0d5aad8220186381cce70b1be32933d07c0200982b1462809266390a88c49fe8208a1604f7349b062f3499b90a005628c50124cc71bc0d0d42a23127fadc280f, 0x3cab932008f3ad0085000a140018e38178b1286561f073c8f000018e11a1f1e89a022a0a601a9cce937049e4280021c78120047058c7588a6140a00470242800d8eed95050040028, 0xc7132a15080050a08e005466e563cd54dd37905b6df5096d70914e89542000383a3cd13cae00067564455800351b9e6ac002348d1e64c4d0115658b14600ca2adbc1a5c06d0a71, 0x89a0015150400050a08e65002a3389e60eae282f0be083717954b00e020009360020100014282380151e523d1340455808235399d2673717df6f23b98c4a5c48abc0ea3000f050a0, 0xe0010aa82e0f00015704281867498b052c714000111cca004150f8f44d011541345ea4c0c95dbeb62a0562e1c00650e2095702800018e0a1403c5097c10713cc1c1000040061f1e, 0x89313e5944364522a65870011cca004101c69be08d2b8f44d0115410a16c070cbd6507729bf53c812636410000447328010e1e61f1e89a00ef15142d9bc07578f0d4e6749b8b8a7, 0x363c450008e651bcb65ac7810010e0a0a0a05a1ed36a10720e17119285a025372994d06c7887000d17a95c2d195080022f50c85a32500001d669e08931a2280001d007784acd3c7c, 0x588a0011e8e65002b66f01c38283babc78502e2b1cae05e304641c0029d486e28000391e00c7328b603ad4105014345424c510a0000800c701c8388c9450944cab054bc14000ca68, 0x81d6e1b4ca4d503c32d915eb0b28992e990002239944c9b8ce5f53970caf94c80010993719e228235491e4655080010e65e1bcd4f1888481a2a46a64001c00c710aac72b817815, 0x14000031e40473281c14285c899512a0181485070000809195400d88c9104a200264501c00c7900088e65180e4512a0181485264005c32d915d654b0e84ac951000501c8f0223994, 0xe43a399432a384ecb508c4dcbc1e0014ef2039bd4ca10002132018f200390e1447328c054048cb7718af18e681d4919a6cbc24478a0088f000e0851a132008e651bc1a0a2de2e17, 0x8e650103c60b95449863b3474a30009c5f93c928800018f200390e0426478685e0c454cb1e00078088e65003119228878008f1b14491038396ea2000ac5cc95100078084c8063c80, 0x43de958000e020031c1e0aa151151a900046ca0c472ce160ea1cf74b1e03e0983a80e2a30031d9a3a1e000111cca0063c800e438503c60b954498518c4550a0e000031e400721c28, 0xbfdf0e2ac502c412b6530361511921b0d2e6799b926ef0a1a4011c0e1181194be8054827515defd78bcdfef8715628162095b2981b11921b0d2bd70b99e634373bd480043ded6200, 0x133a1744205000ec2263a90001c044732801521a530de0d0a16e970da59580f06444d2001711b290e7b9e15cf5388dc6aa082034f6fb56001491c0e1181194be8044ea2bbdfaf179, 0x470384634a341194008256c0d8886850b707c39ee784e935760a1cae99e921d109220a001a6381c230a11a08ca00412b606c4434b707c39ee784e935760a4031d483a6ac252240, 0x4524500425f9e00087969340087960f0011c0e118d28d0465002095b036223c4c0a09a28002596c1a5ba5c1e3b873dd767826a749a008e0708c6946823280104ad81b118528c783c, 0xac44f0bc638b0748a48a8c68423737d505a97348e2221342450005237c80e1740d1010e1a000b64c6938dd02213210266f84abd4eef2e29000ba261097ea3000e462ba678b0750e, 0x22b0010008e00728080e118d28d04ad81b11050a176931a1013a7921965b22b5eae48201002e9ac2321800b65a6f900008a4890c6800050a0784d8e6503801231a51a095b0201b0a, 0x42610712d0000394050711acf5c88c82c2790a1303c26cba5e7198b4e666514003281a579c5a7094c9f02a14828a000c04981834b70e000743b67828007f3a9e6127711b3d7e3a, 0x389a5a21115c99b61025b008a2d490ac0194109695a7d0dac0d2006984618d10c8cc43032d803288d00ad93a8a04028384514084b4233eb0d241a581c5a6d50690624f2159964628, 0x4c24c784537935e52e14000fa7c8416000de0d06d6e1b0034c2312863441a195a85a55032c1f20a41006511a0a15ae496c02290584907906d303c26cba5e7198b4e666515800125b, 0x89430720d0cb01367a1f3803c002c2c0b000ca2e96c9d4510c46714f16034b0158011a094ea28f243140011a0114474129d4502010002ca3403941402456c85f104e21b58161a81f, 0x93078008d042ec148a04c7591941c86d9e9f0f888b5063e9c5a2d308820008d040a23b941586c3cd108b4db871082c20e9e3d820011dca06c02df25ae91a5838b4c86d608b203c7d, 0x15a647d1286034d0195ab9d781631ca882305d0ac00055aadc2a0709c687c000d961a70f3197032e278aa0fe3e2fc55a067158000211878643d156e9fc97186d8541cb5140010483, 0x4304022b5b275140a65aec387f25ae5be2127915aaca7198c6ae20400010c14680436286896056bb4f828fa7c8498cb8f15f2a0dc051f29d42b5852641714158011a08143458201, 0x292938b9110b0016604101760a468056c9110835ba2940b224c4a162e45600b302080bb0500614216444872ba2130cd8dd0f08400405d9fc94a35cb7c9842718e0a30e6c0b04200, 0x20802cc4604885294d090b0016602adc0eca230244294a6848560043d384200b30051a08202ec142b163217c395d10442080059880296e8441b0c5a864ac169510401662006d3ebb, 0x950b400111683a4c2d005996ea5449bdc4190c0ce543300598111d5f1198212541bce0f216002cc08009fc0a2b5b81c58cb1c905782b005996e1b6084950a5371bdc6380c46dd92b, 0x258010f6921802391d3f8cc01665b0494c4445028386f383c85800b3020021b15c74584605305969a4624c244b198b5944f4590618110803a4c2b00064301695104002d860642c35, 0x234746767b8b189c3cb45c93a4d218bc4b2eb53e2d62716002cca6379c1e42b00598020815adae02c60918431d19d9ee34d2722814c61e5a2e44d2192e5d6ab5db2dd6d040010f6f, 0x7a9706ee5198005c1e6e90c000869a805c0d854902a65728cc016600ad83808090b1ca3795ca064155e1b954f30d1bc669871075447f5a454bc61339a9f42c005995c5819802cc08, 0xb30b16c08008cc4ad35003625243a89e1298118692e330059858335b02002ae4ebd48037460696e0625b4d40d706c49f64a3db7e085619800e21d6312c01665b02066254e90086ae, 0x5981027514cdcb1d270cc003c26cba5f3104075a6a013836671016002ccb604004382b16259223c379c09af3974bc241d98b4d402706cce201c0002058331710da64012a745800, 0x213913a360a094c518849d40c00b30716c0800a292c91198ad501a5ba9c0c427222c7017954a45e3300598784d040065d2f0ecc4581219be25657c2ca30c3223320feeb379c1e633, 0x5980cb60e0cc763a670b0243c26cba5f31040763a4699b944e377f4303c3600598784d97076e382b90945f807c5f84e250021f02250059838331dad81001530ad501a5ba9d1606, 0x1607662121291a67347289e6a3717ca048f5298c83d385e455fd3a3b4ee127b03002cc1c198ec74ce04018784d974be62259989d6c2c230483a01120d8fe75849dd7eeb7f450da24, 0x599f0d30306c48192bad038d13e1f6121c00599a6f89581836089414c64880aad038f53e1f61224005980c1b5a0043d153b3f1640e0e002cc0800ad838331d8e99c3c2681a5d2f, 0x8d2650836005993095110cc01660e018360112281684610c769a05092c952ab308b0016603020121189430540d5e3216a88208b5248b1e89001660434df12bc28708d868b314641c, 0xd82070a24c0899ccc1c8e00166009d8581c0306dcb1b0926508a882190c2f21c002cc060dad0581c042c866a27284950a5308cc01660306d682c0e020027f02add640719a89cb1b, 0xe0181001198446ce54c8fa242a342f06600b3018032b0cc32503e1b002cc2c0e01836085a0d86638848f544e581859c50c360cc016647260242655b38c83a79af8de3d005983806, 0x19802cc060d8b06658838b001660e0203a5c470cc001c04080bebc16002cc06008705833500a06ce50cc300a3e5ac281a1c00598662c03280501c04005323e890a8d0bc1b002cc2c, 0xc323028298c82a8800802cc2403004fe3e8abadc10a3380401660300422247286618051f2d6140d12002cc1c0306c10098e9c4b1075808178c82f24d503b1d4b99c331b0009a3c, 0x3002cc2c7281836015582130281c8c92ece700e8dcf3751bc0ebe008019acc1d0a001660306d60242c41c4800b3018362c00aac3808101797824000b06c0100802cc24030221e19, 0x15196481c00598021d474f67c982e018502c1c8828297671c474e54b0c9e82a14c54fd1e8a3a8fe105f430e01955820016604070481d474f67c01031c45941008010f40160010f3f, 0x4b0704829502d08c22849907aea038900001b3081cb950202422b5861045200b32605039670e92c8e9ecf80c2ca08215620cabbc54317a09000320cbd2502a95b4c40000934d4011, 0x549847800b30c4394d108daa15117be04e2a92340226c503c47e380021e9e36000a5f027154905c6c488c40166192885ed3940dcae8a14802cc08474f67c98030a05839a0a5d9c3a, 0x7c0444e2a9208800a05a2ac78221d0f4dc70323c61225309197ae5028ddc42200005e6925f9bc0e027126c6e49728f4002284991e6925f9bc0ebe1100044615ebcc0a705f08800b2, 0x128880024040e04020000891893100a468f81709c55241000044931e8c8402f5a4a24e3c0b080000172be04e2a923402249500f40001b30896c2972be0082a503409222000e44420, 0x2cc20fd9289c5200b30056c2272a885ed3c2e4b0d93c38a71234c66342ab4558e13a577a87a2a7e8f3a8ec6484888007d3e424700043e28680043e205200b30056c04502ac8c2b, 0x540965f319989da6f8230661805428f400387a8642cee81ca8c286778f00001023945e190aca068001128168ab1e0e052f568858aeee8198452001e038526479aa8c2107e4944e29, 0x8c90d04347928000406c3c8600b30804808110a468b5440f022d37c0bc3253940f4000814888783d21c30321682ca90c3c00006cc0504c79d2e53f28a2b133510c0166040a44433, 0xa68846d50a88bdf04a223c47e686808000126a3447e6c7892801662510d444b698dcae8a21802cc015b3e08627921b05c91218009419259280166510bda7280a94d104b00005f027, 0x1e0443cfe1e80003660408052733dc24481f128888c3472ad5443c8a8787000b3260501f0f802cca05a1ee1224090a530280f8a4016654178c2f012002cc08120807a43502d02438, 0x40e1a62014a7c7a404c0a0722a670e92c1168b64b2d6392fcc4be04b9432328f8c801660408052381ea3a7b3e4c01850391633a823a23259cb2b0c8ca50380059810201488868b5, 0x20c30120702c783800b35701020148884e8e4c0a0721c6725874080059886310e536ae21ac0cab62f7c09c54119209c0087ac8c80166040805238698c83e221a0456a3c11002cc01, 0x6081012b520c3022100749820004a234242200598108e9ecf93006050a0722c4b25e822010000409446848400000d9838c13881012465ab4c82118608001662e049a61132c901ab5, 0x50b51892459141c00608241d0c0c85a552077219df2235038000160824080e0e0642d200700003260f305c46b61bccdec41ca2092d36eb6ce84887148ab0180180380000d98441c, 0x138c30138f8080070373c45000b31414f55370700087a98400166100cc112f98888200e2e049a665bf5d6677f0b5c6e60e0021ee816005996ec104838230c0c85a54ee433bcdebe, 0xaa07050f237bc4049446cac7f9534340bc5f5a0080001b300986c1020256abe16808016601656561969b88e25f03c7a28051f2d5e80b01002cc11340096a41860240e058f0080001, 0x6f010061b2e049a66506c90d8911732c1407005980208100cc04b602cbc453102304b81269996fd7599dfc2d71b98080166540ac0a00b3080115c07536aea810d606c32a856ea410, 0x950200001b306d22de0d2dc072607c3828ed1ba1a42080059802026f0696e030d8100ec172bac2a088a8781e0c8fc986e6d48bccde0700599bc150d8354496170de3e0800006cc02, 0x1b8d6540b005980e220137834aa040744aa2503948c0900006cc026f0696e030d82180e40a05e4e094ba587608000745ef80480003666f0696e030d9c0dc91041b61c140bbb46e86, 0x3750c161487030db24a25168d47a40c2930d7b528e4d003002cc016f00c34970da5876c0371c16e0b0bc381e0c36bb4cc352a435b0da2382c0001b3378061b0d25d2c3b601c0dced, 0x3802cc026f5700c8ea6886af581956c6d50a9042a9550d29c36a6502ce56442e98b2a4a038000e062e049400600598020711009bc030d869540804cf67c974b0185c3b163198142, 0x6bec1200b300404de0186c0c2b03811d6c00d29d4c8eae09c148a2210880ba4f35c4c0800006cc06a6884041b15a39bc0303a51d61d232800e00b30083606532380e1d31a353a44, 0x8660200006cc026f06836af4bab92c2301002cc012c2c20e1f01002cc01ae009bc1b0181a9b57472985621ac3906c320a542b75208552aa07023ac105f31bd0120c8a804006c, 0x601006100100010040501890040002014f606000140307028000601b31600a0001d9802b00200007660d80c0001b30096c055729834af539880600010065c02]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 946323 391840 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 365 43 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 391840 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,6,5]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 915060) = true := by decide
private def ptags_3 : List Nat := [0x5e471000524710004e4710005e2710, 0x5e8710005a87100056871000526710, 0x524810005e2810005ea710005aa710, 0x5a88100056881000526810005e4810, 0x5e2910005ea810005aa810005e8810, 0x526910005e491000524910004e4910, 0x5aa910005e8910005a891000568910, 0x5a9310005e921000527210005ea910, 0x5a261800562618005eb410005ab410, 0x5e461800524618004e4618005e2618, 0x5e8618005a861800568618005a6618, 0x5a281800562818005ea618005aa618, 0x5a88180056881800526818005e2818, 0x562918005ea818005aa818005e8818, 0x5e4918004e4918005e2918005a2918, 0x5e8918005a891800568918005a6918, 0x5eb118005ab118005ea918005aa918, 0x5ab418005a9318005e921800527218, 0x5e2520005a252000562520005eb418, 0x526520005e452000524520004e4520, 0x5a272000562720005a852000568520, 0x5e472000524720004e4720005e2720, 0x5a29200056292000568720005a6720, 0x5e492000524920004e4920005e2920, 0x5e8920005a892000568920005a6920, 0x5a932000527220005eb120005ab120, 0x4e4628005e2628005a262800562628, 0x5a662800526628005e462800524628, 0x5aa628005e8628005a862800568628, 0x5e2828005a282800562828005ea628, 0x5a6828005e482800524828004e4828, 0x5ea828005e8828005a882800568828, 0x5e922800527228005eb128005ab128, 0x562730005eb428005ab428005a9328, 0x5e473000524730005e2730005a2730, 0x5e8730005a87300056873000526730, 0x5eb130005ab130005ea730005aa730, 0x5ab430005a9330005e923000527230, 0x527238005eb138005ab138005eb430, 0x5ab140005eb438005ab438005e9238, 0x5ab440005a9340005e9240005eb140, 0x5e9248005eb148005ab148005eb440, 0x8906201005eb448005ab448005a9348, 0xb9062010b1062010a9062010a106201, 0xb1462010a9462010914620108946201, 0xa44620109c46201094462010b946201, 0x89882010bd862010acc62010ac86201, 0xb9882010b1882010a9882010a188201, 0xbcc82010acc82010b4882010ac88201, 0xa44a20109c4a2010944a2010bd88201, 0xbcca2010acca2010b48a2010ac8a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbccc2010accc2010b48c2010ac8c201, 0xacc83010b4883010ac883010bd8c201, 0xa9ca3010a1ca3010bd883010bcc8301, 0xb48a3010ac8a3010b9ca3010b1ca301, 0x944e3010bd8a3010bcca3010acca301, 0xacce3010ac8e3010a44e30109c4e301, 0xaa0c4010a20c4010920c4010bd8e301, 0xbccc4010b48c4010ba0c4010b20c401, 0xbd904010acd04010ac904010bd8c401, 0xaa4e5010a24e5010924e50108a4e501, 0xb48e5010ac8e5010ba4e5010b24e501, 0x9c52501094525010bd8e5010bcce501, 0xbd925010bcd25010ac925010a452501, 0xaa506010a2506010925060108a50601, 0xa45060109c506010ba506010b250601, 0x94526010bd906010acd06010ac90601, 0xb4926010ac926010a45260109c52601, 0x8a507010bd926010bcd26010acd2601, 0xb2507010aa507010a25070109250701, 0xac907010a450701094507010ba50701, 0xa4527010bd907010bcd07010acd0701, 0xa4528010bd927010acd27010ac92701, 0xbd928010bcd28010b4928010ac92801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0xe4000000cc000000b40000009c, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x334000001d4000001c4000001ac, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x7ac000007940000078400000774, 0x8a40000089c00000894000007bc, 0x8dc000008bc000008b4000008ac, 0x9940000091400000904000008f4, 0xacc00000ac400000abc00000ab4, 0xb1400000af400000aec00000adc, 0xbc400000bb400000b3400000b2c, 0xdd400000cdc00000cd400000bcc, 0xefc00000ef400000dec00000de4]
private def c_3_0 : List Nat := [0xb9b8dbc4b2ab6ae600bc050fe4c771ace712b9801b6f71f5a000010a4b4012d56050013ea6536b368b9de0297d0082c0200583004a0b00004171d0080098557d5f4005d1d0516014, 0x5e3389804582f0003e8d0ced04824dcc713e5616dd8a75338efc7e84c71237f000fa343324921f4e35a9f90ae222df94c38964f96ca202482fc00bc490297d25b6afc008d5e24814, 0xac000ca666d5cc003e2412634335e535634e0a0e29f50a8d4a242a76194ccda5e0007d1a199249168b9a9c713e5616dd97f411fd790a8ea4978001f468937e421fdf70a8ea30d759, 0x4d82166f8bf5fc00bcb4535634e0a0e08644a7deea17ca88bea554aad5ee75841a1200c771b78aadabf14a34ad0c5f8014d0a53a9e546e9f90a528e4018ead30839e77e005358d58, 0x26e0c012d974bf040000cb5634ea7dfc88dc5701937807d0eb02db7b902fe00968069d4fa8546a554aad5eb08563c030381000603d12671b70200108899b80000065b4ea7ad5bc22, 0x760dc6ce173019f184211c800f86e1045aec1b8da5984004b4ab7d9190934f8708025b801092d7e6a986095e2262b700ce66ddf50a722eb31c3120c0a62272001208e466c385acdf, 0x38244012d17124882d70be30a9a4426dfcfa25bc5da5d3bc15c20000cb67f40a0d0a86e64fa79f4fe25bc5da5d3bc170a00211062ee1004b6fe211160096c557afcd530c160ce42d, 0x8551e0917259a95e2065b3ce072004b54caac3300ab43a2c629147005168f4500020231ac30012385c326df585004b70a9a4437496f176974ef05c30025a0149a45ba4b5788196cf, 0x81bac767a8c8ec00725a8897cb30fb2582de045fe1411c3385f0918b86952d281c58d8d2002cc5a9148802d0aa2745dd698708025a01bf9c966be221245d3fa050684e1c2be084fa, 0x36bac220e7a3b94828873885272004b4e4b56f08810be1d86f0cd277174ab241d80132924a449f0a76900002725a8897cb30fb2582de045fda49949251f130675a3048c419396ce2, 0x5889664421b49c00071b6896d2004b40266329c96ac56008042cb5bb116683429405cc9699bdd610063b5e82952b821a28390025a01331943e225b2cd9283658815ebf610b49cd1, 0x1db81667281ad484497c36d3f030006c10f7818025a3b33195dcf160044441b83acf0c986f1086f08708025a663288444c570000032d331c9c14ea794db84421dcce40096cba5f30, 0x4b56b7304121b70d002bd8a480436e06001db8166e181b7a1a2e708025a016f0ece46632acc844424be210b19fd01b6531bd053cf4a13f86c775250d5f0c1032d9e7c46c8a1a00, 0x6281c20db8d1ccc4eb39001f51d3c1c000b80407c44db64a10760000cb47665331c9c0b370bea062065c348849872ddb6d34f8213a07623ecd84d779c052dd148005c496036c110e, 0x601ace4534fb99c20096999f0722d9c80105385e2bd62b01e1050a6e3e0e43b1f44920737b9c801053c428e178af58ac014580b892b8392aa249039b6ce4003c42a58a03bbb1f265, 0xa78ec00019688960c07091304256e4c1374ea7b84000196889602162b81624b5a60dc2f86e610823684b8400064db99c2009680566be33385617321920763b000065a6622125623b, 0x8e8a44222703b01ea1ba5d9c2c5583006edc0347ca9272e416ee6b58bbc000196c7498b1a75d6ef4fa8546a755ab560f64f751b9aa2444abe4e5c70800032d148edc0ec70930ab4e, 0x869a912dd1d800032d77acd7d0358cfe8141a10ece06632c7452b0b987c224864b45087b3736de30da1c7a188b87000032d81ac4a6f839104d4897cc34012d2210ee703004b4023b, 0x148b928b00fb259c6e488025a01598ec52653340d629178afdda994a040e50c491c0e40000ace06b11d8a52691392440001968a4771d77acd7c653340d6270870de105b82c60d6f1, 0x2a2695ef803df8be0000cb4e4b31d8a5230a600443ec1649ecbe2349ac5e3173c1723128442a9f05f0000614ce2fa612b178b3c0c2f12f801d7078617d427894c66fc572f80002b3, 0xaa3c2aa84abd60760003269b6f78e0fde00096bbdb84c62ac1804b4ca5124b48e9c3070c6d9fcfe0000cb4e4b1262c1802e7780088435d9c80001968a5665f262c69c4421d3caae9, 0xabd6108f76d900be0000cb69d4fa85444222589c9b83b14ac1765dbdd4aa97caa8c2aef0ac210be0000cb4523b2f88444e077b700c7f58d3a9e88a826d355ea8c764f5f18aec7230, 0x4b476291117c98b03fbe1b8422f8025a5f1488898c035cc304e0580858a4b5a60c76066db9908734d3e4b91255aa2047f000065a22108ec52b1a71ca9edca801aa25f1d54aa955, 0x81cc17c2386000032d58d388843a7a6d34e977800025f598ed4eab3fac6fd0121e0568dd039fc012d1daad4e5f59908524c5807d927f35bb8f011941fc012d009320ace3c1b9dc7f, 0x3e1206ce68e3d1da5a52bad2ed38a8147ae52d0025a013fbe0bebe2999610b377c327f40a0d0a1a29265cd5edd248dc40e67a32d9e9f2d040f8eb91234f80096d0ca6885f4340182, 0xcc11028565b243c3b003fd8c16148025a291d97d667f7c3bc985a48bb9801b08c6a0e8e0d8025a5f599fdf0ef862f8a65a4f3989049b9968012d3fbe0bebe2999610b377c30524c, 0x38ab96acd249105c209f2b162c06630cd283283acfa3b89176fafa823994c9f8d8ec00860d0ee085d1d800536243052bd05a40eec13fa050685454da69fc3b001da36ab1d8ec00aa, 0x7981643224fa6dcc0500014b256733fa409b02800761f436017c142d20d8e699817e5d2f2d0016ecc6787d6cce1317c0014632c8d2cf983384cb7974bcb4009f56446500021b00be, 0x41b183eb56682ebccfaf9bc62eb7a0401c000285094b133194a2861007994cd5a2fc495e6757cda3075bd0220e0021b00ae5f1c4761f60940b420652d09c48218b5d6bf3e8441c7a, 0x18a02e8ecbaa209c000706c22ae030880ab57d3ddb6401d800032d2514e9d4f0880036ef40a080a0e6d92092e3070013e9e7f0380005075329a4a028000a51430509465332c41cc7, 0x2101e36b41b8d85b0f168016ade04044004824b8c1c000d83822ae032050580030025a010706c22ae03089634ea7a6d343b43bddb64e583a47ef0938c0bb7cbd81800014d844811d, 0x5183de8ae328a0012d0086c0a064092b00ae5f430d20e6d8445c2d042759a2003b0cbeb76a375f2fc269b0821a1eb05d526062360e2d004b4364a40e017cae02839b61117019f4fe, 0x5886c0a06088a1f43aa94160231542ac531b92a8139267ec89527995044000196ac4894ea7e080c084e955cec005a40515e9933abf340f0c66cc7624de704d33bd9d63c2f0325720, 0x6dbdc5b4ea7ac48846203e8aa0c0587c44b9060025a0116d3a9e1b02845b6f7203e8aa06589108ce7af57c630a162319c1e0f8598906063acd0677a35c600c004b4022da753ea151, 0x3830012d00818360516ac69d82a7845b60c5ab783e222ab183d5e9957e69369b8a5737e17c6c0a0022ce1b2e2268a4012d2aa282cae32dcde2240f00206235f05800019686c0a11, 0x1086c0a82a753d0e067646cea196ab0202982a9760f1d513ca404f01b1806000086c0a825883042223903000010d81504b121c0d0e060b2fabc75af8be3638b440556aa8b9d1bab4, 0x8547658555831458637580c0040582ecc83f75c245611000065a221086c0a82a753d0e03402801e118ec8ca8c55f9751f0175990060000cb436054153a9e55142c0220096805c022, 0x58a1d60c06282ceb5eaf8c5e91d08280511a8436cc42c7583c00019686c0a82a753d62211100ee976baddc16552eb84060000cb444210d815054ea7a1c0c037bb6c331b402801e11, 0xc14ca680f0fb3984b96319a9d4f030c1e8803dc827b369e4de77399d020012d0600c1e1f5cab8360543a080c205d115b6070449e3a1a40406365b038025a010600d5c663286c0a82, 0x503d01000968041803571983605412c40d74bb5d6ee0b2d87e36c6403b8ea6e68820012d0083006ae3286c0a825881d5ebf12578115f038025a010d81504b10600d5c6503abd7e24, 0xa88180ef8813bd369a6fc76463c183a40e001c29db91d4d81c012da9552af550300002034121d9005004b4360602a090e0c01ab80e088d96d5701018025a080600d5c66328143680, 0x7c421369a443a5a0301ca6212080029d4c386e26d3527058000601968140f5d26571dc6bad342b6999fd0170ec84504585ba15ce9048a2b70a6080000e5a0102ac5914e4253eb150, 0xcfe8008004b406010282140a103d74995c773d0d665ad342b6734ca5970be670b1600b0e9c25890553dc0e007c44c14178e82c012d018040a083c2c5914e18a129f58a85440c0b, 0x6e3eefc0c060010705a4052c55eb04fe8141a15156ade71155a4485c07d6cce3689a25116786018009682caa8a7702c000196d3ed343a750a8208b529816a7058000f04961dc1600, 0x8d2a818009680c0299853b94e1d2ade5677a152e0220007bb1329887840000300b400eb5500303ab317ae01e2a5f030012d32999e80f0000c02d05ac2a5896482a94cce923dc089b, 0xa126e8745a4526940c0000c032d05b401810162e30444983729c9ba782c012d853b884ab53955b9244f840012d018040eb56803020117619ae65b770c12c9058ae19d103b8d02f04, 0x6e04562c88190dd8e36d0a8a4ad088025a0300cc1a582242e02200018065ad003dca9f69b8d3a6182b85bedb6c53a98b7047612cee9876840000300cb462b15c0209246a0b716d4b, 0x40c6f49a7f48cee140050e8d4408800032d0382d420c5a8442d4fa1d3a854104051b8b30502c000300cb536556e05162b8691202c008188dd814004b40203058314207680413655, 0x55a9db8b3bcd2022169805305455c268a7837f12ceeaf8e0701600018065a116801dbcb1643d4629a29bfa46a03f3b2348e0b000032da45e6a4110a539eb51a8044012d03b7a8541, 0x40928ed5c761a6b4d00856ce2994c2e01cae0a26caac078874a9176eaa94c477bb61d06146c442000072b9bcfa7f119561d4d359eecd6039cc08b0e4502800018065a0705b79f442, 0x3059bcfa1d060000158858012da78540001a7050000101b202000018040e0b083210c0653a9a080b004b40601a753ea1516401aa5586820cdac78033a20150300006019682c0f5d, 0x2987c001c05be236760f0001607080500c150c26c32f88da1940a10e3d03a1c004b4b81d000502a060b02c0f047c8e8341b4d38e363050bd03800969503600969743400969543200, 0xe01dbcfa1d0841046130a0534ba1d2a8b49168025b421480002b6140025b41130003c1c03a6d341f6f3e9fc3a0d080ee2176bd080a11ac1dd8981100002035c084012d25880012d, 0x8d3747e0c000700eae860841c2a101dc5ced350d8012d330d0001e16a48441c600286030000c3050c982ccd23000084102614d0c5c98153c55c2f180025a65178000203680b80022, 0xde414000f0701607110b41908502841ebe052d44af4100759af904824001a850c3042598094002124919c8d62c0c0001e16a7c3807490c0681a850d814b5060c50221823346a09, 0x728c8040000b3c220007d9c1e0000b381e0000d90180000d78160096db4140000da412000382c381e04829369a08bf85c203bbb5310891a840e0004d20141cbd0204c29a1d141400, 0x143b9800d0b84e5217000803af90a8001582bacc666110001c140a00006e80a000080f35048000e1504c60296e055ac4208130a6860b17586c60cb2d981e951384616287222c051f, 0x2607000070fa6a0a150b8682a0096df42e00038ba0a0bb0d8c1965b303d2c151085c0ac07887056e90a800922cc1acddcdd09881d8f14c0700007828b842de7d3f892461629d02b3, 0xe06de21c00055b849240782a0096dcc3c00969282a000fa684208130a42a8886bb02e1335bf8406a0902000ed5f84824007730026130001c38176f3f83440101aa50ed5205c012d, 0x18000f35088204203092f95c69150cdf1071f00c00079a84442130b86d121209000d6de7d1248c4016371ced68380cfa577b80c00035e80c00079a844102134a4d28dc24921bce9, 0xbaa100b5800d5aa608008025b55040000351008025b50028000f350888410150182c5d05b0d8c1965b303d2c1202a05f40e0d29d5d1b0980c00f86e29d4cbc93c5d1e120007006ec, 0x762f8260700010020245004000a038040605058ba0b75b085843630a832cb6607a584eee600a01a049039c262a5f0100001010640a00008093603000080201000280616080500c18, 0x185e07000180e060002408050080c04060424c46f16e06c3a867c81800080802000080301800080b0240009088841008000080205018102a0734a4db8f12408036dd040000a01, 0x40101b740200018210c030001006dc018000c0981810000102024480100004040444808000700815e201]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 946323 915060 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 286 42 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 915060 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 515440) = true := by decide
private def ptags_4 : List Nat := [0x5e4710005a471000524710005e2710, 0x5aa710005e6710005a671000566710, 0x526810005e4810005a481000524810, 0x5aa810005e6810005a681000566810, 0x526910005e4910005a491000524910, 0x5aa910005e6910005a691000566910, 0x562618005ab310005e9310005e9210, 0x5a461800524618005e2618005a2618, 0x5e6618005a661800526618005e4618, 0x5e2818005a281800562818005aa618, 0x526818005e4818005a481800524818, 0x562918005e6818005a681800566818, 0x5e4918005a4918005e2918005a2918, 0x5aa918005e6918005a691800566918, 0x5ab318005e9318005e9218005ab118, 0x524520005e2520005a252000562520, 0x5a652000526520005e4520005a4520, 0x524720005e2720005a272000562720, 0x5e2920005a292000562920005a4720, 0x5e9220005ab120005e6920005e4920, 0x524628005e2628005a262800562628, 0x56662800526628005e4628005a4628, 0x5e2828005a282800562828005a6628, 0x5a682800526828005e4828005a4828, 0x5e9328005ab128005aa828005e6828, 0x5e2730005a273000562730005ab328, 0x566730005e4730005a473000524730, 0x5e9230005ab130005aa730005a6730, 0x5e9238005ab138005ab330005e9330, 0x5e9240005ab140005ab338005e9338, 0x5e9348005ab148005ab340005e9340, 0x99062010910620108906201005ab348, 0x89462010b9062010b1062010a906201, 0xb9462010b1462010a94620109146201, 0xa9882010a44620109c4620109446201, 0xad082010ac882010b9882010b188201, 0x9c4a2010944a2010bd882010bd48201, 0xbd4a2010b50a2010ac8a2010a44a201, 0xa44c20109c4c2010944c2010bd8a201, 0xad083010ac8830109ca22010bd4c201, 0x91ca3010bd883010bd483010b508301, 0xb9ca3010b1ca3010a9ca301099ca301, 0xbd4a3010b50a3010ad0a3010ac8a301, 0xa44e30109c4e3010944e3010bd8a301, 0x9ca23010bd8e3010bd4e3010ac8e301, 0xba0c4010b20c4010aa0c40109a0c401, 0xb5104010ac904010bd8c4010bd4c401, 0xa24e5010924e5010bd904010bd50401, 0xac8e5010ba4e5010b24e5010aa4e501, 0xa452501094525010bd8e5010bd4e501, 0xb5125010ad125010ac9250109c92501, 0x8a5060109ca25010bd925010bd52501, 0xb2506010aa5060109a5060109250601, 0xa45060109c50601094506010ba50601, 0xa45260109c52601094526010ac90601, 0xbd926010bd526010ad126010ac92601, 0x9a507010925070108a5070109ca2601, 0xba507010b2507010aa507010a250701, 0xbd507010b5107010ac9070109450701, 0xbd527010ac9270109c927010bd90701, 0xac9280109c9280109ca27010bd92701, 0x9ca290109ca28010bd528010b512801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x55400000334000001d4000001c4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x7940000078400000774000005fc, 0x8a400000894000007bc000007ac, 0x8c4000008bc000008b4000008ac, 0x904000008f4000008ec000008dc, 0xab400000994000009140000090c, 0xaec00000adc00000ac400000abc, 0xcd400000bcc00000bc400000bb4, 0xd0c00000cfc00000ce400000cdc, 0xe0c00000df400000de400000dd4, 0xe6400000e5c00000e3c00000e24, 0xf3c00000f1c00000f0400000ef4, 0xf44]
private def c_4_0 : List Nat := [0xa9000fc47342e2a0007cc4df94e2e0a110a800d3d59501cd454601001f87d51001fa4d25144915b231cd395950001f88f4f001f8a25a1eada9c003f3ee26003f3e9f2007cc4cfc7e, 0xa0d424d0691c964906001fa4924001fa4b25004160d070041a0f06001fa1108001fa1309003e626fca742a160186d4a1e771354d4c73aa000fce77692c8ebea9800fd5076114ccb6, 0x69c94007e69ad894d3001f9f5359b3ee6efc9c4187c522dade480053b0863060041df3137e006a5063b8040107831197cb79199e832a93ca20c003f11c98e891800fc4623002a6ed, 0x3b96ea4d32e198dec1629ee9e68612e88d33002262526003e626fca7552130800cce69249ac950ca6044991b36a889d0e01002dda92a9b000fc4b95001f3137e1483a87930004c1c, 0xb4cb4cd86b7440b4998d846ac690be6a001c8f16933004154e33448482699868000307844260b0a85c361f1088c9a673633948dee7539ec66206ec2c000183c22130a85c361f4e, 0x925a6a002dadce45570c9800e73dcda160183c22130553cd6191088c98662070b74e50e0042a190e860014ee79b42c0305a99718d4f9a9c936e1102d06cd2078bd0735001714e7b, 0x88c4219532e2b105379c49a1c00998d846ac690bd580031c2c03059ace29c3310376a8003f29d043ea70026e554d374253800328249e4b06e6e0031c2c03053949936e165081041b, 0x169b5c95700544c70b371ca4ce1621aaaa0082d5582a6ab09479334634d14200a835c2e436834007e2555800733b3c95e6a11b86aa009b42c0307844260ae73dcaa1c63aa22624b4, 0x60b10f7573926dc21bad2615ace0bbb8681344bb801592e159715a001f87f59001a8069aac0021d36858060a63a88350555abb04e676791a8069aaa801a705ab230101b532293635, 0x699c937554386d030e709a8dce63dad14835ad3495ace17d5eb75c001f97cbd27d6c007e2655c007e1ebb80155874da1601828350eee36819360d000060b0b9b43aaa0d43d61e473, 0x7396e1c0085cda1c0d2d34cdc72709aaaa25102c41a000696a1d36699ba1672709a9d40182a6eaa87033c88d5caeab54759aa80056216ad74007e6aae098d500035dd0b00c166c5a, 0x4f218006e399d95e3caad71dc8d43020dc003f13eb8005da04920846d540072103866c000696cef36153a9c633611ccecf2718001a776980568ae998b96273870d9a4e4364d800c2, 0x8a180073870d9a4e4361b8007e22929cc4a00034ee2a24c38f6337a124010b069dda7361538cb601829b9cd563daec928d01a193c0e03392aaceab85d224900564b8bdaa8003603, 0xc1e110982b8c9289892d2222e88430955537398340323234e46a70924007e871ecfadb390687c5b5b868007b3eb6df105538cd12b44304844994586434000c8693c1900505b89c, 0x439de20e6399d9e4034d022b5554b3b8100000834ee5b24a9d0e4a82d58f755672b6aebd698e856d145b8c33100020d1c21718015ace1a34c01054480c14ae751cc9400069dda70b, 0x10be156a11b9f02e0d52b71309d5f96086695a924920060394be4900369f0543e3701a0000c141a772d9254e8788398e67657bc8069e073902c0856b386e080042c03050696c92a7, 0x249f5f01244a687434459a432e324800fc5f348007e476197c00ad43a9e0ace2480dd40a2c2d0763745be012117a92400ce56b4c74bf55834b000672b50ea782a79129a0d819a63a, 0xca3930240da6d3a00828e8568b0cb8dc2d93921c01592e0f8ec003f0f8b6be1f000030784424110f8642e0aa74391893592e28eb6b82508534e16d1c50c490029ce6e62321e0aad, 0x5b9d93b4f629cd56ad73ad9121a9a92400493b54504632d8060f08848221f0c859cd56e75b04a4c1a652b4007e22aac0049a8a8d3a9d00124ed514116d6e63858060a3e43ad0768b, 0x1a3ccfa373e13914dc662d40c5752938002e4503c1c9956800e4254db6d02150a800920183c22120887c32165b31add8aab5b4984b3654a74000183c22120887c3217052496cc751, 0xa8018aec2e128004e248060f08848221f0c85c14c6eeaaad986a8631cdcc1546add744a108d1b41500124030784424110f8642e0a69acaa13ac639b998aec772d82a8d5b9295a2a, 0x443e1815a7c2e0a5b1f2dc4a871022134d9058f8004900c1e11090443e190b39aae1d555b0699a0d19c3667265483400f8651f01acb06800030784424110f86054947355d553ac6, 0x443e1815a7c2c7cce250951ab70306c1ce44c05c7c007329870ce828f115332556d702a75364d64a00414948d5b81836ad722602e4a004150e2044269b20b25000933300c1e1109, 0x45235741b488653871383847c0000c1e11090443e1815a7926170506a9a663e2e2e094214d385b48638834007e1fae106530ca70e270709280001829241aa61e229cc388741e1109, 0xa8d558d4f5ec2d6c1a73124dc2f0a800920183c22120887c3217050ad3c1aee5b2f47ca22721c426b5a2c4dc2f068020aba474d832b4458ed0e004d385b486391c5744e004147825, 0x848221f0c85c14920dae11aa3558731a9e1551222661919a7116da0f834000dae0060f08848221f0c23546aac6a7af616b60d43892155a0ac66f40a8001b5c00c1e11090443e1846, 0xc1e11090443e190b0aa894c7387095689f548ed54a02005401051d0cd16da0cb8c4a0082ccc2a8e71a69c2da38a182a0099c14329c4587d34e16d1c426335cb804a15000060f08, 0xd1cc8cc1412dcfa186da30e41a00034b477858060aa7a7544ecb71f06a4d370d002708c0c0f8000d2d1dc030784424110f8642e0a81531ce1ca7a754436185ba6e7072128001a5a, 0x84424110f8642e0a151286a1c46412f9465c24a31721b4526c481500034b40183c22120887c321c7382c2ceed42320ab0c4609ca4cdb2c0d5684900034b47700c1e11090443e190b, 0x4128c4a7d0c3e130120ca25163a090002b5c41034eebe2e168030784424110f862ad4cc15bc2e0b0eac3104ae16d9546a585a094006d12ad14a582c894003516b904a00069dc0307, 0x1c1f5f04d19a7c260006968ee0183c22120887c3217050ad7156b75f3054c5c090e079338708134e16d218da7152a38b21367048000d3b856b8be2e168030784424110f862ad8305, 0x99068007ea3060007ea5854007ea204c007ea0c5527178fc623d1b8e048007e8b834007e8b020000183c22120887c301a772d04a9e69acb14e6ab87319da1aa8adc27545a2b00200, 0x3f45108fa7dc562ced23ae17c682093dfd005ec084d034fc109c0000c51083913c54114f24bb450490053d64a8559093e49001cc8cb15b9a86a003f4705a008a255385412802449a, 0x168cdf148248513c130031e9ac86e150920000c522a0806c6232124249e512c96cba621a12866362d8f0e44e3524a0d1c282b138b0be4cd71029f0dc853d2016801db4f35ae0b000, 0x8a4541084138e426d473874309a7088ce46d6ea94b22d08b7998570880228954e15c5a00100d4300000c522a0806c610831a15263343a549c24130aca28b4c960625b47974c43425, 0x2093d764f00006288493ca2593196cb8b2000880629150403630848cc94a8575128eb8580015003148a8210828193d8ef535f118ae00088062915042129f23ab8a1e0b3399500001, 0x27800b01100c522a0842150aea34191a54198313dcecf221805ab516800b01a2d168001100c522a0842384b2542ba8d06460c93c5acf2d000fd0627b9c624b5193c007e3b9744ea3, 0x8a8209f4f2c0b42411421ddcc7355acd4e282eba176f42695000018a160b515040b424250ca11062827af8eee65eaac9e0000c5108582d454102d09094328314046b8465ea9cee4e, 0x91789e0000c5108b3768a05a0000c522a08420449f4f2a0b48cb3768a022002a00629150413e9e581684908f989bfa01028196822825b9554e73ac399e0ef131346b04168000314, 0x1c84dced4398603ab20d0a0b3231300003148a8229e847cc4c5a73232096e677f56201028193e46542c898343559410745050898015b7653ca8000880629150421050b25409860ea, 0x2da9c5a471a8b4007e2d8fd8c35001f97a451ea99cc38168000314420984e778a8229e1106c61f31339919d882142c950308c849fc4f2140007023fc0e08030000629150453d0826, 0x4205566280a80006018a45410ed3baf5d8ab0a80003144209c26e70980003148a821094f131dc4e0359a9c5152918b5d0eca4964baaba5069761526d31f0493e00c007e3bd48250e, 0x8806291504036308409854508351866b8a2184642459128681a000a84d4e018a45411501313aa6120a80006b80a80629150454026a7089dd7aabab048b25d0d3a8d6260004c0314, 0x67203000062915420202203069cc8c13142e17c1e3b89d7aec4155824590d094e06b6e3a8149e0a0380ce40080003148a8201a460184508a3138e56ea20c076ac1a2c84c0003, 0x9f03822732319c24135d28cd03959038000d034ee7b3e070469f57593c06013000181b3d194ec3c732319d74e0a79ede0120000c11408a844007e9f838000101cf01a000080e7406, 0x231cc1c8351864221209a26660458850000300a2d09274e4a43f2b0d4b6612f098008c67342e824000080c8ca3419cc1c84542c8943c99a281ef71502d6e6710268220003036773d, 0x4420eb21100004068483c22130a7149e532b96cbe601a0ca2d3813382d1aa141103d3615004e5ae9c110500003008390814680542212088029f59540540003072102869ab8500003, 0x8442614e293ca6572d97cc0341508b8d1c895a2b8e03b4e2c0041f0000c020e4241e11098538a4f2995cb65f300d044303aaeac1d2740c000220e5a2b87674580600003072102215, 0x80c1c8493ca6572d97cc034115a04dc61908800020308838768b0ca38e0246c35d360c08800060e42060d2463384974c32987c00030083908e20c07eb357618600001018390907, 0x80440003008390818399183e11a7d66aec5683b8a2675b2316e8d0803800030c118e60e42044ce125ba35745362bb8a2b646040220000b4022110000c021807210d21f680443e00, 0x5a04400060180422d0abced0959619a4e87579048000e01844113485456490983c202200018341d4f08a127b57789ec62f0599983cdf088001d4facb18c751293156e8d332ad6c8c, 0x4d83018003c1e5ee15000200301090001c010880c11347145649070ac21068e84c2a4f2995cb65f300d38ce0895a2b9383b012c01000008180611684eeae84ac9a42a88092c0743b, 0x1b08da41f001f97ab62397dd84c333403e00319959e1a00004220e0183418155c29d84c629a127a310c0000c110080c2ab893b427729424ae5b2f98068e09c0ca0dc6895a02448f7, 0x42cf412840a22c120014a156809160ec2853342a028003f4e6741f8aa1127179dc7e311d8d4703e00a9ce43ea7a706814964f06c3e003f54c553342aa4141a1eb0a0c1f25ad0f48d, 0x99aa43000018181a1100838108449cee7a100587c280041a383c1000004100d018382aed06548f4f70c188ba1f04cf45484a7050209604800540aa7050001107034020801855701f, 0x38281853d38340a05000060a4f258360a0003806110a0aa661842a90c6ee612883cb41d8d85c8b69064488e0c0001a089e8c83c1e001f83c1e003e9f6fc2f840080b74078002a, 0x45808000e08820060a76b9d86c6540ac34845a224c7511b8bc16c55bb49c892559b0a43e0f0001b3d19068000e0880c1a09051754ec26317970560c14d093d1882800016c384e218, 0x13e677137fbf4040007044060a76878bc1404badce0259a0c320b4f22466bf0f8f070ca31bb8401b4b99192a50b815e002002411e4810000101159289561f0000c5685522d0043b, 0x13dc12849d8401e9430b0d501a048002201013dc0a0941a385eb410b59a2531a30c12000080c1c027b8641e8b450ed661f1e0240006093e677137fbf40a00090181c0a76878bc14, 0x80652b500acf60c097b850162b2e9fc82405e024000d0702004010881806849d8403295a80567b06078bd28803011086bc04800020e0882004f704bb4f4bd762ac0400008182203, 0x950cd14d07c01cd0170b29412973201c00cd6f9441200030140a0001818040808a1276680482ab8a25c8700c0001818100208825093b342e9461d050001a0e04008220601805093b, 0x1d0ed6804000040a030104410830c81d46066804d13330228962ab02000040e088200c07519a1745237b0972ab77299823803000220e018140202040190619ae54544a7610e07933, 0xa01019c002000101002d8008000802018600a000103008000182004680100006114700c000401864060002014068b020000805]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 946323 515440 autsM_0 autsA_0 autsB_4 specs_4 [] 9 9 511 63 289 40 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 515440 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_0 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1285792) = true := by decide
private def ptags_5 : List Nat := [0x526710005e4710005a471000564710, 0x5a281000568710005e6710005a6710, 0x5e4810005a481000564810005e2810, 0x568810005e6810005a681000526810, 0x5e4910005a491000564910005e2910, 0x5ed110005e6910005a691000526910, 0x5e2618005a2618005ed310005ed210, 0x526618005e4618005a461800564618, 0x5a281800568618005e6618005a6618, 0x5e4818005a481800564818005e2818, 0x568818005e6818005a681800526818, 0x5e4918005a4918005e2918005a2918, 0x5ed218005ed118005e6918005a6918, 0x564520005e2520005a2520005ed318, 0x5a652000526520005e4520005a4520, 0x564720005e2720005a2720005e6520, 0x5a672000526720005e4720005a4720, 0x564920005e2920005a2920005e6720, 0x5e6920005a6920005e4920005a4920, 0x564628005e2628005a2628005ed120, 0x5a662800526628005e4628005a4628, 0x5e2828005a282800568628005e6628, 0x5e6828005a6828005e4828005a4828, 0x5ed328005ed228005ed128005ec828, 0x5a473000564730005e2730005a2730, 0x568730005e6730005a6730005e4730, 0x5ed138005ed330005ed230005ed130, 0x5ed240005ed140005ed338005ed238, 0x5ed348005ed248005ed148005ed340, 0xb106201099062010910620108906201, 0x994620109146201089462010b906201, 0x9c46201094462010b9462010b146201, 0xb9882010b1882010998820109188201, 0xa44a20109c4a2010944a2010b548201, 0xb54a2010bd0a2010b50a2010ac4a201, 0xa44c20109c4c2010944c2010bd4a201, 0xa4a220109ca22010b50c2010ac4c201, 0xbd083010b50830109c883010ace2201, 0x99ca301091ca3010bd483010b548301, 0xbd0a30109c8a3010b9ca3010b1ca301, 0xb50e30109c8e30109c4e3010944e301, 0xace23010a4a230109ca23010bd4e301, 0xba0c4010b20c40109a0c4010920c401, 0x9c904010b54c4010bd0c4010b50c401, 0x8a4e5010bd504010b5504010acd0401, 0xba4e5010b24e50109a4e5010924e501, 0xbd4e5010b54e5010bd0e5010b50e501, 0xac525010a45250109c5250109452501, 0xb5525010bd125010b51250109c92501, 0xace25010a4a250109ca25010bd52501, 0xb25060109a506010925060108a50601, 0x9c9060109c50601094506010ba50601, 0xb5506010bd106010b5106010acd0601, 0xa45260109c52601094526010bd50601, 0xb5126010a49260109c926010ac52601, 0x9ca26010bd526010b5526010bd12601, 0x925070108a507010ace26010a4a2601, 0x94507010ba507010b25070109a50701, 0xb5107010acd070109c9070109c50701, 0x9c927010bd507010b5507010bd10701, 0xb5527010bd127010b5127010a492701, 0xace27010a4a270109ca27010bd52701, 0xbd528010b55280109c9280109452801, 0x9ca29010ace28010a4a280109ca2801, 0xc000000040ace29010a4a2901, 0x5c000000440000003400000024, 0x9c00000094000000840000006c, 0x12400000114000000c4000000b4, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1d4000001c4000001ac000001a4, 0x56c000005640000055400000334, 0x5ac0000059c0000059400000574, 0x774000005e4000005dc000005bc, 0x8ac000008a40000089c00000894, 0x8dc000008c4000008bc000008b4, 0x90c00000904000008f4000008ec, 0xac400000ab40000099400000914, 0xaf400000aec00000adc00000acc, 0xbb400000b3400000b2c00000b14, 0xcdc00000cd400000bcc00000bc4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xef400000e7c00000e7400000e64, 0xefc]
private def c_5_0 : List Nat := [0x9f2d001284aa4d3ab710a01b22d8e800eb0482c1a3f2090c8a532a95d1a5f24a44c24b4998c9a953481d2e6b4ca684980d928364008693c0c01038e9d4ea00359a8d400351a5c06a, 0x949a99b399e2e27a3d3d1de5421379f404ea2d0296a13093edf6003a8de7a003a8fe78003ac81691f7191c6eb89c800da6e7b38c0075a2d1a6f4771ad221119ccfe253a89cf2293d, 0x3638cd80094255265435334ccfb42060187d9cba83c0300b29ea127a800ea183e8854d0482c1a3f206c8b56e663628cc8016505024f59c80032180c0003418498600066942552654, 0x61220008a5f85514000b240a6c2440563a00941aa7a587ebecb4fb002b1081a061e11c7b0f3ec00751f0f800dd74c7cb0f5001d640dd00241ba1548000a86a66c75ea5c5c1b1c600, 0x3d326532b97cc263346ccd52289284bc007592c7400759091800587db246835001d48c34000d06633000d466a619801c654941a99a66362e0b8e54814dea3e7d9ea3a883ea282a2d, 0x8000d4cd2e151109d19addc72894c7cf446950905b22924764d0397a511c1e3b0e9081898c0204e5241ac08b176040928508000d666030113cb91e94c76ae3580250904514e6200, 0x3c144688e979ac012835334a8e3442756e3310841707e0c03c0c6b72a9920851694d1410001d6081b82c190a00048785e8e65030d60004d0012002a2216ee3941a99a5c1ac7c20dd, 0x2f968faea441911cae000080aea44000212843b18f46b5c17d102d4e9f4cc165b1ac0010631ad705f9421d7d2f0b250fa1510bcd380444002511f6ea1d8c6a364f1081803270429d, 0x4d8098cfb73038ae0b7ecc4001609b05f6004e2d842163c3d4006a66ae55ce3732e0d8e3004a0bcfb5b9987cf571800de707eae40010944a4d4cd3d3190f2a379adcc66362717021, 0x99bd40c7e198a0f0a63fcd4329d0c802512935064a219001d58c5e3da6c32023f212629500cd1ccee3902970cd1f90856f8581143200391cce90039000ae0b953f9faa714cd0007b, 0x884462513531fc571c8b2d07eb83946064e672998e60065aa89918001d48f1b5c4687f188b4580025951d000758f47cf520128fe86b8a211ce600360d65129954b192fd970d26132, 0x1b210fa181a8015c1035335c6355c1b032f5268d9089d030853819001d46c36001d49a4d004a0d4f503210fd3c228cce67814459609421011eef50005826fa8b000ea6f39ca25274, 0x7d874a8e2570009a7c43884573d3c1f83042000425129353355cb90ca4d2a7c108d4f018424f5707e364f0e8e60990942e414064013c71914d84200ac1dc0a21001ecf800b8c004d, 0x733b153073214210e46fa461212851da1642001d60aec001d608ae00064d4cd94040840f269c652b83f1b0667415b993a784e29850ae4a03408ec210014cae09b295c0028ca100a8, 0x2b2ecd60007ae484b82c319905021000306c03399384b189e08400552081e19004a0d4cd0806484840c03cf887108d4f010001a99a19388425129214f63e7a63320d6dd574a8b43a, 0x8380d4840c336508f710641ecf65908c07d0f0ccb07a48168a08c620b5b28a60250ec3b0aa62022324269140035335721065ca11ee073310c8ea720492815023cd88004db1cc863, 0x41c52847b80d4cd420601e1965ae484b836019cc4b3c07862a651a14066343144a0bb21000d4cd08382508f71210320f67b2c84900c180b07d0f1acb450451b00cbb7518c8400, 0x359e13a183f1d1147315875502b001d4fcb8158a07eaa684826c458fba9f04e31b885600944a4e8e07133c56a6540751400198790a7e509ec066b002d0a2504eadd761e1698d422d, 0x884448a003ac4884003ac4c7a009e8ae3d1f3d37436614e8b400751b980bec615800d4cd08381c44215cf45ac66414020002e0f5542d001089a1071382512935335706c9e3763e2d, 0x1ec522b175b864e81e17b699431259c018a8402510226078182aeb59345b640343c4d00004a98fe310632cd6740029e38297f466351b35800202d5c1b278dd9b4523e3d271093a85, 0x6691508090c041706c381e836784e8e4a2a9408310a005c1b0d4cd22a101210272756e853408500a6078183c2f4e395940c4a055b6c3299c00010361393a85353348a8404c422242, 0x498bc1eb57f89934a8200854a682e000127a2c3f5945c078bd3e9335970006a6691508090c0410a5a2f9f437103d444b0427e8f4b80f8a455267c30c5c42b7358c43c2f6d168006a, 0x42060b4103c1f46ac62a0f03210001a99a4542024201b881ea224e210f6291530c5d6e5c0f298e82108000206a6691508090d9e89d10889087b1430ade2b1738160665a2e031027b, 0x1d42cec25001d48e1b00040e46a0c024f07d1a8663e546ea1c7c0f732e432003904432cb0ba4c18147eb41c86f3239832003a844e47107b991e61274823e19000468a11001a99a45, 0xc800d4840806c4b3d3f514e46f730d4e6281b8a000721839994e4320dc00753498509205a11e3e375c1b4dcf61a8028b505a47cf4465754644ec12c8e487e83c76112684c0e152f, 0xcab0374539275cc372bb1a5e51470dc00542dc606e00081a832ac0dd16a0b4a8b24f461272746a00081a832ac0dad28a6191a749d1f911184a00081a832840dad04a28649849c9d, 0xc04036b4a2c7c8d22924764d0397a392664029148a003a91d93468f9ea4304a448a0b499241e95258452e4d09a640e152f22a8cec3a251fa003222802174f255388a00128d4206a, 0xcab0374512ca46a4596cac9a780c4f4fc374a239267f3201460f080854a800081a832ac0dd144b291a9165b2b269e0313d3f0dd4ca71935c40d3330a5ca4e000dc4a6a0cab09a78, 0x5613436780c0948b3d3f13860356b064006a0cab09a781b95004100dd144b291a9165b2b0c4f4fc3f182a1c81d133546a003a91cb4b44f0fc7e003a91cb45a000c065002d000206a, 0xf040e47b499441e175bb2dca6604800207235085588404895260f0bae596e57319842000605194250006466103906e8ab49e27a7a2b16addc08e70884cd2f4e31ca62100040d419, 0x978ea167608000d4103906466210f025581ba2ad2789e9e8ac5ab73226e5e3a3b024001919840d409420a0fc1b16b2412001086466103902418147219006b773278ba09000243221, 0x2bcc58e2514000a63b56894000926a0c301b081f898324b084000926a0c301b081f8324a181d83c00a2a4d2900808543200a2d41693d8f9e88caea8c89d9239241e3b0893426070a, 0x648a094e4012745657978a000bd7c95c5600049c9984d4187816180d840fc28801306477580385000049c9984d4187816a90db2430103f0ce8a3010c09ae124aa451a0e28221609d, 0xc040fc330f02c5123168853a577cd45fafe182994e2908000127266135061e0586036103f51404e4250c04302092541c88108023f22230b40009393309a830f02c301b081f86745, 0x393303cfd2b9e85a1c924be3b2793078000908060f34539330b60e4a9f02432810780145a82d06c7a16abaa323923b23b079342207091ccbe14768586c0009393309a1b41d156950, 0x12855b02864300a648712a932231da5c34000494070af140017e8b0a894000910c09aebe729203405022c532ed520b0340041868ce2545ae8081a0032dca671080012100c1e56945, 0xa284158726606d06183c86a00191902d94f91587caf2f5307034000484036830c1e4e4cc0d02cb2303d8680009a2d4020ac393303079198c03c94499d8f67f0717c73510e15d1c1a, 0xf271ca763d9fd46150e361848e2994850e25e18c340004841683e41860f345393301602720c046a35301438956c88c000908060f34539330641e810382495118004432658780009, 0x418e56e7d1f105bb369ba863e230e000ea249c4ee74230002420726606010793f8b838000450010000843c222e3c8440009082b0e4cca2ad034b7360f906183c88d28930c8380a30, 0x119e86cb73e9b07c33139e42e2522011da0d7bac0820d00289ca2a1280012934186820ac393305c790b8956e7d1f3766f1f1188c00931b218be9e030856c5b128001272661d8f61c, 0x8a81c00090d04420ac393303894498341c183c88c5c300f23903103d329504f8889884b37f8f4af145b9880aef729002ab5788e00e8d02800f2840f88c0009418683810393312893, 0x1381c0009028682210561c99818059e4662e3d01c049d1b15dfafe2d838f822190a504b64ba90860200024341108060f22e3d44222421e9c9980505ab1c83053284441e071ad1f17, 0xbb283a1c7101c00093933004830d044f4363eadc7c05080ccf21403c4222421ec50d89e560352a177d32c382770a994e2003800a45560870003e71910d84100ac1de0a06801c8a1, 0x120c0eae173b0f21406adc6c174f00dc8b52c808005f303182e00360f93cdd8fc189e0d000240483028682210561c999103d4446c425b9f47a6c1f0cd3d143c8500e2a532a10027, 0x3c81c1945a83e6a2fd7f0bd4ca714840000903aad98345a5145b23924be3b2793034000955b3068b41f06d3a1917924ec0700024e4cc01014040038ae40a0004840e4cc560682205, 0x5a06c7c9d199e40e0c06840b0b80300c1ee44a8bc9212810c496960280012055593598345a0f8369d199e40e0ca280dd4e4031252ab00912e0406000240aab26b3068b41f06d3a33, 0x4ed15686294b265b2b178414c2118840000606025686217a994e31150a5aed21004000060602568626486caeab078000a026683000063601c00050139c0c00048080aab661346945, 0x920923a9d9306e06832ccbd289347038ca21750582a047903c0007078416e0f000300e0604ad2780f4e8ccf345314a5932d9584200196b0c406a6543904c1d13b50200003818180f, 0x4a24d1c1532bc94604088000e0c030363c7a8fb74c529950913a1032b8594e02cb198e53080000c0c038363c7a8fb74c529950913ae45a9642000048181807a2ad0c4c9079e85a0d, 0x8fb74c529950913a170885032e17019d469c0194d868b0aa5402127a00c000c0319536a32819dc419000181807010363c7a8fb74c529950913a1744b142414000300c078f47dba62, 0x91d872280b8000c07060241b1e3d47dba6294ca8489d0ba39c2e00a08044a02b3792212088000e0c030363c7a8fb74c529950913a031096d909c0c99dc003000300c02038363c7a, 0xaa5414127e008006533ba82200030300e0d8f1ea3edd314a654244e80c22654d9642ec80a16d289310ba808157900c000703030120308995360d8f1ea3edd314a654244e941bc91, 0x8fb74c529952b9d90784426140385c321a0270b821cc66394c0400038181809010163c7a8fb74c529952b9d90784426140385834489d9e08c30831ca198cc72d8f042aa0894d24dc, 0x78240c0c1a2ad060809a4c1c16108140007048300c0232b316e362b9650740a0ba1fa189e1881c2394d0926809a00c000f04818191e0684004344184d260e0b0840400030323c7a, 0x81203030300ecc5b95e803641a51268e0718842e90a811e40400018180701024ca035aa6c0a1f5b8d8bc833f0600600030301e0903994a4031a015568372060b27e4e8cc0600, 0x10020305804000304aac0600018250604000081e34018000e020082598b7020d816830100002036500400020480c18060381598b71b15d07400202dface071892ae800849e801, 0x10041806108040001018101c010000408020b008000102a4c02000200c1005]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 480904 1285792 autsM_0 autsA_1 autsB_5 specs_5 [] 9 9 511 63 236 45 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1285792 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_1 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 260528) = true := by decide
private def ptags_6 : List Nat := [0x5e47100056471000524710005e2710, 0x5a8710005e67100056671000526710, 0x56481000524810005e2810005aa710, 0x5e68100056681000526810005e4810, 0x5a491000564910005aa810005a8810, 0x5a9210005e691000566910005e4910, 0x5e2618005ab310005a9310005ab210, 0x5e661800566618005e461800564618, 0x5e48180056481800524818005e2818, 0x5a8818005e68180056681800526818, 0x5a491800564918005e2918005aa818, 0x5e6918005a691800566918005e4918, 0x5a9318005ab218005a9218005aa918, 0x526520005e4520005e2520005ab318, 0x524720005e2720005a8520005e6520, 0x56672000526720005e472000564720, 0x564920005e2920005aa720005a8720, 0x5a69200056692000526920005e4920, 0x5a9320005ab220005a9220005e6920, 0x5e662800566628005e4628005e2628, 0x56482800524828005e2828005aa628, 0x5a68280056682800526828005e4828, 0x5a9228005aa828005a8828005e6828, 0x5e2730005ab328005a9328005ab228, 0x526730005e47300056473000524730, 0x5ab230005a9230005e673000566730, 0x5ab238005a9238005ab330005a9330, 0x5ab240005a9240005ab338005a9338, 0x5ab248005a9248005ab340005a9340, 0x910620108906201005ab348005a9348, 0xb9062010b1062010a90620109906201, 0xa146201099462010914620108946201, 0x94462010b9462010b1462010a946201, 0xbd462010b4462010ac4620109c46201, 0xa18820109988201091882010bd86201, 0x944a2010bd882010b9882010a988201, 0xb44a2010ac4a2010a44a20109c4a201, 0x944c2010bd8a2010bd4a2010bd0a201, 0xb44c2010ac4c2010a44c20109c4c201, 0x9ca22010bd8c2010bd4c2010bd0c201, 0xbd4830109c883010bd682010ad22201, 0xa1ca301099ca301091ca3010bd88301, 0x944a3010b9ca3010b1ca3010a9ca301, 0xac4e3010944e3010ad0a30109c8a301, 0xbd4e3010bd0e30109c8e3010b44e301, 0xbd683010ad2230109ca23010bd8e301, 0xaa0c4010a20c40109a0c4010920c401, 0xbd1040109c904010ba0c4010b20c401, 0xbd6840109ca24010bd904010bd50401, 0xaa4e50109a4e5010924e50108a4e501, 0xbd0e50109c8e5010ba4e5010b24e501, 0xa452501094525010bd8e5010bd4e501, 0xbd925010bd5250109c925010b452501, 0x92506010bd685010ad2250109ca2501, 0xba506010aa506010a25060109a50601, 0xbd526010ad126010bd1060109c50601, 0xbd686010ad2260109ca26010bd92601, 0xa25070109a507010925070108a50701, 0x94507010ba507010b2507010aa50701, 0xbd1070109c907010ac5070109c50701, 0xbd5270109c927010bd907010bd50701, 0xbd687010ad2270109ca27010bd92701, 0xad2280109ca280109c9280109c52801, 0xbd689010ad2290109ca29010bd68801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x84000000740000006c00000064, 0x12400000114000000940000008c, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1d4000001c4000001ac000001a4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5ec000005e4000005d4000005bc, 0x7940000078400000774000005fc, 0x89c00000894000007bc000007ac, 0x8f4000008dc000008bc000008ac, 0x9a4000009940000091400000904, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xadc00000acc00000abc00000ab4, 0xbc400000bb400000b0400000af4, 0xc0400000bec00000bd400000bcc, 0xce400000cdc00000cd400000c14, 0xef400000dd400000d0c00000cfc, 0xefc]
private def c_6_0 : List Nat := [0x792ec6cbe26ca93662343e1386108a6822009538d366709271360067168b6d75d801e0615db6878465f91800e680bc9b0fd789c4c4fa5e36c7a475faf0006b363e2020080c74ee77, 0x8f47cfb2090c8870617c1893723152d566280880202f239118231e3eaedd6387c18936e40e2d566281c0023c9a5f9257c4e48354048c490e070008f0f11802481386ebe4d000ef01, 0x1096e1ecd6ba14bc1753a580c28001de031e8f9f6402190ad644295a2e0c4284dc8c707574368c228001dd6a295c0d1eac92196cf8d60b978fe38001ddcd016c3ad78f2393e88c11, 0x3b3fe00434b2ad6a7c2c8bc2e7f4d000ee43180a96d0f1c2142e96001dc22d87d3ecea76293fe00ab1510c610f5b214701723000f88e0f0e0001173405b0727d3ec5052652ad9c30, 0x75045b09a598401ed249a88ba1a4a11800e6808a1d4116c119349b13acd8e7f0803d44057c1893c8d0f0f480a302800b2576735cbcb3001dd56b51b164f8103f8d04cb84d800ee75, 0x2f979ac2f003a5b6621400022e680b6050ea02c78fa4648acdf4fb3a9d842b5179e490bd339a1be05001dc0b1e3eb9a0228750448cfa7d9d4ec217fc0086173e11800058f39a0228, 0x3fa14b2ca558a88c00138956ab818988005855948b31e48960002710c3d0a58003a992712c0bdf87f2909d564800361cc051404602fa7d9d9eac91794956304b086a685230023c91, 0x87ad83c3821bf82c9e43074900023361cc051404603477dbf02071073a9427631121a4c7033e0c28c4e8f07e4e51aac3c0e00164ac9524001b0e6028a0230123120ecfe2c51df862, 0x8f24cba5f6a920001124018b206001ddcd010883890528f1f442b523041b005143549c8e2b3f886f518ad1100663818011e4d05992932e958007708918200e6c3980a28652ac4e21, 0x914924d2508800ee05652ac480687ad9082718035fcd9218811c0e000840d47a7018002aa781800d8734042205141181c067d1d82cf56485d441a2414956211843d6c86438cc0a00, 0x3e0e46cba6794086f5230c5e8e00193d2631002d110032300066325c05800772a890fc0d089486c16a42396d49268440077139486c8e26881ba16001dcfd278fab19f2010cc2432f, 0x952608c001b8d986390012584422631062007895152c8118b9642e001b4dcf8088001c118f51ca40e000141c556340422b50b1f8620d1a91822003b8141c556340422b53f2b41a59, 0x5005c100061304844f00404222e759c0621f278e54ebe281349ce20f800dc5480aadae302e2c8f2230ba04129727801d701088b8e031182ac72be611349c4223031c4a44687c3e00, 0x688140077113f49e5321b4072008f359265c04a506200379c1fa2200021e46f383f4100075c058c11798b83efd378c49e39558221f5315020005380aad98d7181756422400201697, 0x80845eceb02bf5e24f2290c1036558b4f0a605854a69504000ef53aa47cfb2181556450391c1a110a86438f0a60594d2408001dc0a0e7582044f2808458cf3170c4a85d278e48675, 0x79405d60505a985a2355ad06cc252108160004089e41180bac3e547382d840e54a0484395243ea62a05800180f500e40023132c81c003b8148a36558b5647813031020b001dc44f2, 0x5af9847c26940841595119321d07a3412003b8d816008f359265e04a5012007581444f280844100b0608c1ca6739505c3104000185418aa418008f299202d06055100c001dc1022, 0x6b924b85e6cab44026003c8e408758157c4505afd764978379b2640f801ce3053ad8bc0c6b83817045f1343a003bc0c1c003bc081800043ac0b0108bbce4265929c5a2b2baad9009, 0x2bac12f214ad45aaa2d820e4fb0e87c544d954ae5c2e18ad840306c8a80077960c40077968b800057582012f2390a554b52d8b43a1f132edaef0601707ea65f8f054001691416bf, 0xa0a4b6eb05aac5a1d1307c3a0002aa992ce1602d7c4d954ae5c2e18ad96e34148023c292db2528120a285401a0a0023c816b049285c2f354520004bc852aa2d8a9ac5c2f3541200, 0x40aa41e4245b109814000241005791c9f6141496d02120eaf83ed726caa5c261704800be0fb5d5c4d958c50e321a2d84c0075814b85a600e8f68f0a9f85a160f801e409041c9f605, 0x541e44a250015cbacb130000a1d0f899a21f000148a1d05d4d562d3c0552e190c2844c00399d1fe1f001dc861d0004a020808bbce409758157cc20a2d148420a0005ab2180818e57, 0x7e822023d792e4e2285f91c80e70780010eb0484a0211778503e2612a045e0f04800250104045deeb028984a0b55b5c5a5c5309400128082022ef3930812815483c84c4208e898f0, 0x8080de4a12d009980200170bad712802a71f179218a120dc8a469c339a1c614001de421200025e2fd04015820f091c5de142011174db3283c00ef5f900280004bc5e44f0900012f1, 0x130026e098fd05cb428cc428711078528a1fa345a300f001de261f001de2414001de880f001de4009001dc7608003ac1e1f01008000978bf410eb029143ab9a985016ab169e04aa6, 0x18026f2b04c7e5c2e1880d60f707c4222140fc5a311a8d98cd64658c7066280003e6e098fcae5c2e18c4222140fc5a311a8d898d8635891a380319a1806007b2bccc6e712c43c16, 0x15000ef3f14800ef3a14002211113000ef51118001f3704c7e5e03984c665339a4d44663234d806009bcbc0730762bc4cee5808c46009bcac131f970b862037bac050f6579b466b1, 0xd800341b5086801377b2800e2c0000810099bce23e0ba903c3adc01c50461f0a09a721ca80a1074e9dcf27b3e148a9ed4003a805400044dc131f0580e281f0a09838831f18c088a, 0x4a85c9c0c8614218000b9c4693538c5c00339a1c62e000a97c020d9f05c608a0726e7d1307c281b0006c54be9511940380d2989c254b8b8002a5f008586000919401a4e19cd0e3, 0x3a4004400259298836000a97c0204cdc071f8a0703e260a00c00460c0c4002a5f00837400c182294d04cde700f8f8a43e190a0bc4d4a9cd20513e9dcf6781b001de962f001de9819, 0x801ddae7109482e163f095a8753b4000600010a97c1b318c4c0229b80cf804452806c070bb09ce7238bf40400152f8041b31980133701c7cf84d022286cc2528882cd83f095a873, 0x8066047005401a0801cf6e70b86c447e15091285c2eb58020001149f6553f0902c24003504a2a000082c33190916efb1088800753b4003600010266f148fa803e1a0a23cf626, 0x450c46c011900002323e2391e1c87a8034010000806a00d040147b3f088640001040480a653382e1173828000208090aafb29029281a0500004252e174aad67d94848000151c1403, 0x12a5c4a004f99cd0e4178000431450c866391d020760907c529a838f87c32141789a9421a40640032450207c2c1d8000aca228e8003219a281637480e4011e9bd4c16080eb286600, 0xd09420191121d04244802c3c2f188740c0f558203c000104194e10386dce310019cd0e4178000433500684a10112084890058643cab0418c581e000645e253f0791216128005e4e, 0x1a80201a1120848904394842ab0d000041e0506402363c0e006a0080684482122410e0c074160f0e84c2e1a25004a85ca00d2703c0019a8034250f1e0fc0a040f8580a0000866a0, 0xa0984339418a0093ba04f0533d9f02800010c01c00190507802363c0e04a1a038bcc660160040002050643c011b1e07003500400ee70b86dc263300b00e0001028321e008d8f038, 0x1b982a17708bd72369484ca51f3e848432252c8c2c18534a014003bc924d250c0000217708a9a8a60c0ac26443d04c00d3701443000399d2001700008020704cde700f8a47c3e52, 0x8a47c3f520a08c4d50078000e0aa385810098f82c9a8e0b0000e0830238100003804040a06811f6ec73040b20830054fe1713b845eb91b2946a345c0580001038081408302381a04, 0x59351c08000040a04038081a030ab282ef580845de102ca44fe0b2689dc22f5c8d94a351a2e00600020140a0003808020a0b03cc00806811cc150b84dc2b9178100007a3d38120f, 0x1781400ca7595414000201404030382194ab168280cb6138c1b22047076330f1345c29150f82000050201c040304329562d84c1e0a0a5b09c60d97c8803a8e05000180e050000607, 0x18000a088f81400019b82000010481400010780c00010381006020447a3e7d0948a46189381438ab3e0dc9c555c80400070080c0a040447a3e129148c3127470759417050ddc2b9, 0x9018040406008000208130040001028500200008143e01000040f140080006045580c0003023281200018140452]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 480904 260528 autsM_0 autsA_1 autsB_6 specs_6 [] 9 9 511 63 214 33 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 260528 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_1 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 391840) = true := by decide
private def ptags_7 : List Nat := [0x5e4710005a471000564710005e2710, 0x5e871000568710005a671000526710, 0x526810005e481000564810005e2810, 0x5e2910005e881000568810005a6810, 0x526910005e4910005a491000564910, 0x5a9310005ab210005e891000568910, 0x5e4618005a4618005e2618005ab410, 0x5aa618005e861800568618005a6618, 0x526818005e4818005a4818005e2818, 0x5e2918005aa818005e881800568818, 0x568918005a691800526918005e4918, 0x5ab418005a9318005ab218005e8918, 0x5aa52000568520005a6520005e2520, 0x5a6720005e4720005a4720005e2720, 0x564920005e2920005aa72000568720, 0x5a692000526920005e4920005a4920, 0x5ab420005a9320005e892000568920, 0x5e4628005a462800564628005e2628, 0x5e862800568628005a662800526628, 0x5e482800564828005e2828005aa628, 0x5aa828005e882800568828005a6828, 0x5a4730005e2730005a9328005ab228, 0x5aa730005a873000568730005e4730, 0x5ab238005ab430005a9330005ab230, 0x5ab440005a9340005ab438005a9338, 0x8906201005ab448005a9348005ab248, 0xa9062010a1062010990620109106201, 0x9146201089462010b9062010b106201, 0xb9462010b1462010a9462010a146201, 0xac462010a44620109c4620109446201, 0xa9882010a188201091882010b446201, 0xbd482010bcc82010b9882010b188201, 0xac4a2010a44a2010944a2010bd88201, 0xbd8a2010bd4a2010bcca2010b44a201, 0xb44c2010ac4c2010a44c2010944c201, 0x9ca22010bd8c2010bd4c2010bccc201, 0xa4883010bd662010ace22010a4a2201, 0x91ca3010bd883010bd483010bcc8301, 0xbcca3010b9ca3010a9ca3010a1ca301, 0x9c8e3010a44e3010bd8a3010bd4a301, 0x9ca23010bd8e3010bd4e3010bcce301, 0x920c4010bd663010ace23010a4a2301, 0xbd4c4010bccc4010ba0c4010a20c401, 0xbd904010bd504010bcd04010a490401, 0xa24e5010924e50108a4e5010bd66401, 0xa48e5010ba4e5010b24e5010aa4e501, 0x9c925010bd8e5010bd4e5010bcce501, 0xbd925010bd525010bcd25010a492501, 0xbd665010ace25010a4a250109ca2501, 0xba506010b2506010a25060109250601, 0xbd906010bd506010a4906010a450601, 0xa49260109c926010b4526010ac52601, 0x9ca26010bd926010bd526010bcd2601, 0x925070108a507010bd666010a4a2601, 0xba507010b2507010aa507010a250701, 0xbd507010bcd07010a4907010a450701, 0xbd527010bcd27010a4927010bd90701, 0xb4528010bd667010a4a27010bd92701, 0x9ca28010bd928010bcd28010a492801, 0xa4a290109ca29010bd668010a4a2801, 0xc000000040bd669010ace2901, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1cc000001b4000001a40000019c, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5e4000005d4000005bc000005a4, 0x61c00000604000005fc000005ec, 0x79400000784000007740000062c, 0x9a400000994000007bc000007ac, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xacc00000ac400000abc00000ab4, 0xb0400000af400000aec00000adc, 0xdd400000cdc00000cd400000bb4, 0xe0c00000df400000dec00000de4, 0xe5400000e4c00000e3c00000e24, 0xefc00000ef400000e6400000e5c, 0xf2c00000f1c00000f04]
private def c_7_0 : List Nat := [0x4de6f00006270e001a22500001a222100000620090048c0201004026a0100800d11e048d402573f00401388f43de609371f83409004e012106e02400311dadde60079c38d068, 0x670019ace2e97daacd004e19c8c09338013866a2c22cd0044e7f4089802714189800029144a0832854611e24000086430920c800d11188802893b9f4f27b1100006871000006730f, 0xa322400890642ec245479164b2580002836100224c260c50321745479164b60800028b4580002848f000028a4500002858a00182c22b3040009084021c6f87c4229118944e84cd, 0x70289ce6151b844e27002a9903b8c000d03b1d80096ce378a034c88b00096ce04842010e8ab062e828c20800014120800688b30400c125c5225232ab51864a2580002854611e4600, 0x8d81136190bb0a3c53232b4f833568022cce2582421182bb70766e4d89c91140cc8d84130b9318b1e3d93c66af138000291918022cce2582421182bb70766e2ac798656610596807, 0x37a084e4b04840165056add5e00340d4ae7e568010427671bc503b3702c26d856c50ab1e61808acb5610541ee93780096ce04842010e8ab062e828c9bc503b3704c4e0b6c3163b1c, 0x428482e195b24906030314dcede3146c011441155865661478de4b6702421008745583178c89e2c0f56ade36c55404634b50145800472423e36008b2d42a1174c58000203b7a2c00, 0x8d800025523a1186d3089596af24181ccc0f6cc58008257c582f1e2a865846f13ade365362b61d2482300da4e533b08008257c582f1e2a9bc4e4b048415ab78db149046474700001, 0x6c9542884790550800078202cd957800029041801042725b3812108043a2ac18bc64deaf8e308ae046c46906a8378000316428482e1969b01065d8d94cf8d254b18828300174bcd6, 0xb0b4dc27001a1e61000339046f41c8c33142ac79865604ad132150a3c82c2d1d9b8120004a08df230cc50ab1e4181c0ae704800de821392c121056a10120000a412219042bc1e85, 0x1500970270002432dc792dccc2a27208a0e5353b4700f408a8006818a0800090b0b4de76001a0dc74189bc001513850548325a84042d503704223133b44e00009d8960004bc5c610, 0x2505d108d00289463050000d0f542800d0f442001024b1792c00013ca04000913b9c540541b716ee42705422bd283b41e26379a800275a2642a76720a800075a2642a273b3c82883, 0x87c41ec6aa2444342189aaa848209a351e76001a2712d9d35d653080c0a153181cce093483c24d4000489dce2a02a0cc219351d8968442bd9401a143c0267e47a091a4b002191a93, 0x492c4ee71501506610c9d902a5148b9348d082e17a555db05c04e283b58a0f5912c000e053a582000a859b4b2053157000371f838b2003c1de15333696cdb2a234000941a105085, 0x15000ae455b92c000973addb84e5a2f4c250503b44c2a000244ee715015064b6e2ddc84e4105422bd283b58a0f241f84e000489dce2a02a0c969b3784c2cbd60b809c5007bb49600, 0x6e2dc9c8215045c8023b3b5d8261225542a7181b5463808800120b281bd30233b0016edc13c8c54026c2cca02a000256e826e138e32373b90546716395446113375da0b3f12c3ec9, 0x2d235960b2d0004ce17718cc6000489e46020885ce2d8099bc5a295a18854e146b18c863770a800093787cb48f6b1791a00049bc4cc67687cb42147b5902a40e8a8000913c8c2e71, 0x178c14c630002454e713c8c2e714da89408218184da735a0e058b15a8d0b400048444f230b808545a4d9bd047609aa9664822b52248a2f0a80027918a814110b9c45ab43118d8c1f, 0x1000b05d8db8596c632150008f0685d260d003311e030b8357687771501a00210b52876002b47c6e3f068dc00340c47cb71f000260425b216e4e2580012827833426453f1cc0081, 0xa481a000489e46710b84454e72d0b56861318a21f1078334e66aa20a574bb01260aa0a0012d5a6e010688a7401000d07e18adce8213b034a8a80121d1c4d5da2006020000814e0, 0x3c0440009420a10b0f883c19af7350468813149b9f02701261f42a7dbfdfafe01000d02a150028e2a3a06862174423c8e2a0021d1c4618800904e18aa85400345184e00a25142200, 0x3db18722612b804a0016808264b5507da0c60e09548ee1212c002605ba49600048084e2a1891e1ef0669a8530686c22150c8592000688211c0068818c40001810a800018089c0001, 0x12c8c326342215ec1a1c8b4511078510522134aa87c2500025b8b713139da50119c0720004895b8b71313904ed059f83e45648940009050b56802318449010258644a25001f9001f, 0x50344a714c8640ae7310e4a0f60d1684261552080a0070b7d72bb289840009283d9eef82a4c9f3372a9625e5a000065a58001a26255000066c54002150850002942281170e40009, 0x9185c221e22aa8fc4e0594dda0500024140d02a6cde8212844c26318065461e9180c0c4573a8554622702dbcec1200c008b0f2283c00388e432610002504502d3d89c45550940009, 0xc85828883fa18640d00429d00a00448361d6a01c0009018140ca50c8e5022e039308ad58906c0a0004a0806aa3f138a6ed0588d06a203b642a160a3c80e00009dc0c0004a08c619, 0xda3c2cf08c08c1ee9050016e9b1486406c511889c20a3eb1c56cf06958928868058140004bbc20b95e310704f58b80740d00025c2b70eb3c560a082c01ad02db65c40e303801400, 0x7b014a00a000040a0500241227544860f28c0d81400090181536b70518c5a199185c90110812cfc804387c667b0180012055ba6c4e2a1891c0ca50c8a47281172980f0583420141c, 0x88150b1111083820181483400090c1a4503887c40726a8886820aa1f06000018f8e40068900e000013a860000108040009048cfddef00a0400068908380009068340001910340009, 0x5000d035018001203281684af64dadc340a1083404aa87c405a4235444d7130b508526e3b008002114069900d00024a00a06bddb8b77c138a9327ccdcaa5897828000d144de5d0f, 0x1a2562100006521a001a24c18000064813000095f230204c16d8080001202051bca0f687c40d5110680e26aa57c8c274207000ae1a22a6c1a0004808a0f62d0841a1a5543c066a, 0x60159322c361c94e34179b42a0004808146f283d84a5a070ec20aa2b84e4a1893ca0352a108a107230b02168d973030b2ee571e8a464622c0ac365b0f480d0679241c00010125828, 0x60001202051bc100e41855b20f0605006e606000120241828de080709590593d0dc18d90a3c97cea33b01d6510a00018ea772b8c8eb58100180001024146f040384a14792f82a67, 0x3783246041404c06507b035540b6c169eef87d3ec1c253eb4c7a657e2a1a4bf4c118280004941ec5a099624b2e1086255270d4a0260004808146f283d8100c023981a035503c16de, 0x3783246041404c06507b035540b6c1749aa84eb117e3c102c4da320c00012020a028de0c91810501301941ec0d5502db00e12995e4d25f9353c2015a9c2c002f17dac1500024040a, 0x51be4628098341c0401aa816d80934c2a7b12b01acac2511138970e850000901038146f283d84a0c918a0260d018502a7b0b30030d656128889c368741800048084a0e0b300280a, 0x9010000c0491c180006024620c00028182a06000142706000120228095ec0a3783818199181050130680d540b6c04980d30a1749aa84eb117e3c102c52e3205000040906064a0f6, 0x30040a2f975ab050195d54ad0c8201e6340aa594995288046964d0cc1c00643009c0d0003005055680caeaa08010100f6c99cccf2020001802054140657552b646060202cc6d8, 0x5597c7e7b0a00004714c8202600060089ac42f975ab052b80c94ab192752e2009000180204828be5d6a8120aad0195d54105b034b80e91818f60b31b29d8171309022951010d2e0d, 0x52889b60b0003004090517cbad58280caeaa068489cad91818f60b31b29d8171309022951010d2e0b00030040a2f975ab055680caeaa0813588562534424133189832c60a04800d6, 0x6008160791818c61708a2cf8308295c06aa0a840f6d2221052ec61301c000a0102c320831a054a9f172980e1d2bb580e0005008185f2eb560a032bab55404058641e0e31a05945c, 0xf0440e0001030140b0382002153f00e0a056a85cc6815286c0200048280e0b041bc1a050085d4a6300800021c6a3543e5e3ba3032010003005052b83400020623917052b820000a, 0x140c010115c020000810060769aa820010001804055681c00060100c0600028100800028320a06000041405890642e0603814000a]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 480904 391840 autsM_0 autsA_1 autsB_7 specs_7 [] 9 9 511 63 233 46 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 391840 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_1 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 1947296) = true := by decide
private def ptags_8 : List Nat := [0x5e471000564710005e27101c01728b, 0x5e8710005a871000568710005a6710, 0x5e481000564810005e2810005ec710, 0x5ec810005e8810005a881000568810, 0x526910005e491000564910005e2910, 0x5e8910005a891000568910005a6910, 0x5eb410005a9310005eb210005ec910, 0x564618005e2618005a2618005ed410, 0x5ec618005e861800568618005e4618, 0x526818005e481800564818005e2818, 0x5e2918005a2918005ec818005e8818, 0x568918005a6918005e491800564918, 0x5ed118005ec918005e8918005a8918, 0x5ed418005eb418005a9318005eb218, 0x5e452000564520005e2520005a2520, 0x5a2720005ec520005e8520005a6520, 0x5a6720005e472000564720005e2720, 0x568920005e4920005e2920005a2920, 0x5eb220005ed120005ea920005a8920, 0x564628005e2628005a2628005a9320, 0x5e8628005a662800526628005e4628, 0x5e4828005e2828005a2828005ec628, 0x5ea828005e882800568828005a6828, 0x5eb428005eb228005ed128005ec828, 0x564730005e2730005a2730005ed428, 0x5e8730005a673000526730005e4730, 0x5eb430005a9330005eb230005ed130, 0x5a9338005eb238005ed138005ed430, 0x5eb240005ed140005ed438005eb438, 0x5ed148005ed440005eb440005a9340, 0x5ed448005eb448005a9348005eb248, 0xb9062010b1062010910620108906201, 0xa9462010a1462010914620108946201, 0xa446201094462010b9462010b146201, 0x89882010b5462010b4862010ac46201, 0xb1882010a9882010a18820109188201, 0x944a2010b5482010b4882010b988201, 0xbcca2010b48a2010ac4a2010a44a201, 0xa44c20109c4c2010944c2010b54a201, 0xb54c2010bccc2010b48c2010ac4c201, 0xb4883010ace22010a4a220109ca2201, 0xb1ca3010a1ca3010b5483010bcc8301, 0xa44e3010944e3010b48a3010b9ca301, 0xb54e3010bcce3010b48e3010ac4e301, 0x920c4010ace23010a4a230109ca2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb5504010bcd04010b4904010b48c401, 0xba4e5010b24e5010aa4e5010a24e501, 0xa452501094525010b48e5010a48e501, 0xb5525010bcd25010b4925010ac52501, 0x925060108a506010ace25010a4a2501, 0xba506010b2506010aa506010a250601, 0xb4906010ac506010a45060109450601, 0xac526010a452601094526010b550601, 0x9ca26010b5526010bcd26010b492601, 0x925070108a507010ace26010a4a2601, 0xba507010b2507010aa507010a250701, 0xb4907010ac507010a45070109450701, 0x9ca27010b4927010b5507010bcd0701, 0xac52801094528010ace27010a4a2701, 0xa4a280109ca28010b5528010b492801, 0x40a4a290109ca29010ace2801, 0x11400000034000000240000000c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x334000001d4000001cc000001c4, 0x5740000056c0000056400000554, 0x5bc000005a40000059c00000594, 0x68400000674000005e4000005d4, 0x774000006c4000006bc0000069c, 0x8bc000008ac0000089c00000894, 0x91400000904000008f4000008dc, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xabc00000ab400000a5400000a44, 0xb0400000af400000adc00000acc, 0xbb400000b3400000b2c00000b14, 0xcdc00000cd400000bcc00000bc4, 0xcfc00000cf400000cec00000ce4, 0xd4400000d2c00000d1400000d0c, 0xdd400000d8400000d7c00000d64, 0xe2400000e0c00000df400000de4, 0xef400000e6400000e5c00000e3c, 0xf1c00000f1400000f0c00000efc, 0xf6400000f4c00000f3400000f2c, 0xfa400000f9c00000f84]
private def c_8_0 : List Nat := [0x50a88a21b4bbe000f83e9f4004f8e230746c4e871015d6e9b4a82353bb9075e001c00c077724080ee0014442aaae0d2ba00552c56436ae000341c51070006a36374d8007c430fb0c, 0x3802bd0d3ec3a1e6e363e13a1aaf9f1ba51aeb25003e5a96c1ae4672d8940d0057abf0d36275031d8f1f61d0f201b8da545bbb992735e97dc87b3e320f80086a553854af802389a, 0x64a54fb0f2897c80b94b0f038ee06a014edd1181c00804887c1a00af435030e3ec3e20408883624690fc4d6e908a4540e952a1811c961f07100070001c1c1b70a8d42160bc59905f, 0x28b087a008e1b13a1c8e954bc6140b263c512fa6994171f8f500255d965aad40585c005e30b24beca28b74ab1c3627438de5bae4ba591e20046a734199d2170001caa5e30c35030e, 0x3c71186c4e8702ea85f8f5f03f12200748115b6024f7af8582e00120cd6ee41509000177c01d7f1c36274388c2591500d8ae849ac3f002a17e3d6e9a0a8311e8014ebd188c40065, 0x2fa5838911e1f496582eae854008601da0b80b9182e0003ae1a1483e8e98a793dbdc2e000385c9e6986a061d173ec6e1f188cc68486164944be960e034963c5c81c00a85f8ac4800, 0x40aeaa2730c80290170b0712c992b86420cb6fafd9e620c802185f0b9602c07231e122c808870f29978840540003978c30d64a54fa5f4b071222a681198ac40b058005e30b240f0d, 0x4e0887e002f85cb01603d22a02a4887108964c95c3aefa8bd1e63d443c0502d588a800763a3d07a0086522a05f0b960783a25a057551398a8010c2f85cb00715522a019488f0744b, 0x83d1e63d2da0c5228528fc94b1120240aaf0480218842523d9c2d703c49a4573ae8844a0043198e0788808a8f6aae884627513400221023968cc6a1345abc5f109cae831128009d, 0xc80219389dce5030e4a4f2750f8b4422b118a44c14002f85c120900430b0091e12d74733bbd012000c81d220992ce004090000814e4010000e911517c2e580b07108964ca8cae1d, 0x4f84054c36284814008612c8c2b6d1fc2a2a000242cc6640482000860242c079c0f5ea0a1d24438844c87420a2063d0b683148a07ea50c929555c0f0ad9e0a004e276ef9e3c1622d, 0x4308abc5d109d470028c50a2a00430145c0498192577abd00e3a4883d062814859cac2609b8e0af0c802713b9e0651210004301207051ccaf0d40a5992940e16d224b1f2dd6a6b, 0xb8e8c0c90080218090b01c1460648e8ae919c00544970e804010c04828c0c92bce00e3a48871465c7a85818f4079dd0629142942019022bc54bf6333de4670291026da49ae80201, 0x67040fc2754821c27b0a121b4b5358580010272587694080012e991d840000a4ea80d20a001a8d89e34828010c25a49264c04801128b0f01c013a4ea690e8910014010c0382402b8, 0x43128971c85c0138510742c87450782c0086006701c510740e1604829700f7a2844e2054a34101070b9926180a101b4c73594d6abf2485800019c288381d04829700f7a0f5428f, 0x4985d02fd7f3fe001880c1880457186401018240830000083c3a250f2a50a087086028da6394c2e00862413ca00b9412c991c858010c9c4e5441c0e8142c904f2802e504b2647205, 0x4ea3c2e1040bf524fe7fc003101831008ae3038002c2a038810e8a0f01c002a2825104fb1009d122a002112c207da1c4e2a00431f4f913802181c510742c0504829707350a691a10, 0x1a1fc969106885340a00004040550a88368643a28680900431f90d8e49690050681c0a001d105800700118581140014000503c96901101008010c02a85441c0e82414b8398583207, 0xd8246a0a44841224b3f8e00eac568180400860080aa15106c209125a481481038448ef67b8500e008601c8c1100004120202a85441b43085349e34840000186024040550a883686, 0x592c5563621a90100086004052587c39f62703bb4e2ad1aa183408440fc0e0001004086f432b46a07004324b0f874bdbf3098cde65339a4d66c06005027e050000618024301542a2, 0xa8d2e994da753c8e2e520280001014321f259343a820503119800880c01fe0993cf6513b9482a548695812592e96820001f6809414007ebf81200860040c46604961f0e25bec4e07, 0x40825ff0025c18309b08958a6b708800030c041058046548405cf73db61acf63d31990500880218010502082a925ac962361ba914c4c08000030c0102082c023522a1495492c694a, 0x16a2414000102c4c89080021953aa562ab56ab82800080502000028600482c05491a900a080d45c897b9ec22f07782c14008600410416011a900a548406a890e0b9eef6192202898, 0x28021808014e2760a9e81423399d034dc63022e07a0c7abd1d07502802190fa0c3822008600a713ba837d973c9f549020902829ff42acc02875a0c512b708a2c2a8d0ba3841e012, 0x808113840825ff000b2246a2d432a408e00803170118098c2c008600802089c20412ff8002838124324442cc0804602140b000026334b01b2780a001a66c08800020a02b01522c, 0x1f9a844866683d700f00008021c01a195a370f002389a92074000800ac565380ba19223711a24322869334c63260064000279bd416190000404b1590d834891baa4dc045705c010c, 0x40825ff008082a3b1f9048645230e884d4b255a743c16000200a0a9c0646a2e4487122216605020110800218010402a708104bfe00165906602ab8ec7e41219148c3a1e44a746e30, 0x48884c6116882c140086004100205302700540825ff00808580e91558101e0086020053802a0412ff8003c141080c763f2090c8a461d0b245701a098f4189d71380c80a004327005, 0x9c01502097fc0014865481017015581c0a0000820040a54a1808050c9b816635c031e8e83b82c00010400a70050521834894e9b040b86883016000082004059c029800f0c8d5121c, 0x2926036901ca157e3317b1c160000821f8c0548b86a890e24442d66e9e0dad905002180500809f88104bfe000680c0e0b0784c2c0ec0549e05c3544ab406ed763ace007004300202, 0x6bb34f029142edd203339119e900700c0002572c00603001b8caae0580010050101df80a3702c34044e9b17073063a01400044300207051b9f881432446a2159b75b86d3408d4e88, 0x38d5121c48884c614600b81200014300205043f102097fc0006188341e130b039b88062602a56e2e3c1cdb2b81082800010401df80a592c42e36432446e6c11a25bcdd4e02d8032, 0x68100e0631ae0e60c740180003860161f250343848392b1396e06001b8e4ed038000208028080e03050250ca90218d7073063a0060086014040800bf102097fc0006188341e130b, 0x4b004ab81a084160b00036190f068001407870340006053ec14000189c140002820060612ae0d82c6c1e4f6f7048000d1c0380002065481c0c0004014061f12ae00e00018200a02, 0x3408d4e524c31c1c0a093648a154800c000a0280c10060082416dd12ae0d8de11b00d0a72931d946d6736cb47a708280005018200e060102c4ab836275b0d609038000501820020d, 0x3700c000300aa4020003008120c030000c05398140006042e00c0003818d806000280e064e81c0009010681400018050c090000c0a0803818020286095706c4eb7838096002dba6d, 0x140c0300ba0020000808120400800020d]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 946323 1947296 autsM_0 autsA_0 autsB_8 specs_8 [] 9 9 511 63 162 40 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1947296 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_0 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 1546160) = true := by decide
private def ptags_9 : List Nat := [0x5e47100056471000524710005e2710, 0x5e6710005a67100056671000526710, 0x5e481000524810005e2810005ec710, 0x5e8810005e6810005a681000526810, 0x56491000524910005e2910005ec810, 0x5e69100056691000526910005e4910, 0x569310005e92100056921000568910, 0x5e2618005a2618005ed310005e9310, 0x5e661800526618005e461800524618, 0x566818005e4818005e2818005a2818, 0x5e2918005a2918005e8818005e6818, 0x5e6918005a691800526918005e4918, 0x5e921800569218005ed118005e8918, 0x5a2520005ed318005e931800569318, 0x5e45200056452000524520005e2520, 0x5a2720005685200056652000526520, 0x568720005e472000564720005e2720, 0x5e492000564920005e2920005a2920, 0x5ed12000568920005e6920005a6920, 0x5e2628005a2628005e922000569220, 0x526628005e46280056462800524628, 0x5a282800568628005e662800566628, 0x5e682800566828005e4828005e2828, 0x569328005e922800569228005ed128, 0x564730005e2730005a2730005e9328, 0x568730005e673000566730005e4730, 0x5e9330005e923000569230005ed130, 0x5e9338005e9238005ed138005ed330, 0x5e924000569240005ed140005ed338, 0x5e9248005ed148005ed340005e9340, 0x8906201005ed348005e934800569348, 0xb1062010a1062010990620109106201, 0xa14620109946201089462010b906201, 0x9c46201094462010b9462010b146201, 0xb5062010b4862010ac462010a446201, 0xa188201099882010918820108988201, 0xbd482010b5082010b9882010b188201, 0xac4a2010a44a20109c4a2010944a201, 0xbd4a2010b54a2010b50a2010b48a201, 0xac4c2010a44c20109c4c2010944c201, 0x9ca22010bd4c2010b50c2010b48c201, 0x99ca301091ca3010b5083010b488301, 0xbd4a3010b9ca3010b1ca3010a1ca301, 0xb50e3010b48e3010a44e30109c4e301, 0x9a0c4010920c40109ca23010bd4e301, 0xb4904010bd4c4010ba0c4010b20c401, 0xb24e5010a24e50109a4e5010b510401, 0xa452501094525010b48e5010ba4e501, 0x8a5060109ca25010bd525010b512501, 0xaa506010a25060109a5060109250601, 0xa450601094506010ba506010b250601, 0x9c52601094526010bd506010b510601, 0xbd526010b5126010b4926010a452601, 0x9a507010925070108a5070109ca2601, 0xba507010b2507010aa507010a250701, 0xb49070109c907010a45070109450701, 0x945280109ca27010bd507010b510701, 0xb4928010ac528010a45280109c52801, 0xc0000000409ca290109ca2801, 0x54000000440000003c00000024, 0x840000006c000000640000005c, 0xb4000000a40000009c00000094, 0x12400000114000000c4000000bc, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x774000005e4000005dc000005d4, 0x7ac000007a40000079400000784, 0x8a40000089c00000894000007bc, 0x8dc000008c4000008bc000008ac, 0x90c00000904000008f4000008ec, 0xabc00000ab40000099400000914, 0xbb400000aec00000adc00000ac4, 0xcdc00000cd400000bcc00000bc4, 0xd0c00000cfc00000cf400000ce4, 0xe0c00000df400000de400000dd4, 0xe6400000e5c00000e3c00000e24, 0xf3400000f1c00000f0c00000ef4, 0xf9c00000f8400000f6400000f4c, 0xfa4]
private def c_9_0 : List Nat := [0x74b80ed4a001b8e2e394800ac65371c5c656004613b295e002308d1cc76325d2cc71951a2b1b8e2e3569bccaae4e8d808815d00154bca5354ce561795800a85d0bc5e003294d7d4a, 0x6c3a534993a179b2c23c9e4005d2b1419459a54c1743949011480f0f3a5325a2b001d67c5d000bb188f23472ba6247e43229249a4ebc2b2d9254a022901e1e74a64b456004a57c5a, 0xba6c006f21bf486007ec2e54417e800e4ba2093200b55c3fce8fe70bf04c1f4320012fd003f1fafc00328ad2f982ea5c7949105ad0095bfe5afe7e3f69400981bc08a40403c3a1e, 0x8a4c7019000e482bd3e000e875749d400ca37959364f21cc174385aa44ec1174a48e8416f10c004f3910d6a921c029d67c218019456a510d240a02290100f0e879b09a4c979849b, 0x1521808104ea1d3e210800087188ca363a198e4699472379f0dc9270810209d43a7d122125800871846c79946f2b3123f21914924d275e1d5b2cc6f1a8f86e6a2dd40927092c3279, 0x803fdfcfc128810aaa430244a0032b5454671500254ba37c653b1a022b95a861b0a801379b064006f2b32887188ca363a1939472344b57041b2e138ab45c366c2181e04520400118, 0x50090aaa817000ac10328a8c7186aa74ce6c0227d0c1a1227140a82a840012a9c2e8322e99c6dad35153f200fe7f8a8012a8eaea571c151a600255ab25fe457f4b1f82e0016254ba, 0x42e5530009f124010000414dc008003a6334c02552b9c2e832ff7f3f25935998956ac92287401298c0b8d69f0da1844af1bac8641d0006c3aa40d80230d54e99cd89f0d8690c9c, 0x5a8bc00be4d1784a000d8297529763b5dcf0791c9c0db3a031c2a43803c3cd80c8e092aa4d2d05e1f2a33432005aa003e19002ea52e395ce200700cbfdfcfc964d6667270384e80a, 0x43b51400c0a35c5e0094b8ce025391d5bc2500381c27412800ac100eb2a52ba051f1241b0ca245e723b045d20c4389c66ac1293c70910500036895d38018a4438784e33560949e38, 0x5e941986b3635420005eb70b20a0015821290eb2802ba8e82a32253e248369f179ca38e08d031129d4388402002b0403a01052e994253e248369f8f3123e8990c8a492693af0426a, 0x8248365d12ba41e5c4190e5f2e99bb2692d76caddcf27810c013098b32649e4488c8600982e8ea9212b75d276701016ab95c1889acc65adcd42f001681899520784a0000b701475, 0x9806d12037483148870c09c66d8450200cb101802607607a902a0c74390ee03000057adc0517660ba1c841242f0d895d20f2e291062921a246ab14500c020000829b875982f57439, 0x6a784a0062b5cca02712b96042202942000982e85ac5720888c920500260ba0080c0c0a0180014293b2c84e2d74390ee0a0000e60ba7489d6430633944846490280086408e40c00, 0x68bc0087850400003982e9f8fe7f805d20a43c2820c4848960e0a0040207011280164871b224348a140dd74013b9196c9412040f02535b55665023a7190da2b9a152100034d8e69, 0x586914941410a005031a71c43f530e080aa140007e44548fc00d5661ac840016889a46936b546a00982e9f8fe7f80589416b0968507a1c268945a351e90101a0b512eaa49e948e6, 0x982e8020a140bc70921c919ace5209e8604a73221687373b39c417332715055050007035590e000301231870003b9edca2f0002807305d3f1fcff008bcee465b0d564871b0dc4889, 0x50025f3098ccd752e01bb2653496bb656ee793c00600982e9f8fe7f80c14060d85d6c2880140c6ab018013e6b363545000982e80239232adac410b802600a0da246836590280003, 0x5b131002f75500f47b1812948383101d92d3541601cc12a2d00e0001aa9b6581c0005a48528bc0003009dc8c2c092d8b27255b6cdc1700140c6ab09001f70b9c8281400230b02481, 0x392adb6c90493c3e8503800a0ab04020002a0e8200007100480e005d00c0e081c9656c07002e80601032ac826e5b1c832db021ed480f0436010005d05c073a9dcf27b3e9f8044c32, 0x3b80e3b1c03c6634280d8186ab2438d86e1a1c25080a55313412000180574077e3f9fe2580414ee46834202008392d8243503801b6c93102000ba018040f2b961dc8c2c408216c59, 0x4f8d042ab4eca4080f0000414035d47638078cc6812fc7f3fe05048342020463b819243507000020a5d118ee038ec700f198d0256c922c9c836db449b956341b2c81200008297446, 0x118613c100000c130500829751d8e01e331a7e3f9ff02820380001052e8071d8e01e331a7e3f9fe7723026050483420200e0d8a16c593903db6090000c020a5d47638078cc683689, 0x5583800090180414ba8ec700f198d0d05a897533cf43068a20d41c5005c0001052e8980901c7638078cc696410030dc602f7504800010500d751d8e01e331a43ac8121b0aa253eea, 0x681e1a26c4906c201544a74420100038120300829751d8e01e331a078a036061aac8602468018000300829751d8e01e331a5b248b2726d83d0e15063a01e000700414ba1c8488217, 0x80001e0776040000101a081e00034481c000344414000300407100300012070343c0c000301e1c090000d740700004070d03000030c018000203052ea3a078e466340907018f6ea, 0x1a043697092acdd1e4f8a23eb639061b6190f2593c540c8008a2b4006400060181c120f00c7a3f2091c4e491492c5a50bc2885c3000018062e950b800025f30b0c24000801c1eed, 0x3f0916c261489dd21100004060603825021b4b849561931c4624b68a4542e5e560ccfe3a04044a28e59830100007a31441f088000c090181e22110f0214845062e010000481c1e01, 0x4060907840103408a10361d49479de228fbc53ad579869e8984a281ea3b2ab0c10000782024110ea48442e5e8b05acf0880102921007400010183c10341906d187f0f2587a8f, 0x4947a3e260888434984a280a43e2aa9d68653216dc4110000c381a52068000101b0d2c1c4c280a421000401e0901804361d8f47ddef179bd0109d6a86930945015586fa1dbe5ee11, 0x782432114b84840635587400010481c0c030786623128a4542e1c08a5c10a43e878748b4807ca2a1040001e030887524280e000060f08c7832288fad84c190003c02030406c3a81, 0xa80022bd0a00008070490422000481e280c0001c08460400002030303c2297090662208022f5562c0200006010ead838114b879301206011ae140ab08080000978c0c30f0000601, 0x503014000702018140ac542e192d2cc34530e030001b0928c38000300c361b00060a41a0004806014c06000060d0480001088100e0601a5c24bd23444309f03000083c0c80022dc, 0x407c3e000f005801f000603c1e0004556110001d4c07000109c040001d4a1d000100e4c0380006125004800097a02400097987000017885c001000bbc200007c7c1c0001c781800, 0xc1541e00050481c0003824180000b0c1200050100e000603820170e024241a7d0100800023d5ecf802000080707865eef9020003686078001e32038003a040c81c28110f8100031, 0x6820000602814000601008001e5d81c0012020241e07070058c080a054b801000057e01000182c0e0001826070001c06030000c029501800180a0703000034f038000c0703c1800, 0x30060a008040012020241ed5350040ec70101410066f8040006058180006]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 480904 1546160 autsM_0 autsA_1 autsB_9 specs_9 [] 9 9 511 63 201 35 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1546160 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_1 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 1308832) = true := by decide
private def ptags_10 : List Nat := [0x5e471000564710005e27101c02b28b, 0x5e4810005e2810005e671000526710, 0x5e491000564910005e2910005e6810, 0x5ed210005ab210005e691000526910, 0x564618005e2618005ed310005a9310, 0x5a661800526618005e4618005a4618, 0x5e2818005aa618005a8618005e6618, 0x5ec818005aa818005a481800564818, 0x5e4918005a491800564918005e2918, 0x5aa918005a8918005e6918005a6918, 0x5a9318005ed218005ab218005ec918, 0x5a452000564520005e2520005ed318, 0x5e2720005aa520005a8520005a6520, 0x5e672000526720005e472000564720, 0x5e2920005ec720005aa720005a8720, 0x5a8920005e6920005e4920005a4920, 0x5ed320005a9320005ed220005aa920, 0x526628005a462800564628005e2628, 0x5e2828005ec628005aa628005e6628, 0x5e6828005a6828005e482800564828, 0x5ed228005ab228005aa828005a8828, 0x564730005e2730005ed328005a9328, 0x5a8730005e6730005a6730005e4730, 0x5ed238005ed330005ed230005aa730, 0x5ab248005ed340005ed240005ed338, 0x8906201005ed348005a9348005ed248, 0xb1062010a9062010990620109106201, 0x994620109146201089462010b906201, 0xb446201094462010b9462010b146201, 0xb188201099882010918820108988201, 0x9c8a2010b44a2010944a2010b988201, 0x9c4c2010944c2010bd4a2010bd0a201, 0xa4a220109ca22010bd4c2010b44c201, 0xa48830109c883010bd682010ace2201, 0x91ca3010bd483010bd083010acc8301, 0xbd0a30109c8a3010b9ca301099ca301, 0xacce3010a48e30109c8e3010bd4a301, 0xbd683010ace23010a4a230109ca2301, 0x9c904010bd4c4010ba0c40109a0c401, 0xbd684010bd504010ad104010acd0401, 0xba4e5010b24e50109a4e5010924e501, 0xb4525010bd0e5010a48e50109c8e501, 0x9ca25010bd525010bd125010acd2501, 0x92506010bd685010ace25010a4a2501, 0xba506010b2506010aa5060109a50601, 0xacd26010a49260109c9260109c90601, 0x92507010bd6860109ca26010bd52601, 0x9c907010ba507010b25070109a50701, 0x9c927010b452701094527010bd10701, 0xbd687010ace270109ca27010acd2701, 0x9ca290109ca28010a4928010b452801, 0x40bd689010ace29010a4a2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x11400000094000000840000006c, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x674000005e4000005d4000005bc, 0x89c00000894000007740000067c, 0x9cc000009b4000009a400000994, 0xa1c000009fc000009f4000009e4, 0xab400000a5400000a4400000a2c, 0xaec00000adc00000ac400000abc, 0xbd400000bcc00000bc400000bb4, 0xc2c00000c1c00000c0400000bec, 0xce400000cdc00000cd400000cc4, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xe6c00000e6400000e5c00000e3c, 0xefc00000ef400000e7c]
private def c_10_0 : List Nat := [0x6947800dc8d4763a003a4752a961647400dc8d1d054dd4bc74002b150b130dd00341ba6834001bd188dc70007b8d46c011a41a10231a0003e32858d000200f08a1a32002a1595918, 0x91c160a003448637221713135230046a384540978beba910023f1d3446da6d46b419b1078442a13210046d5b1b002b958ad2aab40053902b95c002a14caaaf900023b1e8f800d0d1, 0x2f045021100195bc6e8c1ed502136830248309000d02e6f37dc0345f994ac56001a134b4329595800170f150542b2b0ac00013b404008ec90392192801b8fd0e490011c82c14004c, 0x22b79bee8373a5a05770afdc40c719b4781900115a71e3f85974492d8651a1600045d4954b0b0327440464fe002b2b024457534c220c368923c954b0b03274404642400751fd0684, 0x497e5656115d4d308c782c6d0c8412a963a0b02c000cba8ea49171b420812f17d741900065d47575b7cdce068b49d8d56bb65b4db24afc686d081ed024b24800183e121b49200, 0x1682d308a67ae43678599002200344701e4c7e3edfafe1720c227904b2cc44e378a9ba234bb263cff7d351f0d66c044011c228442200342b024bf0b379bf18701ecae1107c650a0f, 0x8440612116fb81c2e272395ccae3d39c22003440a150382044006807c7098fc7ebfa0cfb8d48822748f3fe0ed47d359f0d807800d01107c7098fd8d0b8f2080632cc609281c10a2c, 0x41214940559af49e1900269683e24800d0ad8f34da8d66cb681e55578cc62160e2314c8e6d8d07aa01caf8c6524e864001c260491c040b000384c3904800688d1c4e8fe833fe0f00, 0x3603caaaf198c55a748f34da8d608b65b419419bdb649210f4249b049293ab329064006808c68e2ad3a479a6d46b365b40f2aabcd8310c92534b46d8d078650621d1ca73e8999c0b, 0x2b000d11a3a478e2ad698441e550cbb9f0ef7cbc1e2f37a3d5ec4b2820dee160c800231a3a0711c71568489e06423182c5000070248e048197a0e06aa89e0034269683c258023471, 0x5a31eea58ab3d56618a006191286c3a23108780400688d1c4d83307844e81c472b63cd36a359ecf52b36468da5036c86015f18ca49d00800d11a3a478e2ad69845dcf477bcde0f1, 0x609944ce059f90486429280ab360a9ca20100468e2ad089b0e80f0e0491c01032894a0e02181086f2783464cf320897c9128948669e00800d00f08c68e81c471c55a123e2142c0c, 0x348581608428240cc00880234710094cd830569d23cd36a358220f5a12e190d6cb69b6690602cfc19001a23471569d23cd36a358220f0c804929a5a12ccb0c86b6468da4736cd28f, 0x51af562612d239662021800d00f391e4482d1e0f90ece1f844011a079c4d8011814e401155aa432723c8904c4443804000c0720c32008d1c40253360c15a113a03c321c092392222, 0x8488c003d20220dc00519857ac53197566630014c947819968562a6ea2516442f001186f02168000f0606506ce258257a0647090427324800020f57aacca110606506ce5492caa09, 0x3410c031a0792568a45cb3cbc233328cc061630d04e230009c562a6ea51165d1d1e04e00490b05a9345260721b3c09c00688dc699c631189d2d1e69b51ac6e3c06d301c83362110a, 0xaa353878188c400041b1a45600158b440be3018524200020d0a0b11800d11b00c681e23391e4222b16ad148951c8d23c128b429a70684c202200920e52a963a0b072008b8707200, 0x1ca562c2105800d01111990031a078c4783e21a38482d34a1c180b221f904863c06c94a32eb21280502800d03461980c2c621800d0b4520d04072048198c04300d856a35f1d9ba1e, 0x6ea61228b4a09d465e19aecf01a00800c03a139e1761a1380134203c968182c4524030606009d26625daccb8240028d7c32311e030475a86000924698240a306002340f47290482d, 0x48189ebd6331c320d2c9819e76320d46ca35f280c4325a9e0be1100059ee0b000041edc753b426574701400016e379fb0b2581c24010003e34010899046054d1e4120b10018482a, 0x679e0d80d2f86d701100016340f51af8a41f579b064190003d1c7202c68c82251af8b41f181b02c0034014031b8f34c1e134715df0f97d3edf8ee77bc1e2f37a3d5ec728d02d0684, 0x6e8b12c0f001a00b1b0083e3cd3099c91c57773e1def97d3c1f6f17e3cde8f57b04506047b804001100816371e6983c268e2b9ca34066331c085930210ec351b22d409f0b064ca3d, 0x241e16e400880002688d8b542bc07a3a442e272681e008f804d02d8d815a6d46b4680cc4630384a576c0d1684c048901e00341c8da2e028000b1a009d01e954b8a8020002c680274, 0x6312cb6383b844008a4d15d8c5b1b9dc220016c6c0b234716858908d03c0c04300acd28a088257a181283c011f008b05a8a91a38c0908db4e34984d15cb2c71aa7c3ebe12ad9445f, 0x66c2e191b90c361cd38784e209a888fe246a89835080f0023a392302c2c140a000b41ede7ec2c0a0a0101d7e070047c022c16c6da60591a381e83022f126080883c00013404468c2, 0x5027c504d55abc1cb62f920f0b72005800687c3ba36958f3bdf2d3783c5e4f37a3d5ec927b8190618000463a1609858009a5a12c52430b0023eea69c6c22008fc74d0015f82842cc, 0x48317a6706b3c508b4a0d418003447468e076b7e42120c0ac2400344740e0f0b268963485be5f01600044d0010383c2c57703b5bf1a91814305a020acb28334ac00c8d0631c6a8b, 0x269d82a463c2cd64410b00002bc0900002a1060002c0782a3a4a07000580e12060600e0008c74da790986000010b01c040c5e248100641830011d0b00a421c2d01c240441a10d206, 0x3c31806151b1d80600340d0340003b74552582a38e40290c6e341602181068403024328d4a2f4aa350703546766785482780b0023a4f0c8020b25038a9228e3900a340c090bc3c08, 0xd87016833b01812506331d38992a964b06246aed72be0b905309d0e82c011d0582c00687b07000117a86c00681e058011d86854012582a38e4028d01c54dd0b22cd6890d11070c7, 0x190503a47502c96641048024b05471c8051a019b0e3218d810c0834201812195e8c81c0d5033c82be311442c09000059416004960a8e3900a3403361c6431b0d0ec84440ac302c56, 0x183c140d0000c12bf2582816260500002cc058023a1109a3a3845048020b2539238051a019c4d8092d0c0d20404048060092c151c7201468066c3882c120c0914c6008312bd2276, 0x100002c1510000321f10064011d77880001f0bb7c3e000b0783e00343803c000b05ddc1900059da17000481a140b00022570a000060d4d12c1e1a86054240001bb6161a258241e00, 0xf8800a1f000482620000463a130980032200e06400191086c32000c85c2cf40c80032211106400117988800179088400190f88432008ebc442000c8804219001a1e021000802f0c, 0x641a0d00034241f1b010b276068002c19108d42c000b884ec21000641a122c85c00170b31c2c000b8343e060b80042174185c00190687c0821000642c170f835eec6418183200, 0x2d81000016100400110201000015e01810c463038aeb40200006070c2681214011682b1a90c30e26c2b0c036690e011ee020005c2c1600005601600058400d458340016018353e12, 0xd1c82a138612c02000181c026c8d041bd0b0292c26010000c04422221c080a0d079da016f92c0a13008000602211110e0c03840e254020257e8e2589816040000c340400b18ee4b, 0x1206858021d0080006070103e352336108886943804142b]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 480904 1308832 autsM_0 autsA_1 autsB_10 specs_10 [] 9 9 511 63 194 51 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1308832 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_1 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 1436448) = true := by decide
private def ptags_11 : List Nat := [0x1802738b1001b38b0c01b28b0c01728b, 0x566710005e4710005a4710005e2710, 0x5e2810005aa710005e8710005a8710, 0x56681000526810005e4810005a4810, 0x5e2910005aa810005e8810005a8810, 0x5a891000526910005e4910005a4910, 0x5ab41000569310005ed210005aa910, 0x568618005e4618005a4618005e2618, 0x5e2818005aa618005e8618005a8618, 0x5aa8180056881800526818005e4818, 0x568918005e4918005a4918005e2918, 0x5ed218005aa918005e8918005a8918, 0x5e2520005ed418005ab41800569318, 0x5a852000568520005e4520005a4520, 0x526720005e2720005aa520005e8520, 0x5e2920005aa7200056872000566720, 0x56892000526920005e4920005a4920, 0x569320005aa920005e8920005a8920, 0x5a4628005e2628005ed420005ab420, 0x5686280056662800526628005e4628, 0x5a4828005e2828005aa628005a8628, 0x5e8828005a882800568828005e4828, 0x5ab42800569328005ed228005aa828, 0x526730005e4730005a4730005e2730, 0x5e8730005a87300056873000566730, 0x5ab43000569330005ed230005aa730, 0x5ed438005ab43800569338005ed430, 0x5ed248005ed440005ab44000569340, 0xa10620108906201005ed44800569348, 0xa146201089462010b9062010b106201, 0xb4462010a4462010b9462010b146201, 0xb9882010b1882010a1882010bd46201, 0xb44a2010ac4a2010a44a2010bd48201, 0xac4c2010a44c2010bd4a2010bcca201, 0xa4a220109ca22010bd4c2010b44c201, 0xac883010a4883010b4e22010aca2201, 0xa1ca301091ca3010bd483010bcc8301, 0xac8a3010a48a3010b9ca3010b1ca301, 0xa48e30109c8e3010b44e3010bd4a301, 0xa4a230109ca23010b4ce3010ac8e301, 0xa20c4010920c4010b4e23010aca2301, 0xa48c4010ba0c4010b20c4010aa0c401, 0xa4904010bd4c4010b4cc4010ac8c401, 0x924e5010bcd04010b4d04010ac90401, 0xa48e5010ba4e5010b24e5010a24e501, 0xb4525010bd4e5010bcce5010ac8e501, 0xaca25010a4a250109ca25010bd52501, 0xb2506010a250601092506010b4e2501, 0xb4d06010ac906010a4906010ba50601, 0xa4926010b4526010bd506010bcd0601, 0xaca26010a4a260109ca26010bd52601, 0xaa507010a250701092507010b4e2601, 0xac907010a4907010ba507010b250701, 0xbd527010a4927010bd507010bcd0701, 0xa4928010aca27010a4a270109ca2701, 0xa4a280109ca28010b4d28010ac92801, 0xaca29010a4a290109ca29010aca2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0xbc000000b4000000a40000009c, 0x13c0000012400000114000000c4, 0x33400000174000001640000014c, 0x5740000056c0000056400000554, 0x5bc000005a40000059c00000594, 0x774000005fc000005ec000005d4, 0x7bc000007ac0000079400000784, 0xab4000009940000089c00000894, 0xce400000cd400000bb400000abc, 0xef400000dd400000d0c00000cfc, 0xefc]
private def c_11_0 : List Nat := [0x45801168c4686d160002c35960002c2418007b3f2110f02830283b0280100760e8500014893f566d22983000148781418d2028001912060022efc7b0a428403b05000ca65b30ceca, 0x1a1e8609a1da8166712026800e271b90e27100014e68c3b8ec682b500016696158ac008b4d0193e9a00365b4db3527c0005729cce60002b2918893e0791a004fa814231460000a8b, 0xd0000afe5e00194e844aec00055d211124c4480174bb5e16d740002c31c40039b9db60039c2db40039b99b20039c29980045a31948d0d269428d001d9001f508000a8b398691877, 0x1121c3e006519980890d1b0c8b243870228141afd483e2c911a064000150683000150e870022c1a0d001cc76e40022ce61614900ecc70031d704c5c00116150a800e6ff71801161a, 0x44ae8347a2d2c80c4d60b4d386f2c30104b10e1f5102c32b61a00002a21100002a090400458180c00398ec80d259954c80065c39b2db74329122469305c81f2f999800d3234d3811, 0x1ce08d80022ce6640a0581cd069190003b2ea9da00002c05700039c010e006cb6d94cb743a9130e5d3b03415772e1dec70f9e8ec5a1b390c8bd593c1a0094121c9c636693800ca, 0x42210008b7281c761472800e6d02c001beba59b49c25a120682ab23b0186ca3268e5041c049f514d34a09cded4601942a002c0e558390001574842d384008b8338000df70384dadf, 0x4581d7000458390e0060a9c2a64001cc80150013974bc43ae205033231db0df82b802ae42c39428248386946e142130fe0a4117070b94cab0e82737ab58047090001412698280005, 0x2a969bece1caf44806412c92a1c0c1f5068a6e0bdd44f37b75886d0c0005e2364ba800731a380001a43b7d9cb86c2cdc2870034966536c000e2290a9d834876fb39709629b858e00, 0x74224cc5f5d0699ace269d81a1f5313c321c5ca08b85b5e95400ca448690283440e89ebd2780030c7438e42876658921c390039166e05d1549aa31c800e26463a1d00e459b8174e1, 0x5dae9781a71848e2181b200ec66268a59ab30f97d9c0d530d49ebd0c87172822d83000e40aacdc0365d0d800716cb6c30392a8a42a760d2ecb09625b8430001c861b2db69390baca, 0x5d8e5d2eb7693cb0c7438e400d8148552c4d2780096535393400d96daec30715d38508353f9317c1f59a585239001cd163b2eb41000e0f8000a770c801940c65a35990e6cb69b6e2, 0x403014c726bb20445f0e02502864a8e8c800029ecbe00029f0b40025a581c55001cc683b4b12c004d0737c1c00398381c004592c68a7400381c005e065c614090e4a60038b65b61a, 0x460c0b49a0d2857c0d468641cc8390b9a25f0e02502864a16c6e855203cb600460c0b49a0d2857c0d468641c80348894c642f818389540a18742200230605a4d06942be06a34320e, 0x1029444003981c0e004581c765d4001c00555980518141c85c0200458582e00598ac607114888b45b0d2857cc806894e42e57b45bc5f218182e1c542c10a81430040200398040200, 0x4e9f888656489400a311301a24c361e5383210a41327e1b8880022531d5d4904c8dcfc741088800223c894642f47ae492565688800904c8dc8e7e649404a002e0e172993f1d08e27, 0x1e0422d3f2c47c250028de0223c094527f1c8c44e914dab5a83d11000f0904ca748e491d324fc79310b56239001e09879750845a904e9f9623e14800f0c068930d879588c84290, 0x1780098ea3c90c00904c8dc7600378885ac0689b0763d4e3c43cf37a888003210a48fc261e8009248572444c26001d4f2351d80082a63a8a9d4924ca744a023f1d0422d001cc0402, 0x3f1d0f2210100098c228884f02d000b08235590b000ac24aad5a92141e470593c2e4402c5f8b000d116a8de0ac179e0527f1c9248aab5f88052001d90cfe49228e156bf3c9405eb9, 0x3c905a26f6989452743c0e044005aa64d4314f0a4003a292ac4a0015079a2b237b08a2213c0880022699b0522c3a9fc5ab2153a804904eab07c02000a9d4924ca74042501000045c, 0x110004a2c192485800248e8e899190b000743c0e04a0049888d8d35a1bc4a750f0f4e82c1b9216aae329b58622002ad2423160004a791e9d092ab4908c4a001c144fc250024c4475, 0x3600400330f084fcc2131bc3c00188c944220013824d96dba5d6ed773bdc85d2c3943e142689034170500804000124de02201000447f20b00ded3362c84a2c148e8b2926a0c4d49e, 0x4fc59f607050683c1488c51704f0f80400058987c00057bbe03c0039be4340039be8140039c540e0002c40040000974b0070fa0014ce0d009185a2f8c0542249078fec0161bd64d3, 0x128008c4a3a8cd2e512bafc44007a930bcb2108000a8e028000b180c8011616210502c0009039c018002f032e309048000e091c4303609000180107000a601008001c01008000202, 0x4ba3c942911b1914a91404090ae1080120981b8a40005132a08c4a5f9d466972e2dd0c6504319aa6d13000a2634bac45c260001564d111094d0523f2183622003191459082ddaa08, 0x3f290dc0f2bb59aab1350100022199e5807f02b81b03a5ba187e080db553cb6130c4089802000fec0251f95874370cc5cd6631e4c4575889800733b1e868220001442222f098f233, 0x2c84c000d1704c9421102fc26001019d20aa24080006e6b2b47c5758884000d56044ae6e3f2c5acc63104c00c64504c1000702cc2a71380ac2e05109fd804a478b80833481e44a20, 0x6a8c1013590192625170815811371f9ac0b312196203018001a4a102fcdcd65682cd686588dc40000324c1aa3702711e0935918f0d45b9b806bf128001a134791842bf67989acb7, 0x5f82ccad64e89c160003319142705a741600031a0c6c64533c4e0b4e84c001168818266831b1914cf1382d3a1100290fc1c04a290cb132959ac130003410ac34044fc110038044c0, 0x180002e0722cc2a715005856198cb65b6e975bb9def27a12c481d3805c080803344020011380060b479181a08340957eb210820002e0582c001105ac9a20d04084d0bf058000c13, 0x308100093261e5642332a740c00498989879590cd38743c1acc6466a2dd7e560200018120706096e459854e2a00cc64481d0b1c056170080c100b68a3d384631824d6bf3c3596e56, 0x6c87526246dba5d6ee77bc9e8f5018100a7f60128a88f3c8cc020002a4c2a713805c0c4c63228f21019b15aa8f4e1807846252fd5c6e028000a040da280c7f60129580f373558ad6, 0x20157004000053e050001030b302000040e0a81000030144404000080804000187806000184834030000c240a01800020c7d80c000c090601c4b00b916615388654017159c02d19, 0x40080c24020280400737339dd014200d0f4240eb040a000087c020001004071400800020c038040001094580200]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 946323 1436448 autsM_0 autsA_0 autsB_11 specs_11 [] 9 9 511 63 215 39 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1436448 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_0 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 1568672) = true := by decide
private def ptags_12 : List Nat := [0x5e6710005e4710005a471000564710, 0x564810005a2810005aa710005e8710, 0x56491000568810005e4810005a4810, 0x5ab210005e691000566910005e4910, 0x5ab410005e931000569310005ed210, 0x5a461800564618005e2618005a2618, 0x5a2818005e661800526618005e4618, 0x5e2918005a291800526818005e2818, 0x5ed118005e6918005e4918005a4918, 0x5e931800569318005ed218005ab218, 0x564520005e2520005a2520005ab418, 0x5e652000566520005e4520005a4520, 0x5e2720005a2720005e8520005a8520, 0x5a4920005e2920005a292000564720, 0x5aa920005e8920005e6920005e4920, 0x5a2628005ab420005ab220005ed120, 0x5e4628005a462800564628005e2628, 0x5a2828005a86280056862800566628, 0x5e4828005a482800564828005e2828, 0x5ed228005ab228005ed128005a8828, 0x5ed428005ab428005e932800569328, 0x5ed130005a4730005e2730005a2730, 0x5e933000569330005ed230005ab230, 0x5ed14000569338005ed138005ed430, 0x5e934000569340005ed240005ab240, 0x5ab248005ed148005ed440005ab440, 0x8906201005ed448005e9348005ed248, 0x89462010b9062010b10620109106201, 0xac462010b9462010b14620109146201, 0xa18820109188201089882010b4c6201, 0x944a2010bd482010b9882010b188201, 0xbd4a2010b4ca2010ac4a2010a44a201, 0xac4c2010a44c20109c4c2010944c201, 0xa4a220109ca22010bd4c2010b4cc201, 0x91ca3010bd483010a48830109c88301, 0xbd4a3010b4ca3010b9ca3010b1ca301, 0xa4a230109ca23010a48e3010ac4e301, 0xba0c4010b20c4010a20c4010920c401, 0xb24e5010924e5010a49040109c90401, 0xa45250109c525010bd4e5010ba4e501, 0xa4a250109ca25010bd525010ac52501, 0xba506010b2506010925060108a50601, 0xa45260109c526010bd506010b4d0601, 0x9ca26010bd526010b4d26010ac52601, 0xba507010b250701092507010a4a2601, 0xa4a270109ca27010bd507010b4d0701, 0x9ca29010a4a280109ca28010bd52801, 0x240000000c000000040a4a2901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xc4000000bc000000a400000094, 0x14c0000013c0000012400000114, 0x554000003340000017400000164, 0x594000005740000056c00000564, 0x5dc000005bc000005ac0000059c, 0x7940000078400000774000005e4, 0x894000007bc000007ac000007a4, 0x8c4000008b4000008a40000089c, 0x9140000090c000008ec000008dc, 0xac400000abc00000ab400000994, 0xcd400000bb400000aec00000adc, 0xd2c00000d1400000cfc00000cec, 0xd8400000d7c00000d6400000d44, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xf0c00000efc00000ef400000e64, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f84]
private def c_12_0 : List Nat := [0x5986000284623806660024d2828140010e880984c0060311997662000d06e9d2f80122015bae0be010021d1012148004a294a0940098540dcba002d175625a002fd80be002f8d86c, 0x392d08a980317088b0030013a7246a95bc700ea608a5c559a846a0479453c7e0301800de5620cd4144faacfc842291400de76040fc8421244006c2e97cf413051984c1847298bc21, 0x142fd8024033943ac11035568d62f234a04f511f81887440480c0014379c8a57339c0c4f509f81887440480c006f3914a287339dd0e9753adfcff0e890e491469b4bc065a0e40c00, 0x16271649527030b2af2c000ce6935af49c00130a04c005d2ecc84400160b4430025d4e3611800d84e151b8f24060af8b45d129d052012f9e8c40a0c13c8690530980c1800378ece4, 0x2499c4a263a1cc520a2d0003072719b088e2249683e6753910006c70055be67001c8d826129d0525a0096800722f9cd1c5e01a716436109e518582d000b0432c000f48e4822cbc03, 0x2d000dc7215110006c0c1c888622e90cf2364e0cddc010e3c1e4f10c0004a74008a402003a00402003608c86442e910006c11860e4442d384ce25131d0520a399bc56440038cd8e2, 0x5239449a322d53204179fc08001a0ad1c67001b08818833f9ff07800e203048140c7000362f982240e0552ea71e938de1382884d0382d124148e512540656462bc8438002616856, 0x48178060827acd646610810002637a38065e21a6014252c199369c10820004413094543d199bd169c1e0fc7c4e0226168b92180c10b24d084ca6305a4d28a93c06808004e138c449, 0xa8668d05800281044020001109810006c0c418883812898e8011499cde0452bd210f584bda14f785be218f986bea1cfb87bf01a0a2d00400441319cde25021e4869831124148e, 0x5a17c50220884000bd5e1a822003600410741282c0898219bc501008a5c12a61116960b12e040000102040107b37a6086813b96882561f0890097530b0c29b5b0d42200379e83210, 0x3985c006c05af982010205882730a0000208363399e746834416d2420402e934a09c1600582c4b61000004107412810d80b081892e433d0d056672fa7450220882c006c080d05667, 0x8888726d6532c30956602518b3010040001021b0287a159cc16be60b098817773183a345a17c22221c9b44808400f50c592125d18480123430000a02c0204363bde0f1791743a49, 0xa0000e096b02c0002360240001013540e0000b50040000b35a6f37e80846070e110020000bb5bccd0a900aa8d01000d8010202d7cc161310287a0b8addc732fb18681d63ad1904e, 0x4c00cfa4d18a6806006f0a41012411d4367347240060513a4806000e07c48b34717830000a02c2c565a2389c9c0b85800012815148170001c04016c01c00070482dae07000040470, 0x378ece46a9c1ace501a8d4851291f83008370cc6c3d18accc04d4c2588e5c572141ca21003ce60300379c870729d9aad65fb0186c563b20a04f3f020306e198d87a2d59b24c04b, 0x2c286202979681707a381c2009000280202c1a0e1c468381e05000049e535203c000b0485002028341dfd0080c0a0704509f8520c8283800090100428622e859c80372a343805, 0x761a084ad0780016070a00802620297968120b0620cd983870e40822a108c10521080a0005850120231014bcb4199744037219bcf2040c0001601010240a33311f81c082e9e48616, 0x159a8769f4d228609944878320038b7430000a0257c1600004047c6e848000700814120b0a00a0d076cb91cce874ba9d6fe80406050382369b6dc0703d2ea71e8cd1a243784dbb05, 0x300012160581c04140083c870683b65c8e6743a5d4eb61b158ec86d36db80e54260223964860da06760343259252a80c007e9b0de731586540521927d348a1d265121e0c801fa6c, 0x83b91b7017337204e881ba608ea7583c86120304e0aec0696508af060180016038041609010520d0703074e66f0790dfd0080c0a07046cb0d8ac7640b898c90ca54da5982a195e0c, 0x8500c050384c1404019c83eb306a99645701800041009834220d000081c8457830220003840b210000380c092e83c00072183800060282446070001c16090a00404fe83365b500, 0x18390c030002c1c0d578340004048186e0d0002c200b0002c2807069542a8d05800141706800080b03024be0a0000c1c7a02000040b0a01c0a090301006550aaccdc3601800040f, 0x800040151804000200a900600010281e4c010001607012996457010000405598080002030503e0200008066e0100008091e80c00030102004000682c060c0580006021482c000b, 0x18041452]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 946323 1568672 autsM_0 autsA_0 autsB_12 specs_12 [] 9 9 511 63 123 41 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1568672 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_0 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 522912) = true := by decide
private def ptags_13 : List Nat := [0x5e4710005a471000564710005e2710, 0x5e281000568710005e6710005a6710, 0x5e6810005e4810005a481000564810, 0x5a491000564910005e2910005e8810, 0x5e8910005e6910005a6910005e4910, 0x5ab410005e9310005a9310005ab210, 0x5e4618005a461800564618005e2618, 0x5aa618005e861800568618005e6618, 0x5e4818005a481800564818005e2818, 0x5a491800564918005e2918005e6818, 0x5ab218005e8918005e6918005e4918, 0x564520005e2520005e9318005a9318, 0x5e6520005a6520005e4520005a4520, 0x5aa720005e2720005e852000568520, 0x5e4920005a492000564920005e2920, 0x5a462800564628005e2628005ab220, 0x5aa62800568628005a6628005e4628, 0x5e6828005e4828005a4828005e2828, 0x5e9328005ab228005aa828005e8828, 0x5a473000564730005e2730005ab428, 0x5e9330005a9330005ab230005e4730, 0x8906201005e9348005e9340005e9338, 0x89462010b9062010b10620109106201, 0x9c462010b9462010b14620109146201, 0x89882010b4462010ac462010a446201, 0xbd882010b9882010b1882010a988201, 0xac4a2010a44a20109c4a2010944a201, 0xa44c2010bd8a2010bd4a2010b44a201, 0xbd8c2010bd4c2010b44c2010ac4c201, 0xbd483010ace22010a4a220109ca2201, 0xbd8a3010bd4a3010b9ca301091ca301, 0x9ca23010bd8e3010b44e30109c4e301, 0xba0c4010920c4010ace23010a4a2301, 0xbd504010a49040109c904010bd4c401, 0x9a4e5010924e50108a4e5010bd90401, 0xbd8e5010bd4e5010ba4e5010a24e501, 0x9ca25010bd925010bd525010ac52501, 0x925060108a506010ace25010a4a2501, 0xa49060109c906010ba506010b250601, 0x9c926010ac526010bd906010bd50601, 0x9ca26010bd926010bd526010a492601, 0x9c907010ba50701092507010a4a2601, 0x9ca270109c927010bd907010bd50701, 0xa4a280109ca280109c928010a4a2701, 0xc000000040a4a290109ca2901, 0x440000003c0000003400000024, 0x840000006c0000005c00000054, 0xc4000000bc000000a400000094, 0x14c0000013c0000012400000114, 0x554000003340000017400000164, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x674000005e4000005dc000005d4, 0x6bc0000069c000006840000067c, 0x7940000078400000774000006c4, 0x89c00000894000007bc000007ac, 0x8ec000008dc000008c4000008a4, 0xab400000994000009140000090c, 0xaec00000adc00000ac400000abc, 0xdec00000de400000dd400000bb4, 0xefc00000ef400000ee4]
private def c_13_0 : List Nat := [0xda64df2fc95ccae0b4b8babbbcbd3294954cb500b4b5b40067edf1f400a4a554f1005b671ced00b3c7580e007576170800080ee7a70101000ef10e0008ed08, 0x5ff7b18e9a37217d7e7d00da74631ba4a5537e007d2e611816777d007d8260052c7e7d00392957b100b1b2575700f5da6497399a24f6f700afb056f600f11cf5, 0xa4a51b5a53a3b500103b285a5a00113c295b1b00da7d081b1562711a1a00da63721b1b00da7d0864b57e8e7ab1b2003704acad557e00f4b55f7df57d00f4da64, 0x89783d1b00463189a400da647d08b57a04531ab4b61b5a934d926c0f1b004b4d954d00b2da7d08a4a5f153840ba6831b5aa35300b2da7d08f58424f6211a9883, 0x641ab4b623156d724d4096954c1a00da6c7771173f6b944c2300b5da7d0864df7a04531ab4b6b8c9baca1be0bbbdbc1b00da7d08b57a04b21ba68b0ba47c232c, 0x9c360094964b6d15473383733f35000b830d8733363533004c96943f358535000b83956b176a774815866d33406633000d496b0d000b45afb05623001bda7d08, 0x486a0d00b3581b00da7d08b21b1af18423331a003695473d33356748348633003695476b3267176a7748156d316640429b3d00494c96944b476d153530653f43, 0x332f23670700015cb3c9d4d5cbcccdced0d1d30d05374e8405000d01a71198054c6b14178d770709a90500a701966a4b136d8c0a05aa050001330b0d9c549b0c, 0xc3c4c5c64e8e7a111c1d6017612b1fa11c002a1da01d001a05011b7e8e7ab11400011b05233e2f84050001c9d45cd5b3cbcccdced0d1d305410733398405009a, 0x6310000f276227001c840bf61a05011bb421b77ab904a6111fbbbcbd5a93a32b3a27783500a292442b00acad551f001a051c197a044eacad551c001a05011bc2, 0x1c77060ca81000150f6d924d1c000511267a044ea6840b13001c1a0501840b351011a6047a13602a25ae10000c13ae13001a05018e04a6271093a32b10002810, 0x1a145f8e1b199a2421f61b00c1c2c31bc437c5c61b006713c1c2c31b5cc43ec58ec64e14005b671913001a01d91b051410c9d45ccad6d7d8138e044e840ba6, 0x3810000e25101a2739b1cd5f2f288a2a002fc9cccb2800c7ee3927000e101a141bc8c9d4d95ccad6cb37d7cc8ea7d8ce07d0d1d33247418325000e1a141b2f1b, 0x488613000e1a132739b1cd5f2f288a1300101a675bed1329c11d757682162c6313000e1a10252a675bed1329c1c2c35c981dc42482c5222cc688634e0aa989aa, 0x72401a006c713f14000e01080507f14194954c13000e01087e8ea72f070d4194954c0d001013010810000e101a13141bc8c9697576ca16376d8ea74d32479634, 0x5b156271771e17701b003edb2fde45dda7dc80812d2e635b15046271791e41a51b000d0108138e041a840ba61c770c06a813000e1001080479c9ca4ef114156d, 0x100108131b8e04790d840bf6a60c77150fa2923f4b83935e303b6620781c210c0080812e1c0001080b040c06a80c002f1b8467231b002f3edf1be080812d2e63, 0xb641b41c80812d7c6340461599771206ab0600100c010811571c2613000e390d000e100108131b8e04791f0c4eb6b41c80812d7c634b157b7771171e700c000e, 0x5840ba6047a33230400130108067a05f1411217b61a1b1d2d637f03050010811d0010801b000eb41a0094954c1700107912000e1001080c11041a791fa64ef1, 0xda706000104173208c8c905065c070dcd9757dfe1e2e3e4e5e614150f749f5207000e070700105908000e2806000eca05000e2f040001040100080c11570d13, 0xeff0c90ccccf11d2131457150f6f914d170013d31300105d13000ed011000ecb0c000106675b0b191af1b641170600101c0b0004c8c9170532060741f183cd47, 0xccccdcfdf11e1d2e213e3e4e5e614150f6f914d0c0001065f0b8e26eeeff0571a19b6c90ccccf11d21317087576166f313c68160001065f0b8e26ee19f11ab6, 0x265716673ceef2f3eff01a0cb6b7b9bbbc0f106f74111208215250739daa024a8f1300c040110010bf100010be0f0001068e5f0b265716673c08eef2f3eff0c9, 0x4b44129e0a4a83a94f09000116066f74026e7344020001068e5f0b265716673c1383eef2f3eff01a0cb6b7b9bbbc0f106f74111208210209a9020001068e5f0b, 0xc90504000e37030001065f8e0b261aeeeff257f0f316673c080cb6b7b9bbbc0f1002156e7309900312c03f02000116068e5f0b2657673c080215736eeef2f321, 0x21202000503025102000403f105000406031904000167030300010207035f05e7e80bc9e90dea9a0821ec03000eeb0800040b0600015f5b040400020403c8, 0x40102054001000601036f010002050341030006070472040006071518760600020406050714060004da07000406b60600061a06]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 946323 522912 autsM_0 autsA_0 autsB_13 specs_13 [] 8 8 255 63 149 38 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 522912 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_0 hmB_13 chk_13
private def autsB_14 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_14 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_14 : autsB_14.all (isAutWord 7 1297184) = true := by decide
private def ptags_14 : List Nat := [0x5aa710005e6710005e4710005e2710, 0x5ec810005e6810005e4810005e2810, 0x5e691000566910005e4910005e2910, 0x5e261800569310005ed210005aa910, 0x5e2818005e6618005e4618005a4618, 0x5e4918005e2918005e6818005e4818, 0x5e252000569318005ed218005e6918, 0x5e2920005e2720005e6520005e4520, 0x5a4628005e2628005e6920005e4920, 0x5e2828005ec628005aa628005e4628, 0x5ed228005ec828005e6828005e4828, 0x5e6730005e4730005e273000569328, 0x5ed248005ed24000569330005ed230, 0x89462010b9062010890620100569348, 0xb4462010ac462010b94620109146201, 0xbd4a2010b44a2010ac4a2010b988201, 0xa4a220109ca22010b44c2010ac4c201, 0x9c883010b5222010b4e22010aca2201, 0xac4e3010b4ca30109c8a3010b9ca301, 0xa4a230109ca230109c8e3010b44e301, 0xba0c4010b5223010b4e23010aca2301, 0xb4525010ac525010ba4e50109c90401, 0xb4e25010aca25010a4a250109ca2501, 0x94506010ba5060108a506010b522501, 0xb4526010ac5260109c906010b450601, 0xaca26010a4a260109ca260109c92601, 0x9c907010ba507010b5226010b4e2601, 0x9ca280109c9280109ca270109c92701, 0xaca29010a4a290109ca29010b4e2801, 0xc000000040b5229010b4e2901, 0x540000003c0000003400000024, 0x13c000001240000011400000064, 0x33400000174000001640000014c, 0x5740000056c0000056400000554, 0x894000007740000059c00000594, 0x8c4000008b4000008a40000089c, 0x9140000090c000008ec000008dc, 0xac400000abc00000ab400000994, 0xbc400000bb400000aec00000adc, 0xdd400000cdc00000cd400000bcc, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef4]
private def c_14_0 : List Nat := [0x80e71430708007170333300595a5b2d590009368500773636007e859b099514283a0900ab958b5f6b2e950009a0847e172037ab00a09b0109056b0900019501, 0x65a002b4a070f45064b560a0c6f060003026c4b0043460e4a0047440e2b0059289b08361c373d4a27232b6127005928332a164a4b1a4a00339b08074608009b, 0x4040018196f0600335106050500333a14505100624f50004f50511b4f003d15611a521316626200373d1261009b33089c3a3d165b4f521a3300109d5b000805, 0xa1a3a4a5a6a739a8342175221948150059275a3a047e9b1406005a3a3604148daa789a8ca979997b987c967d0400365a3a054f1a1552533c161b3b06561f4d4c, 0x121366832e160052533c1b0e3b43440f150006597778797a10545f20979fa0a1969ea3a4a5a6a71518a8747243450b0b0077065978797a10545f20a09f9e9796, 0x163a4901362b4a270f030e026e1f335401002e41423166673233002b4a450f270006590b7e7f804f36811a8252151618191b205461136516001819721b00565f, 0x370600090104282529600b0085092e8786042306005906010b848b1c23540100010659361c542316370b4f1a125266130b002b4a270f0e414231666732160006, 0x1407371d1e55080009270e070009040704000985281c089c373d5b5007008509061f8786041c0600010906053d294a274b0706008509068c160b8638878d1f14, 0x3e570d0800850109389f9e868788898a8c8e909192933f4647420f2445940600666768320500850906043808055a563a20149f9e0400090104382c295c3f2a70, 0x485010986871f6b20389f9ea1a3a4a5a6a788898a082c0b0d40454126a864340b000d7675350d00048509868788891f6b208a7457633426640b00095c5d582d, 0x4e1400696a320e00048509380b5407375b9c10868717a108a3a4a5a6a70e0d745763342664080001092c404541a82634640e0009048586871f6b2006070b0b00, 0x8c31545f1c208f5e8e4f1152151b3a0600850109048638870b54083f4647062c0f336b4917010009040b5438073710086b1431050800043754690e133068612f, 0x104f121a18521319650600098505064207080b0d2017614f050009040642070869055f6b12132f304e0d0009060e4142630d0b0001853a371c08000485010905, 0x200400020454020002045f030004066b020200090585012e8382810208107f800200040509066b2e4a2702036e0200050109230608494a270c0a02036d060005, 0x851f0400050401850983a2827f818004000409a10400060307080a1819480300070203220a000603022108000704750700060334070004747372350600030285, 0x304014901000201851c01000402]
private def chunks_14 : List Nat := c_14_0
private theorem chk_14 : checkSymLeaf 946323 1297184 autsM_0 autsA_0 autsB_14 specs_14 [] 8 8 255 63 89 32 ptags_14 chunks_14 = true := by decide +kernel
private theorem solve_14 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1297184 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_14 hmM_0 hmA_0 hmB_14 chk_14
private def autsB_15 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_15 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_15 : autsB_15.all (isAutWord 7 1029792) = true := by decide
private def ptags_15 : List Nat := [0x5e2810005e6710005e4710005e2710, 0x5e4910005e2910005e6810005e4810, 0x5e2618005e9310005eb210005e6910, 0x5e2918005e2818005e6618005e4618, 0x5e9318005eb218005e6918005e4918, 0x5e6520005e4520005e2520005eb418, 0x5e6920005e4920005e2920005e2720, 0x5e4828005e2828005e4628005e2628, 0x5eb428005e9328005eb228005e6828, 0x5eb230005e6730005e4730005e2730, 0x5e9338005eb238005eb430005e9330, 0xb90620108906201005e9348005eb248, 0xb9882010ac462010b94620108946201, 0x9ca22010ac4c2010ac4a2010a44a201, 0x91ca30109c883010ace22010a4a2201, 0xa48e30109c8e3010ac4e3010b9ca301, 0xba0c4010ace23010a4a230109ca2301, 0xac525010a4525010ba4e50109c90401, 0xba506010ace25010a4a250109ca2501, 0x9ca260109c926010ac526010a452601, 0x9c907010ba507010ace26010a4a2601, 0x9ca280109c928010a4a270109ca2701, 0x40ace29010a4a290109ca2901, 0x3c00000034000000240000000c, 0x124000001140000006400000054, 0x174000001640000014c0000013c, 0x56c000005640000033400000224, 0x9940000089c0000089400000774, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xbb400000abc00000ab400000a54, 0xd0c00000cfc00000ce400000cd4, 0xdd4]
private def c_15_0 : List Nat := [0x494a231c002f592d5b2e5a2a1b1c3b1232164847241b003034410c4e4d2a2a0041421441000809385a00595a2e59005c6a2f2f008107070007636a101a3007, 0x3b002f5d5e2e0034302d0c692d002f340c312a2d6668672d003431410d29251d462d00505129290030340d0d0064652a002f071a1b59112d5b5a32161c482223, 0x164b21184518002f191646150030342d6d6e293b0d1431266f530f14003c3034281e461414004014153f43270c52140040422c0c3f520e400034305f292e0d41, 0x196c70326b1614002f15706c6b1646172b185f2e413e1319002f706c6b807a687f67662a7b0c7e4c7d0f180055562c17002f191546531c201718150019534622, 0x2a72107e73307d740e7576777879023d1d1f44110038390b0e0014072330340e293b0d311b100d00142334301c0c0d131143120e4f0e003034410c1c002f1415, 0xd0b1a000d1212000d0909000d0808000d0a0a000d0e0e000d11110023070e0a083a5909111214441100293728140005065712002f1a076c6b8071687f6766, 0x70404000d010400707c01045301000723110e0a083a590912441b1c13100700413313130014251d3d1c001123070e080a3a09124414251a5931363510243d1b, 0x80e440106580b02035401000d03030046531f0b000d0606004434010538390b01000a043a0e00080a0a000708150946021709000d0202002f160900040e0800, 0x460b000b0c240b0001040a360c00010409350b000e1a0900090101000a0401140b0100040a07080b1c1d4602170b00040a0719132e5f180c6044610f620b0007, 0x3020401540100010e06010001080404000d05040001074c010001090a04070b01002f146b36356c2425460b000b080202000b0e0303000b07]
private def chunks_15 : List Nat := c_15_0
private theorem chk_15 : checkSymLeaf 946323 1029792 autsM_0 autsA_0 autsB_15 specs_15 [] 8 8 255 63 80 30 ptags_15 chunks_15 = true := by decide +kernel
private theorem solve_15 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1029792 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_15 hmM_0 hmA_0 hmB_15 chk_15
private def autsB_16 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_16 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_16 : autsB_16.all (isAutWord 7 1041568) = true := by decide
private def ptags_16 : List Nat := [0x5eb210005e2910005e2810005e2710, 0x5e6618005e4618005e2618005e9310, 0x5e4918005e2918005e4818005e2818, 0x5e4520005e2520005e9318005eb218, 0x5e4920005e2920005e4720005e2720, 0x5e2730005e9328005eb228005e2828, 0x5e9340005e9338005e9330005eb230, 0x910620108906201005e9348005eb248, 0xb94620109146201089462010b906201, 0x944c2010944a2010b98820109446201, 0xad222010ace22010a4a220109ca2201, 0xad223010ace23010a4a230109ca2301, 0x9ca25010ba4e50108a4e5010ba0c401, 0xba506010ad225010ace25010a4a2501, 0xad226010ace26010a4a260109ca2601, 0xa4a270109ca27010ba5070108a50701, 0xa4a290109ca29010a4a280109ca2801, 0x114000000040ad229010ace2901, 0x1640000014c0000013c00000124, 0x1ac0000019c0000018400000174, 0x55400000334000001d4000001c4, 0x894000007740000056c00000564, 0x8f4000008dc000008bc000008ac, 0x92c0000091c0000091400000904, 0xacc00000ac400000ab400000994, 0xb0400000af400000aec00000adc, 0xbb400000b3400000b2c00000b14, 0xef400000dec00000de400000dd4, 0xefc]
private def c_16_0 : List Nat := [0x60e430800853079001f294a887a41ac178e440239f7c0245330a898b426006ca8f999554030d7a644c2630014e1d9b408206f948052a82a9, 0x483d3966cdcb87002d4980ee048a8308e0700183a80e005a930f902320cc8927f00d9000a4c3e164c580526108b4a206af16024214c34708, 0x4c40a0c40200438878800101f6865065dbc342c007daa52a2108578d10014980e8530b0c9440d5e1c0290e98c2832ede1a16014987c88807, 0x48205801e144000a59b372e140346a5c2808f4cf8300130ed020d501001c22b5814200521f6be108520f4e59b372e1c007dbc047152245b8, 0xa43582f1c200266213602040018510998842bb0280daf85844c308b3102c06d7dbb16f64f726bcb9f469d4300103b1631e160008b02001a1, 0x5c381000e0c105164d991c35aa88c59b2e3932a5cc9b62cdab772edebe112381580380061c282164d991c211256aae04c9952e64d9d3e851, 0xc0ba0200181781000304681800209cbb320c001040c3010004183000c6b05e381805ab8703000c585044d991c38ab04aa90466cb8c3ad, 0x40208c81]
private def chunks_16 : List Nat := c_16_0
private theorem chk_16 : checkSymLeaf 480904 1041568 autsM_0 autsA_1 autsB_16 specs_16 [] 7 7 127 63 47 34 ptags_16 chunks_16 = true := by decide +kernel
private theorem solve_16 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1041568 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_16 hmM_0 hmA_1 hmB_16 chk_16
private def autsB_17 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,1,3,2,4,5,6],[0,1,3,4,2,5,6],[0,1,4,2,3,5,6],[0,1,4,3,2,5,6],[0,5,2,3,4,1,6],[0,5,2,4,3,1,6],[0,5,3,2,4,1,6],[0,5,3,4,2,1,6],[0,5,4,2,3,1,6],[0,5,4,3,2,1,6],[1,0,2,3,4,6,5],[1,0,2,4,3,6,5],[1,0,3,2,4,6,5],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5],[1,0,4,3,2,6,5],[1,6,2,3,4,0,5],[1,6,2,4,3,0,5],[1,6,3,2,4,0,5],[1,6,3,4,2,0,5],[1,6,4,2,3,0,5],[1,6,4,3,2,0,5],[5,0,2,3,4,6,1],[5,0,2,4,3,6,1],[5,0,3,2,4,6,1],[5,0,3,4,2,6,1],[5,0,4,2,3,6,1],[5,0,4,3,2,6,1],[5,6,2,3,4,0,1],[5,6,2,4,3,0,1],[5,6,3,2,4,0,1],[5,6,3,4,2,0,1],[5,6,4,2,3,0,1],[5,6,4,3,2,0,1],[6,1,2,3,4,5,0],[6,1,2,4,3,5,0],[6,1,3,2,4,5,0],[6,1,3,4,2,5,0],[6,1,4,2,3,5,0],[6,1,4,3,2,5,0],[6,5,2,3,4,1,0],[6,5,2,4,3,1,0],[6,5,3,2,4,1,0],[6,5,3,4,2,1,0],[6,5,4,2,3,1,0],[6,5,4,3,2,1,0]]
private def specs_17 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18), (2,19), (2,20), (2,21), (2,22), (2,23), (2,24)]
private theorem hmB_17 : autsB_17.all (isAutWord 7 35616) = true := by decide
private def ptags_17 : List Nat := [0x5a4e5800569350005a4f50005a4d50, 0x5e2e6800569360005a5060005e2f60, 0x569370005e2f7000569368005e3068, 0x543820004c3820056938000569378, 0x543920004c3920004298a0005c382, 0x65b920006539200064b920005c392, 0x6e4920006dc120006d4120006cc12, 0x4c39a0006c29a0006e5920006e512, 0x6539a00064b9a0005c39a0005439a, 0x6dc1a0006d41a0006cc1a00065b9a, 0x4c3a20006e59a0006e51a0006e49a, 0x653a200064ba20005c3a2000543a2, 0x6dc220006d4220006cc2200065ba2, 0x4c3aa0006e5a20006e5220006e4a2, 0x653aa00064baa0005c3aa000543aa, 0x6dc2a0006d42a0006cc2a00065baa, 0x4c3b20006e5aa0006e52a0006e4aa, 0x653b200064bb20005c3b2000543b2, 0x6dc320006d4320006cc3200065bb2, 0x16540006e5b20006e5320006e4b2, 0x1cb400001bbc00001bac]
private def c_17_0 : List Nat := [0x2200191028048a14013275028500408510a40000d00200790124402954ac510008d225143c053060c00f204418301122c61d1004a973074a, 0x5ec188c2a0112332149860e500162e60387004ca150e4c0193474319006431e0e70c80366439900e1d0d728c03e7f006a2000e821012a20a, 0x8210200850c684000ca4a88542011e4048100591a02548217182c41f0801933683060058b570c2e01083a2580224654b0b2a01ab66e30b00, 0x3080470100080cf02001019c100020334180042810002081008f2248e040088102001a102082083218281004c3860c01dbc7a34400]
private def chunks_17 : List Nat := c_17_0
private theorem chk_17 : checkSymLeaf 480904 35616 autsM_0 autsA_1 autsB_17 specs_17 [] 7 7 127 63 42 11 ptags_17 chunks_17 = true := by decide +kernel
private theorem solve_17 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 35616 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_17 hmM_0 hmA_1 hmB_17 chk_17

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_17 G hModel
