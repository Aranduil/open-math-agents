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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 480904) = true := by decide
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 946323) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 260768) = true := by decide
private def ptags_0 : List Nat := [0x5a471000564710005e27101801718b, 0x5e6710005a671000526710005e4710, 0x564810005e2810005aa71000568710, 0x5a681000526810005e4810005a4810, 0x5e2910005a881000568810005e6810, 0x526910005e4910005a491000564910, 0x5ab21000568910005e6910005a6910, 0x564618005e2618005ab410005a9310, 0x5a661800526618005e4618005a4618, 0x5aa618005a861800568618005e6618, 0x5e4818005a481800564818005e2818, 0x568818005e6818005a681800526818, 0x564918005e2918005aa818005a8818, 0x5a691800526918005e4918005a4918, 0x5aa918005a891800568918005e6918, 0x5e2520005ab418005a9318005ab218, 0x5a6520005e4520005a452000564520, 0x5aa520005a852000568520005e6520, 0x5e4720005a472000564720005e2720, 0x568720005e6720005a672000526720, 0x564920005e2920005aa720005a8720, 0x5a692000526920005e4920005a4920, 0x5aa920005a892000568920005e6920, 0x5e2628005ab420005a9320005ab220, 0x526628005e4628005a462800564628, 0x5a862800568628005e6628005a6628, 0x5a482800564828005e2828005aa628, 0x5e6828005a682800526828005e4828, 0x5ab228005aa828005a882800568828, 0x564730005e2730005ab428005a9328, 0x5a673000526730005e4730005a4730, 0x5aa730005a873000568730005e6730, 0x5ab238005ab430005a9330005ab230, 0x5a9340005ab240005ab438005a9338, 0x5ab448005a9348005ab248005ab440, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xa9462010a1462010994620109146201, 0x9c46201094462010b9462010b146201, 0xbd062010b4462010ac462010a446201, 0xa18820109988201091882010bd46201, 0xbd082010b9882010b1882010a988201, 0xa44a20109c4a2010bd882010bd48201, 0xbd4a2010bd0a2010b44a2010ac4a201, 0xac4c2010a44c2010944c2010bd8a201, 0xbd8c2010bd4c2010bd0c2010b44c201, 0x9c883010ace22010a4a220109ca2201, 0xbd483010bd083010acc83010a488301, 0xa9ca3010a1ca301099ca301091ca301, 0xacca3010a48a3010b9ca3010b1ca301, 0x9c8e3010ac4e3010bd4a3010bd0a301, 0xbd4e3010bd0e3010acce3010a48e301, 0xace23010a4a230109ca23010bd8e301, 0xb20c4010aa0c4010a20c4010920c401, 0xbd4c4010bd0c4010a48c4010ba0c401, 0xbd104010acd04010a49040109c90401, 0x9a4e5010924e5010bd904010bd50401, 0xba4e5010b24e5010aa4e5010a24e501, 0xacce5010a48e50109c8e5010ac4e501, 0xa4525010bd8e5010bd4e5010bd0e501, 0xa49250109c925010b4525010ac52501, 0xbd925010bd525010bd125010acd2501, 0x9a50601092506010ace25010a4a2501, 0xba506010b2506010aa506010a250601, 0xbd106010acd06010a49060109c90601, 0xa49260109c926010bd906010bd50601, 0xa4a26010bd926010bd526010bd12601, 0x9a507010925070108a507010ace2601, 0xba507010b2507010aa507010a250701, 0x9c907010b4507010ac5070109c50701, 0xbd507010bd107010acd07010a490701, 0x9c927010a452701094527010bd90701, 0xbd527010bd127010acd27010a492701, 0xace27010a4a270109ca27010bd92701, 0xa49280109c928010b45280109452801, 0x9ca28010bd928010bd528010bd12801, 0xa4a290109ca29010ace28010a4a2801, 0x240000000c000000040ace2901, 0x64000000540000003c00000034, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5ec000005e4000005d4000005bc, 0x7940000078400000774000005fc, 0x9a400000994000007bc000007ac, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xadc00000ac400000abc00000ab4, 0xbd400000bc400000bb400000aec, 0xc2c00000c1c00000c0400000bec, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c, 0xf3400000f2c00000f1c00000f04, 0xf44]
private def c_0_0 : List Nat := [0x3029e840046d12820046d0e800001509280001504280001250160046d6c040200502ad6a05808ee49538080176ab52a6c0b49a9c3e0b005d816148a02c004029ba26c009b5251a8d, 0x54930ad25ab000965589b9e925da52a40756891ceac0001855cd5600234985674490804301ab9f2ad3b52800050bc9692006ab78f0a52d142234400124eea7a18011a49248011a40, 0x89558004c2b4969400ab29954aa005dad549492aab74a55001145549529556a0192922a5145a8004b4224ab76a55130ad24bb0000a17925a800152a2952228ad800aa5d25d26ac15, 0x434e4d379c1de736a0000a1e154c0d182ad4539d76542156d2417084963008b50011ab054902b6000100e88aa253ed4a78a500154160e01292e789d29524a2a559cc73550009454, 0xc3800360988e180002b52e5741d44a1e1f19450250c0673c60e66f4c3a86434492388576000091a8943d2a1f190aa290cbb739cd30ad190d1836a6ab78c45052d6cfc177ec96163a, 0x15174016ac3a1a268a4638e1efd359f930a51e175258800210951352a3222fd3f61c0186095d8000243a26d4babb61a8987b50000576255a972ba0ea1d22a5191e132927d9086895, 0x3c26524fb210a92a5d005ab10e387c84d6864c44c78994910b120045151ff1352a031000012e9728c0c3fe27107e1f30e00b561f111988a31ff1340294a85d2d38d24d63589d30cd, 0x4f2626f3835bacecae9d4ee793d9f630005d01854190fc5800056a5cae83b762ea394587c5170a5132e80122a5106280092530870e00012e5741db51741f87c4625084a89a454a3c, 0x662041e715a441e86b3a4c15d8fa12c7200002869d1143563c00025d875ff134221900a55a149258c60b347e3e4c3331a6b3e06232fc07e380111729c71a004680925279fe1c7ad5, 0x6ac20547e133957a47c9800056abb639188a5d874ba92530f12298c694321876ac20d67e4138de8b4839db221ac96400005074532400012ba84b1c880004bbc68183abd138fa10fd, 0xb5295698e4929b20502d63719114c334618c002912027c8000b85289e3800022edaaecbb0ee39148cc817122a51e26726813c2d5c70f909850c063f2b64d20ad8681d098e9deec00, 0xcbbfdb03c2e24718001464122982816b1b97005dad594cb43daa8a40bff2c00cb2453048cb0005595668e860267ee58016a431fa26a44611dfa97186540092531a45098ca0000576, 0x28189caf33ae5800823441de862cb8031a50c8314e8767a6580176b56310913466594b8e4929879904c1431b8c005ab188489a311478841f9078d6c263263c4ce580176b56332c99, 0xa8d4276009d4ee74000149a3318388b558cc9d4fe773d9f0027b3c9e8027b3e9e801c70f909acb498480eb3200038102c19906600002b5639b0bb2ec4c2c1946659303c62e5d4908, 0xbb659223c62a302d93ca9e243760020330ff9f000058c5ddd8baa55a658080743663333bc6c4530301a3367600012364c5a480e93c989bce27c6b75b06a6769fcf6754b79536a54e, 0xee590d3e0000b176a9de21c70f35a61765dbb3fdb08c1e10b12c59f4f8016ac5cef10814020e2708465d800022eda9778c9dcfa2616465d9b08141c227600015a8babbc64ee7d13, 0x12ee7600015a8bb8b5dcef113e4212a269152a3079763c315b0fb84108fcf4c69d55af3ade48345d005ab173bc438e1e6b4c0aa7c8c1d44d9a869f000058b9f296d53bc42ef1321, 0x72c4668c53b1d67cf372345f67831295b18e68800048d72b14ecad5db45615b201b71ce268800040868c76460e160cd36d1000095abb2e865245c2c296b6df3c0681efb5d64a7c00, 0x39315ce3c18a45304a2e11920bd098af0efb688011a0272c45765d89b44789e48a626f3825638ec466c6403a0f574ca73919f5a80a0e8eb4400a247086d40095bef1e21474f80113, 0x7a4de70723ace5acf3342e03592c580170600fa6970000681227890012aec5c73921303d1faf6ec00bb0ad1cbd068c54cd613dd800fba20c520bd09e1eec003c1fa113e00445cad1, 0x391d5acf3342e03525859eb180001129a250bb314b848c5a88f0b45dae83a9f56d11107295bd0c4b80d496167ac600004ad5d97716fba21e110b4994af1eb0a162c000246e24d89f, 0x12edf7085120a0e19490f1318bc886b258b001a0e8f4c580004d15d928a17662e3124100eae81b44959c832f4c59d2ec0001344a17662929765c242b716ba51074f09f5a630d8f4, 0x5787c3a9f4f0ff16000122930ad1a23a92b0a15d800025d975a33e52ad09450bb44f1cd8c5e31faa40e8181e92884ca076a1c308caaec8e3da200c631525970ce30002113af71800, 0x511b01b93cadd96ab48620f2a002539c9076ca395f250c5e54003415a612448c980004d14539d767852ad09576241d8e8e57c94317870eaea934257e3000025a2ed1cbda4ade849a, 0x5d2383a42ca31c00025d2e800025db4514e7c665522a51a31d54ba4a87485945d80004a548b9e26d5511b2920dad9d8d2f963ad5703f4fb1c000256d6eb60001631a28a73c4c94d5, 0x3124a1019cbe5400bb9d97522a568a2878e387c858a74361fab7081031c1ce18e9241126c600226e768b8e1e6c68801cf1352a467634609b0e95b6385e4a0893460921170b44013b, 0x36654018c5dced145c71c3e4250cab14789e4c6588399cdaeb20d853035b0000e81b3526904e674389eb327f9b000095d9a002367199002366f96000093c9e0022a767436261b03c, 0x59acc0009282e83815c61714c92c8140011373e57180090a2a26e7cdb60005d9daef18d889b9f2a54cde70d8c1c98741aba5d800a0de444600ca43f1ee079c00445ca72cd801c70f, 0x2f00004b928001765d6c024a0ba6b8702a7e71c3f19087ea91666140a98bcdf440818b9ac88f01cbe70c185b9d4eb283e20000093a9d00234819d0017884474b8b57cbc100800002, 0x72941741d6bb7cf0fb842896483532fb36423ac4de65859001ae835337dcf9ac896220fc04191deb9799b5c2be002366cb90000964b2002ec40035d024a01d2523945872e639cf9b, 0x9dac94c99c80c48ccd4c0d164000681e30b20021a22846ba01ff9b4437cbc0a09ced740706c60bc0044299324e18c619a2b2f000babb1000ca0ba04e181e5e5922a26e7cd8800134, 0x9daec3aba521197cd85850826000705e5ed8000095abe0000968bb00208a899b50902acc1a61d30da232c800202ea110d2145178a4e588ac826a64ca006303669f05718098017415, 0x72c442688373fd642d612580e0f4ce407e466404c00204221a425d45178a85272c459a34590282b87512c8013b4c03c8c9059000405d4221a428a2f149ca137fa02067c41461640a, 0x81880005d102110d2172a28bc5409e6cec757fbe900685940cf91875189450c0ab6161420980040867284cea762ea12428a2f14a22b216b092cc8038fd24b200174408443485145e, 0x9975080a8c44040575d241483a1bb30bc804140cbc004204d18ff069794c1529244bc00ca8ad325e0004cba5a2bb7cae000c06e762000080bca60501e760a001489cdf2f001007c, 0x243ad4d9c06b2000834140d640009a30bce72ecca20202bae9203a1bb5185963ae64f939562bf18b20ab44ae0073c4f1918660541b9359000078f9dabc007ca12bd5800012b0f800, 0x9a30bce72ecc8f8976d0e9be9e4c2466c482d55d48ac592be92a695e255e000155eae0046d626c0046d65be0001569b4005d04d185e73c4cbb8c0aceda25a2a241483a59260ec74, 0x899d4e476a5260d83a79aaa9234adaf4b4bd0000954aa006319a3464000749848920b4a64920862d659000268c2f39e265d5d32006af391da9498068e9205a23b5f28af002e99003, 0x2497800025aabc00130dae82a8c01e3038522d29925902f000268c2e97a26e72babc36209dbf03a065930cea764c3217ac779cacd857000d11c95ab31daec70004d5e200da30bce7, 0x23b5f28b20004d19134c0e9f53b2e881c806642c868c769aab2d76ccce564002ba20baf3363ee88782535d64002b84d185d0dae8381501c3f188693979ae807fabd1195c8839c31b, 0x100763299cd0f4569e4c245ff962320043996b2ee74829ec1e7f8815802761346174ec981d2c90886668d07b957fa01ae522d249201d5900026764c0e8eb3b2ba30bb13082c9205a, 0x9dae948672e8400ea108af65f200bb1c00110d4bd7a005da7942b70fa84009953640ba0009a3164e74321276572eb3456902d35d22801ebfd321015800268c5939d0c8493cecae0f, 0x2ba304f134439cbd8c2a378d99360948005e15cecae1342219d6c31d26122742916932a62e89c1ed613800ae13464ed64e7420ac749848918a4c707875ac995309c560048a608ce7, 0x4609e268873978565a6b148fd9461920749824000268c13b9e26522ba20bc4aa21b0de2b9daed0cf3102e959920d148005e1584d182773c4ca4574412a886c7c96b179343000265a, 0x138003aba098100ece884805a106c151bc270004d18572f4ec56270807626ff5d25d0807400e942115ecbe401709800bc2b9d95c268c13c4dce6f2424474c34b81840e413800ae13, 0x13148007c5d65b3339560adec170d4d066c602822404800674c0d907044d53015802761d4b9f0268c1d27923962d66672ac138dc34ce038224a27000757427898401b10958202f25, 0x292410776c83823183f00176b333b117c529ca74b45e006672c5a004ec3aba099f12e2724278a4ac159684e000eae9ec170d3d0aeee3a3bc080790168001a0b81411202b80176b3, 0x5af400ba9d84c289d4a0ea8141a2af44ca53f3a1dc172b91a683029cb1c00e5e8011a5329801fa302bba212775e8002e1a2bc701c119595c00170d15e66c619ac800083f4a10c00, 0x6f3ace2d08e0a423305e8003aba1f8c18b1c0201c231875801f6d555555c8003583a38df00236a2da0000a9cd8002369ad60023698c80000a96c7002ea7613433a1649e5eaf400bd, 0x34882a55498486fb74159a4003b4ec3aba6a9854ab72318d20de4d3bc3e220201da51816b4800139d8744e5e5d2197a2b6382d7cc83b359b14fa836aa553aa37dc861529188290, 0x372a8010f6095314d5003edaa54552458234688004e765e84e761d2f34882d530a9542b7231e8ee90930fc0ec5208004e139d874bcbd691054aa9339849849813ee4c714501da241, 0x73b1478a10001312c51e244009150918cea4370004e769d875744168aa9aae70201d831875628dc466f10400279da291819964ade66e6a802761d5d3444ed5022a9ce8c0ccb256f3, 0x3b1041a6e48a840f98943fd54345011948903f8ea4241001b8543409a95538a33926111c1d0b140a00004e507637285826b8d331544654926386d17a69540052240fe3a16c455400, 0x48995f42700668ec747ca4400af13c31030d20979a82437000823f1eb4cbc000127c820041a0a1a270009c381e0007838ba0e000273b0e89cbcbd20af96142138017a279d8757413, 0x34265423d1f9fd9aaa00669f47550001026ec8a7cea9a7d28170684f800dd91522d88e1f492747ea00064684757d27c00414e8fd020057acd0682869b800af13c31030d3716a739a, 0x5d055548977224013a30675b20e3543df73c989e62d1744a24001e09b113e6e5d0540a86878301caa522bceb9523bb12ce2490909ea3550003c99508f4503f82b34ee85932bc001e, 0x4fa82748923815dc60ceb641c6a484f25373baaa88e0046dd15400015c520000f2997415878308e99508f47e90669448e000f29b2a477fa91205c1335c8e000f28026c44fa04b46e, 0x62204b4473e25d593a1d0fdca489a3d13292448161f95060393e6284208ff9751e30b047003fe0c5c30385ec534f80268c4772e4c0d9071aa593c1845912000f04d88812d1b97415, 0x42c3df6053cbb54c2b2723cb0005d0548e971d07826e57a1d1323e673510a4873a591e4d2ea90b8583dbf20e616b8321f2c028c5df1d38120001e1d0fde8993a0e8001e372e82a13, 0x24230b07471815a0617d9ece71c410a482d41f0e8013098a2104007fc4cf27b000301d1c30800908c5d0548e971d1f03c6e09a65ce3e67214b00c071763858000164e493bb64ba00, 0x249ddb2810045a787b00078ec9909c3df6053ca30792c681c638298b4f0f2000f1db3413739ecf2825312cb11c38c6dbc513c800d42963160009d408f9a8480011d74150f04d2e3a, 0xa125534f61b11c001e3711c74acc89d8740023878dcba0a84c74764ce68905a9d1e4180e30816c87b40a263d5d4625ec55f4fd807400015853e0046d792e0046d8d1800015711200, 0x52281e0af7c91c00537b50886e97d50e284536abc00e88a114e0dd228003c1362178dd91a12e134ee0f924f76629bda12685200005653d80126a70f9b8001ec88e836763a3d1f215, 0x943e0104f4514146053ec3e000e27800741b0f04d885e52675dc493dca2cc082794ca0a30a814fb0f8003948000f04dd2fa50125f2f07714c8714229b548001d06c3c1323b10bc6e, 0x94290c0d9089aa353043849ff137e9fd48007b0686d106304502a400079484fcd1d8e8f927801483a0d84f3a4f9a054a0af24ba18c561b2389e009447c0caf0067426535cbd89276, 0x8d0bdaa0001271380040c70c21296344008db6b3400e503315ec1a880441e817eb81de7f28a99980030364da11354c18a0046db97a00015c15e001d06dca472784de88a0a9412a06, 0x508559734aedcd2e90afd813f62465900ad02c0ce28a4002908e4f1d06c3c1357dbd7acc2805668cd6883a590f09015aa6a6bcc2d85e4e3405eaf0000ad6d700395ecc6778cd0a9c, 0x1108470398593400150f290ec992393c741b09b65a32857814ba7d87a15460c73a849ae165b80b81f712fc623100186392c38abc001e4891c741b09b95487457a265175032155450, 0x30452b1a150b1a057004b0240f8e4ae601a353a09a000f2448e3a0d84c2a31430acc2e89615c2431000543ca43b26522471883a1e0526968f33a18801f61e0997938d01f0bda72b, 0x3b39cae7143e35faff3f97400508e046646a2c318f22c2b800a04d2b868bb1c08cc8d458631e4584d00009367900140e26bc6bf52af3030a8c9106841c22226c97400507448e28c5, 0x8d1c5fa676e1189a6b4a8a858ce5f8f8620096378a84d000c4a0a43b0792247278e8361326a29ce5d25c70231a98018d45891b18f23625800e38d7e818fea628b79c04b08c609600, 0x25582610297400e07097c9a00071400c118d12c003a0d87818121521dfb1147254964253248fe3c898a8001e4ca84787f7f92c0047278e8361e09a90ec9918940960894204ee11, 0x278794c92140f4ba61071b4a0ee04046344d0036638e240a2251033e984001318b105447278e8361e7ec44964d53248fe3c30b9c9a001d06e22fd098c588471e0f4ba6c89bfcfe61, 0x1511c9e136cc70ef28041402a058792c001318b108e4f1513496d98e384ee5c94020fa50518540a4ec60a8001318b1054471d06c3c0e25941ca1150468ae08258009a1318b105447, 0x992c9a578d044a01502c3c96001511c10500a8161e570007826c42f3b89b9a7d281f27027299242832c0c9a00211389c00221c1ba4e0016a745826cf09a000f04e2c582f32c9a00, 0x9d2427972b9dd5542a000784e155f24436001d06c3c132393c62c41512c24fd88cb114151a1412a8e03152504d77317344253248fe328985400813b845b9104186a164d000a86247, 0x46cde70402593672b4571a49600c2d0934b10f9a56e4d002d57185258011aadc1ac0806053900008dc111c0002bf8e80002bb8d0002a0d962281e13ae466d96318062000f09cb41b, 0x27800541b0f09c2a58188d07578c091f084b27b1b3a606c8c4004f0f09c3e1b0acedb3145ce7434b2998d8ac8e278003c272d06e74159d84c9a089413c00819e0a49a000112c9600, 0x76204226a8806840f63aa65f03c09800622a0d8784e159d84c9e86042ea5081089aa201a103d8ec997c0f070ce27800361e13ae09e540f93c001e1385722b734950001b0f09e849a, 0x24d4e220d800260b0a2528141a2d0e84e84d399601c2097b22486a02472ed7a9d42a000f09c2a134f17826000d8784e152784d614209800264f620c4541b0f09c2b3b430217528, 0x40231d080003aba0201e401b0002c2894a05068b46a3d0a869a74054361c9d87574ac3b3bf301e5cd22540d4105400a9541183c000982c825e6a0f872d39a8d9721b53c1c4a1b, 0x701440c001a8fa20fc030919e3612c2c0c0009cd572226c8445510678185400088b2562a001818c2212c1c44000a82c2894a05068b3b4f1783aba3f0add01a0b86c212b074741a20, 0x6833c12060004e6ab91505c44d91783a5622003a2286a1783a602a0009412cf1cba2286a1783a60250004e48d01c8940013030683124918240c00098fa6ab915018220f17475c51b, 0x110bc593035094a00587c606a1742be2262a11001cd12398a8001373022441a0c0e1ecf83b094001389049cc1c602fcbe4653324d5310614011220d062150941888003e031404a22, 0x2c2894a05068a1510070825e243507cd30312502771081800221088400131094010118806830388542616831080026050743e32350b84a170a89090428080c4d10210004c7c09, 0xf2f96139a105000140e4ec3a15639f1901e24878000b034e684ac4d07d6eb63385400060989f234337320f6c7b32e284534d3dc3e698505000062d02c000613872769e0ea74a406, 0x2db014c281200016130f0704e209d2e80a819e038d50f7b85c440003224f775aed995497465cebe90b05893e2100244f8a01000016ba02cec11263f4e566bb5f1f0ce1e0002c281c, 0x85091923e4c9d0d2c185cfc4a250002c0c135d016c81e0e09c413a1092502779e4f49a22071aa1e1785091923e4c9d0d2c185cfc4a2000058aa35490940013851d8ce997c36e1246, 0x898b00013971d8e2997c3825a322db8856000e9a823100d061ec764cbe0702a0002c0d399d08092813bcf27a4d35094a01d04046201a0c091ec250004cee8124814fc0e9dc3c3817, 0x420a858330d14e20d9079e9c0a22538580011e8c92b13711acaa5b9600400064ca48e8734ac4c02552dcb002000584c0c849ccba001f3d181444c2530056c97b0f8609949380e65b, 0x35045ef100d0a8000b09ce67425280224c819e1a822f7880684a000584e733ab2085033c35039ef0f0b894000b9c894420102d9002000581a7225baaa8f766b9a4040500e8224d28, 0x551eecd73480b0401d73210661a29bd620d9079e8c0e05132894e11744dc42f2dc1e102332324460089b88aa2f000c8de9917000266a08bde201a16000161312814a0089cce9033c, 0x5f3e8380913e6940817cb0dca3e1ba488842119400a0e8cb745a2d00020231011800160609ce4022502940102a3ddd6ccaab9a4058237bc00c0010002c0c13008940a50044e45575, 0x480b040f719868a7106c83cf4e051129c22d650b8131371444b6250004dcc4a70b810898528ba26e21796e7d11168001739ce981b22000080022d488703b3b00800260163b2040e6, 0x7d3c5901c6b09f34a06c205f3506d54844504783aa84472298c4220004c4abe730518ec81102438a07289d02230c088000b09819cc1400ce44a2a02a10f775282eaccaa04076e6c2, 0x108200a7e9301400210a0703a1e0f00016060988828019d9412c8f0e0144e91b24e8433c2692502773503a1e178509192f61291132f81d88400a6491a476f8128002614008958ebe, 0x140b0000b0304c38210a08e72055d06034110408a4d288a824526ac6b95fc76339e132f851420984a2ab014c2815000161310850473902ae8313a0d088ef3c85424d4677b0900014, 0x882941e46700900013110792223974b4e2240002c0c130a084461a08820453902ae83024934a22a2a149a9ec767c0b214a53d129442300085741d111d9327833a8a104c2515580a6, 0xf9e9444c250ad8024000182821040784e224888d032893210ece74c890767bb30cca6bf2316d80a5530a048000305042080f09c449111a065126421d9ce7bb3015742419868a62c, 0x17249fb132d8900013030902821040784e224888d03289321040055d0058500973d83e7a0c3254510261281ee0602945c258996c4a000305042080f09c449111a065126100144900, 0xc4401ec393210f76600b0866536cb80f4a225385803f1724a265b128000c14108203c2711244468194499087bb30800aba00b08482519868a6c9883641e7a7028894e1602947e26, 0x2612856c01280026060a084101e13889222340ca00aba120264c8400b09cac30c4401e25804b83e7a5113094e0600fc5c928996c0200030784e055d08428081124446819409012e5, 0x400122a0028000c1411084101e13a440a235d204f72694599082404804ec9973894661a29c401f1170118b6e1603886401000180214108203c271124446819449840058007cf4a2, 0x9d874341908055e4760800004400800002c60a072761d5d079261a0b86c212b0683a3a0d0004c281c9de74a6be9a9d832f20f00016010309c0b3a10162d33c87020f7670a0011b68, 0x6d54aa6d236834000b9cd0814000084c0c0d198d07535bc6007229c091c20270287f08d92ca3c344bc8ae0ec753439984b6820481e72054740a00098181a331a5e07580c091e6a1c, 0x205833140883a5607000040ae80a072761d5d4524a0403840220e8c010000102ba0281c9d87575250201e4c0a5f1d9e40d59aecce10000040ae80531dacd80a0717d3b0eaea2950, 0xa1269d0391b164acbc02800080129ae5d11448be9f243369140e0005811587c9c814000102ba008040004c281c9d87408199a81c14c75f3201ab35d99c080000815d0140e4ec3aba, 0x139b80e0d05245e2050004c0c0102942761c139b80e3ac00d2f17906dec1c10bf4d534e81c8d8b2565e0340002be840008dbe038008dbd03400060981002050e89cdc079a86268f0, 0x11f26d9d940041caa669c84e312981800012ac04000084c0803921f03a1848b957c09050000a04099f0353b280702e91cd398120372e561e8b7f83226fe4000c000609816761c, 0xa900df27c01075239a03b997cf504828da11273f14c650100002d98d9981efc05000080102b1d90d66c53ea0daa900df33b28008181c8a01c2ed93199a0e02000040714053a01803, 0x200002e86301002000300802050980c661f1d4d7001a1c9611ed92c810000205ce40600021f004270e0767602000040cc764359b14f013a18c3301000081302b1d90d66c53ea0da, 0x6040081ace01000040408008000202b48040004035c8080000a400800019ec06000080e78030000816039d00c000400808d401000040420]
private def chunks_0 : List Nat := c_0_0
private theorem chk_0 : checkSymLeaf 480904 260768 autsM_0 autsA_0 autsB_0 specs_0 [] 9 9 511 63 525 45 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 260768 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,3,5,4,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 243616) = true := by decide
private def ptags_1 : List Nat := [0x526710005e471000564710005e2710, 0x568710005e6710005a671000566710, 0x5e481000564810005e2810005a8710, 0x568810005e6810005a681000566810, 0x564910005e2910005a2910005a8810, 0x5a69100056691000526910005e4910, 0x569310005a891000568910005e6910, 0x564618005e2618005a2618005a9310, 0x5a66180056661800526618005e4618, 0x5a2818005a861800568618005e6618, 0x566818005e481800564818005e2818, 0x5a2918005a8818005e6818005a6818, 0x566918005e491800564918005e2918, 0x5a891800568918005e6918005a6918, 0x5e2520005a2520005a931800569318, 0x5a652000566520005e452000564520, 0x5a2720005a852000568520005e6520, 0x5a67200056672000564720005e2720, 0x5e2920005a2920005a872000568720, 0x568920005a692000566920005e4920, 0x5a2628005a932000569320005a8920, 0x526628005e462800564628005e2628, 0x568628005e6628005a662800566628, 0x564828005e2828005a2828005a8628, 0x5a68280056682800526828005e4828, 0x569328005a882800568828005e6828, 0x564730005e2730005a2730005a9328, 0x5e6730005a673000566730005e4730, 0x5a933000569330005a873000568730, 0x5a934000569340005a933800569338, 0x910620108906201005a934800569348, 0xb1062010a9062010a10620109906201, 0xa14620109946201089462010b906201, 0x9c46201094462010b9462010b146201, 0xbd062010b4862010ac462010a446201, 0x9988201089882010bd862010b546201, 0xb9882010b1882010a9882010a188201, 0x944a2010bd882010bd082010b488201, 0xb48a2010ac4a2010a44a20109c4a201, 0x9c4c2010944c2010b54a2010bd0a201, 0xbd0c2010b48c2010ac4c2010a44c201, 0xa4a220109ca22010bd4c2010b54c201, 0xb5483010bd083010b4883010bdaa201, 0x99ca301091ca301089ca3010bd88301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd4a3010b54a3010bd0a3010b48a301, 0xa44e30109c4e3010944e3010bd8a301, 0xbd0e3010b48e30109c8e3010ac4e301, 0x9ca23010bd8e3010bd4e3010b54e301, 0x9a0c4010920c4010bdaa3010a4a2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd8c4010bd0c4010b48c40109c8c401, 0xb5504010bd104010b49040109c90401, 0x924e5010bdaa4010bd904010bd50401, 0xb24e5010aa4e5010a24e50109a4e501, 0xb54e5010bd0e5010b48e5010ba4e501, 0xb49250109c925010ac525010bd8e501, 0xbd925010bd525010b5525010bd12501, 0x8a506010bdaa5010a4a250109ca2501, 0xaa506010a25060109a5060109250601, 0xa45060109c506010ba506010b250601, 0xbd506010bd1060109c906010ac50601, 0xa45260109c52601094526010bd90601, 0xb4926010a49260109c926010ac52601, 0xbd926010bd526010b5526010bd12601, 0x8a507010bdaa6010a4a260109ca2601, 0xaa507010a25070109a5070109250701, 0x9c90701094507010ba507010b250701, 0xbd507010b5507010bd107010b490701, 0xa49270109c927010a4527010bd90701, 0xbd527010b5527010bd127010b492701, 0xbdaa7010a4a270109ca27010bd92701, 0xb49280109c928010ac5280109c52801, 0xa4a280109ca28010bd528010bd12801, 0xbdaa9010a4a290109ca29010bdaa801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x22400000204000001f4000001dc, 0x574000005640000055400000334, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x61c0000060c000005fc000005ec, 0x69c00000684000006740000062c, 0x78400000774000006c4000006bc, 0x894000007bc000007ac00000794, 0x994000008b4000008a40000089c, 0xabc00000ab4000009ac000009a4, 0xaec00000adc00000acc00000ac4, 0xb2c00000b1400000b0400000af4, 0xcdc00000cd400000bb400000b34, 0xdd400000d0c00000cfc00000ce4, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xf1c00000f0c00000efc00000ef4, 0xf8400000f6400000f4c00000f34, 0xfa400000f9c]
private def c_1_0 : List Nat := [0xb80a6fb7bcd0032acc0f89674ee9d8da790e9e9ae7d99006545ccc0f896753b9e4f67c6a2232dae0e3c241a652cc0010a801de5c013a9de58012d3de540106829d3280096d34f793, 0x6572eb375ae731996607d101d032ed606a221acd0cb6ea741c198566c0195cd1a888d00f9ad88dd108cc56edcc8032b98cce68d44468094d6ee6e8db3000cadbeff3ebf4f67996, 0x65b40bc1fcb4f27b3e35b7738251b0b5dd9c006572f9b2a0ed96ad6bb40bc1fcb4f27b3e35b7738251b3b85c0e3c241a652cd801ba8862038423393c0056188501a40756fc48cf9c, 0xce6573ccc4a0bb30dc708d5dd0a1201da10753e7ce72a67854a301cc000884b6e67c0195cc1a88893cc0003e2535b15ba21198d9fd9e006567d9a9eb32781fcb674019bca9507693, 0x9e1327add9f1af3000cde71d79dcc67999996e3874288148c2f97bbe00129a003ac214680c9e9cba100331280fd00032a1f35a2188e16e884d44419a4d970003038310acf003363a, 0xcf08467054fbb44a733a0ad10a28002c96f04be882f0a031c00b204b801ac97076880082cab118a36128e4759c7722b2e2e07036539e004e510a0116700055cc66401950fa0b2d7c, 0xbf5bee17dbd878602878db4016cb6db95cae0029d501dd18012e13ca930604b56d3400979cd34624c40a5c0195262052831416652ea1d128110254b8003a1c54e880195262046294, 0xbfcfb2b7e9ecf32d70bedeedba41e2e4a83b2f32eda00b6abad9a4cd9574800b66555d3e9ecf32d7fbf5bee17dbdb32dc5f25e6c3c2878e9000ad6807adc00b66555d3e9ecf32d7f, 0x8003199a483414e9a50025c27952627d4fa3d206740a3855580fa5005b69a9709e54d6b42ad3ea151a9d5ab0578005547a3d2002b098ac002da6a0f30eac00a9d5aab53005b2deae, 0x23998006605ca288660007a753b629ee793d9f4fcd5416e50e8835cfd19dd4916d29a511a58087b206b916880075b8078550125199110669c0054352cf4c004b84f2a4ca6e942aed, 0x4807a753b3da2a793d9f1a9b83577364582d23c4e88000f220e8822a1ee753b9e4f67c6a6e0d5dc2d13a414fa7332c4eb133b82e514433000d05c2e9d166dc138d5dcd9169999513, 0x9ecf8d4dc1abb85a66a34a4c62cd3a28cc0017195d6b634518001e441d104543dcea773c9ecf8d4dc1abb85b3fa089d8ad9335111546163f9a832cfd0e4466001fd2420a30010699, 0x3a6512e13ca9319a3141676f9a67f1981e197704c00551e331fc004b84f2a4c3a6534b6d41698a8273367d12ab0c87438d7293f93ccd0a8f538cd0029ce81e13cea7682441ee7854, 0xbedfa1e94a31ab4c4559b74baea1f1858ecd002baff46005eb288b7b4a01e2e3c29d06656e80e1f113543c002b0622f468b0004ce9949ca0b32f2cd6984e6644b17442b07bd99a00, 0x7415076d074001d6e8d0ba00001ca917366b664b83d2f684c4764499badb935d08a14e0c01c466200a7185ec0f32a669200b691569561e4e505460004ce99466cb43c1f790a6f57b, 0xca519036d3504ce94e4107aacc6599acbaf27552402b61c85800865a1ac039522ba1054fa8546a56ecf859067d2000401a003ac214690ca69ca160b0000395229ae6288d001e1419, 0xb7af2e12db8dcee8e81e131721f14bc9d0005587c52cc74002c6a2500719a001abb81e2c16ca42c00c99d3281366db68c810b1534d9f0f09daf3955998a4c807e821c6b0980326cd, 0x298fdae04001d0b8cd341752442740750aa90f4ea76823da2a793d9f1a9b8165801e40e1238f0aac8d011c00744ca0e88b3741a8736f4531ae12d0f8c6e2f2b98a6e8e8002ccd472, 0x5891c019335115c2b1006502780021d335a60f09cccc5078adec470064f0181b7e0a1172bb5d6e6160064ca874b6d18d5a640b703c2733225561d0e2293c162380562fe0203d60c8, 0xa8d4eb0470f1a966310f8a5290f939681e99740015d4e4107cd75633003264c22b761c611f31c8e00c9e502780a911e9eaea8d402600c984f01942a0102da60f09ccc89d111dfd7c, 0xa7d42a353ac11ccc946607916e87400326aeca53ac482af57ec161a7d42a353ac11c3c6a5984cc2e8d2d595a813592e930196168f2996c81dec00c9abb294eb120abd5fb05869f50, 0x30a7346f60024191a087802daeb70804d63a67ad884f60064c2794a720a9f5e575883d5f35542c0b3a8d86a7582399998cf7b3a18cad0090c72b67400326aeca53ac482af57ec161, 0x9cde853310064f28e82a04edb46409ab4cdc0f4e72d3c9ecfe82f66be7e86ff2a9adc3210033ca2ff808554fa00cc85fe00c9db74c1e9c9aa8c812a3d8be556794a1e24446824e0c, 0xc9bf998ffbe07e7321005b5686b7f80326e809e524331cd69a661e1e17caacf7fb5ca50f1222189a015c9c2600c9ba3292198e6a663c2aa50be5435370279f7fbfc0054be2c66600, 0xb53c01931d8f08a4470d2c01931e52800aea7d4693490064ea149003a3010682cc4e74400289fa1453aa039310004e552b801e9d000c9e51d05409bfa434658db02d98263c82600, 0xa9d4c00ce74529bb50b653e0d054f9ce0e708f00d0d5112aed3e00c9d46a2009707e5f30a8802d96dcce69e54f0064c98e800601d144a95269416a7d419cdd26b38019322d40014b, 0x7483882c8618032644af80060ce61a4d96060c03a14c3005393f07821cd9ca180a4c375e0064c96ce0016caee94f8019ce84fd395d49a811dbb0e74baab06520d4d91062c11c0193, 0x49b2d8673500601ceeb000143010db0c00e823d395c82a4d41bb0e61d4eb0612b8fa0f041833996aa103185327941e07c00742baa10e6ed390447b45a4535e5030e3b0478d7cae93, 0x1b095b2a00358000fa988cce6c47d8d9f400953e86c21623e80180c0dbc2d08c15caf360bc5d6ee160064ee7600011dd03ea5376a16ca7d80db1e382800e86a8885743e0041e08ce, 0x6edaf0047b43b2d45e75b85f5072b584e65c503ec3a194ebe800e175ad1bb8050bf03a110486d408864b7dc823210cd58c51d58400b46ee01f560509a012df7d002c0835801ac000, 0x5205710f700375be09542742b88a40032784a38002d80c4e5ac3629fd06878ba2daa8f8da4638676bc964323450064f1f6b0064f196a0064e7b620064e7961000f82d4b65a4e9550, 0x959e6900098bf6552b3cd1c00a24d959f400c9d55f2001f6031381a505aa14b6ead126cbd1bea8b51c1e285228a3bdf0b877cbdc0193c33e40195cbb760ef92f2cdd7482e3dc22a8, 0x1f02b46a349a95f23b4c26caca30064c763b0027938567c80028477b8014ea80e11c0139a758ef521050a5020a0011c7d807baba9352aa3e6af587d51cace2a40514ea80e0f8012a, 0xf8154957549f2f90002a92ae4c9654090a90fdaf1d2052c003e0526d4a56a4ab8b86883266a4f90ea4484d78e90d2200c9e7e3a0051aa52615afb3a3b0435be400e9751a14a00, 0x5580014f7c549d15a0192218a3aa58001455be3fd8e00518f814ae4152536a548c1d44923587ea43d7ca0748578731c1891002d1ba317c8007c0a4da94ac914d52c3af983414e691, 0x73aaeae001f029ee915b4c29754aaad8019397d5401939755000f7450c988c51cd2c003e053dd22a390b1d28d083854183b8233b1216aface965fbe2add6b60000474ab5b144b901, 0x528d2357cb22ac362b528ad62083414e691003118a39b58007d2163cfa7e9468504183b8ed0e5127911ded40048a8d6c3e05552ab3090b1d28d0838547704676242d8aaf97c52b3, 0x9655c42c61ac28e06e8e5b8003e6833e0251ab8002a3340c3c003e052448eb65043d02159655ddcc80c13d264f000341f26ab8007c2119b421fa08213ddd0f0041a0a73518016c3e, 0xb15a94620279cd421c4443e596eab8858c3516b2c76ce288589e009c9ec899f59b7254fb989cdf9065094470c9b7b15b2203722834108614400739ca08f659758f0b6cfb7800e620, 0x2c71f8005b0f8149123a0b2d61b15a89ec462dac7451633f1401c50cc65815cf2509e001f02940187dbb99c0e65cc4000a3989528159630df800c9e5ca2005b0f8149123a0b2d61, 0x558007c0a83d1d8f52a4c3c0030672b5f8001f02922475b20b2d61b15a89f077ec09e0ce05a4d97317e09502ad0a8e86a2d44c2a4e1b081c24add2f93c000a23a21880d0c43e1470, 0x6762b1357002ac9f54aaada60a3a23899c3149b9e635eab8014a56a20009f54aa8f8149123ad90215963f30389c162a1eab98511c4a52b2ac010f960f81552a4b1e42d02fe6dceab, 0xa887d9c31b424daf69988a44b0e382c0b25b3eb9c7e4f0053aae1c4da88b2590053934a12c55c00ab278f8149123adaaf2c1885529510fb8946a52b24400ab278f815570fb31a029, 0x5b00104c46289474a0288382eee558007c0a5111ed10f8393d9c9365cc44a9144310300e91c28560b38016289100096d351188a61c705855c361192a44003e052d89eab48c1e050f, 0xc9d96ca00c9d9aa2007893e003e052b9049f142d15a6dafc664a007a82e4f283c2f8003e0528ad10f8393d230078c0842abb4d44622957438db19afa4d6c25382f92200500382eee, 0x32f50a3717c2c440050869de1117a16dc00399ba0cbd100e5886e004228708003c49f001f02ace5ea8b92ca57b32e6cc0027c007c0a72370aeb4369c22e173ca22303a04a26cc00, 0x6ab4ca10b251263320018bc003e052888ef15f4089f0048d921f0792d9cbd66a8b9127652bc75682236c785e009c9ed053a9dcf27b40a142096dc3b1bc90bc789b94502b7088fa05, 0x48a045efc6720926cb56cc57c481a861102f0012006025a17cb7147182caeed24001b1098b82c18705a450ae053ac19819c240007c9140829444727bc6042f502d82e9377034f00f, 0x959e4f52c24002da3e4093e002f050d5a11daf8ee33443626e4047018d4016d0531dff492bd4eb0350013c7c0a83c3c5ec75720a926b0fd4df2fcac400ae2f0043e0e4f1f0294447, 0x18c106a00240d47c0a63e75a11d1d92400357893c7c0a95122a4491b52510c70ca5090007893c7c0a408d65448a4548334953da89362cb5846a000554a9321c4e28519b2f924012a, 0x1a8f9aecb4987c14a00e839dcc8291392d2c0c92400cb4987c5e3e054c4e6a10d845de350013c7c0a1a9219cd06387d04fc0f80014c70fa083e00954acf448000f8143524125041f, 0x71318624a005a4506e000bc3ea327b91cc56250006a4f2433892001787d464f1f02926d065b5c6a4939a84941d08b25e850291f44b252f391cc561a80196930f8f814a1778449400, 0x3e9b88085118005e1f518f8156829882d66e28d113653000f8141fb4235146e298007c0a0f8bce6a11a87422c97794c367d1192834503f94000351787d463e055a2584a1da0a886e, 0x2aec4400118d45e1f5193c7c0aa4101043b8e8897b1e36088002f398f8141f50940a61a7793e902351da0dc51632146267af39480001f0283e2f39a84a0530e0d547681008ed683, 0x414b55ce934badc0e4329106129400387600248d45e1f518f815682792a9022aa5a4dd55634c06229574121d5f36c6444000f8f8144925089404fa40d5048a1d8716d1d42a257a3a, 0x50015d4e414b65d2f994d26ab26dc1540170e3b934a80685076406c90c520f40a308a4c1bc8234760a0029c8296aba2929228a01c7869a010a4321800d2eb2b995e4cc26100014e, 0xb653f46154b888000ac060690f7a5d5305550fcc03da60f8002780a4a6ea5445107c000a0984c0049053c41400248d45e1f5193c7c0a11080476baa55660aea257d37193646c2948, 0x44a844e350007c4423b58be9822000284654cb586c53e8e9a85eb1a50bc000a90b5c5e047b0bc00d790df0565f84b4a5127231de262f000283da6a7db46223000283e32b587b4c51, 0x4c1422b58807651b1a8a1ab31f2819a1850bb8ba0d7aca4be0f4e8f80013055ac403b59d8d4447a59d0b4a10e06910ef1a041b313011d6303e0002ac6a21ab343824440ec0139, 0x305d42891e1c86eda1b80214d9349a1d665219ec79a02a96df79f6b0393c854987112a1138f0012d970f25fa09815486000982ac76b10288e86f50870121a4442db43485364c440, 0x74b65f4171f000274e4d2a1401f1b9a1ee170a45c043e0053936a234159d4370008a6037aa55444000988ac76b100eca23e202819a370322576391b800260ab58807651b1a8940cd, 0x550f8000a09d38e8a12c871d2fa0a000274e500159a1ca226c0a000504e9ca05757d041f54285345d1f0190030139f880f702c90280ba210994050004e9c9e7d294800009d39403e, 0x50264b41000028274e415a2d2aeaa55665349b4dc3f5f029d142144c8dcb4f70d3bc21296a0a47ca5723ac614d4fa15860500028265a3a0f9d65730c06494d1f000143f1e9f67024, 0x203c9ca6520bb9ae4e110029a3120000154e410795c6a86b390149a9d6166660e861345d34a91b207ab3e62a611483e4e3e0002a9c820f8161ace182cd00100ea85345d02800154e, 0x2180014135710532b335280e95761824369f6d3acd041000282699081a4cc9a8186e88da80b6ce24100552aa239808c000a0f88a9cae41014cc6a0f43566ce400f9325a34a41341b, 0x2ebb966066c9a050eb871942400a720a5b2e22cbc87a035cca69059a8dc380d4d1a4d02875ca4ca28000a01c85140029c8296914b2433583d984300539052d57115286bab8703aa9, 0x178cc08f61780014129ca0b2d61b143659244b8548ea2354f850000508d5c12a7436586aafba12ed61429c2a0c9204800140c83ddc280002846ae670c08080091043a181f2853414, 0x143385f03109158ead1d8a00013a52d2a06d88c7e3c7622800260a14339a4129ca09d0976bb585ea21d91ca2ad0a886124601b6e40433a280300f918bc00a16782436426d10c000a, 0x51a80520a81ac06941180046450b0580013110a3002f0b1172d6bb0882c547784fc5541a1ca24e77110001554aacc03da6228002780a4b8aa5447e8bc00131104a7282b5881e02a, 0xafaa9a84a4a09540c80e1492c4e00541bae81b136544a0031588bf1d1240081435288c009ca288ebd0147e3c75228001454114e72c8ab091ec53e3508e22de05ca4186199a185000, 0x13802c6a14789a5d2f982b888804989c4c00b1aa1428f4165c74274991176263b09800271c40a3e26012f44c001c12e2c38000882c459ca288e2805ca4184615b1588af248e85c61, 0x1c00014169cb15883a17146206f032806000054e46a1d442804827000282d39288983888500904c00b1a3d42263f211132e97cc15c444024cba272e109fad718132582600399c430, 0xb11695506eba09b24240e000220b11451394513a2309afbdda42613b1860d6a55409add1380026169cc25ee261808466381800014169cc25ef2c619d1401c03062203c6c83cca9d, 0x170d84aee0e80014220b116728a2389c04c1afb4870d6592b07a51630a248484b80c3a741e280be0f93874000a0b4e4e8725037c0c181e0f0001305284861d10d8140b52d0740022, 0x8170c1c000441622ce5144713809835f561458cb2690f470d60e8f1bb1c2fd2e4f24328b9c6880c07400133680d283c000882c459ca288e2701306bed21c3598c1d198558894, 0x400fc369b6d0200a000ed39042f09048000a1105a728a140746a1c44280481d000882d394511c4e02228a18cc1af87416389487c182b4bb11543ca51283a00170f128dd1297de63c, 0x60ba4e1b0004d7f5bae5742a3279318520c1749c360009d395d49a954eb0477b88eb35dad572b61200331e4e80400014220ed395c820907c0a3e35079330d59b04b4696724134ac, 0x532ba9352a9d61041e303e1166100804001305538249b57526a553ac511243d33299041e3506d4fa33e23468320ec8e146003be2ac8b0d800580f7c074000a0f5643603ab0c5e429, 0x8cd58061b0064e8c120004c1466a7526a4085754eb0820926e8892530f436010eb464e3f14a65615603804000a0299a9d49a9021041e571a9666407a643a00098283666095393744, 0xa82503a0c45a9df807964283201000280a013353a9352042083c1b4ba525812670a5012720838360005004cd4ea4d4810ae352083b271484aacfc9606d4e1903c283600051006215, 0x41006d06e572b5f95f8c87800050382c194e41006d06e570bc712674100621556c66be1d0004c034e5126e881b0004c034e23a61f4070002a9d49412b8cc1ea954eb0080086cc2f9, 0x771941d290b800166834bacb05b50be0340c80a50981e0004c0a07065390401b41b95cfa058743ef70415df35036b543c215fd7d00275b0402810003ac4427002a96a3d110000b4e, 0xda0dd695707dee9708a390029afb38110e8c9b42e00028296c745084434ef088000a1303d390401b41b820e9752946e690eadd6a850f85c40100064c2e17001a0d2eb058794017, 0xda0dd2c67200820e0a061dc1400014361003d390401b41b95cf70885e12800100ebf200b8000a130801e9c8200da0dd690585c5e387825e8926738a4c2c65788020000284e9c82, 0x4ab7286ce0b8002c01b1058001600d842c00038432c16000164f283c05000079c84000010b01c0005a72b90401b41b80e1b0805c5e1474100629756856bf098d8080200028be9c82, 0xc03c00100381406f03c03c040d6dc823888318b458c6170da24d93b03400160801c140145288593e441a81ee10c03c01937f0600001028402c0a2f11f469c512493d3e9f8f4d541, 0x1000260756b5c436b112dc1a000b4f81e6b04800020508050bc030683d44028e0242b23010000e1000c823819440d968c2a517c732144b0144260482400050b028025e9f1a9c25f, 0x1b4a8340000850be2e6e8546d230d000200123d4006cc1800c0007098358ac41d2dd6a560c8000e13105ac1a0002840021303850bc17014242b2c818268e3b6703694dd5cd4042ba, 0x6a288a470c80cd42307b7aa05690bacbe020001c200a4500c6a1c44280480300004260702840148a23914285e28acd8cb7af88558030d2201c1c0328560741fb2006000d3c81015, 0x3036d6f0150080013038042005012288e0b1c031e1260ab60ac0303179d8082bae042c4248944d60799900c0009b99d6482b8200c0005004a8187580c000503840141300850bc02, 0x19921c808000141401098080d0c781b0101957978a8567625e4ce73081800050084c0cf0861b00446108ade40819c8890d82f159cc08000400e064511c16060001ed62a030000e02, 0x4000041f030000a01098400e0223018285e0402e5903048868e3bb5b396eac1100800010381828080b8088c97a2bf416000281c021303050bc0223034324510a52955075b74ac97, 0x9527d1d0484808d77b0100016050040e109f4ccbe14158310e09000180e10010048c054a29a94dda853c76112881400010304c2007010173221512ac0a000080820071da882251, 0x484c085411c25b05601bacc203000080e10a58240005039140a00030408e08000142007450180004068140006008200a977401242040005802089f0140921875400a000b018200a, 0x1808020a1200400020384110020000820035000c00020307004000081c14031a808000200944020001808200608808000a008181005]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 946323 243616 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 436 38 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 243616 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,6,5]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 915060) = true := by decide
private def ptags_2 : List Nat := [0x5e471000524710004e4710005e2710, 0x5e8710005a87100056871000526710, 0x4e4810005e2810005ea710005aa710, 0x5a681000526810005e481000524810, 0x5aa810005e8810005a881000568810, 0x5e491000524910005e2910005ea810, 0x5e8910005a89100056891000526910, 0x5e921000527210005ea910005aa910, 0x562618005eb410005ab410005a9310, 0x524618004e4618005e2618005a2618, 0x568618005a661800526618005e4618, 0x5ea618005aa618005e8618005a8618, 0x4e4818005e2818005a281800562818, 0x56881800526818005e481800524818, 0x5ea818005aa818005e8818005a8818, 0x524918005e2918005a291800562918, 0x568918005a691800526918005e4918, 0x5ab118005ea918005aa918005e8918, 0x5a9318005e921800527218005eb118, 0x5a252000562520005eb418005ab418, 0x5a6520005e4520004e4520005e2520, 0x5a272000562720005e8520005a8520, 0x568720005a6720005e4720005e2720, 0x5e2920005a292000562920005e8720, 0x526920005e492000524920004e4920, 0x5ea920005e892000568920005a6920, 0x5e922000527220005eb120005ab120, 0x5e2628005a262800562628005a9320, 0x526628005e462800524628004e4628, 0x5aa628005e862800568628005a6628, 0x5e2828005a282800562828005ea628, 0x5a882800568828005e482800524828, 0x5ab128005ea828005aa828005e8828, 0x5a9328005e922800527228005eb128, 0x5a273000562730005eb428005ab428, 0x5e473000524730004e4730005e2730, 0x5e8730005a87300056873000526730, 0x5eb130005ab130005ea730005aa730, 0x5ab430005a9330005e923000527230, 0x5e9238005eb138005ab138005eb430, 0x5ab140005eb438005ab438005a9338, 0x5ab440005a9340005e9240005eb140, 0x527248005eb148005ab148005eb440, 0x5eb448005ab448005a9348005e9248, 0xb1062010a9062010a10620108906201, 0xa14620109946201089462010b906201, 0x94462010b9462010b1462010a946201, 0xbcc62010b4862010a44620109c46201, 0xa9882010a188201089882010bd86201, 0xb4882010ac882010b9882010b188201, 0x9c4a2010944a2010bd882010bcc8201, 0xacca2010b48a2010ac8a2010a44a201, 0x9c4c2010944c2010bd8a2010bcca201, 0xbd8c2010bccc2010ac8c2010a44c201, 0xbcc83010acc83010b4883010ac88301, 0xa9ca3010a1ca301091ca3010bd88301, 0xbcca3010ac8a3010b9ca3010b1ca301, 0xa44e30109c4e3010944e3010bd8a301, 0xbd8e3010acce3010b48e3010ac8e301, 0xb20c4010aa0c4010a20c4010920c401, 0xac904010bd8c4010ac8c4010ba0c401, 0x8a4e5010bd904010bcd04010acd0401, 0xb24e5010aa4e5010a24e5010924e501, 0x9c525010bd8e5010ac8e5010ba4e501, 0xacd25010b4925010ac925010a452501, 0x925060108a506010bd925010bcd2501, 0xb2506010aa506010a25060109a50601, 0xa45060109c50601094506010ba50601, 0x9c52601094526010bcd06010ac90601, 0xacd26010b4926010ac926010a452601, 0x9a50701092507010bd926010bcd2601, 0xba507010b2507010aa507010a250701, 0xacd07010ac907010a45070109450701, 0xac9270109c52701094527010bd90701, 0x94528010bd927010bcd27010acd2701, 0xb4928010ac928010a45280109c52801, 0x40bd928010bcd28010acd2801, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x1dc000001d4000001cc000001c4, 0x5540000033400000204000001f4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x774000005e4000005dc000005d4, 0x7bc000007ac0000079400000784, 0x8ac000008a40000089c00000894, 0x8dc000008c4000008bc000008b4, 0x90c00000904000008f4000008ec, 0xabc00000ab40000099400000914, 0xbb400000aec00000adc00000ac4, 0xcec00000ce400000cdc00000cd4, 0xd2c00000d1400000d0c00000cfc, 0xd8c00000d7c00000d6400000d44, 0xdec00000de400000dd400000d9c, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c, 0xf3c00000f2c00000f1c00000f04, 0xf9c00000f7c00000f6400000f54, 0xfbc00000fb4]
private def c_2_0 : List Nat := [0xb355a974d2ccf5fb209f296a6cba7d42a33fa9540007e29bd2a600a054ea960b9058020b28965fa16002d58c2605802f1720082e4001001807e165a858014aacc1f38009a54d639b, 0x76966ad73aadd4a3765dddc4c3386bd0013435059fb2028d56ad5caed44fc8729b35daf439a0ea4aa1f17df6b44588988ed004ae348ca9002becba8802686a9acd82d37b2ce67755, 0xbaddaee7a18b8340009a4d66d3705e789e695c92092ddcf80269359b4df3ac4cf002699c0b1aaa15a7a3b4b356b9d56eb76bbe75dec43d0c414e0a8000dc2459b80159d004d02d5a, 0x5e8ab823aeb36a287d180166c412688005e2bc79f6834180269359b05a6f389d685fb203e4f2ef73bb5d742009a4d66d3705e7c15a08f17b3aefd080269359b4dc2c0a0ac351b73, 0x199e6670653a01ed247d1500ad12a0014aa499bdcbfa5004d02da1aad59fb2041e8ecb66528cddeb5d2354262011bba14cb63accfc621ecbcfc004e27634f32fe9001340b556ad5a, 0x4d02d55ab235e20b4f978d31e7dbcd528c12b85688244c7d9a1b0447436009a05acb66d2c78a85e2a0026816b2d9b4aef2a691aa54004d1df1ed22a87ab37008c34225ab1a14ca, 0x2d42cef8f209c4a745a7acaecb30c87d1f7b00269359b05aad73aadd66e70bb3c6ee7c53802689f0555b3d5541002699c0b5434355ab1f93e5405a35e21bd1055df1e4baaa3425, 0x9a67c9e0a7dbd800b59a059ed9e413ef4d56b9d56ea7abbdd904009a05b4765b329548f72c17e3fa60023744f10ae8c01349acd82ce253d427966b2e8e7538cf0014aa47bc94b150, 0x2180148a81dc8a20b92e08c28b2628b6ea00ce05a6825558fcc0b5411a5ece25395d071e7dbc5ee4f451e550cd0e080470a6b2684a009a1a42cf6aa86ead654fd9a3ca5523ddec00, 0x2d90afb5aac68342a1d10d2576ed14870b2e354382011c299cd3099cde375002713af32e0016cb1a0d0a874442becaf4534dd5e0f73e2a6451051171249b16c7e30d45910c0ae7, 0xa2a2eea0088354279e005dc2cb658e7924be49000b82c49270a05f59c31f89e04c89743949000382309b123a92cf001dec40addc0085385d9aa9d4d459a6180c00040236734ce776, 0x1e2e42ac63b8b970df032e000165b2c68342a1d116ae2bac80f9a6cf692ee5e34c2dba43218024085a29c10752bbaa916fbd30002cb642ad56341a150e88ab7ddd430f13e5dd259e, 0x22c774c0085aa478b87dae42ac64d0ba2cbe5681a3ab8002d9624f425dd88d2630885cbe5c0002cb658a1524ab2f691de3c5c38124000b2d8f88558bed710bd2274b8c634a492400, 0x7193d08b37fb4812e30052e9b4b002ac2d108552e9aa556cbc6d4f5e6a4014545ea0011e7daa54a6e8869c00430b2d962927eaad709d2e318a0697f9634ca28f0f02ab3d3001d03a, 0x58d068543a23f556e385aa5dd0ad4ab48b5aa2c597d5c0e5758c295e07ebec9689c4c91887001faabd310c2cb658d068543a269f50d5d4aa426a6634bc60415e07e9ed16a52e1c71, 0x429f07918513ef50d588679023a6337c60065ca04007c4285954ab95d36219e408e98cdf18289c0a200514e152a680216ef2f460007c42aa479105c9c02ac61e0033825d310c2cb6, 0xb2d90a700c3edaa95852b48b02439cdbf16030c17218003c42cb11cc6150117bb10d295000596cb1182e40c2265140beba7e2553d0c740e47200ce09486165b2c68342a1d134d0e, 0x11b4a1c000b46150f7929a4b0c4a2845aaba0006156f10b2d962ee852b48abe0e21c61188b0a5781f649b4d6f76d0ed0e002a93d08b3690890e007dae40c226fb29a4552a80156f1, 0x5e07c40c903940be697e311e4582d985d1290301c00207bb2950228eb100e0327ba9723b03801e320218596cb1a0d0a87440c21d7498183561cf70932840bc698a43000281a56622, 0xb79d014383d5a2dd6ab620400fb700e0891d1c001886927b75724d3a00134945f3a1be8d3bb4c3e206a344e861002368a5b006702c255b2c48681903c556184d0b93b165f46082ad, 0x9417888b33a001008442aea3c7a3fc410000552ae0cba00059aafbbb2a95733831ed0110400002cb658b10e85e27ba1f69f3a0002cb658d068543a216eca944d2763061172d5a771, 0x623484529000c12ce06493dd4005a859aaf1552acbd33403bc609664a0000e059a110a226932401a554441000078a042cb658d068543a216daa081008d78d3480a4e8964037df440, 0xa150e885b40b5501184b69cbc870988046ee5e34d8e90149ae46f56e0d068005aba90e0054a962080000596cb1a0d0a87447896d02d53a2d500ea8c4a5f69543c434a740013d0885, 0xcf04c102011c60f8ee852f038811b12dd09fd3aa8bcba639ecc530310002c346308178b18c08c10b640c793ee8253717a6d358859081002a8bcba8d2cca02f6ea0400740b2d96341, 0x3d2a42b225982058be03801460a742cc589500462eea9529789efb4fa8e4481000d18c740b2d96341a150e8862a2a7d03772f13df6620025f4eaa55c6902001a318e8165b2c5aa80, 0x8eba178c759900885a942e800165f354589c59c682aaa8f2e80096503986d2191a9540000b3a0963a5e53e454b4b003381612ad962073a0d18c6240e90b8ab2817cd2fc2c255f71e, 0x7e9668a6a5d28d2cbb05255aa13103b98e6c4b0002cb658d068543a2180a2fd2cd14d4a05dae93ad5d384c10238eba166445d0002cb658d068543a2180a2fd2cd14d4ba098204023, 0xa0d0a874430145fa59a29a9765d7412c9ce66c968b40028aecc0fd35058ba9477355d51862044ba000b2c4c0b628bf4b26a4b462eea952aee44a051a5800165b2c68342a1d10c051, 0x2505840046aa7630c40514870db42135ca52001285c9d4d149c8853bbedc0fa2214801183fbe881167c978a4f2290010cfe3d1fe447f000b896d55e08146005e398085d000596cb1, 0x1c800c0512cbf4ba00a2d1e9225006702c2558ada8342a1d100e6035145fa59a2a5a1a5a2902128d5038002c5d5b2c68342a1d128ae8519297a5269a69aa2310acc9ae55a140a400, 0x2e8f1565e94becae9e6208994502fbf0bc000b2c56c5d630f156434e8c031a72ba79662265140befc2f00086165b2c68342a1d11fb20429f1243c8c28b4fa8883573c391e00072c6, 0x2e8f0bc3a5f07125a609c28bc000b0e97c205e10de21814a74fe920008046d63f800863a788605c3a000f08645d30ea143a0005962b62e8f086c62f2f88a2e0c428745e0005962b6, 0x66870ff0a4d06c00074927d44a3d09511a1bd1c79551a78ddd2e1b0001d24ab1fa09eca3002d4163f2a288001658ada8342a1d104a5d2f1d0686263204b8502f961f8920005962b6, 0x451dd38b28d0b07c5f59b816809760240007494d03660ad3b4a80003a4a69359b058375653d566fa1058fd46e20d8000e929a058367e558fd6ae2411a4ae837bbee3cf15413d1479, 0x1d25340d9a8c0167ec80a355ab152cb6652d4d963304c607c9e8f2a87ab370228f2cd8d07c44c06bb045609004add83e1f00268609005acb6619bf4a26a52d4d977710335aa56, 0x5a3b9122d49b7c5a009fb647a0004e1ab36583d9ed35b6161f115caf5459ad5390ac0009ace19a7710d801fb20a9a942c000385925349acd8366035024b356aacdde9a2cee823009, 0x701f40cdf168024a584f3c1c0782a00176c1299227ed91f000135983e19846ac3e20b365b3da6b75caf5442d359b4e6773d9f0c54aa459c94b09e783807a53319b2262b1188822d2, 0x9fb685a0004e1ab2c2350b5df07c3e20b365b3da6b75caf5442d8fc8e4b2995cb65f31359b4e6773d9f627158bc6634443e248cc7a53319b1a58e89e64a8325f92c539a6c270f0ee, 0xacb08d565adc1f0f88b3966b969af5aea36cb6dc02c1b158b43915809c82c0004e1ab36583d9ed36bb65b6e01b15e1f10c29acda733b9ecfab75caf544b26a16acc90495dbb0a658, 0xf361e0fa5f285d72415041ae16002cd92231f001c0fb238f40009c356584165b1440f41a150e88252c8b5fa6a83bfcf72578295de9c8a99d5ab0774bd4c3200140b0ff168001386, 0x1ead5ba1e26af8fe204d339e67249be8a60004e1ab2c28393cf4ef19001f71e3d0a80009c35658507039a82cb6a0d08a343a2094b2fd710b4649e1e9e9df1e5811e2ab34ea70ec3e, 0x57951c0583dc305eb410b51a0751780013598381f0cc2b2da6cf41a150e88254f0a8a6580b2110a32831715f152a0000e09c3565856583da6cf41a150e88254f1602cb08a97064e0, 0x62199dc542c058f8f17bdd824ca0900013598381f0cc2b2da6cf41a150e88254f0aa2aaf6a950a61617c18f92078a1eec2f00026b3866ac1c0ec2b2da6cf41a150e88254f0aa2a1a, 0x6e8bc0009acc1c0f8661596d367a0d0a874412a7854532c05a2ad5578685ec4333b824fd831edeea55304e232363240240004d660e07c330acb69b3d068543a20953c2a8ab54342f, 0x298023efc3d938000704e1ab2c2b2c1ed367a0d0a874412858b09e1514ca8e0091705ebe2b138d81200080107f11af19c283937cd8000b0270cb563138c24e003f6407c2b0009c4d, 0x68000e09c3565856583da6cf41a150e88250b14d6ac64e8b8c3502b3bc7a57298000e09c3565856583da6cf41a150e88250b08046bc69b39729a141c9e2df3e021fae21691d705c, 0x180001359838489c07c330acb69b3d068543a2094a71557bed3e560e0341a000b3196a09ac94e2a07c330acb07b4d9e8342a1d104ab01eab48a9f89c0aa02939c2e5ebc18034aaee, 0xb4d9e8342a1d104a0d5f3546038778b0a6e04f834000704e1ab2c2b2c1ed367a0d0a874412858b89d16bc4f853000581386acb0a0f5052a7de2384a0e0001604e1ab2c23495c5ee0, 0x15d6d84f8ae57aa2863940199150c834001604e1ab2c2b2c1c0f69b3d068543a2094244e0693d088519385fe9f152bc8d151f170ecbe7d131d6db4899628070001c1386acb0acb07, 0xacc1eb7656101df0b6ae59ebd6ba8db2db700d8ac1b010906629003881c000704d660f865b596cf6bb65b6e01badb09f15caf54598d4388480009c301d6d5983d96cf6bb65b6e01b, 0xb1d88bc620c8001a09b030958ae0cb517a12212f0401638b44a2736305800f98180d08df8122034d00b0001b606a2f44e12000266f60614d66c0d0001ec0c2aad62ad57048001386, 0xbb3c4320004d81841b28b4a0a845841052005ab18521b00069322104d81845d0c83c36c6651cca0d20c80038139906c0009b030a29092e83c329a63464381a00026c0c22ed92c310, 0x5e0803e176a238565948318560006824bd2a83ac055024f2110aff158001a09b030832d438adc4ebc10344a273630640009c9d8185920f88434710cc1f1f915e0a43856829650a7c, 0x740143f2a8c820b43410800c01c0d87c0009b03081b41a150e88250fb517a127353c068e7449e3837a5c88340004d818419158483e210d33d085067314467514864001906d8184de, 0xd2f0242173815d04b141001e8e933e6361f388d5c92228958c40500036c0160c869781210b9c0ae81402585148487c1f1991158c46a28968a40f00036c0160c86978126109c9514, 0xab81c00079a014461cd1004d40faad62ad5700803439fc795b200f00581840d02b4c401789c2012b5630d0bc3a1e3a156038b3993a360c01400922d258c10d048001a09b03082c19, 0x56c582c00a02d96341a150e88053f870dc984bea1f71a578480005a02d96341a150e89452e978c4343a319021cd203c00059a004166ad10880e515db484c6f6c0040007aa556b156, 0x582b4ce1794bbd89021e8440cee6f9c80c00a02d96341a150e886ed40f42e0002d016cb1a0d0a8744a28482cc62896576fd582b62c6ed40f42400a02d96341a150e885b38261fab0, 0x58ada8342a1d100c1c089b93097d43ee34af03000382302d016cb1a0d0a8744a2b10ae4f7dabccc112d9b21aee0984400fda6844001202d016cb1a0d0a8744a286cd4512caedfa4b, 0x1a3180881748b01e00a02f29eb658d068543a251422052e978c4744f8d18c0440ba458060052a994e028000a01a02c56d41a103c0d435e53e894508d2a994e008029146088000b40, 0xd017c066a83e0ebc5b2c424042b2b48b1371268a2f10200003405f019aa0f83af16c9f020a9d2440200003405f2d94a7c07048ace222848009f0248c2400a02f16cb12e978e89f, 0xb601001405b2c68342a1d1002be5e53c0d656a8104ae602d2ed16ab65badf714ca3da90f910086ee70100003405f019aab65883e0e04091145c56631640800a02d962b55d9442400, 0x11297a405b2c5aa2869dc62708b783008054dc5d545f574c5e0a40200003405f00880d51444d6cd3b8dbc084a5ec20184b09039631284a755d188b29161330280281655b5a2dd6a, 0x86ddc18002795dc00e001bb502c7003001405b2c68342a1d128a5d2f1893e74409b858e00300280b658d068543a20128a1100af8044b09528ba5e3127ce82a40ac348050050002be, 0xc160f080c6183db86b321b65ac81784028f04b808000ebbacddedb359b59014783dd186f28965fe1400144b2e20780280b658d068543a20128a015f0089612200a02c0c8b111600e, 0xbdde4d4513015809184c6761abb198100172b9dd01b3403dfafb7bbc980ac6ad11454ba086aec4c040000680b15b50684bea1d10044b2012825855e8128a05bc81af92cbedff0181, 0x2b541610b03000040d05cd00f359b4e2753c4fa3454f1225dc1c06004d00e0d3709116e002802680706dcae77eba5f6f7790202d4fa1558fc54e2cf8280800b95cee80d9a01efd7d, 0x38366b369c4ea780a2b541610b05000040d0580408065901668079acda713a9e27d1a2a7899aee0a0000a680706cd66d389d4f00a062c83cac45030000534038366b369c4ea7806, 0xa0d0a87445f018140b0500337403608c9ec40580280c65a9845c0a0066c02593152a2a1103003360e703bcf4020000405349a8340f369c4e8093c032c81459339580200010100b34, 0x9653e2a010168141a150e88062e274a0692c3c5c24e3e2a88d0ea53817c113b131f4db75a44cb1401003369f1500814502c3849c4601003369f011645e0a24125ba0a0066cb340, 0x1eb802431030000256052af0c6802ac41e1723c55669c4e879b0220eaf89c4b4f3647ae9319da26fa4782c0001152780d0b45816c0c22f1462a2d7fa71e07b050014aa492818019b, 0x500152a87b818019b011580d50053be30692795c1d861e8bdc4b56e9f090f15f1c2ec02000073602030168141a117a874aa20462a5c4e8b5e27c05000ac0a3402ddec43d0183c9e, 0x54aa24af0460180002bc5e40d7a050180134038366b369c4ea79a18c2aea02a4f8280001cd80af05e83cb80cef070bd7c0a05b896a7009bc40c00cdc2dde470702c00fd901c026c6, 0x3014bd07059441efd0b8180001cd81804052f41cdc8b7025d312ebc3c58cf309940b0be709341600cd8040406281a4b02d77bf0a25f83cb8e0a978818019b008080c6a2ebbe0f2e, 0xbc02c190797235e2c6bb84cd20e5f0bc1600cd82c0c591a1d18c810600336062c82cc45c28160befc05800039b0327cb202bc41e5c6e4c25dc0f1633cc26502c2f9c24d058033602, 0x53c4309a69c5806417300c019b015c80941a150e8945d32001400cd80808343a31902060066c0572025068543a20968b07a5014019b015e2f2062c82c0b7a050080001cd818b202, 0x1ca140200030140602022774cf10500336050180ae404a0d0a8744128d0e8626317139a4281a4beab4ac31411ebab942a3b59818019b015c80941a150e89458c018783a21aad7ce8, 0x39b03804019b015c80941a150e8945128140260049a8a2967ec34a4084a3540200cd8040a02b90128342a1d104a03030f0744355af8150a0c04f4ee3]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 480904 915060 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 299 64 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 915060 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 890528) = true := by decide
private def ptags_3 : List Nat := [0x5e471000564710005e27100c01728b, 0x5e871000568710005a671000526710, 0x526810005e481000564810005e2810, 0x5e2910005e881000568810005a6810, 0x5a691000526910005e491000564910, 0x5eb410005eb210005e891000568910, 0x5e461800564618005e2618005a2618, 0x5e861800568618005a661800526618, 0x5e481800564818005e2818005a2818, 0x5e881800568818005a681800526818, 0x5e491800564918005e2918005a2918, 0x5e891800568918005a691800526918, 0x5e2520005a2520005eb418005eb218, 0x56852000526520005e452000564520, 0x564720005e2720005a2720005e8520, 0x5e87200056872000526720005e4720, 0x5e492000564920005e2920005a2920, 0x5eb220005e89200056892000526920, 0x564628005e2628005a2628005eb420, 0x568628005a662800526628005e4628, 0x564828005e2828005a2828005e8628, 0x5e8828005a682800526828005e4828, 0x5e2730005a2730005eb428005eb228, 0x5a673000526730005e473000564730, 0x5eb238005eb430005eb230005e8730, 0x5eb248005eb440005eb240005eb438, 0xa1062010910620108906201005eb448, 0x89462010b9062010b1062010a906201, 0x94462010b9462010b14620109146201, 0xb5462010bcc62010ac462010a446201, 0xb9882010a9882010a18820109188201, 0xbd882010b5482010bcc82010b488201, 0xb48a2010ac4a2010a44a2010944a201, 0xbd8a2010b54a2010b50a2010bcca201, 0xac4c2010a44c20109c4c2010944c201, 0xace22010a4a220109ca22010bccc201, 0xb5083010bcc83010b4883010a488301, 0xa1ca301091ca3010bd883010b548301, 0xb48a3010b9ca3010b1ca3010a9ca301, 0xbd8a3010b54a3010b50a3010bcca301, 0xbcce3010b48e3010ac4e3010a44e301, 0x9ca23010bd8e3010b54e3010b50e301, 0x920c4010b5243010ace23010a4a2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd8c4010b54c4010b50c4010b48c401, 0xbcd04010b4904010a49040109c90401, 0x8a4e5010b5244010bd904010b550401, 0xb24e5010aa4e5010a24e5010924e501, 0xb50e5010bcce5010b48e5010ba4e501, 0xac525010a4525010bd8e5010b54e501, 0xbcd25010acd25010a49250109c92501, 0x9ca25010bd925010b5525010b512501, 0x8a506010b5245010ace25010a4a2501, 0xb2506010aa506010a25060109250601, 0xa4906010ac506010a4506010ba50601, 0xa452601094526010bd906010b550601, 0xbcd26010a49260109c926010ac52601, 0xace26010a4a260109ca26010bd92601, 0xa2507010925070108a507010b524601, 0x9c9070109c507010ba507010aa50701, 0xbcd07010acd07010b4907010a490701, 0xb4927010a4927010b5507010b510701, 0xa4a27010bd927010b5527010acd2701, 0xbcd28010ac528010a4528010b524701, 0xace28010a4a280109ca28010bd92801, 0xace29010a4a290109ca29010b524801, 0x240000000c000000040b524901, 0x6c0000005c0000004400000034, 0xb40000009c0000009400000084, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x204000001f4000001dc000001d4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x774000005fc000005ec000005e4, 0x7bc000007ac0000079400000784, 0x8ac000008a40000089c00000894, 0x8dc000008c4000008bc000008b4, 0x90c00000904000008f4000008ec, 0x9ac000009a40000099400000914, 0xacc00000ac400000abc00000ab4, 0xb0400000af400000aec00000adc, 0xbd400000bcc00000bc400000bb4, 0xc2c00000c1c00000c0400000bec, 0xcec00000ce400000cdc00000cd4, 0xd2c00000d1400000d0c00000cfc, 0xd8400000d7c00000d6400000d44, 0xdf400000dec00000de400000dd4, 0xe4c00000e3c00000e2400000e0c, 0xefc00000ef400000e6400000e5c, 0xf1c00000f1400000f0c00000f04, 0xf4400000f3c00000f3400000f2c, 0xf7400000f6400000f5400000f4c, 0xf9c00000f8c00000f8400000f7c, 0xfa4]
private def c_3_0 : List Nat := [0x8bcf00002a6ca80002b54a40002b9c5800029e040010a0482400023502401299c52812021d970f8020000a9402005a6712a94c5b0c09379f03409005a6aa09083b812001a1098386, 0xc380012311655182181ddcf0e00379f0397300552aa1bb5000048caa8000476aa000048fa9800048ea800005399c800132094caad7509e52aa319a9c6aa91f8ed3400028c5280002, 0x48240000244a240187c405eab6a5637dce0b0918db3870061f106fb99f062ac6fb9ea80a0898daf8800024683b39b04590723aec7433636200009a854cf36a0c5cc6873c3c1a0e13, 0x734e0a52c4800048a4500012109dce67589b505c30000b862a617000269a109dce6758744b7dce1748552aa311587cc7083ae20260f29bb13608c480160d92262000023a9d40002, 0xc4b84c7883e14c76c1450002444161bf120004860213b9ccea9b731a0ece6c1188b20d07348c08ee13a84ea08a42e249cad2b039da0303badfa241d3d164604500130074cbb4980a, 0x78e30009b398131600049ccde34c50001253258d16187000262d20a6862f51ebc472eb1a9e52a328a00024213b9cce8308aaa0c4e66f1a06000090c534213b9cceb0e8a44b7dce11, 0x7687cc8e97e96db80007821d82fc63720a640f938a4bf3db4c6adc00026a8314d8ecb8b09362c17276aab2502bc61d71a1f6b9ecce3578afccb8e00371d2272dbb5fa65c68001e08, 0x6bafc4664c637000099e52a331a8dd5063874d8ecb8b0c52431d533c83c10ec0b04dc8cc6e2609ce9569286ea0498783c00048c715874d8ecb8b007821d8164804d98e417b7046d7, 0xc604856d733c15e25232b3d7e415a16d84355b0e10c0d782d47c1e00024629bc554c1e087605826e466371302f6b88f1905321497ef967b4d8806208d4fa7d0003c10ec272b48c38, 0x71904c6ba401498c5b58acd6b5006819e8b10049a4f281aa6406077bad400301038d0c00048ecb87c3e800133ca5466351b8e47a4323c3a42a831c526c765c58078367b3ee2c16eb, 0x60dccf82c6a8910c75588556aba5b14aa0c60516daee93187800ba401481ac67a0196c00048e866c65a80013870f05ce73ca5466351b3eb070d733e0b10c756a890631c8f4864709, 0x32bf1da0004e293617aa556d48973e2c3e633a821f83b5802f18e3000270e1e58afdb8af6c1043c002506540dc0014842a05f800442a0d365620004e1e794a8cc6a361e0b9ccfb86, 0x4409014d7570442b0920a0174520a01cc25f79b0c4c4e4f05001090ba61ee4e01a1532141c32576350a000c6176aab023896bb041c6182a60a44e4433d0acc0a2200009c30ed4464, 0x84ed141e9cce828531a2c03b8a0bd56d4637397c00310e55154897339cc6510ea60ea0730a65dc5916329aa150535c3a0004842761e9cce9c631aa2a82eedb99f112e67398c3a75, 0x8d22114c3aa87d16ca4de2d9e087e22000094de2c76b005e319e000494c68b065000048b45802371c8f30c012090c8d1400c505cc7878da6cb88800554c4637398c00023a1d00009, 0x280b800b75c82a4c0084418232300025c65fbd5e1e13ca51d233258d2298721002c6eb1678000125f084ed113a9cdeb0ebf6e2bdb0418b536eb7871800138a0bcf2947454d523325, 0x170012ef703a65e6351f2ed9c000b9f0c4206b8281cd6568c05ac12f3c40ef9028f8fccd00024213b9cce95232aa05d5074918b60ee008881c27c1db056a445da48922e931499ccd, 0x548caa82e298d19420739352e034c969a65219ae8c0000484277399d2a465540baa0e82e769f040e745989d0cd0885612d6208385025572e970526700cbcf3632d8c085590dc7cbe, 0xa4bc40002a23c000029eb8c0002aeb380002ab1800009084ecbee3302da72cd9d228e9252f80013398fcea3b3ca546a32cd00026ef1b7846a794a8cad800097197c213b90ce67474, 0x3038da957a0509e146a3bc5b56a6d85f14da000c6d41c7685cf8db00350c15771d0284f0a351de2a97985f1432769f0c4206db69160e6d000c15754aa2a9550fb684e25823cc0089, 0x31298c05001d5aa0a76d401af402a61d81509b889cc9659500a0001215da00119d8140e47a14008006898fc854a15c6e9e3f0001358af5669f5a9536db600adb6db60001571b600, 0x5a128b6846103572f61e308002333c0d920004e1876c000024663a20b010c0025971368000025b53ca5466351b0be28fa31c32aae67c25b056a2c403550c245d1fa08f405016a0e9, 0x6ab2c57533ab5c4a1f499e9c49b521607cc43d000098d7100205030632c008058628167fa99fc000948031018a5802cf2b44b308945b2ab1810ec7a858260d13330fe8749804fe00, 0x5da1d260100801685b2530908bb06bd9ea3f1f002090375b2ea675c58104a2f2c29126be698f8b2bb628f078001e1755c3c00025b53ca5466351baa0c500b42d929618a48410ff03, 0x195502e7d3e12c40c16b0c04c00c520016b01300012da9e52a331a8dde2ed1602a42a831c52010cc0582d12c4a2db26087a0d9edae2b1e02ea60f1f1553608763d42c13230344ccc, 0x231740002409180002970f80002380f000029589800092f9819d52a8b6af4db9e52803193a2a1531a8dde2ed16600984b048109c15540080012da3033aa5516dcf295198d46e0626, 0x14865ca83000244d2c1e068b89b40800f46d1a9b4000c821501c7a3f800787f0d1f1600b3e0001226964b47d2f984ca67353785c167a58164b89b3f80004833d000f86f0d17c0135, 0xd0a160930035558129bb04088700009048200024785f0b9e84d2c968fa5e7ca854cd6713f9b4b2353d931028442001082a1920d56840026c10ec0b04d98e441aad401f27ba50800, 0x1b164aaac3d34a05032685cac83412ad9628129dcac0038cd4e2006cbb8b884000244d2c968fa5f30994cc785f0b9e908908140d9753414d66c5a2b21c987b1a8e1229312a74f600, 0x39b04547700024ac26964b47d2f1e164f4d20b97c84364215605035619cb04d4120d968d38a613c072b93d32dd0d9c40028129dce2000489a592d1f4be6132998f0f6421da118271, 0x159e008005bbc8747f000244d2c968fa5f30994ccba713b85cf4812b0f2a153659fca9043da118283120ec10a04b3b074137ab30ae54000a82c9b76020f6000489a592d1f4bc787d, 0xc59f024eb2a0001226964b47d2f984ca665d1e1c4ee54020a82442c59f1d604000244d2c968fa5f30994ccba549b1c4ee17481e902561e211828305812050343bae6e67261fdae0d, 0x41a812c3a20b94ac71a9e2d46fd7c1954cfa1595000174803c1013761c400cc7213cac0004a044d2c1e4b47d2f022c5363b581dca953079eca8000489a583c968fa5e0458a6c7677, 0x6886dcce72706c00592d344a8000489a592d1f0f25f30994ccba0458950b27a0b9f4be421b210aaac26a0d4e5b1d2ed244959a543604000247826964b47d2f022c502774d8ed6054, 0x240d92ad068a709e581cba15a1f2c80012d9008f008e39f09a597bbc5d62ce5208a5681b55a48903659a55a21f2c0e55a5600024780471cf84d2c85c321d0f8844624481b2cd2ad0, 0x8f008e39f09a597bbc5d62c3b0f88452fb1d165724824aec90003399a0a59000244d2c1d8f008e39f42e190e87c4222a71d16624481b255a0d12c0e55a940f939d01f000115692, 0x240a8846f2400012012a1e82e3c0238e7c269612044ee6c8ec92e7b9934bc9724000a22030a60920004804a87a0b89a586f1d921dc49689546c4d5612000581c9455a4900024acd9, 0x8f008e39f09a597bbc5d62c2a211cc2e7aaa98d605426227161205baca80004920023c0238e7c26965eef1758b0a8e646c58497a5400024023c0238e7c26965eef1758b150f417, 0x80884a00004804780471cf88c222a09a597bbc5d62c2114c045200049200204134b0e6173d554c65526119a2cf2822c8c000480408483985cc7553d09a588973b3ca0822a8001248, 0x59401703722af86a000480408541e38e7c4611364c617134b090c11ddccbc97282e842ab490c86a951a8001254008f008e39f11844d924304bc26960ecc617b9deef1758b0e882a3, 0x9642e180471c3a7d0f88444a846113645235558706ee673c55a0d127004011289c506e00048a402042a0f1c73e23089b263134b090c11d8c840e745988a035742e9a4994f93cae07, 0x160c9e00bf5f0900004cb008291a8988a460014c284500026580413040533b0f05272ca9d18c3a17c50d4000996098c0cea936aa31b6dc6a794a8c8a400ea5e5340800048044c3c, 0x2a449e1322ad166856a4175e257340acda17b98ec6cc12c001c2c82615c00022b15801728341d1c8f099580002b89540180855aedf6eb65b4a800048f1797c85c4619108743ca000, 0x3845e31608cd8635638e5923d659159a496792da0480b399bc680b00024025b1114f0014bf862fa6700004797c1155cc05b0000412261e5f0912dabb8efe3e304ff024f949428731, 0x1c000b81a51138009477255329f320fdf89842399ce4e69149b43f0002528961d901f8981e8e4f38b1e80012241896cce6067549b5516d9d6a80565c5aa00b350000574aeba9a86a, 0x1f8e000091f9c0c2985294474a027284674c1f80002e774df0964a501c00009188fd4a3a27286990b0d4321a3f0000a964e00184cae7270fc00d9772507a314a8fc709830995ce4e, 0x4820765c3798c2e0800026552c7e09b15620b822aa7525d869cbfafb38100004bb9b23831070bc4e9609b1417aa92df808501b066404b0e000096cbb9083b319bc2e4e00365dc38, 0x160c60d07239b128131d2414aa60382000092126d4e341d2508e39638e40009580714e961d1380009960104c42585ccc41c0ba6eaa4b20000120858108760404000c41c2f0201000, 0xb0000209160c60edf6adf2fa1a25dfceaaa5ae002c7e8208c2c000108c46006a3a8cc2342a10ecfe051a51c8f8404c460000824722c83b7c8f7c4a0d16a39000247008201388439, 0x4d92c1000048207016212c0721e53a5874160002484b0150c4795402878281d0f000b83f31b9c7a49150f00a141c80012081c05876b02e0fdbe3d160580009040e072b00b29d2c3a, 0x960982c96378cc2ea04d240a60606bbc0c0004cb04c0495090622a03d3c4551a901c007550a880e0700242a80d114085400371c866160002470080b4b008262107b14b04b05c7e63, 0x1d06c000104a4070261e5f0907a96b8eab7f1f4fb024f9894264379a17499151c00012160681ca453500e00104811980e00048225804130580f8a0305c68900a0360902330180009, 0xc505d206067549b551beb6efe75aa6081e4f7f3fc262b830200008030140c000486c48312d858ce2a0281400093033aa4da815441adba80162c0b0280012380be28e66f0f8ec36a7, 0x67549b5518db6e353ca54641a0000824d40d130f2f84896b8efe3e9f6049f2998940a932890dcab342b1762a57159b42e73378d81a00049a80c590414d409b198ed2c0d00004126a, 0x6d1d6fa84bfe083613162003eb01a018008050378941f0041a0f8509d402600016103600008246a0f94862fa84c3dff00542a95858806e3782c0060219740f000241b2c020988a60, 0x4a6d403b19a582600048e8669a068001201068d40c261e5f0912dabb8efe3e304ff024f9494287312a449e1322ad166856a417710f1318709a17398180001048346a0607c582d74, 0x43fc5e15aa01c000104918b04f229819d526d546fadbbfe080c00031601a050981400130f06c2600160c20e1b00211b2200e39c26002c0340c05120a20a05000241a134b0d01a00, 0xacc02000240c46029600e168d086333ca501c00189030c0e00008248c052c0180e182999efa9b405fc77800c88568591d3d8c8657e81800068b118b00b03dd2a15365830ccfe, 0x28008c0201000b00503009800f5801db4630a0842e1dc500800062316004c058211001e038001206231622c076736ae96042586c764b280ace087f88ed150a9b2c0400349a20e08, 0x3a4940e000102658265b61d10dc5fb615e41030000209278158003585f5017f58e0006000480a72106003e76b0294e8c67454a2064201739c9ad34b96806990180002091e123037f, 0x4421fe0a04002d374062a1520a169d9fc27050020503ba2a152250600002092780cc0ce1481af97da95fea3826d80c00606d55c780600008120396098213b034e59b3a4501c0600, 0x94df2fa84bfe00a8552b028246bc4200340a000240202018225204be5f6fe542a95b0084c517c344405028010a580eef80a1a248743363028001910b7814000100c09166a5d10874, 0x538c10030245a533fbadb28343bc5b44cf0b74b68b6f1f520ab317895a65342e830af53359a087887718cc415573801c61760300138bcdc0ae6808b651862060000209010200604, 0x94d0e6454784d0ab452e95a90f12b8202e11399bcd63602800f55526020000304808780744040a68a9d8b99a0700008060404028183c3a2a15288190baa8ca918805ae0018001202, 0x100c05000040b7c0201000090180b0e074437136bf6c2bcb241020e9ec6432bf408000080c1205be5f56c22bfe000e000180412027181e173f114321a26244b2ff2d028f89f31, 0x3a00800018b0140001278040007020070401000040a09bf804000414814000503006fa010001c100602829b607000119c0a00010c0080001c0c09a881c0006025480e0002806f806, 0x20502008060b008000e02]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 946323 890528 autsM_0 autsA_1 autsB_3 specs_3 [] 9 9 511 63 315 50 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 890528 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_1 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 387872) = true := by decide
private def ptags_4 : List Nat := [0x5e27101801738b1001738b1c00f18b, 0x56671000526710005e4710005a4710, 0x5e2810005aa710005e8710005a8710, 0x56681000526810005e4810005a4810, 0x5e2910005aa810005e8810005a8810, 0x56691000526910005e4910005a4910, 0x569310005aa910005e8910005a8910, 0x5e4618005a4618005e2618005ab410, 0x5e8618005a86180056661800526618, 0x5e4818005a4818005e2818005aa618, 0x5e8818005a88180056681800526818, 0x5e4918005a4918005e2918005aa818, 0x5e8918005a89180056691800526918, 0x5e2520005ab41800569318005aa918, 0x56652000526520005e4520005a4520, 0x5e2720005aa520005e8520005a8520, 0x5a87200056872000566720005a4720, 0x5e4920005a4920005e2920005aa720, 0x569320005aa920005a892000566920, 0x5e4628005a4628005e2628005ab420, 0x5e8628005a86280056662800526628, 0x5e4828005a4828005e2828005aa628, 0x5a8828005688280056682800526828, 0x5ab42800569328005aa828005e8828, 0x526730005e4730005a4730005e2730, 0x5aa730005e8730005a873000566730, 0x5ab43800569338005ab43000569330, 0x5ab44800569348005ab44000569340, 0xa9062010a1062010910620108906201, 0x9946201089462010b9062010b106201, 0xb9462010b1462010a9462010a146201, 0xbcc62010b4462010ac462010a446201, 0xa188201089882010bd862010bd46201, 0xbd482010b9882010b1882010a988201, 0xac4a2010a44a20109c4a2010bd88201, 0xbd8a2010bd4a2010bcca2010b44a201, 0xb44c2010ac4c2010a44c20109c4c201, 0x9ca22010bd8c2010bd4c2010bccc201, 0xbda62010b4e22010aca22010a4a2201, 0xbd883010bd483010bcc83010ac88301, 0xb9ca3010a9ca3010a1ca301091ca301, 0xb44e3010bd8a3010bd4a3010bcca301, 0xbd4e3010bcce3010ac8e3010a48e301, 0xaca23010a4a230109ca23010bd8e301, 0xa20c4010920c4010bda63010b4e2301, 0xbd4c4010ac8c4010a48c4010ba0c401, 0xbcd04010ac904010a4904010bd8c401, 0x8a4e5010bda64010bd904010bd50401, 0xaa4e5010a24e50109a4e5010924e501, 0xbcce5010a48e5010ba4e5010b24e501, 0xa49250109c925010b4525010bd4e501, 0xbd925010bd525010bcd25010ac92501, 0xb4e25010aca25010a4a250109ca2501, 0xa2506010925060108a506010bda6501, 0xa4906010ba506010b2506010aa50601, 0xa4526010bd506010bcd06010ac90601, 0xbd526010a4926010b4526010ac52601, 0xaca26010a4a260109ca26010bd92601, 0x925070108a507010bda66010b4e2601, 0xba507010b2507010aa507010a250701, 0xbcd07010ac907010a49070109c90701, 0xbcd27010a4927010bd907010bd50701, 0xaca27010a4a270109ca27010bd92701, 0xac928010a4928010bda67010b4e2701, 0x9ca28010bd928010bd528010bcd2801, 0xbda68010b4e28010aca28010a4a2801, 0xb4e29010aca29010a4a290109ca2901, 0x240000000c000000040bda6901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xc4000000bc000000a400000094, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x1f4000001dc000001c4000001ac, 0x564000005540000033400000204, 0x59c00000594000005740000056c, 0x5ec000005d4000005bc000005a4, 0x61c0000060c00000604000005fc, 0x69c00000684000006740000062c, 0x78400000774000006c4000006bc, 0x7bc000007ac000007a400000794, 0x8b4000008a40000089c00000894, 0xbb400000abc00000ab400000994, 0xcdc00000cd400000bcc00000bc4, 0xdd400000d0c00000cfc00000ce4, 0xe0c00000df400000dec00000de4, 0xe6c00000e5c00000e3c00000e24, 0xef400000e9400000e8c00000e7c, 0xf2c00000f1c00000f0400000efc, 0xf4c00000f4400000f3c00000f34, 0xf8c00000f7c00000f6400000f54, 0xfcc00000fbc00000fac00000f9c, 0xfec00000fe4]
private def c_4_0 : List Nat := [0x82c18da9a00399cee834a6400984ca68389800438e34d0050da4d3004825d50ac01018145ab6c8cd2001383c7c0a0004c563e0300158a6830081478010000ca803000d16934cbed1, 0x142ac577bfa0cf56f995d4952a8211f0900178268f830000c16633c0ad050034e9ae889452a716aa556af56820021f1074002130a859bdce00a6a609c3843ad41c564d3980104, 0x4c412b55b2ad71435db0d7ac15f848021d05060516adb200e08d094856136978542caa5e08325e8082a801eadf2a9a1fc55003d5be082aa3caa007b42020f56f9a2160047a58ab0a, 0x92c2e16009349e1600a6b9a4ab07e1016b0a00349cd4d4c3ecc3219149647247e000281e521840cfa7d801f4fb7e1adf4006329060b00048644af002b95eb01b2b800d169d65cf4d, 0xd86eb1a80017af522c9c000506bbe4c006dbc1f91600265a2d3a6abe472485aba12984d2ce532d954b2571000345a6e6a6a61cf09572be47248542e1f284d424000e141f21e00, 0x3fadc00ae5aa9040d760ad931085f3d80b274d9fc207ea80d4facd3016998cb0bad800ae5aa9040989326cfe27842f9ecda20c9c207ea80956e4d22ad99266302896c003017daa60, 0x1ec9801263c9ccc03d532fc98b812894003711a7d4c841f9317f260002824f2880002a2f239d59a0069d362cb52332c009984b45a6e6a6a615caf91c92210f8b4288cb57e2d81a27, 0xbc0002c46171daee0068b4d3099734256f047db2c1826525dc0ca15b801a699732929a9887b5d661682b35f4408849aee00683944b260009565265009401261b27d4c3f93000f273, 0xbd180f37b0aa76f83739000f6b21f8d93b7c005e07e4b6ab90057b0033d4d7925ac97022bd0019ea61ade400a127b554eaa2fb3d4c3555000f223198dd08c34eaa886aa00341ca4f, 0x345a74d4c3a222e6823ed960c130394806883e982a1205dce52666a7401047d439d1128a45e30b38c9c8e400393e8e40039319e05639001d8725098480b543898ad78882a9d4b9, 0xac535ce99a25155d7d863883e7f58b81c200701f83a7d491a842e148861c000a81f43a9335089c0910bb8000980aab8fe2fbe8001c28bd9f0717c001d90e20bd8015c994a1fc3eaa, 0xfdf9d4e467948d26067239241703b0dfa004c3b00aaea6b18c60643901501f16b96017e800006a1b3f5f8002d099f85a00762ba9a98235ee88063ea90682c7fd1400120d3fe8800, 0x43d998cdb2009aaf5375d5aaaeb00534604657566c965805bed366b3d980167b5db6ce00b45b2ce008756add660043ab566b3c0000aa572669a98760168ac68018c0cefbd90150fd, 0x50cee0b0e9f524361899946ed618a4c1082b28c01433f24ea032111a0fb5762244121776b0cb65b00365dc68ab8029a980b5555c30bd9f0715600535d0eb88d540098733ee9a7c, 0x5400132aa83aba9a9858aa0817b03440fa92a8084fce94884cd4186c86000aea6a600afa205ee207da81f8260b79c1c00ae4cbbdb41f2dac54600a196c3aa33ea4a0e31330a5da5b, 0x3c98e5c2b001ce1869d355f23924955ce64c5f1d945633f08006438ac00d3a4535309988ba15caabe26a8e5670dc1fb56beac21aa30c07dca20319f220a83ebc856180019c1492, 0x10291760068b4e9a9d57c8e48aeb82dd301815df1cd2585d5afab04d102530d683f10f2a72c16212b0f894fb2c3fac6a02c968c4fcf26c10cccef5180026f35d958866b5d3c45243, 0x30084faa20508400ae4cd413e4d1fb554e3c0fa79d22910ad04200572656a20552614850608155afe0fba596f6168b400bd7a908cabf4f24c9a1d39a1042cb0028d3aae5bb4596fc, 0x3fb2c00271787db42f00345a621608a45a006dbc0c629002a95c99a6a608cb5100b4c6c1761401b085f08442004caba86837391af6985201842a6a81f4340a7b88400a44cabaf743, 0x6b3868e9d002dda2d3a6a62e09d5728d7638732d6f6aa16856acf014c0d50cb7931c22544927400a34eab9a2d3b82dd30bb550b42b5658341b6298188196563e2a17600572605e0d, 0x5bac20afc2021d4600902615c770c39a1e2b6badc009d901dc307157c8e49254c2b9cd0f765f560fc2021c2d10bc394fb26a80b0fcdc791a846666e9fdde1351801a2d3a6d213b09, 0x4bcee265baec012f4c3441c583e2dc00a38734c30e64c411f626062901c067d3b220400b498e415239d57eb9bc894c0d53c8f06e9f1280240ae3b9c55e980c39a470f9226a4aa3, 0x1e0021cd37341130fb060981ca4033e9d9102005a4c726691d42bf502e6ed7927981aa791e0dd3e37004bd3077072dd7751a9d4aa8d9172dc012fa6cc26277689616ec60f1010ed9, 0x46aec9ed96c8029a98bed0a61319f4fe8141bb8550cc630901d4976db340d104d22c4c60bd364001666b180cfa668001c167836cc2cd001409eb91c9e576001e975747900184a0a4, 0x13535317768c35caf127a35a8c57ebc8b05d0fa8986b2008040077689613426792a4ba8b618482e3140160012f0499916841f0ec88bf7e801cadd788009e6262b74012f4c2dda215, 0x34929b069004bd30d10aa349e86209e48e002091c72c5208025e985bb45d93900855368d27a18f28b093c97407223f8880097cc262985bb440c40764402c8b6cde00258004bcee9a, 0x4bd30b76891e7b3c9d201165d7fae8943e5faec76d4238016e127fae8d21925219000097b449e6246b143269002de5e47459a42447004bd30d10aa6d1a1c27a310cea1f9050aba, 0x1e2dcb0a42211de20139910012f3ba684cec73d3530d1231d80d445222cbaff3caed1ad402ab46673250ed7e73003465e774d099307603290a0dd402e472793c8025e9846b140a80, 0xa6cc2627620344f8501113cc46946b51fcc30e81d18964a948440097a2e9b30989d880984bba83a1902a312c8161bf8a422039e044002e8f9743e004bd30d1984c665339acda6f38, 0x7136aee5872bc8a07c522a0f2000897116580034533434a2349e47004386ed197cc27cb7bb26285319fa6a8026a08f0887c438e88c3e113b0021546a5c9e3700345e222110025e8b, 0x8d2140063282910200a1a60f30e744448e055bb4532dd71200e77740001e2f931a00010e744448f43a4d284cb768a6132ec0a9e595776814002790050d30ec873a222470ab45324f, 0x1b8025e694a3943262004bd308703048105f004bda28b492b49e6a31235a89362bf8a25f0da458808040025e9245b45d2b9288e5a8ad004be9b3098b44803a63254011942a14011b, 0x7e101cb784387e5a063fac6207d9354058313f3c9b043333bc5600bb2ce5a6900439d037a1a66931189a6294d1982de2a2698c5e30473cc7e3d1d40054e68142a54beff439880c08, 0xa7c4458371b8029a98745de22db783f06e0069d3530e68b1196afc7da915c206bdd96c27069fc58001bc815c7738abd30187348e1f244d42e4b2894dc2552b961a4577dab2c21ad0, 0x8c955425600345a74d15ab858aa70dc05b7dab40db6f014b2c40403b2a1e4c72b045a0922a0b400d315bea9c291b8b1c221b8558860069d355f23922b8570a738b0580069d3456e8, 0x17c0cfe0d21801a2d3a695aa346218b6095216801a2d3a4535302ba390c5a56744462ce67dad490467395800b56d920900068b4e914da3a60562d744462ce6893ee28b58b91a30e7, 0x3632450004c2bae627069fcac00ac39d314da45cae2434d4a28ee17342e492357badf6166d90c01584c39c869973334f955570c1b6f07e10c01584c531cf566dbc1f9496b52d5d7d, 0x16a10de098092c71003cdbe68348021c0c0a2d4ac380a00120972795800d2a6a602ce7233985d21912b8ad23b98a210be922d64a2030dd9ecc102a6e4e6d081faa07d0d331da60, 0x7ab7cd002000089c385a80800ec3e0796a402b054d2da75008a4c94782c26fe6f99404002f3cdbe5232b20a4002b315aa0b38809be02003251e0b05800ac4f62b54d27164a3c1669, 0x511c0c0cf140015cd3bed5a06db780a61acb10140f8d0543c8261400170dcc3811bc260069d35302d15ba06f11a7459cd047dad480465239c86282a850041506c21deda0593daa03, 0x4ca0d5d73179fd620d0ab69de282dc342c46bd8a0014386380500069aaa9a98b80504229143b01a14004215cdb7840c40637d3048050bdaf851504fa98963f81354b428001f414f7, 0xa48c2e5aa049c0023cbe9a983b8545f776dbc05303869401ad02c3c8cea86c418df021c0025e98238545ee2278bc012f652342a2f000b456021605004000a39c86280a0028698, 0x4c11c7077a6b9c9cec06c0db4461713d6a502c29c3e5b00344a12f4c1f148160314916923019cb0a92788d4e58003a65e944c1f14806532303a8b4919ca2a9528d8b0000d029ee52, 0x6a06c008f440fca20097a31105a25c08720097874368b67980360097a608e383bd35ce4e76036934a984c5d1138ac5e3046172d57c76281614919290e516926a29ca21f7487c012f, 0x5239caa3050808002b1680a5f303ba629b31994cc37349a93a6d379c4e6773c9edddb6f030808012fa6cc262983b91c70e7273b01b082d87db6f02810036be4618116197baa07251, 0x6c21deda0593daa037ab7cd0020007c874c73d6292d61452c5000ac535ce43730a222e8158013b58a6cc1813299cd1321b0f80056024cdd9a2d38b39859044c535f6375ad388046, 0x1830aa0e0b586c472b180c0158b2566cb00ad536d60301802616a994d26603000093b58a6a62c9597387c862b144582c7c182b9d15ab2bee24555a9222840bac5ee91842c70ac15, 0x99add34264c1e5d9359b4de7139598f0887c008551a9727804009d7380806990c0bc0400015629a9801ab8eeaf7348e1f244d42e50030000ab14d4c592b2e7ad56ecb5caed7abf60, 0x7f82000024e80c4ab700c7d469a1343a5f3098ba166448f44e3b1542c5e300b002740401518956e9a13438f8761d119660301801a2815ba1c443a1f00c00024e8965f3051c3a6332, 0x329074b9502fe1d7709370a66a11b9170a22481df00e00009470e12cbd30b70435eee01018180a157c830009d0128c4ab74d09a5e980080c0ca4058ea1c812217c8e80040568862, 0x800180e0428c4ab74d09a5e980080c0ca42e951b80e00274020b12adc10d720a8d342697a600606520e9728d0722cba536e03800024e8965e8d4d80416b70435c82a34d0993003, 0x23038009906030009d0086c180c0002d3a010a445d00c004ba9a0b0000d3008004be86d2018013aa312cbd6e984d098020303290163a0435c82a00626d0c0e45849b823511980efe, 0x55ab0542200005eaf464324b4220002c04463b271122e0e480eeaa73240a21f00008160300919e0407d4c453304cc58300006048240000838060b78458c33098848000105809b6b5, 0x3800020804bd822f01189446000a835fe250002c040123064349c449d83817038b910f47f30a4077551164e5a7332446000102c02465a99c3e044d81de8fe331b128f511398ee1e, 0x1187c2c062908c0008018380e1d113bdb405353e92661118001608070088c1106bb5e41a319d9ae2e182b844000701cce070000406f01107412f67f01cd66448bd446c52f32518e6, 0x5b6f033b0d44193809067023dac90475188d809014d840f4741f81000080080c0e2381c34261737a6e041d08835e42902a658b162f2302600070061b0361bb4a8136804c0008, 0x40883e16031480c00018201e594da382a062908c00190d07c2e0061a88321a1a0cd041000038020303810a860679c1da108403cb29b671e03a323d010000308971367b0e0d4f410, 0x8000040b018042004781180ec3769b8225c7aaf536c52283d7ef42104000010100c1c047801c20172a3b548112e0b8f6aebe8804ed7080001c010384c08102a05dda23840180800, 0x8191834be3b2205c4526ab8eeb4181b442f57e01c000e008081607023c08c10843d97d2736bb4341f3b074488851114a8c930010000105820040478118201a0f9d81a2e570c2f6d7, 0x4e80a100403b60da105e83d36be0a92dc6ee22bd8c6fa29184ec1b0a0b826000c0057abe81c0896100000c02048401d360f5a0717c4a26c0d101a038001603010041d080207432ef, 0x380006180081408bd26ad0229b0f83d78067abd08407000140c0a03000300e05808100300a7409085f01db00f36a6c2013778240b2761be9ee5930ddd14990a0140003040383001, 0x7e39948fb571f460201a091c6050004808040000c3001028100ebf04a6c3e1a03360dc0f5ebd5e8420200030075f814081d08b61681a2622012000c014080737361681a2687d101d, 0x1ec9d3ed4150ed3c010004008840200020090715020000781d4810000281c0c0f03c0005019dc14000280c088b048000c0c071840e000302e620600014073003000100c0200c240e, 0x10020302a34020000808100d00800029d0115c080002009ae020002810020902eee020003c1c0c032747804000040e0504810300f842f9ec4d]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 480904 387872 autsM_0 autsA_0 autsB_4 specs_4 [] 9 9 511 63 304 50 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 387872 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_0 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1298336) = true := by decide
private def ptags_5 : List Nat := [0x5e4710005a471000564710005e2710, 0x568710005e67100056671000526710, 0x5a481000564810005e2810005ec710, 0x5e68100056681000526810005e4810, 0x5a491000564910005e2910005ec810, 0x5e69100056691000526910005e4910, 0x5ed210005ab210005aa91000568910, 0x564618005e2618005a261800569310, 0x5e661800526618005e4618005a4618, 0x564818005e2818005a2818005ec618, 0x568818005e681800526818005a4818, 0x564918005e2918005a2918005ec818, 0x5e691800526918005e4918005a4918, 0x5ab218005ed118005ec918005aa918, 0x5e2520005a252000569318005ed218, 0x5e6520005e4520005a452000564520, 0x564720005e2720005a272000568520, 0x5e2920005a2920005aa72000566720, 0x5ed120005aa920005e4920005a4920, 0x564628005e2628005a262800569320, 0x56662800526628005e4628005a4628, 0x5e2828005a2828005ec628005e6628, 0x56682800526828005e4828005a4828, 0x5ed128005ec828005aa828005e6828, 0x5a273000569328005ed228005ab228, 0x5e4730005a473000564730005e2730, 0x5ed130005e67300056673000526730, 0x5ed13800569330005ed230005ab230, 0x5ed14000569338005ed238005ab238, 0x5ed14800569340005ed240005ab240, 0x890620100569348005ed248005ab248, 0x89462010b9062010b10620109106201, 0x9c46201094462010b9462010b146201, 0x89882010bd062010ac462010a446201, 0xb4c82010b9882010b18820109188201, 0x9c4a2010944a2010bd482010b508201, 0x944c2010bd4a2010b4ca2010ac4a201, 0xbd4c2010ac4c2010a44c20109c4c201, 0xbd083010b4c83010a4a220109ca2201, 0xa9ca3010a1ca301091ca3010bd48301, 0xbd0a3010b4ca3010b9ca3010b1ca301, 0xb4ce3010ac4e3010944e3010bd4a301, 0xa4a230109ca23010bd4e3010b50e301, 0xba0c4010b20c4010aa0c4010920c401, 0xa24e5010924e5010bd504010b4d0401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xb4d25010ac5250109c525010b4ce501, 0xa4a250109ca25010bd525010bd12501, 0xaa506010a2506010925060108a50601, 0xb4d06010ac506010ba506010b250601, 0xa45260109c52601094526010bd50601, 0xbd126010b5126010b4d26010ac52601, 0x8a507010a4a260109ca26010bd52601, 0xba507010b2507010aa5070109250701, 0xb4d070109c907010ac5070109450701, 0x9c927010bd507010bd107010b510701, 0xa4a270109ca27010bd527010b4d2701, 0xbd528010b4d280109c9280109452801, 0xa4a290109ca29010a4a280109ca2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x334000001d4000001cc000001c4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x62c0000061c0000060c000005ec, 0x6bc0000069c0000068400000674, 0x7940000078400000774000006c4, 0x7f4000007e4000007cc000007ac, 0x894000008340000082c0000080c, 0x8bc000008ac000008a40000089c, 0x8f4000008ec000008dc000008c4, 0x91c000009140000090c00000904, 0xabc00000ab4000009940000092c, 0xbb400000aec00000adc00000ac4, 0xcdc00000cd400000bcc00000bc4, 0xd0c00000cfc00000cf400000ce4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xf0c00000efc00000ef400000e64, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f84]
private def c_5_0 : List Nat := [0x9a4d6486e57a285a113fc8c01224a4de48009122259234043a492d1743e212588c9a29278aca22f2995460a49495c8c008f8c46000562f980c4bf2a975905f00432b90c003b4f95c, 0x60cb65f30994d26b24370b4be0016c995ec5238b400813b045d27f2e8ad4726004948ec53b0b5d27f081742292168015e8a16844ff250017e4488962856d232c0f1832d23cbe6132, 0x479741a7f2610162400001a44d269a50ded14b84d845a5fb00a65f00489112c9197d010e96c3ce870212bcdcd269a50aa6f5fa412e5a6104dc4c4388181edb03000bf22444b0b03c, 0x91220b0802f9b5a29734afd20510bae978470d0b8fc1a0010244582f9b52e06689d0ba69099e532e70b9a4012236a5da2e66a85cf6674ab41b85334ad0d2009116100273a220b4bf, 0x300244888743e21118a4562f1866aeca0b400489112c60cb500601e0b4340003489112c0d3065a8097980793045cca6935921b52e694c86c1a92749740c000e84134e9069a40006, 0x2a9ad7eb931068012244019b10e8790d8c52342fd808f4f2ccaa6311255227f0384dd00b07b6c3400912200c1a3a1615ec540438be4c2389e1f102144629158bc60c4a15a12c6a9d, 0x502b93f9f352033b804f5fefd7f0680122440198cd80d180783569254a4684f088fe07719c142b62f81800682927966312f800aa6b5c9c0e4e31a8000cd863489110e879c034d2, 0x611a41a9981002815c168b842ab5620c1ae9750a9c4000d502b943a9512a8fd7f555ff568055cbf5884566155a5d0e06286ad9a532d00020e16ba0040609022f800c84257a282235, 0x1f8b400d08681a4280ae43a1f1d8f47e411088c4e2b168c1883c2e5b1c084d8929687ead710000c6027b18b140ae0f1161a1aa856cd01738a04ab5620c1ae9750a9a000a00e06286, 0x8ac5a3062169498c5a74ba8ba90080387e9a2621d461e4506d2298280b4002b1521d0e003fa2c3e3f003421a0690a02b90e87c763d1f9044223138ac5a306271284e0646c1685aad, 0x196e742bb1902a10f825042d00019a10d4043a3b5c90c3e3d108fc4641138ac5a306216969427032109b0af3a018001e130b98a5a003421a0690a02b90e87c763d1f904422313, 0x384050e00032dc5afc3e201fafe7fc00bf0183194bac63a0b400af6291cba00032dc5b0d2e8b4012176c3a3b0f8f10ccb1f58480e8af6291cba00768196e2d578ec9881508fc122d, 0x16800a23e7dbe1f2fa16802448f4a1444e00032dc5a6c631d10eed13a0814092743a1f1038445af128991e2a7e8b07230994d1843a910500102a10482400fc3e201fafe273fd4300, 0x3f0ec4e00910b4da970da65341d2880244d269a50de1b4b8b4000a912200cb740439dd0f779c086f250bd1ecf7138b4fe8b37348486b5409c00065b870087e16afd80b331af92213, 0x7b3dcd8875f24426531f3e1f2fa7dc7236a3021a1163e00489111a6ac64b25d8a45e2aa3002fd80b30222cd0d26994ca60030afd8063438011e994d1843a913600015224409ca281, 0x3a318d1224428412704143c450e533c1dcef048005b224413146a1049c0e47f45c3c450e533c1dcef51800766c4386d22a30009c1522440196e8a409307680873ba1eef883ca22f4, 0x32dc9c1a5789ccac6458447c001e10d6e2700502b941032dd010e3621e850f5f2448665098fd8c0406b541400032dc1522138f946af0495cd8870da441200050f85a065b89d46af, 0x2ecbe61329a4d4cc68183a5d4779cce1329a070c000ab560a8ee002c830ea7659a79329a740c03a8618002815c28b04ba2d032dd8c113b22dd2ea219ddb2c76d198cc00a0570143b, 0xa0d0900c1964be61329a4d6486d10b1d2e8305ba5d477180000cb704d02b83040a84e0726a43c7d0e2e868a20900365c6e43a9cdb43e00026815ca08196e0a1d9f87d2c60d085a51, 0x6a0d323834a187c00a05728209032de58c1a12025f30994d26b24181741c293b20d8c0c342287c3b239c16c3000502834240306592f984ca6935923a5d4779cce1329a070380140, 0x18502b94304bba88ef1702834f17abcc1400a05700cb78702a1eb6380280030a05728609032dc7d44a2878cc5d3b318cb0fa44387c00a3d18cc0018502b809032dd001a1399516c6, 0x80028125f32c1a0ec645c24e8ba6b974703110a19840d4ca683a3e003f106994d0e03a861800012065bd02b8301f3a5d40a401dc34391c09cca82432953ac634a10549c521041400, 0x20801f87c4009c82c61f0196e70048c156ac1d218161b742c8968a37349a62333001f8803e0ec96b625800123005018e80d4122c7225558ac48c8208000cb7383f0f88013bf5fcff, 0x183f00cb7289b84ad269b09046b37811b69709ba17c0f2e2497061078007c065b9c1f87c4009c123020b18cc391c0a5049d52a19ae1c0202c62b374184968a10b48d6b97018cf6bd, 0x3544a044585000411f0196e70048c1f8803e0298c0f129442879450ec8e54078016c09032dd9abe2a348d0506aa786254001aca8b92a0018ab62b94400d5611a04a00631047c09, 0x503ce8d71f3f0f8801382462ab56094a3252a0ec7c00032dce00a079d1ae0918af8823e7e1f1002718494ba492a3355a8b280113c540011cdcd128800dad2699bc8e006934c4625, 0x77828133a87cee1d3c781684e00050240cb77e1f100fd7f3fe003007c0607058341e12ba1c8e104a70238dc8730780012307e200f80a032dc4e702083ce8d70a1e47c0f000196e70, 0x3d80400065b8241e374109c027005098cac60f26420076e07800065b89ccac607bb486090f4946e82008284c706b8ba954ca6d3a9f50025441a313c9253cbe68ab4a01e0003ddaee, 0x780168cd6934cde0a000061a80178dd76b4438b50209004351e944ca683a914b9400c000300402005b824140f76bb86e2677a084e7000b5c5c1e963c25d31994ce6d245a1e5d6ec, 0x3054381e51202592d3a09960812921d66915a8084c000083e1b5c8743d007021ad8d887488782a133faec5e1e00436b90e879c01eb63635c86530a1643c00009e0f4ca75bb1687b, 0x9b09942f24288fe40581557e9031061780a000040d0dae02414483f8544cd269b08de976202c1200008261b5c05120fe060a83c4cd76291cce9762354162600004130dae028907f, 0x48781f0d404b25b5c130bc90a213ac0e840173541e006bb14ce2e000061a8017d70907f0f288140f291b97e554ab383027003add87b130000209030781f0d404b25b5c6934cde97, 0x40d0d405721d0f8844624481f82438642122814000081a1a80ae43a1f1088c48903f179e1326c0c2d97870320d544ce58154120086818120a0784d2297282fd806303000020a, 0x9000021c0620984e9753945e483ba2c440f00430120a00005f94904824004817848fe09004340c0600005010eae43e21110344a2678179222a3f8b46012150535d6c622ca882806, 0x2a09441132ac00a0003005aeb62bd01329a0e8689c8a0904430b070b38ca1f0289060866f2a5362c6fac88a0500018af404ca683a1a3024c7e8b47184bc8332acc448961110ecdf, 0x788141e110e03104e9750c8ee0500004248319209441132ac022000090c94a23e8c82400773bc1e0003005aeb62bd00764e451801e994d01490eb760580a000335d6c570d1391460, 0x9e120b43f0e1f9023b0f0000c01029c0c84262a28061c0606d3c3f6a8f094a249ab43e504c09c00067ebf956ac7f8ea00868086cc84245078000600b5d6c601d938ae8aa0069eaf3, 0x13b14061c0635464a23f8f0060003004121e0283de2f31652aa54ba9991ec2762bdc061c063e07ed5250b00001031207e1c13868b47e408ec5800321091427000040c050f09e761a, 0x1122584756fac888457003000064ca683a7f45a389e93090fd061200004642244b087a753b2cdbe71090000c0104a69323c24049d6ec0b0300001030240a1e163f5fcff80404e064, 0x28240699064ec3501803fc233c178489003000187e075113cb0b009000240703800e0727184800fd7f0440001030240699029c0c84213b1418121a86160ce27a883e241820c229b, 0x28000606780140001054300c033c1eaa405add6812117fc02025f83552b355ac55aae0300004150c3c1e80b51a854a954ba654e9b4fa70240001051e0f4eb762653416028000206, 0x4ca683a0b0001450ab560e83c000d024701c00058181a000481e1b0b0001e110900014994d0742200050140697430247020060b41e0003430fc811d830000555ab0740900016180f, 0xcb5988023511dc6e045108f43b5b06400010189416cc619e054cf7391cdc766487c00050500618034225446254c82c6833661e090cf3f91cdc0d648780005050790c0b05800140b, 0x1da8572296e374b60800028030c018643a990d82c2626240788eae0fa30fc4d1ca703c008601496422329c3e0086019145d1d8a5021e00014140300c300c1d4c86d2a840588c3c1f, 0x37311921313034908b068000d0c260ec84815b0603a000500c02953c0d9967f0c06000055329c041900014320856020000a01c300c190ea64369505879acc4011a8104771a7d1442, 0x37ad830070000c140500c301a084d06d0a0b451f91a471c88452c4573484a13131350878242c42ed73f8400eb051158aabc0380014050180618084d06d0a9605aac4a230c8751447, 0x48021806040f012080001c2401412882a046a824001c0903c0e013f855aa14012a810000781c0e000384436091c0300e000182a1806058212c9a0d8340e4c1da04729d0fb598846, 0x3034120b0ab55cc02020b856a02bb7d785c020000e0307034000504028120b370919c0c0002810011a02c00080d0046c09000280a0312814000902ab00a0004815560a000203439, 0x243098020003002036680400010784826010003c0a0186028101c030340e120482daaeb730085c4815a80ae146faf0b80100012180124030000c0222c08000081c1e1202828101c, 0x404032380400020b2280400]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 946323 1298336 autsM_0 autsA_1 autsB_5 specs_5 [] 9 9 511 63 210 40 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1298336 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_1 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 580256) = true := by decide
private def ptags_6 : List Nat := [0x564710005e27101400f48b1c02b18b, 0x568710005a671000526710005a4710, 0x564810005e2810005ea710005aa710, 0x568810005a681000526810005a4810, 0x564910005e2910005ea810005aa810, 0x568910005a691000526910005a4910, 0x5e2618005ab210005ea910005aa910, 0x5aa61800568618005a661800526618, 0x52681800564818005e2818005ea618, 0x5ea818005aa81800568818005a6818, 0x526918005a491800564918005e2918, 0x5ea918005aa91800568918005a6918, 0x5a452000564520005e2520005ab218, 0x5aa52000568520005a652000526520, 0x5a472000564720005e2720005ea520, 0x5aa72000568720005a672000526720, 0x52692000564920005e2920005ea720, 0x5ab220005ea920005aa92000568920, 0x5a662800526628005a4628005e2628, 0x5e2828005ea628005aa62800568628, 0x5a682800526828005a482800564828, 0x5ab228005ea828005aa82800568828, 0x526730005a473000564730005e2730, 0x5ea730005aa73000568730005a6730, 0x5ab248005ab240005ab238005ab230, 0xb9062010a9062010a10620108906201, 0xa4462010b9462010a94620108946201, 0xbd862010bc862010b4462010ac46201, 0xb9882010b1882010a9882010a188201, 0xac4a2010bd882010bcc82010bc88201, 0xbd8a2010b50a2010bcca2010bc8a201, 0xbc8c2010b44c2010ac4c2010944c201, 0xb5222010ace22010a4a220109ca2201, 0xbc883010bda82010bd242010bce4201, 0xa1ca301099ca3010bd883010bcc8301, 0xbd8a3010bcca3010b9ca3010a9ca301, 0x9ca23010bd8e3010bc8e3010ac4e301, 0xbce43010b5223010ace23010a4a2301, 0xaa0c4010a20c4010bda83010bd24301, 0xbd8c4010accc4010bc8c4010ba0c401, 0xb5104010acd04010bc904010a490401, 0xbda84010bd244010bce44010bd90401, 0xba4e5010b24e5010aa4e5010a24e501, 0xacce5010bc8e5010a48e5010ac4e501, 0xbc925010a4925010ac525010b50e501, 0xbd925010b5125010bcd25010acd2501, 0xbd245010bce45010b5225010a4a2501, 0xaa506010a250601092506010bda8501, 0xb5106010acd06010ba506010b250601, 0xbcd26010acd26010a4926010ac52601, 0xace26010a4a26010bd926010b512601, 0xbda86010bd246010bce46010b522601, 0xaa507010a2507010925070108a50701, 0xa4907010ac507010ba507010b250701, 0xb5107010bcd07010acd07010bc90701, 0xb5127010acd27010a4927010a452701, 0xbd247010b5227010ace27010a4a2701, 0xa49280109c928010ac528010bda8701, 0xb5228010ace28010a4a28010b512801, 0xa4a29010bda88010bd248010bce4801, 0xbda89010bd249010bce49010b522901, 0x240000001c0000000c00000004, 0x540000003c000000340000002c, 0x94000000840000006c00000064, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1d4000001c4000001ac000001a4, 0x56c000005640000055400000334, 0x9940000059c0000059400000574, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xbb400000abc00000ab400000a54, 0xcdc00000cd400000bcc00000bc4, 0xdd400000d0c00000cfc00000ce4, 0xefc00000ef400000dec00000de4]
private def c_6_0 : List Nat := [0x63878fe493e1e4683400385c66298801cae4314c0010136cb52c040db85c86e054b8e859661fc3d2f00194752e0002104840dcb400824206e1a0032c160a0032c1208007ac34ca65, 0x2b848a20c3ccbc00ee7798cfa00809b61b2d97cc2620a970d0e87504964fb3260272661821b7868001d96939330004022dc99002026e97a04db2d86a58d2743b9d4909c0834c3016, 0xb01dbf36004d0207d094c9b93599000ac573e4d401326006032e099001809c0c2a6663723a9d50489a001e6f4324cc00e4974bd81330c2a65e006027030376f29c873300040fad8, 0x6a314205683bb2110962800ca3299000689146c04db0d34c0a070482cbe6810699f43057094ca6d353e3b0b0bb1e4b9593762c260f0897800ca429b800ee3c530d87800868603681, 0xdc90a89a000201174b3000190bb7d5e001a2451a96809a4dcc53a1fc92593e16176af1e0f000cc3f878fe001a2451b0136c34d30281c120b32971f158589b9e58a180a3c18a00, 0x36c352c693a9b98a7f3a1dc92b33e16070bb4e0d8209f5f92cea005eaf0b0b3004343681032bdaacc07b68ea00978d11b0136c34781b9b2040caf7a3c66e7566301384319cd1663c, 0x1e35020123e8b40018998687800978d2026d868f0ea186a0b4361140b540caf16800688d809b61a750c350207d2b8f25e96373166a7c3bb54b02d5db7c6c063b0b4003c978d11b01, 0x40a0ce4a8502287e3169a602c1e63b3000b357b1401341ba9d5e0053aa0909f004ca5c8e40800d668991fc00343ab005c3079bd0c875000a04c7d3a8012e95188d0010136c34682d, 0x17ba5e600168d04c7d809a4ea7f091ca050382414fd0640b151c5941aa998485329de63f54af42c365ab3000aa5329c7e3569ad42cf300404d22d3ac0a0704828d04c7d3f848fd06, 0x6d1b80101079b862254c118002f232285e00168d20269131f56050763a8c6b0000b468263ec04d2753f848e50281c120a7e832053e8362b305cd3030fd60f3482286c48532c00027, 0x6f0005443442c00101348b4ea7f1a40a070482ac1809c174cc7847419f93f06179b81cc3663687f3070164c4406f281142a0f260dc0003380ba07649cc3a3e44b3000d3748187e46, 0x3b6848894a22c6253452dc6c0200404dd0d391a45a758140e09053f419029f4121068c0170bd60de1fa0dc0055f355564675b0db4ed28009924a262ec040002835aae000381bc05, 0x86118009f1398c8c8a7392088a6230004c2e581309800783a0c62376432150b26000aec506802026e869c8d22d3ac0a0704829fa0c814fa0d08821a3005c2f583787e0269035d2d5, 0x3a9b90484869c9067e8341d03084f8084c7d06931543f699182a0513a28804855a9888365a80800dc76016130a6c42c470c0280068264f9f41a4c550fda6466e3b00b098534a1623, 0x31ba888463f1e1f6817e229fc487fc01104c000482246230004e283811800572b24088002b8351d2e16801d8ea3188c00157abe42a007c3dc2a0032bd80a00809a60503824145a34, 0x26000fa1214264de920d810e0aa173ccdc00263b0fa28010142a7e3c3ed02507e27d1cfe2cbfcdc485022862994c078ea2e7993000aa638fc58d33a801110037000fa28010142a27, 0x7b0c85a1519001f4497dbf13afd280b4007d0108c440b1682c002d35234244c344c25c2d000210c870d930007d140b4990e901fc160b001f4504c091a25c6e189c12609554da6647, 0x6381c2eab6a9591600598dd36553a80262411fa7ce00032c70de0032c5c8c0032c4032003e8084622059c8246b340ca5c6e2bc35548d0c119d2f30c9c0160098130dc0032c061d14, 0x7438124004d264628b0002cfa021188a2819879411c7f091c8e0e241c7a3eaa3a835673745b4dc607420598eb62592c00233e82e28198794004223f848e48e382a8eae241818b884, 0x2854fa231102e28198ac7a1f168fbe8fe50230491d183920e331a8d9bce0e225a491a0d59cdc6e435a14466a10580166372199142b8318e148430022c5cd3998188e82420bd611d, 0xe1a93a740928400933f868d48b1326800050a92d26fa08436292819251321c2ca3932004e9d02499004ba6eac4a0021c780843526002a90d66fa9915c929d2580172ba2c10c0002, 0x5620472781300004050a82c96937d264e46a50899548b0e0a13ac220cde61281fa0ccc0e0336c16000285496937d2866447561051a264587050c2508000a1525a4df49f22ccd3430, 0xcb5e2ae2419fa1f1623462331a8d9bd0282421c63a077197186c86703c2e5b0780182d52d96c013303059c6f264190baca408006439991e0960005a718047014a2532b954b25c22, 0x5d92992c10e94986e812074000f05b01389f22ccc602f45a8114314c0798625123a44a0009ca0260005a7180479983c310d8a4a064940780016c04e11e6645610084c4b562508314, 0x3e8921d0002d38c0010142a0f4fa74e84599868267e0e8945a5093c8c4d256883c006593098007821abc4a0005b001e744e27c8b330d314d430458bd6025242993c8818a406c8f, 0x350c116b0342385ef009a0cfc252cc54e1166bb888d188cc6a366f49079862413225523d0e800a62447898009f6620908de1e9714c89649203c8a0f0001e0b4e0080a15190744a1d, 0x1300458b6790b8c8b800800169c0e92c1e026011d592e8a1f83841998791ab31347a3e8322a611e2e482e002f20b05d0801000e0a8a4170005c8b0f0001e0b4e300049f22ccc3ac5, 0x46a0dc416033c9c6640397570731c03c001d05a71804725ab083330780a5d143f0703c8d4191402660b0396cf21719170010002d381d25b008eac20ccc1e0297450fc1c0f2356645, 0xd1a052f17819002000082d38c0228613f0d8a4a0649407800169c600748e4b99ab08b2e20c51c48300b0c1e843881cb8e30080016016187538c02392d58419983c052e8a1f8381e, 0xe42ea71f8dd524557390b0b120075805f302803a002895d441d001207633540dc7eae0b80002aa20a3a612d2f1a81621078019ed03082c0039992c804000102d809c0083e6647, 0x5385c002e570c4b0bd0ea70e45104b60f6100480162ae2c0c400657238474603a028164d462b83e5833af43a2e000e42ea71b8fd52450e98962e51c0b980562ba943a002d1813c2e, 0x2a829b856089f022000e989ca102d1819e4d4607cce04052005c000ea70e457020290c10773bcc61000195c2e41d0b812174e1c8aa3105360c60c779e4ae0900144aad8188002e37, 0x5021b28206010001d048b8209c3915c08086b219041302000125a2f13d9e2e00024bc4f058440009310b822b15e160120004989ca112d1809acf08800ca0931395c63a0b8b93872, 0x2f02cc0215619c6e1738a6c8e422aca1cc83368181c226d830006504930086b599c82e415611c84c0944acaa7d141b6582206000121d089c808084321c3604000c8081d04a70e457, 0x62aa87f3030028e82e001047f300b8016637088008f37940081e02000041eb3269d5a80c048201e002f02cc0ac4704c42100e1b410824206c100065b34c2100019408b3049ac980c, 0x91c646a128c1161f05840922f000042231238ccd43017a2d601f64b18c211000048e1a629a0e830469b8c0330000422aa1f85e602e301a8169d3a07c2634458a64822918c40001, 0x6875543f0bcc66060059d0146a1287c5a340a8141a00008e43a4f6a274ae1d000046447178755e4f2182d3a740694034d7168540a6d1a07c1a000091c5e1a341d0608d301b85e00, 0x25c34300d000c83aaa0692c832d9803400010eaa8649f1fcc66060059d0146a1287c5a340a8141a00008093e0d228c4641d550fe63303002ce80a350943e2d1a0540a02000042232, 0x7800020206ab266454fcba28110e998e21f352cc9a1d00004040d564cc8a9f97450228320b882c81033c9c66403ae02e6a270e0e61d000043c210b8021a1808800043206ccc8a9f, 0x339e03e344581444157ebe9f6fc050000401474c25a5e3382c420d00004040d560741f2e4fb145caa35180169d3a07c0634458940a220abf5f4fb7e008001d0103559143803d54c5, 0x401000aa0180c000101cc6285e0782c1a6005000063207cc25c0a01800023296978f00b081241e0007c06509401ab11c29018000260019d0060006cb8140f00008026005a74e80a, 0x2b82d3a4d9910c06000080c08d459934aa0b081f4469b5f9651c1c10c04d302819b6090d094160f0884a50101604b7dca073e4d49cc4048002c066f82400763d0d41000008101809, 0x92aa625e0782c1a6001800020201c50330f0235012b32695416103e83122670e048fe120000566553e934500c6213840900600050272203000012795e649d04800020302350124f, 0x5685835123444e6e120019622160000c020a4682c2e215fccd340d08238d6590d04dc48307b8dba071f4dd14731004800061e9c41e000100d17335189112989b8a9e00d000040714, 0x2690d67320493d3a506b8b42a050f8d00a00050100800050481400018051a120f8d11605180842ac299888512090b5dfa11911e1f6fc0900002030523416100b8866612191261e78, 0x594c1c7a07001e2f015858000b04840068e35964791486854000500840200005829661200024020a2782c00050082c12000500404032690d663227cc8e80533c347805000101401, 0x844266e08033940e3e3b808013316061e4820a05000090800c0a0a09008086780a44d8974a844b23c0b4cd7f372a83946da04019ca071f1dc1c000902cf4850406d507c1b0200012, 0xc2213088000c0b35844000e01ccc0600010240617070000c15040000401048840c000480c0a0a09008081033854390134c0922960743423032c85078bf82090ab0575a8db507, 0x4b8c1600058401259048000c0b4702c0008020280a0f02800260a03038040d05000220a0236808000102c140c050002213090181626088001c055f84c00060122c2200040450608, 0x6040100440010002808730200016040401c080005018068a018000a039b80c000504839ba050002c14041f0280005]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 480904 580256 autsM_0 autsA_0 autsB_6 specs_6 [] 9 9 511 63 257 42 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 580256 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_0 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 776112) = true := by decide
private def ptags_7 : List Nat := [0x5e6710005e471000524710005e2710, 0x526810005e481000564810005e2810, 0x56491000524910005e2910005e6810, 0x5a69100056691000526910005e4910, 0x569310005eb21000569210005e6910, 0x5e2618005a2618005eb310005ab310, 0x5e661800526618005e461800564618, 0x564818005e2818005a2818005aa618, 0x5aa818005e681800526818005e4818, 0x5e491800564918005e2918005a2918, 0x5aa918005e6918005a691800526918, 0x5ab31800569318005eb21800569218, 0x524520005e2520005a2520005eb318, 0x56852000526520005e452000564520, 0x5e4720005e2720005a2720005aa520, 0x524920005e2920005a292000526720, 0x5e6920005a6920005e492000564920, 0x5a2628005eb320005eb22000569220, 0x5e46280056462800524628005e2628, 0x5a2828005aa6280056862800526628, 0x5e48280056482800524828005e2828, 0x568828005e6828005a682800526828, 0x5eb22800569228005ea828005aa828, 0x5a2730005eb328005ab32800569328, 0x5e47300056473000524730005e2730, 0x569230005687300056673000526730, 0x569238005eb33000569330005eb230, 0x5eb338005ab33800569338005eb238, 0x569248005eb340005ab340005eb240, 0x5eb348005ab34800569348005eb248, 0xa9062010a1062010910620108906201, 0x9146201089462010b9062010b106201, 0x9c46201094462010b9462010a946201, 0x91882010b4862010ac462010a446201, 0xbd082010b9882010a98820109988201, 0xac4a2010a44a20109c4a2010944a201, 0x9c4c2010944c2010bd0a2010b48a201, 0xbd0c2010b48c2010ac4c2010a44c201, 0xbd0830109c883010bda820109ca2201, 0xa9ca301099ca301091ca3010bd88301, 0xb48a30109c8a3010b9ca3010b1ca301, 0x9ca230109c8e3010bd8a3010bd0a301, 0xaa0c40109a0c4010920c4010bda8301, 0xbd8c40109c8c4010ba0c4010b20c401, 0xa24e50109a4e5010bda840109c90401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xac525010a45250109c5250109452501, 0xbd925010bd125010b49250109c92501, 0x925060108a506010bda850109ca2501, 0xb2506010aa506010a25060109a50601, 0xbd126010ac526010a4526010ba50601, 0x8a507010bda860109ca26010bd92601, 0xba507010aa507010a25070109a50701, 0xbda870109ca27010bd107010b490701, 0x9ca28010bd128010ac5280109c52801, 0x40bda890109ca29010bda8801, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0xa400000094000000840000006c, 0x12400000114000000c4000000bc, 0x174000001640000014c0000013c, 0x1b4000001a4000001940000017c, 0x44400000334000001d4000001cc, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x78400000774000005fc000005ec, 0x7e4000007cc000007ac00000794, 0x8340000082c0000080c000007f4, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xabc00000ab400000a5400000a44, 0xbb400000aec00000adc00000ac4, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xd0c00000cfc00000ce400000cdc, 0xdec00000de400000ddc00000dd4, 0xe1c00000e0c00000e0400000df4, 0xe5400000e4c00000e3c00000e24, 0xe8c00000e6c00000e6400000e5c, 0xef400000eec00000ee400000e94, 0xf1400000f0c00000f0400000efc, 0xf3c00000f3400000f2c00000f1c, 0xf6400000f5400000f4c00000f44, 0xf8c00000f8400000f7c00000f74, 0xfb400000fac00000fa400000f9c, 0xfd400000fcc00000fc400000fbc, 0xfec00000fdc]
private def c_7_0 : List Nat := [0x5a1fe5e00178ba5f61174011da55ac00ef7ec2e594ab38143f6aa5002d169b5001047e19da400e07d9e6d00002cb00a0064b50c3670002a954a003bdf739130fcfd4a0002a940a, 0x279a8d6cf27801fafe2f3fe030281c020d053f974b85b475b11f6e5ba884d6e00012dab35f83adc0008811676d002084c185ba2c776c005a0763b004211b05005a20b00005a200ff, 0xb8802d03fba001fa7f7f179ff01815b20700830983167b95cc008b840d8b854482a8248f4c12ae40025260304c415c400140aa6ae00009859336f005ad205db73052c5c2d92d84ce, 0x5a27f3f004f69b3f9f801df1da0dd80168a15080168715d4016870dcc016b27dbee08e4cdc4249447a549a4f003f5fc5e7fc0605038041a0a7fb78491f71b65ccfd741b59d5454, 0xbb002bcde4c9e022da1021828154d5d8015c9dd3282c3a69fde0f1a13c9f2f37c3d5ed4b005a1e6f3005a1e4f20020df54200566853fa0d04012c9cd0a9776bbcb000ef9ccfe7577, 0xb151001449ccea74009dd0e8800a0ce689410050e8b41004b2b94b9dd32bb61a0b0e9a7fbb59eee216cda812074ccb0016738b68ec776fddc014ca69feec751436ad42006a193216, 0x51198007104b1da6d162998cc00bb02814004cd0c22debb0029767369c6c4d303a641204689d8eedfb100042514158800b76a1469600a630e9b763fd9eee216cda812074cd140161, 0x5bb50e2ac319a4d01969b3140762faf4c600a35dac400b9dd6835272399d2ea75d92c466a35d8cc0006908507ebb0013266b50605c8b231f028154d198000a089d45042332b89261, 0x2b014ac000688c3f9cae5327919a085c7c0a05534ac00380f2790050c7efc1f800c61a561b4c8ae38815a7436f1d8eedf318016ed402a3686516853680ac001f9161a0d0007846, 0x50e9941b12352605051d47e00aaaf1964b05000c60a0a8680ab76a1500a00369915c7102b4e86de3b1ddbe05000d878b70a800141a1b1187e829c8b9327c0a055340a0018d5863, 0x1e2dc34000b105defb7eb85c569108840016a19e67d5970b884282b4b04bebc480308200108b992d40c1b5c6a06097442000181da816000fe874c46a65261502828342720858f805, 0x34c2d2d430632c4200a630e9af93fbc1e2f8793d9e6f50d002874ca0ceac344a2d66e7759fcf4ccfe7fc060515aa395cf1774c61d51975c6ac91b1f8168c218e0680a00bb0583436, 0xa952ece3b0187cfc160050e981561d36ef673faa1b20711da82a00ac856a54bb38ec3e073f0540141a350dfcff80c0a09158045e0f1884466131a8546c2c158e1f842150007d9218, 0x302682b4971780c003e834fe7fc060504aa395cf0074c1dd508763b5dc0a062412c4b1f80286fa0d5668346a38569363a45942cfe7fc060504aa4020f08b302818904b12c2a00, 0xb400402009f542b22100804000c7eda69601008013d430604ce839aaa412c4b06002a54b30b259851252fc72004f02aa4135aa069670538bc60a909800965c2da298439241415a13, 0x1d8eedf0a802a54bb38ecc21f289f812046881c18a74f9b4bab53b84c00101521c180066b0090070050e99419d519f41aacd3ae7759e8547f52a9d2c2d671d8043e7e5501c0200, 0x1c808c4981f801a4d82c1bda639002d1240219802d03319000b85b25b098e482c8855a2a005a06421002e9785d0b002874c00a013283a684dfcff80c0aa89305055bc745db289401, 0xb1d92ca02003e81a1ab5564308b210c9543329a780c001f974ea5b4027946fa0686ad5590c0c516421daa8726e0134d3006329f15e4701000ea2a40279f40d0d5aab218458c87633, 0x3001bc750b17566020316d00fa0682c356aac87c30982731cb0dd28079480200019f40d0586ad492ac87c303257018007a40108805c593084206001d47e025a1b9a6063d202cc53, 0x639c80c006f1d42cfa0682c356aac87c308b4c0ec0cd159955bad63919d8e06001e9009941908694d590e4423a0f2846800b40e8740068accaadd0f826d439001c00c33001b8ded8, 0x56858003224a2d5c1128a6434fa0b002994d0d5080c006f1d42d52012d466d15981816c219124aeae01000905610ab4160019acda2de3a85a98551a3e81a060d5a98cd2ac87ccedd, 0x3c01ab2160d5481b6a0f860568b1d9113642a3200685b5a8ccd8a700801acd82918188cf250d000114cd181a0d002f0ba5b6086800780b2f1768f2e8391c160001aa416611204250, 0x5f824080e688340167a54141a18411f86c54262a81a00a522c76b7b92341a54b0834007a400d81a00a54cea53202cbc1a05005a2600d005a2620500566b402004b28343ae8140202, 0x79bc82cf0788040128ae4d805340b002d13702802940100800020296cd2b73502cb9fcff80c0e010682836e8263f5bd205d2e2394411022cc0200a5416ce0db7a40ba5b2e2391eb7, 0xf02c00180fb248200ba09ad4345100d3211025b5a236058e54c1e1f80016c219124aeae1b0000726018009251570d00168928cc01689006800f07885800012f4764efea94e1e805, 0x1b0023a5e7f3d1e6f20b4e00b27944da691e8f86a432291c90663fa5daade034c811ae6d058556ad32ea7c6ca55f8a46c002d9610161101c4f8db1c038527b1b00166d11b02c72a6, 0x6d52ae0100529fcff809fe05038041a0a0dba098fd6f48174b88e515b41a00a954eac44005a2b0390017a3b1e93bfaa5387a015e6f20b47e501a9b486692291c90663f208d86434, 0x88c1e250589918140f485bee09923828015faf11c00fd7f178ff158b4301a3687c42231289919ff01824020f052e92d748e4b03c1e0049c508c00b44386c00b44341a00008d87244, 0x28880f9dd32bb3ca68e404360002ad5520c22c656c1349c8329958341e00b44a81a007e82adc90b7dc6e09905001fafe2f3fe027f00c322b5406c5aae361cc3eb55caec122100, 0x190d03e000c07c82ae14108f4180002aa401b50d88f604cdc08c28172181e419acd01e00008d88f60055aaa47a418601e8ba610a9a41230001444a90d82cf279bd07359add72ba36, 0x554ae775723981f6f22006774c9e53472e9013aaba47b0264301f5102c76610881c2610758a05a9c549008a17662292e6801001027c1a91522b2108a0000aa92881604058001552, 0x141748a104fb7c1c293d838002e16a71524012b7c30000a82aa573bab91cc887581d6a6d6bba1d2ea038002a0aa917454b836991a6c9399c4b4b10390c20253e81c0039745682600, 0xa580c180c0002aa40f088088973bab91cd5c09c9e520d959042a1fb7811ae6d5a9753e0e40030b6df528a418002ea7c140707060f8281a91420b25f0841c00168c1521800061027c, 0x8001e0a2254ae77572398055c09c7a4f1f948681b2195c883f23920cc7f4b2080d320405b5c183c3d01c0400010288952b9dd5c8e6ae04e4f2906cae3d1f0d4864523920cc1e11, 0x24084a0ad040008226038002e250f3200c00b5806774c9e5380403005a2a202005ac02010002889520083ede020b219e4f37a0e6b35bae5740c47b05144e2d4cb71b48504820e4dd, 0x5481c016b02a58d06a670180003b5dbee0994225024954286c0a002780c0600b5dceeae37200dcd34744d66d380280c0003b9dd5c606038200600040294c3204000689d530841400, 0x1d31ef4f01000100101004000602821ec06000140c087a8180005033d010000313de606000189ef203000076b0b018016b018150c960301d502e1686552ce0e9ad9e05000c45e30, 0x108ea98b60580401681f02c016b018209e05542150814430b80ca9b51203a60452d858c710091aa0a190d15cdc04828000851294766d4e2d4700a0013c1005249854406005ac0c01, 0x448ac6ec559888463d6b0100003b5a140207430100200b5850249902000076b278210aa8420510c2eb501814cf00a894a3b022715c9f049346eab008000a010193c116b190d1614f, 0x200406a8008000401168040002038100002b580d0c02005ac9e05b780864494580800020401077745b808004f01dac100500812de92b8212d48b4618438b7]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 480904 776112 autsM_0 autsA_0 autsB_7 specs_7 [] 9 9 511 63 233 44 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 776112 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_0 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 514720) = true := by decide
private def ptags_8 : List Nat := [0x5e2b500006c0630006a0630002e063, 0x568b5000526b50005e4b5000564b50, 0x5e4c5000564c50005e2c50005e8b50, 0x5e2d58005e9350005ab250005e8c50, 0x526d58005e4d58005a4d5800564d58, 0x5e8d5800568d58005e6d58005a6d58, 0x5e4e58005a4e5800564e58005e2e58, 0x568e58005e6e58005a6e5800526e58, 0x5e2f60005e9358005ab258005e8e58, 0x5a6f60005e4f60005a4f6000564f60, 0x5e3060005e8f6000568f60005e6f60, 0x5e7060005e5060005a506000565060, 0x564f68005e2f68005e9360005ab260, 0x5a6f6800526f68005e4f68005a4f68, 0x5e3068005e8f6800568f68005e6f68, 0x527068005e5068005a506800565068, 0x5e906800569068005e7068005a7068, 0x564f70005e2f70005e9368005ab268, 0x5a6f7000526f70005e4f70005a4f70, 0x5e3070005e8f7000568f70005e6f70, 0x5a7070005e5070005a507000565070, 0x5e9370005ab270005e9070005e7070, 0x5e9380005ab280005e9378005ab278, 0x439820006a182000421820003a182, 0x4c182000639820005b9820004b982, 0x3b282000542020004c20200054182, 0x6b282000632820004b28200043282, 0x4c28200063a820004ba8200043a82, 0x6db02000543020004c30200054282, 0x5cb82000543820004c3820006e302, 0x5390a0004b90a0004390a00065382, 0x6d90a0005410a0006390a0005b90a, 0x6b28a0004b28a0004328a0003b28a, 0x5428a0004c28a0004ba8a00043a8a, 0x5430a0004c30a0006e28a0006da8a, 0x5438a0004c38a0006e30a0006db0a, 0x421920003a1920006538a0005cb8a, 0x4b992000439920006a19200052192, 0x541920004c1920006399200053992, 0x542120004c2120006e1920006d992, 0x543920004c3920006e2120006da12, 0x4ba1a00043a1a000653920005cb92, 0x5421a0004c21a00063a1a00053a1a, 0x5439a0004c39a0006e21a0006da1a, 0x5cba20004c3a20006539a0005cb9a, 0x5432a0004c32a00043b2a000653a2, 0x543aa0004c3aa0006e32a0006db2a, 0x543b20004c3b2000653aa0005cbaa, 0x10240000101400000ffc00000ff4, 0x104c00001044000010340000102c, 0x11140000110c0000110400001054, 0x113c000011340000112c00001124, 0x11640000115c0000115400001144, 0x122400001194000011840000116c, 0x1274000012640000124c0000123c, 0x1344000013340000132c00001324, 0x136c00001364000013540000134c, 0x14840000146c0000145c00001444, 0x14e4000014cc000014b40000149c, 0x17740000176c00001764000014f4, 0x177c]
private def c_8_0 : List Nat := [0x473dc00532d13510b42895d6a211023440002eb29262f051b048bb5e169ec0065174ba007920478f3423d020f50023d20237a00066bb5e169e60060a05c4dd6f381020057ac08cf2, 0x52c00000d049f1fe00389946efe003b81efd00258be0c7e000a6fa4211d76bc2d3ec00f40cbe800ca2eabd60f64b14dee6c423e1f2007a011f000298810e144413d6a522bad03e1e, 0x2d410006c423f5f05d3b1e1f60e4b1e41a093fc0c00532fa58580a609a204006e9e8f4007cbecbe967e404ecf9001d8ee0f3b00015006ec0400fd178301470323f81aff532106229, 0xe2120e006eb79c0807120000dd020292c5323a1100007e9d8f0060602c0a8002800be50829b176bc2d4180050239b20a007abe5f2007c9ea0503820912cfb652bd60f77c80176bc, 0x8391d76bc2d00c00c17200c04e36f380040040c0078f342041fc6c80001fa0638191fc1604c21fc0048a484508002060c0540422009623c1e00005daf1c45a83a5814df70c200053, 0x51b9c600820a448a37000146a41937800516f14401078211dbc0001b29265d57ac08c512fa5814030014c38515a1616a520da38a2000e14ca21a46944010057ac00446830160296, 0x63d5f4967a801026c833c8790100009028100411fd000011df83357ac08cfe003294ef9003e406030000ca2e47920478f3421b020fe01800be967eb7a040a3b01908e071b900024, 0x40006825b1a5eb067e81a12848211d2ce06f38dea00284052d090037859010000d04b634bc878f3421b00d00003056cb60000d28f92f3d406008020602f542141f8f21e3d40006, 0x41100aab85a15c34b54493a1a007ab2926b057be60003412da090b123192cc80e42880b827ad4ae1b5a154a88e86801eaca582bc06b6852dd9037632f2170c00309870b003256f0a, 0x6b74f6983e264287b00374f67b0004c72b11e8451ad800329b0d96680196cd6580194cc670019ccc66000066941401eaf98643438062f80c010001ad9eaca49c35082c4b2c15ef9, 0x258019c2f1fb352cd80032ca0026680208c16db699a474c8bc7e964c80208c16591cf67c7e418e0fd4c800267c59119623d08a34f8001f0491c7c004108ec12d361f9064b1c44829, 0x66801facf671d8cc4b493652ccd26a1096000503548d90004c0809842483e120f2b924001f9f0f80067b3996dc4cb60d8843e3f40a0602198e04b04c21241f090795c99001c4ce4b, 0x25a3896000a8e50e4b0033d9ccb01264f830830c000cf6732c04fd259a8e00666a58608471a8d4832180005830518c000cf6732c044b033352ce0420b146a41912c00ce66a120847, 0x2d2e9b6000b040c2db00365e8104cac876184436800c1341a0003f51be0d899590ec3088518007ea3423cdb2001fa1132b21d91910b11e85d1aa300115623925a1c2c99000f87e84, 0x7a04146686d1b096db35b6400fd3d02858763c1841c79318347c7f358247084719ac00fd3b1e01c6131914180b6da74964b001d9fa78071e4baf40486510961f841b66131a1c703e, 0x38a603a1406a5416005daf10a5a0221016002e9a1964b041887a741f940be080012cd05d059dcdb052f8fcd899590ec8c8858820303d46820000e0598c7c453a8bc7e9d058007ed9, 0x59118c2ee0783c00351f2e83a0067b3996306c82016020a00005064b1ac040067335f40b0033c10a305b3010000102c5e504b02c0002833e1fa0b4211d2cfc051c0ccdd2d0a51e90, 0x50f80013040f400361fa10100067b39960818210d83d0336404fa01000d81d7e819f078318387a00408fe02504b0c000cf6732db08436018100f04000d8847a010ec5d0cbf0201d, 0x4e8d08abd4f1684cbe1f0004e36128c57a9e2d0d57c3e000519ece658087cd8421b03a0f7e9d87a664919cb096052684c2e5d00800020a33d9c30421b1fa76333e1243d339612cde, 0x2caf49a294f92c004f15a80c20025b3d9c471f0d93a615e9657c4f15280960067b388e3e1b1689abe4f8d4509e308019ece238f86c3422af4b44d5f27c52284f12c003613a588e3e, 0x7fbc0349111bc40a000d0455a1a003b5d8eb821ed82ea73ba5d0140033d9ccb0a0086c3e2597d2cfd6f028ec78308386a6301001fa763c038f26f0689148610033d9c3e2392cc2be, 0x22aa8a41e470f800056cbd1ba14820912cfb05b2840d043b483ed45405000056cbd1bb02819b1f0766d8302800028fc267c423cc0a002897dc8967e8145ef606028e0dd72b982884, 0x30b781414000d894491aab8160002b64280b4214e04963d0bc0a0002b66080b2fa59fa243d3f0e05a149c54a0d18a9816000a014a6fb05b2840d043b487cf76a2a4b00b0032962a8, 0x58305e764203c080a1e869fe917808de20b00378040505174ec0b18019080b001a0ecfd3c038f27a0682c587f42024160005984160001014406c2f8fc7c001b02cbe96138504000, 0x12096c690304cbf060e3399e05000080a0200014105325210d9077d3e0ba05000080a3e7e82c109609be1e8763c03c1c08000d87e100e98c1e0004258a64a42020003e7e8080a20, 0x982d080f5890824b705800264659048708a0900026842283d64b82203c004508ac9123a0780026b68230986c66442810b122845643b5c170868d058002642232c82441470200003, 0x7038c160040a0a0c0b0e800060241328ba9305868be960506800036733da0d265009040f58aa08aaa0d06c34000280c041a5b934988a0d000aa544706800ca6a354b0d654b5c1e00, 0x580156d40280006020280c00b6028681650424108e050001406025b02c3a3c79a1016000d01406025b1a60c967e3f5bd0942381c61d000680a03012096c690e82dfa967e37a1284, 0xe800724d5587400942f3e5fc1a558757a5a5f09898a20d001285e7cbf8b2255f284764e5607400942f3e5fc461cab17a5912af9424e0d000168436019e8fa083f016004094078fc, 0x6981416fe0e868324d0fa180a004a09cbcfc0d06800f965b45a6052f2504efe0ebf0464d5e87400942f3e5fcfc2c8957c9d278e95823003e5025e4a0f108fe0d0757a595f0ec9eac, 0x459243c8a078006811448740002678699c1a00068a0bf0d000b81a600680055282cc340040940320001928164b058000af257979f29413bf846bd2d2f870264f02c005e7ca5196d1, 0xdb06160f0000d94482baf554371c2f836000182d081907b294e580d2d4921b45068000305a10320f6529ca6582aad516490f22834000182d081a013299cd06903d62a822874aaaa, 0xc801ba0107800160f0d065f46c0e3f40c5e3b198b0923382c00ce0d3e59e1a001741e0b0e3e0d8530d2d4aeb40f955161a0003cac2146068000305a1032ca07a9d5eb029b1034b4, 0xa86c0036421108c8c5885c68890b8006c842e10918b11a11512b20b86800fd0c9d814960984432007e81822967e37a020a421e0280e1a98c32001b21032b11a045121100108246a, 0x4604400420b22c2400040d8341745ac86a45452c42a11000d826110ebb962ef04049060778820000b01809890b07bf4321b3b1e01c63378d41e007c0292c360d22c2eb21a91514b1, 0x2fbf52caf40bf21297051e01c793183424840a38c701400018127f0900024050280016034a1780afc79014008167b2c1e120000c160f2f8446c6c0780006020882024b122ac88818, 0x111f428007e9d8f0790701c000b0181502af7917d2cfd0a18014dd4b8044f0b623145ec7423e1fef0038557459132e4fc2d111f402000594882ae0a801926a41bb9e2070380016f2, 0x14ab936380c001badf7085c000b2fbf52c0103829bcfc32850e473201902a000580d2c5f053784e142d8b85eb95309464a50a00016034b17c0a0a403784e2f422e9f059132e4fc2d, 0x3041e8060001cecfd06035bc9c09119089b718a418000182c02812fa582a0d0c42d88143b3f212de0909108140000c165f4b0541afd0081502e20b8b014763c1b9f80e091bd0849, 0x5838b43b5ea70902a50854000305839422518af5445a24af81c000580c90575ea88b4265f038000305bf4ec78070300c8419854de491328818000182c666e378e4929b510a02a00, 0x2c06065f16492bd1c8241ca24d8a00c000189c529b04800063b0a89c569c03001fa0c0c21008f8031902c468419412040000c16337105c140e0aaf8b2495ea8872284d8600003, 0xa4c0c0000b280a000097408000182d0205008081e206242dc4170217d2c0a161d80e847e0481a010002c060500881020f1e21020137a010000540804283c020040004360cc0c04, 0x1010026c00800120b0180440010002402cf0080002ce008000e0504844080004018060b0481408020d8080009010080007018141208040000e0579024000b02018be960501c0005, 0x0]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 946323 514720 autsM_0 autsA_1 autsB_8 specs_8 [] 9 9 511 63 264 35 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 514720 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_1 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 1546160) = true := by decide
private def ptags_9 : List Nat := [0x5e47100056471000524710005e2710, 0x5e6710005a67100056671000526710, 0x5e481000524810005e2810005ec710, 0x5e8810005e6810005a681000526810, 0x56491000524910005e2910005ec810, 0x5e69100056691000526910005e4910, 0x569310005e92100056921000568910, 0x5e2618005a2618005ed310005e9310, 0x5e661800526618005e461800524618, 0x566818005e4818005e2818005a2818, 0x5e2918005a2918005e8818005e6818, 0x5e6918005a691800526918005e4918, 0x5e921800569218005ed118005e8918, 0x5a2520005ed318005e931800569318, 0x5e45200056452000524520005e2520, 0x5a2720005685200056652000526520, 0x568720005e472000564720005e2720, 0x5e492000564920005e2920005a2920, 0x5ed12000568920005e6920005a6920, 0x5e2628005a2628005e922000569220, 0x526628005e46280056462800524628, 0x5a282800568628005e662800566628, 0x5e682800566828005e4828005e2828, 0x569328005e922800569228005ed128, 0x564730005e2730005a2730005e9328, 0x568730005e673000566730005e4730, 0x5e9330005e923000569230005ed130, 0x5e9338005e9238005ed138005ed330, 0x5e924000569240005ed140005ed338, 0x5e9248005ed148005ed340005e9340, 0x8906201005ed348005e934800569348, 0xb1062010a1062010990620109106201, 0xa14620109946201089462010b906201, 0x9c46201094462010b9462010b146201, 0xb5062010b4862010ac462010a446201, 0xa188201099882010918820108988201, 0xbd482010b5082010b9882010b188201, 0xac4a2010a44a20109c4a2010944a201, 0xbd4a2010b54a2010b50a2010b48a201, 0xac4c2010a44c20109c4c2010944c201, 0xb48830109ca22010b50c2010b48c201, 0xa1ca301099ca301091ca3010b508301, 0x9c4e3010bd4a3010b9ca3010b1ca301, 0xbd4e3010b50e3010b48e3010a44e301, 0xb20c40109a0c4010920c40109ca2301, 0xb5104010b4904010bd4c4010ba0c401, 0xba4e5010b24e5010a24e50109a4e501, 0xb5125010a452501094525010b48e501, 0x925060108a5060109ca25010bd52501, 0xb2506010aa506010a25060109a50601, 0xb5106010a450601094506010ba50601, 0xa45260109c52601094526010bd50601, 0x9ca26010bd526010b5126010b492601, 0xa25070109a507010925070108a50701, 0x94507010ba507010b2507010aa50701, 0xb5107010b49070109c907010a450701, 0x9c528010945280109ca27010bd50701, 0x9ca28010b4928010ac528010a452801, 0x240000000c0000000409ca2901, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0xbc000000b4000000a40000009c, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x78400000774000005e4000005dc, 0x7bc000007ac000007a400000794, 0x8ac000008a40000089c00000894, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0xac400000abc00000ab400000994, 0xbc400000bb400000aec00000adc, 0xce400000cdc00000cd400000bcc, 0xdd400000d0c00000cfc00000cf4, 0xe2400000e0c00000df400000de4, 0xef400000e6400000e5c00000e3c, 0xf4c00000f3400000f1c00000f0c, 0xfa400000f9c00000f8400000f64]
private def c_9_0 : List Nat := [0x7437ced28001b8e2e25d800a665371c5c4530045d3b285c8022e8d1cc72305d2cc6d9319299b8e2e2561bccaad4e8d808812b00152bb29b50ce561794c00a75c8bc5e003294d7a53, 0x6bba134993a179b0c13c9e4005d299419259944bcac3949011460f0f3a1325a29801d47c2b000bb178ea34725661c7a412191c964cb929ad525280228c1e1e74264b453002ed7a5a, 0xba6c006f21bf086007e42a52417e000e45620931feb45bbf8e8fd703ec4c1f4320012fc003edf8fb00324a72e9795a5a7949105aaff953fa58fd7dbf25000979bc08a30403c3a1e, 0x8a4c7019000e482bc3e000e875741d400c93794d364f21cbcac385a244ec1174248e8416e90c004f3910d68921c029d47c2180192539410d240a0228c100f0e879ae9a4c979829b, 0x1521808104ea1d3e210800087178c23638198dc659272379f0dc9270010209d43a7d122125800871746c75926f29b0e3d2090c8e4b265c9d5b0cb6e9a8f86e69ad940927012c3279, 0x7fbf9fafb128810aa9430244a0032b50546715002525637c613b19022b558861b0a801369a864006f29b2487178c23638193946e324b56841b0e038ab05c366ba181e04518400117, 0x50090aaa717000a610328a8c7176a274ce6c0227d0c1a1227140a72a84001299b958322e99469ab34153edfefd7f0a801298e15a551b151a5fe255a321fc457ecadf62e001625256, 0x42a532f009f124010000414db008003a6334bfe532a9b95832fe7ebee57349909568c82287400bb8b8b8d69f0da1844ae1bac4641d0006c3aa30d8022ed44e99cd89f0d8690c9c, 0x5a0bc00bd4d1784a000d828acbb75bb1daef789c9beda3a031c0a33803c3cd70c8e092a94d2cc5e1f2a33032005a2003e190015976e2954ddfe700cbf9fafb95cd264726fb80e80a, 0x43b4d400c0a3585e005db88e025391d5ba250037dc07412800a6100eb257656051f1241b0ca245e723b045d00c4389c66ab1293c70910500036892b37c18a3438784e33558949e38, 0x5e141966b3635020005e36cb20a0014c20bb0eb2402568e02a30253e248369f179ca36df8c831129d438840200298403a010515992253e248369f8eb0e3c89904864725932e4426a, 0x8248365d12ba01e5c4190e5d2d993ae672c764a9daf17790c012f9832e629e4488c860097958ea9212b71d0766f90168b85b9889acb652d8d42f001681899518784a0000b6c1475, 0x9786d12037403146870c09c66d7450200cb0018025e7607a8c2a0c73b8cee030000578db051765e561c841242f0d895d00f2e28d062921a246ab04500c020000829b67597af0ac39, 0x6a784a0062358ca0270ab55e42202902000979585ac4718888c92050025e560080c0c0a0180014293b2c44e2d73b8cee0a0000e5e567409d623062b904846490280086408e40c00, 0x68bc008784840000397959f6fd7f005d00a43c2420c3840960c0a003fe05001280162871b224348a140dcac013b9196a9412040f02535b51645023a718ed92b9a15010003498c69, 0x5869149414109fe5031a71c23f528e080a9140007e44540fc00d4659ac840016889a26936b506a0097959f6fd7f00587406a8968306a14228744a2d1a8e101a0b512e9a41e946e5, 0x97958020a140bc70921c919aae4209e8604a72a21667373335c217332714e55050007035588e000301231470003b9edc82f00028072f2b3edfafe008bcee465a8d562871b0dc4889, 0x50025d2f984c8ad2d01bae6333963b254ed78bbc060097959f6fd7f00c14060d85d6a287f940c6aa018013e6b363505000979580239232a9aa410b8025e0a0da246836588280003, 0x5a931002f74cfcf47b1812946383101d90d2539601cc02a2cc0e0001aa5b4581c0005a48520bc0003009dc8c2c092d4b27255368dc1700140c6aa09001f50a9c0281400230b02481, 0x392a9b4c80493c3e8503800a0aa04020002a0e8200007100480e002b00c0e081c9656a07001580601032a8826e5a9c832da021ed460f0435c10002b05c07399d4ee793d9f0044c32, 0x3b80e391b03c6232280d8186ab1438d86e1a1c25080a452934120001804ac077dbf5fc257fc10ee4682c1c2008392d4243503801b4c8310200056018040f2a959dc8c2c408216a59, 0x4f8d042aa4eaec080f0000414032b47236078c46412fb7ebfa030382c1c20463b819243507000020a2b118ee038e46c0f188c8256a922c9c836da449b954341b2c4120000828ac46, 0x118613c100000c130400828ad1c8d81e31197dbf5fd0181838000105158071c8d81e31197dbf5fc7723026030382c1c200e0d8a16a593903db4090000c020a2b47236078c4643689, 0x5503800090180414568e46c0f188c8d05a8974b38f43068220d41c5005c000105158980901c7236078c4656210030dc602f7484800010500cad1c8d81e311943ac4121b0aa253ee9, 0x679e1a06c4906c201544a74420100038120300828ad1c8d81e3119078a036061aac4602467818000300828ad1c8d81e31195aa48b2726d03d0e150639c1e000700414561c8488217, 0x781c1cec078001c077583c000101a081c0003440140003004070f030001207034380c000301e1a090000cac0700004070c03000030b0180002030515a38078dc62320907018f6e9, 0x481c1c0101a043697082a8dd1d4f8a23cb53905db4180f2593c540c0008a2b4006000060181c120e00c763d1f9144a4713924564eb9288482e00018062c9509000025f30b082000, 0xf2587a8f3f0916a261489dd01100004060603825021b4b841541831c4222b589c50245e558ccfe3a04044a28e59030100007231441f088000c090181e20110f0214645062dc1000, 0x1dbe1ec110000406090703c103408a10361949475dc228f3c13ad479069e6984a281e83b2ab0810000702020110ca48442e5e0b05ace0880102921006400010183810341906d187f, 0x406c3281494763c260887434984a280a43e2aa9966653216dc2110000c381a51868000101b092c1c4c280a41d0003c1c090180436198ec79dcf0793cc109d6a06930945015584f9, 0x28a8410000707c3e0001a8c42000886524210c8001c190c80012078988c00068881800110e86042225a88c3000070984600074784400018a0420001c743a00018052e1c000380203, 0xf2d432110e080421006011ac140ab04080001805302100178c01f1000002c20f80030110e0403c1f5507800093187c000e10078001805018471409064221c04084fa1e1d22d201f, 0xd3e11000280c0600020080c0301c46bc6dc50243c2d2dce4767401800072301c00040603000070490418000202010000393010000887020180502008bc550300800070b01800, 0x400030041881c3219000057e19000444018000282e170000c36170000d401500025e60900025e41400005e0120003c02ee07800202108800141a0800018040e04178070505c220a, 0x38220f2a8380006080541e000487c1c00030201200080443a220784828090a949f2080400010f47abdc10000b810100e430f1ecf8040001c32070000808062909c3c52af15419, 0x3004020008044300a0a8203e556a1a802c65d034160202b78020008840140406054101f2a84c2c016281d78db2e00400015f00400090180c000300a540600070181e0e0000d3c0f, 0x1c03]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 946323 1546160 autsM_0 autsA_1 autsB_9 specs_9 [] 9 9 511 63 197 35 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1546160 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_1 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,5,6]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 1043824) = true := by decide
private def ptags_10 : List Nat := [0x5e671000526710005e4710005e2710, 0x524810005e2810005ea710005a8710, 0x5e681000526810005e4810005a4810, 0x524910005e2910005ea810005a8810, 0x5e9210005a9210005a891000526910, 0x5e2618005a2618005eb310005e9310, 0x526618005e4618005a461800524618, 0x5e2818005a2818005a8618005e6618, 0x5aa818005e681800526818005e4818, 0x566918005e4918005e2918005a2918, 0x5ab118005aa918005e8918005e6918, 0x5e9318005e9218005a9218005eb118, 0x5a4520005e2520005a2520005eb318, 0x5a8520005e652000526520005e4520, 0x5a2920005e2720005a272000562720, 0x5ab120005e6920005e4920005e2920, 0x5e9320005e9220005a9220005eb120, 0x524628005e2628005a262800562628, 0x5e662800526628005e4628005a4628, 0x5a282800562828005aa628005a8628, 0x5a8828005e6828005e4828005e2828, 0x5e9228005a9228005eb128005ab128, 0x5a273000562730005eb328005e9328, 0x5e4730005a473000524730005e2730, 0x5eb130005ab130005a8730005e6730, 0x5eb330005e9330005e9230005a9230, 0x5e9238005a9238005eb138005ab138, 0x5eb140005ab140005eb338005e9338, 0x5eb340005e9340005e9240005a9240, 0x5eb348005e9348005e9248005eb148, 0xa9062010a1062010910620108906201, 0x9146201089462010b9062010b106201, 0x9c46201094462010b94620109946201, 0x89882010bd862010ad062010a446201, 0xb9882010b1882010a18820109188201, 0x9c4a2010944a2010bd882010ad08201, 0xbd8a2010ad0a2010ac8a2010a44a201, 0x9c8c2010a44c20109c4c2010944c201, 0xac8830109ca22010bd8c2010ad0c201, 0x91ca3010bd883010ad083010b4c8301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd8a3010ad0a3010ac8a3010b9ca301, 0xac8e3010a44e30109c4e3010944e301, 0x9a0c4010920c40109ca23010bd8e301, 0xba0c4010b20c4010aa0c4010a20c401, 0xad0c4010b4cc4010ac8c40109c8c401, 0xad104010b4d04010ac904010bd8c401, 0x9a4e5010924e50108a4e5010bd90401, 0xba4e5010b24e5010aa4e5010a24e501, 0x94525010bd8e5010ad0e5010ac8e501, 0xb4d25010ac925010a45250109c52501, 0x8a5060109ca25010bd925010ad12501, 0xba506010b2506010aa506010a250601, 0x94526010bd906010a45060109c50601, 0xbd926010ad126010ac926010a452601, 0xba507010b25070108a5070109ca2601, 0xac9070109c907010a45070109c50701, 0xad127010ac9270109c527010bd90701, 0xa4528010945280109ca27010bd92701, 0xc0000000409ca290109ca2801, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1d4000001cc000001b4000001a4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x7940000078400000774000005e4, 0x89c00000894000007bc000007ac, 0x8ec000008dc000008c4000008a4, 0xab400000994000009140000090c, 0xaec00000adc00000ac400000abc, 0xcd400000bcc00000bc400000bb4, 0xcfc00000cf400000ce400000cdc, 0xdec00000de400000dd400000d0c, 0xefc00000ef4]
private def c_10_0 : List Nat := [0x681d670d68b22066ed6a9c8e268262f5b6321e1dd98770045a709742259361d0a1fa72003319dbb380042428154dbee47299903c0337000040ee0008007a26079f81e0077c24f309, 0x62380a26e0045a366a37315d4e18e1b154e25588844008b220671a8b958a3196a4618a6a373a9546c302ad2a30011f98a0051b097add309318ac500285802862800c04a62af40047, 0x5c2d884080011e2c8819ce12f178d02233189c854fc562506d4cae189b8011641a5436220011e2d384ba20671b2b471ad3905bb4ee7204089c0955e8200022701b9ac7239bb44400, 0x23ce1ba954b9a09814679f86a415b0740008851fc311b9c37638972607440cf48284b06101b0544e01507400ef3c91c00478b45d11388d0cd2e088cc6272153f088268e201b9ba68, 0x8844e247200022150b23c321b0e3f8761e648844a26612c244e44c3b9e4dc1d000d46eb53c80028154c1dc010a239fd9e900a9b86a415b1c8007e46060dc00854551e6100074110a, 0xea1c58a7530b83a0016a9d4c2f0e800110a3fc2c8f0c86c383a662533d1e612c9692214391dcfc376cb202008000203a4a67932144785c30763d1bb8160531b8005a1b531dc010f, 0x76948149b490586e0084874661d00168b30a3fc2d224786104761d1a8dc94140aa6c3a00250b1384c2500146a7348b95a4c0021d5a0534b18940016a9d382f1b80214913fa3c2813, 0x9237a4cfc7ea15fcff8025d2c1c1b80010b446074a2560a85818937696014920a8000f0a67a40b0154887400080e81d1807000203ab42c8dca207488502a9b03800101d5a14cb529, 0x4ba58382800021688c0e94652154d829da74398a178b25d18c84b91400212085a01c2a8146074a3294d829da232b0e480c24fae4502b23330500084bc256f17abcc8e0084ca24f29, 0x8501d9e58488d43a7f209e93813160b50e15004240e085a2303a5628ca654154da04280a769d06ef71411d46851cac8b6974b070280004231681d28ca42a9b0a01d032a7b91d0a28, 0xe8490e890984801090a0ce140767961230b860ec3a900421d5a056084424c9660f492dc0900212150a0ce140767961230b860ed207f17a8806a1600a5c0521008dda23004242833, 0x3850670a67a40b03548854242e02a895e0329301a8111eb280a008485428338501d9e5848c2e183b0ea40fe0817069449a018158011650f44ae90280212230a0ce1407679612235, 0xe8000b096204904f078852190b794c430156a081bd2e96054013097854000584a085a12350ed186e4a98036ac0a00212fb8545a4732079b81012000cc76c4040000a82038021208, 0x410490627179fd3695112307aee089e1b2282f289d04834b2d8e55140000abf73920d2cd63954500002c25043b461744423000161212413102a8317874768c2e8882a00559b0daea, 0x4189d3623140cc6b0575bb86e21089e1ceec349c5ca23000166e154109c249b82baddc21089e1d871729a4d6e81b8000b094109c7a754619036da1a8020103808cc010902cdc4615, 0x329b248140000b370aa0806260926c22767704401097888c010978088000584cdc2a124da08fefc7ea0dfc2f7f88d570001889548c148f5cc03000161337091fdf8fd7f3fc2a82, 0x9b43c6af37abe1f21b3d0f9dc3f4005136482bb446e39058e81abb05802123a1d0000a941c8000ac71b8000b09410bc36fa4610c829e0d802170e1a8d40109868d400f24aa3c5028, 0x141ba1e3505a247cee3c3688a5b5180c00039b8482a07134ce69359b08846111443c6af37abe1f26e1686cf43e771e016cd2293da40b004dc2a030901c4c2211844506e16cce6935, 0x5b10876008490064009b8480e0d3fc2c226e0a0982a28068000ac414002123b0a802130c0a0021ebe1a84401370184c724605a2c1a00848c816009b8480e15018885a2611cce6811, 0x8287401091e8f4001d180bd5c1d00425fe3f00425fc230008846220000e45370903636073fc723a3b1347a431f900ec0137091fc0e0d8dc70410b0a3740613143502b383423864b8, 0x366e03098e4760b47074103d6c07820080000c27371c82d167d2a835a0d9280789ac166a9cc42b6f878010904020013709035e4227e3f4463f0184c720b4701c3b02144107ad0, 0x1c874649c1a2988465272e03c009b81c24103f8b4110b0a036371c113d1ecf87c86c4003098e51c7d458543e4972a80be1d000201b370184c72077915416223ea2c921a532b86210, 0x4dc0e120184c720d8d820207f858b6382011051e8f67c3e4361d190e93834212813c1e4d4e0c0b1143944c2a2a32806009b81c24103f8b4110b0a036371c113d1ecf87c86c0613, 0x1c2a16141a984109167a5c9696331fe371c3da34321603a305a204e3504c3e6403c000385244aecf858506a610425c96381b2dc1a00849c810007dc8e5332090200201004241e08, 0xac00120001a155c83180240e13012a42a6a4fa8dc824048000aa509802501294cb2544796bde4d2409002132709000070a85a4428571a9841097330341e32082e41a00849042000, 0x920fc460d928482e1b100604cd40e8000aa80d80002fc7e8340009068240001249941a0d0000d2e468598428081a834000306954168b5994252127e3f50a231f8245e2e0c84d3e97, 0x9854bab95a0c874420530d741d3841e0c2400424781d0000c020932a5cc6990e9706ea40a9742e1a462d10aae4183814300f0680007098580c9b720083c00008503b0b0e8000300, 0x10ae842000086812281b898753559cd83e290009034090da905a181d2e4204322055389d140984e297709c0001018250a24178b836240000c027f0688c7e334286812ae418c21007, 0x79201e00018040e130aae56832468581c9b0f0281c00008684827160840e130a97572b4191f02c0e4d8781421000904e2c0d0605215372e5683221084420010a704200018bd0c0e, 0x85c007e230684834091904166b90f860360f0000c3421451981c32082e41c0001868428a33038f619182b85a094e03c24206a35d68261f07cdeee522c8f06922b081c00018051491, 0x88c501c0e00426240e000043409070524900858fc460d928480c0f0d89840d4030004a1f6983c00010183c1c1485c007e230684812660c1900e130da65642c0313d4606000041c14, 0x6e8715c8417058081b5095496930200006010325ccc09428655c83180700e134b00808a90aad0140c718180003008192e668d86812228e3ca16910a1206a610703c3620133501200, 0x63c82450378dd646922a8c1a000208818000080d0a04178c15c040000c027f0688c7e850384c09000a9a8bab4048b9060205390e07476810001b4f82c120003004061303a14fe97, 0x6ec70cf2210475a8268f4863f200280006010203616141aa44301104098c2282b8540a1d12ae5485c028000ace028001801020b424f210061a8b41304267340a835aee52e0340004, 0x1800060106814090b488506a1501044105d3095c361712ae5863a010000601030101a073505636974ab763867012d0e00a7200800050381c000509834000303004080d02c6d2e95, 0x1854d4095a05c58705ca8c64455900800010680cba07000040934008000e019980400070401c0003030102e0f040000e050d81c0003030088c0b282cc0e000101024060000818f2, 0x20701004000d028100c02]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 946323 1043824 autsM_0 autsA_1 autsB_10 specs_10 [] 9 9 511 63 176 41 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1043824 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_1 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 515952) = true := by decide
private def ptags_11 : List Nat := [0x526710005e4710005a471000524710, 0x5e4810005e8710005e6710005a6710, 0x5aa81000568810005e6810005a6810, 0x5a691000526910005e491000524910, 0x5e931000569310005e9210005e6910, 0x524618005e2618005a261800562618, 0x56661800526618005e4618005a4618, 0x5a281800562818005e6618005a6618, 0x5e681800566818005e4818005e2818, 0x524918005e2918005a291800562918, 0x5a691800566918005e4918005a4918, 0x5e9218005ab118005aa918005e6918, 0x562520005ab318005e931800569318, 0x5e6520005e4520005e2520005a2520, 0x5e2720005a272000562720005e8520, 0x5a4920005e2920005a292000562920, 0x569320005e9220005ab120005e4920, 0x524628005e2628005a262800562628, 0x568628005e662800566628005e4628, 0x5e482800524828005e282800562828, 0x5e9228005ab128005e6828005a6828, 0x5a273000562730005e932800569328, 0x526730005a473000524730005e2730, 0x5e9230005ab13000568730005e6730, 0x5e9238005ab138005e933000569330, 0x5ab148005e9240005ab140005e9338, 0x8906201005e934800569348005e9248, 0xb9062010a9062010990620109106201, 0x94462010b9462010914620108946201, 0xbd4620109c862010a44620109c46201, 0xb9882010b1882010a9882010bd86201, 0x9c4a2010944a2010bd882010bd48201, 0x944c2010bd8a2010bd4a2010a44a201, 0x9ca22010bd4c2010a44c20109c4c201, 0xbd883010bd483010b5083010ac88301, 0xa9ca3010a1ca301099ca301091ca301, 0xbd4a3010b50a3010b9ca3010b1ca301, 0xa44e30109c4e3010944e3010bd8a301, 0xbd8e3010bd4e3010b50e3010ac8e301, 0xaa0c40109a0c4010920c40109ca2301, 0xbd4c4010ac8c4010ba0c4010b20c401, 0x924e5010bd904010bd504010bd8c401, 0xba4e5010b24e5010aa4e50109a4e501, 0xb5125010a4525010bd8e5010bd4e501, 0x925060108a5060109ca25010bd52501, 0x9c52601094526010ba506010a250601, 0x9ca26010bd926010bd526010a452601, 0xa25070109a507010925070108a50701, 0x9c907010ba507010b2507010aa50701, 0xbd927010bd5270109c527010bd50701, 0xbd528010a4528010945280109ca2701, 0x409ca290109ca28010bd92801, 0x4400000034000000240000000c, 0x94000000840000006c0000005c, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1d4000001cc000001b4000001a4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x774000005fc000005ec000005e4, 0x7cc000007ac0000079400000784, 0x82c0000080c000007f4000007e4, 0x8a40000089c0000089400000834, 0x90c000008ec000008dc000008c4, 0xbcc00000bc40000099400000914, 0xc1400000c0400000bec00000bd4, 0xcfc00000cec00000cdc00000cd4, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe2400000e0c00000df400000dec, 0xe7400000e6400000e5c00000e3c, 0xf0400000efc00000ef400000e7c, 0xf3c00000f3400000f1c00000f0c, 0xf7c00000f6400000f5400000f4c, 0xfb400000fa400000f9c00000f84, 0xfbc]
private def c_11_0 : List Nat := [0x659a9745722aa8d4006533e2e889148d66e123a88f86708b2cd4c75d15dc2003a2215892088c0ec133ea0868e10045e44d091c95a0008bc89c32470369bedb6eb71a00068394d86c, 0x95cb65c2897c59c8082c91cce28002b1242a33801447c0402001179148d7ab3441d0d4282c91d5892150a001179148d447c050519c76338a196280045d10b367b29c259511f0ce11, 0x94b7656df96b825ce2718a078363524994883a19c60cf3b0442682228d0f428004bdc82a650006c3c561a800b35ec5e45236d36db8dd6fb81c4e386c3e21118944e29156849a4f29, 0x571e940581d9ed420c06000d8632b8e95c7a501186a7b508319400360d88ea2270a0cebd5217d4a351d8f95628001b0683d552f4006c2b8e948670045e44b35ec8da0da9336e4edc, 0x23000d83f350d401178c37a32dd6d371b62e000a05c28001b0183c2c99c6aa41a10920aa529608c91558b85c00360a0183c2c99cbe4552a4154351daad222e1a800d8ca56914a634, 0x40481c765f00d24301927520001aab0b2462b97c8aaa5d9a0f6003636510746d36db8dd6f19c60760a04cfa821a19c0070491640ca2052fc22462b97c8aaa5d9a0ce0036291743d, 0x17428190983a41284526a808a000a87d4090001b051068642c5d0a064260e3533a9116153d800d83421251182f338002e21510d4006c6cb69b6dc6eb786a673da40b20c06001b27c, 0x1b1a2d214000d8288337a182e6ec2e14dc060d88ea22741e12da6d830006c061342e451a0f4ceb11f830006c1441a190b174281909839ec7eb610914683d58934006c1441a190b, 0x2291d0c3642af0281324938e07d469c93abd008c8749800800e07c0d138002e091340060312f08e00360d818f4511f09c2e040499c863b028ea850d91400f43a2210814431d8302e, 0x10152ca9350b40400360d818f42291d0c4d00ae4924b5c2141e0100138e09d0f12c00f4422dc1a49001b06c0c7a1148e86269c0024b0f1d53a8e098c0087d4c2f47401001b018f4, 0xe2751c300201530ae1e0cc006c0634c50017a11d0c4d398083c7509a08a634419e8948e2e8155c02001b018d314005e84743134e6855e04c34824e9d0a6341920cfa6f19a4d2255, 0x568e838003087140890588d80bf2e02c0087378703800360fc5ab967834960036031a628009a9589822991924a001b078654c114006c01031a628269f0027309a090e531a129066f, 0x784172b02602c006c0580818d314134f801398c8943f16ae038003600818d314134f80139bd06675440c8943f1692d9e41348a816340e318743c5682c006c1a031a628009708a98, 0x189cd24854a0b80c031a325163c00800d80c7a34c500b3b21804013aa74601839a49080601a5c78a2040298802001b0040c698a002f4269ccf80b4284d048729a0c389d181287eb8, 0x8040e03020800178b71e0d8d44134ae4c2a31a0e95a10000040471060001401011b0160b0039dd4e905800146c7402800010139c140000b98040036031e8d31400416863b008641b, 0x35c8662af0e13c30005ab00b41c00030146c01005fcff1f840fe6d20b3cd6b957920360005828d80c01005fcff8c46a371c8ec79daee783c63e695cabc90180045dfc8482840e304, 0x368343600011b0140c7f3fd363a31a7040c2130b19eb81487512a120070000c1406c000a3603004011e3f9fe21618fe31220846a491b93472511d9547a572c97060fe1b1533e4130, 0x60e8c68b4e0bc46000502cd83c0dbac7e1c0d800180a0e18d38c813070000c4db1c4a1c0006cd80a06004043c493f9a8ff6ab59ae1c0f8bc629c318ed828a128ac724367abd02d8, 0x2c8594a160000818fe7f88184a1130b03ab80e800d80a0103036231da3050fe7f86440a10c800182f0eaf0325b4c864006c050ecb258528a0000a36030469b17a31383b11800d80a, 0x1028d81b3808c2c3a31a2c5e310ea69fc077fa183e5e5001c006c010303623380642c42458bc629a03875fc867f91c3ea4609844a2b5c058000a061642aa40e800140c0d88d181d, 0x3602818161e01dd6ec1fbb986ac7789042ce11140e4f10c800160c3601c2ceb0b89c8c5f52aec7c1600008d80c038c9fcff10a888e1e4321428133e908fca710025149f22058000c, 0x34010000b051b018010101c7818758fd8621561fd10502a0dd9c8136948608e47810080001030166c050040e161e065fcff10b0c7e2d083b59eee15104d2f036ae55ef12401c000b, 0xb800186c138404204340f998a7330580002061b0090786c221c1713918bea55d8f82000059b0180101028781875bb02e3f7730d58ef10811e2502a33902520920026872f95d76c7, 0x8186c0b810203510a888e165ca182614079f59e4234a9cfcc3049757e09000300404080d442a223859728642ae01e17000302021138582ecd33058000c3609c202102299983d, 0x380e00a0005830d8040501c02eb5984c2878399c05e1f1e270f26302b151c56292bd7e0f028000810048100007011b0180a1a88544474305a30b98d126361a8e4763c093b8363e09, 0x7800120411834000a36014083c1f870120005bac0a0500008020a061b016ed7aacddcf6783ddf0f97d3edf80540a181248423f40a0001005e27f048000807010040a80441b82473, 0x5a188e48042f1686107118100005814d80a763bddc0b000280a0c021b0a873490f006f30816410be07118be1552a2c841000010146c01151243c398490c47240213c10000240870, 0x8000e0b2a834000b01005020b000201e14058000c074701c0008078340c060000c0488040001a020083c080c028480681042c950562a83928b11280c00010103c12050920420f2, 0x610140006051b07606000180a6c1f014000202025180600008182f0100006065f80c00030403c22030000c020d5880c0002028304a030003408014a008000b00950020001808027f, 0xc0a01039440200010100295008000a06]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 480904 515952 autsM_0 autsA_0 autsB_11 specs_11 [] 9 9 511 63 138 39 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 515952 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_0 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 1560480) = true := by decide
private def ptags_12 : List Nat := [0x5e4710005a471000564710005e2710, 0x564810005e2810005e8710005e6710, 0x5e681000526810005e4810005a4810, 0x5e491000564910005e2910005e8810, 0x5ab210005e89100056891000566910, 0x5a2618005e931000569310005ed210, 0x5e4618005a461800564618005e2618, 0x564818005e2818005a2818005aa618, 0x5a2918005aa818005e4818005a4818, 0x5aa918005e4918005a4918005e2918, 0x569318005ed218005ab218005ed118, 0x564520005e2520005a2520005e9318, 0x5e2720005a2720005e4520005a4520, 0x5a292000526720005e472000564720, 0x5aa920005e4920005a4920005e2920, 0x5e2628005a262800569320005ed120, 0x5e8628005e6628005e462800564628, 0x5a4828005e2828005a2828005aa628, 0x5e8828005e682800526828005e4828, 0x5ed228005ab228005ed128005aa828, 0x5e2730005a2730005e932800569328, 0x526730005e4730005a473000564730, 0x5ed130005aa730005e8730005e6730, 0x5e933000569330005ed230005ab230, 0x569338005ed238005ab238005ed138, 0x569340005ab240005ed140005e9338, 0x5ed248005ab248005ed148005e9340, 0xb1062010910620108906201005e9348, 0xb9462010b146201089462010b906201, 0xb188201091882010ac4620109446201, 0x944a2010bd482010b5082010b988201, 0xb4ca2010ac4a2010a44a20109c4a201, 0x9c4c2010944c2010bd4a2010b50a201, 0x9ca22010bd4c2010ac4c2010a44c201, 0xb9ca3010b1ca301091ca3010a4a2201, 0x9ca23010bd4e3010944e3010bd4a301, 0xba0c4010b20c4010920c4010a4a2301, 0xbd504010b5104010b4d04010bd4c401, 0xba4e5010b24e5010924e50108a4e501, 0xac5250109c525010b50e5010b4ce501, 0x8a506010a4a250109ca25010bd52501, 0xba506010b2506010a25060109250601, 0xac526010b5106010b4d060109450601, 0x92507010a4a260109ca26010bd52601, 0xac507010ba507010b2507010a250701, 0xb5107010b4d07010a49070109c90701, 0xa4a270109ca27010bd527010bd50701, 0x9ca29010a4a280109ca28010bd52801, 0x240000000c000000040a4a2901, 0x6c0000005c0000004400000034, 0xbc000000a40000009400000084, 0x13c0000012400000114000000c4, 0x33400000174000001640000014c, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x7ac000007940000078400000774, 0x80c000007f4000007e4000007cc, 0x89c00000894000008340000082c, 0x8ec000008dc000008c4000008a4, 0xab400000994000009140000090c, 0xbcc00000bc400000bb400000abc, 0xcf400000ce400000cdc00000cd4, 0xde400000dd400000d0c00000cfc, 0xefc00000ef400000dec]
private def c_12_0 : List Nat := [0x3b308381a4386800013aa2112163b20d0c1a4180110890bb0800010703800c23703800ce6a355c2f37b3fc1d040081c0200389e43207000040eb3008005e344e410003912838e20e, 0x7f800020e442242cc2411d5ecd51a3d800013aa2112166120938d579bd8000e1cb8580c136bcc0027482445ae10000510890b308f27b0e0c0eed5000385e403cb5000013aa211216, 0x3ac1150f47f07dea837cbec34007ebf10600070e46a3b139bcea0060304da35000041c884485984cf681d8ead16920da61a3bb51ecff3c9eca89c70a953422100d5721a00039e704, 0x44859841a3e1fc16753db54606f058001c010d359ae8844859e87f3e13d166139271661f24af97e0b0580110890582c000114a0de8003b0a920911620c000e00b0834c3623140e19, 0x38020b1e8e60435081d05e726b26606d86cb69d6dc76b75dcdf77b81e0f179068280f3c2b0ba3000004fe8620868000e00a2112c20b02ce274179f0fe323b9088287058000288, 0x5128c685246008000e0082c603d39359ae34462cca03224a4884023f86882870a9c0f018010001c0b180f428703c1755a0f58158049b478a004000702c602f821d118045daf0ca6f, 0x170b5d878758605a0015339062b391b89c2e3a23584150803cf03f0d9155caf569805a0015a41222d1580136b2231bc0070398b8ac000082d44a328a84fe0f180001c0137b5804d7, 0x132ccf00a0d94d521b001d0c24e3aa2d368a13098007423aa0a842572bcc0750027166473a00176bc321951e6e0002c04710aa30089a45040602d30aed7865180001c012b099366f, 0x13041369a319891e2a1630d88c5202508e2d0d800160a5f2fcd22d00241222c16000d46c60304da260002c04710d8116674052f97e690d8001c0b011c42a5618269142d151b8c233, 0x322e83a0005808e2153c1e92c1d1f2543a00070a866623d2596cb51b8a8009d5c190540000838e6d66bb61b2726d06048784d8cc48001806d44a32906c000b070c004710a9589c1b, 0x760783a810b9f508434a0355ea6559743413092b450000082c3650011c42a524005d0a444a124980c1507408055a874001d47874000b07008e21540250181739874669b4eae04c28, 0x289fc2400058100cb612000160107359ae720d808e215281cc48eb760783a810b9f508434a12c1a282fa5454335c2dcb01d0025d2c3e15000020e05808e21b28055acd7121cce4eb, 0x581f4d6515083000023884d282d3304c000e0580424023887518046b35ce41b0a951d685761683cb63992026000702c02d66b87518610d808e21703090fab858828906709af53c12, 0x58041c1d46359ae024a150c2b21303036710a9f90a6057210bc1a3c2a870682527d7a1108800160e00b59ae1d46184047102048fc13592e0cab706250a85a42830000b00898140c, 0xb4cc0d00038160106359ae1d461840471022c84c1105034d2b03f2d4d605509f4a20c0002c1c016b35c3a8c30ac84c0c011c42a942a0442e842c9816eaf3417930bd3c0f02200, 0x2306d7a23371d4c2a1088480011409453a800284400060b279005108800181b201095caf30040000e0082c360238854e4d66b875180406035285475bb03c732413d607f0803d420c, 0x11c41a9408230080c0a968c0bc57184bc781726c4c380929026000700416023885418560f20c8c0d0dacc081207ac0428e161d4c28d08848000e0082c047106acc0815061583c83, 0x5b92826000580408122a018b4850300176bc32848000b011c41a940823008122a2ed786506800160107008e20d4a04118040605426af429780c785e0b8c29b130e024a409000160e, 0xc0e8f004002b95e602fab40c00058041c02388102461068302a54032e0266057210bc053c2a85c9e4e9280a00058041c0d011c40812308197054060555e852f05cf084171653c9d, 0x58101c0101054e0561e9c9281f168140002148ac080001010040038830088c082505a47020001c0b0083404710a830ac1b02048c2b213015280a16ac08e6b50ab49e1120a0c0c92, 0x29e47a700a1c9acd76c36414a81cc09b4dc81badbaed6fbb9c0ef0d3c1e4f10500008020083816d66bb61b2053c8f4e0143f9c90e1f7bbe5f0fa6d8e5ba9c6f380823224a481400, 0x2b050ec2c0e05566744e089a8a906800040e6186588c50600008010700816053c8f4e014438285e9c41099e63961c02043562406063b13b14de5301a4d140920a48140002038020b, 0x6bb89d6d871bb1b21f722cdca25730d5b8e76eba1bee9703a83414079cd404f050001c0405808020a2b0501876160701a2670a941222102c94eb92e16d0c0d000101c0b00808140c, 0x30034000400838040a6b35c687275bb03e940698516060e15d144f282840c0005010040e0082dacd730a2db0d9390946ada6e375bee0279fd400f0680002020702c080a069c9ac19, 0x30140a000101c3205028001c0101029acd71a1c986c475b19d8c70fb2128c903034385745020340600038080a0583c28701a250c28b18b2996cc6695d6048042c9303c040015caf, 0x700414020c9519ed368349a2100001c100e050100a0605b510479438f46812018d9163f499189a095a248aa0f000181615040000c0b0a01c000502038ac06000041c0a39359ae34, 0x38001e0103a180200020200e82020000405070bc0800018111603000280c0b0180c000c050481400010281c340600004083c808000f02808020706830387616008000f0803c0005, 0x10040a0095402000100c1ea901000040b0302404000203006b40200004030291806000100c084d020000e02498080002070f40400018100245]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 946323 1560480 autsM_0 autsA_1 autsB_12 specs_12 [] 9 9 511 63 129 38 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1560480 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_1 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 129184) = true := by decide
private def ptags_13 : List Nat := [0x526710005e4710005e27101000f38b, 0x56491000526810005e481000564810, 0x5a9310005ab21000526910005e4910, 0x5e4618005a461800564618005e2618, 0x5aa618005a8618005a661800526618, 0x5aa8180052681800564818005e2818, 0x526918005e491800564918005e2918, 0x5ab218005aa918005a8918005a6918, 0x5a452000564520005e2520005a9318, 0x5aa520005a8520005a652000526520, 0x526720005e472000564720005e2720, 0x5e4920005a4920005e2920005a8720, 0x5a9320005ab220005a8920005a6920, 0x5a8628005a662800564628005e2628, 0x5aa82800564828005e2828005aa628, 0x564730005e2730005a9328005ab228, 0x5aa73000526730005e4730005a4730, 0x5a9338005ab238005a9330005ab230, 0x8906201005ab248005a9340005ab240, 0xb146201091462010b10620109106201, 0x91882010b446201094462010b946201, 0x944a201094482010b1882010a988201, 0xb44c2010bd8a2010b44a2010ac4a201, 0xace22010a4a220109ca22010bd8c201, 0xa48830109c88301094483010ad22201, 0xb9ca301091ca3010bd883010bd48301, 0xbd0a3010bcca3010a48a30109c8a301, 0x9ca23010a48e30109c8e3010bd4a301, 0xbd663010ad223010ace23010a4a2301, 0xaa0c40109a0c4010920c4010bd68301, 0xa49040109c904010ad0c4010ba0c401, 0xa24e5010924e5010bd684010bd66401, 0xbd8e50109c8e5010ba4e5010b24e501, 0xbd525010bd125010a49250109c92501, 0xace25010a4a250109ca25010bd92501, 0x9a506010bd685010bd665010ad22501, 0x94526010bd906010bd506010ba50601, 0xbd926010bd526010ad126010acd2601, 0xb250701092507010bd686010bd66601, 0xa4a270109ca2701094527010bd90701, 0xbd687010bd667010ad227010ace2701, 0x9ca29010bd688010bd6680109c92801, 0x40bd669010ad229010a4a2901, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xc4000000bc000000a400000094, 0x3540000033c0000033400000114, 0x3b40000039c000003840000036c, 0x554000003f4000003e4000003cc, 0x9ac000009a40000099400000774, 0x9f4000009e4000009cc000009b4, 0xa4400000a2c00000a1c000009fc, 0xa6c00000a6400000a5c00000a54, 0xadc00000ac400000abc00000ab4, 0xce400000cd400000bb400000aec, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xefc]
private def c_13_0 : List Nat := [0x7d7e3461006369262600603a8c8d3e6000adae22afb035b1e9b2d9e8d5d8d73a00353a7935008e8f3e60000b60610c0b007071b921530b60610c7000ac6262, 0x3d286755395c1c228a8b3e55005d0382092ea8a91c1c00515d0d5d0059228e8f3e5900adae61285971afd5ded6dddcdb358e8f3e710059afb0b1b2358e8f3e71, 0xb506055050500504e624d70adae3d2867615922af1c3978053c76419c3817328687082eaa05007a7c4617779031170038277a38008a8b3e59000b504e707159, 0xdec9d6ddcad0dccbdbcdcfce38000317841c0047a3a44817000b70adae3d67596aaf3a27561239990d68510308004d0b70624e50603d2605646a270500624d70, 0xb3b4b6b7b8362d8268090d159b923b0800624d700b5a3a5b1cd13867adaeaf0541293f127956062d9b814b091dab2d00624d293f79990636764100adaeafc7d5, 0x3d67592669af3a563739990d68510326004d70626408632c1c3d6a693e08000b5a3a5b1c1c006f6e2c2c0064054d0b6270adae085aafb03ab15b1c67d16f38b2, 0xb8362c293f01796b15010067624d70adaeafb0b1b2b3b4b6b7b836216e41293f799a061343019b80091e9801008268090d159b923b2c000508214d0b6270adae, 0xb03ad1b15b38b205e79b0608096819e0e6e2e5e3e40100293f79090082913f08000988894b0500054d0b6270adae0821265a1cafb03a67d1b15b38b2b3b4b6b7, 0x5d1d21cd4603d080001b50553207273210600b9bac4c5c6daadaeb0b4b1b305004d62c37001bbbcc4c5c6dadfbdc2bec1bfc00100624d70adae0b01605a1caf, 0x91db150f00207475212d000801b5055e5f0c0657585a603d2c0001b5050b06ac08080001b5050b08265a603d590800adae05afb038b11c2600b2b4b31c0001b5, 0x6b0e3e99977887371a160a98a532077c0e0001b50805575e5f0c06adae2cafb0b11ca2a10410000801b5055e5f0c540f5c2d105706adaeb0b11cd5ded6dd19dc, 0x3dd4d3543aadaeafb0b11cd5d64e28612e8242999a110e0001b505085e5f0c0657adae2cafb0b11cd5d6dedddcdb0f4e506028612e263dd4d3543a8242911574, 0x2c3a26afb00fb14e501c6028d5de3d61d6ddd42edcd382db4291151040999a97780e46756c981a163e27857c31077b05000e01b50805575e5f0c062c260f5060, 0x525320727321070002060b0c5f06005e0b060002b90200dfdac6c5ac05066851020200dac5c4352206000d191591050001050100b50508575e5f540c06adae, 0xae3aafb0b1b20b82680d15999a79924630939b490e0007acc4c5c6dadf0b056835220c0001293f08999a56460b00337d7e340800b90707005307702072732107, 0x30c00070eacadae0f5a3aaf0b17840b00070eacadae603d593aafb00bb11768b20d15929d3c0f00ac0ec4c5dadf0b056835220e00ac0e5a59603d0e0001acad, 0x70ec7c83ad5d6afd7d8d905516838d1031000070e0fae0f00070ead0f00020e0e00ac4c0e000607070007acadae0c5e0bc7d5c8c9d63a38afcad1cbcc056851, 0x56189c1f136c256b121d951100010e0f0602070bd5d6c7c8afd7d8d9053a0c105f112a16682b08664778189c1f56131e9613000168652b1600a2a10411000f02, 0xc000b06010e022d6f7514560829109f5e5f040c0006020c0b105f119fa0040b000f070e0201060b0c105f11c7c83ad5d6afd7d8d905682b472a0878167e7d66, 0xd9d5d8d70500010e070208677fd42f1b828929591038d3110006010e02680c4e50083e24298310a05e5f040c000b06010e022d0c21746e1456082910a05e5f04, 0xe915091244a3a44812009d49a6a74a12000e07020b603911000607010e020811245a05e0e8e1e2e929e382e430e5a9a8e6e75e5f0a0a000f020e07afb0b105b2, 0xe915930f3c1200a6a74a0f00060f02070e5aaf05e0e8e1e91509178409000c0a0c000107020f060a56115aaf050de812e9159179300a0002070e0b9b45e8949e, 0x20e012b29109fa05e5f04010001060b0866562114740800010b060c1268512b03081366564f14166d2303002d6613000e0602070c09603e113d8a5c050de8, 0x103023d01000302070e60020001035901000102065a03000102070e3a0100030101000702068f010a09113d5c8b0d05e8e915930f3c010003686c080101]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 946323 129184 autsM_0 autsA_1 autsB_13 specs_13 [] 8 8 255 63 110 58 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 129184 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_1 hmB_13 chk_13
private def autsB_14 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,5,4,6],[1,0,2,4,3,5,6],[1,2,0,4,5,3,6],[2,0,1,5,3,4,6],[2,1,0,5,4,3,6],[3,4,5,0,1,2,6],[3,5,4,0,2,1,6],[4,3,5,1,0,2,6],[4,5,3,1,2,0,6],[5,3,4,2,0,1,6],[5,4,3,2,1,0,6]]
private def specs_14 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11)]
private theorem hmB_14 : autsB_14.all (isAutWord 7 2067824) = true := by decide
private def ptags_14 : List Nat := [0x5e8710005e671000526710005e4710, 0x5e6810005e4810005ec710005ea710, 0x526910005ec810005ea810005e8810, 0x5ed210005e9210005ed110005e6910, 0x5e2618005a2618005eb310005e9310, 0x5ea618005e8618005e6618005e4618, 0x5e4818005e2818005a2818005ec618, 0x562918005ec818005e681800526818, 0x5e6918005e4918005e2918005a2918, 0x5eb118005ec918005ea918005e8918, 0x5e9318005ed218005e9218005ed118, 0x5e8520005e2520005a2520005eb318, 0x562920005e8720005e2720005a2720, 0x5eb120005e8920005e2920005a2920, 0x5a2628005e9320005e9220005ed120, 0x5e2828005a2828005e8628005e2628, 0x5ec828005ea828005e6828005e4828, 0x5ed228005e9228005ed128005eb128, 0x5e8730005e2730005eb328005e9328, 0x5e9230005eb130005ec730005ea730, 0x5e9238005ed138005eb138005e9330, 0x5ed240005ed140005eb140005eb338, 0xa90620108906201005eb340005e9340, 0xb146201089462010b9062010b106201, 0xa44620109c46201094462010b946201, 0xb9882010b5462010b4c62010ac86201, 0x9c8a2010a44a20109c4a2010944a201, 0xa44c20109c4c2010b4ca2010ac8a201, 0xb56820109ca22010ad0c2010ac8c201, 0xb1ca3010b5483010b4c83010ac88301, 0xa44e30109c4e3010944e3010b9ca301, 0xb54e3010ad0e3010b4ce3010ac8e301, 0xba0c4010b20c4010b56830109ca2301, 0xb5684010b5504010b4d04010ac90401, 0xb4d25010a4525010ba4e5010b24e501, 0x8a506010b56850109ca25010b512501, 0xb4d0601094506010ba506010b250601, 0xb4d26010ac926010a45260109c52601, 0xac907010ba507010b25070109ca2601, 0x9c527010b5507010b5107010b4d0701, 0x9ca28010b5687010b5527010a452701, 0x240000000c000000040b568801, 0x54000000440000003c00000034, 0x12400000114000000640000005c, 0x174000001640000014c0000013c, 0x334000001a40000019c00000184, 0x8940000056c0000056400000554, 0x9ac000009a4000009940000089c, 0x9f4000009e4000009cc000009b4, 0xadc00000ac400000abc00000ab4, 0xcdc00000cd400000bb400000aec, 0xdd400000d0c00000cfc00000ce4, 0xdec00000de4]
private def c_14_0 : List Nat := [0x82642d8163d40215681c2388763b02001839230018381c00a6b85b180015188a9b3d401c931500151826239718005253a37e020200af647c027bd4002a2c81d3, 0x12222a6265282200826428220002152628823868391417c0abad22b9bfae1b9b52538002002225962200152614a939001c2377380018a8260018a71500af5fd3, 0x148f5e4749106c6d122200182f14000214af5f221b02005d60171b00182e1700022882382c14841bca22676612140028822c02391417b9702211661400107311, 0x32001831310002af5f1b252279611073111203280d2e7172502f004d4fa3704c2e000392842a0d2ca00d0018322c0018362a000b089d28002279610625004645, 0x6a92522787936034b280d0600152632bebfc5bac1c6a9363cc383c43f360018c2360018bb3200235e152617a9786031060ec5cf79c6323dcd84cb40060018ce, 0x12730e840a079c06005352a34b4c700e00b9488e69490f6b0d00020e1073111206ba0d327952532c03a328842e4c72060010736911476b0d000e10732f152602, 0xb9ba30322c1b9b2a378b020002065e231c883a6130141b8e48418f85431b0002065e231c883b61304a428f86441b0002065d601b230db9ba79325253a3045474, 0x2c525384a30e040d0002b95f29ba32061b0d5e1c232c889b2a378b0d0002b95f29ba326b8f4a6a115e1c232c889b2a378b1b0047498e060002065e611c231488, 0xcb8fcc4a216a8d8c0c2000020db95f29ba3279615253a3541bcbcc21a29a20589c0a285c1b001834280002b9ba3253520d5f1a569f1b0002b95f29ba320d7961, 0x9109d0d1d231cccb294056799f520d0018350900b9060600025f290d1b066b202156a5095e1c238706000220b95fbdcbbccc132191210002b91b066b0d5f1a44, 0x84922a2100062317098489914e170090b720002c525384a30e040e0018b31b0018b213000206152629a91383912309d0d1d20d844b3d790d0002061526a91383, 0x8a0400166f99950c50960c001c2388753a17000221198391090900060dafb0b1131b79610eb4b5b620178321044e1d04000d7ca39e557b9d1d1d00044c700400, 0x60daf04144645848f3d3e497009225e6e11040006020daf0414843d46458f3e702b09810c090006020dafb0b1131b042bd36281642d0f091768190c91b44b27, 0x7901059c070002110daf2bd381642d0c1768110002040d0f2b19811e1694110006afb0b1131b090c0fb44b3d790f00705051990f000f11730c00065e61140900, 0x873017946426e010001059c010006098492211c2314887933370ea10400060daf0411090c077312087425229d79030300060daf11090c041007740aa559a440, 0x1f04059b01000302012b811f2d17841619272498050002012b812dd304527f7d5404000201d32b7a7c540400af0f0101000304580101000306090c570ba4745a, 0x205cb020002ca0500040605040018c805000206c904000402ae03000102031a0200040506ac0400040506aa04000406a90500010426040001150400030201, 0x30105c50100040201c701000201cc02]
private def chunks_14 : List Nat := c_14_0
private theorem chk_14 : checkSymLeaf 480904 2067824 autsM_0 autsA_0 autsB_14 specs_14 [] 8 8 255 63 107 26 ptags_14 chunks_14 = true := by decide +kernel
private theorem solve_14 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 2067824 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_14 hmM_0 hmA_0 hmB_14 chk_14
private def autsB_15 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5],[0,2,4,1,3,5,6],[0,2,4,1,3,6,5],[0,3,1,4,2,5,6],[0,3,1,4,2,6,5],[0,3,4,1,2,5,6],[0,3,4,1,2,6,5],[0,4,2,3,1,5,6],[0,4,2,3,1,6,5],[0,4,3,2,1,5,6],[0,4,3,2,1,6,5]]
private def specs_15 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15)]
private theorem hmB_15 : autsB_15.all (isAutWord 7 1047712) = true := by decide
private def ptags_15 : List Nat := [0x5a8b5000564b50005e2b50005a2b50, 0x5a8c50005a2c50005eab50005e8b50, 0x5e9350005a9350005ab250005eac50, 0x5eb258005ab258005aae58005aad58, 0x5a5060005e3060005a4f60005a9358, 0x5a2f68005a9360005eb060005e7060, 0x5a3068005a6f68005a4f6800564f68, 0x5a7068005e5068005a5068005e3068, 0x5a9368005ab268005ab068005e7068, 0x5a4f7000564f70005a2f70005e9368, 0x5e5070005a5070005e3070005a3070, 0x5ab070005e7070005a707000527070, 0x5eb278005ab278005a9370005ab270, 0x5a9380005ab280005e9378005a9378, 0x6a1820006218200042182005e9380, 0x542020004c2020005c9820004c182, 0x4c28200063282000432820006e202, 0x543020004c3020006e28200054282, 0x5b28a0004328a0004c3820006e302, 0x5430a0006e28a0006b28a0006328a, 0x5cb8a0005438a0004c38a0006e30a, 0x4b9920006a192000621920005d38a, 0x543920004c3920005b99200053992, 0x4c39a0006e21a00043a1a0005cb92, 0x543a20004c3a20005cb9a0005439a, 0x4c3aa0006e32a0005d3a20005cba2, 0x543b20005d3aa0005cbaa000543aa, 0xffc00000ff40005d3b20005cbb2, 0x10240000101c0000101400001004, 0x11340000112c0000111400001104, 0x1464000014540000143c00001324, 0x18740000177c0000176c00001764, 0x231c0000231400001ed400001a94, 0x232c]
private def c_15_0 : List Nat := [0x3a75767778280033861a183d6124870063338670746f81830a64493b411a182a2c5e720080640b494900800c64003386282663643263006f707270006b6a3586, 0x76775e782800034283840300424b83850303006869351a0033866f70746372128064490b413b2a2c1a185e120087284a121200563b12075b5c17120033862826, 0x55355100b006f032a2c1f0b814a3d44351b453b565f08071d2559080080640b410b006f282a1f3a81830a64412a00031f5f3c23644281441f001b1862420075, 0x434d7d7e7f644a01121053521112005554111200121a080800081808002628316566321800120849814435451f3b181b426023080049814a7d7e0b517f1f0002, 0x7d18006f700703740700083707141700086d6e381400087d64811207561c1e3d61240700087d64814a14075b5c17070008292b281200081208001243830a1200, 0x605025506004048803f472d1b003418644a4701386c48040b1a7e3b1c2062601901004f7f1a00292e6504001864474a434d677e7f01394804535510010046, 0x25355100200184e1a392f16217e6e574313150909002e5f1c2058090018064e1a392f167e6e431d2e575f13091c5a0600392f6c1d571315165d16001d21621d, 0x6b6a3618644a4738480b4f1a7e024c0f501152797a7b7c053b040e0200200d620500023b1c2022620200300402003401273a02190100181b0c3f474a063e0905, 0x7002717301000374700609338606008182830a0c460900037470340606006b6a360600083714123b1c1e6061240500170304040008077d6481470138026c0400, 0x102050100011702000103010001338670077405010004050301010008740601]
private def chunks_15 : List Nat := c_15_0
private theorem chk_15 : checkSymLeaf 946323 1047712 autsM_0 autsA_1 autsB_15 specs_15 [] 8 8 255 63 67 27 ptags_15 chunks_15 = true := by decide +kernel
private theorem solve_15 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1047712 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_15 hmM_0 hmA_1 hmB_15 chk_15
private def autsB_16 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,4,2,3,1,5,6],[0,4,3,2,1,5,6]]
private def specs_16 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_16 : autsB_16.all (isAutWord 7 1029280) = true := by decide
private def ptags_16 : List Nat := [0x5a9310005eb21000564910005e2810, 0x5e2918005e2818005e2618005e9310, 0x5e8520005e2520005e9318005eb218, 0x5e2628005eb220005e2920005e2720, 0x5eb228005e28280052662800564628, 0x5eb230005e2730005e9328005a9328, 0x5e9348005eb248005e9330005a9330, 0xb9882010b9462010894620108906201, 0x944c2010bd8a2010ac4a2010944a201, 0xace22010a4a220109ca22010bd8c201, 0xa4a230109ca23010b9ca3010ad22201, 0xa4a24010ba0c4010ad223010ace2301, 0x9ca25010ac525010ba4e5010ad22401, 0x8a506010ad225010ace25010a4a2501, 0xac526010a45260109c526010ba50601, 0xad226010ace26010a4a260109ca2601, 0xace29010a4a290109ca290108a50701, 0x240000000c000000040ad22901, 0x54000000440000003c00000034, 0x55400000334000000640000005c, 0x59c000005940000057400000564, 0x5d4000005bc000005ac000005a4, 0x67c00000674000005e4000005dc, 0x7ac000007940000078400000774, 0x80c000007f4000007e4000007cc, 0xab400000994000008340000082c, 0xbb400000aec00000adc00000ac4, 0xe2400000e0c00000df400000de4, 0xe6400000e5c00000e3c]
private def c_16_0 : List Nat := [0x643aa56dae2f57ddbefd9e1838e1e58b1e4cb19e244c9c8840afe0193494c80cdcc89b78f0050436a3008d3ce9d01d13270bd000350a42f4, 0xb67ae47912e6ce440db372c7c3c07c610391ccdd823908a80a0993840a91b372c5518401413270a90a1132fe020349001da146d9eb94a98d, 0x3e80304014020228648a006a14850600a917f00d1100f5f1a2a00ed0b67ae47912e6ce6cdd116067c39524fde9840e47337408e430400ed0, 0x30fc100a1d01b46a5908404650407c602803b43a038d46d9eb94a9d4ab62b840076851b67ae52a60ea046cdcb1f0c210321a0c003a078a19, 0x800ec7902001d1614a346a582803a2c2b70a00b0c6c2d8311e1401530fe01a080018956b050300b570a060287406d1aa12c101194014a92, 0x55d0be708001860600206101c48600bdc891200e8e1224009370a19c12022453824004047444a993b5ec83a3569100015d93d02200a7c403, 0x202140800211001000419f04000f402000ec02001030c4cff402040041218002061081f]
private def chunks_16 : List Nat := c_16_0
private theorem chk_16 : checkSymLeaf 480904 1029280 autsM_0 autsA_0 autsB_16 specs_16 [] 7 7 127 63 41 43 ptags_16 chunks_16 = true := by decide +kernel
private theorem solve_16 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1029280 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_16 hmM_0 hmA_0 hmB_16 chk_16
private def autsB_17 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,1,3,2,4,5,6],[0,1,3,4,2,5,6],[0,1,4,2,3,5,6],[0,1,4,3,2,5,6],[0,5,2,3,4,1,6],[0,5,2,4,3,1,6],[0,5,3,2,4,1,6],[0,5,3,4,2,1,6],[0,5,4,2,3,1,6],[0,5,4,3,2,1,6],[1,0,2,3,4,6,5],[1,0,2,4,3,6,5],[1,0,3,2,4,6,5],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5],[1,0,4,3,2,6,5],[1,6,2,3,4,0,5],[1,6,2,4,3,0,5],[1,6,3,2,4,0,5],[1,6,3,4,2,0,5],[1,6,4,2,3,0,5],[1,6,4,3,2,0,5],[5,0,2,3,4,6,1],[5,0,2,4,3,6,1],[5,0,3,2,4,6,1],[5,0,3,4,2,6,1],[5,0,4,2,3,6,1],[5,0,4,3,2,6,1],[5,6,2,3,4,0,1],[5,6,2,4,3,0,1],[5,6,3,2,4,0,1],[5,6,3,4,2,0,1],[5,6,4,2,3,0,1],[5,6,4,3,2,0,1],[6,1,2,3,4,5,0],[6,1,2,4,3,5,0],[6,1,3,2,4,5,0],[6,1,3,4,2,5,0],[6,1,4,2,3,5,0],[6,1,4,3,2,5,0],[6,5,2,3,4,1,0],[6,5,2,4,3,1,0],[6,5,3,2,4,1,0],[6,5,3,4,2,1,0],[6,5,4,2,3,1,0],[6,5,4,3,2,1,0]]
private def specs_17 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18)]
private theorem hmB_17 : autsB_17.all (isAutWord 7 35616) = true := by decide
private def ptags_17 : List Nat := [0x5e2e5800569350005a4c50005a4b50, 0x5a507000569360005e306000569358, 0x4c3820003b2820056938000569370, 0x6cc0a0005c38a0005438a0004c38a, 0x6d4120006cc120006dc0a0006d40a, 0x6e5920006e5120006e4920006dc12, 0x64ba20005c3a2000543a20004c3a2, 0x6d4220006cc2200065ba2000653a2, 0x6e5a20006e5220006e4a20006dc22, 0x6e4b20006dc320006d4320006cc32, 0x132400000ff40006e5b20006e532, 0x1cbc00001cb400001a9400001874, 0x29740000254c0000253c00001ccc]
private def c_17_0 : List Nat := [0xc830070733401ec3000471c034e3c51c03010400f0c410400cc5870820135151c70165d81d6003bcc0033340c0b6e0c3, 0x2442408e424901c75e2460011c51061407e084918065a6c91400504521410020c3028a6a283002303182003acb0c00cd, 0xc404a0400429410010a71000429830031412010011c62448810011c6]
private def chunks_17 : List Nat := c_17_0
private theorem chk_17 : checkSymLeaf 946323 35616 autsM_0 autsA_1 autsB_17 specs_17 [] 6 6 63 63 30 6 ptags_17 chunks_17 = true := by decide +kernel
private theorem solve_17 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 35616 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_17 hmM_0 hmA_1 hmB_17 chk_17

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
