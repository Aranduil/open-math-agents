import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6],[0,2,1,4,3,5,6],[0,2,4,1,5,3,6],[0,3,1,5,2,4,6],[0,3,5,1,4,2,6],[0,4,2,5,1,3,6],[0,4,5,2,3,1,6],[0,5,3,4,1,2,6],[0,5,4,3,2,1,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 2038432) = true := by decide
private def ptags_0 : List Nat := [0x1800f18b1003518b1001d18b1403508b, 0xc03928b0c00f28b1c03918b1803518b, 0x1000f38b1c03528b1c00f28b1400f28b, 0x1803938b1803538b1802d38b1802b38b, 0x5a4710005647101403548b1400f48b, 0x5e6710005a671000526710005e4710, 0x5ec710005ea710005e871000568710, 0x526810005e4810005a481000564810, 0x5e881000568810005e6810005a6810, 0x5a491000564910005ec810005ea810, 0x5e6910005a691000526910005e4910, 0x5ec910005ea910005e891000568910, 0x5ed310005e9310005ed210005eb210, 0x5e4618005a461800564618005eb410, 0x568618005e6618005a661800526618, 0x564818005ec618005ea618005e8618, 0x5a681800526818005e4818005a4818, 0x5ea818005e881800568818005e6818, 0x5e4918005a491800564918005ec818, 0x568918005e6918005a691800526918, 0x5eb218005ec918005ea918005e8918, 0x5eb418005ed318005e9318005ed218, 0x526520005e4520005a452000564520, 0x5e852000568520005e6520005a6520, 0x5a472000564720005ec520005ea520, 0x5e6720005a672000526720005e4720, 0x5ec720005ea720005e872000568720, 0x526920005e4920005a492000564920, 0x5e892000568920005e6920005a6920, 0x5ed220005eb220005ec920005ea920, 0x564628005eb420005ed320005e9320, 0x5a662800526628005e4628005a4628, 0x5ea628005e862800568628005e6628, 0x5e4828005a482800564828005ec628, 0x568828005e6828005a682800526828, 0x5eb228005ec828005ea828005e8828, 0x5eb428005ed328005e9328005ed228, 0x526730005e4730005a473000564730, 0x5e873000568730005e6730005a6730, 0x5ed230005eb230005ec730005ea730, 0x5eb238005eb430005ed330005e9330, 0x5eb438005ed338005e9338005ed238, 0x5ed340005e9340005ed240005eb240, 0x5e9348005ed248005eb248005eb440, 0x990620109106201005eb448005ed348, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620109146201, 0xac46201094462010b9462010b146201, 0xa48620109c862010bc462010b446201, 0x91882010b5462010b5062010acc6201, 0xb1882010a9882010a18820109988201, 0x9c882010bc48201094482010b988201, 0xb5482010b5082010acc82010a488201, 0x9c8a2010bc4a20109c4a2010944a201, 0xb54a2010b50a2010acca2010a48a201, 0xa48c20109c8c2010bc4c2010ac4c201, 0x9ca22010b54c2010b50c2010accc201, 0xb5622010b5222010ace22010a4a2201, 0xb5083010acc83010a48830109c88301, 0xa1ca301099ca301091ca3010b548301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xb54a3010b50a3010acca3010a48a301, 0xa48e30109c8e3010bc4e3010944e301, 0x9ca23010b54e3010b50e3010acce301, 0xb5623010b5223010ace23010a4a2301, 0xaa0c4010a20c40109a0c4010920c401, 0xa48c40109c8c4010ba0c4010b20c401, 0x9c904010b54c4010b50c4010accc401, 0xb5504010b5104010acd04010a490401, 0xb5624010b5224010a4a240109ca2401, 0xaa4e5010a24e50109a4e5010924e501, 0xa48e50109c8e5010ba4e5010b24e501, 0x9c925010b54e5010b50e5010acce501, 0xb5525010b5125010acd25010a492501, 0xb5225010ace25010a4a250109ca2501, 0xa25060109a50601092506010b562501, 0x9c906010ba506010b2506010aa50601, 0xb5506010b5106010acd06010a490601, 0xb5126010acd26010a49260109c92601, 0xace26010a4a260109ca26010b552601, 0x9a50701092507010b5626010b522601, 0xba507010b2507010aa507010a250701, 0xb5107010acd07010a49070109c90701, 0xacd27010a49270109c927010b550701, 0xa4a270109ca27010b5527010b512701, 0x9c928010b5627010b5227010ace2701, 0xb5528010b5128010acd28010a492801, 0x9ca29010b5628010a4a280109ca2801, 0x240000000c000000040a4a2901, 0x64000000540000003c00000034, 0x9c00000094000000840000006c, 0xc4000000bc000000b4000000a4, 0xec000000e4000000d4000000cc, 0x1340000011c00000114000000f4, 0x174000001640000014c00000144, 0x1ac000001a4000001940000017c, 0x33c00000334000001d4000001c4, 0x39c000003840000036c00000354, 0x3f4000003e4000003cc000003b4, 0x574000005640000055c00000554, 0x5bc000005a40000058c00000584, 0x5f4000005ec000005e4000005d4, 0x61c0000060c00000604000005fc, 0x6840000066c0000062c00000624, 0x6e4000006cc000006b40000069c, 0x73c0000073400000714000006fc, 0x7a4000007940000078400000774, 0x8a40000088c000007bc000007ac, 0x904000008ec000008d4000008bc, 0x92c000009240000091c00000914, 0x99c000009940000094400000934, 0x9cc000009b4000009ac000009a4, 0xa1c00000a14000009fc000009e4, 0xa5c00000a5400000a4400000a2c, 0xa8400000a7400000a6c00000a64, 0xac400000abc00000ab400000aac, 0xb2400000b0c00000af400000adc, 0xb7c00000b7400000b5400000b3c, 0xbb400000bac00000b9c00000b84, 0xc0400000bec00000bd400000bbc, 0xc6400000c4c00000c3400000c1c, 0xccc00000c8c00000c8400000c74, 0xd0c00000cfc00000ce400000cd4, 0xd5c00000d4400000d2c00000d14, 0xda400000d9c00000d9400000d74, 0xddc00000dd400000dcc00000dbc, 0xe3c00000e2400000e0c00000df4, 0xeec00000e7c00000e7400000e54, 0xf4c00000f3400000f1c00000f04, 0xfa400000f9400000f7c00000f64, 0xfd400000fc400000fbc00000fb4]
private def c_0_0 : List Nat := [0x2a8b82f88f83cf248c90184942e5123d522178661e8f413a10560cc0a2110003a4bc4410d138400051d1d23e0f0020d0c8313a20e000e439433834005d8bf2fc002fd00308320c4e82fc004010115900, 0x17660d8d6a5bb7de0081e06816018120280e00001b50c831850e8854006a613850005d98d771f76bdb46c1b36c5b284c005361112612844003c8ff120585194d3f85223cac4794b29a120014d2b14b, 0x30e02000b35ade5002080a5e54cc1f6540063593650005d9836a5bb771635a9645a56659d9300176635a9771f76118562d8662987625886480060d8d7dd8e655906519264d8e000320a4e7821dc80201, 0x53604000a0399a96ed8e651e580a03810f225899071996620536a078585b42a030008822d498580047a060c12881c00478f30bc522f2060007c164cb814002007d36204000bd2dc80168d880c000e837, 0x78de42819580ce1651e5638a92aa04665981f60522217372070b8300681c54617000aa090350cce6651dc801f75d98d6eda960ddd779df781e1789e3790a0655e51f605220dc4781a0714c85c0025895, 0xe6772007dd76635bb6a583775de77de0785e278de42819580cc9385947947d814da3712381c9b2561641c66864002e5980dc36664ff25618000350cce6772007dd76635bb6a583775de77de0785e2, 0x790a065603325947958e09217864966654a6601a1f605368dc09a078586619d1385c00090350cce6772007dd76635bb6a583775de77de0785e278de42819580ce1651e563a181f605370265301a86619, 0x65219000350cce67dd76635dc6eda960ddd779df781e1789e379200650a0655e580ce185d0a4cc771e0b6350360c0b91f60516d1d81c1c85c000cc35399dc801f75d98d6eda960ddd779df781e1789e3, 0x668645219d330306786f2b90a4f49f8780085c330d6052f0da8701c5202e0c13c8749124927878003ce06150584f51c2549b3f21d000dc3305a8700086d9527d95000320c4e386c008658c86800794e4, 0x880000b8304f21f000330d4e66ed8364a1a879dc801f75d98d6a5dd779df781e1789e3792176549f429331dc780b8b6348cc0d8790c0b9439518145b06a1d8740085c350cce66a5bb63a1e65998664a5, 0x745d274dd4755d68147e2f22006897269f675df5886221b46e4c50988df4101f28780030cfc119305284d21d443c80588c00889d83f2220014f7614e3ec4d888004c91d4f4871b54388400522060c13d, 0x681a1689a3691a569a1d32ce138c77428a187e1e520b969c976a19f000350ce1d384e66ed8364a1a32c77428a185ce3879dc801f75d98d6a5dd779df781e1789e3791957a1ea7aded7b9ef7c1f1735d0, 0x785e278de485d9564a1a735d0745d274dd4755d66399975d98814bc870264c9094dc301b943760a9221384783c068fc680000d433399dc801f75d98d6eda960ddd779df781e1789e379217655928699f, 0x47d13088981b90651c6768800371280986e44da2001a118e0c4c46d50d192a81f1648857e0d8020982e0606ca82f14f3f05057c00420cb095a10019f090350cce6772007dd76635bb6a583775de77de0, 0x99a6000c841414074c7694003fd5212da4001a22f0362e61c099091686448da30015f255a2001a118d5f094a92b5435286d2a0696891e3cc48130bc3b85957c002b5072a54a50c25239a224c9123cda, 0x6a0006889f68c7c2e5980d99a2d99d6786d5188e690a5190f369da300055150ed2dcff295a71dd0a6984223909478961312e69c00154543fcb7050ed5ada5259096987b3b0563f59405ce469c003350a, 0x1bcaf4293c289a0002158059567c000d4333997660d8d6a5bb771f77758e80192779df781e1789e3792178699567c24681a268ce309932425a84e0301921d4792336893654004794823a1d0001a2954c, 0x2191fca12e8d8428392186f311f27cdf30013b324b11c93d42a1f88000280a237e1f0021932ce11645f360ca1fe1e001a96ed8e85c000d595854c837da02087f32cd8165a300195854c80b9304e824, 0x1a38060d866177cc82328e017c7c27cb966036664b6668950bd9d5199e0946f429a3001a38060d5d9f77718d6eda960de87a9eb7b5ee7bdf07c61e0bd3123025881f34c10738074428a03893d0c1f3, 0x2e46f2b9b8429462a628000cb1dc59429252e55f1b5b8518a989c0068e012ee1936459242241f22536c3049d1d1441c3ce260007d1690f8940083594865f337d700e4c35b16e89000381b50ca1439df3, 0xb8356551b39a15320df06a14681b72862626ccb57c7742a26002153211c8a0ae8192e16c8842a26001a38982e0d59546ce6854c837c1a851a06dca12622726e28164902d8f314854540c313da300125, 0xcce6385a96ed8e0ed9730e29000bc2bd28244f30f8584f62789c000fcec89cea8a06e89c003a8ee1645a4a2280003f1504c2f11e250853de27001190a60d661a96ed8e0a4003842f4c62009620001a3, 0x1e46a2d0f315e290006366477428a852029166298186d0bcb22447e4e8dc28ca10d0e1818000a4692a2290c4192d4ca28ca10f53b3cc2c1f8df8a4000a4bc89d43102293cc91371280c2290003e160b5, 0x4715f428a03893d0c2070022632a01880bb3662468e0780ccb388690c11c4f0b281c0089a012ecd98921968c2f4c51c096062a2298947e36e0781c002a15f4287716e29896078a4001e0b78a4d38a400, 0x50c6f8800036d280c22000226804d9864bb68e2081e292851b2c8514715f4287716ccb3cc1b81c0089a012ecd98921968ca18a51c0be0332ce31dc30699328a40089a012ecd98921968cca81d1b2c874, 0x51d5122887298a85660a52c46068c489800399836ed92868da3721c1f48037e20001a389a012ee193662481e200bcb22f03c8a430388db1f6070013c49c7d8a40027e013651c256201687d424cc21da6, 0x36217249986659a2919d3cc54130bc6783537df31fe290020768c2f2c8ae398da60dbb7721764a0086a08899984659a6759e37d3a1fe26000ae0bce6772008220968cbc14a07368923ccb2880300711d, 0x8b224312240016c5ba2c0019f8a61981da389a208a8bd8ae260002f4712806c532c4f3498928ac001687d3322a0019f8a61968e26470304a05a1f5094f48727c95699431be26001a38991c81e0d864b9, 0x32a012e5a3899a3000b5328b334c5a2f4db81d504681b1fcdc4ec8289800060a629cc30e52f1104353207000340c01c30d470e5a64ecdf27da30019f68e078a62637e240d5a03687f680008359486570, 0x8b400804c42e60d651e5328d31e05a2f4db68e260be2949928248533cda300059240823cda10f50a8a40037059208cb898008060d651e52e4d3168db2f478328c468e070bcae468dc1fe054e5a3000b5, 0x4ed2f8b95b26c8946e2f0008a21d348b800680337cc2c1603c3cc18468804ed392ba2600201310b983594794bd36e260be2b16482421a12188c8b4b0565451be294289c804004ec7f2851a428981d145, 0x89a2f164d40be300e4803acef1e607260f38a51b145a3001a00cdf30b19f835947953b4bd3928c221bd0a8c0006803367e0d651e55c22c310347cc2c68e012445a332262dcbc3c42f06d263cc8014453, 0x795a38a8bd0ccdb0b02f8ac592407c4213b23226469501fc1b4c0e23cc510dcc4898006802c4ec342f4183ce0114c994f6260011d3c853804006802c0cc3467e0d651e55c1f38b0c468e01168912dccc, 0x1244e47f8a40067da38361766194795996699d2e5a00d19e1bcae2be263313d19036255a48980083594796176619928096429528615f898006803467e0d651e568e2a89a05371a3001a00d19f83594, 0xb07f4991a25082260992f93167c4c218f468000158573f99f0019f83594851a0794330b1a3364b9899b77cdb88a46f2ba2b8c0a2428222a55a0b00068033899f367da33642c2b8af8c13d1fc8249a2b, 0x3ea26594f9001ec739bd589bf73dc67adc07a9c17a5c2715c43e80054d54298f93e855151043e400390e505a300022b5a22f0016a5a62b00163592260002c288cd3d4393d0e92005e49cbe145a3000ae, 0x51c2873c000b0a23346f2bcae681a3710be131ce46d2726080469a0000511d0ea73800240914a1c40002c288de3346f2bd2a68dca5ac4c309628996659e2f3e4fa721a3001bb6f5535523071cf9589be, 0x3e4fa72231000e93a8397b00013c4c3a5e90002c288cd1bcc86d614414af2b9a0430744c1e97b080225285688c680007a5264688c2654673d513a0e7065ec0011b49c804689973d523a0e7065e90001e, 0xaf2b82c288cd1bcc86d614379a02c072455e92f8c2712268c52a599a349d67431301887b8c8e93d4430e9123b446680007296b8bcf93e9c88c80045626321b585060250924312b599677b1ca5ae2f, 0x13100738ea89858599678d4f93ba2f5c16d5be33002342091b26da3548e805235000f12f0138d0001e5161c8af2b82c7105e4a52618633130c289a32599678cc003a8ee0f0b604da38cc0009c1d519a3, 0x6d6148ccb833c4c402268d4f93b9707116f35d6d59a2f59e33000c86d61441635074e63a236052350001e73d474e42b8d8005195c04c1e3a235000c86d61442d054f8af2b82c1e4724590c4ee332f8d7, 0x14c3f4f239000bd2dc5a8e0000b1a08cc6f2e04c3b8cd0fcaf2ba370755c078872f6370002c682331bcb8130ee6d614334ae398e88d6361649e470bc89c69160fc8dc0032cb60fa350013e2bcae0b0c8, 0x2e84f1591a3b0fc19a3c001a08cc2c1bcb83343f130ee8e1342bcae4a11d27a3a8ecfb13c564ed1a3dca3225358e80005c673263b000ee164ed8e43e3b0fc4ed0d1984f3ee3a0003d160901651e3b451, 0x1a4ed8f4004d0ee8e05a8f23d3263e2c04f56cfb2e8232251b2ec660f4ca8f4003b9005893b28c3e4d4ed08c593291c4986901cfc46c518f80016a384c55c0f8218b8ed2e85913d268f4003b8218b8c9, 0x8dc006d614051cf51d524d02104ce68e8006d6140b1a08cc6f2e0cd0fc4c2bcae3b9c435e374d2388e85a8f63c39a3551c17164fb2f04f0f93b8dc003ba384d05a8f1478f4173ec4f1593b540ec3f03e, 0x8e4008fd5c2191c18e353b4230f95b4ecb090000168644763f001340863e0823e0015b4d4b028d3b8f800380c40f63d0011d51c2121d348f0000b1a08cc6f2e0cd0fcaf2b9b5852378e8e82dc1319152, 0x148ed3f4638dc000b0ae2bda08cc6f2e0cd1303f8dcdf2e6388f0178f63e8e4fb13c564ed503f03e064b62f059680008e0178fe40084874bd064a0b013e3949cef3b05c8e400294648e4b9050b73303f, 0x394335a400244904b57660da96edcd771f78016374164745667496774d697516a7556c7596e5c1711f9734288876e0a5d5da825d776569000310c8dc8f800150553e239000df320b98e23c05cfb8fe39, 0x544198dc002e0544e83d40d628996a465933fd5118c198d64000017190fd3b46364c002e0544f9705a63c8b017650fd35d6659e2f3e63f18ced5a800244904b6392e23e5a56b64ce4394335a4005a4e4, 0x5c1631a43001b5850b84f92e1524107947050f9465705a4d7599678bd6b8b242000bd31cb707536900c92e85d904000815b5148a058ef900004e42c2e04f2c4b04b8c837e371524031cb78e119190ff, 0x174093bc090010358a264f92e6d41e9121451cd7051663e51959d708bd6b8b241001392c13a0b0b80f50358a2613ca32c52e8ddb585242910e89041d149318dc00079470514f3ee3b90cec91000198c9, 0x6d614908000854756c17080fb3101490400680a24e4b04e8a30247242d0d1dc09001a0289392c13a2c42c2e03f13c3d40d6289a37318bb2d483904c837e3d3956a151bb46593475473fd5108463418ed, 0x910000b009335a04b9392c0b11c93a3250b418771e10d900be16d251809290640002410854756c17080ef2d443904002dcd30815b110413d241000b12c04f3ac5416052906429012849c8290000310e7, 0x9102c468ef0e43a13cbe244bd3dc211815b2d4208c400901a04ea44914ef0e83940d628982c4684f2f8093347249529919653b2311e103000720b07b180be13ceb3d054918001fc8049e450009826551, 0x27a490007a1b1482c87549d4f42092180364310b26c9848649001190503251d4d3c8be04c93399240ae480004a0a15c91c000b2449151a3bc4f2f83a0e4728c45b71091240753e0f744860101ec8c400, 0x40c5b244908c4c83e0bd3dcda6d41e1801d851ec91d0300032152472e0be920902445b3c81450c889264a4524b1ed313b0360f10c91c00425141d5484cc9e92c001b0765224a00132572494507552133, 0x53e4916c9048cc83d92604c3c1d4cb9300024c9149249000762c42c3f8532f85b242443d926100411d514914003c0ea1824400099260390e8fe8c4006813a9002c024cd4ba449151a3bc720e43a13cbe, 0x240e9321238d01326c4032d311d6450002c024cd40c762c5a04ea404b91a2609946d458c645930be14e4d160ed3d875209318c4003f91b15858230f6934006812e0b009335034ea402c51a260998c645, 0x1063444c401ed148c400681032c53a902311fd1b2614e5102c024cd1d92e0e64592cbe14c582dced05077322450005e22c5b240e9322340503c100b74c64b1064b002402002c024cd6812e804be1785b, 0x4d8cd0ee45000962946443ccc1dc63050b8334382e4591f8f14711e14a31001a04e9032c6314962940c000b009335031d8b16813a9012e8c47f2011b2614453a452ecf70e8532f85e16c902d0e932020, 0x1f45a245092f8492b0581205252cfe478a691400470f11504a2f893925210a81692e4c0011b5148d92c00914a01f4cd2e4d81945424cf391400914542e0771e10f914002e4c3168914250f2f8ac1dc48, 0x8485712547534532b448530fd29a3487612001959164c938b91664f420c3120573fe450019581459241082f823120ff15c493f54c05a4f00054154ff938002e0be1dc8e4224c001953c51c48e45930b9, 0x938b9075590b4511d1523b053944004cd4825e5000195914a418ccb4201904c235154c93c493c8fe23c5147a45000b82f87816c8f43cb93c83793c0065645848b893077470cb420270b41d08d5991400, 0x43d099486355d8e94c5714cf44f493228522c86d35d5d8d1255653c040a14d810000ff160523d4ec4705f94c003310907a52001958c645942011dc781bccb4222508e5106413514b9144553fa5100023, 0x1958c6459450a0e0b90406304ccb0400065631916509450a2803804201574ff160523f9522bcb1491504ec5d0583b2d0100015750a0115c533d1324f45d228522c9063f53c54411574002e59650a01, 0x4c192e5450dcb03ca4904000420cb08d5d475232c494491254885e0b4744355041c985740024e492c0b11c925545304349426121574006563191650804108946357410000771650a3c51c25c525215d, 0xa82b49e51000ad2a51191400291952f8b8040cb4202304c1979619515940b42a338c2356265956659e2f5589643d3d1d87a92a1d2a5264408b574006563191650040b82f8771e06f16ccb4210f08d5d, 0x79471d8b144d44082560007a1c9440802144e55002192ce5310254001114402094c00654b81ecbe04096946501d53d2c64a424cc0521905c2151251002454e0aa2b08f445102345e1e8cc0521905d1a, 0x914aa51dcf0ae4858124964923a92501806000360dd38964001ec611d53195d262c0b11c951064bc36a5465a563a1a96ed8e9600024c5e24922064bc3725465a56399a96ed8e95c00958169580095653, 0x4713d23a4a57400654be2e0102915d1847b45a51961489153183c06796192cd94308d589965599678bd56064162f0e81282b4914422c06000be83d9604e3485cc23a0e60ac2801958444ab0180065a17, 0xb474472502395d001952e079434be1810832c9643c62582509287449e4800023238ac22d1c4dd210b49892d6000006654be2e01079619650ce308d589965599678bd57554969441643ccb420235142d, 0x444ab235104885e064da370160ad4457400654be2e0100195d1847b9451c48c759424523d4d018006555d65a1730962898062f8b8040cb4202307511180794a90d4416559967921578bd6b3d4e90e530, 0x9500048c13065e52cd566522f338de92251000f248855250923092b8996659e48001952f806240912e0101ee5147523576501d4af2c5314985e24922064bc3725482256399dc8015d000902452347488, 0x1f890574cd950b34701d09c2d56560000902463957400041952e0be018911f890574cb420239449643c7a436544702d515302612124927928a958110018001e82304c19865450b42a4f5269288b2a510, 0x2cd450e02d3353d1da4a0009643ca5420cb018106556092a5804e542cccd0e160000f14704814a509600043d0832c8e2521d9453d928af2c50a4ed242064a0002d2b925944002590f420cb08c0604195, 0x96c67559688ad6d5bd705c47c5cd0832d750762b000cc4250f0789f4165b000272bd3d9680043d0832c231e8764353d1482d2b8eb4c15913c86492511fe54000a55811e2590f420cb08c060419504c19, 0x4f5504ecaf14c3b285582f537228f42e85a05a2b8ac003c0942ccea17e2b3f8a50511e3a0e72dc139701d08d055149f0b4b05413b19c3b3a62b001085189f28cae0b53a9700017cb30fc573a45c3d0ef, 0x2c22b0010832c2301810654962950f5811e92a58950cd0e0b30755e58000578384016258d6427ca05089704d1e96a08566002c8b035d3d4ed58598530eca159d378ac14084f22e88a5780039c2d144b0, 0x44005810832c2301810044a404c19874b351455144fe044005810832c23018106564e55cb34018c8481d58992941118062b334de950791d10d3a5454c08013c11468110010832c1d2825b9695e56649, 0x1a50c97000154542dcec1a64e3f417198b496c0013c3b130384e64a0007b1d8ec8ac002c13b0b806044513d438154cd3dc7b200ec4f476580000181032d085801196013064b367c54156393d8eb3b45d, 0x32ce81dc610511c95d6000040974cb3ac2307507320391e0f744c41978001dc613223497400580b04ec2e4c4513d4f0150553dc804f65c32ced0641d938c81925c000558accd928a196c5d2d01654063, 0x540e72d01726122974002405b498e917a5e000239745b2cd110765d000ee580b90186f0750597400974eb970003c0bb261605409b95c004c5194942e2c13b491604ba5c2e0be1d09317a5e2e5b507614, 0x3a4910e51f42c0697c0024c5e49ce92c4394ee5f0002c024cd40c742c0b2901a04b9194922995c39144be17a5c0f131101ec9747732e5c000b22c13b2e0be1d25d328bb0e65e364ee658f404e1724c5e, 0x580004c42e2c0b82f93b1d077240913a9264a05e1d8e90e65f41c3a118f8980004390f1ee5f0013146e5f65615320b91651c57e068180046d312e0be1dc7b184ea470192f04641e5f498da2c47205928, 0x6812e0e4512f85b2425e322341003c4c660000b5581600016081882218f05189b580004991c1fc9b3c20600131219264707f200f03dd280645332cbc58040580008182e2c2602e0be580612bd264a093, 0x2265c0012880486569460801930cd4052610008021d1a51c9998000538fc26416474ba2025c0002c024cd40c742c0b2901a04ba5c58051980be53a4924098265264887f58000971032c0b29002c024cd, 0x98499058f22d03a98400511500801934a61000802c02c980be2485e3c12226544080432d260000802c051804f02648951260000781dc742c0b20b05b2f8513b03a14c55972604a20198486264f05691a, 0x2eda0000090b09840c74198b83343b2d01605ce2580002610e430ca19c78058b42e0cd0ed030002c6812e024cd901032c8b01d160430ca41c771e25c4908098261178be146013b099155443d48902400, 0x4dc741a5a02e0cd8d45c0ec192d0e20865c000b20242c51150225a08a0a126ccd4f4af1d92e43e521dcc8900002c9500242c4390c32878190192e0cd53a35130512be288a0000b0741a4b83363514419, 0xfa61002402c8090b14454260970896810e430ca1e0202e0cd8043b174b4970000242c2849b3353d2bc764b90f9487732260000b20242c5814454240970a126ccd4f4af1d92e43e521dcc8900000b107, 0x3f8530fd3d91c000794773cab5205114c762c8bb3c8fe33c899251a4912635c66020863a4eb91c080011e98d4898c0022047234f510a630005d168b4058e02d4698d4eb04c543ba620010e1986943ceb, 0x285474313a0ac082f8b82047449148220080001e51c2b285370d03b98c5114cfe02016081440200098cb21465207808512642ed5a2301d2f008000540f8e94e0662a6475226400054160520f8b33f014, 0x24744390c1e25c000099025c262611d10e4307890000260b20242c2e0cd146010ee614714654a4e2bd2e218b93d41d2323541c5f9840029a61176622d0e902016154c6984000d0c8415b573e3607a14, 0x33067190eb3f054580002e9263c009804fe14c554c8f416887331350848c56960000b20242c9011a4989829960970b8334510ecba058e02ecb53886617c088d4eb0f9319841d4b8080010f4f46e98400, 0x988672d0e905c55150e82f4eb0745f569262248a4dd60000fe14c554c9523f01e04ce8988003c0095805c2d2403f8531553d548fc0f8633ad6000017330643f04c155198e240000f0025262e85f58017, 0x2d03999000024784246f0b2622fa4916d228a6620012e146013c0878a662000082c8090b25c2e0cd1443b5810e43240804fe16853154b93b95218c138d6400024019cb4900003c009580c8415b594a14, 0x20090b240284cd1d206321056d6528507a1d9ec4c841078bd988871444c8a4f0818002dcbd3a0312e0be18a620002c900a1334082c8091e06f1dccc43e6205e642f8513c20620a060005b49229178f0, 0x14a40000094e93c2be06000090b0088194446a402e0cd144a10ecf0225074dc5c228b480421330bd154fb3a464020002c8090b25c1fcf00e4512f893178b49007633109086400013d4a03c184eb90000, 0x1805b321b59481e8507a989ec1065c0012e026404ca2921e5c1e8783201e2f457154e997000468093325205cc82e87715d0f3b48214926970000242c2bc764ba294265221cc81dc5b43cbe20853498f8, 0x261444687f970ae1d52e496601da523205b2f853148ed020004c92722a600024002206262605425c0002c02206284cd0251b1fe40970ae4993d20a40000088182c284cd46c7f90151025324ba29970be, 0x8526297000948ec3204116cb999000900940b0082c206284cd2c4092b86f4a0c84146294a5c000080b0b0818a133472024b14c9279006f7a4c8414be94862900004b92521e40000090b008818a133640, 0x900000242c020b02c6064c8a1334729007f970ba3bc98544173307832105454e96d441850c12f4de8986221cd78c96659c08002400b0082c206284cd024b14c83913cbe1825c4ba641e0c83a9b507841, 0xb240334b80200933109948df0852f418b02c44f818a30f53d43c528f25b1051b3b25c8f0001705f3da5c000df320b98f05905cf13ec638f00002009900cc42652320df1bc214e5061ca400007a1e10b, 0x228894754519c193f56a0002051416064fd8dc00320df8f4b98fd4f3ec1664c000b2402e04f2c409334b0818a34f45240962898ae0f532022372ecb53181e320df8f4215a9064645c64cef544665a800, 0xf93c145934bc213882041e338f0f03f1601911a47606580002248a53206000df3141e68ce204c193f1930023c0b240334b8020092c0b113e064c8a30f53d2b8525a85564c1e38e42075368dcc92ea60, 0x15d933ba380782137d60000648fd522e46304e3564c000b2402e0090216a4e4af334ae4f4a34f0510f9328cc4c4be3c64c21389600591a3ec8a1911d580000b240334085a9392bc092b93d28cb813132, 0x225a0680005812e0b1051bcb8130ee024af334ae4f4a34f0513f0084d1324d633324b01691d19d1a54228225a08a0000842038a33000df8f4205a800020090b2402e0cd8f16a4bd392b8af132334c960, 0x46cf0145600003827e3504413310090002c02408581054b9342b8af1bd3d2e0cd28c4c4d56a6823a64ccc0200002009581344b8af4c82c4146f334ae4f4a34d633324b84f0512c04c3f2284386646950, 0x4653621a08000080e0632cc13580ca64c20399a0001a97719484e007956b6d6080c8ea2bcb8334510f53c28193000080b231050b35a8000203827c0918cb304ce33a960024001a560580008d6472f05f, 0x4c0560e09f18cb33a41338d6a681603c958438ca1741e64d38935600001964ce605a0864c000ccb8336083a8510f53043020281444f0b18200006454130382f0c8431050789b285392c4b051d5b05020, 0x2ec560f458328fd3ac66680000209f044a043c38580b92cd6a16a0164c00388c40f560000080b0cd0e0a027c091443d4f0535810f8d41104ce22e4b35a85a3c809000080b0cd280090f4514f0532bcb1, 0x3f40827ca00e03d042283a4533fc67050cc8f0008d11c14a37000090202c334382809f8203d16228388535a8ff8cc004f13d2ca28000b52ec5f82000024080b0cd2809f8d5080465864e5a075592311b, 0x10b4e4662b9508f0008dc080b056144fd8f0cd1d64025814908cc96c821e91b2d0168dc00330e21e0764f0b21d1ce519071545408cc796c005182c3353d1d853331a73fd6a908003fd5214e4000056, 0x80b2315a8e9330678cc000202c3343827c092c852680f18cc102ce373a85f3c23c3f4e9199a00003b15c5613e4a4be3c2cc9f2813b86cae148f13fe434694e050c62f4b731c932293808c1d57a3c, 0x7d201248cc0002095471461f0f52088c579a00013041c74578000202c3340927ca00e1a0471464f4b12bc535413b0eca18ce013fe49160fe8dc663a410820c42ee3543c1d2315e024003a8ca04237, 0x4cbb4708c57a2d970004c408040771bc78310b532d0f074748f159928004c42c020a0334961e47b434cb04637475521f48004cd92324649a3c0002c020a0334742c4af8ce013c8be0e8604943797a37, 0x458750202c050cc96c7a1da609713d5ac551f082650c14a8de8ca265996730400970384310b28660000ea3a4569700002458148546824a970ea1e64a0005414858024084c448928b33a4ea13c7b32c11, 0x69c00518b63c40864e421f0b969c781e9e53ad941584f3955008e30578f020993000f10202c184771ec75458c12ce19794381305565242410de35c7c8996659e2f5563005e5b209253c051304001ec77, 0x2d8f10214664c14074cc96c781e876440eb4c93d1584413c7c2095069cf03409890d9300146150553fc64694382d6423401431c1d08d1134000429331e8d0059503f44f34000108ad44642000f53a456, 0x69e512c8521d53c3b45369c0043a422bc0897c742551c5187c23125944000202c4f13d1d09f33642000781d93c2c874145ce471463408c3c1a7000b63c4083325b1e8eb1585731a541f082945a5000c1]
private def c_0_1 : List Nat := [0x15c531d4f43ad47228801c92f304003c408304ff9005714cb22b8753ad3c1ea2843cc1000f10202c305932c8ae6941469e288c411794e5650c10007c209258a0004c1a769c00021a72565f8a07669c00, 0x1c8b304ccb1d53b3147a658f485ce8052012013d426522bc2156254000080264a304950b0778c4782da0143c131f4b9900002559304077310b604da7000b33a8131eccb64c00020c125a013fe4e9007d, 0x650e80525696cca260c5000140c81396cb618c692d4ca1589b0f4ef3a4cd1e8721d5444ec2151d0914c803ca5b000140c813160b51a4cb2543e26ccd1d13a1bdcf4165b000080264a3049569c56900e9, 0x4f0740b4d0340003e6346ec132d8e63a0690583205cb5328f226c3d260cd1d5314ec862c5054f47d69c0002009928c1255a715851900b33a63404c721e4cb314754c53b950865d5115cc8c5c51b5bd6d, 0x51a72dc67190c92d0982643b158cd3a8761d13c69c000c41415cb419ccc2583f264cd1c9392b86f51905075a7000a63e5bb155ca72d5d4784c731a755c1439ce82dc160c467324b4260990ec5633476, 0x160b51a4cb2543e26ccd1d13a1bdcf414d0000a63e5bb8d0d069c132d8e63a0631a4160c8b53285626c3d260e933461478721d53b34000298f96ed57050e73a01669d1e87490251460b427495a700031, 0x156393d8fe24c51479a70024a31455411628984c02038024c12542c8d01332cc718c611d4145ad3180594378d7599678ca2f2187d3e93d720b11d8d0561094688a340003e5bb04ce8051560c8e6058d0, 0x259a708c1306545864b30b42a0e2394993b334931ed1e41c511fcf0404002f0e3150142cda700006960110419569cbc1205815250404ea2cd621ec69630cd5599291ce8404002902304c192cd9f51454, 0x23416054148ea94073848a41a51e92dcb001014c406040962953869cb38d0141491e9408f124bd69c004053104006259a70b4a504595150383c4cd064755151b47a50235a700011018106565829101, 0x663031e5594c8613dcb4942a1453b3b0801d93d13c004c48c72d0772c001fd3b69dcb000c94182b2294769c00490ef13c4f0001101810655014c5a772cb3938540e0552f0cd0b4191d5453fa5011d01, 0x650e5064111d5314f4238ad45145cb00008254cb31c631ec75864d113c9605d3d2c47651109085cb001010440604195796192cd94938540e055338a4334de3c9041847b8991e35c4c1d5664c5678bd56, 0x50cd0000081dc6f8951931400024f90202c2cde50e04c154546522f46504378ce5762635d6659cc1000080264a3049531455341cb13ce5651e51dc783b40900009928c131455341cb020950b0968c5e5, 0x32ce11dcb8334540ecc38ac0030409020383b8a072d43730d032e2543e2116052310fc47019884003e0573eceb19e210008616508730002b8af4f5cb000090202c804c5334a00e0ee16a254262121caf, 0x3ecc33ac011e4d30040030409020a00e0ee72d4373221900f191e4a1a4c43283d884002f0f10664a0000953cfc14647000c1024080e0ee281cb50dcc3402c16052310fc4f51c064b18ace35381790000, 0x950ea33599340a089d974f4e385cb13994e05cd0000771ecea950004c408075432be5a4a07d900000242c304d0884cd314771bc78420cb50d1921a3991c01160523111c06621002393e4f13e24a15ce5, 0x202c2b8af72d312807d218cd1bdce49c8c5791156c79441e92b22d7a400024ee0202c160524c4483408650caf72ca01f4cd1bdce3a9271e48c7a55e8b4d000009160fc148ee884080b11c2a24032c69, 0x8bd6b315cc3e0c5002210242c3b8d07a4bc3c6402c8ae53d439281d420691d4b5328cd0f4d0000093ba210202c7a54373086421311d4cd282279488707a012f4573ece919de90009f2813889c00024ee, 0x328791eceb6e800024d03b82c020c527ccd21c7d425321d9b90002c020c527ccd0244c50d191f23921c7d425321d8d0000093e4080b2213403813055150cd50d196e904575b958a266da1435cde59967, 0x27ccd696523047700458148c44712826c192c50e53879058d2004002f001004000b0083149f335e9025436e4d091cee1f0781e8762cdce971284f01e1ec5226da569400425321d9e9000f1928f826c57, 0x59c56161683d8e90300e1c92f0040031408024d03b87c0b09f3354391db96e852005281d80100001025436e60134247314083b87c160524a0b114d4e3b243264010000950db9804d091cc5020ee1f02c, 0x244ee2e413398e80ac2892409000a42a0fc5304703800004aa23d1e290a83f14a11c09000080b0093e4c527ccd341003b9628987c004ae2bc6f47128710b3631ce1f5b96493c7a4d73789b598fc5291b, 0x421142546e4b8d00020e04e343a0580a12e89c9533593314d0000771e114314000060e844093c8490391e15d1d2e4f404c8b248e63a0f54882b0a0585115a4bd252d81626073328c100001025470391e, 0x560952ad084447b694003b943220c1000e73a0190380083a1100409474f215c490391e304ee3ec8850cd08c02839ce806409001225308d340000060e844093c8490391e474c122090340c1000d02cc63, 0x20e024be83cb8844c52cda59124b530d023493245203d013134e892428694002ce0e024be83cb88440e0a0c104ce60ada5221246e48b05944694004908b2485e5692f3d5253a5120e473329b900105, 0x5202609137738000ca522e078738001e109438aa1d1486e8001f8882b0494d2380ec8105cef6940083a11024b82f9a52a8ac23db92ccb916c090020f6e4283055804c2b399b9000e80381352922235b9, 0x29ca552d4e08071138b4144000ba6314dba00227425321b93a4b8e24dcbd169191914d290630ba3598c19144fe144000b93c4e86e2bd09520aa0b8006e8b8738e20b9482a8244dc2e001ba2e1ce3802e, 0x144a2738b8855f30ccdf144006e8a389ca20fcbd2dc85169ce1b9475709e2b91e738004e53a464b01911e534a4738004e1314203f1b4bd2dc5a464631914d6e80089d32425384dce21b92e145ba2754d, 0x2e8ef240173d8e73a05805a4b3f02d04d1c73800694093b81439ce804d4609c2d56525235ba00009838b32e4e42205b2e0cd1f9a5739342ac4522d353bca305dba694000ec81284ef144177380031627, 0x695ce8841450d490a017710e609dce0009124009695ce838bd15e212e8b4178cd1f8814d221000e839c09695ce884928b51b0381652e210002d0a95a8b4003bcf60585892cfc0b413472210004522cf4, 0x738ac2f4b816d054405e1e8cc2594309d1c7115a0384e92cba8b5ba001ba839ce2e05b241a5024e73a2214700e04e4b528fc2ad1056a2d1784d2ea210010509c2d30559258132ad0952d1019e2100009, 0x6e8143b8c122090738282e1c416c27398bc05d498591a2acac56d111402a180bb694006960e39ce86e8aa220ee04d4668c2d49492234f44915b4c04e20cbd2dccd189ba000e839da50260e6ea2124091, 0x2c004b81c8b02f893188ae2bdc41bc085454546c6069510419ba0e50e2589947da5000ea2d4ec08c41571ba000432d4ec08c44571a50020e025a52f801478a529cfb158453f14b2a00900009839a5, 0x470621bcaf2f0f66964a6e9ce8850610d5e4449b1ed0d694000b0012f8932b9262f0f66964a2e0722c11c188af711ce418c9904431ed5e4349b884000e4ca4f07b0e8ed738000b0012f8b82d4bb181ba, 0x4455b07a41000193681647d01256400002c004be2b8af710b81bc081ec60738b336436064cb884000b0012f8ae2bdc42e06f0219685cc289965599678c8ee2541332dce0002c004b82f8932b9261c8b0, 0x2bdc40211c498b0696215151b1824090c0672d313b8460dcec69400254363ba43001ba328460f131900006942c004b81bcbe24cae49872454b0470af71129188088864034cd13289b4c6412d44688400, 0x320e4394ce354c20bd6337964599678bd53550160a4002807e27d192bcae4f42f0020d651e5664292405b2450a1fa210bc354a0e00c08336c29000911fa3e37034368df206210002c004be24cb8188ae, 0x694ae0b0012f9310c08e0c0000b0012e0be189a5185182b8af710934a46f021cb28030659ce85d52308de25a26598ee59e320c0000b0012f8942e0612b8af7106f020d90a4110c0003b96b6511913029, 0x27c2c004b82f86269461460ae2bdc424d291bcf93b96b6522f308de59e26599540002c004be2b8af695540c0b818861461c424d291bc08738950a4290008f2395c550000da433b8b954814258cc13000, 0x211d259cb255502e06f0d96b0c1940501739030001323307a189282f461104eb440440c0000b0012f8ae2bdc42e06f02062694610c04c3b42954954259e9330142ce191042105d10540720a40002030, 0x458303e42f3b96b6522f308de59e26598290002c004b82bc292f8ae4a09449c74475c41bc08259cb255460c0b93d5960504c85ce80742344430000db3883c208f1130002bc290b0012f8ae4a09449cb0, 0x10c6f000ea130f20e90610c4444c4c00099418c910c1744cb71104c0002c004be0a519244904b4080bcf96522f308de59d62899660bc001bc5b464300002c004be2e0082b8af1bdc40a5282512a49c74, 0x1d94e9495448cf20e9063250d0589b6e95e10da50009932417058e7550000b0012f8b80c02f7956b0a5192449050dc4470b11d94e49a5e9485e1307453c6f8dc991bc000b0012e13b418c926c16579ba, 0xbd6b694ea0a46f2c94f1d5e54649124143474f22c4765384c17a103d8ba058d30791345046130003a44c130000a46f2c94f0b0012e0752f8300bde5464086799c66d9785d6b2449050c79180e949cb1, 0x1c9544856b3a5a53a8754190d10c9b5784c0004c0b0012f8b80c02f5ada53a8291bcb253de5464086799c66d9785c9150d4e550991e85e4bdcb2ea1010cbd44c1e72c0005c1634dcb0002c004be2e030, 0x787a1d8bd3a53c111ec4182f0002c004be2e0300bd6b694ea1bc750a5192449072c723a44c7b03a578f8118434484c0002c004be0a5192406f2c89172cb149c922e0300bde50219e6719b65e1753c4c, 0x3bd4b4cc90278be158fc2706f39c210ad321e8000a8204c06f0020e0c1335209d290a72a1083f0ef1ac562e04c000080042f254065a8e70c0000a42c004be2e03050d192442f5ade51bcb26944c7a652, 0x94c201d159694008384c5187a52008004290bd9b2c8962e0be4219c484f105ce73301619076516446947a0003c1193c5185069400240944959c0002c004be2e0611d51c66c001320e294a70bcee4851a, 0x21a52582c004be2e0902445b48d1d3c8952c4760dd93840e964c000bc08694960a42c004be2e0741ec6043525255cb72c001f47c48dcb000c9418290b0012f8b87a42133078188bd110e95ac41650e7, 0x2c152925501d8f2488166e83c840eb64c000a42c004be2e00848cf118a4924c360f0b13d0ec51c448340064dcb0bc2c004be2e00825406435ba18c611d4d14ed3165a342c0b111a17904e77380072c2f, 0x404f08023630e66ed92040000202c3310943821908b1944b83349f4ec3b2e88a8043830c14694000b0012e106325cb64d5e3282064c007399b4359372c2f021a5258c9418290b0012f8b8834948a0b2, 0x2cd232541332c4f0002c020a033525225241c84f9184f000ca080ba10cec3243a13c000202c694a0258cd0409547146549571f08c2bd251d0ca45c2008ce685d9265a188681000008694964c63c32917, 0x7a444040000202c040b213ccc4250e4f0212c4af2e0cd0e0531489f3b56a3c8ff228692e99f040002b82c1d4792d043110ed148be924603dcaf000102b8b20202c280963347513c7d804f22f83716c90, 0x64c2c004be2e03913cec1e0627b0f70d8943c44f0001064c2f0b0012f8b82d03913cec1e07618a19474bd050520002c004b80e8447a44f0002f0b0012f8b80215e32810080781d862864b447414258bd, 0xa42c004b8020101484f019ba0e453344e95ad9439c14085477a4b10de333c810000771e1083acd31182144c53000100bc290b0012f8b80209566c4f3ac360f1a03a8b216d253d09213c000bc0825410, 0x14ce9154543fc53000a829d9f2d0e906054334eb1ac53000a629d5606219630320c4e85d983635a9771f76118562d86629876258814800518010a59b2c8b82f99c48e4924472495121801013c0064c2f, 0xe844425471d96a000430e54541c74610004401d0794d4486b5a8001a0a729917530ab2b5125346b45c00078ac441170019f988e70e8cc1891d4887613894249334988d0b5452bc00148cd1a0a72999f, 0x4558c64984419102bd17079cf4cd471d8b14243a3c893245242bc002bce82bc0067d8410d4c0844498984000fe3c0441814c2d42061000298a755852334684558c648b43259f2f8e62bd174cd6a610fe, 0x59cc259a262bc00148a629d5633468454532f8af2cde56522f378c29222624c914a5675985300052298a7558cd1a11563192378af3a56b8be4824c914a56759a2630902150af0016a298a75585233468, 0x1a0b867ccf4549224d222bc00298a767cf4240913d923160a43f115000b85ac385a455151948bd3e3c90233c93899295996733c0014c9a148a629d564550b27ca025c7e509203b8942496b0e12b6522f, 0x15858420f617d1700097270380f4fc4540067ce92cccf175151711b1c12f229092803f415392ddcf33c003a83d4310e281150019f3a4f2475220fc5c3a83d41d0e224714bccf0005326852298a7558af, 0x519312754100130280a2278c84153f4313a42db573c7945cb80c4e85d98d771f76bdb46c1b36c5b24fc00279cf0fcf22dc5d45cff150580f8fe2991a4847151d5221c273d4cb17d170009d2a11b3fa4d, 0x4fd3c508280c94353d19078a61f909538be1c42b0e0e93243b0c8005049727d3f4f130330e238c230c5314e02750d4f464a61f887538be2f471138383a5420013f5053c4c0c84e9b50a0e284ce809c23, 0x8999235d65599678bd6d5bccf2e8f45c09f25d153f13f160f650507328200a92f33c001c13b1ce354202721943504004fd3c5049f25c322cde50e194390e50ccb82f87e4644b97c6c3c8624fc0050497, 0x4c53b69c7041cca08ccf0006d53d191cc59328bc0b4af000b82f86516cee14c00298a75585214c9a2bcbe67ccf5ac38151948bd3e408d759d628996614800298a7148af2f99f14c9a558b3400e963162, 0x19f4020641936171073288c08cbc400002e8f64005f8d508231455281d3802d434704ed00001073288c081364000067d1b4885a33c3f4390f330731653b3d9a71c0cf001221691b2dced164af3d8bc, 0x504004bd390846e330cf0019f33d413c91d0fcaf3d942165082bc002308652942000af17107438891c52f2bc00325063ac892bd455313b0a821388af000cf67c5a400a04390f3305f2bcf64ec5c69d41, 0xa63f0580f4af2bc00298a767c9a148af2749f3c4ff1643f8d4eb508af0014246d221690e424705a92f2e88a508005094d5196a2e8df170273294f0b542001414745a21ccc4d0215a80033c710accc, 0x18148cc1e0b83353e298a75596a63a146d584168f24745533d600802a514cf0005229d982e59915454290ff610000605233078334a7298e839c205142a0b4cf4ed522756a000f13fc590fceb5a942, 0x2be50508580f8fe4d83f084cf508000605229ca633078334b833d6a388e70f6143f9b51556033c005316a081065a80051d091b8714e56a00018148cc1e0b8334a7298cf4192f505510a870388b50f4cf, 0x18484421600020e1e9605a87a0016a020010bcb8255084c4755a8004cd48274a42a1083b86b2e19f2bcfb5a8001ea0e5344f4cd485091a52c2139c2a1bc20271455800013d484cd4d2989a1485367cf4, 0x3ecb41516b0a8fd3ad9439c9d1cc2b4f5850005615c3b3250b0a838318b30782b4c9850014f4fc9c610005a94613c274cd485819f158572989c3fd210f9088202d4e832940593b832000b82f85314921, 0x1c53258000539846166061c5615cb53a8ec0a96b0e0716510c398a30b53d6140061516465533ec551516b0e15d410fd6522f43226274a15018635d6659d870021b79594390e50cd860018450d4e1c185, 0x4290bcb2258b82f8932492549c5b1d8b333014130008387a2e8e6390321314609d60020010bd9b2c8962e0be051e967262331211106744832000ba4cd48278a529d60614ee50d1a15c3b8e2523241e, 0x898a82743d284f05018620cd75996731c00158570ecea150383210c4158728d384c41e09cc731c00321b54153e84c1d3a0280793261c00424cc3b08a084f73245c580002e0be14c5e2047e42c7a00008, 0x54c702a11a3c05c54c00518732d90809c9f32153000c7614ef3ec540e0fd321052a09d4313f4582707531500008d4e31cc284f5160003d284f042c5c4300061553458c73ec551516b0e1043f5948bd0c, 0x4694e175cf2dd40001855010c158570ecb33f09c2a13f54c9f458275413d1c028324c60a9160010b61d535183e1cd0854c005003b158c7614540e10542d8754d3f270a3430f04213847c5f21e3943000, 0x29ca83b8fb3f07a1591700146131335209e294a73b8fb52c7a158570ecfc2716045d07224f731c5a13000581168e05a3dc89171373242145c00458a00fca2278c84150b500704fd8445c9c51516000f2, 0x52cfd9408a1603e474f248d080fe0854cb93d48917d073a8a12706d1c5454e4c90a8ea001604e52e1c41e33071000281b8cc580005c0595b56f54c005359f15ca63c94b22940000328384c0c133520a4, 0x174ff9483f33c002691d3c8710fc710005233c71504710005229ca637db5850e60c54067cba1c51d1748a3313407871000b82f8651786816d1f50000418c9084cf33c003b8af2bc00521404cd4d518fb, 0x45d6a55c4f641335218f54e2f33cb82f8531e85e204ee42e5013c0058dab591aa5996754c008380945d6a13d570c8bf58a262f8d733d6559a2f59cea001484cd4d3a89a2be501c48a8b936419342e43e, 0x3eca8158fc3a8002fc090c84f608b9244905a9233a80058a265e57a5957b5f1665f5675f96813c4f0017f6018113c005dd780c8002fd62024323a89224d2c645ae13d17024006b5ac45c00838bf58832, 0x2a0a44b0fc75d084c46d8894f29c505a8bc06cea0010a5209d4b0004852329d17000bf0243213d822e4b316d0a1f8912488137cea0d03336cea000bf0243213d822e4b316d0a1f808520b83a8a529c4c, 0x745d274dd4755d64289e294a7070fb52d1a8e044139324b0002a0a42741b75d084c46d1662236818428002fd62025f7771bb6a58d735d0745d274dd4755d60c84f608b92cc5b240914287e021483a917, 0x9409f3114a4d84342800534ef52d21110598e1080d09f28e244d41a10cfe58c002fc090c84f608b92ccf248d4d1650827ca33803337cc32684452d53000bf0243213d822ccb9589f7771bb6a58d735d0, 0xf43f319640005a2294d4249e58c002fc090c84f608b929c9a54d4d8b88a27d364b0000b1484ccbf588097dddc6eda9635cd741d1749d3751d57583213d822e4b34292c5355321d63268a6060df30d95, 0x4e215320df1b4340cd2e590222b8ae000a3421314e0a12b86d2709e534a406d1953ce1164730ccbc2d4502b80089cf35216a284a320d384c4852c8ae49d392c4ae0002e289f30d433398df851b55a800, 0x130cf130002a0a43f0af158fb2b8002fc090c84f608b92cc2c4cd48428512a0a42741b3f1084c46d1654f2f050144002fc090c84f608b92cd2c52d6354ca5070fb8e04489c512b851000a128d3642131, 0x4cd482b84c33ca529cef52d21468560ec593f0c44209c1bc9f37c4c0004c3a8512f8014cd482b8bf0243213d822e4b333c9a2bd42940df33c003bd2115c593fd080f8cf000ea144be00533520ae02594, 0x1440133c4c2b8a8290cd3f0c51dc78160493b4ea0004c844bf0243213d822e4b333d1e294a752cfb114cf0014616c88240cd3c47e0f92e4206d33c002e0be16c51000bf0243213d822e4b33a8512f801, 0x2fc090c84f608b9130b3144013a91e2205b3347e4ba3d2410a1b53128c3e4d64a11cfc428002fc090c84f608b32e451004ea4785b3347e8f44c220cf4223528c194d4fc11d0a000bf0243213d822ccb9, 0x4bcab2b14c5080037e240e8244dd4a2a92c0023816a2a330df0e90a000cf2fc090c84f608c33ec183a800130bf0243213d822e4b31440133cea4785b220cd1fa3d428634223528c194d447234f033c00, 0x58995310db54e2006d4652d173c4ab2b05058d303240c0300042a388801b519173c4071411356c4e1b94e58c001647c42153000ea2fc090c84f608b32e63833c4c060a7298fc4291d13a074b19538a02, 0xcc223114b5254457ca806caa1384d8895c56c6d450b61683c371171f00c0002407ce045c003a8bf0243213d822ccb98e0cf1300c37e24068fc4b039030002fc090c84f608b32e4ea4294233c4c6a58d, 0x4c03a134c94686645c00529491f0ca4c0ea198f6448501a51c3a800389300e84d4bcea000984d89b0f0f11f0002fc090c84f609627dddc6eda9635cd741d1749d3751d5759d72ccb98e0cf130ea5080c, 0x3304e2a8ac1b9583a80088035891a248c64258cc3a8002fc090c84f608b32e63833c2c1300c4788824091304dc0d4c436c8d2494a3a8ac088c345c39324674855f26c0c0006644c6e19e0f19c00388ca, 0x2cc0c3a833088c44291e22090244db2349245d5f688e04d03c0e4f6030005194b3c45092d301f117000a40614b42800030bf0243213d822ccb98e0cf0b04c30d0a3a89054d1e37e242943a0901a4754c, 0x37d35368bc0089b248f0008002fc090c84f608b333c4c57cb9244902200c0d0c3099bb6a4c4891a2305493a8123252f1364b1f0663287c00012808f204800425321b8ea000cf0b04c2fc090c84f608b9, 0x243213d822e4912404c220cf030262cc025194b48c7c265344da3b811143046d0080033c4c030262fc090c84f608b3424ea190c11f0002fc090c84f608b92404c220cf0303430cb36a55f1f1950d424, 0x2e4b36eda922090244022ac8b36835312241f15f688c1528ea26d301351a0486732402000bf0243213d8233c0c0d0b92404c0088b36835310ab24488098b3519233c5211f0502664b564c919c7c000bf, 0x52807000bf588096343213d822ccb9130cf0b00c0d02630c024781c5355f06ca42a0fc530ab0922454cda2f03c3280780cea53c4d1415a008003252f01c4d46c07000bf0243213d8233c0c0d0c313026, 0x2e4cd16c7c0009532c1104cc433c00008a92b54a18c12131352563132d4c04e4f30d9f1f0000e4c304e3432c3c130002a4ad0955f688bc4d43c04800478f30040c0008e024090021d3cc0102400290a8, 0x19936000a8008a92b5170bcee4785b2452c4d47e335958f8c445c002849b3355f4b0002a0022a4ad18ccf02135478a126da132ccd04c5b2e517000022a4ad528632907c3c0cf02135478a11fcda04c25, 0x4787c0007c45d420e4984b0fb1dc4c13000008a92b5074d469508ee2e49504ccb50800009362b5071a4a81440112056478b63acc33d86604e16508002b5071a4a94d4a80b02557da2478da2f0d290e16, 0x2150ccc445c004b0cf33c00130022a4ad2a1171f1074d4694b02f3b91e1f85b244cd094343707c000020489532c132e4510051e1f85b3352c000a826c392612c57cfb3bc771fccb064133645116c01, 0xf01200025088da1f000008a92b47c52863290cf02135478a1130123345b2e4138d0cb0f04c000022b4a91f14a2906333d35284084784c3c07f45ccd1e06016cec44cb9658f40e8ac23e17331b90504c, 0x2f0f809449334ea0fc4c000022b4a901c091300c18ccf4d08b04848114f604800008ad2a4070244c18ccf4d00c22c7c2b0b81447844c12180f504800008ad2a4070246333d35130122e0511e4b943634, 0x22b4a901c0c04a451e51022cac1807b2fcb36084f0c8093b9435280e0a20f7113256c27550bc32ce64685026c6f2ec4c000022b4a901c0c024123b9435285b2444c1442557cdc26c344d81200048, 0x3f0ee32cbf8383213d822cc592f04677034070e1530a126a231f000048014cd482b84c000022fcad2a4070240c048b34158213c328384c2e0cd1207e8d0ee0480000812914a9414b31ec4c04c9532c4c, 0x1d47b1843039e34901110791351c760c00013012008a40bcee4cc9d1f0be14cb81f8b31ad05074cb1f000048a40bd33274a83f0ee008bf8381b0c8cb13d822cc592f04601c7c3721c21c9e5307c00002, 0x951c244dc48c34098da30c9222c4c3054a8586d19cd20240019109259344d43a0e4f7130000b00114430000121307c5202c0c0b32e451048000487c5202f13008254060b0b8030bf6081313ccb0c863, 0x294261d6201d818098004862048e1c08a2a201341d800166053512e8fc6e1d40029434099a88920548c5a1f5090980050d4a2981a524ac088ea8907d814dc48c1c130002ccb90c012009480240c2b4a9, 0x8b850475235406e164d3434701100050d4a2989c3ed494d530134a0468ea3888a1101c3c875000304cc4c9420527d43470cb1b44c0012e4d4a332c591b51c13000024b92cc12008ad2a425098260004c, 0x110b32e4300993302412008c4118f11648c1d6502809f50d0f8946e36d1d07075000e0890a1061343f4431d4002ccb90c0264cc090484c0d4c41d6502952e4d6242849c28c180d134531458e0443bcfd, 0x3c01c48c5a03509028002ccb90c0264cc09839f777012008bf588441d43365423068c337e1f4b8a1268ea10ca51d8463c0fe23005471235106d1684e3490e5440a014003c4b616476000fc5244310c00, 0x298651a0773f0eb16009000b32e43004802024264cc052191c3c40a034c4141454c09c014000cd950d4df87e20285370708748c0d00012008b9014863c4b30c0264cc09839dc634463103308c1a87e20, 0x3515280262bd372b149028008d650454a027d434c2610b42600097194cd034004d4a1270a337d450a82d4ec0a000b92cc05144300480231056160fd3c61d2180929ca63354c3fd4a8f4499400900052, 0xc012008090291c3c4484cd48098a12711537d450a82d4e6351b409001074c0730b635098002e4b3014510c002874861640a4cccd120651e14a3b4a615cfb028002e4b3164022183087409014518d40a, 0x1b4200282a10d1502c0b000092e4b301451048f1160c40c0022b5330f8238ac20472351b5482fd622849c4e5063f02a29561544fe02c2b0fccc02c004e8a04f0e30ac430012f5109a028002e4b301451, 0xbf0158213c3283853148be048901e92102c0025c7e3b80900012008b32e43001451024ad4cd4802c598d4233123d15858034fd2bc05000b32e430008092b5484cc0514412470f11603e310238d62b, 0x7449160bb2311c09d434ba501240001402074012b4123c48c2ec563f4a72bcff9403f4b96009d52124003e4a429557110002fc056084f0ca0e008be14c52025050741e3980b3b8a58d9472042b4680b]
private def c_0_2 : List Nat := [0x59ca62683f5a1228d9340f80f03c0051d090ac6e4e43e000bf0158213c3239a3539c121603e2d6084706d1cc0d4b93a2849c8d8fc2940d000bf0158213c3239a0e035152bc435380d00001008ad01412, 0x8d41d414972811631c0f000520043e160b52ee084591c486501cc5c4fd0b2843e000f13f6081583e00001008ad2fc056084f0c8e71101258a26126353980d3c476232083b92a15a5029565598fd3d0ff, 0x94c271074d537074430fc0d3fc430011625d05320a52903f288ff3c90b160fe2713f1c11a4e45d73cb710c0025ca52fc056084f0c8e702c0f2989a67d4c3d0710788a4d03e000022b4050480f1483e, 0x294978483e1241e530432983e00005049051312e4d4270a0a18e84900097294bf0158213c3239c0b03c3e10c1e125353d09c67c3e0001e4b9350a0a1475342284900097294bf0158213c3239c0b03c12, 0x9c9c541074c06f1c0c903c002fc056084f0c80239c0b03c3e2bcfb158fc2700d0753550ca027c2809d3d034000f8bf0158213c3239c0b2bcfb158b5458ee048760340d000bf0158213c3239c0b03c12, 0xf8002fc056084f0c80f8d4e83983e2bd43524280853251c9e03c0001412294974b9051b4285483e0000d014120082303ca525d354b9052703d09cfe5483f5800f0000203423014122bcfb50d4a5243b, 0x340001402074120212e874274700b000bf0158213c3283802034be14c0b024e84141d02400034bf0158213c320480203c1d3a0e60783e0a02b0282010d4c2989c5402603400294a7538430013251c9e, 0x3409030bf0158213c32838120080b2809f1f8ee0500f48e582e06243d0966c8f5200b0000c2fc056084f0ca0e00a1d250010a65d4940f00009030bf0158213c320480239ce802c9f1f8ee404118759b, 0x9240b000bf0158213c32398e80481405cee8592102c00048020240b034085221d2b4a9471354152e28c6d32c09000bf0158213c3202ce603409030120089f1f8cb3b99b051488760f48c280ae4903400, 0x4be02095034f12d89407525560b0034000bc08254b90a42c004be2e00d0f0ec680f50e8b22509233124484142c4985440d0002c004b85790e1183a3b00d000bf0158213c32398e80480b83d230a02b, 0x1780f0000c2fc056084f0ca0e024cd0080b87490250613d4cb2d8460f15e034002fc056084f0c8e883809334120091c02d330a42f66cb2050cb48c9124e49189253d072181930400d02c002e42f0a42c, 0x445211e48b4400f000bf0158213c3283809334120080c0341d03d1c3c427081482b5590b4502d4bb1800d000b256423119ba08000014020341d030bf6084f0ca0e024cd8749025029494b01d15849010, 0x48a5848260000b034bf0158213c3283812004292f853670522c8b05400f000092fc056084f0ca0e04802470f103d33004292f80b0742002c00048f1034bf0158213c3283809334022b4a9120be14c52, 0x5c2388b0218bc0b650d6014005996702c00228893dc090014a4d49c014002fc02048056084f0ca0e0240d02c0f4ccad2a48e2f8480994a298fd52445008002fc056084f0ca0e0080b0240f4cc8e2f80d, 0x3942152c0a2302a515302700d0008a4185d170ec03c003c0f72708a02906174ec9487037d3c5040d00002838d7574944a80900002158a729444154544116289801524454cc382783b414ea4f8050251f, 0x1e084364cd0d40d0000293854004a529cfd014424cc382790c664ea03594852178b1b55c1980140000801109330e054938a73f43b4f8a52790c158441550458a263c40902e2f8b17047c0d03cbd078df, 0x93805464a5030944a96502c01875466716b6522f8c955864d905c2d3a00f000021545441162898f1938010140c8755d251464a96502c0d5ad948be32556193663005d1b3a02d014002506d2d8ed42027, 0x3c000080115454939043c5628980503c9003044294a750cfd109330e09e0ed704313e8b1948bc0902c05000020164e1505500519295481092e0e09603c643b4cc424776980f000021545441162898f1, 0x21c12000a92a94d09800941752a4aa5341c00002839837dddc6a5bb5d98d735d0745d274dd4755d66f1bf701c1709c3715c66522c5c0a5071c78e1d70dc12048007604b765327684176c120000216d69, 0x650c8394364041c00002014510c20e5d983635a96eddc7dd946f1e87e22c6fdea7e5705c5c07adfa5cdc17b5fb709ee7f1c37bdfd715f0719f103c0c0481c7fdf671dfe7d5f47c8264cc9f281cc3a923, 0x2012729bd11157555be521653e9c8320e4396301907705e4b3502d471468741c00002014125ad94838c22f96289890244f14b5235940b8bcf91101c050e70c0084154822012000020d9010c0000096b, 0x2a43200002020120160e308b858a2607032470f11292e1003a5ae2f0ed2b4b493070005940b0ec00194c5520aa0e800008082512a5940b8bd6b8b0655c94887574315752a832000020160e30962898b8, 0x451131b473671254ea4b248d848422260664181c000a92a888234c52e02407cd907c00008124cd482954d104f221493360340cce23648310c0000808048a9101333c4943643337cd82043a000650e948, 0x2f81583a146ddb80993304946534413c8ff0888a52d0a268df088000081583a146ddb877176360340cd0a060c6380ef0105027145088000080804805071948516b6d5b76e0322e03a518430981f2a864, 0x2048050201c030be2960e056146ddb809933088403fc410f84b01033060d9380fd8a44e0100000a0e851b76e0410f8403c5dc5d8df87ca1269f34dcfd0688c138f00280401000008080700c29405, 0x2481a0002f0a4010200632dba1181810159560b0060000a42c004be2e4f4074925665d06000041930bc01020e944015018950d99b3ac150016b6502f0a42c004b8020d139c1e051477a4b10de333c815, 0x405e0400000804048052a440940f10b02966cbe2e0b62519c074d92c8b01d023491071781564e570e415000100b0012f8b80201516c773ad1206036068f457892118f5054000b0012f8080d83c3d4f4, 0x17ca50d0d35486e068000081582804048052f8b80411c3c44a0d8300619685cc239d628981448c931892b5943b8c87732c20940ad23d5944c50180bb04000824e5772000600023a500a59c2c07456124, 0x310829497194828614d389a60540000804055b8828100b20e941dc65214096005adb68241a3c4b68746d295a4040000080404195048156e20e851b63660a77200825945ac2c9402512836471a18761e, 0x1029940f10414604805054be2e094184d92d82d92c1a2581612d3249c8f05400008123c4943652a51904035628996b8643b05a2f55416000023fe0f12c1a00002041460101283995652173656b2506d, 0x2054f10414601012014be2e094670614a8b2420b6940840b4d92ed9685cc2378e758a2602e32050c50ca0f2b1584484d0ac5e2e80b0001051804048050a6500542765a17838e82f8140681500002, 0x2508e4a9335943b282325813d02c0000812014040414602c4a0d99e0190866e500560e394e72f8b80506148d4d23c0400002652175ad966619d6681500002010120559e02e0e652175ad966619d6680b, 0x294fe5483f1b90f04000008050499685cc258a262e0be011190bc0b3c4941852a480b65943b09e32518788748e3b46a4cc374381002c0025c9c1f883480100000258a260499685c044642f1283647146, 0x68c2751a1d2393321010058004b8cb09d05984a24ed0d4d0314209e5003f040163c8231c01a934a8470ff230582ec1000089174bb3b4580680032d0804023328b50f4160012e32c27415350f49c52813, 0x4823047c9349c2d0a9500580000812011190bc4a471462521d23840480a64cd505249c1bc1600002014b82f812011190bc0b0584a471461861d238404cc840400b0000b014b82f812011190bcf1184b6, 0x2d0c31c1ff6a0f322d44264665300500002048040160e652175ad966619901000008043e4120140b0596b6522f308d533a260ec050000202c052e0be04804464771e19966217394e4058f12d8ed2504b, 0x775de77de0785e278de46f1bf701c1709c3715c67e1f97e9fb7f1fd6516b0b1ca724a418c0c521a1689e7798422a41f2a9141920f5306e26dfe7cc2e4e9070cc3537cd82d80524c033c803000240ccba, 0xdc7855a2940030000400a0e5d9f7771bb635a960de87a9eb7b5ee7bdf07c5f87e5fa7edfc7f5945ae2c00c0f5c00c2901b7fdf6815fe7d4bc7d04a0d9f24c44000c0000804839767dd8d771bb6a583, 0xc026500c2f8d7110558bd040ed628980b0000200c041440f1545403104110a458a266659785cd70ee2f8b1700e0cd1ac783b405000020102c8397660d8d6a5bb771f7651bc5adbf701c1709c3715c6, 0x8bcf9110133a0e6050f24755612c2b048084154822005000020116b650e63a0370d83032c692d41256111084464e0120000210041964120000200c055ad9402d5d2409130a344b562898f90ee2f03c00, 0x4a9650ec1f1dccb080084b83205000010950800000a3207c000084b070000101304c00009ca06c0000cc20680000cb80580000cbe048000085403c000080400c055ad9403c542f8c22409158a264b43b, 0x4659685c1c0a262090000084a06c000159685c1a58a260581206c137201424d295943b3e81f8bc77088cb080085c8325d1750500000a2c088000159685c133a0143981a58a26058123c91d0702b49092, 0x2654a19d0d0c400008360cc001dc2f0c53d420854cc8f83cad2654a19d0d0c4000bc2c23cc52b54a4d4300c4000109b0c00003c16095313142c2a82e001484cc260b0000109d09800008400940001414, 0x2b13452436264370c40000d030dc00010360d80019869448360000490c350000393034000042a0330000f090050511906c2f65a1706962898160489347d295943b07c770b8310cd08984a04cc8f83cad, 0x3295c1e4ac4480e0000406419000040380e000bc2d8610dc00058340d4840d80000a390d40000ccd0d0000159685c0f0481606962898140bd1906c240c51d4a0944a9205943b0cc1f5221d0b83431435, 0x20e03a00002108390000524d1f23d190c59685c37188274243683d5c074ad52913550790d800070282dc3600005464310d83709c0e0d5280900e00005464310dc2765a1725061239200383006428, 0x4162f0e83b0d0090d835024000096b100000085507c000c40565a1704e34050b6300dd0243f58a2607c3b04c000c40e04c14080b60e5050fc0e0000418c3f000054640e23c36058340e43a215053a80e, 0x34a00401d038000106b034000c4050381346409058240dc3609d314a08e024000140e04d190c41f024410d48e4c40d024000140e04d1923c363a834214410003107d0458a260e40e04cf90159685c40, 0x2685255838154544f8f23f8ff4083d2909d58a26401205c16e5b1948bcd759d66038000c4050240e0054804033480942491f3d8a767c090000429010000090c40505814090370bd1909d484cc2c4c53d, 0x100711ca73f805000050240c041190480165a174cc2c0380704ce809c1d4c405000090300e01c05041190a01e0f81300009030100151f0cd2001149224070000401c04000030080e03800298a72f99f, 0x969038000140709833041084c40d0583a3220c1b40953c180b4090000282c09000100bc330d133034070e4a92a8124506c188d001c000d00d0402f4cc042acad525121a00700009030120cc1f01439, 0x98141e10d43ca20500000d40050000141f0e8ed3207804c0001409094070cc100581f0e8c86640b4659885ce5390235142a0282d0380001c0a0993b2893d3a86e084b702800014c80397002c2202c00, 0x5142a0100001407098100240e50c040483a321b7850e508d084c46d010000140901007098160500d101086502339412000026e00e0000501c33040090940e0341304814320521f91f480920240003407, 0x520390099966217394194814a234090000401c0203c010dcbc2d8348743f211314646d024000095d008000100c01c00014100cc070980432c0d0581f03c3a2f0c802d99465206606d85d31394e42300a, 0x244904b4060000500440650e532020018020000501c1f03c024116289801100c86503a394d50d03b8bcf908011404610040001007005480e40f07c090fced1e0640d20f0e86e4b801000040140702401, 0x92c1c0b52804400008091e0100000b4640c0340f0000a0801103400008090212e0c80c000020040b02c0000c5102c00008091dc0a00001058090000500440650ce06a26008f98bc3b0180200007014d5, 0x52013030000140901ce4394124a01b0de4a0b64b04c0004007070f22dc170ad1a5108b04800014040081002c07390e50bd195201106c2e4a01c3c8b705d1f5248b0440002c04024070bd4846437928f8, 0x44c79180a93a89306a260183b390e5035754d5745c8228bc130c24b3c02a0f126050060000901c379282d92c140000502807390e532d0d0655692c990a91a04c000400a4601100005010e50440d0200c, 0x14040080a01c09394e403c2901948874943148f2b01244a0f49c5e0aa2d468e805c060000401c090080b0140c24c295208f314ad2a40647d4a8c0060000500411010100240b00807030295208f314ad, 0x5403000010a4010000102002000040300f02c050040a0080901c1052032039b70800d42011364ad00c6044c010000393c03000038c4110000f0099903c0003c0b0159803c0001a1703c0001a1403000, 0x200403678010000f0180b]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2
private theorem chk_0 : checkSymLeaf 946323 2038432 autsM_0 autsA_0 autsB_0 specs_0 [] 10 10 1023 63 1194 69 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 2038432 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[5,3,6,1,4,0,2]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 235168) = true := by decide
private def ptags_1 : List Nat := [0x5a27101401d48b1803538b1802b38b, 0x526710005e471000564710005e2710, 0x5a281000568710005e6710005a6710, 0x526810005e481000564810005e2810, 0x5a291000568810005e6810005a6810, 0x526910005e491000564910005e2910, 0x5a261800568910005e6910005a6910, 0x526618005e461800564618005e2618, 0x5a281800568618005e6618005a6618, 0x526818005e481800564818005e2818, 0x5a291800568818005e6818005a6818, 0x526918005e491800564918005e2918, 0x5a252000568918005e6918005a6918, 0x526520005e452000564520005e2520, 0x5a272000568520005e6520005a6520, 0x526720005e472000564720005e2720, 0x5e2920005a292000568720005e6720, 0x5a692000526920005e492000564920, 0x5e2628005a262800568920005e6920, 0x5a662800526628005e462800564628, 0x5e2828005a282800568628005e6628, 0x5a682800526828005e482800564828, 0x5e2730005a273000568828005e6828, 0x5a673000526730005e473000564730, 0x91062010890620100568730005e6730, 0xb9062010b1062010a90620109906201, 0xb9462010b1462010994620108946201, 0xac462010a44620109c4620109446201, 0x89882010bd862010b5062010b486201, 0xb1882010a9882010a18820109988201, 0xbd882010bd482010b4882010b988201, 0xac4a2010a44a20109c4a2010944a201, 0xbd8a2010bd4a2010bd0a2010b48a201, 0xac4c2010a44c20109c4c2010944c201, 0x9ca22010bd8c2010bd0c2010b48c201, 0xbdaa2010bda82010ace22010a4a2201, 0xacc83010b48830109c883010ac48301, 0xbd883010bd483010b5483010bd08301, 0xb9ca3010b1ca301099ca301091ca301, 0xbd8a3010bd4a3010bd0a3010b48a301, 0x9c8e3010ac4e3010a44e30109c4e301, 0xb54e3010bd0e3010acce3010b48e301, 0xace23010a4a230109ca23010bd8e301, 0x920c4010bdaa3010bda83010b524301, 0xba0c4010b20c4010aa0c40109a0c401, 0xb54c4010bd0c4010accc4010b48c401, 0xa49040109c904010bd8c4010bd4c401, 0xb5504010bd104010acd04010b490401, 0xb5244010ace24010bd904010bd50401, 0x9a4e5010924e5010bdaa4010bda8401, 0x9c8e5010944e5010ba4e5010b24e501, 0x9c525010bd8e5010b48e5010a48e501, 0xb49250109c925010ac525010a452501, 0xbd925010bd525010b5525010bd12501, 0xbda85010ace25010a4a250109ca2501, 0x9a506010925060108a506010bdaa501, 0xba506010b2506010aa506010a250601, 0xa4906010ac506010a45060109c50601, 0x9c52601094526010bd906010bd10601, 0xb49260109c926010ac526010a452601, 0xbd526010b5526010bd126010acd2601, 0xace26010a4a260109ca26010bd92601, 0x8a507010bdaa6010bda86010b524601, 0xb2507010aa5070109a5070109250701, 0xa45070109c50701094507010ba50701, 0xbd107010acd07010b49070109c90701, 0x94527010bd907010bd507010b550701, 0xb4927010a49270109c9270109c52701, 0xbd927010bd527010bd127010acd2701, 0xb5247010ace27010a4a270109ca2701, 0xb49280109c928010bdaa7010bda8701, 0x9ca28010bd928010bd528010bd12801, 0xbda88010b5248010ace28010a4a2801, 0xace29010a4a290109ca29010bdaa801, 0x40bdaa9010bda89010b524901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0x12400000114000000c4000000b4, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x774000005e4000005dc000005d4, 0x8a40000089c000008940000088c, 0x8c4000008bc000008b4000008ac, 0x904000008f4000008ec000008dc, 0x92c0000091c000009140000090c, 0x9b4000009ac000009a400000994, 0x9fc000009f4000009e4000009cc, 0xa5400000a4400000a2c00000a1c, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xc1400000c0400000bec00000bd4, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xe7c00000e6c00000e6400000e5c, 0xf0c00000f0400000efc00000ef4, 0xf4c00000f3c00000f3400000f1c, 0xf8400000f7c00000f6400000f54, 0xfa400000f9c]
private def c_1_0 : List Nat := [0x1a4c635c5002349c6511b3f2693e1b0f91191274065c7068308fc6a0812198ba993589551bc66ff1337e381f08a29624f530025992c4e33158bc4801188d0c680002d224ecc79f, 0x3ec4c00919d8d4d313002986f1353002274ba60d62600c5c6b152c1a911b2daa6c4e023aa7165625127bc9f4602dbf90e180da3a2600c361f152cc40d4fb4dabd3ea151a9d5aa98b, 0x1f0df1694c54b06a446cb68fb011d018b2803bac57c5a2e949d0f77c89838504ea44014ba60d528001f8f8cc0689b288c914e2440094930b488914880064494a250003789cb06b4c, 0xd0631a8fc4865546f564404c337107846eb7c96d22001fa987c914e3288d9f9349f0c4919681866503068307741a41045d29065d6f945074d33c9e92e7cc99f96e803f000fd4c91, 0x78800be62589d56c0a4782423000c90de2b32292d8edd1b2d800c34397cc4f87e000100b4730c01757e5da8b3c9ecfa7f40a15114c001fa719446cfc9a4efdc3e46184919680cb8e, 0x7a3fd4aa80704c3ce8418011a832fa1de283002c4ea0a362091e0908c260c0e41954b4999209d06005345a2ac37e5027f3e5b3c4ea0a362283b3c9ead80061453e8144b301953621, 0x2893df4f428338c05b82bdc4e1e578dc001617114cc910020e9769c30f488ca41801072c31a0c00911ed39074d41801223f1ec548316531116c8304194ea8e4617cc2f27d06cc021, 0x979106ae4500741a00bd618280c0a8363e0c00315883741800cf4cac5a6f4042326c08002594d6646004b0c63f000fd06374a31d338bc511a583565b65b47d1e8e923019596458b1, 0x3f18c003c302e9960061a30d263370f4f2b40383e40c41e1817463004620c5f29be9362162000b8614330c001a0c06654b60019c221292308208d9dd32b17ac31181a15004b25b2e, 0xf0b6ba65801868c470fcc6cb318007a795a32c0e0f8c419fa5f0b05de4b795900ca2a14a615c9b218c0b0346832c00c34618e583d3cad00e0f9009597188317c48fa4c26ca034, 0x10a95364b7ba1df81b543d03cce001e5680707c5a045f623e8c0c400104f2b40383e2cfd200582ec59590d8600462387ec31e9e5680707bf42c179598cea8665c6080c5219225063, 0xc1876db81345b80f70ba5c6e77231802793d618007e63a75354c8c4730cca75620dc6a44723380c07360a9760e13ba2442551aac40337928c0006073fdd0001fd3a9b162fbc9f460, 0x1ba4d76263b00018b67f28c10098cad800440b86a4cce000fc7aa303c55880033831188d0aad9fca30402632150018c14a3000fd1863a75aa9b855328cc2754310681849fcf9876c, 0x6712946070cbf9d01161338000f09415d0004199c95010c848ecce004aa564a25000ce0c1f85506376233a020f092ecec1923ca97c0033ad818e07f28c13198d17cec42203192cbe, 0x63131b8dd1dc0800464dbc5fe98500d5fe00128741ab47f801873e9fd019ccb62b1898dc6e8ede200c51107aca67002b086370897c0033af99c1a3b04424c23b0017cc60a99c1883, 0x1691e4f0c002602a173b19c1926169ba180f1546e1800338307e6961cfa7e76374993083612d17c227fc0a8075703bcb05c0fb2212408443000ab36aa851209103856708480168c5, 0x88a4f86b1a1f00158b32162c0007c804a692a329460782c4c003f1bb1195011a83cfc3a2caee18003b19c183f0a85e18449349c9265190c15c49000542e76338310698860c8dc65, 0xb1d922c867c3943c1257c90533d00562b55b552ae12e61021a793c00562b55b55aa9f0e5090a1cd24118a55f3c0037ab15aad9a6bb5fb0d8ec9163a1e4d0be0faa95622728a85124, 0x10d62b55b73080df2134b78e97091098e00e825c4f1737f06b401995410000a045ca3373000f012603c5c800431a0f193710040e0808820002429925c0013c6f562b55b34d76bf61, 0x859d1ae6004f1bd58ad56cd35dafd86c7648b39a093d904884c70098391ae6000a0206f9e8011c8cb3da01e0e91494502957410013cac485cd3d102ba088e4603c1d24910a5cc00, 0x821b6120f909f00027905a025674641000deac56ab669aed7ec363b2458e8be0faa95622728485124088a4ce6b1a39c00deac56ab669aed7ec363b245a78e6372b03ce7134824368, 0x32bf872c51c11da2d516e2c012d975d0010c63239060f898a8dc6a12964f8ca7387546072c2ea09062dcf001158b81a08006e37476e700562b4dead9a6bb5fb0d8ec9163e399ceb4, 0x821710cbe115d33f2f06001687e32e7ca2386e67c00b4c5e32039f002311d2ca6d3a9f500e8b6b587c8d4dbd5cc4d52c18dab5871d57b105acaee695989b8c00074c6863f1444458, 0x3980021242c3413418194774200960b086679e00258493f6313868288e8ea76004b65d2f26074d849004b30c141610cce140061828150020cce0c0a8fcec8e24c31313c61405c8a3, 0x8d3f03b51548b120000a4b0e6197f32023240815cfe82248d4f273000511e909e6472473124924a1339800293cc3e211f2c399acce34a6d3ea151d0bf8304876b45624f4d0c844e4, 0x33b1742863f62ca2226e194718b00050d01dad241378b39e84c28f7b020bd18d1000327308985c1a10056c4890000525849a6d3a9f50809d8e6901e024f13c3396dbc243b0002919, 0x990f26a939b4dcec000a4b0ece43c91323921261f103d1bcb65d4da7d42a33199cd66d374999079198d295f80639a3b16000a4b0934da71d87b8b3b00028680ed69212ca6d3b443c, 0x83038aa802a8024ac21baf66e64ab838aa80d100086c2220f603a1004b25b2e9792716ea8596dd40096124f2e41e9114d8b004b25b2e0a1d8f2e41b9130f91c4648498b9794e609b, 0x472fa085c39800292c2ad3aeb4dbb124f2e422154007692cb25b2e0a3aa9b4fa86872351a9e4ab531aa5726756b04d6c336b1597443c858f56855462350a732f02230550055ecc5e, 0x7f320545955285ce1f2e141ec73001a4c2630c825c09b1512d54acb368c00f67c07acc00341e44a1dadd6a300041b1894792ab0a027675000ec613186422e03b000e61908bf8ec00, 0x3f1cc000c4199d8c983c9282a733b3aa30550a8007e69619b67c1f9fa14b94075000f2ca80c60d254261f0ec0041b18940c3ca60ceea8c1a4e6ca2a130f8730020cce7659e8ce619, 0x1ba4e6e67654046b8aa6dd29c7357aa5d5369ad48b6b50f555f67300139b259288e96355004c66752000fe9b4ea7d42f781be608b7525ad503d557d938fb57750004e255ec802259, 0xa6a99d4351ba0c4ebd584b177202094dfce70c9991904bb000cc770f1980011151ba580006896ef79bc3a8012c96cb8294eb55d69b6cbb4beda2c21dbade4606ad1301d068007e15, 0x954ac954dd1a594c33bbb0cdea29f06e7e8e331de80087bc5cc415000ff1625bbde6f177002bd5c33d18007e3da75d69a35531b1d4c39f4fe81767207dec2230a85d4001f8f6eb4e, 0xcae5b319ace6752c2fa51b5d4009349f3da04b0025b7c974ca6077000107e0c7fd1687419fcf9877424cc0f3321bcd527379b1cc0068360d4cc000a8dd260c4199c7e731ebaa9d75, 0x33055066739dee6877751118c792e131ce4b59c24e600848bc3edf980c844ef84800dcac0889a453000425543211380222a2c1d610c820424003fbdcd0eec39f4fe8343c8d1f2949, 0x7bb7e64274d30ae4534d9cc007cac1d09e506e144a8b4990006853282cca00019089c0111530a6000020547e372224c5f2693bac646e560603c6f770ce12003e378887700030083f, 0xcd66f3a9622b486c3b6d030002f0fbadd600020547e0c33998e6a6220b4f2c39f4fe80be982a958a10fd98c2097bc64be7300030083f33054ce7397dd0ef093cafa60aa560bc3f66, 0x3c402a0009069fc0c000107e15399a69b4ea7d401951220b53004000107e73a6d38d3740ad48ef359b0306e939b83000041f854ee73a6d38d20c41b19307916e45d79349e572f99, 0x57ab952a3229cc34c87f1624b24159cc014c518fe9b4e1e230fc17038e61d103290c612739801460c4605c0e0f7e914014c1fd369d4fa80107869a8910862d342a5465c5a0311817, 0x1b8f66e648cc694a0644174c4f70a80298691f854ef5aae0129b4e1e1cc5a25c8d816993b0baf2b6252e5ecb998b668bd9b8cc6b3a5d4b3b9101605a34e600025307f4da70f13668, 0x603000040a9cc7e344d8f14c62a06027f7f9f5f9877d16ded4054262d12c00a5da70d7139800c54bc3110c4000a8107e342226d4c3c31000094c34d347f74a70f02b523bcd66c73, 0xac1d25f74c54419c3d4e3282e32934c001583a4bee98a5311194a303c5620009248c1f09000102a731fa5a5f741a26c786b312310a6d04c562e5d7c0303e6850068a2c806000f2b4, 0x98002e01135d1c005415371bae0290c1c334002ad5558349f1685415371bb307c380a43070cc000dd55aa840fa5b885ce9d5c9366000ac1d25f74c544260ce1e9b9941a0bc9a2000, 0x702c434478ea7400db6c9368e0056c92b022433e13b34763805a5880b21473400068611d9a0013a4e26b753a00ac1b661249183e600055aaab0693e14e60be113e2694770068611d, 0x16c0660003e560e930968965cb4922fe5e24a6d3a689dcfdd6ee113596134d0050b6029d00560e9757f02ae5198d3f2ee000d52602a303a92ea000d6823b4900492b0867c2768e58, 0x8be800cbc003ed722173a6d8abc300f20b171f2f0015842bdd60df292442ef4580013af77b4c154ab10274009d7b1f2b074968965cb4922fe5e22125373f4ebaddc226b2c269a00a, 0x29b71ceb727a6814602fc657200ac1a53a7c5e219ec1f5a15054277048c64536c0c4326b5e002b0694e9f0e8225a15054279194db8dd582f03c52383e96ee110b9d36c6300f1fd05, 0x9cce9b2da27a74009d3e560d2bc372b2ccb942bdde8b4922fca71728a68145f842e400e76e3049e264d37c141780c5c005413c8dbe530bb71944f51a69e8000f87968fb5c9504f23, 0x37268145f843d000532a03d409c5181d350514b6800f7ac1d25f31a6cce9d359b4de71399d365b44f5e001309b1e2e4007cac1d13ab9968965cb497cc43f4d99bdded4e9acda6f38, 0x7a0815d30640c593342f455983c27319cecc0040538172735268005197e113000274f9583a215eebcba1a665096d3d040ae3788453177f28cbf088b80062f00bc7656180b23a2e00, 0x3802c16001f86ce01e4caac9a336eca9c23408261fc31838002c1b7ec3dc20e058420e1b0005c350e7a00042297f0c4308e0dbce56d60b9358ed6002fd69583a4bee87c8494d3b32, 0x4d291581e4406e56d777388860e09b158d0591c8476026e00800871f82d101b95bb9c4430704d3105918a4160043bdc1707943b4300b000fe0f2b6b90c9ac563261323b188799b11, 0x21def5a8a8fc046996d6e5d3199cd66c0b1b2649ad74006c0400c84dc3caf4ba7c6cc748e3e562cc3e471b891b0010e3f4406e56ee1610d300b000fe5e0296cb8040043bdc7e0b, 0x28939a618370c460ae02802b0873a4bee87c29a8cbd155cb58dcac4d0083c5187221ce16634a2e20500455e8e880815c85c3a3dd0e18953b48619338c4589a522b03e1e013e0a202, 0x97dd1873e9fc24f89d29abd72a6a15128d48a5016cc0b004262e9d3e560e92f29dd00a546d28139325181d0ee174358dc0500560e92fba1f212538ba7568bf6621dc20580a726817, 0x5a2fe104058816605155bddc24e1834c80008486c529d3e5606cfe51a7202541b00037093e14eb07497dd062d89515060bf37aac8e18029d46c00ac1d25f74552b00b660d802b074, 0x34d6c489d4c2bd5cb91e2a546074d290725832c15e8e8134763c3305802200502800160502802b07497dd2121b148d82e407f06862869481460ab02800369d3e560e92fba28d3854, 0xda7530ae5c8f040a970a8c60fe6416016001b8f66e93568f040a912889d21b00562b469ad9d29b4eba4c667359b424480b1b8f66e93490f137198d0e5f89a05802b074a6d3a135a, 0x3a4240a69a682eb77412539ecf898cce6b360d8dc7b37498f234a52e814000505bd9f147ac1d29b4e84d68d35b1227530b91c961621b00426b15a3a1a69b5bba0929d3199cd66c0b, 0xa15128d48219acc54a058bda81b5a09ca8df6e935f6887c182080b002f83e097b284441b000102a731fa58ee344d8f14c43311a15eae5005c0a54948ad69a39a389ee2305802b15a, 0x2606d7cad048ce08700a8029873060000815311cc7e3435a6c78a64b4bcef7461cfa7f42a251a900ca502c6c793406c16005181e2a36000102a731fa58ee344d8f14d2fba30e7d3f, 0x200007e041a02c367e1c86c010c329d444b4078aa40253495194a303c14360005812d23fa75354c3421b602a3680c4c242a2c9a82a0005da47e04a753468a621b62572a4d9acf249, 0xa82c083f1e26c6869ba06cf2768c074aa7c954ac80ad528ccbca87b018c2223da687c3949054001f7b2f080001f8102a3c4d8d0d3740586c8101721700e7c5287decbc0d8022612, 0x588e090c51c0002a8c4686cd2398c09425205b09ce21500010183f0a86e9b4e1e1a6e80b80b90b87c42900bca51c800080c460fc163435a6c78095310e54d8d0321fc5908c7c3600, 0x28ae3da3174aa4e430d800080c0a9a07e8c4686e9b4e5c8f1520a1c8402524a4961900a000101815342307e1ba6d3878a90553ea0ae05bfb412a21922a2d176ac470204d0e4004f, 0x1c8f29c36a6b28685435c82423e2c8a0d40a0004813207f03c35a00cca87c00020302a680506c1e3f4daa4680751ba20d053f1607200050101815572bcd03f05c05c8360397078a5, 0x1a0d592cf218f54c0a00010160c1f8282a3d1e405521b020001404060fc169b1a1a69a25a76047b828a10c360005010183f05d3a9a34530d486d80a800080c1f82c2a6857028360f, 0x34d369c3da7d401714801112151ad02800041fd369d4fa846a3269ba10f2351c9549f8249ac2e6c0b9b920629205801fcc82ca71940b16c9816004e328542f550b44b82c082c003f, 0x2532abb5fb0d8ec9160a86c531f151b1cc150040c3663049e0360072c0cc01b002a958a10f598c0b80a802e96c97db48d6fb702c003f050f29d4d1a0d54c4421b601400020fc6e0a, 0x372a958a1b328c12613022c2a001fa9ad4836c12a540b61cfa7f400a94d671f5eb0072aa560981600020850c1b58b808e3900010553db81b03600020fed4a66c02d873e9fd02b483, 0x935c834184d209144f1c800081519499d82f10aadf4200d801d6aa19089d815000107e35050dd4c446502c58c39f4fe8015188e44286700a67a1b9202c0004599e052fe318247200, 0x107f4da753ea069ba646a353c954aa8249ad597b369be88c825aba70ac3900010143f1a82c7aca4e112bc397516e8ab3a189282c39fcf816001fd68ef5c0a86cdcaa560becd27, 0x1f8dc6b8aa6d387a39220b2283500010143f1b82cd34da70f472441632a023a2dad5eb5505800083fa6d387a37050e48901651a6e95aa956d213559af66c569bb647459492c4423a, 0xfc723a97dd06a0b050dc7ace67b2938de0d94d550b5e89c7c001a8fc726961cfa7f40a08f59d4365271d5451c8000835050fc38b312607058322611943db5616d63900010160a, 0x5a884c2a1058007e391d4bee83e5330e7d3fa15128d482b0d488ca058286e275e94d9376421e9880b001b69456000106a3f1c8e87ca62232a5f74050dd88a346234f4a15b4f6e049, 0xaed7ec363b24586a44650dcac4131975cabb10985f4e41009d563500010522a9ec90ba008ac0cbc2a7215800041f8e4752fba0f94cc39f4fe8544a3520ac3522328143705b903ef6, 0x482cc1600054ee974cac5eb0c94060508c446c02800371f828735a1d4bee83e53110926605d76bf61b1d922c355507dc8275ec82d12cb39e81400020e47e3a1f29a5f7424998175a, 0x552b03f667b986649a1c800180b05050d2c3372a9593e0909e7e790fb7c5e761ad99ee61992686e00a01706a00020281625c09f3041d0e0b05af50a000163f06000093bac564181c, 0xb88ed92f11f00086467f8b1873e9fd019cc563408a8dc6e8ec76000502c18b4808e83a3534b0e7f3e1d000140c0202e02b4ad1f07269ba240811f2aa8d48072f21474000602a5f74, 0xba1b954ac0a87c5f667bb7e64264d49614fc08c64c0787810c2a000583014371d2d03a69619b954ac9f07c5f3f6fd004d25088f9d571811e0964000030166961cfa7f40a0d0e8a53, 0x1b800080a0602c2a69a6851214e1d30b183c8042caaa30d3f86e000583014041bad07440ad054d34d480b7194e614930f911e043130046e34aa17c7054000a0583080371d2d25e39, 0x282e934a33046634fc0f000140bb31f168543cb71bab02d07964e2738b96f1b9906934ca51878000a05832b437978e6e86e552b03f667bcc9345f8c982e4093c299444311bc1e62e, 0xf0dc3a6961aa9584c9f07e7e35650bdbe271348a4a3e0a800140c058782ab40a1a586aa9f09e7f20a05047ccba1c028a3b1b800180a05854f8373cad13a14349b954ac13d983c34, 0x58543c795a0a8286961cfa7f40018c86313956803c0005030080b659e5c0fe10a8df6fa8cc6806030002c080a06054441d34b0c993e9f8d680ca19380522a6142c781e000301615, 0xf800081b0f05444f60f8a828e0558c8623095050000405828181e3e054f2b415050d25413b81fc2151ae9f4ca1017c36a2b886c000a0202c2ab4151e4643189cab4027000281804, 0xa49184b480c7d464364434ae5c4f3b0a21e0002d188d0806c0014051a02a00058102a1e0d8890c140fb81d8292e8b05b1f0a0001404058503c150d8890c7c190c6551f0c0c0486f, 0x21b8c3e000205416171886a388e0707c00040a82c53259206c3c318f8682e8e8e0383c000501016150a03053240d8a184b40f05e4c4371c00423c77d386d4d9a0d03c000502c2a0c, 0x2808150a02c181e5a2311a1a5b381fc2151dcd12784e5389d4d408d044000501018150a02c3cc292c903e8c4686826e07f0854608b9b8d4e0d159c03e000a81018170fb824c21, 0x1886a528e182548e7510bc050a3038d98f052e1381d5a3e0153cc14839cd201008002a1405829689c9a144fc4c299f050000501016150a07968e07f085469c28b4c9cf91017d4e27, 0x53617027cc260e80c39fcf83e000a82c1ea303ba1fa8e0b07800150585014045a078030151bf8631f9568060071b2560a5c25569829748099560100054280a0202c3cb40f8882e27, 0x8a10e4d280b2382520703f8a8fc6800ca20300030160aa708a9a7c2a088000c05d3a8180a6cfefe54534fafd7b61df4440002050140b06004632b950c12a4a6307939141e53a9a54, 0xa850140b0207c020f4e00d06c6138a05a7c2a1a4482c59bb0420300030140b0200444cb2d931666914892402d004663442140001483631284e000a0302a0b00a70441f078f2331a, 0x46dcc3e00058302a140080d188d0907dc0fe51dcd382201800080b018c7412a0f800160c020282a010787c06a3038d83cfe95ca052431641966212d80c015809218dc2a10a604200, 0x108c4348c0785e382990150486900800280405854140c0080c8a9c108a4245946238fc0f0b951fb1c931f00c4316c684200058502a01019153822703f83e0f0bc6c4200058302a8c, 0x773489a290002d0088268a4000b0aa8c0f05140002a140202c1f8e7e81d38222a1a4491c1661f238dc488400150082c081a0b994dc248e12058839391c06000a054080b0080c8a9c, 0xd08a450000082c088e3703a4525120380021900a00701018002a1405810180f9000c42284e088a869148b228271e084000c05e1f114da7d42a353ad552b956b055ec362b2c585216, 0x7649058112c1ac40000c880af2448160d6200036d345218be0e42010001fc191c36d345218be0e420150002a0b05004080c5a4046c5c3e569460752268a3667b2b09d744831e5f1f, 0xd0a169011b172b4a30380934908f8e032d50c060008d1fc543a3d65405d08f0cbf990590c8022a8d103a0d0790e896f97b0e8007f2d97392025cad4bd0e7f150804000103209e57, 0x1c03400150082c180a51a696869552b1425c3e216cc5e28cc8a1057689886c141b9c1c0005004161510ad0060e0d40546071b17134a401060d2ac99598060000854080a05884060e, 0x9e0632238c906430006ab44a81900010280b954f32392c3e21e4ed2e07138892a138fa180002c2aa3044481c0005854020c0500d181ad04a91ab65a405469a075d2780d2e4bddad1, 0x6800140c0a004161501a311ba00d4a81a0e4d060d2c3552b27d3f0c951aa3879075db662194106c67380c004ca0270b81d0048244260c8002a0105828068c46e80340e4d03654b6, 0x9a04c000a060042a0405a8d357406ad06c5cad0165e902bc94fe1009a38240005854060d4606e920e0002c08010a850248c351b81e594e11546071b07948fdc84af1e2cc6e1f2389, 0x8543c0c0300030280b00854140306ad01c1334b0cdcaa564f8353f808754607b326805320100014010602c08150a038060d5a04939010d05cd45143070994da753ea1511638de058, 0x83004b434b0cdcaa564fa7e1d3e00c3685922fc22534093938e7519798ca1875c45d28018001814050041615552b1686961cfa7e1db31b80a1037a1c573211a6910e25197c2c33, 0xa6b0a174e1e00c000a010102a140181425010bc98589c5a07098e3784d09c586c818000a0205016035a230372408890f81c44815384c271f40a0005855465e2e4540a000a02c2a0a, 0x54280a010101603702d1fca34e145a64e02c66345f7e3e4981c3481400010105416140503168037f28d38e028b4c9d2635024c0787810c0a0006028160401dd00a120356a5e90, 0x28000602700240007008881000030513807000142a0b518180003013f80a000083406000500828010a82c18b401b81fca34e404a26a0285d1a1f5b0229d19a6980f0891a1390201, 0x404068a00400010109c0600010540a17010000e01020b002000081c040a028a4020004808071b01000020b3481c000a0081ca801000240720050000a010a83c1200040240a1f, 0x601060207801]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 946323 235168 autsM_0 autsA_0 autsB_1 specs_1 [] 9 9 511 63 442 40 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 235168 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_0 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1286064) = true := by decide
private def ptags_2 : List Nat := [0x56471000524710005e2710005a2710, 0x56671000526710005e4710005a4710, 0x52481000568710005e6710005a6710, 0x526810005e4810005a481000564810, 0x5a2910005e6810005a681000566810, 0x5a49100056491000524910005e2910, 0x5a69100056691000526910005e4910, 0x569210005ed11000568910005e6910, 0x5a2618005ed31000569310005ed210, 0x5a46180056461800524618005e2618, 0x5a66180056661800526618005e4618, 0x524818005e2818005a2818005e6618, 0x526818005e4818005a481800564818, 0x568818005e6818005a681800566818, 0x5a491800524918005e2918005a2918, 0x5e6918005a691800566918005e4918, 0x569318005ed21800569218005ed118, 0x524520005e2520005a2520005ed318, 0x526520005e4520005a452000564520, 0x568520005e6520005a652000566520, 0x56472000524720005e2720005a2720, 0x56672000526720005e4720005a4720, 0x5e2920005a292000568720005a6720, 0x526920005e4920005a492000524920, 0x5ed120005e6920005a692000566920, 0x5e2628005a26280056932000569220, 0x5e4628005a46280056462800524628, 0x5e6628005a66280056662800526628, 0x524828005e2828005a282800568628, 0x5a6828005e4828005a482800564828, 0x5ed22800569228005ed128005e6828, 0x5e2730005a2730005ed32800569328, 0x5e4730005a47300056473000524730, 0x568730005e6730005a673000526730, 0x569330005ed23000569230005ed130, 0x5ed23800569238005ed138005ed330, 0x569240005ed140005ed33800569338, 0x5ed148005ed34000569340005ed240, 0x5ed34800569348005ed24800569248, 0xa906201099062010910620108906201, 0x9146201089462010b9062010b106201, 0xb1462010a9462010a14620109946201, 0xa44620109c46201094462010b946201, 0x9988201091882010bd462010ac46201, 0xbd082010b9882010b1882010a988201, 0x9c4a2010944a2010bd482010b548201, 0xbd0a2010b50a2010ac4a2010a44a201, 0x9c4c2010944c2010bd4a2010b54a201, 0xbd0c2010b50c2010ac4c2010a44c201, 0x9c8830109ca22010bd4c2010b54c201, 0xbd483010b5483010bd083010b508301, 0xa1ca301099ca301091ca301089ca301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xbd4a3010b54a3010bd0a3010b50a301, 0xac4e3010a44e30109c4e3010944e301, 0xb54e3010bd0e3010b50e30109c8e301, 0x9a0c4010920c40109ca23010bd4e301, 0xb50c40109c8c4010ba0c4010b20c401, 0xb5104010bd4c4010b54c4010bd0c401, 0x8a4e5010bd504010b5504010bd10401, 0xb24e5010aa4e50109a4e5010924e501, 0xbd0e5010b50e50109c8e5010ba4e501, 0x9c52501094525010bd4e5010b54e501, 0xb51250109c925010ac525010a452501, 0x9ca25010bd525010b5525010bd12501, 0xa25060109a506010925060108a50601, 0x9c50601094506010ba506010b250601, 0xb5506010bd106010b5106010a450601, 0xac526010a45260109c5260109452601, 0xbd526010b5526010bd126010b512601, 0x9a507010925070108a5070109ca2601, 0xa450701094507010ba507010b250701, 0xb5507010bd107010b51070109c90701, 0xb51270109c9270109c527010bd50701, 0x9ca27010bd527010b5527010bd12701, 0x9c928010ac528010a45280109c52801, 0x9ca28010bd528010bd128010b512801, 0x240000000c0000000409ca2901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xb4000000a40000009c00000094, 0xe4000000cc000000c4000000bc, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x7740000062c0000061c0000060c, 0x7bc000007ac0000079400000784, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0x9a4000009940000092c0000091c, 0x9f4000009e4000009cc000009b4, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xcec00000cdc00000cd400000cc4, 0xd4400000d2c00000d1400000cfc, 0xdd400000d8400000d7c00000d64, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xf1c00000f0c00000efc00000ef4, 0xf8400000f6400000f4c00000f34, 0xfd400000fc400000fb400000f9c]
private def c_2_0 : List Nat := [0xb26b147aed7a642eba3dc02027cd78035e6b3e45e066ad780204f4351fe2faf006b4721850eb801362deb400b7b36b00136b1eac015cafea754009b57b52009b576b4009b5693b36, 0x4d88fb4004d8a5b30024d2e959a6c800984e3d32b9db065b3c72ae57f53b1000e934a24e0026c5c4d001309a4e4d530009b193600059a884a92002411c9296238015cad6aac3ab, 0x8c3ec70f8026c51dd8026d38dd0026d37dc801e8d21cee0015cad6aac3abb26b1466b3e3d51c80daed8260f0302a43b700429cc9adb00125b072ec7651e856cc4b5a54d7369b5, 0xc14d5b23de08026d5dae6051c1f6382779be7aa637f268e17024b384a2f800044a2d160046a26328900101b43ac16fc013623accd0bfde8a549be004d8d84759ef4013669a888fbc, 0xad573802102ef3831b8ff09ea3d6c8eb04d90056ab970b7ef3687359c78d03db6b66ddc2004dadd6e004dadf6f00016580910a381dc17ac78667767704012c4c425168659ac13463, 0x572b5aab0eaec9acb3a8f5f6bb56df707fbe816fd7e005a6d17e006e774b2dddeeb57cae4e6fa00ddd6af9816cd72fb828fdfb5aa8bfc245d80be0026d7ebf0026c468f8011d81, 0xca6007ed2251193cba06e0000ce3ab764f1c2f0d53ca706e0000a820b4d1cf44c0fc86cf3a9f667014d91401035e86c86002191482e22080265013a4c8015cad28cff7dbe039cb7f, 0x4d88a982dbd7288e63b48433246cd47e624fc9800164caee067b468026c647308d504169a3814f44c16c8b358e498785e4027a240646b77003699c41328c899140136671d5ba5b, 0x4a43ae8ce3a9a5f2f3233f572ba0f5d4003168b80ea3c78dd0015bb8dcae774bbdd6ed73004db299dae28de1379c67abd40afcfec13d9dc98013622c99e88e28b4ef64163aa04245, 0x5836ec31bb990b79463846381b81bf8f4d2208f198f12d1dddb760023dcaec2d32c823c1436198f15792eee004a4759cddc0279d8652429888cb20b61984bbb0026d1d7296f2924, 0xb582d33331f0026d1d4c252448f48cb07c75673c5ec311e1f5a47e7ac04a43b533581633503b4b40b00252449147c753176538c59cdd1ac707c3f81b48f83e004d9292248a3e3a98, 0x2511546f093416e797a0e613d99bc669086bcddd7380b4cccd220040096f6cd4e9188a009b114ec462556eb8a3ae946bd1dafa60b760b13d66526b9d8e83654f59c0d78b49aed575, 0x6cc0c9250002b95ad55875764d628effb83e1d9eb1dd9a45240f4e80130f585239228b72ac8ec0e69105520211b1d2200015ec04009b261ea8e99428c83e2da8b299520b48ec46, 0x4720371b635ec9cb09d6b3400a77aa3901b3dc6d9244ad9299caa11229c007c25ee1247fbea994e001087d4c00ae56b5561d5d9358a3b3df93b0671ebad0a07ac78f9b2dc424fe9d, 0x4da9d33004da9b320029e753c7b6167d03c0e0dec009b61206006b23b70678f9c9caf6003d63c736b00373ba53802b8a3ad6aac3abb26b13aa757b35eb1e3e6cb707fbe3953a00, 0x733540098476ecff095924ce4a6de1058a9b81370fae46a98cc04d76bbd96386a8022f023737000988ac00fa6d6bc09c86330931deed648e18a00460250c855931776086db708408, 0x49b140098849c98adc4db140111419be4ef189c00d363003d11cd320aa012f52033e4e1a812f0fb270026d332793802d88b14c260cbf07578011c67a39ab7bc0b6b05bf4d34ce668, 0x9ed067f40738026c4727d6d46248ca1858cfaf00082c5392a00212638141cdd8d8f5aa0000dec020067a611d1c6adb2db70b7db9b4e255eec3bbc208f5435e59a6b68637258e12c5, 0x9c894feb38497ce4e39c05932bc811ee700080454d338002ad3e3a17cd5cc639b801163d713745ee62fb9dce009b240c8835781542416991ebd5bae28dcf5d124de7188164ef0ec8, 0xb4801167f59c153563001004298aad5ebcb34d17dc763391ae13550040a011334d8c00164caf2047b81001162d84b020e12af002a152ab802a955abd54008e7aa61a7b91d62f758a, 0xa638a6533aacd2c709095a6af6a4d55ab138000dc82b316ac2d56b71dd492655f2d0416a003bd9635ba800d48a5f3a040665632c896b0045dd417332b59244b5000809882d7934b3, 0x3fd8d676db7a6add3588900d6ab93cc6007410802e00510a39ea9869b659d3807425167fb1acedb6f4d5b9c4409ac490cf237c0a01313a408015902b38428e7aa61a6d9ddc6e714b, 0x6d31400c54c35612e7813140102a565075020022c8337814d534b37304e040045a603ab3d826b68a16c884febf41bc4d72789c00d30200014428e7aa61a6d9b84087b1b7883a128b, 0x67d2956e251a3930c573b095ab13f90a12b25304b78c69a104520e64abccae70026376226ad8cdea65db9c01098bac836128e35400984733d8ad3de1fb687353399508b84ac85dbb, 0x3d1cdce095410778139a39218952cd3dca7f738011cf5a528e3c7367b68f3bb9a4312a7f72b9c014a55b89468e460219eda36eedcef58f6d0e07959c6238a60dac9847f04001b5bb, 0x7a2623c569c3e4a88f77bdd284876bdc007524bbe700088a3ca7244a1d5d8f92544401224a1d248f72a129dd110053cff0c0052a328a1330958228100294a3a5d32653355a39eb1e, 0x93c00f6486bb24841f00279ba553a001ee902a9d12a7724be8a88f773e1284876154007524bb892007ba40e9254a1d646fa2992dda74003dd205447c8d287477be09674004452a76, 0x47021ce988153e19bb84ac94c1204ef238e467b14823d31cd16633071a052af0fbc4e87526951e608003bd96313a80036615b1d000767a239a641540383ef50902638403a0a55e55, 0xb18ce13154d86a2edc561b8ec305a3ce468f2c8019cf11dad0014a04a1964c3dd81c44db56908e800304720e09431656459002603a6359a2e2a1a302d0c000a528e974c994cd56e2, 0x4000114a51d2e993299aadc4594bc318222083095b0d13b1632862c800b29804529568e84a5c24b261eed68da4b8000e1091ad000980452956e251a38b2e43a33d8ada8e4d03bbc, 0x6b80116c4532d0fe24bdd6950a1ae47d6c00b630568003f892b4d954286b91f4b802d97b3f964008ea528e974c712ae653304165eb1e739cce8cf6d1e4e1bb9a4722c950d395830c, 0x6e00010594bdc6e5b9dd4e5168e5b089aec2082ea1e2f09b4d6679821dcd44b71b5c00085b08917b9dd2392f3961571755addb5c12865ac1dc8583098256d70033e386e0d3922c60, 0x61355aa00046e7748b2ca5ee3399ddcab93dad4fe80d76e30844b9739b6328334bc59cefa085de7186b800325f1ea89e600adaddde00046e774594bce608cf34a1a32e7002311519, 0x62801ae0847356f8e559299b21204b16b9a9afd81391e49a5668c50002373ba474eb793c12cf966c5da3d58a00dcee91d719cdcab95addb956493090263d1c4c355b91560869aa00, 0x4722d2eb3b8b009f724334deadd9b8f5aa00dcee91d7d459652ec79cb010c6f54105a64f59b981e7990a0ef106b9864721e5b4582cb600370dac28c2e6001e0f001aec5bd80776b2, 0x1d1ec10000097d3ce3640159cdd04a949e21ae6a6bf606b85932bc7f1ecf6008dee775719cdc9271e4e5cef179bd339ae990b45d68dc49801fb1334b5c000862a7d4ab600b1c0aa6, 0x67a9414d5004d9a4a1233140136cd2d80136cc1ec00e612a023cd34c1a1e87e3e4104a00ad606b9828feb5e84f0023810c54fa956ca600b658fbb02b55ca0e8d861269227b4dea3d, 0xcbe78f62fccadb37aa8fb14e6d340355cec70303f385e1e38d9c8d8b404d24f0047d31b2d829814138e18886e437135d6e7004d930131182a383f679f49b0172069764637b949a00, 0x9a8e1101b4dab6504229b24700084eca551797a2129234400213b274454a6654db7a46cb978e07000046cd00b373299abb2593163ae77380011b5532cb604f12eca3a98d6e573b60, 0x3b3c470af1498dfe754109dc03800261669a9a98dc875461b988be1118c01176306cea006926212a362848e5343b3c7651f1c268ea652a3b64a941c001a50951b1424729a1d9e31f, 0x199d5de884734dc2473d1cd44ccc331c46a81e2b9beca2d16800301dcc55c008e82ee888000cc620f06ab8ea0027a8e974c994ce9eab71021ced37a905303d6931612725304a680e, 0x3abbca91d05b85a2e026990ace5578a01600513315c4d638089a003d1cf0cc70988c151c1fb3cfabb110695b2e1cab801364734dc24739a3d99202a1455ee54195001364ab39e231, 0x6465828c020026c9547250b40b91290060f068c4c85272bb2f75dae11d52be5e104a0d25899ce2c1018026c908e83d44b320a11a489bc3948a462ddb14773188026c5a4aa506233, 0x1182a38c51e0fde2cf47c8860ca681f498e43683444bd231bdca030030558c312034009507811443119b3808009b03d2a8e01c90c85272deebb5c23aa4823369338ce8f0230a4482, 0x3d2cdccf46929b647309a6078b29a6b4ef350182de32497a3d3729020026c8e4a81148ef1980cc85223b96f6a96388c14c5960a0acaf018026c04520cdde954700e491d510098e13, 0xa288c01b272ec35b0539a8c5ea209a997eb76b9b063302f0f13c3100260c41a4db918718460c401b2078357e2300036489491439020d0023d0522882501a000413d46e2558e36868, 0x535cc46312f0f0709ebc08c01ad4c17878ce4f35cd8990b46186dc1c001f71b3b8c401b272eb60a737828f2b973de656d9bd558b5765d80bd45739308e9231ce5e2cc5e1e5228747, 0x83a1c8a004c01010238f4288ab272870251c83a1c4600046c062d220a89aa0a38465086c6ebc478450047cfc7c820c401b272eb60a7311b48fc7c8208c01b272ec35b0539a8c5ea2, 0x5d088860067eb60a9826134871f23370dcc15d0889800219f4dcbb610888600678226b1c3c3485c3c71134001c0947098002337183130d11c00c28a06c8c004c2c9ca1cd904a151c, 0x10db8c18a85886006145c2e430001130237a91761ad23c4886b37304c151c1180130237a914088767930871c0890c00466e30a201108801830e0811801ad4c07086468fb70dcc1, 0x43b989e003f6c09ce643b4dea3d64129496625000ec46831340109d910d7e46523bcf51f5929952291ec2898003e11984225a1a572bc8fa996446001f1b86a6088974be8fa996446, 0x9a9c9e1aa7e588fc78d5c72ca4a59299524f7a8f4a0543b15894007a4260a7251dcef0936ba6655174115800f0d558b5765282fd3cd72a265b9172a001d1152e95000a4b314001b3, 0x43d0984d25141fe7e3c15238a6052c9a6f58f8e9464c006c8fc7854c720f302083964c5d828dcc3a43c78a800d92fc8ca47fbbcfc788fac94ca914c28c6500042764087a0120b12, 0x530626bad1cb95a454280009898312c9ca18076ca37068f429084c003d09c7e591314cdc373057c20260022eea30930000411930342300069b8c28b86c340060c54341a000104709, 0x84bd0e40d00020082355a7d4ac7601301b097a10c944e2a2c94c04005c6e5b9dd4e6b95a9dcf67f40d5260a0b2d693a6b73b1348bd78d58b87943b2d16cd476bd211a3806d241a00, 0x142261403079dd5ebf2aea048889669e974c2969a9b4ea8548465bced534b9fd268347a1d100800ee24995b0ca2108c00040452ab76c33891a41400020095bc36501bad0a2c80800, 0x53b88f441142a5a7196a9bc160002021a402dc893753901000088b043d1310ad93488214712ac782883008ee0305bc6488f9137c60020010552f50500804009b238651d1e2608202, 0x62a9966231747530f5d9b684cc1113095a27010004d026da144c00d91ca15054d0b800023d02016c5532a408679ca9dc41445afc471d3903a162300260310a830cc460002008cf39, 0x9fd00088b04506854405c10466f732ce33b2530a23aa117300260b0041dc862170002802ae56b66b78208cfcf5118026cf32e3ec460035d1816000a01116080119cf53953b89560b, 0xb8dc8088b0588c606f604645c6bdb3396e2f69aa40c0b0002c46140128ee3720222d70cf176d85ed35482860000105008477e448de2e001f8f8d411800280251dc6e55cad29e773d, 0x51811160805bd1a4981c88d8ebf7791daf129aa6630fe373f016000a009460805bd1a439b8dcab95acae5cf7995b66f5562d5d96e6980222ecd78ce35c2c995a461b8230005004a3, 0x59a9826a8044263a7f0580005ad1fb960e2c04000048e406cf6cb3d9298260a8eb16383f02000100445850055c51d6b540b12581a5b6d947531ad50a9925b37a9f8f904010002802, 0x9952e980b00571475a12894000b4d2611c1484ec9cc2351a72faa6170000498849a1a641200b60e12542ca3e230025e18a3a5d3267320a0013af6a5d326533a7811eb1e3d6d0d1b2, 0xca6773c0b0a5f51ca60683400024c65125bcd86d0824050cd47a5f4f0863bb106801e80d3382c000ba556ef786023582a9c0200016984d0ba3bb27322c4a2306a030b81a7c0e6783, 0x400940194cad3f2d33a5d3264230000809944c036974c994ce9f57aa055e91d339ea3eb253049532d200540002026501b4ba64ca674fabd51308e0a6ee12b20929a5bbc200540098, 0x1189764326b0b829bb728540002020545d1a128c1ea7ada1a1a4b31f84e5a2e00010468e180c800020a894082e406cd66a60504d8b1c1f8c000f48e82cf5b28d3d6148017002151e, 0x63d6b5560b0eaec9acb385501b3503376c92b403dc6150056eb95ad558008b851857707e7ab4c74150056eb95ad55814614be5f5caa6d92723c150001329600abc35404000132815, 0x718e1d8ca1a0b8004832aed6a201c003651d4c2cd4c303cbc914e92b99a44ee4b0c8008d80c58d2300000a95187585cccad651102e000aee0cf1f593954c72dae245c000256eb8a3, 0xa81131ad7ac79ac7ada1a365869a2cdcac71ba9828c51e33870ec650d0700001054088e1752a974c63cca674f406cf6cb3d92981e068eb163698d6904103f1e2c99c67162c02e32, 0x84bd5a665d91c93441bacd07000010b82a673d47e12f569ec8e49a20cd1dac91a11000f41c908720000966957d2100008c717055e81484eca3db64d064d0a21090550390000a362e, 0xf8002a487a0e484f10a42765b63400402009b24612767a239a6f520aa01c0163848121f8e14481816d0eb04010005408678fc256472076198e48000085c158db8c7039339ea3e44, 0x339ea3e4484bd5a665d91c93441bacd072001705408384c121e8420a31e1205d92a36c413434c92000a811eb1e6b6d0d18659b1c1e38000b82a041c00530f58f35b6868c32cd8e0f, 0x8dbfc64eb2c491c2350b801046a7c8c800028f0dc2e8a194599c99414ac2e00010b82a1f24c19c6394c6b5eb1e6b6d365341b929d8ca1a07c005d29ca494000107c92e3830b82a39, 0x508d043340582c0002208df6c2d585d4cc34003d15021190002a7a343d36c420a6ca121f000083e2e0a81131ad7ac79ac7ada1a365869a2cdcac77b0dcf2a60a3147e2c143c96017, 0x70026d8f0a0026d8d070000801ca31c2a2305a607025406cc1eb3058000801ca31c2a23243d029bb84ac81c0b000b8163824a600201000b82a040b87dead34d104754a638ca3e44, 0xa804469812ec81604ca31f3a8e406cd66a603316363cacb382f5799cc8299e121cdca5e71c7c600400552ad580b802974c0a0000801ca31c17930a88f3b8acf633240ec8e3b2014, 0x46c4e0269070000204014163e7272a2e14b35302942c01602800470982a380a003d23a72068000204604488e0b00006d8040005403941183aa95799cc8280d12b5b648e024740200, 0x9aa9858b22f0f01c9e05000040182a381bb3053487f351e1054406073381c00010060a8e06ecc14d21fcd482a25344858b22f039c60f48b989e7079038000182838d873850380001, 0xa4ca660aa8d4c14000080809395382e0a0a6b2601bbb07104802d50cd54c3d59aab68210500004d3de1e94ca8590b01c0000c151c0d0526014000080a0a8e06ecc14d2208fd4512, 0xcb9ef32b605828000400e6c164763e70280b00010020a786aac5abb2eb016fc9a8517ed74cc51fc6e058000801053c35562d5d9758a3b9de1ae164cad228dc0a000080182d5272a7, 0x3035a2c8e458342e0d000288bad0b80002040130029395385440c2568ac28000081004b4560a82a000500408c051ae35c0b21a2cde1e60c582c1400065380b0000409958282946f0, 0x2805ad1f871420d00010020a0105018b46e308360d4590f5a181fa84180005461341959834000a0200428220b309b90806042680dd702c87164583000010200984dc51ab456e4, 0x3730574200c80002040105440c2568ac300000828080c0686917b6d94740a1054287771fad570180005008028e45ed8822c69c65071b789dc20000523b6ca602ace36f14d1ddea05, 0x2064020c6383434bf45edb651d41a385886966ed42a659a69ebb451bbd4f7225ced3d3da0cfe801b0000409710c80008010630030a79cae032c2102d1726d0600002040c29e72dc, 0x6ce54eaa8130444c25689c18000506402040631c1a1a5fa2f6db28ea0d1d5c51bbeb4a7b90be76d39e9de7f1ba007096b30e879b869612e4440d003a62c5d0f0013d410e000040a, 0x3586c000102028040c5fbd5a63a550a47bb61b8ce601a00028081900afd8e6c3e6d810b3de92d469ea0a9ee5409dcfe7a0d000301402d929826a88382059090400002040631d7e1b, 0x1493c1c0e0002b77ad7a07400010202948b75fb1d1628db34950084702567bc0e26838007ac7b7c33518be68373cb3c38000082808bf63834348e0dbd1a5b80b8a1540d000040846, 0x131d01c00008101b5aae4e54eaa5fa8564280700002045f8356ea4071ea3e1c0f29942b21403400b3548a43c000526b66f50e0000204050301aa45bafd8e1c0eb9565b2096da3907, 0xb1d7e0dad57272a7550394cd90faa4341e208a534d2db06c0637984720e260ac580e3b6f00c0004da28b7c1f000101402060041b5aae4e54eaa5fb1c1d1fd6aa1e828848da3907, 0x72a2c0a1404c71e47902800140c0100408a603d71475a4e035521c7aacd175e1685d8007001f0fd0406800060102030040a534e4f51f53aa430c0838486ee5db22c0e0002028040c, 0x14060c01010020a5410672a70c3020e3608a2f6c0854a8b68070000c18040082804a602ce54e186041c241145ed96637da2a40a0002028060c03a9ab8a3ad6e1381d473d63db2, 0x53a856418208220ea909820000a0280802045401d47b8be8205919418a19c096e1a584b91101c000505004080303a8d51b8be840168b60c582c09000080204600b150a137c7d7008, 0x18040843078001e0b84840000d056b41e000681e3e0e0002c0ab206800128b05800100adb0240004038641403d9021460db90bda6a9470181f1d8deb810000081c0605064e4f51f, 0x20201e03033c6363e018001a07188100001060280a0303840080f05950020007014177d028001c045183800110641c22000081c2078088001c1002004160707ae2084d008001e0b, 0x1100808122d00800020469804000101804000d]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 480904 1286064 autsM_0 autsA_1 autsB_2 specs_2 [] 9 9 511 63 438 43 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1286064 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_1 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[3,1,5,0,6,2,4]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 775840) = true := by decide
private def ptags_3 : List Nat := [0x5e471000564710005a27101805538b, 0x568710005e6710005a671000526710, 0x5e481000564810005a2810005aa710, 0x568810005e6810005a681000526810, 0x564910005a2910005ea810005aa810, 0x5e6910005a691000526910005e4910, 0x5eb210005ea910005aa91000568910, 0x5e461800564618005e2618005a2618, 0x568618005e6618005a661800526618, 0x5e2818005a2818005ea618005aa618, 0x5a681800526818005e481800564818, 0x5ea818005aa81800568818005e6818, 0x52691800564918005e2918005a2918, 0x5aa91800568918005e6918005a6918, 0x5e2520005a2520005eb218005ea918, 0x5e6520005a65200052652000564520, 0x5a2720005ea520005aa52000568520, 0x526720005e472000564720005e2720, 0x5aa72000568720005e6720005a6720, 0x5e492000564920005e2920005a2920, 0x568920005e6920005a692000526920, 0x5a2628005eb220005ea920005aa920, 0x5a66280052662800564628005e2628, 0x5ea628005aa62800568628005e6628, 0x52682800564828005e2828005a2828, 0x5aa82800568828005e6828005a6828, 0x5e2730005a2730005eb228005ea828, 0x5a673000526730005e473000564730, 0x5ea730005aa73000568730005e6730, 0x5eb248005eb240005eb238005eb230, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xa9462010a1462010994620109146201, 0x9c46201094462010b9462010b146201, 0xbd062010b4862010ac462010a446201, 0xb1882010a9882010998820109188201, 0x944a2010bd882010b4882010b988201, 0xb48a2010ac4a2010a44a20109c4a201, 0x9c4c2010944c2010bd8a2010bd0a201, 0xb50c2010b48c2010ac4c2010a44c201, 0xa4a220109ca22010bd8c2010bd0c201, 0xacc83010b4883010bda82010ace2201, 0xa1ca301099ca3010bd883010bd08301, 0xb48a3010b9ca3010b1ca3010a9ca301, 0xa44e3010944e3010bd8a3010bd0a301, 0xb48e3010a48e30109c8e3010ac4e301, 0x9ca23010bd8e3010bd0e3010acce301, 0xbda83010b5243010ace23010a4a2301, 0xba0c4010b20c4010aa0c40109a0c401, 0x9c904010bd8c4010accc4010b48c401, 0xbd904010acd04010b4904010a490401, 0xa24e50109a4e5010bda84010b524401, 0xa44e5010ba4e5010b24e5010aa4e501, 0xbd8e5010bd0e5010b50e5010acce501, 0xa4925010ac525010a45250109452501, 0xbd125010b5125010acd25010b492501, 0xace25010a4a250109ca25010bd92501, 0x9a50601092506010bda85010b524501, 0xba506010b2506010aa506010a250601, 0xbd906010acd06010b4906010ac50601, 0xac526010a45260109c5260109452601, 0xb5126010acd26010b49260109c92601, 0xa4a260109ca26010bd926010bd12601, 0x9a507010bda86010b5246010ace2601, 0xba507010b2507010aa507010a250701, 0x9c907010ac507010a45070109c50701, 0xbd907010bd107010acd07010b490701, 0xb4927010a4927010ac5270109c52701, 0xa4a270109ca27010bd927010acd2701, 0xb4928010bda87010b5247010ace2701, 0x9ca28010bd928010bd128010b512801, 0xbda88010b5248010ace28010a4a2801, 0xb5249010ace29010a4a290109ca2901, 0x240000000c000000040bda8901, 0x6c0000005c0000004400000034, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x674000005fc000005ec000005e4, 0x6bc0000069c000006840000067c, 0x89c0000089400000774000006c4, 0x8ec000008dc000008c4000008a4, 0x9a400000994000009140000090c, 0x9e4000009cc000009b4000009ac, 0xa2c00000a1c000009fc000009f4, 0xabc00000ab400000a5400000a44, 0xbb400000aec00000adc00000ac4, 0xcdc00000cd400000bcc00000bc4, 0xdd400000d0c00000cfc00000ce4, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef4]
private def c_3_0 : List Nat := [0x85cd400e1698d40f009a80004a431840ef2034045312f00009481300009460a004be9564b604c040a0e89dd602004da6a7e428ec1400b604ec9530102a0602004d65e1318934fc13, 0xc4d294a3003b2086ca5000f0198d468000252309d4780c93e4a1a2aa4a6c0090c8ad8a35205a4c0001498f2790000948a3084be3b1f3404530853509c5e9a5f04859350c4000e05, 0x3c8ec7600012512800011e66aa451b09d5360cc909a1a490f4aedc51801b8ce21155badc00104a8dc6e00004795228e4d36084be3b1f3404530853509d3480984c4253299c6a46f4, 0x40372351d97cd2606b81360321b363e436003ccc26000044c22d173b4c0006b220252130001e6672f001e6651d0000a631a0000a60dc00009008000009369b00251305f1da414800, 0x2231e62003c91088003b1d0260a8b1c80aff8997c8ad2622442e0f804c400792291400139a86d4702040262d173b06c00190d496487851801473509a90d45a4da7cbe85732683a5e, 0xd829d50298cca2e729997da4ae0b896473518cc80002454d400ff7f1d66600813a81473033e24700073ad864d99000f24d26800260a0b05df05e39341f000051d0ed313981a2645, 0xbb81899006183af0008bc58ed7700405a067b60019ace2bd90004c213482e4d91d4c00024f4c401320d82a635399978e4ac6b890d2603eb1086430017ce6d25705c4b239a8c6a600, 0x34462a160b91087536f99cbce921800be6861d4c004498a3cd76461904d0df21802641b09828873147d4ec84b20db2ef780b018d6f78033da80d071720d207300402000982ad816, 0x21b58d0df81cc51e1721445eec3b2014b0418bb500e7122a4402003417ea6eb0b93646df0010c03320d84c14d25705e4711188150f356b0a45e678fb58000243a1c00019906c260a, 0x3130891521800368fb210486e5731a886000da3ec84100951a04b0504c0b3121c281a0e8cc818617079619e806d199c0861910c001b47cc4d0c32c250c63d6510c001b0982a6401, 0x7d1340200014ea22003cce61a003cce1f000014ddbe000086c14d43eb582e4d1c2b80c4486b580043053480c448a9cdf0eb80039ac002ab480c4c22455a8000086c148f2195484d2, 0x39c54d69b2d07d024300395cc6a5880002430d828bf5399b0cbc0e8f1850094139a8b48d1e9f448b15f8e928002180436d62f90877333eb7d00942f091f10d3516963114d8e43d3b, 0x21a3cfa5a12a7c860000a60d49a5886c14411ed911a5a21ba8aad27093088183c4564207578e46535218007a413199d92430006c02945890cfb642080400434a2c4bd33050955c06, 0x40800021351b441009bb98c00010506d09312c0ed8690071863d1c178a50e7a2bb1d541e2180004970d80036012198e628f211f9201d2c200020021805485a2fa7cc6000086d3085, 0x2184d021931804148d4a4040ad58a911205c35bf528004684c3263050401b3677c2a48702aa41280009864c608262488c4f87a34004331804260a68ba81010bbc04981648379ee5c, 0x480901c618f4705e295fa4800010998d02d1045dce64c4820400630084c32982aa4124ad041ceee8100004264331a0432944c15524ad045dc8600491f89e38922480125921e13000, 0x5094fc8b1d8e83edf7230136f82e0fc493060b441a1974a6c00010506d08922c26e521f43a5148810000414434086d08922c26e521f43a514843001e650a4001e64e94000ee66c3, 0x61040c6010534410c980859bcf72e24076444055536d50000aa89b00004268131a6d209f1db7df04464b455a190fa61163840800117764801020109a6d5a0839ddd36004098c0213, 0x5f5304f1f901dc24000152d1a007c41a28df3b42c24624d048001364820328d80b08208100004264340a3d84106a86517015682086003184c32981c1f9164d19c9916000990d028f, 0x3a802d10923d084309828ee2f42ab81c0626402c81625c0502008fc80ee770010c26634284916ea080be3f203b848004331a140213052b410c940ba821010b3dc2444982411a22, 0x750042484408b8141306b44363a14b59bcba039da10de00004241b420e9acea14a045c0a09835a28f0292e010854860ec3c69b7800791e0f000796b358007f430f1ac00602fc74d5, 0x439e8ae4f5ba155cbf6a0186eaa4c0e43c1776246000f27800701d922a4721e7d2dc00541baa552000923e62014204c14d1752045cd517b790e7a0e919d6c35b9340b235b0d50200, 0x1e20401247b0dc4ad540800240109a115a6304324e6904f910db142780086010906d088f4093c7433931ea48a9270f1c212001e49c4e0015470b2550f0f400408491f3100a10860a, 0x7479020027848020a1d205a2130db591733121c97577039d0ed13221158e130013c2443129cd5c8b000049e81688483e1331b253e7309800244300a2c741f1986e4c811c13564aa, 0x800268727848860199891aa81482dc88d21c344e57740801f09f6fd82c23154baec6275b800f36254800055f4f8009e1299891aa134382902eb0b8c64638408002687278285e27, 0xb54264398ba816111747c26006a890e6fc689683e5f5810c00370d02a62170309200127483426000127424000129414000500486122784d0e94522044a8b42ab8c6060dc56526b, 0x2c18c00013f354266b7c26d3edfab580b04fac566b463ae206bc874586814068a9cd847a230e94e4f003aa0473458005c77088282e06074010e003cd7502000156cc6003cd5c9e00, 0x15d50200015b4ac0000a5148d53f13d5c636fbe0ac1a3d34406b81d2ed544527800beea340b8ee7a00354365f2b3a8d02e3b95800d51bcc51e58b206c82e335380ac39551580129, 0x2b206dd76225bd5c8731dc5be9b86a7623749da367b4d52d3a80b0a0d42a3524ba78284f003d1b65a4f000049e4b9692e000153d60003ccf94a00015cd3a003cdc936003cdc10e00, 0x4284487316d8017ed527ae9162e3ba5148633d37c36f808910fcd400005aa4f5d25148d28198dbef83d345c85c32b047eaa0d80c74b85f80176aa22aa800374c2e800014a2909e4d, 0x5f8ecbe7e688186f177c81c72d66a0010aae032fc00d527ae97e8b171dda885088280c0e6d9adf11589c15be733b23c8cb22613c016425a9e163a312c964005fb549eba458b8eed4, 0x572fce09c6a000049c4e00002d427a0038d61d2cc06bc6e46a3b2f9a354767e6dbf4462150a8da27a6f000485f0934546db0013d00dc8d4765f346a82a6224093f03e75599b62a05, 0xe35874bc6f0ecb07e70ae006db7e88c42a151b44f47a0013d00de1d9f8b0d50982574d13d38400d46aa155c6b09ae9162e089ddbc000093d00dc8d4765f346a071ac3a5980e2ade, 0x68e852d68e42408d8861888600012243e006ab50f41f42ab8d61398ae88613001e9a84f4035476583f4c4485f7e07c26435d07c00750fb5448aa5c1b5a2371cbe43e000093d00d5, 0x7e8889f4c139ea067055a25d477080b906122d9e800010a2e931180c82cf8c22a224003818bd0f400402f1ac3a2780002131282a621d40370b11a8ecbe686b690e1d42f3b8b83ebd, 0x500dc8d4765e139a871acbe11162686b690d5d02c16c308a6c6209400133d0744a802c04c00012187026250ea01b8d68d0ea3abc9788a686b690e06af71280002430e04c4a8d, 0x8fc801866431980094524a5bef881912cc7a1446d983621b50012995ca9120001594f4000084d01355f07044d612bf5f69c3aa4486361ac9468160f89400fd7d9d5e4e8270b5d843, 0x2fac4b45e71374243e3219a40281f00182e81f0599ace929407c001287528a494b7df1663d09e064409889fafb4e1cd5a5f58968bce26e849a86660ba07c1666b3a4a50110000264, 0x4dd492e9e4e852e81d000044a1db31e928a494b7df089964b44e1381910443e382ad725c39cc4380304a4d34b6204b95057110004a1d4a29252df7c598f4278191026fd7da70e6ad, 0x280000225090f9c8ad2d80c12fd8b1c87c002d3a82277338f800024b09400010e27a441a0ca98440000895281db32911a7a94d35bef886c4444312b53a7b6f582950f50a05c6a341, 0x89dc44000ebedf857321dc22852e1a1c864000404a5b33b90c800754091672bb95c00010e889e2fc73934167e0d3aa048b395dc44000e84c444d3f0687c50089dc20220040916c9, 0x5719000853f0ecae000087444e371190a01a0a1f9b24d11000a05709140001d098f822853f170ca3f60990000105870ee1033a995a0304c247c000087426220a1913c4d3f0f8a010, 0x9889f0df9495c57355a86806092802c23091100128a4158003a1311210fb312fab9624420d90440000a343a130e088ae1a2802c22771f04106991e19198628e53056be11000883b, 0x10d4dfa330000438985187c24341090dfafb489d4860000874ae2209b4a066108bb4a05f0a2b6200333000032915874ae2209ad4060959c0e203308940660001050668a19800021d, 0x900002980a04da51001ab4bec22a10ac86400005bef80e074263e08a990a7e341115ac921800ee3e080947c0000870441d09ca4aed615af86664330255a4328044ee3e0820d6212, 0x8e3281c220004cfa84050483a6b7c37cae58032c62a412659044000e84c240a421f6625f572fd627320c56c8440900002220987066df7c10ca0980c8954c123211012ad2f308a964, 0x1104c54ad01d0eef3021a0038aa6687896a1611c86600110483aae2c10cbec275108c87e0d0a800120e84c14843ecd456225718c84df3f591f04186aa9c7110f0f676a7193b0502a, 0xf0cad2ec1e90c2400141890c430000ace3d001e6d43300004441c0907426ae2c37df10d88cec54e45697260a6199347f03473041c2a00004241d57161bef886c46773c52cfe8342, 0x1223c440009075d4fe1207400ea811b43a0000849f0df61a422a060504605070a068c2dd7b04d5ad55d04c00b12d30883640980002130e848441c151adf09f6f95ed6d6048cd6b60, 0x8059082b13442a3c4b30b404a1611000248f3eccdaa240e80024c3483e1be13048280c0e89c020a1730875087d58d9082130004986613b355741d17088da8f232c83a0009315fc46, 0xb215066000904d8690050181d000b876c8220da11aaba6892c48ea174042c3428aad822a1996dfe6c85abc60300004932d70c1b1f43300048b23c638a8001299890480009241860e, 0x8c0984140d4cdec7563be89d2129b2c1c2a3db006c3000238f62115000021209b0d20300e02423020a06946987b0cd847563be89c2a9db7e230d09800253315359325e568e45400, 0xda102e2f7547848275e87c74166b4943030000498690098c2c8331a02415310308908d51204c00d181104d0b11a00024c3480cc340a030382f0019801303319800021261a403a09, 0x71ec0c00090cc601361a40147d030385f0a0300024011804d8690048291e7d0303a662417c00e4ac8f05cbc270d87d7a161d4924ad60a8cc001209b0d2164198d0120a030384500, 0x11bfc546f5a580644d7d04c0012031122a495bad426eb1c1361c13000496e2f6132c482c0fad026050980004880980002124830c26301981823026105034f63ab1df44e9094d962c, 0x8d4765f34988903eb40282000120311026305b80d1e7d99890e4b40180002062207012035345010030004c0c447c37cae1d048c000010901888f86f8ed3f152484c3abf0e238f6d6, 0x7f80c00010901888f86f82038d6019322adc5ac689e3a8eaf65e249a3f4de237f84c00010901888f86f82038d64f8aec129191343cfa0480024062200c99157c37c760a5faddb8b5, 0x945e2c04bbbfd22455aad09e2410bf41200018062f160201900d622a44d86e11bec100027af80c000300c06000900488f86f80c98080e35812dc5a84e344f5a474492f9a3f44621, 0x48000601040ae2f16024a5bef8229fd226e11bec26000084806088bc58084523be16edf57358763a53824000300c5e2c04bba01b8d68d4765e06042d5693412025fa23040000601, 0x192a5d96321820000304c5e2d7737041f61338ae412000180411178b010d81e7c359be100000c02088bc580977049fd226e0f099f8fb09cc4e2ab2d975a099732b06ed1811a0ee10, 0xa881000024211322824000148b10380c054201e100000410127f9d808a248915f09f8ab7c946f6b239820e75b0de04d16d800c090000c03168b810100948915f09f6fd82c2d6, 0xe0281ee860860a4fa09800020909a44380705024000809025fe6f0991494f847305be0503b594c2d073c026000084c38070504c00030928922062292a8ab73db0420ae070ed8613, 0x108c000024a88400120fa88261d073a1821729be83e00093ad861726c8caa1a3e874701d00004261c0507c1eec0a8609d210f80002120e029d0c10c3e82e524807c00010924588c7, 0x4bfc141c5124454fa6986878212d895c6c93534442000080c240a0e1383e533d8a86cc0460d592a375c08222a0000647210a07c00010484c3e0a470c1a64e29c8e4214098007840, 0x8033cca2a00048020c1087520a22685431210e800101200885fe1337825f4ec6987520a20e0301f1c84400a4626406cd2cb8511818000404842ff099bc3a17074003a00008480613, 0x1bfc121337884181d758a8309127204608019dd8b62755aec6c0900030422a0c2449c256d05866000900c182115061224e40875a4eb6b1846d76030c000080900c3ad275bfc266f, 0xa0a6d609da85d2a278a9278180004805bef886c45002709878648d2b4f69b6f52d390f40585c683504dd453b52ba2792e140e80006bb3f9142600049e87b66b40789c7f060001012, 0xa09276f66a8c448000e8a98468339dc540021590822a0006c3a8f2159082210004a665e0e800020c0e06014180004802df7c436228006075d6c32695a773db7a354a87a6d02e34e, 0x88c80003090249a3f75c498c653896e10fe370c800df7c43622809d8c0600000a5149296fbe11b4c2b3d2de1443dd2e29d4d8c000090400424e46fbe21b11404ccea722db455afb, 0x82424036fbe100210e0a9c824180c866eb89114d87f46bf6985b138a1fc34102e040003fa444020003b2086e1a000240826a4187640d12c683300004242a72085840b180c920c3, 0x4870433339081c62535219c0260cc08d03e12001c6250c0283616353804400040804a210506d1e05210884200090804a3010934669061b0822210000c24c975c9432ea689a04200, 0x17b54528f5d2e14ed123060001200824303b61985201c08b5a3c0e32a086c2d11c11381e36372691a97c7432000400424181009443333908848d10a28c3298484889a18000202401, 0x89858001204280f87225a3c50005899c4e0001b495c382a9f44400018615cd21a8657c2f1c080320004049d502999c84000bb09c320001848303b4830cc2190505c1d1c8f1a10892, 0xc2408048615cd21a8282e9026949021911080ee27423445c28068142cc155b98ba160004810030082430d20505d204d4086444203b9495c35068580ac155974b69a6c3cc086c, 0x48502d127b440dc140002c241f2686920160000c30ae6902c16000084812350b0700cb71885d02306f864eb0d77444173b103c4280b0000406090c2b9a4350b0700c2b6b07a5217, 0x481652d61581846110280012fd7d9d4220009020120c0882837310e982667512a18e4fb0289846b90280016120f850401626a4186110880006090a34a2421121d1a216000042403, 0x300800090182c10e802b58b21e6e01a342d8ecbe694a36431b065160ed9e57070291c1f241399c0c0002406050137c2080063e28c1e360502712a40c404003cd1c2800015240400, 0x7403e090c0a83a42f5481d49a8f690ec841b0080012050201d5e592e86dc46a03800121e11af17c3a03800020901018086c03c4c0800028280c00010043805000240a026b0303c23, 0x4080532814000405c00080001805cc010001402092e80400050080cb6030001016cf028000608009bc08000084402000184a6603000040b310180002020302c2409018140807, 0x100406250080008011d80400050930c0800010100c0d010000a02900080004030081e02]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 946323 775840 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 388 36 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 775840 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 1286000) = true := by decide
private def ptags_4 : List Nat := [0x5a471000524710005a271000562710, 0x5a67100056671000526710005e4710, 0x5a28100056281000568710005e6710, 0x5a681000566810005e4810005a4810, 0x5a49100052491000568810005e6810, 0x5a69100056691000526910005e4910, 0x5ed210005ed11000568910005e6910, 0x5a261800562618005ed31000569310, 0x566618005e4618005a4618005e2618, 0x56281800568618005e6618005a6618, 0x5e4818005a4818005e2818005a2818, 0x562918005e6818005a681800566818, 0x5e4918005a4918005e2918005a2918, 0x5e6918005a69180056691800526918, 0x569318005ed218005ed11800568918, 0x5e2520005a252000562520005ed318, 0x526520005e4520005a452000524520, 0x562720005e6520005a652000566520, 0x5e4720005a4720005e2720005a2720, 0x56292000568720005e6720005a6720, 0x5e4920005a4920005e2920005a2920, 0x5ed12000568920005e6920005a6920, 0x562628005ed32000569320005ed220, 0x5a462800524628005e2628005a2628, 0x5a66280056662800526628005e4628, 0x5a28280056282800568628005e6628, 0x526828005e4828005a4828005e2828, 0x5ed128005e6828005a682800566828, 0x562730005ed32800569328005ed228, 0x5a473000524730005e2730005a2730, 0x5e6730005a673000566730005e4730, 0x569330005ed230005ed13000568730, 0x569338005ed238005ed138005ed330, 0x569340005ed240005ed140005ed338, 0x569348005ed248005ed148005ed340, 0x99062010910620108906201005ed348, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620108946201, 0x9c46201094462010b9462010b146201, 0x89882010b5462010ac862010a446201, 0xb9882010b1882010a98820109988201, 0x944a2010bd482010b5482010ac88201, 0xbd0a2010b50a2010a44a20109c4a201, 0x9c4c2010944c2010bd4a2010b54a201, 0xbd4c2010b54c2010bd0c2010a44c201, 0xb5483010bd083010ac8830109ca2201, 0x99ca301091ca301089ca3010bd48301, 0xbd0a3010b9ca3010b1ca3010a9ca301, 0x9c4e3010944e3010bd4a3010b54a301, 0xb54e3010bd0e3010ac8e30109c8e301, 0x9a0c4010920c40109ca23010bd4e301, 0xba0c4010b20c4010aa0c4010a20c401, 0x9c904010bd4c4010b54c4010ac8c401, 0xb5504010bd104010b5104010ac90401, 0x924e50108a4e50109ca24010bd50401, 0xba4e5010b24e5010aa4e50109a4e501, 0xbd4e5010b54e5010b50e5010ac8e501, 0x9c925010a45250109c5250109452501, 0xb5525010bd125010b5125010ac92501, 0x925060108a5060109ca25010bd52501, 0xb2506010aa506010a25060109a50601, 0xac906010a45060109c506010ba50601, 0x94526010bd506010b5506010b510601, 0xbd126010b5126010a45260109c52601, 0x8a5070109ca26010bd526010b552601, 0xb2507010aa5070109a5070109250701, 0x9c907010a450701094507010ba50701, 0xb5507010bd107010b5107010ac90701, 0xbd127010ac9270109c527010bd50701, 0x9c9280109ca27010bd527010b552701, 0xb5528010bd128010b5128010ac92801, 0x409ca290109ca28010bd52801, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0xa400000094000000840000006c, 0xf4000000e4000000cc000000bc, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x774000005fc000005ec000005e4, 0x8ac000008a40000089c00000894, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0x9a4000009940000092c0000091c, 0xac400000abc00000ab4000009ac, 0xaf400000aec00000adc00000acc, 0xbb400000b3400000b2c00000b14, 0xcdc00000cd400000bcc00000bc4, 0xdd400000d0c00000cfc00000ce4, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef400000e7c00000e74]
private def c_4_0 : List Nat := [0xb3d9b0800c186c36000e0796b83002692840c1002835fb0585b762b259acf219148c422a193d6ec00a0dd2eb626dc12ed6b994cecb34b34d6d136b4da9b600a0c870200905051d41, 0x1d00282b8608ff0e00a09207cbdc3001027ec2800fe7e819f8014191610014190c8abf60b0c8eed820de10405d4cdd80141afd82c2db519447ef44ce130800afd8ac120b0d8c5364, 0x76a3436b3558691a00562b8348d00188d87266bc9da442ba419ca207a2c008a45a363e8a00506ed219148e4926946199c67c3e2312b92562801415cafc8189000f47588000e876ca, 0x44a29eb091728d668d14cc5949c158cc1ef8829e59a00455b2de8d6694609703b255c05e46802408e66802d8a0779451a0044bd4dc8132a2dd68d36b39e6454804166ab0d22c00eb, 0x330afa6796cda5916a5130261e83d7ca12316c000c7d33cda594a0e97c73232b9200f2d800b2582db68b200449b9bebe450b9ea8b3f334200cb65bd3831b80300029062701800, 0x610b478ce4893c880087212109022358b2462ab4d7c7e900c4911222002629c3f00019084516deb02522d0de594d0bcfc6c87359164f483601e5b00439ac0a222b11600563ac347e, 0x22a4142254b8005e3a4824d32461d000b60c84229ea1137c08364445bac34971cb35842f1d241264622000dace7d114c8a166801c4ab0522c005b0642114f5089bcd87287028882f, 0x422d4b46c1d4240b173b2c04c624822c8c0b00309726f27b5cd800168a0fc5a0016c360c84229eb023784488a2598e92e9f229695a466b1b1d6c01c9100090509904abe4f801309f, 0x338dbc0c8d8455c71383b80c001c95d220c00032108a05c40dae35eb78e63a07ab8361159bd70a0b000b4b47eb65bc61701d00019084516c3644c2be946b3441b41e8d2cc39f20b, 0x128b9ec5b0026d5e222b800e27077110000c078e5e60c0001c2edd1c80167857dad1102d5e210130f0600017084501a20fa79e15ea115a01c2edd03002108a05a201e2d872897884, 0x71b7888e42dd0a8662a205c94b3686140c00a1255cc3031002823f3428d276cb6976dcef2d96c0151aa556af59ad16d46624dad456108f16c015cae8363d5e17328c4002bd7044ca, 0xa082c0c0c1f188d88bc2acc210867860a2e60300282b408bd5a019293991600a083e0e500bb98d800a09207d5fa250cc400672881e0c0002c0c985e83c72f303002820b03224200c, 0x4acca67349acd934bf41c20a2cf42a4c381e5a87000cd048460cc41ba14008342c5d060098a71602566802820b0325d2ce35eb78882d7233a2050449a1f6ef821d94200a12a52e00, 0x90d844122918ec015f474ca66ba9a4d66c1e81a044ac4651ec7708450cdeafc780701c4052078015f472ea65339a4d66ccd3f88994c31e894f108450ddeafd788702240520780131, 0x43a16686b0005d08870dd08dd61800760b0325d2cce440b5022e844386e846ea8401415f2e07e810050416064ba59423e670b4cec8b60b87ab564ae4b24a1d8ec015fb033c3d20, 0x7782f0b74549b11635005047c697202c0141058192c971da84915fb10d5e6508258ed73299d9669669ada26d69b5018014124189102d4c30d7c44610bdac8427829ba911c0d63635, 0x1a802820b0350a8744248d4daa93622f0ab3678406a00a12557ade140c3017f1a8028206673cca1746da08911144be8eaef05a546a6f152fc1600a0b380cf32836d044888a25f475, 0x4b0b47a83648be12444b8d4014133db2cf66b1412c93299cd0a53569cd84cb0220028249412e1923d1e8017ade1d0ec0141058186a3e5eb78745007b6c9282721c15a100db3d6985, 0x600282d2809447600a08314435058185e4941005a4b83ae1710b069aff12254ba408e2f00505115fa220e8789179b70f88178012c2f178005f09878e108dd1780016061a830766d, 0xa08d41848afd1286db0320ec40b440b45e0f1d311080887acc23855a0bc014114592cf661d002822d2d1facf64b30bc014105818182f168e8b47eb65b6df6eb85c6e43b3ad82e761, 0x58028206058d418622457e88dba19405e98078eb0a3b8122864ec611c00c00a0d7e8943994ce69359b2c16acd3db062e3f0224c7600a08306a486d9400c8380a28a30967a247400, 0xa0e2a8576a1d168d21910197a98611217259692e0415192d4a4e2994ca8160c21bba9a4717b30622584240f6737605e0c0b00541414ca4d285e0095ad818002cae284a85790c44b6, 0xa6dda8745a3018241a2411590cc101905edf188480141512e43a4a4fafc8e1a005070b8aa102ddc72552a29b76a1d168c49411d5935117922a4ce512e5702909148631a810682400, 0x4b8148ac6480d5e851198de3e35000a4571e1a802820bc550aecee541c954120d121923541048014164324949402b19b8330a84dbeeb398d400b9691643400a0e2a840b771c954a8, 0x412519035c2882a352a98a6108a18c0aad57ac56c7422630153cb50485e0c0b002beb83a00504377624209918aa101966350e82555063905d79151b8d401410da8eec484132284b5, 0x5a0aa52f5950c8692b17b963f13a785e9cb51d80282491a802824811001a6b80d06801412c0680141a28480141bb04816b90d16494b85f90da2b61102c014105e2a857603121924a, 0x492e0b2355cb41902a3a006a551008007785bb08b0cbd6450904753c326a2c6a90a9ea321a47e268c73bf8cc3d006170384bb6281742a184a8c1a113206a753c24ea3256306ea527, 0x91dda8612a3006a3521461454f5680c8b37517a4db1771dde47b7b221817c7822ad41010830e18a34bf5f490002cb62f80d2a3548a00545348800a0de87a00a0de07600c2dd8763d, 0x2512800be4c8d436d84a2189ef5290028252278009150a8d4aed81c248e4b2794caa8612a30045185ba8beee441d982f2be4c8f46a820ddedb0bf4a21886f5959151e49005430384, 0xc25daa15191d4a8628095189022839245e44302f9047888c34546b5f8040141281240001a8546a428c0e124785bb1209252303b8e6bf4d129041b6824d0c51841200141289440141, 0x180a20ef3121e97852002f990225c030845000616ec7528320e8220d06800300fbce0406142289f1e843410e50005d802755f174c142a19102546a3d22964800802834a240000381, 0x5d2ff80c0e12a3231d54eb756ac55ca400c2dd83550a8d48a4354124c36a427c2454862c2e192220d002ec301441db0222c0003550a8d4aed81c248e4b2794ca803035f191dc50, 0x86928f2a422800377467365aa4a702288a545ac663e8c0bb9dfeae331140143a30482400c0e12ed23920fe4d282d0003468678fc01411f86801760086ae8523ad1d7c5da1d182401, 0xba5d6ff77c00eef23dbd8fc254717c94a444939c6532a280a08a59214ae588f96cba5e6c88089b2d515039342a00218d4d99808a1a6c005d07e12a38bc887151b3c3686351144511, 0x8e93c8400642e04446000a97c01c0e12ec5928bd10cd02132044925c8c8430992c9e532a283b8e66e233304c7c484183a17552c602ed331140176180a20ed91110800be00e070976, 0x22800644f4a0c8008644a1e3c42000057c5aa10a85400152f803760910adb6ea4122964422945e86a8f0183e74640a800be00dd99e463507e3c06228005401bb1159e86230c05042, 0x2e1680141201000141c11400181c248c8c46005d854011aa8c04120db3d0551a921a128a195d4a42fbb9107645bc8f6f646242d410100b4188c00be04c900073bfcbe46002a9625f, 0x6790a1232015ff0175bb8eef23dbda2a8e121f94042a420168ccac590116a08830e02ebc761c80800025f068545db2cbe04002283ab5025f090342a3a9febb6597ccc00521015cb4, 0x1aa0946cf0d80885091911a8e12020183eb8c30040176150046aa30106d04cf214246446a3848a02152100b57fc00fd140406ad411060e8e02eac5e3b0e40400006ec2a1aa8c3682, 0x7d08b0b107da08f0bf869ac0800025c00574b78080001c40081620148a1f402000071002058106004000806301020000388bb07ce8bd649709482a10497347248c62a02005d8022a, 0x39e005f1080114f55f9adaa538cc7d1914801f4400001543038491dd8242f221480351a90a71035411e1b0bf114461a6b0f8000550c0e124776090bc885200d46a429c402c50ce, 0x1dde47b7bc0e124652090bc88451088090b5088242d06100000802a8546a576baddc77791edef038491948242f221140229c46143f108408914d87a9652820109216a110485a0c1f, 0x1ba402216663f9001f00008a550a8d48502000e23038491dd8242f221857e791487d9e35883d0091f7e8ccf42462880000101542a3521487d9e59bb0d620226ce2128f445012eb77, 0x2607080291b99fa63108003e02a86070923bb0485e44a8d4a4b2794ca803885c83094435f88000040154303849194aec12179108a01a8d4853881407d9ef42c8d52910113644055, 0x410861004020000388bb07c40226492928bd01543038491948242f221146e04580242cbc739c808000fdd840225e8100550c0e124652090bc88454018dfc970b010001fbb08044bd, 0x1254080000cc40400c0ddb0801c400aa15191c96a52714ca6540418bd211851aa08b0bf6482c44925c8309e437abb8de476609500905887402000080aa151a90a711760f88044c9, 0x1080018049b614ba756fa29c0400f9d0b8e310001a7022487c0004288686adf0900018040903001419a848000c020481800a0cd024000080819330600002029903000834102c0001, 0x10000040102620aecd280380a0908c303e00060126c121002c4a4a52340364251c20ba8a0f9d0b8e30900019363b09400041033c85094513da05e10c05a4491000018049b1d0b8e4, 0x7a10a12383f310103000010922a768bc01411f0a800040584840935f06d4985678fc50290001002020d9404b51aa556af59ad0e8469b650344d1e58040500002620a01b51e143ed0, 0x13c32a7190000801248a9d8de3806844bf7062070933f3103607570c4000418124622a6f0c00004008c044624c3b0e0bf700e0fcc4038c4000400e2710b84096434354c86d4985, 0x21800080200c25c04238100d2f4c2b4d485c0d845331e2b8387c0002005d8700d2fdc188278e126ca0d8d148e9c288d9ef0350f40001188c118363f05d443284c50847d7a4030a3b, 0x180ec7a431e02a12e01f108d2405abd2398516a923c0e0500002040127470505fb1c36193821014b56fa9806358b8280001010ec7a31181f87c4f0c8c9481d03e153ac48089ce8b1, 0x18000801180c414033f065c1161f1c0801756a9c360300004080218028067e1893c3232520742f854e8f602272e2c4320000810043c1b2762c382831c32b50a80e2603000100431, 0xc80018049b299a6173a171bc270001002020194514f52133ce05d178283e930c27160190c8006c24810640004010041681c415c3cb92502800040182e10df2116cd01b14291ea4f, 0x70108806967e15481b498dcfc118f038af361392445160180008010100ca219c2895461b0c14138b013060000106010160328a29ea42678657d881b87ca07e9b06c9427248a844de, 0x12bc63c64163a1361412800024216a21950e7b8b0ef0a12802be8e5d4ca67349acd9158349b350a097ac5cfe055787001410e0640004c2a8d9e3f14060000c008080803451443109, 0x6c0499e0a0fa4c4b389d4f27c2716070ceae7680cc81d6e8189d186a05098b5578e4c0e10a0000224401f9641d0e80002024dd004e000200404512133c255101d52ab57acd687460, 0x2782800040082ca229250297d882806c38a305000020401228a229200bc940b0900c30f52133db0190f87014931299d5c14583c41e0a00030080101228a2187a8a4944021064162f, 0x80220c19000082403583c420180001002020504aa2700d2fdc18827a4c36a4c2b3c7f54aad5eb35a1d08d36ca0689a3cb0080340004051009ee00a000080b05421be420d06052f5, 0x20082551aa566ab570f000040106b7c32350a04948d00d90932f42b87838000a06422190000802040504948d00da4d47882bb357e0e089a63c11000100203c2a8d9e1b280604c7e, 0xf8b9942baf3c2bb5a0f09454676c85400010e615e80d4c8b8fc420a3b15a4907b644a0006008080ac42fc39857a035be191a84a713a01bc6306515ba04e611d5683d3c9f07c0001, 0x4dad55e2b3087a0d1e26b50961f56b840e030001054676c87c0002008101a990e615e8154d8ad6a426f8646a14128a9b26707c294a4b0f000020406a671050050730af4214242815, 0xd0d57c0d000100e4025380140001b6c0e0005050068a28c242242c2b3c0600020041adf0c8d439857a00c361828098fcc40400c0001010730af421035be190a02824034ce217e15, 0x3e050000300810378551a36760c0d265151f7e0dcfc093498612dc3c848001b4ce217e095e048e4ab75858120056bb42e12000300f379c830000449a643411000100e50c42930acf, 0x68620669b650380abb0a0f13ac05b84c83006597c04000201f0cb90a00008010186d1585518691a999de20181219b286efd0a2fcf9066e8184863610480003024ec18fd3499612dd, 0x2e80800040181d140a06849a069778146a756781400030201da069779c00ad315089c6050001c08742e38c0a000200c36114502824d0198084e6977cfc193d010000401453801412, 0x1c08b8c30280004038a844e4048000e010180a100b5fb81e875028d194387e990f6dd028000e03013d210757e180f0dc02800060102228140d0d844051f1b9f80ae0048699e20, 0x1006077a4230a757781480696801400070181002027a420eaef1a82d7f880886c0a096c19dd8ae069f8100f0bc180a000380c05081a82c12d85fe2014e07a1d4702d7ec18f60d, 0x6802c1cbfc404436350542470563f04010cc5e074c6ae040000e050202e1235203430a5e5186ca00d070000601068e1943411bf01a00018063efd1a099940d000088405000080a02, 0x30000a0301010020b070257f09453bcd00867288ceec030e02e7e030000e03058381235043480cfd831ec0c00038140601058397f09068d7100a0447dfa34123281000038140202, 0x9f89c108a6f96c3650008d23e01000180204c42f8ba1a38044368a1c1f80ed2808a82eae008000e04032f8e0110d9d0b9155705c0e000281deb093b0200007058d41c0903084ead2, 0x18040412008000204280040001c40040001032f8020001815ea03000091403000040cdf010000204011a002000080dde0100018040401832773d]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 480904 1286000 autsM_0 autsA_1 autsB_4 specs_4 [] 9 9 511 63 323 47 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1286000 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_1 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 259744) = true := by decide
private def ptags_5 : List Nat := [0x5e471000564710005e27101000f38b, 0x568710005e6710005a671000526710, 0x526810005e481000564810005aa710, 0x5aa81000568810005e6810005a6810, 0x5a691000526910005e491000564910, 0x5a9310005aa91000568910005e6910, 0x564618005e2618005a2618005ab410, 0x5e6618005a661800526618005e4618, 0x5e2818005a2818005aa61800568618, 0x5a681800526818005e481800564818, 0x5a2918005aa818005a8818005e6818, 0x526918005e491800564918005e2918, 0x5aa91800568918005e6918005a6918, 0x5e2520005a2520005ab418005a9318, 0x5a652000526520005e452000564520, 0x5a2720005aa52000568520005e6520, 0x526720005e472000564720005e2720, 0x564920005e2920005a292000568720, 0x568920005e692000526920005e4920, 0x5a2628005ab420005a9320005aa920, 0x526628005e462800564628005e2628, 0x5aa62800568628005e6628005a6628, 0x5e482800564828005e2828005a2828, 0x5a882800568828005e6828005a6828, 0x5a2730005ab428005a9328005aa828, 0x5a673000526730005e4730005e2730, 0x5a9330005aa73000568730005e6730, 0x5a9340005ab438005a9338005ab430, 0x8906201005ab448005a9348005ab440, 0xa9062010a1062010990620109106201, 0x9946201089462010b9062010b106201, 0xb9462010b1462010a9462010a146201, 0xac462010a44620109c4620109446201, 0xa9882010a188201099882010bd86201, 0xbd482010bd082010b9882010b188201, 0xa44a20109c4a2010944a2010bd88201, 0xbd4a2010bd0a2010b48a2010ac4a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd0c2010accc2010b48c2010ac4c201, 0xb4883010ace22010a4a220109ca2201, 0xbd883010bd483010bd083010acc8301, 0xa9ca3010a1ca301099ca301091ca301, 0xbd0a3010acca3010b9ca3010b1ca301, 0x9c4e3010944e3010bd8a3010bd4a301, 0xb48e30109c8e3010ac4e3010a44e301, 0x9ca23010bd8e3010bd4e3010bd0e301, 0xaa0c40109a0c4010ace23010a4a2301, 0xbd0c4010b48c4010ba0c4010b20c401, 0xbd104010b4904010bd8c4010bd4c401, 0xa24e50108a4e5010bd904010bd50401, 0xbd8e5010ba4e5010b24e5010aa4e501, 0xb4925010ac525010a45250109c52501, 0xbd925010bd525010bd125010acd2501, 0x8a506010ace25010a4a250109ca2501, 0xb2506010aa506010a25060109a50601, 0xac506010a45060109c506010ba50601, 0xa45260109c526010bd906010b490601, 0xbd126010acd26010b4926010ac52601, 0xa4a260109ca26010bd926010bd52601, 0x9a507010925070108a507010ace2601, 0xba507010b2507010aa507010a250701, 0x9c907010ac507010a45070109c50701, 0xbd507010bd107010acd07010b490701, 0xa49270109c927010a4527010bd90701, 0xbd527010bd127010acd27010b492701, 0x9c528010ace270109ca27010bd92701, 0xbd528010b4928010ac528010a452801, 0xace28010a4a280109ca28010bd92801, 0x40ace29010a4a290109ca2901, 0x4400000034000000240000000c, 0x94000000840000006c0000005c, 0x114000000c4000000b40000009c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x334000001d4000001cc000001c4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x6bc0000069c0000068400000674, 0x71c000006fc000006e4000006d4, 0x8a4000008940000077400000724, 0x8c4000008bc000008b4000008ac, 0x904000008f4000008ec000008dc, 0x92c0000091c000009140000090c, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xbc400000bb400000a5400000a44, 0xc0400000bec00000bd400000bcc, 0xce400000cd400000c2c00000c1c, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xf1c00000f0c00000f0400000efc, 0xf6400000f4c00000f3400000f2c, 0xfa400000f9c00000f84]
private def c_5_0 : List Nat := [0x98d553a9a0399a0d06000093a9e4d0613400af012aa008a4562d17280695d3100452413000008e920004826146aadae635f01194828a0100196aa16d7c015fa34c660512d0e17d31, 0x4e810240b77bbc000707055e155004508c2c524c40114835548edd124c5d446162f55c59830020d145f09262c21b9195cdc11d5400028a4562d17af99437564055eb159ad56eb95d, 0x62c740002403be293299905a8dc11a9080b44ea780e0e7804da46231b5d68005235100045a406391dab479a63f3098d46db6b0723eb4000445c483c55800be61119d4efaa8000555, 0xab00080ca79954ba3c5dc7c00c65208e3c000157e2906994cc8331404562d5532c62331a8db716823522b8811d56b5cba621e2b17669784782a9d0204a02b40034da4338f0007e61, 0xc000055f8a41a653320a0262b4ab3bda91f5206846f3ab955da6b2c08950800000900d74798c0eac530d6ae00014ca66408fbcdae3f30961791f0000a293299c78811f653cdaf1d, 0x1452bf06994cc8280120b57c650c919a90d8eb5d22d331241a4164000004c6119e430904c065ae8f3195da8a94c8500c090bc0832000106130622a3512e1406b64320001060329f, 0x8ac5e76a5dd6d936888d6072984db4fa54358be5f003add86c7600004808a4562c2416b75e81b8bcca66415a318f2238300004f4994cc82dd231021aca8eb5cac3c2eaed6800, 0x4d14d8000011e830a48f22434232d3ccbe4a602741c156cbc0d05f00048170b600023a683607dd0c053179e013251d89400013b52e6d073a1b2138e801d8536a958beed111ad6c5f, 0x9947a664079adc46b40000a653332902aaca8fc7800512d2fa3a00014c4f4808a4562d17994cc80ca79c7c46b7aab00090185849680b8ead0000e03be23a000123d2e5685800048e, 0x118b1b864aaa61da6c8300004808a0620cb41c11e653320cc512790d08c58f3aabb532683607eac56532d000e90b3a2ac00111ad6d5500118810598800041883202287a9897d691d, 0x5e9e669354f0f66f399d4f074bf5014dd5577485d360d03051e03d00008a41c48ad8135700009209876a5cae0d6baec7a3d00008c898369b1db560000a2847400e2653320bd048b4, 0x9a4d662b44827a0c79ab2f47a5648a7d10570681930f09b85272ea9d4f074535f8f40002482453e88030f90e772a0794c8800026081708ba9cc5629b54ac000111c7132999066356, 0xab10112c2522f4370b4c0340c8848a64ae9b0002420fa4400004b48a4562c2316371e61aab45e67322b00004808a0e08f3299905e8241ec156e2c1e800051423a00713299905e824, 0x6e119f4002c8dd8cd5002f5b8465a00004743dc864523921b64a50ab2a5000001260ac6d001b4d8ed2b00229158b201683d2b26e2f1d1e80004904daa4c4636ba6c00028a4ca6690, 0xa3c216000120d310685b51f4820681910fa000083c324bb641afa000093c3d419ece85a8eaf930d53faa4acfa83024210b79045ccd029b5400090805de50b00009089910c1800c6, 0x10f4f6746a860f27f1bb5400021e9ece8805a165aa7f548e08f0b6a35400026aa787a743dc864523921655c7f54bea4b26ab10250c2959965acb978bc3ae685b54000285a7c1a06, 0x3a16568502b4ade65576a5c44585d21150311a821b2a706189b4d13995400023d940ac1f2aae904a61a0d844056da654e0f31b69a2722a80256ed3407caaa695800446b2c2a25600, 0x113a6b0003607dd0ba39889d26c003b25a1f5d2e068226d89586f93310d14be74bbeae0001060e8ed4b8897484188d5b2d120ac56408968018c8d0734400fd66168b000013547a7b, 0x91c9158560c4b4d01f582e904411a089a2db4cbc01e136d4b400680fac1600092991580001060e87b90c8a47242c55e4a4132b191b1d779b2b0ba188d5b22956a8d58a21f1b00034, 0x3dc86452392118d8ac764b52aba0f8c46aed4bb6573556887452476e9b00002969d0f7219148e48ac2b06068226dbb5320f3407db48239409e06f68bec700e4aa5400023a1ee4322, 0x3dc864523923cd58c646c09deed8208a0400011d0f7219148e48ac762e9081f1abb5726baaaa0a492680445f0482000048d3407d04d10abc2040086b50b495000087a745a15430d5, 0xb3c1b47034000047476a5c446b5d2c850406ca342a6b002546cb1371be0e6f002e9643537ac52a000115430d51e9d0f7219148e48b4363cd589523c0880b076888d6b2360000474, 0x2d0e17cf44694ccc92682952aba4207c50114bc300e0a7c154002b174312a00010f4e87b90c8a47240c354de4044ab0d847341ac00020c1d0ac6b3407d60ba41100562246b6d3215, 0x1a9ac0002b39680002b015400021eb54aa831a8d9743d00009aa3d3a060d85523224b4ba1a0ac44db2a8003e2818b64b400011b0aa186a8f4e87b90c8a4724651bc8089563b0d6d4, 0x9a2c4000299daa64b0000093c773ea554b101f138003e5093876893e0347c00278f912ab068ecec3e001c4150f52800fc781f25400024f0a06b10871dcfa0a3f1e07c6c0000906ba, 0x5b19472006a3a8a6da00009b89f3f034c68965100fc00010f61f60b0c40147e3196d953c9d2c5eaf63735400951f296203e00028b67e5900005141ed82c362b1d9a73659bd926b32, 0x6e1b09c2a5859acb641ca405400012787b0fb05862967b45a560b19d4f164dc1f21daa7e1caad505d6510012891c80005141ed82c367b45a560632bb2978401ca257e096d11c5ac2, 0x188c6d71c800043db3d8054363b9f50714b0d8ad02c0d58ed2dc580aecd10b28a2c8393e35c1a6344b28802a00370ba3b651d8800d448e400021ed9ec06b8a586c5681606ac769, 0x2a9c6c3c238b54605003aa62651e0000514150607b60b0869122cb3da2d2b0203286e396b37122d72e8f2210e388ad4aa80429d90350b2849e3b7534d803b004508e2d622b4b83b, 0x5d2e038997003c7e000125dbc0c1f80004053d9d08c37651bc803e0000a443b0000a422c00008f6280000854181ed9ec114b0da0581ab4b7112b0203286e391d9847f1014174f8a6, 0x652b28eec2b525bf4ba6d3ea04f6a0e11a5d63128a692a982ea90e5c2e44e27001c0e3102e80004053a1ee432291c9054181f22594ac23c08d04f00194a2cc2700004ec2b37c7e1f, 0x778a5f2b60198c00310f88868e731000049d29800049f2780004ba5c20844340636e1c2525000042a0c0f912053d8f44e5095959e6df2e89c0002150607c89029d0f7219148e483d, 0x2794d0c0f3118dba29343c96c730881082ff80288880400104088d02000300801ad5f24105a34d000150607c89138f40a4a3107c62d90614c9e5d900a0583b91c907eac23a358c0b, 0x140b07723920f9123f282b24a4e0243c4e8d5f02ca635490384c5c88094b6ad0200004811a80070416609c0005140f454181f2247e50900b07723922b24a4e13974941f188d5b20c, 0x87028aaa405af85428160ec4d2312c9170206f364a3251932cca0b00009082600438aa0b132285428160ed712310491bcd99294464656582c01610d8a800024f014003d150600b20, 0xf00004973100004982180004821f80004831f0007b0e88010f21802968aa0b238fac368b4ac162419d57de93c2e02c00790c0141428130e04acb5010486af1f00008790c0147b10, 0x5810f218028f4b4552387ac362b458ed2b031ac483659d57de9649e178b83a3430c1a1e000091e680000acc63004c08e0b021e43028160ec7c801c48d68cb92034823f9290cc41e, 0x4bdc3c0098010f21805879482a140b0768091ad18524380349e3f080a440c56218a4a657dbf08a0b004c0081e521e4303d2d156c368155a584b0ab2a4a039238a800024811c0130, 0x15b03c000202c1600015d01600980f4aa5a0202c8c1eb0d8ad163b4ac0c640b2aa6c8398f91c781816add0b1e208100130058107a28160ec6f233faa64818200f901255a10e0c10, 0xa9a450000a8e3d0002c3d30025b481759b0a86ea9651384e230d389151d2c091de2d69c4ce4e86915dd23c0013468a316802602a16cd05400014d45a00014c85400020783c00, 0x2c104b439660e874003ac70b4000587a60041e5b4817511bce2b168b918e6e42b1346878890453455028b448be62bf4cc0f7cbc4b60854160000247154000489b959e7267390ae46, 0xa754474a91cb588ece2a968a45b72858740001264b6000233cb0162d00004912c000ab522a80004962a800161e024c2db758ac5879178c466351b2008de646399346912671e02255, 0x948a40130020e8502c1dc8e4837929009c27932a5948a5f4a2540e169cc9a34849acf0ba078a6200f00012151318ae9703f1283a1c0e0002c3d30024562d75b6900783d8bd229845, 0x392e970e411070aec8353c856257085c0130020e85037160ee47241490194a93993468e42b05cf017004c0083a140dc80ca39c489aa9138b42e111aa69241d293042e00023625527, 0x3c0c0e009801074281b8b077239203c5240652a44e17169cc9a3489390d6785d2a0ac1118820a6354d3c4181d17bc11503038200130020e8502c1dc8e48371490152ca0bc4dca31, 0x1485c802754b28111372b2462725d2e224e41b070d4eb539514c07451e8d22f8181c0004980e85037160ee4724078a480ca54822263139391cab85d071d6360bb24d4a72a2987e15, 0x4194866d5e9c0c0ca03220b6952b884b03e8bc562c0800012600b03bc5908d0a448f503178c971158b5d436248bb18722338b2940c57e01884b30400260041d0a0583b1bc8e480f, 0x3cc11a0c140b077239203e4a650b80008070c0f850d8219b60cbd0696510ca07802600b03a34307a8ac5aea1b1245c86c6238e41aca4416cb05706000080798234281845bf990f1, 0x4c22b160d90e2e62239a0a80c0001c091246861167a0a0202e1c060a01e51658bc64b8040000814891b888f3828345e325dae0ce1b72070000746861161737110d2f35d8342e00, 0x1e6004468600a7a8902226114612019158b06c87177191d9a54040000e05088f84c3617280180003cc11a183d0201828160ec7e0f918824862929941000140fc40323132ca20f, 0x883c8b2096503c000798020188d0c22cf48c2603c502c1d8fa4630922e05e1428c9596650b8007c43830500130024562c1b21c5dca476795c1e00038111a1845816271108931180c, 0xc88d360c0001c080b0f4c0f48d0c014100c07dcc2e1cbadb6dd71b7dc01000390f860b85d0746ce6400700002b905c000704030e48d0c014f4170883c503e180fd7436402f41a10, 0x58100e088ac5aea0c0c1e512230d1598d17720901ef32fcad54d47783000463983c000b03dd418a411af4da1a060003d30058100e0802dd6db6eb7dc2e217b984a2b160d8922ec6, 0xc814502c1dc8e48519299596aa09446241c090026007140b0772392061121328c94ca642833032000381030893c959c81909c4e22e30b07c4cb81704c0007449e47e620f8640130, 0x92a81e0003a24f2c679bbe56d4090001607042f9846d04dd4342452030001d4002400040382018280c81424d83685112bd2c8403aa454825e41188c483808000f8d6360e8026004, 0x9830914be06060f20f140b076132848e4925564999528094aa240e848d0ba4a130c4230829b441800021cce51309002600b0201c18183c8217c8a614562d750d09047172b3901e5f, 0x9f16a7f4007d0a8744099482945060028d7947050000702060f28906068ace42db942c130000a820f0000a7a0e0001e60080c224502c1d84ca12392495582706000100c040000e04, 0x60140a00020398eee2c850000903a2426000602c1c1dba88c1e000481d7a0e000103c0c368266d6d0d0aaac505482400070f02e60040c1e5120c8ac5aeb6dbb06af117761581ce4, 0x402c080e029761f755485082128280e151330829284f0a80c000c090f806261980c013004038260402aa428415b84421118080c2c0300020260e82bf096323b0362059120a02c00, 0x9600a5d7f978bc0400015f804000203815120816422110003809092e8440013074c0100707828700385b515c4917a8020000231c540a004c0100e022a4282a1c164ba038480c0130, 0x4038260c9b00e160a1c044040b083515d116839896323b0340c155da9926014e06c38010003828591502c000b044c008059b02870eebaddc822c1dde196aa91dea497b935f2517d, 0x201aa20200008060ba70080002009140400010100d4c010001603015200400030a01600024c010020183c180e0084e94382cd2152ae7d0180001023600600008f404009803c0809, 0x6039b40200040260e85838000c07aa4200006018720c0001818470600014059e028000a00812760a0002a600d9c82800060231c1a00050100338050000c0a0500004012a8080002, 0x34600a0005cc00b160280017308a81400020781d400400008080824808000402dcc0800048102e04000266003b8824000905836e009000266003b7824000b0f036dc09000081409, 0x80200c7002000080c1b1b00800020306c680200028040d19008000a01]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 946323 259744 autsM_0 autsA_0 autsB_5 specs_5 [] 9 9 511 63 309 44 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 259744 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_0 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 251824) = true := by decide
private def ptags_6 : List Nat := [0x526710005e47100056471000524710, 0x5aa710005e6710005a671000566710, 0x5e48100056481000524810005e2810, 0x5e6810005a68100056681000526810, 0x5e49100056491000524910005aa810, 0x5e6910005a69100056691000526910, 0x5ab3100056931000569210005aa910, 0x56461800524618005e2618005a2618, 0x5a66180056661800526618005e4618, 0x5a2818005aa61800568618005e6618, 0x56681800526818005e4818005e2818, 0x5e2918005a2918005e6818005a6818, 0x5a691800526918005e491800524918, 0x569218005aa91800568918005e6918, 0x5e2520005a2520005ab31800569318, 0x526520005e45200056452000524520, 0x568520005e6520005a652000566520, 0x5e472000524720005e2720005a2720, 0x568720005e6720005a672000526720, 0x5e492000524920005e2920005a2920, 0x5693200056922000568920005e6920, 0x524628005e2628005a2628005ab320, 0x56662800526628005e462800564628, 0x5a2828005aa628005e6628005a6628, 0x526828005e482800564828005e2828, 0x569228005e6828005a682800566828, 0x5e2730005a2730005ab32800569328, 0x56673000526730005e473000564730, 0x56923000568730005e6730005a6730, 0x56933800569238005ab33000569330, 0x5ab3400056934000569240005ab338, 0x8906201005ab3480056934800569248, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010a14620109946201, 0xa44620109c46201094462010b946201, 0x91882010b5062010b4862010ac46201, 0xb1882010a9882010a18820109988201, 0xbd482010b5082010b4882010b988201, 0xac4a2010a44a20109c4a2010944a201, 0xbd8a2010bd4a2010b50a2010b48a201, 0xac4c2010a44c20109c4c2010944c201, 0xbd8c2010bd4c2010bd0c2010b48c201, 0xb48830109c883010bda820109ca2201, 0x99ca3010bd883010bd483010bd08301, 0xb50a3010b9ca3010b1ca3010a9ca301, 0xa44e30109c4e3010bd8a3010bd4a301, 0xbd8e3010bd0e3010b48e3010ac4e301, 0x9a0c4010920c4010bda830109ca2301, 0xb48c4010ba0c4010b20c4010a20c401, 0xbda84010bd504010b4904010bd8c401, 0xba4e5010b24e5010aa4e50109a4e501, 0xbd8e5010bd4e5010bd0e5010b48e501, 0x9c925010ac525010a45250109c52501, 0xbd925010bd525010b5125010b492501, 0x925060108a506010bda850109ca2501, 0xb2506010aa506010a25060109a50601, 0x9c906010ac506010a4506010ba50601, 0xbd906010bd106010b5106010b490601, 0xac526010a45260109c5260109452601, 0xbd126010b5126010b49260109c92601, 0xbda860109ca26010bd926010bd52601, 0xb2507010aa5070109a5070109250701, 0xb49070109c907010a4507010ba50701, 0x9c9270109c527010bd507010bd10701, 0x9ca27010bd927010bd527010bd12701, 0xac5280109c52801094528010bda8701, 0x9ca29010bda880109ca280109c92801, 0x240000000c000000040bda8901, 0x64000000540000003c00000034, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1d4000001cc000001b4000001a4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x774000005fc000005ec000005e4, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xbc400000bb400000aec00000adc, 0xc1400000c0400000bec00000bd4, 0xcdc00000cd400000c2c00000c1c, 0xd0c00000cfc00000cec00000ce4, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe2400000e0c00000e0400000df4, 0xe6400000e5c00000e4c00000e3c, 0xf0400000efc00000ef400000eec, 0xf2c00000f1c00000f1400000f0c, 0xf5400000f4c00000f3c00000f34, 0xf7c00000f7400000f6400000f5c, 0xfa400000f9c00000f8c00000f84, 0xfdc00000fd400000fc400000fb4, 0xfec]
private def c_6_0 : List Nat := [0xbb5de37788e0ca3d208fccc016c949b1992c005b0af29004890923875764b5e9357ec161b158e4f6498ca6672a9a4b26b2d9b4de717e3a165d6d33ec3800ec5204efc00874850080, 0x912653200405b25929b69b1676f0f5ca2b73452a6ea21195daeedc485e6197abddf2fad50ba754a566a801aaee2b354010e99cd0016c964a6da6c59dbc3d71b94562d17b9c62eb19, 0x5989380b003f60a7a3cbf8f4004ccb65a00404890931b75c26572ba4b000809a35644844cc8ebb25af49abf60b0d8a4ea169ca400d3949f4fd0c69801a4eb2c4a400d376165a600, 0x9bc060a7d3cc08fa005996a440b9a3e4c6bf1fcbd07359b26820dd9bc060a7d3cc08160023804de929b800bc67724d800f66499e6a004013828839a000b5226e3b4c65e649e8f0fe, 0x5e114fa00401b244840f2ce4725934a2552b9696a5c0b7c93a684757af08a0b000bc3aee2380016b32d488c6dc5fcda683f97a690610721f56137238055a921102c01015d8ce6e00, 0x268e0900200784659b540080b5a49240049355240099b55aa00404a6448491d724b76934b0d81e942ce552b9696816a9480fcfa2f0eb814a2807872149c318f8c4c74900100af, 0xbc213a6231b5cc400400ec8acb3f85e109d3118daf3300202d56bb643e211289c51241d14309c0e81d9149a616856d12a903841ec183f85daef14ea94b32900201aaaf1d91564e4, 0x90802435b274200080315aad76cb6dbee4924ab0c12a90841e1f1014c4a291383802e68a850aa0e00405aad76cb6dbee4926aa55860954841c929b9dd615768386266c535959967f, 0x300a06450682b08a5000202d56bb6248c5071e119984e8459953218659c52e8300a110da6803c38067b0606a9f581a4c40054a28650c0c2a02e1c53bb91a208600100461e1acacd0, 0xabd56ad07002021f10740010062b55aed96db7dc878466ab309d08b3142cf168bdd631778cde236328e4823d1f28001003cb51199908275aed9216a98adb6fb924ae77414dddd178, 0x2825586090656a0e618441806090003012b3660520d7314c180106bb0c2eb0600200c56a491418695065aed96db7dcae6297207450c57e11610004053e2913893a2eb76acd4ab153, 0x202d49235915e8ac0fb8400805f026456a91c964d27944aa572d4900cfabc27120d6455fbd1581f240007e4866120001d140bdc06200201c2c3271400080b524ad76cb6dbee462, 0x92c9a4e84490745ef283801000991212d52392c9a4e62944aa572d14af890894198c8c3f5e2fdc306002017c09915aa47259349e512a95cb65c9206121eb2f0a2fdc2ba0f8c5e048, 0x4a83214104d19d086b0eac89066183f1980324001016a49026452392c9a4e50944aa572d2313998631fc297e674d0420ea835c0c9ac64103e06007a2a0e81c53aa0008004c8ad523, 0x70801000991121536a91c964d27944aa572d49255504627241983f54001016a49026452392c9a4e508340d2a0c850413448629149ae0659989000405a924099148e4b26939420d03, 0x790c030b37b01d5000401189ccc83801000991121536a4948e4b269394108108518852e13eabc0e4d7b3c83106002001322b548e4b2693ca2552b96a48a04e23330c63f5faf17ce1, 0x833300ef62f9f8ff0d2f801e2d72f97c00300c2cdec0783001000991211501db524a47259349ca103708a6060040026444854da9252392c9a4e50944aa572d422a0210631c1d8a4d, 0x2001322b548e4b2693ca2552b96a48a05f31aa0d6840eac890a90842852e157af17c4d03c35ec7e19bc5607621300be00405a9506b04c89081d59121529291c964d272841d2a10, 0x9822942a446880fc008ad1eb648b297c0009b41200080b50241200405ac1322244b2ed5c8726542d3048010009915aa47259321125272812152a83587606950817c60185e3d80e48, 0xb228000998599b768450817a7e0d2911a7411badd4a20aa48007e9824834a446880400098231461f490001330b336ed07e74bcefc7575a8c248a004c142a9451f8368c5187cfc00, 0x711801e8854000723a5f24800205ecc1088a4628c727411235441c55249ba10070adc70b300b5100e002006618869346882490001330b336ed08a102f5248c518e4e82246bb1d4a2, 0x73a2233098cc914a20da7148596c9a8d2da103741a678583c50881000100156b1345e17410800080454c1087e102f41c1a52234e8231d24944a86e8546b0d2685d040e000345d0b, 0x4f0ecba9410001008a984c41ce89944647241028d36742c291b25b510715459601012e4526909960e00190210b330a11059004c040590d06d522000039d1119827148592e364b200, 0x88c8e484022935f02847889600737c140a00984c6640e79a292882120a05eb07c1c48000404c01cf3519d5481c102a918225eac07007029bd7305229c528050020260a3073ccb69b, 0x8888dd08d10002600e5081434a479a710f1111ba1162000039e73051814405b4da1a22227422c0a0002cc1460e79a690b11113a1182000202600e79a8ceaa4454c438aa10015d132, 0x10039e7305081434a43a9d9e872024148a064a164008022914008092108008010039e7305081434a43a9d9e88d11af56038390120ab8228192840004c01ca10286948f3101713485, 0x6b99bc0f09251dc4d10001004d268001cf3982840a1a521d4ecf411978b89f1005430ef6b9fc800010039e7305081434a43a901d11191b6538422cb25601511b79020a1f2fc4600, 0x118000a72072cd981e12c557a8b19011b82a3d08000052b97a452368908160e004c01c050280142f30286948753b3d0465c2f10040f6391c19e05000801cf3982840a1a521d8ea8a, 0x778281ae51595e469c4d108d20b6908000053d8c8d8428d50a46402c96c562d5f07a2d17158000a8b42d0c3c2f332d8b60040460b2004046480000288d66fe0f0b91632001e0f305, 0x6b05ccde079f1285b11c15faf722840a4427d26246601e280a400400f078002f814d807213ea46602ba80b6002fbd040a9528100d05393741a0f73080005f02bd034206ebb424de, 0x2502800052f949520a7a1b0dc427ac8c2457778ac56000297c46327f15cce9a11800be5254869e8c17337892543e048b66e25bd530c70612400052f8c9fa5733a68b6002fbd03604, 0x63d404620002009c230001566d00f1156e200017c0af410028e40e024140c942290a46575987842255e82800052faa41cb30f095160e0017c40f46e949529124828f623370ad84fc, 0x8d48c06402ba24b21e158c8005f8bc5856002f81414f664bd01ac17303ccc94440b4406c21509feb791d10c428a30800080a28a000052fbd85ac9331f040579aa11f2fd7f0a0994f, 0x2fbd014c97b081521a19039222c0f2ccaf3521a70ca4163828005f02bd01420548c834f664a111a8b2b8b1242e663f892778004828de4f990d4da16001face32124005f029b08504, 0x91900ad542c880561da1942a34f308a56c2c00202a62000014be0e3610a35232015cac59158783ab6070000a0e2b95966d00f1ac571a2c9001c002f81509230f07484bc358380005, 0x7b035ce67083413e6a050000a5f161ad521a1d2c8ac9a4e1a874000297c3a8b1d23474002f828580e1925586415480c18f509051e0430001c20f6208010046190000a5f0710a3542, 0x4923486000506c2ade0690c1a000297c86f47785d284db3119082b2b8ecb2a02006234cc3610c00801d8ec016724118000e780612aa7289d9804300014140e161ac87051d06c08c9, 0x7a0283c46b302cae895980cd9419cd08873aa2120513ca34f67f3e05001013b24001014021800be059182c840b0017c0a0d1d3d0148415a2c86572c8d480cc8d1b014002faa5161a, 0x233da0a061080190cc598393e981414c88c46711842355588400dd7b1bc8c002a9519028000249a3b22b2c1a002f816cc4604a10571d2c902351b8e0240009b4824005f02835523a, 0x5980c96002f8163539a61009259250ae933aa41227f3c9f4f490004052894004052c920004814be57071b20eb3660781ac86108516251aa45ba543e0b98e210003984946603c4218, 0x8360ac5358800009050689650100c92a03063d42414869358a3a03841f62000014125f2146a4640aa120b220218ae835101d3d12291000012050595c431a241008659a08ac3c89, 0xc14d6454a31584231e3ca02126e120ff090799d340100409e26d24000be090290a354c91900c2492cd20942ba490c00092f814141a2594040b3660c0468415a54b20c0a101eb1a, 0x2803002f5090521b012687d8a3a08011f601000240a5f268f109234e0bc9082934a0992b968fcd0c6562fc3ebe5a0a4d50a4d03c3e00404a8980040494900002824be20050689650, 0x62b212c827894c4e8102000120a0d12ca02021804649501831ea120a4349ac51d01c20fb00800be0902880141a259400295538f0e9232449a504c95cb47e635f804000910028344b, 0x50112aa71e1d132901f818005f02824085000aa42012829ac8ac54a08c0cf27b05c08000497c02a92804014460a8621a7f78c08e6120017c125000aa436324a9042a18869342e7f, 0x15d30924aa4d20583b303081e0002824be062110e46502b818005f0481402a90d8280c0e2b9b1089c4c878b490528fc7c833ea05262f23899c0bb5683c8c4f0c4340c002f805521b, 0x59b03ca959870b4a502000be0505005521b0303c086c10acd081e00800120607c1c089502000be050490a354c919009259250ae93483103d6c1e149401e0004814be4291c688059, 0x2681c06f55d0c6690d03000125f282a438102081d1c180b3ee1af1650c4dadc03800125f2818de8585fb707ec526bca68a9528700c00008240a5f4dc8c912694132572d34271080e, 0x17e14105480c26f5038000a092f80408504dc8c912694132572d342710863030a614674d07020aa03000025f028240850919224d28264ae5a634d9a13884031ac3abc5f0c906af, 0x2f814128491a6c912694132572d3427008500341d2a0a59ad416d7039897caf1b1361a040017c12b305aa4060c9a3d41600048420c0b0002452306635c0e0a0017c0e0c549042c07, 0x642cdc86c629acacda658dd6aae22048005f048169d4d021249549a418852e40580012052f8101a500715cd8c24a41d661e03234221c63a2c502548828005f00a3072385e8180001, 0x8240a5f0941c168c020342ac54a1b198160b8851aef1b054005f0e2a5160c098d45d090b800be370ca342c000297c160435959a0cb3f8dc828d5480c18137a8540009028101b07, 0x17c0c10458b848ae488a020002f814020b03234080d0915c78616281cd65682b2cfe199aa78f0b1341a53ad40981c005f048141606468101b070905504190bb619856363142400, 0x7200c00b2658d05add7b1c020000297c160646810d7212b2c99610018711634123740600028041604909acacb20803590074f048190a30b4006f566850d0d701800029e4b2747a12, 0x5300400012f8281603550191a1c458b822a9460106a33869fc68df7b82004105d180550a0100014030235506070017c080d058191a0701b0928110e37deea9458201810304285a2e, 0x60104940020001014025700800025f9180400012100400020090c06000083c040002004020002834140303805840e90a5402002f804140b01aa80c8d0e22d182e013744425]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 480904 251824 autsM_0 autsA_1 autsB_6 specs_6 [] 9 9 511 63 240 41 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 251824 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_1 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[5,1,2,3,4,0,6],[5,1,2,4,3,0,6],[5,2,1,3,4,0,6],[5,2,1,4,3,0,6]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 1279920) = true := by decide
private def ptags_7 : List Nat := [0x56671000526710005e4710005e2710, 0x524810005e2810005ec710005e6710, 0x56681000526810005e481000564810, 0x56491000524910005ec810005e6810, 0x5e69100056691000526910005e4910, 0x5e2618005a26180056931000569210, 0x526618005e46180056461800524618, 0x5e2818005ec618005e661800566618, 0x566818005e48180056481800524818, 0x5a2918005ec81800568818005e6818, 0x5e49180056491800524918005e2918, 0x5ec918005e69180056691800526918, 0x5a25200056931800569218005ed118, 0x5e45200056452000524520005e2520, 0x5a2720005e65200056652000526520, 0x5e47200056472000524720005e2720, 0x5e4920005e2920005a292000566720, 0x5ed120005e69200056692000526920, 0x5e2628005a26280056932000569220, 0x526628005e46280056462800524628, 0x5a282800568628005e662800566628, 0x5ec828005e6828005e4828005e2828, 0x5a27300056932800569228005ed128, 0x5e47300056473000524730005e2730, 0x5ed130005ec730005e673000566730, 0x5ed140005ed1380056933000569230, 0x56934800569248005ed14800569240, 0xb906201099062010910620108906201, 0xa946201099462010914620108946201, 0x9c46201094462010b9462010b146201, 0xb4c62010b4862010ac462010a446201, 0xb1882010a188201091882010b506201, 0x944a2010bd482010bd082010b988201, 0xb48a2010ac4a2010a44a20109c4a201, 0xbd4a2010b54a2010b50a2010b4ca201, 0xac4c2010a44c20109c4c2010944c201, 0xbd0c2010b50c2010b4cc2010b48c201, 0xb48830109ca22010bd4c2010b54c201, 0x91ca3010bd483010bd083010b4c8301, 0xb9ca3010b1ca3010a9ca301099ca301, 0x9c4e3010944e3010bd4a3010bd0a301, 0xb4ce3010b48e3010ac4e3010a44e301, 0xb4e430109ca23010bd4e3010bd0e301, 0xba0c4010b20c40109a0c4010920c401, 0xb54c4010bd0c4010b4cc4010b48c401, 0xb5104010b4d04010b4904010bd4c401, 0xb4e44010bd504010b5504010bd10401, 0xba4e5010b24e50109a4e5010924e501, 0x94525010b54e5010b4ce5010b48e501, 0xbd125010b4d25010b49250109c52501, 0x8a506010b4e450109ca25010bd52501, 0xaa506010a25060109a5060109250601, 0x9c50601094506010ba506010b250601, 0x9c52601094526010ac506010a450601, 0xbd126010b4d26010b4926010ac52601, 0x8a507010b4e460109ca26010bd52601, 0xba507010b25070109a5070109250701, 0xb4d07010b49070109c5070109450701, 0xbd127010bd507010b5507010bd10701, 0x94528010b4e470109ca27010bd52701, 0xb4928010ac528010a45280109c52801, 0xb4e480109ca28010b5128010b4d2801, 0xc000000040b4e490109ca2901, 0x440000003c0000003400000024, 0x840000006c0000005c00000054, 0x13c000001240000011400000094, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x2540000024c00000234000001d4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x69c0000068400000674000005e4, 0x78400000774000006c4000006bc, 0x894000007bc000007ac00000794, 0x8bc000008ac000008a40000089c, 0x8f4000008ec000008dc000008c4, 0x994000009140000090c00000904, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xaf400000aec00000adc00000ad4, 0xbb400000b3400000b2c00000b14, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xd0c00000cfc00000ce400000cdc, 0xdf400000dec00000de400000dd4, 0xe2c00000e2400000e0c00000dfc, 0xef400000e6400000e5c00000e3c, 0xf3400000f1c00000f0c00000efc, 0xf9c00000f8400000f6400000f4c, 0xfbc00000fb400000fac00000fa4, 0xfec00000fdc00000fd400000fc4]
private def c_7_0 : List Nat := [0x48808c600303b9de67bd800da679e47236fbbc818c66202a4af400369c0ec35bc800da679e47236fb0c465fcfb001b5f8fd8c800c6677db7cc01b51bec00620f291f6007dc64da6d, 0x295f0011a38d4aa37a693900aef011811b7c001a2f57a004681af8740280a846015af4008d1c46218a954440e453b78c41e543ec00600da9d4e003699cc71c9e46df779035eaf6ee, 0x36921f0b72b0ed9499001b490434c8bdf22c2226130003690c90995611c58f94c800db1a8dc723b1e7d9c2f91f2edf484e471df800bf71961c600321755e807203afa008d5f10a8e, 0x21b1178471db16fe003690c704462310006d8d46e383dbfa80e2992c1a13ebfac0a2b380001b490992bb2870565b264006d2446a371c1e9c4629f4c301c8584c95d94382b2dafe00, 0x8556e1307a39aab4bfac420ba0036992fcc02ec2e393ca346eb90aadc260f47ad562109f5f8a05000368d0a8af840020f0883800997ebf002fd7fbf000db1a8dc707a48bfa8300e4, 0xadc213ebf1856c005d7f464c747bccae60cc999aa69369c4e6b57b0d98956db17d6c012b46ceeb40095d1c0aef011811b47004ad1c9731009df47001b4c66414176171c9e51a375c, 0x4accc5147a302a8c0018cbb5ca3caef6600da39b0c13be0120d909e04012b329391e8c0ae00017e6018af77b001489eca65966fc00ae378c45261570004f30306b800319768f79, 0x4bb2e764fbe001eed42b1499783001b4c4670347278708d87948fc0c3f5fd8200608c4df0d98146a3003bd48600f37b040031976b95b7f4668f7995e05be8d6b989848c483642181, 0x59304ef80482d02a4a41124006d69391beb1311247a407710000d27237cc4b140608512bbe234e01e4e94918905a0549282248025730a3b91817c2c95662cc99cd26d389ce0c1a57, 0x9cd6af6600da39a89c3be0120d606100006dad975fd1931d1ef32b4fafeb981212bc9227205ecc01b473518277c0241ac0c20000da632ed72b747bcbfa32a31ecad5e68205ecc01b, 0xf8028e403007cc4a76f07c00622018c3e1e541880179385fcc000319768f2b205fce27018bed4e296f924c4a8200003c2f6c12400632ed1e57307f5e6335b2016610cc99cd26d38, 0xfc6452fe50214a49f0007efca00d87958ab1898c012b0fb791c146c1a9f4112e93d401b149dcc40095a39bc84393fa324048058f28f0c974012b47378ca1a479e82c400018cba1f, 0x9587cc4e46029dbc8e27834bad4051a1f0620007cc4c0724acc65246829a69f34215f00d53801c8c02aa7c012b3118d1a116b9a9f4144f9e146153d2403a62004acf28f0e28c012b, 0x4ad201306341820095a39bc1505a40cacf0903db0fa352fc00ce5711ce01b17aad58315a000dade314ae31300fb91804f53cc5a9168b95cb2cb5400180e44f9a0e299101c14e00, 0x8fc86b1009848a6502924d60736824de0b3a374ee4a4f5400092630f0a462d7560b0ba00314adbca85a2fcba4f3b06cee29189255849004ad1cde5fa3cca9060831b0d035041f4bf, 0x9807d50e46029caf3169c5a2e562cb2d500036924c66295c60bb168bde43cab3c0b1ae6a7d304cc8f058499ea8001b4c41f8cbf8baa03810d88a82e800db1a8dc723b1e38bf1fb59, 0x3d0fc44eb24800db2b8c188926346aa0bb168bde43cab3c0b1aecd353e812664784810cf04802569009825a009001b5506295c62601f723014f31c1c5a2e5954000da493198a5718, 0x2410efa60001b4c0701e0e1625d001b412640fc18e307559e0990960282142c85c319ada8708c606a4c5a220f9b5052d76cb6dbadf70b89fae775bb1242c823c8f842e9248020c83, 0x2e980e03c210a1c6da089f8c4862d0d90eb94d011d6aa13098006d049903ea02646a371c2eabd00b1071890c5a1b21d729a023ad542638002341601a1dd2a91baed362631000da09, 0x5f070006d0487c4c1e50132351b8e190c6526517654719349e51293021478421438db41408af8fc62430d9347f0e070006d31824c81f24861404c2946a3726652153b2a8e49e5129, 0x85c31b70e35442251404800da0932071be1f8d46e4c71954724e188eca1411e9493e408491496461e001b412640f98c4c1e50130a51a8dc98e2ca42caa39272eca252600e5f4e014, 0x5b03c10f60400130301300012813b5e476c50f802bb5eafb80391085c3e1a1e001b4e30785424380004ac0360004b4830003687c12640e37c3c4c60280301b8341ceeab84c545f0a, 0xf8b130268a8c4e30755c261408638a0610b864381000049b5035d388d5b08c51a402a3000442291214000db5d38c1e130a0442c50080012e190887452242800574e2f966360a8a3, 0xb8dc2cf66181c6f22f559e098d727994348f3d0545e00aea41b21327800db5d0e1c6d049885aadf6bb75b2da4c004321c49001b6bb68af582d362b2d8c6000049b50248aebe488bc, 0x26ba1c040789849b80a2e3728a846e8d2050a000093687abb68408207ac0538d6d27104000126d40922bb5e0411d7844b3d985f5fb0b82c565b2020006d04d7502480411d7844, 0x4b835f01e425e8ac67600a000090f576d008145a46166b3845a42f051a1f00d4295d800233b9c10000407aba71143305e117c8511c7851855207a0e8a000096927c14680119dce2f, 0x10035f0e22b015402f001ba0a3000026ba084bda2d2280a3e6321e7f3fe0303820bd6044374145e0010034aae2500145e0004d7410970f348d00d1427cce05740a00009691a2ba08, 0x409207aa70fbe48ebc181daf2c40f801303118000126daeda2d22f0f2047aa72402088bc3711c3e2c0f800da09aeda2d3190425c3c280a3e45f1b424763d1f8040a0704181116068, 0x163e828475e0bc9849b8442e6f0baddaee300ca502c963d068320004d74101f3ba5cca194b1e42c190036af04b630c0015d0407cee974693cca1a479e82c2f00024da1eaeda2d22f, 0x4b848547917800121969574109714035e22c001b4335d0f9c43c3d1ab004c0004d74101f3b9c52e19582041a14713e5e205161554019001b4135d0407cee1c38a5c3c481e8d54026, 0x2c9591031000244d5d0407cee196925d020d143dc46f210a69b82f603b0acbd2f0f8fc3000026ba084b865a4264083450f71607cee2f791a5e613159e85e0004899022cae8203e77, 0x4d8b4d8dd603240a9d288e95c3000026ba080f9dc32d24b899020d143dc462c0f371e46910bcd34133d0b8606702ba13a0e18b207250570840009ae8212e1969099020d143dc3e71, 0xcb484c811403458f7118bc4212361e5ba324d8c0acbd0f3b47e5f3f02000090cb484c81180c41d5d0425c1a1e33815d01e000244d5d0407cee196925d020d143dc462c10848f232, 0x1307c006d04be1a4563908c78af5b972568d420d442dd4804c4c0004868ca9b59928420036c7278e68d9543e00041b412e45810c3c000c06c321800020da430c800135d0425c3e77, 0x1b46a30001b6942f0001caa8416000106a0a3d450000f1a01c267ba801423139ec4e0034038b0f705159102600025c414693003e6807161ee0a2b2203e0004b8828d20fbe1d00a, 0x7ab8c72354688478900988400096e8f0006d1e0e40008369086200579caa0841816696cb178c46a5c1cae93622110007441618e40008a342e901c1a8001350468856ad6251a57031, 0x51855207a0e8840008a4084001e0f8343e000f07c4ef8050a18056390b2a0842cd2d962f10add5c317ab8c723546888a2610d2783e001e2402622003e0ad504252c5e303908c4431, 0xa825c1424600a022f412000106a14002a01e2b9cd0a251852c5e21118a1cee318ad85824752e87e240026d543f16000725c578a001504bd451d5251855207a0e88c0097a30d4428e, 0x1b47a1e0001e7801008003c1f1209df00a4bd400e070007c3c243403aa0286028052253c0900008148a400572c22450000f87848074b82850c04f95d0a24000a022f4140003e1e, 0x642841e2a358cd149c1e26c4e4b270dd620f001b468270009cb6c84303c4800aba5cf06f399f2a5530bd583e921209ca23a1487c00095a8a400c9438404e0036d54480036822a81f, 0x36c7022003682288100001c029701078ce1b05385ce113403aa2f71407c4a2307a15122725a001e001203c1e0007b254410159ac668b4e0a9909a1392c9a365883c00096e0a8005b, 0x5000300107a5c1545728403e0a00046372f0d87e582411d30f02f1087c00118dcbc374f96538474d12000db2d11800231b9ec2e861ca14fa821fa007c006d044fc3e0036cb83600, 0x648f02468060383c0f499155c514e8b4f27d0b83c00095983c00180081c14024b8340ae20a08816661523c240c004ad1cde6a030cad54782c160095a41ac0c060000e0a02bb9de67, 0x71050cee81303d902a340301c6529a45921343a2c9610000600e01050092e050699dd068060981ce20a048d83c6483ca66543229224b07800300103828049706815c41433ba04c6c, 0x4b8141ae6343a00c118d92c2e75030015ed11883800180081c14024b8340ae20a078cee8340384c0c078a990101e0a426464aab8a09d610b896744216818000c0040e0a0125c1a05, 0x8d4f2a01e4f81c00020c818000202814006d2401400010100800094080800180380414024b8340ae20a03022e68d9a25e1b0701a588d1108cbe775306802000c004190b0e01c1402, 0xcf4150b25c060003008e230600783a78522ac06325280c0006014ace23060078390d8782c800c3bc54100800022260800022220c00004300295cc23331103f8ec99050000406, 0x18081814b0f0bc6a0c0001804710e0c216c00f03000010c01a560a3880ef290040104aa3670891c0a0001804083c9c460c00f1e148ab020c94c04000542c970400256083323c0603, 0x5800060402000040706036fe352e010000e0781c175201a4010045180c000e03d441e0005060d00e0001c140a000600406050301a99bf8d5806705000db49068000218030081979, 0x81c160601060060a4303196382b1355a0a0000416070c00806860515ca03b5703000094a02800030c028b0060000c0cc00180006020f00c000c0181c6a030002c1a0c0000c0e0c, 0x1006182b00c00040100c70020001002072700400040332c08000201c0251020000a040100c0e01032c9be3b2732c0800040041201000252c090002016074381c000a038201000, 0x10100d5a01]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 946323 1279920 autsM_0 autsA_0 autsB_7 specs_7 [] 9 9 511 63 264 47 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1279920 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_0 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 913312) = true := by decide
private def ptags_8 : List Nat := [0x5a471000564710005e2710005a2710, 0x5a87100056671000526710005e4710, 0x564810005e2810005a2810005e8710, 0x5a88100056681000526810005a4810, 0x5e2910005a2910005ea810005e8810, 0x56691000526910005a491000564910, 0x5eb210005ab210005e8910005a8910, 0x5e2618005a2618005eb41000569310, 0x56661800526618005a461800564618, 0x5ea618005aa618005e8618005a8618, 0x5a481800564818005e2818005a2818, 0x5e8818005a88180056681800526818, 0x564918005e2918005a2918005ea818, 0x5a89180056891800566918005a4918, 0x569318005eb218005ab218005aa918, 0x5e2520005a2520005eb418005ab418, 0x526520005e4520005a452000564520, 0x5aa520005e8520005a852000566520, 0x564720005e2720005a2720005ea520, 0x5a872000526720005e4720005a4720, 0x564920005e2920005a2920005aa720, 0x5a892000566920005e4920005a4920, 0x5ab220005ea920005aa920005e8920, 0x5eb420005ab42000569320005eb220, 0x52662800564628005e2628005a2628, 0x5aa628005e8628005a862800566628, 0x564828005e2828005a2828005ea628, 0x5e8828005a882800566828005a4828, 0x5eb228005ab228005ea828005aa828, 0x5a2730005eb428005ab42800569328, 0x526730005e4730005a473000564730, 0x5eb230005ab230005a873000566730, 0x5ab238005eb430005ab43000569330, 0x5eb438005ab43800569338005eb238, 0x5ab44000569340005eb240005ab240, 0x569348005eb248005ab248005eb440, 0x910620108906201005eb448005ab448, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010914620108946201, 0xa446201094462010b9462010b146201, 0x91882010bd862010a4862010ac46201, 0xb9882010b1882010a9882010a188201, 0x944a2010bd882010a4882010ac48201, 0xbd8a2010a48a2010ac4a2010a44a201, 0xa48c2010ac4c2010a44c2010944c201, 0xbda62010a4a220109ca22010bd8c201, 0xbd883010a48830109c883010ac48301, 0xa9ca3010a1ca301099ca301091ca301, 0xbd8a3010a48a3010b9ca3010b1ca301, 0xbd8e3010b4ce3010a48e30109c8e301, 0x920c4010bda63010a4a230109ca2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xa49040109c904010ac504010a48c401, 0x924e5010bda64010a4a24010bd90401, 0xba4e5010b24e5010aa4e5010a24e501, 0xac525010a4525010bd8e5010a48e501, 0xbd925010b4d25010a49250109c92501, 0x9a506010bda65010a4a250109ca2501, 0xba506010b2506010aa506010a250601, 0xa49260109c92601094526010a490601, 0x8a507010bda66010a4a26010bd92601, 0xb2507010aa507010a25070109250701, 0xbd907010a4907010ac507010ba50701, 0xa4a270109ca27010bd927010a492701, 0xa49280109c928010ac528010bda6701, 0x9ca29010bda68010a4a280109ca2801, 0xc000000040bda69010a4a2901, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0x114000000c4000000bc000000a4, 0x774000005540000033400000224, 0x9a4000009940000089c00000894, 0x9e4000009cc000009b4000009ac, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xcd400000bb400000aec00000adc, 0xdec00000de400000dd400000cdc, 0xe3c00000e2400000e0c00000df4, 0xe6400000e5c]
private def c_8_0 : List Nat := [0x954d66d379c4e674b65b8767a0085c321b3b684f0381b4c2e15620078761d1c83ab56429132752a469d80278208e2d96e1d9e001301e5b80a371c6118a78000147c0400090a9313b, 0x594fc01184fa7c01038f4be611d98cf866f97613a78200e26206008594c66d04c4f03833002291b069f002764e9ebe5b88a0910ce49a0186db4b80a83c310381802165629cae6533, 0x4f0ece2b65b87606008c26526030db0170b00e9c47ea067a5cc225591c4010364b2a309f1e24d321c0600c36c05c03c3b059f9ad60711fb3d2e6112ac93e00839a9604068260c426, 0x5b8753e0082c1916720022419075b03c86000910e3d2f9847662337cbb09c209e26038330004a764e9ebe486004f84a7d03154ed3c43391ae36ac0186d80a31d048013e09461326b, 0x2594db80f001c88707460a5a8974e9a88cad21800e48d153513c4735ab486000e06d701d07830e5185024d333f35a78e2311980024338c24d32433927c381b5c03c3aa09f84800b6, 0x658c5a0ec2c9c400cf759608600532584221002050483798cc008b462360e12000481e944fc52311a8dc723f2f89c321b0f894401e0009070181b392e01e1d19c2e76438dc7e6440, 0x2e1c904971d8f862ca6aa0c14b31880040d09f0a906002e17578820018230a11d0f59481000a43ecf3000238b32f800c05f2f35cbc00390494c9619b35d2ed10a00fef3123248629, 0xcc4ecd7490d1a0018a28248c198a19ae9683b0b28c000c4e4a62f975068c002291307458ac5cc939000247238970ba5e668ccbe81410c5068b1880143194580024712f334665d, 0x4597a16d466a25146c19c1cbe6e72a31424973924003f30b3d4200839b918d5739211800313427c6b460006289452312c5c2eb546200189c91489838485c8c65a354c5f2e07d9e8c, 0x8dab8b200178e97631000ec7cbb170001e12188ad12716a1781e00248c4242b2f298e23346a28e4e98390c5c7f65bc906202cbb0560009351142b83aec5c3d1f32c5600188493896, 0x5288c5e336597dd43010341d85b11800bcd44aa945a3311b4dd4e82b88c005e6b03cd82f14aee5f30114c54e322436d084a7d1b8009d4b920d8002f3585c31658f12a104ea5c903f, 0xca49210a360001e5e118b59a3375358602c5d8f44a9c45a9c52482d36d084a7d164006c4ea5c7f1b570c0005e2ca705a6c178b1762d0003420aa16800bc0f66350b29c459b82095, 0x220bd362f00305b6391b000206c748d00094520845a0007978462d668ccbeea2c83528a4550b0d8f604304da6e3b199382e1a32d90363db85e66411801c4e647a38c2f17f1ecdc00, 0x32488f313a752ecb369187cc32200040cb610a4c46997ab88800118b54c334b03c080d6608500793fbcc48ba17bdc5e001a2945ee949245e22f000d85e6f27a6db237178017cc7, 0xd8da6464164763e619b8006d1609c7aa761918c8001788d4c334b03dee84429e598d1791108800220b076c822001ef01431f4883c652fcb22714a9e04461936c88004ea5c8c59, 0x138e87aa7651c89e00220bc46965303cdccc10a00f27f79a9c48c95d1c86d012313db2bf1b8dc010b2812852fa390001e6e4214058271ea9d950b14929f46e0025cb2506cafc6e50, 0x5a934223676340de422b069c4230008d4c96198145ccd688c442cb5d8f00a00220bc462d530cd2c0f1ba140a4f321b96af23f81400645a9a0c31b571b80080143314664320013a36, 0x140000a0f19b354a1011bc85a4d173dd0b013ea185e271d0f5e6ca140a5852f311a55c2300275906f1f2fc5e0007934b83637909cc6a1fb485c004ba9c4e2d000401e803c9fdeea7, 0x36a685c0016964843f730b8000f163dc6859519417e09640b0008442b2058000283c46a62fba8b854140b92a10363da0808068d8da9a160ed0423000f47c82170012ea71d0f43eca, 0x4d8848c6f16c181a2e000b07c3c658b000232f2980a2c4d964420406b04de76831a814ae160014c33512d04221000cc1e2c1db2a162e4eb0468847b8b00033078b868107b9e5da0d, 0x118001e0511a712c4126170baf76b950ae457081400050788cbca6198b0743d650a65f30988c85cdb26a105af7020d14423001794c2e178b48446618b8001083034da9a17800bca6, 0x671794a95128bc0068581d05c2f00384ea65713bd2491401fde22e0027e302c16002170c86c6e391f97cca1f108944c462c1000816147c8b000a84c080400027100a6dc160012914, 0x7bb005e954d978b2ce138e5d6310003c0a2c0e00c36b80ebdc3015173005e954d9799c2d279180a001e8f9462f000bc62ce171cce8b017000b4488538d60923a9d1c4310025d4e2f, 0x215090143015f0b8198b4f27d18b35a20e2aba1e017188005a2f5fbf0684646ac0e031002e00a314221602fc03a19382f4aa6cbc34532345a70232c00e00641647cbf1a0000a0f, 0x689405e000283d70070ea7062f717a98662d1b911f0eb269e84ed12801c00914714a1244004695237000bc685d2e2ac5e002f2edac3a180d000b80e8141e847c0c54c5f751685031, 0x8dab862001606c5e00038bc581c03801382f180bc00302e0b4505f18000bcd61a0c07a30002700a0f530dc5a2f2911204e07b8fd08856f3f0d62f000b4660507be1d64d421e84ef7, 0x6789cc2f219c716634000d982ea1389c004d750cde0192c2949c002216a34a9268000e05023e02c2f078d19e372216a34a91a0001eea7b9e46e004e1fcbeea488da126109ab86800, 0x141e07178d01ccf759346ea4271540e001a01c5e314e0141e4f3089d08787bc7df4b75b1b010f60741cd6114f0ec7c2a65038011c59ac4fe4f0001c5e314e0141e047c058684e, 0x4287c64f7772389e00038381e847ba451cd9781f89c00038380a0f7c39108f747a49e0d93f0d0000e341ccbee6308a8002f0283d9eeb268dc221100138aa165204400763b9d5ce0e, 0x78b0061c7bae02a1d0c0b822000383c5e1115010f47f13b04be8b0f81000111781c1c0f279d1cc5042011eeaf36021b2040009d828b85c321a1f8714000111783c684e13b05bc8b, 0x42bf1bc6b3a3984400022740a370c33dd6442d0e616b90c0006e044e81c1c05079e8fe227c09d9c914716a12e20c0c8e89445ac038180003c985d7bb01ae542095c8ae10c0000807, 0x2274300307a2c3ef22f8cc060001860089d038381e271d0f49cc31a1d01e000227444031d0f5940300015d6cf07c6116934f91006f7018000aeb678113a070703e163222409ee84, 0x658f1400f5e0fd824a04400080001c6008071db2c78a04ca4c809e6102497000780192ca1e01c01184ca4d2e9d1f814003a1eb2808000281c1c11019cc54e6678fc911a5480c0011, 0x3c340e000201618070001216050046008040024d320445a7c381b5c0143aa003ac07ea730895640400460088b4f86c38b80ea813293202615026312c80e0001c613293020140e3b, 0x24a58bca519ba89aeb6d8a494517d050001109a7c26000d8701e13004be640107808280b7c844000702014150e102c0800f0001c0b0e1f9854e0a0047e5f320082826f8008000805, 0x609e19e0d7aa3d1ce47898844000380c0a048747dff00904a90d2295bea47289249e4b260c0007a3e1e32c160003814090e052747a1f5383c281c4fc7e5e02250a416fc010000805, 0x3528402000181404015bca4161b24860541425140280003814070e4b050bcc152929ff003e3cc4c6262050000b012709296071794a33750895eaa208a8000701c3a1f10948622281, 0x628900005251e19e220001c080302c3a1f108880802952f085360e4e0a53ac106928e2227ba1d8c3b622f080140001c0b0e509a804000380c0b0e87c40040b00ade521b248622214, 0x884ba22f496caa58140000c02952f08652140c0ace289008000e0401805360e4e2561d0f8844625130105056227c09c6cc16790c643a849557a248ac5e2c14003a9ee7f403ccfa24, 0x30501402870841022083d832178514c34201200008db608c8420001bfe0006030000e0502438149d0fa9c22b6098061f1014baca5339a44a26232ac261017050000e05020461d0f, 0x380c0813008456c060a43a1f108944c460a0105c32fd7b1542060113042e00038104813008456c060a43a1f108944c460a0136c44107b05e110a0d15840170001c0a040980422b6, 0x34a42802098061c0a07a74121f1498056eb22061ee2243404140003050041300821b6210c85a120a0001c08140104c02118743e20b60501a2513118902e086db043260849540c00, 0x1c3826010a0080c0a8003d3ac1110401afb008000e040280c15000a43a1f108944c0c130887c526015bac8852754ce6b369bce2733a2a8d62abd6345817174e18c1e000380c0805, 0x5701d3e1c5c0755aa5591183ea70680006010101c1cbf6cb755a733a27560380d3901400018040406188397ed96eab4166c4b125d45e208ccc6d103800049f0d81800018d8080007, 0x98002202900440001024842200008141407488e1c0972904000010200814ae03a7c38b80eab41eb02388150b23383c0002008295c074f871701d569648c0d539981e0000808080a, 0x2ca8d4a26332d42c000100414ae03a7c38b80eab42614332941a590a0000401052b80e9f0e2e03aad53bac8c42379b5a8140000422050200814ae03a7c38b80ea75b64a5387c4ab2, 0x8081c00010100c0e0a5727c38b80e83d4a9519811faf60a849d404000080203020295c074f871701d5684026146c0542c0d19999d4eb090305306020000401052b80e9f0e2e03aad, 0x6f00c001d0f2e0100000818103103000140b0580002020201c220560039ccad399d1ce0858078129624b79b8457b929ae5b05000040400839cc7356821b6210cb7c1000022210c87, 0x1018100200004160a0300c04ad4a9194e28332c804000300c060002844140701004160356add2a0e573683836581288eab0180006010501022054e8e97a08188c0e8a6580b4124a, 0x180802e600800040e0100004033980c0002008c40400]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 946323 913312 autsM_0 autsA_0 autsB_8 specs_8 [] 9 9 511 63 249 40 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 913312 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_0 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 1548144) = true := by decide
private def ptags_9 : List Nat := [0x5a471000524710005e2710005a2710, 0x568710005e6710005a6710005e4710, 0x5e4810005a481000524810005e2810, 0x5e2910005ec810005e6810005a6810, 0x566910005e4910005a491000524910, 0x569310005ed210005e9210005e6910, 0x5e2618005a2618005ed310005e9310, 0x526618005e4618005a461800524618, 0x56281800568618005e6618005a6618, 0x5e4818005a4818005e2818005a2818, 0x5a4918005e2918005a2918005e6818, 0x5e6918005a691800566918005e4918, 0x5e9218005ed118005e891800568918, 0x562520005ed318005e9318005ed218, 0x5a452000524520005e2520005a2520, 0x562720005e6520005a6520005e4520, 0x5e4720005a4720005e2720005a2720, 0x5e2920005a292000562920005e8720, 0x5a692000566920005e4920005a4920, 0x5e9220005ed120005e8920005e6920, 0x5a262800562628005e9320005ed220, 0x5e4628005a462800524628005e2628, 0x5e6628005a66280056662800526628, 0x524828005e2828005a282800562828, 0x5e6828005a6828005e4828005a4828, 0x5e9228005ed128005ec828005e8828, 0x5ed328005e932800569328005ed228, 0x524730005e2730005a273000562730, 0x568730005e6730005e4730005a4730, 0x569330005ed230005e9230005ed130, 0x5e9238005ed138005ed330005e9330, 0x5ed140005ed338005e9338005ed238, 0x5e934000569340005ed240005e9240, 0x5ed248005e9248005ed148005ed340, 0x910620108906201005ed348005e9348, 0xb9062010b1062010a10620109906201, 0xb9462010b1462010914620108946201, 0xac862010a44620109c4620109446201, 0xb1882010a1882010998820109188201, 0xb5482010b5082010ac882010b988201, 0xb50a2010a44a2010944a2010bd48201, 0x9c4c2010944c2010bd4a2010b54a201, 0xb54c2010b50c2010ac8c2010a44c201, 0xb50830109c8830109ca22010bd4c201, 0xa9ca301099ca301091ca3010bd48301, 0x9c4e3010944e3010b9ca3010b1ca301, 0x9ca23010b50e3010ac8e3010a44e301, 0xba0c4010b20c40109a0c4010920c401, 0x9c904010bd4c4010b54c4010b50c401, 0x924e50108a4e5010b5504010b510401, 0xac8e5010ba4e5010b24e5010aa4e501, 0x9c925010a4525010bd4e5010b54e501, 0x8a5060109ca25010b5525010b512501, 0xb2506010a25060109a5060109250601, 0xbd506010b5106010a4506010ba50601, 0xb5126010ac926010a45260109452601, 0x925070108a5070109ca26010bd52601, 0xba507010b2507010a25070109a50701, 0xb5107010ac9070109c9070109450701, 0xb512701094527010bd507010b550701, 0xb5128010945280109ca27010bd52701, 0xc0000000409ca290109ca2801, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xbc000000a40000009400000084, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1cc000001b4000001a400000194, 0x56c0000056400000554000001d4, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x89c0000089400000774000005e4, 0x8ec000008dc000008c4000008a4, 0x9a400000994000009140000090c, 0x9e4000009cc000009b4000009ac, 0xa2c00000a1c000009fc000009f4, 0xabc00000ab400000a5400000a44, 0xcdc00000cd400000cc400000bb4, 0xdd400000d0c00000cfc00000ce4, 0xe0400000df400000dec00000de4, 0xe3c00000e3400000e2400000e0c, 0xe6c00000e6400000e5c00000e4c, 0xef400000e9400000e8c00000e7c, 0xf1c00000f1400000f0400000efc, 0xf5c00000f4c00000f34]
private def c_9_0 : List Nat := [0x84c2a16c0618e080ce33b34dc415fa701f5500419228b83c22130a859b4a754670e8aa67602759a6e20afd380faa0020c9129a2e0f0884c2a166d3d908decd60274a8395fa701f54, 0x84c2a170c86d555a9d1d2d996488743e2111168d1ec97268c0308d180020c9145c1e11098542e190daa8e96ccb2443a1f10888b5ec15268c11b55004192b1188802a90648a2e0f08, 0x83c22130a85d50607b211bd809d618e080cd2a0e57e9c0783c015483245170784426150b18154eacb43221843920b2860008324516382033910004322114f643002a90648a2e0f08, 0x4ea50744b00419228b5c2f00e354ea5074300003e0c91459ec84c04eb0c704064ad19a461cb5100bf0d23c600707394962e5f2ccb62e0003e0c965408460000b8695c1a00419228b, 0x5cac08a4500419228b0aa595c200b274744f4a23c6e150003e0ca84b25d5220100005d0648a2c964f1cb013ac30701c70e55285428e10a8001f0648a2d388f180846ee20f2556e05, 0x8322c5c070ca5d527811b883abc4a8d80af25d10880b10a8020c9145a74843a4a11570bc181f8fe345d8b8010648a2c5c150d274749422ae17896181f8fe345d85401064593c6e36, 0x545c0f832451630480886ce24b9c83e1859284b038530c0010648a2c843a22a50600007c19228b4b2a15c201105928901d0b8010648a2c2a96570802c9d210e88a940a8002a0f, 0x2fbd48a003b1e5c4300003e0c15170c032a93b1e5c41500419228b182f08a421d2e1287e3f8d06abb1800060bc0a8b81f0648a2d201f1a3892e730c2cd425c1c2988a00482743e1f, 0x3c2b496c414b71065d7333810080002c14f4258020c45570802c45000541f0648a2c3297548c08a340ead94e3a60038185f7a914000f8306552304b855228b5e2546cb61d3001c0c, 0x1d13d96a64312070d4501758c5e058359404033a80c00228541f0648a2d2ea91827474b61b0d17820001142a0f832451696542b8402e4e8e89eb6658d86e86242c11ed4281489cde, 0x180e14c6752834160a6d9dcf4e2030008b0648a2c0ca11c2981e9d180541ae82fb69ea84068020c91459140ca11c298cea507a746086653480846723790e0d000208a1507c19228b, 0x580c9bccf2b05401024603c000d03021f20d0001810f8068000cf7040020c06030011691078548a08100600c955387c744f5b29868351c2c13c5003000104507c19228b0c0193aa1, 0xc86229008083c2a3d2c2742a00068200d1e8fc81f5138a3f1fd008083d44a74a0cc4c155087c8098123b8f6205abb5d6610a800887260080000d04018671e7d44e284227b2c5650, 0x2227168a8b8000803080749453070a6ad14800111293cf074422432c480003275201c1000032ae9e00812107406400099b0240002938080006068223d1f7d29d5d207e3fa26a2, 0x3008c62003694d68c9118c5ae230002084240aa89462e3445d96480c80010150c88048ae0c0a62714210b86b172405400080a864402457061963a89a8a29151ec593d1720119e235, 0x954d0752b244b25a194a069388f0d83c00060e099b219000341006122b89e1521065f63a7ead996ff800cc568680a3c1e1a2812852b04dbd868320a24862d12a1797e0f00159aadf, 0x40181e291005625135128c35141745c68992b2ac366e2bad46a00040ed3e411e11d9434000342b1e7d29d52a251958520006854480f7d29d52a2519581e0004018484f07ca26729, 0xa05044600030201e29100686a364e0e526330aaad5c682b26476b64701c693d9f104deca60125ecd518a042823550500006041a126335b0d08ef2651f46800030d452540da4c6c00, 0x1a3559152408a1d87c14001d0cb142401809a2a88625fa9d00500074364de3400219b0e7168b4002d8f49cdc2d00514626e6ea9c5a2d0004c942d480b400e3a7d0c62007bcfa7f42, 0x30944ef5138001006078a4401a0a8d46c9c1ca90289249a6450476536082431289dd228000181099078a4401a0a8d46c9c1ca90289249cf6993e11cfe9a41a75104acaa80b49351, 0x3b2dd0bd329c1d8070001418e8038001e291001e780204841d002000200c35078a44015570686c9c558e526335205124283b3001c276c11c594c7b5345e4c2faf96c5903acc0e00, 0x8fbea422e04c8a33238d49239258ec98d0564a2a42c070033d4611048000c08010aa794ca6cf44744a351c242c12cf866864e13c82494805948ab03ac8acbd060d18030038000405, 0x904d66f288fce6533a9d83c0002042180eb5498102e1272320160f082fc82477781c00753b9e9c410000213ad93132c847f7903c000d040180433154f27b4c9f08e9b44a351c0e1b, 0xb81016e40a80434200e09d291d1d0ba2f188dc6802000308038941e9617a270000860a97004434000681a4f28794a4fefa2aad838150001810076c329269c129041e14000200ce3, 0x13c826ef58fce10a34240040006040080eca6c050081700a742a7b1202dc8807412094879eaf5c0d11195a88b2a352690270001810249983de534401fc90e80a8000c020401db0ca, 0x6f15848000681810020a01d9401373e9f8fe80404f61012a0126c07401016487202494875ec09bcb22b05400060081d940f904d4dd1f0a00004060401d94d80a05c080b00a744815, 0x108a204af10800885028ba10282628a000020081d94683128da2116ab90e227000341006013e85d1f90cf6451911c8e3544924728d258ed1e4c2404b2cd024002190ed87395cdcd1, 0x98cc02800068200c020a0042007651ecdcfa0a890424815a4180b60b8584ea4699ac2a0006808280765004dcfa7e3fa01013d84196e813b4cd66451b442c114eb207e71022f9aa93, 0x12000023e1080010011c86c00082785400070a01c0001349b1a61400004ce070001c02010032802148f49cdc01000340c0204050020765056513394cd1f52a0dcad272c024ba652f, 0xb81016e4090a90ee0164f69823a697a88cfa3522934a5952cacbd020001006240ad202c0000596e8330a8000800c4a3d352a0e4bcbf148000403018001afa140000c33138000416, 0x682d8d82f000a4100601004082d89c50dc7b1747e41210a32d6c2b91466471a924724b1d9315c080006805f454168000208030a4092807ca4725e5f8100006008205202209ed38bf, 0x11d3633441346a8cc08e51e3a4a2b9857a14000082e370027440761a8d80029548d40029518cc00240f8c8009d480803e27142c828033932c621f000105e31002196af05da1d1232, 0x4e8580aa31334d645b3533080c336aa5c4740f0757605000200429008b421138a050849d0b28d800c0b95d7a3b1e27c4c00020181029010045b138a0b8281065ad90c2b73cf69917, 0x1300002630f000501e1303c1e0006805f65e7ebfc4c00009783c0002afc2c0002a7028000a86da621190cc6c37081d8b2c05f2681c0e00015561000008020814810202d89c502842, 0x1381000141b87ca0170b2c03ab201910622a0f8000ac10b8000a0214a702e04282744076548100005010100c9c0bafd1c9b0e9d9649d221c0542f161284af3020001114168005313, 0x70581ed30f0985a141ba504e0462094641f290a82eb01887406b2018001c040b03da61e620506e3612949362500099a63316878b21f6b310544d1280010420f8000e14020dc3e94, 0x63c944a271745c5e31910c83a0003484640014c7c620014c8c5e00034905c00148b84e00035344a0014d303a000411c2e0002b601c00014981600070502c030200c0002058100007, 0xc161d0203da61e7aa004c2d5eb542a496006040340984c00020984c002902868300003a081e0469850421e0aaf98079080912822468614c252d010000556094000e0b05c361d, 0xa202000061186400299e84c000690034000d7e0100003058741e0469b557a1e7aa0026141b84832184eb6494030001c26141ba50060b0e8101ed30f3d57ad5100649419000082412, 0x9841600042746086160603cf6448240003140985a31068c82a1f0a0585437430b027220c8bc102e0d4943a0b438243c56040000ae00f0005202048240002a38740029a30680008, 0x7f0344c2d804040a371205066100095a050382c100800008f00200038213a301a82596050506022126f0502e0500008221100391aa7205000060b050140a0002b6c0a00010281400, 0x10000e0401005289d0a8581e030289c3f17150200200030ac100014ca00a00034a40600018dc48140806c02335e958020001810160e0b2182ad9100080400010300400018c45004, 0x8080601000083602000082802000086e02000080e94010000205008000c01021bc02000101d6c06000040802010000c1c]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 946323 1548144 autsM_0 autsA_0 autsB_9 specs_9 [] 9 9 511 63 219 39 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1548144 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_0 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 973472) = true := by decide
private def ptags_10 : List Nat := [0x526710005a471000564710005e2710, 0x5aa71000568710005e6710005a6710, 0x5a481000564810005e2810005ea710, 0x568810005e6810005a681000526810, 0x564910005e2910005ea810005aa810, 0x5e6910005a691000526910005a4910, 0x5e9310005ab210005aa91000568910, 0x5a461800564618005e2618005eb410, 0x5ea618005aa618005e6618005a6618, 0x5aa818005e6818005a6818005e2818, 0x526918005a4918005e2918005ea818, 0x5ab218005ea918005e6918005a6918, 0x5a4520005e2520005eb418005e9318, 0x5ea520005aa520005e6520005a6520, 0x5e6720005a672000564720005e2720, 0x5e2920005aa720005e872000568720, 0x5e8920005e69200052692000564920, 0x5eb420005ab220005ea920005aa920, 0x5a6628005a462800564628005e2628, 0x5ea628005aa628005e8628005e6628, 0x526828005a482800564828005e2828, 0x5aa828005e8828005e6828005a6828, 0x5eb428005e9328005ab228005ea828, 0x526730005a473000564730005e2730, 0x5aa73000568730005e6730005a6730, 0x5eb430005e9330005ab230005ea730, 0x5eb440005ab240005eb438005ab238, 0x8906201005eb448005e9348005ab248, 0xa9062010a1062010990620109106201, 0x9946201089462010b9062010b106201, 0xa4462010b9462010b1462010a946201, 0x91882010bc862010b4462010ac46201, 0xb9882010b1882010a98820109988201, 0xa44a20109c4a2010944a2010bd88201, 0xacca2010bc8a2010b44a2010ac4a201, 0xac4c2010a44c2010944c2010bd8a201, 0xbd8c2010accc2010bc8c2010b44c201, 0xb5222010ace22010a4a220109ca2201, 0xa1ca301099ca301091ca3010bd88301, 0xacca30109c8a3010b9ca3010a9ca301, 0xacce30109c8e3010ac4e3010a44e301, 0xace23010a4a230109ca23010b50e301, 0xb20c4010aa0c40109a0c4010b522301, 0xaccc4010bc8c40109c8c4010ba0c401, 0xb5104010acd040109c904010b50c401, 0xaa4e5010a24e50109a4e5010bd90401, 0xbc8e50109c8e5010ba4e5010b24e501, 0x9c925010ac525010bd8e5010acce501, 0x9ca25010bd925010acd25010a492501, 0x8a506010b5225010ace25010a4a2501, 0xb2506010aa506010a25060109a50601, 0xbc906010a4906010a4506010ba50601, 0xacd26010bd906010b5106010acd0601, 0xb5226010ace260109ca26010bd92601, 0xb2507010aa507010a25070109a50701, 0xb5107010acd070109c907010ba50701, 0xacd27010a49270109c927010bd90701, 0xa4a270109ca27010bd927010b512701, 0xacd280109c528010b5227010ace2701, 0xb5228010ace280109ca28010b512801, 0xb5229010ace29010a4a290109ca2901, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0x334000001140000009400000084, 0x5740000056c0000056400000554, 0x5bc000005a40000059c00000594, 0x68400000674000005e4000005d4, 0x894000006c4000006bc0000069c, 0xabc00000ab4000009940000089c, 0xbb400000aec00000adc00000ac4, 0xcd400000cc400000bcc00000bc4, 0xdf400000de400000dd400000cdc, 0xe5c00000e3c00000e2400000e0c, 0xefc00000ef400000e7c00000e6c]
private def c_10_0 : List Nat := [0x442041a562aad194dd22328007080c0a063955b2c7046633749a362b2a8700063310b85a63c0000703b1ec66f5003d6007038000141d09ca400984b06c2600894623c010504dba0a, 0x5b85832ec5f95880cd238012e950db280066262b88e00808e0d050653188e4d2d8d954c7442b9020d2a999a4380011d56506316d8ec51a11c007080c0a0639341418c4d2d8d954c7, 0x4e98d6e160cbb032001b16d56cb2411832cd5b9580eaa6f98098b13000071002db158e3623aad963422919aa4b262b88e00380e2025b1b31d8a881a16912474a32836714007d3a07, 0x6b15a0cdd2007c00707ac04f7002db1d8a5a44a20ec368140e09051c11cc0193313154d62b4199a400c800ec7b7ac00b6c780a218a5a448e08e601b2b106556506d667f491203eb1, 0x80a203200383d4ec7b80c0a07041cc16005b1b31d8a882d22432100f8446838552c89a534a33034b80401dc011001c0ac556eb4da440269a20cd71c00158830884400701b12c98aa, 0x2eb89d203353a824000525c0cd90b86198d535b7806342eba5d46a1c001b090340d0005b1a064a256363b9e00c0900022120e8d13c138900402003816c3233569249ad76c1a06800, 0x1c3b48e01001c0141c4c2580c121cad5680f6caa8844700160f2281c000ba8f481a02a0074b9cd403750480011050052e120e0040001088292e984b0493c061c03caad3660d02e15, 0x779c4000a94a5c384947a40d063001c0220a4b870029e2d8646660569251e9034004000a0e259306c07945dcf0061800070088292e1c4b260024c030487215569b01ed95505c6a99, 0x94a5c38964c01824390aab41ed90b861865b38b1cc076001c0220a94a5c38964c004e29e0304872155683db2170c35498aa688d49e993c88c02003802a52970e16c323331ab41e51, 0x4b87130960304872155683dbe6a00ad82e186aa6c5873212a966214ca947e7b001c00211054a52f001998d5a0f30145de63001c0220a94a5c02764f16ce2c719980c6ad00800e00a, 0x4c2580c121c8555a03360056c180bb0db4ed351617a03001c0220a94a5cc69e0e2612c06090e42aad078056c170c35586df351edca03322edc6ab6592c82af01800e0634f0441529, 0x1c855aaad0780c5873212a8429920af4d4a5320fd0401001c0c69e0882a52970e2612c06090e42a015b05c30d54dab41e03161cc84aa10a65864f1ba0882003818d3c11054a52e1c, 0x16000d4075d37426518d85400017fc063c11150480001383d9ee037c335f2257d46239177dc762d138a844007000bd9ee1e7c00c00700882a52970e2612c0131a780c9b5b0482e18, 0x4e18d74dd2b89ca2ee781ad0000008b862643d9e4462454b344e2514bbcfe00008b863290a98d4ae6169ec007000904d2e71ca10582231800027018ba94a3910a10584100194bad7, 0x7c879f4cd7d8947a00008c442306ba9c3ccd138a5a23d000045c311e8845adc1c099a238001c152a57b3dcd43d7c2e8e64919871083d002ad0529401a80eba6e84ca31b400000231, 0xca410694a39c44d7161257463000045c31752945ad573088583f00004e0c64dad85c7f400f652153d98c103f5d214663d001c0029b5b0b98c7f400c4f28c1c1a5ce3d54bd9eef8, 0x400e012090024c70380000574dd289644eef16800029b18ad98c3d0a9e45a241135c3ca7548c02a00008b862cd6a89c522d77aa44a2d000045d290a8fc10634a194d0ba6c1242a00, 0x50e044841cba9d0690a800026a188e0ca2c6ba843c38000059a84138f15438000280c9705000e001354a51602740e508221605400014dad8622e0a96988bb348b4d43f5293c8221, 0x2715ca2ce1f800e00118824b4c40a8b9803c15101fe7c1e8740e845088858c91f8540001138c5385c5e1a54ae1130fc00a754bfcfa301e801e66f36bd07800009c0622d35270b815, 0x380058c3154bfcf83d0e81d423f17308deda209010822163244e2606b856a811d87400f21e1040001380c47aff3e01d421d1fa1066395d0fc0001188f5fe7c03a853822162e9ba49, 0x5e3f8d23a70961564f2f340a20e0615d1674948e800ab123bd6625668bc86ec2b80130940e14400c6621689c00008242ac60e80c76cd13895dcef359b1e015000045c2a788f07600, 0xa9e01203088aa291d8f44e3825568e474a0190bde66e0c10de8174c25008da06aa8c2e1528a046cb04800e00127044551e8a44c071d8e0955a3919bd9eef87cbe9f8fd0a9e0b49f, 0x43c0d74c31c85d6c061c210441d0000412237f9dc7e31171f07ab69481c3a9c509711a085f05508221605400701c902251350c502a000a8244609000054ca8180c95223001c0024e, 0x38004501d4d9e02a0902ae42e385f4006611422b4540f12bac0a00380a03a9b3c1a80cea420e470003807536780a824070181401150302af8c42c14000e0010a824761180c0a008a, 0x154523b1f89c72403912c86452392024aa0d709a4c8bc0a92de4da490124aa393054006f0b3502a005532486090000412150e9e050051c4063c11150140070452603884468cc7000, 0x1c02498028e0a21c420560477818e609050b2e8b61f62854000102930540983320aad712b84c81600004e01c420542c3f17101e23c0a800223b0b0000270090710833029304611, 0x12a25dcef03820a66c7007400702d8cd8e1d001c080150b0002af11e0540012651b82ef40a800247002a602a974aca40e0242251d0390b204e44c109e80400380d9744021bc47816, 0x770c84a7d0300024050ea10ec02652b41e4c550d40c6a0e258d2646f344186c6d11c3e000e16ce219300640070010599a1d5d1a872ea741a43a003800424052d8cc3a560cb14ee5a, 0x17088f83d54b240e0813035c00600004041d424a40c151508c7a31010002405013283a84568640cba030000212013283a840e2595a0f94814ec6a033642ed5262a83ee56e1081873, 0x3b8fc0e00008480c980c88c3a31038f40c00090040c020288cfc311708938a1648b04c272a385b46f6a190d0d20e800021201014061e4524498d76b19832000084804ca0a8a84631, 0x4241e122400e000084814840f18868906b1980c0062b1cb405001c00212028080c070887833028832a071112b74d42c32934c46748360104c61b1c2ed907151c002000480c23, 0x8181d08395d400b6070004802020886d0c1e8823a22256e81dae24252740e0009009946233a6db05b2630c2e1a7201c00123800404118140d12052e2e872065201d9a841483dbe06, 0x48020208a180ecd13895dcef149493a070004802020f0891cd7121293a0700008021208b280d290d81d0cc702a75701a04078488e6b92cced80300124d5258200012384a42302, 0x8e001093280a233b8c4f83d54a9c381b18275442d1ca10ba224735c40686c0140070008482302818180e1b44814b8ba1c8215a1e110d120d633014000113895dcef061b1e008, 0x948a508ef1c9597408000480202380180a233b9f8623d53ca460844ea88722d038000202090140c233b9f86222538c13aa21697522d610018000109014221e452449c4c6bb58cc06, 0x284a050b3bc0e182a868561c8a87939224c6bb58cc0600004e012028199a0708896048a8cc72071a8ec120b0784424105a434280a00090080270038440a8a2740a060666895129d, 0x28b83800008c4320001018e0056dab42c33232511aab2785c00053784400026d83c001209838000742020145011b5c180700004440c00018920a000180608001c00c33038000270, 0x1828a0d7018001e0811865522609ca4068d01800040500818062318aa44c2e6d9be525a1ba2d5614279a180c169150060002848de13650681aed09800e005200780005208740001, 0x50456a1d0f018000811865522653830392903b50221376a348a2b2d2c180350500010230ca9d520e084a40e686913c408d6786ca48b03002520f0885c10230c87018a90e8983cb5, 0x98dc08110a3cc0600029b828000f3683a1c0a1c960042626c08000290c28000504d689a0a17db4e11f04c00052205000754188026000285814000700c200811864380c548980cd4, 0x300010230e03008c90200002270200006040408c380c6480c0129038395a1705078209446968b04f4582da0131b8102214798100129038380610032b4141e4a234b45827a2c16d0, 0x5a0ac1a9f049300800028241200092601c00090e0180002854160002804540a000143006000492e04004a40604420780c070e08e500a01800022505001e207038000a3c038002527, 0x1004010080002051780400030100800024e80800030201000025c01000030201c14231e86406000181038140308c140805bc9e88406039286d2d13c1e822c0dc9075]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 480904 973472 autsM_0 autsA_1 autsB_10 specs_10 [] 9 9 511 63 199 43 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 973472 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_1 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 515744) = true := by decide
private def ptags_11 : List Nat := [0x5a6710005e4710005a471000564710, 0x5aa710005e871000568710005e6710, 0x5e4810005a481000564810005e2810, 0x5e881000568810005e6810005a6810, 0x5a491000564910005e2910005a2910, 0x5e6910005a691000526910005e4910, 0x5ab210005aa910005e891000568910, 0x564618005e2618005a2618005e9310, 0x5a661800526618005e4618005a4618, 0x5aa618005e861800568618005e6618, 0x5e481800564818005e2818005a2818, 0x5e2918005a2918005e8818005e6818, 0x5a6918005e4918005a491800564918, 0x5ab218005aa918005e8918005e6918, 0x564520005e2520005a2520005e9318, 0x568520005a6520005e4520005a4520, 0x564720005e2720005a2720005e8520, 0x5e2920005a292000568720005e4720, 0x5a6920005e4920005a492000564920, 0x5e9320005ab220005e8920005e6920, 0x5a462800564628005e2628005a2628, 0x5e6628005a662800526628005e4628, 0x5a2828005aa628005e862800568628, 0x5e4828005a482800564828005e2828, 0x5e9328005ab228005e8828005e6828, 0x5a473000564730005e2730005a2730, 0x5e873000568730005e6730005e4730, 0x5e9338005e9330005ab230005aa730, 0x8906201005e9348005ab248005e9340, 0xb9062010b1062010990620109106201, 0xb1462010a9462010914620108946201, 0xa44620109c46201094462010b946201, 0xb9882010b1882010998820109188201, 0xa44a20109c4a2010944a2010bd88201, 0xbd8a2010bd4a2010b50a2010ac4a201, 0xb50c2010ac4c2010a44c20109c4c201, 0xa4a220109ca22010bd8c2010bd4c201, 0xb5083010a48830109c883010ace2201, 0xa1ca301091ca3010bd883010bd48301, 0xbd4a3010b50a3010b9ca3010b1ca301, 0x9c8e3010a44e3010944e3010bd8a301, 0xbd8e3010bd4e3010b50e3010a48e301, 0x920c4010ace23010a4a230109ca2301, 0xa48c40109c8c4010ba0c4010b20c401, 0xbd5040109c904010bd8c4010bd4c401, 0xb24e5010a24e5010924e5010bd90401, 0xbd4e5010a48e50109c8e5010ba4e501, 0xac525010a452501094525010bd8e501, 0x9ca25010bd925010bd525010b512501, 0xa250601092506010ace25010a4a2501, 0xa49060109c906010ba506010b250601, 0xa45260109c526010bd906010bd50601, 0xb5126010a49260109c926010ac52601, 0xa4a260109ca26010bd926010bd52601, 0xb25070109a50701092507010ace2601, 0xbd507010a49070109c907010ba50701, 0xa4a270109ca27010a49270109c92701, 0xbd528010a49280109c928010ace2701, 0xa4a290109ca29010a4a280109ca2801, 0x240000000c000000040ace2901, 0x6c0000005c0000004400000034, 0xbc000000a40000009400000084, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x56c000005640000055400000174, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x7740000067c00000674000005e4, 0x8bc000008ac000008a400000894, 0x8f4000008ec000008dc000008c4, 0x91c000009140000090c00000904, 0x9ac000009a4000009940000092c, 0xbc400000bb400000abc00000ab4, 0xc0400000bec00000bd400000bcc, 0xce400000cd400000c2c00000c1c, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xe6c00000e6400000e5c00000e3c, 0xefc00000ef400000e7c]
private def c_11_0 : List Nat := [0x111553d41004f508d7a0001aed837b5c013e01b6818ae334fd1c6c37b891a7302b85c20003869c53f004f508666bb60df3e001e108229e801d6ec39bb000fc3c9d02a333c1f4773c, 0x89a383a1a4ab20021007b8226007e1d278ec241e68342570318f1d8e466265d4f450fe3516b9a26000c039cd14003f222798c44e2d1489801ae6f11364ce2053d0800da5b0315cd7, 0x81c500e9171753d19003f2787476121c3133cc615c0c8a1fd2a1c8cb202071403a45c5d4f46000c739869cc901699442a88c801f8792927844d30d0d90118003f0e93c761228141, 0x582609e9c0011938a62010916850e11800788a0d5a514001e108258a001f93c3a3b090e1899e6302d571bca49e1134830353f8b400fc3c832287f8cb9dd4732eb993c2d16801f879, 0x53001f8795cb74ba0c754653800424fa80525ca6000fc3c9d0863b5c91800fc3c9d278ec24386262d9e9e108c71614a28ab158e168e04e09c8c981d1088eb816801d8483c34c6c46, 0x372e1583219000284a191dc64000181da60c0837c0e00018740e9569ba026197134c000a07b7da6004e00df87953328ccd72ab4d1c1d469a8b0ba5d000d85a5db4c000c2eba5d471, 0x6c88140532caed20007e2700eba01918f274332b818da02a5438136ab08b28a288e9648a000141cde02801f82d3c919309c0380d1c6657031b4324a8141cde19000381348354ca51, 0x7e1d046934a0745a794c4f4f084a0204665263c5058ab15ad1c04f222d50ab62f8f17a8b0402000439f0b400fc3c8b48c984e00d7407400c91490570300a7f4688c46006b888de6c, 0x4f199ae8e37b644c5350110009e01855b53f062b8ccd7471bdb22629a806400042a554397e1e4e8431da785a007e1e4e8783e8ec46007e1e4e82349a503a081d918fa4819bb01000, 0x7e1e410a9551f87223168c94cba57054a4d72aad80646470743495640041ee004001ae6f6c99c4ca7230013c034d8c80e4457031b4054a84daac22998d58c3508f09499590a06400, 0x43f0462d0780dc6e43803c00fc118b464aa0783c00237e1e4e83b7ebf9ff0004405447e532715c46470743495640041ee007801f8793a3f5fcff80022029c898c800934a0745a00, 0x21f8230d00c46007e0b41e9e1911846007e1e4e8fd7f3fe0008808ec1e2323500642d0780152aa1c91800fc3c9d1fafe7fc0011010d00d08d73488c002d0180c00e3721c03400, 0x160ac4ccd15800101a1108df8793a3f5fcff804054680383940c91339adb04f0003c467d233f0f2747ebf9ff000440444d71100046fc3c9d1fafe7fc001101079f48d40240cdd832, 0x3c9d1fafe7fc001101a00688a4f1c8ac70ab1025122d5170c432e704000440f119f48cfc3c9d072ab1c0ac40910e230ee3a1c0001e233e8e55622233f0f2747ebf9ff000440558d8, 0x243b0964d1aa586200078b19433762b8902c00020582a74ba8e22c0003e0a2e0003c762b0003c86230002244220003c902000021dc0f0003c64085c820000f119f48c221932858fc, 0x7b295c48760559c92058d4000f043295c48760b096750a8c5da1348cbd2a729d4ed58323736d66ce4914052044ba746c5c6a2fd1259190001eae651225e95489b99c92068c8000f, 0x764c496750a8c5da13392446435370989c504b2bc7224229048c8b6c16ccab812000b2414591800384fafde25122800100f1c3c070000403dde38001b92e3658098f65b2cb044c00, 0x954a6510382c1a110a85c34a86363224ae1c3b8f47eaf19000100f120a84d239dce8602c3a9e85a84218f9722c000201f2392496773a95cb25b049740c4c000782058ae651225f30, 0x448e773a924964d27134aa5328120b50c2c3eb28c0e9751c47200240c0f02c000201e241548e773a180b064d6238bceead0e02d2ae906890000f0448e49250f098ca9d9dcea4d27, 0x98cd66932998c8000f0411c5e7756844281c4a85c1ae613000723201008000f0448e773a01358902c57031d2ea38808000807c8e773a130908e2f591dd5a430a02d50da01008000f, 0x58001e24653581c0c3ea11243b3005016be5691c1c000403dacca1209a5f309d4c465369b8e4e4146abb524832513084ac59838ec343e2a07403604e53653070026f381c801dd3b, 0x572c8241514b68069e5429885038202c0008078e0160e124be60ec98854fa84490ec961c81a2558918294e0d0d83850680078c32070a82c260c140003c100e1a83058927602c28c9, 0x81aa208430200016126b4bd262d4905ddaeb390980008078e00424074be60ec16cc4fa841d92e067582bda0cf583bd1e4f3090001e08160485a0e000201e021203816341312058c9, 0x651202aec0680004126502c122d058001e38093280802121f5083b8140d0d04300f88675563d842f5543d0caf27982c00080789016126b0988e2f5920d5a11498b42e0d3eb6c7604, 0x8202c0802218487cac37151aa170f085e48f7984de8da7abedee267c05c00fa7c898000b02091507c328711e17002e5ba5d62314c812000e0100401091e25d2887942110003c16ae, 0x5830081e0080c0e05442390e8d2b0040008010a40824090058eac108a132a71e124dac06e0bc020058b549221000200429020781624373551e136d1a002dc538dc0200078207103, 0x8040008058100424060440215763698e6801aa0522f6e004000f05830082481c103cb92180c02054d2850e571fa08020007c0e080b060902e014d1095003038151087320780008, 0x7641e23128ac5a2f1a8d9b922d109804000f00a10487d1dc0a07042180812170918012000403c700142090fa3b8140e09058302c082c7641c284b86981586e48b442609000081a09, 0x404422000f894de96681406c970880010010f8340022908ae062e8341c040404c350c0b00004aa09000e01e140200002d7010001e0812008080b009f5083b8140e090583025942c, 0x5e19c0ca50b87000011385c008f68b6432136805000013784c0022908100411760561a122998d1e8c0e01000896004c24001c3c4220010089d9212588c169e068cc62116782c0001, 0x470883ca502000024411000100f160840008180800022908101a1c4f01000013307000ec0584404044a0b50c1429a25801968070fb400f07c2ea50200002690f800026c0f0013c33, 0x100904d1f818ba0d0813c2e1a0963870506469220e6185ba540c0a7001800012c0a0000f8509c0008900980001290900011010258ac432080000b02080420e4f054061a9fad838e1, 0x4494160010090390e050280008878280004100904d038f8ba0c06838180004100904d1f818ba0c0b108382b0813c2e1a09638198c872f0603ab469220803c09ac00c00108382a04, 0x7000fb400b05800080b058002a653744a6a52058008d678582a000107c14130f0491aa50e85cfa140000520120003a613a0a4d9288e444dcb2120700010320a001b21409a381c00, 0x9295361711038000e033744d1f0e0083e0b9208c14140ad002c9b6c94cdc8961065a81b07a0c1c000791c1e00033745a070a8000cdd1347c38020f82e48230503828d00a8585a07, 0x8fc0c5d0683c204f0b030b4190d0480510100eb310e1330b2c020000989980100004b40100034141c3e868060300019ba0a070441a1c3e868060600019ba0a1347c38020f8391c1e, 0x63c0200018020b01082480401ae4fa1f1681c1805472342601000205403000181a034f004f00a049807cac008001a034f0904d1f818ba0d078409e170d43028000d01a784826, 0x808014f004000101890020000c0802000183408000100c3802000062003]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 480904 515744 autsM_0 autsA_1 autsB_11 specs_11 [] 9 9 511 63 194 37 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 515744 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_1 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1],[6,5,4,3,2,1,0]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 515820) = true := by decide
private def ptags_12 : List Nat := [0x5a6b5000526b50004e4b5000522b50, 0x5aab50005e8b5000568b50005e6b50, 0x5a6c5000526c5000564c50004e4c50, 0x5e7250005a7250005e8c50005e6c50, 0x5a4d5800564d58004e4d58005e9350, 0x5e6d58005a6d5800526d58005e4d58, 0x5e4e58005e2e58005a2e58005e8d58, 0x5e915800569158005e6e58005a6e58, 0x5e9358005ab258005e7258005a7258, 0x5e2f60005a2f6000562f6000522f60, 0x5e4f60005a4f6000564f60004e4f60, 0x5a30600056306000523060005e6f60, 0x5a506000565060004e5060005e3060, 0x5ab160005e916000569160005e5060, 0x522f68005ab260005e7260005a7260, 0x4e4f68005e2f68005a2f6800562f68, 0x526f68005e4f68005a4f6800564f68, 0x5a30680056306800568f68005a6f68, 0x5a506800565068004e5068005e3068, 0x5e9168005a706800527068005e5068, 0x5ab268005e7268005a7268005ab168, 0x5a2f7000562f7000522f70005e9368, 0x5e4f70005a4f70004e4f70005e2f70, 0x5e3070005a30700056307000523070, 0x5a7270005ab170005e917000569170, 0x5ab178005e917800569178005e7270, 0x569180005ab278005e7278005a7278, 0x5e7280005a7280005ab180005e9180, 0x4a182000421820003a182005ab280, 0x439820006a1820006218200052182, 0x6e1820005c982000541820004b982, 0x6da02000652020005ca0200054202, 0x4b282000432820003b2820006e202, 0x6b282000632820005b28200053282, 0x54302000542820004ba8200043a82, 0x4390a0006e3020006db0200065302, 0x6510a0005c90a0005410a0004b90a, 0x5b28a0004b28a0004328a0003b28a, 0x4ba8a00043a8a0006b28a0006328a, 0x5430a0006e28a0006528a0005428a, 0x6e30a0006db0a0006530a0005cb0a, 0x5a192000521920004a19200042192, 0x5c9920004b9920006a19200062192, 0x5ca12000542120006e1920006d992, 0x5421a0006e2120006da1200065212, 0x6e21a0006da1a0006521a0005ca1a, 0x6db2a0006532a0005cb2a00043b2a, 0x101400000ffc00000ff40006e32a, 0x1054000010440000102c00001024, 0x1134000011240000110c00001104, 0x1344000013340000132c00001324, 0x13640000135c000013540000134c, 0x13a4000013940000138c00001374, 0x17740000176c00001764000013b4, 0x187400001794000017840000177c, 0x189c000018940000188c00001884, 0x1994000018bc000018ac000018a4, 0x19d4000019bc000019b4000019ac, 0x1a94000019fc000019ec000019e4, 0x1cbc00001cb400001aac00001aa4, 0x1cdc00001cd400001ccc00001cc4, 0x222c00002214000020f400001ce4, 0x233c0000232c0000232400002234, 0x2374000023640000234c00002344, 0x24740000245c0000244c00002434, 0x2484]
private def c_12_0 : List Nat := [0x4c284d6704b248000139324c06d4ab58041148204126348a00060a512c03ac500359aed901008000f6b2540082629c8e4006e3b1ec0f410017c01413bde001002f9049577805e401, 0x10a89ae0064a41402901a71d80039004c03117ac9b80000a08926d3c2249a6b432600ca25008dae0000afd80c5001c8026036a55ac0208204be6343a3500c518ac85e36052480606, 0x43a643404043b062ef6e2c9f8980a8a9c0e10d00002317ebbc00c162aadd8ec001c802cb66a71d8d014b45aad36a3b00082009c8c66d49124f04d4620ca65834b5db8c955a71d803, 0x4c01810a26b80104874caec1eb62a9e418045624c8c084303c008207948f0950780104790603d58782a03c0072008c0beb3150010472009b524603b924f04d4620ca6fa6e98d00d7, 0x55124da8d4a9e1184d0d000e40141248c06d3b924f04d29a0d18c1628681e8164bb006045103c007200a08da6018aa8922a598e1645e3083dae7640844f28a2283c00824aa24d686, 0x2080283609a514bf6006800013920924603683c22850d231928d2b1d4787826aa81a3548aad201207801047200b2596cd30339a07868935a6aa6a0d520d546800e40141180622a, 0x3c94c1e004103d24c965b34348360b159c8a3c1e4801a0000504920d1249a780d000e40164a481ed8302a834354ca40781a00364423c00004e48230068e08434a24b0b81f114f21a, 0x7800e401410c41e5f49180daaa59924f04d29a30f2ab088310245001c8020f300c4543100004e40f2f980a6525c0d400720083cbe6024125701a001c80282491801e1a18aa89278, 0x6eb9112de7299dcc8b4e80c0ca14c0c84c93188001e7200a3d025f0d00104920d1e01e0f002086a313caac1e0f00004e44518b241e5f491801a3a3ba05204d0605506a921908289f, 0x2e189ba7d703848a52571f0602b02264920039298720b572c4a8635a91400fb7e0d40082390041e882990d36591f8a034794a8d4bc8e188c4000f008692a88402c8622f1a8010496, 0xda5434310003ce488189dcb2624d9706a37162bc62004103ce401440c4ee594d9a938627d3f46a2424a551e7c2f93060a0588b86a003903d0401189dd10594d9a938fa7e8d43c8a, 0x41164b8891a801040f39005f488188086a493b964c489352704222523f0be307eac46e310003d04311a809f4882185512fc143f49200411c9f4fb0d854ee3500208e4fa18b79f6dd, 0x26b75bc2210365e4d87884440006b0409a0039209f4497db7836dd0d2543600079c904317d2200478398d600777f8fd12ce351249a4900331944d0003d382111291f82a7f1240072, 0x3507c00823903c364d102683e59310d5127d35045141b002081e1b10135bade6fb843ef108bb5b0ee1e36948601507c003a6d980000f390043620793cc3ef5518d86e5e5907c0082, 0x209128b339b4000f412684060268443e28550fcf0792988000724141436fa808c4ee1a7e4092afd819e208600003ce4824d06cb21f7d0c492fc4dbf4b82c52880008226845128a, 0x4680002720797c50585e9840001392081e79080441add53190fa5d42a30ac4b4490578981604dc2de7004c0082392a8eeb82a1496e793083556ac1b8e1623800208da433d1e0a070, 0x2089a1330a251a0d1304c007200a08c65f08045247d322c05e2644904b6984321d320813000020f178a04cbc130000272411750a8c2b1289689201057492002088084451298ac1, 0x70b8042a42fae090780704c000f390050477550e0be635b93426c913224b0995e99d768b2e8441ca76c1e49c3c422745a16488380082131e51a260003d920d55a442405482685826, 0x142293805130001e8810254e0163b880000f009c91e1a2f988fe200003ce4014d08026620b255ac10479fcbe13001c8c4353e858000f3900504204d06cc04d6e9b4d470550a0589c, 0x3a855905d70215c25644908b62b54958000f41098404d7884c36aa1bbd5e824168e17a3c44a70d23c002a8c23e5c0f000720097c90b81c0010478070b4008210134261b369c0d4aa, 0x262304c00411c8404d6e84c36563c054a6e03cb840a2f34908569c54960ac004103ce40126845ba8941a2ccc674d2f02a5e25b79502f19a405e00009c9042026b74261b631418e7a, 0xc898c4202697c60a9589206c373c2b4a8190003d047200898c475101342cf10986cac19282f5e8782f8c1eaa91713118190003d0472008809a261e1597a5f180a95237242c4f05d, 0x131882c7d32871c0e1710657a2a171e1c61900208e40107908a45444ad4d05e5e0b8007207a08404d1305832bd0db7426623e871c0e113a24565b548a800722c09d5227001c80282, 0xf800020f4112110bd088f91489348f0008239390362672b75c0e1738a86ce8748c432350f8a07eaa1b8010478718d800e1710a800190992444116cb604c003903d04130d8809add, 0x45234b4740f8010472078ddc81b13395bae070b9c5436743a5d41f0c8c422c513bad82c25e9bd86846207c00823906436dd13380543618845c8e570b9ca479740f1d2350f8a07eaa, 0x3b2c5f06a05a703c175304c0001183e44a00411c832130db744ce0150d862110387cf253468b512834e988942553a10881f001c904190db744ce0150d8621172395c2e7743a43e89, 0x2c9b8be6248a6d9c8e3b00cd45c162ac14520b93d68ba2a9ad5a9e2302800130c86d9a1b0004c32cb0d80026c90c801040f009c836130c87d2ad601041ee8847868b25f18094c49b, 0x2010574250003d107c160115c3415a643e000503c22050b2683c000520836013904da0d169b5020893c10052ab0d0003213483542000009c8321b0784d2ad60104120881023c3409, 0x71c024004104c1e720504956780880c1688218b4c435578e4744558a503a120020832130503ce4013c1482453480b4c41e44080f81f1600c08a0571b0762b56a644a5f272d82400, 0x46870000f0526910226c859b0110b00104720503cf01f169882c7d4d0702c000503ce0154d07c0082051c834782c90c1c1e00028328244869388a09068008207828f012100143c9a, 0x458511ca305808000f39004160611a91285f0620416000083ce48833b14386c47a91760c0a1615214001b8e2be60ae438000c84c34c5608782c900e049223214a5c240005208f079, 0x2081e0e299e45e8864aac04964da401067048c8968b4ea3806065080800013903d92884b26d2067048e8643945a7566032f98cb08f402a1320819a8410004103c5e88010551267, 0x4e99888bc5b1b8b0bd01000e4130ca081478019e4a6520d04804590b240723a5702000823906426010503c347809008b216482691062088145e8b3ea44cc651c83578ae370b97a03, 0x48000472630240008080200008009c9a808000200403690200008009c9a2080000c041b6782000020db380600052083213009c81e780d0490602311653416019e4a44a420212224, 0x1dab47a475e02400020183c10091fa21340b06014303b3a2a4c8050000c040107831503d23af018000080ce40f2f15d780c000040403079207cbd05800140939b201200049c804c7, 0x400c14720083c12481f14416994396458671085c08775b9b53a7b2f01c0ca303800e40301030b23806ae07c514cab02e0c0000ce4632c2c1321d068001e010100c10725516416ae, 0x1406021f8080005048140004040e80a000204c32910200010050481074040003ce4080500c04010483076075497cc6585ea650e591619c421d022dcda9d3f0f48e064c0100002, 0x1804040f5e8040004009c8be0100010e4032c00c0005022a40800020207204000081605]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 946323 515820 autsM_0 autsA_0 autsB_12 specs_12 [] 9 9 511 63 170 41 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 515820 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_0 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 495520) = true := by decide
private def ptags_13 : List Nat := [0x5e4710005a471000564710005e2710, 0x5e2810005e871000568710005e6710, 0x566810005e4810005a481000564810, 0x5e2910005e881000568810005e6810, 0x526910005e4910005a491000564910, 0x569310005e891000568910005e6910, 0x564618005e2618005a2618005e9310, 0x56661800526618005e4618005a4618, 0x5e2818005a2818005e8618005e6618, 0x526818005e4818005a481800564818, 0x564918005e2918005a291800568818, 0x568918005e6918005e4918005a4918, 0x5a2520005e931800569318005e8918, 0x5e6520005e452000564520005e2520, 0x5e2720005a2720005e852000568520, 0x5e8720005e6720005e472000564720, 0x5a492000564920005e2920005a2920, 0x568920005e692000566920005e4920, 0x5e2628005a2628005e9320005e8920, 0x526628005e4628005a462800564628, 0x5a482800564828005e2828005a2828, 0x568828005e682800526828005e4828, 0x5a2730005e932800569328005e8828, 0x5e4730005a473000564730005e2730, 0x569330005e873000568730005e6730, 0x5e9340005e933800569338005e9330, 0x910620108906201005e934800569348, 0x89462010b9062010b1062010a906201, 0xb9462010b1462010a14620109146201, 0xbd462010ac462010a44620109446201, 0x998820109188201089882010bd86201, 0xb9882010b1882010a9882010a188201, 0x9c4a2010944a2010bd882010bd48201, 0xb50a2010b4ca2010ac4a2010a44a201, 0xa44c20109c4c2010bd8a2010bd4a201, 0x9ca22010bd8c2010bd4c2010ac4c201, 0xa48830109c883010bdaa2010a4a2201, 0x89ca3010bd883010b5083010b4c8301, 0xa48a3010b9ca3010b1ca301091ca301, 0x9c8e3010ac4e3010a44e30109c4e301, 0x9ca23010bd8e3010bd4e3010a48e301, 0x9a0c4010920c4010bdaa3010a4a2301, 0x9c8c4010ba0c4010b20c4010a20c401, 0xa49040109c904010bd8c4010bd4c401, 0x9a4e5010924e5010bdaa4010bd90401, 0x9c8e5010ba4e5010b24e5010a24e501, 0x9c525010bd8e5010bd4e5010a48e501, 0xb5125010b4d25010ac525010a452501, 0xa4a250109ca25010bd925010bd52501, 0xaa506010a250601092506010bdaa501, 0xa45260109c526010bd506010ba50601, 0xb5526010b5126010b4d26010ac52601, 0xa4a260109ca26010bd926010bd52601, 0xa25070109a50701092507010bdaa601, 0x9c907010ac507010ba507010aa50701, 0xac527010bd907010bd507010a490701, 0xbd927010bd527010a49270109c92701, 0xa4928010bdaa7010a4a270109ca2701, 0xbdaa8010a4a280109ca28010bd52801, 0x40bdaa9010a4a290109ca2901, 0x3c00000034000000240000000c, 0x6c0000005c0000005400000044, 0xbc000000a40000009400000084, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x894000007740000067c00000674, 0x8dc000008c4000008a40000089c, 0x994000009140000090c000008ec, 0xabc00000ab4000009ac000009a4, 0xcfc00000ce400000cd400000bb4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xef400000e7c00000e6c00000e5c, 0xf3400000f1c00000f0c00000efc, 0xf9c00000f8400000f6400000f4c, 0xfa4]
private def c_13_0 : List Nat := [0x88474e0f08f44a27148a90a2eda8c4689e372aa9e3a0087c69071a00438bb0394d1c372a3a13252004c1adff00814068e008747e505d1e2021c00a33c5e40078bc9e20078438d746, 0x388611a8926c74003527b0d885b86001a6d432c2801293a9d4011d4dadc36fe359c1ff0021406790281c120d08854327d3fa05068543a2478ea2e76bb8d475004368a2e8f000990f, 0x73bb8011f46a249ae0002dddb0a4d87a3e7a08b34ca990139dc05f018ecfe6500429361e5bc7c9aba01195186211284ca008507a3e180322d426518b30ca0076bb8d4ed0047d2091, 0x1a074005e0e27d2c001e1e87c672027466944b354bc1c4f900005f0ea692c344b001cae6339e800758f9ea150c770f0c0e57319cea003ac2a3e7a4dadc3c428e995248d70264bc03, 0x438ea3c95c4621310ec0e61479610a5ec9970903a001e1e87d0e88c40eaf378d1e0b070e9ed4ed36a1911c0204b6d950813c261b0b0e800787a20278669d520fd2cd52f8753495, 0x2dce82e360807220000e404e72f80d1e39002491c032f39c72003a0cd286c53ab1fa9c1f8808089368e4400020044800001025b2400023994091f80148a5198f8010e0ebc0d61d, 0x229b0ea3317a50924a032f5785a44af82206005196e74178cc5c3e123c5e6f47b3e1f2fb7e08132a17e900ccd75a158e406472249a0600168acc563938c4d52b001ceba2e135aa40, 0x994ce78ed17114d83e9a3c67a06499288e94188805e405eaf0b406003ccb84b5d90000d5478499ccf320bc014662a2422be798d0a24b5508001463a0756e42994f1da2e1f4f66734, 0x78bd5eef87c8f0eabd1016c74cc618ddf49417b248e930f8c950286c2c066a2310fc40002c955602f002f5785b100028c061ac3cea9048a0c303747218f64d0e8028c753a0756e42, 0x5e21028851d0bc28001c15d5e28005180c3587c42231289c522d178cc686e709e4f4eac9249a928bc658c4b63842a4c3e3254a98f00e11bb03e00a30186b0f384f27b1088c4a2714, 0x1b9549aa70f800242a3c8c400a3720a84000a317034e409104dc1f005180c3587c422312898f0e07599cf229169acf641179b48a333791ce2493992cea4d271c882353b1b87caa28, 0x6d0c4aac36216c0c00a307428061ac3e21111e1d58cd61c8c40146213b43e00a31d428420fa3da4120a0028c061ac3e21111e1c0ea426d07e41211208062ef089e1248e430b00699, 0x40050365d4c1adff0081c06041400200df0e0a428c01e0ea30308b30885401400078c063112843a008723428d36a1902800401bcc01e4c9349e890a0028c061ac3e21111e074281f, 0x1e8600146031bc28226d3b456fe383fe0101812007c1e8540dbeb11d8c4014603201fc70378f83d0a262091434138000c80378847c1e13b18440003200de1b1247e4121108021c6f, 0x8b45e331a27b80ca1400019006f1f1c4370a8e93c44000c0182880378785d0a5b86c98fe3806000060a200de226d3b456fe380f83d0a631304e3105241227b0c20512771b09566de, 0x30516e043d0f030ab1202dd4eb3406000060086e141e0ea300e1950a2c666150060000194004000609bb4561400018280600518de800a0607c220dbc4431f853cdb51015c462513, 0xbc4d00d6e81c4e2b428b9848809034002b173098a122d21c5600a30d0a24b550b800842d3050c1115801e68b462110a5013801d4eb3408801461e08400060087400060206c0146, 0x6e0040006649e8bb0a00a1588075a8342ce907839ba1600305d253078011a86268340146030613601023c416d611035b86702b741e2715a145cc2440480800a301816220c26c08d6, 0x2000309b0d9e83af202324bb20853ce42f57bbe1f201062cd32167d00400111610cda160048242f27983422d604bb01454119cc180003059927a2ec2802c17496908c3028341e0c, 0x588981423001b96226130002c185d88c01461d86001461a05801468104c01468083000f20c26c361d3d084020459b5816ab2ec8214f39083412ec051504673008000c0b058000c13, 0xa8000c0502800029b5b8f8081f11b598c1e1317daaae4b060460011adc081f4d8047cc60f2ac44d67f1c1cebb2f0085c8d130016e040f805363e7f1c1ff000604c16ab0f42a0623, 0x4583c00fe089dc58a4528c84e003181d18260006cf42100bf8e0046b02c2ab176058a6c50a80036046b028a8c50a96910070bad42a000305c2e000301c0e00438142ab40a8000c15, 0x1742d850d090b4e60c0005436017f03dac2760bbc2426078004d0a69b51a26413001de4d46b459ac8130adba7f071609c88130028c41158002a1b00bf8160f648984ee234b84c205, 0x30b240a000c0582613002d9342d09800020b111481e0061b10b60c00005fc701186c18b34c8104eef090b4e66e0b00400017f1c1ff000604c367a108541e5d822ae0c0b1142212d6, 0x13bbc242d3701400212e92d5c070006cf42100831669909ac808055c99c0eb84404980ef34921ae7d2b98d92050006cf42100831669909ac8085b5c19c0a87093bd7e6923360f859, 0x740540005008301eda023b420b303aac990a2f0091a1300004180707aac98f379015b40476841663e5229464a23b8082400030402000a30d40e0000830367a59a6408130281de6f2, 0xa3444120003020100002805b4de023b43e105593e14c626024a68603800020c078140eda55811da4c852cc20f3790483c1373a89bc032f8704a7f468ada0153b05c1ce8028005230, 0x7000304472038000b1103c102438030000500b9c0e0b1103c06088801012e30c0450c0c26a9c6c375901c0005009f91a362e29daa4f0600016220403e20090c3598c032f9fc0600, 0x2781016220403ce00c4bab8340d08bbda22a26af81a00008149e040782c44088802425138a03422d15f1342600a344824000202c440807c401270060140237072c92e3621af9de2a, 0x3f82804006fa8ca82a5b00c00070280416220783010700700dacc651978044f6aa3434020002c440807c4012700601402040729c26200c034508403214742f070000c19030000205, 0x53c72360369b50c8ad6890c06000106cf42100aac1e1d8804a27148ac6006030051a2e0300008367a028049f0a2e804000500809b4047687c20ab27c298c4c881c0121401860b8b1, 0x100c02da00800021d0080006010800c00019900c000200820040000cb4040000a412206008000a020d9e842015582dac040184c1a1815ad9a44e00800041b3d08402ab05b580805, 0x0]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 946323 495520 autsM_0 autsA_0 autsB_13 specs_13 [] 9 9 511 63 166 45 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 495520 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_0 hmB_13 chk_13
private def autsB_14 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_14 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_14 : autsB_14.all (isAutWord 7 1832608) = true := by decide
private def ptags_14 : List Nat := [0x5a671000526710005e4710005e2710, 0x5e2810005ea71000568710005e6710, 0x5a681000526810005e481000564810, 0x5e2910005ea81000568810005e6810, 0x5e691000526910005e491000564910, 0x5eb210005ea910005a891000568910, 0x5a2618005ab410005ed310005a9310, 0x5a6618005e461800564618005e2618, 0x5a2818005ea618005aa618005e6618, 0x5a6818005e481800564818005e2818, 0x5e2918005a2918005ea818005a8818, 0x5a691800526918005e491800564918, 0x5ed118005a891800568918005e6918, 0x5ab418005ed318005a9318005eb218, 0x5e4520005e2520005a2520005ed518, 0x5aa520005e6520005a652000526520, 0x526720005e2720005a2720005ea520, 0x5a6920005e4920005e2920005a2920, 0x5e2628005ab420005ed120005e6920, 0x5a282800526628005e462800564628, 0x5aa828005e6828005a6828005e2828, 0x5a9328005eb228005ed128005ea828, 0x5a2730005ed528005ab428005ed328, 0x5a6730005e473000564730005e2730, 0x5aa730005a873000568730005e6730, 0x5a9330005eb230005ed130005ea730, 0x5ed138005ed530005ab430005ed330, 0x5ed538005ab438005a9338005eb238, 0x5ed340005a9340005eb240005ed140, 0x5eb248005ed148005ed540005ab440, 0x8906201005ed548005ed348005a9348, 0xb9062010b1062010a90620109906201, 0x94462010b9462010b14620108946201, 0x99882010ac462010a44620109c46201, 0x944a2010b4882010b9882010b188201, 0x944c2010bd0a2010ac4a2010a44a201, 0xb48c2010ac4c2010a44c20109c4c201, 0xace22010a4a220109ca22010bd0c201, 0x99ca3010bd083010b48830109c88301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xac4e3010a44e3010944e3010bd0a301, 0xa4a230109ca23010bd0e3010b48e301, 0xb20c4010aa0c40109a0c4010ace2301, 0xaa4e50109a4e5010bd104010ba0c401, 0x9c525010b48e5010ba4e5010b24e501, 0x9ca25010bd125010ac525010a452501, 0xaa5060109a5060108a506010ace2501, 0x94526010a4506010ba506010b250601, 0xb4926010ac526010a45260109c52601, 0xace26010a4a260109ca26010bd12601, 0xb2507010aa5070109a5070108a50701, 0xacd07010b49070109c507010ba50701, 0xace27010a4a27010bd127010bd10701, 0xacd28010b4928010ac528010a452801, 0xace28010a4a280109ca28010bd12801, 0x40ace29010a4a290109ca2901, 0x3c00000034000000240000000c, 0x94000000840000006c00000054, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1b4000001a40000019c00000194, 0x55400000334000001d4000001cc, 0x59c000005940000057400000564, 0x5e4000005dc000005bc000005ac, 0x88c000007740000067c0000066c, 0x8bc000008a40000089c00000894, 0x8ec000008dc000008d4000008c4, 0x994000009140000090c000008fc, 0x9b4000009ac000009a40000099c, 0xa14000009fc000009e4000009cc, 0xab400000aac00000a3c00000a2c, 0xadc00000ad400000ac400000abc, 0xb2400000b0c00000af400000aec, 0xbbc00000bb400000b4c00000b3c, 0xc1c00000c0400000bec00000bd4, 0xccc00000c5c00000c4c00000c34, 0xcf400000cec00000ce400000cd4, 0xd2c00000d1400000d0c00000cfc, 0xd6c00000d6400000d5c00000d44, 0xddc00000dd400000d8400000d7c, 0xe0400000df400000dec00000de4, 0xe4c00000e3c00000e2400000e0c, 0xe7c00000e6c00000e6400000e5c, 0xf0400000efc00000ef400000eec, 0xf2c00000f1c00000f1400000f0c, 0xf8400000f6400000f4c00000f34, 0xfa400000f9c]
private def c_14_0 : List Nat := [0x3812c970d570382444af494773d1740aad28835941362adcf67b00328383044a70904f551ec00b266944f4003b9e8f6df3b801047f1d570013f6eb7a94964b84eb600a7d0e8b45, 0x381c2e2aa390f6e54d399ce7b003829447742693400a50ec94834d0d134001d90c8eb223801008a0ed28007ba552cf600a5d74254c3d1b0baa55f09014cfa5800240259334a35d, 0x359a4008c48134d600703096a58410d1006925224d200351a4d2002d4fd86c8499a184950a9a4006935b20b4002d1617258004fe010f7204586b626b94008e49935c8007cbedf49a, 0x462412c9734b90344861b20f015612d4d05827a2504b45c9084857662c860054e120001a9fb90ce4d5b2e4f0155f3096a71069a89e895eb055448240027e964b864d2136f8551c93, 0x591a4013f6eb79804d1787986930a8c90c4d00204f8a9438bd0c1b09d712c370c201063b178014ea817934013fa7505c14fa2d428d53a3d26b67b4d3f1fb057f41dff0985c321ce5, 0xf19c32a943d706e7b3c37c2880418ec6e009f921027c349e97c8a0683c0a07681ec013f24204f8c36424cf01134a112c97168642aa9ae0d86e204da01124b5583c1cd91b0007643, 0x23b7c8e00452004623000dc6d3f24204f8110c37c9269401ed14490019c46c654884f6002411d1480118c55249004fc90813e0ec8e49418b86299238006cba9f921027c422412c97, 0x6da592e0b2380108f61b8026b341b0027e48409f1744d1b0dc92874c11c355d09570f438111b00aa8432243c2d1d3198edf58acc26304e13d3ab73115d601e004fc90813e08cd278, 0x76879def179bd263517accea636aacdead38abce6b13baccf46e4708b75bd5a4b25c2611004fc9287088252e0e6a8bc2adf088027ed66e0452c9705855aa11000b44cd6248027cda, 0x3a370920056a2814186d2601a48003a508964b865123756a288e0d6d11c002739201b80d23800cc5a1b801d2813e044744222ac45e0074a04f811231a43c009fd38907c40ba9d6ec, 0xf3a50247240dd12ac24824e60c57215301b0c200429144174984d68a3c62441eabc120017ba43c47240dd584944b71b40943a604c1a53a00462149aec9a31048015acd2e9340076, 0x568dd58504486832804308cd8043d32862a9538d4080058a7cee2919b64460074a04122f0f2b46eac28224e60c5721530961406c309f401b0427a68a451031221315e8f1e830002f, 0x340f55423003a4f8810f0bc120438ab06e8a0606ab8510c0290e221ca4d405c0133c14004c258300c003a4089606010000c0f2b5d2854c061002148aec9a310600018e9408245e1e, 0x74a043c2f04810e251560dd140c0682908230781cf4a03b8b84ed7020000a076801c00e93e2043c2f04810e2ac1ba28181aae034a287110e4709350285365c02b3194773c8c18a9c, 0x612e0c0d01022ad0683db87112a80a28c2bae4b28215af562170f04d8ad23185c00ca5d9803c000783428176c05c0004700446e894a1088a4e58a30740a0001022b2500b01200, 0x7800181a02381c2e2088612e173610c1ead1b975129471914cebd5881ce652572e496545581c000f0281d947509851b207000341e0707800300c0d011c0090505c764a4622c7817, 0x58938b2565c008000c0d03c08e03610c04ad6605c0400389242e003601c181a02381c2e2088dcba8971c15264547418ce655eac4d654200918802659f94a2d0100008e008914567f, 0x7ab06e8a219a41207051713e592dae40e00351a1900a001dd8a950b01c000c0d01c1e020685d98bd2e0dc3c930a1a98a9209808000204830340f0238022cd232b46e0a4484884c4, 0x7104598bd36170843704b8d1446079fc14950c86d3009000dd140f093204068302718a951f94c3c7d0983c0037111a8c89e62a54aa1565848009347088827e0780008e0089dc8a2b, 0x308842a9f01001385846964a4b76504d307d0d8f8fe150017c3ea50900008e0089185880078000e1701011c011452f88c090000808e00881d98bd049b06ecd451180e0001011c0e1, 0x8b004011a97d20031f9a512090c83c2a100100436352fa401e4336aa006943b21ac80200008219a010046a5f48230b020800380008e070b8804070b8241ecd3610cba80718d024c6, 0xcd402009e52002e0a153df103944ba532d954b25601004be90f880805c102a7c6e4b1e9048a07249180401487c4be4d528dc780320008024d2fa40063f34a254a33118c4522f15, 0x5f0200001014480e000080a38040000620020004408e00149e814da8516a601a351c0200a43a62140a18040200a4005d2f77c40e21279d4c273329c0da6e01004f290e0a7c0e6132, 0x538d4120001004107c40ba9d6ec76bb914be250ec2eb2560298a95638186a2a5428812320300178cb2f024000200a910e0636b4c0c0003811c0e171476271e71c8295211da0c3a25, 0x43823a2c232000c00010040c7c40ba9d6ec76bb9e0f204025144664bcc100001204f880418ec100001020f88103201063b030000401041f102ea75bb1daee030240c003db2042a9, 0x383c20ec0380008023e0400004012041e00020080eeb0380008027501c00e00201000e102010000c0201dc51d89c79c75c900ac39215e890080004018340c00018040c040000806, 0xb94012891bab57c460a8002011020482e45252c55a090a858ded1530a412000200424156a290dc38530580006040040a706a054000f06042b8120001c02ee088000e0f083b40e00, 0x48080011040080801092497e0b6e3381c0343a8c7002000181010088542c3705014ee14233303cad0681400020883c0c08491e97cc50283426ca0280018105ea248a160003c1810, 0x301005e6010001022017900400110081de0040000802c901800220c0803c0a02052242c3a]
private def chunks_14 : List Nat := c_14_0
private theorem chk_14 : checkSymLeaf 946323 1832608 autsM_0 autsA_0 autsB_14 specs_14 [] 9 9 511 63 147 54 ptags_14 chunks_14 = true := by decide +kernel
private theorem solve_14 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1832608 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_14 hmM_0 hmA_0 hmB_14 chk_14
private def autsB_15 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]]
private def specs_15 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_15 : autsB_15.all (isAutWord 7 1048048) = true := by decide
private def ptags_15 : List Nat := [0x5a4b5000564b50005e2b50005a2b50, 0x5e6b50005a6b5000566b50005e4b50, 0x5a2c50005eab50005e8b50005a8b50, 0x566c50005e4c50005a4c50005e2c50, 0x5eb150005e8c50005a8c50005a6c50, 0x5e9350005a9350005eb250005e9250, 0x526d58005e4d58005a4d58005eb350, 0x5a4e58005a2e58005a8d5800566d58, 0x5eb158005ab158005e8e58005e4e58, 0x5eb258005ab258005e9258005a9258, 0x5eb358005ab358005e9358005a9358, 0x5a6f60005e2f60005a2f6000562f60, 0x563060005e8f60005a8f60005e6f60, 0x5a506000565060005e3060005a3060, 0x5e9260005a9260005eb160005ab160, 0x5e9360005a9360005eb260005ab260, 0x5a2f6800562f68005eb360005ab360, 0x5e4f68005a4f6800564f6800524f68, 0x5a306800563068005a8f6800566f68, 0x5e5068005a506800565068005e3068, 0x5e9268005a9268005eb16800567068, 0x5e9368005a9368005eb268005ab268, 0x5a2f7000562f70005eb368005ab368, 0x5a4f7000564f7000524f70005e2f70, 0x563070005e8f70005a6f70005e4f70, 0x5a507000565070005e3070005a3070, 0x5eb170005ab170005e9070005e5070, 0x5eb270005ab270005e9270005a9270, 0x5eb178005ab178005eb370005ab370, 0x5eb278005ab278005e9278005a9278, 0x5eb378005ab378005e9378005a9378, 0x5e9280005a9280005eb180005ab180, 0x5e9380005a9380005eb280005ab280, 0x421820003a182005eb380005ab380, 0x6a182000621820005a18200052182, 0x4c2020006e1820005d1820004c182, 0x4b282000432820006e2020005d202, 0x6b282000632820005b28200053282, 0x6e2820005d28200053a8200043a82, 0x4c3820006e3020005d3020004c302, 0x6e10a0004c10a0005390a0004b90a, 0x5328a0004b28a0004328a0003b28a, 0x43a8a0006b28a0006328a0005b28a, 0x4c30a0006e28a0005d28a00053a8a, 0x3a1920004c38a0006e30a0005d30a, 0x439920006a192000621920005a192, 0x4c2120006e1920005d19200053992, 0x43a1a0004c3920006e2120005d212, 0x6e21a0005d21a00053a1a0004ba1a, 0x5d32a00043b2a0004c3a20004c39a, 0xff40004c3b20004c3aa0006e32a, 0x101c000010140000100400000ffc, 0x112c000011140000110400001024, 0x13340000132c0000132400001134, 0x135c000013540000134c00001344, 0x138c000013740000136c00001364, 0x14540000143c000013b4000013a4, 0x1684000016740000165c00001464, 0x176c000017640000169c00001694, 0x1794000017840000177c00001774, 0x188c000018840000187c00001874, 0x18a400001894]
private def c_15_0 : List Nat := [0xaa970981007d8185cb7d00142c76789b2c0014f8289577f72c0014f99bab240aae280024282cb324008082c8f900755ef7919e67f8007f80c9f700141619a014, 0x2aa87f80c99f00f4b39500afee8100767861279660678a4e8d595ac42b00f9817faa9785ee23ae292509b39b021619a0270023272bb323009feb850095a8c87d, 0x59a800ebed80002ba8989c80827577c82b009ceb9c002beb767861279260a8002c15182b2b0014f3a02b9f2b009f75812402952af7b17d82c99f002877810295, 0x7d822c97c9ec76272c0014962b75289b15188890484e478a7172c42c002b80ec142c1518a8967d67978a604e8b8d592b002b802c181514ec775f978a68468b8d, 0x4a00f9857d7fc871002b2c7175f9857d7fc82b002b2c809c2776710077789c2c002b142c7778f7489e15188890f3a0469f8aec71978b4f2b007d82c948001496, 0xc5a80067647f90002b7179cacc4a5c90d2b485362e9f82a94a002324a49f005c7f6890002b79cacceb924a9869667f4a00d2d3d4c0d57f00eb8b924a445d63c2, 0xd6b8a1acf6f5120067c48b6e0c12b8bd370c00db4ba5d6d7d9c0008214cc908a4e4bc5a85ac0d6b4b85c37b6c43b5dbdab22a2a8002eb6bb5c0d87c0004e59, 0xbbb7300c396e21bdc23ba31d1cae0c0015184e8d5a59f32ba899ca37bb0d3112120015184e8d5a5988f32ba899ca827d300c120db721ac021fb237002120b221, 0x12a996232414af717a12000c7d824897857aec2712004a1496a80c8a67907fa5ead6e6e7e8e90c002b4a1496a8ca799b15991828827d4e888d67595ac012b40d, 0x363512886869be09004f50bb12002b0c12cacc217d829097aa85148a4e4bc55194a7070c00a996232414aaaf2127d2b42100ebcc655d922700cc352fa421000c, 0xd81ec97ab12886869be12000c2b09ca7b7c489c14f79e240ab121000c74739cf748149e09af240ab109000c73749c4814f79e1518f3cc23b10a0929ab9795d6, 0x9cf748149e1518f321af8123ecb197292595d6e3d7e4d9e5dd12383539a3de3f7f688b4f1ec5ba4909002b090cca7b7c9c4814f79e159918f321af23b12995d6, 0x3528b83b0ebd886e2b003d41bf2800726c70c621000c7f87b46e35c212c55758bb0deb8f1e005354bb0deb8f120009cc0cced1d00c00ccc70c002b0c09ca7c7b, 0x4d5ac537000c4c59c531000c4c2b30000cd24d6665c42b000c35b93b3fbf11000c091e65217d2b53b68b3528ebb514964693f10e11bf0e000c1e6521c557b68b, 0x37c5b8b46665b7be5a3db539000cd24d66b737000c2d312bc5b45a6665c42b000c7d36359fa937388ab5142d2cca7c7b9c2d000c21be656f7f38000c353631bb, 0x7f6d3b000c2b30b466652db938bf3f40be39003b3cbe38005354c42d000c302d2b21c5b8b4653957b93b3c382b00b6c43b58b939002b2d39b53e42bf2b000c2d, 0x270e0031552700212b7d8ab5c31480982763223a9fa92c7cca2200d6ad22eea43e42bf22000c302b3936353b667f6ec25354bb2b000c3935362b30b7be5465c2, 0x5357c51e000c0e1e1235b4652dc4c55812000c0e271e1235b4652dc4c55a22000c1e0eb66587b412c558b78c0d12000c11b6657fc26d1e000c1e650e11b622, 0x1200090ea69397aa0411000c7d0ed24c65b68b3528ebd6d814da96db435bb50e000e22121e1127be2b13b9ba3a0e0014138e1300eb922b000c121e657fc26d27, 0xb62800d6d8da2700090cd2dbcddccfdfd1e093a6e10fe20f000e0cd2216685148a4b96432221000e13c9787cca2200777bca13000c09cdcfd11173a69396a903, 0x93a6050f000cdb2722373622000e0cd2210f6b852214968a4b22000cd22b140f37b7528a64965b220f000c14d20f27363a2822964b64b50f000c0e362fc92e44, 0x127e938505b225ab117314159bd6b4a25c5d32be22000e0c09cdcfd1a6127e938505b225ab117314159b2f33d6a221000c0e09d2210f22cd5ccf97aad1ebecee, 0xccd0404000e0c09cfd193a611127e8505b2045c207f04000e0c090fcdcfd111222e2193a6127e8505b204ab7314159b8bbe1e638904000e0c090f21cdcfd1a6, 0x850b007d83c81d00032325ae03000c0e03a9ae7e26b203000e0c2403b2967e0300047579ca1c0009040f137f6f6d60c293a6caf1f27962f4c11cae1d038a1200, 0xf3b2291f951500040c0e1c1303a97e8514159b0300040e090c131c03f123240bb2b07e069603001d0b86b28524ae262a0ab39b021619a00b001dc896a984b20b, 0xe0f10aa97ebecee021f871200040e090c13126b1c039360881523240bb29d7e669614068ca75662b510bc3e3da41000040c0e031c1213a9ae7e85149b180a, 0x1097aa11ebec23ee1215ad76c97eb1841d08f19d10000c040e0910111215ad76c9aa237eb18497eb1496eceeb0950520f3881746458e1d000e1210aa2529b315, 0xc97e96aaeceeb39505f317125f5e9105000e0c101c97ebaaecee051176c97f88661a1bc412000e0c091c1176c97eaa97ebecee232a08b1f1849d0800040e0c09, 0x92493121512000e0c852c7ea915000405029aa01812000405adb32608000e0f0c101c97aa11ebec76eec9ef05d6023687f066be05000c0e081c97eb141176, 0x12f1f203f41117b0780101009c017d83b10201000a029e1619a00200c9aa978486eb01b10a9e1619a001000eaa2397ebec17ae1700ee29250ab39b021619a017, 0x8b7e661ec8c26a010004050e090c0f10010203931314969b7e18b2abf3a09deef495ecd68b340d1e47c5885161babe383fa308000e97aaebecee020005092408, 0x600030504ad060002012a0300040c0e010502130314967eb22329ae0200040e0c05090102039313808515ee7e0b969d060300040e100c050f01021308eb852b, 0x6030201070100020eaa0200020e9703000204130200030502ae02000224020006f10600060212]
private def chunks_15 : List Nat := c_15_0
private theorem chk_15 : checkSymLeaf 946323 1048048 autsM_0 autsA_0 autsB_15 specs_15 [] 8 8 255 63 167 46 ptags_15 chunks_15 = true := by decide +kernel
private theorem solve_15 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1048048 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_15 hmM_0 hmA_0 hmB_15 chk_15
private def autsB_16 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,5,2,3,4,1,6],[0,5,2,4,3,1,6]]
private def specs_16 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_16 : autsB_16.all (isAutWord 7 166688) = true := by decide
private def ptags_16 : List Nat := [0x5e27101802738b1003938b1002718b, 0x5a4810005e671000526710005a4710, 0x5a4910005e2910005e681000526810, 0x56931000568910005e691000526910, 0x56661800526618005a4618005e2618, 0x5e6818005a4818005e2818005e6618, 0x5e252000569318005e6918005e2918, 0x5e2720005e652000526520005a4520, 0x568720005e67200056672000526720, 0x5e262800569320005e6920005e2920, 0x5e66280056662800526628005a4628, 0x5e6828005a4828005e282800568628, 0x5e673000526730005e273000569328, 0x569348005693400056933800569330, 0x89462010b9062010990620108906201, 0x898820109c462010b94620109946201, 0x9c4a2010bd482010b98820109988201, 0xac4c2010bd4a2010bd0a2010a44a201, 0xaca22010a4a220109ca22010bd4c201, 0xbd083010b5622010b5222010b4e2201, 0xbd0a3010b9ca301099ca3010bd48301, 0xa4a230109ca230109c4e3010bd8a301, 0xb5623010b5223010b4e23010aca2301, 0xbdaa3010bda83010bd643010bd24301, 0xbd244010bc8c4010ba0c40109a0c401, 0x9a4e5010bdaa4010bda84010bd64401, 0xbd4e5010bd0e5010ba4e5010a24e501, 0xb4e25010aca25010a4a250109ca2501, 0xbd645010bd245010b5625010b522501, 0xba5060109a506010bdaa5010bda8501, 0xbd526010b4d260109c9260109c50601, 0xb4e26010aca26010a4a260109ca2601, 0xbd646010bd246010b5626010b522601, 0xbd1070109a507010bdaa6010bda8601, 0xb4e27010aca27010a4a270109ca2701, 0xbd647010bd247010b5627010b522701, 0xa4a280109ca28010bdaa7010bda8701, 0xb5628010b5228010b4e28010aca2801, 0xbdaa8010bda88010bd648010bd24801, 0xb4e29010aca29010a4a290109ca2901, 0xbd649010bd249010b5629010b522901, 0xc000000040bdaa9010bda8901, 0x124000001140000003400000024, 0x174000001640000014c0000013c, 0x334000001a4000001940000017c, 0x6740000056c0000056400000554, 0x6c4000006bc0000069c00000684, 0x7ac000007940000078400000774, 0x9b4000009a400000994000007bc, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xce400000cd400000bb400000abc, 0xdd400000d0c00000cfc]
private def c_16_0 : List Nat := [0x4c054b003690920e064d4a0506004e4b050e000e0b0d000b4e4b0d38a4a60c0b00a3a50c0d000d10a3a54f4c0c0b00b4b5bdc2ced32e040b6a04001c282e622e, 0x909006d6e310900040706090700044b0a8f91880e09090057175817005a5c5b1b58005758591b5700a73939009b9c37a300999a374e000d8707068f910e104f, 0x700281c626d005a5b032f03005c372f2f00969798373700939495375c005b5a5c379a9c0303005b5a999b035c007374315b007576315a00092f72713159006f, 0x737565671d1e0025206a59005b5a070d4b2a354648104800807d294b00817e290d004ea31759a803a96daa0300040707000d4b0a4ea33917a8a9076859036daa, 0x857476292b001e5b5a3d416f352a13541584862913005b5a6d1553340d32c26e4d6f00898cc2054a6e008385296d003a3d1e3d001e64665a1d7374311e001e27, 0x316c2465671d4700078f916b0e3110474600480a320746104f4c436b43005b5a0a431e3224909205430064661d1e00131e5b5a62420a612b8486290a00352b83, 0x32316c2465671d2400871a5b5a2f392526b36154112b8486295400393cacad56aeb2afb15400390703305a5b3e2f16183cacad56aeaf48b1b2b3590a1e324346, 0xd4b357f82290d00727131310039bc43b6b83cb7b9babb19253b3b001c2842430047870b073e481a540a2411465632240047870b073e1a485b5a0a1e115643, 0xbabb59110a48001c39073b0b77033030003907484b1caa422c807d47a8a91c005758124700390747870b243bbe4bc11c422c79807dc0bf575812240009310d4b, 0x86260a00264309312926005a5b2926002446060a001c243907303e485a5b2f03acadaeafb0b1b2b3590a324606030011164203786177260300bc39b6b83cb7b9, 0x78160f00acad0e000339073b430bb668b70a3220420b00068f910e104f4c050a003907241c030a3b432c09316d33352a69497c450f0300031c2439070a342b84, 0xa0baa0d10471c03007d7e7f351c00808182351000a8a90d0009700d0b000339070b3e0f106a0a68521a0a00322042100039b0ccb7b6d2afd1ae0e11cdd019cf, 0x39b6b7444d4a0713590b005c08370a00070a0c9e9f380700a1a2380a00a09d0c0700abb4b5c2d30443593e421104000703abb4b5bdc2d343593e421103003903, 0x59622200042122210003044a4d6e0f501b51228e8b052200034a4d6e218a8d052100030944310b24411f1e0b001d1e65271e001e1d27671d002c838435240003, 0x304394d4a0a2e07225302c36ec4c5c6c7c8c9cacb058d8e361d000304394d4a0a2e0732596383843541241d737402020075762d240003044d4a070a390f1116, 0x2d05000304394d4a0a0b2e3d0232265305150200034a4d7a7b0c050003044d4a070a392e1d0eaeafb05902132668068f910502004a4d0a6a531a3f1611622600, 0x3044d4a0a390b2e023a4105155332346e020083843505000304394d4a0a0b2e070259256e6a2302000304394d4a0a0b2e3d21028384241e73740502008384, 0x341044d056e0f34010500034102044d4a0a39322062011647868535050003413a02058647061b5d5f010100030247413a5e6001060003413a3514855e601205, 0x25153d050003044d32346e06000304282c44050003043a4105011553282c44010003413a02044a4d01064786853501000678191aa09d0c060016189693080600, 0x944311f1e06000301044d050653326e233d210500030104280944311f1e06000305044d4a0a390f11323f3c2e6a1a77184ea317050003044d4a073905066a53, 0x10006530808000301044d4a07390859236e0800030501023d08091e73740a125f601b080086852d0a000502551286852409005d5e1b08000301044d4a0a392e, 0x14b01000203044403000201aa020002050d0200010440050001bd04000204470200011c04000110020003044d4a390702010506080f2259478685241e73740a, 0x203]
private def chunks_16 : List Nat := c_16_0
private theorem chk_16 : checkSymLeaf 946323 166688 autsM_0 autsA_0 autsB_16 specs_16 [] 8 8 255 63 141 32 ptags_16 chunks_16 = true := by decide +kernel
private theorem solve_16 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 166688 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_16 hmM_0 hmA_0 hmB_16 chk_16
private def autsB_17 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_17 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_17 : autsB_17.all (isAutWord 7 1112736) = true := by decide
private def ptags_17 : List Nat := [0x5ec710005a6710005a4710005e2710, 0x5ec810005a6810005a4810005e2810, 0x5ec910005a6910005a4910005e2910, 0x5a4618005e2618005a9310005ab210, 0x5a4818005e2818005ec618005a6618, 0x5a4918005e2918005ec818005a6818, 0x5a9318005ab218005ec918005a6918, 0x5ec520005a6520005a4520005e2520, 0x5a6720005a472000564720005e2720, 0x5a6920005a4920005e2920005ec720, 0x5a9320005ab220005ec92000568920, 0x5a6628005a4628005e2628005ab420, 0x5aa828005a6828005a4828005ec628, 0x5ab428005a9328005ab228005ec828, 0x5ab230005ec730005a6730005a4730, 0x5a9338005ab238005ab430005a9330, 0x5ab248005ab440005a9340005ab240, 0xb1062010910620108906201005a9348, 0x91882010bd462010b1462010b906201, 0xb44a2010bcc82010b9882010b188201, 0x9c8c2010b44c2010bd4a2010bd0a201, 0xbd242010bce42010a4a220109ca2201, 0xbd083010bc8830109c883010bd66201, 0xb9ca3010b1ca301091ca3010bd48301, 0xbd4e30109c8e3010bd4a30109c8a301, 0xbd663010bd243010bce430109ca2301, 0xbd0c4010ba0c4010b20c4010920c401, 0xbd104010acd040109c904010bd4c401, 0xbd664010bd244010bce44010bd50401, 0xbd0e5010ba4e5010b24e5010924e501, 0xbd1250109c925010b4525010bd4e501, 0xbd245010bce450109ca25010bd52501, 0xba506010b250601092506010bd66501, 0xbd1260109c926010b45260109c90601, 0xbd666010bd246010bce46010bd52601, 0x9c907010ba507010b2507010a250701, 0x9ca270109c927010bd507010a490701, 0xbd667010bd247010bce47010a4a2701, 0xbd248010bce48010bd5280109c92801, 0xbce49010a4a290109ca29010bd66801, 0x114000000040bd669010bd24901, 0x994000007740000055400000334, 0xefc00000eec00000dd400000bb4]
private def c_17_0 : List Nat := [0xab56130f2684130013ac1300a5a6a81d0160560055560e550057580e580002068ea300a3a5464600ae27a12aae00a0a145a10023ad76207f8037ae001e2376ad, 0x7611302f612f0013484da466128b3c398c67761130611300768e32670066671c660056484d141b8e3f8b3b1264a4008a8b3d8b00484d105600a35855a4a5a7aa, 0x3013003054610858020d7659350e52513830009b9c426100838e023f395454005804983a03545400484d2f1266561b681185158e3f3b6430004d488b563c398c, 0x8a643b2200ae13880046139b484d3e261a66189e9f451300a14418a266451288893e3e00469b55589ca6a81d01779b00580c9c00460d0aa10c26599e0b9b0013, 0x58f64009c0c020d4e49591a0e5f51316a065264006108580d0a59070b995200525138510088484d3e1a6656181b8268221187220056484d141b685d1911228e, 0x5d1b22001e1f7b540088222b7423ad8e761f7f357161413000222f22003054484da42f12662f0054a35558a8aa0801098f5400882264220064a10a5558a8a901, 0x3000222c1364484d3e1a5b181b56681911871300232a9ba144a2452c4a207d7c382c00232aa144a22818195a2c0072732c23008822232b74302728a1545f1a66, 0x2f234526201d7a1d004622132f23362577201da645505545004622132f23022577201d50450022132f2376203037368067360013768e2f221f336e36007f8136, 0x24a60164192470022132f2336253f1d799840783845024a60693983166147004622132f2336253f1d7998407838604526aa474c55394a831614614500462213, 0x661b681c1819a113495d5c0c2d4d561187130046a09e26130022132f23363f2598401d7960783845024a478312398b02004722132f2336253f1d799840783845, 0x220002196a831d2c75a12b1e2a745f2824931c00191c6a831d1aa11900272c1d000219128b103c8c11633a8e1a3e1c006613838e108b181900023b9697401800, 0x188b3c8c3d3a9694214e6d6c042d480400190ca1441da2480b0a5755a8a901058f05001c1922489b9c0c0d4e59180e5f31510c00021d2c2a752b1e745f282493, 0x1000441484a3205203571232b0a0030803705000441014a32050100040535308037050004849d337f7e312ea753050004065558a808018f01000246191c058e, 0x681510118509000401610600044101146616061aa19a44010004024601144166169d156563425e674097958d216b7170120f29869a17060004010a065558aa09, 0x406010266131b681590090a4d0b6e2b6f439140763435620900010206040916661b0a4d681590132476351f300b0006040a080a00584b0d0a0006040116661b, 0x70859580d020002090106049005485208580d590e03763551010001090406024690055f4a4003240897954f2105000604013530051f1e6e0500040616090900, 0x1030230010002040635030002010433010002094a0200010406]
private def chunks_17 : List Nat := c_17_0
private theorem chk_17 : checkSymLeaf 946323 1112736 autsM_0 autsA_0 autsB_17 specs_17 [] 8 8 255 63 93 29 ptags_17 chunks_17 = true := by decide +kernel
private theorem solve_17 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1112736 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_17 hmM_0 hmA_0 hmB_17 chk_17
private def autsB_18 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_18 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_18 : autsB_18.all (isAutWord 7 1821472) = true := by decide
private def ptags_18 : List Nat := [0x5e6710005e4710005a4710005e2710, 0x5e2910005e6810005e4810005e2810, 0x569310005ed210005e4910005a4910, 0x5e2818005e6618005e4618005e2618, 0x5e6918005e4918005e2918005e4818, 0x5e2520005eb31800569318005ed218, 0x5e4720005e2720005e6520005e4520, 0x5e2628005e6920005e4920005e2920, 0x5e6828005e4828005e2828005e4628, 0x5e4730005e273000569328005ed228, 0x5ed23800569330005ed230005e6730, 0x569340005ed240005ed53800569338, 0x910620108906201005eb348005ed248, 0xb4462010b946201089462010b906201, 0x9ca22010b44c2010b44a2010b988201, 0x9c883010b4e22010aca22010a4a2201, 0x9c8e3010b44e3010ac4e3010b9ca301, 0xb4e23010aca23010a4a230109ca2301, 0xba4e5010924e50109c904010ba0c401, 0xaca25010a4a250109ca25010b452501, 0x9c926010b4526010ba506010b4e2501, 0xb4e26010aca26010a4a260109ca2601, 0x9c907010b4507010ba5070109250701, 0x9ca28010aca27010a4a270109ca2701, 0xaca290109ca29010aca28010a4a2801, 0x240000000c000000040b4e2901, 0x64000000540000003c00000034, 0x14c0000013c0000012400000114, 0x554000003340000017400000164, 0x594000005740000056c00000564, 0xab400000994000007740000059c, 0xce400000cd400000bb400000abc, 0xef400000dd400000d0c00000cfc, 0xefc]
private def c_18_0 : List Nat := [0x2b1600454647160c00050808003c3d3e0c08007b010500337a01051b27390100087e744c5a220500087b01055a0100057e050083736d12081d35080066733333, 0x25231951241a4a3e004e4f5026260005330836183c3d4930223c006061623030003949063d00053336180c202b3c000508162a2b3b0b2b0035390e2b00555657, 0x3521003305083c454726752521763a160b0d27355a3e0d00330805676869200d4637410b033f5d044700270d4146000805523e393d0b3022263a254500331826, 0x2f23374c101b5b2c2e5f230033351d3e0063643235000805330d3c67680a2184850969220900201822492200080d0a212609250900744d3a090900330d3c1d12, 0x2200084c37034d003367686930224b3e4c4d220033080530676869225210370b033f4d4d00045c5d0727524d000839490310414b00594b23450008333d3e5206, 0x4a1900191c4c190033090575763646163b2a0d00330175787701000d09352109000508210b2c263a252100093c4745222c003308223d3e18524c4d2f1b2c105b, 0x2b2a2858290f440d000508093375760b0d190a044c1b07000508393d490a0b4c3f0304075c040005093626452319304b1900332359303e5219104d1825511a24, 0x3305097536760107370d4c1912133184798516530a2a010008330a39371e101a0a00345249310a1d65371f14401a003512190005330907377576361b394616, 0x5e5f2d0e00333c0c13154c481b1743422e0d00330508366e6f70710c074c0a160e2a373b0b070072270a000533366e6f70710c351d2b7227410e1548140f5407, 0x1806521d636432060006113706000533360c18392b200f0001470d0d0009070a0d0005336e6f0c3670713c0d042b0a414c130a0008333c0d4137031b0e0d005d, 0x601076a06000601690700060233680600023367060009020a020005080c0215360741370603590200050833360c380b0f070639593e024c431b020008333d, 0x40541371b030e030002050d073301067c827d811280527f100500060233090d046c1b100a0b060049521b13410b0033054c411e1d1a8410850a000601076b06, 0x40302010d22010003020d4504000d093308]
private def chunks_18 : List Nat := c_18_0
private theorem chk_18 : checkSymLeaf 480904 1821472 autsM_0 autsA_1 autsB_18 specs_18 [] 8 8 255 63 80 22 ptags_18 chunks_18 = true := by decide +kernel
private theorem solve_18 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1821472 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_18 hmM_0 hmA_1 hmB_18 chk_18
private def autsB_19 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,1,3,2,4,5,6],[0,1,3,4,2,5,6],[0,1,4,2,3,5,6],[0,1,4,3,2,5,6],[0,5,2,3,4,1,6],[0,5,2,4,3,1,6],[0,5,3,2,4,1,6],[0,5,3,4,2,1,6],[0,5,4,2,3,1,6],[0,5,4,3,2,1,6]]
private def specs_19 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11)]
private theorem hmB_19 : autsB_19.all (isAutWord 7 1149728) = true := by decide
private def ptags_19 : List Nat := [0x566910005a4910005e2910005e2810, 0x5e2918005e281800569310005ed210, 0x5e2920005e252000569318005ed218, 0x5e273000569328005ed228005e2828, 0x569338005ed23800569330005ed230, 0x89062010056934800569340005ed240, 0x9ca22010b946201089462010b906201, 0xb5222010b4e22010aca22010a4a2201, 0xa4a230109ca230109c8e3010b562201, 0xb5623010b5223010b4e23010aca2301, 0x9ca25010ac8e5010a48e50109c8e501, 0xb5225010b4e25010aca25010a4a2501, 0xa4a260109ca26010ba506010b562501, 0xb5626010b5226010b4e26010aca2601, 0xaca27010a4a270109ca27010ba50701, 0x9ca28010b5627010b5227010b4e2701, 0xb5228010b4e28010aca28010a4a2801, 0xaca29010a4a290109ca29010b562801, 0x40b5629010b5229010b4e2901, 0xdd400000114]
private def c_19_0 : List Nat := [0x8013ce2f28e033e842040070f043802347905d3804c68e8946011a44a28e809a803053460c9b166801c3a78306007d0210c800264ea0526, 0x66d1a9206001840534c0c32984a2489450200e9dbc2870023985c02308200040410003048030504001cc1030c8401393a00c0c2030126584, 0xc00c9b163828500bd8311e140014018281002861514021c48a586008106116140131a128920a4a10032720c180200c8840601b377048200, 0x105ce0206280840c50d851aad62d1e080040c100074c24e860004d1b98342aa5cb0784007010308280870c0801c040c504986c28d52b968f, 0x10302040170218d851a100805cb168f080010a060040206e49840401ebe7e50200]
private def chunks_19 : List Nat := c_19_0
private theorem chk_19 : checkSymLeaf 480904 1149728 autsM_0 autsA_1 autsB_19 specs_19 [] 7 7 127 63 41 17 ptags_19 chunks_19 = true := by decide +kernel
private theorem solve_19 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1149728 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_19 hmM_0 hmA_1 hmB_19 chk_19

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_19 G hModel
