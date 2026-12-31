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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 480904) = true := by decide
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 946323) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6],[0,2,1,4,3,5,6],[0,2,4,1,5,3,6],[0,3,1,5,2,4,6],[0,3,5,1,4,2,6],[0,4,2,5,1,3,6],[0,4,5,2,3,1,6],[0,5,3,4,1,2,6],[0,5,4,3,2,1,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 2038432) = true := by decide
private def ptags_0 : List Nat := [0x1c01718b1803918b1800f18b1003518b, 0x1c00f28b0c00f28b1c03518b1c01b18b, 0x5647101403548b1801d38b1c02b28b, 0x5a671000526710005e4710005a4710, 0x5ea710005e871000568710005e6710, 0x5e4810005a481000564810005ec710, 0x568810005e6810005a681000526810, 0x564910005ec810005ea810005e8810, 0x5a691000526910005e4910005a4910, 0x5ea910005e891000568910005e6910, 0x5e9310005ed210005eb210005ec910, 0x5a461800564618005eb410005ed310, 0x5e6618005a661800526618005e4618, 0x5ec618005ea618005e861800568618, 0x526818005e4818005a481800564818, 0x5e881800568818005e6818005a6818, 0x5a491800564918005ec818005ea818, 0x5e6918005a691800526918005e4918, 0x5ec918005ea918005e891800568918, 0x5ed318005e9318005ed218005eb218, 0x5e4520005a452000564520005eb418, 0x568520005e6520005a652000526520, 0x564720005ec520005ea520005e8520, 0x5a672000526720005e4720005a4720, 0x5ea720005e872000568720005e6720, 0x5e4920005a492000564920005ec720, 0x568920005e6920005a692000526920, 0x5eb220005ec920005ea920005e8920, 0x5eb420005ed320005e9320005ed220, 0x526628005e4628005a462800564628, 0x5e862800568628005e6628005a6628, 0x5a482800564828005ec628005ea628, 0x5e6828005a682800526828005e4828, 0x5ec828005ea828005e882800568828, 0x5ed328005e9328005ed228005eb228, 0x5e4730005a473000564730005eb428, 0x568730005e6730005a673000526730, 0x5eb230005ec730005ea730005e8730, 0x5eb430005ed330005e9330005ed230, 0x5ed338005e9338005ed238005eb238, 0x5e9340005ed240005eb240005eb438, 0x5ed248005eb248005eb440005ed340, 0x9106201005eb448005ed348005e9348, 0xb1062010a9062010a10620109906201, 0xa14620109946201091462010b906201, 0x9c862010b9462010b1462010a946201, 0xb5462010b5062010acc62010a486201, 0xa9882010a1882010998820109188201, 0x9c882010bc482010b9882010b188201, 0xb5482010b5082010acc82010a488201, 0xacca2010a48a20109c8a2010bc4a201, 0xa48c20109c8c2010b54a2010b50a201, 0x9ca22010b54c2010b50c2010accc201, 0xb5622010b5222010ace22010a4a2201, 0xb5083010acc83010a48830109c88301, 0xa1ca301099ca301091ca3010b548301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xb54a3010b50a3010acca3010a48a301, 0xb50e3010acce3010a48e30109c8e301, 0xace23010a4a230109ca23010b54e301, 0x9a0c4010920c4010b5623010b522301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb50c4010accc4010a48c40109c8c401, 0xacd04010a49040109c904010b54c401, 0xa4a240109ca24010b5504010b510401, 0x924e5010b5624010b5224010ace2401, 0xb24e5010aa4e5010a24e50109a4e501, 0xacce5010a48e50109c8e5010ba4e501, 0xa49250109c925010b54e5010b50e501, 0x9ca25010b5525010b5125010acd2501, 0xb5625010b5225010ace25010a4a2501, 0xaa506010a25060109a5060109250601, 0xa49060109c906010ba506010b250601, 0x9c926010b5506010b5106010acd0601, 0xb5526010b5126010acd26010a492601, 0xb5226010ace26010a4a260109ca2601, 0xa25070109a50701092507010b562601, 0xbc507010ba507010b2507010aa50701, 0xb5107010acd07010a49070109c90701, 0xacd27010a49270109c927010b550701, 0xa4a270109ca27010b5527010b512701, 0x9c928010b5627010b5227010ace2701, 0xb5528010b5128010acd28010a492801, 0xb5628010b5228010ace28010a4a2801, 0xb5229010ace29010a4a290109ca2901, 0x240000000c000000040acc8311, 0x64000000540000003c00000034, 0x9c00000094000000840000006c, 0xc4000000bc000000b4000000a4, 0x114000000f4000000e4000000cc, 0x1640000014c000001340000011c, 0x1c4000001ac000001940000017c, 0x3540000033c00000334000001d4, 0x3b40000039c000003840000036c, 0x554000003f4000003e4000003cc, 0x58c00000574000005640000055c, 0x5bc000005a40000059c00000594, 0x5f4000005ec000005e4000005d4, 0x69c000006840000066c000005fc, 0x6fc000006e4000006cc000006b4, 0x7740000073c0000073400000714, 0x7bc000007ac000007940000077c, 0x80c000007f4000007dc000007c4, 0x864000008540000084400000824, 0x8a40000088c0000087c0000086c, 0x904000008ec000008d4000008bc, 0x9940000092c0000092400000914, 0x9cc000009b4000009a40000099c, 0xa1c00000a14000009fc000009e4, 0xa6400000a5400000a4400000a2c, 0xadc00000ac400000aac00000a6c, 0xb3c00000b2400000b0c00000af4, 0xb8400000b7c00000b7400000b54, 0xbbc00000bb400000bac00000b9c, 0xc1c00000c0400000bec00000bd4, 0xc7400000c6400000c4c00000c34, 0xca400000c9400000c8c00000c84, 0xd1400000cfc00000ce400000ccc, 0xd7400000d5c00000d4400000d2c, 0xddc00000dd400000d9c00000d94, 0xe3c00000e2400000e0c00000df4, 0xe7400000e6c00000e6400000e54, 0xeec00000e9400000e8400000e7c, 0xf4c00000f3400000f1c00000f04, 0xfb400000f9400000f7c00000f64, 0xfbc]
private def c_0_0 : List Nat := [0x379e97d8a24c8a65341e2d44110d0b284e3231183302d0b0d75a172651ac77d7d7ddf85fd5f79d806258362184615e7001c7781e5785e4789e37e0005a17c651ac55d5e5615d5695b7dc00288a64e9f6, 0x4b1b8db7ec002a4aa1adfa431365049f284df5084829dfb2dc5e03825311fa0010e201327ec001aca0194df120b7094152f8c12c0337e800298a2308b10c441115242d4e10d895048b44347c7e400, 0x7fd0c45c102d84e364701c4c12488f3ed291ee00000a92a86b421327f9ff45c7f480751ed297f8002a8a9459ff001324213f7f5364854c248761fcf94a50b1c0943edfe001084c8807f4001a045365fc, 0x12c23c923ecf91c2020004837cb38006b7edfc7f8a92a9365054280601000df2cc0f804701d0d9314bf1344e030912f0f406a01000db13451364e42e4682000c474c023a010006b121fb7f1fe2a4aa, 0x42c7b1d5147f8002a4aa1adfa38c4837cb37edfc7fa008060280d2b4a48f7e80080d1d2390b1ec7545203000b337e0342ce62504d14534504d9390101c071200c853016070b980c001ed142007f53203, 0x1d5088080047d491ed204b07f23d08808004a4781ecf93ec70804007f91d4a6001e4784851420200000ad3d0f920c7052cdb20819144b4800007f9087f476485fe001fe1e48f3d13620dfe0012c4ac8e, 0xca04002044ac790cd0c2d815810000a46f2c0c10ce030006b2a8a97ea0338cb7094be2b6044ac790cd0c2d8157e8000c8782d10a04e04000a92a86b121fb7f2007fd0c45e0180a0300202215354808e, 0x8160618d0a4d0828100035ddf6b1c75f1945a1725cd745d5765dd785e57a31c713157b8180035ddf5c99471dac5f1686b5af6c1b16c9b36d5b62ac6d500c7274716dcc5814002f8ad80e0409c6d2b8bf, 0x788001e0fb1ec9442de200050131fb7f10c801e100205414d72ed686b1c777de013850784b97f1e2799e3795e4780004cc8247d341e0fb1ec94500e112e070004f144db814007e8e32de040442c0b533, 0x1e21d2051b4ec3880f4ce070648352ca81bd143dc791d92878c001d2051b4b481de0041e1389e247de3208b94784d1e4dd4ac6f7880047c82478794aca81bd483dc1778c00814ec1e1e23ec4b250ed, 0x3d0fb0647b3d5e3000783d4fc208924cde20006d78850131e17edfc8011645e01809e1001e21d2051b5e37920703c104d0b62c0821bd1e1e0794ade20010a39c0f4cc1920d4b2a06f450f71e4764a1e4, 0x7900f2ae084cde40000f5001920cf5484941e52a820001284f459fb7f200808007844e1404c7ecd91c071814ae78ce003d3350019049013201a78c0078de5478781e4fc78c0006483405e50010c45de2, 0x828002081a40609000b0388e8788108052a5013e23a01001e3785e42a06f2c0dc12a05429141c209388104cd3e0680d404c5065e400202068f71e4764a2090011e4cc79244fc8080078de1808ae380e7, 0x7860013cae3684d831fe1b8af81c0f4d082071007f8004a1291e20c001fb80200000457f0da13e0b0020a791e3784dc1284f145fb7f20180201001e478de12a06f2c0dc1284f145fb80609478781e4fc, 0x78c00785e382a011c60b7910c2d8104cd3e0680d484bd23de1001e18047182e0a791e37f8ab128ae3684d80082820833d4ec4847883128790001d88f4220c0011e528783d41c214b58000080471829e4, 0x374f7134837f8a8521e400017200b27f8001e5214ac831e1333809179000784ad1404f2f8dc1c46f3120b3684d78c79484833f8172f016529001b9e30010c2d8e73a00d1e13e421323e89205c7f1d527, 0x8000029ca81a1174b20b1ec6d4ade40004e1404c2ccd9430101c4c178c007ea04785e1001e12f8ad13c5078c741b4c6790e22d8e71e20747c922092b400a81bc1c520dd3dc17134b9784001e5e41bcb0, 0x10978de413850131fb3650c45c70248fb801fc78c0044d281d600000e22d892040be79000425e3388b6040ad13ce77920031201484f71bde300017035328040044c701c4dc374fd1b44b4547b1d529, 0x1b4ec2451f828f3201fe378bb0300f31a0700076378e5238854820a0020478e0729ca81a0454552a508f92387537a07001134a07681c0078d0924a0483128810004249229c68115154a8f923c7537a04, 0x239fb0012c4547582800484f71be07001e38120744c76474804d84c1be0a12c6e37604001361bc4c4547f4f502480701d0dc3e84a2507b42a0a00207811e3424a72a068115fc455424da0b2b04f14074, 0x20481de344c805211d780c1068ad13c5037074374fd12c75455e0001e344e0481c80475fd424711be0a2ac4b1b9fb524af834f6071e004201311e000075238e1834002ac4b1b9fb4ad41140913b4fb, 0x78de3001132011d1da0a78c0013c50371e1001fa78509780e32dc9f280112f8ad78e0343136505fd09c6d1780e315e000068088c478c0042604780a72a0687f12c4560b13c6d4ac7b380b42440f2f9e0, 0x1cdfa4246138de17f0513984a2cde31ba037ed412440f2fde3001134a2003d8fd1fc764c90c23e03001e12cd09370ae1300f78cab4d141065fb479fc00109455e37ee004a9e300092040c17ec0043136, 0x129fc4812c4a87f7ecf34307678c001d4f33e87f1ed4c458807f000780721cdfa4246138de12cd137f04a144e678c4c2c0dd0406e38a03812004a9e300091429341ec8548204000fc4a47680c0078072, 0x43070788e0048c032094034f52e0198380078de01cc727e86138c4a3704c431e2248e03f09182c00780721a2032dc2209cc5828001284536a03001e01cc727e909184e3784b378ca72a06811515390da, 0x810923f2040010c459e283c0078de01cc727e87981cfc20e044ce0e001e3780731c9fa82c7981cfc20c784ce02184e038c4a82c0082a0b83a0b001e3780731c9fa4cd3e5009d38de1128dc2b84e130da, 0x7e87981cfc20c788090a1e00078de01cc727ea0e83ca8810e31853e5009d810007e9e01c87378e0e83ca87844c2c0e27890a810dc144dd8407081000780727e9334f8eb034bd3148f04a072e81a84000, 0x2e2040010a4d0827880078de01cc727e9e22ac6e1e20f808b71304b37478000280a4c88080078de01cc727ea0b8110b1e20f788a138c4c370e8145e20020f2a10a4fde2274e238c4c7880078de01cc72, 0x82c002087b3d609000612854081000780737e8a71ba0438cb7186024f90c27a02001fa1e0a74a06e479e3780731c9e112cdd2bc4e1310c458824d149810c18188f049083847f1d4f6810002090182601, 0x1c8737e9e31e11e78a0438de14a9538090642c942fde5048b53584d145686b1f82e0da7986854c004a1141da0b001e37e878479e2780731ca024aa0438e0b45c4c370e8146020011e825162a12845075, 0x818945020f0420f000787e92a78d1e789e01c873808834060e2fc944d60654e0438de13dd3683c454a20c83c002e00d058de4c9fc1a20f0001207135838001e1e01c9fa13451394da1d4684a1e5001e0, 0x1ca0220cf74048282d5329d53001fa1e11e78e0220de01ccf71c90120a0b2a1361a1e24aa0438de154de5115fc83cac378ba0360881953000787e92a479e380883780733dc724048282ca84d9e2838bf, 0x8292a4a1e57f2022dc270a6061e0001284c37202000ab45d0c824754209e38c4a370e5139fc001fa1e153829282ad2a479e3780731c8833dc76831084d88e5006138c4a130dc794007e878479e378073, 0x4482f368ac0d4f53f03f2490247a01795fa000b630606320302b1e523c8e449e50013f4c80f058b34083d79400239e04fcbf251e30008e4fc0f048cc780002288c44d53001fa780721cde31e11e54cab, 0xcce27f0002a8782a113225151b854425fa1bce14482f364ac7f202249e423cbe0f532040c840816810001bca881cc1806020011e3f9007ec16319fc0006f2a0aa1e07215d0944c89151152ac6e78ce1, 0x23d3e820001bca82aa073060205ce25203d810001e0890bce8834304ca070e9fc001fa1bca82a87842513224544546e8108e781e34fd32164942d0cd47dfc0bce80e8303dde0000d92b03c05d1e7f0f7, 0x1e1e022d14224547f0d92b204820332f8f482e0c525e00020a428be3d20b8311f251120408f4fa0b0003c064b483000334ce06416405021d20b0020a05cb60f43347a0a001484c83d23ce282800389e4, 0x40be2b43283c00554be8480f36cbf0d613000be3d2114041a0f4b6848000f0192ba11000913d4bf3f01c0fc0f84155554008203384000370ae380e503c302f8fc2460f0008b2351582c007e86f2a0aa, 0x204841333f0910c8e083c008103c3703d0ccf781000404f50f4323720400113454897e8001bca82a8787e9e02ac6d83d0b23908151fc364ac84a10811e00020b168894208e4d54083e134448f304fc, 0x3911422e14001e01bca82a8782ac6d4aa0b7e92015e0f850d91c0543f4c0420e52c88f0311150155554001e0aa2a0ab7e8571bc6d7812a82e0f2b61382030850001bca82aa073041a4cd487ec3a38a13, 0x368ac0fc165260f001557806f2a0aa1e2081c857425137e8891506e3d8fd30092388330c0e6368ac0fc1652608001e01bca82a878822103f4741ba0f82e08001552a0aa1e0ad852130c2088200036454, 0x5cc1338920311282000058b50e43f369e00006f2a0aa1e1e0556084792a1b8f63f4c03ec7215d0944c891520f840ac84e0a55400369010f21300030388dd23c394ca10000b339a0f0c0b03881083c00, 0x83c914449280a02000782a8a854d552f60815d1d4a06f4cd3e8100c3650b4486e035022d83a83c0005cb6304330e8d9828002a0782a9535551d4a06f425137e889150ab1b8bd4a491429344fc5978102, 0x2a0aa54d55475281be021c05440900421142ac6d4d6042b41a2d8c80e80c2ca02000788208b15ca82a9535551d4a06f2f60a4085a1d06e808fa481352d4940d4e0808001e0aa2a153554bd8208b4a0fa, 0x8585a1d1e04046f0020a3dc1683cc836433389e40353e85800808788208b15ca82a9535551d4a06f1c0544506d83cb239416850af0d43f3d615000f630016850000e4dd36c3a0ccf783c001e20822c57, 0x828002bc6f1e0c833873236024586d82000364da0d4f50fc3c402020005b228c83781703536780000586f1e05a1d06e2d5e045c393d48a230da39032554001e0aa2a06f54d554a11d8205780a152f60a, 0xf4ad36c2f4b0ab29d165245906606828001bd0c3cc788200d23cb681cc11ccd93f83d820004c8de29c8945e080006f1e016556142bc397810c8201703607378922251729e0a4f955000781adff80859, 0x450043c4040003f070b4858003fcdc0fe15001553cc6f1e10c8220a0353229d172248d43dff4586d3fe154b0920c133438e70f0570fcdb820000bcaf070bf2509150215000f31bc782d83081cc11ccfe, 0x85c001e2082308a16d553cc6f0103081cc13f42f2be151c86b3f153424a72460b43c0d03142010003f8db0f615000788208c2285b554f31bcb03742f302151646d42a1647c914390937c0d0303250954, 0x643f2b9550006f1e1550105a1d06e3fd1716c8c4546b3fa042b4e60643f2b804001551e20816c8a2300439217860591b4e50fc3247c04000da3fc3f86000378782bcdd030333860723615394720c8fc, 0x52e1586000820af058041bc783fc1c818ae85c571ad094783c2cc1a04136860002f8f436e1185c000106f1e05a1d06e45c5b2288c4546b2f8f4554b539816844ff82000554ff404397f8e42c03d55400, 0x4822188661a010008683f2b8da07039300f30be1a000f53fc39850da0d61a0006f1e0591b472458fb2f8f43e48a2302f390e58303547e19002080106f1e0af05a181646d1c9162f8f436c5b830dd, 0x5020b2241243e1b0003a2d8e806810235337fdff000dd4043a868001bc781646d1c91616cdd0c2070ea1586400010ac2f46f1e02f0e4c0820591b4728591652cfe3105b068fd2c03086000314ff07208, 0x451550006f1e0042b208168741b90b3151716c8a230ca4546b2a6182d439554fe010000481c4d218000042b0bd1e2182be19316080721a16e1b1ce080006f430ac2f478311ff81d4b0c08f790a92ace8, 0x23c0d305e0000781bc041c07115068422082c9e04508b235138406b84000475490fcae070c0320c62380d4414103e1000016780c84300d780000e51d0bcfd8403054cdc2a43f5260800078150681646d, 0x555e0376082a55344d0c15cdb84833810c15200d83cb20100001070555e02bc7815068420714508b23513384e61ae18030bf2b8b20ca175261a820001e00415068420711c06f820b27811d840a954d0c, 0x390107fe0a7fc0036c3d2d8e70683c2f8f50ca120010854d132391715d28168db2be04030712f61000057230db0f4b639c1a0f0be3d43283c0045d1523208000af2d45a780001bc78010681c07115108, 0x2440c4fde30006f1e0a92ae087fc897fc001e0042a4ab52a0b1bd4c8205a83d35482101a1ff16cdd0f4b33901a0e8c13cc307fc001e06f2a4ab01120529358406882d4c8205a83d09432121ccdd0f4b3, 0x1003743d83c0078dff1e1e0010a71b908450f636d0022c8d3848e0311d2f4b23287186a11828007fc78780041bc8a224543a1163851722ca71b8e63d9e31ad000f60752c3385de30010978d284a4bd, 0x2c0078dff0106f1e20a5300b1688d36d1683c5b02c0053135481e045c5b230e683c70840f43f80b0e8337f8c102c0046106370f20c9573d4bf4acfa5620e23959511414380b02c000f6042c0be06a10, 0x1b5554590a3d90016c8a23102450a74d49447d062cce40682f2c0f30e86d0003c830b431a0e418000106f1e00b164741b472458db16d0283c0b00078780047fde302c571ad1329d204d60b42812250bf, 0x106f481355311716c8a555e30d4dc7fcf33683a7fc001b4041a070475000ea10391ff001293e86878c000bc8e379550000b0106f1e1164288a450a71a1204d4943e82f238de4180002c041bc7816474, 0x2dff29c6e010f640202441081bd34504192f8ad328928100d81c5b2d83d81000421554a4940d5342b819318ca03202000047fc6e400f61b40b3d4bf78c190bcbe2b6028107178c001e06d4188d22c0b, 0x235ff29c6e3d90078c35808ae22854430da7f0f92f6044fc0d2da074d0b3065060003d0ce0781c002509144204000781b50622c8d02dff29c6e010f640202440352ba042440f2fa02000781b50622c8d, 0x29c6e54d284090c24817305fc001204d60b78d060006d1ac7815c68151131a00002c041bc781b5062a4ab529204d60b532082255578cf52fcfa064712b6101b4000d494381e30006d02c041bc784188b, 0x4540b000781bc0402c6d1adfc1a0a7481358215522404001fc1a06d1ac7815d091cc7202c041bdfa44d532ac6e2250c3d9020bcac805e53051e24868000681b46b1e057424731c80b0106f3e8f32f506, 0x840d4306f000432c820379551b46e1688d394351251647c21290c8400731b400448ce0346e0005b220f74f48f1b40022889150812b020338214306815c843f86b00109330101a000481355295521089, 0x479e5400571ccca7ec78000701d0c53fc1209886429e50005b2308842515408201c074314ca4040f09886428780000b10c6b2c8de0806d3d85a1c0741bc5b230883912784c8f495360cc212c00b000ce, 0x32dff4d42642a0215c8440078001093280f808002381243dff00078168f62340b780204d54a238a543d025301216c21335fc0000b780780814a454841e00002de01e0e8384b20c0448210c484a528d33, 0x20845421230ce7f00021c2082d0b8211503021231f6334121e00002de01e0897f020529152100b0000b1e0893848a3a081151e02b03011208485e5854723fcc521826459fc0000b780781688d3d9fc, 0x21ca282d0b8211515c8c211333f8701c4542c8cb111ff790fd7fc008080b21ca22d60742d1515c843f870150c055555000431acb281c0002c87298782d5fc10c6b3786f16c883dd0123c744d8c808602, 0x2211e431fb5540032c120990a5540002ca22988753602555ff81ce17960a355685c97c651ac55d5856a0f56ccb574541ad5e57c0b0008b164e63fcf52b8710c8dd4051e0f60f0021809a0a001558080b, 0x2cbd150b21c4705560b32de5288a621d2442e08454121108c21111375334789278cfd554004094a295e50000b2f4542c8711c20737444554872350232c8809916554003855522c5921909398ca4043d, 0xd51f2911e4007215c7339102320fc0cc88034e2248007815502e0b7f0871694a79506210a52905b1cc7149909530f931892085113340f02c0002cbd1c071555e03020782de5288a621d2442de355400, 0x7e88452948288680015502c201e1355280c210a54554c16889085023785b110b602c00555e002c431acde2486f16c8c220e43dc682c0c80cc701d11e84c0b000211a1361a000379e021c5a234f639449, 0x1c0d640d686b1f81ac001ac0b54c89150813cd325206e2908e3fcc01d06f0000b1a06b44c89150814c948030a4385493fc49098592d06b0000b1a05722c84520a2205004510816826030b4384491ac00, 0x1c9051e02635568651ac55d5e5615d5695b02c00780c00bc780006b02c6815c8b21133520a22050032d1416870098b53104903ce01bc0002c68545e61ade01bd1315c8b211144cd48124a22d0e04000f, 0x16cdf2d8471a0002b15f02c591c90331068294a41ad4f7dcd508d4b090442d8b016c6b000a52914f7dcd508d14524811ac00400fe288680000b54c681ac6f44c8915081470bd2b15f520a4535493fc74, 0x218a6539f7350234281203d3b1ac002b15f2f40b1ad04314681cc6f248862994e3d9027dc2f220d4374230c116304241a0003fd0128c92000a5291011bc001acc502cc41a023210a52913452d0103c24, 0x484742d1609955000f52c90532e062b88b09032430df0410600023861493850b10d050000b1a05a1d0c51ac733102340cff4d0a20480f4413b2106b00086298a44281203d3b40c00315042b15f1bc92, 0x5f5a37b57f691ee601a57bd83699f0611a77c5856a1f2621aa7cd897d1fc110e83882f23cfd7b00045d16099fc00100408a57e8001ac541c47002c6f3d100288a621cf540488418ad3283222ce039cae, 0x1515515cca1c4721bcb21c00b288a621d0141488819060912343010441ec2388f3f505000a528d397b0001ac541c47002d55165fa299ec55400464cb2c907288876adf553505328d423168651ac77dec, 0x10c23451050008632ca41ac0b1a1001c457321023282422023459050000b1ac701c4545547215c6f329053d9ed218cb08d031ac003290608d340480f4eded000f532cae23435384e6250464d1060006b, 0x414001ade002cb2414c41e068300717e9021c85728cf5329064742310d344d494414001ac0b168701d0ff3149228c5b1ccce3102408d4b310002c86b7800b218a432d4e414701d0bd57d040bdf7480d4, 0x2c231ac2642c0c049f61e000318cc15c6b0000b1ade0414a22988731068300542c8784752410d0b78c9422c594d0ca418231a0001ac0b4148a22454338ac57c681d0c4410c5218a4539f73502309116, 0x2d55165ed16c8c2214b090b011c44391ee00116334247b400298a21a0ff81871085012210c034107b15500087298a21a0785253447cc4780c01ac352500f42d1010c8b39505002180810b3100021c68, 0x334db0904945d550000b1a0a6288ff81871405550920143155000b32b4577c0002b8b4165ef0010521ca6288685253447dee1ac2042c0c7bc912f8721ce0640421221177b80043939211ef000a628949, 0x434b728441385e7000a6289051c0743fd050000b1a087298a2415ee7bc467c15516c8c220f737ce6391011247242df14d824320b0030444c905000107ecb03ec300d5247c40002def119f021d5516472, 0x60da67a98469d856a1866a9e80bc433010b171f1001ee2c4b7415ee001e7288412d4e1275f14348c414e6309ee0d03e48dee000a2010457b91d7c4000780c308b12c8317b800289327d8de79df901105, 0xb53840c7c40079ca22994d7b81e2d4417c48c38c9e2740e51d0b10d1d5242f124c01b0ff2b9eb0b1ea359e85a17277df87b8002d5ab460cc0b42c35d685c9946b1df5f5a37ddf85fda457d80695eb, 0x1e7228b7078e3289ee274ac42c537cc2d07ccc3dc791d8cf7b80014cc8304661d91d7cc000780e2d4e3105ee001e77b8b2619f1105f20782b361725f1946b1df5f5855fd846018379c002dcb1415f2, 0x7d9690008a104b7298a210d1d5242f1d8c034c6c07cff404535a80079c8a104b7078e3288a6535ee4c9f627ca104d3950d0b06cd65a1725f19477d695a96b5b16d5b96f5c1712b0b9198493011f0d569, 0x5a400108383dd6e000981d92c5b4003d4ae0d96c000e1228b7275f1434ac01053170c237438108f75ac002dca25a89d43404114c2474315a800289327d8452850d5a80079c8a2d4415a4e35a90b274a1, 0x2896a4752429ca82689c4a9232a4a552d6a000982656a29ca84b16a00099260a6289492aca95212a2949a4996a000a6289e722969078b7104e15a96b4c9f6284124340429ca83096c1896d3cc535b8dd, 0x73dc9739ca735cb7316b0016a298a22dc41308044356b3fc701c4dd404425a8001047418c727d8db2749e140ed5ac002996a4356b264907d89527d267b16a000a6289242689548df62949e4f16b000a6, 0x2749e039474f01f360c85a1725f19477dc87ddc9729cb731cd739cf7456f14cb20bdd25c0002b15f5bc005a17c651ac77dc873dc9739ca735cb7316e000d43602d5b4007402b361685c97c651ac77dc8, 0x301702841327d4579dd00acd85a1725f19477dc873dc9739ca735cb731700014d355685c97c651df721c9729cb731cd739cf745712c8b91d435491e70002f749710016921d6a078c0104e3288a6535f6, 0x23c303b5c80016921d6a078a22994d5ad6d651df6b1725f17d5fd8060d846156e745f75bc4138d70148b2749d35c5d4620666249d2794219c442c02d07cca344f71e5700016921c4138d6a078a22994d, 0x3a170000a22994d5a4875a81e5ad6d5a1725f1946b1df6b5d57dd6e6bdd65bdd16c1d76c5d86c9d96cdda6d5db6d9dc775702bc522c9b9749de6e066171c87241f2f0c11105d50969000f74846772400, 0x54e3434456e400289eb5a4a6535b35a81e07d6d2d9685c9ac77df86e16e6e5d10c1d26cc005a56a07cb630442110e34305d281ec6e4004c9ea7a1b80016921d706b4b11a1b30001e07cce6b4001044e, 0x796d5a1726b1df7e1b300169289b94c91d23c30389b9001b35a4a22994d6e4871a1702c41e5b4b55c8435b90b45dd119c4474971404e23008f189f66e4005a4a22994d5a81e5b5725b9d1748302d8e2, 0xd47b381cc000b52bc5272c006ccac2c9692896a21c682c4c2104773a11d0e042725ca00169288a6535b357db9350d50b16a21c685c0b16cc005c9f76e4005a4a27adb36e5c93dd326e071174e2138b1, 0x1901174604e4010005f4cc061a54b0180047cf51a45f4cdcf00094490f52385f4e5ce0010c3891211c944792600401000154493c285cd001b32c8ac7281e72c415b5ac298a221c5238cc01d5e749013, 0x3382d331b32c8ac72c41299ad734e322df64d0e01704942c06001cc7281e5a4ce0b4cc6ccb22b1cb104a66b5cd38c8b210b85b5df65168288c0318017d8e04445d0d4f74908f00400005ce42dcf0d4e7, 0x699ea69de86a0436a90b0bc5c301ca000701d0ff6cc00004a22994d0796b018005a4a6289b32b1ca731ad0040673401001cd199325245c1b1124045d7340042d17170624c90119dcd00001731ca07969, 0x5351c728de64d702c41e3382d0acd6649685c9946b1df6299162d906318f6358e078007281e2c441384e80304e2c9ca0011c288a6534b5338412c42d0acd62c9685c9946b1df68df76adf86915f695eb, 0x524b10816b53400298a2628ff6cd70005697d9344f06c0350b3380c62c00288a66cd705a5cd7d9344f05c1750b4046c628005a41e298a26b56a309701dd245c00021dad308b11f0420d8e75c000288a6, 0x310593351608401000065a8875a4a22c4c207970104773a0f3474387241e000065a88753569298a22d4ce105f22c46b02c54090ff165161e155001551e078000a2299b30054d628ff62c6242ce11b041, 0x3fc780000602c68004f67e9001c4a52914f4d11f52c944f41e57db9104b635c477c0df03c1e000210350810400378e4034472d81e000012105740006000a229969004065a8875355507905150783fd49, 0x4d4e148c6d1b400219164510a084ce33420838a20000b1a0013d8f31e11621d325248e291124000d23c6a30487000784586821c21338870000b1a02045c212d84411df03646a1c8c73fd0321c0016486, 0x524671b4000a96b21c001f8983cd1d19d211b4000041e2205b4081e0001e204891b41e0000602c680041e1cd0228c6d23516450212d84411ce4078001a0013d887150717e90215ca5289494d11f73a04, 0x1f4c2060ca32c2c1b400004f6078884086d228a62c4c20ec372c8de7c4a6000013d81e221021b48c228183282c06ccb400864d11f52e041a91e29800004885408c2286d308873282c354cb6e4865bd4b, 0x4f6408a622c863294b5242d110b62980021c2a0adc7360870006d004f628c81061022988b234863293447d4b06e044011e1a8c4000b24591432c670b8bd2bc2f29800078013d88a230884086d2988d, 0x5206d0014952c674140021cce0b8d53357271c865b93447dd1250e15c4352e4ff000c41b4013d8b2298a507d002d8ff2351645044298000054e2c8ce0b8d532d722196e4d1ce744e15c4ff000b23106d, 0x2980009a0e29800004a44001e3d8b4100b102c061c8462fce60d46d000013d81e1b4b1308371f49c2d4e147c861010a2d012078001b4013d8c421ca6224ff07c2d40950351b95bd05218a4459001a867, 0x4006b1f4c21a00b018731c90241c8828dd05b86d298b4818467c0df090104306b000af358232d0bf0d46d0001e004f61b4a62bc6b2c4c20dc6b0001e02c6b08c6b000a4004262994a3804608c407c0b1, 0x3d47a21069478c40006b078013d8b4298b1308518144f1f56c398691e884478a6000b40780102c06119f037ca67e90036c5b294493354c090a60000b004731c90231c8809010430a60001e004f62914e, 0x2c6d01800004f61cc72409071bca3539ce741355b8261b46d000b130837534000041e311003188408c0f425050002604935310002986b078c402c06118232cc060001e004f62c4c21460513c7d270e6, 0x1ac002188d22c1e004f6164f51b5ef118353986d000682188b0780108c26310b34d40c4e8a3205025313c16c47104b61b4002348b2bccc53423165ef3d4351ac00078013d86b29806380c42bd0553468, 0x3d4d0239896208a204e84e93217dfa400092941b484be0cc090002e0b0cc1ac0021c1806000004f60188b2346b02cb13094d3983e0d11e01800018862348b078013d86b1b4b13094d270e63d43e1a500]
private def c_0_1 : List Nat := [0x2d4e10b82a355685c9946b1c777d7d68db95fda45bd80695836998469d856a0092506d239aa298a528d1e6ac322e409001024f05d298006253a620811b400018b50a82e355c76e56f77d723841e004f6, 0xb449408b3384e81b5324748e23800724670cd0c2f8601b40001818078013d88b2360b1ac091246d024001b4b9204a61b40010c2f474a6001132c8431b4002348b398090240022c8d4690921806004f6, 0x5c9ac77db97e16e07c2d3a1d15216f409071b4b8024007add26e03072507000014002e074af124e0245cf41400018182382c1acca2248e00109024060601e004f62d0cb3548a2048971db9335155bc1f, 0x4f622c84539001a46d0b81d2bcce3d41f78d024ed121808e000182d0d5334bf314465a1726b1df7e16e07c2d0d4b8744e841c6d000060601e004092388c2114e5291e4cd052d0cb354cd1248122568, 0x3d8ca0b01b32d0021869418c5000090181807801228812248e1acd55a1726b1c777db97e16e5bdd1314e63a0462b8b91a507400a523800060013d9712e4460d4b32fc1b1a5003140022481228090181e, 0x5f5b97597f5bdd7601d860dd9611da615db621dc6245c4d466451de1b1dd28d014f45d02400004f60780606009238b23148b210cb4002e0742c1a4af3d42f0d5e333ce04ec9101800238090181807801, 0x6cd732d4e5a172651ac77dd55f5b9219d65fd6f75d8076183765847698576d8877189171354ec66779dd28d3d175017ec6c3d13417c09000182c8060048c22c8446ccb5382e0756d5a172651ac77dd5, 0xc9250d4943848f00009224812280600534525cd1981f480ff23800060d571db95bc092048a01801078863350a07c624f535199324745d23cf7078004d149188664d41e00018018012c809460ca0b42c, 0x5bc8f314863286c3fcae23c00198494c8e1170ff001354805c4e862250bf328001accd2d02d2cc4645466125323845c31400060092246b355c76e56f22801078bf2b88e218a423c8f0006b3350a0b4b3, 0x2e05c0c8e149435024004d520250ca00001539053fd20528463281d3346d0b4692b46d00135171203293a0b1ce2b4ca000b43802e075cd3381f41400350d50b0c5000092248122818018011acd571db9, 0x47c7c308686cc701d00b818a32049252c7316c41090ad38847078000180106009228812251c23c8b2114e315685c9946b1df755b97596f75d051b5d82390a7641d768cd079db0b4bf771dd3286677932, 0x428b41b4060047402e06238a4494910c9f037ded2306d00068019b328c8152d140848e000090188e2193447c7c1b4c27bc6d00009018b44286d47cbf100742c48e000940d49c384c21686d0000901886, 0x250bf2b83625000024c22c41e018011b135480625347d1b5f123cb43a8860ed3a250001004f4e8e62048b43c8f00098270d01b40002406078b41b51f2fc401d0b107800078b40246d2c4c20d86d0001e, 0x4593622088001f037c0f41400118237c094000060041e250701d00b169ef2fc46415b3290fe15ce60d4494801e00006250748180b079ef119f00905a1a00128c81531361240d2d50808105000092c4c2, 0x22000651ac77d7d6157f6118060d030020e080fe00086428a40185a02c701a01e3f857414883320e04820451322291644847034b622000018741c104004a4538687416e2190a02c1e40c0f361390900d, 0x1cc5b52c8e22d050c8472f8b609088000061d07041068221b3205861689216d1c40c014d11f3288e450d80808e000061d0704105a02c68078864288828c81618a245119230fe3300f439033602403536, 0x220da57c5a02c680780122c861e09228c8116d506e494360b62893452d0511c0b00023098b345c47288002502333026311174f041250004d14b4144111ce22500002c061d070078942213447db3248a3, 0x210000240b308b1078011e0844954d1f4b5384121e0000d07a2ccdf03c840000902cb1078840f8df2cc0f1e00007806004701d0883695f02ce023868310d671db902c0008c0f4cd0921068000061c074, 0x5c9c75b88420488238b21a1cb38051204000240b2c4882c8b82285039c4f238000240b308b10ec31745d2220005c97c40dc75b9d0618812040077dac71d7c651685c9735d1755d9775e1795e9b95ed6f, 0x3d46c4820b534231a4e62f834018001e068428680000902cc22c41e018011a0c4098e04d5201447d2608f7c45c2f4680000902cc22c41e01801204d61a0e0100510d8b53d47d1b1201a0000240b2c41e, 0x2c000240b2801e0ed3a4e4a4024003a8e913c1e0000b4f0403b0ea1380b000a31093a3b04002c000049d278094f4a5024000053b2813d108ec3b45102400004060241e02cb1308781a08b234861f134, 0x1a000018010250d010ab128a94814a02ca5100c253029130bb108000102730840000a92ac0102c98100a54a14c2a00b000060049c26c4002cab4349624d3b10000294a4498400000600535528962a50d, 0x60c55c9df71d946b1685f1ba6edbc6f5be6fdc0704e3290a54f09e708152801b210014d54c050681e1c33a8e9118680008477d7219c6f2c00811cad1e00029401531094f9c919de51bc58154ce2f879, 0x2913c278a04e98970988689a11a0783a8791253e72c660b8143d8e11d47b34068000ea3a4461e400315df5f1ac71d68651726559665d996699b6719d211c367c431999e72cf61d4143847800006108b7, 0x6e9bb6f1bd6f9bf701c121103625c2621a220478681a121800315725f10321189620ea2e0490c9cb0b814340e11d48100006108b7060c55c9df71d946b1685f1ba6edbc6f5be6fdc07048440ce3004a5, 0x23800018422dce31a133044a04780152818314845c9c75b8663d8862753d28c1f744882c8b82382e321f319d0c238002c8b912432834d02380010dd22bce17202e1ecd2220003157277dc7651ac5a17c, 0x6f9bf701c16e48440ce3625c26208f581c37116271564718a3724301d8b6388150c0003a879118112e08f00068018422dc18314845c96877dac7e0e30054a4cca0239e8520a34f414275087a5cb3a849, 0x5c97c651ac71ddf7556e211d675dd8765da76ddc1a08e0c09d279354ed3d044a307dd1774882c8b8118b93b02e11df34306800135778663d88822000018422dc183157277dc7651ac5a17c6e9bb6f1bd, 0x4a127d3b2953d278063a43e118b7060132e492000014eca5541450188e2dc3e134eb23c007a4014d418315685c97c77df840c846e5e86256019843621623d8e1590752380001801108b738c1831568, 0x434e3294a40f81b52cb82a03b5247b000060046838d0d010ab128a94814a02ca5100c253029130bb1a0001a006004a127d354eca54f49e23cde3a4920f93e2dc1804cac2e466124f6384751ecd01a000, 0x26c9949529270a2000a52914b250000190d010011ecc2250a52914b47ca82689c4a1272647b000015291e29c9a26d484a4a326127250000190d38c01060c52107b528a70a04b521cb0ecb21ec0006006, 0x2f87b4253e154671bc94000471a8b01ec00018e3434041ec482a954288c206025314b85a1726b1f8210450edb87ac3b000064347b2a894004a228cc848c9a26d2b28800264984ad25268c80014c484a7, 0x11cd03887628800314845c97c40d89621cb2894c198783d9023a8530d4ce340751e00019cb011ca23a4a2000431114c288001a03b01801294a42513447ca127d3d2788f3a43e2dc1806c13054ac2e432, 0x538680ec0650d3b4e5337b0a14d13f024b706014074c55a1725f19477dba65503211bb65989725bc65d886f599689cb6f99a685bf66dc0671c1675c21e0155046740866480a267c2f67878000ea3a435, 0x5c97c40c846e58919d88328ea2e03511d4a478660c833408d207c350001831484004e22c01f4f5c9408141d86672cd0480350d400060c52106758044588e22c16407c76724ca0009f281412880000494, 0x315685c97c651df7556e211d6745d7761d9769db771dd220b22e0ca52047388b014c350006619d002c0c11ec33478ca0009d2793b5049f1e00000494538680ec061e09f280a24d13f024b706011074c5, 0x4486198f60ec000c8302483000035018014283b2849f4eca52913d47c9e23cde3a43e2dc1806c13054ac2d0cd0c85333cc11d83200006004680ec94538352749e1e1354ed3d51c9f28c092dc180441f, 0x6c533342e0741372d3c380a01253e5306706c00060012c0c14086806c6f2e03306c00060c521052304320041b1bccf1b0764d4ce0506f0011e4cc33044b81a000060c521032004a528dec4794a4c89f, 0x6e5bb625bc621bd6f9bf701c17081b581c32396228414590e072c2f0152001400060c55c97c40c84625880c835004300ec1b0553d284144f0e072ca41254a06c000c018315725f10321189620320d401, 0x5f19477dd55b884759d175dd8765da76ddc77409779d2198f62bc750b8cb01400314842c8b814c46304680240001801014b7024a127d3b23ce90f805000320d401060c55a1725f1946b1c777dba40c84, 0x6217cdb024003142a0acd8018000040501400488f80100500001018350c80538d0d2ac4a480b402c40004000c835018010149d2793551d3d294a35393b27c42381112dc490601f044e13b4c55a172, 0x4a13e2685c3e81b000a92a8482e8190694b06c000140906036268b42b9281884836cdf1541800129340bf2a4624f8af030180000502d282a4484a4090d8ae0480f2e809000050d091024bf0480f2e80b, 0x2b4ba8385f3d41b00005060ed2a4484a4eb0d80f2b46017cdc06c000151d024180481b2bcbc2d533188a91212937c9c0d89a3701d4947f4205c034bd06000478f41a8564301d00005024122bcbc1881b, 0x270853d81b000053851d4a034269292ac4a4d4e01fc5844cdb1541b00005060ed3841b07d282a4484a4eb0d8b42b85817cdb060000149b0d09a3acd22fc1017cad07c000141806d280d09a3ad2903cab, 0x6c000141806c1f384ed2a448429294d0eb270362688537125180192f81f000053851d07cab2a44a4d528380ae1fc341611336c5507c000150a4a53427036214ae3d85807c00014e106ca9429294d058, 0x170dd0c000851f11602f0000507ca92a93f4a5410d8dc174842f40d030d807c000152826c34268fc4a4fa128ec175084f853180b62b41007c00014183b4e106c1f4a09b0d09a3f0eb3e860174db42052, 0x4c1292ac4a380ec82c324214459033589600d43b5f0c907c005695b0ec005715d578350015f210c95695b5715d5783300032210bd0340c360320005d170dd0c8000151d2a4aa4293f4a5412702f2f45d, 0x533cd126042000052649b33c40000050882e0a0301b52c26c28000050882e1b4284a8aa0952c33c990c000019725a1df6b1f8089e608800014042c4311384d114f2559575601806c1f0c12826c9a, 0x4a8450000526c9a1e8d33486b1f4300000509c2e0c09b268d209c00014272709a34cd1264254a0270000509c9926d294a0a909c00014d33489809d2909c00014220b4290a0401089a4acab09d2c1b429, 0x5c88409cde625870a0005f10309c000040511537018220a4842c8272a02872c2526c3034ce30dc25000050a4272a02829c221082c0946d4a825000010153707c220a427114a829ce30a0301082c0946d, 0x5264b61d4e91740d2f4760006079075000050e09b264e24d8303cd2320cdf2cce41a0530a46f0000526c99041360c01a48c68000050e09b389367f8800a4e4074830c0002c0c10e029000060940e, 0x4d8240852824400014924a528254245053f174940000519dc94d897248000149924121090214f93f27c91000be3d01923c00014be2b43423800014293dc2405cd42200047d3425486000052609c4a478, 0xd895504ec4fd46138903bd2847556245f8798b933c8f0906a0a49400005218881a89123cd7244000148e2189126c9a0d0934acdf09133065e2208a12d0eb1449100005218f423c1a354913e4943dc97, 0x211e62e48f1ec6a090f73f5fe148e7440a3244002f8d1154ae3d41c2092528c00014944ad29240314c93f4209f28d3e3a4f711c343889114c84250000152b4a4900c53e7f4e911ce228c00014865489a, 0x2651d290b605c402b010174e929000014994749b201fd3905d158f92900001491264944a4910000525c380d8953b0940000521878548942809e4f9434c93f420952852b4a4313a45013c343c491559f8, 0x100be3285f330003a8ec034ca0000101499474911153726d282a8480c1290d8780e0a452c762948e3ec8f364bb3141029000014e9170eb12d2a42caa149424b0b21740d0e0b0314001805637ca500005, 0x3ecf6300550711652ca4408001985c1490b3c40038936290e3000837f92329000004050e09b26478245284a51d4dc452a8480d83029029370cc3a40d2e4ac2c8c5374c03d84b8607f42c300000526c10, 0x10142940c682cc9b2f840289370e09905ca448d161548237104414000d84a47d04000050a4300e09b264e937ce3034ac2c9033c45137503000050e0dc0a4302e4ac2c8f1375020dd030000526c99, 0x140125d370e0762d8680344a3a4dc330fe00001014290c03826c993b95640ca24dca71a0402cce3034de4154b530fe058ba344371a0000149b2f8400c038264f348d897898717c27370d60d8fe2fcfe, 0x110c4dc9740c000140126c991bc973f9374a0302a4fe000010143826c9925cfe4dd033e4a50a4680344a80ce9330fe000053f9030a45d14cde40c000140125d373f838034de3a4531a04a370cc40c00, 0x80c038c00014017843813cca0ac9b25c0d33137010a7121065014d188dd41c001212a4f8a7418000040526c994a11d120174dd3625d05000ee558fe40c060940e210273798961cfe00001014b72c47e, 0x4a915000010150538c2b13c3826c994d897035373780429c485312a2714d41cf34905345ce72142b0007f058b541c00004057843813cca26c9941ce24d8e37f8f348c1a2f85f424484dca13b5420dc66, 0x38c2b05cf348c1a45524468750dc53344de0805d031420ac000149b265233cc384907514cde1751a3b51a0005c2bc12030d0468000140113c384307539c9720937424481d40001401270953453708048, 0x36056202140802644114160e3000053f82840c4f3bd560e02b2ecb62c09b2647514d280c18608c2609cd638c000143813c2b3bcbb0a4b65585337986174273b0d808012508750000513c3826c9932905, 0x4508038c00360d6034170401a4e47500005004282649b3f9030e04f0acb02d8e34dc484a0753e4da159091805f3b02b000050a1030e0fe0ac4f2ecb62c09b264974d8ec27ca13b5420dce3210f93ccda, 0x98784ac9a38d327f4162d9250f4d93a46038c00004050ac8448420804d70992b268783042827937010b10d84b369f138d4923c1c3d85845856180fe4244838c00364da160e01885f3acfe000780bd16, 0x360d6300900693924ca227d1e08c6c3a8bf0d8a20010c0ad2105c80360de0800c508c400005004840ad210a07538d2c2609c3cd2b05c1635d353100c258ea4dc04128b11d400014840ad2108201304d7, 0x4850c289fd40cf305cd73600c5082624529505370d84b368e328800004050ad21430a27f4982412c4dcab12d414ac36368e30306230103000ed140d93ac5f38c00004052102b484c43cc984b0a708137, 0x37c9d2407a15545324e50ed640d563584e30000528821244694a9281b09085132288000142934cd71a92a08026244a2000010142b484281d50c288b72c48a0105b379373049005cf31d400004052102b, 0x114d40cb10d0ba2bcee5589a26dcb37986170eb09cd8040ed1312b508ab414002f4b272d03000051444d328ec0a4b6294a5000010144d2b07521006144da3bd5655d580dc4c0e0504dd31364a224ce9, 0x2fd270641752115000510d8f52fc1c214b545800454bf03c194cd150006217ceb45400004052689b4dc04094b111498534af2d503414843ccfa36017161212a04c4a418128e041400004051149809537, 0x94b10d045364fe12c514b0da2a84c454ea3b00d3f8001885f501150000101537010252c434114d9414c02689b2d4fe129154acfe0000101537010252c504128b5414c026cd30d09a2a8a84550a16116, 0x3009b34c9a4dc04094b1114fe469cb3785c034ed1312b508ab3f80000405414c026cd326937010252c44512c514b0aa130ca4546242d401600f2d11a000bf3d40f065334540000405414c026cd34dc04, 0x2845f3f8e9031050000101537010252c43426c45414c03f8b22b0b872c5212c5142d2c2e45c2a8a84f8ea03cfe000010150511537010252c4343b95626cfe358ba6b1df7e04b7992c2a0fe0000101505, 0x4dce7240563cc293ddfe2940000405134ac1d4513690b468344a8aa4dd22238fb3d024160bb830232191a000012a9371ec69084914880000405134ac1d451368d92945f500aa1a8694dc292442146800, 0x54ac9a1e12134dcb344174501a47549214c83200052d2c5094d1700c2bd4e000051740d0a54c000010105e4dd4b00005130384b12200001014e313451368ac0dc9b0d0d92950517d1a3a4df12c55, 0x3ed045400f115522b0d936848418624a8a712d493847f0bce50bc0000405218454dd1f2689c31448141064a85c29c4b524e13b47f174b22c00d548002d0ae188583850b12d50000053247c3951b2294f, 0x2081a4253604152000010153447c862709a4dc450952f3ecbe3d0b1655045400f0bd2029d4954850364c50bc000152012ca703c1826527068d82d812200833ad1312152000010151f268be4d0864dc9c, 0x5680001406010b12381f0a5553d09b268f74acaa2a04c4cd48041fe3895500005018042c429239552a8a8068f72649b4a1550000607d522b419068d54d80d040e95540001406010b1120342f88f830d7, 0x1406010b107cf426c9a4acaa2a133520933f9000701635500000053d09b2692b2a93324cfe2a1291314a4004b568b2379f10315b400000140119c980c4de45090174854dd2012c4c3b55b00053148e8, 0x3d8e70d200208b50011444c8257400010b15344b4815b00006010b1130a807d5b360d6064d52d45132950534c02d40072cb5450852d400018042c44c2a01c354164c91d1740c388ed14c4b56d0b56c00, 0x3cb3158830a52505c1c524ad000050180407c2f2c5552b4ac3645013c3423cf935c98328fb5402f0000607d002d5522b41935c1a4d85d040e92b40001500018042c4aa2a04c2d55b57453568e8814db, 0x268d3348160714849883400002ac4b1e0ed2d45c32000014fb36c342d4000142b4842852cb14314e29cab12de6550785052b7c531268363bd5655d583200c51ced7e05053ceb6603b571976582f17cae, 0x55d585010b7e093324fe0ec165714802853148fd0280044ce520c0a4980a0005c030c0400000142207cb12614d1e018128ca320000154b2c54c3882914d13158c8400985341b2f00c2f000015204a89b, 0x851320842b4b0ad000053a829370623f49b330e941822000050285d170b9300fd8609b2a52a07c0052c222c41f530ad2a0aa130e22f0c8401473b4510284b0280001553545e64812a26c9a0d1313b956, 0x30d307c000144b088aa4a89a26d22480511341f3b0a13f812348b95400a2b41f0000512d22480511352c26c2b4a8ac1201f1bc220001f378ea2842214cb62b5501481245cfe2a92a07c003a8c0048b9, 0x1444d0dc842b0da1d4e3294224dcbc4689d284ea088002b4911b0fb850bc4c8bc00005240914a0692f00008021360ad0000538c3712c1f468220000512d221444d088aa4a89b0d01f2b0da365053a8ca, 0x3a89f254e9330ad2f13e370ae3d46a23ccc001204a90b1fc524c8fb0847b3300001401088511343707d004dcea284ca000050dc4b2a92a32000559ac71ddf09df85b98661de674189850f12940001401, 0x500437134513bc22294c823d3723c00014ca144373309e240ec2548f4812a42ce3059242161623c00344d8090e300005144cc278ec254900dcad2f128370ae3d46a23c8f00005328221444d0dcde, 0x15004a920300fb0708608c69100dc4b0674140001466300f60981c2190000005004221343723c2b4852c12d37330e3080663008f000054c91d240e3000050044b4dc221443785017198bb34c91098cc, 0x4c8a84b09926c2b33d2a2e40f120e923c000144d1448f2e4b2088374149138c42098c03446c08cdc4a053240e24f8a0108002e4b24812a1fc2342c420489d3a842000b92c900414f1148ea42ca141400, 0x321422a8c8000051344b2c92a42c531489b3f4c800005004221444d0dc424dc2512c1f56cc842d42408420000523c0a174b22e4291487f3f49926c381011d4a8dc040a8120a9408df40800014de3a87f, 0x2412305cb82c8242010c40400209024d9014f055254be3ed1f0906c4a90100083068e24304e140b805c214c91d241020005214cfd320000140108851134374dc2512c1f56d0b4088f3880a3201f0004b, 0x52400260a328c00278970c4ea254a3520b6158f420883498a30011a154f40688249948000ae3d419478230912b468002709a404561a90c404000a501404004051e3d1251551637038138503dcfc254ea, 0x2b8cf0f8c226031344ac174ea4190d254f5070824943e0002e054d143498120f84783e0f80008c1a4f921084672f54c000972809e479393d1251a855159214b0ae2d81733cbd52023255344fc1c198c0, 0x1404f28d490f8b6158833e52114c674203e0004f140a3524972809e0f8552f8f90692119c244f83e0004f140a35248225ca02788b2b8f5255344e94c0f8d105c1649c3e000be1545037056388602d873, 0xd04d24ce9278e22749037c9a26c22144374810b320b23948528d2416214308003d49c2692a48095218362b8232f8d14049e2803e4e8e90583133ca30005013c970f8c1370f7154be3d01a0f80025c9e, 0x388c2330b22e453400293dce37f81f000053081f10834134933a49e3889d37c9a26c22144ef0dca53e066244e31b0cc370ae3d52115901238cc000194cd3b0901c36101000c08502038cf80000507c42, 0x1b800014e31fcde39490215283d49a418000140112d3707c500e0221444d0dcb22e4b84009138c2608cc014842308ea4f89f330002789d448c200053200f710800014221444d0dc4226c3407c933a49e, 0x134b2390e53290b214a3162143f4e319cca0004e140e4390000040507c380884d144ef0dc4b4dccc328a53e066244e31b0ae098d634c2305cf7485274186e14cde24128268933d501330001b9124f8a0, 0x38c370000507c3825cdd3885308800004050dc4d1442207c38331204b1224dcca405061fc5238cfd19c1f0010b308a13a9060004214cc838cfd42cf1284ea404000040507c37331224dc384b12008851, 0x270961b4b83ac26068934ad1e090510005319d0c328000149138c261fcf6270961b4d2144510001605d3d144000141f72c372609c259351fce34901c2146d348b40844f508eb2804d000f63f52c1fc67, 0x4f9211a42423934000f63e1051fce34140001431581645890d0017c325060000507ccc3c9563a4eb0c5d2258f63e07f829d1355c75b9010004e140e933000014221341f72c517242032829374fd13850, 0x38496274a12d4f63f4533a11c13850330ea3b8e6281564451601c22000050881f72c8913451278a050ccc3c8dd5595714d582d8154043413d065643b0d50d07895415341e12b19c4d000262e4ae08201, 0x3f12a20c693d04d0000507c22148e12849d3a84f39836078a024c4d0a4f73f102154f4134000141f08852384a1274ea13ce60d81e28093258ca07491208f54986c155024a88e34823134000141f0884d, 0x2803613cee39956134990e06f3895a22829418a44f0512fc1c48125099e213400144074286c1a52a14400238f4091e24a86c144000141f08852384a1274ea13ce60d81e280932584d4450a108533fcf7, 0x24084d41b0000141f3a09b25cec13d16398553d0832093c144002789d3b44d0001f72c22148e1274a1051441344e434f23a0355595722958419590ec220000507dcb08852384142849d2581e3a893, 0x3d14820cb625000144224210f19858291203fc85250f514400015204b11619cdc3fc000149c258f54d485290000141f3c956088e12589d6250843c66480517252c19c290858809c6c3512a068934cc51, 0x135080c50f144af37467248a4258b53d8ff3b0e25043613d161586937c934a8f8828d0144000149625ca04b10e828552b9163fc000141f134e13b4972810e3ac3413c3e2712b25055290ae098a40008e, 0x4cc560a4dc05c696206c09c6c000051e0864ac6c1b0000846c354d44cc191b0000142207c4e13508144a13b4977249f3ac4f0d10e624f25583e2d0e7400834b1404e46722027295880f8000142207c4e, 0x3106c0000552c902751d50820198c02bd4d1b0000146708429144000142207c311384d62508144a127c95384ed438eb25c3413dc90f86c2d8e75209433c5505e094e43e0000507c4d438f2558834e4f4, 0x1b000014ac2f4310f8000141f0883e2c8de6189e2409d13438140e43b8eb5589309c6c244e34a0922206a2382408cd708800015214301720c2907492000220f8b26181f3784d140ee55827278281446c, 0x5856359098288bf3d41906400014222101f2409d134f31383814075364eb24c6c1a81d4a0e42b5074d41d000052741f134503ac9f24c22138d91d4902106a074564a1112b482154a307400014293dc17, 0x2288d43c9200005364f90c48c0008401856230d94183356456000050742213838140cc378753649327c6a3a946478360645644482154f522000015303b95655d58088d91d4840181f2cce6225060ec35, 0xcc19000050a4221d4d93a42124c9f244e33a86c0d8993e9281a42100005074222100607c883c8e23b55655c96285583b1460d84f158df398934bc8c249060cc3b378750d46a5851e58c195909906400, 0x1404f3b4ec2841d000050883e2100607cf00655655c97278a0561433a4df3ac3157c963cc354c46c0ec331591b4708d0640001419074222100607cf055957560210c44e3cce23b46c1f8962849b4bd46, 0x368a1254e14c0894183b0d56158d64260bc28940238b53d0241620c2ec8608c190000507c19140f2559575604d074a050c340883e210060c55f4b4350cc3b5f97f6058260d8461586228893a0210001f, 0x41c8049c210000101499260194dc4c07c1e035672d9072012707800004194dcaa2a1324f86c1801e00005324774611922c1d0000507c22210060f8190d05013c1d3c84d25ca05595750d58084de1d41e, 0x5603b6615c0d5975859658c210d0fe3641e3780c3b4eb104600a41e000010149806537114752a8a82111e4a8ab0bc1e44d5d45104154da08400004194dca81301f59566078e20853259c1e0000526498, 0x2ad2a0340000405064254dc04210c3114752a0aa54499261310741e4e01f130f26b9af6c1b16c9b46d5b66dced5180c3f8af34462369150d821000010149926131064254dc04210c307c451d44c3c957]
private def c_0_2 : List Nat := [0x64454dc1f1d44c2a0aa034184a01b268fe4a40c128ea030000040506537114752a0aa5441f130f209404210c3260994c41d6601e4e1ae65daf659b06c5b26d1b56d9b70840d0a4d303145180d90bc34, 0x52689b031294ac5105800004050301f064454dc0a379cb26099034a72ad324fc4285052384160492b54036034001304b3a01600001014992600c07c1911537028de72d204b016145320340000405, 0x47928144200ad2a7249c4ac4a3bcea55816048b42fcd282c1a418be01c5f4240b000e14d47f4920e214b405800004050301f064454dc0a379cb268343a416128ab3a80b385351487f36d2417e0e2b80b, 0x588f2700b0000101409064454dc1f4fd290609a0d8cc33cb903c0a00001014191153707c0c028de0340b2a8482a42b4ace9270364b0ea29c094c8e18505202400004050301f064454dc0a379cb0940b, 0x3b05d034000040502819114092b01f2c9cb4dc3613d043412b070381bd350c80c0000101419114092c8ac4dc0a2a0a702c3613d2b0e06f1a07614c0a0000101419114092b01f2c9cb4dcb93a81238535, 0xa4fd040c50280000419114092c8ac4dc1f0311d1e03010922480e81fc0c000010140a06445024b22b13707ca83c40c0349c2692a4b122120dd1bc5d0300001409064452e4ac07cb272d2b47c38838dd, 0x4752826c34108b80304c485174307f1754a0a41a030000040506445024ac474b24dc0a2a52826c42128ab02c1f06ce20c80c0000101419114092c8ac4dc0a030a7474780c1291089a33d282a8484305d, 0x2a4b902c0c2a0f1034ca4d90c0a4dd20050488b82701a4914a0700a00001014194dc0a128ab02c45024b22b00c3c4a907c5d0a4dd0e050724b8068104cc0d00001014194dc0a128ab02ca9114092c8ac, 0x50289926019114092c8ac07c5d3f452170e10340001409064452e40b028982b01f2c9cb3a932048e11487f3d80c000010140a26498065372a0a74b00b0000101419114092b01f2c9cb4dc0a128ab, 0x2c0f130aa035320313e1084f388b62e01002400014010653703c4c0289926045024b22b01f034e23b453170fd03400004050289926019114092b01f2c9cb4dd2c2ad2b0d8b90300d43141320123840f, 0x620140002505012000092c4b71501000005624de114972810e03015034d303c000182a5c8276200d00009014b12dc7002c0c000571e8fb02c00004094dc25010b1028000040506537114092b0b202899, 0x14c2e6f0b6349bd269be6fdc0705c2060b93a40319c474f803000054b1211243d2192500c03001c319c434b0180000572c10018250a82e054125c82725cd2304e125453148cd3d885050160013a6247f, 0x2c1524c9b424df3f52c1945b11ce202c002c4b703cfb4a8151ccfd25c7e3890c11c15000b12dc0f3ec57184df054001686442c0f0000503c1005806094155a1725f1946b1c777dba29497280c134dbb, 0x4491020c1500001024052c4044dc0b2dc951f00f3804903c000140900403210062c4b70113725ca002c653f46416874385103f08b2540f3804900c00014951f10a03c002dc0b1f49642c0b000b12dc0f, 0x5400024010140603cb1011372dc15059ef0601c300d33586416874469101e81500001024052c4044dc0b218f5098743001800001024052c4044dc0b1243f2181600009004b1011372dcf649c641693b, 0x1484018b12dc044dc0b03de0054f63e0d50981c2180100001011371905a384150000102405210062c4044dc0b03c15264bd3e8f81d00f00009004050180f2c4044dcb705493184fb1905a1d1123f05b, 0x3847f38dd1328fd2649b100d048dd2044952e4e90503c0300001403004713f49b3ec611c80c0a82e102060b40c00003004100310e0300002403005891c0b1019685c8272958872c52048e10100000409, 0x3403f25414030000140a300120b8065a003004a56257209d880111242c533f49926c40340fb0442d2551031c55428e01240c0000a0100c010000240500c01624af3d80c2c4060342a0b8125c9c709d6e, 0x5a0a56257209d88030520100d4810b0fc124e93c3388003c00198494fc0d00005028065a003004a577d7271d946b17c6e9bb6f1bd6f9bf701c17098909d88010c03d82e0307f38dc6329c53f5c4264b9, 0x5a003004a577d7271d946b17c6e9bb6f1bd6f9bf701c1708ec3a9c3198444b0180000a1491242c42198e3054000140a0196800c01295895c827621c76e499101643402d2540f3a960588140000300406, 0x28050500f3482d00c0101968295895c8276200c148040352042c3f048864993a344420e493388e91e43d4cc0f0000502803004065a0a56257209d88030520109a254180340f42c2d048d103c0003006, 0x100c0400b3790810c030000a0140400c01624065a17209ca56200c03c130b82c34440268930600d4803f219264e8420e4e23a4790f533030000280c0196800c01295895c82762014054a10600f03c00, 0x2409e0054b2c40e0197c77dc75a19468da4695a669da86a8b26ac042744d3843a4d93d4f04421514380cb0b82c33cba24c3c119330300002405028032780152cb1038902541334004000050280900c01, 0x651a3691a5699a76a1aa274b26ac0c0e40d4d40c000090140a00c902780152cb1038065f1df71d68651a3691a5699a76a1aa6ac9d0e53d0e8433b0492190a4a49a33d2504402208df034000240a01403, 0x2805219e20f0df03c00024050280c010032780152cb1019df5c80e274904810b508521fcc00dce30b89b100ca3ed2a48c110b4c7021e21ecdf034000240a0140400c902780152cb1038065f1df71d68, 0x2183f034000280403003278011487f3d811000090140a0340c010032409e0054b2c40e0197c77dc75a19468da4695a669da86a89d38dab19900328b9340fd2684048c110b4b003c493ac3d0f13c01000, 0x25804000010149800c000140902803278902740151d4b2c406039685c97c651c777d95659976659a66d9c6759e031a2011a167c1130842034402e42c004000280500c9e2740403011308804f4e103449, 0x5c9c75b80d0000c00c0902805219290fc077483910dd102c065c9c75b80700003004050280c1b486071292f4b23bc105580604c2c5f10a3a8402149e3c46b328c63f00701c00004052700c0000102805, 0x28bd1b407034b2040130b82c100cf2e093038492049e3b0153180838c7f108c201c0003010019df5c9c93283d3f13302008000040300342d401fc46490e02140e00003004090280574839744a602c06, 0x1b8d608c0d0000a0109e52d3d210173600b0000502809004070343921ca602c07000090300301c282c4b705808378e552c593e80d000090140103003028b71f4b10408a3e8c218cea0200000c0500404, 0x38282c4074d408125290800b37810210752b40800004024282c53503408080de02c0800004004074d443299e61e049034065a1726b1df7e00e0000900405028041e1352c4b71f5ef0980b4201022884, 0xc050100a004081b4bd01d352c81004c2c100cf2e0934ec0b1080d278ea2040f02c00010e24f43d0340003003028e3491c90f03d3a8ec2780b0000a00c09038282c4083cc10178de020000100903003, 0x180002c092dc0900008014011f40b00007010e10200000c05004040240a01d35020bd1b40b10ca61e0490349e52d3d2c43a04cec01c0000c0401d3502c43020bd7a5087a010019685c9ac77df803400, 0xb00da90300002c1003da802c0002c0e035a702c000300602da602c000300f041a5030000197c04000019df03c000300d039a4030000196803800019c7034000180b68c0c0000c00d2e02c0002406, 0x440b6ac0b0000b030036a80b0000f01c0c00d03044000180a01c4d040000181062406000110180c62006000060482701800019720480003c07041cb044000188404000004090b80f0000c004051b401, 0x1400004090281300400048040193d0100003c034cc03000030140a24c030001500c0c33c03000140400711c0f0001501c0f2e807000010242c05400048064d814000060289e018000401102c3a04800, 0xc010440e0340501c0b0080100004004e000400010050208501000048060053c]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2
private theorem chk_0 : checkSymLeaf 480904 2038432 autsM_0 autsA_0 autsB_0 specs_0 [] 10 10 1023 63 1145 61 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 2038432 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5],[0,2,4,1,3,5,6],[0,2,4,1,3,6,5],[0,3,1,4,2,5,6],[0,3,1,4,2,6,5],[0,3,4,1,2,5,6],[0,3,4,1,2,6,5],[0,4,2,3,1,5,6],[0,4,2,3,1,6,5],[0,4,3,2,1,5,6],[0,4,3,2,1,6,5]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 1013920) = true := by decide
private def ptags_1 : List Nat := [0x23063000130630000b06300007063, 0x25063000150630000d06300043063, 0x49063000290630001906300045063, 0x1c063000610630005106300031063, 0x38063000640630004c0630002c063, 0x456710004547100006806300058063, 0x45e7100045c7100045a71000458710, 0x458810004568100045481000460710, 0x4608100045e8100045c8100045a810, 0x45a910004589100045691000454910, 0x45cb10004609100045e9100045c910, 0x45cd1000460c100045ec1000460b10, 0x5eb210005ab2100045ee1000460d10, 0x45661800454618005e9310005a9310, 0x45e6180045c6180045a61800458618, 0x458818004568180045481800460618, 0x4608180045e8180045c8180045a818, 0x45a918004589180045691800454918, 0x45ea18004609180045e9180045c918, 0x460c180045ec1800460b180045cb18, 0x4545200045ee1800460d180045cd18, 0x45c5200045a5200045852000456520, 0x45672000454720004605200045e520, 0x45e7200045c7200045a72000458720, 0x458920004569200045492000460720, 0x4609200045e9200045c9200045a920, 0x460b200045cb200045ea200045aa20, 0x460d200045cd2000460c200045ec20, 0x45862800456628004546280045ee20, 0x4606280045e6280045c6280045a628, 0x45a828004588280045682800454828, 0x45ea28004608280045e8280045c828, 0x460c280045ec2800460b280045cb28, 0x4547300045ee2800460d280045cd28, 0x45c7300045a7300045873000456730, 0x45ea300045aa30004607300045e730, 0x460c300045ec3000460b300045cb30, 0x45aa380045ee3000460d300045cd30, 0x45ec3800460b380045cb380045ea38, 0x45ee3800460d380045cd3800460c38, 0x460b400045cb400045ea400045aa40, 0x460d400045cd4000460c400045ec40, 0x45cb480045ea480045aa480045ee40, 0x45cd4800460c480045ec4800460b48, 0xa4a220109ca22010045ee4800460d48, 0x5a883110bda22010ad222010ace2201, 0x6ac8311062c83110828831107288311, 0x7b483110730831106b0831107ac8311, 0x628a31105a8a311083c831108388311, 0x7aca311062ca3110828a3110728a311, 0x838a31107b4a3110730a31106b0a311, 0x628c41105a8c41108394311083ca311, 0x6acc411062cc4110828c4110728c411, 0x7b4c4110730c41106b0c41107acc411, 0x7b5641108394411083cc4110838c411, 0x6b165110839451107314511062d4511, 0x6b1661108394611062d461107b56511, 0x839441907314419062d441907b56611, 0x628e51905a8e51907b5641906b16419, 0x7ace51906ace519062ce5190728e519, 0x838e51907b4e5190730e51906b0e519, 0x62d471907b5651908394519083ce519, 0x7b5671906b167190839471907314719, 0x8290621072906210629062105a90621, 0x6b1062107ad062106ad0621062d0621, 0x83d06210839062107b5062107310621, 0x7b5662106b1662108394621062d4621, 0x6b168210839482107314821062d4821, 0x72927290629272905a9272907b56821, 0x6b1272907ad272906ad2729062d2729, 0x83d27290839272907b5272907312729, 0x7b5672906b1672908394729062d4729, 0x7b5692906b1692908394929062d4929, 0x8292831072928310629283105a92831, 0x731283106b1283107ad2831062d2831, 0x62d4931083d28310839283107b52831, 0x7b5693106b169310839493107314931, 0x8292839072928390629283905a92839, 0x6b1283907ad283906ad2839062d2839, 0x83d28390839283907b5283907312839, 0x7b5683906b1683908394839062d4839, 0x114062d494106b1693908394939, 0x994000007740000055400000334, 0xffc00000ff400000dd400000bb4, 0x10440000102c0000102400001014, 0x1054]
private def c_1_0 : List Nat := [0x18d64014aa495e9c65a617aaf563852e9082ac23478778d3cc5452613d43b580052a9673a69ea91032188daa2d6d3087b580053a994aa498caa5c8b55c014ea652a92593019e3556, 0x4b396b63dae001845360d6c002c180c9cae500566b14aa495e9c65a617aaf56385369624168c5aae1491fa115a0056295492bd38cb4c2f558e14ba423478778d3ce402a2906184e1, 0x3f5745acd27149d55d00524d94a2d521b8bd189399b5d0053a9b4ca5d2a92702b994bd56acd703823154f95108472492d409a2b6b800acd2a9257a7196985eab1bce14ba4569b492, 0x15578c2683650148a888d78014ea6d329749af2252508522a2771131d78014ea6d2e935e4b42149039518ebc00a7536994ba4c1a18a831c22688e58d02bc00a49b2945aa6d208623, 0xa4168c26caed811a3c3bbd49c5275580014936538d15caf5369748afd803e3f6aaf5244a97d80014dae524d95fa71a2970388a4922a797cb96560002915111af8029d4da65243823, 0x53a9b4ca5d2a90ea1c0fc8d0388a34ee413e085e6cb458a9a93b0c3a8014ea6d32974aa43a87441244460c1f3d5851a77153c27c890d351d400a6d203e3f5ed84015ca652e9549, 0x18b01b85235bd60e786e0029d4ca5d2a9348af98caa5cb123478777845c9c2a610745a317ab850d5f00536975eb0a5a10da12588014d833604361005369748afba879084925a195f, 0x8e2090ce1b0002b94da5d22c15f2188db96218b01b03a6e00297486d3087b6200536b960afaa6947e11d20874ea652e928d4bb71843d2212e0f2e33370014da652e9549a4074482d, 0xa6d2aad3e3e58c014ea499e9860a5166c086b18685156b00029d4ca520ac6260c45ec60041219c363005829d4866d8c97600058299488e335369f27149f9630053a994a0e8ac5a31, 0x6e1c69c67a61829459a6d22c023193f13f64258acd0f560a18a28226bddf800a6d2a39403fd90014db008e9d4933d30c14a2cd22c64858bccf8868e26df9441fbf0014ea499e9860, 0xa6d2a93486a43042282c99e052d3d0fc862364430014ea499e9860a51669b4b9a58d63644da3a412f3e29289200053a994b45a7ec8ad58cd22e899a0029d4da606842289f5940149, 0x8024014ca5d2a903839a25d6080053e98180301c014fa709a9a1fa60784a179a818014ea6d32974aa4d20020603820135c6e180cefc1e10ecb202a9e8e72a1343074465e004014e, 0xa40de9817a70943c260904db901321766cec0004e9b4ca55269020201eda6ec2eb70014ca5d2a90393a229d8130053ea151a7528121040ab104ad9104800090904ea755aa0400152, 0x4dc78fb37a112488fa7e0029d4876c50931e0052a9672a40de9817a70969a1ea7d42a3492a9e9d9350c3f0121040a69049b8f3b0014ea484db94780991f800a7d36947aa49569672, 0xa58de9472043b29c25a687a92fc1318c8ceb9a04db901321766cfc005302f4e12d3ea15104841589a56a6e8b340053e9817a452c6f4a390229c25a687aa151a4cd4305c7e024209a, 0xa6d2e90381f91a4afc005302f4e12d343d4fa8546974aa4d206e72043b1f81f1fbacb8dc0484134a34da9284ec0053a98136e511a6270ccd9b800a753292642ecda8800a7d302f48, 0xa7d42a34b04842454544cd26800a7d42a21004bb29817a70969a1e9a269372551a928534005369535891ea8a00a7536994ba52b15b444649e647d3c48a4400a6d2a29373ed10014e, 0xf8fd47382f99a8e250bcde6e00a7d3a97485c1146ecf93a468e00a7d42a210a6a9012a3a40fc3f4ea652e930f309a270b81bb3dfe919c0029d4c1285e7138003b29817a70969a1e, 0x48a4a1535342b265140053ea151048429c25a605e714ba5524b05f33450e4fd44a452535992b62800a7536994931970d73551c3e7000a6d24d8a487c3c014fa8544134ea6d329348, 0x763f29817a5d2a9314932ecad3463950f4737ed1c014aa495a69340053a99493217627340053a9b4ba411c72409349800eca605e9c25a687a9f50a8d2e95490484268549bbf62889, 0xa6172a607a6879d8fca5d54ac74ae598014d683f83d5c00536954810100f6c7aa8029c25a7d24c74a2ad30b9530bd343d50a88242138aa002994aa4950b712a98000f4fa687a9c25, 0xa8840134ea652a92632a97271530b8029d4da60784a1703bb2280700452a9140053a9b4c138644136760000f4fa687a9c25763f29549a3956a926b331c0e00a70969f49a398e9455, 0x44a693625a249492377d30c9c1e00535474c4d26d4942128029f50a88401207a752e90262348986370f0002f4fa85442009a7532974aa4950e5377ea2522929aab15b320b8029f50, 0x52e95496938cb4766f894014da51e6903e03d3e963839a4524c3160b5c61e0053ea15104d36994ba55202e1e3d1cc248192d146e9a8f05c014fa8544200903d3a994ba407a8a18, 0x2c450001ea6d28f3481f01e9f4c0c0b05aeb269399c25005369479a40fa974c44524b607a78784acf2a9acd8c326939d01e005369479a40fa974c44524b607a78b05a251e9e18c25, 0xa7d42a210a4138124da7536994aa4950b6620b8f84a81413d9ec0003d3e9d4da652a93481f1e43c25619189a4e9118a249a4dbe84a00a652a93140dbb5f45830ba24400a552572c5, 0xa1000034fa452c7150a88242007a65299e373922245380053e904d0393a4522003d8034fa85442148270249b4d1fd2c714ea5524aa6b36095d0451bbea6c00a7525fb2531be80001, 0x2d8e0314e1307c0f50a8878589108344b0c54c05932a229cede0ab5720e42aa0053e926ba5162a1510f040594c0c5384d4d0f9e40ea14c1be74aaa137a42274c0029b4aa4958f710, 0x4ca4a8e3e3ca89701f134ed564a573c24283a38029899a5a22925b03d3e9d4da5400b461341ba752855c72807ea380148a686ce8014d6940049000052e994fa6d207d4a3c8211149, 0x2d2e8014da51e6974c4453932a29daad5d30909d2a800a6d28f3481f01e9f50a8d3297490416d10aaa951c2a6c16a49a4aa0053e974c44d28e7481c524b607a85469d4da90242815, 0xa8b5745539a098c3d27142ce5b44349cc6e5d002994909be0325db3406ce00a6d2a90403db12cc00a7d42a3520a8b42809a60629c26a687e9479a40f80f4955551d7122718974c6, 0x204b1a4005d53e902c03d347d4a3ca058a4da7126963b39d24ab50a8d30b6880f344205f6339a12390f0029d4ca5524c8562ec658c00a7d30314d0fd28f3481f01ea151a5d26a409, 0x852904094081e961e160b58adf3937c014da5d2a92553d1cdfac50053d742ca60629a1fa51e6903e03d42a34ea5d24aa7340b147642249343cd2080b504df0f0029d4da404ece47, 0x4841be25168b29a1f03d3a9748228ddf49248b8e120000d3e9818a709a925b3105ea61e7b000034fa8544121003d3697481c0fc9a4e7b4da702c16b7d9c251bbf59c0000d3ea151, 0xd3ea151048400f49160b5ed09359b1b6db000069f4c0c5343ecea85441210a5d29be2584cd9fa72443ae120000d3ea151080b4122c03d32974a49245c672440226c0000d3ea151, 0xa55259e6b7f9da1210271b1d10e0053690c673c3881090053e914e235347f4b1c532925b314d42f096e061b800a753292632e516120003d3e9d4da5d2a93482a9e8e6b895119ec00, 0x3b424204e363a1b800a7d209b50a881e9d4da652e95496e450362214c3910ed3b162441009cd9f2e72eb70014ea6d208e40964d8014e03d3e904d6e450534d11530362ca58e2a151, 0x1c1cd12f073800034fa85441349389aa9c67a618294590801e9b4ba40f08653262e458f612b7170632e45d7200a7d42a207a7536994ba552690381f935b854393f4d6b90d88852ff, 0x3019cd4b973bd8aadf67be46e7244489720003d2e90cf5c0ddf20000bb69f50a88242007a652e934812c5c305c678ddb8b87b0000f4fa752e93481318c8ccf5c0ddda00a652e9548, 0xa7d42a20908526945512b7e9d4ba41146e177d3d9ec00a5d3111492dd3ea15104841226b491b214f60053ea151080269b4951cde1e6b6f800034fa8544121003d3a994ba55269059, 0x7cae124911f1146e4c802f4d0329438c48e80036d9c01a7d42a2090801e9b4ba5524aa6b12bd986726fbfda2226f80297481dd369549a781ca87939245befd359b200e81eb7c0001, 0x4aa58741b71af062110036d9c01a7d42a2090853a9b4ca5d2a93485cba0a85b3105c7c2551020aa7a4084a071e468f1353b5e8a824005cb6d9c01a7d42a2090801e9d4da5d2690df, 0xa6d2e934800d3ea007a884012ce6d845bef95c249223e228de0068944c8482971804001208b6d9c01a7d42a2090801e9d4da652e9549a4150b6623485c7c2550820aa7a40c0a3c8f, 0x1e1dd2f65613cd643d25a165c10210480001a6a994b4ea652e95481d144a4418323478774bb083a2b7a824f0b2971f44410088029b4aa4080807b65040014ca5d00388db0824014e, 0xa75302e1c155942e00a78140431018c00348a69004004a5d24246f5fd6c763d6c85c014f02808634d10810074b0884a0cda4b048014f028086203185303401a6a98094ea5d2a908d, 0x96a38953fb10ac2e00a78140803a652e9548468f0ee976141c3a787aa840001a45348020a780c054aa495cdec95f9451e0000d229a401053c0802a5af874418335926690053c0802, 0xa5d269017309a0e0691823c764224cba7e942fb5c2e0000d229a401052a92105f9611e0000d3c0b4d5352080200200c054ea652e95490b9a4ae6537a3d921b110a4643a291054308, 0x258ad82b900006934c2ed38c94da531a7a7d50800034f025354b4a3d814054ea65243428b185cc85d371a4241c155942400a753295492b994bd1834800034f02d354c200180a9d4c, 0x6f800034ea6d32905027b05801d120aa80df005396148240069b4ca5d294e7c674f5e28c1ccb1b600a60693e9ea5a2e925ea753690a8539067ab22499852b90490c46c0670029d48, 0x9e460f8df00006926e36d30bb4a2b538c8b050b6d3cdb0036e914e24006974a6f8e526f1831d5b6006dd3850b1585209001a6d32974aa4a30bea00dcb0847d6fbc5947517419803c, 0x69d4932528ad4c2e9a4dc6da6d21b6236712050e36d8029b482188d80e3001a4034ca5b7d161a674adb093670000349371b6985da515a9c64a5b6dbe8b674ae0c936d8029b4a, 0x193a230c945a793e5104bc9725804800034ea6d3295483e2167c104f1258ce8000069aa652d20802034d3a994ba552490b0588a192753e2160d191e25cbe1b60040544204c1d1ce3, 0x33d208020a5af874412435a5a9308800034d6da9690401053a9264a515a985d349b8db4b0484592c03a9f0790604800034ea49929456a6174da6e6db8e9aa652d20802034d2c382a, 0x32d580a7008d369687419dd9d6245274482b841e12d1b95a314f2c090029e050200c0401a7536994aa49ed4a120485c22573297aac110053c094ea4806954d3da940a02018481217, 0x4685c014f01526985ea7194220400d369748151295c120b8e8832b9e2282400a780a934c2f538cb4a2b8440801a6b2de6214e4f02e00a7810074e590055d48250a80549a617a9457, 0x673c59219648002f4f0200a934c2f528af4e32d58066f029c022db00d369748238e4a04f34a713af39f21ceea853c220a78460ede8ce0053c0549a617a9c650253697481d1065b3e, 0xe04805492f528af4e32d580a70a6884632d6d259d000a7810034c64a70241701524bd4a2bb39e2ce0004a9e02a4d30bd4e32d28ae0400d9634c941b24014f01526985ea515c0217, 0x3281422dba6cf25a274aafe0a227b0029e0401d20054aa495c241700b39074c64871d0cb29815094b3a235405ea7196ac6f38045b74d5429e1105470f4ecf4540029e04a652d928d, 0x2f538ca5708806971a79ab8753c95a282e00a780a95492b810034ca40482ec90e33906e865aa09ef6090029e0401d20054aa495c241700b39074c64871d0cb29d2ce88d4e178df4e, 0xa7194220400d202e9c544f08e170053c0803a68495223a410c0549a617a9457a7196ac6f029c022db00d2d38a046cf2c42757874493f248a57ea80053c094aa6848fd482180a934c, 0xa5d25169e4fd867b64388a4d0b9540029e02a6886947ca410424050181022db00d3296cb0e0b9e6be458e5ac170053c0802a6d2a93482b84886233f05c822165848014f01526985e, 0xc8b950a0304f5b0665822d2adf829d02e00a781002120153443482081406116d85c9ebe17530334e13928a643a58f2947c53aa234f1581d27b2c462a0001208d3c0a040180a9d4c, 0x5f0e5ac959b35ccc170053c094aa585cef492c8050602a6884f948208480a0308b6e98c06c13d16be788642e00a780a9a21a410406a70901408116d8069d4ca5d2a92171e13d7c27, 0x1012981ca688e9c2ab280c64011705c240508b6e974aa42f8725027c1116954b1d5e73e439dd60b19b4bc84243fb3150000953c0a020181022db00d3a9b4ba4d214e411085c5c32, 0x1d4112893a622a94741cd38905228aa29b492c99ce32d5f90d521b14cf5e4af3b4b8487f66b2400170953c0a020181022db00d3a9b4ca5d20382e118aacaa81d121ad2d49aa0014f, 0x4524d922f13cf13c1a79360b07d4399e7b2d1490d82cd2d148014f0200696050100c22db0905e903a8224e94741c945514964b6060ca5f9619200a7814034b0100c08116d8482f48, 0x5912560f29e4b50e850d10d96e8000469e03a7536981b110a67ace00006974c45528e9481ca3076767932400a80b84a9e050100c08116d8069d4da652e9549a40e8a252244107274, 0x6c164cef62fb65d000a753295492d184d11c7b000034ba653c0a020181022db0905e088aa51d29ae88ccf4fae80053c0801a5814040308b6c24178224e988aa51d29039292a29d4d, 0xa652e9548820e4e88a49a5192e85f068503018bc67885432bd5cca9690892533f4b99a44430029e030280808116d8482f0464806969449d31154a3a2a29d491789d9ce850279be28, 0x6bb00e2e80053c054ba5218ea054b00d2b4c45949501202045b601a7526904757ab9e2be3a2110628180c5af568d160be6646c6db46174000a4a80b84a9e050100c08116d8069d4d, 0x674f160b11430078432993c952f78910fe74664b0fa960053c054ba5218ea5254048094965b00b2c00053c0602a5a192b4c4594950170901408116d8069d49a43a19d3c142f8724f, 0x1835ccd4a2c1d51628ab0c5514da41409f3661108b4cc54000034c4b064a412a7814040302045b7485f3009e120053c054ba5218ea054b00d2b4c459482e11020069d4da43a05e27, 0x14045e71a2504400a8a780e9d4900d2e9896450640a0202045b6864a84860d733528b0284e22c2f4da420cfcca9f1095d2c088029e03a7524034ba625914190280808116da192a12, 0x841d91c3d7a2180001a6272904f4c931f05200046914d1f87e934c2e528aa017731c321700046934c2e528ab4e3180690ee8a91c240000d3a994ba55229e02021490c8b3aa593812, 0x1d22ddea80052a9257a7196985eabd5a9b488b0988cd577870462a20cf92c0008d26985ca45347f4a2ad3894630093c2e838b948c14b3a1583f55218f0140c299ad46a0421b14905, 0x250049f49a6172945531d343e1743554ac7441c5c38c03a9f0af04430002349a51569c639238450c0005229c4a0093e9a43a58f02349a6172945531ca87e1741c5c38604325ac275, 0xa5d20864f252a070869da70a4ee2b1d0f6839c89d800a489adaf05111480001a4d28ac112ad38c7483e4909065142f9800000d2a9a7ba59d292563a9f0af043e0002348a5aa0714e, 0x6bafc76e800046926c16d899c0000d30249c54046925ca5154a4f0a718d00ab90b2c0001a75208eae0ba19500008d26985ca51569c63a6c5e767e430002349a61729455a718c034d, 0xa553423492e154a4f03f52cee5945538c748430a996e8204a5f00a071b2bf62ad32c0001a5d3115492e864234d35a45af05113e00001a5d30248aa49743211a515690c767038d62c, 0x82a3076767a1e1f40b4ab926628740002349a6172945500d3696524e25de0593f421f40008d24d812a6172945500d36960d05149969c523c0b2773f57e1096493a00001a604938a8, 0x358b1aebf1d85c0001a5d30248aa49743211a718e9b4823901d00c0703cd6f86587d47054ab926628740000348a69029c47a5d30248aa4974321131d28d89d283a0d6f89487d48a3, 0x7d07dbae2393880011a49ac034ba6049145d0cd28ab4e31d36903b48be88e4094be8001163afc58fa00044034d6b8885905aaba00001a5d30248aa49743211a515690e80bb1d960d, 0xafb880001a5520588126841960000d3a994932176721700046934c2e528aa01a68483217a801ea2e2a9050a4cb4e07de0dd40048001703806974c0922a925d0c8469455a69add091, 0xa7116a15103b3df4c50ad498a007e0058b5567d36994ba552522ff93a8cfa2286b458c5f628029d49330a5a2ff000069d4da5d252500341ba513a7d000034da48341c0a36a94dd58, 0x3922026fd7f87c7ef97d000034ea4c3652647f800034d10599fa00a6bf59e1f7d0000e01a7536994ba552690451bb143e260c3f66b47488b1fed193960be42630421ac5005229637, 0x9c065264098029b48628f80f4ba50e0e6aa5c2e0000700d3a9b4ca5d2a934862be8707344ae03e267f900f6e6771758a0000d3a994986990bb397f8018a0700d36994ba5521dafa, 0xbc54aacb7104ca85b314d1300000d3a9b4ca5d2a9007628f8f2b87684c3e185d07858258a0ec844926b491154688593013002e1da07a6d218a3ea51e5fa01a7532974967be5103f, 0x9769456a6d2080e24093534f262802914e235347e01a4d30bb4a2b1902f152015570e24093420f20dae80001a7532954909950b6629a2e00148a711a9a3f00d26985da5158c818, 0x535ab0311b3c0149a62e8b8b84c5229c46a68fe9638009918b29678341c0a36a4eb15e6ab140001a452e9a3fa711871493231652395d530bb4a2b2049a9a7933c0149a62e8b8b8, 0x32c8da400a452c714d1fd388c98a4d31745c68d28025d2b2689a6436b3d2729203c8fa584b9dc788d3713936a67ac1cf0d2002e0034ea49929b4b06838146d3733d275994d7d4ad1, 0x734a472f23ea167b23582600001a4d30bb4a2b538c94da408080f242c8dc02873001754ca452c714d1fd388c98a4971a29a26b1570012ed28ac6436b3d263c949014af269031d485, 0x32158ba98a78080604029b4dc696da954ce304868423018c60ea85830411a3c4b9089365630a8bec2838f4040000d26985da515a9c64a6d2e90381f91930ba2e2e18ad126a69a40b, 0x2030d82db100c0001a62729a9951504080000d382349a6172945541949e09ca69ecc61c6407e72270182932aaa080c0001a552ce9492b045226b1635c060000d3a9b4ca5d2a9348, 0xa718c034da5d20ac743da0c06381fca44e475745c388d95010140c269ad40a9272115ebf668a43a249f80c0001a520e9a7b29046934c2e1569c63a5bc1381c30235901f9cab8072a, 0x31804140c26938d805430a8ceae5930a2a1d120ad15294786c453f028002349361aca54c2e528ab4e318069b484e070c0a08ab084e475787448bf110a67e05001482349a61729455, 0x3c802a151048002804028000611a4d30b94e318069b4ba40e07e0504a191b2a52810080008d269455a718c034da5aad5d213c9ca4a0900046914d1fd2c70020194a934c2e528ab4e, 0x1526985ca51569c6300816a40906838a44e361e62a4754070c08d6125862d81d09d7c0500046921202d48120e365209c0d295347f4b1c538c601a622938a8434a4546752b0abf5a, 0xa4814d612a4136963801528aa01a7530622723afc362c18380ea85723c91431000482348029369a3fa58e00549a61729455a718c03150ca2a528f160c1c0e43a8c40011a452c2438, 0x3a524ac11a6170ab4e3180c161612815fc62a98140011a4d28aa040182c2c25a617297481b9c910dc758140011a4d28ab4e31d369748090e07e0518810161612b708a37928100011, 0x2e1569c63a4048748b4abbe0a3f114a5ae27028000a1208d24d601a5534087ba59d0ad4e31d3208a710c15ac8c13866673d5804800043e0469d4ca4994bd5709000034aa6810f74b, 0xa5010f74e3189e723f0f954a48317320280006850135209000034aa6810f74b3a524ac11a6170ab4e31d20d6051c3e122e88289d47390280008053e046926b00d2a9a7ba59d0ad4c, 0x2d98a260400044034ea6d2e9549a418c08743d8142483018502c381fca48eae6000c0005088102403a90241c01a520ca549a6170ab4b78070c08d643382c0008d229b49a61700219, 0xa58e0040300d3a994aa4b4e021816a94282a339299ac22d0500011a45388d4d1fd2c714c9dca91a1400046914d1fd2c70020180694743dc040a0000d2e988aa51d00611a75242654, 0xa55269009050540e130a150c439620dc7cfc048002348a58e00601a6d2a9352048389c14498588623b03545b6266968120008d229c46a68fe963801d265503338580011a413a9a3f, 0x584602a00a652e925e45869a82100044034817939ecc10a8002348a711a9a3fa58e00601a60244e19100ba73290c24c2ccf21850140eb00240011a484cd41400014061100d3a9b4b, 0xa49802871062fc58e5108e8eaf318800234826814054aa4afd945812800134d00d2d261654a96988aa40e4224d02d388c3f1c00e954913ce4309a67bca7a6033850e2290a8304285, 0x8d20124d02d388d4d1fd2c700300d3295491ca2926c90b10d4aa90a8943629163ca7acf409615c6018c5c9c9b4a3d9eb073f8540015a6d20034b498588639088249a380100e994a, 0x27d388e8334ba86200088069b4aa4d203e7a1fb1d76560b000234d81b543e150000c234da5d2a93481c0fc12593b9fa060900046914d1fd2c700201804124d0ac04408f698b01200, 0xa59de9a7e2c8545c118187e90161cb4cba83a711cf4b818830541c521ba108ea02b62a2b3c1401355438c9989a24a84560000d269803a552cef4d3f1642a2e08c0c3f480b0e5a65d, 0xa5520707344bbc8a0008d2e982b44d28e74d3f524b20141824074ea4190bab8770289e69750c4014aa69fa9677a4964061100d202b031707c2c3969ae0622b050ac0001a4d30074a, 0xa60ad134a39d34fc77a496402830480e9d48050388aee0ca702cbb130b6762a25589d47027000574aa69fa925901844034ea652e90471c9009eea2b994bc451d106564500046994b, 0x39a240cbb6398cf75c3154c0c00a7d2e9889a51ce9d4913019a0542d98a240600046974c15a26947300a0c1203a75369348189382680a3988111da98dc7c19134997631000c4234b, 0x43d34fc5901d204cbb279166cbd06108549d56941e9403f820002b08d2c6291a6226947300a0c074ea4d2026802d988111da98dd14ac034c40c00a7524c9482389e9b4ca5d2a9e38, 0x5358a5c6829000634ea4846954b159cc034c4517522090cba0cc5f0321e9a7e3b96690459b03084924e941e87f2d4209c0018d3a9211a552c567300d31145d4882432e83317d3806, 0x9b0a8644297890fecc030000c2b08d2c6291a521e988939d34fc77a496402830480e9d480c975149c74198104e0b2ee762c151295cca214b0a40c751bc1000088069d4da5d25242d, 0x1844034ea6d3206cf52898313915800034ba622a9474a40e4227344bb810000480c2201a7536994ba552690832c9dcfc2b39a2462874881810ee238e49e458a8304cac492b4a0bd, 0x6a1d45000088069d4ca4d20a06e56b043b64270000c09088069d4ca5d28e68973a703939640988a0008d2e9889a51cc03492b175dc32000240611a6d2e9069748e8830c8107c6200, 0xa652690472013e6ca321089524580ca5425f271b49c0008d384c01a4d30bb4a2b5208f4d2013c8a060480e970346af4544e140309c00a7532974aa4d219e8d1e1dc42df2419450f3, 0x8ba9819a4538954b1e045134aa69f484220828c0ca02a8314e9ea1954001100d2d24f617b68aa0000840120308d3a974aa4d2202642b1b652ca818985c3c5e9480003088069d4d, 0x301c4b20cb29f1c25500044034b17a49ecd92c800022ea606697481e045134d54d28fb4ea4954ae0c568bd24846d46cc2550052a9a7da41080222080454603a65254f11a1978ae00]
private def c_1_1 : List Nat := [0x74098e33b4e234ae0c492115e2d97b30882200046974c44d2a9a7da41080222082a5474e22928ab399da708a00a4538940919046974c44d28e74d548880c0300d244cbb0c8b9dc55, 0x16a7504cd9f92c9600a49c4061137ba8a400088b29818a7098034aa69ec0c09a4d222a5d4e23de053228009c0901844034ea6d32974aa4d2146423e889525239a24644513ab976ca, 0x1608a5801a5115021029d30314d3d8809c09a752e922a3392e325f2935c18a6370b60ec21e8f4014ca41453cfb2900290111600694810814e9aa5100880d4ea6524bad72f94818a6, 0xd3a9b4ca5d2a93482708a5820528587b555da04ba6d6340d345f5006c78105e948540c9da98dcad83d911c3d001380601a688a58200b294234ea652c4c181ecaa768d1e8029011, 0x44034ea652e9549492115e2d8db68c259000c8234aa59cc0601a7555772c1395c000300d3a932980990aa000480c2201a7536974aa4d20808f0819170323b0f49600030240611, 0x4844034ea6d32974aa41cd12322b8985859961ed1f1529a71ce57000469a0927088ae1fa7098654ba622694730300c0349a409d5ce88b960be714e0711aee3d964186f883a48259, 0xa40e4234ea6b1ddc274d4f5e47d2d000121100d3a9b4ca5d2a901f1306058591c9d114ee40841953913964001116530314e135343e03a5d2a924b2a9cd225709d4cc459000889c06, 0xa3c8361400324034b49d31154a3a52072060480c234ea6d24f47340b3de4ca3019c28714d09cb80c17bd928d90a000034ba622a9474a40e4074e10b7df6482e000034ba622a9474, 0x2d00028590480c2201a6d3295481010097555d86d02c625800b20901844034da5d2a90390a082aabb0b1ccb414000069b4ba49b54a93819680001a5d31154a3a520725904844b481, 0xa652e929a4617d4105780889863000469549a401c264c6195098002d12c280901844034ca5d2a92562eae1429a463b89c610012c2803088069d4da652e95493d1ce02645c2847a8c, 0x1124602d351938333d0a0000601a75204e470b13800092c968c6683092c280300d389c225dcb04e220000c234ea6d329549a401c26542d98987441f1a000612d12c2859030240611, 0x202c120800d2c189449819934c45528e811a753693480a108447a40c64bea01586ccef66cc1c482200006974c45528e9481c845dc184d5567a220000c2201a6d3296590a12cc263, 0x324c101d770618e2e6a980ce6d1883014224a3d85ec9388a5b208000241001a5a4c0c04a622a9474a40e4234ea6d24f42b3019cda31060284494413d99271248a572d98e0743a00, 0x2020160d00d2e988aa51d29039018469c1844a68431942bc6304811000080805834034ba622a9474a40e4234e56125611591a690af20e8000801a5d31154a3a520720308d3a9209, 0x5d311474a752045190da784939a329820b1971084400020201b4c08d283a8100d2ce88a8c86c447305d20734e13118b852080900001a5d31154a3a5207211a707444ee8a9183a00, 0x16d82c55d0e800234c0c5384c0900d2e953b4e235dd2a398200001a5d31154a3a5207211a7534080806874f481112b0922979041353902000080806846941d40d34f401a583d28c9, 0x109c01a7524c827a552ce9481c80c234c090255cbb040603a1d00006914b1cd28e94c4504424097753a92043209c06bb4993a9aa50e84c3c5ba08740011095344748218281d58, 0x298b0108111890560c28bedd25e158003a22648102201a7536974aa42bd288216cb99a4415800034e0209e954b3a00c23490384dbc5412000034ea4810c827a452c7249330a57e22, 0x408e10a218f890002b0e888034e0209e974c45528e9481c8444aee40b28480f05abd045228c6df69f110003a2202138034ea49904f4ba622a9474a40e40611a68240cae0a2eddc42, 0x5d935e4810384dba54120003a01a7524086413d2e988aa51d290390184456220d8b1764d79204480b0384dba54110003a11a5006914b1cd3114741106e9d49021904e03162ec9af2, 0x1385c0004018469748010e1a61d0000c2201a7532974aa4d207274450104e640e888309a5d8249a2579204480b428c1c00400074234a00d229639a6228e8224d53a92043209c0618, 0x30240601a6526901627b2038231139da6562e9b57024061a5d42b00044034ca49b936b9b20900011a6d2a2f3b3d088014ea49996411560181201a652e945539a2523170ba71d139, 0xa60649c1530088489a3b3c85e0c7b26d736406000074e109f1611a17800234ba601a9cac590891229a499a90490480c034da51e9475582958ba240608560df120009c11a6d28f41f, 0xa41242201a5042aa810a8029c29a499a9049590455806048069b4ba505c3e7a518ac5cc8278312232828300011a687c0609a51e80c01a72b1654824d24cc29158b9904c2790e963c, 0x51a9e862900011431911090014da5d2a92762c1f60a2200010061100d3a994ba4a2534d33217531555083016b010b7c2e0004844034ea55269049148311e100a9910245060029c29, 0x81a401000a7536994b94cc14aab9dca91a2f0053690142152c76019b0240611a753295499609cc84e5dc044c183995c2662a98ac0004088069d4da652e90eeaa91e2aac122313d2c, 0xeb1c8e04088a62a0b560202800a6d202842a58ec1203088069d499b020c8b8190f41000a6d202842a58ec0336018ac401652d28f60908d3a99495d898302c6b9c410ae229cc7a2f, 0x6aa242c0002044034ea6d32974aa40758e14090280c4f64070462a73d95c8e03a8500001a75203ac723d54080308d36994ba4850bad348ba0cc089602d46a737c4028000b8069d48, 0x1844034da5d2028200b020160c010e07f01010002c01a6850414c0cd384e0308d2c52894d08448df580300008060200001a6050320308d369748090281c09030b9903c2193e40ee, 0x10a6919439629c280001844040c5c006934c2ed38c94aa59ce9a7a09028da280a000234aa59ce9a7a0200c030169880180001844034ea652a92020384ca85b313744e19898080004, 0x8d32969a4617d3d0551a9e861400010061100d36994aa4d20040c2ea6170142038810810a82d8c9a0d94820020000c2202062e00349a61769c64a552ce74d3d010aa14042b01624, 0xa4d28ac0c02d34f604a752e90ef0b0e88248274ac2c00011f00349a51581805a69ee90efa19042c0001014034aa69ee92560200e994ba422c345e822f0821500006954d3dd24ac04, 0xd2694022b0300a04018469b4ca5d202812050380c1644b4c5cc81e10e40d50a000034aa6808f7492b0100611a75329608058502c8980a8c9d3d56199610599a5428000a808f801, 0x2830280709950b662618dc7d26762ec040000d2694022b0300b4d3d8100611a652e90140cb4d76890b0341e0b11245089d281f02ae87797ca2f40a0002201a65200c9c27b9c2c00, 0xfd2a96732a9000e03090281d5885ba4740e00010234e0109a9a1fa552ce65503825960d06000234c010629c26a687c07490996cc535a98780e0001844034ea6d32974aa4d200456, 0xf810034ba552690732a900f60c07190bae204204580b08124a519060000348a6810234e010983f4aa59ccaa401001c074907020580b478eca2d7749bc1c0000d229a0408d380426, 0xa75208e2507abd3a0e060129b4ba4a991e3b21125d13f2f8480002088b0194c0c5384c01a44544e4712bb820000604698020c5384c01a5524c8562ec541c000384698020c5384d4d, 0xc82c1c0c08d34041f0200e9d4ba4c0522e8331be5910538480001a601c1a100c808222c05838194d0f810074ea5d2690471284a022248b29d05137ba42400010440e0d160069819, 0xa129c83367481400020881c1a2ca709a9a1f02006994ba404032121c094aa4008000034c03834201901044580b070300803a6d2e9348091011e3b28ba1d26f090002401a601c1a10, 0xf80c0348a1105d2f72780c000e038469a020f8100601a5d2a920d0782c582d081ee0291490160ad9539c284050001c1a11a580e9a020f8101c01a5040f70148814174ea4d20cc6f, 0x1098300c028240c034e3c22e4a00800060504830234c010629c2600d222aee2380c000702014100a0604698020c5384d493e00cca5e8b00c000702014100a3e018120e060469a02, 0x801018d40200010056a010000802b602000060219808000300adc06000100468b65a8d8060000808040059ad06a365b8080148a65380211]
private def chunks_1 : List Nat := c_1_0 ++ c_1_1
private theorem chk_1 : checkSymLeaf 480904 1013920 autsM_0 autsA_0 autsB_1 specs_1 [] 9 9 511 63 490 47 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1013920 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_0 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,4,5,2,3,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 783988) = true := by decide
private def ptags_2 : List Nat := [0x5e471000524710004e4710005e2710, 0x568710005e6710005a671000526710, 0x5e2810005ea710005aa710005a8710, 0x5e6810005a6810005e4810004e4810, 0x5ea810005aa810005a881000568810, 0x5a691000526910004e4910005e2910, 0x5ea910005a891000568910005e6910, 0x5ab410005a9310005e721000527210, 0x4e4618005e2618005a261800562618, 0x5a661800526618005e461800524618, 0x5aa618005a861800568618005e6618, 0x5e2818005a281800562818005ea618, 0x5a681800526818005e481800524818, 0x5aa818005a881800568818005e6818, 0x5e2918005a291800562918005ea818, 0x5e6918005a6918005e491800524918, 0x5ea918005aa918005a891800568918, 0x5e721800527218005eb118005ab118, 0x5a252000562520005ab418005a9318, 0x526520005e452000524520005e2520, 0x5a852000568520005e6520005a6520, 0x5e4720005e2720005a272000562720, 0x5a872000568720005e6720005a6720, 0x5a292000562920005ea720005aa720, 0x5e6920005a692000526920005e2920, 0x5eb120005ab120005a892000568920, 0x562628005a9320005e722000527220, 0x5e462800524628005e2628005a2628, 0x5a862800568628005e6628005a6628, 0x5a282800562828005ea628005aa628, 0x526828005e4828004e4828005e2828, 0x5a882800568828005e6828005a6828, 0x5eb128005ab128005ea828005aa828, 0x562730005ab428005a9328005e7228, 0x524730004e4730005e2730005a2730, 0x568730005e6730005a6730005e4730, 0x5ab130005ea730005aa730005a8730, 0x5a9330005e723000527230005eb130, 0x527238005eb138005ab138005ab430, 0x5eb140005ab140005ab438005a9338, 0x5ab148005ab440005a9340005e7240, 0x5ab448005a9348005e7248005eb148, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xa9462010a1462010994620109146201, 0x9c46201094462010b9462010b146201, 0x89882010bd062010ac862010a446201, 0xb4882010b9882010b1882010a988201, 0x944a2010bd882010bd082010acc8201, 0xb48a2010ac8a2010a44a20109c4a201, 0x944c2010bd8a2010bd0a2010acca201, 0xac883010bd0c2010a44c20109c4c201, 0xbd883010bd083010acc83010b488301, 0xa9ca3010a1ca301099ca301091ca301, 0xb48a3010ac8a3010b9ca3010b1ca301, 0x944e3010bd8a3010bd0a3010acca301, 0xbd0e3010acce3010a44e30109c4e301, 0xa20c40109a0c4010920c4010bd8e301, 0xac8c4010ba0c4010b20c4010aa0c401, 0xbd8c4010bd0c4010accc4010b48c401, 0xbd104010acd04010b4904010ac90401, 0xb24e5010aa4e5010a24e5010bd90401, 0xbd0e5010acce5010ac8e5010ba4e501, 0xac925010a45250109c525010bd8e501, 0x8a506010bd925010bd125010acd2501, 0xb2506010aa5060109a5060109250601, 0xa45060109c50601094506010ba50601, 0xbd106010acd06010b4906010ac90601, 0xac926010a45260109c5260109452601, 0xbd926010bd126010acd26010b492601, 0xaa507010a25070109a5070108a50701, 0x9c50701094507010ba507010b250701, 0xbd107010acd07010ac907010a450701, 0xbd927010bd127010acd27010bd90701, 0xbd928010bd128010acd28010a452801, 0x34000000240000000c00000004, 0x840000006c0000005c00000044, 0x13c000001240000011400000094, 0x18400000174000001640000014c, 0x1c4000001ac000001a40000019c, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5e4000005dc000005bc000005ac, 0x6bc0000069c0000068400000674, 0x89c0000089400000774000006c4, 0x8c4000008bc000008ac000008a4, 0x904000008f4000008ec000008dc, 0x92c0000091c000009140000090c, 0xac400000abc00000ab400000994, 0xaf400000aec00000adc00000acc, 0xb3400000b2c00000b1400000b04, 0xbd400000bcc00000bc400000bb4, 0xc1c00000c1400000c0400000bec, 0xce400000cdc00000cd400000c2c, 0xde400000dd400000d0c00000cfc, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c]
private def c_2_0 : List Nat := [0x1f444f800a954daeac5c942a8e7181f248500002120ce9b002f6010a8026d42a1d4ac215008309a577c80400af5f88c1800b6d84020c8f00400611e0555e150050b0b86004b55385, 0xb7c31603626b91a8d32e35c011e1ca82dcf98446146384ac32de2a58391724d04b516a4cb680140a430509349e49485d4a3b0801ef1c41508011e1cca1ca60160e1d4d7000c23c3c, 0x4a23089c48009a6e5fe200152a9d5160f926c7904af1cad1b16d94182c22009b39d499c3801349e0524a43618428eda00302b9863b26ac2c20000c79416e7c8e5af61b6a51322c, 0x56af472e5160e1d58a00220dcbd5f852ea0000c79416e7ca928575968eede5572dd111705edc42972c55d0012da25163cf9119195b89520ecc0ae103199f424d221b2e93a04dd58a, 0x2fe1c003916ba60e5fb680002f98f20940d75a360296dc3ca314d7003e63ca4a10071144a2dd11107c5001f31e52508037454ac0c05526dd714146188026ce75261331666862e800, 0xc3e2f149a4f02924e290b0e1037262d71400a94a23cf9c5410f2b018397169093b90858b0054a26ce21021c98b0054a3cf952182c2206724133277529e547e07c058a84c5001d307, 0x24374e4cd18c2a160d188012a7616b6127525a4d890dd393319a1d281f1618a3c8fa4905188c40095a92f23c798235f141e083321697c5001f2848f1355ebf3cc12dad85a54aa754, 0x18abc9b44585165d542bcbe633299cd07c45729413472293ddce3a3f446251e531f00144583168a9a2b361f645032b8a000a92f0d0d85a36e6d35721a88ed21f0012b52661d85adb, 0xa92f2a676661f10b0516b6168dd49cd85248668759c9988b09da4e34acdce33920d46600683b4ceed001a09ed0888010aaf2693e88b02839a8b543d95e4ae517c140095a92f2a676, 0x3e000f895a90783aaf61b385a996eba8800f831f00095a925d981e578b452dd3e0012b525e1d86697381f19a1d622c49a26578cc0095a9338e04e5d8b44cdb3e00054256d9380095, 0x19a5d9a1e62134ecc758b2098d45f0b1b0939b1f314e443071ed001e8f40095a92f2a64d261f192cd590a5a82824ba97c7810551727c00256a4bc26e28f8cc382c58e26578703301, 0x5a8f40095a92f03cc5981f192cd5cacdeefb0e0691f1e93a70280e912700095a924e6ce4598025d2f3e0006695a92f0ec97383343cc458b1e603d103384ab9974bc7a004ad497870, 0x85a599c1f64130e2be1e802a5535c2aea830293ac66004a9d8663d16a71ba8518b6c4c3100548524866b6c3c706627000334ad4978761eb303ccd3932564c526a7092276a3389820, 0x1c812170a4b22d9cef91c6a4003201564ef33100c01525e0c4664e660797e682694960d2230cc003119a16a4bc1e8743ccf5f938d0525cb488c4e00216a4bc6213660eb3e1f8f2b8, 0xa992066eb1aadea83019802a4bc75afc6a0e0f3358ac93c8521496673bc404e339ade635002f95c2827002a4bc26ac08cdb888cc01525e0c50a332436daab1232c09aeb5f9f8f20e, 0x1880d094458516a846a30c28eeb849a0c349a552c64d224445634c01800a4647f0c801525e0c406336eac9ac4658135d6bf080e4f21e85b316e96458c9df228f955e6f13480c0152, 0x190006282799f98a1d0f33d8c73290026ad022b95a2561a802a4bc26d4d6154a2514f931994ce6832a351cc37ca4df6957ea5dff0181a66090aa67f0cc00c427aaa6a32005497953, 0xa22c28b54500d420f334bbda69924bc1ca561f001d752a9ac2a8a066b14fcf334bbda6271a80007525e54cd04da22c28b543e15e633299cd064338f0d4d4525013de63e3f114a0e5, 0x279a4a4f30a35d82a50c87a02c7428f8007982212a4bc3f284210a66b252cce86081444e2813050b529000038575420c050002bea4ef6989c8ecd5b8789e00188c9d60357d497953, 0x7389c0031193ac06afa954c7c3534bbda64f1509ea8ad66a80161003c8c4e0075abcc4356094828f31a802a5530f04198f37389140b7aa1880031193ac06afa92f07d30421e4f904, 0x1abad5e2414038d6e677a58480075abea4bc1ab34480e1419de2c10a0d400d4780a05000a9331542412002a41e0833154e7120d40031193ac06afa92f04e676a3c0922869b34d210, 0x1a800063257890621ea93307ad603bac20e78342c327958310f62731966502800351e02f4cbc9de691380062327580d5f52138d448cd0f041550b239e5a6b0621acf6d4790bc4800, 0x42d50f344625141c2735944acef6ca652c2f8700c0024188c9d60357d483c10660f5ac07142599cef0f815c8356a3c1804a471a5bad2299d5ecf82101401525e19cd6f3692806d0c, 0x120030c3101a500af0338855b515fbae894da2d39114fa154038a48c090018601a50624da1d129ab0a8d169c882bd3ea0618f46284a4028006352a9af0063257bac480566ac970ab, 0x6182a214a1b168d84458af563bc942f176179e16ad90501401861880d28057809161379c21099399d4ed10566c3ddb2f82180c018618815d603108910879b3b62ed66445dec564, 0x9da21b0f710814018610911b45778130acdf7c10c4200c3461f2432bbc098566c8840015c35452a94018840b44a6d169c88a7d4048eb5fbc0ce6056c60281c8e01401863095df224, 0x8137882320001d1ecd1a80230944cb3a2e1a568b15c1f64b34e23200211070318801962065338e628000570c0501a6936f97ea949904751e04e000ae1806944a81561379c1b2733a, 0x2b8d46883263edd43e3ec8c420075350703e006182adf21c21f0382b48d7c0f1a2e06800c30540a036c20c96ad1407064a45440a26731e80063857cc0c98324aa4db02d5b0d5f686, 0x9f09c0015c301406214cb384e3d2aa6d5af90d2962621000540a99670b04e751a09c01860a9315c200fb3592711a0002a036f8b4891781aa04e000ae180b303e00c4e3d108b5b4b6, 0x2880258f53013c00d700ad1b09b49d16c509a2282cf66b24de71399d4ec64991ec60c047003a97c131e8019d0c088c801860a816607c9bce2733a01886793d1397d4aa4190840104, 0x28a0e06df300b070ea290008e5223800a47641424a4006b804a4944a9b2314430515e05729001ae01a994496525694800013ba0e06601ea659d0c089480001a22c28b542ba7c9ea0, 0x570b0d800c305406f910816607c818c5ee938c26524ce8e8d0f02c862b46f36710c401867bc708e5231000a509410e4c47540c61d4602900206df300b070ea31001ae014a9d85b53, 0xacd6eb87d4b48616a23f0002accaf1f401860a8159d303e4de71399d4f27a271898006f91091d5b1c104d926ae7145c84470005406f949814d87b480a9c47b000559d170d9ec00be, 0x498c4bc6725afde00b4cad19c7b1640c6831006182a2102cc0f9379c4e6753c9e89cc431301ed5a479b265c4505f1f814786c9086f1b188030c15981f26f389ccea793d13d4ead57, 0x429780092161c5b247000570c05981f069379c4e6753c9e89cce4c303e13c9271140544a5a8803e1260ba0d642000540ace5c8a86800c30540b303e4de71399d4f27a271080df262, 0x9bce2733a9e4f44e31308840642361883e8366ae0e22c780a526da21001b2d4490b5e07100054d8051007d9ac923bc1265e310012ab416abdb45e809c90acd63878bc005306600c9, 0xb1510ef674220eccdfb2129c4d32e1c4017bc18f96184170f8017bc29dd09048cb691457758f8005230a0872711f0b0eadf160007d08300f80039410e102df388030c1502cc0f834, 0x163ac5adf1f0e084001f004a58575420c03e00004a52d54948000138984d0528f4b17a5752516c5443bd9c9a83b337ec84a9bce1bd393fcea573b538ca2c982900002f530474ad45, 0x248dda4e8359700015c31080b303e4de71399d4f27a271898442037bc71064b3bab464284c850a03d3f28cc0f47c170a4000ae180b303e4de71399d4f27a27189844203213de3883, 0x188002a059b38806717e9c8e400490297c7200618ce607c0296a4969384b2710024c16bf358030c15291080b303e4de71399d4f27a2701a0c96ad9b0a1c40b7ebf1240a399417cb5, 0x4192ceead820c9323d30159f042006182a3110814069a2aa6dfaad7cb6907367e219bb012010801860a8840b303e4de71399d00e793d138c4c24229171693635b69f872433760240, 0x15151a621006182a0501cc0f82118908682c4d26df2fd41930d8621007cc2cd64c108e787507c0015c310862210280def1c419de0824163ac5adf1f0e058000ae18622102909ef1c, 0x2d4c3eb0aa5128a03230b88ada6f95d36d48e084822a6f01d0e07002d9b01a20b790cfb6481c0e000ab195854150030c150fac00b53aa0ba894501919b49b8e0e88a576a37e26ff, 0x7a26d0125150002a1f01b1834ff8129462000ae180e1fa251560034321dbad85a26c54f91e101fc2c006182a070fd128a036d2d9361c6c21c4302540a8010343c098c1a108002b86, 0x6c470ea811ec94ac2a006180e2c18ab42468090002b86038b062ad0f97dfe655a1d58c05a9ac2a82a752f85e126a3d06012000570c0702d4c3eb0aa5128a672b2b4543018a1ca8d8, 0x182024834006182a05a987d6154a251406a018471b49b160030c1503816a61f585528945019a0aead6d0c0549a9b495f924400a80015c3016a61f585500744a295db430039a15a12, 0xae180e05a987d6154a2514242a160d15a672abd6389f090030c151a0a824070fd128af52b4963a9b303623887633fc22667a0d001860a8480b530fac2a944a280d3f1c4dcd9b4fc, 0x2a858602c6d2d9a85f17ba9331332bbda63524b8c2c00c30543f44a281d5a553419c24b002d4ea95501badea2f4fb7e385fbe562fb59bf56aff5dc01f702971333624bac10582c00, 0xc30542c1203816a61f585528945018c058da5b0c536210e36206735444c540000e14bea55251161451d26db0ad109da30944cb3a2e1a108030c1503816a61f58552894501ab4ce68, 0x10be5b4fd2b3a932ce08c913ae3931000a000ae180b530fac2a8076c072389f018582428155128a5775bd46a5671c99b31d1f8840015018142c121407c621c39be606215444c3800, 0x2db65f0ad300207ab91581c01860ad4d34556cbe24aad4fa8c6504aa490c0081eae45605000570c030fd128a1202a6936fd018030c1515058240702d4c3eb0aa5128a036c072389f, 0x5a8580186339815af838a79c412006195ab42581c0015c34780b45a24c0f9379c4e6753c9e89cc20792bd53c5d712b4e205006182b45a24c0f9379c4e6753c9e89d3ea390bd2189e, 0x50412a9565855eb35bae1f40e320a0592c9a8b335faf8b08600a000ad4d41545801e08120b0f42c000aa806553aa2c20956abd66b75c3ea6216a18fa31c41615b642c000a8c8142b, 0x4fa824a21006189a240f8030c15581307aae61851ea78518ca482b042e43800018560e20672622ccd0c06000130c47430000ae1aa67caa4c13ea0a24968a9a0b00007860ad4e0e05, 0xa201c169e053895cc3249a1c2d22d08400030ac1c0a16580700e050000c2b8683ac26f38264e47b3a10cf27a271207014180e0030c4d30be448000ae180707581307a9a0c0703f04, 0x269baeaeb108030c1502a6e8b44981f26f389ccea793d138849812028002b86018153745a201c17303e41c7a210c30cd04d5b0a09c4877340d42100618d0e16916850000ae193745, 0x518ca48901a0030a6774af546f49227810f8261518c08000f444ae7284c791dba0c40186369307a2c000570cb09bce00f399d4ed349b10bf4da4c1e8a80015c32c26f389ccea7655, 0x165128d47a40c4c11d94204c20c040501000758070a678f295ee084a97869361bc9078a2583ce544c203e0ac597082000eb4ac795e349b491c8a21bca9caa60ca4a2acd4b8dc009f, 0xc305454314dd16c544b181ec80bb3033116730ad940238483001860a8a86345b1512c60712030291e758f0dcda188030c2a4d1555a08188002a086cbe07783c227d4125040002b86, 0x2ad1677449d4e4544622b5046000acde702a0000c2b868388d61379c08459399d4ed349b7e88c00030ae180b07175daef78bc88d349b0408c01860ad16f544118000707028300a00, 0xa0663c370000f0c1511c1c0b5318ac20956abd66b75c3e99cd0341cbd5d6384bab99b0b078d0001501e18d06783814475318b5094e26996c6800175506200018570c0511af4ce68, 0x8b3364a191cabc3800018570c2383816a63158412ad57acd6eb87d1a2f464968b3346e3f2698448b61f0e61234000095e3f0005472eb130f96ee08f00880e1010004c8d700f8000b, 0x30131f037000f07d14534591e29708dc0015c300ccebd83814475318ac0989a4f029c4b5250d00186018560e0511d4c62b08255aaf59add70fa344d155361f5e87064d97c2587174, 0x303ddea61344263c5749d157b44059356c37000570c0383814475318ac038775027c55399d3d4cebd1a49536379e09e7a34003ac03857ba6d260ba2c1d5f441b93d3ea309c85869e, 0x1a0d9349b9281401860a80cd15318ac0eea04f8aa733a9e4f44f3f1b1844940848f998eca09a890ee70a3c6c0000e14a037964754a617bbd55e5d492797a0b923906c36000070aa4, 0xb45a84200c300cd0e95ea69361c0a05818081c8856c16006180615343a438a04d85a08b00f85800030aa6d34e95e8164b1e4fa8d4b7694c12ee1a062e4821c0000e0e05118713ea0, 0x154e42c00018570d45a2134d0e95ecc0f82a9ccea793d13a9549032608c732c098e15c2300618d02824341c058118000615c305a8b4426d88d0e902891b4f98cd8eca44b6598196b, 0xa259ecd641f2e5d84134b49dc29138030a9b05d1642c3a227898f8118002b86a2d12c5199f58eca2ab34e6d13ab4cf27a210000c2b86029a17ae90b516884d1082d6c23064ec8d3a, 0x5afd5f6d008680001c297d4aa47588d262d6c2b4ed0341a1e04c60d0040001c2a949e5f523ad7b874fa8c276e7a4ac342313a2aa76f28ae482d840a120623000070a5f5e86a8b62, 0x2d1688212fa9549875e8063d287ca80280ab72fd5f8861dbeda4c090040003c30540a212faf70f45a2058340c05d4e60bf579f07c0166579415cab56eaf590080007860b014bebd, 0x585513ea092c78ac617a81401860185403876c01d08833bbe5b4fd19294ac3d4c4599a400cb8d9606028030c0302858029a2aa6c38bd74a8028af1c83208a5524a00200018570c16, 0x1ba4d06775bd52e2f66c3d5c0f050030c03259ddd20600618061500d4db18702d16893003a1106773e3e5b4fd195594b57acd6eb87d4b4599a400cb8d9606028000615c361ea605, 0x820840cb0aad62b35aae9f4149f504963c567a9a17a0c4ba5a20ce088140186019a224ee3203001860a80e08e93402860af05b361e10050000786749a20e974b44dde65058030c15, 0x1e05800010ae180ad810d20104ba251e8c1200004061502b617ae90602024b04120dfa0800004061574af40ad89282102b07ea10240001e19d2bd2b2247a0c000070c030ab62a605, 0xc809965609bd40400064ec1000008570cd8028483408a2cee893a424e42c2a02800078600854258702b60ce682f92d6016a1479ea3c51a05a9247a08876535f3e18c090d001f2da, 0x151161452311462e5a995818d4340080001c300f0e0512009ee5f52af63c141cabc04000a80f0c24c38150883259ddf2da0b3f57aa51c8a9d7399d022a756abd66b75c3ea5d9b16, 0x21b641200c30042a085812dee68338080ada6a10c94b97234cca097c474f104371b5e0090008412be44a4626090005407860108706052311708e517159d2d43402000030ae180b87, 0x92858000300e1824f704ba404210295819044fa823cf5220cdb40c00054060974821600210a1106777ec101812000570c01042c004210299cd04b7b824891e7c9e6086e78625126d, 0x2800038601815d3073392de0d836b65f04302800078600afdd6145e81cce4b1cbc1eed43690df0050005406010280810b004af5d2127b8302d0416365f04301000060c04ba53ea0, 0x3a4081000010070c058201c0cd87b884aea04fc75ea43263641000010570c0302c12a6212bac2ab58acd6aba7d052813eeb8ebd52e67893b8c607000082b861095e908a02d128f46, 0xa0c856985cb362c170ccac100000e180605c3be23a83263ddb05f1c2f55c13038000b0403821f11d3c01400020080f0c087499c0b0403819b0f71095c86a86cb522678223d5d479, 0x52181ee844192db2bd1d8f455399d02196189da28aebf038000203c30570ef74220cee4b5e8f455399d02428f50fcec64081584572080061804a309b2c28089da28aeeb048002a03, 0x6180a022b15d128a7801c0186018540205c381d60087c47502f76c0e80a000180b0c150081e89452bac00b875218076f76cab9a881438f1eac6a106e0408000040786010170e07, 0x170c150180405041095cac0966435420e87c8d7e8f05001409f7a8240002c30142b4458514ae5603d4ea8085027dea08006180615585128a07a9d52ab8705561995eacd76b408, 0x66029d6061a811f7237d1e8080002e18100300854050410958ae0a7a9e1d6090302d1acd87bea440f381e996fb1a82c0005c305406010141042572b024140b66c3c20a15fc891a0a, 0x858c93005000e02604020001186572d49804006180a080180404218215cac067bb6012e9053d5d6045791016a287c8d1e02003d2566505800100302e182a0200c1042572b024170d, 0xadd70fa9666a0d0805af8343c1db032d72ca099bca0dc158140186018541002c3cc0f9530292ceebdab42c65574b565995eadd700a0000e1806150161deed82fa9548bd0214258a0, 0xa0240400046195eb6268240003040570c02c3cc0f9534220c96775ed586557acd6eb87d02adc4ab91032d901437b784d09759840a000400f0c150161c96bd3b8ca607ca9d5aaf59, 0xb80080004150100004c30227204000130c089d0100004014ec08000281f0d71028000821038000b86045c80a000200ae605000080e04000070c030161c0af76c17d4aa45e8125839, 0x1404016c00400020200c5c020001c0786c380c0002040180a0001056dc02000140802]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 946323 783988 autsM_0 autsA_1 autsB_2 specs_2 [] 9 9 511 63 348 42 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 783988 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_1 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6],[1,0,2,3,4,5,6],[1,0,3,2,5,4,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 515808) = true := by decide
private def ptags_3 : List Nat := [0x5e2b50005a2b5000562b500006d04b, 0x526b50005e4b50005a4b5000564b50, 0x5aab50005e8b5000568b50005e6b50, 0x564c50005e2c50005a2c5000562c50, 0x5a6c5000526c50005e4c50005a4c50, 0x5ab250005ab150005e8c5000568c50, 0x5a4d5800564d58005e2d58005e9350, 0x5e6d58005a6d5800526d58005e4d58, 0x562e58005aad58005e8d5800568d58, 0x5a4e5800564e58005e2e58005a2e58, 0x5e6e58005a6e5800526e58005e4e58, 0x5ab158005aae58005e8e5800568e58, 0x5a2f6000562f60005e9358005ab258, 0x5e4f60005a4f6000564f60005e2f60, 0x568f60005e6f60005a6f6000526f60, 0x5e3060005a306000563060005e8f60, 0x527060005e5060005a506000565060, 0x5ab16000569060005e7060005a7060, 0x5e2f68005a2f6800562f68005e9360, 0x526f68005e4f68005a4f6800564f68, 0x5aaf6800568f68005e6f68005a6f68, 0x565068005e3068005a306800563068, 0x5a706800527068005e5068005a5068, 0x5ab168005e906800569068005e7068, 0x5a2f7000562f70005e9368005ab268, 0x5e4f70005a4f7000564f70005e2f70, 0x568f70005e6f70005a6f7000526f70, 0x565070005e3070005a307000563070, 0x5e7070005a7070005e5070005a5070, 0x5ab178005e9370005ab270005ab170, 0x5ab280005ab180005e9378005ab278, 0x4a182000421820003a182005e9380, 0x439820006a182000621820005a182, 0x651820005c982000539820004b982, 0x652020005ca020006e1820006d982, 0x432820003b2820006e2020006da02, 0x6b282000632820005b2820004b282, 0x5ca8200053a820004ba8200043a82, 0x653020005cb020006e28200065282, 0x543820004c3820006e3020006db02, 0x4c10a0005390a0004b90a0004390a, 0x6d90a0006510a0005c90a0005410a, 0x4b28a0004328a0003b28a0006e10a, 0x43a8a0006b28a0006328a0005b28a, 0x6528a0005ca8a00053a8a0004ba8a, 0x5cb0a0004c30a0006e28a0006da8a, 0x4c38a0006e30a0006db0a0006530a, 0x52192000421920003a1920005438a, 0x439920006a192000621920005a192, 0x541920004c192000539920004b992, 0x6e1920006d992000651920005c992, 0x652120005ca12000542120004c212, 0x543920004c3920006e2120006da12, 0x5ca1a00053a1a0004ba1a00043a1a, 0x4c39a0006e21a0006da1a0006521a, 0x5cb2a00043b2a000543a20005439a, 0x4c3aa0006e32a0006db2a0006532a, 0x100400000ffc00000ff4000543aa, 0x1104000010240000101c00001014, 0x112c00001124000011140000110c, 0x1154000011440000113c00001134, 0x132c00001324000011640000115c, 0x13540000134c0000134400001334, 0x13a4000013940000137400001364, 0x13d4000013c4000013bc000013b4, 0x14440000143c000013e4000013dc, 0x146c000014640000145c00001454, 0x14cc000014b40000149c00001484, 0x16740000165c000014f4000014e4, 0x16a40000169c000016940000168c, 0x16cc000016c4000016bc000016ac, 0x176c00001764000016e4000016dc, 0x1794000017840000177c00001774, 0x18a4000018940000187c00001874, 0x19a40000199c000019940000198c, 0x19cc000019bc000019b4]
private def c_3_0 : List Nat := [0x9005244a23e001ef1f0a02144ea004c5247b7ba7cf81150ba001314fa600c115734c747c001f0f6df3d801cce86fba9d6df004953f32003dc2e184fa824014510224531003995530, 0x99af822a18081a00ae9a1e0f8007bcc1f2fb7ebfdfd34003b1f8e8491b4aa8199801d84a31a05d00098bdd247b3e49422d3508500c98570e8f80098a48f6f77447dd47c3e0017a7c, 0x2a9d87b3715904c21fbddf2fb7e4c5244a31a04ac00732a9f8f77c3e954008f86432008fc80112204001ee7c8fc8028ea91288f80098cc8227c699ec8a9b3e000f8f7983e5f731, 0x2e93abb4f0326e007bc7c10a209a8da8bc0c9f2607b2b2f8dcc2683a8300a98ab5705930a406d354a4d870cb750009e1d57cd8006f2334a6a0092a1262004e9bd1ad21691970ea, 0x3f8a26b374a0a4988384001d4f78f821441351b50327c982f98d383ace4de4646a0da218054c55a5a1b24270009ba7528220b860148398ab4ca95268d98339003426b37170890738, 0x729ea14007bc7c10a209a8c327c983e5f7085c02a669d5f1bd1a7516b421000753de3e085104d46d45e064f93084429f2fb9c3b1f93386060150d56c38947831c3d82ae880da2312, 0x37a3506180508a625a484356a4d1b305d400981b5290f46a0c310d98a40b04160c4000bc32ac6143b86435990e3fb700c515743c001c272ba1c0027b71ba6286800d02957c3000e4, 0x3cab8dcc22e3710e6173800f66d5722cf2983530a1c516e39c00f7983e5f71f0428826d4843a9d8fc99954dae70c305d241483ac8200843a9ef1f0428826a36a064f9305f318db10, 0x7d906641899af8f8bc51019d67b36ab9168184308a8614c370a2eb00190d4b184001793073cc9369274ab8f0b1853aa6a753522dd6004a2bc0eea001b9845c6e21cc2e90039d3692, 0x3e001ef307cbecf8419906266be75ce082009c1edd29b9c00224c23aa2c56ae321a9c8983cce001115707db88730c48011040a1cda51491e4f0e488800a8614c370a310003de60f9, 0x69b5072eb00105ef305f1b904452e3148a005f105ef3074bad267b3726d04452e315d2005f105ef3088a08ea64459a930e43cbac00be20bde61383e24e22c23ac2116e9001edd29b, 0x9e00264e98410504f76e31500619db5146c69e32e72225e2a0540a464ec00121da6a780084105ee491cb2d33395ece814a89d80178bd194e800050eaa2720020841a8eb0aa661000, 0x20bde60be37208f6e99911523089dcf03f3d212d80e324d2d0f442003de606e3d90550b65d0ecded3470496c007ba867442542d956382100082f702af6740a5b264f53d002f17005, 0x105ef305f1b9047b74cc884b66e315013b2c9852335162e95e0550aac204f1c32c58009d01c3aea4199458b11600082f7981b9047b99171233c8407e7ab69d01c649a5a1e96c00, 0x16c3e887580178b302b4c00410834da8440aa716c003c9e1c842002f882f7981b9042c21370b851488b0002c20bde60be37208f6e9991649cab830155a789a391cb0075c0a0842, 0xf2e610005b105ef30234e8640751a78926f6891800f775ad882a82491a109e23001eed45184814a8840000a0a5ebac00f7993a4822c49909a6914e484fb22918c976eb629124844, 0x993a4822c49909a6919231910159d859513a03c90009e45176760020bdcc45b0f22938a35e81c2c155449000f7993a4822c49909a6916237420622d87a10bd450140e125448c001f, 0x9cc8c004124b518c12312298a0020b11ba624533024c400144c2dc5b00088411624d7cc528a08ea6a6791800411624dd3325f3de6091212d9a64475ab4dac12331647243091000f7, 0x992f9ee46621d4728202baca2bc5ea31002a1c80074417bcc0da7556a08f27828b95003934b407200208b12644230e9d3325f3de60c15b208d48062315a2cc919bca53a57b1000cc, 0x800ee04b5821e60c4400279d47b569e4f10a2200058195f105ef301c9bd3a9e3d8e4008e469d472005f105ef30993a458931c841a8a10a816029c8011e68ad3c0b00044208b126e9, 0x5104d46390531832be20cc0892598918de9e4a1eccaad4a9e4880092a39066411254f24f5a91800391647dee085104d8ca36a2f032be20cc1d610221bd1c833a990c42268cd162dc, 0xccca74072080058ec3795c80c31c801ee2c16001f22c16001f641163b0acfc4999096821600082f7982f8591f0c8214413518e41444499ecdcb8471166ad05d0b858001647dee08, 0x22910002c368f98245004c072564f10576af0cbb1daef5d0c57844320ae14807b19de2f57991001301c95904442591000824f066644157aee14795d24862eb5e2f5181f152008800, 0x3691cde406891c002c98114da3e3d9113c1920cc95ebb23a096c612a445a6dc0f91c002c0ccc882648519c8ca8078492c3b353348e00990c446bc5e8ac428b443ac8c00983b08855, 0x4883ca2000b260402211c963e60b44ae82339c9562814aa550340db91cadc6e9414200164c07cd1609ed6c612a371bad52f42178b1598a468315495c00ee78355e24b000b2603e, 0x7abd76a82ba085ec1230bc002c1892e603e2b88ce0cb55c34ae00161108e4b980f8f640509c0ec82519849ccb558744ea850801b8dd28a44847d842f166275180158915147e4091, 0x224c1106e3f12e4a7133aadd40585248f088002783241992ec62465e2f5022b75a01101e4400174ad209e4f094851d8009457904ae003a9d89647000b089303d8f88e7e50a783241, 0x6ea84002c928141aab689c942002b8bcec8850a8d100017912607933939244b3fb71baeb37145229c2da8c00a185284002c1791068643c0d4fc9292bac0a0d8fce982a923284002f, 0x69210cca0aad4002c2411dcae4581a942dd0eaa4621c56b2878ac00141b8d82986d5aa10011ddcf03f12ccea1569e084e535359ec506ebc9e867000b2604050a05247872ac0a61b, 0x414953f31481f8325947278dea3003b0fc7e001e49c9256b7262dd28bada71f90a891000160bc893023a20806737190ded161ab0f2925683546b53117d0a9c0402978b91899c002c, 0x2a00102922a31801302219c5e824428d88eb628023f21464c80abc5ea8854806200059302219c5e824428d5a763c108a84058145b8ac43a141b3965af8001904239706f3a3595800, 0x30a8d24c63c10a14e52895cd8876b864de8e178005867411117c546e986602f4428c0aeb5ea310c2d06b054600220bcce82444c18a92631e084548539560512b9b04e876f064de8e, 0x75b10ce00410bd26563dcc124542599c468113af17a080f21ca8001194c42b41180096dd30a05ae2716af4ce00160fcac7b3e0651c9d37950002c1f9100130220bcce82442f8a8dd, 0x48ae0a01e5a19c007b0f9717054000b1042f49958a867309647f1f463126486028357ac1168fc002c980bd263f2b3ac15254fa417a1918a694eb4868547acb1f800a82f4995a62dd, 0x1e800580d068005e932b374f63f56a0a60c14fce8821d0e23934cb51b007a495a2986432001b1682e5180058a85d1013e001624cac9946218d80d60a4400566e374a86744000f65c, 0x158a81c6e15000563dcc274914f8357c005e2f4101e42a44002f499ec7ead41159ba91190342ac05807178080fa1464001fcc05e93221ed4e3d5d2a480b0000b08040001045c8e, 0x1fa20c2321e17136b8040c800870cab13a3c000fd053017a4c88563d8c97c5433b70788c680553ec90e9259632000bd26821f8c97c543dab660b01e26568151ea7c7800360f1823c, 0x1f8005e932b4c0646e259f88e7b568f4660d1f865368b398f4008d4d1a2143f000b06633000bd2656980c8dc4b239ed3f3a208a534d1418d61b0a1e80058351a8005e932b1ee6082, 0x2b1106447371f89725388f47e464d1240aab869a1062f002751a40342a55631248005e932b0c88f30371fa4a4b1e8fc92440c99c8ca923000580f3380102c106924013a208a40a8d, 0x980bc2e7e0c4c810bc190655c0c233083848988a472606920dc645608d55b0a588d8a43b6392001320c8726239304dc8a48000207a1453118002c240f4006e142b86400980bd267b, 0x611200132040655c7b22308c25960a402ad053829705c6c1dda483204d890001786264085e0642ea03f4c064483d958893161184b21c60a402ad053829705c6c1dda483204d86400, 0x170e4fae134a845c001785c30a00a8ca607e241b95c0c24ab466951b33a6408589fc32e39b964f42e590b800834693c30952c800583e248005e18191fe64085e05d4130240303846, 0x173054c13650d8b05e483849ab33d38c806f6884c013204064fcad5c27c9a530ea55c283329f5c636000bc31329805cfc48372b81846191fc10bc0e280921556ae194334aac46cce, 0x5e06540322a9da6e0a0d9fc5283262c5647a19002602f0b9f85c576084c3132042f033313086c8ca661190b30f19000806f688b8002f0c4c810bc0ba80fd30191fc906e570303846, 0x9b28d063600100ded2190005e180bcc02632248d95a793c25426000b86140151e83014a71b000262f0c4c810bc0b9fa60c1170c8f6563b4c43632004c05e173f0b8aec1098626408, 0x58c30f47f591866c0a65a9876480015c5e173f04cea1899021781941b486a95588e26c521db1c90001785cfc133acc0da18990217819500f42a36613415a6c19b94f2663f87064ba, 0x220508c1b2d0304e0a64a415c622e8de1c791a365c0cd591a418001786264080ba826057241108c0c052b868b1591e89000160d068002b8d85e173f04cea189902178a061120ca95, 0x61b52463201bd86441caf16213232e10a5d098001c7e319d47a2718ab8f23a4ab94226c5f86d926228b642600160381c0017cc02e183f4c94019042f0266d3a8d89039378ca6283, 0x6baa5e4067a2f5ec2a26001d8ee7812001301c84c18089c12c80dc43b58c2c215aa674171b000521d6185c01301c900182f1e838fc6f1730cda130426d0a5d09802603d17838fc2e, 0x200e426365e131a4474686483325481826001b2f027301c9005e6f3f12e4a29032a4980009cc0724006022704b1b13186cc0faa674291b00260390983011382592264401798840dd, 0x1b21dac6115b086c000fbd9842b1b00062a91b075badc310c400310604d52414e9ed5c5761b311229882d89608589946c00098305f30030c665310c8713acc248755031000305f30, 0xc8213a8958924363b5313000310995c6b0a1c434182f984c5babf3420c32673f2440ce7240006b0a869f896673420c6c00064c062bc5ece810a99c0d9badc0f0c4004b24021e4f4, 0x761548a4c000c4acec09831793a042ec901f611d4568b2400010874018056c2240002657064c06236242f01138188002657188d8903585434182f9813264067392000132b8d41930, 0x5d044f497591209a215fb20d0660b34442000604e604c4e866642f1891082bb032f124e82b8392c7a592e8fc81439d45a1e0fb649000098305f3018958904c4e8648332032ec6200, 0x592f1222d893645a00990845e31071fa60440622c90065e2f52312158a9b24800031162f1883a60440995d5cbb1a1052c8d35920002f188387a132b832604c49275d01920c2a6496, 0x2286d9f3108830002f18844420e98110262b4881836bb5f8fc220010cc0624409b74c21b5e2f6742a5db64562b000845e31071fa60440995c1932241b4ea924e98c82965dae8f406, 0x92ca44200061f84cbb37b991e140004c18140980059140a000181309800591309800220c09844002c7d04c000c08844002c7c04401301783026311e838fc2116864101423275786d, 0x548bc000c08ab82821960ac5a2f998c5763f200f4683754395c81b2086c012f6e374a041002ed52401f80018261492c620009b99beaa8b45c9629392ec5e00164b85a00164b45600, 0x30321418234107b2b27570741a1bcfcd601974b88a0400026e66fc58e517258d0000c468d256213f050f69d37b991e140004d1a810d9ecac9d188bdccdf8b1ca2e4b1a0008840, 0x21b0c2800060651a1404121ccaa1a23d3c030400018080c850608d408dd3c944e80c8c493f0984a655430a1461340e17e48000441933181bc807e25884072b498a06282543189237, 0x1e0f4063f0b80052170783c002c0783c00dc6e98986830903d080f001bc648e0712000130602032e66faaa2c8f8b884972b961c0569d1685068003910c28c397b71ba620a000e45a, 0x4418081a4cc8e190b9f8de24192388c170004418342002266470c886572c15920962707aa092920b8cc2e0008831242195cb0562d040d266472589ccce5721b082d70b94ca0a8, 0x540f492c254a48386619b75b8e5721402e000883032081a4cc8e17221ed849d200c9a47e258865627189505e080004418081a4cc8e190ba79289d369f896361080c1d2b5db485217, 0x441840999f8962195cb0560f0daa42e280b800220c2005e667e10cac972c1583d84d2548c06e540b80018400ba04fc21958f488d11b86c360006046667e10cac972c1583c8e27, 0x5238c7627000307a04049494ce31d08000091021412000883266082005cdec30d96838d21e8b8da244926d505d0ea1d564d0b800220c998204a47372b9166a4c10838006eb70c41b, 0x18006b0a4b0e076a414000220c0e05e6608991b448924eae8c604038992c279c1f1a4c20944548e31d89c001106020da923185c48ba4e8112d334289a64070e11040c36d84a2312, 0x9071c6ea57c4452db4318856000b02d4a29000301026579acca9821259260e0700018d1132ed503003000220c0409d16810e05e67329c1f1851130a4d5ce30d80c0c28619acca96, 0x4418179982038274580c7a4403038563517c28610d5736e2203000442e27018f488060422c1c8d3387266358525a1a3b6da9a242f0004411330b89c063d22019160e4699d0b32, 0xa3aa1417018002f2f6e3743862619a02e00218e024940e000d04f1c30c2e000883011329985c067e258864d2b7549c6c060783806000603860bb549101c00542e8920e000b25006, 0x9800c6336883c000c761f8972510c9a5727078180c0009831ccdf554591f178cc94424b8dcae3b2c8f0b428ea8505c100009830113201b99beaa8b23e2f191092e372b8ecb23c2d, 0x1820180e03099861a0d876562195061281904a14c48605a942ad1239b4488269389705c318812c0b0000c18089588654186186e1aab8503c26ad123447ad237191260f000208a58, 0x4316156294a20e1a0e000640f3203802150d1c20e02290c99e4286428a1440b000301003070184cc30d06c3b2b10ca8300f4a02c320908215a2473689104d2712e0b863102580c00, 0x18200c7b2293238101ac6929180c99c0f320c048520e4e1781c0006044060826114f626033f62efe7fc0016940c99c0f320c048520e4e17820003f1b674f7898987d1468b062add, 0x85928c63360840000c1304c0e830d87426000600c1026034ac432a0c04c321214a164286512e0b69c371710413000213c8e3704c00100604c20001642426000604020001641c2000, 0x3c90a64170904c00e53d2515eea0cce808f73f23e26f88bc51f5157ea15fc507fb76010681c142e000602048061ab88267819958886e60b0846616e85000061a9e1c613000415a13, 0x60180eec3f0d80894038001803088200c260704048020a3f1fafe7fc001694710640e13992583444370482eda610a4f2234301c000c958865419090a50a8631068001303251c619, 0x44100c018180eaf1ac2870fc1b3f5fcff80406562195060171f00804000808830060603abc6afc1b42870fd7f3fe01019588654184f1ed742486a2906685f985820a0aa941600, 0x60180e0392884040d95aa062c30dce4140000820800700004103903000220c018200c07578d614fc7e8e06cfe7fc02032b1080432284b214f43b4b8594a0a0f2e98049368a99e01, 0x401c067e37b0c365a0ca14bb3209ae16e499c84c00010401806070ca14fc6f6198812a81ead5521f098002201081682400080183611000380ec3080001601041bc1c00051f81600, 0x9583d572a0c23934473c8b95a4901000160c0380410a81e8c9522502000060c03814040d022a004000600c02080301c33323f214dec30d974b413180900a2e5b8f412a9028000c01, 0xe81c00050380952050002004ae04800040c18008000905820dc0800014020b040c81200020f40a000202c100117010000205830480400044200c038481403070080c0105820081d, 0x80c04085c80400030284044030000c02102f80400070181808b5018001211039380e00038495607000142011]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 946323 515808 autsM_0 autsA_1 autsB_3 specs_3 [] 9 9 511 63 379 44 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 515808 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_1 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,5,4,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 1814388) = true := by decide
private def ptags_4 : List Nat := [0x5a471000524710004e4710005e2710, 0x5e67100056671000526710005e4710, 0x5ec710005ea710005a871000568710, 0x5e4810005a481000524810005e2810, 0x568810005e68100056681000526810, 0x5e2910005ec810005ea810005a8810, 0x56691000526910005e4910005a4910, 0x5ea910005a891000568910005e6910, 0x527210005ed110005eb110005ec910, 0x569310005ed210005a9210005e7210, 0x5e2618005a261800562618005eb310, 0x5e4618005a461800524618004e4618, 0x568618005e66180056661800526618, 0x562818005ec618005ea618005a8618, 0x5e4818005a4818005e2818005a2818, 0x5a881800568818005e681800526818, 0x5a291800562918005ec818005ea818, 0x5e6918005e4918005a4918005e2918, 0x5ec918005ea918005a891800568918, 0x5e721800527218005ed118005eb118, 0x5eb31800569318005ed218005a9218, 0x4e4520005e2520005a252000562520, 0x56652000526520005e4520005a4520, 0x5e2720005a272000562720005a8520, 0x5a872000568720005a4720004e4720, 0x5a4920005e2920005a292000562920, 0x5ed120005eb120005a8920005e6920, 0x569320005a9220005e722000527220, 0x5e2628005a262800562628005eb320, 0x5e4628005a462800524628004e4628, 0x568628005e66280056662800526628, 0x5a282800562828005ec628005a8628, 0x5ea828005e4828005a4828005e2828, 0x527228005ed128005eb128005ec828, 0x569328005ed228005a9228005e7228, 0x5e2730005a273000562730005eb328, 0x5e673000566730005e4730005a4730, 0x5eb130005ec730005ea730005a8730, 0x5a9230005e723000527230005ed130, 0x5eb138005eb33000569330005ed230, 0x5eb338005ed238005a9238005ed138, 0x5ed240005e7240005ed140005eb140, 0x5ed148005eb148005eb34000569340, 0x569348005ed248005a924800527248, 0x99062010910620108906201005eb348, 0x89462010b9062010b1062010a906201, 0xb9462010b1462010a94620109946201, 0xac862010a44620109c4620109446201, 0x89882010b5462010bd062010b4c6201, 0xb1882010a9882010a18820109188201, 0xbd082010b4c82010ac882010b988201, 0xac8a2010a44a20109c4a2010944a201, 0x944c2010b54a2010bd0a2010b4ca201, 0xb4cc2010ac8c2010a44c20109c4c201, 0xb4c83010ac883010b54c2010bd0c201, 0x99ca301091ca3010b5483010bd08301, 0xb4ca3010b9ca3010b1ca3010a9ca301, 0x9c4e3010944e3010b54a3010bd0a301, 0xbd0e3010b4ce3010ac8e3010a44e301, 0xa20c40109a0c4010920c4010b54e301, 0xac8c4010ba0c4010b20c4010aa0c401, 0xac904010b54c4010bd0c4010b4cc401, 0x8a4e5010b5504010bd104010b4d0401, 0xb24e5010aa4e50109a4e5010924e501, 0xb54e5010bd0e5010b4ce5010ba4e501, 0xac925010a45250109c5250109452501, 0x8a506010b5525010bd125010b4d2501, 0xba506010b2506010aa5060109250601, 0xac906010a45060109c5060109450601, 0x94526010b5506010bd106010b4d0601, 0xb4d26010ac926010a45260109c52601, 0x9a507010925070108a507010b552601, 0xba507010b2507010aa507010a250701, 0xb4d07010ac907010a45070109450701, 0xb552701094527010b5507010bd10701, 0xac928010a45280109c5280109452801, 0x40b5528010bd128010b4d2801, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x334000001d4000001cc000001c4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x794000007840000077400000664, 0x89c00000894000007bc000007ac, 0x8bc000008b4000008ac000008a4, 0x8f4000008ec000008dc000008c4, 0x994000009140000090c00000904, 0xadc00000ac400000abc00000ab4, 0xce400000cd400000bb400000aec, 0xdd400000d0c00000cfc00000cf4, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef400000e7c00000e74]
private def c_4_0 : List Nat := [0xa1b8e8860a2dd80134590340140b85daf98cc6804020000836480100628318d0019c8a185b8600140af5c2ed7cc4e2f1800c51acd867304914ca57de2c0134a82cb14005bb245989, 0x6ac660ecf0d9d8015e6a5bf1e0066d731a00600aa80bd60003146b362d5942a37502ed50a80031b40a8546e17cc7062a0002b982038e00034d6b5151517adc29634000d5c5068457, 0xab0001b52a9d52ab563b41c000da954ea955b1ae2c965b4d62d559b5d6edd8dc79d9ad1a839d5ab190d9d801066706e0e005c58ec965b4daad76ec7836a553aa556b159ade353476, 0xc92e2a44da9a391eed11803147239ae9c42ac8d068942a1e48014547e44018ac8158e4e269ae8be23155168344a150f2000a8ae2ac4d5ae400156aed58018aa941ea66533238bf2c, 0xa83cd92c01188c018a11e40e4ba155028342a1d128a8ec964cac5f8208c00f26405f2600479ce09920062aa2b8a941c55535aae91c6591211c6a1963b4899000628a5905b05c46f2, 0x5317e55174752000f3884d28c00a34d05748363caa134002b0997cc3dd87388a8002682b33c3ef9871ce229000a02c97141a15d8cf43295117b4f6052a994ea30028b48a33000098, 0x714011c0b334d23d50c8002032440d40013464d19584c57886f97dc383690b8a0d0a87446052a5aa7540425cbd0e9457cdda80bd8a6f36be6680064454de2d62d40002bbf62190a5, 0x910803d0aca0031422396432673ca5ea8744a2a3b2594000a856e6ca00314721115b205fa2dc6f744bcd0ef572155e0cce1bbc2c1750106400141a15e8017abcde4018a2b1c93104, 0x37105f03c00148a0dcca003146c35a62214633b7af907151caed7a25d0dff44475144600c508d302911651e746359b1bc2a5edd97c50110031423110a42d94a93359d5344a211ccf, 0x64adcf03627116029650bb47800af3504400c526044c91e502a370be63830180062930226488cd86b1e0a9bc4e15af1e457545499b532d239f0e1420f0018a361ad7b76290f328de, 0xb8003146c35af4a1945f1b852cab8002bcbe6a8b6a200c5060455e1e2e17b51359b0aebc2914328de5f1b994285fb58683c003256e30a880314181157ac735b24da6f5283b36a78b, 0x6eaff28ef0884cac6f79b28aad0699e1c60c4b410220077bd422134ea722c11001c0dacaca003143c0c08abcbda88a5706b3615ee0e3300216aca740c8dc4f77bd57e1109a753916, 0xcc002bcbf6b0d680004c8ade710a02ca834233d0e9544602c8010ca55f41b967e5fa8941a1d0b2e00a3d272c001e06044303c38c189682654018ab80f03022af2f6a2295c1409e2d, 0x993206f4007091dccb68960dcdf5b814b0008857a809d6a091aa9fcd46228ae54cca2800cc579a9185746a6435072ff3400af311584c57e6178e34e8bde6bd300165799002b15f18, 0x8a160b70d7e839153272928b6005711a14df4516c015e6a31088662c434b6580016de4c80796c0110af0de800e1309264cb68b54947b729e4b6f02d802bcc43311249106a2b88c19, 0x12b35a8784a002460ba53c8cc5b0048d655eafb10b7624321cae7bb0bcec09d1bd01a9985b89a48d30582c008643c10f60091d7abec4b1586c140ccc42489d1bb51782402b552928, 0x8ba741e00af312c70cb2598ccb8b45aad96d5483de49d6a5bc1e001daf41f6f642741e00862b249114926e3f12572a664a90057989639193ac844b2df6cf7e302816f2a1c3851ace, 0x2ac30ff22953c54d104fc65611a851f15200af13330b74db56321d4a002bcc4363ce466607a195f983c26e111958960015e6248e21244a2e28342439ee86a04b5128f492dc301e58, 0x579896391ae0170cb32b0cd68883cad49db6352db6f05802bcc45c5068543a248cb60b79158cc6c79e58b094922a541040580142a0be034c05554a40e4f364bc58e1654802f80d, 0x7abe0a58799acd8607dbc9c63817969b60b0057988944e9b1e4580048c1644af58ec965b3da6d56bb763d8972b8df6ff80c0e0b064e884901ea05e4a8709b49355d4252361b0a0f, 0x9228254ed1c168010c57c17085805b88b33f599600105528ea54a071a0d1330832c4b0002f99a18567102d4a8195282a0e32603c0123af58d880b275908965b959ed371b55aedd8f, 0x6e97a664b7096c00971bb8cb00091834d866865f72e0f5c54a6b7faa4db01559ce06b13bc15667b83adcf8b05a528ea54b72f281e301c6a2d06897c33a046809a4e3eef3083c000b, 0xaf3114afb358f971522754d6ea1aa179c755911956220ac41ab28d44d6da15c1f002bcc452becd6f2afd890255b0d80b0c92d9c1f2135f32c7c0c718f8015e621adec954e0d5d398, 0x534a9f6f22f1ac5efc95df96ebd40815c6580057ac658532a0850cb22b156b885a19c6a151c94b000af312c6f21f432c8ac5599d710b99a10aaaa2c4c624c90e8597cb5638c8b000, 0x6499cd70c7da9440005c034b0b61089c18bd0ea9503337db8c404b2aae84000862ae66aa98c483a2d5f07400581f16cee2f48b7cb0006a444205b005798858802b098afcc432faa5, 0x8646a94a5cb4a8bcfb361a9ec1d00271ad6306a443b35b24d94a3a9bd4aa65f508f9f6e35b1784d2766a0c3a0048a741ab81017cd856cb39d922f5d8843aa5a54cd561d002741a20, 0x2fd4ea562a25868760a0d083a004ea703e9106881f73535cd9ed3738549f3535397a4e20003581b23952b2fb1a0f885f6b63597894f6bf3a4c61f001b0d4f610801389d0687646ac, 0xaf2f6a2295c0750c55651bc3e3071b741051743acbe1d003cdec134e44a2aa60f8031418af2e0ad701e0897b5114b41a7957985c260f8945418810ec043a0052d7c1a9d4e0743e20, 0x79bd9ad940f958deca2ab40eae470148a208033b02200c9b705e1f005c07818115797b511487440f30f84f28ef0e800455e4e8c326f2643d728dd7d0b82ad6100031411b80f03022, 0x220f8018b508845af3921e08ae31080314a652bee66651680314a1222b16d019205d06a5c9bed225e93884018a3317cb3000f801673f0e803143c0c08abcb85ed44537008875369e, 0x1c9c09ade0a8031557ad564300083ae190b615912c723b20e42a00c5062bd63110f02335b24da6f39a941d9b3ba9cf7173e0e87c423e451dd9f93793202af37d26cdaf50880200e2, 0x1f054d86691874429815624315679e356a102c859f0100058dab644fa99e62100628d8251233d985d0e80314b8838faa553aa5542215138999e8aae062c6d6b2278fb8b793d56ecc, 0x6f0b488150062822b8a941ea6102fa842b63b262c3a9f6a8956e3a22c90200064bcc4e2d5b1103a00c554aa6102fae02298152391ee16409c4ccf6c9f02a00c554aa754aac1d7011, 0x6eba4c82d00628d82a000402b7a0e88422245f8953072a2b651c347088c018aa2084018aa1874018a084d66d37151c974e1475c6f772bcde2ee1536643121500628549808874d623, 0x6dc2cca36000444a24013256f407427e1f1c21122483a006282015bd50e885fa29b0222d5f09592b71d0d86c00c5040ac6c08b256e9f29141aae6720910c8c690e8018a2f9b0a04f, 0x861094c2479afd284a204c81e00c50402b7aa1d106c3a2f9b01f0c6aa993ef321000e48e820f00145cb8e8018a08158d815bd50e881133400bf451b39d4662022ec74be6ab44647a, 0x733d52c63439f6063400628aa4800109983ca03d4da706d8f0003a6f0f280db7a9b8840028949843c00628d63a000a81ec9af2606c00c50402b7aa1d10226c2b0d8745f80388780f, 0x1a32c6c3c6dd45dc3b073ee2d13528c80071383d87800369b9ec36002d9760f125746800c5158480008894498c118d1ac9e1180022251b09020155f88dac3421325983c6f120e0e1, 0x628cc340062aa632003216c2b1180315740a8001ec7788582200c515c20000083c1e0011844201507de97c1d108c8e545473872453642fc4c0f0008c2abe07845aa9f4f0c9ac26, 0x15158af38124ea00e29e13872dd8b9a8287f90b8412580062a6c570062a6a560003f122b4cb0ddaf31e059e24a00628bc3c00628be3b000046571a95cae6241a0557775158e61e36, 0x8ab12261d929b4582796478e176ba8904e02b39c68d028001e2a78b6c2c1437be8b2000083c76da6c162a5076716c683eaac74305ec6964eaf42c00314652f00315542d8001e3b, 0x1308c0a4a21e1e0f88120e177171c814000f1a10e3a43000049a231b0ec542b4caed82f31214e0edd1a17646e542928000f130ab12361d81494b95a305b45828964785c70814000f, 0x39e468cd1804d08cc9088f0b8e125003158e23000020f02ae2f41d10d1580be13150a7765bb741cc865a64e0f363bc42c4300098483b5dc00686aa55325f4e0753e5a4607000020f, 0xe93ca621a7b028a0e219284ec95bb3132337bbd4e00e0009076348010c014aa65381c00008980ab8bd07442c0a290c942a120ec1cbb800d2954ca753ca2526e8140145642d99699, 0x26b780a00008141d89138cc46bb1b092a50767b38b688aad70300e000049c2b6c3206c33bee1e0e4a799d120e319803154825000023b1f10d9ece2e9e58c33000041e055c5e97cbf, 0xa2839e793089cf223c2441094003a241c60e000041e0e1d0a9ee9902c428c335b37a0e27082f09a545f014018a338cc000f00838742a7ba65e20508aa9b29c7a1b9deb418afd842b, 0x26af1c60c268000223c4961e793089cc5648733889a8f065c6f6e3b91650378bb960018abc9640001119d0589971839e40cb8dcae63e0aa02ea58000040ab85ede97c500edd96e21, 0x3bc0212a147a2602e33b114ba000083c0a4a11936a50766b3864892ce24b80c502407cf3c985cef2a6b858940071c048a5c000ccb1012c80314602c0001e232c0e820f7398adc4de, 0x3b82a3b0a55828000da954cba1b582b59c893aa21aa618017d428f6440c140a001de1f1d4123a3f2c5128e066100036a5532ea6ceb097f339168a0340cc00864974000da954d711c, 0x79b25e2c70b058000107e1efa4a02828482abf62076e215938720e8bbcd4a1b0000494050509054431a51600210edeb125c1b0301a000083d715283b359c321a07d10891db159e3e, 0xe884e79171028000102928540a069d192f308a06ea150b516e31e10dcc3b7a02800763c3d85800012501414240686d7b7a5f0b43a5010b8e8a16504101a00c50582c002a9812072, 0x120bc3c7f8540001068a848431a51600210edeb125c1b030180000840e8c97984503750a8342d45b8c7843730ede81a00078040a103a3244a296bbcc9b935e8285e0d00005717a, 0x2f1924b484042c000083c1987c40340ac7788a424bc9707014f78e8a8483b64b89204c808280001028a17e294c829b23505000020f06814184dbd07443452c8558ef714a65920c, 0xe828000107830154a600843b7a268a8483b710ac9c390745de6a5050001a0a1d12078e17fe482c1b79e4c483b820280001078141a0a1d12078e17f8584a296b8330f885e838601b, 0x83c180aa90ca0eb802e25e61308978790e7fa10b80850ca258171a08c0a000083c1507a90c8b7550c63570051626520e33c22c7c3b7b8eb122514b5c180000832fa0aa2df8437a, 0x5b838000102a359c2566888f00d00014020f045921c382b15e6f07963b4880c0003d92f308a94bd0e050000a01b18200001078297152838c8b7550c6340a3a15165ee8b478f80a00, 0x83e2c140c5017248ac22c756e7e06c2c140002804100fb2039e2382b15e6f07c5829fe0c1da85eede2e0dc1ab7060000a010403ec8562bcde0f8b05178790e7fa9418a12e4901a45, 0x36851f40c000141ef764add3a37113d16cde1315198dc368340001052e0664606000100107814ad642bcde0e0e78a94700a55c9142a076968720a00014020807d901cf152958af37, 0x9800020f78bdd707b0984578c9208ddbc130003c02057bbcd3a220735a80b67109cfad2098001ef1638503d3207000020f0282970430abdd8ef106034222979a7444f413ad99740, 0x258440001052e026481e3842a241dc102600028042abd1126ea220148540001138956ccb642f86e7029b742a00078040a0c8602970c778844527f6aa6c45180d49142a0823fc4813, 0x9bc41a7f120edc50082131415006800020508add920c8602970481e3fdc24ba82860824403ca469d1b88a30b60c84c00010283c190c052e026f308a954c81240f21d2a70a86a0e3, 0x8118b0f1719fc22ff7092c140007814190c068e9e2a5153dd8e5805046801404ca422000780414b806840b0e31d3c58e4615378a8be6e01c24699004400010283c190c052e022b7, 0xb6854000806040020552aaacd12b45aad96dc7a69ad130a04c000c08120bcff08800140500e5c200006958ae0d000300b37068001801a9030000a1903000010283c14b8064301a3a, 0x60400b7a0e8872c0e6b2fca2bda785acd68b504ad89ab6e3c1c0000815ab12090480010a5d342c00028041810098a028d50a9fdfe5e558381c00040040a0c0859a27684d5ab1f6c, 0x68141e0e049457b4f0b39de21309054803f0a02db740313dc1600008281abf7482412000b8280b960b8002e0c1085c0017060742e0006806f4170003c1a1163bc41c0e000281001, 0x5d00ca45174b74c60800004140d5eb9c04535fba4060300004140d73af57ce80100800170400418050803c1a0e049457b4f0b59ad16ab65b4178f1d17a1c13093cd3608000280217, 0x41a0c0803c140b27ba17c280331c905e08aea1ca41fc9a52a50300002090283c140d5fba44c22a88a00cc7740e822506e98c1600040316cbb12024000f060281a0e0431c7448, 0x5f3a01c0708bc47e107f9fc241508000140d0083c200b27af9d00e03845e23f09aac9332080001a0a00814120c0803c16066b0b8442727ba18e3a2417822b75d43a36a42091e480e, 0x30080400058040ad600800160d00afc1c00038244c0b000181a015e81c000b030180008078240a01068289ebe74019ac2e1109c1c0708bd020de151bd980600028020f06034164f, 0x182e16030000e06a7818000d058259809000040a0d0183016092103400070489c120007830480c0001010e2078001e09038100800030281ae7078000c03018001c01010c40200, 0x480404033180400040400dda030003006086f00800010501a4c0100004040e1e80400010281a2401]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 946323 1814388 autsM_0 autsA_1 autsB_4 specs_4 [] 9 9 511 63 327 49 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1814388 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_1 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,5,4,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1814388) = true := by decide
private def ptags_5 : List Nat := [0x5e4710005a4710004e4710005e2710, 0x5a871000568710005e671000526710, 0x4e4810005e2810005ec710005ea710, 0x5e6810005e4810005a481000524810, 0x5e2910005ec810005ea81000568810, 0x5a8910005e691000526910005a4910, 0x5e721000527210005ec910005ea910, 0x5eb31000569310005ed210005a9210, 0x4e4618005e2618005a261800562618, 0x526618005e4618005a461800524618, 0x5a861800568618005e661800566618, 0x5e2818005a281800562818005ec618, 0x566818005e4818005a481800524818, 0x5ea818005a881800568818005e6818, 0x5e2918005a291800562918005ec818, 0x526918005e4918005a491800524918, 0x5eb118005ec918005ea918005a8918, 0x5a9218005e721800527218005ed118, 0x562520005eb31800569318005ed218, 0x524520004e4520005e2520005a2520, 0x56652000526520005e4520005a4520, 0x562720005a852000568520005e6520, 0x524720004e4720005e2720005a2720, 0x5e2920005a292000562920005a8720, 0x5e692000526920005a492000524920, 0x5ed120005eb120005a892000568920, 0x569320005a9220005e722000527220, 0x5e2628005a262800562628005eb320, 0x5e4628005a462800524628004e4628, 0x5a862800568628005e662800526628, 0x5a4828005e2828005a282800562828, 0x5ec828005ea828005a8828005e4828, 0x5e722800527228005ed128005eb128, 0x5eb32800569328005ed228005a9228, 0x524730005e2730005a273000562730, 0x5e673000566730005e4730005a4730, 0x5eb130005ec730005ea730005a8730, 0x5a9230005e723000527230005ed130, 0x5eb138005eb33000569330005ed230, 0x5eb140005ed238005a9238005ed138, 0x569340005ed240005e7240005ed140, 0x527248005ed148005eb148005eb340, 0x5eb34800569348005ed248005a9248, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0x94462010b9462010b1462010a946201, 0xbd062010ac862010a44620109c46201, 0xa188201099882010918820108988201, 0xac882010b9882010b1882010a988201, 0x944a2010b5482010bd082010b4c8201, 0xb4ca2010ac8a2010a44a20109c4a201, 0x9c4c2010944c2010b54a2010bd0a201, 0xac883010bd0c2010ac8c2010a44c201, 0x91ca3010b5483010bd083010b4c8301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd0a3010b4ca3010ac8a3010b9ca301, 0xa44e30109c4e3010944e3010b54a301, 0xb54e3010bd0e3010b4ce3010ac8e301, 0xaa0c4010a20c40109a0c4010920c401, 0xb4cc4010ac8c4010ba0c4010b20c401, 0xb4d04010ac904010b54c4010bd0c401, 0x924e50108a4e5010b5504010bd10401, 0xba4e5010b24e5010aa4e50109a4e501, 0x94525010b54e5010bd0e5010b4ce501, 0xb4d25010ac925010a45250109c52501, 0x925060108a506010b5525010bd12501, 0xba506010b2506010aa5060109a50601, 0xac906010a45060109c5060109450601, 0x9c52601094526010b5506010b4d0601, 0xb5526010bd126010b4d26010a452601, 0xaa507010a2507010925070108a50701, 0xa450701094507010ba507010b250701, 0xb5507010bd107010b4d07010ac90701, 0x94528010b5527010bd1270109452701, 0xbd128010b4d28010ac9280109c52801, 0x240000000c000000040b552801, 0x6c0000005c0000004400000034, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x774000005e4000005dc000005d4, 0x7bc000007ac0000079400000784, 0x8ac000008a40000089c00000894, 0x8dc000008c4000008bc000008b4, 0x90c00000904000008f4000008ec, 0xabc00000ab40000099400000914, 0xbb400000aec00000adc00000ac4, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xcfc00000cf400000ce400000cdc, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xe7c00000e7400000e6400000e5c, 0xefc00000ef4]
private def c_5_0 : List Nat := [0x7e5e40147a55e69378005e2ef77004de9166b65eb0e14c4005660b00004171e008028f88c40009c5a7e62001470a05001479bd52d97a118c0290cc3800c03c0a2cc28009751d5b47, 0x24c5add498020f41bde2b16f7be4ee713a9ce30013ea062c012e56e2801473461c89797708d9e9713b415cbb0f9ac40c6c48028e452261c6174badd8785fbbde0b31d7dba1009c, 0x4ed2cb0dda6470bcac0cd3e035044212a4cba9a4401545ea81ec6776d56b07b2655eac9361a44d8f4082e58a35053752200aa2f4cef148a6058e4c6b58b12d2136d220053aaa278d, 0x5c1ec08dd49802a95949a85463983d694ea65a41902dd4ea7e3e93005517b5976a460f5a53a98c0b4834b4fe4c52a4e570e6185c24b958b045293005517aa07b19d22b4a491694b3, 0x590683c0a5c3dd407b96bd9ba19211316a190041d4d2d52cae1c17122e5ee0049a45ee7313235b0930033e1a0f7b802a8bd49bed4e43556360f7b5028648f676960ce267bc96f8b3, 0xc80130d1ace291a1997d6a60a0184c6934a2ca7522f66eac8b01d90b20fa1900235338a5a064b26826e2dc4c3132d834f7505065aa60c801338a0cb0cc06783bd94019002d31493, 0x322a721001248ed57b8028f873462569385c13672496e2da74599dcf19f8c1397ddcc31984c150b468663e9153001f91e3da4400984ce28331d53c1e2b415062e48587b1a0ccf1, 0xc5526954ba6565695aadd7e9f60a8586a56490cb604d18ae24e2d08a05a040080b242d89002d2b35aadd7ec161b24b71549a552e994fa854a42963934229026505a0400aa33ecb2d, 0xca61e3176898c312b7b8028ef75c1108ad759354cf8911e39dc131abd06a0059b0c478e0051cceb897cc0895967cc6b549a68c2943c771623c8e72e24018aa4d2a974ca6c0a9a00, 0xfae9a625198028f875c1254c3519bdcce6a6bbcc70330051f0eb49c4e6753b532e092b26184ddaf7959bdb8f7004f1152b0051d4d875c12564c309bb48eb9082d271399d4ec6acf, 0x1804eb57476d66eb76bbde11458740cc00a61991488d7c388d9f8913bdc0187530d570475c8cc4ebe7b9a8d294690803ec619802a8cf7b8028f875c11d72a61a8cddc67352f98820, 0xa38ccceb35904dda9836b714c6f10d35a45e09429a400a3b71d06f2c52694a60051d140aa559dbb49b45a4f76bb51b400ed6104c6a00c3a9866330051c6a3322115aeb236bdddcc3, 0x9d376765a9e1b401471a0cdae2160bb1e42eb6dd2df75bb5c2ef78b9a2ae4dcb8b210cdd5b96824ee328028e3333acddc35112c9a41336bc63aa636069aaf48b8d144a932ca86800, 0x3f88400ee86349ee00694b844f7343b614d20029c877ac29b45f86850025c223042ef58517e19ee009bab569389c9b4c13a24ced714653506874569002793f9ea98018a5a4e2724e, 0x44c6a4e9e4fbf86800c552694344b9c608f964a190a057f1680cc3028031549a52d22c737dc113a8a423f1bb021e0d00147198d0caf7113b5e435518856ec327525914a29225e6db, 0x6f87c94465d87c014797cc04331a4d29914dacd699e33178eddb1d132613aae68b74a41659bba2e931a0031549a50142cab54325087141b4068fb2ca7514c27f0202c0039c2e307c, 0xfcbe6033acb3e635a4ba6692c8683b6947417b756e9d4e019b8e87321494e0108028f2f98086b331ad53468b20fbb542ee861803e00a3d2694c8678cd307368b70109d73b7508c9, 0x451bdb8fb240987cd65f420d2a251bd068003822dba210051c661f10a512af276b08ceb31a8d0e0dd0522ecf68b497ad518b58ecf4dc0f8028e954a5269b4a2f22e311e0d0d00147, 0x51c9c606eade18351326164d18b84c14188e99401471e938b4dd1e80166ee1a89930b26884c33170c4751a9d04245cf0f1e8c6343d0051c3eb49c4e6753b5c0ccdb3c59885dc35, 0x3d17a0e3d000cd66200c3740ce323358d86962064007440b2c3000a38ccce4e352dd8820098028eb49c4e6753b1ee30cab3770d44c985934426198b8623a8d0502122e49047c6208, 0x160d00095113ba193756ce272609d50676a60f8028e590c8028e4d098028e6804000661f5a2e068cf0425d32d0783b426b30c88030dd4ea700c3d621a5ac48233980c00a3931fefa, 0x963085a340686dd2c56613cd4d8598102a008655068996786da09b38c4e20a9524b0e200c6d519f1354c56582c06ae8e200aa2f54e43556356edd4c899dcb82d0124a650055174d1, 0x388549f087c0350b2c701048200548fa0ad84293c015467af4765f0ac209e150013ddac20713c010caa0b4680d0e86e58c5663408276701d4a6eb27802a8bd2f8ee3d0c67aa47c15, 0xe3219e74208023a09a0bb4be1f004743f54aaaf4835840a089c4fabbbaac99168d19f8d598763cce048240081413fc9e008ed52aabdac55eac3432c323c9916b3d6e1b023412122, 0x892641c00aa2f6b307ad570beb4af582c56329839da9967d941c00192e01d65612641c0083a9e3d0d4725e350e54a925853005517b598e916b43baddeebb7c2d27167241736d10c9, 0x2641cf31c923b1430c4dc515715829dc8200aa10f1ab34bb42281719002a8bd343ba3a5f07205558d3a25e07145605401545ec76191e20ad271394113e749c494ee7d400fc1c1c15, 0x5517b598ead01307ae29cbf5e863b6c099b133ec76504802a8bd5a4e2733a9dc743e0976934be687762c2a328f14d38ff048013a9cbd628b44c20a2cdcee61bb1821229802f58a, 0x72aa00157719cd05a7b3b5ba2e13149a809005517a324c9a1da1500474123baa566b55baed7ec161b24b57b68b3deefb7ebfe030245864781c9c5bc905c9747341ca1c1f613060e, 0x8f27248e817024010755403041504b70a336570540100500c2489c6e9f5092a80ab02a002c97e0e4d6e025407b9227122dd21838011daa5657a0922d68775bb4576bf67b0586c92d, 0x24358d6c4070f42000a39601c008ee28d05f83def180e5a5265f7da5cc2fd4c995fe9f33c05426981a94d42a09500c248b32c271d8fc90a18fa8479b25fa620823e34ea2d8240009, 0xa3cbc3000678cc0c0859ae020205cb4048100001826cf198216610c6055f64d621adac4812ad9e20a0c37420000f8ba0c4d0051cbc2e0051c981f0051cbe150001826081986412dc, 0x30ce934d641482a197da18a2856eaf95cca7022d3816028964f17560140006ac8416949a6b20315a290544019993ee66519a2ba6d35080028f4a2900262100c0802000a3cc04000, 0x889ac48be2c800457cc330940a12cc9224890b000260859d9ef13c0b094a658b4056ecfbba16dba0a5b0be162205000f6707716c01389c96001479d14c01479d8940147bb8580010, 0x4e3fc3400a38984c0026169166e7730dd8c1090980072701ecfb280d001a4c37ba9c86aa0d5eaf785c505969389ccea76a6a0ca144a307ca57017242e5ac59132f8d6697a05c00c2, 0xcc0b37a459ad97a0a62002b3008006606040400a1305064421a7db71dc175c056eb7417a8123244e01400060284c20081986442fb6e3b82e151f121ac6635c5d7c1a7c231ce26, 0x5821661c02b42b21383d682ab9ae3ec9b5e0cd82c56396a592e24789acbad4721280c00058042608598796c0a10865dcfb07856f78502960a625535068728a28fa8c050051c2c05, 0x4161304561661c0f2d80b556801814102c14c4a14c606412fb50bb92e324dc4e3c624e3bc7a050000410b30f2d82afb0ce2e8544a3121c8d62e8500147ab0400147ab8280001, 0x1380c000b00d540a130456014102c14c4a060abec9a19c5d0a89462491d6cb90f07586ba633444e6b2eba5de0c18a69d5098d98c0c0005814278c0c825f6dc5090e3c9c27bfc8206, 0x7db702a45249628c53a289686a603000176b0359e7919b4894b053030028f6a03000160509822b20683d682b5c7dd783360b158e5a035b125c49e46b92410b1b80c000101879c4c3, 0x80c0a1ec701814b722115ae050051c9c0a0051cce060030964220280016080280c0c199e094a658bc88ddc030002c0c030284df6dc0a91682585314c4a060002c02030284c0c19, 0x1ac83c0c599b418000580406b20e8780a5829896780c61b1928957907c1c6c6db54960c0002c02052c14c4aa69e00c0d886b8409741a1b5573453251a523f064a01800a39802000, 0x76bc872947b850000b098300a582989678034aa28def77d8e486f6c40e186b109050000b00814b05312cf0066d10acddc1e1aa28de1363849d889373fc26000f839fe13000041605, 0x610e43aee5d3451c374648c2800a15102600058048a1f0280c1cfa6d8b8964283ae5221b4e8d07aed06000020b02960a6259e298181324d18281f073e85d41a1d140a00098300614, 0x82c3e060280c18b20f07586d1631b1aa4b15385e0823c3341800058040c05ac80c8a492c518a6250663316e209d72bd60b158e5a14168d1301b0ebc58a6c06000020b2281406ed, 0x7983c01472d050000159bb81e12763cd34697884c00974dbbdd86a3484566f509044001810034000b0081406060f831661c0f315a0c2591b1ac2c68bc5d6974d836203608ad41800, 0x9883418030e0798ad05cac98e4b238a9a86a770e424f607800020b02cc41a0f68ae8141c682e4500a002cd6e0a05000160106014061b0eb15a0c70884c146a5bb74298c084301e12, 0xdb441803793bd301200004160a02cc41a0c0184436d15d2692c28763c9de346bb547036351a5ea1100004160f05016620d0600d724b238a9a8c3353143ad15d0a022000082c1405, 0x5045a01b07bc0243425b5c0600058040a116806e620d01b55e0340900016010901422d00d83cd4696303c000105816620d08b4036ba688281803090adaed42484800010581422d0, 0x6e85c000d065e4782a8605800b3618a8240000b016028252fc38c603021aef016044000c06bf1ba3c07800060ba6834000305ad018000294814000182e92050002c020302cc4180d, 0xe06c8aca59af0a0100a121b05c01499b26143c0dbc3a0c00002175787036c6602c00c086a8b1e4f04d05c00030583414010886c3ac95fb1410150cbeca2120b358504678b60ec04, 0x182c186b0e06d9450012cc884523b79ae5601000020c0d870d606012f088456b808000b018281a0108051f81b6514094466f361105c013e64c4001000060b05004180d0b9ad5ed5, 0x8e95cea7e75868000a0680c16150cbed94112b860000d05004060b5fb2410100a315f81e0e9d994d33a85c000a0682c06010b9ac300264afd8a1e0e84994100a1d5f8d33b0080001, 0x3119a81600030884a5e048000305804140c0680992bf0b8483cc50a8642c180d0743e3a250a64eda6081c0e006a2c48ce06d2200edb0f8001a0a0c8545c0e93874000a0685432fb, 0x831fc040005030020d03abc38086a91566100a4780cf67a29422000082c060d0506d941c0405432c67d95c10000080c160c050080e1c0db282218090588ad707159b6070004966bc, 0x683c22b70f2713ab274054752709000140c4e274884574044000106008381b042cd8c44229b1ae0700004140c068080eaf0e06c10d5228ed66b75e0182014243523c3a08a8d00f3, 0x281a05a8d3820110051ea01000014060ba6014000a028400a00a3d2c20000682820148f03c000a0182c020c0683c289d4e01d92115b810243b938e9b6e543921c00400028020c, 0x3bd80c060000c160a0603c0a1190a11920876a2844dc080000a0a0680418030580942a3b6dba9c10a8c8508c90e06f1cca353a4e8726981400030082c1e07773250876a9b40220f, 0xa9804000403a180e00008281a0c038216cdc0f2756efc1e01c000c068280e451db75f69d04000060b00830040d078142159ad280600664b40aa883b2cc3cb6670ec27061701c0008, 0x50640600010100ef601000060201000140d011505c0e7d00800050580d92030001c0806028001004028100007042800e000203c100003832b407000041759038000211008000e01, 0x2018041604048040002]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 480904 1814388 autsM_0 autsA_0 autsB_5 specs_5 [] 9 9 511 63 262 49 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1814388 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_0 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[3,1,5,0,6,2,4]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 775840) = true := by decide
private def ptags_6 : List Nat := [0x5e471000564710005e2710005a2710, 0x568710005e6710005a671000526710, 0x564810005e2810005ea710005aa710, 0x5e6810005a681000526810005e4810, 0x5a2910005ea810005aa81000568810, 0x526910005e491000564910005e2910, 0x5aa91000568910005e6910005a6910, 0x5e2618005a2618005eb210005ea910, 0x5a661800526618005e461800564618, 0x5ea618005aa61800568618005e6618, 0x5e481800564818005e2818005a2818, 0x568818005e6818005a681800526818, 0x5e2918005a2918005ea818005aa818, 0x5a691800526918005e491800564918, 0x5ea918005aa91800568918005e6918, 0x564520005e2520005a2520005eb218, 0x568520005e6520005a6520005e4520, 0x564720005e2720005a2720005ea520, 0x5e2920005a2920005aa720005e4720, 0x568920005e6920005e492000564920, 0x5e2628005a2628005eb220005aa920, 0x5a662800526628005e462800564628, 0x5ea628005aa62800568628005e6628, 0x5e482800564828005e2828005a2828, 0x568828005e6828005a682800526828, 0x5a2730005eb228005ea828005aa828, 0x526730005e473000564730005e2730, 0x5ea730005aa73000568730005e6730, 0x5eb248005eb240005eb238005eb230, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0x94462010b9462010b1462010a946201, 0xa1882010bd862010ac462010a446201, 0xb4882010b9882010b1882010a988201, 0x9c4a2010944a2010bd882010bd08201, 0xbd0a2010b48a2010ac4a2010a44a201, 0xa44c20109c4c2010944c2010bd8a201, 0x9ca22010bd0c2010b48c2010ac4c201, 0x9c883010bda82010ace22010a4a2201, 0x99ca3010bd883010bd083010b488301, 0xbd0a3010b9ca3010b1ca3010a9ca301, 0xac4e3010a44e30109c4e3010944e301, 0xbd0e3010acce3010b48e30109c8e301, 0xace23010a4a230109ca23010bd8e301, 0xb20c4010aa0c40109a0c4010bda8301, 0x9c904010bd8c4010bd0c4010ba0c401, 0xbd904010bd104010acd04010b490401, 0xaa4e5010a24e50109a4e5010b524401, 0xac525010bd8e5010ba4e5010b24e501, 0xa4a250109ca25010bd1250109c92501, 0x92506010bda85010b5245010ace2501, 0xba506010aa506010a25060109a50601, 0xbd106010acd06010a49060109c90601, 0xb49260109c926010ac526010a452601, 0x9ca26010bd926010bd126010acd2601, 0xbda86010b5246010ace26010a4a2601, 0xba507010aa5070109a5070109250701, 0xb4907010a49070109c907010ac50701, 0xacd27010bd907010bd107010acd0701, 0xa4a270109ca27010bd927010bd12701, 0xac528010bda87010b5247010ace2701, 0xbd128010acd28010a49280109c92801, 0xace28010a4a280109ca28010bd92801, 0xa4a290109ca29010bda88010b524801, 0x40bda89010b5249010ace2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1c4000001ac000001a40000019c, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x89400000774000005e4000005dc, 0x8dc000008c4000008a40000089c, 0x994000009140000090c000008ec, 0xce400000cdc00000cd400000bb4, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xf3c00000f1c00000f0400000efc, 0xf44]
private def c_6_0 : List Nat := [0x3e44625138a0ac6a3d71b3c434a8ab744c6e53d2c01103ad29ba26372c558273911ce0f25b91a9400881f0eb4a1337cd05313a8a94005889dbe6e561c88e69792dc8d4a00410ea75, 0x6f53810487824a984800021e14c393cc134f242cd104a24000906a59920007308baa9e00882052823a70029a6a781b81094a680124dda61b9e14d00032994c0000c2ce3a60022075, 0x71acce84d0dc0ca21c4419400730897dfc1232a3cbe00045329e470553698003da1c454d0002166cf3a06e06ed288708e0a45530000c0b33c94005844104753e44625138a455514d, 0x244410465a8286a20c4c97cca0088208f87550b8ce8164ca483655818711e3e2da1aa2003ad39e66e04252a00079bc8e4f300118de0943538014b242c220823ab7a9c4a49531425f, 0x8820aa4c350b8ce8164c264362c748157eed2d1a5b4bf00440f87507339f05a160418c7b1f8b001103e1d69cf337021321e4b9c4e0546fb0ca6c3001d418992fa869c0879d48014b, 0x4e9496a9f34895c8cd1cd3001103e1d47c465152c01103e1d4f47e1f2fc01103ad2d044832afc9499a99ccbe117f284254c04259e6683280166cf269d037030e1451153001969648, 0x1d074daab00220753e44625138a456a955001a0a6a2aa001bee038b7c006557c41004a4d2090a95a633ce83a26c0ca23b4e92801103a9f2231289c522aaf571cc60fe18afc1f4b, 0x3399400dfaa1a0a62460870709b6686c5ace25002206540129a882240302ce3a830c9000251955e266f89eaaaa6e9cc60716a35000af1337eaadd38d59c75737aa9540067b8cd557, 0x71a4d28dd0d9c600da439312600881f0ea5a11995263e2da19685d07bf1260088209001e57ac0ea7c88c4a27148ab0d42e325168ca3e29a19681c2ec09b0fc1b954c4c52500196ca, 0x3a91c7e7f6113072ff67000eac54ca4836558107096864796d94007fc0276984c8618a00a824de06a01a492600041b928930044104802524ea00352928004a88209001e57ac0eaa1, 0x3e44625138a129951561a85c6d40f07530990d8b1d20702bb45800881d4f9118944e29156721e9a7b2a1a44ac26b8e5a800252c2208249a8550e3650799c87a69edb82565002207c, 0x3d9fc7ee500440ea7c88c4a27148ac5d26f172c6a371c8c885badc131b14e6c002023b19004562f198b802200c15a009400881d4f9118944e28821654a2aa8498b000b0882089075, 0x8ca69aaae241d50ece26295a0da351cc74e38d80276264a354741880b54002c24440946c8ca015c1e673950e288c800d9103a8f4434a71b943cc54c86e041c1d92cf51900440f875, 0x1db61b000881d4f9118944e29156e8994e81029b9e2a700396207c3a8fd464703bc5de728e00221194d0b0ea8057899be27aab75aa718d835a0b52646c002c57899be27aab74e310, 0x3a9299e3a80408383b259e8940016122202b1eacd9ed81dc08745040a78371c4d0ac01103aac57e3a80408384b4d27e38d800122202c8ca6a362b1e88638a7a538db09fa58b00027, 0x158ac011015a0232af570b090753e44625138a2152b15a633c7500810ec96bfaa275685207adda6251580059103a9f2231289c51ca1e06a692b1c8aad4d25451c64002b578b09110, 0x58441044806265005f508229e0a39351e092675341800880ad044a3983024997f044940015ac2208216120ea7c88c4a271459b3c39022806cf0994207846896f33a2a4a00440949a, 0x88120582b412c094bf0617c3c983c03000cf599d58a990dc08968644090a4d3450405cbc3c000580c679297e2b5844104483a9f2231289c51361b804089686450919cde8a97c002b, 0x401f0ea2c72d347a3f6713184a8390b0000c6638620994c0b17e38ab84c24117f0b0001b0e40870006638459570dc09ec38073d4580066384261115bf4342e7a8b000d0721ac5600, 0x6d168ca3e29a18d40016441009906086a6117e84862bf2f80091573a06c39032500022127e92001104026418e1660b1603d2455c22fd090c57e2c0006db03b8112000c506331c310, 0x35000565f5844132980604490fd73afc5c0573128002c882013298061f0946a08bf5f65d479e056368e2d4d656518ac00132f244f00006441322c2517cf875a9d5cd4713a06d4351, 0x15a4a2a2c4c830915361b8ce81b0e40c940088265300c15928bee607839fa2b000140cf22f80059104c92aa62b2fac1300c3aafcd40e73015e4f0235390d513412800fd738b80ae6, 0x6f1c49400582b87a2c000322099160ac94bf4b14ea6117e8c56024173445600880ad247c25258a6bf3ac4625138a45532980630c4eb050890cad12d039a45300440ea7c88c4a2714, 0x5f92c768a54338700015879ca2c0614cbee30b3319c714394c011049b0cbe00881d4f9118944e291536329275129800561e72832207c3a84490fd7dafc625d582445c3f43894a8d1, 0x7400c000c15878709b25049fb103e1d4c865480f87e665e14c002b0f0e1371040b94580c29b3d66160e38604031d141508967128002b0f394580c881d494536785836e11c4020403, 0x578f5ca814d1f158a302979c4e40d128011001a09340c3e3f5f6312eafd440f03399c47215b95461a2f39070008800d042c190e5c82b00032202b0f0e1029b25049fa3029a840609, 0x28e20034d470f8e45a9d0a8c04a970a6008800d049a061d40ee6778408eb534a5450716e89902b1070c5fa4a0044006824d030703057a047a0e729280e72730e0000c7d4400682, 0x5194d985f5a97820fa1580007103e150e2952f802200341268183d190ad00af720c02efd7a8c41ebf15800711001a0818e12514c7a32403902e4a00440069a061f146532f041f453, 0x5103c0ce21c8ddf02b000e220034d1d4942b03811e24729ad4d669490ac0110250ac089901a680e3841030f8107d388bc180d31a06195f8c476fd60190a6001c440069a061f0571c, 0x1f2184827698e000e58800d047c3a8fd0e54142546e00160ac18e2733a47272720c8011001a087aaf16268182d7e8b81ebf18802200341268187c15b94583d192bc60fd7d8c4babf, 0x5e4706407033ac640015c40069a061f0eae518bf06438031287c5d5caf1d6e8248e0004a15c4006824d01982191dbdc94008800d34bf5101894001bb94622c15c4006823e1d57e91, 0x67b8e20753e44625138a3d2351729c5a305300355bab13709d5872239c1e4b72314c003e233047c0003819d64900440069a3e1d47c321883e38bc1900220753e0f8702b01a69f85d, 0x7b9d05a001c0ae20034d031c4e674868e4e416800702b8800d340c1903c94e2733a434727203c003815c4006824d030f8751883e38fd5e039022d24a9a96461f0edd04bab94c1e00, 0xae200341268180f5f8b4631c5a8c8703b249d06af9570b81e0070b30d6490033dc6701c00220034d0b4631c5a8e0187c7228ca85f662482e32000e0571001a68182d03b9034f5, 0x1733c42af550984edf1680056e367c4006824d0f442a7a5084011001a086aaf1d55a062e1d934a29d170010a79130b8002b8800d04753e44625138a0e06aaf1d40c76aa4ac54d22d, 0x15c4006824d031c2ccab8f1ca100d3d41800078ae200341268182d70b309357172fdb02c1e8bd5ef51d066062c000ae20034126877036d8e84eaf598f4a11c4f0b8002b8800d042d, 0x6fb68de1856a503e0f0000e080c004400603001f0069a1583c580c611786efc0800c002b8800d040c3a33c42af550984edf0600057103a8b01874718e04272402942e47438b0000f, 0x7b87c000802ba40a0001b9184fc2f0a91c6763b201e1f2d085bead2d9bcfce90303c005c2d37db4273c9408ab61080166d322910b2575b07c000372309f85e33b2054cf71bdcb85a, 0x3258e6715800061f720a8f6c22f085348c3190ceeba59148b2b830320aee06d25c481b41ab5c609138023f352f08400e40fcd4161f0007d34980f07c00e40803c3c9902bb43618, 0x111cd28703000060c723083e2102cb5f92c318ac7e544381400e461084bc271598c0a050003c0a050007c0c9b02825da050006c30f704800581c770240ce903001c6f704865dc2c, 0x371bc7110800062a081fcc65e1587c00100e0400003064b66d2c9bce2720f904848e69438716a100780134980f0700009844ea150c078001203064181200018320a09000325734, 0x310bc001c0f264360e7c0b800f1779c85a000480c0a0f0fb4059072a080fe2c000300a0f0fb4071209091cd27b10894daa02c89d66951418576f8280b0008d6306c5000141c15627, 0x2ca54e4285495c44dd11000120383950407f17000060c028183efc6821c54473fc84bd201600012050787da038160700e2d34c1c5c8e4a9c5ba5a642341cfe1799c3e0065b1830be, 0x458140009063a45907121b9e64634218480067acda6512ba193ea012090008e459699eb328901102c000700e2d349c014951400018050307c5838174824247349ec422536a804ee9, 0x321f580301dac40800018a4ba7e1100019204722e445a91a152b242210096bd0f800cc5e470280003060140c1f7e0883807713a45a72050a08ee66803454990c40db41912318bc60, 0x10a392a716e9694823132ac3e00020a038070284c3c9908be036187606c000901c1ca8205181cd22d0c800061c02b40e61009be8540a5181dc42d731c808990c40db4c60c87c44fd, 0x1f3b80201004d2566800a1802008f4402833259e80800024d26a0205b9004000601438040cc82421b1596442697204ccc8e02000181c0206641216101c50691086d2a1f138943600, 0x50426170c15015fcf814848fc7a4d98884e23b860160001804040572308e666020ad1c637d0a8f643592e0b2416415dc0972c044907e7e8a40c00060b87e8702000191f9a4ec0806, 0x9f5067f40010000605010040c0b17011a07f398a9f40f008001803030040405904848e7b43880422536a804e95058451a942b82c00090600c040600c8242473da1c4021368944e95, 0x1804182e43932773ca24f405420250d8a04000241801018b90e4c9dcf27a043fc1c9c36030100006439ec4006004ecea47028fe02c23a01800471fb08fe4f1ca700a009d9d67945, 0x38a1d80f000300203058d0987b0e06820e27b81ce61351be8140a000123e0b0000c180102018684c0a870321a5a841c40751979f8fa3981000019d87034060300003017f9d00c00, 0x64841e000202e400e0002c1801018101034261ec381a052d41ea315965aed938828000c01804080b1a130f61c0d1d02e99458296a0f518acce59473019a08073a810000082c381a, 0x4599c0e0006004060f05810684c3d8283a1c08a8c0e283487c2200060040604058d0987b050751c672e22e549508844000c0783a512593844000e05812460e0003c180e91038000e, 0x70224c0e000400808a404000100603e8e1000028060da3040000a01d141a000382e880a0001c0c060001c1d2404000060c008101634261ec381a040283a8e08ad420e27a81c1aa3, 0x87b10ec74a1828000a078361c0a000281e0d8682800080202a160a0002008098482800020382e840200028060f0380804000202c188b95030000c0401e520c00038180f938300007, 0x4381692c46b1540a0038959ac7f1003801074aa38aa0d000340e0499010000e01836620d00038160898038000e038125e0e00038060d97038000805cb01c00010040e04050308267, 0x60180ec5491d01c08000140c87028000c010582012100383c060c051fc22c5491386c0d02814000601010020b0402420070780c180a3fd0e664e1b0340a11001da76750b07a020e, 0x202038181803028380200040126602000080274008001002a1808000b040040a03]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 480904 775840 autsM_0 autsA_0 autsB_6 specs_6 [] 9 9 511 63 281 35 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 775840 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_0 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5],[1,0,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 249632) = true := by decide
private def ptags_7 : List Nat := [0x5a4710005e2710005a27101000f38b, 0x5aa71000568710005e6710005e4710, 0x5e4810005a4810005e2810005a2810, 0x5aa810005e68100056681000526810, 0x5e4910005a4910005e2910005a2910, 0x568910005e69100056691000526910, 0x5e2618005a261800569310005aa910, 0x56661800526618005e4618005a4618, 0x5e2818005a2818005aa618005e6618, 0x56681800526818005e4818005a4818, 0x5a2918005aa81800568818005e6818, 0x526918005e4918005a4918005e2918, 0x5aa91800568918005e691800566918, 0x5a4520005e2520005a252000569318, 0x568520005e652000526520005e4520, 0x566720005e2720005a2720005aa520, 0x5a4920005e2920005a292000568720, 0x568920005e692000526920005e4920, 0x5e2628005a262800569320005aa920, 0x56662800526628005e4628005a4628, 0x5a2828005aa62800568628005e6628, 0x5e6828005e4828005a4828005e2828, 0x5a273000569328005aa82800568828, 0x566730005e4730005a4730005e2730, 0x56933800569330005aa730005e6730, 0xb106201089062010056934800569340, 0xb9462010b146201089462010b906201, 0xbd862010bd462010b4c62010ac46201, 0xbd482010b4c82010b9882010b188201, 0xac4a2010a44a20109c4a2010bd88201, 0x9c4c2010bd8a2010bd4a2010b4ca201, 0xbd4c2010b4cc2010ac4c2010a44c201, 0xaca22010a4a220109ca22010bd8c201, 0xb4c83010ac8830109c883010bda8201, 0xa9ca301091ca3010bd883010bd48301, 0xbd4a3010b4ca3010b9ca3010b1ca301, 0xb4ce3010ac8e30109c8e3010bd8a301, 0x9ca23010bd8e3010bd4e3010b50e301, 0x920c4010bda83010aca23010a4a2301, 0xb4cc4010ba0c4010b20c40109a0c401, 0xac9040109c904010bd8c4010bd4c401, 0xbda84010bd904010bd504010b4d0401, 0xb24e5010aa4e5010924e50108a4e501, 0xbd8e5010bd4e5010ac8e5010ba4e501, 0x9c925010ac525010a45250109c52501, 0xbd925010bd525010b4d25010ac92501, 0xbda85010aca25010a4a250109ca2501, 0xba506010b2506010925060108a50601, 0x9c526010b4d06010a49060109c90601, 0xb4d26010ac926010ac526010a452601, 0xa4a260109ca26010bd926010bd52601, 0xaa50701092507010bda86010aca2601, 0xa49070109c907010ba507010b250701, 0xbd907010bd507010b4d07010ac90701, 0xbd927010bd527010b4d27010ac92701, 0xbda87010aca27010a4a270109ca2701, 0xbd528010b4d28010ac9280109c92801, 0xaca28010a4a280109ca28010bd92801, 0xaca29010a4a290109ca29010bda8801, 0x240000000c000000040bda8901, 0x6c0000005c0000004400000034, 0xbc000000a40000009400000084, 0xf4000000e4000000cc000000c4, 0x14c0000013c0000012400000114, 0x19c000001840000017400000164, 0x5640000055400000334000001a4, 0x59c00000594000005740000056c, 0x5ec000005dc000005bc000005ac, 0x69c0000068400000674000005fc, 0x89400000774000006c4000006bc, 0xabc00000ab4000009940000089c, 0xbb400000aec00000adc00000ac4, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xe8c00000e7c00000e6c00000e5c, 0xefc00000ef400000e94]
private def c_7_0 : List Nat := [0x19e0f1a930d87c42563780067418dd1c911f8da34684102c260c72a0c0067418dd5a3f8d2080a846e801bade6f991080033c1e1082848307ed241801048342069040077418ce67, 0x32b914c495d00186d630aec000b5d1a106004da0d14bb6f2e9040c72ba454e453124540033a2912de4103174e509908926b1b0f566bb0019dbc82059acac365cae800b95d2ecb6b9, 0x6f08c14a76f8023484410300ad25d00054ba413f62f200e0913e2a000a8188353b95bcba5d000ced26004cd6681b2e888425c9a952e9993bde01c998f9e4f37a3d5ecf77c3e49abb, 0xeb7c00e45312174008c88d34007339dd0654c801ba2a1500054ba6fa0818c06917630ee7c8953119118a800984ca686a980019d4ee5748f9ac657229892f9001840c7c77001fb20, 0x1c3bde1194e3c89cf37a3d5ece473125dada333a000a4438a1cc00722dcb4e40019d80d22ec613498350b9da0e1b0f9580e004613498542e85665368401cdf3e3099a6307000d071, 0x3b2e801200519400d207468060e00349802a41015085d7734df20e741a114a809bb574650839cfc5a5c3089c1e4583800c26598d84002a168f05a0019d80d22ec607c8d4a0d9726a, 0x608015a4e830ba68e06b1912cdb1a4d400671f27844622f24e6800653443a22311792706003349cc950b8c92a852929d00076b8ccce300430362c5fb9c00674525c7cc2001941e58, 0x998d867f07980006732c22150b739801eba3b1f0a0635b9e1207d1a061da60002080ad3031d8f850302ad18e31a18000670719454ad2aae4d5081242a16ba6108dcee89ab059863, 0x1208cc07f78b35728c5f93570ba74180006777bc1e2658442a16b94104c590d63438690f44c40931154129467307a30005d0db25429e65124fe0033bbde065410a8c0f12e86d94ce, 0x5c120a8480019ddab868afc6c4d452a03cab64a84904800188a6ae55800ce6b340d9180033838ca604c1a85c555c0d8a89e0e92cfe600032d98cd319fc00670719504c1028a9def0, 0x78091e29b452e5e43e79a35e83826bd5ecab09a419cae031f0dc1f03000cad34903c3e7c57000707f410149cee69a486ae6480f5200041015daca77249b430558010498351551813, 0x19c549907195040684a1210052aab40c0007195042a609800c5d241a114a209890b8d135234a8060019c7c8d1b2e6103885272164d8632884480019cc00e32a098205151fc90ef, 0x33a080c2a4cab5a4375c9aa10ba1c89212a34e0ec9c164da5c7c6809bb5944d47ad860160019cecb95693a11098542da46a1208c1d353f325c616162c42c00860381c000d8b1940e, 0x7dbbde02484c29c2fa0542c460e793cde8f50b0e5d106163add86615001ecf77c05800674b8f8086805002352001829a4030019c0c1683c680637568180067032082c3f02a102c00, 0x18000cf19019a448cf030a906a77290854004d0b1ca2a003a9d6ec33018000601a08540567a11ba0c60175dd187ca0c4a9a4c00c006701a080cad690317ccf4cbf0aab935421744e, 0x8b8705400019c8d22a56b48909835098aa9915000481c8cc6090004100ce4692ec60fe1e2fa2d304e8c89054303e12026853d9d434743d0f4540072bb5704d72320cc4800084c292, 0x2e81d2cdb1a1740070409bd00222e800ce3783c60d49a1f4d0fc1a3b1cc760e0019c543f568dd72d22b8e5384e839a932248442a1682018392e0a381719eca098280003349c854fd, 0x1bae5a4571ca709c5d65135db0705460d49a83325c6662c2d8c200429c01c600019c543f56b486eb92b8e538990541cd4ef783c9e6f47a859f4fb7e33dec4e122080613429c01ce0, 0x546a1308018dcd272261fde21e4c3bde02a0019c062a1fab5a4375cc1cd4571cbbde0994e0909c0a793cde8f57b175dadc65180c29b328cd92db31028009637820ca00338a87ead, 0x92c6e052480c00af1c0e48d81211217400fe7f95c00671502a348284c217036199fc969e38950169919800ce2a5c00cd8ad0546a13084217d80ca2f12da3182a26632264c0cc0067, 0x81c120a426f8113c544698468193698400671502a3509842b5085d3f97d8003363c4c098132646657804060704829093c545e33992b729184006777bc0c0003380c546c0546a1308, 0x1800ce0a8d209085d3fc2610f130260662a5697d800336099325780406070482909be04308751a7a4014ccc003382a348242174ff09843c4c098198a95a5f6000cd8264c95e0101, 0x4c0a80067052e4d5088913613133fc522c1b8a9a0842a0041e2e4b05000ce030542634848420854ad360ccba7f7897d80604c15c4d004cc06070482909be04308751a660cb256e53, 0x4c07510293d00028820905000129304800069304d04660002ca89930800668c2e92c66003fbc43a604c174006715029726a84136127f0d970d0d11c1593833000a8968c3fbc43a60, 0x8a082643221a51c0c02b3d2000019982282169113044000983cbe4e0b8264434110000b0838900003380c86a83927c280c67b8932be028409ab95a94d424a529e8aa8e3d000062d, 0x410197c4321094eaa7061100044150a8006608a082644481100090269fd8e4b299e120005cad496533f240000333998228209908867a4029c889034a28182c4c9a8aa440019c0666, 0x131a40e000ea35145e0f33d3e2650800ce032110c582d450b00003338a8d644300b036069349d8cbd3fbc4282e9408846b9429ee684e390fdc0d8121bd2c070380006674c3f43a2e, 0x1b9e800670181d56fd350a8ba7f41260868a0f0bd427a481e80067151fdfa6a1b2b07c5e422ac00677e9a8af008092e04ac2e0a80067018a80e66219082282098b130a15f02d4e0c, 0x1dad8ca00440a0409d1000006672181a4c823d4ca6727944a6552b964b65c3f228500e6c1bae6110a85c30fec626ab0bc6597889363547a1876350000cce987e9a8f4060a0bcd26c, 0x122a1e2c653accc43c681d020350000cce7a3010c0d2693ca07e3517881e2372597160220019c06439301d730859c2a170c3fb189aac1f178c4d049888404732ad9785b100000647, 0x3fbc49ab91a800063505208440734a38280548365000868a000003111e80eac5e0d45a6948850241b41460fe044d07508d99a020fc350000cce223d1800d2693cc82928999a47c5c, 0x441c8d21c3fbc49cb91100006670a04904044233c7c0b0629d10003380cc00a4120096b984136130a2e42da30c058b57c690a200007f7893572800000c447a300d5002d03050e41c, 0x2181a4c143d8dcd4a90d8f8407f6f880006701888d607560d4f67a1b90d5206100bc6a003380c44073a9c9563e0e1805aa9789e800030a0480c2d350a8ba350001cf460110d500ac, 0x1104814205c9aa104d849fcb81b689a0ac384e01c001211230ba4b100004407561ac6a2034830ba1b1504800033384904143542037098c1fc7c9a2f29d9e0c060000667111ac0eac, 0x5000066719829044b3fbc49a604c04808aa0a0bcd8691b84800033382904333092de2604c1fc9a5d1b01da2133306554433f2294e530f098e49902955c0af32359282909000ce07, 0x1f2e55069390909ca75e02c4410043544400839e0e83c11000ce03218b5106910000cc2c09800cf0784424d40a0d9711a120019c060a19849726a844489b09899fe29168a90c5880, 0x9020c47e04000066783c22127f3546232221f84d582003051786c12054102657b5dd2590a80020086b89801073f1e0b6523b2c4fac50a854006701c1cd413560800c14410121109, 0x4585400671b8480067052e60e6a84208c1098542c25183fbca32f37a3d426ac1f010410d8743e21117b0887e1532a18102851a941608000280e93188a16cd72c0a0000a839a826ac, 0x42b11a660c84c681136820000805054445c2e8c5220800028fef12f1810898140a40ca1178c400670190c5e00018bc5200338f850008d2110404110001012441a4e44c3f9789c1e, 0x5020d61d429ecea0e0700014083581d58441a180362c8b9fe30f1032a57a1d4d2e422853d938e4390a21db04912054de1a03800ce37839d8e63b0a800ce3f0a0000614088001407, 0x313069390782a000626022293483800fd352605e1203044526c06000cf0105000cf000400014083581d30440e8a8fe070001c14083598036f10704418061781c00073f9790828, 0x3f85510710c86c50bf420940a0f0f2389c1d0b9e4f851078000eb4641443a0003a65fa6a38864fe15070313ece2aaf03a0f0bb841e000185c2e003c9f09e1d0019c841b0019c6c19, 0x382014716f0a01f1b844723a2c0aafe3e2304000cf1e0a800cf09078000e081104c40025fcc84733050000efd3515d0408050381f0214278e20b0233c1000038380c0c7ea08d498, 0x150000e0a11008400608a08093299c9e5217958765b2e97a2c26bf05cc2629c271b091080ac2e1830131f8f05013000cf2c0e800cf2a0b800cf0a0a8000e0838a31bc288403c1400, 0x4104d7e0b020800d3299c9e5217958765b2e97cc2629c45844504e361204cb118a1854a825298e810130000632188000e0a1008805080ac2e182813281882a540e88cb2130000647, 0x1c14200988805080ac2e18266702190b13193cfcc63bac830180001d9c0a110a144024104d7e0b020800d3299c9e5217958765b2e97cc26208152810c1f18a6c1000038284402, 0x38085082020053c0e05b3c020005180400608861e20126070d8010001c14220120826bf0c184c0f1058104006994ce4f290bcac3b2d974be61314e22c50a26702024c85b2f00201, 0x1682000070104d7f200481000017e9a81c060106436ac010000e017ea081c0c352613ca25402cc2995f33d1a1e2fa39c055011052cd71580800a6448ac0400050040200110040200, 0x863c9e6f47abd82cfa7dbf0140c52041aa403221946d44a89c240000b6924310800002070104d7e8205a6558102d030000134a5c280a000bc1069040000ccf17820d2c2028140003, 0x1c44e4a85317dc0d72080c00032280c000700ab17e992a2e548167d3edf8d50819080d44aa19462708000cf0e0a0000e010104d7eac3037832825cc2016380aa65390b118142208, 0x400006de0200004073880c00020180800070084d58bf02208166101c201e030001c02120104d7eac30264465404ae61082060540b0b08820150c868a4487f79051e70f7a441ea10, 0x4c08e4322162b032565c8240008038100499049aa102307814227040a14380a0d1f0dc2102800020401a6412b93508d1a383c1687aa405000040101a303223560383606048000882, 0x9402c00090249c16000182c040c07065e27b2600c000c0101d020e00018220c00028c00b000181c0a000240c0600020061b048000a01688200005040140008418241000018040825, 0x1024142401800060c011c0040001820060004018160c050240a0e038041e04172e6101585b9cfe4e36091b0e92f8c1760d3e020000c012141e000482a660900024093204800160a, 0x200810127c00800060f008340200040040e0e02aec020001815d20300020140e030086002000080c2903000100a0717c1400049fc1400010281c1c04800060500b601000]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 480904 249632 autsM_0 autsA_0 autsB_7 specs_7 [] 9 9 511 63 270 44 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 249632 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_0 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6],[5,1,2,3,6,0,4],[5,2,1,3,6,0,4]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 771504) = true := by decide
private def ptags_8 : List Nat := [0x5e47100056471000524710005e2710, 0x5aa710005e67100056671000526710, 0x5e48100056481000524810005e2810, 0x5aa810005e68100056681000526810, 0x5e49100056491000524910005e2910, 0x5aa910005e69100056691000526910, 0x5e2618005a2618005eb310005eb210, 0x5e661800566618005e461800524618, 0x5e2818005a2818005ea618005aa618, 0x5aa818005e681800526818005e4818, 0x524918005e2918005a2918005ea818, 0x56691800526918005e491800564918, 0x5eb218005ea918005aa918005e6918, 0x564520005e2520005a2520005eb318, 0x5aa520005e652000566520005e4520, 0x56472000524720005e2720005a2720, 0x5e67200056672000526720005e4720, 0x524920005e2920005a2920005aa720, 0x56692000526920005e492000564920, 0x5eb320005eb220005aa920005e6920, 0x56462800524628005e2628005a2628, 0x5e66280056662800526628005e4628, 0x5e2828005a2828005ea628005aa628, 0x56682800526828005e482800564828, 0x5eb328005eb228005aa828005e6828, 0x5e473000564730005e2730005a2730, 0x5ea730005aa730005e673000566730, 0x5eb338005eb238005eb330005eb230, 0x5eb348005eb248005eb340005eb240, 0xa906201099062010910620108906201, 0x9146201089462010b9062010b106201, 0xb9462010b1462010a94620109946201, 0x91882010ac4620109c4620109446201, 0xb1882010a9882010a18820109988201, 0xbd882010b4c82010b4882010b988201, 0xb4ca2010ac4a20109c4a2010944a201, 0x9c4c2010944c2010bd8a2010bd0a201, 0xad2220109ca22010ac4c2010a44c201, 0xbd083010ad083010b4883010bda8201, 0xa9ca301099ca301091ca3010bd88301, 0x944e3010bd8a3010b9ca3010b1ca301, 0xbd0e3010ad0e3010b48e3010ac4e301, 0xbda83010b4e430109ca23010bd8e301, 0xba0c4010b20c4010aa0c40109a0c401, 0xad104010b4d04010b4904010bd8c401, 0x8a4e5010bda84010b4e44010bd90401, 0xb24e5010aa4e50109a4e5010924e501, 0xbd8e50109c8e5010ac4e5010ba4e501, 0xbd925010b4d25010ac5250109c52501, 0x9a5060108a506010b4e450109ca2501, 0xac506010ba506010b2506010aa50601, 0xbd126010ac5260109c526010bd90601, 0x8a507010b4e460109ca26010bd92601, 0xb2507010aa5070109a5070109250701, 0xad107010b4907010ac507010ba50701, 0xb49270109c927010ac527010bd90701, 0xad2270109ca27010bd927010bd12701, 0xb4d28010ac528010bda87010b4e4701, 0xb4e48010ad2280109ca28010bd92801, 0xb4e49010ad2290109ca29010bda8801, 0x240000000c000000040bda8901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0x13c000001240000011400000094, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x234000001d4000001cc000001b4, 0x55400000334000002540000024c, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x774000005e4000005dc000005d4, 0x7cc000007ac0000079400000784, 0x82c0000080c000007f4000007e4, 0x8a40000089c0000089400000834, 0x9b4000009a400000994000008b4, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xadc00000acc00000ac400000abc, 0xbb400000b0400000af400000aec, 0xbec00000bd400000bcc00000bc4, 0xc2c00000c1c00000c1400000c04, 0xd0c00000cfc00000ce400000cd4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xef400000e7c00000e6c00000e64, 0xf3400000f1c00000f0c00000efc, 0xf9c00000f8400000f6400000f4c, 0xfa4]
private def c_8_0 : List Nat := [0x3ca20366b7bbe592fa389c846ec7b8021e3788446243e23b658a8f3d9185479042a4495e12ba8c2274727c0c270043c6f1062a3cf2084d29872033e5780063323158a007943ceb0f, 0x6c0d8b6c77394420887d0021e081ea20ca6b67be8010fa4d2a68d4a5cde10ff9c40275019dc0a0b076a0021e3e379c1c6f90043c6f1088b14f71247aed84f37a0f88ed913b887a08, 0xa4a6106751a2060e003d9d5ff0080c0aa9038241a1109ab42aaf0bac566b55bae574242d779d4010f7baedf2a25e91e9354613e8fc341aaad54f37a555ea230db2a0a0087b51f4c0, 0x41a08ea964a07cea0065360caf600352935483d5438247b335b065668021ed4a4c20b7065e4107b0280bd9ff007b0021ef37a08decf87dbf212347e9e09ef6002ad3435279e21200, 0x402880297024ce64f808c4a573488cda593896ce65d3197cc1fa00790f8126608801629d0d8240011954f002096c80400040cb8530027e002a3527d801ea964a23d1c577c0013097, 0xca60eaf279bd297557c5329b4ea7d41f75109051def17e54d3cfd3f1e0c64e5e8447c66122c0ea004f3c864a6558f46a9a4e84472fd003c9e6f4513f66b499a3e02211003c9e6f4, 0x23b359ec72db507cf77d30dae5b0043c8ef81f28978921e841d0600730cfa3161801d0b326ba0005b2cb28b60087bdda83e514159afa6bbd820f8312499a00a49d434f8005529497, 0x8ac5e3acf8c47a351f9048645239215c9a313b85c2a914ab0ca7254994c008d8db0c010fa4c4571138a45582ce2b95c010f23d25ef296a0f944cd9331e505b418d06aaa2d8021f05, 0x89444c4af289652c5b391801ccb4ba50fa1910200b600878fa54ec599c4164465a4dc6682d801ef0529b117af96b989d271393b0a60087c15ee47a4d51de5b88ae0f63e89d554514, 0x4246878279416ccd000a850a5578021e3e952bdd8b33891196ed4ab8cd08405829300a0043c7d2a3918196ed631756495221a90a0e06a615e0071904deb7720fd2a0087af47d2a, 0x28135dc4a171d8241448a61327f6bb241003733940c6921321689b2f9f4fe001aa6c4c9b0004016b23f8021e0a238f9f2de298021e537baf47cf95db5dbc462d8295ea33f8419a0a, 0x250b8ec120a261321005bb0e4dd1e821bc0b0043ca60a23bbe92f73fad89e4a770c4ee170aa4530991f8401cb32b000eed704019cce54f8fd68862f9595a3f0043ca60a23bbe92f7, 0x6b94c144777d25ee4d189dc2e1548a6132060439406674213c7e0e0043c144705bb89a0e058021e56298288eefa48c4ee170aa613210073b0e2dd1e821bc0e0043cac530511ddf49, 0x6402c54786800010c8692e1900005fd1c05838007a44870160000d2402007b94c14a2050021e530511ddf497b95816d764839dc4a171d824144c26410c01b308ae0a0043c16c9, 0x5883ca46e4a050010f3d064030e783b88c9d154321a8310ac4a46e36b48620000a5c5c6b189a4dcd65803c5c006434c1e6d580c400014b86530e602b5974e507990ceb047a4ca42e, 0x879e9442e5803002194c3a9d60f30a14fa264e2a0840272b8cd63d588c4001900968dc6d47b48a42e0043d92d751028f4010ca621c2e1885024d977bc418464e8aa190d4197042ea, 0xa0021e0a3d28834010ca61aec90a0b9605c7387d2e170abc48c9d04ac5062104801e4f37a3d4a40904801447a172c0345c758043298063a8620f309a4fa1f131f95063012fc3e00, 0x6bb24de7072b8cd63d588b8001a0c8045c524b098010f379c02ee571a58cc3d32ac43e003605c2e00879bce0e5719ac7ab10b800147a0c805441a04851602e292581200389c8b8ea, 0x6f40e85118150603401f9186ca32532836ff8006c00284188e7f3d25000f41900a756a284188e7f3d1f8005c0a3d06402bb6b9c4e4ec75189462811a0c620087824147a0d0996014, 0x112ad54c9058a450cf158a9d22800024141b580885c830e0c4006e36b485c00149c4e483750903600051e802190487c62b00da58dc6d69024010f051e802190487c62b06b8b8cd12, 0xa3d003548a0d128617000281c09418d468aa250021e0a1485c1d0e049b8da2e69870d70c86948a2c01f800140e04aedae310c8a1125a371b45cd30e1654a6632b0052003d2246835, 0xbb2518b5081580019379c1ca0827a30a600878f49e0087c489a000bb24140e0486d2cb00e0fc010f7a0c4010f798a4010f0503812290b8fd60890c8c494249ed15cf3e15d1a7ebd, 0x67948ccc02d0021e361b0021f022b8021f012b0021f0e1f8002ec9050381229188fc320b933d59f27888ac484d6c94d76562313d78d831024010f231180009050387e1905c9a4e24, 0x6a40d4a465e021245549b48065871a400c28000281c09860fe1a3625064505a52b508cbc04249125f2a9f13c032a800f4890f17c004f2d168000a049283289074307f0d0b8d97846, 0x120a000f9299c1c61700025f2bd399d014ee080021e4705000141764824941914230aa10389c9d8090002494190bb24148c5a840aa0005038130c1fc35ff002b15c9419448a06c5a, 0x4865001007225183f0f06038ff8643600562bc0ca6bd399d1e01e000263819400a0066f4ba4d7a160f1cddc811587800091747032800baf4e6746ab7c50061025050003889598aa, 0x3c4e6747802000090c8780c27072312e180404c06e0018004ef91b8fc4e000486010e21f8005110458ed1c370043c6e280002432733a3c1dc270c2304e00048182cd65d1840c00, 0x13800121e14315402013bc030323c8800009144402c30471dc7627000245110098b51a761c88000090c8396e7a44a3030080f059e013241d9085f0f00012084b84de04b3ba14401e, 0x23801e4f37a3117a3e894aa22f528871a23f00024401e0c86124883c8c940591b8eddc730996d14ae248ec00094406524590f058e88b2d9415c3b00024640a152f54a271b8021e3e, 0x288001274082f44f2a722602a9701355c67106111b4803b890608325000511047b14400004864061e10200764778058e8bd1f89dfc82528c0060004865007309af47e277f2054a34, 0x488020735e89c9b2a7244530d41bb34a6414a9540aa4088440049169e0aa0004ad93450169e0a6000480c401004144e6bd13ca9c8980925c0a955b1d8a02d3c144000904081e04a, 0x1880a211062f4e80a7703000032884440101393654e488a61a80a1bb3500ac0625c0a0f4ab596c9a42128821d68030010f1f4a930f97214088874ab8cda02421040002063541800, 0xa20727f4358874ca2a50c451e372cc510f162246586385b26874254704000b044894480f75094010f8c110010f898dc010fa08a8010fa007400831a8d1541100024642a418400009, 0x158940009018301c985b87410f00a92d2eb63b8c05e7e3c29c70025c8740009060380610aa3b8367a4e9d4640f3c20c99555988c3a0008892aa1b000301c03082743611124f5b53e, 0xe8300678438c8d69d5888844000480c180e0e87c4a2a202d898436b2e8c22500355725e150001203060383a1f12a616e087805496b63b8c0fc783190172150002544bd3a0cddc83, 0x21371c20d0925c4200049301c1f5e90dacba3087400090a80c180e4c2dcf087168746421042c4244836a1010004eaac6a1d00024180e018743e15129e04432548d468ab0a8001215, 0x6054e60824ad83a0e4c25c24f108550ea1b3d0200009060396e034c05410495b130e61d10b59906a4481d2e7509041e22100024e6216b109c2123b0b458a71080012735e9c8c2ba, 0x18396e1e58260100c3d099441f333901e42029a90a0f000383c0358020187a13288cc9571810d0840780010110e0300096170200003060393021390201e0d3d3ac2224018001203, 0x23804000307841b2017c89dc92a20a616c054a81000090083df22726caa229714351000a060ec263f782950430008001e010c8992e0c510104e4171a14d40100024e674053b82000, 0x5491064238d28186062f25db60202800021026caa22286a0d88cc4028001201399d006f0230100009399d1dc030000c1e1000b2c02000483c06106c89e544d888a1f201020ec2cf0, 0x3004120523550145c1b31d420c290c9127e0c838006332318180003014f61aaa9e8480a000141c060000412100289c9ed95eb89cc281011a21113d8698a18aa0dd33558a0922b17, 0x1b13d42323c0643092078000a060187cde17070001203071cce8f0018000c0101b657ae22793622142e3688aae35b44a42e07000024601b6414bd018000c0123550140e6a13c1400, 0xa552e994da753ea151093bce6f1038b464ab1a841f8023d3847c02002794c3d4d274723e5e84000ef39bc5e4f37a1f8f049272d898501d2dd82ba213d5c20b0381c0001049388cd4, 0x478287807000040c04018da224d43a3cb2d117198140002818f40b124fa7a07000041205031189c0aaa03e227b5c0deab14124562e7a22064eb1a0121d1ec34995004004c3caa955, 0x81c083605099880f050000a0e008d8f40a05a95404f062f01e0a000d468aa058000a29058c5ea0a0000808cb038000801070080ec45e0309ebe0a171b4020001802021b1ec0e19, 0x101814c523138311757249324431469dac32ebb01a604702000080c83c0003038b80e00058280d1405800180b1b82c0003038181008000300e033300c000b26830000a034441600, 0x349c060005018f6060000c0d26018000e05558140001028d40a000081468070003c0a7a02800020e50004000a010118a0874b1002010001c02621e2b8020000820120b0383c1803, 0x180408027480400050082464010001406061180c0003]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 480904 771504 autsM_0 autsA_0 autsB_8 specs_8 [] 9 9 511 63 236 41 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 771504 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_0 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 1296304) = true := by decide
private def ptags_9 : List Nat := [0x5e47100056471000524710005e2710, 0x5aa710005e67100056671000526710, 0x56481000524810005e2810005ec710, 0x5e68100056681000526810005e4810, 0x524910005e2910005ec810005aa810, 0x56691000526910005e491000564910, 0x5a26180056931000569210005e6910, 0x5e46180056461800524618005e2618, 0x5aa618005e66180056661800526618, 0x56481800524818005e2818005ec618, 0x5ec818005e681800526818005e4818, 0x5e491800524918005e2918005a2918, 0x569218005ed118005ec918005e6918, 0x524520005e2520005a252000569318, 0x5e652000526520005e452000564520, 0x524720005e2720005a272000568520, 0x5a2920005e6720005e472000564720, 0x5e692000566920005e4920005e2920, 0x5e2628005a262800569220005ed120, 0x526628005e46280056462800524628, 0x5e2828005a282800568628005e6628, 0x5ed128005aa828005e6828005e4828, 0x5e2730005a27300056932800569228, 0x5e673000566730005e473000524730, 0x569230005ed130005ec730005aa730, 0x5ed14000569238005ed13800569330, 0xb1062010890620100569248005ed148, 0xb9462010b146201089462010b906201, 0xac462010a44620109c4620109446201, 0xb18820109988201091882010b4c6201, 0xbd082010b5082010b4882010b988201, 0xa44a20109c4a2010944a2010bd48201, 0xb50a2010b4ca2010b48a2010ac4a201, 0x9c4c2010944c2010bd4a2010bd0a201, 0xb4cc2010b48c2010ac4c2010a44c201, 0x9ca22010bd4c2010bd0c2010b50c201, 0xbd083010b4c83010b4883010b4e4201, 0xa1ca301099ca301091ca3010bd48301, 0xb4ca3010b48a3010b9ca3010b1ca301, 0xa44e30109c4e3010944e3010bd4a301, 0xbd0e3010b4ce3010b48e3010ac4e301, 0x920c4010b4e430109ca23010bd4e301, 0xb48c4010ba0c4010b20c4010a20c401, 0xb4d04010b4904010bd4c4010b4cc401, 0x924e5010b4e44010bd504010b510401, 0xb48e5010ba4e5010b24e50109a4e501, 0xb4d25010b49250109c5250109452501, 0xb4e450109ca25010bd525010bd12501, 0xa25060109a506010925060108a50601, 0x94506010ba506010b2506010aa50601, 0x9c52601094526010a45060109c50601, 0xbd526010bd126010b4d26010b492601, 0x925070108a507010b4e460109ca2601, 0x94507010ba507010b25070109a50701, 0xbd107010b4d07010b49070109c50701, 0xb4e470109ca27010b4927010bd50701, 0xb4d28010b49280109c5280109452801, 0xb4e490109ca29010b4e480109ca2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x114000000c4000000b40000009c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x334000001d4000001cc000001c4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x7ac000007940000078400000774, 0x8a40000089c00000894000007bc, 0x8dc000008c4000008bc000008ac, 0x90c00000904000008f4000008ec, 0xabc00000ab40000099400000914, 0xbb400000aec00000adc00000ac4, 0xcdc00000cd400000bcc00000bc4, 0xd0c00000cfc00000cf400000ce4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xf1c00000f0c00000ef400000e64, 0xf8400000f6400000f4c00000f34, 0xfc400000fb400000fa400000f9c, 0xfec00000fdc00000fd4]
private def c_9_0 : List Nat := [0x4793a9c00402389b4d003a6110a85c321a6e731557e7e8a5325b2f974c21f1288d3000e9131a0da491e2c29800843981a553f42000e5731a1cc0008158ff0800420d6e9003a4d66b, 0x240f1743c003a4f2c7248e88ab3240f1754e0013e9b4d005369c1a0da429a00753ae98003742298565f9569ea81d1b6a02664420006d3c876a000a61597e7f8413e9b4e0dd3c0081, 0x2f35c5c31663b800e98442a166ea6535ef4e5d0e8db5019c69dcd18dbc046f253bcdecf55d001d308a7536150b37530786da80ce34ee68c6de0237929de6f45d001d23f24b5d6645, 0x74001d0e734b9c00ee023c000667001d72ee00170c0885c801d30e8844e223c003a47e3c6b8e88a465c8e800e98442a166e5d2fddc3f6b915723c232e8006d55d406651688812ca7, 0x558f09ebf289fd750c86c38b8636bba032693b22d6abc6304502392bac8220003045ba1100345a4635f801d3088542c74ab5d4321abf3f146283c7835dd08887c4a223c0005832e7, 0x8e04534b7130cc5d1f90486483a1e2ac9293738c08c921e001d249240c52693000814e2318b30780043c94740074c2a17085d0e9563c27afca27f08a1de0e86b84400e98442a163a, 0x481f9747e002e900595f20430ba0006c2e815e965740006811b4b5003a6150b1e198dd1a8d8fd56686b1e4d3369c4e6753b9e29c32900b4f5640073859201003b554e00749ba351b, 0x59001d2118542cdc3c332c974bf43af1e0701988d463c00170c0d15e001d2b28542c7866089b8bcee380cc40a25d001d30a858f07e663746a36ab3c9a164b5481f820076aac80011, 0x2c9a8012c484b57acf5d1fcb4505f274ee151da0528ed1a9c8760074d325ced77bb400833fb58fe00748d896786b002589096cb9908839190428a398697400198acea750003408d4, 0x8542e190d088f21c6a4d2dc5c11003a4790a859b87e5ca82acd4900801daa193f1a800e98542c7e3c2e2acdd50334321b0e87c46241106ac96b1473058d012083c4ea3b0a1a900be, 0x1bc2e147e000744c7e6387400e935531d83c3aa68fc80003a4661d132ac92937391860923f0016ed72a1d400e9a63b078372a131566a003a6572a964be5b3076ca5e3271e001d26e, 0x6f97a4cd143810da3311a7c3a0074845003ca63b03a7e341bc38c616cda6e665aa4020076d87000e9402046c6f4c824de0074a0298ec40aa8124b4ca040078360710200749b4e03f, 0x3b2b00863383444a23519bc00df2f498de5368a1c3a04519b4461d00498d6369a205fa637e2a9f6531e34e5f31298026732408024c6b93a656c1d7ebf1f63c940b4de007cbe87800, 0x7d8f2502d16800c12635989a45e459b4409e75541d6ec4580012074622c012635b7cbc6f3134958be04811166f00498d66d11a7dd55075bb17c002490958ac0037cbd26358749242, 0x22cde6c1c003a5006aa63b0665c378024c6b379805a49219dd5ab303988c642383446633001824c8b1694da2881981cda2d000813ca2198cc005e30344a600931ae4efd29bf132b6, 0x8c2ac985e8b3450f170227cda2340001bf26358de68812c34e5ed998be5f4fb7e3f6351d8f48245231d17956792b024208340001d23f22bf5fed381404ee0074845001c37b1d563f, 0x2e3b9e05e43874002d19874120900498d6374014cc4ab3c95012076c2441a090014cd63731130c0d24413c0e9636880c400358dd02792614ca6000201d208100498d6378cb7d0054, 0x5e08dc0a64b944a0850d008e8981a140005a28219121a28000388738880c00074844383c7dbf0eeab049983a7e29afd78235328c603212b34a6002f081c0a651180623212b38a600, 0x6e174b400962425b2e439c4a61b39a243c5e001d1141f298002253638741250003a412331b824005c0e9f8c0502f0812c4f2d0690c8a27074011542a249a5a001703a7e3019838bf, 0x288953825003a658c18d4763d209148c745a2c0dcf26d1013d4c9b11895922b6b9a462ce2d001d25e60cb16e9a229e440a61888d86882d0681c8a65190b400532685673449685496, 0x2e2ad00005ba68ba77003a6586e1baac984f8d304751d91c7a452031000bae718864e45d0005860712e801d2112c0dc383c7dbf1faff80941ae5a36c0a066034c160e20182fd9a23, 0x42801487301204012c979dd34b7980b9000002361b46631001d32c371882cd763bb866df1b8b45a00961b968623ba0102c719999c0075c98800e934915bcab330cd020074b4d823f, 0x610a8882b15001aeab348589ebb22001d2724838da84457a04543558a54942a003a6586e481890058729c82cd71595980856c3687caa2db21744f67a242886001c920811aa94e803, 0x481b8fed62b2e076141b0e55036001cc6a9d3a1649c1542314ae39003a4e6354aa7494393dae06c360039658724817456d76381046d844170880074b965872481b8c4802c0dd0ce1, 0x6b8dc2cab5a1309f1a608ea3b238f48a4036004b1206e728a8883640214b0d40b35c2456418a800e9220aa589002361a8661f859c0b9558486cba67a242836002adb0f16a3965872, 0xe141ae252e844b03c7dbf1faff808a9d0168121510696f350a2831683010dd1b001101c391d11422168005a0d728a8202a004b05a046b9742ce71b0645a0074cb1202a069b90085, 0x3031ba36003a4221c1e3edf8fd7fc04a0d72c094ba36481790e710cc089e531cb54d28207b7d3eb66e8204a009319c10a03a0d410001c9cc68a53a01872000d814e8a41a0e400e9, 0x619ccc8140731016000e08060345fb09ce733285c16c405801d29a368dc6c0074941ae110e0f1f6fc7ebfe02253ba68b4608140c8b058388060bf612f846721b1d114282fb744a00, 0x69338406983c0a090607001fb007f03000600582c000b0d224182318b4510e7619902a0f6282c006005869121c3929840305fb09ce65060618a0c000b5141c3a02d4c23188d5a2e7, 0x73b34d2329f409273fa05068543a25168f48a483c36743e8a082dd05800a01c399f04e406e03c00e90598c221c1e3edf80c072984030a3334d33e815167f44a050e8342070004631, 0x814127f06a041e8230a151a8745a203c00506b870220b3b9301ce8392205a1a39a24420b0007120873894c3673448781c0074894a0d70887078fb7e0d8160c318392071100c0ecc2, 0x1ba6838776b9141e140d1d11e18530c0a6cb0780062226606000e92804416ab1ba6838776b914e68e0a29862216605000300f32c280074940220b558dd34d722cf8383c7dbf018fd, 0x7a40e20e18031fae781121273f70acc6540a0d0a8744a2d1e9149a50503673470799b4b25aec160074941ae1105aac6e9a0e03ce23073a4c64773a23c3e246685000e92804416ab, 0x380a5cc2b39018e88f1a07ce6c2180313ea00281400e90e02c22791b9c052e6159c83673470d03cc218031429f0301800371fadc180074844383c7dbf0a0d705aac92451bcf8ee9a, 0x1e3edf890168a9fa75341996a0f0002c3811060a82c54591dc180005871200e08065cca70303000e9370f1f6fc7e9c452904d154b037411b424396d8f8b6aa03001d20b0e044f237, 0x6a84832163b05ce6841a1653a160006c2e745e8d070940b801d23c7dbf1fa9a2e0fc2c1767af49a16001cc4e1e1a2a51a954e92c7a840b001d32c1fa40bc072e1e428007482c221c, 0xa001d20b0887078fb7e03c20e6068481c75343f40e666d83c00e97297a586e1e1c5f6297e3f40c14330fdb66d09359041609001d32c1e3edf8902f1c420fd72954529a330fc28db, 0x74844383c7dbf1fa4c2e1dc0c007482c221c1e3edf80507a401c107eb9824063401cccdb028000a0c07850161c088a834752a1cd6434178553abd67b40a40f0002c3829730405672, 0x5b8c48ae771118d092720c80e000e0154c0b088180e361588d86315b9d4985a030001611028180e361488184305b9d498c802800221d0481c000b0e0441806070a8ea5419bc00c00, 0x2240f47143841aad90c9a018b02091d42d00f83000ab571844895508981800038700a71058a81a0434279b466048003805388440e0c151d40e007481838055302c22791b1246e2b, 0x248fc569e21249662c21809b6020037e4c6b4f8f1f6fc7e80c10a11aa80e602481c50e1b0fa2804004fb7e4c7836030847a0203542740180c00241aa3ce61a06800d8786fc995679, 0x1819d2080480c0079381144cc704800052c040000606378180003031a80e00014240c0001809d2040281400451704cda050000a6a0400009f003003a4221c058154c0603824f27e, 0x1406020202002010000414d7008000526020000807]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 946323 1296304 autsM_0 autsA_1 autsB_9 specs_9 [] 9 9 511 63 208 50 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1296304 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_1 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,3,4,5,6]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 773920) = true := by decide
private def ptags_10 : List Nat := [0x5a4710005e2710005a27101000f38b, 0x5e67100056671000526710005e4710, 0x5a2810005ea710005aa71000568710, 0x5aa810005e6810005e4810005a4810, 0x5a4910005e2910005a2910005ea810, 0x568910005e691000526910005e4910, 0x5eb31000569310005ea910005aa910, 0x5e4618005a4618005e2618005a2618, 0x5ea618005aa61800568618005e6618, 0x5e4818005a4818005e2818005a2818, 0x5ea818005aa818005e681800566818, 0x5e4918005a4918005e2918005a2918, 0x5aa91800568918005e691800526918, 0x5a2520005eb31800569318005ea918, 0x566520005e4520005a4520005e2520, 0x5a2720005ea520005aa520005e6520, 0x5aa720005e4720005a4720005e2720, 0x5a4920005e2920005a2920005ea720, 0x5aa92000568920005e6920005e4920, 0x5e2628005a2628005eb320005ea920, 0x56662800526628005e4628005a4628, 0x5e2828005a282800568628005e6628, 0x5e682800566828005e4828005a4828, 0x5eb32800569328005ea828005aa828, 0x5e4730005a4730005e2730005a2730, 0x569330005ea730005aa730005e6730, 0x569340005eb33800569338005eb330, 0x8906201005eb34800569348005eb340, 0xb146201089462010b9062010b106201, 0xac462010a44620109c462010b946201, 0xa9882010bd862010bd062010b4c6201, 0x9c4a2010b5082010b9882010b188201, 0xbd8a2010b4ca2010ac4a2010a44a201, 0xb4cc2010ac4c2010a44c20109c4c201, 0xaca22010a4a220109ca22010bd8c201, 0xb4c83010ac8830109c883010bda8201, 0xb1ca3010a9ca301091ca3010bd88301, 0x9c4e3010bd8a3010b4ca3010b9ca301, 0xb4ce3010ac8e3010ac4e3010a44e301, 0xaca23010a4a230109ca23010bd8e301, 0xb20c4010aa0c4010920c4010bda8301, 0x9c904010bd8c4010b4cc4010ba0c401, 0x8a4e5010bda84010bd904010ac90401, 0xba4e5010b24e5010aa4e50109a4e501, 0xa45250109c525010bd8e5010b4ce501, 0xbd925010b4d250109c925010ac52501, 0xbda85010aca25010a4a250109ca2501, 0xb2506010aa506010925060108a50601, 0x9c526010bd906010b4d06010ba50601, 0xbd126010b4d26010ac526010a452601, 0xaca26010a4a260109ca26010bd92601, 0xaa5070109a50701092507010bda8601, 0x9c9070109c507010ba507010b250701, 0xbd907010b4d07010ac907010a490701, 0xa4a270109ca27010bd927010b4d2701, 0xac9280109c928010bda87010aca2701, 0xaca28010a4a280109ca28010bd92801, 0xbda89010aca29010a4a290109ca2901, 0x34000000240000000c00000004, 0x840000006c0000005c00000044, 0xcc000000bc000000a400000094, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x68400000674000005fc000005ec, 0x774000006c4000006bc0000069c, 0x7bc000007ac0000079400000784, 0x8a40000089c000008940000088c, 0xabc00000ab400000994000008b4, 0xbb400000aec00000adc00000ac4, 0xcdc00000cd400000bcc00000bc4, 0xef400000dec00000de400000dd4, 0xefc]
private def c_10_0 : List Nat := [0x3523001154522c008a45a30368a004561f0f004a804f78803025157e8758115000962efd003ddfb25230b4e21200009fc713a0e018000946a400206344040009494240074bf4e12a, 0x7d1d43cf87ccac00e93837400a04f27c6c9f004aa2a8b6e290c28c803f008ff7d9c5f41d6db70008b8aca8808c8dc01f8047fbec70fa3a36e381d23301b8008abe1f2db0036db8dd, 0x45011ccda37b9c00875f841cc005b1558eb6003304e2f65918fa1908381ca00523005e4665b3000e5739b9cccb0032996cc3432800f739caca09596001ba8a3123200fc02bfdf650, 0x39a7e5878453283ecc13b94aa423e841c8575781014d62100258ca7ba28f073380e15e4046268c8422225552393905422d22100194ce322547252392d8388534955ce7d418e0aa00, 0x43ae800422fba5d4eb68b003aca883b03e632226ca4663aa550e0b5c801d2fd12c82468a8b492561d16a54a0447fc00aa0d2c9f55e402f801c4e3721b0aa005cae9765f22001ee70, 0x1f001152b4ea54a0447f94a0040521c5220d1da897200213a4beb916c964ccb93aea561d4aa90a04820111b0522d28884005c9085acb17c9514e9753ad94ec22148ea9502a6cce0b, 0x109d2ea758307cba223fe00bb65148a2971f000c4615d8003c624e98800ec284ad2aba003a5d4eb2122972ca7648888ff76c84a500771d52a977781482f0488e9e28f4d8f81682, 0x2932972615c800188a46401fe421c250e8042100019007fa31147148810729d3a8148400210f9ee7039cb114ca5d230c89d021c4e8381f0017439488e080945d0012a97208e122ba, 0x5b3f56c004f89c56e47ba28e6706507d72951c960a47269055c0345b1bd6c00653dce0644635882673921c16b9000f9423606109732b209c922404e19410850600084ba220313a95, 0x688d0ac2d2327d481f2b0022ccb5e952322f8c27cac005ab1972162a001baff5640605030b2050c560b001baac7fc0605035d95166800b05800c44285976005a314acb9004a8183e, 0x221cca45f652903a13004a81803391d48239223f8e6521d97d44d82d00c00ac01494260309368060095031145695cb03a952fa9180506c118880e65949444856002540c1f32a2cb6, 0x1440243e01000e27d0ebddf0f9381cc9efa57becc2fc1f0025403200307c8a099d52b2b208162cb6522a8460e4382c22d609802540320030265065458a4b65218c3e9209802540c, 0x670b81ab0551042400953f45aa45532ca2410a2c1081506000400301801409e1b80c012a06009191a8d80d95162b18d6ccc6027c5b1c0100254028d401ff2b2825406009500c8013, 0x55959d06e25b10be691f000f8a30817c012a0132806ea75bb0a88a020806a6f4db10146943958012a20ac06a4d478f8012a553848ecb2a1246a4d4784c012a2045c4c0c3885008cb, 0x6ea28a4b032338126e740508c712b00194642b19cd6875fb99a80b36235aa09048015cd02e958012a4501004ca1000e2d17133a9d6ec7fc008044290482701811520b0684426143e, 0x600254026500dd4eb763fe00442945a2e26102288012098f9fa12004a804ca1000e2d17133a9d6ec7fc00808a221482413388347c2e742c170412895812ab6392cd25f1f000b2ca, 0x6519118411491124381024452006519128dd45164a209670f8285d38b10704c34995667c51b3d385b14885267b058a400dd4511828712e80026c7328f800d9379b9d013003f418d1, 0x6f17d206a1e24c4200950099403753add8562a110248a8b45c4c527fc00189428a91d0da370a45200953280403753add8440922a2d1713149ff0006250a2a417368ac292b00128dd, 0x4a824026500dd4eb763fe00442945a2e2645030e29428a901a210a32d9c2e322c01800953280403753add8440922a2d1713149ff0006250a2a438958a813148d4dec4598f8d221, 0x17150263537a6c7c6a6f024012a0925004ca01ba9d6ec22085a25928ba1b4091f1b81200950099403753add84406049283a29081144665950284c478dc48354e1e50eb00406d1a21, 0x4a964d81c13c1a7d060025402654584003753add81206025fad116b2ca8481a1311e09004a818120132806ea75bb1ff008b45ddaee77bc088204a14474f279bd1ea2168965ec09, 0x6002544004800048b953713edb7d3edf840309f54e040690472ce4aac060030000806f788078040095009140995879f07301a7df2507d2c1f6307e32d7c47140308061551f41a03, 0x2fb1cd0290004d20a61914d6e290022c2814004a88224004a872210022c1a20000094e1e000099a1300024188c09012391d3a04c4b1f09002551e098011604020022b1b090025438, 0x1f33894140180004c92500254471f002550d1e00255001c0022b0b190022aff148022a7309001b803090a4c21d461c408030004cfa1e02080428c6715448142b8952ab05e0a49c4a, 0x2c95498250f0022a4c26001ba8a238b8e49d0a8159c4c004a88c46001f43c201f15498250f000052a2613000c9609184ca74e904980087b700612148c8710c04984787d0f4380820, 0x8241a0f09069f882476d03400d106a897d0a0a815b40d0011898be281481c5a2b2c0485000008fc560022c1c0e000098252000b87c91280022a5d260003cd1521183c000f11894af, 0x448c8011594080000c521f4ae202a878000d0193c3a940e800070f2204852321c430790e0f075285128344b255510347471068022a0d068015ed12bb75ff01811cc4a4445328c503, 0x454f01d004a9ca13004a9980800034061d0987928af1688197290a0bc4a7d190e890150716144bc580f1240800a21840f0080106b104020008b028f0008b0a8540002618e80002, 0x68053e0827a515e1f17af8261e2b0380200012943c0000a7c060d0413d28af17b2db6130f3f042241f2c02600953ec3c00953e8260000a7c1a030f2515e081384c5e1d1a0adc008, 0xf038aa252c09d2a1a0e8d458e0100002acb1f0781c1a08b803400954484e009544c4a00292c01c582a88001158a04c00010683401158883400016502000010180c01158b00c0003, 0x260b4000825368c6666b0e800038b9484ccb67381be6e740b48c9d388105c008aa1c3400100482a1a658ac7c2e0f2541c601903c2edf0b8022a80190022a82158001a1310055963e, 0x51fc2e00009209e535a140304f004550250000049ec50c13c01154313c01152a12001154291c00010b9481cb010048342b30178640f170e85a162300002b90b05801150b058002d, 0x1e230481e073382a55220484c2d251455e094887ccc234d82400171e230481e0704416d60580010011004852380b949600e230702232239705c4f16929b4e81d18c12a35fb589618, 0x3583da80e00454ec15000041a0b0d05c788c120781cce0a95412132c0944e9f0e844304c1612970d62b999a209004a97418000202e3c460903c0e670543e2f2504400010402c3417, 0x599809e2b0b00006010584a2e26290f99648181246a4d47844012a7583c012a7503800092b02c000105868120e1585812000182416171e230481e0715633184f8742218160ddac15, 0x3da7542046705094510e0d9368f0505c1400950703800212512e9620245203d0e000120b22044ea1629168761715aa4bc18004a82e17000e47efe4105c00090580422751f120dec4, 0x89d42c522d0ec52380945c1c0f76bb9def078bc9e6f47abd8148f549b4bcd4540f464070dab8f43419ba014000080c12080591022750b148b4291c04a2e0e07bb5dcef780ede224, 0x49d414000182c42070000c02080582488121483a2e3807bb5dcef78044ea3b78bc9e6f47a858a45a7b338300a272a11c6d2e35864070dab51a7a18851d003000040608058243044, 0x4135c201c0005d18180005816240b8002407580580009038201e0342058180c001c4fa1f0b00024520a0001e1109000160a1f0c19611000393e0f000441c0f070000601760440007, 0x600030160590c10000a0281e280280014140605c1c1616011346b0200030120402c0a04020022b2a02814008a0e105190002991fec11c9b4ead7698b020263c01400b0690e4bc6d, 0x300a080180c000b01834140927155502513a7c2252368a82a1b468400e030001c16b01211534d00c8cdd00700454ee100000c26030003c08d002000180b0b1141e000201410a9, 0x800060e0a80c00030b83930040000c14141500c000302821500300030164e018000217072640200008382002000100203090cc44020080004c8010001e0e0ba680600018043401, 0x2008100606]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 946323 773920 autsM_0 autsA_1 autsB_10 specs_10 [] 9 9 511 63 247 46 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 773920 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_1 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,3,5,4,6]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 517792) = true := by decide
private def ptags_11 : List Nat := [0x5e6710005e471000564710005e2710, 0x5e2810005e8710005a871000568710, 0x568810005e6810005e481000564810, 0x564910005e2910005e8810005a8810, 0x568910005e691000526910005e4910, 0x5ab410005e9310005e8910005a8910, 0x5e461800564618005e2618005a2618, 0x5a2818005e86180056861800526618, 0x5e8818005a8818005e4818005e2818, 0x5e6918005e4918005e2918005a2918, 0x5e9318005e8918005a891800568918, 0x5e452000564520005e2520005a2520, 0x5a2720005e852000568520005e6520, 0x5e2920005a2920005e4720005e2720, 0x5a8920005e6920005e492000564920, 0x564628005e2628005a2628005e9320, 0x5e2828005e862800568628005e4628, 0x5a8828005e6828005e482800564828, 0x5a2730005ab428005e9328005e8828, 0x5e6730005e473000564730005e2730, 0x5e9338005ab430005e9330005e8730, 0x8906201005e9348005e9340005ab438, 0x9146201089462010b90620109106201, 0x9c46201094462010b9462010a146201, 0xbd862010b4862010ac462010a446201, 0xb4882010b9882010a98820109188201, 0xac4a2010a44a2010944a2010bd88201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xbd8c2010bd4c2010ac4c2010a44c201, 0x9c883010ace22010a4a220109ca2201, 0xb1ca301091ca3010bd883010b488301, 0xa44e3010bd8a3010bd4a3010b9ca301, 0xb48e3010a48e30109c8e3010ac4e301, 0xace23010a4a230109ca23010bd8e301, 0xba0c4010b20c4010920c4010b4e4301, 0xbd8c4010bd4c4010b48c4010a48c401, 0xbd904010b4904010a49040109c90401, 0xaa4e5010924e50108a4e5010b4e4401, 0xa4925010ac525010bd8e5010ba4e501, 0x9ca25010bd925010bd525010b492501, 0x8a506010b4e45010ace25010a4a2501, 0xba506010aa506010a25060109250601, 0xa4526010bd906010bd506010a490601, 0xbd526010b4926010a4926010ac52601, 0xace26010a4a260109ca26010bd92601, 0x9c907010ba50701092507010b4e4601, 0xbd907010bd507010b4907010a490701, 0xbd927010bd527010b4927010a492701, 0xb4e47010ace27010a4a270109ca2701, 0xbd928010bd528010b4928010a492801, 0x9ca29010b4e48010a4a280109ca2801, 0x40b4e49010ace29010a4a2901, 0x4400000034000000240000000c, 0x94000000840000006c0000005c, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x5640000055400000334000001a4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x62c0000061c0000060c00000604, 0x8a40000089c0000089400000774, 0x90c000008ec000008dc000008c4, 0x9ac000009a40000099400000914, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xde400000dd400000cdc00000cd4, 0xe2400000e0c00000df400000dec, 0xe7c00000e6c00000e5c00000e3c, 0xefc00000ef400000e9400000e8c]
private def c_11_0 : List Nat := [0x8d000b45e1833000cc66848240071bfa0cd907c2cb401042de32002c0d85c9985800b0d9858e01e5a0780217067ab644c1a10aa1b2002c23150d01c38800cc6695da00068388b058, 0x5b8689ada6db79b8dd8e000b0753b0482ecc8ec714a6f33869b4db2f96db8226eaddbc4d2f800ea760bb32371c3393c82998e80060364cc7000583a9d82e3813468bf1b00168ce1c, 0x651599200018296e5f00160ea760b848be382d19e362637b69b65b6e0fdbade268555c525a9307c9a09000b0382bb3c6e153485400753b05cbe6a2e42cb51a8e17c0058529bc44a8, 0x4321c58a100281424a50000885b10b3140a12547400588c848065f4cadd4ac92216dc8e5178c140a12547000c9109105eca23881962f00160f4851a32800a2501005e41478bc00c9, 0x7396c6c12740e04ce92d3ac06ec653b9de250cbc55ef37a28401198e2846c5a3393d641a26b69b6de5996c6c002c371bab3002c966525900232995bc760ec923282165a338887f08, 0x518dc947a4e0a82c5d2e800144464b7000581c3444cd22d34c067d1fa30144464a8400581b34071190916dc8e550898b4033e8bd4ab2052305e0050105180a178bc00588cb91cae6, 0x292d47c4c4d17400d015854c215002190e2c24000b0d0508e0b4033eb71183f59104ba2d4a27538432429886002c340705a0b274c29d00161a0382bb3c6e2a3d2740058680e0b49d, 0x17802321209000b0121b340702f50b69b6b3219202a1643071180a43b14c22409000140e62a1c00a52e8291886000ac2c610b000b0486d36d66d01c19c2b1a2e85400b2573787e4d, 0x5b0d8825d4e9f57a072a145827126974005b6d36d662f050d918b26f0fc9a993e9746c002c340705b6d36d66480b089181c2e97400581b34070360016150b7590d5bc36001d4ec17, 0x2aaed0c5426b0426002c0dc4a7a3f0016c362db69b6b3178292e5d5b9d50cbd0a184e27e0f9740041309c4a4b420078fc7e000bc14173b85012c70a0000e5138a1800de269d40097, 0x5b9549ad37b2c90ce47baf5cc14739c43e571aa713a002c2dcaa7e642f8687a102700058753b5d65700071061f0f80182c22a15400585b0bc14e22eb4070263f33d7c132b9dd7a09, 0x2c2dcaa3526bd9651a243dc0c2028a5190cd1a0a988832a210002012b20a2002c1546a4d5946908891a0b0d28303144e206003404c5b0a8540058093c16c9717bbc14e22eb45a413, 0x1abd5ecb22d3d05e5d79b45eef269271ded32bb91cee62e80024974ebfa0cd907b3002085b8480058092d92e9d66055084644a64ce551aa7400222406a102183a240015712110800, 0x2a8886a5933828ca006ca254ab62797400e25b975b2655913d6c84432f43e143885000d90d1d5b4db2daccca002c2ddc4122e93ccab201934bcfe728fdc85d001616ee20925caa4d, 0x820a400580a175b2751499c4435243fe02218040a0b03820a400586c9d4285d64884911a1a8a4c2802a30c9c05398a4001464884902c122218a290dac052001780cea002c17424b6, 0x498f078002c0a428464ba80882e831685e5f2700028126c8a5324e64a24ba290016044462ca80142e3397400d910910b64e00161b2142e994ea2933a946a227fc049100810860705, 0x148516cc91e910bc081780c06002c38dc875729686a3d0016052144c93992447196dc8e509158923c659ac400d32034000e249ac78002c049243c1021594341ea542400092498ac6, 0x21905401400160060f0684cea2f05324287d2196dc83c7284824000183c1a0a17b404c1662a1c48610a000142f05000b003680e01e5a0a834001414834064e2f0285efe0080c000d, 0x2cbf482124d9b02013001008aaa09000060f088bc1a002c00c1ed01c034262f3a849c41452ac86c26509f9c8af72865940300049c403680504c1c2405000127100c1e0d099d45e7d, 0x2409a150910852050106b91cce77415ddc124d9b4201200160068c17280249b3604028002c00c1a0f2d17874381745d2c5b7228230e668919ced2743d9a8f86abe5acfa6bbedb0fc, 0x68b49a615471e4321600162150981405c8fc733edcee87b3e9f0f90a00006580784c4e481340a030a8488518351d345a4140934c2a79100655612001605a344d05400580183c2627, 0x621503e83560ac24002c00c1e13139204d0280b45a4120d34d64e47339caeee0b040129b539002400391b080160000cb013139201e2685424430280a307435093f4282e0b0480058, 0x9800065807b91ca6a2d9d8240d209784f1b0d16548161d08430633488068ba5e13c2600019601a0f0989c90d11340a14d280c2442122c970ec3a33869a6b20b060c669100d1784f, 0x683c268a378e8b4671386890130003426242d19e34292404c005868b49a61a14800b003068e85c592f09c4800019601a0f2db91a2e573349ce13338e870598bba1b1186a35daad6, 0x8391cc1673bb8ae280000c7427140ecf026001600611098341e5a8d1203429133912ce67395ddc160826d5a401200006130903514111d168ce48590682200088e84e5a088000612, 0x81cc226d203b81f0c139221ae82b84400580183448671c044260f17281c8967339dd0160826d5a400b000b01106890505e1728082240000cb00f120e218110989c4c4867068530d, 0x8800b00d170d5320f0000cb00f0684848671d0e219170b1784e4886c606a110aa4cf2200680006580883c1a24338e218162f09c910d7239dcc1100160061312034ce380b1784cce, 0x8b381beb30943a1f1088c4a27148a854005801836180f4c935506717828eac970b81beb30943a1f1088c4a27143d84cee104f2c080150002c08b809801b4db090001a3f5419c5edc, 0x380eb903800b0d169054000d2c03c229926aa0ce0a3a8542c37480f8987c5d3104a54122e4220011838c224000353eb11f058000d2c00c1e114c935506705324ea2f8605514e1, 0x3b84012c75c830120006a5164165ba18ea2f309c4a41f5a1e83c23312e4121d0000c1a1004b1c120002140e0040016a34480b0001a1107aa0ce2f053713275099c0c007309c43a0e, 0x2c0385c442d19d9289088001a0917b7132752a838000d07845a615072c82c2f04b7014990e9d41200068bc18dc4c8740013039c0e25206000b00306ac82c2f5b9d50c04620d03a17, 0x14a64bc553a86c000d0484966de0daa16eb22a93c240006960121259b781c114c978aa4811058cf0b4507036760c1b8d02d0d800060d0800960810d86c00623986c3800590702c00, 0x7024b0e6048001e150880002082d83c00092c3941c0000821c80900005c6080003412fe833641e5a008216e0100034b0098084a05038241436a807044425e048001a120ab4c123f, 0x50028ee6c0b900d612058001a080083c1ca81e28014c9179d404773605c166b658819412210c0664046808000104034066c5819872324904800030684004bf0100012010439c1200, 0x82c13c42259c53e7f740940400040041e0d540285ea01e00972057ea29523005850fc5358808000d01ac11e3905800060d04005402f05841604051129306b02814000d04005503c, 0x5011804000680c100f0704402a801178b4a01811914c902a8880b039840ec590c360c8746b865acd46a808000150118604718a440a000080c100d0483d502f0500932750384cd677, 0x7bdc0e0002821ec070000c040e26814000106a64060000a80060100038b00f068081241593a0344d5b919928a181f994c010064688b018001e082c0381a015400842c90519c6a99, 0x2888128c81a310a81f41ab0540b000200a03010402c860220d042c0200002080280c04102c03812070797808c41a250f4200880016030113c200002809640b0000c1c581a8240007, 0x97802000583c0e210180016020402804000400c04070782420580701422040308128ba1a0080007078200a03080080221061780a000401c1e09069601c030102c2005088580806, 0x403]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 480904 517792 autsM_0 autsA_0 autsB_11 specs_11 [] 9 9 511 63 197 39 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 517792 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_0 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,5,6],[0,3,4,2,1,5,6],[0,4,3,1,2,5,6],[0,4,3,2,1,5,6]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 1112496) = true := by decide
private def ptags_12 : List Nat := [0x564d5000524d50005e2d500006b04b, 0x5a8d50005a6d5000566d5000526d50, 0x524f50005e2f50005ecd50005aad50, 0x5aaf5000566f5000526f5000564f50, 0x5ab350005a9350005a9250005ecf50, 0x5a4e5800564e5800524e58005e2e58, 0x5aae58005a8e58005a6e5800566e58, 0x56505800525058005e3058005ece58, 0x5ab058005a90580056705800527058, 0x5ab358005a9358005ab258005a9258, 0x5a4f6000564f6000524f60005e2f60, 0x5a8f60005a6f6000566f6000526f60, 0x525060005e3060005ecf60005aaf60, 0x56706000527060005a506000565060, 0x5ed060005ab060005a9060005a7060, 0x5ab360005a9360005ab260005a9260, 0x5a4e6800564e6800524e68005e2e68, 0x5aae68005a8e6800566e6800526e68, 0x5a50680056506800525068005ece68, 0x5ab068005a90680056706800527068, 0x5a9368005ab268005a9268005ed068, 0x5a4f7000564f7000524f70005e2f70, 0x5a9270005ecf7000566f7000526f70, 0x5ab278005ab370005a9370005ab270, 0x5a9380005ab280005a9280005a9378, 0x510820004908200041082005ab380, 0x5d0820006c0820004c08200061082, 0x5a102000521020004a10200042102, 0x5d1020004c1020006a10200062102, 0x5b202000532020004b20200043202, 0x4c20200063a020006b20200063202, 0x4c3820005d3020004c3020005d202, 0x4190a0006dd020006cc020005d382, 0x6190a0005990a0005190a0004990a, 0x5298a0004a98a0004298a0005d10a, 0x5d18a0004c18a0006298a0005a98a, 0x5d38a0004c38a0005d28a0004c28a, 0x5d1920004c1920006dd0a0006cc0a, 0x5d3920004c3920005d2120004c212, 0x4c39a0005d29a0006dd120006cc12, 0x5d3220006dd1a0006cc1a0005d39a, 0x6cc220005d3a20004c3a20006db22, 0x6cc2a0005d3aa0004c3aa0006dd22, 0x6cc320005d3b20004c3b20006dd2a, 0x101400000ffc00000ff40006dd32, 0x11140000110c0000110400001024, 0x11340000112c000011240000111c, 0x12140000114c000011440000113c, 0x12340000122c000012240000121c, 0x132c0000125c0000125400001244, 0x1354000013440000133c00001334, 0x144c000014440000143c00001434, 0x146c000014640000145c00001454, 0x165400001494000014840000147c, 0x17640000166c000016640000165c, 0x17940000178400001774]
private def c_12_0 : List Nat := [0xdcd99d9e40e100d93e9c9e29dc003d3f9d9b29d900d8cdb7d9dbb9bbe0dc848a2b0c928400d8cdb70403dcdc00b990dc0004dc040089bce000d8d9d900cdcece, 0xead9f00aa0f0eab0400cd0304d80d0c9f0300cd0304d8c00f0e9fdc0084cd12d8c08a0d0cadab2969d9289f8f06d9001405698f28d900dcd9e1299b9c402900, 0xcfb270787d5cd9663e3571e32822887e53e4e500070aa2e40095e2384e85e300b0ae1ee200adab29dc0016d0d90084cd12d8c0d9dc03049f912928690300ac0f, 0x82802c1011e9ad611100acaa0be9003e3d9e363cb02264b1e2006695936a061485793639e239003e3d9ae800e5e628956a14715c1da9e700698809e600b68183, 0x8eea544fa2a036e77914ec0054a2a0e7eb145c79514fb0b1654f00a9a741eb008869525414a2a0e7ea00828002e7003d3e98e500e566e7e85c3928e27909148e, 0x3c5033b1215000b0ae33330024e83e3d5cee893927ef00ee25bc89ee006c25ee00d0bbcfb76c00b6b86cb924005c11e542eced14793c2423b1230025276aed00, 0xcf5066d9d06f773f3a1f739d9b33142179855d064df01f00a3a1aeeb6616568cf000a3a1e5e7eb145c71ae00cf3d2c9e9c6f685cd956dc57238739ef8e097936, 0x8403c8c11726d9ca69f3c4e8c6f4c797c1000605a3a1ebf400403f9af300868c2af2005027ed9514715d5c1da9f100d025ea00506950001482e6ea88a30a5000, 0x2d5005ca7a9c81d96ca002826959315c800d5c7d6d7c70042d5c700c1adabc6c600c671c7141381830bc60082800bc7005d5c55c600a9a7555500c0cdd8ce12, 0xee4e0050b7f14e286a13715dca4e00bbe04e00cf1f50ea66f1f268d22ad4c6c757ca711482806ab2d5288796f545764d4e1e1f00afb11e1e00a7a915f500a2a0, 0xf61ad6000b6f3f49751001fb7af26174e5c56dc8c60428e544f08a072a220797b4151a54f00b2b3b45c42d5a2a082b51441797a723c7200b9bbe0af00504e26, 0x9af37351132220a44a3a8c44552200508e30550079713a3a00c150f3739d9b14f4853322a46479448e58322200607a555c7132e13200aa0f61ab7a0060ac6000, 0xdc088e286a0e058b08005452088f79e20800663d9eafbabe235d39e5bf2300663928e28e7909390066e82323001fb7af172216ba9abc22001fb7af26174e4fe8, 0x8e44970654f01f003e409b9d3b3cb1626433220008663e2b50f1c6282a5695936a68f5135d711f001fb74eaf22662c23f208e85c42ec286a8f050800662c5d57, 0x7a3b0056e92d596e7a0069715d185ca91d9695274f00c13b049f293b00246673393f3b0086b916b76f3900c1b624cf17d97d2300081f1726503e407314227958, 0x1452b925b78e776f323a5832002490a3a1aeeb66168f00c13bcf7bd0253b0023c150cfd96f77f373143a448e58327b0023c1b7b99496f542398c563b4f148280, 0x878d8e31320054244245720506cf87d93e667200246e403f877289668aed2c8e720016ee58e672003d3f977306580089b916b76f1600b22472e8f3f566739796, 0x73d53145763200384d1e31003e4022667314795d3b9706050500c18f0505002432801454720506e8776f878d663a31188e050024b2325472e8f3f56673960625, 0x8280edb29632f5578d43d546766e31373808008c8680b28266f2e98a2d436e59a9a7153800c180826ce0969490398c7af5467638371e370080b28256c68c2b42, 0x25279532006d7580edb2f23296382b898734371e4b320075388d4b37380080b275968d1e374a3800827c8046a2a0023700261f32007c6a191f00081f05504f14, 0x4d711480edb2f26c96f5724a1e354b873200827c8045a2a002720026286a6c00373b1d962628954d00a8a95e3b0025271b9593f5370050083214711c5fa81d96, 0x709abc34ba77b748006d3e3d7536898e4853e80606005e1ba87c8e4947a2a30606007214794d1c87894889005f48a88e1d2527954800ed6c897200086d755032, 0x86d322c3e3d7536898e7906f2525447a0a2e8415f4100a8a6414100756d36793e3d898e0687e548528f0600795f1ca8698e3d4998a2548f0048471b8e4800, 0xa8a615150079691c480008412cb6c6562a6f47002c323e4100dab670743d6d66323200db1732006d66232c0008756d323e3d2c36898e41140982e50a5254a208, 0x8412cb681b2cf83242b477535787f3462d36f6848d11f564a025388289515468b59adab0b2b00b681b28324d5e4882895154645025600b68381a3a1020200, 0x8cdd81284030d0c26dc69080008b624dd8183b8b22c412bdf7074de2abcbaf20b57751f347f77634832289515455a8b0800141332838852e43200adab0b0b, 0x71793d3f9d3c0eb12a006563b00e00b61214800d0008b6b7b2e90b2d0ec0c27367c519c4afb98d8a96437535341e0c00c0cdce0304ea030008b614049f692904, 0x2b004d374737005dca470008b612140d3a6e0b2d450008b6b70c3212140d3a6e0b2d0c008280e93a002a5da82b691c1db99632003d3f992b005f0c0d2a0c003a, 0x8b60c2b302a12140d3ab20b59f52d733d506ced960c002b0cb65e373004c0503d6d300037b6c1503ddc3f5573445130000c452a37693ddc3f302b6e8e5c4451, 0xe45253022b000ccd83142a01b22b693ddc3f6d66555d5c7ba958974954a30100cdcf37ea5d5f6b152b00b6b70c122a2b0437325f0c00c0822b00b61214821200, 0x6a1413b8cf6fbdd4bad2130066b6b8cf74bcd4bad24400cd75153459773200010ccd2b4130142a30000ccd3d41dc3f6d66555d5c7ba958974954a33000695088, 0xccdcf30ea6601375d5f1c75a8341d77961b0100080ccdcf30ea8a66012a14248128b2e90b952d850732451143010008248ac74402bf42134500663e718828, 0xfacaa29070008cf668a3dc7d4d2f124b844babd0c02bf1100088a11430c00080ccdcf0182c2803a0b2d6e6773c559c4778a340775d2c7d40100736734217e07, 0x7000801140f2a911b1a961a001a1da81a00086c280f9120000875116d2481837fe935701f5a2ba8a6c81f00cfea50247f20110008cf011123ead9d050773f07, 0x2094964f140d121bf5427a8c1e003a5a2e6e1b0007b6b7016d753d34501126201a00b9af9496351e11000801076d753d3477118a1f50201a80edb2961e354b87, 0x7f543d5314676050008033a4259d5763107000301010007b60104503d3f730100081e1a07b60118262aee14c23ac32ec473c50100081a07b601668a3d504ef1, 0x431b8d0700114a0d00080103968680b23a2e8d92077c3859f507000380b28207f543d531467607000108036d66ea182625cf163994960571140d123a732e8d92, 0x52d7a9d612e888281d9512006611133d9a1200718814286a11000103080714054f3e8716ef8a430d0001030805c98072ed6cb2688696b707cc67cb8a0d7542f5, 0x1c11794c0f0008030d260c288a12915d0f11520d0066113e3d139e1479363cb06465b111006a3a28198e6e2f13005da3a1e70f148d71e517660f008a66aebf42, 0x1229e9c3c0eb16264330700030507140d750f11375fa81d962725950500717936110003080d0714262820959193150f37f57159dc0f000308268a0d750714, 0x10305500709790a0d9a5c5e7c0d00033e40730d0001030805505d5f7ca8041468065b600a0003051482800d8e0a09a35254d509000803143a05501061dc0d, 0x6f0e0009b20d00040781090006090ad106000701680a000703cf090004b607000501d3060004032c050005040400080301500709790a0d046f685c063b5b6004, 0x604781135e3020100088acd6670787d3542751100100611030c0c000424110010040210000e0301050f07044275354a7f100006088a0f000407017401000701, 0x1020a27010002038802000403410300100f530200060d0c9501150201000902050e5a590b0200090208e9050004078302000705010d]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 480904 1112496 autsM_0 autsA_0 autsB_12 specs_12 [] 8 8 255 63 260 37 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1112496 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_0 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 777888) = true := by decide
private def ptags_13 : List Nat := [0x568710005e6710005a671000526710, 0x5e4810005e2810005ea710005aa710, 0x568810005e6810005a681000526810, 0x5a491000564910005ea810005aa810, 0x5e6910005a691000526910005e4910, 0x5ab210005ea910005aa91000568910, 0x5a4618005e2618005a2618005eb210, 0x5e6618005a661800526618005e4618, 0x5a2818005ea618005aa61800568618, 0x5a681800526818005e4818005e2818, 0x5e2918005a2918005aa818005e6818, 0x5a691800526918005e4918005a4918, 0x5ea918005aa91800568918005e6918, 0x5e2520005a2520005eb218005ab218, 0x5a652000526520005e4520005a4520, 0x5ea520005aa52000568520005e6520, 0x5a6720005e4720005e2720005a2720, 0x564920005e2920005a2920005e6720, 0x5e6920005a692000526920005e4920, 0x5e2628005a2628005ab220005aa920, 0x5a662800526628005e462800564628, 0x5ea628005aa62800568628005e6628, 0x5e4828005a4828005e2828005a2828, 0x568828005e6828005a682800526828, 0x5eb228005ab228005ea828005aa828, 0x5e4730005a4730005e2730005a2730, 0x568730005e6730005a673000526730, 0x5eb238005ab238005eb230005ab230, 0x5eb248005ab248005eb240005ab240, 0xb1062010a9062010910620108906201, 0xb14620109946201089462010b906201, 0xa44620109c46201094462010b946201, 0xb9882010b1882010a9882010ac46201, 0xac4a20109c4a2010944a2010bd88201, 0xa44c20109c4c2010944c2010bd8a201, 0xa4a220109ca22010bd8c2010ac4c201, 0xbd8830109c883010bda82010ace2201, 0xb1ca3010a9ca301099ca301091ca301, 0x9c8e3010ac4e3010a44e3010b9ca301, 0x9ca23010bd0e3010b50e3010acce301, 0x9a0c4010920c4010ace23010a4a2301, 0xa48c4010ba0c4010b20c4010aa0c401, 0xa49040109c904010bd8c4010bd0c401, 0x9a4e5010bda84010bd904010acd0401, 0xbd8e5010ba4e5010b24e5010aa4e501, 0xa49250109c925010ac5250109452501, 0x9ca25010bd925010bd125010b512501, 0x9a506010bda85010ace25010a4a2501, 0x9c506010ba506010b2506010aa50601, 0xac526010b5106010ac506010a450601, 0xbd126010b5126010acd260109c92601, 0xace26010a4a260109ca26010bd92601, 0xb25070109a5070108a507010bda8601, 0xac507010a45070109c507010ba50701, 0xbd927010bd907010bd107010a490701, 0xbda87010ace27010a4a270109ca2701, 0xa4a280109ca28010acd280109c92801, 0xa4a290109ca29010bda88010ace2801, 0xc000000040bda89010ace2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x564000005540000044400000334, 0x59c00000594000005740000056c, 0x5e4000005dc000005bc000005ac, 0x7ac000007940000078400000774, 0x8a40000089c00000894000007bc, 0x8ec000008dc000008c4000008b4, 0xab400000994000009140000090c, 0xadc00000acc00000ac400000abc, 0xb2c00000b1400000af400000aec, 0xce400000cd400000bb400000b34, 0xde400000dd400000d0c00000cfc, 0xe3c00000e2400000e0c00000df4, 0xef400000e6400000e5c00000e4c, 0xf3400000f1c00000f0400000efc, 0xf6400000f5400000f4c00000f3c, 0xfa400000f9c00000f7c]
private def c_13_0 : List Nat := [0x47a40243a004b48efe1d00166d53d0e978bd4317c7aa429901105c5aad81e0f002ccaa180ca38a87c15869b8cf338712a5c000f4be62202b480002e19074be2f8f5563a003acea75, 0x7b45274768acee11163a2d990511e800ea421c400f40f813b08f0376ca2610494cc5e0f282cca54f4834ce56f583cd65937974e075397b4e8ed3b841d0c8b607800932f1d49dcee8, 0x9543a672b77cd258f19b4b9e9381d3d672f69d1da7674748c498931d000ea4207acc8f3094400f502764a6630376cca550499cade0f282c3a6b2c7a41a2137973d60f129c0ea2739, 0x6508c00180ca250a371d0006c313d1d4e8344085d082064874fc1844a146e34001d4840f59a648e3a1b0c5d2e73a03c00a2500d86c003a9081eb3238f6233094265d92998c41db32, 0x2d38dca7211800a02068338dc2e000d8627a3a8d0102e3f0e822814208c46001b020fc8f1ea114e26040004c0b7089800200eb247a001b1e8ea3a48a0446845382016e1040004620, 0x699ad32502a845208a00948dcda5ba3418747104400310a301a66b4c954f450088656e81469499e2134a7c220005b4c68032d264800071b94e434002451e1918800f436118b94e29, 0x481306012751480079203555c031434c98004a1046e9824800f40f3a88c22a2500d528411ba602200119e4f4310a1014e113a925cc2704a002200050a0f8941b924007a1885080c0, 0x1d170002e618a4b43429000227a079d4924c1b94898003a83cf4493c9056446292054419181f9ce2d290006a33503a46052001e4627a290d540a1260bc60ea26000f2313d2054419, 0x5faec10784c04c04b069974520a730200036040c010003d0d8a4750802066811d058fc8f428f44cc304000e62d3f0410a830c87d02ca1104000414c2c88c3074b9ce662001d5228f, 0x40dc20265513c5a1f3c04dd41217a001000683385a2d001b4dcaa16800406668338dc260004052ae130a0f0100029d5c20053004c006034c400342040000f3d044983629170ea62, 0x37294c0616384c0075043b1daee08151e0f27983d06a655091281144234c66e5eb3ca612000601a90451b83ac1529d82c15243a9d02c088017cbc31840000f3a9e8224c1b149665c, 0x1e8f400d41e855d4173a1e5d02c1e80162c1021c418e06c9a07a000833ca6bd2d8e5463a002405e181780120920c8bc00883a9196c1639ba02a90490644c0008150c63f5e94da2cf, 0x5707000175b2c458064c850007520821d8ed773c1e4f307a114eaa0c894d48a4a070ce1f4e04c0075043b1daee07840a8122084d10266a1785e3a1ea114ecd188382e1471048006e, 0x43b1daee783c9e60f3ca244a11570440075043b1daee440bc241c0b0117c067004caa1459810009758858667c0b000ea08763b5dc885f049e0f27983d64410995576143ca244a11, 0x3c030002f02048ea08763b5dc0f3ca1040135e21d2c643580422e020844000f421e440123a9557e11299059eb40e9acd09c098002475043b1daee07af9101c1301108112a8100075, 0x3a821d8ed77048080646844acbd5f9900800679b8dad10880008123a821d8ed773c1e4f3078bc22310ca19146428afc18413126164b41581990034e8cc0c00578f94a0c07398480d, 0x26cc183313005048e639050003e302b028000320824bf322f5de5078a9de65a09800c63f5ebbc9ef1533ccb212000197e632baf5de3778a99e65903000b0644229d7a0b2d0d00c00, 0x2b86930190004c100f0d998f2990c990a0860a000ea08763b41e9109850ac1c3b875a26511260ae130006ccc584c87400561f2bd524e372a038000403cea821f2bc823f27261642b, 0xd99932502aaf818003a821d8ed0784c5e144229c620e0601982a50a85c24b95d1ccc8b803000281304064180c000bc100f3aa114e310583868c1528309a411fac818002b075a265, 0x4b14c2e000782008060629d0831058d04a123a850b4375f85000750782008060629d0831058d04a1220af57c2609b50285b0a000a8aa1e0e55614001d482265904c00aa4a0682400, 0x80014cd43285c000c08010ea411e09948d42f05000040318da0bd0895818000403cea040303108a71882c6825090502ebe0994ca8d1020014e84058d04a122d1246e990d18806d1, 0xb99554830d8601a944789014e5028002c2b3c2600a05001d6010281810100f06220282d8204056943c06c308453a3c1c2505b94180016abc20172f301483b252f5d45b1638d2824, 0x2e0314e0d128dc2404003b1daee77bc5e68453894161220290824b59034001b332641800281694e0600010180509819a0ce08944acbd0280018758040a06040403c5a06822200ab2, 0x72399ae726c318d80d000201a7807028140048a3c300e000a144a01a83400e5719c410003a81203001bc99f92527bed4cfa2cb4a47247c3e40a003a83c10ec768100aee77bc5e606, 0x80c006ed2878294c0d0782588346b040d4476db0cd60900395c61008000e27257040000908231002f510851a09000244e8008000ea0480c006e058743c14a63fa2c1c1f3c03c00c5, 0xb793c430f2ad1811661c91ac10a840006900a3002006fb74e00f00012307502c2a030086826190b90c823f1e8e46cb237570e08eb3619adbedd3803400d0671b4140002c38ea04, 0x182cfa361480c007502c28090180434130c85834b41001a656623018001e0335a100600049d4090180034b51802c2a1b0c85c86411f8f47236372ca988eb3079a88a03359f46c1f, 0x76c71dd1d12308340b00289403505800067c02838120001810f8980137dba6f02800ea0480c006e05049654c0a2a00cf60e0f9e00600049d40901800146e59530281a5a85436190b, 0x7dbf002e04d1ac3cd109001d2e739840000d0282c06750240600df6e83cdeb25a0c070b069954bea70780006750240600310722470843c9545c7b06800ea0480c02300b76466342b, 0xd3edf0fa7c814007502406000d0282c3e0f090090610610a010247c3e5f4fb7e005bc9a378793611658a9823200800604608040000f06814161f019d40901802c8601015be1f2fa, 0xc8806000080804007ebfe2f271c1088eb3010001201008001601008000275028086010602985001000140203022c810c21429088830700804006fb74de0800004ea0480c0014fc, 0x1404010181c0200020094e02000100484028000805030201804000062e0800005ee0600008060402818080000c240a0000bfc0800]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 946323 777888 autsM_0 autsA_1 autsB_13 specs_13 [] 9 9 511 63 159 50 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 777888 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_1 hmB_13 chk_13
private def autsB_14 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,4,2,3,1,5,6],[0,4,3,2,1,5,6]]
private def specs_14 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_14 : autsB_14.all (isAutWord 7 456864) = true := by decide
private def ptags_14 : List Nat := [0x564710005e27101001b38b0c00f28b, 0x564810005e2810005e8710005e6710, 0x564910005e2910005e8810005e6810, 0x5a9310005ab210005e8910005e6910, 0x5a461800564618005e2618005e9310, 0x5aa618005a8618005a661800526618, 0x5e6818005a681800564818005e2818, 0x5a6918005a4918005e2918005aa818, 0x5a9318005ab218005aa918005a8918, 0x526520005a452000564520005e2520, 0x5e2720005aa520005a8520005a6520, 0x5a4920005e2920005a6720005a4720, 0x5ab220005a8920005a692000526920, 0x564628005e2628005e9320005a9320, 0x5aa628005a8628005a6628005a4628, 0x5aa828005a8828005a6828005e2828, 0x5a4730005e2730005a9328005ab228, 0x5ab230005aa730005a8730005a6730, 0x5e9348005e9340005e9338005a9330, 0xb9062010a1062010990620108906201, 0xb9462010b1462010a14620109946201, 0x89882010b4462010a44620109c46201, 0xb9882010b1882010a18820109988201, 0xbc8a2010b44a2010a44a20109c4a201, 0xb44c2010a44c2010bd8a2010bd4a201, 0x9ca22010bd8c2010bd4c2010bc8c201, 0xa4883010ad222010ace22010a4a2201, 0x91ca3010bd883010bd483010bc88301, 0xbc8a3010b9ca3010a1ca301099ca301, 0xa48e30109c8e3010bd8a3010bd4a301, 0x9ca23010ad0e3010acce3010bc8e301, 0xa20c4010ad223010ace23010a4a2301, 0xacd04010bd4c4010bc8c4010ba0c401, 0x9a4e5010924e5010bd904010ad10401, 0xba4e5010b24e5010aa4e5010a24e501, 0xa49250109c925010a48e50109c8e501, 0xbd525010ad125010acd25010bc92501, 0xace25010a4a250109ca25010bd92501, 0xa25060109a50601092506010ad22501, 0x9c906010ba506010b2506010aa50601, 0xad106010acd06010bc906010a490601, 0xbc926010a49260109c926010bd50601, 0xbd926010bd526010ad126010acd2601, 0xad226010ace26010a4a260109ca2601, 0xaa507010a25070109a5070109250701, 0xad107010acd07010a4907010b250701, 0xad127010acd27010a49270109c92701, 0xad128010ad227010ace270109ca2701, 0xad228010ace28010a4a280109ca2801, 0xc000000040ad229010ace2901, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0xec000000d4000000b40000009c, 0x13c0000012400000114000000f4, 0x55400000174000001640000014c, 0x894000007740000056c00000564, 0x9b4000009a4000009940000089c, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xaec00000adc00000ac400000abc, 0xdd400000cdc00000cd400000bb4, 0xe2400000e0c00000df400000de4, 0xe6400000e5c00000e3c]
private def c_14_0 : List Nat := [0x2125c00964b9092c00341a42300003fdfcfd64bfc00fd7f321fe007eb1dfc007e359fa006b1fcae0f359a820d600358fe683495c20fc00358ae57001f4467e3f890fe003e1f4487d, 0x351a206fb818001e0c313181d03003f18ec881b2604fc00230e61e093d2006032c0c00c764326046834c0021012a18024393398000ca6fa5cd06980c0800100898a02004b1053099, 0x461cc3ced7abb1ecf77c3e5f4fb063158c4c5f0009a7c1610d027e0013590c96f38dd8dd723b594e57339dd0e9753ac08be5f928f8002b090fc7c1195800c72693400dc2fc100101, 0x7c3e5f4fb063158c4c2c001f8df2c1fcae0f359a820570037cb0e039b21c2c90cb297e972c0018e8c39879daf37abb1e4f67bbe1f2fa819acd20f8214d7cbf00134d65664325947e, 0x5f80188c20419c004d6432594cb663c1e4cd77bcdd8ee33001b86130800be9730800e68c7e15dac1e093b5e6f4763c8b019629acd4bf30998203c3395c006b350458a0026bd5ecf7, 0x1610d022f00314a81240a7c5e2f00134582f763b45e0063b2192ca6335858e26eb5800663e37400c712b5918f40f35800c712999181e76961d8d60004902bf0cb18006725b0d8208, 0x5a30060007a7da00c55a50789f002a1223968000b6ac138c1229f00340da9700135b6da6cb75aed817800ae1008984a8666b0645e190031d90c917b29be97359aa022f0031c5ee2, 0x6432594c1399d04c6e0c075068621afcf8d0000b4608b61800a27102b08004d1b894b8811ec01846b3392d86c10430401000504588c23502184006e37de20701a046e0b003d1c403, 0x6432596cc398157e093e2c99c4306b3d2a9761aa1224841aac4c223ab5c005005c018a1f3b81d860036b0cde7d63b2192500783009045a229a0ca7881c06811b81c004d0796cde6d, 0x68000a00b379f58ec864b298273033141e5b59839a0b8021e02e215225478183ab400050059bcfac76432594c13a3141e5b04340ea94110312a9a1cb40005005c018a0f821342256, 0x3a80418224591162770412946782585d4801002a5564c5524c2e0127804005005b141e116817cba9620909325d001bcfac764324a00b62b2996c1661cda00a3f3c1e4cd77bcdd8ee, 0x5511c307a3d00164bb2591d42a40434000a74d13010b25c92c08a44cabc00480c2d1700c25298f4164c800a00b803141f042692028af369f58266399d0fc7c6135c864e418d04c5d, 0x2a93894c459a2414282d31000ad079314c9b0612d52a14c821880063b109018311ccea033e0b0866e41098e8d026264084743a2c3e9900051500c0fa752a3c680012a8b57831a04c, 0x290a1b00041204a00b801c8504f052cc1ca80f8c0bad00014017006283e080156b04e62f21a05ae4e6125516c40b918e428278281cb362000a00b803141f0400ab5829539b09ae7a, 0x79bb1dc630014017006283e080156b04e6c21790d02826b93988d80bb65b44a03804005005c018a1f1801cba782d08450890380150a707084b4521436800c310a9db200283400c4f, 0x579e8005005c018a0f39b08750431954cc7c26b2192ca65b319ccf4b90c9014419d0ee2602110ea8a4588988002802e00c5079cd843a821249a112b18d90c965b31aebe783c99aef, 0x269247504319549cc864b2996cc331f19c4367a5cf44a22a2c0eda2405106741a098ba752d08850aa290840e003994017006283d843a82134c6556432594663e10cfc49621e986a8, 0x6633958c367a5c68a84191422002802e00c507c10a60103b04e6051790d02095903586911c1d5282222801be6403800a00b803141f04009240ec1572c0900100140e6c205c018a0f, 0x458b85a7700800686e11a0ca00b803146430111149448021e1742122801788a108e1a048001dd760422800a00b803141f04298040ec1398bc86815f96c9a1102824acb26403592cb, 0x88213a0c43a9808200fad45a00522e08c1f00051429a6a87d6cb52304400a0518200e002802e00c50794e084d00844b6072a9449cc164198e6c93e32c86cc6733d2e343708ce845, 0xb8e55cc1399d430452412c0e16289c40a170014017006283c5c175730490a1041200017520607875240001e2e5f218ce3f2280076172905c005f2f25882424c0b800140b01c961b, 0x150e63c1581814721da85480821000e65007908e823371d4565b240f096071d058a271028ac00732803c82273a96c2e18241489624038e8a2710290800422802e00c5078b8de5b, 0x6934da82d21021404b0d8442200121857e3d3fb58ea7363b2192ca2a00c5e2c21a0884162292d36202422c8e42001ed6e4a240002c613fb598ec864b2932b34e3008c0c45a984045, 0x725d3e7600a5442721696c6830199b906a8488f444024a008005a400287a0007844ba343720c302d000502c613fb598ec864b2996cc11afc7a732a1d4062f16338866e67a09a226, 0x10011548b3c1181c000796c686e4188ce80a0e8213c22070c014004d2c470044503800354212c369e19889800a0031d90c92b864d40f30b28ccd6658bcfc54660b0860a0333966cf, 0x380640cc60300046243c1c17a0f3eb1d90c9281e4da0b030b89e52333286a283f10cb6880b06062831305d164655270184b58a8c100600329be642f85872ad0c8002c2455aa5144c, 0x90f04a5c8181a59030001e233eb1d90c9122f4e019030b06c793605e08cb12b30c48c6680c3c5803000467d63b21920f0c8484e5b0b06072070e29544080b800467d63b21920f, 0x48141ab2028001e2b030180006119d072272d818006e3a8d0825b3a0500c002a03cec011213c14113a018dc7513004000f08858ae18418981c0c1122d2a060211134070412c3e06, 0x286827450110e304f038963e42a34344a5b03800a04d8209885498fc1c001a09c5409060c114934f010988e491287cb2050006a2a4826898330423d3c841f02400c2270a40e00, 0x22391a4a020009e5a0a8340005038d04e291a93cb4150403498324f1010a3f48224184a5a2340808000d14c9b1812d3c8520034000a1a09c1c0c4d298100d26214b290190fd3c08, 0x21b399e9700a7c0c6f138d0e86e4184c0a07020f01259148d4105a260ed269006004003a2483454082629d260c048011e92060200005038d04e082c834540905030609e20211683e, 0x348400400359a82002003f402010015d8e016fb88062c21970020063b2192570098204020080005002a19424020038806433280800c764324ae023583cc2ca33359962f3f151982c, 0x60200970020000808160200011fc01128040003020046e0300009b80400009be03003fc020230b298202000081e68]
private def chunks_14 : List Nat := c_14_0
private theorem chk_14 : checkSymLeaf 480904 456864 autsM_0 autsA_0 autsB_14 specs_14 [] 9 9 511 63 157 46 ptags_14 chunks_14 = true := by decide +kernel
private theorem solve_14 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 456864 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_14 hmM_0 hmA_0 hmB_14 chk_14
private def autsB_15 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_15 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_15 : autsB_15.all (isAutWord 7 973472) = true := by decide
private def ptags_15 : List Nat := [0x526710005a471000564710005e2710, 0x5aa71000568710005e6710005a6710, 0x526810005a481000564810005e2810, 0x5aa81000568810005e6810005a6810, 0x5a69100052691000564910005e2910, 0x5ab210005aa91000568910005e6910, 0x5a4618005e2618005eb410005e9310, 0x5aa618005e8618005e6618005a6618, 0x5e6818005a6818005e2818005ea618, 0x5a4918005e2918005ea818005aa818, 0x5ab218005ea918005e691800526918, 0x5a4520005e2520005eb418005e9318, 0x5e2720005aa520005e6520005a6520, 0x5aa720005e6720005a672000564720, 0x5e692000526920005a4920005e2920, 0x5e2628005eb420005ea92000568920, 0x5aa628005e6628005a6628005a4628, 0x5a482800564828005e2828005ea628, 0x5aa828005e6828005a682800526828, 0x5e2730005eb428005e9328005ab228, 0x568730005e6730005a6730005a4730, 0x5e9330005ab230005ea730005aa730, 0x5eb438005e9338005ab238005eb430, 0x5ab248005eb440005e9340005ab240, 0xa10620108906201005eb448005e9348, 0xa946201089462010b9062010b106201, 0xac462010a446201094462010b946201, 0xb1882010a988201099882010b446201, 0xbc8a2010ac4a2010bc882010b988201, 0xbc8c2010ac4c2010a44c2010bd8a201, 0xace22010a4a220109ca22010bd8c201, 0xa9ca301099ca3010bd883010b522201, 0xac4e3010a44e30109c8a3010b9ca301, 0xa4a230109ca23010b50e3010acce301, 0xba0c40109a0c4010b5223010ace2301, 0x9c904010bd8c4010accc4010bc8c401, 0xa24e5010bd904010b5104010acd0401, 0xbc8e50109c8e5010ba4e5010aa4e501, 0xa49250109c925010bd8e5010acce501, 0x9ca25010bd925010acd25010bc92501, 0x9a506010b5225010ace25010a4a2501, 0xba506010b2506010aa506010a250601, 0xb5106010acd06010bc9060109c90601, 0x9c926010ac526010a4526010bd90601, 0x9ca26010bd926010acd26010bc92601, 0x8a507010b5226010ace26010a4a2601, 0xb2507010aa507010a25070109a50701, 0xacd07010bc907010a4507010ba50701, 0xa49270109c927010bd907010b510701, 0xa4a270109ca27010b5127010acd2701, 0xacd28010bc928010b5227010ace2701, 0xace28010a4a280109ca28010b512801, 0xb5229010ace29010a4a29010b522801, 0x34000000240000000c00000004, 0x14c0000013c0000012400000114, 0x554000003340000017400000164, 0x594000005740000056c00000564, 0x89c00000894000007740000059c, 0xacc00000abc00000ab400000994, 0xb2c00000b1400000af400000adc, 0xdd400000cc400000bb400000b34, 0xefc00000ef400000dec00000de4]
private def c_15_0 : List Nat := [0xe6e7d5b658b7b5761a691edfd6e8d722aed827e196e253347f429f751718a674724710cb933a3a00e676afae16ae0089872e1c8adf0059b7b557d500d5df6363, 0x2a1ec5a4160ca56a002e2c8aaf007d7b1893006353e9dedddc721b69761a7a7d18530069811950067d7bc9c7035cca7600dadb720063e0e167e21b5081530063, 0x3a5350811bd9931a966a6d754d7498024989872c49004d2a1ea423850fbb16129c9b494900a5ac6244b285003a5350811bd9931a9618746a7a4d9a0508af85, 0x967aaf2a80a4b2070c16ba3a00d5b61f003a535096811bd9931a4958591f8a88af892aa4b223161c18177acd0c1c00b2754d7412b09b1c33318e1c0065701c1c, 0xa45956c25570a7ac280cc36e3636001c2d88af808a23d9243a7a59560cc2ac553a002d1e1c183ad521531b80508a08962aa42423c221002d1e1cb6531b50d988, 0xe6d51fd79358d81ab7aea227429f7517a695100f0708c11c008987af23001e2d1f531b50d9962a6b2121001ea424212d1c8a8823af80073a0236b21612c42100, 0x23d6d71c001c21931a3a6667361b431f430063212fe1e2e334e43643328b1f4be5bd393a00a2a04f4da33600e0e64021001c69811a93e9011c00631c21231bd6, 0x1b001f1b1f001b1e59b7b5571b002ce9f41b50961b00d9e6111b691b007c761b6c2e8a882c2c00454f1e40a1a34d1f00e6771e00631c21931a3a664340d81f1e, 0x1b1a794d48109091301e95cc07139413001b171e1e00b38f3e1e001ce036734ea1a34d1c00631b2f718c46f27c0ed0ce5f5dd11c001c1b1b001f1b2173401ed5, 0x718c1a4693f313001b631ce0e13693e24e1ae3a1a371e432134b4aa8ad394241e5b413001b4d931a8b4279187a13ad1e13001b1a79a7171495cc07085fc11e00, 0xd0013016911931612d21f005e1acfd1481c00131b0169119379187a0c0dd1ad1a0d002422231a001bd9f2f42227a81100131a93e9f41101960100631b1c132f, 0xc81c0013631b011879414d6911937139f71f95d30702612ac8ba23340ff8a62255aac2481c00131b634d01691193710d41781ca8aa39480a1f95a60755cac234, 0x417910391e1617d40d0013631b01713969119395d307086114c61e00131b0179691193b3a817141ecc101000131b634d01691193711879411c96b13412950702, 0xa80d746911930a5f26cf2289842d07830a0063131b010d74187969117139f5f71fd32a23f8f62234980295bb0a4caac2510200131b6301691193714d0d1c787a, 0x69110275187a7139d36114d408001b1363010275691193710708ca9a3407001b136301691193710d74187902969d34120aa6bb5507ca020013631b0171029634, 0xeab8ebf172ecdcedddeedeeff002001b136301697111930275071617d49f390100131b630701027518746911937195bb0f47cf0896a83426228407001b136301, 0x828b420700633962d4d26005001b63130134e97c02076908c95b37ca05797d528b0cbe391aa802005ccac85a080001e97c19067d7bc9c75c03ca070063e9e2e1, 0x39d32a2311f7f8227c1561d414793c8b75427f52c2076fa65dbf903508001b6313010281117c960539d31561d414757d79d23c2a95bb4d444c6f333f6592280c, 0x2314f87d752207080cbaa504547f6f4a3fc2923802001b6313010281117c960539d31561d414757d793c2a8b427f04520844682e208608001b63130102819605, 0xf000c077b0e000c077d0d000805190c0009ce0a000804050e090007017c08000405f2090700021b710500021b8c0400631301029681390511f7d37c61152ad4, 0x1bb31a00139f19000d08141800050815170009b91600080506120013811100101107070001076c07000422110004070c09262ed06b2210000ad10f0a000d0e0b, 0x7e0600010905080d13681e42108106b915149f0500010508090c0204686f1e06b97f991d5cba2964863d38a67e261e0001130805689681152b9e1e00016f1c00, 0x1000021b8d020001680100098b08000a0711121617181a1942057f441d995c55ba862905000a0711121617181a1c0508050011121617181942337f061d080002, 0x25cd923b010005080a071112167f995cba293b0b0b000c640b0009ab030005080a0711121617181a1957200210060330319702000e0d030300030bbc030009a9, 0x50002110400020702000102020009d0020001020100045f02000a071112161718191a050801441c03334ccd923b010005080a071112161718190102030b3106, 0x1d060355381c0200010b0803071dc68629030009045c0300010b090803575510bc0f0100050109090009c00900080a1a0b0007170a0007180800051607000412, 0x201057f010001030b420100080a19030001020b09]
private def chunks_15 : List Nat := c_15_0
private theorem chk_15 : checkSymLeaf 946323 973472 autsM_0 autsA_1 autsB_15 specs_15 [] 8 8 255 63 141 39 ptags_15 chunks_15 = true := by decide +kernel
private theorem solve_15 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 973472 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_15 hmM_0 hmA_1 hmB_15 chk_15
private def autsB_16 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]]
private def specs_16 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_16 : autsB_16.all (isAutWord 7 1047920) = true := by decide
private def ptags_16 : List Nat := [0x5e2b50005a2b500007904b0003704b, 0x5aab50005e6b50005e4b50005a4b50, 0x5a4c50005e2c50005a2c50005eab50, 0x5aac50005e6c50005a6c50005e4c50, 0x5a9250005eb150005ab150005eac50, 0x5ab350005e9350005a9350005e9250, 0x5aad58005e4d58005a4d58005eb350, 0x5a8e58005e2e58005a2e58005ead58, 0x5a9358005e9258005a9258005eb158, 0x5a2f6000562f60005eb358005e9358, 0x5e4f60005a4f6000524f60005e2f60, 0x5eaf60005aaf60005e8f60005a8f60, 0x525060005e3060005a306000563060, 0x5eb160005e9060005a9060005a5060, 0x5ab360005e9360005a9360005e9260, 0x526f68005e2f68005a2f6800562f68, 0x5a306800563068005aaf68005e8f68, 0x5e7068005e5068005a5068005e3068, 0x5e9268005a9268005e9068005a9068, 0x5eb368005ab368005e9368005a9368, 0x5a4f70005e2f70005a2f7000562f70, 0x563070005aaf70005a8f70005e4f70, 0x5eb170005ab170005e3070005a3070, 0x5e9370005a9370005e9270005a9270, 0x5e9278005a9278005eb178005ab178, 0x5eb378005ab378005e9378005a9378, 0x5e9280005a9280005eb180005ab180, 0x4a1820003a182005e9380005a9380, 0x6a182000621820005a18200052182, 0x6e1820005d182000539820004b982, 0x4b2820003b2820006e2020005d202, 0x6b282000632820005b28200053282, 0x5c3020005d28200053a820004ba82, 0x4390a0004c3820006e3020005d302, 0x3b28a0006e10a0005d10a0005390a, 0x5b28a0005328a0004b28a0004328a, 0x4ba8a00043a8a0006b28a0006328a, 0x4c30a0005d28a0005c28a00053a8a, 0x4c38a0006e30a0005d30a0005c30a, 0x621920005a1920004a1920003a192, 0x6e192000539920004b9920006a192, 0x4ba1a0004c3920006e2120005c212, 0x4c39a0006e21a0005c21a00053a1a, 0x5c32a0004c32a00043b2a0004c3a2, 0xff40004c3aa0006e32a0005d32a, 0x101c000010140000100400000ffc, 0x10540000104c0000103400001024, 0x124c000012340000121c00001104, 0x13340000132c000013240000125c, 0x135c000013540000134c00001344, 0x138c000013740000136c00001364, 0x146c0000145c000014440000139c, 0x1764000014ac0000149c00001484, 0x178c0000177c000017740000176c, 0x188c0000187c0000187400001794, 0x198c00001984000018a40000189c, 0x19b4000019ac000019a40000199c]
private def c_16_0 : List Nat := [0x8cc005843729f11cb005944abc800c161523e73a0d428c2c4c6cecfc8d0cbd1ccd2cdd392e55843729f103e00907e09e5005a45abd300c1cdd352533e3fabcd, 0x11c3c53d00c2c4c61100c13e3f106a5a4574a1c87f91cc513d729f1110003ec1b28092695944e573a0513d729f1010003ec162533f74a1c891cb7fcc3f00907e, 0x22249c8600b394632495860014cc8216b26763b345006864b31600141643140087df430086d43f00bebf10c0c7115a4533a13e00bebf10c0c7115843319f3100, 0x45da130bdb7ec17f86679b87b3062bddde45003f45137e0bda0a878605b29c162495c1008b9106939c632595870045919be5679481074500457f864500866595, 0x1c99be0006079c870044724f75ac174b764500194375154d76440080d4d61131956466b33e0023259c3100d78b1100bebf10c0c7113d313e45594432a010003f, 0x3055300059691032a0be380180d47a5c9f4fac4655b3b068bf00552ca555000b44bf141517010100768549bf00a0a65c3e45da13157285794f6b60ac70878b1a, 0x2c0fa72c008182178100e57e9219133e438215b10080d47a735c303eb14966a3be393ba730003649a366006466b33e00d4d6806816b394952524d8303ed93000, 0x13e072e14f1aac2a00596910bf16160030b12c1692318981430693882a160019178785846b810030b195319268b3942481da1315856d7c2cbed966d873d52c00, 0x4e30007e6292318189433615852c00596910c22a322a0080d4537a1f0059691016c232a02a80d4d67a1f5c11389f554fb3ac6846b01600a0c201a61f5c8b45da, 0x1f2a0ca019a630017e62519272314f89a23b0100535c924581da131572794f6070190059161f2a6910322c19133043445373920c06880c00191343754415ab76, 0x4a7776500aa2a33a1700106959015a0c30158517a0ab32364aa30100690c30158549771632661700a0a64f33aca24b3ba316001517431500d47a0c0059691016, 0x591677c8e0711330d0fa717001ed7059c992605005a6a01100c307e8517a016197716000c30171977761f420a7f170077a34f3aa21f004b4dac19000c3073ab, 0x6a856c846e165b79727e5a011007d474027fd64a50db616756ac8e0f11251b95dc02003337a30f0001177f61677c8e070f8b861e0700330d0fa70f006a01d5, 0x1ed708319a0e00d4d50d00526365b30700165b5a6a017e8572796c5d5f840207a150709e3c0ea57f2b6167b302005d5b5a011033370fc2894a2074910d2fa507, 0x7f5207821374124a0f02006c6e4a767113125dd61711120011d7d9d8110017aa1b9899261700501dac991b170012180d7643757c054091825205007d077f910d, 0x45a02d28c2318912003f7f057319761377424f83ac630e9b1c1a960f00da0604969c260e003f520782059b049531050052861e050001106a5a165b020e6c6e05, 0x1961a0832809c2973109001304833161951600010205100f3f1216130383866112000dd776821961a0832808c2973116001001020f0dd7053f6563b361cc0e58, 0x8330081e973108001001020f0d0591d7b23f3e646253cc0e58764541aba11e292e3189090001023f1005129b096563b361e50e5845a02d28c231890500167682, 0x147f153f5a7a07525b746ad610c23311219067b354058f25238e994847ac05006c6e1705004c4eac03000110023f0f0d0591b2d709088203319502000dd76253, 0x770900bd6f0513150257790700bdd405a91903780500020c5e60ad05005d5fad020010010214157f3fd65a7a7452070305081133a3393ba70100953108000102, 0x900b5b70800b9baafbbbc0600010515bd6f13837ddae09d040631089ce3b52726e4b78a34b98d04000515bd6f13839d0b07091611730d0700bd6f0513151942, 0x9d6f050b131519a977024fa6a860060001bd9d6f050b1315dae07d0704110d7f326d6b8b060809e10c191a77ac4f0400bd9d6f050b73a40203a90c009524229c, 0x36563b306000501ca0500050603c905000503c70600043d050003018c040001b4030001bd6f9d0402320a7f656328b30100bd9d6f050b06a0a40203a90200bd, 0x3ae04000602043502000407e40400080405e204000405e108000508e0050005da080006087f06000205070a080004c2070003017b0500050202000507060600, 0x40201b90100030105b801000301b605000201]
private def chunks_16 : List Nat := c_16_0
private theorem chk_16 : checkSymLeaf 946323 1047920 autsM_0 autsA_1 autsB_16 specs_16 [] 8 8 255 63 142 33 ptags_16 chunks_16 = true := by decide +kernel
private theorem solve_16 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1047920 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_16 hmM_0 hmA_1 hmB_16 chk_16
private def autsB_17 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,5,2,3,4,1,6],[0,5,2,4,3,1,6]]
private def specs_17 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_17 : autsB_17.all (isAutWord 7 166688) = true := by decide
private def ptags_17 : List Nat := [0x5e2810005e6710005a4710005e2710, 0x5a4910005e2910005e6810005a4810, 0x5a4618005e261800569310005e6910, 0x5e6818005e281800568618005e6618, 0x5e252000569318005e6918005e2918, 0x5e292000568720005e2720005a4520, 0x5e6628005a4628005e262800569320, 0x569328005e6828005e282800568628, 0x56933800569330005e6730005e2730, 0x9906201089062010056934800569340, 0xb94620109946201089462010b906201, 0xbd082010b9882010998820109c46201, 0xbd0a2010b4ca20109c4a2010bd48201, 0x9ca220109c4c2010bd8a2010bd4a201, 0xb5222010b4e22010aca22010a4a2201, 0xb9ca301099ca3010bd883010b562201, 0xa4a230109ca23010bd8a3010bc8a301, 0xb5623010b5223010b4e23010aca2301, 0xbdaa3010bda83010bd643010bd24301, 0xbd8c4010bc8c4010ba0c40109a0c401, 0xbdaa4010bda84010bd644010bd24401, 0xbd8e5010b4ce5010ba4e50109a4e501, 0xa4a250109ca25010bd925010bc92501, 0xb5625010b5225010b4e25010aca2501, 0xbdaa5010bda85010bd645010bd24501, 0xa4a260109ca26010ba5060109a50601, 0xb5626010b5226010b4e26010aca2601, 0xbdaa6010bda86010bd646010bd24601, 0xbd927010bc927010ba5070109a50701, 0xb5627010b5227010b4e270109ca2701, 0xbdaa7010bda87010bd647010bd24701, 0xb4e28010aca28010a4a280109ca2801, 0xbd648010bd248010b5628010b522801, 0xa4a290109ca29010bdaa8010bda8801, 0xb5629010b5229010b4e29010aca2901, 0xbdaa9010bda89010bd649010bd24901, 0x13c000001240000011400000004, 0x17c00000174000001640000014c, 0x1d4000001c4000001ac00000194, 0x33400000204000001f4000001dc, 0x5740000056c0000056400000554, 0x784000007740000059c00000594, 0x994000007bc000007ac00000794, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xbb400000abc00000ab400000a54, 0xd0c00000cfc00000ce400000cd4, 0xdd4]
private def c_17_0 : List Nat := [0x797a24910092ac0b21406c0091a0272700374a6b006b6c234a00494a13490060646320330355095a088d8e263d00333c33003c3d0a3c00ac0160005e5f60205f, 0x646320336b575e6f1d6c006e700c5e00276c6364205e2b912197adb6bc96bb9593aeb7baafb9b0b1b2b3b4b50257777824570093949300646320564058120255, 0x822557007d80b8054200423c05393a0a05003b3805420037683300402c6063644220333d2b496c0c915722372200682221767502220068692368005e6d1d9100, 0x4f6d5e232e7515616291760053541975004b4c0e0e004227a3adb65797a2969593aeb7afb0b1b2b3b4b5027778246900767502570042b857057e7f2542004281, 0x19330051521919000e402c603b616237336921706f1d1d00a737684a3337004161620c204b4c2b13330027402c603b22336916216d4f6e232e0e757615410e00, 0x27161d1b41214e6e6d4f0623154d751d006768410027161d21371d006a4a37004e706f3306234d1d002722402c603b0e1d1b6b6921706f232e33160e005015, 0x27a3aca21422220027144a4a00421e224ea71a4a0042271eab4eaa1aa83741a9220c494322004b4c46132200402c60220e3c03571d61622055095908908f260e, 0x2928155152191d322e1c4f1b6f70231c00290e4aa14b53543e751d32282e491c505e1b236d28000e4aa14b221d3c4c02797a171d007b7c174c005b5c5d204b00, 0x22a2a4a54b1c161f18a637411b1c000e4aa11d722802797a732408908f2655711f1f00720e4aa11d7b7c282455711f280074088d8e2628003b3c1d000e4aa14b, 0x5651225088d8e260d00122590250026128f250028058586250500838425280043460c220027a91f002742aa1e0027141400421e1c000e4a1c5f0e00270e4aa1, 0x5802797a24250037412222001c08251c008b8c8a262500891c1c008788261c005f0d565a14081d36ac011a008d8e2614000e1c144e1aa7a83741ab1d1e1f220d, 0x1e00691d1e00a73741a8ab1e1f22250c444513130047481325005f0d6364200e1a122b09361c119222692518212f1a00271818005f0d1a6364200e122b09363f, 0x797a242900165f0d64630e214e2f040f3d1d932d1c1f22989927289c25916c0c0400429b2800429a27002796220027951f00420f0f004204040027161600ac1e, 0x1700067112092d1b0006102d060029027b7c241a000e56720d0f2a130092bd0b0f11660b003741131b4b07005f0d6364201a55131e04565829021d36bd070400, 0x571122d020902001d1a0e1c13111b0212107110001d1a0e1c13112a0d18043f2d172062350a300252541502000434610a310251531517004c17020200797a17, 0x1e020200040e0b1d1c0216214e2f0f062a930d1f22989927289c9d9e05032d25765e0c6f234d19339f02000e0f061d1b711408908f2605001d1c0e13111a10, 0x201030b010002a70300034a0101000204402c01010002ac040002a103000238393a0a020004070202]
private def chunks_17 : List Nat := c_17_0
private theorem chk_17 : checkSymLeaf 480904 166688 autsM_0 autsA_0 autsB_17 specs_17 [] 8 8 255 63 116 37 ptags_17 chunks_17 = true := by decide +kernel
private theorem solve_17 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 166688 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_17 hmM_0 hmA_0 hmB_17 chk_17
private def autsB_18 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_18 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_18 : autsB_18.all (isAutWord 7 1821472) = true := by decide
private def ptags_18 : List Nat := [0x5e4810005e2810005e6710005e4710, 0x5e6910005e4910005e2910005e6810, 0x5e2618005eb31000569310005ed210, 0x5e2818005aa618005e6618005e4618, 0x5e4918005e2918005e6818005e4818, 0x5ed518005eb318005ed218005e6918, 0x5e2720005e6520005e4520005e2520, 0x5e2628005e6920005e4920005e2920, 0x5e2828005e6628005e4628005a4628, 0x5eb328005ed228005e6828005e4828, 0x5e6730005e4730005e2730005ed528, 0x5eb338005ed238005eb330005ed230, 0x5ed548005eb348005ed248005eb340, 0xb946201089462010b90620108906201, 0xb988201089882010b4462010ac46201, 0xb44c2010ac4c2010b44a2010ac4a201, 0xb4e22010aca22010a4a220109ca2201, 0xb9ca301091ca30109c883010b522201, 0x9ca230109c8e3010b44e30109c4e301, 0x9c904010ba0c4010b4e23010aca2301, 0xaca250109ca25010b4525010ba4e501, 0x9c90601094506010ba506010b4e2501, 0x9ca260109c926010b4526010ac52601, 0xba50701092507010b4e26010aca2601, 0x9ca270109c927010ac9070109c90701, 0x9ca29010aca280109ca28010aca2701, 0xc000000040b4e29010aca2901, 0x124000001140000003400000024, 0x174000001640000014c0000013c, 0x1b4000001a4000001940000017c, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x674000005e4000005dc000005d4, 0x79400000784000007740000067c, 0x7f4000007e4000007cc000007ac, 0x894000008340000082c0000080c, 0xabc00000ab4000009940000089c, 0xce400000cdc00000cd400000bb4, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xf1c00000f0c00000f0400000efc, 0xf6400000f4c00000f3400000f2c, 0xfa400000f9c00000f84]
private def c_18_0 : List Nat := [0x739e38729d7010989a9c7100707170006b3543007b7c96191c51050003410409440542510102610300034104094405660b243e3d2942004142430a4100039903, 0x10004c31126762103035491c10006661103035651c4c004d4c1717006c6d6c0056033c4143711c51197d7f80818284858725271a55261b50710043747e977d19, 0xd1200057c7d12437e272255235c2a60252658100056033c0543107d7e1c511225271a55261b500500535428120056033c057143196e51381c6c171116104a2f, 0x3058a3b116e412d6c1a0938170d10000510208a3b41190360112d222b1a47091203008a401a005c5d2e11001005208a3b196e6c032436171211570300363c, 0x1000037c4137112d5e1a2e0938135a59340500050351107c88374143891c2a112d2b5e1a2c0938120e4b0300035105102a749641437372700c38090144640210, 0x384807012a5f4f040400037c43413705101d134f3c480704015f0500037c43378b8c94958d8e7d88897f8041838fa08490a28691a38792a493a5a6a7325a5221, 0x36b1b989b9fa0979aa2a3a4a5a6a732076a38150c143c1e1f461b000313384807090106440802631b00036f9f1306380500037c7d88374143897f8005811d13, 0x1d140d09443a080b391848010263010003383c17160d4e0e155b0d000307381714140003041b6f43707273747576a877ab78ac79ae7aafb0b1b2b30714381c00, 0x290500016f43371904363c172012110400016f37431942094f201a112d04000304054143016e6c14021d0d091a443a0b3f390f0100036869330200031b6f431c, 0x502020006430a000409a109000506a009000804040006410800059f06000305416f7b06131d3605000301046b6c131d364209064f05206e050044450a3e3d, 0x102051001000102ad0200020a09ac0200040203aa02000402a903000506a80200050106090a8102197d807f01000204363c0c02000208030702]
private def chunks_18 : List Nat := c_18_0
private theorem chk_18 : checkSymLeaf 946323 1821472 autsM_0 autsA_1 autsB_18 specs_18 [] 8 8 255 63 59 36 ptags_18 chunks_18 = true := by decide +kernel
private theorem solve_18 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1821472 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_18 hmM_0 hmA_1 hmB_18 chk_18
private def autsB_19 : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,4,1,2,5,6]]
private def specs_19 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_19 : autsB_19.all (isAutWord 7 1037744) = true := by decide
private def ptags_19 : List Nat := [0x5e8c50005e8b5000524b50005e2b50, 0x5e9258005eb350005e9350005e9250, 0x5e2f60005eb358005e9358005eb258, 0x5e926000525060005e3060005e8f60, 0x5e2f68005eb360005e9360005eb260, 0x5e9368005eb268005e9268005e3068, 0x5e9270005e3070005e2f70005eb368, 0x5e9378005eb278005e9278005eb270, 0x5e9380005eb280005e9280005eb378, 0x53282000432820006a182005eb380, 0x4328a0005d3820004c3820006b282, 0x6a1920005d38a0004c38a0006b28a, 0x4c39a00043a1a0005d3920004c392, 0x5d3aa0004c3aa0005d3a20005d39a, 0xffc00000ff40005d3b20004c3b2, 0x1114000011040000102400001014, 0x176c00001764000011340000112c, 0x177c00001774]
private def c_19_0 : List Nat := [0x1e00792623c0027c7cf3878f4100049e1c404013ac87181020084b142800c162ed4b006864c1800d1a99320101f3ce108040dd0004281c20, 0x162570300182aa0800104040023f1870eb608019c083086003410f9e7010020341001442ec126603079164342280400893624400f64449b1, 0x36fc61c060c01b3ad818002091237408039049010072e9282000808100a568102001c38a100ab541c080082842e080232f5c2c20006100af, 0x1010162040020640100040c90400080b2040008322080030404701000c230060010108100152c10002020c180]
private def chunks_19 : List Nat := c_19_0
private theorem chk_19 : checkSymLeaf 946323 1037744 autsM_0 autsA_1 autsB_19 specs_19 [] 7 7 127 63 41 13 ptags_19 chunks_19 = true := by decide +kernel
private theorem solve_19 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1037744 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_19 hmM_0 hmA_1 hmB_19 chk_19
private def autsB_20 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,1,2,5,6,3,4],[0,1,2,5,6,4,3],[0,1,2,6,5,3,4],[0,1,2,6,5,4,3],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5],[1,0,2,5,6,3,4],[1,0,2,5,6,4,3],[1,0,2,6,5,3,4],[1,0,2,6,5,4,3],[1,2,0,3,4,5,6],[1,2,0,3,4,6,5],[1,2,0,4,3,5,6],[1,2,0,4,3,6,5],[1,2,0,5,6,3,4],[1,2,0,5,6,4,3],[1,2,0,6,5,3,4],[1,2,0,6,5,4,3],[2,0,1,3,4,5,6],[2,0,1,3,4,6,5],[2,0,1,4,3,5,6],[2,0,1,4,3,6,5],[2,0,1,5,6,3,4],[2,0,1,5,6,4,3],[2,0,1,6,5,3,4],[2,0,1,6,5,4,3],[2,1,0,3,4,5,6],[2,1,0,3,4,6,5],[2,1,0,4,3,5,6],[2,1,0,4,3,6,5],[2,1,0,5,6,3,4],[2,1,0,5,6,4,3],[2,1,0,6,5,3,4],[2,1,0,6,5,4,3]]
private def specs_20 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18)]
private theorem hmB_20 : autsB_20.all (isAutWord 7 1048056) = true := by decide
private def ptags_20 : List Nat := [0x5eb350005eb250005eb150005e8b50, 0x5eb178005ab178005e9178005a9178, 0x5eb278005ab278005e9278005a9278, 0x5eb378005ab378005e9378005a9378, 0x5eb180005ab180005e9180005a9180, 0x5eb280005ab280005e9280005a9280, 0x5eb380005ab380005e9380005a9380, 0x5d3020006e2820005d28200053282, 0x6e32a0005328a0004c3820006e302, 0x1874000017640004c3b20004c3aa, 0x1ccc00001cbc00001cb400001984]
private def c_20_0 : List Nat := [0x9830011462420c42a40405187262804d76e61008290c00831220807e724018a3a518014936514005daab040763aac041, 0x819c100204384100408200306812414678400831094502815e1040072cf9440011010115599840010c301259a]
private def chunks_20 : List Nat := c_20_0
private theorem chk_20 : checkSymLeaf 946323 1048056 autsM_0 autsA_1 autsB_20 specs_20 [] 6 6 63 63 21 9 ptags_20 chunks_20 = true := by decide +kernel
private theorem solve_20 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1048056 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_20 hmM_0 hmA_1 hmB_20 chk_20

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_20 G hModel
