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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 121504) = true := by decide
private def ptags_0 : List Nat := [0x1002d38b0c00f28b1c00f18b1805518b, 0x5e27101400f48b1806938b1804b38b, 0x526710005e4710005a471000564710, 0x564810005aa71000568710005a6710, 0x5a681000526810005e4810005a4810, 0x564910005e2910005aa81000568810, 0x5a691000526910005e4910005a4910, 0x5e2618005ab210005aa91000568910, 0x526618005e4618005a461800564618, 0x5e2818005aa61800568618005a6618, 0x526818005e4818005a481800564818, 0x5e2918005aa81800568818005a6818, 0x526918005e4918005a491800564918, 0x5ab218005aa91800568918005a6918, 0x526520005a452000564520005e2520, 0x5e2720005aa52000568520005a6520, 0x526720005e4720005a472000564720, 0x5e2920005aa72000568720005a6720, 0x526920005e4920005a492000564920, 0x5ab220005aa92000568920005a6920, 0x5e4628005a462800564628005e2628, 0x5aa62800568628005a662800526628, 0x5e4828005a482800564828005e2828, 0x5aa82800568828005a682800526828, 0x5a473000564730005e2730005ab228, 0x568730005a673000526730005e4730, 0x5ab240005ab238005ab230005aa730, 0x99062010910620108906201005ab248, 0xb9062010b1062010a9062010a106201, 0xa146201099462010914620108946201, 0x94462010b9462010b1462010a946201, 0xb4462010ac462010a44620109c46201, 0x89882010bd862010bd462010bcc6201, 0xa9882010a1882010998820109188201, 0xbd082010bcc82010b9882010b188201, 0x9c4a2010944a2010bd882010bd48201, 0xbcca2010b44a2010ac4a2010a44a201, 0x944c2010bd8a2010bd4a2010bd0a201, 0xb44c2010ac4c2010a44c20109c4c201, 0xbd8c2010bd4c2010bd0c2010bccc201, 0xb5222010ace22010a4a220109ca2201, 0xa48830109c883010bda82010bd66201, 0xbd083010b5083010bcc83010acc8301, 0x99ca301091ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd0a3010b50a3010bcca30109c8a301, 0xa44e3010944e3010bd8a3010bd4a301, 0xa48e30109c8e3010b44e3010ac4e301, 0xbd0e3010b50e3010bcce3010acce301, 0xa4a230109ca23010bd8e3010bd4e301, 0xbda83010bd663010b5223010ace2301, 0xaa0c4010a20c40109a0c4010920c401, 0xa48c40109c8c4010ba0c4010b20c401, 0xbd4c4010bd0c4010b50c4010bccc401, 0xacd04010a49040109c904010bd8c401, 0xbd504010bd104010b5104010bcd0401, 0xbda84010bd664010b5224010bd90401, 0xa24e50109a4e5010924e50108a4e501, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xb50e5010bcce5010acce5010a48e501, 0xac525010bd8e5010bd4e5010bd0e501, 0xbcd25010acd25010a49250109c92501, 0xbd925010bd525010bd125010b512501, 0xb5225010ace25010a4a250109ca2501, 0x925060108a506010bda85010bd66501, 0xb2506010aa506010a25060109a50601, 0xac5060109c50601094506010ba50601, 0xacd06010a49060109c906010b450601, 0xbd906010bd506010bd106010b510601, 0xa49260109c926010ac5260109452601, 0xbd126010b5126010bcd26010acd2601, 0xa4a260109ca26010bd926010bd52601, 0xbda86010bd666010b5226010ace2601, 0xa25070109a507010925070108a50701, 0xa4507010ba507010b2507010aa50701, 0xa49070109c907010b4507010ac50701, 0xbd107010b5107010bcd07010acd0701, 0xac52701094527010bd907010bd50701, 0xbcd27010acd27010a49270109c92701, 0xbd927010bd527010bd127010b512701, 0xb5227010ace27010a4a270109ca2701, 0x9c928010ac528010bda87010bd66701, 0xb5128010bcd28010acd28010a492801, 0xa4a280109ca28010bd528010bd12801, 0xbda88010bd668010b5228010ace2801, 0xb5229010ace29010a4a290109ca2901, 0xc000000040bda89010bd66901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x1f4000001dc000001d4000001cc, 0x564000005540000033400000204, 0x59c00000594000005740000056c, 0x5e4000005d4000005bc000005a4, 0x68400000674000005fc000005ec, 0x774000006c4000006bc0000069c, 0x7bc000007ac0000079400000784, 0x8b4000008a40000089c00000894, 0x9b4000009ac000009a400000994, 0x9fc000009f4000009e4000009cc, 0xa5400000a4400000a2c00000a1c, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c, 0xf4c00000f3400000f1c00000f0c, 0xfa400000f9c00000f8400000f64]
private def c_0_0 : List Nat := [0xa31ac1ea1e141cd28923b83865d3b8b188c019b9a4dc11c9220357309e85435841dc00b1788b0727dadf0c00180eceb8400ad9bb8200bde982eeb959675c00b3deb5c1718120e817, 0xacb326758cf8800075181f2b0b9df87c43b8001d340ad4e574635d081f7bc39d520a1c5e22b65de16256307c50b0d23024309548922f10017b4824d38992b70c000e9a056a72b, 0x62166f77c499d520a1adf0afd7fe1e030382c1e130a5cc34c19a152a14e0f24448987acb6d0b2ce001459ed1693a9b9007d50dab8976b5dcae89c4c896ce00b6dbee800b8dcae972, 0x3bd9f4ca1e1707534207df126754870efdaabfe070583c26170d7b75d667c5c9853d9a152f174a85383c21632444934682623aa552001812168742e06a4d7b0003a8c6ba103eceb4, 0x16922a474160ad80770049a614f163118033e4000ef67d369c1d4635d0ac7c154f18fa0f4028785599f0d06ac4600ae614f0a8b60f0834f1c01c5d457ec3c600572bbc50003a8c6b, 0x9a0542753b3800d60f0769953c1a94a2a01b0e9b2af4aacc1c90694491dc645738f4f42d152fe8e000a84ea2a90003a8c6ba103cef67d369ec6a1e0f0953c6401f78fc809042a347, 0xe42bcb8b4145a2d2753e5ab8410bb5ae0f7234dd139c80003a8c77a3d9cd60fe3ad0b25c47b9b84120841d0669150ca11c80069b8f6714710ebc7002a6695015f1c00a25207f4c00, 0xbd8001d4635abc1e173bd1ecfc89805426c0e48a168594998783c2bdbd2f6000bf041e80639f393c9001ac1f269786295071a8d0d358449208e4571f2401c107518ef47b39ae840f, 0xa3d9cd7420785f83c898054272fbdf1d6859be5faffc93499e21470005f829c44e008e452438f92003b83a8c6b0bf2260130ad1ece0f602bf92285a16526617fdecde3b4494cad0e, 0x5e3ade56a198aed70493088469c44c92da422295ededab884c90db6c0f9780049bf4b7c7006983ea1068328d7b001de7f3e0ed9c01359a0568e00071de8f3e0d876b2770003a8c77, 0x94055d077a2d9c2f7ba3d1826a9b6b3a204539a24d4278731564281595cf9180c5bc014533a248adc2813db5088d9578e595e2d0482815b1eda00a283188b1a30a0b368b4b20dcca, 0x71922af719c0d2e8c4145a2d275b55af94001f8f926f12cf240077a2d9c2f7be0d1e8c1d945bd43c20c55891c809410c88922908e0e36d13c5908620b460cab7801168e22f20001d, 0x3399208cd8792dc84c8c95cb0f1499679400a84a1d217e0d1a8bca0dd5c90e3e5a25c8671f465e2582ca4f9400a84c28c42e4b6f9600a84c250e90bf068d45431c0ce9c44909b7c9, 0x4994cacfdb7803189b0fa7243674031c4b6f0059d381f3fa6c4367001a8449b4007ece003bd168f670bdeedf297485794103616aa476478acb2b4a380250e90bd1a8b30a87288a89, 0xc25f3077dc15fb037fe6800a239455bc00eb4ba50908e458f516004259ece008fc80cd6700631096f35489381fe657b8b673fb204c8400248a4577f730018c42485361f4e5bf8b5e, 0x11a26112427b40a4577b73c00a1e094472d22ce9e9f500aca65a1d0c58e09c6401f45a2c64088708984491644f68148aef6e7000ef45a3833837b508426b29090743156b3a2cb96f, 0xa2d1c197be6a86cfce5a3cb9eebe0da2d280b55aed974b8dc917760d5de09781108e48664348c88522bde5ecdb0e856528b0028783a7a7d402b2996874316382719007d168b19022, 0xbda879b67c5a2ef987499d5217dc45fb137fc56070583c2185e4e90c410a85344c907a66431dc0077a2d1c19ae50d9f9b7be72d1e5cf4588051350ac4aa8663048e0457458035c77, 0x441547cb0388910c009221c8c88391a4b02759a1801aee0df2fb7ebf9dd249152289460da359f0181c160f0861750664d042a14a4688038f90e07006b8efa63b8035dc13bd168e0c, 0x581a45888388f80e0003d175dc1be5f6fd7f3ba4922a45121916684d6030382c1e130a612a4119a19c33a8d686006bb837cbedfafe774926d1180c0e0b07841d1519a8b00218af23, 0x3a2180145d7289480708f06f97dbf5fcee9248a8cd68634c20321c9ca180077d77053688c00f88f8172608918395e10b886001df5c9248a9144a303d150d4635cc24d2f0c850bb08, 0x3bebb837c3aa45257dbf5fc0eb4758c3009a4d95c0e00d7706f97dbf5fd48a23ba8c0e11430368d36b39730181c260b0607006b944a403844ea7751f050d2a9b06438129e5546048, 0xd72d1d607ca21b6faf511df828bd8ee041b2d9ed36bb60d2592a9f4f15d3c00dbf06d169b55aee971b9dd77376dd0cf77c0de6ff7bbe4580145914d2120715c9c7c667e638910c00, 0xa3460600d72d1d686181f8ee7fe092148a34f221c626438f1de0d225193c00d71dd463e720fde60d23d153c004b255188d1f25400eb5a01f5dc1d7e510c9ed85b2d169b5da90c00, 0xe0a1890950d2d0607e3fa91469e78c08c2e67b0286d031fb908d29304a9a21c2c3d632564f0035ca2759df828624254349e81185ecf15a0c0fc7f5228d10e3131610e44263be4e3d, 0x43000281197c10c7730027a02f2d7289d677e0a1890950d2d0607e3fa914703a33cc8c8772098a03d8905022daa3800a136950489edb838ba24000511e4c11093860600d7289d677, 0x4d050234f991648800e08e548a234268a2d292048d26a95410329a0021ce2264a8035ca4511dd47c15a3ad0c30241fcfc950d279e501a3a21c626438f1e302220f6e6d1709a82504, 0xa2d088ed1709a4b29bd3d8ede51e340cfe7e0d4fa3a364f0035ca4511dd4688225181a0aa29a535080c8727244000281a1408cbd34003ba20e495d77040e861cb8d1aa45128c8945, 0x3f9f85c2c94b1c9e3710b45672329959ea070027889aee081d0c3952288eea32321ce28c721a08e9b28b48b212d3d3c2912971fec7c64600089aee081d0c3952288eea3a3034149a, 0x4698c2504220000fae3ba8c192709d148c4167b91b668278493719451d0402b6431c4844006b8eea3e0a894807430e4889e465141b67b7945a4590969ea14f0a4aa5c190e58e09c6, 0xa2f061069441188ee46f04e4e1bac56890860001f5c77518328bc122028fd0834a208c477237827270dd62b44822000321c9c9f80007d71dd460ca2f066d2a0c87279559c9208888, 0x67b78d05027c64dedbab8ac90c2560908800a94d80fae3ba8c1945441c8d111139a98d0f140acf89e0001f5c77518328a860e49c268c441a4d111460008c476f2300007d71dd460c, 0xd0ccf88c006bb82775181c18440a49c381bad5609132a2919c8501fa49194f6d1647aef460035c7751850226c37d4456595a2300007d71dd460ca2f04888c9b4a8393c9384d3c46, 0x5f8aa0600ac568908c0001f5c77518328bc1220524e1c0dd62b44846279104623b908800349a2369e006bb82775181c18440a49c381bad5609145752311072469a236273531a3030, 0x449586a5891b0936209b0000fae3ba8c194523113826b239cdc9039b06c6ac25f8ca4d56159225703006bb833c9c920db579b0000fae3ba8c194535f050c8c0dcf24f39098b496db, 0x9b122ac6d25d5e8ee51cad0666f0d2587e73448d4b0c74da7c40e5001df5dc1be249cb7e1fdfd13802c26dca00d7705e6931cd1c004403eb8eea306705d73c1ca4cea92308fdfa73, 0x6bb50a86310abee6003b9e40fae518328a467214206445a3ad2d3634419a81331886652f3784a8e00721df5c9b83c490030106dda5b8144d800501c0bcdea8894480103221df5dc1, 0x9b0fde67a49d1cd0d76a144d49c72801c877d77053707b794624d23f9674fa9d2f1b55a4b1e8f43470001f5c77518328a46721420644e09e52547b9a6e0f6f28c4a3ac69b4d80068, 0x518328a4622705ca1b9e49dce13679a1be48aad5cdadf0033cefae7237ca04f6dd5e330736156a5365a3cc603f3fa012d126f800b25c7f4d8010303eb8eea3065148c4472b90a04f, 0x3eb8eea306517824681b7e554075394375846390a03f3ca49e6ef585cd365191b5c48a8560e060806f800efae491787b326d1b2a2595a258561237bcc012773979ca008181f5c77, 0x92081de00401ccf44d6e3385c5666272482079801be4403eb8eea306705deb07386d3c35399e89ae31ca49fa61778000fae3ba8c19456fa20d0722246eb15a4f09d00c6182780044, 0x34111df060dbcd007a72d4aa911141a58cef0001f5c77518328adf441a1df060dc9e78721c09c6f11ab8b584c7183cc00ef03eb8eea306515be88341c8881393bcc6a3813b098e9c, 0x4f31cb7a7b1a4f8cdf0031d5e282e2d13c002251a8b3c939ac5b39612fc66860001f5c77518328a446f9c9de9e0dc9d0ce53d3a8702d35afc8800434a90c0003eb8eea306515be88, 0xb6ba1e600225190dae3ba8c1b0533a248a9c6fb14fe7210141411e6d0c0555537869de00d71dd4644a32181a6b6fc14ce892291db87217b7c0044a101f5c7751f04262d9a4c054af, 0xa84b2c7c649f1cbcf30037f5c77519128c8606c14ce9c44915de3817bce6b2921368dea7092820620640906d1b7780089aee0b10e8364640c0044a301f5c77518e05ec09aca6a236, 0x224d0efae79248b35eafcb2c7618180164721fbbc0044a301f5c7751f050c0d6fbbc273479b14fe28d3d425963e324f8e5e430008807d71dd4613944d05bc11c0bd8f291b31051a7, 0x92414ab12001128dae3ba8f834506a00e67ae2915df12963c9243971b74a0596d544d8dd000fcc0dc960035c77519128d450681c265e9a4a20661303f6535eaf8dac2bc9658e2400, 0x89000d2578dc480044a36b8eea343448f40d0a49d0c0022519ba6bd71dd47c17283500732291d1072719a62461732bc6357ac9222400d71dd4644a33941a9ce0a4872b478c04405e, 0x9d627d4635c4a7479490e05f51a9965689618068f9320001f5c77519110c1b9404eb13ea3374f46b06a6a7532979b2a312491656830199f25800d7705184474518ef124411c7ce4, 0x304d65351b6b3a20452c226800003eb8eea322218372809d61d13ea34b2654506a4e785f9aca6a259b6ad19d1018114fe8913cb00077791e45f35a8966780003eb8eea3222183728, 0x4306e513e7456259326e9ae253a3c8185cc4650c00c003beb924075184ea353032d12c30e2068f806004b00fae3ba8c88860dca02732a024a7932006b8eea32251a8a0d03ca026e8, 0x378690c00224ea7cc4600ce58003beb92479225180d0834a208e6b03a8f821b4355e3307ac99c91279cb842730a90a53c595a258021a3e218003627301563843000894603eb8eea3, 0x430035c775181d0d120d9128c06841a5104735f06af19ac99c912772384263e98549e3369900089463b81a10694411cd607d728f82794921a513e464ea5813708baa3072c8c49296, 0x229407fcb699e926222c9bd2e129e0010c449a01aa512d71dd4746a283611c1139e90058e2c0e64003beb98a7f144480006841128c07d71dd46694411d0d120dcc89cde09c9e0a67, 0x3ba8e501367115c8e84da22463e79248a332001128c068421a8a67d71dd460d0386e0a139a54a25328ccf06c925e2f0000603eb8eea32251a1086a299c370509d4a680d444649cde, 0xd71dd4644a35141a060384e0ace0d935d0893989d645f9ad462486001128c07d71dd46068421a8a0d33af2513eac04d9c4539cc84ec53f8c00c00d7705788c225190d4503420ce07, 0xdc1578f3a94c8f480e28a206c42c09a2286006b8eea3039110d280dc1668bc798184e3788ba44c5758cc801ae3ba8c8946a2835baf379800efae629fe25a7d4ea35420184697800, 0x5181c89280dcd28d4506a18ce892281b82bc1c0de7ee994d5c902f71d4a23c92809950bc001126946a2a18cfae3ba8c1add4054a2228133117800d71dd4644a35141a07e0a1a6928, 0x5e04c8946a28350c67449153806e0b15647f393bf8a202813d27246d4fe535f2b8c0d96178ce229632cb7401ae3ba8c8946a28350c674481a68bc591ca25cb27d4a526c5e0035c77, 0x620000c4403eb8eea3368de4d3a0d8daaac460328563095af00006225180fae3ba8f834506a18ce8922af026dd6e3c5e492748e49ee343000be2e58bc401296e13db80003eb8eea3, 0x44a008e383e069e48b719211600031128c4d22ce5e400031128dae3ba8c1a1c3f4e4f8336e8000c44a301f5c775183439270985222dc002f08807d71dd46c4604b0701b6555eb230, 0x19a15061a4180382af379843493b7a5dd600459128c8635b104cbc3481f5c7751c99cd3a2d184374a9c84c1b113d37dba00225190c6935b104d2292508efaee0a48a2b475a5840dd, 0x384dbd301f169da86000188946d71dd468634a0ce44744b441a1c0a49d0600225190c693581f5c7751af188266e20e7d590da0c00dd459128c86349ad88269101b5c89253ac4238, 0x8cd495e9e2d091d31123894e6860020c0c44a301f5c77518343945939ac26143f4e66930a91b60e863ca4852595f9f16801008010606d71dd4644a3034394535ce4db07938511047, 0x3ba0d1044a301f5ca3431ae8a8b83cfdd2f19a4a3941b360a4b519a91d8ce12688fd26972ca1800013ba0d10061b93ce68b00004ee83441128c07d728d78c4838ba69289806cd829, 0x41a21164739a275c863f81d47074f06e3357ac99c4a30612180077431e489287417d3c003ba18f3ae3f80506884d818894603a8e8ac51048cce8927c1e7e30ab86e50e82fa2c0001, 0x901100195d0e5ab797d157331a3cfd7733a4af66b4b9ccf6740e00a0d0b2aa1510300c00d71dd4607225180c8344005166b23a24e68636ce8364e6fce5bc6709c140200009128c77, 0x60d6c8e39721dc0001270760b239084cc59522704d664bed0e2f7c06924a2db42b4c16454b25ce6de308b4bc2a5a9b80141a16540da0039b8eabbb45a6d56bb648536660fc890022, 0x64b06b66b23d05c8404180210d1279dc004e3719e4ee7099599e5581401067a5ba186c7737002042c9387068f9430005814a9550b22c00004ce4e129dc6c385faa086427220c00c9, 0x123bd4e7a1520c00b154154547a7796c62f55a800032292350c465222ac00db6d04d3c003b93a4ee709b3caa8b4f0b42883448e0a0a8418016eab7293e109e001386c2441a2c0001, 0x811b46e9e3c9b800558b994af234f0009c1d2794254ea728fc18791b2a1863841800026e3ba0e0b2390850c4892211ca065a1b4c8a6e001b8ee4e0ea0c180d4491ca0454f2ad6a36, 0x202ac0001681ba4ee77284c28ea59ca20c6d1b8b6ad39a4b2596c1180a81c41a69bcf212142793e9786400a283000043a4e3720dc4e4206548944be832f927738e426cf6f395d4b3, 0xa8d4e903e02954ad1859994443712c718ecb1801400ff80bd40a0500005a06e418327b44943a0da139d41690ab1f2d5665b7a954ad22921896a001b8a8f2b204904deb500005c4e4, 0x1bce5826b5a800894335a0c00d0370149f3d95031060500340dcb595344da050649dce138337aa952a491a86bc2a95a053602800032390989780000ca8db5668cce88e89d04d5705, 0x53654101700340dc055a8301b287404e0b51a999cee89279408b5a8db682e55e3966023f3d25c541237814006e93b9c270641af0aab53bd52a45681400b2b50049dca143d0b5f26d, 0xbb4010a2d302d36445e18a2612931b4921a953a99b1e0a14cad517ebe0b2c2000072a080400002a4bd6332a4031229480000f074c9f4d98afb6cbe5aca36a3d882d1695200002a4, 0x528754218ab07f82bc2023914742798ab49c181f500256100002050428d43a60e860173a9311273670918a267e003400a175202184a20682907393f2f0355a2721ce28b028000205, 0x311011405003400a7e020100001025eb19953110114040000548a50ef05421f0c5598444be826f9436219509235022ade484ba5238fa0201001178c19a88e8e415472946200002a4, 0x523414a1d50b083044be826f943969f8cb184a266d96fb59eed420501f80169b42800005e0df6f8a55087ccd4474720aa394a25000a502a843f2389a80b2974a158fc0000deb1995, 0xb55ad4abc20228c49b61239880c9884e9814400b582c71c23801289e84e620d33a718800074f41e4747238004f0f2398400b626e429441d0e880e5280019440699d3894000040bc1, 0x339dd132428114aa6f6d404543f3d2380004682900bc13f06d1dc56165b4397d168ebda4b7e94f6281044cfc00008178240451d0c49b6156ab0306100002a4021f83605e0b40eaa0, 0xd168f49a50206da12389964508e0620e8646209bd0ac20e231d4e46bab07e2480aa87a8e00308702265ae512351fba98400599cd983f27c05183d6baa848c20048e89287420c260d, 0x153318a0000820c4c29d1b67a0d33a7188000082016654c30800013f02008d02202d42a20da38ca8520942860ca24a01a1344c40ce8e00004fc08e0df6f9a12202d44a152daed4a0, 0xe364e622628000208e090188c59d02da61c06cf5880069cf49ed9398946ec9658a1a600339dd132428114deda158a954cc1234c006d24d6a7a1a0699cde7744c90663122b2db424, 0xe05298c500004081b3f023828e202f1a12809d46a6c498b14c49b6170a7498369267a6f2383d12731131000c59d4bcda490956a7a6f4291c66d9570898a000082cd6419e9bd0a4f, 0x24941cd186c97075012b15604dc004999a496a00002c406010368e5e1f810d03126d840e9884d8a9c6a26031267304aa85b3d09454bf6100138d33d1cc7e56773500025112fda600, 0x2d9bdcc316e000265e6dbb2025c7880262ee2f3bc00f9751548eb0988b4287a7580018d36eb7d667a23b1662e20006c26c562800a6567637c000c0daace6469884d8add003502485, 0x6cc909e50759bc7eef07118f2921c0c5c4132f36d602b12331c400a8966023d2ab69ec5b7100002c289b1018040d9f811c14710178d06e388eed99213ca0eb1fbbc1c463cbc65e12, 0x5b89d6ef55b748c2598b0560131bc19f255610009e5075214c8ef0000419c12015960256e8fddcff80918b2d7d3d8c49c6653ac00013f37016c289b1018040d823828e202f1a077, 0x228d42180f82e4c128998b869caf714fa80128100001472f0fc0802341841751698380b4d98a26129306ab44e439c556363c8fdd40d458100001472f0fc080234036c40630a26dc, 0xbec72f8397d15cab0145800028a6902c25264380003c1509f4c56cbedf0a36bb52800e20d01ec167e0028d421fe0f0d395ee29f500253e8000bc104000100502800027e047051cbc, 0x28daed4a01001cf7a005a7400848fa3800080280546a1d3074315645a651c62bedb2f851b5da9400710680f60b458000a01042853a87059224d0909238000102822aca13f21c8048, 0x50081886d24ab462766e09e10dd448520a1b6146dc400210edd4dd002b9743b6e0022e1b8c309880061030d143610000243a24a1d0420995dc8ce808f1840004014028e315f6d97c, 0xe29d4b2b91f95e04f20057ac162788000ae071bacf992778a158ad133ac0001029955e7c2915051015c8f04cb877800422356bac0001040153aa245df40d7c32c7d0b6c2890ed76a, 0x7c0001005379f0edc61da4df000040040a0445a7544e22018b2298329aa449c759dc2905a8d4d9c1b0e3c956ef11ab8552f060367af300004100531260d522281bc436611d96c8f1, 0xa8c0cd50c513e02750a9050e62a3e1db8c5b49c3000016ab49148b4382c246d0c069a950ad468e41326256180045365f0873686a3d03000200ba75104ea1520a3e054803d718b68f, 0x92101a48b10bc4502b3f8743d5a840cc292631cc5640c2bba03c00008200a213549080d9694415b66b2d91e3c53a965723f2bc09e2006c941b0ad10c4000010401480f30222f4f63, 0x2e2b5723a898000a28159f22400040040af320354088b8fa38d49c8842e1a1485800020504010d5242036544d20f1bcf8762871450521dd795b007f89878ac88000100102810d49c, 0x3521481128a4ac4f2c56aaca12c00015448b099a90a279644c56ad659249d17a60d65800028a85a7c658a2580057330a0ad188d84d1895802246a429da265c13b722800029f0ec28, 0x863cc80d20222cd485964161c1b894525627152b596491ac62546998ac81857744b0000800814d485511011613964121e49991f050ad13899992c001b462ad390cc3b5a990001001, 0x9e00010012044a6a6f3b44cb83b1340958571e4066c009a8e04ccc9a80002050428880ad2813d0b66b2d92681d3ff338b61afcd401343cac81c479ecd000571fbe66800040040aa2, 0x6901116a29636649369e0a0f93e3f8767f4093524c61398ac818577442c006d19c7a800002a890b04284ca7e00108c6093e0002002409a9bcec501dab44ccc1bc21baea22cbd7e2d, 0x5ecb0000500822fb7cd6e851d6cd65aed4a003e8b57a0d482ede7b140c2130c0002002f30222c808a69356168705848da180d56a3d1a3506c98d44a9ca1600040040b0c85bcc80d5, 0xd1667359b2c819448b18121ab4742b10da49992b4ecdc6e89db347001a8c6d9a18308b44a38000a08035f6f8a03e5aad76c8f884c6bda00000a010401b42d28490c908537e884263, 0xb5a26d442501bc502165ae448575c25000050401116f385e5b437dbe4314406965038b98d157b339acd9668e288d06e38fa6115d0a6f5c885840002822fb7c864b281c5af65b31a1, 0xbe6b40da161011172c4a2610b6cd610ed76a5068b57a92c8a1e70b138dc70d96e9d9280042cadb8768580196ad283655c25798001005965f6f806511a8c724a1cb418942cd12d80d, 0x35f128654c216d85121daed4a01042e8ecb56895705024b5a304e4a00048b82b95602b8000140ca24589c6e38841d9ba890a4b287273586e891b3451c000c06d125800008200b7d, 0x222d849477900c5914e3acee14a8d4de4eb000200205202adb28968988289891546a6ef778000aef118a0f8ef00359deb87780196aa10bbdde0002950b28f6b000020802b08097d, 0xa8c0c3c00040040a94203ada40445b09dea20f3c9c7369e0a0f821991ca4c1d31ac8a4577b0780005511409e6f10cd668280e9fde4000282002942028a201e719bca01e000200205, 0x8243de66d0989dbaea3d4bc1aeb00005281e91490c41e0002002050222d8494779003c9842988a0d271bae6d3c9f8a0f81e0002002400222ec75181bac000800a50800445bac3d63, 0xf1a930626921544c275bbc511282126647c75801e6ae13bbc000504005284002078d498313490ac275cfe24f39589dd600040040a94200103c6a4c189a48551309167c3b450503b, 0x24c0c000104014806a4c189a4855169ec7517c04ddf52a8050567c3b718b69379000100500a50081e35260c4405122daeebb1d45f013a9418281d271cce42775800100102a508004, 0xc0681612ad681a8cd396184e3618b3194af038a37185d3d8e15b7c1f1b057cc0dfafe94000200a0161011169420078d49842989a4eb7940de627133303c0002a154428891f20932, 0x85048567b4a0000a1e024127c183fc28000504004817dbe0e74207d1680900b849ec50f200014117dbe684d52d92e94d3a4a268cd0a0905aad96b75800020802810d41e43a29a46d, 0xd4792800008224840854b4d144a11ae2000008200a40bedf248f2505aad76cb75c139720fdd8fe381332a140000814101e021a92840bedf072eb79282d56bb65bae172b8dd89109, 0x734d4ef0868b8d1a4dd370a720c9a8000a080896d389749dbe6a00008143da04a011166d0c4225a624e489081408b525e72b38c44cc0968000a075d9fc632d0007808948821d146d, 0x40a940f1d26a659f881381f08a3608cd24a34000102820c56c101d5416bb5080000500cd5281e0222ceed171a374c1f04a70c536a1d108b3f000301d439b0000a1e0222e5b26, 0x2a503c8d205f6f8390382cca433db34409caf07c1411e29fd7d081ba340005045f6f9a0a15040f67505b2d56b038000a014a0791a0bd04b64ce609380ee112da70f4621501d768d, 0x3d8831b8e505aad76eb85caec2ba9cfc2e80098aaa8eb000140e1f051fd7c279f80010053548177c5af4b527000f95d253500160acff9680176ca1309192bb0009c4ac95d8000208, 0xd04ab4cd7989c6ccc4a000020802a28f6401cdf6f88d000200a0131082fa07be02ca27b0f000020445b083c9446cd4c4200382dd674020000208029a8817d7581ef843c80e59b8f]
private def c_0_1 : List Nat := [0x45100877db6336f810365bed696b516140977902a5c360000410053522c08072021d14d2368603412ad350e4271b32851a7a7d8ea1c609a48f05f1b00002083523416072021da46d, 0x81e9d2f635df191ec23616aa4920aaec014fa804d840002a88d4043e2ec573e879fc2abb000200ba9bedb24b7cd6daf596ad5a812e0004004804303250000104014d4040f2506c0b, 0x4a0104f0b95b30ec2e131721ee200005c4625d8000208029a86c854a2ecc420bedf0a30b138959636000d8d4854a011a4bb7989e172b661d85c262e43d7600040146ca23522c08d2, 0x4bb0ac66c15d48f8760af18b492620000a6a42a506cbb6928916e256bac9396035012ec4cb9658800029a90a945122c08cb56924a117822ad5c1b1a9b25469591607cf975800d485, 0x4f82c88d420049a495000103010822540005350da3e989a8d80008009a916365db12184043b5514d236860340b0946ab4d40d930e4951b00010051b2ecd48b022890a946931207a7, 0xa49c4000102820089542079772351a213e0b22498806d0d125a55a2735db66e388b8487f3cb2c505fd3d8d23c638800366e3700002080827c16122234880bb0001402084aa21361e, 0x1b1c542a20e8102b289b100db4c0b25492d899188f8764c714a75e49a5400051b1c5441d36d6942040aca26cbc070320c85378c4443360b304895000140895420797671d30603a15, 0xa6552a512622610a626c3cc9e37572540008008146c71510102a1d4ad24d954a944a98a1944d880bc063109eae110dcdf136200002d856b58cac45d37d880012afc70c4000041005, 0x3726d0a942494230e470b10b85a6a248f30191af04044571046f43a603026e86700c06002e16a02562ac09a8003b3d8523e3cb100008028046c7151284081d0aca26cbc20256926c, 0x4aa20dd2a3693dc8c42d14cf2b31b80c00051b00d9c04361c542a24aa20dc67322d5bed33d072b15aa63e4be79148b8f8cc182d4000191af0ca44670000a08021b06c7150a892a88, 0x38a854495441b9288c429bcda4f11524e6130e5216a0000814103638a854495441b8086c5aca8066d279012956bed10de48be0305239a19e5f4462fb7806000280c086c1b1c542a2, 0x2b1811f012cb7800d4018d92a88389bcec4982498a6647535800055a8d8e2a25080d8495441b9366d27d2608136711290d20e1cc44251b9f196286a0000262329108800028200636, 0x51800081d0ad256a007cd24be9500004ca3600014083638a8544954426cdc035ab52b4d66f1246233429e596ce112b9983f123e60c5f018000aa250b0a0926671104464692ce5453, 0x6fb892c960002072e20001524df00004160b000174cd60000e09261b47a100430255d4d60bb78140a0001544de004124c3601ad5461ba455428d444a1c846f6b00010486a0000aa3, 0x15391a00250070802375b2891b0593072100bd5d0b000153098000238b0300014f87c0001542960000e09261b0292cb551b09d66f3b251bad905000067143c29d6006f3590e0b, 0x9121134cd75124c0726f8bc4d5e6540d16008f428348a95800140384258de7c3b309284981b8e16069598a48d26cb60513c8580002623100006044c46a455e0b495112b000179925, 0x2cb4916002f8f9b70b00015d4a250858280d3cc9c36f92f8f9b68b0000e10040522c2ede6b1c546144d53dd52b30078f2df910bc4d5e6540c14000500e1004859c4308b614ac3d1a, 0x9964a0da808f4720002a880708020c472603cac83a15074a062000081410315101116404a232fa1dbe1c8f23985c08720002ba862a250b080708024c8928b4e22526475942e0451, 0x922d472ea359b92a1ba404c28893d10870db39138620002ba944a101c200879108bd9c883d1b81af977154dc000081410a218ad6092632a85840384010c07949085106e46525a4d9, 0x4b8e430000506014001886209264202c6c8a758e52e180002002401c800143138cf8070802060f2723012616cd8040908511cc78341800022de390001402a25080e100418c124c65, 0x379d9283b71acc8a4d214e4300001828db04930da48184b3796ac2189c910491b898de7c6625050d205000e4881092400184b028da033b93d121c0a5206200051b609261b211d687, 0xc4da24395680c000302028d908369dd4672440dc30318d4890915868704ccc650c20628af52ea8df0997cf0310000c080a36420da1e75a1d2e39188000604051b21037149b5a277, 0x4c3792c0456b2ca0e45702a262a688962e1b1ad3254130c054f2c42d0100003948603000a541c6a698406000e1360b6a60a0008224d2020000803051b0ee316b0742a1094552a496, 0x1880130044b9890a94823792cad65bcca117722b836350eca2980c231b05b310e801bc9642a60089731251e7170dab4a0e4822a42679a8969881d000175218000174e0a002152904, 0x890740003023792d298398c0ce61c948f20e9406eaf59181f056236907400036f259308582250080a0c25ec66269074567c3b0c7545c183eeb25a30d4492c5020000a932480011c6, 0xad249e1b0b520ca2d368000a8032800d60e9993c00053f938000394c1cc623003792c1d0988ea7518907400030e811bc960a9e4b45f731d9ec361586da509abb5046000e9b2a952, 0x9d830ff33323448a807187400501fc2e0480000585a653f8000a753a80006d2848e5a9383b80006040ec986c966f308c71d368a060d2370e76071000175e6e000124c236f2589cc9, 0xeac8fe3945af671976a166b21ba4be8be8b000172c8b0008c6ccb569c4a03f4042cb3003f8015cd9129a99c710000c08de4b0764cc21b08ce2b23b8a0ea4e64af4b2151cd243748, 0x319ad9d2a3f9e4b43f598886b247a890aaac5891916000a93cfe000181046360eb792cc24598cdb1d371fcf2b90a93cb3490b3fc3649a4178da001cb53606e3700006966f3080823, 0x490000823369b06c1d65b795a71281bd16b22d0fd1e922c82aa415276a06293458012f63498006cba8108a11241aa49ea92000053c92000151e8f000755a04658d8e2503788cd8de, 0x5c950b8d202000065a2941cda00023786c4f69424ee39371ac9d440713c00030208c6c1d6f258da6c458e52495712e49e6eacc74371c7d15c9e00272f42a4f278000b7c4a800117d, 0x2e453600368110e393b9397a094580072924ac0de55e4b9dc000403c99cc3943a743c8490074f24e279860657af400da0002a6c9e00018403f078d4d43a00020749e0693398726d, 0x4221c7277b61d4da8b4e2780008b52700008b5a2c0005501b4006d458d8090402000088b0f275381d3c8100003021b4169d0f0d937208a8749c4f4140f24571857850fea71693800, 0x612015c38379d874a5001407e8085c00b2800000d3cde4b49a08231b010ea6d3e27042384599594a0170e692d80dd2028a29d8301b3350000d64199b6c8ca2000154aa00049a0836, 0x322800001218040003024124c364f2814494371be3a214f00006a04f259bcc29341046360234850a57498cd6d8209bc70cc598ba92a20dd21ee5e51001a4a56c084a476528012cde, 0x174e666670380072010300400060381800034f010022383aec526f008000239492553c0411a14ef0c36a71176c904d44d10640a44600008e53c0411884d46c37a8214230025e5d0d, 0x34301400000a1cf86f03a79a4e62e0104f146e06061aa5000006074f005a4e62e010b46194c08af24139a566230000dcc0143b792c9e0248e0ed8360a4b46f74941c8d9234e9801b, 0xad1e838a00000c0e0143b792cd24f01052211c0ae528557330d641132cdc7181d8f436f51180002d243a7808e62e01c46a0108e056856e01c000303a7802d27317008e97da824826, 0x4f01002870388e0ed8149bcec3a20ba402000181c02d243a780823379f0ec5c5009e48d91314076dd71c089a57abd65ee301e2b04600019d8b87c37b792cdc890635430acbec3661, 0x71830d04d93c4426870000d3c04838a40e7643969d2070000c089e838a4d8014b378de2303189784f0a83a75330d83e731a33a1c0003839fc828811800070700a783c102781c0003, 0x109a981221321c00036f01c029e021b0526f3b250b4e943a55be920a9fc1c62a9551811413488fe0001a7808293b169d27c819bd286c6f2580e01af080c4516e0184e6b20b461144, 0x438000a7e3f000060700a59bc7f94a1c18685118924064b8d90b184a10436e3705292b177396426cf1e408ace5889fc0098911a94400019fe5201439880d4435a1c0007008113036, 0x424811c552b3fa34610fb7c0800018113c01039fd3a1e3f2122a1d9ac82342608c2039596a21e0630af330e8df1c02caec09ca441801000152291000100e013f8790920133299038, 0x25374fc000080c4e386401cde943b491b24a6ec21802f344a43a0001806063802078ee8a0d5663a276cc789a4a1aa9c0e0047212bd200240092550fbfc9e570200008ff7e9840800, 0x31893c00723450ed844274c536a2278000383b6110620acd907283386e329d0000c74e9119198087000e190073b1bdbc9613874c4063f225a2149649e861b0e1ae7b1b341fc0001, 0x4387544521b495d2c00707400031c320fe9bc901d306f4a1d9bc968393e422f0ad5050ac43b606cc006039a6bf9dc206a870000c70c8039bd28766f258ff0717a78fe004f140fcd8, 0x11b61d23a118004825922740003311103c0642a58467e4a3a686d11d0313b4443800061d1c09c4d24911883c064b378de7e68a245e14a506c391b3f80006386440c0ede3b1fd315e, 0x133019068adca48037a0e55d40d5084400521d3413c00029f4fa000080cfe876f2903c1a8ea1c00030e9fe0e2e178e10f238ea758e0737258de236c2fca00c68cccce870000cde94, 0x57360a6251d105d4cb748dc900008c8d5e5c29ad204ba12ad996c72dd6dd4378e901c8aa1e0f000402412e6e4000190cebf2d802488968b64226c3b170b6b4812e8869e80ae4ab23, 0x98024012304941b0d0441b020762e0ecb4b4812ea02b92195648256396eb72a200ddf6090048c223c32120b876091d13e430f8258d46535144a0c4082400111e192467b5a0488676, 0x1874707f838bc5d52aa21c9f216b1f412106381c506f4c2506c110480154bf064ccb64568844002412c88200001a1cff213e93dad07178745d54a90e13ac7038a0de234c2fc120c, 0x88012406b6254168b45270ee6d08000ecaf0f02d15241c9de7e6504800701d049d80e2713492441e038000638049d80e7536a7116c7bb0760e2f1754ae410b65d00e00908402000, 0x89883c20031bcfc94570240003038981324350452cde379f128d25043d842e098a2530e779a476b3088000203080e514d26b86825598e334983471aa8e0c71d06c50d60558dbe31, 0x64f45e00490192e952116566581ec044e002c43d84138715a5b012c88c00291743c3a00009883c20490192cde42a552851572e8a04a2138e883d064056ce72c0d23611000980e09, 0x96940b273a785012000c92864731380167244b3790a946908c56ae2838c4e2f1b88c00014a141c64a6f258fc4247ace54581ec04b2c2b19b1f1511b8000203252cc76581ebddd81b, 0x84c70500a4ba4c72316b931aae396acd6e691f3a43a00370c1a411146e0220002edc2200018040e260488423240eca4d2b32c08c203945349ae1a0956638fb6693068276ab8ce12a, 0x452544627c08bf06376cc78944d71864422b668240001019bd500b0ce11807a23185d2190000c6ee9341a5863700160aeb71b8001182178000b7f13800117e1180006cc104919559, 0xd864acf7739801867998740003599e8ce0f9d86400090c89a45203502400030481d9503af011308f51084a4e9319a180190000c020704b31942008d66121d14028309749ea87231, 0x19b51542659ccc7a667387400030683e76260007413213e93dac071086e506658158aa7a7c870420001826427d27b5a0e070c959eee730030cf33108000609909f49ed68381e4506, 0x108e5a838ab8e000731b871256c0825516de4e06cda0808ab8700004230100051a583e370000514ae0d0cc227c10800060104c1c5c0727c5a427d0e890431a0f859a30825070df59, 0x240000757acb5233077b984c03f7ec46a5546c16448205b10c00ae6c8808000311103c3b42a59bd44284d9103c00188881e03214843b000240e38220784085572507000018240f1d, 0x599e89043001203e264b120000351a201a479d9200003abd65a9198390c7a4871c20a05e36368860001d5eb2d41e921c6241fc919ee9311188f44240000601abd65a84a1ea9d5433, 0xe8260e2e0392cca7a210edb03f23ba47600018e4dc068e908881e429080003838dc1a1c41c20c46c4d541bc1b24020960001c1da4d84011dd2480000c3a09838b80f57acb508043, 0x1b87072080db783c101d80006430e8260e2e1d908c4440f5110a966f1426c881d8000607598263a421c9b97c420000406098ec1d14d80d1407e966f1bdd21b14ca1b646210000643, 0x4c7422290000c02090e8e0791d148403439450740001018243a381e476463b838b80e40429bc6629a810d4a4859908acf714800726e032f8c84300250a0d8200003a07218ece640, 0x4b379281b575686a1d0000c0f5983881364f90b582a7d0dca29b5a0603838c18d094cb92140240003038260e1d6632852204d93e2d21c93582a303e8a2b34d0d81c00030387594cc, 0x6b055a8745686832258d059a308280c8de190001c06ad3eb5996cc5709245060d864ac3f7b864000303c1eb209658749f216b054fa1b835684835660240003038259759220787885, 0x18579e81d0001c06010487440338b48460c93e3210824900240007018259619311103c3c490190a966f255285156ab9c8b9208fa872c06225d0250dc643a000181c02cb8393e2d21, 0x49f45298511a970248d151988f3b0cabd08818a8284ea7858b3531480002070d4d5051a0f8a400010382440330e8111c2981b243a000221207206409052000080c66983b1f0a503, 0x160ec58000081c643b8415c54140b2e69f532c8ec00e6768c81908150525e3b0001d5acb662b87105130b166b91f8b000070d87268380001c1254292e4600002a645c000081c3acb, 0x3259bc360da16b41c1a928e61e0001c121d149883c9203259bc951b1450ab94a2b48250a1b92583e44c08b01d0001c3a09148ba3e8e350d9bca28d0c11f5e3b0b2064e148000c39, 0xe8000e0465b242392848a012000181c121dac87996c91040c52048d259bc1c0dd6808000181c3b590487853228d0dc395a0d8d1ac783c95c3c00352623f351480006010ed64c41e, 0x490740007008103a1e0c8a51a1a6f2883e981b938f826104221a3278af85800018dc2816a50800004038dc381b043655a380f800080103844664e3e07c3c00018106f598e870531e, 0x6406ab2351a5683a00018040e0491c74223364995909d0c80006044d8243b1a14c8e3a1912844ca090000406070226c3a1e4686434296f261441fabb51b2ad16142079237d79e295, 0x44c789a020001520050000406040382432173a9b49cc932a71176c1cb483a33190aeb35a8f06c4a6a870b654695907cb0fc0e8000bce0f8000e0902004067536a71176c1ca29927c, 0x6ce04d262ac52000200e121247984b8fb0f8001203008103a11848a031aa4b82926314a88c4f8117e0c728aac8642e2ba830a9ea34b0142a0bc2176538507619d0b166808d470, 0x380c095965d6a3c34662b04a4c6a8140009018102e190e846b30914028309749ea8723145254922313e045f830107ea0c2a7a8d2c052e854178494e141d8666b01d06a1a0a63c02, 0x124a248153541c300003804081701234161a4b06d966e041946a110002406040105eb31d8481472924b8412a962c86df6fa8e15c16000380c0959658146acc570d09b1c6a8900a00, 0x1811d279074a27a1523c1db2690e80002040181c300208ab42e8d058692c1b571e87ee93c8388f3d0c80002070200c04115685d1a0b0d25836cb1ab315c7a280fc9a85749e5aa0e, 0x181c08010102c23576a2b51a1a659c55c85190e8ec18000040807018091a0b0d25996170d8455a180c8743e501fa14deea7c8888f08948aa161100011c8d91f095f3232c07c0007, 0x468692ccb83d282619573645a6999874000303810021701234161a4b04c30797483822f7abb515a50239be66322f1e832000200c0e010102c23576a2b51a1a0c1407e6f3d0c83000, 0x3cbdc1c1d0a88ca0470c9be6632361e9b43d0c0000607020042e183c8742ae907009720b08d5da8ad6923434cb38ab90a32209da605c1180002070181030790bba41c0b08d5da802, 0x6a2b51a1a65c1694f3429c48f33751b0c0da7b8f43a000080c0e040c0081611abb515a8d0d259961709c1694f30aa14f2711f91dd419000100e03008081611abb515a8d0d05c30e9, 0x8d5da8ad0b8643a0e231e5c83f23ba832000380c081805846aed40132c3a23573645a259548cd21d0001c061d0c0081611abb515a4799ba87e5e7b88c00010381006180102c2357, 0x8d5da8d256865641838ab9c8d9428f84a3a91c151e5816c08b213a900800010201c06110ccee52b20c00817576a2b51a1a659407e85379e9d42222c205a6c6d060000303860040b, 0x65ba90a3f38818000b0180838d60d85c2d290783a7a0f0000806d6955301e159485c0002020251a8a0f0e612924bdb12a28459b53811000086e0b0000406070205c04cb4682c3496, 0x819e4e41c1cb4850cb02869bc1b0423ced5fb0d92cb662807c4208000080e0b01b78360f3c9c838611d3e50a5f2941c10000482c04070203cf2720e01820de0dcb2b408a1878d641, 0x793926311cb48f2126f23d8a5aa8820000203844020b0203c9c79390707208690a196050d3783706083e47e1f1081400070232cf2721f15d592312040000203844020b048101e4e, 0x50000c096a024000501d5c1200030083c08000140759030000e090580822010200c380f3c9380c050524c62086153ea0de48850345f954223b293481400040481c2202058180a0a, 0x48101e0e3c8407cd707800040b0080c0a2008ccc180e9d83800030282c021509d282200010140e0904004160a0689a4e790804c7ccf0780002de008000c01088680200048200ead, 0x82a7402000782c04050182266f00a18294030002c04030283c10b106cec226b30bb418000082c060504024140c9d919c8ac1f84410000780816104340022000401d96100001c100a, 0x2020700400010581404260100002073c804000f050041606048142004042c418f0018fc2621]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 946323 121504 autsM_0 autsA_0 autsB_0 specs_0 [] 9 9 511 63 810 49 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 121504 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 259744) = true := by decide
private def ptags_1 : List Nat := [0x5e471000564710005e27101c01728b, 0x568710005e6710005a671000526710, 0x5e481000564810005e2810005aa710, 0x568810005e6810005a681000526810, 0x5e491000564910005e2910005aa810, 0x568910005e6910005a691000526910, 0x5a2618005ab410005a9310005aa910, 0x526618005e461800564618005e2618, 0x5aa61800568618005e6618005a6618, 0x5e481800564818005e2818005a2818, 0x5a2918005aa818005e6818005a6818, 0x526918005e491800564918005e2918, 0x5aa91800568918005e6918005a6918, 0x5e2520005a2520005ab418005a9318, 0x5e6520005a6520005e452000564520, 0x5e2720005a2720005aa52000568520, 0x5a872000568720005e472000564720, 0x5e492000564920005e2920005a2920, 0x5a9320005aa920005e6920005a6920, 0x564628005e2628005a2628005ab420, 0x5e6628005a662800526628005e4628, 0x5a2828005aa628005a862800568628, 0x526828005e482800564828005e2828, 0x5aa82800568828005e6828005a6828, 0x5e2730005a2730005ab428005a9328, 0x5a673000526730005e473000564730, 0x5a9330005aa73000568730005e6730, 0x5a9340005ab438005a9338005ab430, 0x8906201005ab448005a9348005ab440, 0xb1062010a9062010990620109106201, 0xa94620109146201089462010b906201, 0x9c46201094462010b9462010b146201, 0xbd062010b4862010ac462010a446201, 0xb1882010a9882010bd862010bd46201, 0xbd482010bd082010b4882010b988201, 0xa44a20109c4a2010944a2010bd88201, 0xbd4a2010bd0a2010b48a2010ac4a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd4c2010bd0c2010b48c2010ac4c201, 0xace22010a4a220109ca22010bd8c201, 0xbd083010acc83010b48830109c88301, 0x99ca301091ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd8a3010bd4a3010bd0a3010b48a301, 0xac4e3010a44e30109c4e3010944e301, 0xbd0e3010acce3010b48e30109c8e301, 0xa4a230109ca23010bd8e3010bd4e301, 0xa20c40109a0c4010920c4010ace2301, 0xb48c4010ba0c4010b20c4010aa0c401, 0x9c904010bd8c4010bd4c4010bd0c401, 0xbd504010bd104010acd04010b490401, 0xa24e5010924e50108a4e5010bd90401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xa45250109c525010bd8e5010b48e501, 0xb4925010a49250109c925010ac52501, 0x9ca25010bd925010bd525010bd12501, 0x925060108a506010ace25010a4a2501, 0xb2506010aa506010a25060109a50601, 0xac506010a45060109c506010ba50601, 0xbd906010bd506010bd106010b490601, 0xac526010a45260109c5260109452601, 0xbd526010bd126010b49260109c92601, 0xace26010a4a260109ca26010bd92601, 0xa25070109a507010925070108a50701, 0x9c907010ba507010b2507010aa50701, 0xbd107010acd07010b4907010a490701, 0xa49270109c927010bd907010bd50701, 0xbd527010bd127010acd27010b492701, 0xace27010a4a270109ca27010bd92701, 0xb49280109c928010ac528010a452801, 0x9ca28010bd928010bd528010acd2801, 0xa4a290109ca29010ace28010a4a2801, 0x240000000c000000040ace2901, 0x54000000440000003c00000034, 0x740000006c000000640000005c, 0x9c000000940000008c00000084, 0xe4000000cc000000c4000000b4, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x204000001f4000001dc000001d4, 0x36c000003540000033c00000334, 0x3cc000003b40000039c00000384, 0x4640000044c000003f4000003e4, 0x4c4000004ac000004940000047c, 0x55400000504000004f4000004dc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x89c0000089400000774000005fc, 0x8c4000008bc000008ac000008a4, 0x904000008f4000008ec000008dc, 0x9a400000994000009140000090c, 0x9e4000009cc000009b4000009ac, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xaf400000aec00000adc00000acc, 0xbcc00000bc400000bb400000b04, 0xc1c00000c0400000bec00000bd4, 0xce400000cdc00000cd400000c2c, 0xd1400000d0c00000cfc00000cec, 0xd7c00000d6400000d4400000d2c, 0xde400000ddc00000dd400000d84, 0xe1c00000e0c00000df400000dec, 0xeec00000e4c00000e3c00000e24, 0xf0c00000f0400000efc00000ef4, 0xf3400000f2c00000f1c00000f14, 0xf5400000f4c00000f4400000f3c, 0xf7c00000f7400000f6400000f5c, 0xf9c00000f9400000f8c00000f84, 0xfc400000fbc00000fac00000fa4, 0xfec00000fe400000fd400000fcc]
private def c_1_0 : List Nat := [0xddce001c64d95c5a9776299e72dca730267340030ce9119cc001365ddca075cb0012248d24495264a1c77212a299c9728000942c070e8724000dc3f114d272000100382b1c700149715c6001221d1c5, 0x1374e1d7001d5075d60012248d24495ca6098461987751c92c04e0dc58309d50004f0e05930dd4001c648d2474c00735d1261d20006d1b0fc7440006c1a281d0001cd719ce1e15d0fd5e73c001f478, 0x57ddd0013e4f1dc001d2769db00063765da001c67353b57983575d74e939764005e1825e58365d83001c674d2549928759cc651d84a997001774edc57315e575974e9964e5d7651d864994001d5099d8, 0x6e1ad78400679c56b5ae6d9b4781ad0019e6c5616c1605755f780006bdb16c4006d1af6cdb4001b26d1b4001ad684746b4004895c5a9776299e6e1a86d9de6cdae6c1df001aa6adde001c6678ce57560, 0x100c37a4000a02f3a5e8001bf701e7001bd795e60011f795e5001206789e27c1579400719617759e789e375ddc4e53a790004d9bc6e54078c004d9a9681ac6e5ad6e400679bc785e2001df681a96a9de, 0x709ef7c1f1209f20000302d017c4002049808df0000130b8471ddef0013607ded030140788202c13469ee001361e8741f8790e1ed0009902c1339dec001bf7a9eb001e87a438224c3031ea0007e2b00c, 0x7d8004d8741e9374e1394e93b2c4bb2f035739d0260203f0657c0b47d4001003834c467d000765e450142799be5114579df27cc004d87a1d1bf7adf213c642b0d30bdf2001367b1ee3e8fb1b088311d0, 0x7dc207e0bd200b2019f02ac3730858044ec7d8004d882265f07e800719d0739f87dc212cc802c8057e400719ce221f70dc452ccd21b86f451f8000350d8bd7dc005a8fc3e9f5078822d06544c081a898, 0x7f00002c13025017f0004d9d01d1fc209fd22dec7c08c001361e87413c6434c460508b24c8c2503d22c007300c2709b08dfd001fb7c5fc0001306c9f7ec004edf67e4007192574d6a7d9f9261fa2046c, 0x7187a75d394e9f9721f4740817dca6231fc7f82f0a1e840c64260fa7fdfc0016a1b088309d027dfa204117dc20298bd2ec1f7c0e7064133d9ff0002807dcc7f8007187a739d0204b12d9fc7e88222dfd, 0x80800719cc2240c804007187a75d394e9f97d1c8740817ddfc806022ac4e80cc27f0001620080c0018cc231c8b04c090450180800740817dc7a7e89804dd130a0004458404ab026010011c4747080000, 0x13cd3818322d90b3946e1c02a42204001361d0d30ca053942a038a000c1142606000460c8cd3942a81400718bb0887a2f1f7739d07e8fa25c0b0391e39458058322b4df14604001c67320116c46100d3, 0x75d394e9dc7cdf47f0a631c6413cf607e072eccf08a0681c00735c67d0a67409f7f01f81cbb3f82281a07001c6735d027df47f20229a0407e07001c61e9d74e53a7e5f4804bb720bc7dca6089ce81064, 0x30de7001c674d2565da06a5e2685aa799be751e7821c17a4263a4c3050481292104ca0270942849b741ce2741c704001b45527493068a100032128a1128001901d2b208001c6735d90fdcf741db3a09f, 0x19e6bcd904c992445082c003d0d9140d900062184e282800735c67643f73dd027e0765dc16a5e26a9e66f9d4822097ae070012248d24495d4738a2741e727e09001c279c420108979c002b0d309848, 0x81d5d1e89057e0a581665b5675c82d118a65c800764f937d70074c42983a5c800820515c000589655916d001c66a5e2585de6a9e66b963598006796b6bd6d5757057d715817258d755917659a0b59d63, 0x148bf83c007356b1e96c74d274a52b4b60a8342d098f937d03144fa148221a4a883800718ab2c03f298400ea0c4be0d002072e83f298a20ea0c000e15d607000e02b4615d400735c673dd076c9f7643f, 0x300d100cd50fc6b0248821c001545f3ecc007c1e0f4a5300002445517cfb300870f4870007721c1e21c0048a10052110002d11879840007196a1e96b5b0265755e380e1828ab1f4b00fdd0178a62603c, 0x738f3058091b4e83485884c0004d1f480300ccbd84800719cd73dd05c8985addb27d5d1e89057dd35b20a58127599294ad2d838e081e0f370524bdef732113f08783800718e1380615755e40d1a10087, 0x735cf741db5ca0e5795d849f65c800719cd73dd05c89876ce80fe0e4961274df47e8c7024117fc970180e41e0e0012574ce3679d027c987e881849213d1f02f42025e13059013a01184800679c50d430, 0xa20e4790933070420cb10c70001cd09c0b20a0e001cf7484e76c0073490829cf001c6735cf741db5ca0e3083f766145c800719cd5795d849f6850007360e28006038163fe0e00009044194060e001c6, 0x148d7000912645042000735c65c8ab7409f73c3776cc21620362c70262148498c7d1fc298c7811ff7f8fa1c000719cd5c8ab741cf0dddb30a031609f7652a4a12674dd74e53a771f37d1fc298c781064, 0x1c1ce5c8ab828e15755e1e9cc80a0e800ba09a14000041008983800719cd1c1ce5755e57d605c8ab828e173c7a585662590876df3001c6364183ccd8744d7828881f43f3483412c31124a376c003c8d7, 0x5755e1e9724361485e183da168201d1920c85000735c61c1ce5c8ab828e11e851198d32b02d86000735c65c90d1c1ce2ae0a3855d5787a854f68581d190ba85c00744fb858001441f198ac85400735c6, 0x1e878860644c8b6198043e879088692a03b174541d8ff374154c80071870739722ae0a3852f7bd304c5321461937932000500e460306190012248d241916b495275b1294b52b86000735c61c078115ce, 0x1b0c62fc3e0ece20f8002789f05614001c6734701e045739722ae0a3855d5787a852114453273202224f986e1c23d320003b174532fe1c0021a83a1b0000703d0486800719cd1c1ce5755e5c8ab73e0a, 0x718707395d5787a5c81d190ba87c00719cd4c89e1c1ce5755e1e9cc2261c8760009a1e001c65755e2783e87400571cc0309f7403e20c28870007300f5709f740781f43f114ba100073fe1405cf73e46d, 0x1c519340007189f7418374d252390876d6b5b09e0942c461023a03f7448a88026884fc084682a2223041039a143fc0f1787e8880011c3939cd1040081050588800140241acaa8840046ccd11a20001cd, 0x4ad2d4be192be17415194c8000782739d190002e11ca54140073496340e2001c627dd060dd34948e421db5ad6c49d294ad2d27a2220c7d1e12f4c20a0fc454c5024cd344d6193885d410053410585018, 0x1cd60df3001cd65d72000700b132001c65c8701e1f31153240870001cd718707395d578785c8454c846101114c800719cd1c078115ce5c8ab828e11e9d35755e4c88387a1f5ad27258e25b12907c51, 0x14ca873c001c0218a0001c22189c001c225898000b01c3a2250007073623890000b1220958b631700709d3e42d118c38000c16c9e2b01703c073fe23001cd74222001cd5821f001c657e1e001cd57617, 0x16cfc1f8211a00f2a0ff14c1737ce2001c60fe2a001325c8df348518a8f98add2746278b227000df144f73e0188b000735088ac001c2298a8000b01c3e629001325c9f373e2289226408e889cfc8a068, 0x4c9f373cd289e2a38a2c8922d802226322e5c202388007349f8b8007358b8b4001c0258b0004c8e28b0e2001c68822c00070735c665c2c895023a0e2842110311838800734705ad6c09a162788e38a21, 0x50898cc007362f8c800736308c40075522880c98be30001228b48e8400c8bc00238e03840c184791f83c178bf148543dc9b7407d2742c084d21d868054ff8b4007356b89c007196d890007348e73c00, 0x25e38001d173df38de387bcf88dc001c2358e000736368dc007195d5795f58166844e03860729c610b2343e4d2265d185a358d8007186b090b92a840140c5294e10f635001c600e3304e340020e44046, 0x70726310007007227002278596c3a22c748005c9f385e1e87d32389cf380e159e0a890dc34a278462a5b0df8b0e846dd20985e88a318ca37150fc8e0bf8e46b0f0b923404868e20007009239001cd, 0x1cd2061e001c64e617000707ddd2001cd75d72001cd1e93200132389d289d728b89a888e200132389d289a31802273d9727ce1180a081905b40d72000e25c9f385e1e87dcf380e159e243e8fb14972, 0x234bc01e3a35a3b1663c0018a0a11c0a80f2023b00007014b88e8007349e8dc00719cc8c8001c1cb8c4007184f72dd675df74e4814e9d04ec647208818c4e359cb001c67d226001c672224001c64ea1f, 0x139da34a318ca262363703e3c3fe3e05e3f9046d3e23c0007090241000342f41c2204912ca3900001c0318fc007363d8f8002780f3fe1405cf78f400389328c63274a1e8897285e1f7e624221da13a26, 0x398d21c46b41c570012574cfc090bd5a89703cea3945905c312bcdf15c57001c65a897731c87d08931c0f744e526017054f790c004d9f7205ed08454200a88ea42000e24c9d287a225ca1787df989088, 0x301445e47001c6720669141f2ecbc089f7911ce13e0691800719f4720a62b1cb90a4491400719f4721d190c5791000718fa3f16a25d2574c98741ce2208d7dc242f0bd07e3a15ccd0a4ea3945805431, 0x928007187a75d394e9f93fa0e925f4225cc8ee4891c8003c1745e49001c67307a75d394e9f97d1c82ecbc7ddce299d091c2a921fd924006289f2051c4780b209fd7f40034d0316648001cc0a8460c889, 0x7bc0492d1028003930000500f34d1c1664b001cd91a49001c63f8e41e9d74e53a7e5f4722467308983a49298ac7dc59206004711803e4a20063086449180062a004711d4180f2809e00c10838b940434, 0x86a4d001cd2663c000e24c97285e1f7e62474a1e88a26234882f04e8c5da8c8d28f2019264d0524f80250922518c40071a1b9440073480940001c24e93c000a4210c4e5938007364c93400050cd32506, 0x13e4225cfc9481e20a53001361d07a741ce7dc1f199ed2e005020b909d0941c0f948001c24f9440072c1f19a44908ac93c00389d287a224c97285e1f7e6242223191228942262340c9264d9240092c04, 0x7dcbc07c2b39c1394cfe950007dcbc7b5361ea5333c512b06495058954993f00b0846939cbd2010b0d01737e530001e140af95400950240acec950004d8822f40b0a51e950004d9f7204bc7b47a010ac, 0x234bc8c8cd07e519263a958ec330e71604795d0b37c178c8001c03495c001c242958001c02b924008c4e274a1e889325ca1787df989088912282f6398f216898bc926323365195a3c000709525600024, 0x221ce3fa4f7300f471178e45905417374f7159d1248df92640158003e0de14249001c60864472c63139d4730d23580f0c4073fe39000e24c97285e1f7e62474a1e88a3c228888c6448a0bd8e65085a26, 0x85e1f7e6242223191228942262363203cbd858bc07e458ea56868a83fd1914c1795cdf914008ca3c389d287a224c97285e1f7e6242223191228942168988d2f0078e8288ec569202f96000719f47208d, 0x2b23c001c671e32001c60de31000e2764fd89940764004f53f8980038a2489000735a989000389325c9d285e1e2f21f889f9892262208d8c6167463c8ca588fa45388009464591400389d287a224c972, 0x87a225ca1787cbc07e328f0a48f9ac501dc8a0888aa31134d229657078f48e000389d287a51746283ccf28e0158a0001c245944007dcbc679d1260f32f480090153d11f0ba45001c66ba3e001af13c64, 0x34a382f0e33e8fb3c44c0882f2f6488fa571a4f4404a81a8522a632000e274a1e888888aa31348bc7b6322904d130a58fa57330ca4840f8fe50130001c0ed8f8000ac273a0ed0d01e3d0ed00224389d2, 0x8c8d68e0c30a0d227657484f41ca3f079209423e9364d001cd25a3e001c610238000598c8c38c800718388c8008ca28139da1904f359da001d287a222222a8c6321904f35a32000e274a1e888888aa31, 0x8a800719968a00073592878003897285e1f765da74a1e888e38a04c2209d8aa3134a3235a3830e4d2f6508fc2a4851f3fc1301e37130007348294000389d22f17285e1f76628131da87a22222318a8e3, 0x6622a66a326724d942516744c001c67aa51001c66789f27961775d71fd394e9dc501150351e4701009c829400073638934002063848516056142819d02e38000bc204180b8828e0007359b8c80071999, 0x1b06d2fcf8004c6104db000ff41c27294aa0e43d36c010040071a0e85c00735c1768007183f18cc2764001c1d21c0006a81c094e874800719d45c8003897274a172f21f765da131dc7914079a1e65628, 0x860e395060a58f001d00309e229c236d8e00194721f431c63138ab348897318a62d916418f6398d7dcbc205d08ee4a0309e229c236d8d001361d07a741ce7ddc8221cc0a1c77b4a403e3a3fc17054f7, 0x3c3e86cba0fc6329878118063e4ff0598d001cc651c87d08931c63138d22ad8d0282c7ddd42f081359d06398f03c07868ff838170c59024a492f434028002789f069c42689623892139900008027831, 0x239d08702c072233a05d0015c1e9cc650267245d0309e0f83e0015c1e9c9730266518d2809e23d8f2e8ab1020e299c24183b174c8174006503f18ca61e0c211811024f94041963c005707a725cc09994, 0x54dd828b037c2c878007112248d24171707096b49d2f5b1294b52b6440071051198ac34c2d170000295c1e9cc6503e1749e23c0c8011c4745c241d0894780fc454083e0015c1e9cc6500f4700c27d90, 0x59c3e001947300a5707a0fa1022629100d387d1d098ba2198f740852709b2102302800572004711d178e023c3a034c92403f828ab474005707a8785b81e1f0002848a2d16d911f8ac7a49e27c0f01cff, 0x478c4160632ad1d000cf07c284d8741e9c83e8f5190d3818462f4803342703816478dc16085001361d07a7207f2ecbc0d422738a270a06190663e884001c60295c5747a5795f07608191608316d6448e, 0x5ddca0743e001c60f9ce0284f7409f759d74e53a4ec6434cac2101f0bdc43908524c0033c1f0a13674085088bd200274746401069260932a052214004d9d0205f71d07a720d34244600ccd331fa03841, 0x711d088ce84081c0fd6b5b220098931445b460c97083a2251d394f81406534493000142781703ce53fc683940011ca5318240d0e847400488261f8ac2b8400d8af294391d4c903093001c60283e24d36, 0xf9cb5715d1e95e0742c0715f5816d6520a3483f221d027d677280a001227555d5782c3483f7105c5c0515acac1f8df5b040844253f8cd031ca001c60283e72d5c5755e1e8e124d91650000b12238490, 0x5787a0fa0a384936443e001c60296a1e96b5b02c0955d579020fe20098e80f88e380dc8c211708df150fc3e86b090662e43e001c60296a1e96b5b02c0955d579020fe2009991171ca1d5c20f8007180a, 0x8760e7092f2d9d6001c60296a5ac7a5b15d57923491274a52b4b43e75a07380e14be0a7087d74098148fc3e8650781f198b90f8007183e0296a5755e1e991171c2651d6000a22d83f650007180a5a95d, 0xb025408e8744983ee35264fc1a21d118f73e0180f800719020fdcc224c6875c21063d0311847633874004bc753240c874007196a1e96b5b1cc0995d57923491274a52b4b60f8360a241d01e0860fcba, 0x4602c0d0804410e05cb70006b090b76380071880741ce7dd17014b345c00719f4225c8741ce731f72ec8063a3a03c078ec5934c2f05d1745c007180a5a96b5747a579235b12449d294ad2d0f9cc099d6, 0x2dc89438b7001c6085cc2a0533482c2f4800903403cf83fc1743800719f4225c85a898741ce085cc1a23d0318e264b7801d81648003e1b3fcd305cb7001c67300c324b7708b7001c6839cc030032de34, 0x110007192574d6a1106c2ddc87d0c7110007186c7e1d0205f7080802c8062ac3730858039fd2dc007192574d6a261d0739f72dc880dc45720d23e4b31104631444001c65a898741ce495d3085172c9f4, 0x190701800719f67d1c81112574d6a7fc983edd0738887dc212f0bd07c24908992b0667088a950c9334b7438002b07e0309e27c0774112229c82dc00495d35a8443f0fa90df5078822d06544c081a898, 0x80000977008004d844684440018a4d9b5689a668da5110000f99e6803e001ba67c3e0000a679a9028006e9a8028007180a5a83e495d3111f6721f44389715dd1220c27400e7e8813a8117dc582ac09, 0x684fd6dc120003e6e9365255c5a977629531112355124555265592855d2b5612d5655a0092f1d55b0080070802008004d9496780215c1284002001a7048120018a570d340c5915c005dd6a1080219089, 0x34c1d2244a484132509c140ee0019e10089144646bcd904c94264503b8008219e838ac34c26050c31292104ca02509c194a1424ee1c50a3c0631c4006dda6689a568c57000446a9ab110006b1b711000, 0x58db248d24499284ad2d4bdd48207129d0e3b80c050e91c4001d552691b56a90e545a75415c5a94a53d4b5394c5350e000fe1d4a767a0b6c9d43b81434c40190c3868a004cde3e050438001d60b3b8ac, 0x1904f2b0d30bc4a0019e1e9374e1b76bd395113a5093c4f857001b5679aa48da215d2468d636c926751288212b79d2d4bc71710a7838ac34c26050c31292104ca02509c2849b068952744e128006a9b5, 0x2b0400b9052bca5228620fc4b348620019e6c88e1e8e3365230b92449d294ad2d4bdc211ca51083a2b0470019e07e3c6c88e1e8e3145232b12419927709294bd2b4b457001b56784a1e8576bd456fdea, 0x11c0009442098c33a4481080015c420e8ac10800224c34752105e49165b2364570019e2789f069bf15de811daf1883830c5b2484e0dcc711c000687e2b007100c303cff054173dcdd188f83785518800, 0x3e049ba5255c5a9776b9b36c0120019e049c56b9e06d0120003e0099e799a9049b5111ae11db1585b05815d57c47001b56784a2789f0699011c751ec7f20dc26a82510851198ac34c261210a3343f, 0xbd2ec2e6fcf409c1e404fa3ec6a08ca92e0521a4a811c00111bf07c280bcfa088bd09c2e468440019e7147f2ecbc088353c8fc25c303cc231b48204dce058e81601134901024440000a11c4404812, 0x1c509c1e405c4258fa3ec6a080a92e052100693507901071001c571dd0204980d420298970dc3f058d212800129fb280992081a2049808c1a001c5738352f0480b8132084a0002e295052908a13448, 0x208a12e4d14040b1689f6401b19892708372281b0019e20940715374e1394e9dc2849784c8106c08054b83cc401b4a529088134a10019e250200c0f328400209c52041b021ce2e02110088294a413494, 0x111f7739d02609f7acbb080f23f0971286d058323e41a001c52f0816fdea7a09e189c7164c3110005019e715374e1394e9dc1104771c1a4844a738352f1bf06c1a00140679c54dd384e53a771213d071, 0x6e1d46da086cdb06b9de6a5c8725ce7409f6f5eb8240a0000a049ba009365255c5a977779b36c1ae008000480a0f99e799c56b5de4dd386b1401e9390693a4ed3d4fc1200140679374e1c54e53a7701a, 0x7089027dbd0f96b5b17571012144662b0d30b412000787409f709225755f581625916559dc45c20e048202b0d30b43e0003a224c30311c03c5e23c20001e70e8c3298260480077d2248d24495264a12a, 0x1e60a0b0df1100c16c7b110008282c37c793a01c34918325c20f85c1ece0010543f06b090b911000474f81b46b090c5344a50f43e001220483f114b62ae071720a241d020e0e2e9110b41200078289d0, 0x3a01c11c4637c4a3243a3805e0f0bf148211a054260f71d8ff054470005b1ece00305e0f0bf148211a05426cf71d8ff0544a0002c3a01c5ad6c09a0a34879110e56f5183709e16c1703cac3fc0711c00, 0x1225755f580120b093828d20fc478802562d8c5881c59088595d027d677117030ce911812001220482c24e0a3483f5755f580470958b8018c5881c59088595d027c0c59e1016cdf11c000b20a34922, 0x7397e7417f27d806f611604d30107e0981d7300a00002029df488126fc470a21e8400c2788e05c0f16cff2b007028000492248d2473191238e0385bd845031916b49d6c4a52b4b52f708663e8fb14847, 0x448071a497048004d8741e9374e1394e93b07cfa088692c812001361d07a4dd384e53a4ec9e27d90741ce7dcb3015144480819499014000092248d2477de10297860979611255e9865ed875f1d47257d, 0x88353f1ce195d02d1f01c4004d8741e9374e1394e93b4f53f50543514471182f05079128004d8741e9374e1394e93b4f53f50543515bf048281640c1f847001361d07a4dd384e53a4edcc40c127b404, 0x44064198fa22c004d87a1d0a0209fa22dcc83a4b2709b08c23001361d07a4dd384e53a4ed6b015bd1296e5bd715cd745d8717d5bf04828031ed1c4004d8741e9374e1394e93b118142247907cb12ecbc, 0x4e823799b95001a4ed3d4fc020000a4d87a1d071720232789f6407f741bf229c236c1f19a522b08213c1e26423001361d07a721bd7c8bb2f035738a2741c2230237ec03404118cc8b71ca608c0008a05, 0x205f729837114dc2c1c41440a001ed031361d07a4dd384e53a4edd0739f72900a200972802102c883304d028004d8741e9d0739f72cded05e3a3fd14448b20a46f0110a028000080a4d8741e9374e139, 0x153d5ad3f78c235b96f5c5735d1767d5bf7f9ed030120500a028004d8741e9374e1394e93b4f53f0144a5044750d45519bf51c0a0a1cc07dc43e8fb5206c310f611423001361d0460147a7b40c7300a, 0x1d07a0080a721c7299f72f0816fdd00489e6408a708db19a522b08213c1e26412001361d07a0080a721c7299f7205d0220bc6fded031f2730cd94dc433c042b04f908fa048004d8741e9374e1394e93b, 0x39c34880dc138583b011000124d8741e802029c813c162ecbc0d422738fa25cfc74051261fa2b46d30811038584780e001361e84f048740080a7201f710963e8fb7c8221506c200da3d8880581600136, 0x4d87a1d1c80480e730111fcbb2f0350a8a270a0e91cd30e0592251c0300e001bf0a011000124d8741e802029c8038846fc2807dc4641f233c8573888044822f40302c22424fa1900e001361e87409c24, 0x4e80a039bc6e5e3069dc7951f480f1049bf059ed71c0c30c2306c3020415060a002800049362f48009c1505d1a2043308c006fc11058160001607c16000e90c8bd09c1e3bc16000bb2f030048000080a, 0x712551441a0000a48802789cc48d2405d030100733d126446449416001228407e1e5030e0405e578048006fd2248d240b4117f8e97101d494fb3e8e03845204400789bb77c0e000024d8741e9374e139, 0x4900433d0c08c646452508c0048978449791b90d0b019738230000a009e204922731bf48d241ca14058a00681806d2513e082b0044351244c6e06c000080a789225749057a0a644dc06c0002df139ccf, 0x731234909e6401740c07199121912523991058000280278812489cc48d2400c9e6401740c071991233c646452500c0006c0a009e204922731bf058a002c1a08cac4240333dc41440300002029e248923, 0x640160012248d247092f058ac16ccf06a2d23a11058004944f0680048923492185e1125e52513c7e03007278160000a48802789cc6fc1200c1684503011c24be18448072800b04d1a00c0002922009e2, 0x495264a0231652a61d826198408c0048923491252b07e0109e27c17741ce0b01c3e423000020280e00c166fde24895d8bd5e16e1e7a47e05c9e06c006fc020280e7892248d240585c8bc1a2b07e01066, 0x64560238e059c1b5896559016001225755e049234916b49d6c4a52b4b52f708042b103152113d4fc1941e2e41b001bf0080a039e248923490030581b49423499c24a12f2dc594a92c4b8030012248d24, 0xc004892349125499280692a61d8261984068004892349125725d47387e7400c27c1a0000a009e20440e48923490164941a821826118661dc92c04e0dc58308160000a009e20441600c0e4895d5795f, 0x2789f01c0f740ff20c170b09337e0a05800029220080e5755e789cc00e2f16cac1f9e92789f01c0f740ff20c170b09337e0a044000080a039e2489bf04403059cc0695d8bd5e16cac1f9e92780703cff, 0x5755e789cc00c2c24cf94441c0fd6b5b025110c90e8e01783c2fc6c08468260f71d8ff0541a00011029220080e5755e789cc00cac1f816839c229e1a3f8be2821104e4905800029220080e5755e00de2, 0x7881a100232241a001225755e7320e708a7868fe2f8a023e1104c5e3e11c140d106ca22d83f08c000b0253e5061ac1b000160440a488020395d5780378a0c0b01a84518800250680005811029220080e, 0x958b8018c8bc6440c1a0000a48802039e27555d5781100e07171c2650160000a48802789cc00c0e5755e044160689f6408e1d5d00e88388c890b093409183a03e39411000160440a488020395d57803, 0xb47b81d670b16d5ad6c0982546c16000030080a039e2489d5574115795f580160b0938281a7085c1ece059cdc844df1516d5acfc3e96c19466094b93a02404400489d55755e0b0d20fc75728dc84630, 0x992a00c0002802788110b403039220581a62d8c07629080030002027c837402000023114a270820838d3080003e463444b6838230000a009e20442d00d22099cc171c26502c0951b068004895d57d60, 0x204102f0882d0aa0fcd20c52147cf2060133cd002799024867168ff0a5068549d3c00f00c000080a48923491e20381100d7860979611256181d61dcc09802000110080a7892248d2400d250752673128, 0x3483112cf2304502a808250650882f7a09d3a50f8680a001c6679f72052140431020d22cc3f02800719f72f19e204883b4822f41000c082cd000fc18349210c403000030ace80d03148403001c6679f7, 0x711903e86a354a940052034a8328412f9ea1a4b843c2f00c0071a122203738d406792574dd74e53a8983f349ce028340c521028007192574e12738880dc037dcbc678812080a0612004c9e640052483f, 0x361d1828881f43f3483412cd70c44928c0a001c66792574c03744f3261d073a45084f225c1500c00718e35019e495d375d394ea26849ce221f70dc812f0030fcd2028bd20034484f4404491c81e480f3, 0x585dd679a9009e26a9be7519024a082564905c11001c6481617759e75cbd2ec804e42e4e9dc501154580d09d1c040006789f6f9e27dc8103800718066780200cce1e9e2799be27d90239d036508060f3, 0x4e8e7770275011c0440071806029617759e74240044880706d75cbd2ec8039d3909d3a771404551c0341a001c60199e74120029617743712476045d72f4bb4e53a77140455160342747011001c60180a, 0x274f03580f01cff03800718064800a585dd679a90080e74010789aa070256f9d4220e827a080dc3f0449d3c0d603c073fc0e001c60199e00920039d0029617741a900e604488071d72f4bb201390900d]
private def c_1_1 : List Nat := [0x585dd00982684fd61589621860080071806029617759e6a4027900e799be8509f485d01cc18739d21fc820b802001c60180a791617759e6a402481be2789f741ce03a506a81c095d4220e8820370fc31, 0x7e5f47208d050889320080cd292004355c4938bd0782e0ace7018007187a75d394e80200d3b771e4501427999251195659986659a66d9c0189f941d08e1ce7dc03001be5159d70006001c60199e6800a, 0x4e53a7e5c87f1ce221f72f0067a9cb7b1d17b8fb018007187a00dfc739f72f1d74e53a7e5f47208d0508801863910211a0bd2018e2a02e39cf81502b34ccd0121a018007187a00dfc739f72f1d74e53a, 0x719c8221f4739f72f1fe121192f421911cb75062028007187a741ce7dcbc00c9e015c82200a744eb034ea4791c084272f405001c6721f423488739f72f1cb139cc2480f8ed1c1885b028007187a00dd7, 0x228881fdcc36e3d03d0b1b06d054172fcc63e10c0044300400718031e9d74e53a7e5f4720062789f6407f015d0738882340a7de392f41e0b8e70accd1640f0381f8e8ac4106601400718f81882f03800, 0x325333406001c6014031e9d74e53a7e5f47209e27d901fdd073888235f7159fe8e80172e4f911d133d0b08642954152f4993990c09c0803507004007187a75d394e9f97d1c827dd02349e739f78e8a4, 0x4e53a7e5f472201018bb2f1f729822810c291063138ab01800718031e9d74e53a7e5f400601015c801888740817dca67f9c43d8cf2144f7e9f106406001c67d1c801a1672c63138ab01800719fe7b4a6, 0x5755e57d60598260322f1f9c414405001c65755e57d60599cc09a2f7a45b00c007187a75d394e8037e5c87d00500406390fe91888308c774203198817dca607cbb2b422146060040071801014031e9d7, 0x5795f58166845d349d294ad2d7b00501903384400112f7bd1a09c0b1dc7c0f45f32c04001c65755e57d605981629c1201004001c6004027055d5795f58166845c4420511401337806001c60040270403, 0x5755e57d60599ca8340a001c65755e57d60598e038461020fc1505234cdf3ec401142c07ca602000718e1380615755e57d605988783c2c094d237ce81505e0906b2fd012a83c30008001c6004027055d, 0x378fc39c692d42202a0a180902b906740350fc780180071804004027055d5795f58166845d349d294ad2d4bdef021c4170510181f34cde39c400e4a502a0a180902b906740360fc780200071801009c1, 0x3441b650b60e83f1acc70180071801009c15755e57d6059a1174d274a52b4b40402006380e181c1629c610b02537ce8152163f066194242e404001c6004027055d5795f58166845c44205c1440604cd3, 0x1c6004027055d5795f5816684404019d349d294ad2d4bdef3e1cc09803711089245007a340e8d12941b29845134f9315d10200071801009c15755e57d60598047302600e118d9c4420138d0f892450, 0x7055d5795f581661713500c08001c6380e133e0a370450b07874098148fc3e855078652a806001c6008017055d579d349d294ad2d57d6059a11011cc098064bdef3e0083860f8282c3e4d2746168d404, 0x14007182c0950d8803f0200071804008017055d579d349d294ad2d57d605992f4c131019c44cd34020fe030050b025436200fc06001c65755e57d60598fe00dfe144ac100a61143f4340c001c600402, 0xb0dc010007180601001009c15755e57d6059805171cc00e0e098ac8302c095180140071802005c171108018045755e74d274a52b4b55f581663f8030140b144082d83f1e1d0024904060a0640a37c2d, 0x100071801009c15755e57d60598045b5c959d6871170730030980563cab2e84083889298fe5a58d0501323e491783b32003001c6280916345027005001c6004027055d5795f5816601006014e181e0a, 0x585fe87086010007180227dd06409e0059264d975748e579707305d842290108321a000a003001c6004027055d5795f5816600d8b6316d59dc45c2028022501002001c65755e764ab40a0a114901e1d0, 0x9892108621d403001c660c0427dd0279977248e5c1cc6342621805001c627dd0278040702572488765a9585e5779dd6b9d40dde0820d6248f01002615c621d404001c627dd0279ce20d5d2395f5c160, 0x27dd060dd34948e421db5ad6c49d294ad2d278831f4787f92f0fc452e886408408721917051434af41519010007180160c0227dd06409e00c04015a9585e5779dd6b9ce751e00702582088764f00dd06, 0x35a0876a1700401001c2004010000170c01001cd00401001c6005d30089e27d907418300d6b4956c2390876cd0010250b1023a03f886203f02616c211a07e2a00f14cff37c1700400718010099000cd0, 0x1388ce00c00004e277402000e28904c74df3789aa495e68b17289c70764c2822313c0d60987e006378b80703c02888ff1ec9a8fe4105e490040071862008008904c74d256a9727ce2c7662730a31, 0xc06008010162b00400014060040200c073880476c030000488807000048b8040000400a3e01800008e25840200004005cf01400008033880401404001cd59805000014c804]
private def chunks_1 : List Nat := c_1_0 ++ c_1_1
private theorem chk_1 : checkSymLeaf 480904 259744 autsM_0 autsA_1 autsB_1 specs_1 [] 10 10 1023 63 629 50 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 259744 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1496496) = true := by decide
private def ptags_2 : List Nat := [0x5267100056471000524710005e2710, 0x5e8710005e6710005a671000566710, 0x524810005e2810005ec710005aa710, 0x5a6810005668100052681000564810, 0x5ec810005aa810005e8810005e6810, 0x56491000524910005e2910005a2910, 0x5e6910005a69100056691000526910, 0x5e9310005ec910005aa910005e8910, 0x5e2618005a2618005ed310005ab310, 0x566618005266180056461800524618, 0x5aa618005e8618005e6618005a6618, 0x524818005e2818005a2818005ec618, 0x5a6818005668180052681800564818, 0x5ec818005aa818005e8818005e6818, 0x56491800524918005e2918005a2918, 0x5e6918005a69180056691800526918, 0x5ed118005ec918005aa918005e8918, 0x5a2520005ed318005ab318005e9318, 0x5265200056452000524520005e2520, 0x5e8520005e6520005a652000566520, 0x56472000524720005e2720005a2720, 0x5e8720005a67200056672000526720, 0x524920005e2920005a2920005aa720, 0x5a6920005669200052692000564920, 0x5ab320005e9320005ed120005e8920, 0x56462800524628005e2628005a2628, 0x5e6628005a66280056662800526628, 0x5a2828005ec628005aa628005e8628, 0x5268280056482800524828005e2828, 0x5aa828005e8828005e6828005a6828, 0x5ab328005e9328005ed128005ec828, 0x524730005e2730005a2730005ed328, 0x5e6730005a67300052673000564730, 0x5ed130005ec730005aa730005e8730, 0x5ed138005ed330005ab330005e9330, 0x5ed140005ed338005ab338005e9338, 0x5ed148005ed340005ab340005e9340, 0x8906201005ed348005ab348005e9348, 0xa9062010a1062010990620109106201, 0x9146201089462010b9062010b106201, 0xb1462010a9462010a14620109946201, 0xa44620109c46201094462010b946201, 0xb5062010bc862010b4862010ac46201, 0xa18820109988201091882010bd46201, 0xb4882010b9882010b1882010a988201, 0x944a2010bd482010b5082010bc88201, 0xb48a2010ac4a2010a44a20109c4a201, 0x944c2010bd4a2010b50a2010bc8a201, 0xb48c2010ac4c2010a44c20109c4c201, 0x9ca22010bd4c2010b50c2010bc8c201, 0xad083010bc883010b4883010ad22201, 0xa1ca301099ca3010bd483010b508301, 0xbc8a3010b48a3010b9ca3010b1ca301, 0x9c4e3010944e3010bd4a3010b50a301, 0xb48e30109c8e3010ac4e3010a44e301, 0xad2230109ca23010bd4e3010b50e301, 0xb20c4010aa0c4010a20c40109a0c401, 0xb50c4010ad0c4010bc8c4010ba0c401, 0xad104010b49040109c904010bd4c401, 0x9a4e5010924e5010bd504010b510401, 0xa44e5010ba4e5010b24e5010a24e501, 0xb50e5010bc8e5010b48e50109c8e501, 0xa45250109c52501094525010bd4e501, 0xb5125010bc925010b4925010ac52501, 0x8a506010ad2250109ca25010bd52501, 0xaa506010a25060109a5060109250601, 0xa45060109c506010ba506010b250601, 0xad106010bc906010b49060109c90601, 0xa45260109c52601094526010b510601, 0xb5126010bc926010b4926010ac52601, 0x8a507010ad2260109ca26010bd52601, 0xaa507010a25070109a5070109250701, 0x9c50701094507010ba507010b250701, 0xb49070109c907010ac507010a450701, 0xbd507010b5107010ad107010bc90701, 0xb5127010ad127010bc9270109c92701, 0x94528010ad2270109ca27010bd52701, 0x9c928010ac528010a45280109c52801, 0xb5128010ad128010bc928010b492801, 0x9ca29010ad2280109ca28010bd52801, 0x240000000c000000040ad22901, 0x64000000540000003c00000034, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x334000001d4000001cc000001c4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x7ac000007940000078400000774, 0x7f4000007e4000007cc000007bc, 0x894000008340000082c0000080c, 0x8bc000008ac000008a40000089c, 0x8f4000008ec000008dc000008c4, 0x994000009140000090c00000904, 0xaec00000adc00000ac400000ab4, 0xcd400000bcc00000bc400000bb4, 0xd0c00000cfc00000cf400000cec, 0xd6400000d4400000d2c00000d14, 0xda400000d9400000d8400000d7c, 0xdec00000de400000dd400000db4, 0xe3c00000e2400000e0c00000df4, 0xe7c00000e7400000e6400000e5c, 0xf1c00000f0c00000efc00000ef4, 0xf8400000f6400000f4c00000f34, 0xfc400000fb400000fa400000f9c, 0xfec00000fdc]
private def c_2_0 : List Nat := [0x852cc5e6255ad0763c2597199b30005ed17f5d308cfb20065a819e893e990195d308cefa005093098006030bb000acf62000082e440100572bb80d7ec00049293cf5e00a1571315c, 0x2212d563b1e3336800cb2628744a2ae180c8d9c6d84680c881fb035dc4df621451ed64a5311116aaa25174763c666cc0196643013143a251571a1d119e06ba34064411561c4c4289, 0x45075fb035d9ec42a5591108262552d4784a2eb319800cb2628744a2e874574bb5e6f57bbf65f315eb0586c965b3ecb66957dc4d90c05c19d13035d1a0f81d8ab0d66213118548b4, 0xa251a8f49a552df6fd65328002317391fa0024144c4d165911f6004c57ac3607d0032da1d165f3098a1d128b74af5dac179b0deac97bb2dfacefad92e180c8d9a5626fbda46d8468, 0x2e184769b103ec926252b34886100185414b100896caa2408d7cc43398400fb5598b5e4420b36960030ac04061003ec9262d79854ae8221f8cad1308013cb3123ec014b4ca640143, 0x22281a4d43f9517cf80fa360319259a19d0e23035b7200195000d46919e1c7206cadd9204692ca8d66d918a800331c5caa0002d9fa99721f8cad14c800e01368c801299002619099, 0xb13e8a940cf2559061d7864fea064c5dfe1a8cc04d054003ce44713080130caa1d128d47a4d28c25c0b9519254000602e9b1da64905131345f6442a32ca80058120a26268bc8462e, 0x64b2da47f043963e1265800482f72b2c0143a251554482898948f2221099cc4003f53aaa006593143a2514a941a0679901a64881f64952af57e2462b1cd0990065b43a2cbe6130cc, 0x94bddb80c39cb1d88e31bc15e6a76001a50e014a5eedc064f0e10025335d84539b6df28e6d80260f18f9f818e48c43ce06769c3800653839198004c50e89456517588fb500899018, 0x689f9c849293485e246517588c94e0f03e2203041d91e6da583e00a1d128afb249894abd7e8913ac510ac57e687600130626634d62c9d794892c86da583ebf761a0050f8f8303e00, 0x7e58ac96a8a596d767b65badf70b8dc8ba67b9b003e00b42e0ba002a5072da1d165f3098a1d128aca4c97588cb24948c4d27e8bd98d13f3903e0909cb03e004c32cc543a2515facc, 0xed96a66105d9600138edbecb0065a83144cd033d12533204a1a7030c4cc40045283964c86152c31e37c503e89a6400a6600f04ae04c802a354a915001964c6872f98d11503efa, 0xcb27cc3564c5369d4fa8150e27a85345e4ec1fc4d086c783b001964f9e94eec7c1b4f7146133c328489bb0019646a159f14611b03313760032c95a044d96e05405d4cc01e09a2adb, 0xc321fa00cb345e4f7a044df2b37e32e83142109d52df0c09580f90038150461029df800cb502268444bc2291b611a82f015310876e07c8032c961fd05bea70caa1843b12c49ee00, 0xaab100156cb2613f4da753ea054d798518ec7c9c09121723f5ee8a8aa5a374065b2c019644a2996b38ab0df81e4eb2c019689b05ee1b4ebdc0196a0c512d4089a24d68a59bc18607, 0x7e8003f964c313149fa6d3a9f502a559d98cc6e3b1f90c8a99eec8a0cd860e0540f0414062a5911167c8015d9582e4f28f70062f14ec00659309fc4d369d88a7d5aa0546236d9753, 0x4fd369d4fa8152acf9700ec61367e80078319bbe4001fcb29930c4c527e9b4ea7d40a9567663343a3d26974da7d46a71b8ec7e4323ae573ddf2fd1db8078319bab8019fd5e8359ad, 0x1d83d24a81031cfe883339212f369120a24368c1401964c07d898a4fd369d4fa8152aca67ecf990ecc6381523b128866c0e48b18fc8832b9614a479124a4436941401964c07d898a, 0x9a67f410e702a44a3010869c5079f9792a1907b19c288454655c00130c6113f0d258e43064b40328080460cb0e00659901f53261898a4fd369d4fa8152acecc63f67d051e09a8337, 0xa753ea054ab502690e18cdc349664bf8407a5eab801964c07d898a4fd369d4fa8152ad34a02b990a6702a460219b2f12a7a7fc3801966407d4c98626293f4da753ea054ab2ba0b40, 0xcb2603e9fa6d39894f7662aa18c2a636ad8eac56b1f90c8abb3d5bc93f43e000fe5930c4c527e9b4ea7d40a956766331b8ec7e4322a6573f60af7570015d966407d4c98626293f4d, 0x4c07d3f4da753ea0aeada66095a2a5615c00cb2603e9fa6d3a9f50ab15132db65d4eaa99006595c3ca08ec2ea8570032ce0548ec3141570032c1fcea634397cc68b339ccd66c3e00, 0xa6d3a9f50d56a589562a44a81418a0f9bea712869c0c3130f801964c07d3f4da753ea0aed56a589562a45283401f38152270d3047c00cb07d3e98d0c1239a3d46934fa5d33100196, 0x6397d10e18c2258800cb0f9901f532613f4da753ea1046055933405732db7410d2a586264c802a755570032c980fa7e9b4ea7d415daad4b12ac541f36d9753aa8f800aecb2603e9f, 0xc86447cc8535066c971e381523010cf9ee0e488958c7e44195cad179124a4436925c01964c07d3f4da753ea0992a55a6d411f3214d409a25c381a54b24620e6209a2cc54425c00e3, 0xa753ea0992a55aa388c4bb31b8ec7e43223e642992e95a04d476e0540f1f2209bbdc1e921331cfe883339212d22414486d1218003f964c27e9b4ea7d413254ab5471189766371d8f, 0xa087c00434be587cc84c07d3f4da753ea099a8ebd662064952ace508cd435195429a7c30110ee2e2571318bc8a70b100043cb2603e9fa6d3a9f504cd44fe6679a5c001fcb2613f4d, 0xd86bc86d76caa14c022a0003f5cd81275ea5c08bf0584c190c015c0fa4536a23bbfce44a9f24272eb2d0f801964c07d3f4da753ea03e64266a254ab10f5e9772acc401164cd434c4, 0x40b865e6029badb60083b104aa2658020f1f33a01dec40057214918bacf60544fd7abe5279cb8eed0510092eab9f0bd32000642824b3d832122b83934206043447a32c70d25c015c, 0x621804a30634627c1548261c85a0a801229b511ddfe673912a313e9c3a920607218001178536d36a2621ddfe72254f9d4909cbacc138620022f0a12c1d60308ecfa70909ca5a328a, 0x66b608c150007e1415092cd2317304767d38484e52d1913205c12f98d0872582d334c0000f8960e91090d860a58ecfa70713ba42ba9f78ce53039011693ac80d980001f8bc299691, 0x8f2342a00ae4287c125998932918bcf921397226188c40007c4c8a70384726366b10015c0faccc519638793a39213813000ae45e14153004818b3316c1909724ebc86f36cb80b004, 0x900c883864091e62002b849281edc50233a64015cd81487d5f2a5787c00ae6c0c452afd7886e06c8c4b13f76a407c00ae45e14911f0496699d8055880c4bb2093af21865e6d9, 0x5702b17852cf603e8eb6ca55faf10db258403887c00ae42a2e15598f9e6cb249d932938140e72684c36c015c1f3ce5ccb249d933026840d006839c407c00d83ce5c996828988cb, 0x6108dfa00ae844ecb97c80360f779b2c927608ae59600ae124920031149b75e76160109b7b8024ad94838dd52ba282954ec0057288ea0057286e300572bedb00570a45200570c462, 0xc308190a101495a14882381f8a46e8520a3333cf9a63182802230c3f41400e37561e8d4782000f6766828988c40057306fe00575f2fd3db4144c47c802ba9f812e4442056288cec6, 0x7ec3ce2c4004fce70f883f6067b87800f510880030b8646521a3047e4400125992361e00682881105003ce5cc47c801f27a38e170d847f3120aa8874130348620003f82870027f85, 0x43764a8c7780308fec2e1a090ea4605fc004802e22ef7602150c23288d48d1053bc012b464cdd8812cba5d80077cad188f993bc008d044c950c2653bc015c653280105621eddf1d, 0x48446432b2d0e4109d68b24426b578f8001fae168b40082b88990c6b021930456344421457c44d6d6000e447216305208000f8e472009fcadba93220de7cd639b5800efc2bf950fc, 0x7ba36648029bbd960071baa8a8c65486565325169eccc650020a9faf3f5b68c90cacb43904391da9d68b24982135abd88008545c7ccb7cc1588ff33b8894efaea7ebcfd6d93118d6, 0x7eb280105656170ccb4daa1fd87af3f588db2624c288c70ab0d3046200040086447c2ecb0002d9420043223e1765001200b623de0a9b54329972b7623e64ca00415200b6226d50ca, 0xd80f990b83431d30219e2d0b8c4000fa14c479b2816617eb30f6a21005d900b006167eca103202f07663f8f4e07e29c66d59f19c62d3650013efd3d9f5ab001cb300185512a0f6fe, 0x4cbcca4dbaf10ca8e01e09a320b0002d67b01f42932495140d3ec44824cf33f9f354e6395c4002e990002d67b024a7d3303511887ce46205e78981c9b9aac40002d6662769253303, 0x5c85cf67d9e35472990026d444a3dc08b8001f02ca90a4cacdcd0565a6cb84a83c7d1a537a9a498af70844a800293ddb643af264014c5432d66c5293651a0299150003e8502d67b0, 0x91b81ae312e0027e206405d88ca3da8572fe703f066d1524f8a21418bb5a64a66002b85128801ab007e0e594003e9e972c4002a0b8fe2e00016e659ec4a8f31f42920614f97040c8, 0x1f02f62547997092996285d3e628540d98799e391306e4c001ab001cb30009f622e4f6d5800e594001032188b90bb28f699006c4a8f3058fa14b3732667e5c1033190db92d7804fe, 0x326bcb96d8856c5a28c85e47928000f6c931124a0b95b0847c002a3ccb80b4da88a00b006c4a8f32e124c40b1f42932c50bc7d94044c1eca0cf76b348c474824d5b3f9f0341600, 0x6f358012b5e32800eb9414d7800642d042b4002f1684a5a001605038bf8f54da7150b89828ad9da144c800b451791440125a8a6022a16089d30009242d049800572a05c005729e54, 0x3d8f966995a27ebcb98136c424a7319d84c6119f9489d3c96a423e001ece2fe3d5369c542e26168005a146a29886260013f5a0367c9308b9194a1228cdac9d14b06a27e5a0001409, 0xa02942f268cac7e8d7832800be1082942f268be07e8d782d0008c47cc99ef01ec1e3e802c14dcc99003247cba249c5fc7a59cfd7c210a3214e0d22cf8ec334cb5994f22d0f800c9, 0x2412000996b47e563d4824de13f9f01c1ac86b0011a58780f60eca7a928cee66b000a6807332800a16781d680064ad130980032948f21cd369c9f2a171309095a359ef01fa600021, 0x61304ce6b5d3bc90ca000440e1a8f264010ad882c7cf364a6530b46b2e890ec780f60f1f1396194f57799582110d49e033b39a6000e459051de0003a35912b4824e7f3e06bb0015c, 0x84b90b4e4003cf630a1085014af60c85a2630f08e3301538b09a45673d800e157845ea0079ec5930a3e40532c80c45dfeca6b2bc984e5d3bccaca001adde5a24425741434b19ac00, 0x4536a34236500215b1058f9e6c94c329ecf74546532c87c3e57ca4260a53498000283d217c80120939fcf81af8003bdc85a28a4126f29223dee00656c5930a7a9317c147b391ec00, 0x3a656d1980b393000672427f243c1459c003116a3ce49e485146e1ea31eaa46c490c82c17b399c004c2c215b1058f9e6c97c391da5a90a30148f6dccabc03244cd48808b862322c, 0x7eccf600572cace0007ec6ca002cf620b85149b75e2490d4a456c2351f2595a416c00d882e14c91f3cd30b3529488adbaf10d4ed84681666980042b620b1f3cd9298653204211, 0x8fcac32830323a0c9d6f4a8580f63b1c003923485bc8e23001c89d824ada20462410007e4181983040027d21869fe1ce69d5908ce6004fe1b0f5e6dbe994ce7b17526139f2ece673, 0x39bb4c64684a761d0f4d31c373c230007b079e09c36af87801e11e3b43800e41ccf18e291eb85e0768480134cf0c9da3cc7002cc935e6da7cc504221198e46002ccc4e47698d3404, 0x31bcc112b46029b73292ccebc8601d1562aa3218c00cf4c118409ad8a9e14c4871d8c65e76945b724af1c4c60072119311f9e0212c398ccc5a2863180131b105c2966625b3cc929f, 0x726c5304610320170a31991e6c4870f60f1f9e09c043f60cc9a27e05801c8206432c111f958f5180a96b6e4b33af21806c358d44b25c551529b4e32001c9b14c11840c853a69c6ea, 0x23081910a0598de6314d1900455973b42e5a9e02c00e495a0d1cc1999f8c80010320c8dbaf1c67f257f00a46d7068c552310008188e428c11da297ab04aa7e95990000847cacc600, 0x23081900b4824c28f89f8c4c7259219016008502d213fd8a608c20643e02808013ce5cc40ba920e371c20938de7a958c800484fd48511b9cd52fe31800f0bb519206e9d188036298, 0x18121a8ba390c4001248cf88ca84f8c090df778a4cb0b2300024919f619fd875d08ce4ef81139acf52300214140584922909f6c70cbe521dce43879b51ee305461c4631006c61498, 0x629900036182955677248317463004281691d8a427c315998cee495d0318a971b0c15631000c5670a4802d22f3529486c38922351edd31802140b48a427db1090506279232b13a36, 0x3b49e5004419f982430027d66620114d8ab866a00d0238d9d8006279a94a42f6ca34b0d86691cb00059c281691d8cf8c66479949b724af23486d92180215b105accc67724a881897, 0x29bc49f380b8ed563600124323d5ca689e4f002cc9262759624e0229b1570803412dce5300125c804642e4044f942bd06580010d666218b92140b48ec4b07724991a0a2af40dd6db, 0xad970875127ab886000fd5c9e000fd648600ae5b0760064a44eeba389e9fd3e5f0c14cdf068ec7b004b0fe40d104824011e8320c52d11d800630a05a4762b3218d8c6a53b9257503, 0x58c21436090c5c89190ca0b4968ca2a1a2540ac25ebc21801e63618b92140b48ec477214b466026e688e47edf1d802da0a4623e483b2193ed46511a907600ae5ac9e00a6d394c54, 0x643c632187fce0e4180042b620b18b906c1204bcd92911d8c0c043052309e538cc05146e86a904a266136846430026430c829801188f996c6140b1b0499231722180719642649e00, 0x488608719453d60c5e1dac0602586860010ad882c62e41b04812f364a45f2537f90c60721dafa0c6b242d13a292180271394b10c010ad882c62e41b04812f364a44871e8301d1a8a, 0xaa6d44a83bb8de6ea29c66028a373d49818a288d48d10502401027e9ca1a18006c6140b1b049923172025e6184fd79b68c90968729d68889f2b9809f01200856c41631720d82409, 0x8d30440226102c56250aae97d453d3cd0af10c37dc6ea0a800643d83060006d33b502a0004a22d2c2ba28950ac36dd472f3174850e0b006030a010080215b105a4462e41b0499209, 0x4860628961318cc220a04de6c89e829087f0f4c9e4033849862000c39192305f05027229e8283cf218801c809241c0f4b27f3cc454da7304a87f2e5446000aeae8300004a211769, 0x298b948d10513c014da714c00dba8d78b8fe2a5369c4f00489e6772180234c215894da676a0ec000164b90128961318441409b22453d05210fe1e9936de403af1c24c360000592e4, 0x3540464005cb04d23f00390b05353950645c9f1c0c0642d0fd64d1050c800f28c231135160990011e83210c0007f0b8e0a468828b0000ab900209188d876433fb6ea24faf170e054, 0xf2599260041d1bab41a04c00226402826926482018dd9f3f05c1300390148c5936ebc58243f1483f00054020927848412264020193a0bbc4655e5cb6ce87b3fa30c0c11fcc23696, 0x9110c24a2098006415720047e130924028f7561182600098c82ae400825e44f1b2a0615e6d9fee8c1ba8885cac0980026011002191300605e744f000ca0a1572004125a59028273d, 0x82430313d19916be60888600079c8826010488190c40a8c02f2e010c982893643172610b801106677bd0a2320041e00892d305de8818001e61300824da7b5c984cd0c0a8006413, 0x60c68440b128ec30315f21c912b4e960e0df858d01600048042a17612258222ba2a2ea0b563905c0b00220fee46dd46bc5c2c150a6170000412f30b8c0da156108910c60a8002ef3, 0x2f139d0030002402130a85c16200432d831f44a2d08e28646dc8909d00cb02eaf2e5b66a4640da2dd261d534601e804011f6429c50e0548f41b2d9500c0600048042a1709b091285, 0x344ad769202ca8260068804fa753e48602bf2d0793a0d00004121905c60de6e80afc340b00168369d05800020944a2e36e4172424452462113cd11533cd86a3ac057e604b06a309a, 0x29042ad61aec4c686983400e375516bcdb00824a48c4f110168515b74160071baa8b5e6da3002524f111a374ba80e34c104c6c16600684de04546b741600af36d180e06b3e048d, 0xba00412e3babaa8b5e6d80d820b64b097421368ed4aac2200c0174bab8dd545af36c071a60804120b913cd202f721bc1a399084d871b36c003306870381e04474a81600430b1bc13, 0x5908586a90a84c000916b9071220191d4edf09c6c2aa910ac8b451793611e13003906e269e90879160a800122d720e2442b42b81b237464f5e4420980184a815834009e529241600, 0xac88c3770d5eaf81b0f095bea710b0d52260d00054358589400c0bf878001fbe86c001fbc068000d4623db13215115831a70364420261a984c150000d3e09238b5bea7720e02648, 0x4ebcc2a1b6e299be0222b7404000080d3e0b09868909d0486c544560c69c0211330c360001a7c347a7980416132427412a710afd86a93e0999f1a4206c000101a7c1613ba02548d1, 0x1532d3b07d80400010480910e401891f6a50598abcb26d9fe447949a40e73e2198d44cc6a83072c879018330e0100004094f94ccc5479970ff5101800020901a7c160d09868907a, 0x7eb9826000100416097da202ed23304c40225d318da150000c02b9621ec31000e84c001f1d02c015c0f82412002d8e82c9e048000203018003e94018000202010003f5c2d8080001, 0x85c3a120447c100001806bcdb4648526909f3257472763e23cc80e05c00020080c1613693ecb0e49088cca0a5205800010105412fb09a81fc1300009ca13102e8f677284087c4a, 0x79144fcef0a800114c4f99490ef0a8000403045313e532a172a27f4639566f232921de1300022989f29950b95128920120001005f60905855ca136905abcdb7d3299cf62e8201000, 0x4f8242ab344390e0b23308420c95fade7c789f8317ab52585800010104c114c4f855ca6669221c8b21129c5445239015ecd83249dd2c2b3c0ea4c6a8540003045313e532a172a215, 0x57b35ab062624d24f096238260001004121559a21c89e0982298165385c544083248eaf04724e58160000802090aacd10e44f02298a7151148e4057b35bb062a9d5e01700008114c, 0x832242a0004026e81300022d209000080203045313e090aacd3c883339164167904c4210032fd6f1e4a90230cf44935c2080000806010b3c8121559a21c89e0982298a7151148e40, 0xb80004010aa7816170b800060904005e40d0bc1a3c8b0b0100c416cac8a21700004100201a5480df0b46a16e1483b8bf08900990ce08c0ac2e0001a2517180b00002090408038c2, 0x315d48b21681800030102012010aa78160d7941a3c8b0b0100cb220b64a2040000c04010bbc9cab30a071491e1c0dc0e8e6f05c00010105dcab30a240401c524fd7d1e1c1dc0ed2, 0x4f08184be449b476d21fa1c0c00018080209043b9caf205834300e2896654d8962341c000100c02170aa7816044a902001670819b0cf289ec30215fadc9a0600291642d0c00006f2, 0x7289c52d5521a414f04a90278d23b84800080484c040660839cab30a24149757e29c4ec2860480c0004008020960a242cc20ea78162a5383800030102012f20324d241072a90680e, 0x61aa44cd36f9a04abf38860000e0a8442e00018080206723c9cab30904439068f20c24000102410067230514e98d8494ea14d38cd24d7540e8a1200008100101819c88a8dbc906b3, 0x102410f203390240e438113cd21008984be36810000304024021803390248b8d3c90e0e058b5482161aa50c269637c664002010000200824100672049171a0705d3c0b16a7d4821, 0x4f9e8900e16a7442c35f9b81a0002004100905a7c900e061c1c88b16c6a0c9d20085bec354898180000820120605cfa16890b0aa370c20b7c18e060098180000824100b068180003, 0x28000209020382a200e3241e060281c18f0721d40a000080c080e0e0540e8778484ea0c0001258d2029f5e005000080209020393c0b4f920180d722c8200b000080208048113c0b, 0x180401088700e060000c0b068f20c0e0002b900a000280e42030004c10090201804790a24d217585a7c90ef4e9ac7029692d00a000280966020001404e5030001605028002e05, 0x6200c00030600480010000c10f0018000e0302a0c060005808060a01000160d4e82c000c03814520d000200ca10600016042402c000804819720b0001c0805358200006048218207, 0x20080da401000180809]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 480904 1496496 autsM_0 autsA_1 autsB_2 specs_2 [] 9 9 511 63 457 52 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1496496 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_1 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[0,3,4,1,2,5,6],[0,4,3,2,1,6,5]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 1430960) = true := by decide
private def ptags_3 : List Nat := [0x5e47100056471000524710005e2710, 0x5e8710005a67100056671000526710, 0x524810005e2810005ec710005aa710, 0x56681000526810005e481000564810, 0x5ec810005aa810005e8810005a6810, 0x5e49100056491000524910005e2910, 0x5e8910005a69100056691000526910, 0x5e9210005ed110005ec910005aa910, 0x524618005e2618005a2618005ab310, 0x56661800526618005e461800564618, 0x5ec618005aa618005e8618005a6618, 0x5e481800564818005e2818005a2818, 0x5e8818005a68180056681800526818, 0x5e2918005a2918005ec818005aa818, 0x526918005e49180056491800524918, 0x5aa918005e8918005a691800566918, 0x5ab318005e9218005ed118005ec918, 0x56452000524520005e2520005a2520, 0x5a65200056652000526520005e4520, 0x5e2720005a2720005aa520005e8520, 0x526720005e47200056472000524720, 0x5a2920005aa720005e8720005a6720, 0x5a692000526920005e4920005e2920, 0x5ab320005e9220005ed120005aa920, 0x56462800524628005e2628005a2628, 0x5a66280056662800526628005e4628, 0x5a2828005ec628005aa628005e8628, 0x5e48280056482800524828005e2828, 0x5e8828005a68280056682800526828, 0x5e9228005ed128005ec828005aa828, 0x524730005e2730005a2730005ab328, 0x56673000526730005e473000564730, 0x5ec730005aa730005e8730005a6730, 0x5ed138005ab330005e9230005ed130, 0x5e9240005ed140005ab338005e9238, 0x5ab348005e9248005ed148005ab340, 0xb1062010a9062010910620108906201, 0xb14620109146201089462010b906201, 0xa44620109c46201094462010b946201, 0xb5062010bcc62010b4862010ac46201, 0x998820109188201089882010bd46201, 0xb9882010b1882010a9882010a188201, 0xbd482010b5082010bcc82010b488201, 0xac4a2010a44a20109c4a2010944a201, 0xbd4a2010b50a2010bcca2010b48a201, 0xac4c2010a44c20109c4c2010944c201, 0xbd4c2010b50c2010bccc2010b48c201, 0xbcc83010b4883010ad2220109ca2201, 0x99ca301091ca3010bd483010b508301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd4a3010b50a3010bcca3010b48a301, 0xac4e3010a44e30109c4e3010944e301, 0xbd4e3010b50e3010bcce3010b48e301, 0x9a0c4010920c4010ad2230109ca2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd4c4010b50c4010bccc4010b48c401, 0xb5104010ad104010bcd04010b490401, 0x9a4e5010924e50108a4e5010bd50401, 0xa44e5010ba4e5010b24e5010a24e501, 0xbd4e5010b50e5010bcce5010b48e501, 0xac525010a45250109c5250109452501, 0xb5125010ad125010bcd25010b492501, 0x8a506010ad2250109ca25010bd52501, 0xaa506010a25060109a5060109250601, 0x9c50601094506010ba506010b250601, 0xb5106010bcd06010ac506010a450601, 0xa45260109c52601094526010bd50601, 0xb5126010bcd26010b4926010ac52601, 0x8a507010ad2260109ca26010bd52601, 0xaa507010a25070109a5070109250701, 0x9c50701094507010ba507010b250701, 0xbcd07010b4907010ac507010a450701, 0xac527010bd507010b5107010ad10701, 0xad127010bcd27010b49270109c92701, 0xad2270109ca27010bd527010b512701, 0xac528010a45280109c5280109452801, 0xad128010bcd28010b49280109c92801, 0xad2280109ca28010bd528010b512801, 0xc000000040ad2290109ca2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xa40000009c0000009400000084, 0x114000000c4000000bc000000b4, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1cc000001b4000001a40000019c, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x6bc0000069c0000068400000674, 0x7940000078400000774000006c4, 0x89c00000894000007bc000007ac, 0x8ec000008dc000008c4000008a4, 0x9a400000994000009140000090c, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xc1400000c0400000bec00000bd4, 0xce400000cdc00000cd400000ccc, 0xdd400000d0c00000cfc00000cf4, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xf1c00000f0c00000efc00000ef4, 0xf8400000f6400000f4c00000f34, 0xfa400000f9c]
private def c_3_0 : List Nat := [0x210fcb50181158522bb767600bda448d5131642a0dcc7d3cdb14c5e3b1b4da7450013b48a440096a698a9cc8d5eb35bae0056aa1ad0056aa2503db735800ad53f56009dd69235a, 0x4016249540109a09b224ec017b4891a2973b7dca388995a2a766db8b72e08266b4226b712816249b14470011b8f5d19ad017cec012c454aef691235ce76dc36dd2391d67b38631c, 0x44bb4e0788f8d92a080a2ce38003bdee28912347100dc36c7512ed8d9c1000077c74e91d0031ef73b963bcd27889bb4fb125aa0006044a9099c9d1420000c7bda25052b76c4d6e65, 0x63b70c4693f5b94513892d50e044a904851c2c29e76db510023a9d098766d3b001006b368e802dcb55bc2a18168e000ee804431cdb8a4891a38ef3a1e244ed1b254280458a4400c7, 0x7cb3120269ca682d720031c58ccb821a267e323b6e2004cc496a871488226ca5999ae000ad3a98e9123371446277a2504ed89996251c43a38b03753b6e776f0020110773c3b522ea, 0x28372ab723029ee37015a1a2660003958435b9001c4c019d540153aad4c00ea63c0a3b3b1cd44f71d005693ad6755c54e58b94496b0a8e05c4f3a6a8e47200751f90ced89ade1864, 0x2cd40015a2353c001f0a6b8c4c8051ecc1858e9b30f89a7980015ac453c015acc666a39aa85369f4e8e801d4c7300b46fa2d0980015ab7ba98f4da753ea11d47105321ed63f2ad53, 0xaf578015aaed74001fb8cfa798710af56c9b102dd3827b88017d3d1061c013e5c2d6789d4d0967a009e4f67800ad4f67a00ad4f278000a18204dca7d41911da9dc4015a2854c015a, 0x582f840ad5e847107bb046a408e0e0165207300016ab832620001f109817aae5b0815eb73318000130a07c42bdb6eb8c15cb4d76d47bb5c6a476c47060120393180015ab5dac015a, 0xe4d6e2000f852e296ae182795d81372a75ec4d41915fcce86c19bd1503342da1676899ca2e7f3cad24d197e6000063419e0056b3d9c0056b399a00568bd89000503f5caed7abe60, 0x50241b23b88003e215f5c4240f9987a32070548266000f8857d710784a35330506e33330007c42beb8e7837ae938281122b88000a07916b8001f10afae3199a81c141993e78001e, 0x102fae20e056b83c189907c019ed74a813ae004663e1d01cab5c000e85e659e0007e66bdb8838080a8f828001f99af440beb8c68080a8fc641a1d9b5c4001f99af440be0f0623332, 0x70924bee4306b943af8d1d0c0007d56eb95d4b3ed5e79d7859e6f81bb1d927a1d2e25483d7801f4fb3cd6d5f5caea5a64e77ebc4043777b24f4255c6bc01502d3c4c0000f98266bd, 0x73bb42e09950e8000201c85e2004ca569e707d62518e426becf35b57b6eb95d4b28474e778bd4043791324f42f5c485063a0005a2e02618bc75341d0003e95c4b6d334fadd72bb53, 0x321bce065848e8001f4ca569f5bae576bd5f4b0eaa199d0d8337a2b1668c19db2e72cd9f3c681e68f1d002b56330000c01f4aa669f5bae576a7898d230e0e47d135f6af3c8e81af1, 0x98ce062dd00190cedd892e90add002652b4f3c3ec935bae57712a19a191ba87350ae24c73d4d000b85e214cadd9a0017aa310994c8bc788003e994ad3eb7891d2f55a2124ac1c2a3, 0x4aa669f5b4b572bb53af57c74dd56d99e3508d22f178cb0d90c01f00582cb62303c4003a0fa55334fadd72bb53c4924f0fb78cd042134fab8f2dd800742eea04b5246441ea2ce0cb, 0x268e8015bae5755b66af57de2960fe2528375388ae77416c66a6c8a83e874a1953502e447aa7cd6680d43c740050c4c068a73b482e2988c490ca1000ad06d45080142b8158e8001f, 0x4a8817caf26320088873bb430173cbe474000f9ac9e9f8cba8ec4c5093000e2aa9cd8ea100568b09f005689e4f0029d28ab111296e6933378d600add72baad0fe26a6c81d0815eab, 0xc06041600ad5f8b200ad60c9800ad0542a00cb6542a0002220f7436e22c1d1f05802997bc56602a0100800020b8d004015a0a85400591c0552a150056d2d5c7d2b6bb66af57de23a, 0x8c4901b1b35b4088c02a9295655004f06e2d9f404446b0030e9a9ca76af5a4ca8a21da6122a9cb200ad1148a005b8904f122600009849e4fa7f4105df32f1dbe85499942ce4aff82, 0x6b37110440932a446839a2e0855000acd4cc508016e9c121ac00951d07c40045f02cb255511dd66550025408e70b860401f7cb28f2555995400950239c2e201d07cf29876a22568a, 0x59a8a789c6eb701c7436cde70104d911a80361bb498e28d954004f3d29dc400311a56edd004fa7e628a505b94336a8800951d07caab14b9dc8aa74a1856b3e9e1ac10a1898910ccf, 0x678907400c4a9d29533a4fa78ab2b17e58a901966569b03158003a0f95712a74a53d91534c804e93e9e2c6e020021ad86d40054445ada6eae9c74000e83e950095590774c2c440be, 0x35a84016e4b61c7420042f56a9a2aa2049132b1dede59000e8c8256615800631231448009633c0c2495c4cfa550007c7455c4d3d4e9464266a6013a61e7d3c6a2862656100212eb5, 0x57adcc659005b8741f4b61cb29c5ba84084c66b55115313b46244431a1966dc3b8399915320602f1126002dcb74e2583e4c35c49a8b33b91594a734130003a3c19994d4005b96a9a, 0x1244cc8567d9e09800b7132793eae5751173ba1ad6b12100115eb768999a82d8c8dc7cf235802dc4c9e4fab95da9a22e7741d07cb220042785b22093710c7e89c7cc86e7d9ac016e, 0x70121254616800741fc49255256000e83e959a624929454d1a902da5386967006994c90916802dc4c4aa66a74faed709800b75cc744c9e5d27d40ae50abb44a29ae8d47a4d2cb208, 0x729209ca9270006e9f4a16400af599dc98001d07edc4c641e05b4f3ba556620c3af56a656e1c0246d9bce0202d000e898c83c5bae696ae3ed5f3cba5768142a25145a205a994c856, 0x3c130405627138003a3c0043ebd271dcd6b3270007478008b43e775118a28989e371c47009244daef9bce00a1069274886b000e8f02db687d2d5cb4beebb6a715aed8598cba8ea76, 0x7b244ac7d4c626a6a73a1f4004e640045a1f2b261de883a4b14eb94515e567e3eb80fa001687df6ec3cb89de910007cac9827320022dc4d4d4e74358005a1f229854e5600004741f, 0x21b312250683380c0600309804b488021ef67cc44ce7d001ac3e564c1f49cc8040057a2d1d474e92c53ae53e6375406208a2bdc833160922d1b382b8009cc8040057a2d0fba43819, 0x5e8b43e564c1acaee23dba9b8129145d161c0cce21e061a8a46ea703002b458cc17a727d2eb0926420bb5934431b802b4eb7b1f48006210df0ccccc615225003002b54c6b275aa9b, 0x112ed72631a800741f4f2806b38374dce231650d4008d3acdd982f1a8009cc816806da1f040192d5cb4d76d4e2a99eed6dcb6048b3227522e708d3acdd982f1aa780c00273201001, 0x17970b800ad1787c5c60109acd5219700151aa548ba00201758458000e83ebb5c98cae001d07d52ab238dc0006273205a01b68e83e96ae5a55f5db538aa67bb5b72d859754651635, 0x3582f5b4dd5d381600030803eb34c139900416d4758e20747d173719a359538388cc00011687c0cbe1a958d698598dcae223a389d4582e018009f5ed35354ed5eb4bb56980426f2e, 0x11004002d1d006da4e6401840045f02cac96ae5a6bb6aaf54cf76bafb72d961071822b640c05ecf117cda0c8d7008005a01b687c660b4b572d35db55adc56c751641600031399001, 0x79c30c62d0056eb95daf57d2c1fb054ea16175c68c076b20895b661100312493838444004aaa0461f00006996ec56440c2e058000223c9c0870060007c5a014aa67134f53a52b696, 0x8e21c6a371d059fa0c9136642473abec6a0074c408e9f6f8e8005201ab06e00a45286a00009f84cd119800035b4b5cee975ae576bd5f1c665e376cdd9aef9abc676f39cbd67f408f, 0x9b1653e136d8dc0001ada588422b9dd05c2d8d40ab95d440ce7940a15128b4b1ab468d49a38d40001ada588422b9dd05c2d8d40ab95d440ce9712a9cf28142a251512d31510d6f13, 0xd6d2c42110d57ab51b885289ec489950220056d5ab0c40dc0001ada584573ba0bab95daf57c842d8d4091033890d5f5663c9a1e2fb581996e3773bf51203060364235000582f10, 0x81192a097c98953a46000044445b74fa7ab55ecf0429a50a514e4313359502b220e8aa35a80ee1b390d0e80113228854e053e4ad883534542170d0d0e8015a1a8d40046283ac6a00, 0x3a846713706118000111114ee3a30b6d4e6cc56497a1110cdd68759c2308c4711e4e04381d00002bd10afa9a9aa710f57add646a403b038161cd32091c00012308c4c9a2300150bc, 0x228854e614a0b0ee793511cd85506c002e1a9cbdaa05600005c24e8acc8a6412815400eb8d1b4a0000b96a224e004181a109b91c003a111dd7cb43cac88c61352e08c0022b6d4e6c, 0x5ba6d38272b000c2685b15400011d0888a214a29c584230aa0ac4715b19ac034190d9a35a8105f9193611c0001228854e614a1085847361541b008485c34309cb56a0298791c0001, 0x474e84400008e844453b9188eb23c955b6a73604ce78bc94e26e0c461580c9b4e15d48ba7f0a878a58812920f703000034d4da729c4313eaf5bac8d48c7e0901c41a2412b8016d8c, 0x751048e00759183a8eab4ea5a1623001d5010484de1182585db4f57e9908c00058050a234b18a9b4ed5eb6a27b75888ba0d064e2ac8e75405c40945c8c740005805382a1faee201d, 0xd6d44ba7b758888caac4d41b7569684c2f301d00016010329d3189212a12d4d3153b57ada89edc4eb751049600058057a06522e90a234b534c54e596af5b512e9edd6221d119c498, 0x7a5408c00098742ee77a80ced232300017a1232587a3d0002c02bda6a6e9dabd6976ad57985602f599c90c7ad61e8000242d131c5c099191800010592d7a06118e92d4d3153965ab, 0x40d76592bae22628eb2a80016010312c74a8c4b6c2646a9d76b91da84086c8b63c78123a00004263da8409d6364591a70781a32c8c00a7d6d5afaae576a613234601203769d8f31a, 0x23800020b210a5363d0002c0c471d215503d1d00016011ea6084294d8f4008742956a03da9b9a3a3d0002c0350c4af47a4606b873c5f274ea643f20b047a0005a1d0b110eba8f409, 0x5fb25b6b22404dca6d1a4e0aa00058184ecb331a564550002d6cbd0321e263d63a048e9b2709d50cb42198d2ee2380016064b26e9e275932ccc4e0002c03739e5d27c2e16c0a3484, 0x208fe205500004163ab9af40cc7274f2e93e175705b5d8d2209c000581930c7048e96c964d9549d4f89ac8506763138000b00a6d2c064c31c123a23ad95055898a1acd06310c9e67, 0x4454dd56f54104727b1c800020b032f474b62393884964d911ac2789954ac355415dd458b7ac872670ebe43a000094235051a16000014413e34db1b15c00016b10da0cd019580001, 0x10a60843922354869c1d33d9c051c800020b1d019304222354869c4454dd4a8200b04ca75aa7e153a0b0e800010581930424b12ce87ba9aa074000082c0c1d10a6084966b10d3456, 0xa829c823f14c31f11231954000b009092c2c15154b04e0002c021d03085304721258967a42ba950411a92c00010590874446b158869a23800020b6ab38869c6781474000082c0c1d, 0x283f02e000580484446a91d2c21c48d6a0a71d8ae730d0d154000b0092c3a0610a608e3921258869a271555035a81047ef59d05c2e00058040c1d10a6084436a91c7296272a31235, 0x22355702b128e4823b870ac0001059082e9d22355702515a5a7a9b1d2f80c57751003a9f53b6c6d3b1c802153a0b074000b008183a214c1092c392392c2ed62aaa058a727ba8829f, 0xd412c015ad395c015ad212c014f312a074000581856c74c01c36118b0e4000b0085c0c424b274889b1d0ac72411aaa0c47b758ac0001751e910e28081c2236900e4000b009082e9d, 0xa70e400010581856c70b93cf4db1c92c3e235e2e8af4f572c0ce1f0005d64b43395c00010581856c73d13db6395ea212d4da76af5a5d1d3ad1da1ab55f475825d674a3bd36a8afa9, 0x54056793fa092d107aa1c045c119012c000b00e423a4b2e5431b02c58b89600ad638b800ad63c96000baf174570f800020b0fd76a35cd6c772fab470547223ca40b242e0a800174d, 0x64dd5a70060001601540540c2b63a60741f0392c73abd6d44ba883d0d6035008d5a400c9ba68604b0002c022b0baf80d2045cdc18309c324de705a030000b008185698638e83e07, 0xa8a209eeb25afd924856298b4648703000011d89a1c4b0002c2b6d030ad8e17542f09696ae5a5615db5220f56b80db2a0eb8103174ae33830000105a585c0615b1eb95d442600e11, 0x58302ebe03054ca785ac39f0162400016010b831700615b1d0887890999215328e8000b0b831700615b1d30b432448ae6703bb82a000082c0c2b6385c2a0c4288d2c391d6ad69ad, 0x8d1611696ba120000b0b831700615b1d7c4844576b93d9f20278b44e85992d5320a2241600004862667c3904168805800010583056175f01890c97a90c4c4b65ad5d6690b4409000, 0x218999f120115e56070e80016011d058182b0baf80c486490c4ccb5ac48b01d8e4292066348edec16000053e8e6dc691630819600001058e82c0cb98ac0c15329e1962a8e27d1cdb, 0x67808000b0b2a3120615b1d30c95f9243e1503a20a72b0e8001617062e00c2b63859115dae4f9013c5a2743ac96a99051120b00016010601856c70b222bb5c9f4f100179eae130be, 0x2215588dc340486cde721280c00058040c2b4c31c2ca8c487486cb609343e0244055d63ba83d6721b01000020b030ad30c70b07486cb54625824d0f81c18175f576575c9ecf8053c, 0x10a792826c4b700c00010b4091a06000020205a5b0e0621a69aa2001adc4f125b1f018fe08484620600068792806000160200a5b0e9c6b0817a9a5a8844c25899f048c5589154e94, 0x102eb95eafd807161305901820025995eeb3c0540001058084638812f419330a03000010108c710217109c49e2c90c6119504dd1a129c030000b00dcc0c429e5d05d3e062f56a37, 0x740f25f3547242541b0002c0401102f80604758607e17070d1faff8b9f03600783ba41233905c00010102c0c429e08c2b3fa0d0c5cdcc4d4e9e94903bae27308af48c205f0580001, 0x2c04010b06d34436b2717a96031dcc54f6e1b460129bce11a3299b11c498589c9d441201e24ef70c874000b010052c06100117c9c0190daa1b3153db86d070d26f38468c98c72, 0x2c0401030592c39d5eb4369a21a701e8844eb1a6121b4880c000580404160da6886d64e2f43aeb1d8703f200b83dff173e28dfa51290bdc60f00004041c1d8c024fd7fc5cf81f, 0xb0702e3b92c991c909d058000b00a69a2420b800020b5e81911530b021b87b5a8cc4c424d02000020404a2f220ca2e2d3846820000b00af57c2107909349c21858000168a80860f, 0x888943600014cc28190000416164d0b87193c90580001180ee2a16000081601042f40d1a900589e11b8b6dc49416109b896c395534d621844000108a3528a7918b10709088000401, 0x8f90d10c3759e098160000810200303d284f088001602070817c14056b81400058040cbd040442ceb9386436171847c6c76638200002058057a4f712514eb5210b12c9ac390c34d6, 0xf0264c090002c04010b02040be0310938170c1062b2606a22461b0483400889193dc4a72720e121b00008020b0b02041028d1ec54b70b800040105820400607454300a089086c9c, 0x1c072180d00222a6dc3d8201000058040408102d46626212681000058056e8215271a6420400016010101810200b03422094454da2dc219eda6b741018000b010817d7109c6a4618, 0x41694539092c6c30bf02c00010043c414a04400020082c1a8511844409a1312d721e06800020b0688d0abe11044000b008081a2016ade7c2a9e2701a000580404b51321934b7, 0x8081606044681adcc480d152303a514ee2212052cb683e1c20030002c05710384d7abe1001c000205c681adcc4846a119750582ebd100257c0309c8c06000580842be0e0165217, 0x162052cb6c381c21180d43e17506f021c9212a01c00020082c24344e020000105809c44f4a1092d870329d02b6018d914887f362081a280440f3594048a8ab03800041c2daac0e00, 0x102c84968c90538b321a69aa0e1f47e1e046ebac080005804847f840f452056aa70861000008162002af41a00058058e9422a7d2da11768812000080816030313d14e24a29c8436, 0x181c083645b1d298bc91152d8cc9854180f1001000010380e320921010100400004160603c881b190190882104b0d4080522810000b009094ee416151bc3d14815aa9c218140001, 0x225130450380002030102c08421ceac0dad5ed448f870300002020182c84205f1588e9b22018000405d70080001d740800018100a030000816140caf41c0a0c07a6405000041602, 0x202d380200012780400004093e02000040b00adc0a000280840020000c16bd0280006061080c00010202c058701800060400816a31dd6eac723811c080200030140a000301c0c00, 0x280802031380400030202d36030000c16015b0040002]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 480904 1430960 autsM_0 autsA_1 autsB_3 specs_3 [] 9 9 511 63 381 43 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1430960 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_1 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,5,6],[0,2,1,4,3,6,5]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 516016) = true := by decide
private def ptags_4 : List Nat := [0x5a47100056471000524710005e2710, 0x5a67100056671000526710005e4710, 0x5a48100056481000524810005e6710, 0x5e2910005aa810005e6810005e4810, 0x5e4910005a49100056491000524910, 0x5aa910005e6910005a691000566910, 0x569310005ab210005e921000569210, 0x5e2618005a2618005ab310005e9310, 0x5e4618005a46180056461800524618, 0x5e6618005a66180056661800526618, 0x5e2818005a2818005e861800568618, 0x5e4818005a48180056481800524818, 0x5e6818005a68180056681800526818, 0x5e2918005a2918005e881800568818, 0x5e4918005a49180056491800524918, 0x568918005e6918005a691800526918, 0x5ab218005e921800569218005e8918, 0x5a2520005ab318005e931800569318, 0x5a45200056452000524520005e2520, 0x5a65200056652000526520005e4520, 0x5aa520005e852000568520005e6520, 0x5a472000564720005e2720005a2720, 0x5aa720005e6720005a6720005e4720, 0x5e4920005a4920005e2920005a2920, 0x5e892000568920005e692000566920, 0x5ab220005e922000569220005aa920, 0x5a2628005ab320005e932000569320, 0x5a46280056462800524628005e2628, 0x5a66280056662800526628005e4628, 0x5e2828005a2828005e8628005e6628, 0x526828005e4828005a482800564828, 0x569228005e8828005e682800566828, 0x5e932800569328005ab228005e9228, 0x524730005e2730005a2730005ab328, 0x566730005e4730005a473000564730, 0x56923000568730005e6730005a6730, 0x5e933000569330005ab230005e9230, 0x5ab238005e923800569238005ab330, 0x5e924000569240005ab338005e9338, 0x569248005ab340005e9340005ab240, 0x5e934800569348005ab248005e9248, 0x99062010910620108906201005ab348, 0xb9062010b1062010a9062010a106201, 0xa146201099462010914620108946201, 0x94462010b9462010b1462010a946201, 0x9c862010ac462010a44620109c46201, 0x91882010bd862010bd462010b506201, 0xb9882010b1882010a18820109988201, 0xbd482010b50820109c882010a448201, 0xa44a20109c4a2010944a2010bd88201, 0xbd8a2010bd4a2010b50a2010ac4a201, 0xac4c2010a44c20109c4c2010944c201, 0x9ca22010bd8c2010bd4c2010b50c201, 0xbd483010b50830109c8830109448301, 0xa1ca301099ca301091ca3010bd88301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xa44e3010bd8a3010bd4a3010b50a301, 0xbd4e3010b50e30109c8e3010ac4e301, 0x9a0c4010920c40109ca23010bd8e301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd8c4010bd4c4010b50c40109c8c401, 0xbd904010bd504010b51040109c90401, 0x9a4e5010924e50108a4e50109ca2401, 0xba4e5010b24e5010aa4e5010a24e501, 0xb50e50109c8e5010ac4e5010a44e501, 0xa452501094525010bd8e5010bd4e501, 0xbd525010b51250109c925010ac52501, 0x925060108a5060109ca25010bd92501, 0xb2506010aa506010a25060109a50601, 0x9c906010a450601094506010ba50601, 0xa452601094526010bd906010bd50601, 0x8a5070109ca26010bd926010bd52601, 0xaa507010a25070109a5070109250701, 0xa45070109c50701094507010ba50701, 0xbd507010b51070109c907010ac50701, 0xac527010a452701094527010bd90701, 0xbd927010bd527010b51270109c92701, 0x409ca290109ca280109ca2701, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0xa400000094000000840000006c, 0x12400000114000000c4000000bc, 0x174000001640000014c0000013c, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x7940000078400000774000005e4, 0x7f4000007e4000007cc000007ac, 0x894000008340000082c0000080c, 0x994000008b4000008a40000089c, 0x9cc000009b4000009ac000009a4, 0xa1c000009fc000009f4000009e4, 0xab400000a5400000a4400000a2c, 0xaec00000adc00000ac400000abc, 0xbd400000bcc00000bc400000bb4, 0xc2c00000c1c00000c0400000bec, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xe8400000e7400000e6400000e5c, 0xefc00000ef400000eec00000e94]
private def c_4_0 : List Nat := [0xaaa09c50619f0013791444708e8ae5c008041b832c00599188697cae5999040229d5c4b2cb11701eca8010a827065800b34bbf4824621b2e18406ea60070453ab9704c2c8798b95, 0x2535b3000cb32dd4e00f3332ebf559d0e01f8fb8000502635b2e00cb32d70a80c86c9ccc61941c0005990db47c3e0016643236572ccb7525d5ce00186436dd7f3308012918d8f997, 0x600811d5a671400040542bcb4508210000406641010400020890cba70719040001f16643233aa719665b815edb0f071320766375fc40918d86b982413204d62b1adee3500315865b, 0xbf2019050004ed9ecd641b8800000da002005990c8cea9c4e6747c1ae55cc997e90480506b15ad169ba406d7759ddb0416d8adb85835002cd80c5102383d5a6847d966f6b001505b, 0x149c8f86143dd30b75c260f02d6cb960baff30801b21f15bbdac00783cc1c57913b1fc6130802d4c9b48790ec3799a0f8009c07440f01b0b01d23bd606512220df30580bfa8efb0c, 0x3a45e4495ba12c61004e2733a1a825b61d00b992e0553ab8b24028185913c9f1f1ad40905e2e976bb94001972c410f8001a80412e64b8155ca72c87671399d100a0dbcb129c4be, 0x21b60b0004da71ef01003f85e447c0c138d87b199fc006c8c086f86ba74ccf77f000b26730961307c6b8bdec9b4e4b1c0002110dd07c001865a2f4eba658434b39cc20018270c261, 0xf87a7caa3ecd4ac87a03d28268a150ca00021075068565079544f04a5c0afd820e530e05e08516be31c90fb227605ce71d3e800b066882f842e000381fc58341852f01958bdce42, 0x9d4ee793e103c06c2c945006c00713609f010010886e241a149eca5506dfc001a8043a096d941d44221b896e83428799450000d412db0e80671399d14084437120d0ac871b2a773c, 0xcb9acb4ff799750f75ba3cc016a64da4368761bccd728000d99196273257c1b150a586f335c0800fe9c4046d6aa7b22d3962754562dd5f548369a371c9871fcbd4dfe5d808027139, 0x7f399b4992dc060429644ee793e27364b41f5f8a400d96b07e80ef93030b400cb96a084e00399325b8136a71399d6589cbe371c8531f944f27cf36cb59861fa03be4c0c14800b738, 0xd01452452338906856438d941b5baaa71399d13e76bd9e07ce6259f2f89d352b21e80f01583629210993c00054ca39fa638e99142f0908349c001a804a0d4542bd6a050d4e2733a, 0x128d402d40293ca09922919c4fd1e8ddc6826d428723700265fa1a5f0044ed10dadd544e31a3248378a030569f9b0dc00131bcdc6e0022919c4fc818f5008285b8c7c50000d402d4, 0x43bc01c0d951380029231146a016a014344f639406ebd6716db06935b05861b5bce6745a9e4f86e00148d402d40293ca01a22919c4255f2386e80293ed54140906e3ad14a8dc0029, 0x25940004e1a8dc121d149148ce200cd4a08342b21c6ca0f2dd55389cce8ad3b9e21c3f3e7a500d14153d0e844f000d46e090e8a48a46710040b352820d0ac8650796f389cce8ad3b, 0x630c400814132852001a8a48a46710dc3a092713c62d8551643ca75e1f4428b7e3442e15494742a0027a5c9c351b8243a2922919c4503ebf07afd919485a315f0944318188014eae, 0xab6df8461ebf664811f43976de558049138530c400970a8a55c311a8a40035292f98621342f06a007eb287254702ad7ebc118d4001521b60b2bc10af9a26a2988df2ca5d9250401, 0x30cc812a3911a4012489a24d00021161380d5e308441d89aa4c71291a20b6002c3c09e0545af0b40030cb1304f003dddc30563601a225e13800c8244e14c37000069b4e561246a00, 0x9839470690025c0adc5610cd2002c138ca6b1810de04f2d0912ef16e2511c285436cea836587838cc689d0b4002c138d6ac2d2701a5b5e3081c68329a5d09704c8e44a3328013096, 0x27000c2e84c150005817a749c6b7c99460437813c48975e39c1855592e6d05424065924e00161786918035586900160b42e5e02d546b78be5629b78251db122918cd26192a60aae8, 0x95b410c65000bc18ab2d000b04e2d138005a563645ef87783446bc2d00060f07c0905ebc55830b4003493860247813800692d26c5c4e2c360d6f92a25e56982aa2ad0e58a5d0bb75, 0x10c8d74f2320623c74001a1149273bb85a2191bb4c672003bc468a95b9c5a6b00161786559b7c0a6900161785a271945a0a582a4a665003bd78f6299a9f2f124a569cc8a78083350, 0x94d42d077a79d0007434938a82e22108444f6bbb8b66a2d800d24e599d0c2544c0b88842114909ed777270a6636e4491074002ccd24e4ba2cd62f4eaacd0723a35db8533a0005a42, 0xc0c05a6127a293aef16800303012454864e2c25cd62f6b9a8c8f92b17a5e2d00138b0692da5d166b17a755668391d05a4210c8de46431c7954180c0012ed773b70d49829be5c656, 0x789592b50b4392334f104e6753b32000b42e4d82deccb55148c60016994b0bc0c10c604e3096e004f4c1905c9b05b7646aa01149605b0016c080c96bd9385b0030d560a17bd8b600, 0x25c2a1e0e0a5ba98038c508ca16a9d5c592b9318ad800b2168361480194977e85486391a8dc30ab5fc40462d00138b0181810c5abc32969de5b4b815b863321a952f60506000f9, 0x119b19a23000d574b704ce2733a9a92676879e3c27c78a00c400290aa110303574381243560d5744929871822d000552e2958aa8a0435d074127d6dbf07a177ec8ca47f5f454ec29, 0x64100daf0071e0f7361480158c038882b4cd16800521d0e2c554ba2810c5200168a42a3d21919b4a7753989a991b5399029000d590310f328463753b0cce666c0f400c8650dd56bf, 0x6a8d80046754e06c491880102c818ab1802a36b3c54002493670d5188005215008240ada732048a46640c43cca1baad7e703609e3e2d00054524222a9d5cea26a0671399d0b4021d, 0x218d47ac8422061c2a0005454431a8b45249560240a3d781b59e9410c7c7a0007036543d004e14c2d000545a2aa6d3ab44936b0054000a8a9b43664439082a0025c2a3156124b338, 0x148a83a191e90c8cea9c4e67436a71305200a7b26a056603110f3d9fd0283422612ce344a351498006d43916758f93000151e91886311b265cc36000d5582d2b126a14f1e8002a2a, 0x128019ccf1289400da40ba88ab70db286eab5f9c0d8278f8dc01399d0d8013b36cf1e13e3c03681261880052152191970ea57ce2733a420a862974cb985400a7320321a260a80015, 0x16ac152b642204a636870c44a000a8a454351eb50342563b210815000a42a2a1ab507a1a028b492311b0dd6a425bb604a6d781e01b3690a78fc141c84a3b2389241328f75c0dba4b, 0xa78daa04c2b0a980878f8a0ea8e6d898002d24b00db3b680d96e318f9d44c26000991cdb13001802a459c5b431002b18024150005ab054ad90881298da1cc09d9b452000a8040a1a, 0x4ac16c84408d95cc681cec9c6d78038f136128007a25600c4535a668c4006d105395a290009a9b682b098002d2b126a14f130004a26a6d3ab44936b004a00128f42a2d148644cad, 0x6b121c70d5117c770c8ebadb46f188005a250a874120e582da44360bcf27c31163586a486dc3506a586074002c6b121c70d1f0d40140938c4001d0d3504c000a8944c31008b5a81d, 0xf874002d0a8996c360d4ec3400168943487ba6169984a5d283b48a4868002d105d707816b120bae30f8ae281d000b44a1578075a8050d0356d211b052793e18d024c1a00485e02c, 0xa0d086b0e7da0c28c9860483400251ba8746a25146a000a898341d028b69f50a8d49602543d4de15406d5a43570a56500c986048620016ad86ca9583518c802510192bc0f1b972d1, 0xeb3c622a458d47ace0e32da06f18800508e730f400c01522db435000759e2559b363e191423996d06d9cc62004a2463e1d000b44a15132c152b61b06a9f500e814636467cf67f65, 0xc252e9435a45246a000d0045a56ba5d4bd838ae04583500004342d2b25d333518800034db415834000d56ad00143b000200128b434b3600c50e20a62b6914ba4d2834000d3004ab3, 0xa853c4a482ec347a000d0045a56ba05462e4bad429f76bbde06d3bb4daed96db7dc2e372128d56735b9825a809000685a012b5429e1518b906d3b100d46a00008685a56a853f0b4c, 0x2911daee72a8540001a3c01be43270f16d10130a82a00a68b412000a894021a1695ae831725d4bc3559899526a338240ad45e29c7a8b0c455ea0e00800342d0095ae81518b92ea5e, 0x5385cc137020013ad30203d4eae69180df1007800032d831dc4a0000920ab060d001d4b4232d832025bb908ee72a81156180000600df2f0e28e15752d08cb61306404cb622ddb8e4, 0xfc40602e278100024113483e0000b7c8636c4652773c0d0b0413e07bc28267a150c1e006b87c56ef078000215c364f0f006f8606d88ca4ec5820780684a98434b20aef07afc08d4, 0x3701001079bc6d49088e1b844000085408fac364d5b941b53ea352a9cf67f41a161f138ac5e331b006f8f2878ec796323900f8000215c364f0f006f810863c9b8fc1eb65a89838b7, 0x2f0e1582d00211030e158028f4ec36482a1f000249236ca4ecf06d7805400018037c2b86c98115b4f7d652a22ca954eb755ae55abb58af57ec161b107c44a1844703af03029ec759, 0x22845a2ec364c2a49560504c31188001204508b4922e560402826188da773c36cf9e078c0d030785c20b800015a2d8f8984b3a6643b18800123c1c51c302e000269cad15b221026, 0x165e6f57bc0e0af97dc1e106a0415b2086306e4d8047e1a351b6061e800137ec2dff0035000240947568609278219396c26600a85316188001204508b45d86c9854623c0c0b80009, 0x4f0d646a099a61d32b198cc002b6404400091a8104cac248f8560208bf40400008245d25020c45979bd606f782105f3077dc20d456c8133007a3e01045fa35003194e4d1f0001231, 0x2111104e102800023517184a8981d4cc6600008246a2e92810041124ab065363d8155c05000141b250280002091aab05d25021f81caf19a5a66e85111c65346cca4aa32000045d25, 0x9f3c0f181a060f0b840280012011a8ba4a04029e02226012e838196a0080009008105d25029e022021590874dc99a580400008246a2e928100a339b1f86449158458f0e1307174c9, 0x6a0380009021242af03c00c06000480408052487c62ac132d830e85b80da8b40713a6c03001088aea0c0001204029243e02368759e2656060484e8805400092487c6c159dcf3266d, 0x64b48de15000245c150207c06111331a1c19289f992d2761cc620004854060412438a27e3abb05c00269ece2eb1200012040f80c222656ab1802c14d96c81500024081f018443819, 0x37a0a0ccc024865d1b060690cef018014213858100009a7b258efa379cea31fa954c060000824081f0100d5a11130382b2516a926e5e1c2b0040004810627b0a935d62e0f80c2226, 0x65a08f306664b0185c7c03000156a2845ccb402099804188005a2902b396a281700004da7d8f02a0000c95e0d20183800090100db4fb508f166491680c000101024bcd4019259680, 0x402099804538c80009248b46200008244d256a0386433508c566491683800090117a43370518948bd892506600008081cd492ab02a319083052718db3870285a8c8000192ab02ac4, 0x50000325130382cac0ab001881388a59a1d8f82a247552105f8dc03018000192ab02ac46583096a75e0a8180004808bc327dcdd483165a0104cc858582c0000a84c0316fb2c2a3c, 0x1f83800017c4b4b80c00025a81b5085024ac628545ccc242095b091c02800060e065a806000040426928382cac603102a0690a84780a65a010450660100c000a8b4e22902c7dd428, 0x517819375085024316f83998152420a120a002ad86bf352f55027070000262522a0623f6f830000200b50360692bc014fb9082def2c061e994b217839020a0000404df83269cd31, 0x11000125e062b69efa070daa2c62054aa60c00004134f08be9bf510ad49055384888240e00024025e24922cedf55b0d7e153519ce06c78c6ec90f138f2ccea06000020903495a81b, 0x90cc416079602c0009060784eac62854440e2403800ca66204440004878bc0c1109d98490883000140bcdc4e0004804bc2224b7d98179b98078a71100012ada7be98c36a8902a553, 0x60002e113683000b75b06016000081a4a0a063c016171137c226d050002e205a2d886220033c3a17000064a06050303c0e05ab02e151102c00095631470485685c000200c942817, 0x30281725063c0bd87c9d4f1194c4e2b178cc6889be27078684a868d2fcee04730fe6e601929c280400005be154d0220ad4406380804000269f52a889c00092484444000083040df, 0x58000c010582022c96437e00800a8280009008106c059e37e013e160e28120040000801a3de43e2c6f818000104c940947c3040bc3856010000605011a0cf4824e3e04000041202, 0x74124da786003c0e0d90cd872140927a47128ea3c0e0000818040b042d818df07861d00a6a0780e2340a1206070001804375a03c0043233a81800048040cada7846a0df8009c7153, 0x664153414989887ea80780002060481415006f8540e405a0d816000081005006f8c07921050000c040385d9e1102888f0b66003c42cd8b0340a000200812010302816085b06018df, 0x201a00df160e32993038000e05028000c04048042e056fc00160e06b00bd0f162d81805000040409034840b006f8540e170a300bc6019039d61b079c1a60e0000404ca40a01bf06, 0x801e093176007406000302c08d04e00d80ac0e8c224ea520d05111018000c0b0b00c06000301414075a030320700018020b5b861bf000532c2aea402088ee1060000a061302c0001, 0x4000160936925800a000140c090200432030453ea027a9d52ad57ac9edbf001c0200009030041604015900636b2cec58c96fae8567b6d438844442b84060003004080905a715a03, 0x64b49d66f0480010065682400040480c160701028f0498b30054716d02000060280416086a070060d6fc0018200b3000600028100c086a070060a3db181a00028183203042b4180a, 0x76028000401829ea0b00014120728828000503810fc0400014080704818100b01b1e1c1c1213592d2759bc0a000482d580900024080503818100b018b2f536bd9f852c787300384d, 0x4834c001000040a060102a691e4680400040100e540200030160d0301c0c000997c76ab038000e06043180c000180a420d0001c04da060001609039340e00050140e75028001404, 0x1601]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 480904 516016 autsM_0 autsA_1 autsB_4 specs_4 [] 9 9 511 63 335 40 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 516016 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_1 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,5,1,4,2,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 891552) = true := by decide
private def ptags_5 : List Nat := [0xc03528b0c02b28b1c02b18b1000f18b, 0x5a471000564710005e27101c00f28b, 0x568710005a671000526710005e4710, 0x5a481000564810005e2810005e8710, 0x568810005a681000526810005e4810, 0x5a491000564910005e2910005e8810, 0x568910005a691000526910005e4910, 0x5e2618005eb410005eb210005e8910, 0x526618005e4618005a461800564618, 0x5e2818005e861800568618005a6618, 0x5a681800526818005e4818005a4818, 0x5e4918005a491800564918005e2918, 0x5e891800568918005a691800526918, 0x564520005e2520005eb418005eb218, 0x5a652000526520005e4520005a4520, 0x5a4720005e2720005e852000568520, 0x5e8720005a672000526720005e4720, 0x5a492000564920005e2920005ea720, 0x568920005a692000526920005e4920, 0x564628005e2628005eb220005e8920, 0x5a662800526628005e4628005a4628, 0x564828005e2828005e862800568628, 0x5a682800526828005e4828005a4828, 0x5eb428005eb228005e882800568828, 0x5e4730005a473000564730005e2730, 0x5e873000568730005a673000526730, 0x5eb438005eb238005eb430005eb230, 0x5eb448005eb248005eb440005eb240, 0xa9062010a1062010910620108906201, 0x9146201089462010b9062010b106201, 0xa446201094462010b9462010a946201, 0xa188201091882010bcc62010ac46201, 0xbcc82010b9882010b1882010a988201, 0xa44a20109c4a2010944a2010bd88201, 0xbd8a2010bcca2010b44a2010ac4a201, 0xac4c2010a44c20109c4c2010944c201, 0xa4a220109ca22010bd8c2010b44c201, 0x9c883010b5622010b5222010ace2201, 0x91ca3010bd883010bcc83010a488301, 0x9c8a3010b9ca3010a9ca3010a1ca301, 0xac4e3010944e3010bd8a3010bcca301, 0xbcce3010acce3010a48e30109c8e301, 0x9ca23010bd8e3010b54e3010b50e301, 0xb5623010b5223010ace23010a4a2301, 0xb20c4010aa0c4010a20c4010920c401, 0xbd8c4010bccc40109c8c4010ba0c401, 0xbcd04010acd04010a49040109c90401, 0x924e5010bd904010b5504010b510401, 0xba4e5010b24e5010aa4e5010a24e501, 0xb50e5010bcce5010a48e50109c8e501, 0xac52501094525010bd8e5010b54e501, 0xbd925010b5525010b5125010bcd2501, 0xb5225010ace25010a4a250109ca2501, 0x9a506010925060108a506010b562501, 0xba506010b2506010aa506010a250601, 0xb5106010acd06010a49060109c90601, 0xac526010a45260109c526010b550601, 0xbcd26010a49260109c926010b452601, 0xace26010a4a260109ca26010bd92601, 0x925070108a507010b5626010b522601, 0xb2507010aa507010a25070109a50701, 0xacd07010a49070109c907010ba50701, 0xbd907010b5507010b5107010bcd0701, 0x9c927010ac527010a45270109452701, 0xb5127010bcd27010acd27010a492701, 0xace27010a4a27010bd927010b552701, 0x9c92801094528010b5627010b522701, 0xb5128010bcd28010acd28010a492801, 0xace28010a4a280109ca28010b552801, 0xa4a290109ca29010b5628010b522801, 0x40b5629010b5229010ace2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0xa400000094000000840000006c, 0xe4000000cc000000c4000000bc, 0x1240000011c00000114000000f4, 0x1640000014c0000013c00000134, 0x1a4000001940000017c00000174, 0x1cc000001c4000001b4000001ac, 0x204000001f4000001dc000001d4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x61c0000060c000005ec000005e4, 0x89c00000894000007740000062c, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xabc00000ab400000a5400000a44, 0xbec00000bd400000bc400000bb4, 0xce400000cd400000c1400000c04, 0xde400000dd400000d0c00000cfc, 0xe0c00000dfc00000df400000dec, 0xe4c00000e3c00000e2c00000e24, 0xef400000e6400000e5c00000e54, 0xefc]
private def c_5_0 : List Nat := [0x8f48647259349ce41e4e535a2d203c71954900329d4eb29b280141763b8c65464980f4ca140b4c8dc65000e269418fc8cdc62178c03e4f2c93226a0800e349a652a38008e504e271, 0x389de8744a2d1aa754a4c763d2191c964d27944a6552b961c83c079683e82d42c945f691044ac00718ec7a432392c9a4f2894caa572c969c9954169bb8c06328a31f610a0800e31d, 0x944a68b46a4ca8e41e95cb0a2d46aa2a5a60761e8502d6e34030f007841b4b31ea644e3647ac83901063ecccf8538ad3200951425a0038bb5dc913520c7e466e311d25a0c3c25800, 0x90c8e4b2693ca25272a2d1a9299b65e2572ca085d98e496a640177a0d0400934a5d22f180d504012cba5d65800b5dda5800bcdbae770b8cac0071a1d10ef53aa4763d2191c964d27, 0x7096400512cb84b2001408c5adc660029a8665000e343a25168c778ec7aa72191d524b2693ca0e5294ca41132d4e535a2d28e154c0eb3132812c44f8b5320038d0e8877a9d523b1e, 0x1fb11ea3e2f2ea46003b20c4721001c53343a25168d47a452a96ca4ba24a05f40a7c7e615a964f40d0abdd74f2358f4341d2635204cd2882d70fa1e17172590017ca0582ca884429, 0x49852f4fa8544301974b300028100b5b8c1001c53343a25168d47a452a96ca3ba4d28723fb30b21f909e87e462f949ead36a968a32374a4837030502d829d5580a185c093e80400, 0x2d06246f04401c10c2558721a147d972181b191f8fc00389dd3343a25168d4760d22954b6500a9ccc3d27ca2094553ea1510c065a103001c53343a25168d47a452a96caa71e93e1e, 0x3d27c223f30ad4040038d0e885f2d2243c761f919eb03001c53343a25168d47a452a96ca8197cfcd53f000e299a1d128b46a3d22954b6514404772f94912d30f20d243f233d5d228, 0x2e1ba2c5a001c53343a25168d47a452a96ca3b9fd63232d40c402d6e40c00713f0805ac46e0fc228391800e27a4f8447e615a9f800714cd0e8945a351e914aa5b28ee02609f96303, 0xa452a96ca0140cb4c41f98507494b9dcb2cc91824a2f06806198004ac0d28722c964001e0fa52920096b11b86196800e24616ad53e6196800e25f2934daa5a6e2d48c5a0016a2513, 0xa3d22954b6500a065a96b305a7aa4a5d2a59a648c040038d0e8899a2d1a8e77a452a96ca0140cb52d620fcc283a4a5d2acca648c5472660022513099ba2d4c001c68744a2d193347, 0x11144dc9b7b9b1850505b14a8045b810012e3dcf53200388fcc2b52d0006a36568d800718ec7a5b23902c6992260c94f49f93024c32778270301974b40a259001c68677a25168c99, 0xb2ccec859b1d5ec55860d64f49fad026b75eae5740800984c8b20038a552e022ccc2647d99cd26d371b27cfc5a58810080038d32733b4c8846a813d27c123f30bc03019173a5a0da, 0x75c0c00714aa5c0404661f4b23699a7e69353f16a6d4c9bce0080038de2d8028ec7adb79904ae452ca0c9431268dc9cdec4680fcc25a41ba4220958a70a2cc001c404049ad5acd34, 0xa648c0071010123f238ec7808000224206973e8d8f49f04c8e601158bc042180ca71a0e928c8c00716e2d48d30001c4132308b716a191fbf6460058bc0421856c6e343391800d26a, 0x584c9d8ea8188906ad518fd88461a38a34328f00146a403a8c00718ec7a3a00388dd067627c0e3eec774ca3b1ea68006cb05709664000125d2a049193e069002000e2375aa0cae11, 0x3d47e3a36582ba3cee48c0d06a371311d2dc1f86054a4781ad22003891860e58b8c9c4003887a3cee81a0d22ed3d0d95cad518907e8e623888ca30038836318d38800710f1e86cae, 0x5828d072130ac5880f150a460bf7e16c64e699384d4e0738d0e07c79c38240742400865b003f188db88cc8e0b68810df2c72d8f19c5b001c47ec4230c22f18191c236a3001c43d4d, 0x56a656c831fb108d389d4f0b6000f1e8c227620d1b22b5b0ca34ce8a4481eb6004e676ce002d82f188603e29399dad801198703e25399dad8007101011225999cd26a1ea69e86cae, 0x79108647525ae4b88b6382820004c280845c7c90800e64b82020187a04000070785de6e60014654e5001c6bf6ab05a58368b3b88007101011221ea69e8b23699ac15d349acda6e5b, 0x8081ea69e9225b8ec8244e292494212693810007101011225b8ec82441ea69e840831fc924ac4608a24d6cbc332512b4b2312529965042f1b8cb953807083cd621431ae9f84d, 0x2d055e41a0e9850297113a45e3570be8da0b5d3c0986b8112c002909c306a001a840fa10001c69b213d0d4207d2cac15d331128e68a49a831dd0731108011d8fc81c522924964c10, 0x388080894391fe4e42a48413e0d4ba4cfa5910ccd21349a8fcc25a0abc83a1a7433496a257a6ca83c19a69b42436b81721325800e2044a24c04723fc9c840da49f442902ccce6935, 0x21075261a6692e3b1f9048a92104f8352f137b9acc8e82a1d426fa05c224b263a800e20202250e47f939081b494ba4de2b9058f212b81f9d4000d79054b5307f17000613241cb600, 0x3949d2842a48413e0d25c763e5b904892e930e8699adc0a9d4da0109bc6280b84c964c010016dd0547d2d1c00b1e00402006e3a0da5370a7442013a2694e450080004044a1c8ff27, 0x9390a9297008dc20b527c0d20010015c2b4c8a9b427140800004043949d287f21524209749a7c1a4b8ec7e41222d9703a1a00b7144d00a8bc6b157d02e006b844964c0100010fe02, 0x9184128450010a9b4927a4206450050ac36b0215e60420050aa44f02000032ea154aab6101476412292c9a4e729e804007197cc68552b5cce77349ccda6e02001c4040449a50e47f, 0x3bb48c0566105c38cb6c979ea46169d8040097556c20201001204f69224c04f001088a4b44d25aad33ba0cec208196ce400773b0a85b00114be606912c0071210de9b494ba548ab5, 0x599d50f21887c0071a3d2e914a0f0007452418100069290109f490153510772b23d00201f1d8040000808a4690fd3642d2270f8acb359050040038948d2784e4f4c802278780f4d, 0x1c40343a25168c7701524088368b490cca1f0fcc0d50f54e39542d91a60282f2c8a68e7407c34f20602984a80bb021a0f7c0b0800831a0808007daac582c002c92c730d89a0c9e, 0xa2d18e43a1f80994f50f4708c02001c4024525b4c8543a25168c021d349945e1f07964ea2980800020250ac36b2bcc00400388080837a6ad692974a84246940200008892f981a404, 0xf8806c7d1600206900f800049f0f00004c408000145a0340e929003002ab494ba54100a00020d90a8402c100084c1c166b84020012ea9556d60402000052d020000271211168744, 0x221a1002c00004e202270b0412e3b9646cb0574cce9349acd947373dab532b616000040138d4a06ee764ca3b1fa1d107ec42491a30e4380b000023d058000608078596b0b0180149, 0x2580002381c000048c2280068277391000011c8e40001201000023148c1ae42001dcb2371d4d66d373dab5323e1f00004b61f000e3341d000e3331b800e201010b0f49f208fe0e0d, 0x7c441e00020182c203b9646e3a9a9682036572c058f909bf17e4015ab4f83009400641a880480034138adb22b0010c168421801804b4f03202706d33c1e3249c00164e0016070b3, 0x6b990860015bb8b6d125945ae420034daa5b15800e34511800e344090000c161601040772c8d960ae1b9f475352d0407c2318109aefc5f9018039221f08a4e3539ce043094012632, 0x20b42042220e1662c2d8e4a28722a157eeb099a04ebc4e975e41a029cc0a00009c40a05000099a45003450c5b4510c304400009a0430040c56ec21350864b68b00a6647590800f0, 0x3785c20940a071c6f2340140071958b0016bb609c000f0305a06ee764ca3b1f160105a102101514431391126bf0d84e1e05000049044002288618138001f0303059dcec994763e2b, 0x8c1341e1e1a1cc34934a9c1faff0381c00055ab700d3007851fa0f001c47e1400004820f000049206000100c1607c0c3eee764ca3b1fa18484746158144f788e39058ca960e282b3, 0xbbcb058772c8dc75188bd2522169b0da6eae9c0c616ad1501c00934a0680a00020156b306e09ef0068bc60e04d8d83c3c343986927779601c5836582b86404000100b305ab700d17, 0xf020000aaa84a871d7147c1e000b078140a005ac4f178c016ee07965b5df6f0785ee407001c6e017001c6e60f004622f6bbc09eef2c1601d2e953e86c351b3e0cc0e00025aef027, 0xd02422f00e000f68d1086800771b1f560aea4a44f68d0bc842e000128c2e000204aab430503cb2081b0dcf6a4580e855357835cc4227704801550950cb2371d4d522974a9f41036, 0x26275645319001e0d78604df44031ad05800090583c2b04bc05600011f856000207024071b1f560aea488c2027418f855216b89c00712309c001430a0c4600020482e160f524fa90, 0x8825e02b000403c2d1380008120e09c2c1e15d24c2934a1ed2e7d06854b8050e915d02c368c8682619bce1c6b09c01f4e03307000120f0515e9d1a94d64e01d895343400205b433, 0x25252a9706854582a368443812039506435113e91a0b801ac80f35f0b44400010b45a00388b5883f30ad42ab26c9305a00389185a1d4fb64c2155a8b40002510c800610f87c0004, 0x1292954b8342a2c15075d06d2284828341214d343f5c26ca835642f57c0b26401e66b1500078c805902003f0001292954b8342a2c368748a1c0901c44ed7004e1c2d199d06800, 0x1068138a8a0649a128d0010e5d930680002055642c368480eb876b807213873c45a0b5db20762a000103ae8a4a552e0d0a8b0da450e0480e2a4e94d64221dbb5c013872ec5a22, 0x22871d0223c0a8a62d1cb201640800880004161b424145c151900b78c00266b5eaf9e64c16800081d740342a2c3691424148e81d642a2a0d0763f6a3223e0b78c00266b5f3cc5a2a, 0x125d52aad86d60e1388c1c000201c241c9754ac20e1388c0e000901c391d1385044831190a3e1c0001056940685444f2110005694095243e05110880004a4a552e0d0a8b0221d, 0x40000e040b0202006418304e28103580c000383810100320c2c303b8d8f6ac3eac1223e060001c16090d8fa1704291280c35c1c1000070482c230b85c0004070581e2811d52a612, 0x7b8700012020380c070403c501e0fa501a15790143a45744382c745d8cd3a531dac82e000091c2c0006040094c368482400060422d140984800080725c2000040392a0c000181d49, 0x701c1e280f07c2e2008825ec0b0c861d2430a088a80212a6c463936271e62e1180208315488c00025080800df6e884a29c1100020070306430e921915d054100000c04048441a15, 0x40950a0c86f1544e00090100e0f14078282e829105e9b1180010073c9d154161c414f02f0e0002404030200e280f05c121c119e4e8161c3cdb46c630f4aa800b8000c0c080480808, 0x481528f16c07416450e08cf0270b0cd029d5494d64de1d94134896489406b80180002710180c000e090100c07040a03c6e36bdc126b0e08cf0f202a503a45078503f056111070b8, 0x129b96f105e9282e00090101c06080300e08078a03c1f0b9b4dc03069b1281904861ec437482e0a163a08d38516f374ca03000480806080300e080705cdc6d078a03c140fbdde46b, 0x30101c163a0b8de030983c501e0a07c16174a0342af2028cc8ae84ea98a64059381363b12a682e000704818080301c20040b1d05c6f0184c1e280f0503e090c0814a43748e536be, 0xc1b128fa0a8700006020380e100a9b929110c08c0012060400e040184c501e0b05de81c221b17cfa3705c00120601c200407018061314079e8fb0c1b928fa0687000120401c200c, 0x889b447100e02c501e4a0141b027b9ac4e0004048080c080380e060184c461c0583c501e0a07c881b0c2e137024a0bcd86b792943a257407400120601c200e03010061314079e81c, 0x1010dd2c5881516e4a1e2f41e00038202e273c0585c740e800100e0901018100301c0613078a03c140f85c461d6dc404e191010c729b5e9296e9a1285c001206040080e0300c261d, 0xa0002e0a050002e1e0e0001e031b05c000304038fa0f000102410060180e081407806130b874120f4e08c2c2e3a00c000807048080c0301c20170e02c0613078a03c140f8641218, 0x75cda6e01000068001000783e3a0f0003c1f1b8780003071dc3e0001838b21e000500e100600c1e0e030703ab8223a5b66f0c84db50e4a0680a5c0d0003808070283e1d000701414, 0x886086e9008e4a20a6e84c46be0b004001d080101c07030502e154a0643043008e536e92a094040a0000c38040303820070903c3c0a0aa5030093e1b8029c9f8ba7d1b6d3384226, 0x5b8285c1179b695e9b3609888f25944494136c0280007080301e2e17c44262911044000e018100c070e83c0210061ed5aac08860403111440260a0003808060e84018070a9b92819, 0x88001e07170be22120005c0c0708030060e193603643619bc320b889edec29088001810078040e170a00c1454010955e9b12111b23318c461c13050003a030a05c380f03804200c, 0x218220a0b7b04e203101268784a5e8080007040041e1619a05b22604000340a05000021c0781c0617050c82225560b824f3149b1ee0a0005c1803070180e101904426123d8643043, 0x2038067b01800041c358080001020380a010001802f200800101c030340c00020392808000083806048100004051b40402000042e14060403a070300c1c1c7b834d8943e0643020, 0x4010b8513601000040e44008000207018bc040000808090500800020c0802c020000808090200800060f038b80800]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 946323 891552 autsM_0 autsA_0 autsB_5 specs_5 [] 9 9 511 63 306 55 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 891552 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_0 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,4,5,2,3,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 783988) = true := by decide
private def ptags_6 : List Nat := [0x5a67100052671000524710004e4710, 0x5aa710005a871000568710005e6710, 0x526810004e4810005a2810005ea710, 0x5a881000568810005e6810005a6810, 0x4e4910005a2910005ea810005aa810, 0x568910005e6910005a691000526910, 0x527210005ea910005aa910005a8910, 0x562618005ab410005a9310005e7210, 0x5e461800524618005e2618005a2618, 0x568618005e6618005a661800526618, 0x562818005ea618005aa618005a8618, 0x5e481800524818005e2818005a2818, 0x5a881800568818005e6818005a6818, 0x5a291800562918005ea818005aa818, 0x5a691800526918005e4918005e2918, 0x5aa918005a891800568918005e6918, 0x527218005eb118005ab118005ea918, 0x562520005ab418005a9318005e7218, 0x562720005e4520005e2520005a2520, 0x5e472000524720005e2720005a2720, 0x568720005e6720005a672000526720, 0x5e2920005a292000562920005a8720, 0x5a692000526920005e4920004e4920, 0x5ea920005aa92000568920005e6920, 0x5a932000527220005eb120005ab120, 0x4e4628005e2628005a262800562628, 0x5e6628005a6628005e462800524628, 0x5ea628005aa628005a862800568628, 0x4e4828005e2828005a282800562828, 0x568828005e6828005a6828005e4828, 0x5eb128005ab128005ea828005aa828, 0x5ab428005a9328005e722800527228, 0x526730005e2730005a273000562730, 0x5a873000568730005e6730005a6730, 0x5eb130005ab130005ea730005aa730, 0x5ab430005a9330005e723000527230, 0x5a933800527238005eb138005ab138, 0x5a9340005eb140005ab140005ab438, 0x5e7248005eb148005ab148005ab440, 0xa90620108906201005ab448005a9348, 0x9146201089462010b9062010b106201, 0x94462010b9462010b1462010a946201, 0xb1882010a9882010a44620109c46201, 0xbd082010acc82010b4882010b988201, 0xa44a20109c4a2010944a2010bd88201, 0xbd8a2010bd0a2010acca2010b48a201, 0xac8c2010a44c20109c4c2010944c201, 0xacc83010b4883010ac883010bd0c201, 0xa1ca301091ca3010bd883010bd08301, 0xac8a3010b9ca3010b1ca3010a9ca301, 0xbd8a3010bd0a3010acca3010b48a301, 0xac8e3010a44e30109c4e3010944e301, 0xbd8e3010bd0e3010acce3010b48e301, 0xba0c4010b20c4010aa0c4010a20c401, 0xac904010bd8c4010bd0c4010accc401, 0x9a4e5010bd904010bd104010acd0401, 0xba4e5010b24e5010aa4e5010a24e501, 0x9c525010bd8e5010bd0e5010acce501, 0xacd25010b4925010ac925010a452501, 0xaa5060108a506010bd925010bd12501, 0x9c50601094506010ba506010b250601, 0x94526010bd106010acd06010a450601, 0xb4926010ac926010a45260109c52601, 0x8a507010bd926010bd126010acd2601, 0xb2507010aa507010a25070109a50701, 0xacd07010a45070109c507010ba50701, 0xacd27010ac927010bd907010bd10701, 0x9c52801094528010bd927010bd12701, 0xbd928010bd128010acd28010ac92801, 0x34000000240000000c00000004, 0x11400000064000000540000003c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1cc000001b4000001a40000019c, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x79400000784000005e4000005dc, 0x7f4000007e4000007cc000007ac, 0x894000008340000082c0000080c, 0x8dc000008bc000008ac0000089c, 0x9940000091400000904000008f4, 0xcd400000bcc00000bc400000bb4, 0xd0c00000cfc00000cf400000ce4, 0xef400000dec00000de400000dd4, 0xefc]
private def c_6_0 : List Nat := [0x9dcf27b3e9fa34d2f95d3a56815748026cb259001733f9f802b071163152491acd6800964bc2ab2008b45e3156abb58906131314844361560006510316ae0040931ad56004553e9f, 0x63ba001514fd52a553aad6a592e97cc2653799ce26b399d4ee793d9f4fd64e97d2ee6c68742cc2a680054574f97d2ec2b36005453f52a9d52ab5a964ba5f30994ce6ab29bce2733a, 0xe0756eb83e811c0c3005453e6851ba0c44e2530dd63a2d29192be0e11d54a4001ed864174b208ac30010540ca6286cfeb773019d200763a9c47f1d245ccc38224ced0161800944e, 0x3428dd0622712948c33db2482e96291522a85f410b4728843c160b00544d0a33dbb1c491821c8ed1064802a29f3428dd04e2539d224d61aa08ac9022b104857cb0c00d2861059200, 0x52002a29f3428dd06227129ce7b523a5d8e23fb0d503a750c21f113a0c0009149564e800a89a146303a42a207218000381d5bb0c0068a8915501c0eaa96e463fb45c00152002a29f, 0x12aaa48004c03604a95d01c4aaa91002069e7d545c08f533e5741687801a2a1701c5c4c52034401514fc0d3c407d31520486b380015164a3df2ba0b34401517d2ec32c9004864922, 0x51c763d1f903be50a493c400068a8ca55030001a2a29f058c1224d68bbe20825635c1a0b0049aa29f51c763d1f90291a2d74b1ca48d10040ea2a387a7958fa914212804812a57410, 0xabe42a0055311969403c216232072a588007d3b4dd350040ea2a377279f50f6bab244db984226400430117530002592edf94800944e724a000e4829ce4e0062b888324005453e68, 0x759a4b40047a1576d20f8994332005453e4d562852303519f090155c31036cb00359402a62002a2a393a493f28934763d1f902909b2981cc8e47b6bb7d8b351f2a830c43fb956c85, 0x4fc2a0873739ec92d7483e93c9d7cbb0d6be0038d8c71aca498ae2201a401514f9a1471d8f47e40e805aa48a308849948f931129224d68c90e27b65c0c82a05f06e641f2d3f16ebb, 0x633e000e3631018a7c24280341b5c3ac00e3635453e922649dced6399f094be6c171d69c7c3a8d45c003e5d86c75801b0d64f101f4a54821c36ac84a8930dd2e3e4d827651700151, 0x2e002a2c943c242034553240103200698aa02438000e3635453e5c7040d58eb4f100c3137d315aced369700127491f1c4c539bc93f282027a26f86fa852c724c31a113089800924d, 0x5453e6851c763d1f9049ab272523597c5a005453e6851ba0c44e8ec7a3f2005aa48a3088499485aac971ac725f02c0126a8a7d471d8f47e40a46338cd25c7024898e76b1cd7cc9, 0x1249074fb7e12034ab0d00106676397401513428d3e4a27189d00b2e8f580a92085cd2919240cf6715c3bc2c8232bc5561105802a26851a7dce7b24b88b4ef40d58ccab5635c2269, 0x39a9d7cfa47be574171d000bc3e60af801034fb5874c5501ecf81b75ae09a1f6baed203a00104742a7c308944e638e800d778be0803a005453e4d4882cd0a377c4104306dab1185d, 0x7d48a10940240952ba080955425005453e6851ba1f0c230002a29f2682c35296b1a1471d8f47e412652244747281c90827c65a80361f5baecda41005453f031d120c06162b7dae41, 0xd002a26851a7c904c6296c01513428c349f8ec7a3f2093291224d05ca4750320a88c01b503108e256dab154c10f01d52af5d34c625b4340482007d095582a4423e04f64c0940151, 0x34ba4f630000e902aba8a7eac920d02cd0a30d848d2d833904001a05d44d0a34fbbcb849394a4749226168740005d453e6851c763d1f902449a1a934a549031d104905b921817c25, 0x51a7c364173bacf8e20d802a26851a7ccc496d90401513428c161a1d0c0828c33aacd21b0d8015aa233c91ce7b20802a29f3428e3b1e8fc8074a493440601a05a4882ad5119c8ae7, 0x1d002a29f2616dc41b18001c6c62006c008333b903400a89a1469f05868741b24131c52475974820b000e8340ba89a1469f1806d064156b61d70371048caab0d800603a0d02ea268, 0x5453f034f3e9da306b97df0d6201b58a300040d3d0f9a8c001514f9a1460b940695ad80d920cad6558483600a8a7cd0a305ca034d856904603a0db890356558483600503142556, 0x5182e50ef938546129399f206f26290158a115095ac5e6f26210f6428540130843941a6c5d1000091a8a7c9ad151856287318002a29f3428c17280dbbcb927249c92529820c2261b, 0x81aedfc560c28188371f2859e071280016d67815836008b45c3400a7d382a00a8a7cd0a38ec7a3f2005c024323934941600a89a1469f05ca0364d0aa0834db05802a29f0d9352268, 0x41dea882d0001729a427e5b2c24159c49583b3d32336fa94101258904000ba45013f2d962b5b0db12ca4254118120ace252a560ecf1989400ab500a86cc21800017484f86d1290, 0x4d1ecf8ee2e8001625a427e5b2c2d86d13034d1718a7b3e3b8b600150ad845c005228129a0904b4996f8c024a22d8d8b600a4502534120a813f2d962c4101f62aecf8885bc1cf05b, 0xa427e5b2c3e25933074a1552b0672b78ee410052280252dab1ae5f94845334183bd48207502ad542812802909f96cb0365e15b08844767aa80e5f00175140872294f85e0002e06c5, 0x18968000ba427c372d961f1129081b157637152980e1f0f33d74b61f1b1fc3e0002e909f96cb04a5724bb8f94020bc62873a0968b6a56283c10aa5da985241000d866cf60954b600, 0x2b985e25b500214c4667300a43e0002e909f96cb2301a12924aeee2086c7cf17f968b65d2f25514a6938d20e250027cc24714299761f0f0415ed53216c014867aa9289503c219ca6, 0x199e140e67083d6e126c4c19d0c1d8ec0052a427c104119c1e52611f2ac7c000589537484f86e06891f36d5808208ac8ec229002909f96cb140a524104000b44d213f2d964603449, 0x2d024241d63b6150b91202401484fcb658b15c124b40056b601c0e000bc46f31f002909f96cb0f67c38a997107231e19ca9730140a00059484a9ba427e5b2c8c0687ce23e120e307, 0x24985bca63211c8cc00280017484fcb6589919a941ebb04ca49257533c452090002e90335283d769f96cb2301aa050a8744a2d187ca86451d1af45d038126a04802909f96cb2301a, 0x4fcb659180d095360567aa9289503b3a189c1ec2d8202279555c020002c4a9ba427e5b2c8c0680a944ab3a18e2230f4f67c66014000b2909537484fcb659180d0ec0ae204c1e5297, 0x72284084466afca004005219ca902010000ba427cb12d9612892577701c000ba427e5b2c67aa9289503b380a9a771ec92c572ab1427f153b556180280218e23dbb94c3c028001748, 0x380017484fcb6584a2c189c8c02981c014854b399eaa01814000ba427e5b2c2495dc6040002e909f96cb2301a01128b062720140847233019c53010001607a427e5b2c25160c405, 0x96cb2301a0291c0e0204c107ee120aa490616535c52bb3f9f4381f5a89401484fcb6583483c08e43f71824000ba427e5b2c8c0699c0702aa5260366aec46b90eac0a2c024158a8e2, 0x4fcb659180d0148caa6780882060fb14f6e34d15c78ac8609806ba018001602a427e5b2c8c0695205239040e09820fe04254d15d80d714aec381f0783150ae890bcb31102802909f, 0x3da843c1f082d80a76028020cf483bd50805005213e020280c0f2d9646034465533daeac1a8c43c105d025c672833d508030002d343c89024000b1509836358226878fd038001748, 0x509ec0b046b835761e0fae96c6b01000169a4823d74fd0b034000b0101006a1635213f2d9646035403950a8744a2d180abb03a3573470280174f40681c01484fcb658020200d8c72, 0xa8054074da6008090478a2c3671161058a080200017484fcb659500a80e9b4c01268aed7459983621631c458e2208200800a427e5b2c01486411f8ec780600a427e5b2c0101006c6, 0x2800069f02000051c954ae935a0180017484fcb659500a808074da60105a963931836a61055c82080100017484f8100ad77895c08000180a909f96cb0cc2153014000ba427e5b2c, 0x4f95d340851855b68c0d845564826388100005808b1280a800040b09a7cae9a1c016592e97cc66734590209c58313920a4b3f1d566dc0b1e9d8080036d842204000041aad466371a, 0xb08436e248a48501f552ec4a8717b098c720389d1ca9652e4fe6c6189400341fc085e0050094561e63ae96c6c1400154bb14094001155a80563561084000224131c4160002c0413, 0x1cb50842d505042340ab04c014905028000205a682608a008471414b40d22926a0b873050400016020404d3e574d28c2adb0b0843625819c1147b48b9c420005808269f2ba8c2a9a, 0x2b6d060500008171502cb25d2f98cce68b212aacc4276d8898e7e352cd781d0280144ad1109c01151009540611000118206da80c4250002c37034626dfe210002c051548a48990e, 0x7a8400e005cd1c34000102c149f02a8c2a084b1c836e34893606216da6e4eee201c0260005c543408098168118a0a5837032b0dd40c50faed686d02800040809c544211102acc262, 0x97cc667345928dc492871607227639f966ec0b820000b040293e055184c0e100888156560b014000205a0518657fb89362000008368110840000b0528e8007a150e8945a30691abb, 0x2ab13e5726985c6495182a81414b0b4361081a4a1cd41c814000b0128dc69b1bbfe1ca049314e0805a3b430100002c049f02ab0ae4d7192420790426dff0e41828000205a7e592e, 0x739bd16905db105406731fdd8ca1e040000b0201404570ab7d3416180495ab10f829040d4183400df6b848ccad7399c1a000280c1abb05000060505014000b0235de25705000040b, 0x4d1f8eeea04bd224a9358516a140001006050da2d20bb0f87988ba5b318d6130002c040401814368b482ed350349224aee737841421f0f2e96c6b08000060b010100a1b4d40d2489, 0x4150015410f8b1401400014066f402ad681f0a00008020286e068926318266f09800160202014ae9a0a859be0dac06e0689081ccf813508a828ec650f01a000581006052ba84368b, 0x9851c49149130e8c66a42a9436a5a80443a0fad17a6e06800080b02808069a06a8c70575084c28626fb0a527a1cd2a96826320168ed0c85000040581404034d28c70575084c28c6, 0x4d01c70a30b04436c44587c1407000446aa0088001603028081a9a09a593211a5050f2c64152c0e0700010040571295229226351563615a41ee140002c080201814ae9a06a8c70a1, 0x51855629a0b0d540126f259ea9047ae9b21d31ab81200058100a020195c0ea11c28c2ab14d0581a1b81841888b48249760605260131254a742f0d03001eb0939828000b018100a0d, 0xa002000040280c16060120917047186cf2665182136378731524070002c06040280934570681d4238518542cb1030d540126c02504664199dce060002c0805018340c992b81d4238, 0x122a038b055190c6295f82800050181c100601010168f5d0483a0aa0a5a091426961be0a0001c08035ca8d501511b7954643187d5c0a0002c0802032592f048a134b0df048000e03, 0xa128c2b43a25168c1a052641f04552ed224d148cc468f6837d84a85d3d002326900400040386c120a7a828000b020200e030286c134151d0a8744a2d18341555a3d74d9053d01ca2, 0x6d02800070181552ba1303800070201406a30a80520bb6228142c22e079b4a95798c8abf068000e08018100b415185402907aaec1e991837c14000402c0c040101406070daac1341, 0x5818040c62a4a1cd41c830000b010dc86e26a24818000400c040403505460a26925c60a00014080b0400c0f4151d0a8744a2d18341500a41eabb050343ea10703038dd7a2b91c63, 0x70343ea11528e065d4d8040002030140803050049b04719bc92a31683018000181c040b02818140900a41760e48c0d363750314306f7f3b8e00e000180a0a00c11c62d378301c00, 0x9480400010218402000280a0602000040404260080001021880c000300d46030000408050b018000105810ac050000c040605039460148c11c6720080006070282c020c482ec1409, 0x3008228201000180401]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 480904 783988 autsM_0 autsA_1 autsB_6 specs_6 [] 9 9 511 63 257 41 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 783988 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_1 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 522672) = true := by decide
private def ptags_7 : List Nat := [0x5e47100056471000524710005e2710, 0x5e2810005e67100056671000526710, 0x526810005e48100056481000524810, 0x524910005e2910005e681000566810, 0x526910005e4910005a491000564910, 0x5e9210005a9210005e691000566910, 0x5ab310005e9310005a9310005ab210, 0x5e4618005a461800524618005e2618, 0x5a8618005a66180056661800526618, 0x524818005e2818005aa618005e8618, 0x526818005e4818005a481800564818, 0x5a8818005e6818005a681800566818, 0x5a491800524918005e2918005aa818, 0x5a8918005e691800526918005e4918, 0x5e9218005a9218005aa918005e8918, 0x5ab318005e9318005a9318005ab218, 0x5e4520005a452000524520005e2520, 0x5e8520005a8520005a652000526520, 0x5a47200056472000524720005e2720, 0x5a8720005e6720005a6720005e4720, 0x56492000524920005e2920005e8720, 0x56692000526920005e4920005a4920, 0x5e8920005a8920005e6920005a6920, 0x5ab220005e9220005a9220005aa920, 0x5e2628005ab320005e9320005a9320, 0x5e4628005a46280056462800524628, 0x5a8628005e6628005a662800526628, 0x56482800524828005e2828005aa628, 0x56682800526828005e4828005a4828, 0x5e8828005a8828005e6828005a6828, 0x5e2730005e9228005a9228005aa828, 0x526730005e4730005a473000524730, 0x5e8730005a8730005e6730005a6730, 0x5ab230005e9230005a9230005aa730, 0x5e9238005ab330005e9330005a9330, 0x5e9240005a9240005ab338005e9338, 0x5ab340005e9340005a9340005ab240, 0x5a9348005ab248005e9248005a9248, 0x910620108906201005ab348005e9348, 0xb9062010b1062010a10620109906201, 0xa146201099462010914620108946201, 0xa446201094462010b9462010b146201, 0x9988201091882010bd862010b446201, 0x94482010b9882010b1882010a188201, 0x944a2010bd882010b4482010a448201, 0xb44a2010ac4a2010a44a20109c4a201, 0xa44c2010944c2010bd8a2010bd4a201, 0x9ca22010bd8c2010bd4c2010b44c201, 0xbd883010bd4830109c883010ad22201, 0xa9ca3010a1ca301099ca301091ca301, 0xad0e30109c8e3010ad0a3010b9ca301, 0xad2230109ca23010bd8e3010bd4e301, 0xaa0c4010a20c40109a0c4010920c401, 0xbd4c4010ad0c40109c8c4010ba0c401, 0xbd504010ad1040109c904010bd8c401, 0x9a4e5010924e50109ca24010bd90401, 0xba4e5010b24e5010aa4e5010a24e501, 0x94525010bd8e5010bd4e50109c8e501, 0xbd925010bd525010ad1250109c92501, 0xaa506010a25060109a5060109250601, 0xad1060109c906010ba506010b250601, 0xad1260109c926010bd906010bd50601, 0xad2260109ca26010bd926010bd52601, 0xa25070109a507010925070108a50701, 0x94507010ba507010b2507010aa50701, 0xbd907010bd507010ad1070109c90701, 0xbd927010bd527010ad1270109c92701, 0xad1280109c928010ad2270109ca2701, 0xad2280109ca28010bd928010bd52801, 0xc000000040ad2290109ca2901, 0x540000003c0000003400000024, 0x8c00000084000000740000006c, 0x13c000001240000011400000094, 0x33400000174000001640000014c, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x784000007740000067c00000674, 0x7e4000007cc000007ac00000794, 0x8340000082c0000080c000007f4, 0x9b4000009ac000009a400000994, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xaec00000adc00000ac400000abc, 0xbd400000bcc00000bc400000bb4, 0xc2c00000c1c00000c0400000bec, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xef400000ee400000e6400000e5c, 0xefc]
private def c_7_0 : List Nat := [0xb7800060686db800110abdeda0005035e76b005aad76c8181c090db5001e5033e5b0000b073ced60009859ef6a00305796a5e002d4195ea1912fbb500180bb0e2197b6a004dd76bb, 0x62dc6208f14409509e095c8c4d6b980140af0edc800122a8d13e120025466e3521b2e20080bc10b6f4ab8e0471b780202f042a25daf76fdbd30e3811c6e00078440dea475090daa5, 0xb5db602f00181adc85b85cda2f3ba315962c882552c5371c0a19115890c5c2f24b1058005e24c596c5415ae42c00405e085b884a2102495d000c10ca26d76d8080ee0f042af2d56f, 0x1dc1be584d3510ae3811c6d6004486423017800d0b6a885aede8f4831605111a04c6aaab5001a2f34924e05112a959bb6b00256e2e381314d8715234448434fda8008960865796a, 0x2793848c41f801c50a3a15d469e1b238001901a3ad62452278844572914009f5291886e5b58011219b53b5ef6b80961356d6d988c2b305b72d40047a4224dc2d5b40089b53ddda19, 0x573b5a2552f181e22c453cd28926d8fc00fa5f84c580060865122c565a814ed68bcc22941fc0824952aa7c48a44f1098a0325428240008a25588322b8a148e3a258a6a37042d3c3f, 0x281451d076f80d880071c08e28e0027962db10948c69d8a85842006082832ae22b58c26358b6d1e9078b70b2f708a56231629138005e302c5b68f483c5b8557ba613516889488a00, 0x6abd8268f1fb1162db10948c7155605842002eda8bc3f003043212570fc144e452fc16f26abd8268f10979896a09000ba622db7a20524d456d40058b6ca45d8ac59305d00028b900, 0x1697400984d4289c00108490cc10ca1d7ef1163e9fc033e8107e2c000fd290f4cc01c277528c062cc1f8020d074943e2699709dcf0a5648c04ea81f8018219092195c875f82816f2, 0x333a8cc0043be602e28542ccc7d46b960a742e800582109219821943afd78fe019f4090e2743cbb6c7203926768328c5e2d668b4004e87ab97e3f7b03927002da7872cd649d94706, 0x5c3b0c85d000490eab60b0038bc16289686472211c26c52bb0682d00084489f5290c580052278842100304321243a197eae108b05a114a84df25d019998a1e1a2913ca5238480065, 0x16801f2667d211c68342c290600361b5d4840019956555727c4834522794442330010c66572883c34522794a47330018212600717887558b55c557897486b4323910900709dc5a00, 0x228bc604f0954016770381adc41801821260071782d4aa0d5cfa43975564329a893c33168010cab298b13ca219a0c00c109300382d7920d2e157d21912ab771501c9306abdb65f, 0x4e2ad0c1e573c5489e3091d4ae315141b5004914000962b3555e0e0b3fddc89402b9e30070978ee9e528c10a004b0710e8a5595906ae4facc5816513b86a3d0703586dd2a24a2035, 0x648a4e4a21a0010c8916091eea20b0f15435002b93e8644891ee9e0b17d5e340030424c00e0b52c352825cccf0068d0ac5557ab82c89770b4009c558d03c9f52a913c471a0012c85, 0x4cb0424c00ac59565e41ac4a435000b5821260070689c55ac10c1e5fa902c658aba4a4696abb81c34000b5821260070685e3027962355f85a2a526a83a1eff772400e806dc0072c3, 0x21c5a8a7bbb424ab60b00385f4f0946a392283522d278964a0002fa786a2c1237c984d670e400ae4f8906a0016b0424c00e0d10e8a7b85932158b0d564b3290d00034438b514f7, 0x2534a00571a8005ac10930038bc43aaca0255727c6a2c54279bea20e9287ac36612c4a002821c5a8a7bbb424ab60b00385e302784ac3228b1442814b6c4a00609141a91693c4b245, 0x48279b6456fa88982b1d9419c4d26000562961940000e1c9c8e00775bfc2a450039206721c8010cab768b0bc6048289b62b148e5862c002b86a8644a913cab76bdcbe42482bdbe0e, 0xf220fc1f7a27d225b8109400ae7d16c3c0060849801c168d04af21a8b1f4bf071303ca44f194bc612db7db47d4840024000f271446521a94703e709f5fccb1c81c3c0055bb4bc60, 0x30b681af47aa4c58006fad144c16007024ad128b15cbf2f059611529355202b073bdfe5b03bc59291374504a000e2b5107e0fa7d4a47520a078ef7a33954990681dfe2c003c920ef, 0xe2b5e4340f8b13ea54811ddea4198cc00f2572fc3c5e30839deda480d000a260b0038125689458ae5f8b4bc61793681c25003015cbf2f1842cb06d4541c526a8b4001c4407d3e5e, 0x2dbc45471528b4001256b05801c57184bc345fb685a0e4b3d9de921600182c00e0495aa2128cd2cef162b97e5e308d5b40e493d84a004823dec35000715a1f1627d4a2823a905800, 0x7cbe12c2d000495ac1600704a2d4419d70a50fa9d38212fb555ed8070ce266e13b240f057f9f8944b719384a0007241def41c1151c16773fd023300305801c092b55c5e4e0b06aef, 0xc8495a5e2fa7daaaf0f8cd8a03021f89434270e5d30f499d9e8e63a0cc001109be4720060866050c1f84c68000cab4bc9f4419c42421994c70fe719f866007c384224a7f0cc0011, 0x7a91400fe3f221aad81cc0a183f87b6932587c10800934a3d07e007f1f910ad1a43d263977a7cb6390022126ef7a26070a41cba4ce7b738e400763a39872004d261f034002218225, 0x6abd8b89277908003505bbde4d52e0d40025093051033053d5e89019801821212a205a33210cc001956bf80642022315f0e31125bc42003f8fc8856908c4da22c0a1039210007e94, 0x7a2404a000f0495ac11109556191aafc44002f17db2250007824ad60b44585e0cab84400092b582250c8cd5cbf2f1846ada2103926ac4ebbc5e1e2d84de2fe1f80c08226687800f2, 0x6c3e0a816000495ac10f0884a5f57b54bc0b48301de1c0727c588b7a085fe160abe42c004882c0e0640c087021510a456cd10801dcd22b8b000ab688284a8b6b189aaaf0589400f5, 0x1a054b10271b01a86a019e56ae632078008b093e15a5e0f3f9db0f3f128690271b84ee21003042297600702a9f7fa0604e3181dd481e000495ac10f0884a5f6a859da5377a4de68b, 0x118d93ea42388800214c264aeda29bf9da7f3f43042000b0495a904987842984c95db4537f3b4fe7e86078010f7fa592a8240c3042004585824ad5e305f02168b68c21e7f43cfe7e, 0x40b80d66a2eae826fe769f80c000ca55fced3f80c72210022c241e7a3bc2cad5e304420a48b0038227fa0902068116d3e38540759ac91e9c944060005824ad5e26133022ea04d4c6, 0x600884221000495a2c60b01581930a7c4502718b8eaa3110002c1256af03c534b344ba7e0f99d8a22003f9da7e0f001dad12984c0016092f1828b0f3bde8061f8358019050884302, 0xc8453e1e8138c6077520180006092b5822c4988444f444038320b12b58c2625982c005e2facc4a00092b582c0558701c5e2facc1c00068298022000495a061624c2cc109a21e80d, 0x5e2592b032e9fccec51080182194f81824ad7782c22f84422da2f32fa49ba0e000182cbc60bf9da1e3f80e1107180c550cd0e82c001256b040c0b77a4126f377349103430be02ac0, 0x2e35a0712b644446511c0e93accb704c000a0ca7d101f7a23dba5f311718503b608c7c4028ab1996e0700182194f8182c125683826880f885fc1e059fde90384265290f058000c16, 0x24315927f11001589d1184c00c10582832b24f81824ad5e038262a47bd2288b160b99e2181a5932f70700178160e9f2854ca1d129a64a2a9a8c04a3d2e914aa488400194fb74be62, 0xe91de8f05c1bc22646fa9992040700182190305824ad5e27c160e77a3dba5f3104c44c20f8a1aca85222c3a487c29992110a81c09090580024ad3117c2cbc118f9aca85207c3a6f, 0x6f30432165e29552470ead8c8c93e086bb597ed72b621000495a0b3097982190b2f1849d0729552470ead95464649f00e048683800125682cc25e608642cbc0f8eda2d654290148b, 0x30416c00e05824ad5e179569c1007d54a523ad8c8c93e01cff0d070002c1256af1821905978c20e1084c463e6935950a406a203a477a3c170730a991c0a66481c1600092b4bc61, 0x5b0038060707592645b2d1707a03001820b600701c9f5429c760e0030416c00e039649f0305824ad5e1f24f2b951924d25098764724030014c07869fd18ab8717c96dd6e30c6213, 0x95ca8c8a60243504075601000066082c32ae092b56cb82383800060b0495abc60b0038ae2f2ad382005b254c7c3f81e1a0b000495a0660b0038ae2f2ac2cbc321a1680b0005978c1, 0x5800783d68038003e2034016000205c34c003800301b6001800c15e0495a160302c32ae2f18442040eaa0763e6101000165e038c80464810001256819820b0cab8bc616f059787c, 0x6313dc8322d15a2a05000100c16362258ed2028318cdb3a03572050034dae0c45b482c004e2888613000100c075faf8dab95b9042400038100cb85d1041c000382d520b0002c1ccf, 0x24c7a40050057ed160b4c763e0c0001d3ea5098100c0bb90762e435a1040a0c191586f15028022ef2720ac4e4926c1018000201817728b81d3ea521ad082602f04c78c00eafc0a46, 0x3cba1cc41010004e1309801a313432208a935f3bda62d2d87a041300024151413bd5108b6b184c6db068000ea54f8100c0b0eafee5178c464260555c84ceb420c6e380c293c9c827, 0x1178c00d010001a090536c1a0006a20daed0895820eb75211e4ef3c03400d7433b422567c834000b8b8740806b901d4a1202a7d7e0d68a19106716b7c3c03014389213793d61032, 0x4b4c142d7f078064d06bd610313cb20060013a4e260d0022116ed7995926f2050010ced0895820f94202400090534e28243609dea2636b280a00020180e0b0eafee5174fa940a12, 0x13926a14ca7d3804008b812bf68b0586d362b1d92cb66088422c0a000100c0bb945e552b961265ae4970c81200070100c075f906552b964b65d2f294c5e5329a1c8ced102800be05, 0x4e4841200954b658050000817170201ae40e038757ef213d4ab354ad56eab5c01d60935772559687233911a2030050abb430180017170e8100d720704804075f80c0a0905149e4e4, 0x43a29f60a0045e31198d4f2613d98cfa673f9a500ce090001c040b8bc62331a5c2f576b43380c000b8bc62320403076e40e0900980031957e5d6002c6e380c0495a2a140ac580400, 0x50000806012814c0920ad15644050022e9b048017a030180006fb43221f8030022516fc018000e0b8bc6232025ed4e3538a94a9713913cae74059d80c123279029f88845bec0400, 0x97cc6640a05afcd1345a008000403009400907298820b33ad016000380e6aa15c4da2e6702cd25d2f994c416000380c12040300940a620caa5605974be63322494a060a9a1c888d1, 0x10140a0007d9c0a00018140d72018000522030000537028000604028188249293900600015780c00014a00a00015040800014a406000200804000301c04a65000c1241954ac0b2e, 0x140c018180400030101002010000c0406040180002a88180003]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 946323 522672 autsM_0 autsA_0 autsB_7 specs_7 [] 9 9 511 63 248 35 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 522672 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_0 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 642848) = true := by decide
private def ptags_8 : List Nat := [0x5a4710005e2710005a27101000f38b, 0x5687100056671000526710005e4710, 0x5e4810005a4810005ea710005aa710, 0x5ea810005aa8100056681000526810, 0x56691000526910005e4910005a4910, 0x569310005ea910005aa91000568910, 0x5e4618005a4618005e2618005a2618, 0x5ea618005aa6180056861800566618, 0x5e4818005a4818005e2818005a2818, 0x5ea818005aa8180056681800526818, 0x5e4918005a4918005e2918005a2918, 0x5aa918005689180056691800526918, 0x5e2520005a252000569318005ea918, 0x56652000526520005e4520005a4520, 0x5e2720005a2720005ea520005aa520, 0x56672000526720005e4720005a4720, 0x5e4920005a4920005e2920005a2920, 0x5aa920005689200056692000526920, 0x5e2628005a262800569320005ea920, 0x56662800526628005e4628005a4628, 0x5a2828005ea628005aa62800568628, 0x566828005e4828005a4828005e2828, 0x569328005ea828005aa82800568828, 0x5e4730005a4730005e2730005a2730, 0x5ea730005aa7300056673000526730, 0x569348005693400056933800569330, 0xb9062010b1062010a90620108906201, 0xb9462010b1462010a94620108946201, 0xbd062010ac462010a44620109c46201, 0xb9882010b1882010a9882010bd86201, 0x9c4a2010bd882010bcc82010b4c8201, 0xbcca2010b4ca2010ac4a2010a44a201, 0xac4c20109c4c2010bd8a2010b50a201, 0xa4a220109ca22010bd8c2010b50c201, 0xac883010bda82010bda62010aca2201, 0xbd083010b5083010bcc83010b4c8301, 0xb1ca3010a9ca301091ca3010bd88301, 0xbd8a3010bcca3010b4ca3010b9ca301, 0xbd8e3010ac8e3010ac4e3010a44e301, 0xbda63010aca23010a4a230109ca2301, 0xb20c4010aa0c4010920c4010bda8301, 0xbd8c4010bccc4010b4cc4010ba0c401, 0xbd904010ac904010a49040109c90401, 0x924e50108a4e5010bda84010bda6401, 0xb4ce5010ba4e5010b24e5010aa4e501, 0xa45250109c525010bd8e5010bcce501, 0xac925010a49250109c925010ac52501, 0xbd125010b5125010bcd25010b4d2501, 0xaca25010a4a250109ca25010bd92501, 0x925060108a506010bda85010bda6501, 0xb4d06010ba506010b2506010aa50601, 0xa45260109c526010bd906010bcd0601, 0xb5126010bcd26010b4d26010ac52601, 0xa4a260109ca26010bd926010bd12601, 0x8a507010bda86010bda66010aca2601, 0xba507010b2507010aa5070109250701, 0xbd107010bcd07010b4d07010ac90701, 0xbcd27010b4d27010ac927010bd90701, 0xaca27010a4a270109ca27010bd92701, 0xa49280109c928010bda87010bda6701, 0xaca28010a4a280109ca28010ac92801, 0xa4a290109ca29010bda88010bda6801, 0x40bda89010bda69010aca2901, 0x4400000034000000240000000c, 0x840000006c000000640000005c, 0xcc000000bc000000a400000094, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x334000001a40000019c00000184, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5ec000005dc000005d4000005bc, 0x69c0000068400000674000005fc, 0x89400000774000006c4000006bc, 0x8dc000008c4000008a40000089c, 0x994000009140000090c000008ec, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xc1c00000c0400000bec00000bd4, 0xdd400000cdc00000cd400000c2c, 0xefc00000ef400000dec00000de4]
private def c_8_0 : List Nat := [0x6e3626a0c9a1b266244ea78009d4f27c649d003c9e6f433b6000699821e2f1644014f06c302243510864361f0e6b801aed86c9951200753add866440010e88448610e007e450d269, 0x29c13a1c65891b1134f951484d6c811b811342f1e2521421134ea711601c80400026007331c5322d7500182df2a370006b3b86db2003490466c14f800d33043c5e2d316bacdc055, 0x882253a9e1a446248843acc0a700e32c48d889a7ca8a40d935b2046e0447c80603c1c4f1558588c73468b9000014164dcbc0b38800699845e2d0c86c3a1f1044a786911892210eb3, 0x44a753c3488c4910b3029c038cb12362269f6c811b8111f151484d0da0174d377b5450165e3c4b028002744873420a03af155a345e4a478a000d56013daa0034cc22f16864361d0f, 0x59814e0287ecca66fe9a3fe6a1a1132c500034cc22f164f0d1108759814e09d864361d0f8844513120e32c48d889a7db204142518ac60db69b64f14000d33043c5e2d0c86c3a1f10, 0x8bc596cee768cd5aae1fa3c0069144c26242404c93a8d001a4843e225010e12a18b0e1051a1b644af7ebfa4724a2496092681c020280003ddf0f9340f800699821e2f16444c53c34, 0x4aa3c0028984c51e9f990a91e0034cc22f164ec321a1c872261f104f800d33043a211e04468a22f163c2953c12060a9909d2fb65b4db19b158c4f47802803e438493c0034a35af30, 0x8b23c98897fabd3ad919a049c2843849766f4f10436ca11b60aa88590f51ad7042a57417239cd56270400178f12c2e80045253bd56672c09dc86e49820100034bf5fcaf00235ae8f, 0x5e3502e734209c5e1d55a411c4a23800d3308bc591e4c44bfd5e9d6c8ccde28469b13c410db284688590f49c87092ed02084811d54ef38820000d129c4e200098b4e247001a66117, 0x199bc508d36278821b6508d10b21e9390e12041708ebc6905cd073423504e2e0f2ad1c902502000699845e2c8f26225feaf4eb64666f14234d89e2086d9423442c87a4e43848b84f, 0x78a04b213002343c4516a383c00144c10e8d360497ef006929565913af0dc170f001528e1283400699845e2c8f6c1551ad74c9c826067838c1a06001a661178b23c98897fabd3ad9, 0x2a09d64f11803400ee76998100034cc22f1647931feaf4ea249c2843a34d8124f221b233209bd641b1eb2846085e9fc0c1e5503426bf0bbc5564603000b2275e1b82e17001a026bc, 0x63600c00030a26131990a81a0034a3d1b3043c5e2c6c03294aa0c6c0180069144c10e8d360491ed78bc59104c7fabd3a0602270109a0683046e503000d28f46b5e61178b360aae5, 0x598f02edc159acde330b800d2061daa1b25d4485c000634c2d0e6d4e8b1007852831bad864014aa0d020edb213001a56cee768cd5aae1f83400698bcc22c8746a3c0c0d4f9e14a55, 0x1680184c362170500059b8044576c09c0069030f04a00099e14a226c4d81887118000c694ec2cda8709b2c48d82aacc787802b742e117d3ed821e1984c00ad571143c00031a59655, 0xa021e86804ed11fafe1e3fc68950d0b90c82258b800694ebf5fcff088b816212a2898ac64a010ba926d36c022e00329be5d170000c69118f027369bcfa7b389ccfe793a154ec4e28, 0x1b0e8aeab370022a6d944a90f2b68cb0a52d37cb83e219786cb2e5773b56c662db78dc002f98d365900339caf67a98ccede23800d2068c114004918a307a00030b85c00349087c44, 0xea58fe0062b18b87300369b665328000c6e431c800698a9b5fafe8040604281e1b962b93f10966e01b15d444d378a5d26364841147137000300745bb41271001a4506e212cdc05b, 0x23800e6b65925022304124c142e0001a082d0001a06230004c462516889c080155007c9e439105c3d1445972458cc6912d123884e411059949a73590e8b2ab3fb34b0264b04c0050, 0x1b8007c89098713aaf7f8a09d2743934e6c5631f9722e2397ce49b188f15aae1b8b800694ea484e3c440f0012743a24261c4eabdfe28270f8e67e5c8b812824f0284e72001a40c3b, 0x5010e3e45044cc096f03d945d68bfd067c2819800df773b41e666f19800382829902000483dc27f0049d0e2e239dc083e08a24261c4eabdfe28271cce4c15ca6c623c001a40d1d, 0x202981c0034b7936821d810ee82003956c5a41000a4595b1980140a1d101cb15c9981c00a021c7c714504412b26f950cc0034d028744a0d09fafe33060e28b6f03c1cf51116ce00e, 0x9013a51291111ceea405812423c3f9f9085a70aacc881700396a3d202b41c0034d010e3ea1d04a695598b040124ebf6840ea2069fc6a114a1ff2a95cb25b2e9799904081da056a62, 0x448713aaf7f8a22c458cc706f1f900f8e4083019242d142028788a458607800040284a116f9581eab1e1e82807738f000462039c78001749d0e13448713aaf7f8a22c458cc706f1f, 0x4484c389d57bfc504e3b8604093398e46a8c170024e841e8613c180049d08d10c1f106530ab41804f0c000fa852794c01274234430143ea157ccf27860008a458607a000749d0e13, 0x33000222e3b8f00069208b801279404d121c4eca55eff80404462d140890e3e070f05c115937cac664db84400f42038006085381dced84c20a6441aab55c3f330020d0729800782e, 0x33134f4ca7d3ec1e686483c002e089c9ba7a001ed580b39001829414998006639b0562290b1bc2c0026999f4fb2d0788e660037cb4567096800df7d3ecb46858968002e1e1ddcc16, 0x6800340f4ec2cda1c4393166801603590470b1dd480b068000c5d0b0000c5e07800272744ca0389d57ca5fe22141381c2a139801e203226c1c0012abdfe2893a1d12840b0287a09, 0x4a9322b1622c663487368a01c1309320ae1a2b02cde290cac8ee470d001caac238680069211b0f02a4ec2e190d368b03887873221e24390cc82b21dc411213001a4840e0004c1c0d, 0x368ad0e27640304e00348d0987813800d23412001b4db30888000d4483d2a4c14454db1643916331a8d8de3d200d380aea29087008200d0008e163b880000d4e3a4521c00035120f, 0xd2244027129e14a034381418dd6c288242a1610d64341a8a09600348cc680006a44ee19160013a6d0b8a800060180c000d0d2252a9c773b44419859b4484b52ac84e27002253b0b, 0x6f16c2c0093820c6c942040128a38868000d44868965d4a89c8e160129150870589144281b008000601008004b0d2244a785280d0e0506375441208b59f4fb0b07964341a8a0ba00, 0x4e37c425d0003404870e2547c0e09a9418276c010aa9c773b4506d1113452b2258001a024ab2c2c111f09c089c773b438224e86c38006eac0ae270003596956b3e9f6e93405834b1, 0x70aac34490d000491622c6634d05c0bcf8312d8e8a2a31780280b93f2dc2831001a48540a0a013b421f1110e122e1fa2cb98c126328c8d0c42ad027b3d0614178002a2f3a054000d, 0x1d1f8120006a1c084709a54491622c66346da1d1042a40abd9ea670d18c12840a801009b6f07c92a30d0001a870204d2a248b116331a400bc345b3f2e412154d854000d4a8905057, 0x6c154da0e4e2448e0600008422965174be0e00034480e400a0da9e1b2187a750c81908490fa300c00031b80c0006a1d2a1c258482278098910044a19b6885d0205542a01926d1809, 0x2a8a22c458cc6a38378fc801c473b97e42130aa11a21070868f21403ba00e0020119d01a000083e590a8010e0c462ac3e104204c000d4e1ac8e0e0003412874a818f0a5062782427, 0x6c154506d8b2bc8b19148fa342b80404462d03821dced1104c3e9b8542610531b10d5aae1f81c008706360ab1622c64da298d211a2101828d26481d2b55c4a098001a0243a5418d8, 0x429ca0625a02000401c2d01000030954a7801a1c18d82a840b67e038001a95034566c242aa940c0006a5412066581cf03d121f8505b1d15c6cab030001a02048380c1665a1d2a0c, 0x12a94f00343831b0550281dc20a3f020d4763287ca46f040000c25529e0068706360aa0503b84147e3682108c9100b0903959020000612a94f00343831b0550281dc20a3f194a463, 0x43a9418056e849acfa7d9483c761c824000612a94f003438300a1005384100003094f00343a9418056e849b05503b84147e04045acfa7d824d0070016d92de78948c611590240006, 0x3094f003049f80e87528300add093e9f6c10f0d026000101ce60612a94f003438300add048441c4d329dcec39048000c253c00d0ea506015ba126c0a12417070000e7303094f003, 0x11bc569d578a68003141392a7039980fcb9050c136050003402ff079312a03000340406129e14a034381418dd6c0480e08049f82611150395eff160d130c563065b4db008040008, 0x1481400020281c063457b653a0500008020d028a22a6d271350eaf4a9dc780f3010d8f000c404c82316c153606108c162de03a5cb0506601c001d133300e0006a854032030001a01, 0x3001c24fa7db043c472d190148403800040d00abc0715141392a0f944a4c0253821c0a3e6e81c186f590848eac03800d2876eac01856560cc83166fc5c7607000080a3e17364d69d, 0x859b40e6c43821221b6502db0545902408126e82000087d3ed821e1202400471a2c8100006894489503800040503a76166d6c91c68b2028001a02008155e03144549c874a9c04a0f, 0x94c04462d8281c8e354a2c822291f01000010680808af01c54504e4a83e512912a4436215201c000d008080b0b36a1c0e08088f85c9156ab836a405b74c004773b47e04000340405, 0x402c066405210140001c540600048041e0b000201a7004000100d4a8240008008089c080000c50080002006030001d5e08000113a07000081a01028115e03144549c874a83e5100, 0x10001c065201c0002038184206000148e0e000080a05000181a0503885be11148f80a0001a1c1a000301e52060002c072803000040601000140400a6c0400048080260008000209, 0x1004060808004000400829c2010000c1a0806010000e0300d5803000244a0300008060b420080007028100415]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 946323 642848 autsM_0 autsA_0 autsB_8 specs_8 [] 9 9 511 63 235 46 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 642848 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_0 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5],[1,0,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 249632) = true := by decide
private def ptags_9 : List Nat := [0x5e4710005a4710005a27101001b38b, 0x5aa71000568710005e671000566710, 0x526810005e4810005a4810005a2810, 0x5a2910005aa81000568810005e6810, 0x56691000526910005e4910005a4910, 0x569310005aa91000568910005e6910, 0x5e4618005a4618005e2618005a2618, 0x5aa618005686180056661800526618, 0x5e4818005a4818005e2818005a2818, 0x5aa81800568818005e681800566818, 0x5e4918005a4918005e2918005a2918, 0x5aa91800568918005e691800526918, 0x5a4520005e2520005a252000569318, 0x5e2720005a2720005aa520005e4520, 0x5aa720005e672000526720005a4720, 0x5e4920005a4920005e2920005a2920, 0x5a2628005aa9200056892000526920, 0x526628005e4628005a4628005e2628, 0x5a2828005aa6280056862800566628, 0x566828005e4828005a4828005e2828, 0x569328005aa82800568828005e6828, 0x5e4730005a4730005e2730005a2730, 0x5aa73000568730005e673000526730, 0x569348005693400056933800569330, 0x89462010b9062010b10620108906201, 0x9c462010b9462010b14620109946201, 0xbd862010bd462010ac462010a446201, 0xbd482010b9882010b18820108988201, 0xb4ca2010ac4a2010a44a20109c4a201, 0x9c4c2010bd8a2010bd4a2010b50a201, 0xbd8c2010bd4c2010ac4c2010a44c201, 0xbda82010aca22010a4a220109ca2201, 0xb5083010b4c83010ac8830109c88301, 0xb1ca301091ca3010bd883010bd48301, 0xbd8a3010b50a3010b4ca3010b9ca301, 0x9c8e3010ac4e3010a44e30109c4e301, 0xbd8e3010bd4e3010b4ce3010ac8e301, 0xbda83010aca23010a4a230109ca2301, 0xbd4c4010ba0c4010b20c4010920c401, 0xb4d04010ac904010a4904010bd8c401, 0xbda84010bd904010bd504010b510401, 0xaa4e50109a4e5010924e50108a4e501, 0xb4ce5010ac8e5010ba4e5010b24e501, 0xa45250109c525010bd8e5010bd4e501, 0xac925010a49250109c925010ac52501, 0xbd925010bd525010b5125010b4d2501, 0xbda85010aca25010a4a250109ca2501, 0xba506010b2506010aa5060109250601, 0xa45260109c526010bd906010b4d0601, 0xb5126010b4d26010ac926010ac52601, 0xa4a260109ca26010bd926010bd52601, 0xb250701092507010bda86010aca2601, 0xb4d07010ac9070109c907010ba50701, 0xbd527010b4d27010bd907010b510701, 0xaca27010a4a270109ca27010bd92701, 0xac928010a49280109c928010bda8701, 0x9ca28010bd928010bd528010b4d2801, 0x9ca29010bda88010aca28010a4a2801, 0x40bda89010aca29010a4a2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0xa400000094000000840000006c, 0xf4000000e4000000cc000000bc, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x55400000334000001d4000001c4, 0x594000005740000056c00000564, 0x5dc000005bc000005ac0000059c, 0x89400000774000005fc000005ec, 0x9ac000009a4000009940000089c, 0x9f4000009e4000009cc000009b4, 0xcc400000bb400000abc00000ab4, 0xd0c00000cfc00000ce400000cd4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xefc00000ef400000e64]
private def c_9_0 : List Nat := [0x24030009511bf4502f4f9a484164f1e8181e3403000cb66334bacb00369b6dc2f25800973fa5400954b0c4fe00743a5d4603f000fa7e3f860fa0085c3e6a0085c3a68007642cc30b, 0x75ad9901e1f0e4f0152e9bc380c0018cce332e800ba483d1d02839003216cc75a9203c004abf4c861191f4fc3d548dd2c03333f9ff0080c09961b5f88c726063ad5bc0c35058ea79, 0x3878007e7e9847a64192a46e7d4b00ccc957f3fe01018132c36bf11831c028478f0d4eb6f8787c0e42a005c153405400fd32184647d3f0f552374b00ccc957f3fe01018132c360c, 0x3f4fa9532184480b2e85400fd32185fcff80404fa953f0f464a91ba5a04036599836bf11831c0283523c2a1e170b58eb56f074a0ce5a16038474483000fd469a00a2e003f51c69, 0x81054782334a8c7c8500345463834801fa7d310e478007f3fcc26480406050382875340a0f1320e888442406cf088b8243e31c285839002e1944517001c8e57317c3c0022155101d, 0x3ea54c8613f111968d0d9191ca65923d6cd00e05d684b5f324a03e6f28c48a60021928385b000ae033723c00fd3e990144c0f23800623706d1a00063f4c8617f3fe01014a9f996bd, 0x473219000063f4fa0a07b3d7ae04785d52c800031fa6430bf9ff0080a5596bd810554cc80e95446a36b0e14c00063f4fa9a370281ecf5eb811e1754b20000c53268dc8e5300018fd, 0x4a8557a8d7e9f59e8f320789a6a0d8e5107a2312d6876178353068131a0000c7e9f52a64309f94c8d64269981b0ab3dbc8f682202e46702c968505300146331f1a554c04b1619800, 0x809f94c6a5933598a3658fa04695300018fd3ea559abd0508cc4cd00031fa7d4aa34148e67a3d10a9140c1c0cd003f54c6a061f52a1567af5bc8f469a1348e442a45030702c8000c, 0x50a90be3e6a2a8762d00281062d132605a005318018957e990c27e3533534b26606c2a687028082a14209cd0000633534fd32185fcff8040596c68107440b200031fa6430bf9ff00, 0xf33dbe4d47a21a046598982ee05a1481800441f4f44b3b01128dd56979a89213098000c4aa151afd64334d43b001a14c60063f4fa9532184fc8d64269981b0a8799ee026a3c5a41, 0x20801d87d4b46e431c8ec8a3d1f90130cc88018ec00b95d2eca839004322f1a130745a000ca68dc210bc8cfa2600065340a108782e003f3f4c2644a9f41885468b4769a6606c2a39, 0x1c2a88e354c8d400371eb65945620801d812150f8c640003b1daee783c9e8f5263d8cc880500d9e111704882872e868449b670cc80bc4c804100f69804007b3b00402007b8b08063, 0x87a643cbd880d222b62006844c000801d87d008e61b0f884449852150f90c631ba21284e0233c0200263b08262050799e035b06844c02900002397610082620504594350d2189800, 0x3300cd2224c2310c4f1c33c22eb6c24c5e52003b0543e430a8011704170f44c003b0aa1d440e6184600b407a625b044342a5eb00164f37aa8703b003b0fa3b009543a881cc348c4e, 0x763b5dc7e17a5a368f8e221de4429000fa0c3f0985e968d80e3888220ec00ec76bb876cb77bc5e6397a118cc88018dc982a290299e1175ae08ec0112610c386c24c5e2f003b11037, 0x22b3d122c2280197178c1b4fa763225c368d4d274141c67974247b0046442a31118c240b679d8009a101a4d038521d8d00075ae08ec94e108ec005536060eb303856a5134000fa0c, 0x4e82838cf2e84848004b114aa200d911522b1831848004b1ec2e550cbf4c2644b9f4881b548ad7a2351890165d0b800f69a3720c4217919f42e003dbf4c89722a0c00964d2744656, 0x8b9b46e7d8c32ddb1977085ded01c8f6552c96cba5f30988482280319bc4447739dc1c3621ac44800382881c0e0005c4d178c1f4ec170005dfa243e85c00fd32184fe246586d1a9a, 0x3f0f82e1700268187e3e8ed96521206c527a68080065c48890007d4d031d8ed771f8a41b14899a0ef01820729648918d03e0b89000174b45cda371219064a91ea54567e0b8012c17, 0x4800187e0b8905462763b5dccb8bc61de7d8cc34150e67a3d6c2268b00b03b0009843178c4644800063b1daee3f2685a7d1218852266832dde8f1ca599e460b9a5704f0b80018ec, 0x228843c17760c89c39290007617063b1daee00b2e30ef8c8e61af179c39ea377b220684e7bbe19efc7cbedf4450005c18ec8646a46321b885103b000302e24310ec02090b8001324, 0x22802190d9a4d621113e9904c0117a687600061002e003f031d8171e8ed7ed01ba5a351b2b9f638cb018c8326606000fc0c7605c7a3b2288633258c49a4e52548de37288e0ec000c, 0xd048da56613389abc3810c60820d0016ec9251c000d657134da0085bb5dcef2e9f0341a000306e968d4861c7d8680c646622afc7a2b91254a4008d43a1a962bb2c33027f3fe0300, 0x7b3dc22882b315626d561c1bad82f17800ac3a018e00085ca61aa587c422254249d560c33c04cda00060fc863041158010b06149a03d949f42332950fc648815a55db2b99bb9de19, 0x36800190b0d0e4a4d01eca61aa587c4222cb2f118fa121fcc8c93376bb9e2f37abd9eed66eaa844474a338acc56c16cb6000642c7b293e8487ea59919266ed774361f1088bc5e6f5, 0xd1787e3d52ca6646499bb5dd0d87c4222f179bd5ecf73eac46c82369c0be5012b9cca0d068021652680f434b194c354b0f884458a5b1cb2cbc466a3040c49389c0000c093893e0b, 0x4101016c05117da8c12d010002205a613e2705802160c293407e3d0d2965332324cddaee86c3e211178bcdeaf67b83486822b1f4b60473b54440b4c2786281480e808000642ca4d0, 0x5802168065888c667360e08e4f6e9f1f80b489ac0e070002c400b000a460c505800190b293407e3d0d2965332324cddaee86c3e211178bcdeaf67bb2c727d091788c5b1c0348656, 0x85830a4d01e8fe53323e8443439324354aed99c3ddd1088b2de2f37abd9eef87cbe9f60403b9c1604000321652680f6527d08811001a86a961f1088b2c72d61c1bc1c47219dd6236, 0x3c83428af619204e00860602c713c2c1884812800405c48880010b3486800b1618501c00861e4e4713c1201a00858dc1600864366935881f4c9110b8ec0807008640e00859040e00, 0xd8a440b875ad48e6064868000d861e4e4cb1c918c9188cc36687d2a1201c171788436290d09d704f28815a4050042c18d002430fb0d87268aacb47a44724632080d07a203144a72, 0x6184c6e002507d161f0042e26300006c40200042ddc270042dda1a00430e479029ccf44a028001b0c3c9ca1b34059f5968f028695e1462ac49405000e48d0c86cd0167d479902e2f, 0x3eb2d1e642e08092a817894300002b2c72468643668648c464342778bcdeaf6059f51f35881ccf45c100be24308a4562cf74887d88312a1c55e130f801163718925143100430f0b0, 0x5784c26002a1246e1f002c1884a0c00218723c9281e0007821a6080003022110032e190d9a1f4c839230143e181005c5e295c3ac8e1664814002562880010c0287c307838c36680b, 0x864366864058144c5500a680a0086436680b3e99072cb8c23e32054d1b8480a08820e67a0784c2eca758603e535221844e2511080a00858d43e00652e08e18000603e13098021871, 0x58894e479068501caf240380005861900f188c81042881c938681f65918fa1710329b2eb23adcc0d7639685e00858f44000020d8a69f0f802187303ac44a723c834280e579203000, 0x1c814301f5491a187d3205dd6730b1800cc7030000e058643668723c83490a72cb7452062d1bc0c00858e0520007430fa64088a4c41f00430c8078c4640a3902085104e1a07ce62f, 0x390341e543d2bc280d000180f0c09894f42500430c8078c4641d0d9a015a0240b0880ca929af9c40f1504c300085ad82c0003b2c0b0c3e99072180b87d5246650188eb7030000ecb, 0x1583400050d4cc4eef030100221038000a1a13bbc4c62030000e060287c1ac50784c0a000303a186403c62320586cd0fad054890a616110601a176cbac52a4511080a000301e1825, 0x188dc197ebf9fe613211200a98095604130042e02110042e00100004c1a0d00080200f030352a0d0004c22103e8400129991f422074a8341e1300014c4660703c010b19038000c, 0xc8ba46173e818000506bf52afe7f9f42011098101c235487816960a40996160903030630a002163e0c000182c060001812090001a055c3289a5868858010b22850000d09a359613, 0x711081000858cc160002830240703802165d038000a0d0203812a93e82c0696020001a05034a664074abf9fe13080101c1111aa43c0b83c0a0906030000a0d0a0680c2702039de21, 0x47268881b65808000503010342613bbc10000681952088d0080400068155206021f4069604268aacb7786d2a1a13820000d02aa40c7d01810480a4a878106a1401dd6b80593548a2, 0x6e0789aaa14a910c1c64a7084080000408021e00c001a00804000513bbc0201000340c0402808029a0e8b52c7d01b400200030080209008000c0402000040f030000a06020081095, 0x381c00014a838000c3e83000017e830000365824000104020000d010100afd4a8f0fa0765821700b430718015268781000068180a02023f4fa9503bac78cb47269a0e325930ae15, 0x800020505804000303b00060000814064d01800061e018000606060280600008340eb80080006010323802000200c0c01040240a0706a69a0e32615c2aab0f1189ab801800180e, 0xc0209070700200008100486]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 946323 249632 autsM_0 autsA_0 autsB_9 specs_9 [] 9 9 511 63 232 43 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 249632 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_0 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 513456) = true := by decide
private def ptags_10 : List Nat := [0x526710005e47100056471000524710, 0x524810005e2810005aa710005e6710, 0x5a68100056681000526810005e4810, 0x5e49100056491000524910005e6810, 0x5e6910005a69100056691000526910, 0x5ab310005e9310005e9210005aa910, 0x56461800524618005e2618005a2618, 0x5a66180056661800526618005e4618, 0x564818005e2818005a2818005e6618, 0x5e6818005a681800566818005e4818, 0x56491800524918005e2918005a2918, 0x5a69180056691800526918005e4918, 0x5e9318005e9218005e8918005e6918, 0x524520005e2520005a2520005ab318, 0x5e8520005e6520005e452000564520, 0x56472000524720005e2720005a2720, 0x5e2920005a292000566720005e4720, 0x5e9220005e49200056492000524920, 0x524628005e2628005a2628005ab320, 0x56662800526628005e462800564628, 0x5a2828005aa628005e8628005e6628, 0x5e48280056482800524828005e2828, 0x5e6828005a68280056682800526828, 0x5ab328005e9328005e9228005e8828, 0x56473000524730005e2730005a2730, 0x5e9230005e673000566730005e4730, 0x5e9338005e9238005ab330005e9330, 0x5e9248005ab340005e9340005e9240, 0x910620108906201005ab348005e9348, 0x89462010b9062010b1062010a106201, 0x94462010b9462010b14620109146201, 0xb5062010b4862010a44620109c46201, 0x998820109188201089882010bd86201, 0xb4882010b9882010b1882010a188201, 0x9c4a2010944a2010bd882010b508201, 0xbd4a2010b50a2010b48a2010a44a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd4c2010b50c2010b48c2010ac4c201, 0xb5083010b4883010ad2220109ca2201, 0x99ca301091ca3010bd883010bd48301, 0xb50a3010b48a3010b9ca3010a9ca301, 0xa44e3010944e3010bd8a3010bd4a301, 0x9ca23010bd8e3010b48e30109c8e301, 0xa20c40109a0c4010920c4010ad22301, 0xb50c4010b48c4010ba0c4010b20c401, 0xbd504010b5104010b4904010bd8c401, 0xb24e50109a4e5010924e5010bd90401, 0xb50e5010b48e50109c8e5010ba4e501, 0xb5125010b4925010a4525010bd8e501, 0xad2250109ca25010bd925010bd52501, 0xa25060109a506010925060108a50601, 0xa45060109c506010ba506010b250601, 0xbd906010bd506010b5106010b490601, 0xac526010a45260109c5260109452601, 0xbd926010bd526010b5126010b492601, 0x925070108a507010ad2260109ca2601, 0xba507010b2507010a25070109a50701, 0xb5107010ad107010b49070109c90701, 0x945280109ca27010ad127010bd50701, 0xbd928010ac528010a45280109c52801, 0xad2290109ca29010ad2280109ca2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0xcc000000c4000000bc000000a4, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x56400000554000001d4000001cc, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x7bc000007ac0000079400000784, 0x80c000007f4000007e4000007cc, 0x8ac00000894000008340000082c, 0x904000008f4000008dc000008bc, 0x9ac000009a40000099400000914, 0xacc00000ac400000abc00000ab4, 0xb1400000af400000aec00000adc, 0xbc400000bb400000b3400000b2c, 0xcec00000cdc00000cd400000bcc, 0xd4400000d2c00000d1400000cfc, 0xdd400000d8400000d7c00000d64, 0xe0c00000df400000dec00000de4, 0xe5c00000e4c00000e3c00000e24, 0xe7c00000e7400000e6c00000e64, 0xefc00000ef400000e9400000e8c, 0xf3400000f2c00000f1c00000f04, 0xf5c00000f4c00000f4400000f3c, 0xf9c00000f7c00000f7400000f64, 0xfdc00000fc400000fbc00000fb4, 0xfec]
private def c_10_0 : List Nat := [0x1d500163b92f48262439040010238b4ef54003d5ecf7a958df2fba9002a151a93d5ecf78c46a371c7d3f2a400251506cb158801eb60a955aa755aa54c0055b90dd65720058c9772, 0x235c4ea1239269781130b11b44c20801e875389d400bd32b6d8a4d3a801868e099180041380b48ef4230b13a41005caa0415e85cc4054d3381ae1093d08a2b3a9040172acd5082bd, 0x4c9d5447b530f8c4170cad5343d0c2fcf49620801227a0b8651e97261e80023168699c7500566b6460058ec967b45a6d5527f3fe00b1a857ea353ac5aed972aa264836d79dbadf70, 0x18f8c49faeac8ea09af2b8ea00a81d5e80f4d058f6900d1353075001c01cbd4d1881edb62934ea003ca642e9a0c1fcf4194b1180163b259ed0b1a857ea369b554eb17220d708d5a, 0xb11040150a8d7ec764b3da2e569b554eb0b120918f691118690ece1f304c23d6a08936a32411d689cacbcc649909b11b24c19002a15fa8d4eb0463ad648c00a857ea353ac56820bd, 0x1f0717ad84c0c4247d23800ee870e85c00160ba642c00a8251347e23bcdaa1b560785c937a0485c00a81f9349423ab0f81e07b59e82e23802a02b0dbd1240f238021f0d23001eb61, 0x540e67b2387c662d569f97a2c1f3d02e0e4911c0150561f068ad3f039e80f17a55ac1f0f800f75039bcdaa47560c468bd568f85e876c314ca4d4f91c00d5799eea0731985c3aad, 0x7331b40a21a1826e102199d413000dc7c445e8b8015088d7c644139c22130a859185c16238dd0e770f85dbad5491a41cd70f80090ad17541581f10bcd262f08bd03e00198d15848, 0x3018004856c1ce61f4385c08b13112d22c15e9847a2d59b284a245c3a480065d24072060041c907e569cdba9234885bc7d3504d94d91202086cc69218220c70810cce702000d42c, 0x18080060965b984e0c003391e890980c120f5fb6d8a3826ab858000b268181b4284532184784c18004423870130000c12e0088002c9a6502532830c2391e891c030001f839cc5c77, 0x3125036696e83000104c8141a1470840001008840010703058fc3351031281b6ea48d21e01b38fa0902835ca0c0041c0c163f0cd449a0f9cc5cb1312998cce21ad4c20c16060fa99, 0x2a8a1963117af58a6526a7c400083858fc941a079ba93342c8aa0906a88060572850007c8b030001f839cc5c060b1f818555912d281b34b740c00838182c7e1987ce62e5103020b2, 0x439dc34140007e0f08849ce150b17019587c0645224460a21cee212437526ad340d5bc201613946541b2e40c001a9dd0e2113994c8bd748c44ccb160013eaa268f5208a0c09c0021, 0x6e0b05e990883c58000681424e117801b6c5298b0001914b70400003c883e008ba2c0e000f819eaf67b8b9f0b10a08164232a81d4ca20c8a420dc03001eaf67bbe0344b312884000, 0x8338064000345e30787ac6a371c1608c54ce180022f183c3d6351b8e4763f200f8b0bcc8468590e3e220e9c8202c2ad02ae30935b8db4c05458007a9ed44161f2696410102794c43, 0x1a0022e164a2340ec70480c9e9306815ca360033a2e787a8c80ec72f971908d300590e3b57941b69807b0c86290a9d868006745cb05e642342c871d40202ae3a4089b046da620a0f, 0x2393d9c32119ec2c8d4a1306000381c5e64f0035d844c23801252e1b0022e787a8d0882a43ac82c1046a88bc5f638d001173c33846343da882c8d4a0d898dd4913c1203460340ae5, 0xb2f520c83d8f8ca1d07264e818138e11422580f4ace6070001d59070022f66ab91c1c94469301c000345e30787ac6a36f67b8c1f5257e499fd277fca4691e9547e57219607e5a36, 0x8b9e1ea682737928163d88c541d720f8ca3213a4c42675489c002a1188852f0190000d173c3d64b2693ca461188d46ebf518f4a883538fcaecb5890cb03f2d1b1a09c476f2509e4d, 0x7f8c04edd4940cd2de4a05864343d8545427001a8f6bd108f8cea0282418a0f6c90c2a8a0a80060068b9e0a23a3b8a86834000c00d173c08c42e45019c6800804060432000386006, 0x1801a2e787a8384e0763854d0940b074f677288f8883b722bcb8070001a2e78180384e0763854462a0eb913e650e801eadd34945bc940b1ec2a2a0a8001c068b9e1eaf67bbe9f8fe, 0xa02527e169e9de7821022b01c00034da18073c42212738542c0e00034da6ef59c1546e4b5901c00068bc60f0f58d46c60078e068c51d5147e401f2f1391a160a11074e4571600c00, 0xa042a7f0b9ec3a791089450181502921507e00859d687361117a01004d8f6a20b00cfc94758780a7d02801ba6902250f6160a8000d36a14e40f25a0a09bb198c4a0aa3793aca4c69, 0x5306444296681c00069b4e66e0e00c300af59c4e962155306444296680400069b4e618059d08c541a67054007884424e70a85814000e034da853992d0504dd49466312893c9a1109, 0x240dc88a85e9acd8eb008000d36070580e828cc60f6771b85400069b01e4a828cc625127934e68541a04fe7b3c02c3a21128a030027e4a06c1c00034da73378601c2a057ace274b1, 0x2b07400010ab268a2e221217aa8359b1d619000040d440a8000206a303800067a9cc0e0000d0c0c00034da73420081e4b4141466312893c9a80059fc3a7b109e44a280c070582a17, 0x426506405d0e5201848a589408000568a1a0d000020e034fa7a19a38ba77390c8000c010c814910c232b47c2e89af62a4f063d1dc2d79bb0e4251207494da6c9a038d30c80186c4, 0x3f2b0f8219ab3d2668053401400030050e1a241f95a05861897a08560846a31658a04cb8793a414842490972bb2d9654808000040c870d01618625e920fcad0b8b59425122e1e4e9, 0x8d0519d1b1f4757b1f9007cbc581d321e2ae26970dc98463c81604000206e870212c08000c82010000401010000081192040001802870d4be6131994ce680a0b8100800030043448, 0x4460f08d8cd147c2c5114878850500008060b0200007020200800038181c153d9dc6f183c4668b478d0f858448db923b1f9007c9c581d2b81000008181c1502460f119a2d1c541a, 0x981e0fcb298cca67340586d581e67a4c1a0b000181094341a5ba14000100c010401c153e1bcf5443e6fce676053f4325e94984c665339a02c367c5380c14000324a6a0b000182a07, 0x131bd3a495a985cce83186c000803268320007050140ba38582e0003818033e9ebda76f79cbe5fafb0b000100603828171846c64586251178bec70a0002a080081808c997d152814, 0x8621438b20ea64309730929788f2184c260004010020742825e26e791bda46171b99d0431fad83a000502c966251070000803010020a342c816053f43036ac3e07812f1069b908f2, 0x20281613a3d21be1ba487294b2a5d329b4e060269e0c000380c040c82003476f82816052344e2a0c0e2c9321806a5ddaf1250491c8f7797848575283000060c8200e0a058580a1b, 0xa030140908bc55c0f069b98a7d790e44c9d0780010060206402a20805cfc120480c22f14f83cdc2b62bc9c45a362f8260003064280c0502d32120c048008e4b12824000701c0c01, 0x3f030165e2ebc8240978ab8200d379f5a21e13185089d733a0923f5b844000404004128566075d845080000c040c80544100983d320d17bc58a6d2bbc81e000c8100c0109a882017, 0x9025e2ae069b8207d790784c6f42275a249309296ec0730fc02000201802190505038b20785c180b2c3c55c0d371f532f2131bd3ad11c98542e6010080008008100c0a0a0716417, 0x1414020b038000b063381a0001004340c00008020a1502c00020751c1400010568a05000041006241f804000302816170280618010002008060085cfc1406028161c5903c2202, 0x922b806000882d7a110003c1c5e088001c06042341c00038383e0f0001c14059001c000f038423e070003c0a0a8e83c000f0303a360f000400e0f8d03c000f03c6420000701a300f, 0xa02008cc020002008067f010000808012000a00058280a020608004000206430040000c0c99020000a0d050400e04088381e090ec8c064c]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 946323 513456 autsM_0 autsA_0 autsB_10 specs_10 [] 9 9 511 63 179 54 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 513456 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_0 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,1,3,2,5,4,6]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 113568) = true := by decide
private def ptags_11 : List Nat := [0x5e4710005a471000564710005e2710, 0x5e4810005a481000564810005a8710, 0x568810005a68100056681000526810, 0x5e4910005a491000564910005a8810, 0x5a891000568910005a691000566910, 0x564618005e2618005a931000569310, 0x56861800566618005e4618005a4618, 0x5a481800564818005e2818005a8618, 0x568818005a681800566818005e4818, 0x5a491800564918005e2918005a8818, 0x568918005a691800566918005e4918, 0x5e2520005a931800569318005a8918, 0x526520005e4520005a452000564520, 0x564720005e2720005a852000568520, 0x568720005a672000566720005a4720, 0x5a492000564920005e2920005a8720, 0x5a69200056692000526920005e4920, 0x5a932000569320005a892000568920, 0x5e4628005a462800564628005e2628, 0x5a482800564828005e282800568628, 0x5a68280056682800526828005e4828, 0x5e2730005a93280056932800568828, 0x566730005e4730005a473000564730, 0x569330005a873000568730005a6730, 0x5a93400056934000569338005a9330, 0x990620108906201005a934800569348, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620108946201, 0xac462010a44620109c462010b946201, 0xb9882010b1882010a9882010b446201, 0xbcca2010b44a2010ac4a2010a44a201, 0xb44c2010ac4c2010bd8a2010bd4a201, 0xa4a220109ca22010bd8c2010bd4c201, 0xbcc83010a48830109c883010b562201, 0xa9ca301091ca301089ca3010bd48301, 0xa48a30109c8a3010b9ca3010b1ca301, 0xbcce3010a48e3010ac4e3010bd4a301, 0x9ca23010bd8e3010bd4e3010bd0e301, 0x920c4010bdaa3010b5623010a4a2301, 0xbd0c4010bccc4010ba0c4010aa0c401, 0xa49040109c904010bd8c4010bd4c401, 0xaa4e5010a24e5010924e5010bdaa401, 0xbd0e5010bcce5010ba4e5010b24e501, 0xbd525010a49250109c925010b452501, 0xb5625010a4a250109ca25010bd92501, 0xb2506010aa50601092506010bdaa501, 0xbcd26010b4526010b5506010ba50601, 0xbd926010bd526010b5526010bd12601, 0xbdaa6010b5626010a4a260109ca2601, 0xba507010b2507010aa5070109250701, 0xbd507010b5507010bcd07010a490701, 0xb5527010bd127010bcd27010bd90701, 0xbdaa7010b5627010bd927010bd52701, 0xa4a280109ca28010a49280109c92801, 0xbdaa9010b5629010bdaa8010b562801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x1f4000001dc000001c4000001ac, 0x574000005640000055400000204, 0x5bc000005a40000059c00000594, 0x774000005fc000005ec000005d4, 0x9b4000009ac000009a400000994, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xaec00000adc00000ac400000abc, 0xbec00000bd400000bcc00000bc4, 0xdd400000c2c00000c1c00000c04, 0xdfc00000df400000de400000ddc, 0xe2c00000e2400000e0c00000e04, 0xe5c00000e4c00000e3c00000e34, 0xe8c00000e7c00000e6c00000e64, 0xf1c00000f0400000ef400000e94, 0xf4400000f3c00000f3400000f2c, 0xf7400000f6400000f4c]
private def c_11_0 : List Nat := [0x10a61322e10001aeec36a0db0206d020424e3888000984c8bdb0007620d08d7033640e7510261322f6b80108ec41a14e8076c87d30991735c00d76c18cc8d94200106840a8590a83, 0x4c80134ec3a080ce83070a130db6e0407c6c4c00134ec3a081060e140a5b898000bc5c9a1080130996c0b93420003b10620031d03e984c8b83e006bbb0da8310268ea076d0209c71, 0xfa616c197620ce8c501084e4d73699ddaee77bc1aa9908aa0ee80793cde8f57b3ddf0422228df23925351885821001aac5682e0722551b594842210003eec41b15aa020184424d0, 0x1f1b0520076084e4200fb5cda833a26930c55b0083242460298c116c0b57025059dd0138662589cd40d0e588a4250f55cac2b10800042c20a70005b358c8ba252bd5c526c0013420, 0x92b8aeaf162dc142429ce8fea81c29078ac021606e7805801aeec36b35584e56000d4760c4e80020761b588c32c068928e9c80040ec4189c520f141d45200103b0ce836e36c2029, 0x1007daeec3699ddaee77bc106213910852c55b02c30d59c864b47546a64973a3fbc9e6f47abd9eef87ca8c86475ba90480b00109d821390803e6741b156c189c864b4754682c96c7, 0x9cbb106c5018651a4b059cc2c726a8a96ed73699ddaee77bc1e4f37abd9eef87ca8d480d0631cccaf2a95d503a1481194ab2703400813e12452006280818d06b19848004c0a44200, 0x1035cda6776bb9def00c0a96e243fbc9e60d7a03400200fad830ec4182ce6d56280c2c72152dc487f3699ddaee77bc1e4f39d4e4328d25b5c1a477aa8decf97bbe01a000fad84018, 0x3aa1432029c9dd0018794e118f3123512c4a7a0f8721a5192148a0061358caf3283000aa6413848000fbb0ce8362ad8060d3a009a8041b96cf00d003b1061f6280daab6059cc2c72, 0x2d1d51a16259c844b7152b8a85763abc280b000303e215b315d80b3988106744d0540419392327223252e056ae29b19b013068003e215b315d80b39881ae6d33bb5dcef7820daa0d, 0x15909b2da268ac001e28a389a0011a0c0e503d9080023418189e7a1580164b32b15d68230002dba372c0353c080a800d8780b834011c8f03000ec0f880167310b156c0c068627219, 0x28a0d3c4c2b128f4b503141b4500014506c33f92c0c7b6d01cac0005b746e04279e0b6512a80182c23018586510002dba041b8349e008da0c16dd424562d178d056302b8c9080023, 0x25a349a004182dbade6f9589a2b70941c60d72820489e131251c08000c07caa2800016dd6f37dc0e272394464d641407c4d0020c16dd6f37c6e5553055c0e272394a0080f1b0ac00, 0x3482400d65794824005ba756cc51519486d63419022ba4296824c7088009a2a3290dac680482400c557051acaf29134008309a14061463aa4a8140013588c32c068988e0d000325a, 0x5f370325a130f92e6c0214800b60c31434094220c16dd6f37d5c53292a0053a3f9e870e17438dcee6290015cb60c024c6d6110b09a6937914693a34028a4004eadc1211570485845, 0x378d0220008b15060957088c65309151502c26a40d2451a1d8d00a0480004761c2910c472a0016cc508888c6d6329997c5a63aa4a84b4784400b662a0c16dd0c06812636b148ca66, 0x2d07996021c1fc9e1317219283a048010e951e04c00c541b58584534a9028131c0c50a7f3d00c2cd414810240062a0c16dd1118dac54160450a7f01b50083706844000a099a0dc69, 0x3d844c8b80921c5c864a0ec14001b1187aa7090018a396b290583d4a844002231a194848050018a8304adc44632a2a0a66e05214fe0327b50120004ad98a844182c229d0919174da, 0x2616494d45416854a24a0ec24006eb204c3e47278981100375bcdf70140482647138929e05001060b6eb156c520496414041b96cf009002d98a8441b50065a3b8e414c6660791c4e, 0x4713024331f28c2c59011d97e4304801a8d10196854774a0ec2c0011a3898161116494125422054120008d88a1258c568220023898a309068281600311425a23a5d0ea00e850008e, 0x3d2c01c29000295423260a4000b418482c0a5508c98160002dbade6f961c0c30b05800161185800832612cf6b10785800dd080987c6c09001060b6e82108c55b024aad50508c221e, 0x2d0609093743660170dca0941197094d13d0386800501208ea5170017e2c50af13e431600188a15f9844e2a5e8b0002c22a1c540005a0c12126eb79be1614860aa5845b80984a, 0x1b2fc1c27151d8380032999b8390008d06bd678b1884b2f9ed520f16000468325178f4d1070b0002905a0c1212160606c9f170710e4823a9438000c02d0609090a5721e0d8d10c36, 0x5c86c6e551113854bf508fc36000c22c94b5258c9442a0008c444a5a12c64a211000840b4182424295c878380a5508c58331c889781b1a220360005a0c12126e8a43837280b072bc, 0x7a144e000d94416830484884dd1b954b0154f272061c2708df7027e405fb007f87000830e371600f201ad4a2818a2c3800418384e3f42a2d4a0f192c4380005a0c121221374521c, 0xd800160a11b7554c8198791296188e0e0b462c0c1c32813701e7725945ff018006c00424182dba090906ca21c0508df62b7e271faff804060503138390a0307b48120041b45b802, 0x628b072ce5e188b8c94ab104a2d2eb1c2200471312c9b41808b28535310340309b485a1d5e84c009c471312c9b05b747c1244b14b21a098505e860a00016dd0d8987c124b2258a38, 0x4f91038000c8690e931e06c002f0ea185c1a0008c84162612828140020cf4b00705000514e054260041844aa086282000092120c16dd0508df62b7e3f4369c088793696471302813, 0x4283c0a0041844aa0b6e8dc124211851721e4da242c8c2531096193d8681e8749aa46a053c81400830895416dd1b824849b4486c2c4c252442c000db1144c00e1817aa02306c00bc, 0x2ab746e0921379be132c051c013002e4441e2726d12911f8c5b88b1404c000b418202411098140a0041844aa092102dbade6f815c0e12c38d72e60f139ce917422c94c45f92c1cb1, 0x84c52140a85812190f86c38120002c16200c88c80100005b763e0c8ea0c8409088dcaa0809016061328961721e4da247edc1422e043180a46004e7fbedfafc028000a0b418202411, 0x49044001f10ad81800040160a8388419bade83c4a10df89c25c11485024490b864361d0f0203460710f05d720800415e209453b5dc67783bc120082a0e21066ec1e24261f422266c, 0x5382140985c321b0e878101a30388782eb9020000b0541b5c426794c8a492693ca0100002c1506080f88514ed7719c18c577bc1e2113f809a6c32d01400081087d8a0c100143059, 0x5000180b0481011277d41014370083402000282c1326060000a040448c0a000482c0b220280012059082c00086e82400040582001050201000058344106086eb7a0f1184485bf09, 0x2d00d040200010245540b10045a6a008008303a141c060300004066301800030383d8e070004c240c950300012064a42600008281928060001483090001409023edfafc08800031c, 0x92cdc1a30471f42e4a4085000e874ba80e00030101330030000c0805cbc0c000082a5c060000c10096f80c000804b7806000202816130482024062a890200d208c1388e0b808b2d4, 0x960565a9c45ad5624a07afd0a0e0380018030202410060282c021209bf822e171b99ce0295a2e65359b0401a37208c00e8e7585c280e6d83d047e2581400240a0402800988502800, 0x11440a000188c08000100dc00300005fc110100800130902816040600a568b9601448580aae65a9c2701c96c4601281eb04283804000601016010504826fe0881448585c938052b, 0x300814084b00800020a01200020000828067b0180002130903c02000200406050301c020056cd096bb03800040601ccc0c00]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 480904 113568 autsM_0 autsA_1 autsB_11 specs_11 [] 9 9 511 63 186 49 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 113568 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_1 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 757664) = true := by decide
private def ptags_12 : List Nat := [0x5e4710005a4710005647101800f38b, 0x5e281000568710005e671000566710, 0x526810005e4810005a481000564810, 0x56491000568810005e681000566810, 0x56691000526910005e4910005a4910, 0x569310005eb21000568910005e6910, 0x564618005e2618005a2618005eb310, 0x5e661800526618005e4618005a4618, 0x564818005e2818005a281800568618, 0x5e681800526818005e4818005a4818, 0x5e4918005a4918005e2918005a2918, 0x569318005eb218005e691800526918, 0x564520005e2520005a2520005eb318, 0x568520005e652000566520005e4520, 0x52672000564720005e2720005a2720, 0x5e2920005a2920005ea72000568720, 0x5eb22000568920005e6920005e4920, 0x5e2628005a2628005eb32000569320, 0x526628005e4628005a462800564628, 0x5a282800568628005e662800566628, 0x5e6828005e4828005a4828005e2828, 0x5a2730005eb32800569328005eb228, 0x5e4730005a473000564730005e2730, 0x5eb33000569330005eb230005e6730, 0x5eb340005eb240005eb338005eb238, 0x91062010890620100569348005eb248, 0x89462010b9062010b10620109906201, 0x9c46201094462010b9462010b146201, 0xa98820109988201091882010ac46201, 0x944a2010bd882010bd082010b988201, 0xb54a2010bd0a2010ac4a20109c4a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd8c2010b54c2010bd0c2010ac4c201, 0xa4883010bda82010a4a220109ca2201, 0xbd883010b5483010b5083010b4c8301, 0xb1ca3010a9ca301099ca301091ca301, 0xb54a3010bd0a3010b4ca3010b9ca301, 0x9c8e3010ac4e30109c4e3010bd8a301, 0x9ca23010bd8e3010bd0e3010b4ce301, 0xaa0c40109a0c4010920c4010a4a2301, 0xb54c4010b4cc4010ba0c4010b20c401, 0xb4d04010a49040109c904010bd8c401, 0x8a4e5010bda84010bd904010b550401, 0xb24e5010aa4e50109a4e5010924e501, 0xb4d25010ac525010bd8e5010ba4e501, 0x9ca25010bd925010b5525010bd12501, 0x925060108a506010bda85010a4a2501, 0xba506010b2506010aa5060109a50601, 0xbd906010ac5060109c5060109450601, 0x9c926010ac5260109c5260109452601, 0xbd926010b5526010bd126010b4d2601, 0x8a507010bda86010a4a260109ca2601, 0xba507010aa5070109a5070109250701, 0x9c927010bd907010b5507010b4d0701, 0x94528010bda870109ca27010a492701, 0xbd928010bd128010a4928010ac52801, 0x9ca29010bda88010a4a280109ca2801, 0xc000000040bda89010a4a2901, 0x440000003c0000003400000024, 0x840000006c0000005c00000054, 0xc4000000bc000000a400000094, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x554000001d4000001cc000001c4, 0x59c000005940000057400000564, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x8ac000008a40000089400000774, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0xab4000009ac000009a400000994, 0xbb400000aec00000adc00000ac4, 0xbec00000bd400000bcc00000bc4, 0xdd400000c2c00000c1c00000c04, 0xe0c00000df400000dec00000de4, 0xe5c00000e4c00000e3c00000e24, 0xe8c00000e7c00000e6c00000e64, 0xf0400000efc00000ef400000e94, 0xf4400000f3c00000f2c00000f1c, 0xf5c00000f54]
private def c_12_0 : List Nat := [0x39e85369cbb436a2600e8253a239418936002c8fa039d0009033514e4002328bb66c003724408ed00509d6ed75802733a9a80273349a0010a869bb91ca139a0027f339b4d26b33, 0xda45e4005130082c4003c9e683004fcf87c0050a75473e08c36c460088a0653684596b6249f0006e4885c7459528c8f81266044f800419f0927c00160941a4851c004b19945453a, 0x59c72411f3e00211449bacc20813d125660063acc92b3002b21344a342a230b87c39580073cfe8141743a684eb9b3be773c46bc0f8f441cf588232882cdc7c0039e72c4793100059, 0x3e001ce23372452a0e1d01844a56a8e5e800789a1e6002394064a1598010a860c424f07a8542e187e40925580098cc9cf3e9fd0283339c4d26a7c84c2a170c8b50e8b175646a251b, 0x460010a860c1f1ceac603c8fc812f2b000a260101800042a1830ac3c1e8aaac0039dd0e9754e5580073ba1d3319f4ca7f33a04e269413e215594275acddef079b1046514abc834f4, 0x3c0025e7c73a150c1856312532a974ae592d3c1e8aa8c790a9623a3a8380ce1690982668652d4684f3a1a0008543060f82346144f07a2ab1000e7372441c3a033482615730a47e8c, 0x8944de4783a82c08173d0d092741a000d129951f1cf2f974ae592d84c2a170d87c422434791d4169e70d1c1ccf529e47e561b330e6691507d2634002f13c128a2c40804000e880b1, 0x3d150c8173c8310e361d0d4809ea392d9ecc088a47ed12d008061447b6d36ae140bd12461e2811021060017cd32d16800753586c6c00344a6547c73cbe5d2b964b6130a85c361f10, 0x1acea1e1a000ba4e102384200344bcf8e794caa5d2b964b6130a85c361f108903180f22c86caad43d1002e6b06000d129951f1cf2f974ae592d84c2a170d87c42243429955c2e2, 0x23088e6cd2f149022a00178685c46949a2103a1a8da3f2532ca400080456ecb251d0000a291b4a4003597440991c9dd568901915308b179cc00aa700fc8c00358859a4b1a1711a21, 0x6717ce80059c42130f8543616730044a264a0201000a5660fcc0004aadc525200144f4552bae08c00340a82e3679120f4552bae0540040978c0cd1b00018683e39c6c6b118a9a821, 0x38002e3a6a2e172542b8dd3e4e2632904ce0b0615e690101d1adb4d3c43a3918111160700030d07c73ba1d22a511d4460b0b919dad109148c00439ba9027a3a12570b92b01000cd, 0xbb9c803a6a08cf051743a5d8ee77bc00e125c2e4a8374f93898cf038006a534f3c4968342331ea117b345ee120039c803a6a1e00e551a94d3cf12520deaf67bb4420b6088a47e6a, 0x92c9a4e2214afc180028ce40e0001c8a46e73e4924b2693ba1d2ea1186d8004001f1ce680601074403c350a24611c242f0a8581e1b0f884486a534f51c96846604452d14d80c0600, 0xb8650a1200010066c0600008033382000037c01000e701c222b21944c00ef23c288ea0401800112802001cee8749f007229248e4aea9349d660403a54340c01800072291b9cf924, 0x1c8fd601b003e0df070d000320c043f032000c83010fb0c80006040cbe8320001811f219000482c170c85c0003021c5021c0c800087e3a05d021700010069c4e9bc6017388580004, 0xcc01fc290040a070511800062f18a7044000200c2c12179c4380004030dc910bacc0c9503000320801811fafe1d16600a28140e0a1a0da94b01d580ad780b12a140c0e6a8180008, 0x5f28020436f0a800b15b97022d11780008032f270406f1427d7a451728162b73197022d11400006080606846294e018387510334a03250aa8942846af4b82e588a800197e8a45200, 0x2d35db6633203d4cd2538f01e003e8456cb4268d4000302088e22063334fe142f31c620001820081a118a4de9d4e01844710e1e0ea20669fcbc18439d8541b142a8142f172f41a27, 0x1a800c2626d0c400197f8a800034b88c0003021c43e000186434231483dff01078000803040303423149bd3a9c03088e21c150c4ea3a588b9c8c6329043ec767a099c35251411a5b, 0x5e1304c46470149200041188c000482954d61c918000440104000443100000f030883e1c118aa030218ac46a2c3a8d06e3c20014540001a5880000200ce03c000b990201b8001040, 0x307058011739004751a0dc0200041e004000303c582a1107c383c0c100827b439246ae40a1098e4f2fa3d3e05012395ad10089814e30080018010080038220f8f030872090068cd, 0xc8a455025d06c04ab3a8d0745958ac858585e2844a010006d288b1c0e8000c042cc54000cbf4320007818441f0e0a802b10a1d468cd67080ba3c47060987b00800103a0a000540f, 0x20800069d1d000069c1b000020f032880e1710b50d622150d0583366af06e4e1e23830054388c8c0500010fc33000106c2a00030100703800185107800100c1981800060e0881e01, 0x8186c3a0b0c0d6750f81440c2669181a5e6181c000c2401400010303c0ea20b8a8d6216a0146c3a208b840cd232f4bc180689d0e765f281c64308029bc0100010fe4600010066f, 0x5c32320dac056bc7202c2a4a25800088525000644752924000c2391c000c040c864000c96072a52400010391c80018089c90c0001038183822161d4681f5e014667404b0c1e00, 0x3585c3243029209290580ac961d5286dc8dc0a82c940f000181e6b0b81490494801d602b218483e4c25af048255492c0006079ac2e052410c0e905812c56ab5e1141625252a01c4c, 0x301c1e3b359d4680510b05a826028001e07030482e1f218149049482c05615258fc3abc05890a625392b552d61d8ec00081f8fc00083012c000172395b866123742a000081c0c0f, 0xc960b2026b01d5661310f416d86c9288013038000a1f091b84caa1a80962231f038000102b85b8bc68818446e48bb4b84a038381000043000e000287c24341a8096223188180001, 0x401cda951125116561c249568a22009c8e516808000801018147201000020512a843a0262b402a580fac824590a1d40e000281cc624550d404b1118c4040002a85520e111b92217, 0x3e8e8601f058b9c835559d46e20142f55427053881c0002ae822105bad85c565a02c0002038080005039b922950b8ac32b02c8509007000143822161f43eb7089288018038000aba, 0xb888dc0b0001402021b0e82c30371f41cb107851567505880b22d66b0850276f8080005070086c410b1b8fa3a1807c16ab3a881902817aa8140b0008c620f0001402021b1042c6e, 0x1c601e00024581c00058501a0d000041a360705cea3415304667404b0c1a0005850b249070000a0d111b82e192c9241a00028043e0f091b8ea202cb3584462f035860d00014320f, 0xe1d4084755878bc36520808aa3030000a01488883eb15d8100c5e1b0e882c31708012bd7109c080000aec1c0f08010260c19c80080006478180001c7426000246c0800064642000, 0x58a440c355d8a48f0450c18062c043904a2e212240400018680600028081a911107c38b13a9dc084750818122c040dc143c200600c0002a456236208b86e2008b241200028081a91, 0x818ea010000408052c804000200aec020002808061b01000080b028000a030101922b20e0e4ea1902010000102819a00b1aac40c000181404141cac80c00010c8060002804040d, 0x180404040a80400010f80400010900400040181c0600008580800]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 480904 757664 autsM_0 autsA_1 autsB_12 specs_12 [] 9 9 511 63 207 58 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 757664 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_1 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5],[0,1,3,4,2,5,6],[0,1,3,4,2,6,5],[0,1,4,2,3,5,6],[0,1,4,2,3,6,5],[0,1,4,3,2,5,6],[0,1,4,3,2,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3],[0,2,5,1,6,3,4],[0,2,5,1,6,4,3],[0,2,5,6,1,3,4],[0,2,5,6,1,4,3],[0,2,6,1,5,3,4],[0,2,6,1,5,4,3],[0,2,6,5,1,3,4],[0,2,6,5,1,4,3],[0,3,1,5,6,2,4],[0,3,1,5,6,4,2],[0,3,1,6,5,2,4],[0,3,1,6,5,4,2],[0,3,5,1,6,2,4],[0,3,5,1,6,4,2],[0,3,5,6,1,2,4],[0,3,5,6,1,4,2],[0,3,6,1,5,2,4],[0,3,6,1,5,4,2],[0,3,6,5,1,2,4],[0,3,6,5,1,4,2],[0,4,1,5,6,2,3],[0,4,1,5,6,3,2],[0,4,1,6,5,2,3],[0,4,1,6,5,3,2],[0,4,5,1,6,2,3],[0,4,5,1,6,3,2],[0,4,5,6,1,2,3],[0,4,5,6,1,3,2],[0,4,6,1,5,2,3],[0,4,6,1,5,3,2],[0,4,6,5,1,2,3],[0,4,6,5,1,3,2],[0,5,2,3,4,1,6],[0,5,2,3,4,6,1],[0,5,2,4,3,1,6],[0,5,2,4,3,6,1],[0,5,3,2,4,1,6],[0,5,3,2,4,6,1],[0,5,3,4,2,1,6],[0,5,3,4,2,6,1],[0,5,4,2,3,1,6],[0,5,4,2,3,6,1],[0,5,4,3,2,1,6],[0,5,4,3,2,6,1],[0,6,2,3,4,1,5],[0,6,2,3,4,5,1],[0,6,2,4,3,1,5],[0,6,2,4,3,5,1],[0,6,3,2,4,1,5],[0,6,3,2,4,5,1],[0,6,3,4,2,1,5],[0,6,3,4,2,5,1],[0,6,4,2,3,1,5],[0,6,4,2,3,5,1],[0,6,4,3,2,1,5],[0,6,4,3,2,5,1]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18), (2,19), (2,20), (2,21), (2,22), (2,23), (2,24)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 1116960) = true := by decide
private def ptags_13 : List Nat := [0x640630004c0630002c0630001c063, 0x456710004547100005806300038063, 0x456810004548100045c71000458710, 0x45e8100045c8100045a81000458810, 0x458910004569100045491000460810, 0x45cb100045aa10004609100045c910, 0x45461800569310005ed21000460b10, 0x4606180045c6180045861800456618, 0x45a818004588180045681800454818, 0x45691800454918004608180045c818, 0x45cb18004609180045c91800458918, 0x4565200045452000460c1800460b18, 0x454720004605200045c52000458520, 0x4607200045c7200045872000456720, 0x45c920004589200045692000454920, 0x45cb200045ea200045aa2000460920, 0x458628004566280045462800460b20, 0x45682800454828004606280045c628, 0x45cb28004608280045c82800458828, 0x4547300045cd2800460c2800460b28, 0x45e7300045c7300045873000456730, 0x45cb300045ea300045aa3000460730, 0x460c3800460b380045cb3800460b30, 0x45ec4000460b400045cb400045ea40, 0x460b480045cb480045ea4800460c40, 0x9ca2201005693500045cd4800460c48, 0xbce22010b4e22010aca22010a4a2201, 0xbd622010b5622010bd222010b522201, 0x8288311072883110628831105a88311, 0x628a31105a8a31107308311062c8311, 0x730a31106aca311062ca3110728a311, 0x728c4110628c41105a8c4110838a311, 0x62d4511083cc4110730c41106acc411, 0x7314419062d44190839461108394511, 0x728e5190628e51905a8e51908394419, 0x62d45190730e519062ce5190828e519, 0x5a906210839471907314719062d4719, 0x62d0621082906210729062106290621, 0x62d482107314621083d062107310621, 0x629272905a927290839482107314821, 0x7312729062d27290829272907292729, 0x8394929062d492907314729062d4729, 0x8292831072928310629283105a92831, 0x731283107ad283106ad2831062d2831, 0x5a9283908394931062d4931062d4831, 0x62d2839082928390729283906292839, 0x731493908394839062d483907ad2839, 0x114000000040004c38208394939, 0x994000007740000055400000334, 0xffc00000ff400000dd400000bb4, 0x10440000102c0000102400001014, 0x1cb4000018740000143400001054, 0x2974]
private def c_13_0 : List Nat := [0x2bd00067bec45cc136c35209c7c6c57fce0b61b764653db29759cf0067c57f950bce0067c4c3c13450077fc70067c7be00ce67be6700d0d1cf676700cecf67ce, 0xc35209c7c6c5c2c05ccf42d04b4d4e9029a7136484b70b900067bec2c1c436c35209c75ccfd04e4dc54b42c01cc672900b28b7a765900067c6c3c2c01c428da2, 0x271caad20067c5c2c12f479d9d00bec50fc0255ec6c4c3c152098276582998ad3ad100c4c353370a82cf00c8ca06c900c867bec9c800be67c8c800be67c1c436, 0x67bec1cfc7c6c5c3c2c0ce1c428c2cd18729ce001f252ab0d100c1c436c35209cfc7d19d9d00679dc3c29945c01fc6c58c2127d2b62915769d0067c6c5c3c021, 0xf7c900067cec1cfc7c5c3c0d31f259bb61c0b729b0067cec5c08876210fb6d300c6c1c03c2a1576ce00be67c1c436c35209c7c6c2cf9d323c40ce2f39a19d00, 0x5d10b78316100067bec1c436c35209c7c6c5c2c09012277f7242239dc95c2e8d4d4e33847419740067c1c436c35209c7c5c2c090c9cf9d2349ce9b32a147b625, 0x2f3933a2652bd28d0600c867bec1c639c22fc49dca065c0536c35209c7c5c0464b4d4e1057330b2184781329a73300aaac65330067c2c133c54bc3463fc6399a, 0x9c7c05c6133211cb76465a7b243330067be7406c561c45cc249c023c1c6392f36c35209c7780bb764652ba78d4d3300c867c49dca065cc136c35209c7c6c2c0, 0xad1e330067c4c3c13450077e0900be67c6c5c4c3c2c1c0365209c7742f3906234933c9cfcea1454c324a82b6180b84060067bec2c5740649c1c6392fc436c352, 0xc522c3c451c135080906c2334736981e448b3300bec0c628c522c3c451c135080906c23b31ad8b1e3600be67c0c628c522c3c451c135080906c2949c423b318b, 0xc3c1c0a014293b8bce211c3f53370aab76253f00c5c2a6b64a3f00be67c0c522c3c451c135080906c23323490d8b364294330067c5c2c00b2147783600be67c0, 0xc6d1c2bf323c40b05e5d8ca1275d0067c5c22f479c5d00c1cfc5c3c2c0ce92a11f2532995c00c2c53f49c344c13106c6c0b51429cfcea1b64a52006706c6c5c4, 0x215c14d15d53370a99794a3f00c0c3c5c6d1c2c1bc8c3c454a995d0067c5c05221c23f49c344c13106c6cf5c295dd1458c5c00bfcfc55d99820f5d00be67c3c5, 0x3796ba5e5d0006c6c50d14b55c0067c6c1123971520067bec3c451c135080906c6c2c0332f393fc95b2d8d4e8ba02933006706c6c5c4c3c2c1c03f314449520b, 0x4e0067bec1c435083352c3510906c6c5c2c029235db5c9475b2ea08d4e2e0067c5c23f475cc342c12f06c6c0b5293bce95445db6254a8f5d00bec5c4c3c1535a, 0x3171a33a330067be06c5c4c3c2c13551080933522e4e8b2f47425c9461482e00bec48e7a086100be672ec1c435083352c35109c5c23144497598875c482f0b77, 0x4ec407c13406c6c574710c139cb83b7f00bec1c230c63a06c08ea329740067c3c450c134c23144954e0067be06c6c5c3c2c1c0ba0c4822918a291e2f42b59512, 0x273b877f00c5c2c0254a8f7f00bec006c523c2490d4c612cc628c132c45a0aa3763b760067be06c6c5c4c3c1c0333450077f1d2228b1b81e143b72330067be33, 0x96218200be6776c24cc54906a57f478200be67c50dc249c02306c6c37f4c611d22282c92271ca97f00be6706c0c523c2497fc6c3c1a68f2f421f2a2c96aba440, 0x530a7c252a2c91271cab6100be67c50dc249c02306c4c3c14c611d2c76823508097f92216100be67c006c523c2490d4c612cc6284ac132c345c4a33b82345088, 0xc5c205472e06c6c1c0a58b30482923b8a01328525400c8be672e06c6c5c4c3c033236191ca1d222805b46260afb9540500be67c0c523c2490d3606c6c4c3617f, 0x67c40507c134c6c014293b721400be672ec6c5c3c2c1c0050b4754314449608a1d2228611429729f390500bec6c198ad3a6100bec5c3c2c130484398600067be, 0xc12e05345007143144473349a330484394050067bec1c405340731142e06c5c2c044b80c482277440067c40507c5c2c023490d784400bec6c1c0133a28713100, 0x912f4222940d0067bec0c523c2490d36c6272e2228b42e00be67c0c31cc627c523c2490d3606c18e75483b94a02f2e00bec3c2c01d438e140067be06c5c4c3c2, 0x4e341314291ed20d0067bec0c31cc627c521c1a9943a130067bec0c3051cc627c52106c2c1234914a9133a0d0d000d090d0067be06c5c3c2c1c023490d362e8b, 0x67be0dc0c3051cc627c52106141eb55dc9595f65ac140067bec0c50d22c248052106c6c34e8e291ed21e0006c5c2c0234914140067c5c0052106c6c4c3c10dba, 0xc95b64b7a24b0500bec5c2c00d0c2214061e0949740d0067bec0c522c2480cc60527215c0623497a060067bec0c3051cc627c52106c4b55dc95f65acb7550600, 0xc5c2c00d9352262bb70b4777a24d1400bec405015ac05b2d930d00c8010304cbcccd0600c8ca01010067bec6c5c4c3c2c1c00521271c0d355108090694a92f3f, 0x67bec405015ac351c135c6c5c2a9942f63a1b64a1e0067be0506c45b015a08c135c6c5c2c014252a2c52b6bd0b472b778d4d140067be0506c45b015a08c135c6, 0x8c4c630851c5cbcc56664f17ae247b0d04cd0400be670501c663c408c351c135c50256663eae810e020067be05c4c30203575bd01002000501c5c2b6a14a2200, 0xbe050601c6c5c4c05a5b142127025e5fbb020067bec405015ac6c5c3c2c1c01e1c42223c2a158c4a027304035bd0bb4b0200bec8670501c2c45ac342c01cc62a, 0x506c4c30355c01cc627c5210201c2c1b4636422b32f5813040067bec6c027c52102050601035eb46364bd030067bec6c027c52102050601bbb65f63b4030067, 0xb77d11030067be0501c4c10337c353c01cc627c52102c2ab96632fb49f480400be67c0c31cc627c52102050601c4c2c103385504485e5fb697632f9f030067be, 0x4ac02506264b117d0800be0506c60201c55eb4640fc24ac025c4c3552046b77d11040067be02050601c6c5c4c3c2c021271c03530a045e254ab46364b3552046, 0xb6530e00be0302050601c6c2c00d2863648a4d4ca80d00be02c5c2b49f480d0067be0302050601c6c5c3c2c05e4ab42863640408ac428aa84d04000501c50fc2, 0xd1f25960d00be050601c5c3c1c0730f1896587e419e89260d0067be02050601c6c5c4c3c2c1040d2f420e633cb4965f539ebb38040067c2c30d42040501c4ab, 0x42c61202050601c18a304d4c528519100067bec1c639120501c3c00d400c1d5218580e0e0067bec6120506c3c01d595286190e00bec57e940c0c000501c5c3c0, 0x1018118a5230040067be0501c4100ac2c303040e42c1c63906c02c2d8c93323889110067bec2c303040e42c1c639120501c0102c737932100067bec2c303040e, 0x67bec5c204470b0302050601c6c1c08a304d4c0e857916192aa8520e0067be0501c203c50447028a4cc130c6c40a1518a1520e0067be03020501c3c2c1040e42, 0x2c2d094041890300be67050601c6c5c4c2c1c0020304470e282c2d0b0a8c934c32389f89390200be670501c00e2cc628c5c204470b0302c1794c329f73390b00, 0x7c350c1340501c2031804453280030067be050103180619c40207c350c2c079851f4686040067bec40207c134c203777130030067bec1c40234050601c3c01d, 0x5997b33d060067bec5c00321c40207c350c134050601130c5e5f40419e040067bec40207c350c134050601c5c2c003470d400c1d585971191886030067bec402, 0x701a040001026b6c1a0300016a68691b020067bec0c3c4c5c6050102500321270458060f15ab010067bec6c00327c521c40207c350c134050601803c40ab0c08, 0x401021a010003016e010003016d040003041b030002010404006f]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 480904 1116960 autsM_0 autsA_1 autsB_13 specs_13 [] 8 8 255 63 151 35 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1116960 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_1 hmB_13 chk_13
private def autsB_14 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6]]
private def specs_14 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_14 : autsB_14.all (isAutWord 7 244640) = true := by decide
private def ptags_14 : List Nat := [0x5e4710005a471000564710005e2710, 0x5a481000564810005e2810005e6710, 0x5e291000568810005e6810005e4810, 0x566910005e4910005a491000564910, 0x5e2618005a931000569310005e6910, 0x5e2818005e4618005a461800564618, 0x5e6818005e4818005a481800564818, 0x5a491800564918005e291800568818, 0x568918005e691800566918005e4918, 0x564520005e2520005a931800569318, 0x5a652000566520005e4520005a4520, 0x564920005e2920005a4720005e2720, 0x5a692000566920005e4920005a4920, 0x564628005e262800569320005e6920, 0x5e2828005a6628005e4628005a4628, 0x5e6828005e4828005a482800564828, 0x5e2730005a93280056932800568828, 0x566730005e4730005a473000564730, 0x569338005a933000569330005a6730, 0x569348005a934000569340005a9338, 0xb1062010a9062010990620108906201, 0xb1462010a946201089462010b906201, 0xac462010a44620109c462010b946201, 0xa9882010a188201089882010b446201, 0xbd882010bd482010b9882010b188201, 0xb44a2010ac4a2010a44a20109c4a201, 0xac4c20109c4c2010bd8a2010bd4a201, 0x9ca22010bd8c2010bd4c2010b44c201, 0x91ca30109c883010b5622010a4a2201, 0xbd4a3010b9ca3010b1ca3010a9ca301, 0xb5623010a4a230109ca23010bd4e301, 0xa49040109c904010ba0c4010920c401, 0xb24e5010aa4e5010924e5010bdaa401, 0x9c925010b4525010ac525010ba4e501, 0xa4a250109ca25010bd925010bd52501, 0x9a50601092506010bdaa5010b562501, 0xbd506010bd106010ba506010aa50601, 0xbd526010b4526010ac526010bd90601, 0xb5626010a4a260109ca26010bd92601, 0xba5070109a50701092507010bdaa601, 0xbd507010b55070109c907010b450701, 0x9ca27010bd927010bd527010bd90701, 0x94528010bdaa7010b5627010a4a2701, 0xa4a280109ca28010a49280109c92801, 0xa4a290109ca29010bdaa8010b562801, 0xc000000040bdaa9010b562901, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x5640000055c0000055400000334, 0x5940000058c000005740000056c, 0x5d4000005bc000005a40000059c, 0x674000005fc000005ec000005e4, 0x6c4000006bc0000069c00000684, 0x9940000089c0000089400000774, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xabc00000ab400000a6c00000a5c, 0xbb400000aec00000adc00000ac4, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c]
private def c_14_0 : List Nat := [0x5cf4b75c05172ba709a0da3945a30867a001e9885d3d898f4000c051c6f471268009a4d928969c25000e0710942000e12f15cce6c5d0560b0683800f47b12898f906002e17305, 0x2dd70145cae9c267251ece0710922c009a0a1e886474f0200eb23d8008e03012ac8e005bae172ba213841c431c234ce3906a5d6c1e21801c26c06a596c1e21801168c2110d1a42, 0x3685426752b9c08a264f080429905801c2252dc19167c2e854269c361c0d64b1302c388c068895a0b0020d300210a7918004a24c160b000200e1b590980025131f04a004585e0c8b, 0x70c1816573605416007082cb50645848b67112a702c7c2e899180d120413cae56918041d27a8c16007082cb41238c1916153a9f08a16368993c2010a644a008322dc2252d82c2c9d, 0x7954200021040242d179dd403f4f00c04ab08000aa7e04a780602022ac2400432cd685008001c25e7122c16b871ae430ba49340848d33879a2397d9b5fafe7fc02030821c081600, 0x470107282128004e12238e9041200054ea782289d04121d0940106709b4ba161200016e121234726d0811c74590ea78100704ac82000070341eb60e801c26d2f341a210072652e2f, 0x59048125909000060223aad5404169884a0005b84bc6c1c1097505831702a10003860f080582c000b7097820ba828904a0e068756cb52a8bc16007097820ba82c1816254e048b277, 0x82ae884384e0e4d02513278100759024303f2c82c00e12f0920aba2102c709c1c9a01c43068750e555b0bc4c007097a0c56120484800090381a1d5b2d45e212a84800254f0200e26, 0x386812b20d000166f3d0dcb2430002d88cd67391e8fa67b49a6d66bb61b224130180c000c0f0b2260002c20a00f0bcee7e1d0900044169f8200070842100b0580016e12f38848e3, 0x2e85886200d3158cc76402d92ca659850447020553a7a1b9dc8e00832080404559e45c1723940387e490bc8e000e028b41c002b4fe344c88c225a2800198ac238001e0d102d84000, 0x88d4a45b0009c6e7e2b8008eef7c811e0f87bbd4982f0f1dc6e3c3f13400a0428f09800542a4984d5511c0106091742c430d0808e9e01010a09d1c054ea12001e87477280020c12, 0x593ca0042211c9e004e8e02a75011789c9e0683d12921e13c00af5813c9cb127000121a4a9607c5e002088e0d07af57cb65f8c5805d0002e0abb5e2f4ae10261dc1e7b0f1f96623, 0x260b8d8181e1dcda000595cee7b0f1f966231a9ccd800020081a0f531ac00610584a0abb5e13ddc5d01011daab17300bce577be5ccf07c3ddceec7aba1d6e97513c00bd5f2fcbc00, 0x26af4b63c04860ee044f0341e892226070742e93c2c5427800161282aed784d5e9849e6d3a1ccae10261401e6c4e8a4708e2780016090c0f13c770683c88894e8e0e60001010d6ab, 0x7fc020302109d08c025590c004f0584a0abb5e0948ebd1315c205926079f6fd7f3fe0101810381ab52d800161282aed784d5e96c12181e1dc089e0683d6c4f0713c000b0941576bc, 0x178e87e4f12a781c0d5b13c0042341bc724f001089c07588207c6821800161282aed784f2189a08f35ec0de4ef78848004f2d90c240b2b964d47b1c989242f783d9f6ef7abf420fe, 0x278241e9e0109408ab3c9a0a077231853a38418895a0a32900440008888ca5216088000b70048acd068b71bade6f93c20a00f0bcaa4f00048860b70159a0d16e375bcdf21060aa59, 0x3f814586502800244f21159a0d105b81b8dd6f37c4822428287409340e4c29d4c8a4fe3456a413e0d24298680020028ca0a000943a9e12800245621909a0d105b81b8dd6f37c4818, 0x5e1dcbc04222781c0f4cad914393a3002422000343e302984800055b9440a0005b80244268370acd16eb49bcd46fb59aed86d13c480911094d0341c81088614eb6d3c3806a2414a2, 0x33b44706014094ee3a05274fe3615a00ca133317c824b48a40660a000180a67210e0c028049c81604222793a0e078e56c8445029447f248cd2025000249c18828180a7205aec9a3c, 0x34851246e0f0e1e0f67dbbdeafd083f9ff0080c0842742280d561800018160a0c134ae103ba14280f0f1f96623088d4a40a0002c84d068b4848d46a8600006029c8124e0c08884d0, 0xe0700023089684800058dc88173b85c000e0787d6c1f0002cdc370b964300003014160a0c08884671c1b8749a2c82801055d899790479af606f277bc44400050180a7205860ae59, 0x2adca205000180a0b05418ac5c0a8602c57048f09c05000180a7205418b8560a8603e0b62b198ec86485d3a160e0e51c7623278123d4a05800820200d0a773b0916688178ecfc90, 0xadca20b000040c060002988cd67391e8fa00898ae10501643c0100014940a0002c0a06623359ce47a3e802262b84140590f01400fa7a3919c01061300200381c61013390180006, 0x5e165fe5e0a400c50181084647d6082184a56180ce8180002816c97e3202cc70b80002c563058000102818e41383144b82f2a8851e080d8656415002dc3c2f2a84c0001053801800, 0x270208ea10187c000a058042a4c0e32590c70b088ae922c8502a000502c882d31070000139055f6170c054000b05060882d31060000a008140ccc65b29f6c86385a0a227eaecaefe, 0x1eac81800008140c15391f51edb0703c08035387c00050602c021521341b85633b45ba1c6f37c26a0428fcfa281518c2a00030281601390549c085887d7abc5dc160c5c0c8540006, 0x450a41800030042a7204821641183170321900004160605030ae152684140770787828b33f08c22352904400010602c14060a9c884d06e158ced16eb49bcd46fb59aed86d07c1208, 0x5b11db6312a080e8da07044981208048000b260f05a89408a024000082da0d469044000a05b55acd86b83800010281816720a830327d479381c0f5b1302430024188e74088b47881, 0x211c1e57211a07c04000280c0c0082c240903ac81010501dd480f01409043e2c06a0c1e7dc0e02fd82401fcff078001806090240e02022900800028300c0a059f51e4e068741e6b, 0x202c020602c0df6090796428fd82189fc187f9aa0101810c8427d3a0f8200002818088f410207c6a04000160a138dcc40f00004080a2b04426d50480018060502c0212038256408, 0x307010094283c84111f838fada6d820000a0082c08050483c44598306c428f048000c0c02810141c500241e59042c80e7d478c84262830501000020241e59040860c1308020000a, 0x1b1c0a000182c0ac802800040a64814000300b4006000102da2030001818050207010025580c12a05201cfa8f170c8c802000100c0c02820041c04a154c0f069091e3f048000805, 0x6010052401000140803058041422008000a020204c040001005f6020000c0417010000a0a030500c0003010b2060000c080f030000a16028000a0b]
private def chunks_14 : List Nat := c_14_0
private theorem chk_14 : checkSymLeaf 480904 244640 autsM_0 autsA_1 autsB_14 specs_14 [] 9 9 511 63 165 40 ptags_14 chunks_14 = true := by decide +kernel
private theorem solve_14 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 244640 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_14 hmM_0 hmA_1 hmB_14 chk_14
private def autsB_15 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_15 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_15 : autsB_15.all (isAutWord 7 522672) = true := by decide
private def ptags_15 : List Nat := [0x566710005e4710005e27100c01d28b, 0x56481000524810005e2810005e6710, 0x524910005e681000566810005e4810, 0x526910005e4910005a491000564910, 0x5e9210005a9210005e691000566910, 0x5ab310005e9310005a9310005ab210, 0x526618005a461800524618005e2618, 0x5aa618005a8618005e6618005a6618, 0x5a48180056481800524818005e2818, 0x5a8818005a681800526818005e4818, 0x524918005e2918005aa818005e8818, 0x526918005e4918005a491800564918, 0x5e8918005a8918005a691800566918, 0x5a9318005ab218005e9218005a9218, 0x524520005e2520005ab318005e9318, 0x5aa520005a8520005a452000564520, 0x5a8720005e472000564720005e2720, 0x56492000524920005e2920005e8720, 0x5a692000526920005e4920005a4920, 0x5ab220005e9220005a9220005a8920, 0x56462800524628005e2628005a9320, 0x5a862800526628005e4628005a4628, 0x56482800524828005e2828005aa628, 0x5e8828005a6828005e4828005a4828, 0x5a9328005ab228005e9228005a9228, 0x5e4730005a473000564730005e2730, 0x5ab230005e9230005a9230005e8730, 0x5e9238005ab330005e9330005a9330, 0x5a9340005e9240005e9338005ab238, 0x8906201005a9348005e9248005a9248, 0xb9062010b1062010a10620109106201, 0xb1462010a1462010914620108946201, 0xac462010a446201094462010b946201, 0xb1882010a188201091882010b446201, 0xa44a2010944a2010a4482010b988201, 0xa44c2010bd8a2010bd4a2010b44a201, 0x9ca22010bd8c2010bd4c2010b44c201, 0x99ca301091ca3010bd483010ad22201, 0xbd8a3010bd4a3010b9ca3010a9ca301, 0xbd8e3010bd4e3010ad0e30109c8e301, 0x9a0c4010920c4010ad2230109ca2301, 0xbd504010ad1040109c904010ba0c401, 0xa24e50109a4e5010924e5010bd90401, 0xbd8e50109c8e5010ba4e5010b24e501, 0xbd925010bd5250109c925010a452501, 0x925060108a506010ad2250109ca2501, 0xba506010b2506010aa506010a250601, 0x9c526010bd906010ad1060109c90601, 0xbd926010bd526010ad126010a452601, 0x925070108a507010ad2260109ca2601, 0xb2507010aa507010a25070109a50701, 0xbd507010ad1070109c907010ba50701, 0xad128010ad2270109ca27010bd90701, 0xad2290109ca29010ad2280109ca2801, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0x940000008c0000008400000074, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1b4000001a40000019c00000194, 0x55400000334000001d4000001cc, 0x58c00000574000005640000055c, 0x5bc000005a40000059c00000594, 0x67c00000674000005e4000005d4, 0x8bc000008a40000088c00000774, 0x91400000904000008ec000008d4, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xac400000ab400000a5400000a44, 0xcd400000bb400000aec00000adc, 0xd0c00000cfc00000ce400000cdc, 0xdec00000de400000ddc00000dd4, 0xe2400000e0c00000e0400000df4, 0xe5c00000e5400000e4c00000e3c, 0xefc00000ef400000eec00000e64, 0xf1c00000f1400000f0c00000f04, 0xf4c00000f3c00000f3400000f2c, 0xf7c00000f7400000f6400000f54, 0xfac00000fa400000f9c00000f8c, 0xfd400000fcc00000fbc]
private def c_15_0 : List Nat := [0x780bcf8811dbc000ed3e2244a6566bc000411dab9da00729e0fae673cde732f98ba1e2e9783addaeb00366592092c92432391801caf384c5e4b2490c8e8000a04763d1e004e63f40, 0x4f410070605172ca449a40e0041a54442c04035a808002b99a5a420001a844a8b426a1428e85a008f502733a9dcf257233e9e25cc75bcc265349b3ade53d7803c12bc669956e00, 0x449a4e080047650080047a813995cea473b3c1f5cce79e3a1d2b7778b5b07603ba9d8ee03800fa78423b40ea10401c00080a20d2a380aa1410003e22472650f28906c018831b008, 0x9ccae5b303f9e88eae46984c8b55b8003cd98f48243226d36db86976a10caa561b10126c51ab800d998a105a4134800f8890c8b40007044a5ca2d9cb6018834a8b02aa1428e03c00, 0x948312a153aa311a61322d418000382252b7160312a0d3b1d63c1e9036643229ccae5b309d4f1b4db6e1a5da8457194073f52cf812750001c1129062542a0d3b1d63c1e903664322, 0x6c0352a132b249266c2b000d65660a043256001f1122b0c9ad8275004783d206cb69b607044a6720c6c0352a130a1d5b82d208ed348e4786524932c830008d58984c8b53a8000e08, 0x1d284100072bce03098bc76712a9b4b669309901c011e03822521e6cc824322063d2031d7ac0a54f781cb5f104983ee0afc833f60efe841580c69030000406668180076079d48d1d, 0x1096966204bb901cc45a1641a00071245c7b07000c6545a27146491ea212c20100008ced060000c073c020181e0a2542a851a8e14208001f1023b0f0006c395083000a24184d0a37, 0x1801b2da6db71084615a68a45a5283400d96d36db8dd6f37c182d06825082b4d148b4a5048000665642941209000180ed96d36db82d0a2542add6f37dc0e207a101a0332a958609, 0x37b14100001bd12a8c480551a912c01c000603821b2da6d80db91f95c82593896cda61349900c000603b65b4db6e026151385c52191586c5a1d0f88446240d018b48c3b4088432bc, 0xaa5406000381806f43ebfe00d97b3ddf2fb7e3f5fc6330ad80c0001bd1ec7d6cbfe00f77c81a56fa964e25b36984d666060000de807098200e0048820100004318d46d62820006c, 0x1b86d320455a615e320e9c5982413af41e0001984fc06042506c833d0647e883d86d0c4f16a94422505b541c0001819168d4618412006c9e00e0001a502c184a81800037a0191a13, 0x3d21d14360d0790c50098502a9a0b015300f002680aab090c566160000c0c084a1494a5a05981aad611854001e1da68824302b4828004da5876130000cc27e322540c942c21c7e7b, 0x2d02c08406aaad30af3d890e23266010000307984fc644a819280555a615e113804c7e883d960b21d612e8960a5204c007a438c0341c650884cbd0980006613f19012064a03d103f, 0x6205400213e01416ce0a80006070f0181094292680a656703cd0ac5c0b02600381c9a40f0000c0c82428d41c000383808040000c1e613f190129503021281e09a6876520aa953e96, 0x5388c3000018240e1e4aa5076144d2180a4164b481ed309044d06661858000303010fe353d8240e1e0725528130a8510ca60d1450e13003554a5a4d0142ac93804822ac59b0cee59, 0x5919822cb0c0000606021fc6a7b0481c3c0807369b6dd6f25528131105830860e1493405329a1a413000690eb92693858e40e35d920506b7dc6e10e00024116230cd81c001409c96, 0x50240e1e05818087f1a9ec101a4386038740eb2058ac223448a0f5299430000e9355870222803a005db30ce1d000697cb916320ccd0679c038000d02844be5c9b0584d5d974beaa, 0x3021281e099e4fc14318f9107b2a87d0e185482c34522f05426004d015921208acc34002e8a170b92386000030481c3c043fa540c941a9ec260b050610c500a2a0260001a552813, 0x4306c26000181808804aa501c290f88572d61a0cc14b46a9782600018240e0604010fe0e6d36dbade098646c793f0f9107b0fa1c9ea510c61bec78d47236040000c087f070252a07, 0xc0000c0803b69b6dd6f461bf198d4723615000240e060404c2a0e6d36c42dd8c459bd198ab7e29130980006064402128833d064424e499e416256a85400030301100133f9e87879, 0x4a04c3c0b0c1fcf4621e268347943014a61b2a325101208ad1844d0980006940481c261e058180880070d470790a969340564a613a12382d066ac0c0f110870f860004e439314857, 0x1389ea909800020903818103b2929416000181808800481d28133f0d46e833f9e82a212d079349b058142cc94b049682e191dd5498380053cca211cd4c010000c0c04400252a07, 0x223213c710c0003618640b95abb221d194180006160d0388600068382fd94740c0000606022006a7a3fa0c02090409026860d85910160006c48bf5d864a46b1713534b93416d5416, 0x4429436195c2f52c47369bc90c20b00006865306ca2880e00006160301100353d02c02954a02830180000c30865c1389e4754aa0e8486a06000800d8611018000dc6a1826ad15a76, 0x7b4da44254258142a0d04cb8870900400a5541acdc0a5e84800030b1e504060202d1e010481c10940a065784a0911812006bc7424940900002060220010351ba0cf4160c0709c4f, 0x20200e050f065262d1da3d1c922c8280003022500217038782a2104800060645a34c6615b0140003032090a0e1ba8808000181810944a811000105a3c2c823c9f812a50ca680a65, 0xbd00c0000c5c0a0000b94080000c74060001a500c08038042e04028b43c090caf08c0a6b9285e7900800060a4a0042e06040105a07028243c195e11820116c0280003032500217, 0x14060800808020001818082d01800030103000060704018180300006120800005e6070000c0805030340a00]
private def chunks_15 : List Nat := c_15_0
private theorem chk_15 : checkSymLeaf 480904 522672 autsM_0 autsA_1 autsB_15 specs_15 [] 9 9 511 63 133 39 ptags_15 chunks_15 = true := by decide +kernel
private theorem solve_15 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 522672 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_15 hmM_0 hmA_1 hmB_15 chk_15
private def autsB_16 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,1,3,2,5,4,6]]
private def specs_16 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_16 : autsB_16.all (isAutWord 7 1620896) = true := by decide
private def ptags_16 : List Nat := [0x5ea710005a471000564710005e2710, 0x5a481000564810005e2810005ec710, 0x5e2910005ec810005ea810005a8810, 0x5ea91000568910005a491000564910, 0x5e2618005a931000569310005ec910, 0x5ec618005ea618005a461800564618, 0x5ea818005a481800564818005e2818, 0x5a491800564918005e2918005ec818, 0x5a931800569318005ec918005ea918, 0x5ea520005a452000564520005e2520, 0x5ec72000564720005e2720005ec520, 0x5ec920005a492000564920005e2920, 0x564628005e2628005a932000569320, 0x5e2828005ec628005ea628005a4628, 0x5ea828005a8828005a482800564828, 0x5e2730005a932800569328005ec828, 0x5ea730005a8730005a673000564730, 0x569338005a933000569330005ec730, 0x569348005a934000569340005a9338, 0xb1062010910620108906201005a9348, 0xb1462010a946201089462010b906201, 0xac462010a44620109c462010b946201, 0xb9882010b1882010a9882010b446201, 0xb44c2010ac4c2010bd0a2010b44a201, 0xbce42010b5622010a4a220109ca2201, 0x91ca3010b5483010bc883010bd24201, 0xb54a3010b9ca3010b1ca3010a9ca301, 0xa48e30109c8e3010b44e3010ac4e301, 0xa4a230109ca23010b54e3010bc8e301, 0xaa0c4010bd243010bce43010b562301, 0xb5504010bc904010ba0c4010b20c401, 0xaa4e5010924e5010bd244010bce4401, 0xb54e5010bc8e5010ba4e5010b24e501, 0xbce45010b5625010a4a250109ca2501, 0xb2506010aa50601092506010bd24501, 0xb5626010a4a260109ca26010ba50601, 0xaa50701092507010bd246010bce4601, 0xa49070109c907010ba507010b250701, 0x9c927010ac527010b5507010bc90701, 0xb5627010a4a270109ca27010a492701, 0x9ca28010b5528010bd247010bce4701, 0xbd248010bce48010b5628010a4a2801, 0xbce49010b5629010a4a290109ca2901, 0x240000000c000000040bd24901, 0x64000000540000003c00000034, 0x14c0000013c0000012400000114, 0x19c000001840000017400000164, 0x1d4000001c4000001ac000001a4, 0x56c000005640000055400000334, 0x7740000059c0000059400000574, 0xabc00000ab400000aac00000994, 0xbb400000aec00000adc00000ac4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xefc00000ef400000eec00000e64]
private def c_16_0 : List Nat := [0x4e2ac1b140b27ab3b43889883fb20085863fc1004e75afb02a546a6c055c454090b1ae85863e6c00348e8f46ae007d7e3132679f009e9f4849a09e00aec14e4e, 0x2390b20040179f2315230076772323008e8f469f007a5c0b3200277d7e3227005054277d7e326c004e2a759fafb06cb22767265369045c404490358e8f476700, 0x3f894023379089004e2a7a5c883d380163a60a89004e2a5c320105950e616213880089883f3f004e672a6c27b2358e409291478f00358e8f478e004e2a793240, 0x4849728914b552338283218094391c99830067a1a24849726a716b33c18993991f80943c89003a1a9a89004e9e2a6789546a05515c1740459067009e678f7fc1, 0x3a3d992700272927003592914735004e8367a1a24849726a7f68c13f1f2580947a3c890067a1a2496a83898e373f830067a1a2484972909f171571890067a1a2, 0x2f264b4a7c2f008439789a261b664400402344ae69230027a1a26b8299492295813a670067a1a248497289276b82218094391c99270067a1a2496a8389352779, 0x5c663492914726005a780a66004e9e2a2740234518c88e5f445181930a207866262600267d7e3167004e279e672a7a40c823905f8e18510445818444937ba7a8, 0x692a5c01661f2e1046633505841f005c106332118c4600acad4c2e004e2a5c01881f2e634f0d1f004e9e2a6726469066405c2600233492914646004e9e2a6726, 0x54023c8905f18045105004e2a5c0104638832059511acad4d05004e9e2a26801f235c0110638832052e95111f00102e0d61621210001f4090458e841f004e80, 0x271b3a7181222f00a1a249482726712f3d1b819320260027a1a2484926719a953c2069931a2f001d9a3c1c692600272f05a1a26b82491d22951f004e279e2a1f, 0x682095811b3f3da7a84b1f004e279e1f2f2a057a4023c8905f3745185104104494a7a84a05001f27a1a248492699962f9a95392269711a2f001f269699a1a249, 0x439216001a6f70241a001a1b97984b1a00a11a20958c16459291471a004e9ea12a7f939c9d4c4da3958c1a394553695c041a00958c491642a291452300057f27, 0x56816011b1f01001f057f2768209e99a7a81a4b7a8c451f0016271d016b26010027161d9e1a51010b6310040a9401004e2a1a001f057f276820238ca11a4516, 0xb559520926385e033b6a0900656413260004235523003d38c2c35d200b1a5123004ec420000b066310040a940400a7a84b1f0061620513631600616212050027, 0x242a00c8c9401a7a27000927541d1b76772409003d2327003a3f23000b082609001f09a50404000104231d19b559522638036a6e3f8f0400011f4ba404231d19, 0x861621304000409272a3ac123257a33376023004e252500040927541b2a5d2f7374242a00272f32b1147a1acb8d2dcc2f004e2d2d004eb032004eaf2f007677, 0x9608630513100d0f122d51211e75571b24730800a9aa4c120001086305130d10040996120faa2d51211e75561b24740f00020794130008616213080004092723, 0x178b0500dc190c00081f0b055c511d1e751c21178b0b00b5d0061e510b00081f05d006090001081f0b6305100a0294050004099608b5d11e2d0c510800010409, 0x905081f3d25875d3c28267803810e8a3485863e0f000905081f04b5c2d1da0c256b0b0001081f0405823d511d546a26030500081f0bd1db055c511d0c751c21, 0xf004eb90b004eb8090019cccfcd0808004ece0800040116255219a61c3c69530205000104081f09050b0f6b821d2ddb0c75591c2126ab948b0e418a0400010b, 0xdb0c050009635922ab0d120b00010403950ea9aa4d0900040516821a20cbc308b6b7090bbabbbc0f1ca6bdbebfc0195f9f1505000102940d2e19000116586d02, 0x5152d0e6302191b553c800d2e0500190a1b00010403950eacad4d0e000116096302159b0d12150016091a6b25c35d15c129c65bc78e15004ec5150016052d0b, 0xd8d90dab2230500b004ed71d004ed51b00010816051acb1b8d0e6302a02c455b1a0008162d15cc0b1b0005c2d127252d82080005b5c2c9ca25081a6b05000116, 0x100d5112211e756952183633900b00010516027a5c100a9408000508161a960b2d09151b0500255dc1295b5018351b000816826b2d0bd2db09d3d4dc631bd61d, 0x5c1e22586a21173f5a67800d090005012b7d7e310d00010405160b63030995115c511e525833175f0b000116020b94130da7a84a0b0094803c0d000105081602, 0x631907a7a84a04000104160b0902080a550d10039a72071ca7a84a030005546c3f10000418228c0d000116021013940aa7a84a0a000104050b16630309951155, 0x1c8050003057a040002030401050c0651030001d004000103da030001d1030001b50200010516030e630219080a51041c693c8210186014400f010016030e, 0x203016b010004010533010001c2010003012703000405021402]
private def chunks_16 : List Nat := c_16_0
private theorem chk_16 : checkSymLeaf 480904 1620896 autsM_0 autsA_1 autsB_16 specs_16 [] 8 8 255 63 162 28 ptags_16 chunks_16 = true := by decide +kernel
private theorem solve_16 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1620896 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_16 hmM_0 hmA_1 hmB_16 chk_16
private def autsB_17 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_17 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_17 : autsB_17.all (isAutWord 7 1493792) = true := by decide
private def ptags_17 : List Nat := [0x5ec710005aa710005a4710005e2710, 0x5ec810005aa810005a4810005e2810, 0x5aa91000526910005a4910005e2910, 0x5e2618005e931000569310005ec910, 0x5ec618005aa618005e8618005a4618, 0x5aa818005e8818005a4818005e2818, 0x5aa918005a4918005e2918005ec818, 0x5e2520005e931800569318005ec918, 0x5e2720005ec520005e8520005a4520, 0x5e2628005ec920005aa920005e2920, 0x5e2828005ec628005aa628005a4628, 0x569328005ec828005aa828005e8828, 0x5aa730005a4730005e2730005e9328, 0x5e9338005e933000569330005ec730, 0x8906201005e934800569348005e9340, 0x89462010b9062010b1062010a906201, 0xa4462010b9462010b1462010a946201, 0xb1882010bd462010b4462010ac46201, 0xb44a2010ac4a2010a44a2010b988201, 0x9ca22010bd4c2010b44c2010ac4c201, 0xb5222010b4e22010aca22010a4a2201, 0x9ca23010bc8e3010b9ca3010b1ca301, 0xb5223010b4e23010aca23010a4a2301, 0xba0c4010b20c4010920c4010bd64301, 0xba4e5010b24e5010bd644010b510401, 0xa4a250109ca25010bc925010b452501, 0xbd645010b5225010b4e25010aca2501, 0xb5106010bc906010ba506010b250601, 0xaca26010a4a260109ca26010bc92601, 0xb2507010bd646010b5226010b4e2601, 0xb4e27010bc907010ac907010ba50701, 0x9ca28010bc928010bd647010b522701, 0xb5228010b4e28010aca28010a4a2801, 0xaca29010a4a290109ca29010bd64801, 0x40bd649010b5229010b4e2901, 0x11400000034000000240000000c, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5fc000005ec000005d4000005bc, 0x9940000089c0000089400000774, 0xcd400000bb4000009ac000009a4, 0xd0c00000cfc00000ce400000cdc, 0xdf400000dec00000ddc00000dd4, 0xe4c00000e3c00000e2400000e0c, 0xefc00000eec]
private def c_17_0 : List Nat := [0x6a6b31310053540fa80090b199a50099b2b9a599008cb3bab4b7b5b6a500b890999aa5a8bb01bc20246499003f4910bc00aba8010579010099901a09253fbb, 0x6d78037e24043549740002067873007273743672002f235f690051522f67235f6800292b2a7767006a6b3052006951510067683051005051520e500083843983, 0x238f20bc23008c312f8322153f2300312f9a9b9c9d9e5051684b2369292b729fa025a171a274a35ea4224a0e530a027822002d22612200507453540e74000a73, 0x5e005006305e072e4b30008582152f08435e0050066a6b6330024b07037a3000ab83a8084a008c234315aba7aca6adaebcaf2da9b0aa23002524642d008c8d8e, 0x5f29551c115d6b0026623d211c556a0032105669002d2068008687883a3a001505a80861782c0456610051055015085e7802047e5603344b52292b7761006d30, 0xd0a9c088b0c4b526922675f26216205000d8b0c3a8c562d046a5f2972716969004a05a8610d500a8b0c08152c64046b7c7d386b00668c8d8e8f8b3a68696a71, 0x220014127012005b5c1f1900059040212c0843195b5c1f08000590a80808000583168081392100905015061646160058595a1e15008c234a6b150561519b50a8, 0x2372116d76754e1d360c4f1700059040212c43190850151712492372116d70751d364f0c4e12000a8b0c0c00210590403c229394952368982300979623009192, 0x1b0c8b451c1e00059012a80840212c505b5c191e564504780d0c170008059040212c50154319124417146d1b1d8b1c450e0c531200059040212c431908501549, 0x730b1700898ab153540b0b00898a3b1200a5500800051590500812a8171e216d78110204777e340500059012a80840212c1e6d781404562100059012a850150d, 0x50040a0c8b1c3d265f145d1172327c7d381500056d780479121509145056022b7e310334284d1500057912177e34771115571a15000533026f5017bb1700b150, 0xa58c3c0900051517011209500685071845418c8d1a302e258e8f6360280456010005151701795004066385072e18410100050d01500a067f170005150d01796e, 0x1e000905a5a8017912256015560263211e402100a57863301e21002b287675371e0008a5090579122560027b7e06036d2b34314d1c02002028601c00191a1500, 0xa8210d6e79042332722401550a8b0c176a295f0c000805a5a8210478630685072e4b1e6c122332722976753721007c7d3823000509606e1225120005091e2060, 0x901a5088d8ebc3f0c1a0a3a0d0053540e8f4e4d4b4c2a0c00a509051e9b9c796e322b7675370400a5a8010100050801210d0a7904550c51661e01000809a505, 0x519b0a299c3a76752d37491e00010517431d796e2332147675371c00090501043155201c493f1476753717000908a51e9b409c9d8d9e8e040d253a9f0a0c0400, 0x1f1c00130428311b00050908a501496e27253a0a3e5354481d1b0e5d4f13130008050117431c191ebc106e1a273a3e0a1700a508090117431c198d8e55728f0c, 0x17131b721c35337e344d0a5703431142040300050817131c357914190d271a3e3a0a0a001b137675371c0001a509131b431040221c939495321b0064561d5b5c, 0xd204c0c0064792f0d00040903a502198d108e4e8f5e0a00050403a509010243198d108e728f0c5130297865351579020004032b55423502020003120400a501, 0xa5096d4e0b289b409c0c07000805020103a504096d0685071845478d5e108e8f060001a50903026d0a433f209b40309c0b0c0200998c8d8e53540f0cbc252464, 0x3010531010001090520010002013f01000504032b03000201430500030204140200030104a505026d0653544e070e43101645851803000304]
private def chunks_17 : List Nat := c_17_0
private theorem chk_17 : checkSymLeaf 480904 1493792 autsM_0 autsA_1 autsB_17 specs_17 [] 8 8 255 63 116 33 ptags_17 chunks_17 = true := by decide +kernel
private theorem solve_17 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1493792 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_17 hmM_0 hmA_1 hmB_17 chk_17
private def autsB_18 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5]]
private def specs_18 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_18 : autsB_18.all (isAutWord 7 1048048) = true := by decide
private def ptags_18 : List Nat := [0x5a4d5000564d50005a2d500003714b, 0x5a8d50005a6d5000566d50005e4d50, 0x5eb250005e9250005eb150005e4f50, 0x562e58005eb350005e9350005a9350, 0x5a4e5800564e58005e2e58005a2e58, 0x5e6e58005a6e5800566e58005e4e58, 0x5e3058005a3058005e8e58005a8e58, 0x5eb158005ab158005e7058005e5058, 0x5a9358005eb258005e9258005a9258, 0x564f60005e2f60005eb358005e9358, 0x565060005e3060005a306000563060, 0x5a706000567060005e5060005a5060, 0x5a9260005eb160005ab160005a9060, 0x5a9360005eb260005ab260005e9260, 0x5a2e68005eb360005ab360005e9360, 0x5e3068005a6e68005a4e68005e2e68, 0x5ab268005e9268005eb168005a5068, 0x5eb368005ab368005e9368005eb268, 0x5e9270005a9270005eb170005ab170, 0x5e9370005a9370005eb270005ab270, 0x5eb180005ab180005eb370005ab370, 0x4108200039082005ab380005ab280, 0x43882000610820005908200049082, 0x6e0820005d0820004c08200053882, 0x621020005a1020004a10200042102, 0x6e1020005d1020004c1020006a102, 0x632020005b2020004b20200043202, 0x4c3020006e2020005d2020006b202, 0x4990a0004190a0004c3820005d302, 0x4c10a0006990a0006190a0005990a, 0x5a98a0004298a0006e10a0005d10a, 0x6e18a0005d18a0004c18a0006a98a, 0x539920004b992000439920004c38a, 0x5d2120004c2120005d1920004c192, 0x4c3220004c39a0004c3920006e212, 0x4c3b200043b2a0004c3a20006e322, 0x10240000101400000ffc00000ff4, 0x111c000011140000110c00001104, 0x13240000122c0000121c00001214]
private def c_18_0 : List Nat := [0x333b378a33005355569046004a6b63293d773b378a3d003d0f1b467a3d008435398a46000f1b1b008434388a1b0043468b0f00111b986c960c000a0c0f720a, 0x3b2f3a765b3c532c823e04610c003d0d6e4f4b8c5300709c3d008a36765b3c833f07623b000a0c3d37496b6329337a3a368a0c008d466b105a33892a3a368a37, 0xa902c5861223e5f8b0e3f6a320004998b0729001b33896412967a981c00323a368a1b000a0c541c6b494a105a33778940321b0c000a0c1220375a49116b29, 0x860f004245488b1c00809811000d8608100044478b0d000a0c5a63100c000c0a331b1c49116b7a765b203c29322f0d2c694b3e6e8b0e3f620c005866220d5f0d, 0x46317131009b7836000a635a0f2932999a1173139b8e160f00960405111100586113320034357a2900960a670e0f0b7294100f00911010009392100010111c0f, 0x241c002d894e528e30004d518e2d000c0a5a631f200f5b313229670e308e69512d6c0f00324d136c5e2d163d623030000f5b0a635a999a0b67293836168e4d6c, 0x6e2f0e31596210251794760d087f10000b0e723100690a6b1b5b64144b6e0e3d5e2f176228000f1b330c0a777a1c981f7c9628642d6b2c69144b7b6e430e7f5e, 0x5861104b146e7a765b31202208027f0d02001b33896415967a9810001c0f1b330c0a6b2c6928108917156e0e3d5e2f18620e00504c8e17000a6b200f1b0c4b53, 0x2939850d000291315d080a5c61227a2933670c000291315d080b22250101002326810b0021248108000a0c0f331b30020b6e17894b4f8e02000c0f331b300a0e, 0x4d1329735c0511777d806c27092a418f0500010291315d080a041b5a636729383287999a16360400010291315d08765b0c9904070d04000291315d080a7a3367, 0x980b1f0800050b200700010405980500609505000201970400019502000a0291315d080104055b7a335a63671329735c11010004010291315d08570a1b5a6367, 0x3508090400492d090001025b086833647988190800025b080464586114040001029968335b5a75030604357921247e04000102045b9868337385223979040004, 0x708750c000a0807790b000a040a000408010534388a0b5861662315756d65062b1d74901e040008999a3626750306850b0007085a0a00041b08000102686404, 0x20152030002080a8802000b05011a02000301026f0100080705010c096304884b7922251a6d650d2e699903067e03000708050c0963047922884b6173030d00, 0x302018e010004010512010004068104000b052206000b0525040002014e0200]
private def chunks_18 : List Nat := c_18_0
private theorem chk_18 : checkSymLeaf 480904 1048048 autsM_0 autsA_1 autsB_18 specs_18 [] 8 8 255 63 91 29 ptags_18 chunks_18 = true := by decide +kernel
private theorem solve_18 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1048048 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_18 hmM_0 hmA_1 hmB_18 chk_18
private def autsB_19 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_19 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_19 : autsB_19.all (isAutWord 7 2090416) = true := by decide
private def ptags_19 : List Nat := [0x5e6d50005e4d5000564d50005e2d50, 0x5e9250005ed15000566f5000564f50, 0x5a2e58005ed550005eb350005eb250, 0x5a8e58005e6e5800526e58005e2e58, 0x5e9258005ab0580056705800565058, 0x5ed558005eb358005e9358005eb258, 0x5e9260005ab06000565060005e3060, 0x5ed460005eb360005e9360005eb260, 0x5e9268005e6e68005e2e68005ed560, 0x5e9270005ed170005e2f70005eb268, 0x5ed470005eb370005e9370005eb270, 0x5ed478005e9378005e9278005ed570, 0x5e9380005eb280005e9280005ed180, 0x41082005ed580005ed480005eb380, 0x421020005d0820006908200061082, 0x5d1020006a102000621020005a102, 0x4c2020006b2020005b20200043202, 0x6990a00064c020005d3820005d202, 0x64c0a0005d38a0004c38a0006a98a, 0x64c120005d3920005d21200064212, 0x4c3220005d39a0004c39a0005ba9a, 0x64c220005d3a20004c3a20005d322, 0x4c3b200064c2a0005d3aa0004c3aa, 0x110400000ff400064c320005d3b2, 0x12140000111c00001114]
private def c_19_0 : List Nat := [0xb0b002758b6ba700245b300285c716018b567790803e78ccf4000ca0b8d5a5d3200f9e9e65933ba80020387a81e007d09da07c0316cdeeb1, 0x4e9ac0f92891d268030451c018aa1d0c4887b0993b364c3b9100236064020d4b09e189110b092c4ed68062810c266fd65564d2f21009d528, 0x1402c444e2a18a00f611a5c018c15a22b8e130c7a60b68349448e8d204b402e5ec2d86018c305b21400e130ebb4049a4a2494d300ae384c3, 0x5a28106130d3d8103d305b40802d6209ec26438d1bbe226d64e321b90e08031130d3d8103eba69215123a34810200f170a170d50f7474e4e, 0x82886608002630d4570ce8fce3c2000d2c5e58600c5ec2c0c871b510c3be724c83b0a018ad1409ec2643971bbe226d64e321b90e08031, 0x7436515292c3003e7a706000831f3d3e72c866410004e9f8f0d5eb280c001337b08f852e4a45e220d73804019b2038c203a40c060c389d85, 0x40013304003027e08002401a1b30c00f1fc100300049d4abb00800666f591f0e0a401071c252489698200199850454c4c040108286b2b86, 0xc2019804002025c0800404a840008098060033a90cc1b20e06384a4912d30200105]
private def chunks_19 : List Nat := c_19_0
private theorem chk_19 : checkSymLeaf 480904 2090416 autsM_0 autsA_1 autsB_19 specs_19 [] 7 7 127 63 52 19 ptags_19 chunks_19 = true := by decide +kernel
private theorem solve_19 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 2090416 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_19 hmM_0 hmA_1 hmB_19 chk_19
private def autsB_20 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5]]
private def specs_20 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_20 : autsB_20.all (isAutWord 7 1047776) = true := by decide
private def ptags_20 : List Nat := [0x5a9350005eb250005a8d50005a4d50, 0x5a8e58005e6e58005a6e58005e9350, 0x5eb158005ab158005e7058005e8e58, 0x5e9358005a9358005eb258005ab258, 0x5ab160005e9060005e7060005a7060, 0x5a9360005eb260005ab260005eb160, 0x5ab170005a9368005ab168005e9360, 0x5a9370005eb270005ab270005eb170, 0x5ab280005eb180005ab180005e9370, 0x5c8820006108200059082005eb280, 0x6a102000621020005a1020006e082, 0x632020006e1020005d1020005c902, 0x6e2020005d2020005ca020006b202, 0x6190a0004c3820006e3020005cb02, 0x5418a0006e10a0005d10a0005c90a, 0x5d1920005438a0004c38a0005d18a, 0x4c3920006e2120005d2120005ca12, 0x5cb220005439a0004c39a00054392, 0x543a20004c3a20006e3220005d322, 0x11140000110c000011040004c3b2, 0x1214000011340000112c0000111c, 0x1764]
private def c_20_0 : List Nat := [0x987001c3d2df80243d2a39ad400fa8147806ed418f003070d1a01f3f203400b1af9f8f1600b036f54037aadc0540a580162958a008b10c56, 0x5a447a44534180293a796aaa96a616369536a0c88f488a68300701ca3a7d0cc0600f046e0d93f9474fcb0602a040ad82006d38f007e70f20, 0x34040111c31e3e20300287a408809cbc78006ae1ce085aaad4c645ae700428235001808d1cd8501380966e040172b162190800a0360d0b55, 0xa0a68850070127161578410660b90c080024e15784167213a102000b385aab250182803938b5554c82206604586500800faa59c3b020828c, 0xc0d5550a3613a12200030c1801d3f2e6210c0019c045155562b031825090484696683000ce0228aaa851ab18c1728054227251a59a1804e, 0x20400608100090ca83001a243331a0060342340090c2990c0020b0a0022a89000a70800082ab0400282040030328aaa851a20c41721c280, 0x10083181c080020a881000844f040020a12a0200022c2001a08205]
private def chunks_20 : List Nat := c_20_0
private theorem chk_20 : checkSymLeaf 480904 1047776 autsM_0 autsA_1 autsB_20 specs_20 [] 7 7 127 63 54 20 ptags_20 chunks_20 = true := by decide +kernel
private theorem solve_20 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1047776 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_20 hmM_0 hmA_1 hmB_20 chk_20
private def autsB_21 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,1,2,5,6,3,4],[0,1,2,5,6,4,3],[0,1,2,6,5,3,4],[0,1,2,6,5,4,3],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5],[1,0,2,5,6,3,4],[1,0,2,5,6,4,3],[1,0,2,6,5,3,4],[1,0,2,6,5,4,3],[1,2,0,3,4,5,6],[1,2,0,3,4,6,5],[1,2,0,4,3,5,6],[1,2,0,4,3,6,5],[1,2,0,5,6,3,4],[1,2,0,5,6,4,3],[1,2,0,6,5,3,4],[1,2,0,6,5,4,3],[2,0,1,3,4,5,6],[2,0,1,3,4,6,5],[2,0,1,4,3,5,6],[2,0,1,4,3,6,5],[2,0,1,5,6,3,4],[2,0,1,5,6,4,3],[2,0,1,6,5,3,4],[2,0,1,6,5,4,3],[2,1,0,3,4,5,6],[2,1,0,3,4,6,5],[2,1,0,4,3,5,6],[2,1,0,4,3,6,5],[2,1,0,5,6,3,4],[2,1,0,5,6,4,3],[2,1,0,6,5,3,4],[2,1,0,6,5,4,3]]
private def specs_21 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18), (2,19), (2,20), (2,21), (2,22), (2,23), (2,24)]
private theorem hmB_21 : autsB_21.all (isAutWord 7 1048056) = true := by decide
private def ptags_21 : List Nat := [0x5eb350005ab350005e9350005a9350, 0x5eb170005ab170005e9170005a9170, 0x5eb270005ab270005e9270005a9270, 0x5eb370005ab370005e9370005a9370, 0x5eb180005ab180005e9180005a9180, 0x5eb280005ab280005e9280005a9280, 0x5eb380005ab380005e9380005a9380, 0x6e2020005d2020006b20200053202, 0x6e3220004c3820006e3020005d302, 0x1874000014340004c3b20004c3a2, 0x2974]
private def c_21_0 : List Nat := [0xa1d3577210c481b02305e9044e15c04d76e64c08c19d96a478f3447e80018d039d7d96831229c08c19c10288e3023a63, 0x80f01b34e02304d40e75f4910c488d0018e849e44490f35f3405519910164a648005d3579e16149a80230c4827023067, 0x5e72612406149890091651408c13c230a75f6431220808c13c279912424b7c202378211d8494e408006371a85d0c424a, 0x75f65a0c488300206324819d7d24431222403829420018c224c29d7d24431220808c13494917a41057c72e524004d745, 0x14308184100325c0c01020d70c01039c500438510008174400965a0820018c238391e14711f080081263206]
private def chunks_21 : List Nat := c_21_0
private theorem chk_21 : checkSymLeaf 480904 1048056 autsM_0 autsA_1 autsB_21 specs_21 [] 6 6 63 63 35 14 ptags_21 chunks_21 = true := by decide +kernel
private theorem solve_21 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1048056 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_21 hmM_0 hmA_1 hmB_21 chk_21

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
