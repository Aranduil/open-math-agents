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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 121504) = true := by decide
private def ptags_0 : List Nat := [0xc00f28b1006918b1002b18b1000f18b, 0x5a4710005647101400f48b1800f38b, 0x568710005a671000526710005e4710, 0x5a481000564810005e2810005aa710, 0x568810005a681000526810005e4810, 0x5a491000564910005e2910005aa810, 0x568910005a691000526910005e4910, 0x564618005e2618005ab210005aa910, 0x5a661800526618005e4618005a4618, 0x564818005e2818005aa61800568618, 0x5a681800526818005e4818005a4818, 0x564918005e2918005aa81800568818, 0x5a691800526918005e4918005a4918, 0x5e2520005ab218005aa91800568918, 0x526520005e4520005a452000564520, 0x5e2720005aa52000568520005a6520, 0x526720005e4720005a472000564720, 0x5e2920005aa72000568720005a6720, 0x526920005e4920005a492000564920, 0x5ab220005aa92000568920005a6920, 0x5e4628005a462800564628005e2628, 0x5aa62800568628005a662800526628, 0x5e4828005a482800564828005e2828, 0x5aa82800568828005a682800526828, 0x5a473000564730005e2730005ab228, 0x568730005a673000526730005e4730, 0x5ab240005ab238005ab230005aa730, 0x99062010910620108906201005ab248, 0xb9062010b1062010a9062010a106201, 0xa146201099462010914620108946201, 0x94462010b9462010b1462010a946201, 0xb4462010ac462010a44620109c46201, 0x89882010bd862010bd462010bd06201, 0xa9882010a1882010998820109188201, 0xac48201094482010b9882010b188201, 0xbd882010bd482010bd082010b448201, 0xac4a2010a44a20109c4a2010944a201, 0x944c2010bd8a2010bd4a2010b44a201, 0xb44c2010ac4c2010a44c20109c4c201, 0xbd8c2010bd4c2010bd0c2010bccc201, 0xb5222010ace22010a4a220109ca2201, 0x9c883010ac48301094483010bd66201, 0xb5083010bcc83010acc83010a488301, 0x91ca3010bd883010bd483010bd08301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd0a3010bcca3010a48a3010b9ca301, 0xac4e3010944e3010bd8a3010bd4a301, 0xacce3010a48e30109c8e3010b44e301, 0xbd4e3010bd0e3010b50e3010bcce301, 0xace23010a4a230109ca23010bd8e301, 0x920c4010bda83010bd663010b522301, 0xb20c4010aa0c4010a20c40109a0c401, 0xaccc4010a48c40109c8c4010ba0c401, 0xbd4c4010bd0c4010b50c4010bccc401, 0xacd04010a49040109c904010bd8c401, 0xbd504010bd104010b5104010bcd0401, 0xb5224010ace24010a4a24010bd90401, 0x9a4e5010924e5010bda84010bd66401, 0xba4e5010b24e5010aa4e5010a24e501, 0xacce5010a48e50109c8e5010b44e501, 0x9c925010b4525010bd8e5010bd4e501, 0xb5125010bcd25010acd25010a492501, 0x9ca25010bd925010bd525010bd12501, 0xbd665010b5225010ace25010a4a2501, 0xa25060109a50601092506010bda8501, 0x9c906010ba506010b2506010aa50601, 0xbd506010b5106010acd06010a490601, 0xa49260109c926010b4526010ac52601, 0xbd126010b5126010bcd26010acd2601, 0xa4a260109ca26010bd926010bd52601, 0xbda86010bd666010b5226010ace2601, 0xaa507010a25070109a5070109250701, 0xb4507010ac507010ba507010b250701, 0xb5107010acd07010a49070109c90701, 0x9c927010bd907010bd507010bd10701, 0xb5127010bcd27010acd27010a492701, 0x9ca27010bd927010bd527010bd12701, 0xbd667010b5227010ace27010a4a2701, 0xb4528010ac52801094528010bda8701, 0xbcd28010acd28010a49280109c92801, 0xbd928010bd528010bd128010b512801, 0xb5228010ace28010a4a280109ca2801, 0xa4a290109ca29010bda88010bd66801, 0xbda89010bd669010b5229010ace2901, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1c4000001ac000001a40000019c, 0x204000001f4000001dc000001d4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x604000005fc000005ec000005e4, 0x784000007740000062c0000061c, 0x894000007bc000007ac00000794, 0x8bc000008b4000008ac000008a4, 0x8f4000008ec000008dc000008c4, 0x994000009140000090c00000904, 0x9b4000009ac000009a40000099c, 0xa14000009fc000009e4000009cc, 0xa5400000a4400000a2c00000a1c, 0xab400000aac00000a6c00000a64, 0xaf400000aec00000adc00000ac4, 0xb5400000b3c00000b2400000b0c, 0xbcc00000bc400000bb400000b64, 0xdf400000dec00000de400000dd4, 0xe4c00000e3c00000e2400000e0c, 0xe7c00000e6c00000e6400000e5c, 0xf1c00000f0400000efc00000ef4, 0xf5400000f4c00000f3c00000f34, 0xf9c00000f7c00000f7400000f64, 0xfe400000fd400000fcc00000fac, 0xfec]
private def c_0_0 : List Nat := [0x1273c01b1b0d8ac6c83ed346e800c07a9c1ab25ab9d65b35a2c6004da684bce004ee782809d16c800b158e9b62006c4da17a71fc6b63006c4674e0c0d1016200586c46e3ad8ec961, 0xb273ad565b35a27400a5d30673b004f2994bd8d85927e1b868fec80e0d39f65b35a2d53b9d03e7400d8d86c6c93f0c46f4e3fb202f4d0d73ecb66b45aa773c078b28b3c006c61c99, 0xd9edf69b6dad9001b1d95476763e2d92c600d8a1311bddfe27818be1712c800b56c77b77b459ac351dff1679c0e1f06c600b9ddaeb3c006c6c33ca5d32753b641f46e350d2003c1b, 0x5d4324bbb5e400746887eec0083c88c5750009cb27b5a826d400e3546a553d8ecac9b9dd6cea988b9e26eb8dbb63af38fbd64af993bebccda1886a70d4f300439e653798038d51, 0x4fe34006d0c25d418b959ae54f1079613f8b001b293052f162018b00624da184ba80c86a95c313e6003bab1200be25d406435486189f3001c2eeac4800101e75c852ca53004e937c, 0x1ec3ea00f2593e52500012ea029a8001b1d96f67551df6cec76479ee6efbaddcf379899d002a36abade433761c100f61fc4b3317890062ef897506340e964f9631600953c41e58, 0x6331ec58b006c765badcceea3b3da6df6bb6c68018cc79dcec01b1d971ac951d9ee774f3bbcf313cb587339aa00cdd44e595a98b166d7d454a58b00459f653c5802a2a02c8e2eca0, 0x9d00274f36331e776279802758bd8ecb7b51df6cea563c6d4de7c7bbf2279c9c4d5794b0abd6ab78fbade4335d5057abef30016422273de3c01b1dee2f7cc663ceec58b0062f1b63, 0x8e15cab009d8004e1fbab449779003cf6298871aa1c0079ec765bd3e6fac7649d1bd4433a68706a493958800f3d8ecb7a7cdf58ec93a37a84da4aa68d036739d80142a2dc52e981a, 0x870d6ef799e32c4d62289896b8b0045896d156b94b2b85b8f2c40079ec765bd3e6fac7649d6cea26f51286774e0d58a9a1c24a20e50ebbcf2f2cb13418582e81c7a920a2cb0d6462, 0xd96f4f9beb1d92758b25284db4d0d9cd133bd9d45942686dde798d8ac6c96d1732acb2b72b0f2033b00144c4b5c680276f3d8ecb7a7cdf58ec93ad9d44dea250d38354d0e1251072, 0x9d80362f351286974c0d43801b179a8a1d0d4d8729d4c36c3401b179a61430e35270374ba69b61c00d8bcd43b2de9f0dfbed9d8ec93ac59b4954d0da2677794c434d53a003ccdfb1, 0x700362f3798037bb279a8a750dbbc3a774d368c29c1c3f9caa3bed9d48933ca9d72ab5babd69e60087436ef3ad8bcd44a1d96f4354e1886d0073a8efb6752254f2a75caad6eaf5a, 0xbb12c9600a954e9600b05c6e583ca6bb63acd1eaf4baad36a7513b00582e583ca6b82d3aba9644e7b9d0002d71b04361c749d001e64887001e62f86801e60e0b60f29750b0001dae, 0xbe985d69505c782612a536cb811139ee9c0042a44c2eb4a82e3c130941a94db109704ebaa6802c171b960f29ae9d85a964ba656ab75c37e275b3b00556af4c0012cb2273d92c0175, 0x9e252ab7830de8ed7bbed9000c73f8d6c60079871466d181fce479a8d48924ea9d3ab34c9e5e2f57baa986fa91ab801d69505c782612a455400f3ae546a553add6a993cbc5eaf74d, 0x4463596268358a2c2c171223cdc6c916c40079ddaa26dbb9bc93791d2231acb13459b248bb80312bf053a23c5e0941a94562c89cf78d0cc4aee003b2c31376003ceb2a3a8d4aa74c, 0x309dafb79003ad2a0b09c7b160037aa6fa61293ad2aff6602c20e8830f0d2e59c103120024939537700546a55336d32b55bbb5ddd76237d76bd5f50066eafb2cd8800f3a89b49379, 0x271bf134cbb568c35baed7abea00cdd5f659a9001e679a8a8e7978bd5eefa6175a57160b8f04a94db138450589003ccda1cabd8ec951518d6c53c4a5e2f57bbba2313796589a0d8b, 0x79d46f22f2432dc0261741b120083d1280517bbecbd79003cea3a0b554d1e38241ee0e1fb2001e672249bf416aa9a085e1f83d5c001904c8aa6000e1b6af63a8d4ac953bc9c8f249, 0x51ce3c13d48020da814ea4271e0502e6fa8001e9123fd4801b6126d47815370591513a800070db571addd116437e244ecb1341b24e88f4da685e35baf4600054de6a4205a272400, 0x2beac007fb18c3460079871466da95972da4b0e5f4b51cc69b33a7cd66f3b9ecfe8c60723c9249da8d48850ba0b554ef2821954801a9d502cf4731fea401369a1af540075c866e3f, 0xd76569798a6666b59aade6f399ecf838e55724d701c00a96bb2983b9580386d180d6c57752a23120e07000386d51d49089bd1d2ea9ac4a54801ab7fe2caf068c1ab580030961fb1a, 0xbddf4c2eb05a8126be19ddd02880f95d3d52003ad2a0850002a34ba6566b44badd72bb76af282be4b0026937544a24caea5000701c1a5183800a551859460079872a560b8dcb0794, 0x3ce77a3a883948a236d4b2da4cbe634b99d366b4f9bcee7b3f64d013ad57c470e2a4009de8c1ca225a512752181c9044e0fa1d3e57a9001e60e9da91466d5168c9694a8cf2f17a, 0xcb677319bcce6aba00b554ea60079d46b3a7d269b4b59003cc1d3b5168ea34b52d4832a3521b6e69449dd27975bc046f57bbedf8c2eb503ec177f66148a8888d9390e712a8cd6357, 0xcde44e59c6bedef1689158960079cec1da3a8d2d4aa236d483357a6566a7a0cfe7abb75ad09cb35bc6ad5f7162057973001a958e2d52654800612c3616049ae57800f3a8d2e9959, 0xbc5eaf77dbf185d78b5002efee88f176914a13a0422cc6d9489c882580104811aa0400f3a94ec1da3a8d2d4aa4511b6995925d773d9fb26809d6aa9a3af838258027751a5d32b24b, 0x542a30e72c355cad730e9d64222af902253544d02008cb3c461467204000c9847cd6145fb3c4a698992c013b07288961707001e60e9da91446d51e8ea34b52d4897734a24ee93c, 0xab562e774ad56d024937d7102000bceea34baa245306d075421d0d512855ce5181bc968147465b0cf2a0516b048fd04ca66172f9962340800d4528327234fe098544a3c93ac8148e, 0x3683aa04817a89cc8e249bd0a30a90308f301780194ad59b10a4628db5c4752003ccda0ea854490e617ab67773ba05d22a1570c0de3a75a54160d9c189b0d712a380151a585e7754, 0x6c15e08120a49ea600a85461d0d573a5f00a1d4e15e626c3644d520005e7691071b4926f428c0908e599847cf8240008c0d9823800953094d66892311e6048003cea33bb9dd02e91, 0x135480150a8c39cb0d57636a4d81e400c2575d44c4c48001b41d50a8c3a1b3b0ba894291179215ce5181bea60c983a41a3c4abf8c22f00542a30e72dcee9521e3f8c2eb4a82e7062, 0xa8d2c5f4c3683aa10d9d85d44a124124de30ae2e47ce9050326d5aad920002f3683aa151874367617512855ce5181bcec4b244d81530a912000e98f8f024148033e4e612b82cf513, 0x1b41d50a8c3a1b3b0ba885e59242b5cd5257394606f3b12c74eb22cdb1ad86b89496003683aa1518739a1aad9d85d444937a1460ca5c8fdf0ba10c1a262916004aedb85052a400, 0x57ae87f530041a434110849000d05c9ea40025d042414a3a040048a3d14d84b0004c5880240027751a59235fb017d32b22f001b41d50a8c3a7617512045e4b6894490dfa9051c048, 0x17800da0ea84ec2ea1510bcdc7c870c064ae24a1502148fd04186c59b6cc03e7c05c00ca40d40dd0e571d6a448a49657353108a5b48e1fbac8e4593a0400e644a387d27748291c00, 0xa84ec60323f9c8f2826554492198721545521fb995e3e10ba60c0a23180592718001d6f81f3988e2f4741a8221091ea4e0ba9001027a148b1b52722a38001305c9d02002fd05b66c, 0x288f92d570051e93272c82d2f57005414d0e451bcc23f5855811307311aaf21ab000261066368ca449c55c009046c3aac004d896271835548002b245049000a8a994c000ba8cda0e, 0x898b9c0595c15c7900530004b04898b44ce05796474ba530006017519b41d509d924de1953438e88a869d4fec663922a4514b559d6f8ab8f88ee62480146f8ab8b60941129b136db, 0x5dce767aa80ae58898c00061293e220570b800db3b075402ea3181251072464391e19511f0de76a5a99286175be12a5705c1226122f9a64e0e005421ae5aa532b2a665ab44d06, 0xa8d2ea94cace34a35d5ae78133bd055800f3cfcec00941826d10a0379d8723000546e7749e126f46da843a1a74be98472eb7c2807d1d730bc224768ca8c4a0003cef66d003cef049, 0x9c4d8c4d98d95abc00a8438a0af730e6b18d28c00095e75c86602e2f0288d27af003540ac947cce1266d7800af73345b31b2c89200ab025600151a5d5299593a559a211b5476ae00, 0xb1001e76caf802c07cb6d780150a8d2e1b0e185529959ab9bced5e441c94c30005421ca3511bcec501cabcf35e1341912d91704f1b9293cd0835e005421c50730e6bce97c0288cf0, 0x93828cf2d851082eb35789ad800061ae5b6b00584f8c663d7acb660f5a1015fb10ac5941b20028f4507d8800a318584fec663d789152b2d9ad15f25d1e822d18002bf62af801e76b, 0xc00f5b5720003c293eb6002a151870c142a2379dad96d0b9b0293e0b8002f270b802920a96cc1d24205b9912673233615081e05cb9000b800196b985b40150a8c3a1b0690d04296b, 0xb2002a15187434e81eaba912b73ba4f0937a36df4c2fe2f41a82532b04a0486088f5c376005406164a8c3a1a740b87aaea4b9a56e93c24de8db7dbf185fd6ca4846051dc114f0289, 0x95025ce6129bfa2e56bb80138c663a0048484c920016442285447c3b04a973ea0d50265b4adc80030a8592a30d875caeca1511bcec128fcfa820a0996dd6f83d0b156be588f084e6, 0xb6db24e84bbb1900248cc5cd4300052549028e9a8c90a75cc0ac53051ddf824b52010800b22106150b9079489cb6db0914bbbd52053e4a94deafc2e920009c4243a970daa1d12a11, 0x379d82e1b81c7a800a748c27a5c2abdc900098cb62114328c0001757a246cca1a09206170013c74ae3d0d82e00a805ec1710b4361c740b00090303e05c2e002459061500f589489c, 0x2455d08c1518752b608e826c807622bc6c480013c9ae5b200274840da912b608e826620a9c304d63462b04013a7b845cf493083d29600002423227b8027b4008a10013a0705942a2, 0x4e928a3072b9ca881b32c4b0488048a48749bf07972004e92b7127b947afe7e186e2009d256c074072bd123665090590f7094c22f57e4f8bb71005915e361a32ac0009d1d01c16, 0xa109e8f48365dc013aa8d2c253ea109f5f48d804cb695a6566e4009d0382c48b05c542a23b04a091f9f508145c964bdd0f92ac4a1e6524002740eabdc43c94b913dcc3e7abfcc371, 0x74767b45b206c4e9091026f8009d0383b625209ed949bd80274480705942a23b5caef40814768a2783c88cb79005e04f40a4d90d8e1a00027551a5ebe8fb00a169294cacde0013e, 0x98cbc0d80004e9cef5be4fa84f713a2b5e1fd83dc013a0917548f40ddf0013aa8d2c1d77bda8ef94073bd5ee8a4787c9f54732507d40004eaa34b075f280a40f06d4a840fa2a8000, 0x245e680f751875496c4c87e29074509c23028e81c132398ce00d126ad9088e60300275544ca712a922b264013aa8d2def725206c27800f295ee000fc4a29074509c23028e8201324, 0x13ebe91b03607e46073427e460091ce08123004eaa34b0728d421d52266d81f8a41c4e484e81c192d7b802464098ce0cc9d004ea0ea18946d3a8608936048935120013aa8d2c1c16, 0x2e09e8b79004eaa34baa5303f598389ee4009d05a46a23b5ca48009d54697235207836135287e29078909ef20b33492624091802592f041024979004eaa212b94123f3ea139c1411, 0x3a90909d0a120013a0906d49820044a5e66c0800ed7dc000274a1515e6f200379d876ec2010e5b34055e4013a035441c167bc92ef72b9dd08122bc89deb472f9dac49492001d922, 0xc180304831b2098807c10003c08413146d820039e3a5cc00031f6a8ea74013a0354697afd8122995924002740e0b5cee8409e3b26249bd1b7005c1dc0a3b3ea29bca914c0e09461d, 0x3d818013a075440d7992058909db9dd080ec98e0304119f63c3c0851b158236c1b29887215918e248004e94983659cd8a4f3590989381691550dc15e3c000e1b329883403cf54612, 0xbc80274c151284ca988843cc5249bea8cf9292000153606104d0889200274a250cb6580a6080275603a03aaf7104cf5ce11a483cb4942400275510701a49792441e4440cb65c7156, 0x86d8090a1511bcecc192346f20a7447825049f173051bc1c3c90003518ca4d9598e86cbac1800ab012b0e9b38200039d31f094f6065cbcc4238535d0d848cabc800ab002d0e4aecf, 0x2405ee33d8f045bb49364adc245030027406869216a0e0b5461d6050a88de7692171a2544c1442e12a504cb6950b802c11e0b82817390b80274a250cfa7a1292002740e0b5440d0e, 0x3f8953765b35a090009d03948804825c6c4f3fb941e0c1eb3d66f429240013a080b10048004e82e2b9f0469410162002e009d4f6061111d26080f169fc2e000705aa20686c38e960, 0x47801e78c24002740e0bd84913d8f40c471047a006c243fc6ac565b357ed017004e81c1e0828d1e7f0593c6cb468158a6f447802740e0bd84ea2b8247e7c238792295482cd7d201e, 0xd5961fa1f8e15c2e009d0703ca40b002740e0b018f8c60b8d1001e0da8c0c009d01abcc7631f2c275370382c17870e1d8405dd96cf88b4d7f1448c76411f9332c5224230b801e791, 0xb12146a40d038e4792723e7b0312419126c1fd1e92954ea3c013a52048594aa43793a3f4aa3c013a51a9034171b1c89c4f4489206121637890009d1ccf44f392206acb86dc92861, 0xd61603f167980274060b58c90a3520691ef3448904d0344048584e6f23c013a030d42ca30d58ea20e482204d06160ba7b1e6e51e920a2289c22c39b9d080f3000189c5054a40013a, 0xb4984a63b8043cad690039de8432b4ce1e64b480274ca391e61b724a8fcc2897e160ac9b8d87ece009d0182ca35206ac648479ccf4f31a9c8f23f478027406b1a8d969086dc91094, 0xa8839e6264e5e6e694ba186797d249b6f490004eaa34ba6626b29dbc8027551a58392a7aaa5306d59c4a76e2009d0186aa35206ac75107224e6261b2209ca97343ad2957d8e2d200, 0xda42c751a58d46ccb86dc928b461185e8b679c7a0684051994a9e0fa78017c2f52a902779800160896240013a0305ac68fb3a402e364780274060b58d46a40d23ece35b4a411171, 0xb8d45cd0e3cd2d46617a2d8bcde68048ba5652a1ce2fd8900eac8201802755173438f2a34852d68ac30bd16c5e6f340242b2b29595120fdc4013d81840acd05b002740e03059468f, 0x478182d63a8a8c1c1b48278e4792713dcd0eb880dda8265449082c1cb79522b4f001e8e77343904ca4202458ec6f0e0bafd8900275518752d4772769025f39052950e1fc0bb4013a, 0xa8d2d460e47a79521a52a7416088eaf82033831c4484c27350e4266a002755151bae421009d162461305f6926d4edcee93cbd1253a009d250f29d1752624004848420139eaa4013a, 0x52b5224eb908402702a2dc49c71198d4f2ca3009e9216001c910353532e1a1f8b5c4013a03059460e47a79521ab1d4416089a4757c1019c18e24c27221ca69204e224009d0182d63, 0x962fc14d4003ae425b54802741650819441a0e1d8de0e814767a8f441aa0c13448e884eb4f00274165128424060e1d8de4e280e5bc7909da51e009d0181c1651d8ea34b47a79521a, 0x89000e4791ca78013a0b2840ca20d070ec6f4f2a624501ca3cf31eb482d1e009d058ec9e54a840ca20d070de7c071c910356a44ad20b8f0482706a45284c2765c48003a213ae2400, 0x9d289481e0b00274060b288f86f3b0711e9e1a8d996d486ad2e4614a018013a0705942a203068de760e2786ad489109a8009d23c2ca103288341c3e0d46d696582e3c1209d229427, 0x6a409972c15436e742a4c8aa17409102c692b48009e3d72d8c00c965c4a5800b943624000303840258835000160e0181c280a4f91e009d058380e0f075436d90cc026150549c6c00, 0x30dd680e1a86992cb61434157274479285e30c85faf3c080274061bad01c161b23c388039da59e3f27d42db21984358a83b8829420973c7553790049de05eb88027551030dc1c20, 0x21bb1e600b1b987c3c72d00013a073d5cf0db93f122f3a05dc862d9151c4ef300039ceb46290ec0af7a13c7ae5b0002740e7ab9d92cb86dc9f89179d02ee432fc8a8e27c100274a3, 0x8fce66e1b0910cc4f481b64ad7200104a0f09b4e086628db64ad6300039eaa379d4280881f141c8e6873cc000607080af10a0002740e7ab9c0c375a60ac0f3371d5001b7a5021c38, 0x518186eb407606e4611d250e72c6a26d117790b40365387c08ad001d971c37200184b6138ecf6c61b054c2ee009d6040c375a039e694963511172281cee4009d141cea34dd8c1530, 0x2b402ee0068040273e9e8b4370a9844ccc5b004eae4a4518186eb4071847494963539c881db40b6138ecfa7b631686e15308999876001d184a7025496c370f2b400765c708ec013a, 0x4e80c375a5c87635649c4f0cb96546964e4a295101f2c15e383b004eae4a45128c0c375a03876e779a5258d4e7222c6502ddde43600dbd0ad0f8d88876000804e7d4516d261459, 0x851645500c6955aea9004e9c50ea5c3698c5abd650a6568c6dae592ac02c000030dda96964bcc013a030dd680e1d8583836401cc74507aa3d9e20a035204cb960aa1afea1524ba3b, 0x5e802f381030dd68f34413d52a9004eaf2a3c0cc015211d8186eb4070fd2971232a67c12a3d25b4591ec0152009d54076e2875e40c374a4b2a4d490a8c1ca973bd6c0805e84e8f49, 0x30dd5273c0af4363b0726daf1f9ccdc2462a4cf53e2a08abd16404580275794d8186e73c0a8d680e05479d01209cfa94de680a88c5662cda36626b802a1219804c152723391cd0e, 0xfc344f07458027579c08ec0c375a039527345a2040d48121658104a340b08b000186ea939de702a31d8397a1b45881a90242c421ec965b0820683354454e19c4d8808b004eaf2a3, 0x30def28b442f548a251ad0262b2ec85624fbe16ca65b004e8e278960f928bd004e80c37070a2053e100b510713c4b07c94548027579518186e0ec0a2c51029f0805a124db259745, 0x29b5c27216813cb6006d49c88d7004eaf29451a2d48a90740a3ac21d96e8eda2c8f2005b00526181332cad84009d03a05794422d48a3030dd68132dc85ea4f29b4162009d03a7d02, 0x1bad01cb19e86ea05b308fdea3e7139a1c5b004eaf2a345a901cb19e86ea03b6d2a68f028eb080c375a250b6e22cc007b0e7316c013a0740af28845aa548a31d8186eb42dba5ea46, 0x8341461b4426d28c273bd162568fd22950f8d918b26578ac400538795a00512e43184009d341461b71379ccb13094d290f1c15a00b60006deaf4be2d962009d5e5108b5228c7606, 0xe16c013a030dd6979458ec6ac93c32e58bda8d2d288852960ae1f8e0ec013a45de40c371db50f12ca025076009d5e516a95228876061bad01c882d842424f5b2c4c23e7a8ec013a, 0x32c7a361211b3952009d398ff5151a2cc25844b59a05709bf62438652e0662381a2c013a731fea28b2bc05fe384580274b4731fd46ce43b58241a81bb448ca458007e4f759e00016, 0x4d9fea2e68728cc2e754ac56c1a51290e21b19ccd94090fa7d16007a156065e2eb796c0030b390ed60917c350a7a15962009d1fea30e51bf624386520970ec198248043514dd0a0a, 0xa64dab959ad56d08001d96cf28241002743b03039467f395449c787343916eb5a2a5daca41211633d818a448d04100058126f2c4013a511c5082c15b7908009d06836a454802748b, 0x915a068b004e8fea30d9cece3461002743b3c9c8fea3413ad68844586c69674580274b41d9e4e4783fa8c0c0e733b594b19ec0c52246822c013aa8d2c0c0e1f3a5eaff051187354, 0x700d68b61f3990e71768099402000181c2381c3c580268008013aa8c05ff121c55d6c009d1e4e47f3080dea3e01802743b3c9c8f07fa8a8d040e45985ea3e7343aa0c25b3d208d6, 0x4580274021b0ec0c0e469cd1221810a6423465322242ab9cadc3742000c013a410ec1ca33f9c8f351a59e116a252294041ba82761d0d57808013a1d9fea34b45a9548a23c9c8f082, 0x14ab9eacf81160ae228e27400033c208769db22baa10d4e8027551019e004360b208760e875409aaa1a2d0c2e745a0d8a4004cdd420c054d93a009d20aa30ea80081d127ba46477b, 0x18082c821d8181cb3064b63e070a2864812a4d1c54b92e165229d000082c821d838069d59832db399b93ec84d2038c06009d00c0436410ec0c0e3c274dcc8400d2a0eb90c38c260, 0xb20a3e145535968731f9619eaa002a804164147c28e998274063b0303843108795caa24679dde8ca640e42485bdb58013a01059051f0a4de72e94e8d9129c3c1899f1c2baa8013a, 0x5735c704087475827b5e55823076080274c4206597936cb82870a13d825ae00a8a9d4e009d0082caa062740636072d0e680308fea2e77a0f5ca8b62a0c80099b28414d6002740436, 0x1d81a246e5e38880ed50c9014291547a9412710000416410181d6c04b81da2a813b4007445089da009d00c1cf4413d40416550313a069c029436c67ca8ae2a824f4bae2004e94ec4, 0x550313a031d838c2e77a0f5c6e58735d16755e0e080ec4580076a76b0082caa062740682030398312712f1db029f14828cf60800522a2d4adc04076802740e73b580416550300682, 0x7b8ec0003d54e180621a46cb0577c0d80067123000600030387682010586c034eaa818d6459e112218843ccc2460008013a4e8086c1641039829530a2d2289b61619e8b004e80416, 0x1b001b42c091c06c00030dc040e1080e210f8bb486c4501802740e015ac0c8d39a246e218800e1f171b0edd31f1f15c28e685438245da81dc683b000186e0a43111cd0ea80d194c8, 0x1b28c068d39a246e213fd9c490f615421ce61f211ea610180274a3010188e4f280fcf4f81b80c7c7f830bece8e018000406075ac764f280fcf4f81b8f85e03830a67c3622b024e2c, 0x1780004031b0f87647279405e7801802747851a843c780002d0327a0848f00001391cd0ea8075460b0deaa5e401d800040e7a985f1010ea8c161b8f240261292528b836004e80c0e, 0x3caced681004e80602030385eb31d8dc3a4f51a50161b966a9e13848479a9240984936d0a4528c42a2cc6d74561d80274020303966781b8a11f3e4a0b6583b000081c6b23cb47646, 0x8f8acc82d8544c0201004e902061ba02a10d65b510751871e8e6024799904128549cce4589aac4666004eaa34b010394299bb5264e1122b6904008247e837122828cc8633000040e, 0x1b8d592cb962b21a94278ff1755a209c06009d0080c0e018ed023739a008e4f285469750ae43a1acb3328d2952a655eb28500eaab75a008000c37a843596d4a8c38040e22829572d, 0x744870ca7dbb0c24073eab524358ea206672180274012d80cff51a59e5461a270080c0e280fc7754a65669daad46a4ce21878ec013a010181c95aaa429a3b004e8025b518689c06, 0x4e8b67f2459c86009d004b6033fd45461a270080c0e1db9a1c43b9dd080ec914bf000b332245464810ec0150999ae64c41a8dd9666004e8025b019fea24e1db9a1c79518680406, 0x1b8a17a356a0bea13887188e90c0880c013a0b54696a551a9036a23c9856c3e439c4aeca1988d411bc68ec010d1551006009d008025b2728c34033fd44764f73438860bd54bc8001, 0xe800040e0b072d61d3c05429410180274020303802a25205810a38e82f54033f9f850356a7385f383127e18110080274010b28d480e01289201b05ea8111d0839c0d51a5a94063b, 0xe804b6350ba2128cb2c6ae1b160f85c013a008080c0e01a8ce48c4402c6e1d106a8eb02140bc6acb868aa44e02000c013a01804e41d4a22280931b0bc0001030de58356a2219e8f, 0x7c95e20302935dce2f004e81c03520042e720e00ad6a703052d91f9f284146cd54e29440152b83a000085d10cf4785c013a0b80c0c37399e9480e103ce04280b8027403030dd007a]
private def c_0_1 : List Nat := [0x7010002009d0bc021d6780d481739071020607148d4227ac70ae35004e85e0e01a90021739070056bcb2f32f121800274010eb3c06a40b9c838810700ad6a7573121c40cb2f32e38, 0x1858280e0100274060b01c2549a38a84e7c0700274a35081c0c009d1e52825893258e370180003108115dd2f53416a4002004e81c060100406a40b9c94e1cb58745e301ac08552a, 0x64b1c6e1c003fdfa610b8002c1407000020207149cef53195e41042f80800019d008d4ea31cb4d1048e468441f3e31ac2c7af2eecc2bb457ec5473c8b41c0000c0a2002751a25b1f, 0x5a4606230af57c6a0000ce805200e410ae17895843a2f3e3198f5e0f03c4a23a32f2be304e45cd42f0059ad030000ca84f9151668c2f004e8fe2564b1c6e1d004e8be0e0bc48fe2d, 0xa117c6a009d0bc05611a9a06c58349a9d6b48c0c6ca30af57c6a009d584eb1c8d146ca62183b2be32af0d8013ab08bc04e92b8d6391ab29886131af8cabc35004eac258349a9d737, 0x51876264b34c845e002728ec40c15c7c9e009d12e901c0951c9c0000ceaa14f2186d00311a31890009d28d427d0f0d10043004e86baf86c4b60170f95e283b000046b0d8909c2f43, 0xb0920650e3e3198f5e0ca2830a4400d418078fcd4282bb14febe34184c1386901000f2961a9446a00130963435004e8301e3cd492c510c0027402178d47648191f18cc727a902c18, 0xa7d2c04ea7d251fc160606942060f25533752489ef5623697afb7ea4172fe5d662c8d43344c18e04d0a002740117ba805124a3f82c0c74c7cba14a4d1c4e0200006742f75008dc75, 0x9d58430009d0040551a5c36254fb9dd028172b861461a54a1d4a4c1f07dcb1c204ca66690a000033a0a4482e5786d3ea34b0105834a10f25532580fc70300000cea2551b9dd2790d, 0xb28c05f1c28989d8351db1abd5f25d20382ba38bc003211409202a084ac76000a0095233833182032114086a009d004287e521fc3aa301160d4265a1a41720970706709630a05e00, 0xf2004c24640ec013a0085004a30e9fc5e1a1d9604cb4401a4172e1780275618e46aca30310ed0037635789d5f1d8006b1e0582a723b0004c250b1a80274140ea8ec27551290fc9a, 0x24284fa1e400921e194525ca24800006754f351605e160a586ca30242004cc827092bf0faf0c890009d0042961b29ba9f0e351d43c7c1940854d128989e46905cb890009d1a93117, 0x21c185962afdbade293ac099836195c0af7530c04b236004e8022f0b052c27501160d43bb292034a13e90c66eb639a6401c07c0a8c32babecb248000067414178ecd4583a9ba9f0e, 0xb10b05748218027401240bc2c14b080834a13e90c3c338320138c7160a6ca30b157edd6f1b14845708e368ae4c5936cd01c900d8013a0a0085e160d1f466c750d84901e4e5946080, 0xb28c0863227c0854d13116c386ca50d800010b481c00c9c8348e892d802740129050dc36a7c38907519089cef48e365a2632b8aa401ca3166023f1eb949e009d1f18cc7af07abe80, 0x278781a5b334e66e1a1118c806e688c8551d38800034f3700274983300274a12d802749c27802746e2400002ea1b0027414179206c9c0f260f84f17800033a0a1b86d4f871205f61, 0x68cacc482000505e791b9e0400351860e3651b1d4911c28989010e194085428a4b8026d09591d020000be900009d200f0009d1d4ea00179c4f20310460e200178d8284801058183b, 0x410005e364085818140c1c6ca48010781a5b9c868806237344642a8ec08c684000503071b28bc6c752400946791b880f08134a0a0432375d500a92cc868a13408005428bad261c13, 0x14dd6950e07345c0e13111e7271000510878413203071b28bc6c75430c8637540144b316a29a45921410023b0231a1800810b0503071b28bc6c48010dc40780f034b6820d408dc32, 0x179c4f8c6638cd04304200c761e2780801188d1a90800b28c06000af31d8c43afa8cf24ba40b4568141000033f40802744b25802747c3e0005e360a0609071b2a042c0c421e1042a, 0x4600274954580004030a0382c0c8f8bc9e71364980c070d198dd0d3c1f042710005818020183a9528a41ac4f261503cf87100058180e06856502f004e93614000060a03000082818, 0x502e507100008061407232914a139c42d19469e03c5b331f0442a470ca7d1d0d1911f280524000019723c00018aa380024633206e8d001c46c028c85006153013d167a890905cc8, 0x9425c003f1f4052c009d1fcfe000b0383c151796e0c1b478281728478011871ba595201889254013ab9a400151242300071014343e8e0f80004030a0581c71462409f060f16c368f, 0x5a1187b1f4d131360000bd934000100c38943c8b85b2c0e00274944a000040347a21467183340366e86860fe304b8705a82648dd30003886060752852a9059afd7854db4b0d88e46, 0x254e30d13dd44e000e008066c5184e8a88388d92879890b89018b28c2bf5e4da7090004e1ba7a324e000369c20c9a3b25230c816e69990138006d36c8c4c8fa7000362811db4db, 0x1331b4db11238653e9e93090004a9c4040347a8d10983604e8a1c241804e183f8c05d5f5a578169c9c4963c62042393a320d4f838009d2893a00465144e710c0c2bf5e4a91d389c, 0xe1c404034403a8c270c1e060431ba61906e160d20c27000711295388080745139d430781857ebc373f83890504c5d51c59313b090004600a1c326c4084498005144e710c0c2bf5e, 0xa503838000100c3e27364183878241c43030635788634afa8d044e0e00274a42400130272407112786331c582b4b89c001c4489ca0cc24008062247434f0373fb201c2c4ba600048, 0x18384f46151649c32473b0c42700008060e138703f1d8119044218d9e1681e0a958a65b90bd0364e002312a71bac3864d18108854000100cd82aa509c001f0100c4e6c0e0a0547f, 0x19c43e18180718cc7af10ebea33f92c5b4801000381f3a8080627519fc6e28961e0542da31649c328ec08c8225a46cac53803d0c01b908700095388091cec31138001f3aa54e202, 0x2f85c4e0046008070e3a07e8b460728c249d0c89cfe2a1687c013a3f0a8013aab89c008c019b023480707c50143fd2c454c0f802755911000b69d091f0ed780f801465b0f0700002, 0x9422c8e564490c013a488c8008c01344e811019b1b11b2c8c17300141bcec5068560ad011800004d13a045b11b0196aa6761bb28491c6c88d2cad18000061f13d1a906c0f8001c94, 0x8e9906c940381c00171f190009d191382e391f36c9c001b251fc0c17c9916413595a50d92f0f5b44e0036dcc502180004d88d80da274088c04e43180013a6c19168b8364a400182f, 0x5c0fc5ad9650909c004600a1cd10f8c1b11b2181cb24e4b0faa6d980890acb70380004b5219d06cb98011a4c09209acdf281bae95e5e4d938000246439b0d10f8c0871b019d09c19, 0x86cb55cc003f2c5d2bc4a3d8e354ac3000008e8261bc71b225341417e6f0487c008c01439a2038db603e300389cb24e1b2e6002d65ab570372317478bf6d1040e000117ea701, 0x271e48216076028e190916c6000012321c072eb4460591b1d0a047271a8c71cc01a033392da743e123cd1c1c5e00009a2302c9d258af28138d51c12b28f22b0751cba0042b30224e, 0x2718c60940b0308f391387d73800c96cde1218a06601a188011802182502c3603c39a27457b64d42627329724112600325b19048b9082e800048c1b01e1cd13a0c0b25d2f364d426, 0x2b8fc2f012c8883a0e1898cd0ef2e8000320188011831a588b614c1100275af18801180203c39a2741b0c1fc5d2811c9c6a8e0c596b4128f594d5118c0008c0101c6d0e3a344ba50, 0x8e1604c695a17400022ec70ae2565ae06e5963888ba002c09a58b4169a4625d00230040787344e8302e938a03957b99b23e321604d012c888fe16070c41841778c000d13514a38d9, 0xa3c84f0a3098c0008c01438e816070c68e122d8183380408000436129a196ad590dc78c780088b27e000086c947f058185e8e0955ab21e1c40002131a55eb41e978005d1385c6257, 0x460086c3003c39a27435138baca572e48259c008a90192596cba00010d84d2c57894a10467394985e4d174008c0101e1cd1183955c5d1b1c4fd1c131a4bd2c57c01342d2c9344481, 0x3a471b2573f3295c3f809644546a4044965b3f000042565ae06e5963888fc00460086007873446c5d8e364d081129f996c37287cba00010d8e8ca572e48e599408a8c4b0896d0200, 0x8e0f8b0e55722c983c133a0bab405974013a49174008c010c00f0e689d0ba7e2c1a89c4b134b168ba129a4b30918d20d84b00008e8ca57141cc3e809644546a4044965b2580004d1, 0x1812c52d92ea506c1606344e8ae5c9409c63c0498325c1918c00022ea506c1606344e86a3493a5081572e4a04157c98525c580a400023a344d44e131c55ee52820400020b95e08ce, 0x1292d96372580004255930d7e55311962e4b003f9283634834608b44b947a300011c1a8918002753c0f80118028701c604b2e8d92816060a6386338895cacb6187c0e004600a1c07, 0x318004e5a8497400160f16cab390602a705500078b60d05ce0aa00195f4960046009217403c38e8364a3f82c0c184e4c48425ae4aa1904879ce8b27950ad171800064662a1540002, 0x485d03e4936de83e004600921740f81e1c741805cae842498af4b53692ca46145955465d1898ce2e02e218329d09204160a9c8c0011e9286cd6eb408007264699c400ce848f8b8e0, 0x2a2d574623285233260b23c3c241096d7c0a2d000048c30a2c60032d242e807871d199021c86510662a988c60046008610e3a0c9f84b0cb9c121f0a15516492e802324f2b124008c, 0x6225d0016cb40a064d1106520a14b8009acdcd65a004eaac30002300407485d0600313974b4364a3f82c2f0622c92625ace6526b2e4985e0046008600313a42e807309691663, 0x132b972391c80004af3d0e8da0046212a84fa5874763b00230902f31c66a84fa5a34f0670023004031781e1c7428e356b650c0c0b65c1b4d8c20a80cd66e5f32c7d0a1ac9174ce63, 0x230042f03c38e8671d9471b650c0c008853794840b902000048c8719c5e071d944e98db286060394496c4448c914075aa9b3960337759a0944d433a23c0402b380800011a90a6d, 0x1781ccd8d2d82a6c0c4f4d083650c52cc6048706836391c80274a61c80118024e96c5e072a2d4ca053e52ea98d9acd01405000080e540201406630a23ca6215d0140002290817205, 0x871d00805180783035c6d9408000a2103a3500008082f0396c0a66c68d66faa05814008c012740a66318bc0f8d4296c090e054da6868061053ce51cba23c5e1a8d4008c010150a9d, 0x9de84ca854e96e1caf3d14084e59b8f415009b160b830004eaba1e0023008053b0bea86627d2c42780c8011802020bc0f0e3a0c032e704ad4a2350f1e09e3b46c640a00460085e07, 0x26c4c3200460080a2f03864a2b5021db458db2860441ecf4ef426542a74b70e180dd94ae5c89082509b398143e80ba4b01a2e8c0008c010145e070c9456a043b68b1b650c0883d9e, 0x960640a9d2d81d6aba32a14cc50c6b955d921e895d01a0dc4c60004600808053b6893a5b1781e1c1928e356b650c0883d9e9de84ca85182272450214d9caae9b970d0373d0f5d01a, 0xe8810a66c6e4a6830000095cb9a9874008c0c8bc0e51aa46a961d478c41a681cd1e92590680032054e96c2612940e4008c0c8145e0718146a8668d52cca1d2a8c0008c014395e2f, 0xf67a77a132a1724419b0e800020c8153a5b1781c068f0a1471ab52e4d8160a9b8e4008c010640a9d1781e1c3001a3c288828e36a6b52e0d860004600808053b274b62f03c38600d, 0xa838cb4aa4165741d2b0a1dd260505400024606408053b0bc0e301b8e41ab55c8eaa8668d52cca571abbd1e68188340002460e41ab5870100a76180dd5da24e96c5e07c6d943022, 0x3b6881a1528e356b650c0883d9e9de84ca850ccd8b84172ab86e5e5d400b004000085e070ae3432054e96c160a9b864008c010343204029d93a5b1781e1d543352cd4211a80e3255, 0x3a74261092864000502230040d0e01d3a1b99c848013081d24a090a8000a040123038074e86ee9aa9a24266093a1ec700d00014081b0d5400e00021b80a004600a1c07178100a9d, 0x148a8b2fb2c0511d8d068002c22a31fc542d15001180420058ea27a58d4c48e148a4013a528d40001990c00005020082a0d0e01c2c1b358660c69018511c88c69188e276f0bc001c, 0x682dd721098428a151780cd08723111b80d0001118163020128791c1645cd1961445e2f004eb9c2f000c46c600a8000a8c0200838070b274360d0a8bc10311b0c0324083510e811, 0x28081a312d00c38070b2743750201d012351c931563365ac97e3e1b9e4120002014041c0dd400ead438cc4aca1c80008050100c38070b06ea0726e1315a87128d400050e01d3a1b, 0x2f96602ef308340005020081a1c03a743721044d60c090b1a4288e446348e354a09dbc3e0a00274931a8000a1c0d8c4060983484d2090001408310e06c2609999ac161904800088c, 0x5183a8c8b7d9e870591737d944c1637412000392010000e01c0e000286c0e9d048342610a28bdd608058640e000281118020483438074e86e0d21a20226a141b0c080293a0464c2a, 0x1410044051a4c0c51a503459a103400070101410093d1802acb651e4660e0647c160002808123417328120002014106ca8069460e048540c0c9302400080201d1802029b2a01a, 0x6f134a0db141bd50111a20c2000012304e2d658dd8f4b115501659288e1a20d000200a040728c34807c97c1600040100a07011b012cb3d054c080058b68c0d0306a3f42061652809, 0x2300a089b07b3d3b0a96c340a8f828016ad00540002460100f8d20238fc58131e828009d61c26000282012100647e501a3596e4c0f0800010050101c134a5186a091fa09a11046, 0x570447c4307001180d13838167f1c52c45542c945a20b0001c120da5520203609a2cc2fc2587f564906801180709e182815278ef0b193c23426009d6102a00020c06c14b28283014, 0x6f0d07e7a07000088c180d81a09a55201c5908101794b05550140001014080d650243a101a0cea010000080ab8568f9ca4c1e5056e340800008074600860364805d1774309006474, 0x8000343008001231050000a080482c140d0647e501a3596e4c0f048000e0905d22940e2ca2c1a79391907ede068000404460200a07058281aca04ad500102016818a3390688d41, 0x5009180105c7cb40d0d0cc765b0330f1b2620228220d000200a0a0380918013ad2d21748f868665b03265872631100228a06800060a02820186851c10340b000240603000240801, 0x26b719a4711b150914310340002038141201020341d501a32cf4733c0ac9a226e1647e80070000e0304029180401014761a19a8d960c1a169878d204595a24263541c00040140607, 0x65afc6e0f0003404ca070000e0a040151802020041c903add2960d0d0cd465b03265960c5f87c68c325df88062bf9d22c4e10834008c03814120a0100c080e485d01b501a32ce62b, 0x8001404a8010000604014340a000340e703b818f4731e8180008052301c030681c0a0407894214b4ca8c185a380186e265f226384d2298a6606004e8fa100002014020728c1806, 0x412036e0040001011400200018041aa800800020e1b8040002020149a03000080e890100002030709804000101c0a04050200c0906804060e65a0ce62526c1024dc282a09c20, 0x8020a8f8040001058080001030202401]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 480904 121504 autsM_0 autsA_0 autsB_0 specs_0 [] 9 9 511 63 824 44 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 121504 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 243360) = true := by decide
private def ptags_1 : List Nat := [0x564710005e2710005a27100c01728b, 0x5e6710005a671000526710005e4710, 0x5e481000564810005a871000568710, 0x568810005e6810005a681000526810, 0x526910005e491000564910005a8810, 0x5a891000568910005e6910005a6910, 0x564618005e2618005a2618005a9310, 0x5e6618005a661800526618005e4618, 0x5e2818005a2818005a861800568618, 0x5a681800526818005e481800564818, 0x5a2918005a881800568818005e6818, 0x526918005e491800564918005e2918, 0x5a891800568918005e6918005a6918, 0x564520005e2520005a2520005a9318, 0x5e6520005a652000526520005e4520, 0x564720005e2720005a272000568520, 0x5e6720005a672000526720005e4720, 0x564920005e2920005a292000568720, 0x568920005e6920005a6920005e4920, 0x564628005e2628005a2628005a9320, 0x5e6628005a662800526628005e4628, 0x5e2828005a2828005a862800568628, 0x5e6828005a6828005e482800564828, 0x5a2730005a9328005a882800568828, 0x526730005e473000564730005e2730, 0x5a873000568730005e6730005a6730, 0x5a9348005a9340005a9338005a9330, 0xa906201099062010910620108906201, 0x9146201089462010b9062010b106201, 0x94462010b9462010b14620109946201, 0xb4862010ac462010a44620109c46201, 0x998820109188201089882010bd86201, 0xb4882010b9882010b1882010a988201, 0xbd882010bd482010b5482010bd08201, 0xac4a2010a44a20109c4a2010944a201, 0xbd4a2010b54a2010bd0a2010b48a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd8c2010bd4c2010b48c2010ac4c201, 0xbdaa2010ace22010a4a220109ca2201, 0xbd483010bd083010b48830109c88301, 0xa1ca301099ca301091ca3010bd88301, 0xb48a3010b9ca3010b1ca3010a9ca301, 0xbd8a3010bd4a3010b54a3010bd0a301, 0xac4e3010a44e30109c4e3010944e301, 0xbd4e3010bd0e3010b48e30109c8e301, 0xace23010a4a230109ca23010bd8e301, 0xa20c40109a0c4010920c4010bdaa301, 0xb48c4010ba0c4010b20c4010aa0c401, 0x9c904010bd8c4010bd4c4010bd0c401, 0xbd904010bd104010acd04010b490401, 0xa24e50109a4e5010924e5010bdaa401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xbd4e5010b54e5010bd0e5010b48e501, 0xac525010a45250109c525010bd8e501, 0xbd125010b4925010a49250109c92501, 0x9ca25010bd925010bd525010b552501, 0x8a506010bdaa5010ace25010a4a2501, 0xb2506010aa5060109a5060109250601, 0xa45060109c50601094506010ba50601, 0xacd06010b49060109c906010ac50601, 0x94526010bd906010bd506010b550601, 0x9c926010ac526010a45260109c52601, 0xbd526010bd126010acd26010b492601, 0xace26010a4a260109ca26010bd92601, 0x9a507010925070108a507010bdaa601, 0xba507010b2507010aa507010a250701, 0xa49070109c907010a45070109450701, 0xbd507010bd107010acd07010b490701, 0xb4927010a49270109c927010ac52701, 0xbd527010b5527010bd127010acd2701, 0xace27010a4a270109ca27010bd92701, 0xac528010a45280109c528010bdaa701, 0xacd28010b4928010a49280109c92801, 0x9ca28010bd928010bd528010bd12801, 0x9ca29010bdaa8010ace28010a4a2801, 0x40bdaa9010ace29010a4a2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x11400000094000000840000006c, 0x13c00000134000001240000011c, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x204000001f4000001dc000001d4, 0x36c000003540000033c00000334, 0x3cc000003b40000039c00000384, 0x56400000554000003f4000003e4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x8a40000089c0000089400000774, 0x8c4000008bc000008b4000008ac, 0x904000008f4000008ec000008dc, 0x92c0000091c000009140000090c, 0x9b4000009ac000009a400000994, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xaec00000adc00000ac400000abc, 0xbd400000bcc00000bc400000bb4, 0xc1c00000c1400000c0400000bec, 0xce400000cdc00000cd400000c2c, 0xd1400000d0c00000cfc00000cec, 0xd7c00000d6400000d4400000d2c, 0xdb400000da400000d8c00000d84, 0xdf400000dec00000de400000dd4, 0xe3c00000e2400000e1c00000e0c, 0xe6c00000e6400000e5c00000e4c, 0xefc00000ef400000eec00000e7c, 0xf1c00000f1400000f0c00000f04, 0xf4400000f3c00000f3400000f2c, 0xf6400000f5c00000f5400000f4c, 0xf8400000f7c00000f7400000f6c, 0xfac00000fa400000f9c00000f8c, 0xfe400000fd400000fc400000fbc, 0xfec]
private def c_1_0 : List Nat := [0x615cb74933614007297950d8f5098e5058d7318c629ce73dd07441b13cac748002fce911dd100024160ac7400008c1a0b0e873c00139cd7380015c362f9cd0013e501cc001ca4c53272c004c1511b5ca, 0x774004f0731b40f0a5db770001c8770dddb000761c436768000801d2d9d9001d6324a175c350709f2ccb4115d8000b62dc3575c002d8b8071d6001cb61533751d5001d3185d40001b13ca774c005e584, 0x24c192507e0a5e03ace6160150c0df371cd159e10003208029399e0001ca75c9e2dcc977ce613c29778273208031d0f1084532cd40045b2a0010013c24ce6779df001dc774c8778004f0731b40e0a1da, 0x78c00729e20d9e3795d929cb91441c2a1e2001ca0d93c73141509da2983e50de424c07794004711a189e4001d675c350741c27cb3280b4115e3001ca759d8075d92ddd7768010c8cf4204f785e200169, 0x355ea001ca7893c731415083778ccf29c1d764b64003250d2c7a0497a4004f0731b4b62dde70d5e80009e0f836299e7001ca759e20dde333ca779832765d74b1e51249e788000c82f4b1e6000470dccf, 0x7293c0d9ec7bc463dded4b12d1b1f0001ee2a1d77bc004f0db7b1ed4bc2f04c727b8000482e1eded000992688d065ec001ca75ca8284367ac00729e97893c731415090013d4333ca7074b60c8010d83e, 0x431fa000650211d7e4002649a210197e0002649a065f7001f304df60013c7b1ef7cc137d0d97d400058311e5f4000cf421f1161294a1f21acbe7cc004f00f1e41f0a4a17c8004f0731b426031db7c400, 0x151fe1941f28dfe0013c1cd1d7f44f138d57f80001062255fd000997ddf82084007df928dfc000c94f1f62649a7e0160504845918025fb000c94f0d932df62649a7ddf8018821201f7e4e72e04004025, 0x63614ad7a9eb0013c1cc6d4f940505427a4630751a76c66020937a80050c617a4007293c789e97a9d976ca713c51150957adf0324a17d5fa7ecca7f1fe2f9cd7fced02de2001294a06b7fc00764a7, 0x80400728a14f1db2ac2542dfb321ff15c6b7f0c74311511600000e337c6c494dc0ac3d27dfc001f203cbe1e4287ec002e0ab0d4a927c3d2ac0014454341fa001ca0fc61324f77c1f5000361183e339f0, 0x8012f0c52e7c1df199fa77c0072863144ca7ac3f4f013265ec020160d9fa399de800007283f4f1cc505427a463075db39df5400f7254667c0a17e8ab8002540e012649a058104550c025f50004704c72, 0x285f532903144ab07025400ed199127e9f13205738dfc058790d49f2a43d7d4002649a7ddf805814208383701f38ca317dfa0013c7b4487e1f5001ca4f1cc50542075db18deb7a43f7d41c758b9280ab, 0x800001183611c3737dfa001003f8507d400729e27ac3f18ddf75ca12c83e77c00729e27ac3f18ddf7d4360f9f0338d1298517e82e280ab77c004b12d1b1fa001ca789df76deb0fd3c73141509e918cc9, 0x808005a47e768933fa020550849c63038a23adf515caa49c005a493064941f9d1800293ace6162020543037cdc15a0000047058321ca020020030c822f847038fd3981580000745fa118833f40f058e6, 0x77c1d764782d8b775ca2401f549dda145e5391e138cc815d27001d7400b75a4931f87376819250212e47b5353e50141508fe75a0078527399dd09d2b02d2952d49809f080dde49c000fde380c0051547, 0x7a44f29d4451a037c0c973949354e352c60209f75354e0754f301500e14e001304c5324cd3877c004c1314c9d477934745364e1cf09058734ac4e0001801a138a6778007293c73141509e218deb7a43f, 0x6bda36494f6d1bf541b774993001b65815c57d5e748004cdb76dc00541b16f5691f9b36d150001b16d5ba6f4006e1b96c400541bb6f550001b36f150001b06c54f0014e5214e001ca749df4f1cc50542, 0x7ac2f800004b12d051eb0013c1e1e5001a1709bf701e20013c1cc6d4f9405054250d44519af521b2785c0541c00013c1cc6d4f940505426d943511b4519b2521e1001a1709936fc004c1314c9a168993, 0x12a4406b31d0f11609001d52d83208001004007293c7314150944519e25294c8020753608001ca70dc4816061843f2fe07000cf29c2f8180071604031db81400714268100070dc4710004f099269e5, 0x3a92a0960a000fe30069824004f16a1cc6d249763f8ff5d0697356d5cd6f5c54e001ca7553c73141509271844f510cf29d4653a0880df0006097dc961386035401000c94f02f394263220902c251ee09, 0x1b5e37cdf3000a12d43e82800755273f8ff1a4be2093c248201e4b62e0190387a0860a818e53e42609415440e74120c0cc6444d130013c82c040647b254940860c0009b2640482c008182f1610881800, 0x8340018c053f872081f6000661a4823253c1e4a37cc54054e37bc387d00019869410be039f3001ca75527004fe3fc697c0be80d3c2491376ca78285475df37d8e53e5f17d0cb190b343c2b44c004f073, 0x4f09280df053a092f913199f483420078a10a10b2de0e44c00729d54f127249f13f8663fc69209db28405491123e43105479838004f1ed04d264bc25491240013c1ecb802c314912b0a124001f601483, 0x460e001e604ddb840006847a391481cc7e4f94050542809cd05d2e3dc6c338dd0f855208a402a0f001a11e49926c731f8ff250f605d2e3dc6c0c12f374b77985076cdb04e0e001ca75527004fe3fc69, 0x83c9a250213dded0cd2d83c007ac2e4b8f7050213da0f000fe3fc69824827ccc9284487d0314bdf4000e4521a11cc7e4f94050542809cd26c991e60e078b71ea0f4b4124ba104bc31768a60f80a2f905, 0x7d0202d8b828c2f83c5414a12371f4001a12dc7a7ac148452e1ec2e8480005c144ba11001ca75527004fe1983f3fc6944ce47360e3d13c249db04df40f8ce299d77b52e0c4b828e0f150522a5f4001a1, 0x5080150c927d0133a908162130000c04d087d00050d1a46cff19113001ca755274f001249133d0e47d21376ca704c5842001001f400513391d549cf43f820818b684c0075527004fe3fc6944e0e3d066, 0x3046858a175e130013c1cc6d4f9405054250cfe3fe151911b2bc1e2e0250851025404858004f0731b53e50141509433fcfe4711a2b8048501e254b319e150001d080fe85000728a776dd54f12773141, 0x2b9db08001001ca7553c49dcc5054200543248fe84e17080b67c4ea396063a8004213c1cc6d4f9405054250c923f8202d82f858e585c00729d549d3c731415080150cfe3fc69249db29c3784cf4394f9, 0x52113001ca4cdcb5a4013f8923fc693a83f20cbf30c05031f08380803d0b3a800728fe3fc695a4924cdcb73141508018091301483104c07e8e4520ea001ca7553c7312750542005433f89244cea19805, 0x7c051e48306437245d50013c1cc6d4f9405054250c69194944691c2ba0b07c1976a130013c1cc6d4052711dfa0dcfd208e3754943ec18754004f055370181e81e084b8754004f06d7bcc311927000e4, 0x1789a23928032180013c1b5d11cdd586101140e30dc5a160c34a5281186b3a1d50013c1cc6d4f9405054250c6984c942981f1e4ae06408244830de180013c1cc6d4f9405054250dec7546984c94298d1, 0x4f9405054250c69250fb8652f05c7b25433070b7864004f0731b53e50141509431a4940606c768cb07c341e4af01a190013c1cc6d0d93e5014150943405cd30c822f8378610a3b0671911c428000446b, 0x140e838c5a161294a06b428004f06d1cdd578d3e50141509431a6133051d864c91151b7f4407e219000460d8ce864004f06d745d5428538644720e1a2640f05808411d5000050301340e1a0013c1cc6d, 0x72c0139219160124b8f74bcde1b0fb3705586c00684951ec3307219000b72d93c1ec95084f60cc304b833001ca5a60244dd14290024dd6791dc020bb20c44754004f06d74473755e38650130d0a49c46, 0x7b21b8700007050188a586c00058143ecc1001ca3a93372d690043f20cbf0161a0310386df0130930200f42c4c0000130cc92fc831a5f23ecc142d2813065870d143457130003a4fc1605037a1c00133, 0x4f1cc5054250d44518997940f0992873858521ec38df0325f80e21d001ca005694cdcb73141508ea7543f130832fc99269e57dc0803c267690442d2805814304583721c404fd75831870005a46915900, 0x4c09926889065de234820d97d0000560d827fd795e99750d96509417317c6517d6497e6057f6017c0000500c6177df0744c930c0c8684e181033450d299d77b4fc7fc5838c500e0ba7fc00728012fc83, 0x4c1d16083f20c0803d04058143f4dc3ec5660c0029ccf0b582001307455b0682c600e8404fd168500b4a71dce238c0c16c9902016411810001a0b1cf3a1284a46b600001841b144a75fc005f5665f800, 0x3d0b7fc00650fd4646065c004c0470b60a650004c1d177d5b2649a064711f0761183e60c5a134b54642d13400064714c03f20c0803d0442d280581486c243f52f3ecb91a42e3c0bb4882a1349f13400, 0x380e117e200005a5fd5b4c083828c3090604a0974740f40e0b87c004c1d11684d77c3f20ca10142d0910325e1e0005a4a029170e21d45003cfc25c1225c004c1d177d5b65c3f20c0540c134bc1226c08, 0x7fd7e59c4687d6830c71090c518129860a6860000b0462861f001df56d305715e57d6158d645f97f6044d7445a7fc468799487c39884c5888244a1291ae1e000b92d41c181018880027839880a888400, 0x5f0000157c0fd7950d8f5751a5700811142638805058d199cc631d1629ce73dd0200000157c56d5c1ce185755e1855f74561031632e9645a17e59d7c0000556d5c1cd5d57a1e1855f745610316360164, 0x625a1551595555855957548006ba184f1be1cdc1391b6860006b97c63d304c5b34c9b76d95b705d2860005f18f6b9306cdb46b8005f18f4f1be1b5c1409b46b80053db26f98f0017c6bdc15f000685ae, 0x1306e1550f860278be08d55001d44c0b208c1a2f836554830fc37355550000c7d0f318555001a6551b0434b208d54001a66edb00f8c527823550006f93068da46a1a569d530013c5455254d5b5a579, 0x71d5a549c15506d1cd3e501be6cdb550542511465294c535c57b52002c251ed550015a549a24c1b04c5a3691534c9a56a9ac6b4a2551554cd5655d2b08c9e2c83e5500002c59231570005a0900c1dd56, 0x419ac000120b8481c1a6001306e1d4699e7068f3090581dca7014f30013008c57278a60f9a6001304c5324cd695a95c7056c5797057d715897258d7559576599582548c1415900004048cd3dc5056000, 0x648001243933d0200102649b0391bb1cd3e501955059650998511995199a5299b5319c5359d6787067da01c000699ac1c1ad10106888251c000460b40be220004118c0520dad000702041c1c0000100b, 0x59566725582548c14070001304c532689a320c7206d335a95c5b15e5c15f5c5625c9635d5655d9665609b214850009c214192140020c87214512408e0f485000411250233d660dd5c6e15e5955f58d62, 0x535552153c21dc1214001b4734f9406f9b36d5415314252944518870014d4c1b06cd596e0f31c13d4fda15054b509495114621400704701c000688706f93068d922140504ccf42058571b85795f58963, 0x8c8e4cc900e050204f7400bd05c103d8d7414641a4523a0a332c31204003608c3884805cf635c5217d0038c620e4d33243e240004c1b8069d440482140620f83634c8e001a92649a4b12d05087001c3, 0x4d136214002146e1d1c7725e54c1b06cc8156d69008f34f5d44750118874001791046300c834f4000096956d3c0684e298f300179545690f8021808200800795304c5321d06e70499269a2065531f087, 0x240004c1b04c5b34c8854e53a4edc7239335a492225c126a1b688f754c8724048164bd21c004c1b8779cd238020f899268820648e001b8778a63382c6849926819234962388e000854cd354dc85001b8, 0x7d0831243733d1f001c5240f33cc005693b549c1688856f9ed1ed20094f3001306c13168d3a4c93921485001ac04890000874f1be70499269eb2402e1ec1747c0d0412a21c004f12e480140951f1ec10, 0x71063f8ff19c69085cd2907a1541923c740017c63dae860701c0001c0744c1314c9b14cdba1c0008613c6f873704e46e474000747148770d553cc704f1695e51f1c0006e11f104051848347c004c1d3, 0x724fe3fc69734c03443e3cc0023cb8070213fc8f000300d4f60841e2e4fe074260bce923c004f0731b4742d8b70d5e70cc040492e3dc303d821078b93f8326b5181d0004f0731b5c57b4903dc9b1ec25, 0x2103e0d8aa3383123c00024a51408d15c36734711a03141d200013c1cc6d70c7471de8715ed4b8f723c7a3cc1c1ecb802d06024a447cf61b12f04c2f1dc720dd1f0005547c567351f000aa3743147c00, 0x2081d234760f8aa144ce354a90c408148cb2340026091144aa0013c2649a1ee113d819248731b48f3d4697348d140e30dc51160bf23c004f0992687b844f62e1eb06492794731b48f480a4154a5189c7, 0x5f15053d3c4f9406c86d1cdc15054223db950dbc1c0004f0731b53e501415094823d4551c8f0013c47de52649a249c57ac8d0942e070e723c004f09a26419249e51cc6d1ecb8844f623d0007869405cd, 0x2d43e278a140934001300fc720140c71dc547d284a46b434c50f91f0013073ce72843e47c00434b208ce70017c1c0e74c13153d326cdb46ddb656dc174870000705f13c705e123ce70008f3908f00070, 0x64d304e15c5795f5856359166725344d8004c17f74591641c347c2d0918a6318d2758e33c974d0000fc830140c71dc54a1290a46b2c49d434c510c9d0013047ca7169c54d01a0b1cf3a1284a46b47c00, 0x260fd1403e03c16388ce4a10417c5a0200634898001302649a22419724710f87c7153d4fcb90982d3a53d0001c4fd3f00019714254f4f2404261f4b503c083c1041a414058fb4fc00074612d53d00070, 0x5e538260001c1934c0985e9845ed8661d8873dce741d113c1b2b0980007064d384d88972498260001c1934c1342649a0649873d3d1d9de7349800099268194c17f745916418a6318d6393d0682c40482, 0x3f8ff1493f00134380a81501d3f936001c914534000470fd08348004c15c574a60f8242b0b92843f3185a0e5c5278c600089380a870c5c0f1c54ec2e094c6349c7100c60010688825348001c1932615b, 0x130349d1725344d8a129c3e18dc72c93b4d8004c1d10b41d4206371cb22783e4d800261695a96b4c1314c9335715d4d5374e53a1c1932983e319d1348a13253638d3f724380749e31800380e12a01d, 0x2104058143ec7d000b9881c95a55c5745f22c3b1c4a10643f24ca714d4c4054c001c90e41c2794c000b90f8460ecb541c3f16c832ec534041c2c8052647c0643b001c94d0a70fc63285c70f93b2c94a, 0x3888a14008400a307d530013b3146e55951000a716923315c7408c9100480e0cd31800261695a96b4c1314c9335715d4d5374e53a1c19331a20725360914a530e222850401011a494064711f43e03cb5, 0x22036c89230dd04953001695a96b091304c5324cd5c5742341c3e3a1354dd394e9c93183f3255171c400e06333553120e348c5a318005a55c5743f20d5317c5322c9303ce605814330fb1a15300169, 0x5715d41c3e3a155314bc560005a55824c9b82c1f1a4121bd060e85d2f0bc00169560134bc12120952185506494560005a4771c85c11c3c4bcbb048692709406558001690309026c8c2549c1541925155, 0x70ded2612f54c0070c130bc72260001c1304c53264c985a56a4cd6b5715d1f42c08d070f8c6348c81f4005a56a5ac230b1304c5324cd5c575354dd394e82431889380e1880db54d5871ca24ecc600169, 0x5c8470dd084bd7570ded5c8004f092075581dd750013c1cc6d54c9207472560a74d1ee0d8c95c17200099268920641d211c718c40440b4095700013c2649a064731b463021c7468840f836339580013c, 0x7d4f06d23dd11cd721e0b62ddd770dda5d4ad7d90804c720c820400fe24ce61881903827474943a10f1a068001c72b5e82b40075d3c1cc6d11c373490837cad0d841279750007d4f06d23dd11cdc5, 0x1a0465c9c55f09926970064c92104771c41420680013c1b5c37b5754982502c7b5f00011c985d4004f06d744782d9d72b5c3279727d8415c8004f06d1cdda7450811cc92844810032081154749301d72, 0x4546b1a90f260001a07d4f0731b53e50141509431c1c074461420d271498210980013c1cc6d4f9405054250c99268192108271c60139ec7261b2f4d338c400dcc9210000e0592f4bd0007d4f06d23dd1, 0x2d8b709c8f0007d1c08f700700007d4f0731b53e50141508701a143701d11844f2603e0d8d51a0001a07d4f0731b53e50141509431c1c07446113ca7420d2320c9260782d8ad7a1c308032120403991d, 0x505420d8463383e50dfa7bdc923ce3141005f213404631991a5f00034d725f0004f0837bc8f33ca78107870c135c8004f0731b4980dd347bcd3000cf29e042d8200c829398980013c1cc58169c54a129, 0x1991b24c3f02072240001f46834d3c1b4ad46a040fdef1c9537255854c00240632e9c9105ef240004f063248ff70c900149b1ec95270190847a240004f06d71cad7e1c37b5754bd8c0013c1cc6d4f940, 0x1c0685f18c240d3715535c884240004f1c554c927b1f823e1b38cbd5c8004f06d70ded5d52f54c004f07875ca8724d3278d3001c36b572408d3000ce1a07d4f0731b53e50141508d37a4902b5538106a, 0x5f18c4f0731b5c5811532649a211f8064921c48234d7218cda2400006482104c91c80803d04058144bcfb12056368da000a716037324721000f2d12a095720020423e1b1dca74000807c5328cd30007d, 0x20c4012013461530007d1a0705f13c1cc6d4f94050542630901e0b675dc3279535d58d11c3733c90000c920c4804d2f634004f0731b49813c580dca10a4203ad7500005104837d9e954c002407d1c068, 0x13c265e51cc6d29c5a7b0367e17271c700007d4f06d1cc681c17c241537160476c0c2649a7e00f065c71c572104083250410031438b8094680013c1cc6d4f940505421e0b675cad70c9e54d7578cc9, 0x1b4737960476c0f714084101634df80d846240d30013c1b4737960476c9903c084101626819769c571c7d0c4900d8842089234c63368d3000df7bc5a240004f0731b4b82b82543840324361183e3387d, 0x1dca738c087a55818c5016446468f73b5eb2342e34c004f06d1cc9926819769e571468811db03c70020d3411c270016050e43d858370da0d8df128312eca31484a00082324221589f38c3d368004f099, 0x2b816104317e0df0d84a0013c1cc6d0dc9a265537e07f0d8d37b0e3140593c8590013c1cc6d71c41421e3125eb54c00795c54f04a2fcd3210c95c04a0013c26899794731b53e50141508367b1c94d01d, 0x2e01d0941c3c8700013c1cc6d0dcb675cad1649e105e329ccf124324b0590013c1cc6d4f940505420d9fa709c0391482983e51547164004f0731b5e52649a714197684a0dc59811db1c00f0203f4111a, 0x2d1002c004f0731b53e50141509437a8fe1991a2b9f634c004f0731b53e5014150859716051c1d178cd27a5fa7a8fe3fc668251a104700013c1cc6d0dd3e50141509c2700e4522020fd0829c2f798f4, 0x1b4c3404362a08f140d423c004f0731b53e50141509432fc2a7d90f0011d4411c2c06a0a90f0a8004f0731b53e5014150943716052fcd342216075db29df4144ca02c163645440062070b43c80026e0b, 0x36454400fe070622d0b40013c1cc6d2ddd776a0c4743e2857508108320930c80e398d40013c1cc6d4f9405054250cf22d8b775cad76a0c4710f8351d01c9307a133fc8f5d4980d8512a08f001d74f073, 0x364b4744838140c75ca10a528160cf0c813484d40013c1cc6d2d8b87160509510364003253c3f8ff1a6092f88230c402d11d2d8b81e407714250390e350004f0731b4d4716058500b421db29c1305934, 0xbdc9328d40013c1b4737c0c935098101e8814bf13ca7074c01804e354980013c1cc6d4f94050542511467c11d364602f88230c4f29ccf260200c8e60386b02d29715495354b260004f06d1cdf0351fd, 0x7a43d074ff824f20013c1cc6d4f940505422fde9320c976ca1490ca725342ac25071003b46615d1238dfc058790d4a927c3d0f400128681c08f4f0731b4982b5c5814bf420d476ca77d134328980001d, 0x1d0f418dfd2d0d92d000128681c08f4f0731b53e50141509f0260f20148820de918e0d724fe3fcb61e4667ce091a5c528c152f87d16def260002613c1b473128681c08f7c13e50141509c72b5c5814bf, 0x71cf3075db4912c4b46c128004f068261c2700e41287023c731b4d92fe05160b675cad834a11d0cf0c92c1d0004f068261c2700e41287023c731b4b471cad3cdc58141d76c3d7d0a732934364003913c, 0x715f423c0071d5a549304c5325a9334d56b57137575394e93b2887439c3e278c508c74001305715d559574d92b08c74001c264c70000684f06d1cc4a1c08f261c2700e41d0360f8a6339d7716052fcb4, 0x29d3438054400fe1891d0f8a131823320b40013006c72015d329d5b571341c15d5796657d645856326000129301a1c7569521c07406c7223c615e9844691b5ed861a987621cf738a623c0029d34288ca, 0x5e9845ed8616187620980004a4c1314c8685a56a4cc705ad5c31824574a12d43e1c000129304c5321a08f261695a9331c16b2d02d0910818dc93f8ff380e11488f001305a5314c9335715d5a96b1c805, 0x3a4241d4001a04a6fd3023cbf20c0c0082d0912803c291d45c33c05275090080023c832fc0c71468129bf0080540ca21d11f6011a46cb21a80200068129bf1c0020080029d30600b5828980080200130, 0x420a72615c5795f58563591661683971580278b50f88f0013011c753483f0920478ccf6258a5718b5781b57d6158d64599c91683925d804a1292786b119231d4004c1314c9795e9845ed864cd8706d88, 0x6fd304c5320087523c3f5e57a6117b619330dd87621cf738ac00800128686fc021d53011de3420a756c9823d6a1d0c65acb50f871885c5558e0386201703c554bb36c5225018150fb23c004c1e356c47, 0x68129bf4c1314c8704cd381c000128686fd820087556c894d0bf1c05a4f5801c0004c0471d4d20fde356c8923ccf1d400168397146e23c004c1314c9795e8992697b065337e9da2081a1d4001a04a, 0x1d5300b0c608cc841c3e1d40023ddf56c991d53d1841a0b0bf20cfd0200f0590425c004c1314c9795e9842649a5ed860653361dda621cf23c00128686fc021d5304c532608705e57a2617b2fd3374c70, 0x1400803c95405041a416250fb4bc170ec001a04a4c1314c9bf0087023ddf56c892649a7241925d6a4d56b4dd394e8751c5361f076091c54ecb95281c0ecbd388020004a1a1bf0088f77d5b1c0975a96b, 0x4e53a0edd134936226201d0b44fc3b001df56d6a5ad304c5324d5374e53a090b90eca111c3f33e214ec39380e11703c2ec54148ff250fb070953f0170ec0056c460f8b52983f880727254a530e2229f5, 0x741d106c4f2b03b0013077d5b5715e57c3b585635917e7257f745811361e6083f20c0c015ff71c46314a1091284a46b0ec0077d5b4c16a5ac3b0b0c608cd2321070f83b001df56d6a5ad304c5324d537, 0x74782dcad8302a1d0004f0731b53e5014150943128fe080662b8700013c1cc6d4f9405054250ddb29cac0d84a248fe3fc051a4c071c68001ea18cad128004c1314c83b5e57a6117b6193361d8873dce, 0x4d074284460d9ef1a0001a13c1b4737693e50141509435a8741616d5bd715cd741d41d2d8200a4eb1d000249761d4004f06d1cdda1a0701d0cf780b6074260bce51a0001c13c1cc6d4f9405054250e17, 0x13c1cc6d4f9405054250d6a1d1785dd740a8585b5735bd710a8004f0731b53e50141509434201340dfd4702a4746a2bc2a0013c1cc6d4f9405054250c0c7d0ca7f4b0440251d0000ed3c1cc6d1a037, 0x1991a0a8000ec6875d3c1cc6d4f9405054250c374d06a0d8c9539ea0a899269f8065c710082470b047465071000a8004f0731b43775d3e50141509437b1ef34c460a8fe3fe151a4642f8af0ac344146a, 0x50943724fe3fd4e1a5277e9e3825c7104340003b4f0731b53e50141509431a1d70a8700761478dc93f8ff85d4e2b869190267bcaf3bc2b0d1050a8000ed3c1cc6d4f9405054250ddb0a8a7128923f805, 0x294143ecdc154440013c1e0ad014410001d18cad0d0000ed3c1cc6d4f9405054250c2a744344290024de4759dc3acbb398581043233c08110830a8004f0731b5db29c08104000a83b4f0731b53e50141, 0xed3c1b42a348737c0c87443418c08104a171c287e10b0f468000320d10812800401d64f0931cc6d770eb39858111db29c410fc1c324a12ac44001d67713c1b43233c3f0d083020410702642c051889a, 0x26428030be3146071dad474621a0004f0731b53e5014150944519f0744c813c6133ca70c81d398782b46b7754d02d295254b128000ed3c1b4730a9f04009375844744d2321dd3984a76c680590811000, 0x4f0731848330c60138a633831398fa7709b264120300540c6a0013c1b4737c1d6128683986a184c31804e298ce0c468001d64f0737603233c4f160c34a06013890298311a8007593c1cc6d0a5dc76ca1, 0x1742e4885d000a1074c31804e2986a000684f06d1cdf01286a1d8a10a4e60c8cf13cc31804e2984a0006a4f07375c70398311d10113c1d29c7600060138ce1d0000d4c90a42827cb32f8451811d1c000, 0x128440013c1cc6d1a04a2d8b81e45d128001750113c61074a7174007c06a138741746c13c6129c5d001db7440f398f0054161b0253ed28088582a4da1b000075d120c2603d28398f0160161b0e3370fc, 0x4f06d1cc2a7c0847c46a000fe80df07450813ca70bcf805888054f91d068000443f83b4f06d1cc2a7c20332499129f17450802c4f350a7174002e8e571c40699180bc1376c4a0003b4f06d1cc2a80c44, 0x20cc31804e7b0d101444000443f9c90ed3c1b4730aa037c05d1e0b62ddd72b4a12a04e738c32f84f33de00c8e67742702d2917400110fe0ed3c1b4730a9f080cc9174681a8ee1280f268880645d0003b, 0x114450013c1cc6d7448330e1a1040c0146940cff250fb7b52f3f018759da07c410013c1b47380df0185d120cc386841030051804e71d03298ba7b41f3f1d6174000ed3c1b4730aa037c044724fe17461, 0x17441199c72b4c0074a10f50b038281e43d001f10f43d000440ed3c1b4730a9f080c5d104661a4ff0d063285c72b41f1e4a314c54115f10f434000a14f06d1cddb3250342cc57b41303c6b7f0c743115, 0x1b4822f8c003820285d70d44a1e9f102c1902c001011d4f0731b4b61e44a01c0e1f40e000440ed3c1b4730aa037c05d104342083d18e0d724ff538797bdf3054340003b4f06d1cc2a7c0342f88211203]
private def c_1_1 : List Nat := [0x81db284a707c354d0542f89f2ccca340287d0423100b0013c1b47380df002dd9284a7151fe13c827f51d038351e8b30280a0013c1e4a301c0e0013c1b47380df002c693fc4f1804e3540b000c94f073, 0x4f0731b44f4d0ff328d17641176cc57d0110013c1a4941cc6d15cec0446b769284a9d707c252e011000a733cd4038004f06d1cc0b1e4822f8c0065d91e9db284a70ac4f4d054250ca341f41910c02c00, 0x2201f1a5f928c537b03838d34744c103d04028001103b4f06d1cc2a80df00d00a7448330c0c7c928160a733c134843205879028000d0440ed3c1b4730aa037c00a71cad02c0e4d054044d01940a00069, 0x789c402c9a0380b001a1265af4f9401b473701e1795416e54250dbc63dbe21d294a00d03800685af6893068db053db474885239c71b93b02c000ed3c1b4730a9f080cc91100a2649a7e01971c4076882, 0x7101b709c00380068411711c26fdc0250f67ac148452e1ec330b811001a1269f87adc7100484b91105814305183d861044001a5a126c99711c26fc6d1cdc01e4943d81f05dda2852e060324bc0e001a1, 0x709bf1646d1cdc01e5db250f607de605dda4bc180ac00685af6882a0ad3068d4f779b46e1d20ac006846d1cdc01383770891710192682b001a1250f6066112702a00069684c90381120c881c81926894, 0x6e1d2038004f9401b473504375084e50c600fcd50ec00684943d819844860d0001a5a126c99711c26fc594f9401b4737007950437250e43d81f5094805dda808180fd2f29de60cc001a5a10ac9b265c4, 0x256196fd6c7116e2248c1402b001a16bc114f9401b473701e1505c26e54271143269e56f18f21dbe4a5280342b001a16bda24c1a353dde6d1b87481100069685af6880e0ac33044340ed3068d4f779b4, 0x20cb01800024062951d410500a10143463018000ac064100f035250ac00291161480832c2b001a11a40e0ac99711c26fd3e5006d1cc79701410d81f39142299488083e038006842b5a8ff250e43da11, 0x78720bc1e000cc02506040dc4945807800839a11cc7e01a1207835251da064060020e39148684731f93e5014150a027352d3d81e2dc7a064827683e338314b9ed0b8927b07b234aa0ade6018a42cc52, 0x191012550519934040d53c45e0a0002548c1401e0000a391486847e0080e4f9401cd417354280a0e018b62e20f1ea127ac193d82e208f70f9d6724923441e27013015184586701800010cd474550fc05, 0x34a52ec6271d0b7e0430d8ce034000080a039a16bda25a87e390064c5bf68d4f5b132711b45b899268926dc89064852083e07a113d8d70a052358e2141010814a08c313a006001a13d8d7148e228c50, 0x38003f900391a11f96a6bda20353164da353d6c4c9b45b9b7224855400e1b88171c0d0021b4edc7038003d5a124c9a050f6064fe400e45207e4f9401cde5865d6505da0703550831482022910523455, 0x6840b1f8063d5003f893035c46fc73865d60381c0a1da0d4311e9eb04a104bc02001a1064151e8350c0b94b5e60492f0a00039148685bf1cc7e4f94050542808b775cad1643076a0d4b415828120c92f, 0x320739c0d001ca0061c02d854e03f685af2fdb00900b001ca870014f1cc5054250d440fd4620cbf874800140c6bde252002710060280b001c57180a001284a5b02d8b709c06001c7009c8008000080a, 0x4f1cc5054250c3f2fd445180b76dce1614838df0200c97e1ec0e00d001ca02ddb005854e0110fc036bd0130cbf6c036160e30357d7dc5025803001ca005850fcbf02ddb00d386bdb01601130c3e6fc05, 0x3adf01a4c300c007280b76c0100d3c73141509430fcbf0340e20005031af78802019c402802001ca0340100d3c73141509430fcbf02ddb265e57dc0803dda411284a816094b80c4743f40e001ca00403, 0xc007280102ddb009694ccea72dcc505427543f130bf2649a7dc0803dda41016050c100c58370da0d8e37b1f51546940402001ca009690053372cea73141509d51309a2640b76c3f2fc0f02104304e4, 0x12c321bcb62e21283c0d001ca4cdcb5a402004832fc5833ca700c060290439869194944740b065da75e060992102c002660b0301340c0b0002903c7902800058321e406001ca004bf1600230dcd0f8d5, 0x38007293372d695a8020040b3916d80df07456f20cc35c5735d0750360a7600e400953b469040ec02c004f07a250220380002928030267940d001ca4cdcb0080b0dde333ca703606125e802c004b12d, 0x4f1fb07d284a8b80940b001ca008015a53372dcc5054202e0244de3744830385833ca7028063990a2480c04ce50280072801009694cdcb731415080b8091378c837456a5b56f5c5735d075428933ac0f, 0xde0a75c0e2640f479284a816094140c4b803400028011d0fd0500072a057100e001ca0293c73141509430080180df07448330c7413860354a61600b0387003c7902c0075ce64a12a0c4252e00e001d7, 0x400728020d83e35406001ca028020053c73141509435114602d48019db20c3733e08004007280b4f0020040d2fd080dc0629c0600200018134b006001ca0293c73141509435114602d4878802034a7, 0xdcb02c00018020055f018000180a7295e01800019ca5740a000010095c01800004021cc030000156c02001ca0080a005854e011685a26bdbf691b000da50dda733c066a0822f9aa7dc236ae071249e, 0x844d76bd4f6d1b75402a7ac897dc9264ce41dc910bc5617c6e204823883e140e72f4110009b27019038005a47e4c5324cd5c5755e57d6a5adaf6fd935894f70d5958db4595b7599676f5505516803400, 0x28814000660805428c190000306c1d850fe1985428c14001ca00c110b4471c81100006029ca0080102c03689af5814f035b4248896dc850445120c391b93b0440002c06008017280a00d600349a2640e, 0x3f8ff1982028c5222cdc0381704010001ca0b4244bcd24984604088494180400000c020041b5a96b0910805063074a2078197d466080b10740000402388e33785f22cdc05c190000306c14064fe18c51, 0x4612f088040e4ca09400728224ec220002c1189e08800004fe3fc20380e1148200005a0e4ba08000019ca00c0a0083f608d25861e58d645f85a0e4ba07c000040202803044831c81b5a96b091080501d, 0x3ec0e05d184bc250102209804001691f80d099314c9335715d0a02c11a1f2e43f60902884e06981c150fc098005a47e034264c5324cc274bca20481e0a000805a64bc270002d80426001ca1c8770fc47, 0x403044100fcd26081f5a9355ad374e53a080040785a0e4224ed194bc6e0f8128840e010000b02348c0e0000b728010080a00c103483f6081f0816a5ad354dd394e82404489380e10f05c2ec5414894, 0x60c990940014038308110000600c027280a044045800d2482533c770fc1d20c040000600c01008040416003489248510e483094007280a0180b008036bda25814f6d1b72140d4ec6e0400002c027280a, 0x60a1f18c26020164100f16d073203e05c00008037280a5a96b24c9914c263a11408c3e28426000020048b360d705c1700002004113888c38c1917c8b094d835c17094007280400c0a008bf0b58287e1a, 0x24000280300804004255fd6a5ac1e05c507d4382f4090349926816844d63d8d7148090000a00dca008c90f82d60846280631990742ce740c6b09c2e4309a45c090240000403011ca028e238c5f05c2d, 0x98000080400d075a8925ac0508d142c9a609400011ca0080302982184802649a60c1d0000600c025800d24817001ca00c0a004020957f5a81e5ac0933c190746314038280bd325030f8e70b8f74bc46, 0x407f2e880015570316a4d4ff8252b5ad370f8234e4b24e93b0640000c027280102417098c90e0e2230e30642d87ca10756a3f96b14c233a0090000a0080400dca0f982118ce07492094054bd140b601, 0x4cdf0b21f4fc242fc190000a00dca0100102410608190746160480134090000202c01011ca028030416a4d56b4dd394e8224ec6e0141d0f89e08cc85441d0000341cb208c1d000040080b005ca00c0a, 0xe6112fc113d8d70900f388d8148bb121000e8a00849f034007280a01803008040243f608cf580101240d4b09905809000030180100809224195800d02400008047280100c0988089608800156a3296b, 0x20ee41069304110000d00dca0280202401010892656a2496b145d11345a03c2c08c0e41ce80f9f80e411324e21212f3741614ce604000019600340d0000101003024023901005c0d2649a225eb07851, 0x245c03c8a03c00025ca02803034100108007e1e87e0a069803e5f40440000809034037280a7dc108781f2581a0446106e0a0400000402728030280d024047dc1087896068711188926899745971680f, 0x148db2502c650713ec1805c0004406025ca03403010100900c080e587c130492f05800044035ac11000060096a0440001810011ca028020340900d61201635917e0442d4205a0912803c060000200404, 0x26c8a1501606013048193f0460b21f884b90701600004040130492f064000080104404041ca02806034030248a24c0f0900c03903014b58283e0f0173103906000609691f9314c9335715d380e188054, 0x8841c0b93b4003905c0b0000b0440a4e80b0000b028114e40b0000b018014dc0b000060040b4d40b00011034037280a0580f090460b21f1c43f054b54100701c000440600804041ca034030240109093, 0xc04041ca0280201c0c08c0e41c130f92f324c512007000040240a0440300801728060400d01c240303f11c204bd190f80b08c0e3a0c5049a64088c288e0384bc00800029ca0040b02406034030fcb9, 0x35ca87c030000b029ca0f80a000020440301c08320232840b000020280d728d20200003403014090082d0510801c000080d729d10140000c117280a040040302403c1600807828050210b008000440d, 0x28030040100006020020400402405004ce880513f8ff1a4f904d084bc1d094010000702003]
private def chunks_1 : List Nat := c_1_0 ++ c_1_1
private theorem chk_1 : checkSymLeaf 480904 243360 autsM_0 autsA_0 autsB_1 specs_1 [] 10 10 1023 63 696 43 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 243360 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_0 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,5,1,4,2,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 891552) = true := by decide
private def ptags_2 : List Nat := [0x1003938b1003538b1c00f28b1c03518b, 0x5a471000564710005e27101800f38b, 0x568710005a671000526710005e4710, 0x5a481000564810005e2810005e8710, 0x568810005a681000526810005e4810, 0x5a491000564910005e2910005e8810, 0x568910005a691000526910005e4910, 0x5e2618005eb410005eb210005e8910, 0x526618005e4618005a461800564618, 0x5e2818005e861800568618005a6618, 0x5a681800526818005e4818005a4818, 0x564918005e2918005ea818005e8818, 0x5a691800526918005e4918005a4918, 0x5eb218005ea918005e891800568918, 0x5a452000564520005e2520005eb418, 0x568520005a652000526520005e4520, 0x5a4720005e2720005ea520005e8520, 0x5e2920005a672000526720005e4720, 0x526920005e4920005a492000564920, 0x5ea920005e892000568920005a6920, 0x5e4628005a462800564628005e2628, 0x5e862800568628005a662800526628, 0x5a482800564828005e2828005ea628, 0x568828005a682800526828005e4828, 0x5eb428005eb228005ea828005e8828, 0x5e4730005a473000564730005e2730, 0x5eb230005ea730005e8730005a6730, 0x5eb240005eb438005eb238005eb430, 0x8906201005eb448005eb248005eb440, 0xb1062010a9062010a10620109106201, 0xa14620109146201089462010b906201, 0x9c46201094462010b9462010a946201, 0xbcc62010b4462010ac462010a446201, 0xa18820109988201091882010bd86201, 0xbcc82010b9882010b1882010a988201, 0xa44a20109c4a2010944a2010bd88201, 0xbd8a2010bcca2010b44a2010ac4a201, 0xac4c2010a44c20109c4c2010944c201, 0x9ca22010bd8c2010bccc2010b44c201, 0xb5622010b5222010ace22010a4a2201, 0x91ca3010bd883010bcc830109c88301, 0x9c8a3010b9ca3010a9ca3010a1ca301, 0x944e3010bd8a3010bcca3010a48a301, 0xa48e30109c8e3010ac4e3010a44e301, 0xb54e3010b50e3010bcce3010acce301, 0xace23010a4a230109ca23010bd8e301, 0xa20c40109a0c4010920c4010b562301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xa49040109c904010bd8c4010bccc401, 0xb5504010b5104010bcd04010acd0401, 0x9a4e5010924e50108a4e5010bd90401, 0xba4e5010b24e5010aa4e5010a24e501, 0xbcce5010a48e50109c8e5010944e501, 0xa452501094525010bd8e5010b50e501, 0xacd25010a49250109c925010ac52501, 0xbd925010b5525010b5125010bcd2501, 0xb5225010ace25010a4a250109ca2501, 0x9a506010925060108a506010b562501, 0xba506010b2506010aa506010a250601, 0xacd06010a49060109c9060109450601, 0xbd906010b5506010b5106010bcd0601, 0x9c926010ac526010a45260109452601, 0xb5126010bcd26010acd26010a492601, 0xa4a260109ca26010bd926010b552601, 0x8a507010b5626010b5226010ace2601, 0xaa507010a25070109a5070109250701, 0x9c907010ac507010ba507010b250701, 0xb5107010bcd07010acd07010a490701, 0xa49270109c927010bd907010b550701, 0xb5527010b5127010bcd27010acd2701, 0xace27010a4a270109ca27010bd92701, 0xac52801094528010b5627010b522701, 0xacd28010a49280109c928010b452801, 0xbd928010b5528010b5128010bcd2801, 0xb5228010ace28010a4a280109ca2801, 0xace29010a4a290109ca29010b562801, 0xc000000040b5629010b522901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xbc000000a40000009400000084, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1c4000001b4000001ac00000194, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x7740000067c00000674000005fc, 0x7bc000007ac0000079400000784, 0x8ac000008a40000089c00000894, 0x8dc000008c4000008bc000008b4, 0x90c00000904000008f4000008ec, 0x9940000092c0000091c00000914, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xbc400000bb400000aec00000adc, 0xce400000cdc00000cd400000bcc, 0xddc00000dd400000d0c00000cfc, 0xe0c00000df400000dec00000de4, 0xe5c00000e4c00000e3c00000e24, 0xef400000e7c00000e6c00000e64, 0xf3c00000f1c00000f0400000efc, 0xf7400000f6400000f5400000f44, 0xf9c00000f8c00000f8400000f7c, 0xfc400000fbc00000fac00000fa4, 0xfec00000fe400000fd400000fcc]
private def c_2_0 : List Nat := [0x541a1d83d80001104c16a0000720a9e000727a8400072802c003a5d00c0e0050ac18307194860645818018bb0542660e3ca2c400e0062c1c1685038003a24342660099d3ce874, 0x882c488c8639396200072713a15838683ea08802d99833a99de4f32a8854ab1122c400865d04706006d374bada0003a0ea073c16446e09c4016678ab317cf22215588a5270d4ef74, 0x1d01c9db02702a0d83869f61f501ba10b109c18171d21eb584c55e1554ad51a8907e82510a16200271dd8a351f2958a008395b5ad55e0f89cc5d6800ac556aeb4000e842742b07, 0x71963a98801b63a0007541389d0f83540c56d1963a9562800e806329b1311d00476360b37471b40007541389d0a8360e1a0fa82c0fbba1c1b4b165c4c17100997248c56aaf0aac5, 0x584e2106006bd8b078302c9c70869b812b4d6c6063b03a8ec9c00521ec13b0004418b07921249cbc6215422d558971a64e006ba587009caf5e00954a4e21396eb80049273135a00, 0x2533f6c006128c4bb50003833b2d9ed000fe7014f66000c07941b2001d087b1000e0722e5b8a2572d09eb4001fa1058e270a79dcfa283129d8b6006b6a1b078e9b835ad7db762a4e, 0x6a801a6a42b884fad5001d01cda21b153a7f3ad803428d9bedbbb62533985b53714d5ea2058f9aac2001c9a07e762713a753d87c2a0d24c1cee350d29560fb6e955783e516d47844, 0x3aed3700044b15aa5ada6dcea1524ba99c70374377000072776e0007245aa003a039b51d21b14a4214896b689d3f856c02883ed9841a672f1f66e6ab08010d6a974a4dd3e9544ca5, 0x3e95c76d3dc800e8263b2c166021c09545ba00124ee30132c372006d47762c5612277038183a8e07186c1cdc09676dc7663b006b66dd8a8c416ab51c40be3f61b08008962ee07663, 0x3bcd08135714db7600071d13161dd15ca4a57109a6c829a4d77400071d1227db209843635bd8b74003a03930da8e90d2aff8060c3211d9025fd0d3885773329384e192405c5f7477, 0xae576b800076cb7800c18560e1a779c2481393b2095bb00098aea5dd000e80e6d4758b614c6e774970ad8179bb29244fb642d086c7b3b16c8ffb90003931b0109f777bb00038e882, 0xdb86423bc7f3824e3c09bb8adb5556e800301c60db51dd88ecc689dd6ef6e1908ef2b8ef7f3826559388f2bb27ab04f7cee01ed554030003b7bbe001d2a354a9ef40074ac5740009, 0x13294abbf005802b070d3edb5b162844e1b958c9050138849c164a57ed77600071ff72006160f72da8eec58a381800daace2d1bb750786844e1b70d49027271892946030060ce215, 0xdb51dd8b142b076e0d560b7048a3765ae0370000edff00009d4707cc691df8001db6dd8002b070d58376dc6e98db800b036a3a1583869f6036160f76ef86efcdc89670ef7600, 0x9a880160068560e1a0fb6a3afbd8b718ab1d834c6055754917821098fb07275112b6aa2001fac00d0ac1c341f6d475f6ddd8eba1b746e1bb60308a82e2118098c556a3250fd8774, 0x18c74d9e00020d520e48ce417185d0ebaddd800e8431eb435a000723ae8003a54aa400075460c000f85a850651168c4d56e0035aa751288007e0ad801b070d376e8113828a592b, 0xddf059dc2064340f74d6a1b86544df138a2e0041aa5b16ac360e1c0d4c19dc203c5ae80bd6c6620b53a84c6322e28001c9ce2000ba635d394a7c3001d091c2001d3803a71364c9c1, 0x4af24007e064360e6e03871a1c4dc868653073f0b8fc8001e51623e38005cdc389c0b462e3298500c3cc340fc4ba7147a86e195137c500038f5c600370e270171f8f25a31419ab52, 0xb8c5fafd007396e3211b9f9e001b09dd3ce006c667cd007302f32980d398009748c681c9973001c63f71373cad8ccda0329748c35cb001d26733001f917c7e4b9cca3268728000e, 0x7dbe800773e90884003218dc4dc003705cfaa79f5fa2e000a0c47e7e8005cdc389c38a7e1471972b8e42bb97cce6a2f9ed032bf56e2781401d2253607066fa7d00046ff8039c4a6d, 0x5ac44bf220d80508840037084a6063e87a5de1ae8a89b8133438ea6c99b850586bf831c40d04a48fa001747a6120b120400213714c0c71dd1c4073090597075e05cb0556ca6b841a, 0x7d0f4bb02e1ae8a89b331d50821ddba87a005d710ea1210af5d43028489fc1b42001367e6e1e508ea84364cdc282bf830660026cfcdc6ab95c6798354b621c0bb35b1050670810fe, 0x18959566600169b8d51e800502e3f1e4b506a96c5b8e372be9aa3dba388c2415e160aa9a330702f076b83015c25943a2c5f9306c028500801ab086c83385077d868cc003f371aa79, 0xe072b72700003c62d05a854f510f4002e140043e150b5087aa2539dcfb6006b6a0f1d0d375f64e0999908b169900aabc00800220986a10003d5385a84da8eb147783296cf70f3, 0x45ac4012f73f378ead002b95a0c558003e7e277215d08e58702f235100003c62d0f43e7e270bb72b71699818ae840702ee99789f9a8b330003e7e838706cea84340d60745c6f6266, 0xb50b5daf3804a562e000b803c62d0f43e7e2719854a216aad621c75421b1c403c1464d0d89ad1601000496ad80007035245a800fcb156f2865b1682c4007e5685c64ea84340d7b1, 0xc128b00b16c3eac147bf5a2d581b75bee3c7b96bee67e155a000741d6bc000eb6604000eb2df80074a35800074a2be8000ea2360000ea1ac40074c0a88000ebf198000ec20f40001, 0x3a6f6ad58acdb8406553952de79246b614ba2edc801bf0f56d2263b7802b68eb7000d67015480f3cd358025471754224007e6c151679e38c8d6ed68144d6000761ad400a919a0906, 0xdd844e09c4ecae5a1f09a837600954142a094eeec012f56f34547956802d43d35f1b7d85c3dceac8baeec7855968607706b0018cbae372caa52712fcb77000075bb0200075cae600, 0xe4f28a31f006bf63cd3f34054328fc7c016a1ef1ae985c3ee2e67e458bf62d0b9800023db41ac381797ab78dbec2dceac8baef0ab3c5c0ab4000edff140074766e1a04345eef7e00, 0x56c2038178fb6cc25e49ab4005d2e2523e00009c25612e20b9560c03a91605d169f95a0000ab63f52334120d825160162d87d5828fc9e3ebcfc38152ae542d55802e71f459e78e2a, 0x8f9c000ad009c25b2b172ac210b8fa900f080e05e0ee96ddcf905845ebf92e12fab4000e497240094ba17f90006a24c1574006c4d48bb9802160c03c6e1600009c25b2b1704b8810, 0x170047aab384aa5271094b7890b9daa4fc9316978beb77247f0bb89ccdc02003a4d770003a4d23e00951855ae254ebc5a795480371af45950a2ed568005cab009c2572d56f10f613, 0x85ec63bb38f60ddcaa1e6d63c00706cdfcee2b47800da8f1be1600008bb6e110f50b5c901453d5600140e5029000039028100169aa7032190000e481c0000e4f8b8002e0087c0200, 0x320dea003186c00600db87823ae32026a0c201c3433bcc1ac0e2e0248f06ac88b84c170c01801a0a71b8dc0074b1d8c000eb25900001db8785c11a16b8c8a7628276019de431c00b, 0x628c00708378dc01b70f0475c6401a414eda04d43631d1bc3769ba0180007b70f0475c646d026a11dd843433bc1c1c5fce07549c421386491dc0b2b45d542519acc6e00db87823ae, 0x8f3806e773ed3e3eaadc30a6f619cbaa113c37cf67c3b698108088020001d50b0800605a9b1fa6f399e4f67c493b85c3e9da80001d6161000e96255000022edb8443d42d719156a7, 0xace07663bc1810000e4c2100001176dc3d4208eb8c8ab53826180b85c798bbc021c5086f8c0c2c34f5501001b88faa80001176dc221ea16bac963322ad4ec5de064130c05c2e3afe, 0x180dc42ce38bbcae263e0840001db8b8221ea16b8c8ab53b1778098f43016043b8c00718378100001176dc3d4208eb8c8ab53826180b858137cd5384758bbc0c901105742556ad5d, 0x8482e351d0cecf06491db38420000edc3c2e08d0b5c6455a9c12c5de010270905c6a3bb10cb811221d82bf67831e3236a7160bee4cc7260840001db8785c11a16b8c8ab5380cdec5, 0xcecc77831080003b70f0b82342d719156a704b17780409c24171a8eec5d6197000cde21d834860372b454e2c1930fc98c7018004201db8785c11a16b8c8ab5380cde0962ef00813, 0x19dc5c11a16b8c8ab538258bbc0204e120b8d47762eb0cb80acc17d8fd4622c1926652738c998e0201800e8020100003b70f00cfa771704685ae322ad4e0962ef008138482e351d, 0x45884ca7c1316042000725c4c00e39e5166513c0042008d00cfc2a19431a0e0d897d17c775994acff0200003b7170782342d719156a762827780409c241621d83480603000076e1e, 0x109016479d79c1b86120b5510760b96099c22aa6a2c339304c210c02001167ee0930000300edc703745ebc85c60b8a0d640000a84637288838c37000044ced2c168e0370000c03b1, 0xa802232ba045a277795c0020143b4ae005200c02571b9e75e702096110370001148cb018076e2e45ebce0d16e10442406aa202e552626b840b8c95c00a46580c03b717469a404, 0xc03b71c15d17af213700ea61b8000601dbb2d48041bb84d65ad7da0f240020000601171f926322b82da08b85ec4d600022919603008b86e7e19341c05745bfb62564d02e1637, 0x1ca75c5f498d40001db8b8080884840062154990b407e31c1b918530a0c2173cc8c82353b0840001db8b808088484006373cebe0c70a918482216246784406b8840019258c8f240, 0x37b4267cf458cc0123198cc0021019755a5a147186e0001804fc79d7c08e0210000c03b717010110967840427e1aa405081a7ae45a078c05e46335c010002c910cc660000edc5c10, 0x170cc105713f395826681946a00020840601db8ba12cf080cc5035568cc0001db8ba12100200f8c33271f95a5a198000281e36dc5d090800e9eb95c0b2525a3f0b46617994600f0d, 0x17880aed045993620400038c2640057f155e30800e9892b8001d982100332281a800083700edc5c330408407c6409386a8b203426636988cc01b18dab8de40000104201408b46fb7, 0x5cae2c034970dd1627e709a8e5132b405a00a7f1b9b33571000e37000045db70206006281a8f6d442c2e205e202ba2cc9cde2efab756acd746600018104237198a06a3db510b0b88, 0x687db41601800137d19800e97c168001d7a10800e977020001d7501800022edb80c0818169f8f221d79c1c2d720f0910582aa69f61b00800022edb810300319f1962d840939f42d, 0x9b1446e00a105a3a2d1980216da059be382d0007c3db71080002030263b62a785704e6729780c000ec681000015570a15b1a900ccd06bb6035f3602288fd78c15e4437b168cf89b7, 0x103b0660001ec49cae201b866000085a843316aff622d0000c6e0300004fca71085a843316aff62370000407c6d7afcf25110a10d86d8000c00015500d7e79108cd4e376ab700600, 0x4e274346b00193178c32003478d32000064e5c2e607011295c000119afc7a65361b600400000406335fd4a0c37272b8dc6f8d8f40003550826c370000407b1a919a0c33555fe6c2f, 0x1886d40850f9b800744ee8cc8709a4d71c7c9b2551c6c2a260fc1f3e800e95532b40a351aa54cf8003d681cd0428995a070001af463211a54407ad014608d0329b801a3d26965d2f, 0x1d00c8499061400f0f3aa41a0486532d97526b0a46c6ca2d363a29a512e00cce3f2590c8a4000845003c2e854200265080c01d408500040300884a10006bd1a713a6e3e9ca6530, 0xf870d4f635000f28b139a9606a001d00d0a761952a9836288006bd1dc4d8987b85d2e003a1af47a4cc190dda6d3ea109aacbeaf2d944b9c31c9037000e872190652e793f3287497, 0x508686883103ddec6d3e801ee6c36c00f800259291a7b002713a750d92c94a04687ce0003a1bb4798321c26935c7664f936b2d9ed76cb6dc12e9d3a9ecfa95d6950506c68289ee68, 0x892a1425f2343d14003cafcd8207ba88004a4691496d0851888a00d02d96f2a948ad2e003a68cd66a391f0dd32981c032183d9f5408407a9241c0d01f8407d0027e61323ca349a8c, 0x361f9d4540a2903c41001d02f320c4c03c0603a159c455d3f544431d1043c0068428c441001d1884f8399cc6411d38874005d1f9288a26b0ee85f8919de8991019c008a3c19ca634, 0x1880e170a420c4003a019409e0c020253298ca4e41ad04664a43048a0f26200704b4bf27803649c4e86c3ea022800d7a3cc190dc6a394ca60700c861409f3d9f0fa975d63b3220, 0x21d21a1491952c9f4d25800ff4e27800e9a3aa904d732981151798324d26b8eccef66f399e4f49e7e21b40644b384fc31405027d289b31290a741258034798cc9931c6b42078c462, 0x1c0a972b8948c4592115000e84135e8cc93298114984b735974028b3e39d969195af7a70b655c316dac2493770ad5c6b65322800e9a3209ae653022a2f824c259ea8744d05160946, 0x9c4ea793d9f124ee174ea383fad458c00074229af467aa1d134145734128d48a4d2e9a4f182e504310bcc53a1c18800e84135914e4ecd1e606a7aa1d134145734128d48a4d2e9a4f, 0x5d0180074cc667359b9a4d4e5bdaad5ecb9cac59eb56bb65b6e0174ea38ea95d69e43e06489480c003a0193089cecdc93393acf27d3d030002f5bb8a4530520b800e4ec185437b55, 0x4e856592a2e05c016e765bd17ade185c00740368b093b9a4d70b399b84401a0d082400743268f31a4359048a72760a863349ae3b323003168fcd021edb4c11d902752fe702935453, 0xc4624c211ded5ab159b73b02e1f4590da05d31caa52e3729c4bf2d0b803649c4e87c2aa048cb2545b09cac3e003a3f9d80604e8b0d87c261423bdab562b36e0bb41c1b321a2f075c, 0xc261b0b87c4624c211ded5ab159b75c81bbf240bd16bfb7eed4e06001d00c09d16130b86c3e23126108ef6ad58ac85c902f45afede1953a742a0d0ec1c1a003a01813a2c26170d87, 0x5f8f4cb002015efd661b81b3d9c04e68842f168841bc752152065370395c894e224d18181f415785b2f43822003ca2c5068850340074cd82400740367c0c00070180c003a01813a2, 0x1340422690af1031052d842221100004360a9284827100a800060119afc7a6580100af7eb30dc0d9ece0273442178b4420de3a90a90329b8128260886e4b1509071d2110000c0233, 0x378cd7e3d32900ae3781c02fd660367b3809cd1085e2d108378ea429b944d058a16c38ea08800060119afc7a6580100af7eb30dc0d9ece0273442178b4420de3a90a90329b81ca94, 0x71b86061b94380265c29b19ceba1daf4c1070d008ec020000c02335f8f4ca402bdfacc370367b3809cd1085f0316886000de3a90a8534a3802218e21d4364a92b24260d0000c0211, 0x108cd7e3d32df881038095d5437b34e2753c9e836e62752960aae1012511a531e5067d3fa00080003008cd7e0d168847b7313a94b0652015efd661b81b3d9c04e68842f80955ba93, 0xa0bf9e0d5b8a422000b0845c1c5aba92613361b4a300098001c8f098000c0201858422e98c5c5f74067189c515315cb21100039060d000b82d3199070120001006140600004062d, 0xb0845c1c1b49d6e14e3f3df00f0d71026000300c04010b0845c32394c85fc25b2dd7e8de70d8282b8443d8c0c23c5c2600008080c0387858422e5fa358c478933c7e110e0d82732, 0x3184c00010b0845c8c6304822000300c02020b0845c0917f0b8c4e06afd1a115c0b224eb1284e4c12460548e516a2507e09000392c15000040c03048bc9cb806f08222c758957e13, 0xe32c5b0fab0058428d170502213890b1d12b92094e41797c8a8f4814d24334aa604c000e27864000e4c85c00010101806090693970340b0845c4787b30563f2f2dd28cd19031b6a6, 0x18805e7c0e8000203032fc2620179f25e72098000206018097e090b0845dc627035703409c1f9ee9e7030dab75315c6429e3945f17412955e6db2d84c0003008080c09069397034, 0x8f085d2f0e705292e0d24d369a2b04c00060180404090b0845cbf4684c38360ef189c0d5bae065c71a39df02912c482e514a07d0c0f843a80e6d89bc88e110880078446587c0006, 0x520703c1c00039081c000182c21099c81a1d4d84785c14a24d34560b8000c0308f082672980249c0d5c0d01a000304784091705a5f2e0e068261d0685c6813000390017000182c21, 0x10478413394c01278268b82e1a0b0841a1d4df0528323d9d4acd4ba1a60f125a0480ec3521700e000181802170b0842672068753611e110b3204c77052832049ecea2e78b002453, 0xc0c010102423c2099ca60071a058420d0ea6f82943d8c8acd4541a4a7125d17038000300806161084ce40d0ea6c23c2e0a526009171e09a1c2b01da9741c9a566070000c0c01, 0x8801389dc9cba5e1a0880007420a884409a068001d9405000e890048000606008082c2e1082423c2098c8e47b981d41a1d0b8680e340e3c42507060299d08578781e0700038741e, 0xe12fc4fce15c3d8c0b8bc601846440300006018046c0d272e29f2fe12fc4fce7c8acd853633c1b6141f2202600018180e2fbf8108466048281a11394ca601b068032a11088001c11, 0xa7f110e0f1fb224ec9280580006018040e0de32c5b0fab013a9e215c2dc33b91b04c300c98a1c2a9ae10fe8f48e7326922b084a6994a0a8000c03010040eb71b6e49cb8a79c83131, 0x803000060180404070693a9e215cf1864227fb9c531209b51260b0a80003af28afc26000300c0e01010349cb85c854642209b9df081148d224160d02e4d0f090480003008181a4e, 0x272e172e8788d04efc090000e0200818060d272e1734f090556fb91b030a6a404448590f742ede23413f38d9177811828880600006010101c1bb92753c43c67f84da8930602dcf12, 0x300c70325c0befe0421198120a088340006018349cb95c03024b71905046e77c0a468eb0600006010693970b97a3c45814000040c030693970b9090b056f4e704800060080c6c0d, 0x160a644e71a71f852f991cc1400010040e0601c481a321c3ade8be1187d0c08048d1722f103d41400018180e321c4ba262fe102c8f4f4608412000300c5f7f02108cc09050440800, 0x7139720c05000060603804140c2753d6cb7dc8946c247e3a4303415cbdf322e10401ebf799b018000181c0c2f021ca65300c0381c00071c01c0001818183819034094f5c8844a0a, 0x10040e0ee32d96fb91b0325fc25ff384e2b7cc3d8c6c2b84dac0823c1592100600014010300c0e0e5b8db72b6272e4e4186fcc5bdc25ff384e2b303f24eea12840d8ee06000060a, 0x50138ee714bac4a15892fc1e0893cb596737cb7a4c6d02bc008000271808000200d7203000301a0d00040421100010074f0800018031c00c000e02010000c01818640e00018060a, 0x81b8401000441c0200834060c03f1dce298932408340482088860080022030683818070080815c7738a624eb12be02a04e26dc161a87b7a4c5e02000040106844060c0801c0c0e, 0x80601990040003031cc06000083a5e0300008060d1a0080001074b80400]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 480904 891552 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 434 48 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 891552 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,5,4,6],[1,0,2,4,3,5,6],[1,2,0,4,5,3,6],[2,0,1,5,3,4,6],[2,1,0,5,4,3,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 257904) = true := by decide
private def ptags_3 : List Nat := [0x524710005a2710005627100c00f28b, 0x56671000526710005e4710005a4710, 0x5aa710005a871000568710005e6710, 0x5e4810005a481000524810005a2810, 0x5a8810005688100056681000526810, 0x5a491000524910005a2910005aa810, 0x5689100056691000526910005e4910, 0x5a9210005ab110005aa910005a8910, 0x5a261800562618005ab41000569310, 0x526618005a461800524618005e2618, 0x5aa618005a86180056861800566618, 0x524818005e2818005a281800562818, 0x5688180056681800526818005a4818, 0x5a291800562918005aa818005a8818, 0x5e4918005a491800524918005e2918, 0x568918005e69180056691800526918, 0x5a9218005ab118005aa918005a8918, 0x5a252000562520005ab41800569318, 0x56652000526520005a452000524520, 0x5a272000562720005a852000568520, 0x526720005e472000524720005e2720, 0x5a872000568720005e672000566720, 0x524920005e2920005a292000562920, 0x5689200056692000526920005a4920, 0x569320005a9220005ab120005a8920, 0x5a462800524628005a262800562628, 0x5a8628005686280056662800526628, 0x5e2828005a282800562828005aa628, 0x526828005e4828005a482800524828, 0x5a882800568828005e682800566828, 0x569328005a9228005ab128005aa828, 0x5e2730005a273000562730005ab428, 0x56673000526730005a473000524730, 0x5aa730005a873000568730005e6730, 0x5ab43000569330005a9230005ab130, 0x5ab43800569338005a9238005ab138, 0x5ab44000569340005a9240005ab140, 0x5ab44800569348005a9248005ab148, 0xa9062010a1062010910620108906201, 0x9146201089462010b9062010b106201, 0x94462010b1462010a9462010a146201, 0xa1882010ac862010a44620109c46201, 0xac882010b9882010b1882010a988201, 0x944a2010bd882010bd482010b4c8201, 0xb4ca2010ac8a2010a44a20109c4a201, 0xac8c2010a44c20109c4c2010944c201, 0xb4c83010ac8830109ca22010b4cc201, 0x99ca301091ca3010bd883010bd48301, 0xac8a3010b1ca3010a9ca3010a1ca301, 0xa44e30109c4e3010944e3010b4ca301, 0xbd0e3010b4ce3010ac8e30109c8e301, 0x920c40109ca23010bd8e3010bd4e301, 0xac8c4010b20c4010aa0c4010a20c401, 0xac904010bd8c4010bd4c4010b4cc401, 0x9a4e5010924e5010bd504010b4d0401, 0xba4e5010b24e5010aa4e5010a24e501, 0xbd8e5010bd4e5010b4ce5010ac8e501, 0xac925010a45250109c5250109452501, 0x8a5060109ca25010bd525010b4d2501, 0xaa506010a25060109a5060109250601, 0xa45060109c50601094506010b250601, 0x9c52601094526010b4d06010ac90601, 0x9ca26010b4d26010ac926010a452601, 0xaa507010a25070109a5070109250701, 0x9c50701094507010ba507010b250701, 0xb4d07010ac9070109c907010a450701, 0xac9270109c927010bd907010bd50701, 0x9ca27010bd927010bd527010b4d2701, 0xb4d28010ac928010a45280109452801, 0xc0000000409ca290109ca2801, 0x440000003c0000003400000024, 0x840000006c0000005c00000054, 0xc4000000b40000009c00000094, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x33400000204000001f4000001dc, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x6bc0000069c0000068400000674, 0x71c000006fc000006e4000006d4, 0x89c000008940000077400000724, 0x8bc000008b4000008ac000008a4, 0x8f4000008ec000008dc000008c4, 0x994000009140000090c00000904, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xbb400000abc00000ab400000a54, 0xce400000cd400000bcc00000bc4, 0xd0c00000cfc00000cf400000cec, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c, 0xf4c00000f3400000f1c00000f0c, 0xfa400000f9c00000f8400000f64]
private def c_3_0 : List Nat := [0x37309440cc7801a4f02ce38006511a89840cc6802b9899dce93aa32463000241c0b9e38b00573133b9d5c2dd2a94ca2df66b3db2d666241bda78a0049a4f6f005bedd6e0045d3389, 0x5b81220c62a23da20e81bf60e6e488ed26de614507d900011269307a0386515990025f30994c0012e9646401188cc60015cc4cee7570b759a558a94ca2df67b65af178c61e371c2d, 0x4ee4264c82c002b9899dcea4d27944a654b75d0814b1951cc99004c84418cad47988b00e81bf60e911d84d266e8a271bc3e2c001a2ef2c185be58005714abac4cee752693ca2532a, 0x144c1f8f3408ca0ac600573133b9d46a312693ca253195b960402181b2264cf2227546482c000413222a753862990000e048840c015cc4cee752693ca2532a8cadd74a51016090ad, 0x79cbe61359b03074ff6e8c0d2d062cdcf60c001131905ae626773a76be81e302cc05fea969100186e6103000950c3ea0a007941460f300162b9899dcea35189349e51298cb199f34, 0xb85bacd5d064aa5328b7d7acf6cafdaec161b158ec965c5e2b18c302830015cc4cee751a8c16018c85301207105b20c18002c573133b9d46a312693ca253196309888fc458a18e83, 0x62e8b021c4cee74475118b1f1a8c290884563af0aa550057019899dceb1f1a8c29152622396544de48320884563af0aa900057019899dceb1f1a8c2916ab753098b000ae626773a, 0xae63d6a585d01e208147626773a8d4618e21522b0a4d108c2208fe37a5124c36f8ee269c1f318015c062e8b021c4cee758f8d4631ca94811cb2a26f1559007638ce110448a40015c, 0x9d63e3518522d44cde801b868f468002b9899dce88e596f318015cc4cee74c623964aede2b800195cc7ad4b0ba03c41028ec4cee751a8c290c4576884611043785186aa1395c000c, 0x10955384563a114844c604428f67722034c36e9e8f6b368002b80cc4cee758f8d46148576411318b5132e8b02163271a095203bc60340a41e02f34131800d378969e600ae033133b, 0x8c5be5129060300119063b25e0c0057018ba2c087133b9d63e3518522d5205764098898c63155384563a11a0ef7a0683afb4430e026f060018c90ae626773ac7c6a3057640317458, 0x27b48b08d440692eb65d22c2ed1899795a616f920e4e52c000188d7c459089686a20000cbbe249e20112e9585745a19f0ff0d16000f968868b9162b80271892a802b9899dceb1f1a, 0x5d5fafb7c6327d4a6168a2d8ea905160008a5512050b4609a58e002f1855a6100032ef89bc5e6f77a630001977c493df2ff05219529000032ef8927a45a4587cbfd0c5800032ef89, 0x5ba37124f53321f8f81333c7a457fa711e8669244250868000188d458a152cf0411196c8005dd6f4f5b242a75152a985090002c9626948000188dbbe249e5880a403a968b3dc34b6, 0x61a40000cbbade9f898c54635559d2caad3cabcf6b54072d04cf4358511a000065de9f892c2dda118a8c6aab3a5955a79579ed6a80e5a099e86b0a2160014eadad5ca00061612177, 0x61b1c000c4fa37124f4540d6cba52a2c40c7548298e0010845529c45bd92814491bd54d861b7cba4289c0c00a96904d9000061611b77c493d6e906827d4cc87e2284ccf193d8de35, 0x48002ef890bc5afc97beb7a017c373193e8800032ef8927a34b0906431df2880d25d6cba420382f1348a4e105800032ef892796120c846a2d18fc5b3e18e2108c0c349c7b39c8678, 0x78b4ca0624e0b53e6e24379864263800b177c4be510ba5a88435164b31caed156181bd0023a45cd143a95c00960d08422fe03c5128144941e00906f9e182401d29d8e000614104aa, 0xa788426ff41a1e1103a99baa2c2528cc2600bbb9d626981800b1772bb1d1091c4b4cc4e661270dc2173ac56c697c800198948b4ca0f116a7cdc486f30c84e60003123895d2d4428a, 0x7284d52624ec413f5aa8d5eab5609802ef8931231225878410850143bfd27146c97e2000764beef4fc4d4c8f516149a4e4f944ba532c82001e0de373c000577ca29f858bbb1d1091, 0x63800185809c00af77a7e253f45a8d1aab47ab522af49ad529cb4b455318e6773a2130977da2da462553e582262029d4e004182e1af9002c29ac70015cb177a7e258e20443e5188a, 0x312a910000995cb17746229eab507221fee7005df125809c014ec7a7d4ea25772a311487692d608204e909bf0137b9400d3551bc400b5aa91868118c1dca0006140c4486fb0d3842, 0x112d917036918a08ad55274bee72120d0f0d09800b0138015eef4fc4a9ea75163b95ced3551bc40145d3fc3498443e1d26944000b0138015eef89442612eb5523e1142645b05a4f9, 0x5b96110fc7c0999e3d22b758504371ada4880015eee9fc48a19e26223dc74dd7f9a58a782434d1000450adf8f71433c74426e9b0d2c52b8010687659080058bbe24ae1380220421c, 0x3f890ccc36380019899d4f67888006253f6f94ca0b000954b6565700032ef892c04d6ed05315d10a77e2d5162841b3c88cb282a9a60f48bd426004089994cf22a9c017709b414c9f, 0xc4c6050c034b94fe50472a9920b5946dcf1d9047dca00060a1068b22486444265c8ca08d47491a6e14891da4e700625962b173c5a7083134952d409175757e72800de4869b40000c, 0x6102906001409992e70020d16c7c4b95ce2e37be1ca000620d16c3519411a0b69bc1429134b49b8477bb09f0002f8f978f70003312f169940c508692a5a8122eaeafce700031068b, 0x13325cf09719c0be002b0244ae70027956251280018c7c48b886f169bd8c49c72849a47e32b09ca005caeafc1872800198963b41168372a05cef81710da6503138a10d2549a4eaa1, 0x2fb1da0aa69a445cc346e35e0d223b09ef1633bedd26960b74805f002603c186eae1666733800198963b4106e561a8ca08d4763416d569bc122d28391cc85f07b0936fb5d1143cb8, 0x2eaa2fc215d18c000cbbe24273e444bcae5863b42311b8ec7e40c6be5f4be503130dbe2e21b95386745975a57e372e9841204420be0090aecce00065dc272f2b96312c6be5f67c88, 0x1e214125355a140070660f0780070408e07000190c0495e3bc8a1450a6801214d26000a868851060006235301e0c3bd6614492a20e8e6e926429a0f00019892818986df21a70ce63, 0x995e7c588c31af97d4446e3b1f9031da05f31aa9a6911730d1b8d783488ec27bc583cfb74a0cc8605e3bc8a1449284e8fe42c1c0a13000311b8923b0906645e11574984d281c28e, 0xc4daedb6eb8dcae774bae070583c26170d872c15e6333c44d2ec1e530e861120f0001977bf84f009f76626d76db75c6e573ba5d6ed81c160f0985c361f1017074483c00065df132f, 0x741c8c60022ddefe13c007948445d27dd989890d061150897d86cb33121a6bc3c374a88f5429c54f52f80018138ac49d977c49fca08d69c1d1cdd3c1d18a5f00032ef7f09e013eec, 0x4918e10076e9c56665239dda4850003026ecbbe24fe506998c000cbbdfc27800f2913eecc4910be401d18d46c33f9411ad3803782a6523aa4be0009c46ef7fc027dd98933120f4d3, 0x550d8583113bd54000bbdfc278053215301e5d0853e148907434df869e80eb3609ed3400bbdfc27800f2913eecc4c0476c333121a698005dc3cba10dfc27804fbb313168886a2411, 0x5d5fc27804fbb3125f530850a5d3f9411a635505017126087434fb303a4f47b5997400693e20dbc602e2b0c000bbdfc27802fa990a1e5d085489fc4a6134a03112158df2e974009d, 0x176ef7f09e003ca45d27f12603112138a3109114c60005defe13c007948ba7627554444489d4cb810980000c2eddefe13c027dd9893f9411a6355308ca47692a42a5f00032ee1e, 0x451a16eb31097c01259c878ba008bc618f1a0f002ee1309802ff8909bb3009f0f290be604d17488c333121a61300030be5dbbdfc27800f2913eecc4a6888c33d309447e27855a45d, 0x309384731800181322109867f92a6440b7132310efcc741450a5629a5ba3a7d16480974e45024600004c19254f910cc7a2f8816e26461b1f9051410a02dd46b09bc402100174b5, 0x4e0e8000c46c00067f452096f0c058e9dedd3b8e800fc5ac9040eb5bac8d2420004c6e2d800b4000c22495329f2130cfe8d302e96a8a412dc420b318c1fe3a2043068001a0c20e30, 0x1a00026441a45c7501618583c42341ed6420112d570890b000269575ac04018593a0f8420016870164e858000c09c5e307f01a369f1aa84723d1f90486452316b08848a1d2dcb222, 0x7406000b7450a1f8280015426f34f98040b23640474423d980000c3fa340b4f655405a6c00154260c4fbcc683a3fa369eb5a82085aca300002701618e07400581a0f6b55922444b8, 0x13b0cf45f0c000ba1e52224ccb86189c30002a84c18f30b1803ca46788050183f858005509bcc2c600f33d4820142271c6622c04b4950c415868a20aa1de9384364c8545db74ee49, 0x31b051427412a558851e385b67c628a530ff689705200089dddd001f260005509b05e65d0f29892d1089c5b315833f4785604ab878002e9e8be850004cb2476f1b0005d0f29030b5, 0xa7c716f508f22a3efc901a642eb248d0000c2a84de65d14a7c2c341d1fd1b4f5ad41142d5bb08440b4e304b24d80344ee2d0004c1855799742c1e5308044ba52060fe504682d6a6c, 0x592dd142b7e26cd24d33bac92340004c18550b0a602504e90d1af34809d942d00154265a1c27452002a83026f32e858529f300b4409b1a1fd13011d10a0a680b000aa0c2eac93f18, 0x14c04fefc282751a43610d29f508c4723d1f900e9d67c353071c8e439d5b6d90b991dec81d000188d6149074c14732a4322918e8004d2499c74002a830ba9fa7d42311c8f47e4043, 0x8f47e40fc1d0f1d6b192085385980131948e609f4eee97f868740090c8a464c00030aa1379858ba9f14c04fe504ea3486c21a1f0d4c1c721cead16cb20983c00030aa1379858ba9f, 0x1d0ac88ca470f1fed10b9313859323e95a6d35069d23a0008438b17d1a898002a84d840e7685dba7c3bac600212ca7078000615426f30b1753e29809fca09d4690d8434a7d42311c, 0x29299502b26001fedd3b8f000550604de62d0f058baa45a9fd126680a8d2a3b7d0e80055098302cf32ea7c53013f8b474b516800185509bcc2c5d4f8a6027f16bf0a09d4690d8434, 0x331309e9c26b10c0ff6ea4ce31526000aa13798b43c16809693a3b67a58ba0a47a9a102b193bcc0001e23dc5083a93400132aa55f4960b1693a3bc70e9e62d0f174d8de653507804, 0x4a8e9e65d16878b0893315f1cfa1da599f34981308a3353421b315073fc088f5f9b0ace4851cc66000615900d62b0002655063ccba2d0f160ae3a0b404b49d4aa25f43b9a4c12d8e, 0x1d0b5dedd3a03968ed3d1ec76c42b0002655060b4755bac8cc9816809693a9579878bafa1da599ef027aa4c0ff6429850280015426f32ed3c5a1ea9562a9562600026550b404b49d, 0x4a8cc980e6f400dc0e0004caa0c19bccbafc1422d6e16809693a2c1d13d089c050855a560b905dac107344c24b6e038000c2a84c66f32ebf0508b5b85a025a4e8b09e9c108290908, 0x1d56eb20e3f9411a4c4e9b050336111858a654b2038ef7fa1c1c000604caa16071413a2d1d56eb2f33f931f88d2e9e8dd8e458b0d4b731ad042330037a006e14000262d1d56eb301, 0x51bcc1c8a2eadc502c318856cb4350a0005509bcc1c8a2eadc382d36639906e7a0a000132a8305a6c7983914162eb09bc95809fca0b74e8b152c80e3bc380009830aaf3168782c5d, 0xf058ba6c0e1e94627141fd1301c70cd4ca82310576ca1e14838000615426f3141fe0295169b112a92e8781c160e1e9462752229902177ad02e413e43182041980026550b0b4387a, 0x3f0b138215b2d0d42800030aa13140b4f4160e236025a4e93f1ca926828424160ad0f83300030aa13169e82c1c46c04b49d79839141e2ea996e41449371c2800030aa1379839142d, 0x5a00400550983050f307058388d809693a2727974fc2c4e2ed880a109a16cb456a12100160b7482010004caaf3072285a013a34402000995418160e236025a4e93c5af32e9e85033, 0x2e8585a1e07228384f46c04b49d13b3c5001532a08c415db11de4919376108f008001855098a1e65d168781c160e236025a4e89d489527a2802a96402842ef68ab42e4174304d04b, 0x42419fc280314d5e28001c1983f14000023515905de1c00289522c0b000260c2ab7d2ade2783954a35a3882c08162a4100006309388d043882c000615426502d37c1c000615426f3, 0x6004aa130728d540846b086c2cc702000132a8301caa2ea8dbe951c3793e4f0405838a61082974a556b0496287fb442e8a463e810000615402c155175744f4925190746c2262ab6, 0x203145ab74521df8dd348a000010a02dfe2d00154181300a3584de1b964fe5d53080440b5aacd58c145125062c00030265d0405984a246889be380e2985000009542636166382c00, 0x5d2cd58c10d125f6834580c000c09954b22c1bb0d1a0e2290054cf5e3145aef190c11c3300004aa137fb75284bc72a05432001542601c72a42a2c00030105d1430cfe8d613785845, 0x83006280410c6d255363840225d291663119b7a268d1db7c50002a84c0222101652aac6f82c5ac10d125f683458cc000c2a84c02280430c068d61378b2951b8b066a610088162d, 0x2a8048a462c8dc802c4f8a8908377af0f0546e8200001b40340600061540208018a08c35612889e8d0108858df3f1056eff43008000c0980c1028612891a021137d4c3814000aa13, 0x4b034000c2a84c8c450432d805046af1bc591b90058cf168c8548e778c010000095418030103410200a379744f478b1fe7e42074345f7d82000550600810de278b0547e5b8340013, 0xc70344c46228a996835b88cfc9f6f12080bc77950f0dd06800185501308fcb74622d0cfc7d899887b59376343d8c33c4c002a84c1801c70092ade3f2dc548b433f04cc4391ee26dd, 0x6f13c587e5bc69168621035fe0d00030aa010400c04c25113c442c53285367e8c1e0f64e5bc69168621035fe1f003f114fb6a9781a000602184a2468881a080004c1855008083e15, 0x86a7c941a1f1bc30ef65b022a3683a056a2884b8cec0800030a6806b8a000550600406205d01c2822278b1588641bbca41a2e42c4c0009804aa0c0f82006025328537181b9e0f64e, 0x4eaa82c02189c9882700004de2e4f87c00084eaa82c02139a188180004caa0801309bc3792a7c909d550581a002a84c0202018203e0d1008828ba599c8f6c10581c4cde2ca546eac, 0xf80810489ca7cb40d46c3d9c390f800aa0c0980810489ca213e0d2787c8769515aa7f41a1060f64a592ec14446087c0139585103000040093aaa2e8603e2779198489f040000208, 0x420256c0200030aa010102091394f84a9f50488349e72253602e002a83026010f9440408244e5109f0693cfd3fc72a682914a50830723dc556412052e9fe177e8184a1200030aa13, 0xc71b4f5393eac93eb075880d429552e5f6621086938dd1b8100f00433bd241183018000c0095426020693c10489ca7c3e510953ea091c73685e9e5e8dc2eb075ba00c19083a8ed06, 0x3fa00a2d7048000c136fb0c7008000181c0700004040c2a84cf20627966000600154041300818e479c71b4f5393eac93ed8252a8449c1bc02262660b74545c4181800022a84c0279, 0x5b8d0561e5303800092e8b0448c5b834000c011542607279648f394f8261c0d2d8e486be0480018022a84c8f394f9649f0e668e41a000980404550601c8f394f93cb30048da6d408, 0x53400ca3520addfe8605000121303009385d06b7d86084a8714c2210ae9687c60828090c650ec080006018045509824025d3f835460e10ad16c7c3563990917a21c56c106800045d, 0x160d94605000240e0c00a7008aa01854148d8003436ba078160e04000300e010484c0c024e0115415052360095163a5f66a068000e090304c04014e0115415110b006df618212a9f, 0x48000e0901039542c01d38d62a5330416030004c1803a753c1037a823600e607000154e06800080305000040903829540316194469f0180018063f859860a001542609020040d8e, 0x6008020a46c0122947a00c060002810068c018000a0201000260d010100c956f8dc12404ba99d27c35305f60b0b28c04000201c140d04859189d5b8b4120003810140d5500c5ab7, 0x2020061d0180006066f80c000404004280100008100413008000403aa80800028102c0400024100d5302000030402000050211812000480a00020001402041b02400030330c0a00, 0x40101bfc0200]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 946323 257904 autsM_0 autsA_1 autsB_3 specs_3 [] 9 9 511 63 310 51 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 257904 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_1 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 125728) = true := by decide
private def ptags_4 : List Nat := [0x5a47101805338b1401728b1400f28b, 0x5a87100056671000526710005e4710, 0x5e4810005a4810005e2810005aa710, 0x5aa810005a88100056681000526810, 0x56691000526910005e4910005a4910, 0x5ab41000569310005aa910005a8910, 0x526618005e4618005a4618005e2618, 0x5e2818005aa618005a861800566618, 0x56681800526818005e4818005a4818, 0x5a4918005e2918005aa818005a8818, 0x5689180056691800526918005e4918, 0x5ab41800569318005aa918005a8918, 0x526520005e4520005a4520005e2520, 0x5e2720005aa520005a852000566520, 0x5a87200056672000526720005a4720, 0x526920005a4920005e2920005aa720, 0x5aa920005a89200056892000566920, 0x5a4628005e2628005ab42000569320, 0x5a86280056662800526628005e4628, 0x5e4828005a4828005e2828005aa628, 0x5a8828005688280056682800526828, 0x5e2730005ab42800569328005aa828, 0x56673000526730005e4730005a4730, 0x5ab43000569330005aa730005a8730, 0x5ab44000569340005ab43800569338, 0x990620108906201005ab44800569348, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620108946201, 0xa44620109c462010b9462010b146201, 0xbd462010bd062010b4462010ac46201, 0xa9882010a188201089882010bd86201, 0xbd482010bd082010b9882010b188201, 0xac4a2010a44a20109c4a2010bd88201, 0xbd4a2010bd0a2010bcca2010b44a201, 0xac4c2010a44c20109c4c2010bd8a201, 0xbd4c2010bd0c2010bccc2010b44c201, 0xaca22010a4a220109ca22010bd8c201, 0xbd083010bcc83010a4883010b4e2201, 0xa1ca301099ca3010bd883010bd48301, 0xbcca3010b9ca3010b1ca3010a9ca301, 0xb44e3010bd8a3010bd4a3010bd0a301, 0xb4ce3010ac8e3010a48e30109c8e301, 0xbd8e3010bd4e3010bd0e3010bcce301, 0xb4e23010aca23010a4a230109ca2301, 0xa20c40109a0c4010920c4010bda6301, 0xa48c4010ba0c4010b20c4010aa0c401, 0xbd4c4010bd0c4010bccc4010ac8c401, 0xac904010a49040109c904010bd8c401, 0xbd904010bd504010bd104010bcd0401, 0xaa4e5010a24e5010924e5010bda6401, 0xb4ce5010a48e5010ba4e5010b24e501, 0xbd8e5010bd4e5010bd0e5010bcce501, 0xac925010a49250109c925010b452501, 0xbd925010bd525010bd125010b4d2501, 0xbda65010b4e25010aca25010a4a2501, 0xaa506010a25060109a5060109250601, 0xa4906010b4506010ba506010b250601, 0xb4526010ac526010bd906010ac90601, 0xbd526010bd126010ac9260109c92601, 0xaca26010a4a260109ca26010bd92601, 0x925070108a507010bda66010b4e2601, 0xb2507010aa507010a25070109a50701, 0xb4d07010ac907010a4907010ba50701, 0xbd907010bd507010bd107010bcd0701, 0xb4d27010ac927010a4927010b452701, 0xbd927010bd527010bd127010bcd2701, 0xb4e27010aca27010a4a270109ca2701, 0xac928010a49280109c928010bda6701, 0xa4a280109ca28010bd928010b4d2801, 0x9ca29010bda68010b4e28010aca2801, 0xbda69010b4e29010aca29010a4a2901, 0x34000000240000000c00000004, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1d4000001c4000001ac000001a4, 0x33400000204000001f4000001dc, 0x5740000056c0000056400000554, 0x5bc000005a40000059c00000594, 0x5fc000005ec000005e4000005d4, 0x6740000062c0000061c00000604, 0x6c4000006bc0000069c00000684, 0x9940000089c0000089400000774, 0xabc00000ab4000009ac000009a4, 0xbb400000aec00000adc00000ac4, 0xef400000dec00000de400000dd4, 0xefc]
private def c_4_0 : List Nat := [0x505d084d42b6d3cc90f854d4df1a83566ef003b9def02fbb8005f303c6600005474cf21004c26348a882862381f328140090d40fcb7050280148a2cc642472c27e420090d143321, 0x6b7856f76414d26004905c26158db7a380d120f968fa7b90986800624c000a49248009249a502e920047a3ef0000282e8426b6d0a5677820bc9c6384dbc5206bdd682c211a9de00, 0x77c81e0750fac0ec2f49ab93c4d2425168df0985637048e0187c9c1b315343414b4926004903c1af86f04456d44a000153045a282e7a78bbe40f03a87d602f3b3b8b25e0427126df, 0x2b3df4000a8b9bec807834b8fc810012404043bdc2280ac09f40049020080b07be9de000524c3b3045bb8f41f583c240946da14961842250004d243692800054c116ee3d3c51417, 0x1600192f82b95538c77b8b058000523516df6383c1a5771c5db6dc27408000a494c1169446861261d3d21240f0582b4e6fa813a1f00b0789a28b46f84e091c2e0f990fb2130d004e, 0x26a35c20f0bb7c2e00050b12730459e89617412564018781d42e000b84cd51b8e3546e3e26b14fa4507ad02e00050602e954a00014939822c3a9446be8969b371700d020ab8458ef, 0x87860945241b4e2e030621c06000505d18944596d361c349bc785766060000a3d4c1169316250d4703a92de1206d9346e8d0bad81e156f85c000a164c116943824c967a3abc240db, 0x2b14db6f690175e09e3a07806000505d189445bb8ded363878905d4f060000a4905d181670040229445bc5c6033194e2e8363938b6877e03008f401800149271ad9e2174625116f6, 0x1800141746251164a160d8d21c4d9b80e9300029dc7a6e36c6249272dc58000505d189445bb8f418242783c693a3c240db250d114b30706000920505d181670045288b3d00c304c, 0x4f078d26f3a51c584a1a229660e0c000141746251167a78ad9c643499a5061c16c8160f00c001240a0ba302ce008045288b3d00da8c804861e2b671a4cde83638724061783f0e60e, 0x459e858930f1bce84c2b3c1b72016000141746251167a4f130de83903c1601c15229bc0e49801240a0ba302c1177164130316001240a0185d181670040229445bba8cd4640243048, 0x904710614251b858000505d1894459e8d26f3a1188a4a78316403e414702818000282e8c4a22c2ce00800c302c78ad9c643348b438b0588822e0e291b8060005060061746059c094, 0x7a0110400053a0f41770231288b78ad4301c160c0dd20781cc291c1f2b5dc9b6a81d3afb1baf4365a55968000a0ba31288b41929366e6d81cae9d37000141746251167a582c5e027, 0x185d1894459ea371c1f0b03c69231158a5a002c1622716001240a0185d1894459e9e2e87082c20b570060382c181ba40f0569cc291c1f169049d0481e0818002486ac54b8dc52c9, 0x505d18944599428c745128d00005060061746251167aa316820f8342c16347780824112418b098d12d000141746251165d771643c1a531a0000a0ba316ae02d05082682d0001418, 0x5abec847f610312600051a02e8c4a22c9456453793a0e288bd6af6349090400051682e8c04861288b2e9a006e064040a51139800141746250d0c82b1bd8e2a340002f1b739a0dc00, 0x185d1894459e8d0f86484098b5701bc382f45052371c820f80e9d1b8d58a6800028b4180185d189445bb8f45904974dc6839a0a38931f1a0000a4905d1894459bd8e1c453781c23, 0x152293af663850a6e00180014180ba31288b37175dc592612196590002924682d06006174625116ee3d3e1921026121c06f418705f20453c028af8dc71a43e090a4d86e00028b418, 0x7cce6744919941641700028f41746251160346860986f4187a40767800c000a01a342e8c4a22cf48538c803cf03a060000a0ba31288b3d00c305a341b8125d2cb55b720781d0382f, 0x1cdd180001cd91600299e9048a0048668820002a6a7a001a0dc7e3980242383700006583400243332d000146d2c80015322980242310c000152101a48633299cd071359b4dc7d38, 0x490f824db7000231198d195b60001a488e194f9600ad16a802130a85985a200908c596cc0000d24475b8309cc86580227148a98d9000494e96c0001ce5660090ce12600908f91a00, 0x1188ac578000152101b5433324fcccb0ef0000cd87e0cbb80121490e00ad17400124d573adc18206439c00317038d943873800154ba4c76954c8f5347d1fa74829e1910389c600, 0x8480243258100243247d8001492339b462e06501470d17d00015237b80015227b00242cc73a8d460058bc9469f742f5e21c50a606ca300249dcef5dadde0360632040b150a645ef1, 0x8d049d8d623c6800d37512234000520c62d643b8232000500d24833799454b10cbb058db091f90e318c001252e8a801252d89801252c89000072888800072785800072685001240c, 0x8a31c000a01850de1e419818f192ebba34a85a9f1780e0cb79621c540006e448dc72082c308bd3aa800028066f0f20cc1186397632ee8d050f8411b9c05eb154064b6ba0a0012403, 0x51f0d63723210e0a873ac45ea14c0c55000019e520195400014604a9bd061e3b1ac28a863a1ddc310a001aac770471d8666380124d55baf018376388190c7002c4382f6f288464e, 0x500d24604a85128c736c8a46753b4903d254e2ba4c5d0306a1a581c2416e05063d1ca28133e028000500d24600a250f89554079385d034321a581c2416e0c64081304622b158e00, 0x63209cdc252e88a9873ab834dd090a1b04e0048462fa70371ced576360aca21731c000a01c8524604a8510a710f1bd38942e819930c8696070905b81418f4640489cec6b1982800, 0x9080c141426214e24e4491c627e0a000141e261818e4e3e2f128d53a138000a9080d241e261809c476ab72452357128ad240d4964c58653419e121eba9d2c52093801214907898b7, 0x3084445886b362c62293fd12000519cdb2291c924a31930e24eca940fa52670000c154440800152142a246280000280681771f8da47449390e94402206e4e0015c6c883da509c00, 0x10888b10d66c58c4517f31c00c747a51204d0f9c0e0000500d032144cca806d6ccce8219241628472a18cc7cb27c9418e000548406313921c32949148cce7544491903092a715d26, 0x7c8cc18b23800014144a939007027002420340828e05763cca806d4236a67414a120714247d0c323e393e46650591c0000a9080c6272442511e199148cce749232061254eabe4c07, 0x22808f70d8284cc5060080242b20f8c1caaa4c098c6017e2a60a6215c1c020090829c0e8650c46685380024292703a1f20c650c4e0576c92066b21980015214938264da9992070ca, 0x7f8ec040040c85240305138e0144ab2e654036a1667419a50a6b439bce2733a244ec025027ade2ec42c0ca00b81b0f106fe0680400929092190e459374653c093140af91000532ab, 0x2c00826c56211586641337dfc75200e81cf5010008cc309b71a03c673f868516084c0036670f2010d13154c29d098024203052dcdb2291c924b262c2d0f694069d5fb176087c4c7c, 0x4a938e0010100400920180818c822815a2f42c04976eb2107de099102bc511c6c1949ad70100178ec21108009206321949f09081ba1a572bc604500484060a5bbbcdb2291c924b26, 0x500c02913b1e432020000c15214a8500276359c404333c8651e9448135088818804012101a4814ee78b2e65339a4d66d379c4e67448192c9705027bc22ec35c8389a84010001414, 0x18a14fa951c25108571b9a8f8300ea7152061c00014831b1ecd24a0e0b537062d8e0000a01c84027d4aa4500020b9c8326d9148d13242b8da4a88932507069650c07caf6d8a42800, 0x7cb2818310bb210af2100e1623e4a20c6c7b3487028004902a42147d3a1c0f9063204038588059417790c50a7d4215c6ea8350747c004948414147d3a1c0f90632040016505de4ed, 0x1c25108571baa0d41d17bc938192c261583c1c002420a01a14027d418d8d27b2bcca666d0a0705ef24e864b099560f4700001a49622c0cb881820640c4009290828027d0a381d0fa, 0x2b8d9087b348c0389d7901c325886a647a3e0048414031c4ca668536850027d4aa5108571b9a8f8300ea71e4060c9621a981e0f8008105484066d994ce8141a150c28ee42804fa31, 0x998e07c424a210ae37351f0609c0326c96f20c96152380048414031f0e26533429b4027d4aa0cae36421ecd2304e81d364a79064b0a921002420a018e26533429b428013ea547c83, 0x29616e0c7a04850ed1f0001521490e028014abb9aacb73add409f4b8300af4093b450a5030f944991a8180030171bdae561f0012806530c0d4a71d81801210500c027d4acc8da85, 0x97004fa953aa50e82527a740e9b869887a39672fd8034072f8c80027371a0561cb397e3c278006e55600ca5e4e0000ddaca2c108000a9080d24380348a472492c995a14009b1969f, 0x3a250d2cf2713db8d0069ac72be130006a4b5e1ac000179050fa69230f576d08696d9c545fcbc6469001f1805c1cc34d2009080d240a032b4712291c924b2693ca042c894caa572d, 0x1c05196069148e4925932b4027d060856f172c04e00c231b0dfe3d320024203490287014658f80d2291c924b2693ca15a013ea55c221644a6552b96cb884126ebd03605791906026, 0x1c05196013eb21baf49506c0b2b96cb8963997b40644b00005e4143e9a4d6bc2f92d769b6e10caece878e8c6be2580002f20a1f48c375fb70c66b5f1ac011060110d200054852403, 0x91c924b2693ca15a14009f52acb130a0c8dd7a12c360567bc8dad08681cb8755e0b88c3b8835064bf5f18c4c0000bc9e8143e8e4c43d34b39785f2e2ed36431a43d7c633680124db, 0x488e028ee9148e4925931608e6c3ea5442228b84cfec206898000a9080c7014009f52a069148d5b2492c987c26489608e1b650a5ba211145c267f610340c009080d240a1f0e00d22, 0x4904850ed1080006922c3293e120db74260049484060a030e028013ea544ccb062ddab2291c924b262c04d843e10c5c460d3a03000ae578c07c000a3b84cae578c04c00054840601, 0x60038000a4a034ea0d0002924013e8500cf20eaf08c38658312aca093d0960d5f8e65e3268034000c7a0500c0179075787d870ae20261b9ada039258019ed41eb421a321daf84c00, 0x93ca2532a95cb65c1379085e805069d0601c3aaede00e708b61e2312b421a366734c74325f03400391e2f99c361a3704a00070941c0005031e806009f52b0f27b3c5407868e5ea0e, 0x60187014009f5960d1f355cef24f815e812768fc1c9678265781d03000382d758380121490e028cb060041ad5738853ef402834012101a4814380a32c18c803004fb2291c924b26, 0xa48080400005241109108040000808020090828fa141c018ec7101355cecb792c5e21c50a606c020002a42031c050020c03245dc6c23c8a463e0dc91bb25148a24c42030024292, 0x2a7a1a0607bc06cbc603383a3a072f8206370c3c860f000042010002f5e4bb5f870be0c5e2501a3707384d244120981e00051d41c000083c1a00051d01800194bc0c00490140a00, 0x78000292088440121700a000f25baf4402523261761c1300132bc0e8940081a18840121a1050000aa004000f26628decf7583e9f6b75ec0a130a85b222329954ae25138a809e804, 0x8425900f143a1f4331027962047a04638142f189d9063288400ab838ac28005bb8850100003c17097303c00014902c160007964a65a08504282118b204c28743b5c411103d15804, 0x9048001084b201e251016598ca02bd0231c6c098caec6b9344a0075b58982600084210907ac534258e045e80402ab04a0013181d6bb203c174251280178ec2310530bb5d0704c00, 0x679349cbc628d41e00262ec6c34628c4010f69944560088350a42a003d008317c059a85769854540c0b00002150a8002c2b0705800010b058003132c3da6541880220d42a8c40092, 0x56058b2b052330321305c260021002b95e2f0c80006190b0001e1084b2042250936dbaf4160100a9e86ab090202cbd9eea4663ee050b88caa571289c542d0e690a856667c0c59c61, 0xc8e0e0003022128e030000f10b44d0db7a31817097cc022e8d1631018ef0b125d21c55260780c0016432cc4f86dd21c062501c240ebfd6a3d0600038237f2d0781c0003c0805, 0x62342edb390a42cb00c83c000f10b44d00c6dbd017097cc022e8d62070c6ff618f418007f308781c000301e21689a02212843281c172c859629a0a024c43d352a85e0c000041209, 0x1003430533d208320006bf8c2cf7f9541a002a0350e0d0000cce03000301eee3608560a40c9a0521b6e82c45000780008d134031dc6c5806436296e82c451762070c6ff618f44200, 0x201872651cda204523b9c60f000301e7e46a2c3204689b914180082000211221d9c0100800020800800ae566e09000886782442000603cfc8d6d845169e80be0dc0b86ab19003, 0x4025288f3b878120004240f01f04800180807864e6f91085c30594522d189359ad8a0c8102c558047a04638ed0a024bc90040001e0c771f8b20e108001e0c68968085352061dc19, 0x7cc2564dd9e044090807001253b0600012ee3f1641c090005c30532c968e68a45a311a93712cd6c506408012f276845e804868312815483acbe090002012ed7923cee5b16c181800, 0x9f83e7a282cb204061550c132f01dafd2ebe1183c00929f03c00096614cb48a45a3126b35b05c926807049ba0b84c022ec40e18dfec31e83800096614cb4684522d189359ad8920c, 0x640820eab170c2390876aa8ca5d75850000804b30b20e08425902014049e80402c341eab182a930f01d2f174970e83c0008048382109093d00a0486b30a65a4522d189359ad818dd, 0x29969148b4624d66b6064f1644864c71d05e0c2f1d8c520860005e1eaf030000403c12cc2c8382109640802817832a85b1c843b4ca5e76050006230c342e000403c12cc2c8382109, 0x6896a140529c08e4fb0b3d9ee0c0002418090002198532c969148b4624d66b6060382109640801e1402ba1e93c08ac9da1a0c29c601f4c2f1e00c000241c10848500af40883ddacc, 0x11c8060200030e67e2d429c653813d9f6f701800120c01b880b0968bd022026c039d8d72680800098e360ca2607000120c071c8e67e46b8c06f301800180508049e909070001268, 0x48201cf276850beec171993ad6120380009073b422ca75854cc8f818142800040241cec6b980484d75b605a15378380008048385c664eb58480e00008129f0780004096500c0009, 0x7db6e048d8542cfcb78891444f25eb21e92a024ada10d898dcb7155d8189c3a603857c4331b7c2800048201c0c4f8587c290db6dba8d0588a0117623fcc61c0600012ca070301c00, 0x68301c0a1f0a5b68d3f2dc0a227a028000d0709db60a0954ce60a0002aa40a000241c9f0a09db6150884aaa01103421af806834000aaa054000804b3c48ce4f8301c597b0f9ee29, 0x2410030780802070b0f8521b6e82c4500008001a0202824180186a200e864a23d1c4a03800180912034000a048099c0c000080a1705000120e0603414720284024f4848140008, 0x7d83c000e2c838000f073dc1e00073d81e000532016000803c16220502800030282805008bb11fc3d31b0c14000080c500300038103e080001a0f0189c1c0003b6c1a000080c2407, 0x280edd070000809013401a000681008000501de80d0002c21150580016108982c000e05836560b0002c1a0e95038000e07c441c000703e160e0003a140f0003c1d02070001e0e, 0x280876010002006015e004000801014b80800010050d010001001790200006058297e0b000241a0c1b02c000b068240c060002002035e824000a00824200f09804000e040403408, 0x80814090301cd2010000808f801000160c06950040005804c601000040c0a5f0040001]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 480904 125728 autsM_0 autsA_0 autsB_4 specs_4 [] 9 9 511 63 368 50 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 125728 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_0 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,6,5]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1290144) = true := by decide
private def ptags_5 : List Nat := [0x526710005e4710005a471000564710, 0x5e2810005a8710005e671000566710, 0x526810005e4810005a481000564810, 0x5ec810005a8810005e681000566810, 0x5e4910005a491000564910005e2910, 0x5ed210005e69100056691000526910, 0x564618005e2618005a261800569310, 0x56661800526618005e4618005a4618, 0x5a2818005a861800568618005e6618, 0x5e4818005a481800564818005e2818, 0x5a2918005a8818005e681800526818, 0x5e4918005a491800564918005e2918, 0x5ed118005a8918005e691800526918, 0x5e2520005a252000569318005ed218, 0x5e6520005e4520005a452000564520, 0x5e2720005a2720005a852000568520, 0x5e672000526720005e472000564720, 0x5a4920005e2920005a292000568720, 0x5ed120005a8920005e6920005e4920, 0x564628005e2628005a262800569320, 0x56662800526628005e4628005a4628, 0x5a2828005a862800568628005e6628, 0x5e4828005a482800564828005e2828, 0x5ec828005a882800568828005e6828, 0x5a273000569328005ed228005ed128, 0x5e4730005a473000564730005e2730, 0x568730005e67300056673000526730, 0x5ed230005ed130005ec730005a8730, 0x569338005ed238005ed13800569330, 0x5ed14800569340005ed240005ed140, 0x91062010890620100569348005ed248, 0x89462010b9062010b1062010a106201, 0xb1462010a9462010994620109146201, 0xa44620109c46201094462010b946201, 0x91882010bd062010b4c62010ac46201, 0xb4c82010b9882010b18820109988201, 0x9c4a2010944a2010bd482010bd08201, 0xbd0a2010b4ca2010ac4a2010a44a201, 0x9c4c2010944c2010bd4a2010b54a201, 0xbd0c2010b4cc2010ac4c2010a44c201, 0x9c883010a4a220109ca22010bd4c201, 0x91ca3010bd483010bd083010b4c8301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0x944e3010b54a3010bd0a3010b4ca301, 0xbd0e3010b4ce3010ac4e30109c4e301, 0x920c4010a4a230109ca23010bd4e301, 0xb4cc4010ba0c4010b20c40109a0c401, 0xb5504010bd104010b4d040109c90401, 0xaa4e5010924e50108a4e5010bd50401, 0xb4ce50109c8e5010ba4e5010b24e501, 0x9c925010ac5250109c5250109452501, 0xbd525010b5525010bd125010b4d2501, 0x925060108a506010a4a250109ca2501, 0xba506010b2506010aa5060109a50601, 0x9c906010ac5060109c5060109450601, 0xac5260109c52601094526010b4d0601, 0xb5526010bd126010b4d260109c92601, 0x8a507010a4a260109ca26010bd52601, 0xb2507010a25070109a5070109250701, 0x9c907010ac50701094507010ba50701, 0xb5507010bd107010b4d07010a490701, 0xbd127010b4d270109c927010bd50701, 0xa4a270109ca27010bd527010b552701, 0xb4d280109c9280109c5280109452801, 0x9ca29010a4a280109ca28010bd52801, 0x240000000c000000040a4a2901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xc4000000bc000000a400000094, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x334000001d4000001cc000001c4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x78400000774000005fc000005ec, 0x894000007bc000007ac00000794, 0x8b4000008ac000008a40000089c, 0x904000008f4000008dc000008bc, 0xabc00000ab40000099400000914, 0xbb400000aec00000adc00000ac4, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xd0c00000cfc00000ce400000cdc, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xef400000e7c00000e6c00000e64, 0xf3400000f1c00000f0c00000efc, 0xf9c00000f8400000f6400000f4c, 0xfd400000fcc00000fac00000fa4]
private def c_5_0 : List Nat := [0x32a6ee80037a89daab3c05c9ee249954c4cdb9800fe8f0ddc800a251866109b4f24d2c509400213078321a100084dc60d07001ee1107830020d283d9ec01374da89461944a783971, 0x9406ee579b9de8cb7300519f6fc5128c097a002ec3772b99cee978bc800f74695caab1478ed5cdf1c8ddd69177bc000f74695caaed561bd517458bb80154c5165d801198d5d40068, 0xa60204b7304000f67f428e2e6009428946195d9bee680baa19124fbcdee3a65be2acf0300f0d5aed44609982f520b0cb6aa4203c0ef320800ca4f635f0007b8e5ec007b8dde400bb, 0x3ddcd1e2ac091e0522c1800f610b9a3c6181c1000704063604007bbfe009c37472e8201000315542fc0000f63f322e91c10bf8020d0a86438b225bea14077e001644aabbe8023129, 0x10fcce8e99000f72f994c65e003ddfa331a8dc723d20c12db0783001ef060bc35cf0247150ca44fec1801768f05e1801830a0600785c180308c6811841c5d4be1400c6769670800, 0xb92848e4028319183bc4802fe0ebb18b0eec791e40cc6c4000b6758161c007bc1ca9012c96cba5f34c3a3c2818bf80d8c62423145983001ec8e4063188b83b5c4c954c51661c007b, 0x345a58b3194dcac47399b18003dca5a2d24998c28963f8488ecbc5800029e331c5cf8a0060d4589c121a0d0a86438ea25bedcce606073cb06003da894619952012696964b65d88, 0xc800318a251a6c329e33310a98e40b460f8c001ef158cc79c5cf327c9e5f58101a3f18003db95c01423a3f1e003dcf1013d12e331b8e72b8028473fe30005038b9f1c004b310038d, 0x9a17077178945a2715c9800f7831039a1132c623f027923b15d8d32c64800140c02c0785c6003199009278e2e7c8c260c890e0816c20002792c54c734722005128c329e8424d2d8e, 0x5cb55ba1733bc80d944aa74aeaa119f56843100002a047c650007bc1cf324809ec1a170d87c404a75954b25a207323d0a4c5d19dd9934998877803e64c007b2604cfc2f164c26333, 0x9e6540008105cccf9237df0f2306bad8ea761540b260033e0d6c301a8a03ce66ce10e66b59e4800211536b060073368e0756eb6801060dc24ce00c1cf0409c73649013d3a897260e, 0x5594b329407621b98ac8be824dc00174aadccc80010a20762320dacc0025d88c4001a2d24998d2d8d0965c00081064d0195429ff2cd11e174aab9c9800b8521dae32c0004094373d, 0x5105db8ab4d93cdf9771188aacd4d802109b4d801269b2926c00a20b8c10c1b16e41bedc0002040200008326dcc6420ca4f082ad0c6710000f793040825480966565b97cc0501603, 0x5186524d85d9008e493e23060ab1c4ab2f88961425a9e9723000a251864417476a6db83043204f86724e212439490012d885128c33880025b1a12c4002e6853fe5c9252463700079, 0x182ec8f6424930f28c952032f2c830d2cb2d3f4b8050b76434150f8bae221168945626dc001ec40d85d9248e4046050f2abb9cab2f889618a5ac5974c9ccb8c5169ea92001ec40a2, 0x2d96e361b00002127cc54007b101c87f15768c1b8003da3040d85d9e49847b224861276e455d8c52c34ecb268cc9235208dc7a38920000a648e3f19068e75b88e2a003d881b092, 0x769f8d03a8a44a2712006453ce62845c008c6e24840678b1e426edbe1a1cc2710ada2c003de006e7e470bce0ec2c09db227001ed2467463b18a372c4551236180d43d7c3f3641516, 0x1ec408c6e449da143f9248eab494ab2f88964b4a52e5c45dcc0909639ac92001ec06403fc48009246081b9164065f11060d8d2173c554367b0f8845e2a13891fa223a6e000f213, 0xbac6e391d84052e6301b2c9120149000f74695ca9b0ed399a2f10884b98070635dcd622146000f620464625337ac845b17c100008e2d089fc22003d88118dc893b556143fa48708c, 0x5c07040003dd1a572abac6e391d842c9120159000f74695caab147835229309a555e977d39ddaee4e6e000f620a34ae55474624a0d48848b48f735d852f09b39a6c007b1051a572a, 0x1b908007b00822572a6e130707e013b1e87779108f0c62100084bd221080008150350e770040a06db3b8b8007b1051a572a4db72ea928dc723b08c65cf248f1c31884b21b0b8518f, 0x704120a7a49000f62c231f8ee00330716a66001ec112b6e4aaeab28dc723a42b980c16ab6a164382e21000f60895ca9b9758dc723b1f90ac86a286a078389e171d6444247860fc84, 0x3f93058aa31181a23c2eaf858000e8b1742e3a8b000d40c249361d16184b38562bf4f092001ec112a404b25b2ebb0b0c0d716000f67e42184c46064bb08c9b000205c593aa01d877, 0x478b0007b300dcfc184791e084a19294cc003d8225480960b44b2d9734cc00004184c48068894bb0217000f642892ac580b3b172e67f68930785d5f0b0007b2144956d4991992573, 0x30000f62c21318c066492d8649b826188e42000a864ff4d8020d7e84a4801955b0a864216a998007b2000d1f9532adb064200371643617000f642160d450d40f4c9542e333188003, 0xad582b95faed7936003dbb2ec772318830d13f8f0babe330025d769798a6860001ec582e04108c02549536a92aa7556592d97cd0b8626a5da6442001ec10805b0e0b22a816189f83, 0x2acc259553160476133c9e8745a0ce0af83c0b00008160b88512010d96a8900808007b210b05d1255d85249b010fe648e6a190b8e673b45a45301000f608954b25a609e4f4ea66, 0x8140c180c001ed44a30cca926969618a2f2dbb4b9640083022fb088543a1892001ece6403f8380cf23a9da0442001ec10a2518650175435c513738d83a391dbf8b00cf23a9da042c, 0x63544e69676168724660008007b0428946193a8950175435c512598d8a238d48e87838a1075fdfef20b8198c1c001ec10025128c322c6e109569249a59645c8b8fcc80c5d1d48400, 0x27431750e3a8b8007b1b8b00002bd4a100860e070001cc10b1d2280e0009e65be2ac602874870002001008007b0400944a30c908394daa030ec2843204f82ea753eaa5ca98b6a152, 0x214a0057a2d1d98c934097312e949800f6084065480abcb344785d2aae502003de04ec003d900b4003d91c8400942888202bd0720d72075feec2e49acb0eec791e00cc620802142c, 0x3e082f56494194e4bb478701c06b2bc8eac000082f45a3b2d492ab3e0c0f8003d8e16a0051a888215105ea512e954b526b2001ee5893004120a150a800824249bb4b57a461040041, 0xc2ca9004149dfe5a603e000f72b2080144a394106c815591f1808627b6d77650e070007b4936c004f2c8e176920028d44410aac8f820bd4a18cab1821836925da1800a3511042ab2, 0x3ca4956850a300e440761d4cabb490028cfb510198000010720d95849fd280b073a5b4f00a6440a127d2c8005d2ab690c000e1f09f2a401052772bfcb4c07c00008398647ba43014, 0x3284000a83c8c31692a6536e6145128c2e38202acc2c52393d760ebfba9f804020029d71238018006393dc80003d8e08eab7410070003d8c125379c4ee7539b8850fe851c248007b, 0x470bc3aec6c96020003d8403027390ff08ed4702ce0d923800f7811c1fd1e1ebe4de12e673c18427143a7824d60483604f0c21ac80003ddeb03070823cca4f630e0007bc084176ed, 0x4f8bc007ba30df008417b5c3a6d73c74351c8cc6e341d001ec6e7e470bc9c1d7639cda37001edf6fc3a51a8f4b743b9df4a0489a928913000f638c0900301023b630d85396006e7e, 0x59200b33f69d068543a2514a4a8618102026001ec70107dbf04d840edcc6a2f47b6098443aaf94a2a08000f74635879cc1b8ec66391a8d8bc00180e8bc3a00c21d4b0066c600d66e, 0x3aa51a20e313c1083798328719499a766b365e8fd8a401988df0dd348dc007d5a10c80001fa38466d5a0fc007b1f8fc007b988e00084bb1ddaf00ca274466d5a0dc007c9e0083886, 0xb920070000e008f826c323dd2180a6146e5d780e07f910963df46a1300138d5ca0fc001c4aa74c6534b04870c41c001729c1e0170cf01c000380274850318595105272d404f27a25, 0x399c26f0ba7cda00133b5767f1c0fc80e638079502023b25be67192d8d4003c0b5c4b61911c005510b4558611aab4800029188fe3873084aa3f568d47e00109556cad1a0fc004f, 0x7498b0c5227b98aa6b7db20e46e0013ccb2a2093c00180a1b9d38636954d4000e09976ed35060286d2a9b84c00371892e1782334f06e0034598610ba5cdc00369c13e1782388f06d, 0x3165392a40181272d30800381807175289730948001c0193ce8e64e1480ca87db1c20866918d2c123e3109e006c3b602652a825380506bc0f8002a9adf6c73918990740009838c3, 0x2000135171f800e66873196f038000989e7f478e07e40731a03ca8130004c1c019a8dc4f5de18a5023a966548020a4c4a7230cb536663058b2363092a31ecbc713c00720e00de102, 0x1f99d6cb71b60d12194c2447ac104835d2f05c8480a43623c4bc0d000f49aa95caf08a291f3ad8a4b1e8004c850e20068aa1f865309d488f8fcba2f900143f003a424137cb91e26c, 0x828f80180240f9ae752fafc4e00400b04eaa628fc2b05440cc2a003d9187e004e27cde3d000990a0db919500fb580bc1a0013215cc1e069c882b09519c1a0013215cc1e541c1381c, 0x20001cc700c09dd26d7b02c1216808f800184705024d028381c83f138011d3c0ac1a7b0985c361f10888f832968bb0da4270a8012a27618f8747d62dd897051f001863a55316ec33, 0xbcdee3d20b248ad966b58f47d68b48f4007bb50f8007bb38f4012723c8a4d241c001cc700f11d6cdf1905400260e0e01a181e819f66539398e08e0aaa07c9e201405899068012d17, 0xa9bc7a7823b5c3c356a0291c84160e0003e1019c5ac92180186041f00070800d8b538e62037c2ccb7014070000e19eeb79bd854df1e900e03c3518352da3d3c35cb60a420e00175, 0x6a39c50714f025ead6008142cf600800421c20ca8cf755b2c6f21e185eda91d1439ce2694f3f002097a854002606b1956150680070419519eea15bcc76f61500070703e105b48680, 0x588d4e4b30a800421c0a804de1b402d83c3518352da3d3c35c148e420b002000a8727801338b4873d2056ab805af026c1610932dc18e00800f75f04800f75d02800421c43ad83c30, 0xe004feab01860286b1f3eec2e97b194e4179e0250e163c37a0a7018a394c4b048018aec2d858013d029e2ecec2d824015ab05701205af0140021009ac2a67168d184b33900400b6, 0x63841a59131849a02d001ac4215598d02a006319438d30f08058a8b1842c4800287800200e0b0249ec8e3a121041c186c2c00341c18e160018d046f414d07a61b41c18e0f0001a26, 0x168904ee90b0fcfc8e3839ce2234f2b910532b8652e15002018c6b1687020b65b8d83e89739c04e2700070313c834f6ec7784bb322243f16c74e95c1c04e24000b5862d0007040a8, 0xaa28682b57054002a14ab82a0004a3c38bb01619d2140c1068efb773f254750eac20d483bc25ae1a272101a001303412c635855f60246024000d130258c6b0e194e41e0a9fe2418, 0x9800744862878002604a3c38bb01619d21463034e41883056c92eb29d44aec0b0b92e1d55074001a4fa383a3371b38a61d002995c4b29b8c3a00954b52616001deecec3ac0a065f, 0xc0990087082a16e2c0f8fdc67e19874002604a3c38bb01619d21463034e41d405d50f82bcaa06d7b44c78252072b40a0b8b8078736f53db8543d8104c26003ac8dd92509c9cfc35, 0x630340c0e780240009478717602c33a428139e0367b0281a010e29082dc1a0009a704c09478717602c33a428c6069c83075760742a2c02aa2c56306800269c04a3c38bb01619d214, 0x5b02c00090e01884140bc100c00048343818471f81c06633b56a0b29202041a3a8dd7c3c030003803633b4040b293c01c0004870b4037d80c007b26034001c13025778647809d214, 0x4a98c2e0076314b05bb2c0e04b65b8a42a00adac028000303840043c824841c42dccc4c20b4b880120cb3dc0954e95826000490ac80d0e586084a05dcd00c202d941c00192946835, 0x5a854c88e6b874144a5c388021a4d284a00a000241a130585d6a060708008493c8711cd75e02802b80d26942500e800241972280e21a000181c2002024841c613282d2e2004832cb, 0x49081c131802a78d3059282edfa04f96cb71b07d129d0c828000921034260b0bd000c0e248c1493c69b7e7cb71b07d129d0c82c0009215680c0e1004c601402124f364068725c16, 0x688f0babe0a000120d9e02816809eca8825a769d574810304d0a1c20188765c09065718f45a74445011abc280095200833d0804c00093b16900ed1284000203b04212b08302c0006, 0x12d502e003dd5c28000502678140b84cecb584b1a0c026c231f6b01784c000274ac05002000280c0942dce54412d3b404c3749702e009e0280c090682e5480099067a852d3b4ea14, 0x209682ced971825e649a2e8c45c3a83205034597456295681800130502438179520082340d96820166c31a5d2f9a188b902151755a170004c14093b51eb11d0a5eef37533d21b156, 0x8e852f779ba99e9042ab362a825060000c090687014b5b9aac3003481101400030241a1c9520128412d059572e3010a5e6476cd1745d2e1d6040a000241a1c03028261742dce5480, 0x5014c2e00030251ae22503c000f03bcc0e0004830ec4205072ea3dbcdb6f6308f49e412293490280004830ec42b20280c1c09a1c7a32155b5fc793ac002600b28942600050268f58, 0x2e9d57c0a00018121c0501e5494209682d2e214bd8ced084d0bb022e01c000a030241a1c5a830ec5a2159026141a19eca7e02862c2203c8c00815322e8b0070785d04cd1901c0098, 0xe06006902200c000603a7278090e4a90094c89067a5a052ad8c4200816c212c7b2ca8010002654412d01e78809e81939914a034383c2aa40300a76838407902048c58f679501400, 0x69c8806ab2d47e42030001c12426981803098321d380d0e0846504101e408925b8d83e897384b1e5467960a2ba018000c0700c260c8704ad538c63b02c068510809b00200018120d, 0x1800020801000120d0301d38015ac260c870110806d302969563282080f204493356e580fae9ce510080012022101da72200c260d75bcdee3f2102800020784c1aeb79bd8256a42, 0x100c08050081802006c5f00c0000d18020000ca40a0000cdc080001804080501800f611028000359020000318]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 946323 1290144 autsM_0 autsA_1 autsB_5 specs_5 [] 9 9 511 63 356 39 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1290144 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_1 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 495520) = true := by decide
private def ptags_6 : List Nat := [0x5a471000564710005e2710005a2710, 0x564810005e2810005e8710005e4710, 0x5e881000568810005e4810005a4810, 0x5a491000564910005e2910005a2910, 0x5e93100056931000568910005e4910, 0x5a461800564618005e2618005a2618, 0x5a28180056861800526618005e4618, 0x5e4818005a481800564818005e2818, 0x5a491800564918005e2918005a2918, 0x5e93180056931800568918005e4918, 0x5a452000564520005e2520005a2520, 0x5e2720005a272000568520005e4520, 0x5e6720005e4720005a472000564720, 0x564920005e2920005a2920005e8720, 0x5a262800568920005e4920005a4920, 0x5e4628005a462800564628005e2628, 0x564828005e2828005a2828005e8628, 0x569328005e8828005e4828005a4828, 0x564730005e2730005a2730005e9328, 0x56873000526730005e4730005a4730, 0x569338005e933000569330005e8730, 0x569348005e934000569340005e9338, 0xa9062010910620108906201005e9348, 0x9146201089462010b9062010b106201, 0x9c46201094462010b9462010b146201, 0xbd462010b5462010ac462010a446201, 0xb1882010a9882010918820108988201, 0xb5082010ac48201094482010b988201, 0xa44a2010944a2010bd882010bd48201, 0xbd4a2010b54a2010b50a2010ac4a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd4c2010b54c20109c8c2010ac4c201, 0x94483010bdaa2010a4a220109ca2201, 0xbd883010bd483010b5083010b4c8301, 0xb9ca3010b1ca301091ca301089ca301, 0xa44e30109c4e3010944e3010bd4a301, 0x9ca23010bd8e3010bd4e3010ac4e301, 0xaa0c4010920c4010bdaa3010a4a2301, 0xbd8c4010bd4c4010ba0c4010b20c401, 0x8a4e5010bdaa4010bd904010bd50401, 0xba4e5010b24e5010aa4e5010924e501, 0xb5525010a4925010ac525010bd8e501, 0xa4a250109ca25010bd925010bd52501, 0xaa506010925060108a506010bdaa501, 0xa4906010ac506010ba506010b250601, 0xb5126010ac52601094526010bd50601, 0x9ca26010bd926010bd526010b552601, 0x925070108a507010bdaa6010a4a2601, 0xac50701094507010ba507010b250701, 0x94527010bd907010bd507010a490701, 0xbd927010bd527010a4927010ac52701, 0xbd928010bdaa7010a4a270109ca2701, 0x9ca29010bdaa8010a4a280109ca2801, 0xc000000040bdaa9010a4a2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x674000005e4000005dc000005d4, 0x89c00000894000007740000067c, 0x8bc000008b4000008ac000008a4, 0x8f4000008ec000008dc000008c4, 0x994000009140000090c00000904, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xc1c00000c0400000bec00000bd4, 0xce400000cdc00000cd400000c2c, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xe6c00000e6400000e5c00000e3c, 0xefc00000ef400000e7c]
private def c_6_0 : List Nat := [0x40a082813998ccb66a371349c301bafa22f65905dea684887627158a1b800814104e64d71ba9054733a8b4d44d200f97d3300168be3715292640000c4002006b96a62008017e0330, 0x40a08289f3697a6a4e3d12c2ce844969c8e57339d120040a08285e36cd4f4c60b0e0c6cb12cd4008141050bc6d09abcf41631998401e633180019304d080a49a80044944a8a26800, 0x6028800199a2288089512b47e2c4ca7c8a38604d8002b1f27d302c222a9801044801028209850da5e38864c05b200acf06000004088141050dc6d2f224b66a0c9b8006e192251200, 0x301b9126d4d029801008b58705c07a6d3e8a378f85ea23ab0c866f004d8bc894480112a145040225c6b224000f118e0b85c00101442b1f2253011223011200512b47e2c4ca7c1238, 0x4510112a4552c485003a97e023e259f544000c88d2c660c071629b00004c06d4d029801008b59760f2ba2514230c1992c1d4c0007eaa21c00ea5f808f8947d44801a2d22b95c0001, 0x6ac41a001b034425a068011440221d55a296ba10880000b0020116b03d44c26826da2d28bb0cac4b59c60cc174a2544e9b00359368a202a885003a97e023e259f536006b300ae9b, 0xf000dc01301bd300d2f066688a202903d033491108d8823643ada7abd85e9e04b00200f6b03400944a8a108003c1f47c440012c2c8e0f00130013026c120a69a7810440c8792c18, 0x4fcdcd535060003c3d232d018473a03000d72f07802539b2307a417a9d1ec1417928fc889ba64380a2b9f800c24f04412c09b8009651674d800840b30c004b66b38aa6f002f17a53, 0x611c2c5a2fb91ca3d73291ce25743018c2f25025320c00030dc0d0f1bc025e460f6005f80b5c5e4a4fa21321c0fa5caf359b91c006e06878de014530cbc8c1ec00bf016b9f85e0c, 0x2384d00740ba28b62d221f800814104c8e6833074e800183359c5506800020d061b53447052bcae11082edac0f3a1f578bd29030004a980f086aa3a00102820a11c000d370043c6f, 0x5db583c0f511f800b14c8d96200009a512a1601181462520744030472d00001083581e7d5522514230c1992c1d4480178bd292a80081411e88e743f04cfa1745100887e00205047a, 0x3f0000331060dcdc0d520aa60c23f128b492082ecfc00061b8026f9932d48d70b2c52409600401e23512292e2d4900142c023028126258874b45a00030dc01348dcfcb4588258010, 0x3d248dec6001b9487e2b8808c8a490003a432f9f80134100955e6e00006626e060dc1acb52308547e398b48c5b6015c4674060000331060dcdc0d520aa60c2991fa2e578c02494b1, 0x1035c00814104c8f316335c6f337b2bc984e4031801331996cd4230b93974f600205041323980e29718b5c0131603186ecb63002620d520a8e62d2d9a84617202e9960023980da5e, 0x205041323cc5966036978f46a0b30cde5f610f44a78509e00078388acf0001b83584cb004c4e8c66b8ddec0d65a914246630008f31998cc605b9808054627b0008e6036978f4c3, 0x6620c021505ecb4d27812c0084043c9b2f065153420358880f220013c0960268dec29b9798625808019ace2a1500131631e2003799ac8664e3531800814104c8e60389a86300, 0x98ac46e0d5db5a64a40787438a24b25c462d452880001063188931021505e891bad1625a0484176d60f2881eb400011301e36a7014c0448451200022626a5e0526d30000c8750935, 0x231cd30000096a2e0c9881088542b82812b12540e31062fc22150c86c3d240d99110006d2f065089200030033163010a82f222d094b12d02420a24fa613897378e124d62f044b400, 0x129a001312cac9845a069a00033271a8b40040a08264798910745b35094c4681505ce6802016400d46a964880000cc4185a22260f1001bccd6433271a818009895dae377b035482a, 0x2c800d07e40a082647924c4600d5fc94b4333a18d006a0b968004798981ae6d2f1e8aeaf61858fc252fb91caa47312dcee83f0008f3134181345e3d30c2c5f72395cce77412d8444, 0x1f28801312fa10548c4c002620d2ccba492d2d4a8d05f152314825221d0012597c9a5327941a0012b96168012e98a050413341f8b25a520a940f52f9cdef2f16be0e85b353e42e7d, 0x978bc941d21a71186f63000020c2c811692e98a81ea5f17bde5ef844be57e002ccba4931069d1149892cbcd01d95232562a230b5eaf77c3e544975a000b2a2079d4fa3e510014cb7, 0x21be5a5a951a1c8e57339d68ae76a245eea76224000c5fc1c0259022d2626f5740d130517a38de005f8041859022d262c6472105e4a4e1bc7a8c378017e010616408b4974926325, 0x25405320d3a025849845300752f4ba25eaf87ba24002a212315ac31f2f9120000830b2049749262bf37cb4b52a34391cae673a25d0e917929d69976824ae6f0000662bf064925c59, 0x87804000106164093137834e89837800033106490b2044e0bd126f4d2783c094926cde00641524ac948a38469c00030032498a2541257439dc8e573224000c7c9bc0259024ba622f, 0x2d001d8ea06002473197490b2016c4965e686c8be546c9592a06da82bd612f7853e216fb873f21efe513fc080000cc419249716408895740cde6882caa0f2b2d4265b0a4542d450e, 0x7339c18e817928d8040048cb20c552d96e7d07830000191cc4085f72395cce7573b4182f36174b25a0c0fd289513998d0ad1f2dc1ed46a96018001510c809a34000025d36134308a, 0x20c2648900361b24a0000418f3880bc946c060000801988305f30913a0532173985cc6f900563cb10e03000e4729bc013100974d84a0acc1d0e472b9dcc0c0000647310217dc8e5, 0x9b0ba5a26860d063422512a79462b44e301f1993e1407ac0100b381d85c140002c0cc5058013e0c81300100a58268287c03049941400032040129944f6ca0a0ece014000320469, 0x5011488c089b9804d0d000190234b6894010a1e954680d1f55e086990c14790a000025d062f17a685787d28950d068000c812a8fa1e3d1a4080107ae86e11391a0000c811a5b44a, 0x34c0c08da25224e4470a41a110a864361e5a0c21128951399834b31f234809a0515c280004345a4560d0001902009a5b44a449c88e6c0a1093c43050680ac0341687e14000320447, 0x5158000c8111c08012e97c426c2b1f4b4af60134ac000883dac5a00010025d06408be21362a8b44d1f8f980755403cac0000974190281c103804109a53cd01b8680001361741902, 0x36010e437154c8c40d420cc9a1e4bac8401a00004d85d06408d30302050bf0410929b8de70384341d2b1c906621bb58922d2325dc44d2db001e14002ad58492480019022f8688e56, 0x1868000c811a4025d3605260da250689a1847050001a342bc34000640834473485260da25004d85d02028ac8e268143d324d06801020c07d54d33e820ac0006408d214983689401, 0x7a30804109098ca260029d70412080102820998c001a06408d21417cc1b44a331f42e5b000041902348505f3014985b44a268611c4d0003204690a0be60da2518d1c944a89ccc91, 0x51e40200060117abc811a4282f66b389e2600068020c811a4282f980a4c2da250106c4d5887cb6631315180910785d720400134340c811a4282f9836894041b00d22175f2e4324e, 0x5a87440840a000031098cc245117448408e7731be252058c783842458300001884c660e81e39d16e60a9bc08000083204690a0be602930868087a0f2a8fabe130c80697041598843, 0xc417c043e98c061a6795408008814ca44f5f010fa630d09800015f44263308880d9e05368a86a33310512e1a8944c4514594543a1a0000621319823d08280c22d0c290d00010c4, 0x678149c925f0d0308b428a43000884c6600c6d12834905506c98910d802213198031b44a13068a0bc4885c36950d000031098cc008516780cfae81eb9d18e60b1bc34003180c0600, 0x4a89c08000083220143e2f663306d128fa0309b3d22642709c089002000020c884c6601b3e98c06cf028603c6d150ccc4970a0500001884c6600c6d12834900d9f4069113a511e63, 0x270126230369800a1a0038de6f48145a46140c01c6e222f03801238b0380ec20380184a42186000042584e62303691c0a14003cc04303684c0110984c418da250517a04262442e94, 0x6084050a4151248c2f000dc8828004c404aa0a11c3626053086e112206c0097578e9482a248b44c0000809541467a681497578c4229f660e436000081098cf27069e602181b40400, 0x638bc00010d80954146780d062d801c4bc3161a5c4009638b40131130bcb22d16800d47a99059182d1e9cc5a000080954146780e621b36a0c4c2f2c8dd84a4151248c1b0000412c7, 0x12a828cf4babc62114fb307233000048f31053098e112207d46457fbf5f8fa190a5eaf87b8c8005d36054785f1900262362e8843e5f420f5181f000045eaf08841982f000041409, 0x3ecc4081b7a97deef87c88926210e3044c000081d4a2a1e90d341b000f052424c81c00025505036e379bd22d23038606e222f00800025505009310d8b48e2f19098661b000045a47, 0x6d928d631994005e84190f432a54b9b878c73f8245e0036a68145719001185e1ea68145717800020e1347804cf019f6625f8f8dc450049a30bc1524af8fe40178b40001010399e03, 0x10a4c04000089948020733c067d9886c543d800c85a00008081ccf019f662041337c5add6d928dee673ba5d62f2c911de1178a01e43d12a304c000083a622d0133c067d02099bedd, 0x23300081102810007d5d03c0a002fcc5543e511d4b43610840ba04000788003000101d310106828303d078da0501000020e9880808cf019f44ccc612905af52f925ee467c15df21d, 0xd000040131c0cbf04070518008698708a8b0a000c65f9883d44d61b084205d0a00004638197e09310e98814c02d2886c21081741c00011f4c69a3681414c002800044901a68da7e, 0x1300004a10d044da1a0000956ac451202e194686800020240cbf04984c494dc6f381c21a5518028a155ab11448712a4b814002a87c750a0500002021f4c6050f05142ab5603c90a9, 0x2f01000020d1f4c6140240cbf040707180115117844040000410d30e115161c00009346d05045802600008280498aa8c01a1f2b47e26601108ab10d000081455180345f08a88bc22, 0x1222cba2905800040d6d129245a0803c28844a255142701a350e3e5bac06c08059b0e03f171d8160000864488b440a428003e9982e944a89c1c0001050347d318983c0450a282225, 0x280002029883408da25248c00e05b01420805275a69a0491406a3568f960141b0499451031f00c00090ece01200351aa580a000040106b6894920883cb41005a69743221aa47c8a, 0x5d0192e322e9b02a242fa28863e548200002988340a0c259b5347e0530064260335820392e9b13e151217d144315aa40c0001004705c4fa28722c518180002988340caa3d0780a26, 0x900262f57c3dc1c0011890ce0b00008033106814184b36a68fc0a0325d80321335974081b02c7c8a1205d169614874be08002a54c4305800053106814184b4d1f8da0a60099ac10, 0x988340a0c259b5347e05300100f1904016f2090d9e05d77085d65f37ba5cee6058000401988340a0c259b5347e05300100f0802d14064b8c9f2ed75ba41c0773a2ceee61f1bd7c15, 0x2fbe40c214985844b252074ae492301c00010117c0b316628d823711230bc49238448ac0030000401988340a0c25a68da7e0509864c00325c100f05a8d76071f9d556ac240140002, 0x8025f03c0e080402cc596210ea4c08000101c080598ad0e8c2450a0740b5125c16000117c0f03820100b31040dc50595a288221c55079000b00309484604000040102b3ca80e, 0x2287d4a03018000202020159e548ecc40d1c0dc6e2e578d11a328c420800c00014c46c0402b6895323f019800805099241e03000fc0402840e41105060ae060002c0804000180804, 0x1280c0001014c40a03660dd428a129788e1103000040102016623601a851424499744a1061290fc2a0180005311b0140c786132c06c008044e4030000803310332c0ac23c0998e09, 0x129030ae190f402000080c8802010000659024c44c112f09508c325368040001004072e02016622a5a1d14ac74c10a5e0100004040402cc406cc51b046e420311580573c044bd34, 0x10100c084b0080004010184c020000c4006000100c08050d80800017981400018101000017a00c00018b00800050200cb201]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 480904 495520 autsM_0 autsA_0 autsB_6 specs_6 [] 9 9 511 63 281 35 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 495520 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_0 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 1691424) = true := by decide
private def ptags_7 : List Nat := [0x5e4710005a4710005a27101001b38b, 0x5aa710005687100056671000526710, 0x526810005e4810005a4810005ea710, 0x5ea810005aa8100056881000566810, 0x56691000526910005e4910005a4910, 0x5ed210005ea910005aa91000568910, 0x5a4618005e2618005a261800569310, 0x5aa6180056861800566618005e4618, 0x5a4818005e2818005a2818005ea618, 0x5aa8180056881800526818005e4818, 0x5a4918005e2918005a2918005ea818, 0x5689180056691800526918005e4918, 0x5ed218005ed118005ea918005aa918, 0x5a4520005e2520005a252000569318, 0x5685200056652000526520005e4520, 0x5e2720005a2720005ea520005aa520, 0x56872000566720005e4720005a4720, 0x5a4920005e2920005a2920005aa720, 0x5689200056692000526920005e4920, 0x569320005ed120005ea920005aa920, 0x5e4628005a4628005e2628005a2628, 0x5ea628005686280056662800526628, 0x5e4828005a4828005e2828005a2828, 0x5aa828005688280056682800526828, 0x569328005ed228005ed128005ea828, 0x5e4730005a4730005e2730005a2730, 0x5ea730005aa7300056873000566730, 0x5ed53000569330005ed230005ed130, 0x5ed53800569338005ed238005ed138, 0x5ed54000569340005ed240005ed140, 0x5ed54800569348005ed248005ed148, 0xb9062010b1062010a90620108906201, 0xb9462010b1462010a94620108946201, 0xb5062010b4c62010ac4620109c46201, 0xb9882010b1882010a9882010bd06201, 0xbd082010b5082010bcc82010b4c8201, 0xb4ca2010ac4a2010a44a20109c4a201, 0x9c4c2010bd0a2010b50a2010bcca201, 0x9ca22010b4cc2010ac4c2010a44c201, 0xa48830109c883010aca22010a4a2201, 0xb5083010bcc83010b4c83010ac88301, 0xb1ca3010a9ca301091ca3010bd08301, 0xbd0a3010b50a3010b4ca3010b9ca301, 0xa48e30109c8e3010ac4e3010a44e301, 0xa4a230109ca23010b4ce3010ac8e301, 0xb20c4010aa0c4010920c4010aca2301, 0xbd0c4010b50c4010b4cc4010ba0c401, 0xb4d04010ac904010a49040109c90401, 0x8a4e5010bd104010b5104010bcd0401, 0xbcce5010ba4e5010b24e5010aa4e501, 0xa45250109c525010bd0e5010b50e501, 0xac925010a49250109c925010ac52501, 0x8a506010aca25010a4a250109ca2501, 0xba506010b2506010aa5060109250601, 0x9c526010bd106010b5106010bcd0601, 0xbcd26010b4d26010ac526010a452601, 0xa4a260109ca26010bd126010b512601, 0xa2507010925070108a507010aca2601, 0x9c907010ba507010b2507010aa50701, 0xbcd07010b4d07010ac907010a490701, 0xbcd27010b4d27010ac527010bd10701, 0xaca27010a4a270109ca27010b512701, 0xb5128010ac928010a49280109c92801, 0xaca28010a4a280109ca28010bd12801, 0x40aca29010a4a290109ca2901, 0x4400000034000000240000000c, 0x94000000840000006c0000005c, 0xe4000000cc000000bc000000a4, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x55400000334000001a400000194, 0x594000005740000056c00000564, 0x5dc000005bc000005ac0000059c, 0x89400000774000005fc000005ec, 0x8c4000008b4000008a40000089c, 0x91c0000090c000008ec000008dc, 0xabc00000ab4000009940000092c, 0xbec00000bd400000bc400000bb4, 0xc2c00000c1c00000c1400000c04, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xe8c00000e7c00000e6c00000e5c, 0xe94]
private def c_7_0 : List Nat := [0x5849aa7a001e4f47c819e400e372394de9e00009389d002713a9e0ca70007d8e4c804361fc1004009ac9e380282144b2b8010028512632a05504004ca4e650122c04008246cfa7d, 0x9b47673389b9e8007d2d8d9a25b00345a4d332344007d892cd02241b20c48004f06dc6b35a00166b45a8d566003ea783712409e4dad73e0d1aa0a3fa0c6ce3000485a803e001728c, 0x1f9198ce300278f4d269800fad240230371289c5166818a8962ceb8b999a40005ae5d604332d1a4007b3ddf0735a000fa9e3c9e8dab46ba0024186aa2c485b6320c7e228f4ca74e6, 0x23349a928720b1663395089012b05b4572eb3415090de669b1d2b1731b9ec0072ab0ae5f6d398001f13b69ca003e919c82c240c49aa1240020701811edc8003e93da69c8e4ca8436, 0x1274faf61fad006837199e3d1d99c1669062341dae9c4e000fa4f3b091721b11149013554a7008665a270007d0220118684f19a2e1b9920627148b455ee003e8093ae327b195079, 0x11f53a241b344711d8f13cb6e329b5cf2d223351030583422130a85c30c6c71992100cd6f02c7ab9509b1cce94e000fa9d7193dec3f5a3dc066741a7166241a35d007905bac4800, 0x135dc81143a6c32937c2b1605702b69de0c028003e306ebe00002442643e9b0021d361e43800047d1b344711d8f35c8cd440c160d0884c2a170c319e58ecd6f0f4d8a174b99ec00, 0x50add0e88138c1fa9b001f53a024e0906cd11c4763c4f2db8ca6d73cb488cd440c160d0884c2a170c72044c6c77b8fd000b5cbd89aa102add34874409c60fd028002a0e7ea1c009d, 0x1ba104ab382c18b6004e815708b0509000023ea749ee3120d8b6d140c74c6531c4163cd7831e48cd263b5211097bc2a170c4e01446b94d884d8b102800fa9d01119c8113cb79344d, 0x1bb4538004e808fa9c121b5b0d212acc47369ecde7d389fd01c73c204ed8f392e345c6003e80a3d418eb8c009d010913d2837360165b68a04b9294208d38004e9f53c243702d1907, 0x37094009d011f538793b3a8162423d0da4e3328de8884598944a00011f53a9c3c8900a818e86a3c7f32829d4e300274040b2db51a2811197108d200274fa244e1b5a4d805b8d085c, 0x7c4edb69800047d4eb4a502438270b6b9238dda8e49584a5484598b4b6004ea70f22402b8ca2c6329ad6876100695cd2001fd50033b0013a251234d726e128013a2405895a68c, 0x63e1a6e906000047d8ec7a508194c160d0884c2a170c502ad13013d8303c9f550e8180001365300c06001f8db3d9bdb87b00335d2572fb6e020001204463266ba5a6ab2b97db6f6, 0x3c891c6511bb19086516d11660b00274487002ae5180b02800047d4e96e3b1e694a1032982c1a11098542c489e4e1e5a2536319cd6700291dc81224c3162203f829ec842e0300a00, 0x721240a791202d3c9a6a3789cb7062106ed140b10a70583422130a85c31421e050890605000791215073f03c001809df81e001f538252711dc849168c9420c00008fa9c1291dc943, 0x5ea7c4c2000009a29e2a031bc9a0c8552a9870b30aa19001b8da9e0600140b02202c009d3e8142479192009e49272fc3c22079fc14003ea75382523b900a1202800047d4ea704a47, 0x1203d6e4c12828003c2829d828e22019d0c82e894008b418e048003ea74040559ca252e44d378141282c1a0f1d8f422130a85b44f29e86a861c4e87a3221115882c329022130a0e8, 0x6e32cac24000099a931008000020c9bdba990a88000026e2602819001f53a0259c160d0768c763d1f9048a472492b902528949e53c9a6f028404993231006806150322319b5d2490, 0x82ca60d0768c763c0a238ad001273bdd525431ae58c751f99d700a001f567058341c141305000402409b7598570980004251304d301300008de564ca4426260000924992b8940020, 0x142fc4cdf37b84604c52898002f25a8c4c003ec160c25000153a023e91c147c73bdcf3284f345031d948ae3ca92a18d72c63a8fcceb8120000a753c4004000010153a7d3cca13cb3, 0x4e9f4044705090c47c739e58c03418d1008b208fdaf0712bdd3cb92a09934176b34050ae19a500c0d7805c002b321799e966083894c3198000ace7c978560002a00f2d72c3402e82, 0x8005c00054e9f405284f02a63300bb91a87c090b5083740cbe552e964b414003ea740a0a3ca788e7c7385c18675cba84017000153a7d23828f8e77b9e53cd7102e42e1d5485c0005, 0x7a0cc009d08a0c62b1508991a4b21bd062000a019e826000153a7d01351c80a9427a62179831c6e8197caa5d2c96890007d279023d328e8dd6842021c96c84340d1b07f08ba8ea78, 0x293c15284f50dc8d4122ce554412cac81086884d8eeb8498c729a6f080470a85c361d0f8844462ea130cc2024003ac40ea1987962a1040991a4b21bd04c0002bb96e08132349643, 0x4f2684c408f2d23a04391a20e376c0950820598d1d47f0b09800023e815344f054a13cc7758dc40d140c74c63994894471e84426150b864361d0f88445ce3175098661013000fa02, 0x758dc40d140c7570631cca44a238f422130a85c321b0e87c4222e718ba8d6b1770403c16000093a7d278293c408f2d23a04391a20e376c0950820598d1d47f0b05800024e9f49e0a, 0x3e8080a4f052784c160f1023cb48e8108468838ddb025422cd0c3414afc62e237b805e4b5105800302629062003e8080ac7758dda2931c8f8c2bf0f000047d028989e0a942782cc7, 0x7d810e468423606829101d95cb829b405626032550a641725d5a07030000c0d77818000567be8be26001f4049d02858149e0f1023cb48e810d1071bb604a8459a182e297d878009d, 0x87c4222176b3b8d6c6540a80c00028802061628342e895089c6aed579cc2e000285ceec2769102e0002b01d8430b8000a0e03bb41a003e8153a020f0589e0a4f2cd0237639002eb4, 0x3e88168064f2cd4c2511c1d00130c05c7e467507800b83f94cd62a6305c00d8759b02c00011f40a0a942789e240b0780d2912c1e10d18ec263d0a2042d8eeb318e4402386435710e, 0x15fcff3b890000501274fa0605279acfb803a42c200f3dd8e5a68a063a132a47918180b8fc8cea0f0013ab403278401e122e0181c461fc301e001f47eea230b026a81b090009d, 0x6f04c56004e808fa24030804c818e8a4471e401c43010752682646151fc5200010298eeb308193cd149950208c148000a9d3e8800c0a839684ac759bddceb438ba8222c3faa06c26, 0x122041ab8458881ea8499801a003e8080a2b4f0283c2975b60d0b4122044b0884c2a16d1388188cea63088c03862a4e180d0483d208817bf5da7379ac85c0d0009ceea1609405e00, 0x688e1022584426150b86119361315800fa02243a98c221b2043c0002a74fa06052783c296c3ac186873ad0e20d83895661d40061163654318580d00008141e14bad3cd8342d0e20c, 0x12c22130a85c30e2a806819d46049a1d102e58a84120e07000fa0546031ae0f458fc5ebe480381c0022131ea2f000a41a0a138c1fa2e00008fa0a14bad3cd8342d0e20d120795036, 0x30293c18462003ab31288e0eeb8ebde3ce7771c422164d2dc5e900a81dea25001f4040d0527848296c3acd0b4388795036688e056ea071801e9307000049e050a5d6d8342d04881, 0x132d2214070000a7d012741a060503a002503a0c3c3f8f2d23af7133ac0e003ea740a02070340c0a1b3463a631c4798ebf38bdc9a3d7724c122f480540ef503800fa054e80a000d, 0x3000fa050101c1a0a4f4004a8b3f83038d8598804cd18ec781c2a7519ce2ee0ba68660d0001405000501c4a8b063604c0d09a696e0e260551e0e000081a134d0641cdd661541c00, 0x8fc82428168830366675aa48e543d034007d6c2e48e0c001f4040603c763d1f90485021a15089ae0a000160024038013a024f0280c07068a5b0eb063dd708b0786134800b0843ab1, 0x4eb9d680e232e028113f84400060d0b1661400018145209800fa0a1b83400023e8193a0568c763d1f90484140d100388cb83f99422a86a94c14000335dd4650700004063ea763b1e, 0xa0000c0a3e80a2f448b44e2b140c00022170c064220003829d6c72d064007d4e844f2476bba8f4670c0013a157b85c009d051f40c022790170b48b9462c768a86a27140a8000a7d, 0xf0000c074e9f4140208d0c300e0a2e0f219388d950480bb9235198c45a2a1aa2d1a8f48a4d2a96660aae4465a62ac5cc1c0000a27140d000040a030468618071e432717214428a8, 0x18147d03a7404050e05023430c038f2190bb9235198c45a2a1aa2d1a8f48a4d2a974ca69982ab911969cc7e0f3697877282f44200011f414145c0d823430c038f2193895cd4c9, 0x8d46631168a86a8b46a3d22934aa5d329ac54102c4eed5f110420003028fa074e8080a1408d0c300e3c8642ee48d46631168a86a8b46a3d22934aa5870428272ac0d4736d3b0ee1c, 0x2fbb19273120000c0a3e81d3a02028468618071e432177246a33188b4543545a351e9149a552e994d76af88824000180e9d3e82804050e22823430c03828b83c864e236541202ee4, 0xa69982ab911968388a1089162255f0f0a0ac518d438003e8280c02038468618071e432660aae635198c45a2a1a119684e5f5609400023e8280a145c0d823430c038f2190b9c44877, 0xbb9235198c45a2a1aa2d1a8f48a4d2a974ca6afc28b8388d9504874b58cc150f2f07844648780006051f40e9d0101423430c038f2190bb9235198c45a2a1aa2d1a8f48a4d2a974c, 0x3a74fa0a0101423430c03828b83c864e236541202ee48d46631168a86a8b46a3d22934aa5d329a660a871ace95f82c3c820f8d5789f2805c0006051f40e9d0101423430c038f219, 0xd8756a1c00018361b00274f41a00275ee1700015dc150003426110a00020b9088001c20080000411a18601c0e001f41406071e43215331c5728c0a2e06ca82405c2009748380006, 0x2488c480002afc46003e900440002b9c3800748540815000703c0d1081d663454a1008040027408040001c1c22038013a203b084000e03828b220001f49e1e000442e130caa43432, 0x640a8009d0180c001312055ac16090444c805986c4c001031852004e8482400080582c0002bec48000207168240884c4a195489836b3098013a7c130000c661280008b40e088324e, 0x1f48e1300044341b0eacc24000a84dac240b1e42429358983c0d24a2d0823018205a0b152083e355da7ca00d0004c48156b0584c49118343c79149ace82a5d0ec86c815000ac69, 0x45821041f0e9dcbe23651cc1000083c046001e111941f00018ca1c0000a861a000343279149142c210e0b5661b0892416270d074880b000157c1d00041e21a000385016000156c15, 0x41a60e000381e0b000810608002a4321209b905ab3039243c791493810f26287116035882c78500c27c6a0300081561800035481d1382c000d5482c327914914261a72060921c, 0x5a00c00011109422030005002010003432a90907826e41692566150386c060810a8416a6192281cb00c0058a73350140c77008000aec028001a012f81802000836c0c00050180201, 0x5008540200018040200008080817340880cf200800200c030001a010a1d00c070b2cc043404a100400012180400102a00c000181402420280006010b8140003]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 946323 1691424 autsM_0 autsA_1 autsB_7 specs_7 [] 9 9 511 63 250 50 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1691424 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_1 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 125728) = true := by decide
private def ptags_8 : List Nat := [0x526710005e4710005a47101c02e08b, 0x5e2810005aa710005a871000566710, 0x56681000526810005e4810005a4810, 0x5e4910005a4910005aa810005a8810, 0x5aa910005a89100056691000526910, 0x5a4618005e2618005ab41000569310, 0x5a86180056661800526618005e4618, 0x5e4818005a4818005e2818005aa618, 0x5aa818005a88180056681800526818, 0x526918005e4918005a4918005e2918, 0x5aa918005a89180056891800566918, 0x5a4520005e2520005ab41800569318, 0x5a85200056652000526520005e4520, 0x526720005a4720005e2720005aa520, 0x5aa720005a87200056872000566720, 0x566920005e4920005a4920005e2920, 0x5ab42000569320005aa920005a8920, 0x526628005e4628005a4628005e2628, 0x5aa628005a86280056862800566628, 0x526828005e4828005a4828005e2828, 0x569328005a88280056882800566828, 0x5e4730005a4730005e2730005ab428, 0x5aa730005a87300056673000526730, 0x5ab43800569338005ab43000569330, 0x8906201005ab4480056934800569340, 0xb1062010a9062010a10620109106201, 0xb9462010a946201089462010b906201, 0xb4462010ac462010a44620109c46201, 0xa9882010a188201099882010bd06201, 0xa44a20109c4a2010b9882010b188201, 0xbd0a2010bcca2010b44a2010ac4a201, 0xac4c2010a44c20109c4c2010bd4a201, 0xbd4c2010bd0c2010bccc2010b44c201, 0xb4e22010aca22010a4a220109ca2201, 0xbd083010bcc83010ac883010a488301, 0xa1ca301099ca3010bd883010bd48301, 0xbcca3010b9ca3010b1ca3010a9ca301, 0xa44e3010bd8a3010bd4a3010bd0a301, 0xbd4e3010bd0e3010bcce3010b44e301, 0xaca23010a4a230109ca23010bd8e301, 0x9a0c4010920c4010bda63010b4e2301, 0x9c8c4010ba0c4010b20c4010a20c401, 0xbd8c4010bd4c4010bd0c4010bccc401, 0xbd104010ac904010a49040109c90401, 0x924e5010bda64010bd904010bd50401, 0xb24e5010aa4e5010a24e50109a4e501, 0xbd0e5010bcce5010ac8e5010ba4e501, 0xb45250109c525010bd8e5010bd4e501, 0xbcd25010ac925010a49250109c92501, 0x9ca25010bd925010bd525010bd12501, 0xbda65010b4e25010aca25010a4a2501, 0xb2506010aa506010a25060109250601, 0xbd106010bcd06010a4506010ba50601, 0xb4526010a45260109c526010bd50601, 0xbd926010bd526010bd126010bcd2601, 0xb4e26010aca26010a4a260109ca2601, 0xaa507010a250701092507010bda6601, 0xa49070109c907010ba507010b250701, 0xbcd27010bd907010bd507010bd10701, 0x9ca27010bd927010bd527010bd12701, 0x9c928010bda67010aca27010a4a2701, 0xaca28010a4a280109ca28010ac92801, 0xa4a290109ca29010bda68010b4e2801, 0x40bda69010b4e29010aca2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0xa400000094000000840000006c, 0xf4000000e4000000cc000000bc, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1d4000001c4000001ac000001a4, 0x55400000204000001f4000001dc, 0x594000005740000056c00000564, 0x89c00000894000007740000059c, 0xab4000009ac000009a400000994, 0xbb400000aec00000adc00000ac4, 0xcdc00000cd400000bcc00000bc4, 0xdd400000d0c00000cfc00000ce4, 0xdec00000de4]
private def c_8_0 : List Nat := [0x7e3f4c4de00174bce06e80192c83d2048cca00375bcdf2eb2400c864b28a8c8002150c870aa140130040200100904e2533b0f0209a6c04001a2a71ecec01299348222452b05d2729, 0x23b74fedf0b1e50e49659dc8c557d895bcd75fb600201003118a117d8002f293fc02030281b219247701f88c153d330f2872a3584ac76284dbe0064325c0466f359aec000b5800fb, 0x6500500163c1fd0cbf2a121c0466b895bcc00780400c663851ae009485e01018140d9401400590c78643248ecb3b918aa8712b118c125f801bcd807a1c01290bc02030281b2990c9, 0x12cec3c6527ae46c174285c010032cc26333994d02f3b3b0282e007b3ddf06132800030080c0a4d2781b2650c8650794f3b68b784e3f32a1c1e46600fc010080c0a521781b219247, 0x3e20c944a00054f8831faf50c48412fd0c0069b84185e6aafc007b5d8150c002a155983f000582a880a8007e17804060504834ce112f9a4b25d2d128007e018032241219148e4925, 0x150018c964ab145425000210b009db45bc100f001266c0185c001700c010a250f29e76d117b7a72109d0d8940100218fa84250fd788324b4dc28205979a84a001ed760441801087d, 0x3607814e2081290400250fd2ac531b6cfa4c7092528c4141280097638acfa0031989fe63003184a2a251f496da31989fe4a00385b84831b68fa00632592ec71612800c44a2598c29, 0x630a8f27d0a094003f63325fec723381a0622414d9c7d0040203020400526824285d065681b21929562894fa780a91900e04309400dd3f925f67743001e0f17917d0600040050a17, 0x210a013605c4a107102926824195a01018140d94097d0d964c81fa58f22a65a50603416c2d122a00054fe50242c0fc44062c454000400526824285d0656804060503653204a3f, 0x128002d0080c0a064d179154e1700020028580406046c0ba4d04831b15a070583c2614ca12841c40a04ac9f42a4a9e02c79401f492513f2c416445805800c865a50603516c2d147d, 0x652008f096ec2854cb2321e764f288f4d2ac080c1c50b864421b0f870a800da6e04ca200041e02a806eb28028580125c27e263584a6719a91520b1eb39b211150003aa2490b40c90, 0x4332c92e154894666744800107800931c2ac248d4ee8d0da891e2e022410c003e8cc86cb552306aac47071040054acd164455230347d00020f0158048644c80b0050b01813260b07, 0x20026942a394c2e04a419a060803ddea2000b45ca24480010780a804ce9c432cc6a3c3d3cd705f09ad90c003c0cc72775abcc22605b218000800a095686449e90400041e02a01, 0x41e02b0090c8990014111cac864489518742210d662500020f0c80089498a43aa884a00448c1488b5406d480004005128c481e1967a2489544a41d9c9e60412801208c1d8e1e6a4, 0x211d04a005b26cc689303b8ce3c338010c9c2fad936636d980b8e13a974a25100275de2b30000c05f7997c0089482190c00433b8c05f79a1800636d208b6063aa18009d778b10400, 0x288d0767a5c050a80044a3158b34710c3aab28800a855658a80017041e04a153c89400160400600c8909e245230ac905525128d8623d7313d46472899cbeee4e18d04da2db85b85d, 0x78e80091468e8740033a451a7d218e518e7109411e6700224a28c1a32c64505699c00080b9e42a2500951368948a34fa431c9cde6071e1e8ea4b2a0002e083c894025f5ba71128c, 0xb0050a695393ca803710e8a291469f48673460f9588e0e070003c1f0c1703e00224a28c1a11196ab192a5161b288002ec80b29c9e0842804d25401b884a67573a074511a0ecf4b8, 0x56920a07f67494c03d108000e573a94401000405e43221b004be9b0b3206225740840a393bab4a02100269ce21108002e25154001121913202c360e11cacc91d00010173c8544ac8, 0x4d895107a028d08c9a39b843454000582ec818a8e000890c886c0110a295e510701d4c9d0c08400683a860a200800202f21910d8025f4d85990310ac8e482551884a2f3028e4ee72, 0x51b347c1059bb4729a760a0420004004be9b449942ec8128586221519500e2b79abc0a39221dd5aae2808400080097d36858001c1c9d7283c56de768f456000b05d904704054025f, 0x128a8f2151d085388938a16003d083785600041942e25151e42a011d0853889331c536b7640590a1c23b3420821dacc709a760a4380004004be9b449942ec80b214f221348711a47, 0xe0001001498590b0017b22424f9139a463d9237a4ac96521c1e466005c0008009942c1712b2054790a8e842b74e22536660e0c546471598db4822db70283b3a858001c04004ca17, 0x98cc838362b1a54e0a0080010171d4c6650099cd26b36954de561c00058100142c0203024985cd20a0f071902104938f417002c9f4eb10985d4b11e08400eb593a5603b108020645, 0x1280038170f45438000e05c3d140e0002c013507800010b072261c000042d120e0002c013205c00018885800080b05c5a08000054017000053e16000053c08004001085008582e3a, 0x5388ca108c936351b8e4763c1d07bfd8edc131898cdb2607400c56d12c4c00128780216539d81465268411070133fd8edc0c28e3e305987556db20074004c0e9ad8c120e8002c85, 0x7b8806023b0c46c260005c6c36000053231000940402000940603000941e0f00058027015801fec7131898cdb26098001e0b8949a2f329d8142a0005c381e12c586d173b29e3003, 0x502800171e8c400179d89800080eb44544a10099c2dc1d03dc403011d86c311f05058400e8002c013790000d115319b63f249f0f6fb1f0002c811d00010d115128401d64898302b, 0xb0542a000a1007a2c0d8f8940000a847c000b2007a0012824120001874ac2f000722c1d000203a036f0404e763605c06000b8785e17000744c313b00c14107100c0025080400025, 0x250608c9725000102f6480cb0b423865063634b8814e01d02564fa681289e89112551894458c894000d8899e2200020062f6496106360c9011a152213960dd30b3c9e000b1fc9c00, 0x18bd92192c20c6c6925040560f7fa387c972b2598c292b000100317b24b0831b0647e354aa351256000a480150913c9c500d15000163f1400016009b89e000400c5ec90c9616847, 0xc96106363492820181583dfe8e1f11d124f46054683d48178360628394220d6711c0008178f806c90c961063634928202b07bfca85623a38808d0a8d49cba6e81d9ee50711c0008, 0x8060563e07bfca8475c15880150393c9cb7720a0b6b6719488e00041285ec90c0ac1e475c0f806192c20c6c69083fca889278540c3d48178365c282ddc81129338ac000400c5ec9, 0x250408ee01d03dfed0091007a896e86c9e52068459c03000208e4a178e81ed001b243258418d8d2107fb802a0e27939ba1a67948241200058026d29000100317b243258418d8d24a, 0x2006457309dbccd18824424a0000c8e930f0a88a000f1143c000400c4065668d84eb9238003c4d1b00039170e000062b27a6d3a06178005c2d1f0480008018bd92580ca0c6c69, 0x13c6c9a548f95d20c22f84d7ae51a83566ae21960004b2b2a872345995c00035e8fcac0012c78a80012c749a000400c9e1501019361942098402a712e420100000c10e61309dbc26, 0xc840b084130a9e69270829726513c6462ac220d554bd2c8e52048110a484c1680c01aae0500044c3568c044000400c9e151e87439183a0ac20f34ea4832461308054655cc663431, 0x7f824483679a6804277104000032d011d4901b0fd7a3600020060b06be5f4a6680d81e935c8644031712a804f35f01068bc128004a87080001003090bc7c2b278547a740e872304a, 0x75b9524200784c8c4c6730c16297a0340003040601ace5284c22ff7f0c412f34eae008191391920a9608c81200068240406740240003043749cc91f148302e700404ace6904c22d0, 0x5018361d250703318130a9c2205c978ca278cb88620254aa9e6921c1189890618c852c10480010036e93992100d8b5c05004834b8064da4032560b8a842060000c101b16824309d, 0x29040611f008015cad0584000342a824442916305a03029ab81e0000a60020001af9e612279597a901a81156520d834004f0a828ac902c8e1540a001687274050001003090ac7c2f, 0x22ec124f2b120be3c552bc642456b40164171828004f05010209022159565a020002c880680006085cb7862ac70994244f0abcd7c0a0697cb490008f4681c55460911a8d934a80f, 0x1e8180c0004324563a0c01000080182402e61309c32de668c43e21008001003048489e4710064302a70ae44ede710c55801010dc1a045d829205f1daf4203324aac020001849c2ac, 0x2b0d416d0072bc611f0580012080181814bc4989840b913b8804f3398e17c410a33984f5308c15a0b0005c54a7050000c150480002400300006014985c0c1e1529c02000913c2a04, 0x2703c001d0703801180e03800080080c0c0a4989840b913b8804be79b78624705918991f61a44285f72af01c575782c0008018040c0a4989840b913b8804be79b7862e156168ba91, 0x292f00a560100006080083c14b94989dbc3105aac4c20710097cf323b8552182312c723e6124450336084000092783c00030402926261019572276f02ca84d8dc681c0f0580012dd, 0x568301c000400c14935c89dbc261019404040746a364d2a11ca2e21bc7d7c3005800100304829729313b78620b55808e643222cc04000403c06060524c4c205c89dc402798403459, 0x13b7862ab28ab846d02133c18ad1a8cd980b00020060b0524c4c4701144880e080ed7834193301c000400c14931311c04512202c1cf35f0e068bc080001003030081a0a4989840af, 0x5c8644ec922929bccd158c43e2105000100900818060a49ae44c2723b786202068aca21870838e65d5582d223c02bcc0400078240c080182926261002c040d238ac30e1071ccbab9, 0x18680200050249c030000414500080002520100004010301402000100de60200004040603808000a0200800020080d38010002c10020c808000a6482c000a010781400010200693, 0x8020f]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 946323 125728 autsM_0 autsA_1 autsB_8 specs_8 [] 9 9 511 63 247 46 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 125728 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_1 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 521888) = true := by decide
private def ptags_9 : List Nat := [0x526710005e471000564710005e2710, 0x5e871000568710005e6710005a6710, 0x5a6810005e481000564810005e2810, 0x5e2910005e881000568810005e6810, 0x5e691000526910005e491000564910, 0x5a9310005aa910005e891000568910, 0x5e2618005a2618005ab410005e9310, 0x5a661800526618005e461800564618, 0x5aa618005e861800568618005e6618, 0x5a2918005e4818005e2818005a2818, 0x5a6918005e491800564918005e2918, 0x5e9318005a9318005e8918005e6918, 0x564520005e2520005a2520005ab418, 0x5e852000568520005e6520005e4520, 0x5a2920005aa720005e2720005a2720, 0x5e6920005e492000564920005e2920, 0x5e2628005a2628005e9320005e8920, 0x56862800526628005e462800564628, 0x5e482800564828005e2828005e8628, 0x5aa828005e882800568828005e6828, 0x5a2730005ab428005e9328005a9328, 0x5a873000568730005e4730005e2730, 0x5ab430005e9330005a9330005e8730, 0x5e9348005e9340005e9338005a9338, 0xb1062010a9062010910620108906201, 0xb9462010b146201089462010b906201, 0xac462010a44620109c4620109446201, 0xa188201091882010bd862010b486201, 0x944a2010bd882010b9882010b188201, 0xbd4a2010ac4a2010a44a20109c4a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd8c2010bd4c2010b48c2010ac4c201, 0x9c883010ace22010a4a220109ca2201, 0xbd883010bd483010b4883010a488301, 0xb1ca3010a9ca301091ca301089ca301, 0xbd4a3010a48a30109c8a3010b9ca301, 0xa44e30109c4e3010944e3010bd8a301, 0xacce3010b48e3010a48e3010ac4e301, 0xace23010a4a230109ca23010bd8e301, 0xba0c4010b20c4010aa0c4010920c401, 0xa49040109c904010bd8c4010bd4c401, 0xbd904010bd504010acd04010b490401, 0xba4e5010b24e5010a24e5010924e501, 0xbd525010ac525010a4525010bd8e501, 0xace25010a4a250109ca25010bd92501, 0xba506010a2506010925060108a50601, 0x9c926010ac526010bd906010a490601, 0xbd926010bd526010b4926010a492601, 0x92507010ace26010a4a260109ca2601, 0x9c90701094507010ba507010b250701, 0xbd907010bd507010b4907010a490701, 0xbd927010bd527010b4927010a492701, 0x9c928010ace27010a4a270109ca2701, 0xbd928010bd528010b4928010a492801, 0xa4a290109ca29010a4a280109ca2801, 0x240000000c000000040ace2901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xb4000000a40000009c00000094, 0xe4000000cc000000c4000000bc, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x22c000001d4000001cc000001b4, 0x28c000002740000025c00000244, 0x2e4000002d4000002bc000002a4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x774000005fc000005ec000005e4, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0x9b4000009ac000009a400000994, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xbb400000aec00000adc00000ac4, 0xcfc00000cec00000cdc00000cd4, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe2400000e0c00000df400000dec, 0xe6c00000e6400000e5c00000e3c, 0xefc00000ef400000eec00000e7c, 0xf1c00000f1400000f0c00000f04, 0xf4c00000f4400000f3c00000f34, 0xf8400000f7c00000f6400000f54, 0xfac00000fa400000f9c00000f8c, 0xfd400000fcc]
private def c_9_0 : List Nat := [0x99d32694d9ad426d529bd527156993fc266940a08333915d704ed96d17df0006db7276814104c2600abbfe755bae02c4f397f80170c62ad70001215ce6b600329a06739004ca7332, 0x7c8bcd6193da0c401a388c872ab16375b61116000cc61349e902820cce4e41e7d802727260879349b183e800c16116d82007cbedf2009d998c2f37a3d5ed477bbe1f4fc7ecc694fe, 0x4ecc26679bd1eaf67c2d5f8f91d0b1fafb7d00d386a0c9acf82311280fabb0584588fe002206439463f4013b30999f0fa16270d4310c9ac58009d984ccf87d3ede6f47abd96afc, 0x5abf1f2fb7d0b1fa677f9acf83011a714022251f576ac0898058006db70c0600006434837f800ce641919c013b33185e6f47abd9f0b57e3e474fa163f5fc3035865061a3399064fe, 0x75bb438b57736c0062094e466b508b74802d422d4007f3c1156a009d8b1bd47a44f27b3e9fd028342a184c26009d984ccfe160cd588d300ad349b180b000fe9d998c2f37a3d5ecf8, 0x300fd1a2b31049bee0708710a8f20909082d6e845067f3c03018009dcf0593d6f1206e535b9e55a4e1c9514c9f06030013b9e0b27ade1d0cd58601fa345747a437dc0e171391cee8, 0x19ab11a601f898382b31049b60c180b9088e20109ba11419fcf0415512030702e15c44ba65a60a05d5683000de6fb81c2803386c900028920f2700c10400db9dcf0593d6f0e866ac, 0x1d108e83f7498818001f8d5583f004ee8e2ca44f27ade85c361d0f8cc6e391d8f47e23128a37dc1159010484007090022bb5791482003e9dc8a40004ee782c9eb7874df7051e90e1, 0x16379bee09dd1e913c9ea0504190c1c8ca731307072e13d1d0801e23188da7912b30acca1a2bd681528ab87e002292c689e1a002774716522793d6f37dc00c85c361d0f71b95cee8, 0x280007e139dd1c59489e4f5bcdf70109c349a6536a152a9d5ab00c2a9c9400305d6ab24e000b1bcdf7004c7e4270920881c4692000131f908193ba38b290725004894ac24000260c, 0x31420a0c44537a7b482b98272772a9191a5700311704a469b42283030359077002c17e45368004c1c5c18000de3104a721c5a8994057003ca130a8c486613b804060f028340e0b04, 0x704fe8141a104c183fa2109c2482a9c80641a2830003f0983058de6fb8084e19dcf27a482a9c9400b01d1e9149a65349c4120800829d20800c508284f1888a6f37dc041a795c8200, 0x880fc014ea88b000e1a6d4026000854c2000060402000aabca130a0984053390800261187904cc00909802610a25024d0090048630b86315426009d83018009e51c58de9ed21bf3e, 0x8549bee0098b0025500801bd48a4d2c74df705302152099c940011310816c424048ea4e3b144a491588a00200060a050000403d924e000181ac82400102820c908000c89904000c, 0x7004c590a0e234a07421118ca6f1a95c008d8542e1b0e1fc4883158b11a2e9d265707a650912c321641b34140765940004c851d8a4495a1c096375392c000c1e8f400dea4526974c, 0x6f42a170d870fe244137c547a60ae2b098383b06034193a9346ca31b001006e0d86800180d20c3000278e1483800379028221060e4801e95036604c9bc00016f522934ba6042a4df, 0x85c3038502b800194616001bcdf705229210a5d32a4138542e1a2c870fe24410095cdf158b45c6c725002c4c9d46934ec5227ad148451ba84020005b10241907a0d921103b3c9a00, 0x4e920ea8308afcda1d2294916760383d92380000458826f42e190d870fe24418ac5a2e762b8dc7b5c560e09837001c9400b620dc6e004e9c824ac2913d68a4228dd423700378022c, 0x138a438b83b800022c381089a575015c004226934007232870e00085c321b0e1fc48823a2a9c940421c0e000de008b2170c86c387f1220a086e3a2a9c94038378001715624582517, 0x27120f87b2d94400b259944a491588a07c00088a87c6315000ca681aac966521c001bc011642e186f0c0e0ae3dae2b09a770d1b8a01b3a1f88c1a00098eed96d17cee00061dcee00, 0x70003a4548074003523280da0014ae03cc131800182914800022c0d46634de85c31bee071b95cee874ba9d8261c10816c4090a87c515fbb88a6d5a148ec4d27144004205b048c8d, 0x1c0201000008b084510d46634de85c31bee071b95cee874ba9d808548f824080010a170c77100da8d1d2803ac32d9f0100e0b0499a08001b4100e1a2c022156683800c4648a81cd7, 0x46b18942a00379bee070874521c5c07400de6fb81c2011603a58d169068bc5d97265992f12874000c96868015c1ea80aa4446838000116379bee085c30351971b9634e7743a4a263, 0x234ca381b2748c3400365b45f15000e9150e80013392102c068d25365b45f04001bcdf70004580870b89c81d3bce4840b6256c68e6150e9fa280db00aa0100345a4c72f0a86800, 0x418082ccf08855aa15000482cd50b000128d07b7a170c86c387f1220874982a292d0ea53069146c120a3506c0046b78928c1ca206a361b000501b60124004624ae48a000793cec0f, 0x5a35e216592cca409003b9def00b00002de3b824110b8605474702100c120004b78110b864361c3f891043a8d260a868420a854008d04b78110b864361c3f891043a4c078d8ec19, 0x3a430a4361d00d406538079824500379bee0708701d211a1a0843601910008d560a46c00220cd4034000a438b80e00002de6fb80131870c65c6e585c6a182673ba1d2ea1c3b08403, 0x7493c70ee211b4063627801bc0104912150b86115bee0788589e518c94a34e77405800e372948001c2894400deae0f540702a908248d5b118a20074ba9d84f0002402de8542d64b3, 0xc01cced304974e20a192ac2c00060f01400791a8f62004801bc0104912150b22c302c4f0e5707aa038154848d25865060a0132c02006f00412448542e18456fb82326329469cee8, 0x608c400f230999e6f47abd9eefa0b064d6203e0c03e8861828642255a550e3b0f801e46630bcde8f57b3dcd47b0b0803e673e0602c00178c53820003c9066630bcde8f57b3dd286b, 0x1f0fa2203800021679198c2f37a3d5ecf74a1ac08180cb4ccf39038c4d87f40090080000859e46630bcde8f57b3ddf419359f040670fa4d3805030891899618c8625a51014001e, 0x3001e466308e4143255814000179198c216028f466ac020800e6718062728201819a20400005e46630bcde8f57b3dc40670c1f00a3d19ab02c934e0180e229cb0c625a602fc2e07, 0x3099840670c2080c0706b19584a138a80e0000bc8c2661019c3082ad8343c14068005c235e85000a03903416146a03400010301d4072059200607001546207003c8cc611e8cc74ac, 0x241acd4300b001e466308227242058a8948d27120d66a17850000179198c234ae0387a2b500781a6a0a1ac30193c9cc640d000b442bc06800020679198c2207e8c00e6a0380002f2, 0x9d32922c9c8388408059298836090e8aafd24814000179184cc9a4d81860207e810000179184cc04028180e6b0c19ce6710c8241a54218502c0100005e466138a8947956908064e, 0x32060f8232ca580c0014095b00800281703d03800082902c29bd0b86c387e1c3044854410e9306c3a38108160600011bcdf70385c4e4730144c1c0280008de6fb81c2e2723982152, 0x608400001020d8128a03015bc620681ca0c123038004c152944a0d000051406023792e091ca2074351b0240001023792e861c824000102c2808de1481a331a1301d8cc12b0212e39, 0x59209c753d9d8f8470400008552483c0004048a00c0585038700f213419c12070000836048180b0a1c108200b2683c543764894f89f2c03c000102c280c38210106c8a6f01cda50, 0x290dcae080001614060237874652102450df703398a1212b98a4552483800090301614046f37dc00e1d1948408093101607541544a527302000058501808de1d194840907c663408, 0x1b42e1b0e1f86e24a25f1048c1d048000836040180b0a6f42e1b0e6fb80720a4cb15a0251eb98ca52210fc3615094497c07209183a070001408de6fb801228040e58a0e12b41cc3d, 0x630106c06028f8982a040540f0a140344a386b27c8402201f5845c0100022026780800070301614046f0f4ca88210a024098cc684ad65402c120003011bc3d3281614420901d1028, 0x4800040102018c2924d26cd23001ce41000010125807000080a89918180002024880a00014840800023780b0a03020043a329080602000040c05020d80e091f0090c881a8080009, 0x25014000503818040404379bf240d02dc009970f452e1934bccb27214a007299582806000281c0c0202379bf240d380132e70c9a5e6093ce650429480c152b05800192a050001925, 0x20080d1a01000040e30008000a014d8040002020186602000140861020000e020287c0400028053407003780a050001806076f8686ce0973865e34]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 480904 521888 autsM_0 autsA_0 autsB_9 specs_9 [] 9 9 511 63 211 48 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 521888 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_0 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[5,1,2,3,4,0,6],[5,1,2,4,3,0,6],[5,2,1,3,4,0,6],[5,2,1,4,3,0,6]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 1279920) = true := by decide
private def ptags_10 : List Nat := [0x5e47100056471000524710005e2710, 0x5ec710005e67100056671000526710, 0x5e48100056481000524810005e2810, 0x5ec810005e68100056681000526810, 0x5e49100056491000524910005e2910, 0x5ec910005e69100056691000526910, 0x5e2618005a26180056931000569210, 0x526618005e46180056461800524618, 0x5a2818005ec618005e661800566618, 0x5e48180056481800524818005e2818, 0x5ec81800568818005e681800526818, 0x526918005e4918005e2918005a2918, 0x5ed118005ec918005e691800566918, 0x5e2520005a25200056931800569218, 0x526520005e45200056452000524520, 0x5e2720005a2720005e652000566520, 0x5e6720005e47200056472000524720, 0x5e492000564920005e2920005a2920, 0x5e2628005a2628005ed120005e6920, 0x526628005e46280056462800524628, 0x5e2828005a2828005e662800566628, 0x5ec828005e6828005e482800524828, 0x5a27300056932800569228005ed128, 0x5e47300056473000524730005e2730, 0x5ec730005e67300056673000526730, 0x5ed1380056933000569230005ed130, 0x569240005ed1400056933800569238, 0x89062010056934800569248005ed148, 0xb1062010a9062010990620109106201, 0x994620109146201089462010b906201, 0x9c46201094462010b9462010b146201, 0xb5062010b4862010ac462010a446201, 0xb1882010a9882010998820109188201, 0x944a2010bd482010bd082010b988201, 0xb48a2010ac4a2010a44a20109c4a201, 0xb54a2010bd0a2010b50a2010b4ca201, 0xa44c20109c4c2010944c2010bd4a201, 0xbd0c2010b50c2010b48c2010ac4c201, 0xb48830109ca22010bd4c2010b54c201, 0x91ca3010bd483010bd083010b4c8301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd4a3010bd0a3010b48a3010b9ca301, 0xac4e3010a44e30109c4e3010944e301, 0xb54e3010bd0e3010b50e3010b4ce301, 0x920c4010b4e430109ca23010bd4e301, 0xb4cc4010ba0c4010b20c40109a0c401, 0xb4d04010b4904010b54c4010b50c401, 0x9a4e5010924e5010b4e44010bd10401, 0xb48e5010ba4e5010b24e5010aa4e501, 0x9c525010b54e5010b50e5010b4ce501, 0xb4d25010b4925010ac525010a452501, 0x9ca25010bd525010bd125010b512501, 0x9a506010925060108a506010b4e4501, 0xba506010b2506010aa506010a250601, 0x94526010bd5060109c5060109450601, 0xb4926010ac526010a45260109c52601, 0xbd526010b5526010bd126010b4d2601, 0x9a50701092507010b4e460109ca2601, 0x9c507010ba507010b2507010a250701, 0xb5107010b4d07010b49070109c90701, 0xb4e470109ca27010bd507010bd10701, 0xb5128010b4d280109c5280109452801, 0xb4e490109ca29010b4e480109ca2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x334000001d4000001cc000001c4, 0x5740000056c0000056400000554, 0x5bc000005a40000059c00000594, 0x5fc000005ec000005e4000005d4, 0x7ac000007940000078400000774, 0x80c000007f4000007e4000007cc, 0x89c00000894000008340000082c, 0x9b4000009ac000009a400000994, 0xa1c000009fc000009e4000009cc, 0xaa400000a5400000a4400000a2c, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xf0c00000ef400000e6400000e5c, 0xf6400000f4c00000f3400000f1c, 0xfb400000fa400000f9c00000f84, 0xfec00000fdc00000fd400000fc4]
private def c_10_0 : List Nat := [0x8e9da91479bcda9f51a954ea9554dd5a38de4a04a380038474ed379b5228f2a95cb25b2e97cc2629b9924d12662837d92fd8e000dc6f7dbf4010c3b1d800fd8e1c0e000592cc6965, 0x1c21eca004361cc900470cec8001c23a769bcda3d2090c88cede64999be950b3759050338023afd6fb28cc940ab75905133800cc677299800708e9da6f368f48243228e4700070, 0x2a999bc940a95400df4a858aa00358b058003da6c587a52aa00e0f95488d0357a3e54e7d4f1542a3974b55025e160016e85084b0006803bbe56000781dd12a001c08122001c2211c, 0xc9f9341e97000321a4d864007d4c0765c007059096cb65800e0e9693648d2d6187c806054ba400705bb608d2d001c0ed0d8743e21118910228eb2346234f5538bdd2003dc6d4e00, 0x381da1b0e87c40e44088b2dd2720034a2ce90044e2acb001c2ae7686c3a1f10253ad4a2f7d92464be39274aa1719c4625148b3a6b159ad56eb95daf57ec161b158d961f971c8012e, 0x178cdc02c001c0ed0d8743e2072234b5864088cc1ca9231cc55422390014a7a31811e6f4344c400703b4361d0f88444c12f79a4cc730004bd28193f2543d2f001983a953e86a5e00, 0x8f47c00c3528b9d00061a942e2f553ed5400384b48c6d42bf01e2f742940eaa0026cecc96547223225ba141f2a9585e589625a30f22c2d3391c1516000f711161c96e5d32b0d4a1f, 0x253e9762a241f1f65598000e04a35ad8ed0d8743e204065ba62e468ca9c50fa5d8a8867c73bba5e64494c0c80098199c89509cc000e24a04a600038096694999d2a96e8a61023f4d, 0x5f3680070204c16f321558c00b7429ac18f999000e068202dd0a0c023ba60003844624408a30c8d167cbd85032593d800708f928d6646191a6028590a864f77d8cc909c32000e046, 0x52aa90a64390b000708fc34ed0e87c40c911893d881141530d6446140be2cf5320023e646d0a8f8b2978a1b264001c23e7686c3a1f107b129f2d26d0a08cb23db0c456354bb08644, 0x8a204585d32ac986a54b55e2c2fac34dc0da14062b472adbd6bb5eb0586c4270d1f50c2620bc430003f21c4e427909c0070ae3d40070acb68005d32b0d4a6d0f8bdc0b2001ed362c, 0x670789a994612c30003d9d992ca8e44430264dcb955225b83e566b7c8a2587d1a87550971392d1827001689c26972aa44b79505d9ce43789c005d0fa944c003da6cecc9654722312, 0x441de8a28138b0834aa450e034181c145800383f9fe41000b06aaf3e8145800589f80c2c001c28827001c07026001ed367664b2a39110c09a5caa912dc1f2a9585e58270c854fce2, 0x7dbf0da6f0053991576e07192186557e395e88c4a2916ac575b4f5ad56c58003b325951c88a6c3059131316e8507951f2561623258427786000702e0fd6c420001e8d49a383df20c, 0x1eaca2f051bd0a0b431269c9d320d0e42c001c0940b000bc3e2c368281400179bc648617216187c0fb4dc06549028fa941a998fc1605b5814000c8282a956a9981400381190c00, 0x7c198d8db21801fa126fa60cc49001c0652d231b455327b910016389c5486e9968a888fa428308600153e978282246dd9168bc648800b1c008253694b455327cbb088285f2a48643, 0x5a18914e64270e2348db25951c19c4625148b4623433001c1d2cb250e080c3528c9bafb11120284324a71bc3366334a0330016486c319111a4fb298505e85242ed38337b8a892de, 0x174a4920e003752655248010a750e110006f861d9927b53b2a380e32c4624e18a1b62d188d038010c49910fa941b198fc13073581c000c8342495333548800110c9a843000c8de2f, 0x18d9461d00474cc950d22866e526979a0885fbd0b6133530426008e869145030b4180f42d058d2c11980219290e0bc000e619e90ad891192802c001e85832378bc66851110c1c44, 0x271cd603d2fad57e0d093541a008e8651651681689d0b0e9cc750884c283a0010a8566051aa883a008e9992a1a4504d5c1d7294040d050accb4061aa8c26008e9343ad044281665b, 0x50078001e0ca55224e0f0011e942687801112e87400411a072530049cdc1b363404c00708e9da6f367f3fe9102a3c120d0709a50328b4a875ca4e68220b60d0f28166021b2881a00, 0x1a838320e000b03c0e619eaca1f19b94c6a117a3d285007000581e0730cf5650f8cdca63508bd2a91288d4002f0e074ecc98e32866000730cf42209c30ecc9654703a9372cbcc01e, 0x9a0b01a2f001c0ce451fba81a2406800d62516294a91d44b40acfa5d83c7675160003c6b160004aa52bbe9780c1f1d43c0044248341a00078348a4a134340045a549c1e001e8582f, 0x10f0ec2f173ac3e007293c66950fa80bf6533400b241531f8463655a88b6c71aae1723c1e000e03f1a801a0d12c8cc000e290894278b298c141f758bca8286c82800769bcda661a, 0x45a689c2900229304d148001c1f010703e000c1d992ca8e444b226262dd0a54063e41e573e234552c214c1dcc514abcfa02010006c2958bc0d429000641c0a72a4c924f0f9dd4060, 0x22908000e0f9d416263b3226e869b489d6291e4cc5f344d8b03e008f1da6f361548590651c2d8d6f92b499103c001c24725920e00070900a800701c15da0561dad0524f148005219, 0x1ab5d84581d8025a769bcd8365c52161d442169d05a003b0b4852d9bcda3c2a908e0b8a4200ed112616800acfa078ec76005b2ecca3b428ec0070961008c432000186eb2c10c0070, 0xb054005a27229321914000acad3f85450ce2d33d50310a8002a304005400070203c18ed200024407428ec012d3b4de6d1e15485d02f1c0b476b6424b0d61014be4ac88930b40042, 0x17a4d1252058002c0e42a604c760aa29123e282083e00070643e854d098ecc80aa2e5a89149447cb50b001913716cb66d22340ed0a0f9510256170d222586b7c9582a1b4b0a19e8b, 0x261d5290005198829372a54272f3e93ecaa019a986c5e0188d58a32db186ab85d0f406003da6d252f098003e766402cea4417029261317bac16003b4de6cc80f8381686913ac523c, 0x714d4879040380041124020349a2c0e942782d0e820e001c2980b0000c02c35287030143785c647c05000071d94cd69c0108931860100038070c8eca44c44018001c160f82cb226, 0x4a9f8421d0024cf87d4a0803a0001b0d4a143785c647c0b000060105400821302039e6f43404400030081cc69307000024c32828ba1da0d36380b65326854ba4839aeb6210280003, 0x64035129b4994a62e81a0881c68568340003051d803339a4de6c1a0f8342204071a1e80d000b1d6110000c020a8010426110b0743eeb2a0301ef90500006140b9bc3e003e24c3a19, 0x3a85c28fc0d000060e051d81a1c00cde6c5d52b20220f1e0440070228fdd4c23596268e8999742200051d81a1c00cde6c5d52b223c2a908e0ca894d94a4ce6278380001051da6f36, 0x8015e9e028e514050001d4a4c32c75104f40b992c067583cac107d01800068e81c2e6d7e35c4010790ad7af11c81514060027d62473138c40008e818c48b418e80c00380b88c6d, 0x96addb14f0b87ea06f9112154710580002262a2dc140020c020303a4c16954ba682c0c00009d82a050000c020a3b3226f3606994385d5283822eb3685c348670a20a44f602040c05, 0x407db00f05030a8f90280006072005814000986010000181483000302816253583d4b2b03d05df42040341c792106dae0700038968407000e0370700108740d8340003008140c0a, 0xa01aa151ab01eab530401c0070aa0200070a901c000101815367664874f8ca014702d11340124530b1adc200c07235cec40a01d1c7d2d8d95002000642490671680e00018040a07, 0x372299e5b05800e12d358288a3f75028012d3587a600a00004060220815360680094d6a5980126d419fce28408054ea7b3b9e02000709f02800709c8200001018080a9b96b61914f, 0x60100cc89ba266c57053e404000381004062a0180003008080a9b0602191378f225d136020a814e790d1c29481c49a4f285a02dc4ce26810000302a6c180204321d004738511212, 0x3010065a010000a9c020001006020480c0002a3010000501008000101a6c0407]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 480904 1279920 autsM_0 autsA_0 autsB_10 specs_10 [] 9 9 511 63 218 42 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1279920 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_0 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,4,2,3,1,5,6],[0,4,3,2,1,5,6]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 456864) = true := by decide
private def ptags_11 : List Nat := [0x1405948b1401d28b0c01d28b0c00f28b, 0x5e67100052671000564710005e2710, 0x5e681000564810005e2810005e8710, 0x5e691000564910005e2910005e8810, 0x5e9310005a9310005ab210005e8910, 0x526618005a461800564618005e2618, 0x5aa618005e8618005a8618005a6618, 0x5aa818005a6818005a4818005e2818, 0x5a691800526918005a4918005e2918, 0x5aa918005e8918005a8918005e6918, 0x5e2520005e9318005a9318005ab218, 0x5a652000526520005a452000564520, 0x5a4720005e2720005aa520005a8520, 0x5a4920005e2920005a8720005a6720, 0x5a8920005e6920005a692000526920, 0x5e2628005a9320005ab220005aa920, 0x5a8628005a6628005a462800564628, 0x5a4828005e2828005aa628005e8628, 0x5ab228005aa828005a8828005a6828, 0x564730005e2730005e9328005a9328, 0x5a8730005e6730005a6730005a4730, 0x5a9330005ab230005aa730005e8730, 0x5ab240005e9338005a9338005ab238, 0x5e9348005a9348005e9340005a9340, 0xb1062010a1062010990620108906201, 0xa14620109946201091462010b906201, 0xa44620109c462010b9462010b146201, 0x91882010bd862010bc862010b446201, 0xb9882010b1882010a18820109988201, 0xb44a2010a44a20109c4a2010944a201, 0xbd8a2010bd4a2010acca2010bc8a201, 0xbc8c20109c8c2010b44c20109c4c201, 0x9ca22010bd8c2010bd4c2010accc201, 0xa4883010ad222010ace22010a4a2201, 0xa1ca301099ca3010bd483010bc88301, 0xbd4a3010ad0a3010bc8a3010b9ca301, 0xacce3010bc8e3010a48e30109c8e301, 0x9ca23010bd8e3010bd4e3010ad0e301, 0xba0c4010ad223010ace23010a4a2301, 0xaccc4010bc8c4010a48c40109c8c401, 0xacd04010a4904010bd8c4010bd4c401, 0x9a4e5010924e5010bd904010ad10401, 0xba4e5010b24e5010aa4e5010a24e501, 0xad0e5010acce5010a48e50109c8e501, 0xbc925010a49250109c925010bd4e501, 0xbd925010bd525010ad125010acd2501, 0xad225010ace25010a4a250109ca2501, 0xaa506010a25060109a5060109250601, 0xa49060109c906010ba506010b250601, 0xa49260109c926010ad106010acd0601, 0xbd526010ad126010acd26010bc92601, 0xace26010a4a260109ca26010bd92601, 0x9a507010925070108a507010ad22601, 0xba507010b2507010aa507010a250701, 0x9c927010ad107010acd070109c90701, 0xad127010acd27010bc927010a492701, 0xad227010ace27010a4a270109ca2701, 0xa4a28010ad128010acd28010a492801, 0xace29010a4a290109ca29010ad22801, 0x240000000c000000040ad22901, 0x64000000540000003c00000034, 0x8c00000084000000740000006c, 0xd4000000b40000009c00000094, 0x33400000114000000f4000000ec, 0x5740000056c0000056400000554, 0x5bc000005a40000059c00000594, 0x68400000674000005e4000005d4, 0x774000006c4000006bc0000069c, 0xcdc00000cd400000bb400000994, 0xdd400000d0c00000cfc00000ce4]
private def c_11_0 : List Nat := [0x4d8a4260005014da0e00014140e050000a1242214260e0021d0c130500223128c03a000a02b600a00884060065350b200008c03a25107f8543ac288001fe0e108380100070dcca0e, 0x81c120b0683c22130a262f1764e8080014d0680000a7e6834000d12c339a057680019ed12bb44000e78400006177bc000ef783bc000577184c200073601c00098a9349814b600099, 0x389c806410020704411ec8c7b00029070400028f903000280b0f30b4058788142e070c824360b0e83c22130a262f1764e81001a00587c3c00d080854d506000280a6168100f102, 0x76181d80010c120a0068c1428d1000150d05000150ed100418e902351eda2ac10c101eed76180f600753acc104001840a123e1aa06333a13cfcd122154368c68801045b71b840d03, 0x4a110c123f13dc4e4034200005369ac54994d8a5360030814ecf13f1f5de6d358660e00029e0ec4d5d2f09876001eda3017641a0706003409f06001eda28d56414420f763b000ed, 0x23ba1d20b7100024144dc1cec7d200551a7d001840a120a1d8127e4113de27d779b4d6193e8000b0842a1dc412279f8fc0002a1d0b092db91c406710000a8742b8dc206848000a14, 0x109acd600028491aac158451eb607c10426d4c8a51e0044be5da0009050ec7d7126dc8ac08885d6ed07b9000613e848287683a6ddef27982504337a2703ae400185c42c4e388000d, 0x212089ece67960d600262dc246b6123c1a4239b345c311ea95460b35800981235b0958b747834120f213556073668187a3c69a94166b002dd920f478000a1408ad9520f04c111a8f, 0x988e21900801428a0e2b0009347a445463490d956381237146002d821242a310d55638133751e0002a150e12361b454984d0a4fc0002a150e123c1dc9ab95d930ee0056024d67e, 0x5af4020060aac40355236cbc20000150e851f22802df078a1b8ab1a004003e450a4ca10008a8c4911d0d15601000150a87091dcc668009cc7c3f4518848c11007db401002b05aaf, 0x49e11a47743a4160100015443e450a5386542a1cee7e7728c0c3400aad1a3823c10400100014ee7e773bde2f279bd227178ac58400002a1d0aa21f229429c0096c4038142a9ac41, 0x72234128219a701ad508c1d36ef793cde8f57bbb41eb4359a402b8560a05a9028000caa21f285142900b3470286490554506f28d1e0948a48540100015386500844280d42219aa12, 0x6abb42250662dc826b4721844383203400cd5c1190c003084828763eb89c88d04a08669c06b5422505bc1d36ef793cde8f57bbb4d62d34805586b002d1924120800c2120a1d8fae2, 0x38ed023b0020274069f8d67610450ec0002c4cec003b9f9dcef789008e9c3580040f46914000d07990400d079044006109050ed074dbbde4f33eb89c88d04a0866f44e3d41af7, 0x4d8000a8742ad1980f47802000e3db441a7708904a1063b3b0669c0ec0deaf776830fa2e268c55a722d911aac125208000a349f4000a32030001004031a808000ce0633001846633, 0x90a5143e399182e8f519a09a444da896460478000a17149310e851506936bd53a883c0630099ae94639494600642cc88a2000148c874283c44c06592cc0d76510d369b00148328b, 0x3bbc022417640de8334e075eaf776aa1a8df2f01936a3452407c2d612382e225595994c02c02d889b00028e6c2000a51c910086438ca518011e4d481a0522a48a6c0005262390a87, 0x361d89b2d9eda20d3bbc0224181bd0669c0ebd5eeed51a3802ac16a41541c0332924582932d56264d801b07b688a4448a558f98417292f9945e2b36d2a0b0d31146006c1eda20d, 0x560b520aa0e01996580d1c4c6920195122ab1200c00610180c008f482d8528e17308384465a8c00d83db441a777804482ec81bd0669c0ebd5eeed4da3d20b514a385cc221871949b, 0x4dad4187d180b89a715710cb6c16a125040080038f6d107aa80c7676418669c5b8201a7708904a01d482d9049b018a504006c1eda20d760cceef00890606f44e075eaf776a8d1c01, 0x3db441e0d3b8448250831d9d8334e07606f57bbb5360c3e8f88c4c6092dace60317892a5540c4b6ae51802000e3db441e0d3b8448250831d9d8334e07606f57bbb56eaa040190460, 0x302daca80005db07b68b31806005b2d7a581130d565e2a354960080038f6d1069dc224128418ecec19a703b037abddda0c3e8f88c4c6092dace70317894a4570c0b6ad23002000e, 0x56800be3a64288b02e4e95800d83db441a777804482ec81bd0669c0ebd5eeed14a287cc20ba405afa7dbf1fa4b5408970ab301595ae06b2fcb60b2f3f9b24b00150ace0568014ebd, 0x2f02d8a23002f4c8692b2b590cf303255c2e24279ae311b0e5189d11948868b1180168405cae89aae001597a58223395aa25d18168c9202b400442c0b8909d6b8c06a5445aa51823, 0x5e97190592b190d2342427566351f9295ea5190d400591c9cc689d1aa2db41f2b000a81a6aa54ba1c628e400c875af582d71195034d56e9652a290e265dc211ba24ca3408298fe81, 0x1197190ce022ac90a7512cce64a18b554a3e191c13a3b4f9548ab1468182a1b129e9fe6c4581c08005e97190ce1aa9dba482d150d28b709cc3c1f150946cda6298d260404a0c0800, 0x12a6008002a1cc6c5a048d13a891d8240091498a8aa6341824120034938f810388bc761f1509510634686c12dd0d801d69810a2436dd489683e002c8d072730d800904d5981c00bd, 0x4780c121b00360f6d1069dde01120bb206f419a703af57bbb4528a480f85ac20b92c1eb40418166c82c068e207318bc48670480014040380190eb5e88cb80403aacd21e0daa41221, 0x2807520031480c0100071eda20f069dc224128418ecec19a703b037abddda820da847c2d06239368f0486c0100071eda20f069dc224128418ecec19a703b037abddda860428cc046, 0x7cbd1ecf80f0004e217586c0063340c41e0080038f6d1069dc224128418ecec19a703b037abddda0f0d8e1840c5626c445f4700c5a03004001c7b689d9d90619a716e08069dc2241, 0x8180ceeb158606e8a3885874040200142a02794dc6230013464b05516c7ad46092444001810d8ebe2b94492ca5035c7a1f000150a87031dcfcee77bc5e4f34b23452404ba706847, 0x182150e063f3ba0837329dddef11122846160231c9e5371810000507a9cfcee43a1408b33009dd4b21b8c1388a0b27d7a3405a90925e6ba947804000141e7e772150e12268c56472, 0x68834ee11209420c76760cd381d81bd5eeed061f45c0f472d00810000150a8753818fc1b774106e650f010c0105993462673911030711d30494d57296c16af528c8080002a9d641f, 0x78045aac02002000e019eda20d3b8448250831d9d8334e07606f57bbb51ca81485d14c21f03c01000700cf6d1069dc224128418ecec19a703a0c3e9301e8e5a010080080038067b, 0x550194e0f061f45c04004001c7b6880c08aa0334c16c053834ee11209420c76760cd381d4840deaf77687184011703c0100071eda20d3b8448250831d9d8334e07606f57bbb4088f, 0x431c3258311c99002131a0040030808040080038f6d1069dc224128418ecec19a703b037abddda8f04a38022d5602401000700cf6d1069dc224128418ecec19a703b037abddda04, 0x8904a1063b3b0669c0ec0deaf776a394e2903241148f048f956c20bb1c32524a01001000704008033db441a7708904a1063b3b0669c0ec0deaf7768a1208a048f85ab2612396817, 0x831eda20d5eb241704828800c9c35bb11c080487180280618190072c01800c72c0658c672f10da8ab2903000206c3244206561ad122d4802400611b81801000700820033db441a77, 0x831d9d8334e07606f57bbb55806168a5200200019b07b68834eef00890606f4830cd381d35a3884575c2aca2d30581cc0dc2d94924be0d1798c0600374b65448afc325e6281c00d8, 0x41a0084793a8b008000080c060002a14060000808040002a10040080038f70668834ee1120940ecec818cdea9c7b875da10020098401170040100070100410019eda20d3b8448250, 0x201e0ea4c5e2ec9c0500010102a4c0180c00680280a130301c2a6a201e0ea4c5e2ec9c080002906800b81c00d002828c26e33054e88340108f07c1601800d005014c269369bc2a74, 0x2018042801000040801000100a040001414d0040a80c2903a682a6a]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 946323 456864 autsM_0 autsA_1 autsB_11 specs_11 [] 9 9 511 63 182 44 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 456864 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_1 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 913312) = true := by decide
private def ptags_12 : List Nat := [0x5e4710005a471000564710005e2710, 0x5a2810005e8710005a871000566710, 0x5a881000566810005e4810005a4810, 0x5a491000564910005aa810005e8810, 0x5a89100056691000526910005e4910, 0x569310005eb210005ab210005e8910, 0x566618005e2618005a2618005ab410, 0x5a2818005ea618005e8618005a8618, 0x5e4818005a481800564818005e2818, 0x5ea818005e8818005a881800526818, 0x5a891800564918005e2918005a2918, 0x569318005eb218005ab218005e8918, 0x5e2520005a2520005eb418005ab418, 0x56652000526520005e452000564520, 0x5a2720005aa520005e8520005a8520, 0x5a2920005ea720005aa720005e2720, 0x566920005a492000564920005e2920, 0x5ea920005aa920005e8920005a8920, 0x5ab42000569320005eb220005ab220, 0x564628005e2628005a2628005eb420, 0x5a86280056862800526628005e4628, 0x5a4828005e2828005a2828005e8628, 0x5aa828005e882800526828005e4828, 0x569328005eb228005ab228005ea828, 0x5e2730005a2730005eb428005ab428, 0x5ea730005e8730005e473000564730, 0x5ab43000569330005eb230005ab230, 0x569338005eb238005ab238005eb430, 0x5eb240005ab240005eb438005ab438, 0x5ab248005eb440005ab44000569340, 0x5eb448005ab44800569348005eb248, 0xa9062010a1062010910620108906201, 0x9146201089462010b9062010b106201, 0xb9462010b1462010a9462010a146201, 0xbd862010ac462010a44620109446201, 0xb1882010a9882010a18820108988201, 0xa4882010a448201094482010b988201, 0xac4a2010a44a2010944a2010bd88201, 0xbd8c2010ac4c2010a44c2010bd8a201, 0xb4c83010bda62010a4a220109ca2201, 0xa1ca301091ca3010bd883010bcc8301, 0xbd8a3010b9ca3010b1ca3010a9ca301, 0xa4a23010bd8e3010ac4e3010a44e301, 0xb20c4010aa0c4010a20c4010bda6301, 0x9c904010a4504010bd8c4010ba0c401, 0xa24e5010bda64010a4a24010a490401, 0xa48e5010ba4e5010b24e5010aa4e501, 0xac52501094525010bd8e5010bcce501, 0xa4a250109ca25010bd925010a492501, 0xa2506010925060108a506010bda6501, 0x94506010ba506010b2506010aa50601, 0xbcd26010ac526010bd906010a450601, 0x92507010bda66010a4a26010bd92601, 0xba507010b2507010aa507010a250701, 0xa4907010ac507010a45070109450701, 0xa4a27010bd927010bd907010bcd0701, 0xbda68010a4a280109ca28010bda6701, 0x40bda69010a4a290109ca2901, 0x3c00000034000000240000000c, 0x124000001140000006400000054, 0x174000001640000014c0000013c, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x6840000067c00000674000005e4, 0x774000006c4000006bc0000069c, 0x8b4000008a40000089c00000894, 0xac400000abc00000ab400000994, 0xbc400000bb400000aec00000adc, 0xdd400000cdc00000cd400000bcc, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef4]
private def c_12_0 : List Nat := [0x7b3de048381ba1f2fa1b30d88963040530160ba7c312410c2a450990bfdf8fe1b001048c1d1fd1c550ea7248007b20cb25f4c48c2c174f8612e5b7188504361d2d46c004ea783123, 0x4f83c26c1739ec26000b05d3e181b15cb6629238c487451809aca50784c64e772ab052e840901da008944e2d14744562ee988c41d50e763b9daec0042868e892801de833e8d21400, 0x5c2f0dcdf160e956271938d160a8aa44363a00429d0347b30d88963016c749857058aa5243b4ca83a001c0e2e109801b0bb0b05d3eed09bb804055e384e20200359725d770002c17, 0x410a0f60345a8c5628000da4a28410a000362bc4e287b851f51695140f1b628003a22a340da44f6000538dc40d4289c4aa156910628038000f07b609b800026c2ec6c5789c5026a4, 0x8a009089e918a01ae31222c5cab510cc78876d018040092a08f62f458a000bb6c0da4a5789c5004282d989c68605208f624192b00400012edb0369295e27141d3b8dce76f9e98270, 0x1580176d81b15e272501165c65b15c8c2c174fa0830274280800362b965c65b7144dd87d92a2c564f488350a27128c55a2b0044d8c9b661a4a2b26890056006c2ec6c5789bb0fb25, 0x15a2c502f1d0c062ad1d0005f133e809588a170342aab5138daa3c3a1c5b63a000bc64ac178006c577644c568b8a4950428192b050001b15dd91392c8c2c174fa09221827a29341e, 0x2cc95624f8448c2c174fa08309a0f1550a3a003d907230b05d3e184b98a482a2cb00f25900395ccbf3d17d805900145ec982f989885100495624f8426cda6a6914400362bc9626ec, 0x4c964c205451fdd0e91cba902907586826001d29c043216a9426056ab757a5a028002e164f8607499538090a3216ae026a52f304f2d605971c859000e94e0277c605455000087451, 0x1d29c0523098582f0241a7d3303823a0541882c5e0c978b41cc2214d014a87f480e40a001d29c05230b05d3e990c04cb27d450cc4e2d40a41901d09801d8212c80246170b27c303a, 0x81d113911064262000e94e2d2d165d8de5f158b6000295474a7458bcb4000295474a7013de049841c0e08e815415f3067d41d36fd7f40026d22825a022d001b4d66c6984c0055, 0x1d0b4b4ec2a8094e2a87c3a190b8496cc6e81e2c0acc52c86d626269a400a6b23135908047830641c42a806e3200154043a53968550f870b5d90c85c24b663740f16090472b8186b, 0x898205a0047abc1c0e003d6110d028a8029100800040100800043d15000046402800043a539540a2d2d3b0545987c321d0b7442436b12d8f0c6b01904d1e482513592733b2d40400, 0x221e5ce440004c1c3216a788c4b2580128b50492c00020484c1c4a24adc7442083248cdc3919d72b11c170bac523000040337ae9725c2300004c76a19808911d000984d25adc6400, 0x5536c40260000876337ba61f0171ea09221e1300120810e8940002098385a9e048c8fe93259d84cc9129207e3d6dbe1ef252b3094c7801b5006001d04084445a095421e13ac44a00, 0xb89d261d19a0d2e202a231381e1d0010e990e881390a0f2083a0077bd5ec2019a1c4e000184d5e323f89492265b3bded13198810e260004d5ec9018c8fe2523a4c4c875d0c4783e, 0x13881021d0000c3a9e77c4c4e204080c0003131ccece31d0750a3943881de8a0e8007254480e400131d0c91e17131d8e6e3018943a271c9592e1d00098ec737180c267f5a894928f, 0x5c309f0c0004f1391a3d363a40a1c923b4926066270044e47161cba1d9170d3dd3029483e076ba1e0e8012345a245c3900076468f1308116891709c001d40a1c76564c09800ef, 0x13074408b170c558260006027134d8f5208112869588b1709401130c26d1e321d1256c280201dc02a02ac4140d718f400020381c0002020100099288a05000478c8923b5b260663a, 0x4d838640c3f2d4e623648f40c562c2584800532a00c240db55967c030004a2d01865068b2b0bd50512b8f400511b15c4e00098941c320183012465a89800030989c308f128984a00, 0x16a6c1cec4c258be581a818fc060000c4a0c1238c4c2d09838323911bb0fc844c0d44600130945a24100e44800098941c2424928061916a6c7aa21086d62240000c4a1913898262d, 0x4503190ae66b8c64f404a3c54054e8710412680541c0040a1c66060004c06250c8385a0c1926c48b311819e08345bc45ef279bd054a21d0f14c030008c26031283048e339b244c19, 0x91a59305e060002f014c178180009260180902405a85e0804584090004930034f258185e640502ac2060002d230900226833e8181c16918380113419f40cf078bc9e603458bd5a30, 0xb05c309a7a0a80a91048005c315604000f78120e06e88a86a2e2a02be5642948be878fc5d3f818ff0700227168a039d0ec8ac5deef815015f2b148be86cfc7f3fc128706024000c, 0x495822e874881d487758484ea81086d62cb151063519088001256018390e124589c5ea808800fa390822c2c170c265342b1a13d620e0000e27148b0241cec781f472f1793cc208b, 0x3b70080000c8c2e0800024060801800101d04000120308c0907037408054149185c248c48860369a01801070281a6028612f310280013ba054a65431478215bac4708f4007c2800, 0x4832866408cc6a362a02c71629169c74ae598f3163e040480002044f0340ed51611548ae29010000805480f04302024268f648c8eeb5020011c3247a00383150a146e0900010140d, 0x80d06e87bc0a06f97d069f6ca148540001049f40c10050a81c09002a81c117003800023904400023783800013e81872104586114174aa0922330f038140001805d0e9033a9d61a, 0x488f0421b0135dc89b2002d9eaf23808000234008000141ba2050315021009b1904c1ad2589a81a0000821309b0985d5c0d068012e9a2985c000141ba20503150142a910a0202c00, 0xa26c62130bb480e505230cc0080000c020941ba20503150353e9541008782152b5dc8408cc6e391d8f47c33230c02e40176483c04001420076190000c020941ba205031527d2a82, 0x1086d62cb151063519040000203010484e8846a6c26d2351a522ce150841c2f04000020304c090703740a82c020427d2a82488f0421f6bb91364005b3d5e470100002090b0081098, 0x74ba9d61a272a016000082004120b260289b0b8c4260769290a0606181c0001040082427419f45e1056aa06033452880e2a548240001010484e880422c5e080000410020909d10e8, 0x825d0e97501dd6040d88562cb151063519038000601740082427078a9d2ea043ac1605652c19cd31e0cc80a662c64091b8fc723d1d020000203743e21cf78782d94b02003c00e8, 0x7b855f02a7c815f4917e3f9fe0c530f0c6b00180004018b01c000200c500800008082407458202c041086c120200005d0b1658a8831a8c8240001010480e8b743a5d40806bac1000, 0x18020000804ab4100002020122a510281400048100a3c19a9814000181c20090000c0e2f04000020401815160e090a814070000c02830280006013e81000020201c0203743b22b17, 0x3004040400801c4e33ac4db2db7a26d986502000020402bcc02000081408f200800120101bc4020001805e009000180212030001204028180c000584416000500c10a9058001007, 0x2c02020536c02000080c0e220080010035600c000a]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 480904 913312 autsM_0 autsA_0 autsB_12 specs_12 [] 9 9 511 63 181 39 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 913312 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_0 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6],[5,4,6,3,1,0,2]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 497584) = true := by decide
private def ptags_13 : List Nat := [0x56471000524710005e2710005a2710, 0x5e67100056671000526710005e4710, 0x5a681000526810005e481000524810, 0x566910005e491000564910005e6810, 0x5e921000569210005e6910005a6910, 0x5e2618005a2618005e931000569310, 0x526618005e46180056461800524618, 0x568618005e6618005a661800566618, 0x5e481800564818005e2818005a2818, 0x5a2918005e6818005a681800566818, 0x5a6918005e491800524918005e2918, 0x5e92180056921800568918005e6918, 0x5e2520005a2520005e931800569318, 0x5e8520005e6520005e452000564520, 0x5e872000564720005e2720005a2720, 0x5e8920005a6920005e2920005a2920, 0x5a262800569320005e922000569220, 0x5e46280056462800524628005e2628, 0x568628005e66280056662800526628, 0x5e482800564828005e2828005a2828, 0x569328005e922800569228005e6828, 0x5e4730005e2730005a2730005e9328, 0x56923000568730005e673000566730, 0x5e9238005e933000569330005e9230, 0x5e9340005e9240005e933800569338, 0xa106201089062010056934800569248, 0xa146201089462010b9062010b106201, 0xa44620109c46201094462010b946201, 0x9188201089882010bd462010ac46201, 0xb4882010b9882010b18820109988201, 0xa44a20109c4a2010944a2010b508201, 0x944c2010bd4a2010b48a2010ac4a201, 0xbd4c2010ac4c2010a44c20109c4c201, 0xb5083010b4883010bdaa20109ca2201, 0x91ca3010bd883010bd483010b548301, 0xb9ca3010b1ca3010a1ca301099ca301, 0x944e3010bd8a3010b50a3010b48a301, 0xb50e30109c8e3010ac4e3010a44e301, 0x9ca23010bd8e3010bd4e3010b54e301, 0xba0c4010b20c40109a0c4010920c401, 0xb4904010bd8c4010b50c4010b48c401, 0x924e50108a4e5010bdaa4010b510401, 0xb48e5010ba4e5010b24e50109a4e501, 0xa452501094525010bd8e5010b50e501, 0xbdaa50109ca25010bd525010ac52501, 0xb25060109a506010925060108a50601, 0xa45060109c50601094506010ba50601, 0x9c52601094526010b5106010b490601, 0xb5126010b4926010ac526010a452601, 0xbdaa60109ca26010bd926010bd52601, 0xb5107010ba5070109a5070109250701, 0xb5127010b4927010bd507010b550701, 0xbdaa70109ca27010bd927010b552701, 0x9ca28010a45280109c5280109452801, 0x40bdaa90109ca29010bdaa801, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0x13c000001240000011400000094, 0x17c00000174000001640000014c, 0x1cc000001b4000001a400000194, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x67c00000674000005e4000005dc, 0x6c4000006bc0000069c00000684, 0x8a40000089c0000089400000774, 0x8ec000008dc000008c4000008b4, 0xab400000994000009140000090c, 0xcdc00000cd400000bb400000abc, 0xd0c00000cfc00000cec00000ce4, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c, 0xf4c00000f3400000f1c00000f0c, 0xfa400000f9c00000f8400000f64]
private def c_13_0 : List Nat := [0x4004cb0008297904f263a04b015461fc8f310041504f23b9aa0d3163921185865cc978bb322ec004e111ae64000f92d388d83888b4cb98800281642bc8005c2f31cbc006e3c8ce67, 0x4f0dc008c3e1a070380004cfa8c2811c6c9d4600118b3019551c8c00415007a42a5d0615411f08c9700415007a429708e823e8552e008297904f2351dd76ab9887cb48d4b928b07f, 0x2915166540014caab32a8020a973737dbade390002615429a001058317904f22c0e870ab658d0d6978384e64721c0020a3a55b2c68971c08104133e8dd6650238d93a3800128a237, 0x190113438000e8ba5f002e4eec5050141cc92e800ba5f63950010534208f855558e8a8813d9249200829a0f8542aac956820823092c75b97572770695000b35491810c73b97d1800, 0x5991c6c504e8e00105461aa64245d238006a3b86d180065aac710583178a88334124684e3bc1ce019402e81449004160c38419a104722495172c50717d5634271de0e0a4e1c19231, 0x8442a170c86924b84760ac4caa7004160c6b83c22150b8643492a739bd1ecf77d3edfafe4b9708ec1589952e0082b09060e4b8020a8087124003882aad9649413c8d083470d0fa37, 0x180c93832004160c6b839cde8f59011a42bf57b6a4523924964c85249708ec1589988c0082b090610248020b0635c1e110a85c321a494ba9cf4c232ac18246230020a973d418d707, 0x41ae58a772ea141a1004328920033c160c3a1c0f96a46848d21090248c8e49c3804c5a8338b003a13004160cb5234261032380542683388ac34bf248020a80429b82a71418682a00, 0x82bc8d07f419b6621f2d1291a5a001260af22c20940542e800b0850682024ca2c000140507b24b0008292504682e20cb04900415e4683ba30d4836387cb48d25928fe5c00414bc54, 0x2f20a0d075e1b938090eb61020b04800ce13829687090191c1e4683ba0d0c713f995382d0fa056e2513831b2270023056c75b074942411a359c59328020a5d351dc64702d170b400, 0x41a80140f4d324080b000bc629c128020a80370643200828c8e0f2341dd067104a311c2b63ad83a4b11a359c59058020a32381a0e2f24320cd69c048b43e4e40adc4a0c6c8240105, 0xe80c00678284c120b6f9184e38149a920f22a9f012003382416df2304c925d149a84e006eb78160009c144e0b24974d47719024e05c04800ce2709c14700b353c904702f1503225, 0x753a40d188bc4223158986052225c82400e774018006782825eaf46f82c0606129c52c680220832030000e0ad34a0bce2963401d0481378700c00829c12a680a80d067169819026f, 0x7f03db6d2070e8ae7d3b948287c078001e3e149a81e006e054d49b1d05400dc0c0a4eed21d054006787badeb107a11230ea8bba40c1788c562609499149c345004c006787bd5e8eb, 0x29328fa100936c08006926c520f003ccd6ff80411b9018140c2af47b3ddf2fb7e3f81e14679f03252021f408006a3453260682605c19003ce086b6e3fe01018140de8f67bbe5f6fc, 0xb00018640ab315261313502a003214598a536aac78183b85400f37a3d42c7c29aac745704281940d0900172cb2b83c00f3821adfef47ac0605030a8101e7a428e8ae080b280f80d, 0x81bd9eef97dbf024fe078107a690aa6d561811140eed8288d8f6a406058003a2b9dc2a0079bd1ea0f821adff018140c083d349e90a110905594b70b0e8ae7709001a89b039643084, 0x1d0f868ab09000ce132b05d1e4479bd0080e7b3ddf03d1f0a51604003ce086b7fbd1eb018140decf77cbedf80f093f82c0a0a1f0a4533eac9560e02b241c0079c10d6ff7a3d60302, 0xcb60145042858fc9a0881d9407003981a64378784c755290c320033aa920b42c058be0a02ab06a474e85c00f2428581a0820b28f2110b0010a780682022ca0b0008a57480500067, 0x6845ac1c00479b0850686400670aab88a343b85c006702398d644099582416191c1e4153bab88a160019c2604731ac2456222a87a140385800aa47b98d6a6353c8e02538a802e4e, 0x2b011cc6b03111d2ea763b42cee89c5a2f198d46e391d0bbc8e0320a01c74344801000e6791c04a71192a91e0750064141c42a41680d04161ac3f080b13cc5469280e00051410a7e, 0x883d1d4e9034440e9f5c0f40e000199c0f0f7abd2311775ba9d206884462b13048849a9303800066787bd5e9188bbadd4e903442231589914684e5001c0003020100013020100067, 0x503849ce2080000e6701bcde8557b1f1eef2343e1f26a1ebedf8094203cf4fe080000836242841e003381c060479bd1ecf77c0f81e553e1a0fa37598d88ea104800060433c3dd6f5, 0x20e8aea31ca8190b4029488ead5e98c9ebe6696c100001810ce071d15d4639500095805429f81a0808b280a000399c069036a4c74570122d4039199601c0e0019c060708051c034, 0x69910ad7788a804000181c086701398d61464240da3a7928146701989568054511c6a744e82814000200c0e6705841206d070e8ae021428e4ef89408410337a3ddec020000cce07, 0x53cde86b2abd8307c7bb21e4f83b8f412090000c08670111468775028c9c3d8944de514380c8140033810060701398d6060a3a5d4ec76828686a5028de44e1e8cce0ef78071b0d5, 0x200c0e9f05024040b0c38190a370b88424d71ad1c80d49220a44248b941600020c10e91210d544891003400030201cce09013cde86b7b061eef81e8a546ab1d02800070200cce02, 0x1c0667022982a8c15a856c351208d50ce1d84400040181cce0905b980432383c82aab05019d2ea763b4ed27774a5df2a784ae592d974bc1c2b983690a1108001cc6e788380067, 0x14b180a003380c0e0204828163d1c8ce3f274785d5cb4790141052360ca50210100008670181c14090127cec0b730c8e0f234054e27f55840247753045382d0fadc18263aa20860b, 0x383b4d0ee779c5e00e15869860b0000808b80500004670181c72aa19bcde8f67bbe00a081f1a9e47c2aa40ae585002400040100c0ec66915c10003381c0602023cde8f67bbe0d618, 0x3503400090200c0e67518fa3ef805bd1eef6058000e6705024040405a8c7d1f93ca0423a640d09a905a035109220131880b00024ce070181004a31f47c74c83581868e9483a864ec, 0x763b4143e773bde00e0d8ad86060001c061005024160d2285030e6191c1e4683f9c54c114e0b43eb706098ea88218280009021d820000380cce0b2bbcde8057b241ee557c1f07cf2, 0x28000c0179018000b00828f806000180e1000804000604018000a0215416000200c04450500008065581000020380cae040001808026300800070199c080205834281873019d2ea, 0xbf8020001004147a00800080501bf006000219c0efb02000080302be408000200df00500010020a7b81000043381dec040002802f4020000a09010101e02000180a6a028001405, 0x403]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 946323 497584 autsM_0 autsA_1 autsB_13 specs_13 [] 9 9 511 63 157 37 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 497584 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_1 hmB_13 chk_13
private def autsB_14 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,5,6],[0,2,1,4,3,6,5]]
private def specs_14 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_14 : autsB_14.all (isAutWord 7 516016) = true := by decide
private def ptags_14 : List Nat := [0x5a47100056471000524710005e2710, 0x5a67100056671000526710005e4710, 0x5a481000524810005e2810005e6710, 0x5e6810005a681000526810005e4810, 0x5a49100056491000524910005e2910, 0x5a69100056691000526910005e4910, 0x5ab210005e921000569210005e6910, 0x5a2618005ab310005e931000569310, 0x5a46180056461800524618005e2618, 0x5a66180056661800526618005e4618, 0x524818005e2818005a2818005e6618, 0x56681800526818005e481800564818, 0x524918005e2918005a2918005e6818, 0x5a69180056691800526918005e4918, 0x569218005aa918005e8918005e6918, 0x5e931800569318005ab218005e9218, 0x524520005e2520005a2520005ab318, 0x56652000526520005e452000564520, 0x5a272000568520005e6520005a6520, 0x566720005e472000564720005e2720, 0x5e2920005a292000568720005e6720, 0x568920005e692000566920005e4920, 0x5ab320005ab220005e922000569220, 0x56462800524628005e2628005a2628, 0x56662800526628005e4628005a4628, 0x5e862800568628005e6628005a6628, 0x5e482800564828005e2828005a2828, 0x5e882800568828005e682800526828, 0x569328005ab228005e922800569228, 0x5e2730005a2730005ab328005e9328, 0x5e873000566730005e473000564730, 0x5e933000569330005ab230005e9230, 0x5ab238005e923800569238005ab330, 0x5e924800569240005e933800569338, 0x99062010910620108906201005e9348, 0xb9062010b1062010a9062010a106201, 0xa146201099462010914620108946201, 0x9c46201094462010b9462010b146201, 0x91882010b5062010ac462010a446201, 0xb1882010a9882010a18820109988201, 0xbd882010bd482010b5082010b988201, 0xac4a2010a44a20109c4a2010944a201, 0x944c2010bd8a2010bd4a2010b50a201, 0xb50c2010ac4c2010a44c20109c4c201, 0xb50830109ca22010bd8c2010bd4c201, 0xa9ca301099ca301091ca3010bd48301, 0xbd8a3010bd4a3010b50a3010b9ca301, 0xbd4e3010b50e3010a44e3010944e301, 0xa20c40109a0c4010920c40109ca2301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xb24e50109a4e5010924e5010b50c401, 0xbd8e5010b50e50109c8e5010ba4e501, 0xb5125010a45250109c5250109452501, 0x925060109ca25010bd925010bd52501, 0xb2506010aa506010a25060109a50601, 0xbd506010b51060109c906010ba50601, 0x9c9260109c52601094526010bd90601, 0x8a5070109ca26010bd926010bd52601, 0xaa507010a25070109a5070109250701, 0x94527010bd5070109c907010ba50701, 0x9ca27010bd927010bd5270109c92701, 0x9ca28010bd528010a45280109452801, 0x240000000c0000000409ca2901, 0x64000000540000003c00000034, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1cc000001b4000001a40000019c, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x89400000774000005e4000005dc, 0x8dc000008c4000008a40000089c, 0x994000009140000090c000008ec, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xabc00000ab400000aac00000a54, 0xbb400000aec00000adc00000ac4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xf0c00000efc00000ef400000e64, 0xf6400000f4c00000f3400000f1c, 0xfb400000fa400000f9c00000f84, 0xfd400000fc4]
private def c_14_0 : List Nat := [0x73af93229032600c00482844af0003d115158a54486864b3346a547821801338ac508696a82f57c3da8801f7349a8cdf9367ecdc422b6ed40003d203069e004b24086fa003e9148a, 0x4306934af11b0472277188c003511b88460059a5d581d4d2bc46860024514437d53e0b0683c200d095f42e1a8343334a80600439d086003d115158a2f60b0683c221286483c1423d, 0xa7a660b0683c20860626b34a94211c2a190e87c428945a351e9149a509c6b4b7cbd698b34495c722ea6875ecaa43839dec343315c0254e5389c06001ecc8b7430012f11138029e99, 0x82c1a0f085797a12aa3c3344ec11c8a482d9118c062ef6d939909d3e8384a0e00120a0cb270014235780f9b02d6d88d380b12a01c8c82b09c00c46d1604a002c96d68230022922fa, 0xa78ddce5e849e154cd18b046a3e6c08c5cc877920a0b717000823911b659031273bc620050bc182275b1e4b0ec188ddb237001e4f4ef2c000c0625509c000651a69428a48bea9e99, 0x780f8469c610b416da12b10241676148f62e78818002d1f0f1d8bf420b800a3508b862f013b056c303c9e986d92b0e5e4270039cbd093c33462c11c8c1b231000d45ad81880146a1, 0x269859aac19c603a0045019f6fc7e885421a2186800ab5917434000e07d6616000683ab30700114917d53d32060d075660600019428a48bea9e9982c1a0f084d28c1c2714a018298, 0x2a3cd1e530e8004714454562d1753c815d21910adba3391c6a491b92c764d1e9397c4e0010ab9007d7388c000e0b0694e06529c83a21562b8fa1d002ac34a58a22a2b168b81942b2, 0x229f49613a9d21148a9343aa852b5c94292a3b4dcc333191622d0034da21214800e4756b89c008a070752cfa539c8ead70e8002c0e0322835148ac5a2e1d11a85644d13c60ee20, 0x8ac5a2e1d541c45c3053a71846b059b1dadd7b934f0a357b9c4a7f12800671869b891030000751496483ea28a88ac589b1713a9c5a4617308d8ed2a461a6e2092705a0030189622e, 0x1711460cd26a8442af3027184e70602d00816f82c00a838c5115158b45c66308c1815e30000943aa838c5115158b45c5a0651a7c9a60668c05c000eaa04a4622a8c4a00030b6288a, 0x49052821200174d2e1058005a1d0322a28a88a82d4ad73a1d94e29198092a326613148a026881db2015c8404000132824146a00800020233c0400454522a1d540b40c7139a9c4aab, 0xe8b405507e86a66217f28562ff2193600aa668ae0233814ea793d9f4fe800b68130eee115010e2ba1d35024b30782030ea0100282140900024676496a068b5b01008005d0e87ad4, 0x52e9a1e028000102009661ea7d40463d7dccd16fc7ebf9ff0015b758e330c955f2060000514040000a71390082822ed0080250010080005048944e50faa84c8040045019f6fc, 0x6e07400047dbf1fa6a5e0c8402a6e0680001023edf8fd7f3fe013799cda6a18000040802a14e9f73ba1bf1fa0b08b1c206a5e2e4402a04b71d41809000f05e5c844000421935720b, 0x180c00047dbf034000101002b30f25014a92123d405d561844892050000204032cc3e0a7dbf1fafe7f848ba42631a600187402800047dbf1fa120c0683abc219798e12000c8402a, 0x19865f20c00010845d631a41e0c7c03000014d0fc78c1120000801010283694549091ea02ebf4354f0f8f0489a7399450b70481d801f000069ec11f8a134e7019856c1f000080ac0, 0x984b25f2d97070001a7ebf9ff000c3a0300002004041a7ebf9fe0c0506d295011902668c800ad8edd2b85466f90900008010102836940f870481a7ebf9fe0c095404733800adba15, 0x47a80ba2856828000202028361a7e848301454908baa009000041a7e8703e0d352e40ae90a851ace62e850000400b1dba0b2a4ee741f0000808010d3f4bc115cca66605954d2632b, 0x81a107c1a9720902bb824000100436991253d5c0c4c0481800010929ec11e089ce635b8240ec00900002020dab87e2601b9cbe225b030000102008141b4a03024244c0595242, 0x65a086ceb038000801014160d07840283699a78901909058458e0d092607e035aba42a137289450bb5c0a50a0b001c8e0b6758d052003392d3c280008d7675393384a003a1c59c23, 0x59a5c3c9903090780c5caec127411b2c0e1737bb1b6283cad5384f0300004040082d2eb30f2647824030288675039c18e682f2b818000101d80b804adc46cb418d9d6070001d6e25, 0x62ece8b903069fa18048496ecb03a6c402a1c3700e00008081cb95d824de23658142eec6d8a0f2b54e13c240003069fa18351783e0c000100c1a7e860845d34b18160000808140b, 0x17b78060000808140c5d80d1c4b3a01830b34986c288d4f2884c5c4e81c00010102818bb38ae40c18070580eb30e00c4aca0a84dca2833ad5609e28968fc816400c0001010581c0a, 0x62e406bc1007454419d372773c1d8467a1f9f4fe800759a4e82740ab5406000102420b7751d032d503800040c5c82976743880d1c4b03878128d4f2dc46cb130150636493ac5822, 0x1002020306830fd0580ea02115ccd8edd21935a04c3ba818c0759864100f7500c0004008080c030d3f4421815b74675099cea793d9f4fe81410a81c00040080816060d3f4300a, 0x3c030f4ac0600018b304879e878562b8fa0c0047e507806001d6da3e02c0006018054f1871b495c630500006014882000060080e2e060001c08068b0180006024540e00018062806, 0x18100e020f29c4e0a6693416c7080240a0d7701400020181c021e5389c14cd3c2b9007d7382c00010182008020f29c4e19050cca8b904ba9961036b1c160c44015e20a0001c0401, 0xc021601800180101aa006000502ce80c0001402035302c00020080d4e0a00024041b010000a015982400070200806010f29c4e0a66934120b63841d405529c550d50b8140001, 0x301414020182c0e048c020c69d23a88924c29b3006000201c0c090102014030583231198dc723cb04f0808e444ab20ca08000100e0604828040801c62331b8e478beb0101852a0c, 0x10020b0518c02000180404ae00800060102ab40800]
private def chunks_14 : List Nat := c_14_0
private theorem chk_14 : checkSymLeaf 946323 516016 autsM_0 autsA_1 autsB_14 specs_14 [] 9 9 511 63 141 54 ptags_14 chunks_14 = true := by decide +kernel
private theorem solve_14 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 516016 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_14 hmM_0 hmA_1 hmB_14 chk_14
private def autsB_15 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_15 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_15 : autsB_15.all (isAutWord 7 1832608) = true := by decide
private def ptags_15 : List Nat := [0x5e6710005a671000526710005e2710, 0x5e4810005e2810005ea71000568710, 0x568810005e6810005a681000526810, 0x564910005e2910005ea810005aa810, 0x5e6910005a691000526910005e4910, 0x5eb210005ed110005ea91000568910, 0x5ed510005ab410005ed310005a9310, 0x5a6618005e4618005e2618005a2618, 0x5e2818005a2818005aa618005e6618, 0x5e2918005a2918005aa818005e6818, 0x5ed118005e6918005a6918005e4918, 0x5ab418005ed318005a9318005eb218, 0x526520005e4520005e2520005a2520, 0x5e2720005a2720005e6520005a6520, 0x5e2920005a292000526720005e4720, 0x5a8920005a6920005e492000564920, 0x5e2628005a2628005ed120005aa920, 0x5e662800526628005e462800564628, 0x5e4828005e2828005a2828005a8628, 0x5eb228005ea828005e6828005a6828, 0x5ed528005ab428005ed328005a9328, 0x5a6730005e4730005e2730005a2730, 0x5ea730005aa730005a8730005e6730, 0x5ed330005a9330005eb230005ed130, 0x5ed338005ed138005ed530005ab430, 0x5a9340005eb240005ed140005ed538, 0x5ed148005ed540005ab440005ed340, 0x5ab448005ed348005a9348005eb248, 0xa9062010990620108906201005ed548, 0xb146201089462010b9062010b106201, 0xa44620109c46201094462010b946201, 0x9988201089882010b4862010ac46201, 0x944a2010bd082010b9882010b188201, 0xbd0a2010b48a2010ac4a2010a44a201, 0xac4c2010a44c20109c4c2010944c201, 0xace22010a4a220109ca22010bd0c201, 0xb1ca301099ca3010bd083010b488301, 0xb48e30109c4e3010bd0a3010b9ca301, 0xaa0c40109a0c4010ace230109ca2301, 0xbd104010b4904010ba0c4010b20c401, 0xa4525010ba4e5010b24e50109a4e501, 0x9ca25010bd125010b4925010ac52501, 0x9a5060108a506010ace25010a4a2501, 0xac526010a4526010ba506010b250601, 0xace260109ca26010bd126010b492601, 0xba507010b2507010aa5070109a50701, 0xace27010bd127010bd107010acd0701, 0x9ca28010bd128010acd280109c52801, 0xace29010a4a290109ca29010ace2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x114000000c4000000b40000009c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1cc000001b4000001a40000019c, 0x5640000055400000334000001d4, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x7740000067c0000066c000005e4, 0x8a40000089c000008940000088c, 0x8dc000008d4000008c4000008bc, 0x9140000090c000008fc000008ec, 0x9ac000009a40000099c00000994, 0x9fc000009e4000009cc000009b4, 0xaac00000a3c00000a2c00000a14, 0xad400000ac400000abc00000ab4, 0xb0c00000af400000aec00000adc, 0xbb400000b4c00000b3c00000b24, 0xc0400000bec00000bd400000bbc, 0xc5c00000c4c00000c3400000c1c, 0xce400000cdc00000cd400000ccc, 0xd0c00000cfc00000cf400000cec, 0xd5c00000d4400000d2c00000d14, 0xd8400000d7c00000d6c00000d64, 0xdf400000dec00000ddc00000dd4, 0xe3c00000e2400000e0c00000e04, 0xefc00000ef400000eec00000e4c, 0xf1c00000f1400000f0c00000f04, 0xf4400000f3c00000f3400000f2c, 0xf7c00000f6400000f5400000f4c, 0xfa400000f9c00000f84]
private def c_15_0 : List Nat := [0xd07120ff003f5ff0062c26150b86c398cc764526943c0f0915cff001d8f232a5000ec820f52400c56331dfaff8032290430e9e290007ebfe00c584c2a170d87204623b3c2b44748, 0x41e393500c32453178be5e8f77a80400fa83c726a0f874927a01a48c870a30080002075c00401078e4d47828079d81e009c42669338480271309942400c59c4f27300003f690ff, 0x802553500b165f3871bc22b1b8b46a2f198c004011c9ab8ddc0162bbe71088942e1b0f784462001004d5c71c89cee110b00c34020089c726a018648a633b833fa0b018240a0601, 0x4823830180018c1e0f00190cabc07801fec58a4b65d369cc021201008026ad47ecba6001008026a016a389c6f07ec52511d93c824c079280401239101c012a9ab1670f08ec800323, 0x23a51262a29800a2535514400c16019cce00361bce2c4360025abc9f9ddc8e762b95ccbc004f67cbc004b66e6b0031476273a9a400180582c006632194006935b04c8000c068c600, 0x6921d0c1d434e2003fc0263079956e6935c0178180202d6a6e3619d8ac66394d9071258a8aca749ac88e53000bc554a5a860082a001bcea37388012875189bc006ea02915e51, 0xa0391e4e57a399ece97c3a9f2ec7db89f8a50821918450800160a522a9400ed4238800c2619b8c40030189686000004300431b15fe380799416b75a9a4dc534d8fd02e257ad0c253, 0x511450a410a0497e09350180c00022d57214032b9185c0300142b526904000162b198ec87fb91cae630205e4f3361a4d66274c01d4bc76041c48f44a94bc7020a317e9c06030012d, 0x79320c02c79b29027812330a20c672a50ab7679149a1f4c15d66212ca4c8235091cc0c000fb41a2d36907c00a4538a09a0029151544500315fe38078058cc70c14c089e2b32018b7, 0x61d1d1c8f090d40001a307c3e007fb14d7388051179430607c000c9ed041800a0508180000bfd8ac66383c700631d24ecc816250a2850c86d200600315fe38078058cc7035250476, 0x7528d70eb27388584c600cc00382128d7066260cd3e2c000c870a3140000c01122e0502c082391e1912001fec53587e00355e0402000163fd8a283587e00355e0a4207e160025ac2, 0x7947c66243189c98007fb14aa374089c00a24a09c4800030058a2479c79e51f0f0cc820b3387800b84f0f0820000bfd8b491c0f1462819aa9505019801fec572395cd4973ba0703c, 0x532d8e8081ea7c2c0007148a6140b2f82c005dac8b453000482abe290016ead2aa2cbe615a14400013aa04461d79bc83a00030792a4500bfd8ae472b99ce331218c4e4d00005e71e, 0x26005fec5120dc2c761e0745865542749c363026ca6582fad51a12481cc36203a84800381e2e03a0062bfc0c1e4a91448372680430633aa04d21d30144820b0b21918502796c4484, 0x13ab4c623a50ce921f1a8f852910080144b72503800a35c12c0a0003005fec50f2548a4c268483e101aa391e89422948c5036aa90cb8161382a825d83804055c808004d030792a45, 0x6cb69b815000480c106c048001203041ae120000404126b048000101354240000808e4100000404770300002d4010018a01008018c01008018eff0081804c864b2d9a0536038aa37, 0xfae040006a1dc166702998d8b70f801a8773902e941e1282c009a4c8b43c002a8dd021d001b452c40a1d8f2320b001c32c0404452763c8c8100014020ac4451820009e410201000, 0xa801a872a52083c215a2ccbc0c0036dba08000080c1009004d6d90ab79bf1e9d382433c03af24a0c9350e4f4594d1a5635041e91c8f0b0643a201102cce0700364ac384f0880001, 0x3b9fd6a2a370fd341e49abd36302411d2c1d001b156f03b9fc164b5a8a8dc3f49abd4e9b2385800f03b83030604f02cceb5071b828b22f985681400350e4776ab59aed806209b256, 0x3b82cce0533058d8ad0b001a8770292d2a1e158956aac2c058001208018040103aadbc08078e02a0e0c18c08710a2042c9e0e880127c118240001170c13423001b17ea02008000f0, 0x4aa055a1e0e02856035a80c00d43b9c8f61745528421c0005c38900b801a877390c8409e22030c0184086848006a1dc164b3388000b86a1dce49e208c92a1e15b11846d0e8001ed4, 0x390c4949d04801a8723bb55acd76c3643c2f3883c2c551b875709d108ac14ac04001a8770618030810d01c00010b07c0a000380c0600008400c1255b781009029b01c161b8744860, 0x3bb55acd76c2780e222eae12a814e878102115a402e805606cd083442e874345081c00d4391ddaad66bb61b21e179c410941890d3a09051903e2204001702b5eab082210f801a877, 0xf25e94040b80076315104400100181570091e024000208018020c31875700730024d83158a98f04608a5412000f0bc22006a1c8ee600c0690231089e91287149192a0900091a872, 0x6a1dce41a09d295821098001a0b33834000f571801a9d06801a8723bb55acd76c088c0810e03414c106801a8723bb55acd76c034347da50b44c914c0e53c0c6c9581a006a1dce47b, 0x808120f088e078170683814ae05994549d3798c26904506cbe8b05001a87739528182f210c92875250653a88459242600018400c010483c223c068387017302053a1c098281400, 0x101940a114eadcac15219b030633c0200823152d52496499b868b24d97c0400050301800018400c3c1403000090936414000800c0c02008241e110503030630220428090000c2006, 0x40101818201100800020a080dc040001030020700800060a048040410030301616]
private def chunks_15 : List Nat := c_15_0
private theorem chk_15 : checkSymLeaf 480904 1832608 autsM_0 autsA_0 autsB_15 specs_15 [] 9 9 511 63 155 41 ptags_15 chunks_15 = true := by decide +kernel
private theorem solve_15 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1832608 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_15 hmM_0 hmA_0 hmB_15 chk_15
private def autsB_16 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_16 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)]
private theorem hmB_16 : autsB_16.all (isAutWord 7 776864) = true := by decide
private def ptags_16 : List Nat := [0x5a671000526710005e4710005e2710, 0x5e2810005ea71000568710005e6710, 0x568810005e681000526810005e4810, 0x5e4910005a4910005e2910005ea810, 0x568910005e6910005a691000526910, 0x5e2618005eb210005ab210005ea910, 0x5e661800526618005e4618005a4618, 0x5e4818005e2818005ea61800568618, 0x5ea818005e6818005a681800526818, 0x5e6918005a6918005e4918005e2918, 0x5ab218005ea918005aa91800568918, 0x5e452000564520005e2520005eb218, 0x5e2720005ea52000568520005e6520, 0x5a4920005e2920005e6720005e4720, 0x5aa920005e6920005a6920005e4920, 0x5a4628005e2628005eb220005ab220, 0x5e6628005a662800526628005e4628, 0x5e4828005e2828005ea62800568628, 0x5ab228005ea82800568828005e6828, 0x526730005e4730005e2730005eb228, 0x5ea73000568730005e6730005a6730, 0x5eb240005eb238005ab238005eb230, 0x910620108906201005eb248005ab248, 0x89462010b9062010a90620109906201, 0xb9462010a9462010994620109146201, 0x89882010b4462010ac4620109446201, 0x944a2010b9882010b1882010a988201, 0x944c2010bd8a2010b44a2010ac4a201, 0xbd0c2010b44c2010ac4c2010a44c201, 0xace22010a4a220109ca22010bd8c201, 0x9c88301094483010bda82010b522201, 0xa9ca301099ca3010bd883010acc8301, 0x9c8e3010ac4e3010944e3010b9ca301, 0x9ca23010bd8e3010bd0e3010acce301, 0xbda83010b5223010ace23010a4a2301, 0xba0c4010aa0c40109a0c4010920c401, 0xacd04010a49040109c9040109c8c401, 0xaa4e50109a4e50108a4e5010bda8401, 0xac52501094525010ac4e5010ba4e501, 0xace25010a4a250109ca25010bd12501, 0xaa5060109a50601092506010b522501, 0xacd060109c906010ac506010ba50601, 0xbd126010acd260109c926010ac52601, 0xace26010a4a260109ca26010bd92601, 0xba507010aa5070109a5070109250701, 0xbd107010acd070109c9070109450701, 0x9ca27010bd927010bd127010acd2701, 0x9c928010bda87010ace27010a4a2701, 0x9ca28010bd128010acd28010a492801, 0xa4a290109ca29010bda88010ace2801, 0xc000000040bda89010ace2901, 0x5c000000440000003400000024, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x564000005540000033400000174, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x89400000774000005e4000005dc, 0x8ec000008dc000008c4000008a4, 0xab400000994000009140000090c, 0xaec00000adc00000ac400000abc, 0xcd400000bcc00000bc400000bb4, 0xdf400000de400000dd400000cdc, 0xe5c00000e3c00000e2400000e0c, 0xefc00000ef400000e64]
private def c_16_0 : List Nat := [0x9a08c78309544d41016d2037510005a2663895a88a2d8de0a906008e0c000d0812105000b44c284532c4af17cbe9f6c8783e1f81f7ea41fc3b7f9760011809de080065b68b6da, 0x800132811d96c00a21d974b4c912b50b6651b840d63b000ed44c712b51105b328dd206b11825805d00288508865895e2f97d3ede0f87e07dfa907f0edfe7c2ec007301641dc223b, 0xa1e94400099e1f40e3d800f0760b9e000da1d8418e372fa401c5d3b1841648600400017049e1800b2e800b4c9080dc72cb3d840005a648ecbe9008038ec61059209ac2620348e6d, 0x3686e2e7d409b8604b40d38de6fb819ed068b49a6391826c72006633538006d0ec207b2f8dc5cfa6e259bcdf70389c6a21cb94b45c732709a1000369f42e6426c9a304e1b4b816, 0x2d839687805a8d64106016576ad288e4007805a6d8a4704920d810003d41008000ec20392fa40f696071e0169b61314b4472eb00d84807000f00b2c03496c43691d360063b24b496, 0x5b9fca68f540f0866a02000b60e5a02136b3520e4f0bb5f848a67956044ac002b2dcb2043c81000b15b03c1e002c9dcf20f022ec1e000880d74590016c1cb4041e0169b1cb087200, 0x358b9b60f248c51c33368e42c6c1812124040036cea6e218e400da1703c62491992d2833002813c4d07800b60e5a020f09b0802c72c5239803e0f022ed7e872b0484e793704406ac, 0x5a05426a44b83006b806001ce720691d4c390017cd61a1b801ce702a9c8ee9940868ca255496828c818801b4041736db80f6e91062de4737c92b41bb8160ae2a8c000da2d8396804, 0xe221142d24001b4041f84c88ce4e031ce30231555e312f9e016395a12000043d85d2e63280783a861c8003c1c450c400b0571542600739c0d0763b9556072189048861360b86e39, 0x6db70c00f6e91092de09ad1bee070861c65f721e0f64b5596954413639890000792568042236cc03023154daae0c17c2e153ba6014065c12c00da180107ee7063393813241c82e5f, 0x2203c7ee70633938313905cbe1c442285a0f0036808492203c7ece4e031ce4818118aa315797c72b423841883100120600409a8c7edb30060be7b5a26c20a85395492006d0c00848, 0x600034811f904d80c003681e814c81038304e061ee256739dd00c01bd8aae9773a9daeb7600c000407a0438e7061c82e163d1bce643311fc06515f80c0088450b460006d0106049, 0x184c30d4300c018285188c3cab2d0ad54660d0591267108898c030003d02040184c30304c8a146236a18018550f2a8cc260b224ce21113183c001fa650218328304c2d4507050aa, 0xa82822ca091b8e6400a0002ab25c82c141461828007b0aae42a000183dce072a1c8300001b689cd96ebbdb83f6c35c0818321e00a0c0780006be5e15c18006ab5808000203d3281, 0x2939cf0180a339381e3905c2a77329c0141165048e6670c82800da078519c9c739555e700b9983a8b448b03c0007b9c286d391555e454fa8498140000c300f739e026520b9dcd870, 0x6d028063435804f03b5282c125832b143e0f0000db40f7384ca40c1a028be1c181fd38ce092bce0424fa849843369cc2c0a00368060f0994818340517c384f0d210240001b681e13, 0x1a049baef78209b81f78bd1e4f309001b4030515c023b528d468363e23522232c315661f41a24521b560480003041e00a0f0036814031da94183435804f00b07b116c1f011940200, 0x3303402006d028063b528485a2009830686b041e016b66215c3eb73303424006d00c143b52848408d1683cd6341b0f86a5e3eaf56a230fa390650031d026000500db43b528041e6b, 0x368060a008ed4a0f358d868304188c482d472cd12290dab026000500db43b528041e6b1a3bdbadc7807de2f4793cc24000536806121da9418011a0b46f05041e016b66215c3eb7, 0x4fc8c1d07524691e81800da01804183442a00bc27250c8fcc1498e00a00019e00a040002806da1da94020f358d06cdd77b7024300204c46d72ba39b0825eb645a50389980c01, 0x369baef063701e0502801b40300828046b3201468334d008000a00b68d6641701400da0182810780581164b7061ecb00d4d8d16c023b84594ac4e8140c2c15170c29817914d202, 0x2f18c64454aa90780200368060a00814686b04010f00b591ec04575b024ee1156328b0063f230741d4a290780600368060a028d0d608021e016b23d808aeb6049dc22ca1609d0806, 0x1808080100009de0200008180300009b4031a008000205240040002804c80100014140e02800040a5281400da018280457028d0d6083c02c0807592d8f6092c040ee11652b13a06, 0x1]
private def chunks_16 : List Nat := c_16_0
private theorem chk_16 : checkSymLeaf 946323 776864 autsM_0 autsA_1 autsB_16 specs_16 [] 9 9 511 63 99 34 ptags_16 chunks_16 = true := by decide +kernel
private theorem solve_16 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 776864 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_16 hmM_0 hmA_1 hmB_16 chk_16
private def autsB_17 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5],[0,3,4,1,2,5,6],[0,3,4,1,2,6,5],[0,3,4,2,1,5,6],[0,3,4,2,1,6,5],[0,4,3,1,2,5,6],[0,4,3,1,2,6,5],[0,4,3,2,1,5,6],[0,4,3,2,1,6,5]]
private def specs_17 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15)]
private theorem hmB_17 : autsB_17.all (isAutWord 7 1047984) = true := by decide
private def ptags_17 : List Nat := [0x5e6b50005a6b5000564b50005e2b50, 0x5e2c50005eab50005aab50005e8b50, 0x5e8c50005e6c5000564c5000524c50, 0x5eb250005ab250005e9250005eac50, 0x5aad5800524d58005eb350005e9350, 0x5e9258005e8e58005e6e58005a2e58, 0x5e2f60005eb358005e9358005eb258, 0x5a3060005eaf6000564f6000524f60, 0x5a9260005e506000565060005e3060, 0x5a9360005eb260005ab260005e9260, 0x5e2f68005eb360005ab360005e9360, 0x5a306800566f6800564f6800524f68, 0x5a50680056506800525068005e3068, 0x5ab268005e9268005a9268005e5068, 0x5ab368005e9368005a9368005eb268, 0x566f70005e2f70005a2f70005eb368, 0x5a5070005e3070005a3070005e6f70, 0x5eb270005ab270005e9270005a9270, 0x5eb370005ab370005e9370005a9370, 0x5eb278005ab278005e9278005a9278, 0x5eb378005ab378005e9378005a9378, 0x5eb280005ab280005e9280005a9280, 0x5eb380005ab380005e9380005a9380, 0x621820005a1820005218200042182, 0x4c2020006e1820005d1820006a182, 0x432820003b2820006e2020005d202, 0x6b282000632820005b28200053282, 0x4c3020006e2820005d2820004c282, 0x5d3820004c3820006e3020005d302, 0x4328a0003b28a0006e10a0004390a, 0x6b28a0006328a0005b28a0005328a, 0x4c30a0005d28a0004c28a0005ba8a, 0x3a1920005d38a0004c38a0006e30a, 0x6a192000621920005a19200042192, 0x5b992000539920004b99200043992, 0x5d3920004c3920005d2120005d192, 0x5d39a0004c39a0006e21a0004c21a, 0x4c3aa0006e32a0005d32a0005d3a2, 0xff40005d3b20004c3b20005d3aa, 0x101c000010140000100400000ffc, 0x11140000110c0000110400001024, 0x11340000112c000011240000111c, 0x1364000013440000132c00001324, 0x167c00001664000016540000136c, 0x16d4000016bc000016a40000168c, 0x177c0000176c00001764000016e4, 0x1aac00001aa400001a9400001874, 0x231400001eec00001ee400001ed4, 0x232c0000231c]
private def c_17_0 : List Nat := [0x9d00c49c6777a9087858569b670002a16878994f506f78004d4e6f78006fb66f009c9d9f68006802c0c102006878c0c202020021c39025298fc400212b278fc3, 0x3722977c51047e13bf62009e9fa4225299693fb961880d1c8c2200029e9fa4986d3f61880b1c8f8c2222009ea5a79f00a2a3a69e009c9ea09d02a19d0058569b, 0x4001112743f88080b1f908f250b00535497a50002575833a0a3009437a054983f881f1c8ca000976c7c536d1104be7e13bfa00012c011be026a6e5758336232, 0x8498a0c2b8e0c00886129250c8f650812730c000b7c56439b0b00011682bc0b00021211c0be5da89e9fa462a371555632a5a05e9838390b977c3e04927e17bf, 0xb000d0b0808007a6a077c56359b88c30823908f2908005758970d51b96e0d00a5977c5107017f181a820d0002a340540b0c5f9486370d880c004038392f8892, 0x6c6f58565351960600b65452419961669c35427206000204babb73646d5da89e9fa40c085206339432372204007a6a9607555632819414060b0600606b3e5199, 0xb5d8591bdc00a093c3a8d0c00a838369e940b0004b6065d85bdc00a0908664a4c8e0600494b8e080004b602a89e9fa406989c08723442600600354361080006, 0x630806003d3b8d0800bd09c00a0e0f0866604a4c060600bd868e380985060004b6060c630d5d140400c0bd04b6060c6385910a093d3b8d1400a839379e940d00, 0x9a9b5a0e00065da8099e9fa40b0460426b4d4f3e990c00b6630a009c0977ae09009e9fa49cad77acaaab0900bdc00f0e060b0d630600bd0ec00f850a09060c91, 0x2e9e943736504f6f0e149a700f116b7bbe038013bf03005b5c971400504f0e970f9a9b590e009e9fa44287208c1e2a8f0f009e9fa40e4388218c1e2b8f0e00, 0xe92874397208b1d288f0e0004994d065d0b0d0a0cb7a8099e9fa4427bb8157d1b19820e00065d0b0d0a0cb7a8099e044f2e03940f322d7b05b8030069790505, 0x99e9fa405b87b813e4392050004030e68a1065d0b0d0aa89e073358940f320505004d4e970f0003065d0b0d0a7a6a070700065da8099e9fa40d0b04992d4d4e, 0x6070005933d3b94060039379405000304040046434895040004065da80b0d9e9fa409030e68a1050a425792073f7c03004342920a00030e065d0b0d0a0cb7a8, 0xb0003470c0003450b00201c760a0002504e990200029857555452960200090a3f95090003480a000346090007985452990700504e990700679d048807040031, 0x2b87c096188b71c840860423e6b0200047c81029c090a0b053006088802000825298f0800908b2736890800098792200505002c05899324260805000b0c4295, 0x1211740600c01006000506050002821a1b830600021819830500047c079c0902a22c881ca9afb0b1b2b3b40575b50200047c07099c022c881c25279005000406, 0x203010466010001b6040003040903000307040001046c0300020503020003440300017805000104020200b67202000205060101000673]
private def chunks_17 : List Nat := c_17_0
private theorem chk_17 : checkSymLeaf 946323 1047984 autsM_0 autsA_1 autsB_17 specs_17 [] 8 8 255 63 111 31 ptags_17 chunks_17 = true := by decide +kernel
private theorem solve_17 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1047984 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_17 hmM_0 hmA_1 hmB_17 chk_17
private def autsB_18 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_18 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_18 : autsB_18.all (isAutWord 7 1112736) = true := by decide
private def ptags_18 : List Nat := [0x5ec710005a6710005a4710005e2710, 0x5ec810005a6810005a4810005e2810, 0x5ec910005a6910005a4910005e2910, 0x5a6618005a4618005a9310005ab210, 0x5a6818005a4818005e2818005ec618, 0x5ec918005a6918005a4918005ec818, 0x5a4520005e2520005a9318005ab218, 0x5a4720005e2720005ec520005a6520, 0x5a4920005e2920005ec720005a6720, 0x5ab220005ec92000568920005a6920, 0x5ec628005e2628005ab420005a9320, 0x5ec828005a6828005a4828005e2828, 0x5a4730005e2730005a9328005ab228, 0x5a9330005ab230005ec730005a6730, 0x5ab240005a9338005ab238005ab430, 0x5a9348005ab248005ab440005a9340, 0xb1462010b9062010b10620108906201, 0xbd082010b9882010b1882010b946201, 0xb44c2010bd4a2010b44a2010bd48201, 0xa4a220109ca22010bd4c20109c8c201, 0xbd662010bd242010bce42010ace2201, 0xb1ca301091ca3010bd4830109c88301, 0x9c8e3010bd4a30109c8a3010b9ca301, 0xbd663010bd243010bce43010a4a2301, 0xbd4c4010bd0c4010ba0c4010b20c401, 0xbce44010bd504010bd1040109c90401, 0xb24e50108a4e5010bd664010bd24401, 0xb4525010bd4e50109c8e5010ba4e501, 0xbce450109ca25010bd5250109c92501, 0xb250601092506010bd665010bd24501, 0xbd526010bd1260109c926010ba50601, 0xbd666010bd246010bce460109ca2601, 0xbd1070109c907010ba507010b250701, 0xa4a270109ca270109c927010bd50701, 0x9c928010bd667010bd247010bce4701, 0x9ca29010bd668010bd248010bce4801, 0x40bd669010bd249010bce4901, 0x3c00000034000000240000000c, 0x334000001140000006400000054, 0xbb4000009940000077400000554, 0xdd4]
private def c_18_0 : List Nat := [0x651d5700812e3165762f65006c812e2e00a220281c6a57321d6e21811330678e3e5700a32028816c321e306a67293e66200074753232001c206ca300686929a2, 0x4c0011339e4c330087895f5c1a5d94959733986299129a1a0041969500419594005e5f1a5f00221b6d7500411b1b00949c4141009d4a4a00571e326d1c312276, 0xf57007f7e385300576c4c75a220285d0452490d4c0052530e520022759d5d3a028b4f037500898a3b5d006c4a75a220286a292189871a195633626463153978, 0x402525c005c0409521f0d8754030900411f1f00045247430d11546103060783090006090600523c088f074f9fa1010982090046365357378035105c5c004246, 0x2e31762f8d155f5b194c0030792c46068d8e3d7e00096d825d3a8b2b0203524fa0057d005d3a8b463475352c7d4a2b2b003a348b7e357500095c463436530900, 0x68d8e3d660022a2286a67293e6666004c816c7d307e1ea2286a67293e667e006c81322e31762f8d7d427f1c657d0042441d7f0008524b0d7d004c7d816c7e32, 0x894d5d043652530d374e4e00783a028a4d4d0052048b35034d4d007881348a0042441e2ca25328376489003044060852020d540307837f007e4c798236786642, 0x4244a2321c2d000506081252070d51120012504f0e1200020d83510312009ba0051205009d052d45050036533437807c38357b871f6463262600667e4c7f78, 0x45003a218b45003809224100595d3a8b3b3878117538001585843e3800355d3a028b4f0335001f5c34350087883b3400412323004c7e664e6d267812422d2226, 0x3e04001f0452470d3654780712068d04002623a135221b6b701f1e2b1f002623a13541222200424422325d451c2200a2451e3231656f3a4500456c1d1e767431, 0x1909001f0412092d380400120912001a420909001fa22028346a292122444a1a1956336264631539781a001c1d6e22001f5d2ba2201200045d3a4d8b123b8584, 0x711400919240090004090400816c09301412068e0900046c8130128e2e3c8f2f1473421ba26728140013145a14003e3d8f1200046c817d322e31762f8d155f5b, 0x1a009357424617375e7c111a00141aa2093f93251b4416175514001e3272311b00276869291a002428092714185f56191400282409276a44141c14004244251d, 0xc1700090f0d100001040f050900520c0500040f09100a9f05528201010004093f0a934f0b100004141a42465f16190f6017107a0f0004144642181109533f1a, 0x2c324b3105000411061208520a0d540b078c06000406111442155f1657771200041106144213155f060004128e06144246135f1811791100101754100001040f, 0x305040186010009010f020100090f040a0400100f040b0500100f01030300010501000f0406050c0a0d540e0b902343474948182a5861]
private def chunks_18 : List Nat := c_18_0
private theorem chk_18 : checkSymLeaf 480904 1112736 autsM_0 autsA_0 autsB_18 specs_18 [] 8 8 255 63 112 24 ptags_18 chunks_18 = true := by decide +kernel
private theorem solve_18 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1112736 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_18 hmM_0 hmA_0 hmB_18 chk_18
private def autsB_19 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,5,2,3,4,1,6],[0,5,2,4,3,1,6]]
private def specs_19 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_19 : autsB_19.all (isAutWord 7 1280800) = true := by decide
private def ptags_19 : List Nat := [0x5a49100056881000568710005e2710, 0x5e261800569310005ed21000566910, 0x5e2918005e6818005ec618005e6618, 0x569318005ed218005e6918005e4918, 0x56672000526720005e2720005e2520, 0x5e2628005e6920005e4920005e2920, 0x5ed2280056682800526828005e2828, 0x5ec730005e6730005e273000569328, 0x569338005ed23800569330005ed230, 0x9906201089062010056934800569340, 0x9c462010b946201089462010b906201, 0xb988201099882010ac462010a446201, 0xaca22010a4a220109ca220109c4c201, 0x9c883010b5622010b5222010b4e2201, 0xa4a230109ca23010b4ce3010b9ca301, 0xb5623010b5223010b4e23010aca2301, 0x9a4e5010bd504010bd104010ba0c401, 0x9ca25010bd4e5010bd0e5010ba4e501, 0xb5225010b4e25010aca25010a4a2501, 0xb45260109a5060108a506010b562501, 0xb5626010b5226010b4e260109ca2601, 0x9ca27010bd507010bd107010ba50701, 0xb5227010b4e27010aca27010a4a2701, 0xb5229010b4e290109ca29010b562701, 0x240000000c000000040b562901, 0x64000000540000003c00000034, 0x14c0000013c0000012400000114, 0x564000003340000017400000164, 0x8a400000894000007740000056c, 0x90c000008ec000008dc000008c4, 0xce400000cd400000bb400000914, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xefc]
private def c_19_0 : List Nat := [0x1100281d1c1c00153515002711281d1c35004b4c4d1d1d0048494a1d28002739451534170e2815007f32335e5f043400363707353300323334073200626f2727, 0x270733320611301d086a6b2c6c096d2f6e1e18450e4f0b020200025747031b425644130200025646251a434414020027333206116531092c63641d0027292b11, 0x828983848586870460612603002707150339450b333202062a70300c710880734e8274837584768577867887790421500200697f0c0b001c02727a1819410300, 0x2d0510403d0f04003b3e0f05004539340e043b3e0f0400273439450b88800333320663818964826583088430851586058761040400270b32332a700c71808834, 0x1c131114693332061300271c356364651866416719687a7b7e7c7d140027041c350207630c64556519187a303332061300692d0510403d0f07000239450b040c, 0x39450b0300276364333206043945030c658088340881890e30821783848586870d16380300351c3065180400270204351c137f33320611300718636564020004, 0x1042901000104300700030227120400020301333206010002030300032304030058595a2404005b5c5d24030002036933322e2a061105103f3c0f0200037f14, 0x701020100040802030200525354220300040203080a2120513a1f0200046933322a061130050304000302091e5251210300]
private def chunks_19 : List Nat := c_19_0
private theorem chk_19 : checkSymLeaf 480904 1280800 autsM_0 autsA_0 autsB_19 specs_19 [] 8 8 255 63 46 35 ptags_19 chunks_19 = true := by decide +kernel
private theorem solve_19 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1280800 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_19 hmM_0 hmA_0 hmB_19 chk_19
private def autsB_20 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,5,2,3,4,1,6],[0,5,2,4,3,1,6]]
private def specs_20 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_20 : autsB_20.all (isAutWord 7 1280800) = true := by decide
private def ptags_20 : List Nat := [0x5ed250005e6b50005a4b50005e2b50, 0x569358005ed258005a4d5800569350, 0x569360005ed260005e3060005e2f60, 0x5ed268005e3068005a4f68005e2f68, 0x5e5070005e3070005e2f7000569368, 0x569378005ed27800569370005ed270, 0x4c3820006b282000432820006a182, 0x4328a0003b28a0005c38200054382, 0x5c38a0005438a0004c38a0006b28a, 0x6a19200065b8a0006538a00064b8a, 0x4c39a00065b920006539200064b92, 0x6539a00064b9a0005c39a0005439a, 0x65ba2000653a200064ba200065b9a, 0x64baa0005c3aa000543aa0004c3aa, 0xffc00000ff400065baa000653aa, 0x10240000101c000010140000100c, 0x11340000112c0000111400001104, 0x1344000013340000132c00001324, 0x13740000135c000013540000134c, 0x143c000013b4000013a40000138c, 0x16640000165c0000146400001454, 0x168c000016840000167c00001674, 0x16e4000016d4000016bc000016a4, 0x188c0000187c00001874]
private def c_20_0 : List Nat := [0x162c0453e8c654ad1e4c1956090db2a2d0bb771300108d2110c1802f60c489100b16ae229003b3e7c0254c9c40800891a4108c02954ac60c, 0xe1cba30600356cdcc26010490d12a0f80195cfa61802ad34c0208f262940c011458b011c58b0124623107c386832a5a6988668f273944f, 0x74f050a02e840801d8d1c34041363c9991c0208d3248680109a5184844708002058690200061718400168c4060e310970c0059f4c5cc17, 0x162060950344800e14412850e2151a3403266d0b0d001c610180029118002a40e0030b1814280a14690d3e11083027028008141814494383, 0x1208d85003458c14a0102001438d04509c4850c100100a0020008d5dbc0801a4176f82040040e100073d7e3803b7c380081af040010ec680, 0x8206700800a101800414182001410602040090484100]
private def chunks_20 : List Nat := c_20_0
private theorem chk_20 : checkSymLeaf 946323 1280800 autsM_0 autsA_1 autsB_20 specs_20 [] 7 7 127 63 52 20 ptags_20 chunks_20 = true := by decide +kernel
private theorem solve_20 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1280800 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_20 hmM_0 hmA_1 hmB_20 chk_20
private def autsB_21 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_21 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_21 : autsB_21.all (isAutWord 7 1041840) = true := by decide
private def ptags_21 : List Nat := [0x5e9250005eab50005e8b50005e2b50, 0x5e9258005eb350005e9350005eb250, 0x5e2f60005eb358005e9358005eb258, 0x5e9360005eb260005e9260005e3060, 0x5e9268005e3068005e2f68005eb360, 0x5e2f70005eb368005e9368005eb268, 0x5e9278005eb270005e9270005e3070, 0x5e9280005eb378005e9378005eb278, 0x6b282005eb380005e9380005eb280, 0x4c38a0006b28a0005d3820004c382, 0x5d3920004c3920006a1920005d38a, 0x5d3a20005d39a0004c39a00043a1a, 0x5d3b20004c3b20005d3aa0004c3aa, 0x11340000112c0000111400001104, 0x177c0000177400001764]
private def c_21_0 : List Nat := [0x108e2d10033821d1001336a40d0193db6b0400d76df8b4f00d38d010ace3ec380411b10013513016b9552f5005d6bd6, 0x1249c320a0a8e811c59410249c41004031002791060e5a410c026906614794900324b9a804903b0882839a805000d40d, 0x20db0800836840013c200308160100312a0c004210400c3840020430c04940c00420800b17dec8201c772080341040, 0x4081c01]
private def chunks_21 : List Nat := c_21_0
private theorem chk_21 : checkSymLeaf 946323 1041840 autsM_0 autsA_1 autsB_21 specs_21 [] 6 6 63 63 33 13 ptags_21 chunks_21 = true := by decide +kernel
private theorem solve_21 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1041840 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_21 hmM_0 hmA_1 hmB_21 chk_21

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
