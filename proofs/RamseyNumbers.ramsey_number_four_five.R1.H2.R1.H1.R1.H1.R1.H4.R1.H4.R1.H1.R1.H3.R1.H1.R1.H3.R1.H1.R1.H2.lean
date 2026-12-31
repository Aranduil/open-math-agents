import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,5,6]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 746529) = true := by decide
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[0,1,3,2,5,4,6],[0,1,3,5,2,6,4],[0,1,4,2,6,3,5],[0,1,4,6,2,5,3],[0,1,5,3,6,2,4],[0,1,5,6,3,4,2],[0,1,6,4,5,2,3],[0,1,6,5,4,3,2],[1,0,2,3,4,5,6],[1,0,2,4,3,6,5],[1,0,3,2,5,4,6],[1,0,3,5,2,6,4],[1,0,4,2,6,3,5],[1,0,4,6,2,5,3],[1,0,5,3,6,2,4],[1,0,5,6,3,4,2],[1,0,6,4,5,2,3],[1,0,6,5,4,3,2]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 1581345) = true := by decide
private def autsA_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private theorem hmA_2 : autsA_2.all (isAutWord 7 666115) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6],[0,2,1,4,3,5,6],[0,2,4,1,5,3,6],[0,3,1,5,2,4,6],[0,3,5,1,4,2,6],[0,4,2,5,1,3,6],[0,4,5,2,3,1,6],[0,5,3,4,1,2,6],[0,5,4,3,2,1,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 2038432) = true := by decide
private def ptags_0 : List Nat := [0x1c01d18b1003918b1003518b1403508b, 0xc03928b0c02b28b0c00f28b1c02d18b, 0x1002738b1000f38b1c03528b1c02728b, 0x5a4710005647101802d38b1003938b, 0x5e6710005a671000526710005e4710, 0x5ec710005ea710005e871000568710, 0x526810005e4810005a481000564810, 0x5e881000568810005e6810005a6810, 0x5a491000564910005ec810005ea810, 0x5e6910005a691000526910005e4910, 0x5ec910005ea910005e891000568910, 0x5ed310005e9310005ed210005eb210, 0x5e4618005a461800564618005eb410, 0x568618005e6618005a661800526618, 0x564818005ec618005ea618005e8618, 0x5a681800526818005e4818005a4818, 0x5ea818005e881800568818005e6818, 0x5e4918005a491800564918005ec818, 0x568918005e6918005a691800526918, 0x5eb218005ec918005ea918005e8918, 0x5eb418005ed318005e9318005ed218, 0x526520005e4520005a452000564520, 0x5e852000568520005e6520005a6520, 0x5a472000564720005ec520005ea520, 0x5e6720005a672000526720005e4720, 0x5ec720005ea720005e872000568720, 0x526920005e4920005a492000564920, 0x5e892000568920005e6920005a6920, 0x5ed220005eb220005ec920005ea920, 0x564628005eb420005ed320005e9320, 0x5a662800526628005e4628005a4628, 0x5ea628005e862800568628005e6628, 0x5e4828005a482800564828005ec628, 0x568828005e6828005a682800526828, 0x5eb228005ec828005ea828005e8828, 0x5eb428005ed328005e9328005ed228, 0x526730005e4730005a473000564730, 0x5e873000568730005e6730005a6730, 0x5ed230005eb230005ec730005ea730, 0x5eb238005eb430005ed330005e9330, 0x5eb438005ed338005e9338005ed238, 0x5ed340005e9340005ed240005eb240, 0x5e9348005ed248005eb248005eb440, 0x910620108906201005eb448005ed348, 0xb1062010a9062010a10620109906201, 0xa14620109946201091462010b906201, 0x94462010b9462010b1462010a946201, 0xacc62010a48620109c862010bc46201, 0x9988201091882010b5462010b506201, 0xb9882010b1882010a9882010a188201, 0xacc82010a48820109c8820109448201, 0x9c8a2010bc4a2010b5482010b508201, 0xb54a2010b50a2010acca2010a48a201, 0xaccc2010a48c20109c8c2010bc4c201, 0xa4a220109ca22010b54c2010b50c201, 0x9c883010b5622010b5222010ace2201, 0xb5483010b5083010acc83010a488301, 0xa9ca3010a1ca301099ca301091ca301, 0xa48a30109c8a3010b9ca3010b1ca301, 0x9c8e3010b54a3010b50a3010acca301, 0xb54e3010b50e3010acce3010a48e301, 0xb5223010ace23010a4a230109ca2301, 0xa20c40109a0c4010920c4010b562301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xb54c4010b50c4010accc4010a48c401, 0xb5104010acd04010a49040109c90401, 0x924e5010ace24010a4a24010b550401, 0xb24e5010aa4e5010a24e50109a4e501, 0xacce5010a48e50109c8e5010ba4e501, 0xa49250109c925010b54e5010b50e501, 0xa4a25010b5525010b5125010acd2501, 0x92506010b5625010b5225010ace2501, 0xb2506010aa506010a25060109a50601, 0xacd06010a49060109c906010ba50601, 0xa49260109c926010b5506010b510601, 0x9ca26010b5526010b5126010acd2601, 0x9a50701092507010b5226010ace2601, 0xba507010b2507010aa507010a250701, 0xa49070109c907010bc5070109450701, 0x9c927010b5507010b5107010acd0701, 0xb5527010b5127010acd27010a492701, 0xb5227010ace27010a4a270109ca2701, 0xacd28010a49280109c928010b562701, 0xa4a290109ca29010b5528010b512801, 0x40b5629010b5229010ace2901, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xb4000000a40000009c00000094, 0xe4000000cc000000c4000000bc, 0x1340000011c00000114000000f4, 0x1940000017c000001640000014c, 0x334000001d4000001c4000001ac, 0x3840000036c000003540000033c, 0x3e4000003cc000003b40000039c, 0x40c00000404000003fc000003f4, 0x55c000005540000042400000414, 0x5bc000005a40000058c00000574, 0x5f4000005ec000005e4000005d4, 0x6240000061400000604000005fc, 0x69c000006840000066c0000062c, 0x6fc000006e4000006cc000006b4, 0x7740000073c0000073400000714, 0x7c4000007ac000007940000077c, 0x8240000080c000007f4000007dc, 0x87c0000086c0000085400000844, 0x8d4000008bc000008a40000088c, 0x9240000091400000904000008ec, 0x9a40000099c000009940000092c, 0x9fc000009e4000009cc000009b4, 0xa4400000a2c00000a1c00000a14, 0xa6c00000a6400000a5c00000a54, 0xac400000abc00000ab400000aac, 0xb0c00000af400000aec00000adc, 0xb7400000b5400000b3c00000b24, 0xbac00000b9c00000b8400000b7c, 0xbec00000bd400000bbc00000bb4, 0xc4c00000c3400000c1c00000c04, 0xc8c00000c8400000c7400000c64, 0xd1400000cfc00000ce400000ccc, 0xd7400000d5c00000d4400000d2c, 0xdbc00000da400000d9c00000d94, 0xde400000ddc00000dd400000dcc, 0xe2400000e0c00000df400000dec, 0xe6400000e5c00000e5400000e3c, 0xe8400000e7c00000e7400000e6c, 0xeec00000ee400000e9400000e8c, 0xf1c00000f0400000efc00000ef4, 0xf7c00000f6400000f4c00000f34, 0xfb400000fac00000f9c00000f94, 0xfd400000fcc00000fbc]
private def c_0_0 : List Nat := [0x3b81a1a129490421c9074e0a7834005e60b599715c97f661ae735e65cd785d1775d576830000b42e37e0b000e41d0fa30e08824fd2ec80178ef828000b42e30a09000b3390191d0c382000551702bcaf, 0xc42f332100020d2d20e83cb615cea2ec30060d63a49e20cfe83c002d02e068bb3f857204e53a41083c003e8c3069093f819278c64009f1d50183800828761d10b3e8c34020c2749e2ed011785c2e8e9, 0x29c1d4e0c41846416912848003f49f4260e8447540c9e498d6076110020d2d20e82a0f0f0fd4249f2981a35e111d503278d60bc1d2ed212046e3a53826a0f000fd27cd7841072ec1d15cd63407d84400, 0x358c44e02e184642ec5716912850004806b2749e49d0440c422a53818499198e73c48884a13000e843c4684800839201acfd4249f49e110b8bb15e122787d40c7541ca74e061259128440015d201ad26, 0x27c9d831002ec761685d2d0e38341a3f908204ef3a442269284e0a7828001b9194acaa8340082a0d2d20e83d201ae1184d26850fe8549a4e0a749d0827c7540a0a000e94dc81090bb3583085400074a8, 0x85616000db3702f8540079a1485000599705c5725fd986b9cd5cd785d1775d576850001dc73429013e8c327c9d831002ec761685d8360f4e0a6420a529d2883c0019c644520f0020a1dc73429013e8c3, 0x858bb85d002749e4060e17a18864a506538318682648045a0e0005e3f507202194e0682651686400298a74a619000701c92e8600085d0027a0e31e0e000c35e6143e8751d9018389f37cfd066170020b, 0x76110020e1d20f4109f40c7531cfe8286125a198453b84c4038a110003d068e535c57840bb864008387431cfe828ea15e170f41a2da170020f838744109f31d20845271aca94e2170020f3e8c35e614, 0x318462011b8640015c6185d0c85c002686115c813951011e1700130859665fdcd799a5699a76a1a96a9ab84c300bcd73349f1d5024c0006acd684c008387483e0a410fe31c9f40c7585c6184619498c4, 0x15c74430e51ac474e21986a1c3f502294a91d526420a88680027c8035d1b08e1c000e54321a870808491b0542944d222261a000fd86ca549e1c000c63f41f86c0027c7f3f5134688a0542943e1a000b3, 0x4e21e2da190a52246889864000402333a1e0021d11cb6090ce03c2343e1d0012c4ac4a098c42dc5a874008709f35cc51d45c310d304110090274ae1c000c63f5021d4c53347f34410065104802487000, 0xa60e000a52a5054a4a88280082a0f838748449e4c0bb15c8185e1a872193f50286c754221d4e0a52a1264c0001ac6e4ae1d0007415e1a8709f2021d4411b8652c4ac29098ce3581086400440571d06b, 0x84400314b20e60f0009b0d05b24ce5154e1148392dcf03f09682a0e0008821528828004c09c26cc63f5041d87442d022760a8393824c9683cbb85a0c850b05f17b42c001f47a44a0f000728612f4b8c5, 0xd09326d0c4cc55208e148c5414829301ee0005b83d20844d67c2171f8993f0884d82937566799e77b800551ae735e77b9ea7b5eb7b1e7000d80a41948e170005b0dc96274b73f101214881553d4305f, 0x83a197ba113f1012206948dee000392609d358d808d23220194f106280a1510f30906a0ecc7844008660e7ba114b039261355060a284b73cc537b8008385b1f8993f101221361a5ee4b2190005b83dee, 0x154a83fce10e61e000ba1ec503be0a8721c000481ee1952d4d2081a86a1c000fd48e1a1c61a0007b4a08552d4d2981d3fcd60d21a000ac2b92d8640046cef13a110009026c9c839112a8ab4be0e0005b, 0xe440876884004b12e24a200010c041173404b04ce687c008707b864ba3a60a5361e2094b2a92f4b44b87c13074f0498928700012cba3a47b2f8c40402e1b8583c0c818c3938e1f000fd48d281c45b, 0x1387243ce3244971c141870008461a1fa1a002112e8e91ee198721a120e52d810868003a4ba87d0c040b6140ef462201ee1a2214b534a5888ff0d03930cd61801d38cfb1621a002211c4734bcc324a22, 0x3a4ba868ab2b5214ac85872194b54b138ef8881088e1f88471868002d8b0208553f623000ab8654b2b52d43140208133f4c41c45b18e1f4221e888001202c2b4c84ac3487c002e82c2ac7e27cef32054, 0x884593a624002212c0e018d0d50059040ba88400884f43a45f1590c888001810c154563be210020e16caa2ac488707e3f101220554d8e517e0e001234bc880ec9e3f0c44b43912ce32dc5986a1c0007b, 0x16ce11805f3d228000192214b89c008909d31039241ee4460e16c88829232dc4e14c4b38d2b436220d06389626000e13cc6289400241ee4460e16cfc221232b84e4b0342712e40c4f2b622384522dce0, 0x3d5e78a44e8aa0b4622b442201f87b4a22b0004f8acc80ed2e2749f4a22b000713f5071f86e4b9211f22b000e82e40f8a8004d9235380f244df4801a8a400138b43082b320398a0fd2222752e238a000, 0x83a2652cd80e45b0d09c386231cc5589d0c48d2a06a2814e292de2800118431501445313cb63d5f079e0b8a44e8aa2b2152252d4d1f81a218fd4407116cc80ec3931ce1182290010c144b613df054053, 0x191058900048d362461e000c83fc208380016c907b91183a1e1f89b3f1014b088154ae4313617dee000907b91183a2427619362268a12b3584b2b6272dd4d4a086868518a61e87800241ee4462427619, 0x838432ca280022416c903f0c52220e48c731c5114946729c434f4e1288a3144f38980016c901f8fc3148883873404788910c39448140514452519c433d0e31a22400073878911c511494a129d3f4f4a6, 0x41a26890908aca5209251c62c1484b3852d1207b45e2c000b72c47b1b92d8b00048c714452519ca64fd081a22b002268905b240888a0738ae28001231c5114946729c434a13d3849428c513ce2b000ff, 0x1a5238240006c3e88e090005b241ee892268a22c1cc55320ff8b450146093407b3602148d281a4a8889087b8002d8e582c11599e679d117c0258b4007ba288905b41a2c320ff06c3e88e2c0005b7ba28, 0x1c631000884894d4d54b250123eccb0741930a300001930810069084dc728bc00120511410620a2c2c8cb1362730810069084dc728b800430e51222c000c83fc300be09334b2418541562d144c288821, 0x38c548c8008c10838c1d1484d4d412399341ec6e3ee300022c1d8724bc924dc1d3ec7b8c1173cc4b048e68c00014854388eb144b7398ed45d0c134ad0a11816e308c52c0e47e321231c63000034878c8, 0x308ba0a4594d4e604a260008807128890007b85b2422489a288247341a2b29482494718b8e1148eb3807b1b92d82400418828b050144488ba2f30e30308b41c92f24a32054f34d44d8b8005104f1c8f4, 0x261118ac000d051142268ad238b8c22e8291653539812898000d01a8a12b1b4265362e0003414450208193081a8a10c4ac101b5378ac00120244453726a2800226064c206924090274ae26001234a81a, 0x4b80a4d096048634454113c0f3d2260020f2405014434404c33e8391f89d38d00892268ae2e3081a4902409d2b890002741948c230a52b4d44b261118b800276260d0511422b8b923308230a52b4d44b, 0x4d85f2662c446260009e274694305f4f496444ae1392e8884f8980016e0983dee2410a890e12c05414839380fc404880709b271234a92840e263681a8ac6d0992e89000529342a8964462b000230a550, 0x1f9231a50c17e2e444ae13935048f214e2238e2b000932612b4d4268b80089a241545b8260f7b8904a1211f89b0992c1a53617c998b1118ac008905516e0983dee2409d278fc40c88072268980089923, 0x4d4f2126090005b241ee8260f8905589a2b220fc0e47e8b92d09935261118b0ad17d2f5103b180e37b8003f03983c694305f8b9112b84e4d4123c853888e38b80089a241545b8260f7b8908ac1c3f039, 0x241ee2ec558b4ea16c140c02f378c52c9665c17f661ae735ce799801f89873d8174182745837498474d8575186621d56245f24dd875e091a52b891352220a4a0e60fe0900049130f28900048d2d2203c, 0x271ab699aa69da96a209000310b4cb898001f89b4060a000907b8bb3a85b156098287e26c993f0d6222244d90c1a609000ea2ec11890004c4d80b4db359705fdae7998024d8162582621836158482800, 0x6bdcd79980555736c581559746c982561756cd83565766d18456d776d585571786ddb8828558b5866f0d06ec8517d3d4c800575792c20a000907b8bb16e0982931898d80c02f378da32d665fdcd799a5, 0x1ce098987e3fcd0050300790d398cd3ed281246d220a55114b1a62e0002f0c4d88ac001ecd00502f398b20d626000fc3160e82400241ee2ecea16e092749e258fc315322202f0c4dd599705c5725fdae, 0x89a2b371ae799314c40016c907b8ea2ec554c873826261f9313fcdc5c17f601816098361185621896285f2858c8ba2f360d60858d48c694c4000c01e334fb484591b5108bc0016cb2241ee3a8bb15532, 0x3e5310011d47ccf23d1f0009016dee2ed3142a0c2c0cb5f02f5ecdb599715c97f661ae735e65cd785d1775d57616c00241ee2ec558b5318920b431f3599e679df14c40016d321ce091f855241ee2ecea, 0x48c265ccb937c3c09d064bc420cce35c8000541f4d5730005b84871119382e4890a4154d57200032244e85c400280a15255c001465141256c005695c56d590015756159560002d4c80d132000bd14051, 0x6f1bb571725c8002348e30c5b1705e5c9175d1381c50f5d4915c8002c17c5ee14370db098c348d732e4df0f0274192f1083338d750005e1708922d085d0001708e2c17c5ee14370db30c5b848915c919, 0x36cdc56d5c5c9755c8002c0c35f17b852154c85c2385b5d9715d5784e17500089418a52992a5e0002c0c35f17b852154c8715dd0f465755d4001c47246d77000920cce95d8002c0c35f17b852154c88d, 0x55572559bf561be564c9000b030d7c5ee14855321dc5b47cc9370db5755555957561596c1be6c5c06c9c16cdc26d1b66ddb856d5c5c5723a911140718c4e82e57307e192b0fc1ed195c8002c17c5ee14, 0x555565615957d613a0b98a8233955154d62090ab378153c5751484a2ecba235bf0005b3a0c95e61482ced3808e1b51131c67270c85d40057531551557a556565585c80016cb05757c5ee143261547d31, 0x7b8005e61482cbb5e2265e0004e1251e89339626001798520b2ecb5170e1225743f1060e0a52117848ce524823440d409178000712ad537b80032579851547e5fa7a1e97a9eb7b1ed7bdf082c5b47d72, 0x4022e8bd382a84b5462e000a0285148962f000a5105288b8006fcc95e614551f97e9e87a5ea7adec7b5ef7c20b16d1f5c955559585655f584bb2d48e170e17b978404fa5887f3ad250d4892990042076, 0x7a5fa559ea561eb565ec57ded585ef7c1bf7b854384773222e8c10f54c652acf1444a06fc001bc23548df092300003a1508e8b87a394eb24c378c138110414a22e000aa12d518c0003e962394eb0dc53, 0x1e4594bd2440c9b2180b3212119c6e4440b000c916cb908ced23a2a3c0e85e61482c242ad75444673209626d2d5d40016cc95e61482d1f7a1726fcf53d8bd149bf000c95e61482c5b47de85c9f955155, 0x238c98a8b93a1798520b02d330657548dea44467290c85060f0a40b00071134c85060f055ea0009b320674444d5041525cc55d40016cc95e61482d1f3dd545555655ced3805823a2a394b93a0235d51b, 0x8507143d191b8ad46c8d3940f37cdd041370681d415750005b325798520b47c54148e82e62a3b4f7380e523954554585595802d013e9620e419584c857c67565115187125d2302c0016c54148ed38058, 0xc95e61419c0f4e0df3757404027441ee0008e325798505b43d1919c0f4e0df3757409d1b7b400325798520b2ecb51708e16ce03ace6191eb4e0711b9197b00022484419eb001258987f405ea00179, 0x299747b9ef08d16898102e9ed001182d8e5152262ee2e238eb89800460b52ec8e45c4a49137534362843f224fb4e06e8b8000441b0b4ea4e08e2411734828898002391437cdd04027459435d0a24e1ef, 0x325798520b16c0b2ecb52385c5d5ea225067b08402c0002dec325798520b2ecb51705b239757a8893f035418a642076400e58a9ed45d787b00016cc93962a5e61482c0b2ecb5239757b44c171ea22506, 0xdded0005b325798520b47c0b3d95455556560e11dcc82d5ea445ec3c465260a27b50f3c0581bc37488fb215ea00065289147b400570935656257d617b0001e8fa588845853857d59571453c4a27a800, 0x7a9ee3c4653a10f1380b0020b1dcc82d62a0e84e43c0f194df040f30ec4f4bdee000c95e61482c0b38477320b516dea3962a0e9ee445381fc891112248c6f7a800394e124ded1622f3ac537b80038100, 0x55c007c20b599e73240016cc95e61482d1f6fc0b575315515555957561596c1be6c5c06c9c16cdc26d1b66ddb86e5ba8a95c6f0503a8b52388d171eb4e0714651b2b40b000c95e61482c5b02ce11dcb5, 0x2d61243c2b2b95032615599e77c9f47d83c6fdea3a88e348300a0d455dea000a14fd43298163fcc5261ea0005b02c5f43cae1ccb50ac2c2b4d455cea2853f20ca645cff218934852c275bf0008e23517, 0x3a938238897bd4b130b20bc31349ea0003c299084fc607bc003a0502d61243c112861545966799e77c9f47d83c4fca60f4ff24deb1312c2749f3592805086451ee000b23cc167ac0002c7316c5f3a050, 0x7d83c6fca14593f298ff24d2c2749f3592805086451bf0000b1ccb516c5f43c6f540c93a88e451ee3fd381fdbf4b12e271bf0008e2248448935340622501e3edee0000b1cc5b17ce8140b58490f7a9ee, 0x3fe0e2981b539ef35c6a0e0b43cc187bc0011847539ef001f33a21214141540b5058c9371f2599e77b8003a212140b585966798c979df27a80002c7316c5f3a10f848502d5ea1bd5032615599e77c9f4, 0x32132140512657e2e5235ce265f57a850de091434bc9a8bc0035c39274c13ccd64b49a09d2f89800291357bcb53213214051264b948c195ccd70e49d304f33592d268274bdef000a405cb90f12326432, 0xc9e448de30f1e17bc007cd891cdee29141518697bdad8be30855665c17f661cd799d9601a576981699db609a7771836a1dd611a9779856a9df621ac781e5791e178dee0020b7c566799e78c000290b5, 0x4a53421a260017f661e660158605596095e60d6061162615888bc00140513be15000a4519f3624178c0b9855665c17f661cd799d96015576981559db6095877183565dd6115e77985581df621e079562, 0x2dee624731a5ef2d4c84c850146152657e2e4f948d5455556898195f53c5e81f8511f379580915a4bc812789a8a12d498f3038493b40e00050144f955155559232e6158981f8bcdb099194b49d27896, 0x651b8781956e5967ca2f795e478de15f4ea444485f8002107a3fd7d001bf7cc0b1cc5b291460390c5ea16599e6325e77c80e000b54c85014615588f9235605515557956565585fccf5e8006fca45185b, 0x2c7316dbf7cdea0397e858b532132140b97ba2c5e9461941583c0e001384443e2247f49dee001f365d89599705fd986b9cd799af7658e555e76c5da63d566c9db641b3771916d1dd649b5779936dddf, 0x1960f054b9898f02f812004001383a0dc4b4b62600189661e66b9705fd806058260d84615873c44d0e452151413c0be2e4692ad1b50d2e158010ecb4004003a10f139ef00138444842247a1fd276fc00, 0x504ab8c0000380b16e283c44d0e452151414d4ed3c0b91a4ab2151b50d2e158950ecb44981320cdb538198c0001960f054b93743a138123c03712d2d8a000625705fd986b9e660181609836118561c01, 0x8c0b90c4210acbf48c4d10d224d4978c00032216735e66b9985fd70599675a1695a96b5b16d5b96f3fc54138442fcf148c2a8389748a300000b16dbf7bc5f8c1bf0000e02c5b006288c0f12704d0e52e, 0x5a96b5b16d5b96f8c45f3a1ef151112fc8e0bc31349bf0000b1cdbf3fcc80385b8c11123484225334f06943d1b1946a42045088ba8c40032216735e66b9985fd70599675a1695a96b5b16d5b96f3fdef, 0x1bd0f878654f17d000d2350308c4000bc31349f70000e02c7316dbf394b617e2a43def1a53844444238eb104c93203a0dd286fc00858c97dcc90000e02c7316dbf32216599705fd986b9cd799675a169, 0x2d88d7dcbf8c57d1fcff210890863343d2317c974f17d000694cd4b17c4c3a2330005b02c736fcb53a88e03a16799cd6b9985fd70599675a1695a96b5b16d5b96f2d88d8c5f735cc51e97d3fc8908522, 0x6fc00148543b635000694b06f31429348264ad0d25a340008d2397d0380b1cc5b320ff7de31210890b4172fd0f8cdbf0000e02c7316dbf2d4ea8588e599705fd986b9cd799675a1695a96b5b16d5b96f, 0x2d45f2849343d1445869289203cc530eceb158833fa36000a4289148d0005f40e02c7316c8e6fce52d8eb17ca1045142d4a2148533cdbf0008e5f40e02c7316c8d6fc7a1fe3443c5f290f18d4b58c417, 0x8e0172e4d28c430050562d0c73c10d1e44935d414d4031a44248e36000e843c4c1a5418e0001cc5f284e843d1613069159351093f20d2024c793fcc708a37002343c6368d8008d9f7044bf8d8001ccc8, 0x8e17d05dbf8d8734f239158833f9084f8791f058268d63ecff07a390013535030060be3a53e12440299214d0ff25a3900073476348da352d6168b5f759970661ae735e659d685a56a5ad6c5b56e5be37, 0x5b5f4172e40b039bf8d8732144248c990e0ff838d7314583ee3b3511b0c0180886a2f8e93f8368f000158793f8c708a3b000f02f8148e80002d89038e585998799465c17f60181609836118561c5b, 0x35c9c3652f09e3c0017d2645b02c0e6fe36505351a48548cfb5cc5883e390005b02e385180e395895f5bf8da1605d705fd98799802e581609836118561e39214428ea3c5044c1254c61c0002c698f23c, 0x214424f6390005b02c0e5f5bf8d8738e1872d4c8148540e4993c0b925a398f63e48e3f064b14f05807cc561c0048d2d064264f20f214583ee3f0006f0a4c58f8002fa3d8f4008f06f0a4c58f4004b426, 0x2d62d8dca28e633488832613f3fca50280016c0b0397d6fe361cd87290a23a10f15069130b54cd50502165c239488981ecff29a3d028fb3101e0280016c0b0397d6fe361600a4200a0014b534a68f400, 0x1606d40e3f0000b1cca93fc5b0397d6fe362140a2607b27cf13eca1160f350cb28ac1f2d4d80ec2736a3d0013548898320c9058bf8e40017ca43c5870005b02c0e5f5bf8d8730285f284e843d161504c, 0x6fe361cd0f1a6392163f288a33c5169012c1ed213ee3d161282c89f83a3900093320ff8b63b9000016c0b0397d6fe361cc0a43c698e4854f5342a4ff8f52c24c9c3c4f04ba3f3ec372d4c9058bf8fc00, 0x4d026374d8799e70ddf02f80a0005b02c0e5f40a61d0f8e46f2c8291a4f66fe361ccf1285163ce408f47b1f2093f10325885164564d0b609a242c453890004ac26374d6799e77c23d0000a16c0b0397d, 0x29d28038001cc7742903314fc1d80b2ec5d179770393829c5b4140b000a52992a16c0019c684580e0020c0bcca02c0016c0b1cc0e5f5bf8d80a3d9873a10f8e4691bcb20a624288162d4c80e8983f085, 0x1443440439274e34007603800384520e4e04047627103038004c09b2710b028771cd0a02c9d03893261131e8bb8322b32c0b0013026c9c42c771cc0b2740e028ea1e938864714612f2ac0e0005b418a9, 0x1d40e0010a2700b32c761d1ed32c0002ccb0390a27c9b0e90b7b4e21d0533910a000751d90342c0002ccb039041d874408e00dd0a0005014434038e41d874389000dccb000770380e000730380e0000e, 0x3b0ee39cb80561b7bd4d208864990a000b739813188f3428002709e3f4c6268f3290a22600e35cb80645849d14220cb000fd31a1b49d220642935a3c0380002c0e02c000390a2783b32ce41503a38d02, 0x5dd7d4e04f61d2e4400f2b8ac20d4c49c1f35d870004f4b9442b987000960dce65f400075264848309d105dc0039cb8054623c930000541403a318fd410442789c0ecb438ccb4e21913a264b4ad42858, 0x27c9b1150361d773c8994e04d13d2e428001149b0ec516fc4f4e09628e24358b65dd770001a091208900026c9f4b86c135382589928d214ad4407423359bf0004514c3b14530160eb2dce607413188f1, 0x160b1330312d4c80de240000a824fc2589e215034f48807ce8318cc0e8592d516350186fc004912f4b8292b8bf4e01a08c93481870010a5dc3a411022790a000e4388535dc00428b33903b14d043f8c7, 0x8e42f0c4cc6fc58890002d4c825837508f20a43a31a390014f3d8b22fc58325f02d4c879c9627837379342c485075298d800890b22fc58324b53209627837364f02c4a124c274dd2006a240000a099bf, 0x8923f310582ca093f24086c3a26cb5358c989000028e82cc880a5369000089236028262c8bf160c93ed022d4c82143a38853304f40749a4a63f0000a4ad21214fc160c44089b320ff07a360000a89236, 0x27a39259381384f4be39000fd4083738844140b12789d318f08e4d986d22098295092f2804f4e239001020dce2140f0398e03f444150b12789d3190a02c3061c4f1a8274e0932812c892392e2390000a, 0x8fcf0180e9158b603c199053824d201a8234be390004e4bd422b64100044140542789d259381392f1a8ad8fc133a4568b0b63b00f065ef52888075298fc002e8c1158128b0f31823f000fd4083738844, 0x1643412215480828fc000dc4b4b5402aa410023f182420d09c2c01003e413c85312cba434598fc003e8c3066420023f434593a51013e3f0004b2b4e6440598fc003f4c64290227837388b11404438239, 0x5f4008e4c6428541417d3c0f10dc9861e41270cb03a0f32c004bd2e0a60f2fc6c08d40904001b5404b46a08cb061c00140548e4c642893284e93cc592610d5f46d03a0f304cb61d7d0023f8b241398f0, 0x6add78bc3c624a0284f34fc3d910003c641262410006d5010d1a8592e8242c0c30d24300052398f0164342e9871b5401a82430d87000523c0340e52f4b82983cd71b02350187000e93d059290e63cc52, 0x85155559585660a39c0a910b30c4170b4e81f8d71e09b6598865d8a28461630f33fd8d0cc47490d908a44001e65997f735ae66170739cf741d1749d3751d5695a669da86a5aa85155559585660a0c9d8, 0x559585660a222454f189209889140039c0a910c60b616799665fdcd6b9985c1ce73dd0745d274dd4754a124cf34f9d80f5d7914008599879970735ae5fd666398f641916499365195601816098361185, 0x84b2914751d061409047209e725251ae44000e702a44318fd0841785a146b97f5c1665555656159828ff914e87a83c7cdf47da45000e702a443182d3f616661e66b9705fd806058260d846161459955, 0x3f49f265363c93d0de452150d44a464906d3101c09cc19140020cba0741a35a46001354a42935cc106a45000e702a16599705fd986b9cd79a146f555701567055870d597120a715c671e44318fd0c42d, 0x3180b914fa4cd3c6242386e4737248001666b9558bd5691c00910e7028b54c850144b33e0f339154554a128c9a559469141930d898bcdb3701f4d42909942500991a92f914003cc9a28ca139c0a390b3, 0x8fccb4e0cb002393f4c6428cb14453398f016493280a1459101b5425f4b088c6a480cb0001908d205f4008e50a32cf95517d26987284cb002393190a61e434be410d2482612e0a60f35c6c08d4061c00, 0x42a3f32c442957d61ce63c85903ca04447d22887855262d87a32c005f4a5110530dc414d1261b49c24d244448b228ef61c002957d1053b5f4002a4e63c059142153c83e229114f0a45f400428c63f639, 0x3b63f001334550e44c561b0fa4b43408cb08fc0018d878fc6283c122dc59440e913d870023f3a4f316439136354890e2223f0003b13d434bcae8fc008997d61c00148533d0f30546283d7d002393f4c6, 0x32c6328a3f148533ce3f000cb2890a8e4633f4c68fc54140f124e424806a44059158eb8fc0042a3932c633f4c68fc9328242480f41a85144059158eb8fc0032ca22590a8e4633f4c64f21b83e3f22058, 0x10a318fd8e4cb61e3f5f57d0017d4e17d00063110a95f6414f06228a0f44415228e85f4002a44418e412a13e188a283d11048872de4100063905112589349a410008a3b4591f5104846d9040042a39, 0x1443b32d364fd7d068233652c0a57d000d730c2950d2c1a97d00019208b632c004280b318fd8e4cb18d875f4a506538258a28d83491439038d70380002e232c0b615910455161b46a280f10e6358da36, 0x4308261c00038990e97d3c8372cc9b27d364f4c108cd73582907122304005f40e2653d4d83a3c8533d09a28437148b326c9f5012c4302991a0f305241b027310c10000e0e8993a0b326c9f428a228cf4, 0x2cc9b27d0a908a50653835c1f3f122134292b17d4ac3738930160ed45c825f400064482accb2d91b1597d0000e0e8b326c9f428993a17d3c8530dcf42849a30642065871a8d73592e0a426508c100120, 0x2b8aa4b23f0000e26cc30e90a8d8482acb615910180f1148e23c0638d8000389b27d2c30c3a4284d2b12b0dce28d8f38e451158b68d8003cd1013e390006018d408d8004e1110f8842d987000c10383a, 0x8b0f120c52440e23c063914008fd7d0383a2cc9f904aa2ad365381503c1a8b0d920c3b2ea410023f5f40e0e8b326c9f4b0ae2b1364ac1503c3783d4038862904005f4c10383a2cc9b27cd761e3605536, 0x1a89f49c3a2cc993a1365101f220a32e0f21497d0000e0e8c18fd7d4e1110f8802122a394c10023f5f40e0e8b326c9f42a419152c2b84d2b1364ac0f0dd403c4e2144633cd7d000b3120aa2ad365380f, 0x55ee0000e0e8513e554555564289b304fa4806a58856582154415e2011133ca356145566150010a0389b304fa4806a27d270e8b33945646d1020111264a34d8f007c88148b88fc004280e26cc13e920, 0x5f4000389f26dee35cc149c3a2cd38444432248039ce8056150000e26cc14803a2cc235f511201ee8a9ee0000e0e8b326cc14802327d275f5382a53610d0a3e86a54c2d8fc517ccf97c5e7855ee44cb8, 0x10a0389b304fa4806a4417d2a91b27d274b91a2783b221262e94e2141d310b718c4b43615000e84d94407c88180b88b04d1591a7b8004280e26cc13e9201a83a2cc9f7b8d7854995f4294b83b268f4, 0x305273e9201a97d120aa7b9f10563603e2c3c45613615038004280e0e8b326c9f305273e9201a97d2a9ee54c487da0f35c0f8b1f5159f146e15134ac2e0f13d88879d4e530de074852dd0d0dc62311f1, 0x1646240d0a0000e0292c4b90e1203b3062c2d8ec15052429ed40465188f23040017d44180102d10a0012c1200e0290e304557bc5f00628304000290e468fa404831954e43c82304004280e27c9b0e8b3]
private def c_0_1 : List Nat := [0x38c5642800154823e8c10000e028c1134ac39d0a5f5ed404557bc5f00628004000386543d42154627b5ed0000e02851120ee4812b20c9e4917d0000e028e72e0ec144483b92b45c9e0dd2421934048b1, 0x39cee7b97d20d363f86515901004000292c134ee39cb88b1177b542048b11646238dee0006517d017b4000380a0049f2743948d2f8643b4697d3b118120010000a39cb8305ef19415428b91417d000e1, 0x165e745d0d2de0b230c833c394881c314081890e020003bc5945ced4345618e25149f10010f508f41562138103189ee0000a39cee4286543d42154623810a0000e0280113cad2ad204ac9d278374b04d, 0x280126c342712f2ad0a3b118134010000126c9c4bcad4b437274ab13d230d00e0280b4285413522439ee1960f40c1f020b9528824280014a213d0e90205f1590c0200014a213a4f9551502c0e07c1f1, 0xa2e065054e12e455428000380a004aa2b9184384e148394b0342712e13cad021ef3c8f4156213810318808000012b8392a92c2712e2b44f0d0520380a4384e02c6583d030540830134048080000e, 0x2a8ae4610e1390a7be0b1549e270e14adee12d0a0000e028082e0012a8ae4610e139ef154b0385ee0ddf512c533b8f482e0b001214ac9b5010d040863092a32c1f52e0b00012188c47d4003c8e0189ee, 0x308000d05114001039208883e40538260080000e0280b004ae2a84e460082e10a144343b92c4817d27c9d20d283092b5344b070b7360c41653038c010004e2b4ab4ae1f0d0c23202b308000200e02801, 0x144f9551555595d30cfa831790fa144e0a251d595611c33c8d204000380a144ee0d0e7004e3020c24e1110f88b204fa4906a020000203414450038a4260a2848f4404f2268a11546a0dd1249059218fb, 0x2690c480a10f93802000038653a0553d0011a4f94d8b4308982889a284f2449423f837218fb4986c0692e35827268003a001038551a46a18136308a2268f2449240dc59218fb3e4004e111228c200050, 0x7b0f00dc53261365092f090b437e4307cc44882642800478cf234f9000551a50f268000380a020ec00538444841e88d230fa480ee1a43b1151b3f86a204000380a39c01140510d0ee020653a0f420455, 0x380a39c81290a251cb805898020f655155558ec268b038579850f95615957d615889b2710a08c6f3692e090da0000e028083b0e7204a4268a251cf655155558b8058b05e6143e5585655f585622709b, 0x9837360370000a3e5584790f4d855209ec4ccf90006f8f8fc3742607134478003680e028e7204984b09c4b90a428003680e028e7204a2260083b0b84b12224d333c0530dcee20cfe90cfb3101c42800, 0x28b839c083d8ec551555588129098288163690a3e5e679df02c05543c6f8f83724ca18f5162785640c080000e028e720498428a4020ec368b83d95455556288163e5e679df02c05543e3e3a03a500f0, 0x304b90c6425e9010003e10d273e4001a46f404da000370d008148543c8390040e4803e4e0a026540098b13006c8f8fc48c1f2040002052398543c801038f017ca02c1384462a1f487308804a0370000e, 0x2650a0023e36a3d3680020408150523dc390040e0280b144343e5382889628d483d0a026513405238f8da8f501000080e452150010380b3c8370d081368f94e0a426523428a0204000294544d0142800, 0x368004048102054148f70e40e258da4291e280993952d304262e4b107c6c3f0da0000e02039150523dc81258da4280a288a3455013a0f4510c10eceb2d91e090c71a8593811e001208f419478004d923, 0x258934c0c05163e42881000be3021707d3c514000992d4846f070fc4c00036901020391500103938444431e8fc394b61be1e8a8c247800404080e4540040e36938444433f1271bca52118748ce58a880, 0x36800020392043435c0e83c6f150014e11110cf949ca521123394808a8800000e2060f1bc080e40126c34271230dcd94bcda259113087d8d4340012d1b027310da000080e4521500e205013689b478a2, 0x280b2060f1bc3435c80428da290a026513518c18d4b905e420657a0dc9628d2d499151b086158c44dcfe09c3b2d0340000e2060f1bc80428080e43435c52150f2258a33d1440ecd9091204ac1909cc0, 0x611854f488438160dc827593b35c930ec00618d10dc0005831438b302834000a405d0e2cc0a0380002c012d4a426417438c6028080000e0280102054148390d10e488434e0a4288f200400020391500e, 0x6a80e3a034288960510e84c0a2209b3f40e0000b004b50d1223a0f20ec800fc340000b004b52e00a220b33f42d26cd7200004880b004b5859667997f735ae66170739cf741d1749d3751d56018160983, 0x8289b270934112e5046a2000002c012d6167997f599cd661a5699a76a1a96aa146b9705555656159828a2258a30510e84d430289b27093411411a8340012202c012d6167997f599cd661a5699a76a1a9, 0x2c012d6167997f599cd661a5699a76a1a96aa146b97055556561598290e028804b1ab35c310be103589e4b86a40cce16018435143983b1283f3cc3b0010e0280b004b585a146b97f5c1665555656159, 0x719c76bdb16c9b36d1b56ddb8695a669da86a5aa60181609836118585155559585660a0ec162009b270934b9b9625c8620812680a724b83c0420fd3d038003f5041086a2fdc9204006acd72000048834, 0x4400859e65c198735ae5fd666bdb16c9b36d1b56ddb86e4110380002c012d4080389f274988ad0e4d40a318fd0b4883a042910bf02000039220d00b004b5859e65c1cd6b9985997f6f5c0705c3711c5, 0xec0002c012d42d05e16661e65c1cd6b97f5998e63d906459264d94654e80d08232d9665ca13d13e0f4340000b004b5859e65fd6673598695a669da86a5aa4f09328613498f44f814100f20d000910bf, 0x2762b3182d04417408fd02216851ae5fd7059955559585660a798341310f4b4491b03b88e3a2f8932843048144334090240002c012d616599e65fdcd6b9985c1ce73dd0745d274dd47543c4f1d724dd8, 0x6b9705fd806058260d846161459955559585660a318fd05c2d04409108813a037208c127104158d34541802400859e65fd6673598695a669da86a5aa84d260503f3c8c100088108e82040002c012d49f, 0x802c012d61679970661cd6b97f599af6c5b26cdb46d5b76e1806058260d846161455556561598289f2762b0240a2e037156376e63805cb91310a4b4421243b8e8090000b004b527c9d8ae16661e6, 0x829894f18820c340286f1551543c1805cd40d000318fd0c417208d9458180d000024fc0200b004b50b49b0dc6f130c63f4340b4008f12d3106c0dc00859e65fd6673598695a669da86a5aa35e130bc2d, 0x2d42d2583426c9935c310bc375086f130b30b4001246c2c4370002d2589e024fc0200b004b50d0a024cd70c42f3186f508491b0b10d0004a4fc85998799ae5c17f601816098361185851665555656159, 0x5a1695a96b5b16d5ba1455556561598280a5be2d2fc310bc16330f11b0a10d1031a8564403400224028b2824fc9021b0e89b2d5208b5f73242f058822f8d63c4962853d7ad3f10034000093f00802c01, 0x2589e4510d240345796001dc9325c824d6235cd00bc0700216851ae5fd7059955559585660a0283a1b2103642e0c018340d726d041a80744007000b23f240220464d83a00216799cd6b9985fd7059967, 0x4543400008130424282e000090200b004b5859e65fd6673598695a669da86a5aa3f02d910e7044f10282f2809384213160070b400859e65c1cd6b9985997f6f5c0705c3711c5719c785155559585660a, 0x695a669da86a5aa910e73c40a24e1084c5801c3a0002d0240b004b5859e65fd6673598695a669da86a5aa6b97060181609836118585155559585660a2001126c9c24c2e365893a018620553f50422056, 0x6a5aa0d02f0e896910e73c49384c076fc070000b004b50bc310202e300490fc3b4d096258000200b004b50c42f0e8370b8b33006f0ed422583a000490fd210ec0002c012d42f02408859e65fd6673598, 0x1c00509401bd041586a440090000b004b585998799ae5c17f6018160983611858516655556561598282d01ca026417624c66200a154e72e42e01c000b4090200b004b5859e65fd6673598695a669da8, 0x76ddc775de77de06f5c0705c3711c5719c7695a669da86a5aa60181609836118585155559585660a0200e01c98290a2058c52009b27093365897203006188795e4024372e0bf029f3724fd7a9e3209e1, 0x3a80b2d6167997f599cd661a5699a76a1a96a87a234082009d1fcd634c3002000004073a88c1e80b2d6167997f599cd661a5699a76a1a96a82f7de131f4080000b004b585966799cd5fdae66170765da, 0x2c012d616599705fd986b9cd79980695816998269d836a1846a5856a8073a8086ad861e8010000101cea02cb5020090bcd01f62b3589b020000200101cea02cb53447f238d73409c0c0d90240000407, 0x598bd4c41b3d4250005214c41038e31d47741ce41101b000761d105038005fc0902c0047ccf2408c4700900001660d50200000616325665c17f661ae735e67382573d257401b745d6749d574dd401c00, 0x6cb11d4761902e4ec610d0fa014002821e3c8440d00029ca84202e0000108c07320572348c5751b43c2403c152e93c3c4a7224a94150e5305a014b701400555565615a739d373dd2741d10b400004c8, 0x41cbb111771e8000052501cc81d43a4ec64049114f08d2305a2250e4542604d1937c231e800004c85943415d5d3e95f5916158c3a00001494c82ed111855d3850610c340000149407320dd08c052ed11, 0x49407320051e8a81f4bb24c751d82e0140006c80574e024c001cc7442577110800000129c07320572348c21d5d3e95f4196117163591654f0124510d0542637d1a0907d00001494073200e1e9051cc57, 0x3200537824258572348c574fa4411b04023374b904d3b3c0a72a0871054d43578010b80100000525320bb44493038961d47741d771109600001494b20e8434ed3c28896000a84dc931a0750b89300001, 0x4d88a26400004872a00732098378df08d4e2291b43d7403c1544c98000012a1244dc0732010395125749504c743102e1d4980000101cc8090df08c053940f43d36228960015d11c742d0050000149407, 0x1ccdd33c96000012892501cc808c99054c92e0cb309073f47525cc533c0046c8b23d375391904ca92dd4d124cb001742411b324004f113224c1001104dc8b30000378df08c9903c154f1132249e0010f, 0x555d5559585655a7502d010962ed1106c930900539434184753800400001444bb494c824c984ec3418475414930000e28c6428937414451ccf339054260000052501cc825898278c0040e54ecc157413, 0x4646e01400004fa879798500732010248de37cc703c1f1790f418901c11a014000040749425011ae6c1be6c5c06c9c16cdc26d1b66ddb86e55c4440537c24040c00100008c0f2640500001495d601cc8, 0x12d4847846d191e486490980004b1b8e024c005e61401c056e5b824ce52348c46c050015d4c55555958565b04e5b16ddb26d9b36d093000015e6143e80732005441375108f03c9137cdd3181d17505, 0x33c00004073212f24910510791f00f3acc614877384cf000933ea2c2609e4bc79440cf2549e0013b3c0531484b384ee434702161a488cf000fa24c981e1ef46d191e524219051d50b3847b25c4d4389e, 0x1f4b81f4002a8ab54c9e0000101cc80106b2a8ab3e979850052ec4824c9e878cf4b49151142040de37c1f418707d53501000004fa01cc827a1e24d79850cf2454450810248de37cc707d061c2184d494, 0x234fa5c95f58563591651f55154c99090de37cba0544a4f0e029c5a1e8b71e800004af01c0b02004279e8494257a5555595856496320573e97257d6158d645948c08cdf374b9091523004c04ce14ec5c, 0x4af01c0b020c8011e87e49e49425555e97e9567ed587f1597f5fe7fe0080a031ea05818bb4441b1f4e01d476190340b93b1e800186071f400004af01c0b020047a09e494257a55555958564c825857, 0x2cc101c632258000047a52933480073200f244dd2cc1c028713150e4b4941f4001e933480e63c88503d1837cdd0401d4dcfe13c793a434000012bcbb02cc8495110941b57155381561d5580d15909400, 0x86c861e117258000047a01cc824d4a4cd20380751d8e14184d1522a0d07d2589e1c4e413ccf3781044137074862dc340001c07e1b2dc788a4cf000011e933480073221e8c81f040de2780000407320df, 0x2222752e232780003c91318340000101cbb1e933480c8094930d053148e11d4771c14b2780f244c6094001e933481ef2584e878883b0b81e21b27800005ef1e94a4cd2001cc85dcf41c810248de2e924, 0x1388887825001ef33e322b8cf001201e13352d181f8883161e13977390b31b85333d4a33c000409231cda001ef4cd204109235632138ae3909e13d1846879354001d4705dd4b2785486cb8354003f4c6, 0x705c26c1b16c9b36d1b66ddb86e9bc1e15c444da2d0e4524e91dc7103c79418e3374fe4bc4d074271f5341f4001cc74390cf0000101cbb1e933480c8094731d061444347bcd51e0da33c751c17752d18, 0x5c95d7a1596c1be571b1701116c9c16cdc26d1b66ddb86e9bc1e07d1d8723e52f1c4ae0d0e252c9612c25001761e4f9000af0047a4813301cbb094508a80b3205133d727a0084c55555958575596f9c0, 0x480073200e528da31d1609c0f374fa000011e933480073211049010368de37cba1d80e0a44052cb1070960014b4184c1dc5c2e0c60a47d000012bc7a4cd2001c0b020c82ec25144504c62a55556560cf, 0xd0fd3194b4608107c5c2c8fa000010947a4cd2001cc815c8d2322a1f4fa249104580f0d0df3747109d25528a71f400004073207a094574cc8c8a87d234963e8a7494711c9043e800004252308d1e933, 0x38771cc5d36a2a3010a1308b3b0e34a8331f400004ae1312529c894154a3b8b81684a098b7428000053301cc852d011dc73419010000101cc83f4c6228298a84c2c8b817101000014cd2001cc81c4ae, 0x4414341cfb2348f4605c240815c62a450f638ceb2500240cf6000014cd2001cc82a4a70394a368c04fc8b3a5161285d23107168eb2dd7609cc73e800004251e933480073207d3e925404a9224a73f518, 0x1cc81c4f62053f424921787225896000b72c45a47000070de0401d4fd0b000010947a4cc0732101428422062a4608c204002e0b21710a0001c07cdd4040000533480913e92501c083200e528da2b46e, 0x1cc822ca80394a368c03a44a4702609cde258000047a4cd201f49109407320fa494712b8f62050b4703f25840478e91788d38d18170810000101cc8040da2e85e478000047a4cd201f491094fa494ae, 0x1c908258000047d0947a4cd2001cc804092368df4900f1c89949481000251e9334807d2054b258f6040de37c291f400004ae4949101cc84fc8a5c62a4584c235743b0f6000011e88152cae494254cd20, 0x258f603c343740a1dc731742741a2a52901108b820400005334821e2650f4945d2408c1c8ad460fe529171c05a23d085d8ec0fc42388f600001205371e9334807d8782501cc8378df03c1f2654b49470, 0x45c8f01472368e9454404701d048de01400004af01c0b020c8440053687401400004af2047d0947a4cd2001c0b020c837cdd0401d5282754cc0511250d0051cc96000011e9334807d8782501cc820537, 0x5d8e901cc81688e4547d244344b4730d8e01f400004083210f5085d23012318b33b11800c703147d0011945c8c1e80003c194d8250000101cc81e9204cc251f4812580f2650f49490231182b14f52942, 0x3f836259234d90925ded25800004073208143e2a0f0e01cc57319183b0971c0423f0960005d230b34603c1c0ec42042204000040501cc887819294df375250401a09c723f87a23c7d3a4bd13c7d00001, 0x22484460990001006937258000142537c100687d4dc7d00005094df1f4241f40000405094df374271e87d494872954c1f40000405094df040dd09c7a23c8e454e901cc81687d4ac722587d0000537c1a, 0x2709e2a8ab4bc9c00219028761b8e34b4512a89e42c0027c7e321ef1d89125ce33c4513e8004414317957048c72d06e470c40d8f6000014dd2453492265251c5091d87417900468ba2548e0d8e63b000, 0x320751d8e314cea83538225082a0a64989c0008e1ed112ecc4160b2270d63e89f320761b8e34ac511ace1160002c8c4028c63f61b86573065ef52d0b2a8ab3221c3e800028fa318fd865737bd0b32132, 0x4b4392a8390012b26cc63f4e4409f12790e4608252d3307cb80e45231462434f21640f3a4b018039000c4160b7028d6270c63f4194812608d2d3e8b51044b4e09c000751d8b238e1b101083e80027c7e, 0x3a8524e06e484404250807c39000c41d875348b75d089420a8299214184a15d1b340230a54b14800028391d4763e90438d210cc531286e384ea4e0575d0e5440920e400028b53213214c7f4462612e19, 0x450aa2514150c954904038c5e1d0ba328101fc0007d734d514250590005c1f90d464942a8ae5055745c5738571480c303d16254102e8c70f47249052000582dc0a3109c0e49f1f8c8348751d8b238c53, 0x10d464940a5351fc001f839274c8160b7028522ec5312def464972a8ae139413922a2447430c520007e348b70285c2c8521b8ac2b45941c7f25c9b38d09100520005e1d11b328aa03d4126c002dd0f, 0x4447f0000a3f4c62ca1b1fc292b138445742951b4184a1d0e31fc000e49d320582dc7e474d214938445742245c2c87f26d350a51b43c4a3e0e3551551d874558e1329585740f5654614800054944509b, 0x4ac9514800028582dc39274c8148fd16490221112ec5312d0d251353ccae1c09538d2f1c8390000a148fd31839274c8160b71fc592c85c1d5112ec5312d0d464942a84e504e48a874328590007f17070, 0x164002415745858000011f40501cc8258de37c2303c29064ec299251c45214800149184688d14800004fd01cc82408e8a9143d8a1880520e1350e41214800004fd01cc8286200e039071071d86e368c7, 0x103c07020c84610e15c8d231168a8da4b12b26c02168e0008000045201cc81c8ad1f4ae1c40502010069093f819318b30f04e2f4592452c4ac970e0f3438021708e3ace115c59000584608123516, 0x494a5210a61f407320de37c0f0a499461354880a2408e4251426c76048c416400164de008020000114807320722b47d2b871014df31cb403c1913cfd424bd0f4022408e55d0d45d162545736a0d40002, 0x2311303c00178832d0e50f452000012ad25210e544c475d0ba03c001f4520082408cdf00800004520140732002494a6210a5164104fc0f3742745c5a23c8e21d154d107484121dc94314020000101402, 0x2348c4951b2a80f0000f090050693700852538590647d37413148002348f4487d0000101cc85391b0643c174b3164000040732023118b92cc5d148000040201407320de37c23065360540f5385246c90, 0x3a1143f438048fc4b91c2543f311211b8520000101cc80080f4305723405211252311b2b91a170e11c5100694d1481942476381070fc52000dd2e413108f05003f1b90714800004020140f0905239484, 0x80f430844948c23407320576e40b0211b2b9415411a6e08e8d0524c55d55556561596c13a6c5b76c9b66cdb4148000040203d0c23405211252311b2b91a238073205c504714405738452378df05419, 0x4308432057494522b54f501b96e0591c88c1dc711f4e143c5a3807f069080fd4c064422e47d000de37c151fc005d45d1f4002bc0b021315755555958565b0519b1289b24e9b36ddb46d859000012bc05, 0x1c020140f4308432057494522b54f501b96e0591c88c170e11601a42508064422e458000010080f0150c21125148ad5000732072234de37cba31c15048191611c4249510121160002bc0101c020140f, 0x40203c0543084494522b54001cc81c88c23458378df2e8c70541206516471092544048458000011600203c0543084494522b54001cc81c88c2341a42419374b931813049162e09710922160002bc01, 0x161413c4ae1c07a1688e381151f4df2e8c7064365303b1010800800068133f8c42547d000af004070080503d0c210c815d25148ad53d406e5b8164722307d160ae1c10f3847f0690942019108b916000, 0x1000000407320231c4ae138fd5050e50e208a87e08c00004073200f1c94e4dc231c4ae138fd5050e8822a1f83b000b44244f1c54e03c00004af01407320026e40f4308415c8d494522b47253d406e059, 0x19d0e4d82909400004af014df06407008bb02cc80ec402d04f0f45308cf509523555468b0f1558831355846d41564781ad5f5896108c0000407008bb37c050643b320761d07208c258b0832e83d14ce0, 0x64b30f0543c410258f313c520010e39c4d1000000525444a50f8254240a1dce7420430ec001d8741a0e04fc4119d070940000407008bb014c8378df06423495112983e095091d87441ce0104230000a, 0x4dd248b03b14940434aa1214e3808214e111e47c4003b000741d89312c503885200013254c40ec0000407008bb014c808c1a0ec4002852424722594e2a8ae504230000101c022ecc8014230683b1000a, 0x1651845c7c3ed2b21434489ef0340d000821e5ef4b097164008b0827bc97160593c14012c5800013049372c84f1c0e94b079164001acab24ce146d191d4791f1001600000407008bb014c81d8741c896, 0x3c000042301c022ec053200d378df1fc194d93f03cae138761c852534e241d2407053310ba2547c4340d0000108c07008bb0140b020c80ecfe42419374c62cc3c1385416010258242b44f38ce91d470, 0x90001c84f2d00f0000108c07008bb014c80340a1dc7103cab2b47213cfe38c4d15118040ef464791f12b03400209234d8971e12c04000004073200d1c4731dc022ec055381937c968b0822e43c150e1, 0x49511298a50f866290a20942e4f4020000108c07008bb014c80341a378df1fc194d8aa1c44e09076148e241c532e883219170340003d361c4fd138ae2a9ef31cb45dc531b8f2048b78a4831e1104ac95, 0x424fd36d204b03d390b40e01d38d071d40700005010af55805000042bd550140000966858bc4c404000af004073200802c02599e6851e75e5f01cc740106b494a629509008000040732005008bb08c0d, 0x320731d1093f4500c8bb480570f5172d05a0750702c00004c81d0734cd0c0f457390bb1400800001858c81cc74424fd01c32020cf4cc3d01c00004c80c97133c78145182ec900200000801858c81cc74, 0x48133878ae52c1c529071b808000010140285809560c836cdc2c0c35755956e1e2a8712b8fd52c32070e25286e0200000801858c81cc74424dc01c0802ccf2cc3d0a5208780700001008db3700709a16, 0x34001e1ef46c91054ae5040b000010080849616320db370731d0fd424a8115072ec5a15ce62d8123040b11cc004cc70cc9549808000022d8db3712052971098904600b0000200616320db370081cc6b, 0x41d4c1b81a000010092561ca62943e02c1900002094b04247302c0000801858c801cb615cbb1cc74424fd36cdc33cb35dc4514c754940813c6e20d1002d2b034e64d0f2070153f0401ec0800013254c7, 0x3d204cc1a8791113807000010140285809560c857061564b05741a0000200408858c801cb615cbb1cc74424fd36c830644e4d81a0742303d1b03c0000801858c836cdc0741c1fc404d47e1c0fc08c00, 0x390b438c460e14c3f02609c894680f000a61141b02008000751d8e3150cf0210610c0800001008053fd2533cb030d5d5f17b85216370db025585655b87871388e41d8080000100a16320072d8572ec08, 0x8c13034c74983301c000040201e16320731d1091ad252a107020bb15cb603c471688b36cdc4353d0991a32490224462e535054230000100a16320731d10901c6b494a841c082ec572d88b1d4fd36cdc, 0x570c82a846444080285d3a0b9054294380800005008db37216025582c15d5655b570c3878aa444463f4b3245710a54724012438080000100a16320db1cc74424071ad252a0a641c082ec572d80f11cc0, 0xc8912cd4908c292494b31c1c0380e001475241308c0000405008db37216025582c15d5655b570c33200a1dc71419110700e528264608d3e51a31c2703c0000405008c336cdc85809560b05755956e1e, 0x4951108c842451716c8f5d80700001878c803d251c4fd0c8915c5491e024249181c92e1f80f000e44243d090000f8bb21118028903f57103c000040500a1602558320db370b030d5d5655b8780803cfd, 0x564c8038b32e40a174822ed181200f0000201cdb3701f5cd3551c12038000080101e16320db370712b8b307d734d54704808000050080185809560db370072c0c30200e5755956d5c8780f098292b8df, 0x3701205547094000140200616320072952503c7036cdc098b00f0095615d5655b30cdf2ccb908c0a17482244bb864481444013517048e33b9341c87c07524090000140200407295252c03c858095615d, 0x36cdc85809560b05755956cc301cc82943c4940803c261c02407cfc09548248340ec915c42331c724903d1f8ba1005e2ec08001044bc720ec00004c8028402ec5d5c5194bc8f1c8ef3f83d0d000008db, 0x85809560b05755956cc301cc803cdf08c24244771c506404254152f1b8924d1480480f000ab09d4a09400008c32c0b33183209000004020140885809560b05755901cc83701f039061c00f0000500801, 0x2a4a5858c80207436cdc52934484120353c4f81a444573008b2d8473a40e000050080101e1602558320db370b05755956d5c0200f49511308a9418751dd0509087038260a51902000004050080836cdc, 0x494a9038264d4125ce16320081d02e19911308874500f0000200407494a9858c80207436cdc038a80b80f1d429201352ec1221d0d0380000616320081d0072a02e1d4802ec8a21d1903c000040201d25, 0x858c80207301cdb37125294a9038b3318442ec8a15cb60c92049c468483825ce74d48e09919038000040201d252a4a502216320db3700e0994b4d5730480f4ec1a444c215e122d80e00001008dc36c07, 0x3a00f0000100807372163200815cb603c1f0386b1d0db0987045d0823c1a0f03d33c1a0000200408858c80386b430b61d0db4814a5d81d31c1a00001022163200e1ac7301cb33183c0c92003c0000402, 0x4214d1c0240000100a1603cbb03807068b6209ef320081d073370cf2cd7713c1f5cc750a50846c8308c000061603cbb020c81405133c1a0000100808858c80386b01cdc15cb603c1f0694b5cd180f090, 0x1c173318b41386b36c591f0f34641312ce60980046ce909c134d0250000100a1603cbb0382313807068b6208c80207436cdc14c4f46c833f9370910107cdf04d343986e1f0fb090000040e858c802074]
private def c_0_2 : List Nat := [0x209ef08c54090e31c17331825071354889701c0000801858c803cbb08c5402074090e31d4b40384e01c1a2d88236cfb09483098fe0940000801858c80207301c0f2ec0e068b6209ef3702315074090e3, 0x402858dc320081cc740386b03cbb068b601d204cc2386cd53190452c15248791363901c0000801022163200e1ac074cd20068b603cbb244787bc23000010081a2da1603cbb038c8020741cc0736cdc, 0x200f77025000252bc0e76c25000250101a768250002401dd90940008c04069d508c0008c2403dd408c0001dcd0900001c040200e03caf0682d08c0001de60680001d7f03c0001d980380001dae02000, 0x86440464fc1ec2d00001098077bc0a1cc5f102302917e09c000142682826000078502600008015590140003c0556005000250101a78025000250900777c25000250200f77825000252bc0e7742500025, 0x2cb015d1102c0000854140167dc2f4448e2f88d3b8530ec00004267bc270b43425d35100ae2b04d0a9193207b1d06b1c12b38c9813c2d000013f1221c02a32034000017bcfd318315cc15320292b070, 0x1099253a0440ecc815c09444a82893d02400004af009250641b02d7c140513dccf554c35ed5d55a14858dc36c095615956d5c444131788f424ed17409000ba3a57604d2a51c9104c0000402494b6, 0x10982d0241329015444b915c3b32009000010b413321f70c4b9140543c4e72808e444130002615c194453c2801300001008e814054024f139c0b321f70bc8e2f91114ca13cc090002615c614440b, 0x234d40885245858628603f89291cd649cbe0d4363b852000264cd3b26a101886342058000260c42d4cd3b0ec651a50846c6a148000c4c684097188fc0ec000985f31897245270b40000426320bb15c13, 0x2413149250bc317dd3e160ea284183523b15859358b43f83614800626168e9666ba2f55556164000993e4d484238874f0e7181083f8374d1212545800001098af01c024958b059f70c42f4448e21c84, 0x88833fc6b185331780000850150bf174000b11b440ae13818468ea238520000904df70c4520a935058ea2348e3511a0b0090000109802024130bc317dd25148223523b158d631c7c14800004af09802, 0xac670002602427174671591b3bc4f19c0000801174b4335771444f1d4bf3fc4d1154d19c002348e34c5e00026008300b05e2e4e80ac1746c8d158ea09ce4144532f82c000010982c1488d174ea06137, 0x19c714d63409cea15c8d3fe312102b52d1b2ac6700027174b33b42b12d1909c002b8ac4647100026004020242c178673a86835056338c71cc7c1e4ff3581e0a12119c000ac1743c680000909c5d19cb3, 0x4646c4463405ca04d4118c4498ec5916400004230091943c6749409234848c51b75c2148c721b13c878d7760bf0e0493b46c000020989735cc5244651b13341c6a2a1091b0004d52225c720002600409, 0x142616467494091dd11234848c5d74f0215947a591631f4bf579601fc000984c8cce83f4911f400008d7760bf130ed12435484d60787a000021b01113077000b93a0171b000004af0082619d250250f, 0x2fc5900001008230985919d250247f8d11115c8d2123175c211e880132333a0ed204fd12497434c518907078a8310861e8000d8944a4860008d230ef204000082601cbf2e17e5c40a3f4800000108c02, 0x2e0b21e80a238d74446c19832198003f4c6084a5320bb198751113c388a0284533d0660002603caf2e0b21ec06310fb0787a000010980219d25024591e93548a344448d2123152c211a4fd1c8e884838, 0x780000405098021fc0f0380919d25165221e935078872a1111b0a40e0800d4be57846581f252d627cc5b031760300000826360d60863b3f53f0281834c80000070101a79c7f000020045919d25024bf, 0x34d1a0886d3f8f90cdc83bdc9118720005b2bc1a71c5b0005b090077185b0005b038087145b0005b0100e7105b0005b0900f70c5b0005b2bc0f7045b0005b0101a7005b00007021bd16c00488720e0e8, 0x210870c0228cd07160fd25cd73147d1893b030000042616467494094d5221e80c078720c05e444a42893d084a531a33030001c87f1c8004a0d80847f000050980216c7a2507b0d5342f8b15796058a3b, 0x24d707a1e17c91084c60780000826004674940935e3b488c51980c43c59079111788421c304f13b0dc651894c3302107800290174f0d4298184f81e00001098020305919d250244c2e4e81b0214445e, 0x4944d1b93548534250090000102467494591980c43c1e0dc970e06c4445e0c0221600c00001098660310f164674940948c21294c617d3c4cca4195112345e46c221a9080dc0000402098660310f19d25, 0x320741cc09174cf5dc531444f1d46e3b4bf3144d0310e2147b4840c000261b8741cc974100c2151a1e47c8740c001214d094030000040209809030c804c731d05d3917714c511d4be2fcfc420cd1141d, 0x1d5073ed775cc7b138d2464ad12d433980d03400098401d0392b44b1b8ac50cfb2c47b034e60e4004847b8d51938c4e14ced0e40000426100c8070851c635078390dc001ac615041e000010980204def, 0x2e44e150503207386c971ac7440ce314c4f2f91b0481c1e5344b0ac0dc00004263207386def1ac741000d0dcae2b07113470214e340d2113c7c46c0d0012c504910dc0000426101ef320741cc370e470, 0x405024c804c7315c0c49419444a929c0d41c0c00001494c81d4761903a0b93b03400004263207304c091adef0321b0341525cb9140371c0754b0cc244123c14012c0c000010980204c0c7bc0903415, 0x4cd7e1a4be48d4c0e0493150e1943700007098020300922420234d3088302e08415ca72a4e82041217d335f93b1a4be32d4c1282e000263f507424124546018d3b048000089735cc5244624ec1200026, 0x2290112804c48d4c0e04935e3a0c83a000010980903125080a72a51115c8d2108934c220b83741d090493d458630e4000980c0242034c220c0a72a4374589a48133248603f83700007098022e05f, 0xe400004260080e0100c025252a4a7080391b04543d3d288a3044774fd164382215a3b028c72d0d73f40300c00004020980f2bc0c0e46c02525080a72a4a405c110e90e028fd41c3835cc58ec068c445, 0x9809030202e0430e4a72a4ea15c8d2102e34c3708812048000240c080a72a4037bd0f3a13d2b82b0e50e288ea234d38c4520e40009802024a929d3d3a0037bc0c0800a224fd3a8a228c11458388ecd7, 0x1d4cd024000980f2bc03030092a4a7080120288941c113a84309cb20180600002098092a412028fd0e40c080a700c6c290a00e811504382a8ab35d1b8ec11000390240c080a72a4121b0a40e90e04800, 0x66406000020980103003018ff1cc7415c09840310bc752e4113a850150be38c5300c000982a0581e0440000426018ff15c741cc03030093a868338300b0d20240000426018ff1d07300c0c174275dc2c, 0x2cc501504e2f84b14c093fc441054c03000098741d4e3024000180f069a001800018240219f01800018040219e018000181a0399d018000180703d9c01800018242bd9b01800018042bd9a0180001c0e, 0x1e04d410d51e492056390700009801008031548c444ea030c81b86b1d0501504e024532f812209204cc7831904354151e4928e4090002600c8c3a911154fd531360703425c7e1001200002006100c42f, 0x2f8530400000c78480104b0401f810000010980200c8c444553a80c3206b1d06e024cf14c5113cbe070fd424121e0ae4812c20c7e468090002600403230ea15511030c833c512cc6b1d08207d204cd4b, 0x1500c0005b009c8724f05004b030000042600c55231113a80c320741ac095dc5015010209204cc7831904354151e4928e409000010980200c8c3a9111540c3207402577138541406b3f4102b070048e3, 0x300c00001045250300c0000c0800c000260c4731d21033875089080300016c0109802014617207400c5503125065cc06d3372dca8e8f0034a25dcf1150050005b00826185c81d06b7240c288643c577, 0x4cea024fd318820853c3fc61024000080600c78034d702400004060082600c5569009030ff3220e0c42f058b331878684d603527209a3299a24253e4a4be158180d8ba018000e07e39c0d0000901413, 0x100680f69c1000010090046981000007040100019869410000010980200c55024b34d4062093c030213201333c0b134512fc0d000010980600c8c494ff1c0612c8ea1340c000010980600c552305d, 0x402018031540d3f47835c7e2e1ac024b34d48c4f1206b40c02cc80451105ca14f8a84f526050352f80b000ae101363a8a0044000980b1ac0b0001003c1a6a81000010090046a4100001001c0e6a010, 0x2b8b34802b320131d0cf4244f20d1a02c0009802018031548c4d4092cc0d3f47835c7e02cae1013604cea05c09000020980102c031540d3f4061e0d71f88c49511299094f874158c834c1802c0004026, 0x1803230b8030ae2b04d3a8a4289420300000426018b8030030240b2085552c6b2acff4694d08456088ce030000042600c0902c82320131ac4d52c0c000020042601803154fd1e0d71f8972e1360e0aa, 0x4940615482085d72ccc61e0d7760382fc0d000013201301405000260040900c5502c820300d52d221ac7e3fcc831821030000940200c0b209e10188c2b8ac034ea134bf121e203400290a25080d00009, 0x220ff2e0741ac42391204cc78185043a8792484f440090000100c8c0240c49511290a20353d014a8014000980200c8c031110140929006154fd4253f1e056060d734c7e014000980108c0200c8c44405, 0x801018031548c3f47835c7e2e0382cc0c4940b438402b8133a93605c0b000100980200c550187835c7e2e0382cdac0148c29c432992604cea6b43505cbe3c81403000004260140600c55230822a40d, 0x6cc09000092bc1a6c809000090100f6c40900007021af0240000c056f00600003008b60140000c0500c00004260088c15406014093f40b1e10935c741587e3fcc834cb810c383a8b305c184fc0500026, 0xf8ea02c208402f4f86d3403b21d34024000180300891344d7224974f80b00006280a14fc0900006024026ec06000092bc1a6e009000090900e6dc0900009020076d40900009038246d009000090100f, 0x2c082bdfc02c0002c24011fb02c0001c1a7e00b00026004093fc731d1090240000c260040201809181090287317cd13213608069421181bc0900006098010140200c094dd3f17cfd424911d06a32120, 0x680e614080000b2bc08610080000b0680e60c0b0000b01c0f6080b0000b2bc086040b0000703d8002c000100706a010100002c24012000100002c082bdff02c0002c0f039fe02c0002c0f039fd02c00, 0x8118d8143c820b3144ea02c90238e8341171c4ed0a1738b90a020000100500426008033fc73025251ae048143c2cc743451807c704200b00008008036300800006098086280800003020026200800008, 0x240b32021295d72800701c0001c265f9d817c91318070002309426014030080602408295e1789d7760a91d06b184fe4211130892172124f8d10b41502c0000426010080140201803025253fc731ac61, 0x494ff1ac0800023094010180300805024082a4a575de1761e202cc808407030a14dd3e11c163d0d10c80a318070002500826018050200902ca57d9f401dea229e1788c23a8480300008c020040601408, 0x1a446028310a4c8468cf11c0900005444ea1200b000060040708c260140300861280a13fcc82982275dd8025441a446028f4084310ccfd344d91f809000052ccc60c80a000260146a11cb40240000426, 0x3fc0a0000401ca60240001005814040000800804810040000208c070180500426020a6025d7849d82805f2440b028fd22c215d8c8410740200000c0208c0701801098050240b240d1299d77608b22a1e, 0xfc0500005018ea0140002806098610180003405140050000402cfd038000240c2d0090000a098740240002401494010000d014040f0040000a0980c33c0d00004014070f40c0000a0987302c0002401, 0x4020100b41c010000201c09074020000500c0234002000060040a1b801000050200345c060000800c0b0100c0040901c0e0340a0148e1688f461073b87007438470fc]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2
private theorem chk_0 : checkSymLeaf 746529 2038432 autsM_0 autsA_0 autsB_0 specs_0 [] 10 10 1023 63 1157 77 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 2038432 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[5,3,6,1,4,0,2]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 235168) = true := by decide
private def ptags_1 : List Nat := [0x5e471000564710005e27101803a18b, 0x568710005e6710005a671000526710, 0x5e481000564810005e2810005a2810, 0x568810005e6810005a681000526810, 0x5e491000564910005e2910005a2910, 0x568910005e6910005a691000526910, 0x5e461800564618005e2618005a2618, 0x568618005e6618005a661800526618, 0x5e481800564818005e2818005a2818, 0x568818005e6818005a681800526818, 0x5e491800564918005e2918005a2918, 0x568918005e6918005a691800526918, 0x5e452000564520005e2520005a2520, 0x568520005e6520005a652000526520, 0x5e472000564720005e2720005a2720, 0x568720005e6720005a672000526720, 0x5e492000564920005e2920005a2920, 0x568920005e6920005a692000526920, 0x5e462800564628005e2628005a2628, 0x568628005e6628005a662800526628, 0x5e482800564828005e2828005a2828, 0x568828005e6828005a682800526828, 0x5e473000564730005e2730005a2730, 0x568730005e6730005a673000526730, 0xa906201099062010910620108906201, 0x9146201089462010b9062010b106201, 0xb1462010a9462010a14620109946201, 0xa44620109c46201094462010b946201, 0x91882010bd062010b4862010ac46201, 0xb9882010b1882010a98820109988201, 0xbd882010bd482010bd082010b488201, 0xac4a2010a44a20109c4a2010944a201, 0xbd0a2010b50a2010b48a20109c8a201, 0x9c4c2010944c2010bd8a2010b54a201, 0xbd4c2010bd0c2010ac4c2010a44c201, 0xbda82010ace22010a4a220109ca2201, 0xbd083010b48830109c883010bdaa201, 0x99ca301091ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0x944e3010bd8a3010bd4a3010bd0a301, 0x9c8e3010ac4e3010a44e30109c4e301, 0xbd4e3010b54e3010bd0e3010b48e301, 0xace23010a4a230109ca23010bd8e301, 0x9a0c4010920c4010bdaa3010bda8301, 0xb48c4010ba0c4010b20c4010aa0c401, 0x9c904010bd8c4010bd4c4010accc401, 0xbd504010bd104010acd04010b490401, 0xbdaa4010bda84010b5244010bd90401, 0xa24e50109a4e5010924e50108a4e501, 0xb48e5010ba4e5010b24e5010aa4e501, 0x9c52501094525010bd4e5010b54e501, 0xb49250109c925010ac525010a452501, 0xbd925010bd525010b5525010bd12501, 0xb5245010ace25010a4a250109ca2501, 0x925060108a506010bdaa5010bda8501, 0xb2506010aa506010a25060109a50601, 0xa45060109c50601094506010ba50601, 0x94526010b49060109c906010ac50601, 0x9c926010ac526010a45260109c52601, 0xbd126010b5126010acd26010b492601, 0x9ca26010bd926010bd526010b552601, 0xbda86010b5246010ace26010a4a2601, 0x9a507010925070108a507010bdaa601, 0xba507010b2507010aa507010a250701, 0xb49070109c907010ac5070109c50701, 0xa4527010bd507010bd107010acd0701, 0xbd127010acd27010b49270109c92701, 0xa4a270109ca27010bd927010bd52701, 0xbdaa7010bda87010b5247010ace2701, 0xac528010a45280109c5280109452801, 0xacd28010b4928010a49280109c92801, 0xace28010a4a280109ca28010bd92801, 0x9ca29010bdaa8010bda88010b524801, 0xbda89010b5249010ace29010a4a2901, 0x240000000c000000040bdaa901, 0x6c0000005c0000004400000034, 0xb40000009c0000009400000084, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x204000001f4000001dc000001d4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x69c0000068400000674000005e4, 0x78400000774000006c4000006bc, 0x894000007bc000007ac00000794, 0x8b4000008ac000008a40000089c, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0x9a4000009940000092c0000091c, 0x9e4000009cc000009b4000009ac, 0xa4400000a2c00000a1c000009fc, 0xabc00000ab400000aa400000a54, 0xaec00000adc00000acc00000ac4, 0xb2c00000b1400000b0400000af4, 0xbcc00000bc400000bb400000b34, 0xc1400000c0400000bec00000bd4, 0xce400000cd400000c2c00000c1c, 0xd1400000d0c00000cfc00000cec, 0xd7c00000d6400000d4400000d2c, 0xdec00000de400000dd400000d84, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c, 0xf3400000f1c00000f0c00000f04, 0xf6400000f5400000f4c00000f3c, 0xfa400000f9c00000f8400000f7c, 0xfd400000fcc00000fbc00000fac]
private def c_1_0 : List Nat := [0xdb000c36fa652e20082ebe03c5e53a95364996bd6561b9bce2733a9ecfe5842783c831b50036e812c00186572c95800c34ab7e6a5442a4800c232638ea540095524c2610000ade02, 0x184743fb798cea8d4787f6bb9210be4d24dd6ec008d4784f7400308f03e3ab7d32977b7089f6db7dcaac301d786e4003cdc2e372000182dfdb80009c48b8db800c222be602fb7f, 0xa68e4454e3bc1a9e5e06ba56047df000c34963c00654b33d304439c3994ef880cef40149ddef7760030a351fbc63c0064673f088af208f02f7a003090b782f2398f78009249b75bc, 0x5ee117c0aa8a4c18181c6100030eec0b498981b7a42cdefac9bfce4214415930606071de800c2061c9dcbc5974d81b61517d8a4aaa166fc0061a4eec0b13036f485a3a599d83a4, 0x882d2270c244a61bc2030382cfc5a0011a8f01f08005c5a3d0765f88ad00061194a98f102e0f169c1001866c677c3e56e329531d4510100f146b42df0000e1801737c0094ca0617c, 0x4b0985cfce20025328245b8013633c0226c78614894486dd82530db1d96cf69b570d1a6f4470ad81fb6930cc97065bada00030382cfce1800c33633f0382c05fac8ef379c4e6753b, 0xd89d55b700186994b9bce2733a9dab14603439bb7db7b6800c28a38882f8f520ef836b449aa84e1e6ea4c0136339dd65c0e0afd80b4b696addc407059bafc2fad0013637a203e5f, 0x9bce2733a9deec0aa28410a203c1fa4edbb7dc97c30e1783f43a0d552e048930018693bb02ef475101e42084a2a652e6f389ccea76931fedcbef2103d43662556e772007a3d9bbbe, 0x33aa959c00aa24e020184a5d641e0000c23194105b725750add61bdcbd0645259c009e5f4c70000d96d14372000b5b65328560c02a70b68026c16940545a70b6800c3bd1d526994b, 0x70869260030d277605de8ea1042880f2994b1f81e6f389ccea76930adb781287ea44f265170342003552e3822470a4c00b08297f820030d6eda67189b3802e940b42a70e0000c35b, 0xa65369d5aacd42a553b881626062c8e4ef59001846549469faaa372b8d0a8b8b8800c293a48e87f70b88c8da0746a3cc6750217f6b080018693bb02ef4757ba652e104249caf6d2d, 0xdad58006149d26109c800ca9756a655eb159ad23cfc881b93cc7bb0417628f82f5580113531783af8dd800c30002c4e18061c854ca772f3a5ba2907ca52218ad000c2934e0ca934b, 0x60d369d4fb058acd67b45aea352aa66f3b9ecfe83428dd1556d9ba75b38975700186ac42a48ea117b60beafd85bfe070583c2420006149d26ac67194a98e6d1f81cc67546a3cbe04, 0x98bd9d21592ba99a44284c99c803104eb0007e30c1a579103a105636558016110c200061a4a4eac4284270654b60d369d4fab81626061c9dcbce90a91dfab006a4c0061d199f494b, 0x30d26af4ba619ec16195cba5f3098a4eac1592ba99b596bb54a034453ae6413315580061a4d5d2667b05582acd7552e983a1b93561582bc02b20030d26af4ba619ec16195cba5f30, 0x940a4821632d600061a499ec161a5d307493abd598e9cac08ab2157e30e480d220b24462071582886ab000c349a5d30cf60b0cae5d2f984c64aea669109b326b988a08a7584eb200, 0xa810aa4c78054ee3587e30caf0d00186926749d58850d3f30eb10d001869267b0586974c1d55885001131d26372bac1f84fac23cc759168614d0d0443400f09407452adac800c215, 0x9d60400619cdf80061868c927492131e557b87d66763c9d4e6b5379c56800c7ac3f2b4e1df068e86d0256801b6079b6b40087c478559001846556001852749a599e983aa6d3a1b4f, 0x11c5e922380293a3ab4de717ec0cee792ac14f93940a169a8983d46ab09aed7e9c882cd66b00062a2eb00185d869c012492e691a8e0ae140061d66100061d3e0c00611d6080061, 0xaa480149de436b52d95a4c882c312a88e147e2484e92004f67f3d00436ac93a4d6b37a3d6673492ac16953983116a35584d6ebf4e44161882847de24ab4007e4981a13912441c92, 0x88d65423cd81b76afc13b877c1f7a248016de0244f203da80008872e6f8b60f7b3e5f81eb6f00cbb000184853f00436b52d95d266f38bf606ad2c9ecab04924e2480149de24a4925, 0x5107464007d8111c8d07c657015938588c79da8003add1289c1d22ad001254949d2e5b2b38226acc74743e22a10200c3a6d38ede1a0030d312600a4a4e1b56ad4b656929fb1e550f, 0x30a29e4fb039e078321d5007e900746d724119000300d8d0fc011f7283450701d000c23ab7d3296326e3ef7c3cda9b4b9198f2e0443f9ba8623382df0a728c9d00e768e7b05410f0, 0x9b0785c88940545a701e001595b449c120207b0e9304e26a0c740003978bb131d0029293a5cb657379c5fb033d491c1135663a3a1a0736a42b4aa56081ec8a2fb85e424098c86400, 0x9c61ee975bb5de7379021b4441a708c80061bc4e40061b9ce001379c4dc0061c54340061c58fc014949d2d252d44cace032441bc3a3200525274b96cad2432b6f00ca771d0f06400, 0x39801215a3983a3c2154abb877c3980200228fc78aa270726172069d43ab4009ccea1d4d00184833a001847339001869b38004fe92924724ee14bab31c653bc66047f7e86cdee589, 0x2a2e468008019ec1611142152ad32abaa620e1bd8fc4dad0015aaebe54c0150a9d4aa00030d4aa4009f8cb054d8031d2549951fcce8eb8d5468545c9cc1f1e1108552ad32abb877c, 0x33e91839bce8d33e37d0e899c80099cc0061d00dc0061cf0d00092a4cfc652ac152cfec7804e29c73a822468d51b95c9ab019002933f194ab04923fd369738a71cea089ad4018e34, 0xa48cb369247227599c1a4ab05a14e6883414458dc01491968f379ccee906837cf8d001491968f36924752cce7f60ce33ba4a70d29f9f448df43a23994114eb099cc01494923865a3, 0x308c4880039d5a9232cda491c342222b599c95608289c46068680039d5a9232cda491c13933af599c95608889c1611c8800398ca92924749745a11a6b0e0f6758c03aac1a000e756, 0x191ceac371a22f72843511c412d964ae6eacbf077028874cf42f2a19000e7561924a9234286e48f2d964ace137105f9589ec08767ae9950bd1600399129232d1eb093a4591448e00, 0xc8a1b9101ada64409afd8125241ac003296caf347063b6d08d968910a2bf602c89126758b48e730056d546f5606c0ef44c1388e00a556f0c021a31c6e001914894b31a0029292, 0x2fb0c9a4f423641a562748964e018904cedb1121000785983d24006ebf0be073c230007833071160063cb6579a471c0e66b7b229d64d0e84cd298564900e8b3980120700b0c24e8b, 0x3322cdd61114881c21391c800612d21d188e06a100e0f61c2644bb07158d8821313148d96d0709638453012a3915c4a16089f80118840203d665a2e21d080030a30f0662d171eaf4, 0x68c4fe3100185875b494fc1a553fa0d7a3918b21b24c64000aa0d0715906830018612c3add8125225d838ac6c1329210ac0d8aded299313c82d96d300713f002311c0d2d5810f3f, 0x819ac0032dc9117ac05f941a6489290d7224312acd66b000cb348a758624a13dd21cdc8b0e0ac62f9560f3816d32a10006146248b55b392100e0f61c2428c87abd09a4f6c95a44bd, 0x18a63802e4b1ac0032359998f2d95b6f724428a597ec0595b88e1e173a50800191cd8f2ccd4b65737bf6067adb426e488515fb017a6b689224c1546a20de1d0f89d56993c090ba04, 0x55a100013421b9382c4200334f6453ace72509a10dc9c163200032dd04d0e6e458c42e8400060e01d182b0e600194b3352d95cdefd819eb1ce66b33211ec8a758624b2868ee89a07, 0x1aad08840017038a842000652ccd4b65737bf6067a6b646e488bf602124d4992ba2acac168bd3a9e281ac00200daaeac009f9b4582f5552400140ba367e00646689125421c4402b, 0xf9995a14174a59000423af346f56082ac707a13d30052fc4e18a6dfa7800eb93669089d37ab02a20382100032169c02a8d4407cccad0a0ba529d003ae4d9ac2ba2ac4c561c5842d, 0xdd0f1d24f0f87586700297d4c3c003a2dbc0329dc783c0066a4ceb424953cc842001901d443a2536de00b8cac8000c85f3f333a0003255b22ac1c45ab92a94175ba7ec8000c90ef4, 0x7c074baa2950e56e9e0029f85122e82112840006114711806d566b000ca599a96cae6f7ec0cf5b7643594966841e1bd54ac15c924a15181c07800cd0f24925169c02a18478f0019a, 0x35c99d61546a20de2d55a2c36844e87d5a2e0f380a2d06912c7800193e1661e290315afb178118e9d004b6566f16a211e8d7427652e11714818ad6389c090342279080030cd8ce5e, 0x8c64509944ee5b2f9853b21b71f8b8b554ac11a740028561c44a108f23816db0066956700ac5c1a108f1c446c8002351e0bcca9c0061caa740061c92100032cd4b5b72b1e225d4f5, 0xc8799ad1e6e4c9dce6934b83d46ab09add7e9d4e7859948449c9fb4de4c8472342af0689413a00d883009b2d9a5f684b57b20005a2506938a700498799a9bdfb033b9e4fa818f, 0x463842f25784a02cc8dca7df22e0caa9582b6400064b33c0551c0c4901c09037080064b33c274799ad194b49a67d60f51aac26bb5fa7dd24a2d1e0b830a96d41321a60022124eec8, 0xd56135dafd38b0dd4564000649d1e66b467859b4d90e99bdfb033b9e4fa80f08ac7b74924e8001824373c001a4113a40032599e13b9a4e3211bba06011f6c8000c938784e8f33492, 0x25a74003ccd68ccfa4a5b06714ea7d82c566b3da2d76ca8d4aa95540228969d0066b363c4e929909c2d6727737c0df878001e274959ad186a6f7ec0cee785a9f31e8142d351307a8, 0xf3349d3ed2d8338a753d0e804512d9c001e6693a7da5b06714ea7a1dd6ce25b20003ccd68ccfa4a5b06714ea7d82c566b3da2d7a5c1ea75784d6ebf4f51a9552ab6c4e84dd6ce, 0x602c06c62000c878c16466b4667d252e714ea7e9707a9d5e135bafd3a74c443604e50e8eb055ce45c892940b08523fc5c720027478c1cd68ccfa4a5ce29d4f95cba5f309898a64d3, 0xd4eaf09add7e9eae0504189ec4d66261d01d940b95ae90faccc400190f3349d473219c1866d2d8338a753dd47d43e8ccfa4d2e0f53abc26b75fa7ab92f72d7652689a2b311c88692, 0xc9919ad18f0cfa460d2e714ea7e9707a9d5e135bafd3b4c86c04ea399c18751f50f57313f41a1058ae897b91b35c6c00190f3349d473219c1866d2d8338a753dd5a333e934b83, 0x1905c62620044e28082680251290c0f0019a1b0d80032d18f2966760d5f4938d2d3b074fd4eaf09add7e9d3a8e439f590ce0c3a99ad3218d898b3492d9d24b4ab5c404d4a2c06a36, 0x608006c3295df4552d4ea709580292cd600030dfd3a00190d9813aa552cce939cbfd8c4d479ece54d8985c0afc619593400190d8c431ac1c80036190f05466269891a040a4289a00, 0x479ec2e643b28840c87abc01e1b8c9b828c8000d864c09d26888c69cdbe6f7ec0cecf6643b23d38c1028f944c81003ca4e45d36d7400192f20c28640021f112db05eac10018040a6, 0x1a6e5a8f7150653e3f000d8647b604e93444634e6de8f3031e01282903c2b1e7e1501806411800036191d9813a4d1118d39b7a3ef6b09bdfb033b5d3200b0f88980b6f530000656f, 0x16071a0b625980003203a321e922e3200061aeae80036b7cef037e9b8a93e1910b813e0030d78c000190d9813a4d1118d39b7a3cec7b3001e1f110216d0f3bc66047f7e86cdf1387, 0x45acd24b68f06de0955d0006c32604e93444634e6de8d1f8f0c0521a2cd788726041046891019160e0bbf0c0001b0c934c09d1118d39b7d7cc08d1f8f1b49fae21d746e4585d909c, 0x8d2ed2a485d000c8760da54003619302743f1e26888c69cdbef68d306013b7d9b9bafd819da1d1617642e838954e18000361930274c69cdbd0e8d2607104950306d86f627a540032, 0x2627054aa559b83e2501bba34711810800ba59c65f6dc2d9a19e033b229944a4e06954ab3887c4aee8d0c0d0006b200aa385db2800b38cbedb85b0e27098cf27bb9ec4a6b1f4aa03, 0x341beb2882f2e829276806096f134000646d3c07d7400193698c684322c0ca08880cd0001e5bd8c170a3224ed00c12de2df7b14cbc42889a000617df09b85b0bc92324207acd7468, 0xc86cc09d0fc789a2231a7393b79a276844fe071f7ec84dcd000190d9809a22369b2609d0fc78c69cdbe5b2b9bdfb033d343d4a0b10802e3edca0852866da28b0d0006d0f2dec6, 0x2231a726836cb6576fb01807e3cb1d96cf69b55b10814099e0cc8b552803ee8dc221bb1f06ac40036191a07ec04d11275276806098d25b12d08001b64edf3b420d3038fbf6426e6d, 0x3828c601b5abc4bc68000c8160c5e180019a09048003619302749a2231a736f1f8f0c06836cb65737bf6067ab1a094a86bca282d74146e2107e0019199162c6e2e8003619269813a, 0xa581888d04292d0800190d9813a1f8491c1493981f603021a2293949dee96b0224dce0a355342fc30c0b4a764b44bd83a68000c86cc09d0fc248e0a49c06048a4e5277b88d2d603e, 0x40354a64b000d9d93a76ce4bc93bdb0e96b027aa93884428005e1f76210010a84978d000190d87e1247051813a3423cec174230a15092581900852212c003647ce8085b8a4e52711, 0x959ccc800190d87ec09d12cf066481ec553633cdd1c44bf31b03399d94c0d0f8880c96009b1bd101f298006c321fb0274124705096dc76830c0b35e23cc8230bbb0d00442b18884e, 0x9ee8ec8018941c2892d008003619302744b948fcf0663d992734d63168895bb019d1d610988a14bcdf02db864000d8647b3c302744b94ca07f6f49a3a961322341a86d264b512f4, 0x8cbedb85b29130ceb67908876b83408636b9231a0009656ab88c30939a001197df09b85b2e0116c8e1d85571270b118f250000d86464604e89729940fd8d0e2200a967f4724c090a, 0x9d0fc97293200a736f49a3a96446a1b65b2b385f0e2a33004ca002003edb85059c00b850003ef840f8f1418e523419ceccb112a61c2928000c2cba599e98221ca5842298d9d8011e, 0x4b4016426290323c13000fc08078792c00c780148180f8f0fc0036010c9274b96cae7444b74a25213479c460704a288d6057a2843e130035253281e04d12d039931e813000d864c0, 0x49d2c273b25606fd370d106dcd45f9102600308a4829620801274b09a350e4b0980096072e43c960063c00985207c05c6062f208ee44258006493a5cb65613259beb2882997cbc9c, 0x1719000320112e5b2b5fdb98e5030365b43830000043225cb656bfb711cde88e207964600000864bfb701c636d171dd3047273d88e0019258ca530b0c4a0002d1298e4b000d80432, 0x291a25b2b5f8fc1e6e43c7a404c3d88c80ac5a0787e0006091509c119ecf6003dc80a40a3e9ec005707a04f6004438c1e68000c8a0647a3d9105c260c52e2e0dab0c8002797d30c3, 0x984017b31e1a34fc880217c3e63520d439326b4ce6b3409800043209ce57f6e25cb6566032400a468278fd2c652987c0c981f8020052344b6563f469bc181e8f2c84c3f000c80500, 0x3f80064b7599a0c0960f1bd54ac07c7a40233d80064b3784792427379800002190d9674b33a4e72bf5bdb8b241b008ac23f000c86c0209ce57f6e1f99e564114868cb60975865e22, 0x3c3e22a1d82140032098fd67395fadcb32d959eca4c73f91cca8118db502001904c7f395b9665b2b599eca4c75f9fc8e9678234de880209d3d03408008e6f440788e0001365b438, 0x190086d0e8a44e74405f8fc00361904d663f40decd12bdb4b483537986426004084c7f37bf606766837d65109e3400064364084c7f37bf60676b307a158e52341ee033a2f3ccd000, 0x5facd6e493fa6d9234148e1b0332a4797292131bc92001b0c804689d2fc6e131fc48088d03c4496315bb8492c4648e102001b008653a5f8dc263f2044b84041d9d0f21618b20d000, 0xa5a4cb4b333ca5e619a9888a88e060123d0a496e8a8001bd2d2667098fc7872479500002190dc2649b73197e44248006c321b84c7f3a5f9a1024925c44be071e9d492001b008653a, 0x94bfe150821a966454000da74290b194a8001b0c86e131f926966749952742932a0462162480064361b84c92672a0a5363fa5a4cb4b3208891a7e060123d042b20400321b84c7e49, 0x302cca20c821800036190dc9360098fccf612a2351e7e44010e53a3410452224dacd7a5f2b416060b2a002530add1c80032010de969324d80cf6195cba5f309884c7e31392380854, 0xc804131f924a92d959810a31e05b57e7732db88e7f322ccf652098006c32249525b2b1b84c7e8d37a2008729d1803cb759710c0001b0c86e131fa3408729d124a92d95a593653, 0x24800641309052aaed2113018b323800643609848cf37bf6046e3f5fce888c61b8000514899007e000985c246203b221e049da1c6e000104c2e6203b221f11020ece831000dc2613, 0x29022219000d864130b8dc54417fb1832074630cac07000c86c021b84c5441633fc2e128a44c7ea94e2fe1044b052c32939c53aa047471f4924d19a00320019238fa7402931f892, 0x2db050819000c804bf5e90107061b80064021b3f1870788c2e72bf5e921060e93c68ca29132a958231980064027e249868e06c897706071588019411fe17392613cf2ec218640002, 0x2f1de74442186df2f10e0ad38d0260cc00130921dda1421801e8f60d8dc01393b964bcf47b06c6600190c40e130b84986fc4903c3214848cc06379ca4ef74b584dd4271bf606768a, 0x8e134003609849274b18ded6137bf60676070c8181e4706a3912700a09484aa560e846203ba29ecdf9d1ce4e49000c804bb831008e001b04c24679bdfb02070c81862aa560ce7637, 0x2c41443b5c1503aaa5600446fd8e0c00200552b0031c180ae4e01003d5de6b2dbc4a8001b01c32060985c92dd2f1de741249d2c637b584defd819da3912700a0748527552b04630, 0x1800036f978870569c6813060001901c32061884c2e1200ce4ee652c97ac0dd0791d7a0d134207401000d804070c81862130b849277ba5ac26f7ec0cec92dd2f1de743e22380d84d, 0xcc261233cdefd810086462070ba8e76302f3d1ecdd1bd581eab448940b06008006c130919e6f7ec0cec02a31981c32061885cef3a22380866c13374606e558503ad07c1303e9c, 0x4c24310081d277ba5ac002001b0c826011501c32061885c2539029dcb25eb0376100f5e81c006154a5872050001c32060985c243300ce4ee652f3741e05008004d2206894e005, 0x8f05ca4c718800158605001f0f9ab0c000320084c2493a581e6f7ec0ced115946850085f7dacc1819000d864130924e977b00a34292b155f5612d20a74086dc03ed3e0c221457a07, 0xc8160ab8ac935f1793c6e3852000503c4e6f34888af15638a87400054663c29198e40076292718e2f111bc6600308281e178f31ca4cba599e98221ca5842298d8a4000a3ea341f19, 0x7d8e41e3a4780c36a80d801b88b050e41e3a4e15d9e336a8c5f68f0186c53027296494f90d80014299233e325707a718e27151bc520030828528f19c563d1fc3e3c2028381ab1189, 0x3802800320c804261249d2c0f37bf606768837d651a1406109b91451978601f4e14899028f80db6ab01801b88b7d828621b89c50069547900760f5f2e232460bc3806006e22c620a, 0x51c1c98cf078b43a286f03c00361906402130924e96079bdfb033b441bc06b30fa711a146e1308507054f68343a2d1a8f48aca3ce094512b4203d912e04c0f0004c240147c7db610, 0x611bcce8f0fa70944c7a874e0a60401c0013090051e8d49d6696079bdfb033b44064060f05c1f85102e8211203000c806b30084c2493a581e6f7ec0ced10193787d384f4685084dc, 0x396910532fc241f27169c128ad040784c9921c80704c28b680e001b00cb40109848df3a171401e001900426123799d668d0a11c0e8825271082f0e375562503800261200a3429c2, 0xa01c544193a3c160c01c1dfc04244297f39040006413090051a0c4782e46b301850de0783810b4882997e13050789a4ead1681c00320100426123799d1a0c4782e46b30185384c2, 0x1900c02130923428077df0809149caf566dc152700a4c8435ac0a7040006c320184c2401468511e0c05ace46071510411c26142a729684580b4594e3b49807000d8043209848028d, 0x84c248d0a01df7c20245272bd83acd7edc339bc14513f93094882993c0acf1702800320100c02130923428077df0809149caf60eb35fb724e48628e0106705144fed0260200036, 0x338200601468500efbe101229395f948a27f058006c320100c02130923428077df0809149cafd1e2a2081551278d884911f62bf850101c1a81400190d82608050a88208000c81003, 0xb2200a00008c8f00400004646601800260100800641200a34280303bef84048a4e4100a3782d6459440780a2f13c6402000084c240a378200e0b8fc784a27132b416001904c240a, 0x578a056fe6f9007620894411259028000632020040b1e114d8ce6f5514916ba63b99ce8c2fdb530862701c00031b00464040f89dbb1e730bc448b9b19d565216b1e505c9d280f84b, 0x1181c00360200c02321507c5ef46ea2c4aab038000604008d8652102af6751d152e954ab0f8bc4add02800060402868455bc461c0a0019004040702c866c6f552b01a8b381e9b8e7, 0xc381c00040181c0a1a1156f1187028006c011900c0805038926c679baa9577e0f89f02dd178b6513a3e058a73b2581400321b00c0abd9148e751d7f8aa733633cdefd819d81d54ac, 0x338226f7ec0cec961f138bdba0a000100232028d806079b19ca60828948fe865f83a74c66a4e40ca17e0bc1000008c80607042a916247102000040187c4ee30400008030d08ab788, 0x1a3186e0627a600c001b0066c6f9d31a4f390aa8520060500064366ea31f8089d319da5e0400002325f9f07e060400008030081e6c679bdfb02089d92c14aa122e80e000200c0f36, 0x8c80436044eadd28949e8301548a3f0c09040000232010d806045f9f2dc110b1bcc6690d1146a886893c10001b00c0a01190105536339bd54ac45ae8582390144100a5f9f0fe16, 0x6034ac69058000207190d8f4bf5d83674c61e4e51f7a060000232028d80604034e8f80e089bd101a058000a04038c80c5f4c1589e7f6caecaa08000100e0680021bafc2f8180005, 0x50000c030207c10001b00c0a0119018162a9b19d546f458b01c7c2203014087601800050080c6c07058aa6c6f03039200d552b174238391c1800010040e320281a000805db8f4bb, 0x4643602822747c08831100e0b374180001810345a33cde777ec08300036030200a03020a85f3633cddbb7ec08281c539d96816001b00c100503004642f6e8985536339f0d844, 0x1800020b558040009018d8540b00004640602024068b1621002000101e00090000864010282c196e944a4f418488351f86048080002190040a0805832dc7a944a4309107055ba0d, 0x18060844018000b9b00c000201b0c040001024023d01000023203aec020003020ea09000300c050701800090501800010101e0c02000040c0c12804000304374180004818062f, 0x40102830ac0100004067f008000c040192806000580cce03]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 1581345 235168 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 465 44 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 235168 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 237216) = true := by decide
private def ptags_2 : List Nat := [0x526710005e4710005a471000564710, 0x5e281000568710005e6710005a6710, 0x526810005e4810005a481000564810, 0x5e291000568810005e6810005a6810, 0x526910005e4910005a491000564910, 0x5a261800568910005e6910005a6910, 0x5e4618005a461800564618005e2618, 0x568618005e6618005a661800526618, 0x5a481800564818005e2818005a2818, 0x5e6818005a681800526818005e4818, 0x564918005e2918005a291800568818, 0x5a691800526918005e4918005a4918, 0x5e2520005a252000568918005e6918, 0x526520005e4520005a452000564520, 0x5a272000568520005e6520005a6520, 0x5e4720005a472000564720005e2720, 0x5a292000568720005e6720005a6720, 0x5e4920005a492000564920005e2920, 0x568920005e6920005a692000526920, 0x5a462800564628005e2628005a2628, 0x5e6628005a662800526628005e4628, 0x564828005e2828005a282800568628, 0x5a682800526828005e4828005a4828, 0x5e2730005a273000568828005e6828, 0x526730005e4730005a473000564730, 0x910620108906201005e6730005a6730, 0xb9062010b1062010a90620109906201, 0xa946201099462010914620108946201, 0x9c46201094462010b9462010b146201, 0xbd462010bd062010ac462010a446201, 0xb18820109988201091882010bd86201, 0xbd482010b5482010bd082010b988201, 0xa44a20109c4a2010944a2010bd88201, 0xbd8a2010bd0a2010b50a2010ac4a201, 0xac4c2010a44c20109c4c2010944c201, 0xbd4c2010b54c2010bd0c2010b50c201, 0xace22010a4a220109ca22010bd8c201, 0x91ca3010bd883010bdaa2010bda8201, 0xbd8a3010b9ca3010b1ca301099ca301, 0xb50e30109c8e30109c4e3010944e301, 0xbd8e3010bd4e3010b54e3010bd0e301, 0xbda83010ace23010a4a230109ca2301, 0xb20c40109a0c4010920c4010bdaa301, 0x9c904010bd8c4010bd0c4010ba0c401, 0xbd904010bd504010b5504010acd0401, 0x9a4e5010924e5010bdaa4010bda8401, 0x9c52501094525010ba4e5010b24e501, 0xb5525010bd1250109c925010ac52501, 0xa4a250109ca25010bd925010bd52501, 0x8a506010bdaa5010bda85010ace2501, 0xb2506010aa5060109a5060109250601, 0xbd106010ac506010a4506010ba50601, 0x94526010bd906010bd506010b550601, 0x9c926010ac526010a45260109c52601, 0xbd526010b5526010bd126010b512601, 0xbda86010ace26010a4a260109ca2601, 0x9a507010925070108a507010bdaa601, 0x94507010ba507010b2507010aa50701, 0xb5507010b51070109c907010ac50701, 0xbd1270109c927010bd907010bd50701, 0xa4a270109ca27010bd927010bd52701, 0x94528010bdaa7010bda87010ace2701, 0xa49280109c928010a45280109c52801, 0xbd928010bd528010b5528010bd12801, 0xbda88010ace28010a4a280109ca2801, 0xace29010a4a290109ca29010bdaa801, 0xc000000040bdaa9010bda8901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x1f4000001dc000001d4000001cc, 0x56c000005640000055400000204, 0x5ac0000059c0000059400000574, 0x5ec000005e4000005dc000005bc, 0x8a40000089400000774000005fc, 0x90c000008ec000008dc000008c4, 0x9ac000009a40000099400000914, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xbc400000bb400000abc00000ab4, 0xc0400000bec00000bd400000bcc, 0xce400000cd400000c2c00000c1c, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xe6400000e5c00000e4c00000e3c, 0xef400000eec00000e7c00000e6c, 0xf1c00000f0c00000f0400000efc, 0xf4400000f3c00000f3400000f2c, 0xf7c00000f6400000f5400000f4c, 0xfa400000f9c00000f84]
private def c_2_0 : List Nat := [0x82de00174bbc1a2e6d8537152a718370017864b8c34036bb71364e6e00016237fde00175bb04e15770045cce6d090b4d67119dd8011716044ed750045cce6d361c869740042cce67, 0x848b42a6b388cef4008341c2979005d22f778341db9780a1d45e3253b7001173a2505e173ade00174bbc1e0d176e058e89417aa0617864b8c36a36d869b8000180546a30002c4809, 0x3b05db8008bdd1b89249de6f708162a54e761685ef8cc6cdf44eca721900ca15080198d913875957d0045cce6d8c466351b0da26385f26ae6f8008ba4af416bd8022e934919cda14, 0x49de45cdcbd486102c539d82f0916be5f51e4d2886607562809ad56b07540004919c78ac3597c0a897207050cd8f002391e903e800564d1c40a0d723e401174924ef4f98403058fa, 0x6a07241078b9ac2aac4a5e0a0d75b86802a2b3800c41b5128800300da9dc21a9000172e62b4780117b219cdb676438ae368b7daadae2005d6ec2e8537000a18b99cdb188cc6a3692, 0xb3be8791d6a0723e6b3e06d40006e009c625053360a3111a9e3e007d4763f1d0045cce6d8c466351b90beacf1d8fd9c011736c7942a06e418ced40e4813456b38cece0050a81b906, 0x6b075be203b045c50a090c0d620002814aa66a45ce61318dd1c400502954cd48b9ce10d508874ecd6193540106838bda8008b9ce4ca10045cce6d8c466351b50a81b973835c9c521, 0x1019cdb188cc6a3633224257245188f0d89d8e058048a388743cd94e80140a11048647251000140a652c5cce6d8c466351b7d475aa2f7108212331e0c13420002814aa66a45ce62f, 0x81825a8008b9cd4ca51409ae8fc05b58004e302e9aa004ea994a2f8ba82123035855288a0eb39162607c0da8004ea994a2f1045cce45189b12e16182283a1e6ca8000a6528be2e73, 0x3313936ce00078be4d4d358011739a994a20338bd3ad4228c4d8970b04d28d6058260b0313b5000fc80899ac008b99cdb188cc6a36d48e2754ca5179cdab09668c0d6120aa51ad01, 0x145d1ac008b99cda24051c4d6336a0022ea5531cd9c2681352080b145d19c008b9cd4a67368284e6b388cda8006a45ce6a65299cdb188cc6a370181b29c8090e9d852ce8e359c01f, 0x33a2ed6131d418944903dc428ba2a2ee0b13b25c61b51b4434d1000822e678289da8a86e32438cd56915c4006745cce6d8135924d9820901a71358cdac001403ae8d900352080b, 0x5388e07173a19cda0d121ace233908019d17339b631198d46da3018188cec09712a44b1f0e07d12ca8e35462d1000822e6766ab48b1f00091ac1ebe32860e2000822e675633088d6, 0x80c0818933a8a6477707325c71f0d00c38cf4d938ea0090c09a2a78bc04e80c3a8a526ce36dd12adc06b25c6d60d868c4cf4d13646008bb44e8a76708e0721828941d74908019cd1, 0x28c5cda4e0e5d19e754924c2c0c5f410a8f96f89c34a768800eb17339b631198d46d9c92498320856069c44e2d53c7af82c3e36c781a8e2259e006e5dee8ce0045cdace68a9ce921, 0x71870c7744db9c2c514a24803277bca00462949f1603c20bd5a2008f9d62e6d67b25c61c31dd136e727145a2dc0d231be012a3dd7c0231059ac742b09ce2cf005d22e7651b70011f, 0x338fee87d172e87a427a2c08125000380ce49180136ba1748400a18b99e3ecf68b3924931f905a200bddeae82e2080194e433011ec05329f078417a2c07e3f002859f1f8b99df6c9, 0x36a9ce81a70b7c36628f2688850299ad7c156f8022e6d3a95c406767249264190c8ee925140b818a7164285a447c9ae4c9e02015d7250019c7a7d3007113260045d9c9349105c804, 0x369d4ae2033839f6165d18c06930a42489200a9adea0092b8d9317369d4ae2033c62331a8ddd0387d22ae8803d8e37c50fb58109ea6148384021b3124a3c440a9adbe003a8822e67, 0x509d44117339b4ae25ba26c16924983a46060a05a12bf22054d67c1238836a74f224463d26ac96ac71d8ec00a13ac5cdad12bc95c6df7a9d124034dae850317db4400df92b8d9317, 0x339b631198d46c8a16ba07062893d29e384e11c9a0aed599587cc75b8d47c008ba7924d1509d4da247cc8001174f24c76d150c160823079d964001db4543176a41446093b27800d1, 0xba059cf091e98c88e34b8908200671047c0050a796520208ec76008ba7926921d8507cb37e83076001db4542208b99d2614849102a6b1238a0aa711acc01174f248771f68a84ea20, 0x6a325c6318f870c6dc0d23002f701188787c20800eb173695deadf3a00d36ba188c40117369d4ac922095dea2412a7082008ba492614339b631198d46c40751dc92451d44bea3e1c, 0x8d880ea3b9248a3afa49224369e2bbd44a9c4d8cc7a974f001ad17339b631198d46c40751dc92451d4486d271f82c10380f54a30349e0045cce6d8c466351b101d4772491475f441, 0x539d992e30d988c6a4188022e23049d8ec008b99cdb188cc6a36203a8ee49228e87192dd1187d4ea7000f8829e50895c631188022e6d3a95ee89b0580dc6a10035a2e6736c62331a, 0x8c466351b101d4772491475948a13411f2271f0022e6736c62331a8d880ea3b9248a3afa18a954c73502745f09181ac241545075b41f50a5dce3d188007c311880082d64f0c63f05, 0x1eae882008b9cd4ca51899cdb188cc6a36203a8ee49228ec7c7c1d6f1043e9bba274820018c5cce6d8c466351b101d477249147406ef03199149d001517c51208014ca518c5cce6d, 0xba26c27231ea50230a220492e7c0f27400a5530748317398c4ea20339b4501f72380ca1e8f110246b4e8022e73528c4ce6d8c466351b101d47724913e88257508a1f6ca0587cfa45, 0x531cc829d8f8f83e1dba37826e70199930e42889a085613a704000528c62e6736c62331a8d880ea3b9248a3a9d65229b29d0045cda752b904e6a51899e31198d46c403b92489f49d, 0x3a0a040001d88062758b9b5249e7abe4483e00080631733c7c76cf7db3924931f8ec0020189d62e6d1da493cf9120ec00206a1da0a3b000c62e6736c62331a8d880ea3b9248a3aa5, 0xb2536a95520a0e1f5688c4c82002e96cb8c6208007c2018c347c00100c6183e0008043018109cde5d2d9718c3b00082554b0415c447204000410b188022e31100ec7cce50895eafb, 0x1d90444a833cad072c36b29c8fb08c20e6543a0e87a6952074cae01d800627d4b84c890a3a00062724d84c7b0a4b910e6002e971386d0008044572b270ce00100c47d65a654e0302, 0x5613588842803c2ec97f0484c004a2a0826d80c08ba2637898003154250af2b41cb0baca723eca811841d0743d34a903a65701b400313926c06e30884e110a22048d641000806294, 0x351040020b2d32c94d15061983b000ec4c41130004041150b60c41000807ccc73060370e45379065332949c8c62e90400201da504c22b2d320302b2534502b349bcba5b632fc726b, 0x1e014d66f000c4f26c068f5c8a4029bc0101810381a0c4a9b40020131a84301810381a0c4a9a80020188ec446a1533036c9551061445099b0d400834205a41662a8366a000445846, 0x13000629a7311024ac64934a0846196cea00100c4de223a1e4e46c2bcae583d5201570e42e9d0003154c8c1ca465391f605328b0d6cc84110e800100c4da2233cae586f9183948e4, 0x582ac6e5462149c08e37b6828690f0bd502f000c48a485d9bc00311f0f58ac31bc5955152893e28e10da90bf10891a80020131a8de74b2d320302b25341c0c4a9d404e374048becc, 0x1c1d80031702b870ab29a7534971e0e000200c06dbc9d000c470b51e12872b93b00062201e8e9565429380a66f0c06dbc6f00290e20232ba8de00100c44408391b0af2b961a8ba3a, 0x1b269729e108a86015434bd325e45991d61e000c556b095cb0a83842078789e1b07800204d2e45430169a6f29e0025d5e1e0d9a592160a0b6121e0014870380030d886f3b2aca852, 0x1bac03c0018882572c3b078703c4bad442495606d922d09c243c00100e12eb510925cc2a16c1c700010129ccb9108e548830300dd438000c4412b964b65cb05587906c51aac56c3c, 0x1691d2e64000c44008130bc452b964b65c1e4d80dc6131c0b082a9550845a1b6607800314d8f6142d54a5ce64797b5d541a1c0004008130bc441e07175061e000c6572c3b078d43a, 0x4d83806947184426381c0004031a6536a765b2552ab4ea7d42ad51a91cc003e188801026110bc3d0e8795e229b01d21c613324fe9341a551e8546a1d16881e000c6283d8ac58830a, 0x348e492b50f000400839d329b65b240a02834c838da0c1da54ea053a800403104078e72b965329b0280898705d41838da0c360ed2a3d52054becc1c00062080f1ce572c96cba0272, 0x20b4822b9cc4c00188784a0b391b0b43461b12565d1d4b1563d2a149c09d54a90f2232f809bcb70d0b1961e000c440260f5960302b21ce572c1c0ac50752e96d74c65fa107a0c, 0x80101e49a4828250a8e2c907b28b45e6b071288eb03b0020302061d4003104079269212898e49b918502d090a8e20e2d54a70d623160cc8ec165a08f44f12800403115110d638, 0x25af04a00040783c00188803c9249894ea22179c8d85795a0a58373517474b00f00040080f24926253a8bce8210748d94e47d8105af6661945e00040792493129d4287617c242c2f, 0x945e373a49880ea7a010e80018aea4245bc9d000311a0dd0437000c4e46c1a0dd042f000c43c7a58094e41c66ab48a2e25c184a00188f84b0e1a1395a25000c5045166ab48a3a, 0x5822c8a4b845e45811171e04a0073b3484637522c00313a39c7a40753d00876000c49045bc9d000310f2b4d81c1fb25541417105fb097f8541e961f800401e128bce8ad0e0651225, 0x569145d58b23e2c15925d7eb95d0e002b565ad92c00310f4120a72361dc682995a11532c2d8ecd43f000803c75128320821069c4d6792b171863655140389112800621e128fcecaa, 0xc04ee378007ee70300dd46a0005826fb1f800622549a547f013b070e46c1a4ad092c379a84a0064aa88212851205c6c3b0004a95498781a3f0e3245c12800fc00201887838cd, 0x830e0b6ee66188b6002e2750d022d96c002010970e29d000807c1e48ab426e70300de660a6c3a214c89191320018a45ce16099160c91000c47a0601bcd220035034dee30984a008b, 0x3a8943c6a48a2c18ad8227442713595a56c3960da2caa8aa1a2910892640051300653686000943c934596d92aa099061447169acb6000f095268b48ab4d41c4cb8c069b739442cbe, 0xc3310c00188d8668250800406b3e06140004c96cea9d389ad0c8600080621e19cad052c968da5d168ac513d2f433355a45430007d108927800201086d983816de53a00188807c5b, 0x65a80003110114566c43000622050391940402bd8cccd568f48b59ac16c001e1296d0c99503900c0402bd84a000603608a0000502a1684a6400204c96cea8664aa912a023a84e221, 0x532254c00102804b64bcd945ca50b04e102c54a754c895380040210c0b598a6000792c7912416080f528004a1e2d8502a9984a1af22e504160823079e14000050905ea93d08c581a, 0x500943ca71c0ad0c16161e8483b4ec1198e66c030cae406000621e389ad523311cae0b2c2c8f104b75200cf4001029d0c2b5009426a6389ad52a1118b0f4cb0d0b000a012890769d, 0x99cd058000f4021424209c56e59160004a1e50031ce2c8542476170325818000f40212240a1c5c8b82e0ec00201f07818cd73a807158b25e6b36516980d70e4f11e29168a8b00020, 0x5208e65616000403e1883126250f255222c0985a0c38159e848cc732d0303c874b25616000807c310f031269548ab44ae701819e660a6c393d4c95c525b159745a6a2c1c4c26332, 0x8203d241664b8c380237804eeee1498d44d311800120a82858003e188784a0c4985815058208c12702c179890e1d85425065b910deb4438d01800050b198050117de63b002e5cc59, 0xb1d83872360d108831d1ec4a52470a400512a30c4a0011895c6121180046e30884e14250000802037b88c001e06251241682c101e2309401982e099dcec290daa436000f4141894, 0x6249281e0b06c46760e870e46c1a4ad072c1d0f65a7b73cb84a8697b49901a10aa4360018880361e0625124163b0a4380f391b2043410a0d503a3d9a44a1d6807400310f0312892, 0x4a325541109c285a473589400200d83124940f2544a0f81410421d3587192aa088b88f0a0e800360c492503d050e8719211173fc4a0018880e46c3c8d04283808e84e690e8006220, 0x4f04cc80c000c4403e0d83124940e894382709b8d460101869ee9b311f1c23c9fd021c4e0d00062200e86c18924a079ce03b138ec211850e2b164afd66ca4baed704e000e86c1892, 0x400062200f03255369f52eaf63b35a2d41a668401800082182000b6180324e4d86800310f03128920d8681305121c4d65919cad06c4960e4b87b34c0ca45370234a81f4da94c07a, 0xf2e9e05a03a61ee02120006208100f4d87d11182994d0f0007c0810438e64d1115d381d000e12c95854242e1c005ce0d074924c281b005b09a5f0c2682000954da7d57040419ad5, 0x848a888241284592e37e008020f4d3ddd8636687a7ee9a01582e00060801068490bcea151116c4a00060801109121a1242f0a96c4c225d1cc3d409f8900008188302c0a56076572c, 0x850904a68490bc2a5b1308974730f5027e1700030481604895ca9803969e8ba0f094000104b944a0004082142509325c60200bddca6307b36041e114fce5402b8900031040803817, 0x203817498242e0004080121664b8c4a63668903d409f824000200bdc4a0009046141600020620c0b024142495cb03cba2d2600401760240008101ccae2239090000c100203817, 0x160a888120aa6958d829ae17c295d39cb425000801066668903d409f8a4001c010942ec95504a14f223101002700020402531b34481ea04fc4a00040802ef27b8a8c2a4482303225, 0x1380010270f0942e940e426000a06ba852ca55924847e1400040081207a813f0f000100c12a602e940e2e9ce5a7184a1509790153eea141e0ee321380010201885d281c010944e0a, 0x129a1262f0a96c3c225d1d44c170003010174a0704a9813854b61e5d169c61279015d4b82e89400150a4242a0004030403112a602e940e09c502a220482ae3778280a2956269b050, 0x188204a17b2596b15925d72bb5fb00441e1e78bc00e07003fdfa0f078001820188202f64b2d62b26837249262f1139d9a3d30224a21c40a214225000202a5b0e0004008060702e94, 0x100c41017b2596b15925d72bb5f12d812c11854200e1407b9d9a3d301b1028a2507cd207000c440080b896c965ac564975caed7ec09608c2214240f08906ba361e474303483c0020, 0x7889ce3d3f20098070008062081285ec965ac564975caed7ec0074a84a130a049e0ee320780040310405ec965ac564975caed7c4b600382424940a870481e5e2e9e45d02b900e00, 0x9bce2733a9dcf01366b45aedd6fb85c8373098cc8975caeccc1e09004dad35e0793dae8c0883c00bd428441e0044cf41200188801017ac592b36525d72bb5f12d800e950484a1509, 0xa0007c31870d09cad0a8006220040300e86ac566c965b35a2572d974bed76eb7dc2e41b049a0dc4807ad88c355e850000c18820d03c5091d720f000c44008ac566572d974bec965, 0xb2566cd68b55b4201ab7b81c370b906c28cd2bae87aaf19b1d8c55080000e0c099a01e485785000070a01c00201f0c41086ac592b365b35a0290e125a82a100d34dc0e12b31d8c55, 0x56158ce9c668642e00188d0204519911841a000f810311005020738705c66446619c2aad4e0642e001f080290e4babc3217000f81020081ce1c21150619814000f84008189ce1d58, 0x7500800e36498832001885018081e9a124930a9d174170003010681b854001418cb02800080225614000f8410e080502e4d0e855382b0cb3420001f02062200a040e70e0b914681a, 0xb8248a15220f1e4150005062081001c7a455d39c2a0b093c8702a11a912822074042a0003850165f0c86a14380904800100401c180b08a510a8c07008fe465513cc4980d0000405, 0x4c0243638802e4425035aa86c1c0004028310408012152f8f29a12a62d0426b0506c24000401d16234a06c00100a0c412157385c78120d00062f27b3dc88b65a90c2e0008050623d, 0x308611813000400e0804868061205b8c0c940885a1438090000e06073a80c000801c183109068069804854381d1c11014b40900200b92c8740010038302808100699a60a6d302403, 0x900040100384c1609090ac2ab44b8602400100400e141884c1609090ac2a1605060d6a41e058002004060434da606000315a3b87816000400e2004048260915b8c32c901bdd4801, 0x5a0d41cc50b0e054994d328a60e000201810371a06a93495e57a460b0001807100202493491b8d0150c26942594b9acea991116c26000801c181418824261601a6024441e3997259, 0x23d8080006050620810054246837038be3ca6a256d4c280d42cc728ab444264b864544660038000c040c42493491a026e6071108f79070001808080800e13730492692371a02ab6, 0x1881020080120d2409222e472cc2e1646cb00280004310a0f00800070200e7c5600928920508c040007020401418ab0f80d0224c141b3680842225225c7a02000200e992db924605, 0x3aa68420800080080c0400a02214d018d0a1030002031010100e05048fcd4447900c0c06000301014010100a203424d420f5ca6af22a05000100c03811289202a6006017b814000e, 0x5696530c3018e4b817558aca89b008000807070400431060140c0d041a15409222e4b8c56193d1edb08b8c06017b80400310200820060402488b92e0d986080002004050208126a1, 0x40404730040003010c48802000282009018001401008006205060400e020208002090591122b9]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 1581345 237216 autsM_0 autsA_1 autsB_2 specs_2 [] 9 9 511 63 379 38 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 237216 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_1 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,1,3,2,5,4,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 113568) = true := by decide
private def ptags_3 : List Nat := [0x5e4710005a471000564710005e2710, 0x5e2810005a8710005a671000566710, 0x566810005e4810005a481000564810, 0x5e2910005a881000568810005a6810, 0x566910005e4910005a491000564910, 0x569310005a891000568910005a6910, 0x5a461800564618005e2618005a9310, 0x5686180056661800526618005e4618, 0x5a481800564818005e2818005a8618, 0x5a68180056681800526818005e4818, 0x564918005e2918005a881800568818, 0x56691800526918005e4918005a4918, 0x569318005a891800568918005a6918, 0x5a452000564520005e2520005a9318, 0x5685200056652000526520005e4520, 0x5a472000564720005e2720005a8520, 0x5a67200056672000526720005e4720, 0x564920005e2920005a872000568720, 0x5a692000566920005e4920005a4920, 0x5a932000569320005a892000568920, 0x5e4628005a462800564628005e2628, 0x5a862800568628005a662800566628, 0x5e4828005a482800564828005e2828, 0x568828005a68280056682800526828, 0x5e2730005a932800569328005a8828, 0x566730005e4730005a473000564730, 0x569330005a873000568730005a6730, 0x569340005a933800569338005a9330, 0x8906201005a934800569348005a9340, 0xb1062010a9062010a10620109906201, 0x994620109146201089462010b906201, 0xb9462010b1462010a9462010a146201, 0xbcc62010b4462010ac462010a446201, 0x99882010bd862010bd462010bd06201, 0xb9882010b1882010a9882010a188201, 0xa44a20109c4a2010bd482010bd08201, 0xbd4a2010bd0a2010b44a2010ac4a201, 0xac4c2010a44c20109c4c2010bd8a201, 0xbd4c2010bd0c2010bccc2010b44c201, 0xb5622010a4a220109ca22010bd8c201, 0xbcc83010a48830109c883010bdaa201, 0x99ca301091ca3010bd883010bd08301, 0xa48a3010b9ca3010b1ca3010a9ca301, 0xa48e30109c8e3010b44e3010bd4a301, 0xbd4e3010b54e3010bd0e3010bcce301, 0xb5623010a4a230109ca23010bd8e301, 0xa20c40109a0c4010920c4010bdaa301, 0xbd0c4010bccc4010ba0c4010b20c401, 0xbcd04010a49040109c904010bd4c401, 0xbdaa4010bd904010bd504010bd10401, 0xa24e50109a4e5010924e50108a4e501, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xbd4e5010b54e5010bd0e5010bcce501, 0x9c925010ac525010a4525010bd8e501, 0xbd525010bd125010bcd25010a492501, 0xbdaa5010b5625010a4a250109ca2501, 0xaa506010a25060109a5060109250601, 0xa49060109c906010ba506010b250601, 0xa49260109c926010bd106010bcd0601, 0xbd926010bd526010bd126010bcd2601, 0xbdaa6010b5626010a4a260109ca2601, 0xb2507010aa5070109a5070109250701, 0xb4507010ac50701094507010ba50701, 0xbd107010bcd07010a49070109c90701, 0x9c927010bd907010bd507010b550701, 0xb5527010bd127010bcd27010a492701, 0xa4a270109ca27010bd927010bd52701, 0xa49280109c928010bdaa7010b562701, 0xbd528010b5528010bd128010bcd2801, 0xb5628010a4a280109ca28010bd92801, 0xb5629010a4a290109ca29010bdaa801, 0x240000000c000000040bdaa901, 0x64000000540000003c00000034, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x564000005540000033400000174, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x6640000062c0000061c00000604, 0x6bc0000069c0000068400000674, 0x7940000078400000774000006c4, 0x7d4000007cc000007bc000007ac, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0xbcc00000bc400000bb400000994, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xef400000e9400000e8c00000e6c, 0xefc]
private def c_3_0 : List Nat := [0x88b85b1da30023c184f0025c9f4f2803018002793e199700002748f002512fa31d0a21a401d00008ab042b28c7311ce800944bc445940040011e971d01000aad5ab20104041f201, 0x874347d6a00021942e7333c443e7d5a40018b4554fe781c2e83a534e9fc00084021cf236b38e574540e276d00049379ba63b380010183d20eaa803c8dacc0050d19c21d0e276aa00, 0x8fc82ab660d59800083a200f236b38e4a8bab300242994959ca6f1791b6aa005b2dd06358400010a10c59a3f20b4554f07fb3c84349d460dad202b5385741124902107f000200466, 0xb4800020b0c59801198c089f400041d030a13fc22cc9d465a06c95b4a01f47f00021c2ba253999e22208f9f4fa005a8a6a7b480011304959e62531f38574392533ed000041d0ff08, 0x22ad57505b41609b75a404fb925aecf088fc82b12291bec000bb4a9c482543db801178b1c6da00b4dae516c005b2512f1116501280059e105911202d800120950f6b0016cb895, 0x4284fe740c02518951b24ace5b2e4652a00509fce81804a012a83840904b194a800109540231427f3a06012fa3d96dcc2bad56c7d020129d942e4a802cc7b3d802d36bb61edf67b, 0x439e4b3671cae8a81c4ea1c007bb6ca21022401e4b239492e8a6544eca000a13f9d03009adc66305c2cd9eb6004a9fce8fb81554a292b396eb6000447e4102001fce88384091f600, 0x3a00020015006013668ca4ace5b2d80142740c1fc1295ada0021197dc08355508002b680509fce818048404afa8404000a13ddb42128438890618a33843a1c4e840007bb68425080, 0xaabee165b00004301a730ac267b858013a5155bec00010c010c8954e802170c379ba1a950004002a00c026cd1941c2048870000430e63a04cf67f0046a367239c70f600042f9cc47, 0x80054018a2a7532fb55cc2827ab3cc684549950dc2ba99d1022139ac266e029c4f276990016c2001500603483845183ae14c80133558120e101c78bc8da870004003662d9fd0f02, 0x2922e1c408d981ef286c95cc4c06c14062143a980004e19858ed28001c0c10f6c9ccc00061c409d1b00164452f3d468001000c2106a00c044262d8ec58016d8bc5a307084800105b, 0x8420cb71670870c0e53d861ea04500090e997a06d687f84c699e4754949170e20366205738b0184508d80011163d84002182dbd408a00138610874ca0c38f40dad0ff098d33c8ea9, 0x7bb49862a071d8c0000800430a02dc59ea028d812108370871170e43a65e81b54949687f84c68c0e5941c9ee4023141a4c2310a0187c69001ea4087b60e26261b488d28000202001, 0x884db8599824aced79914e66ba9acf26f3b9c198005b080054018010119b0e08999c2660016e121000a1d327f5006107088b385ea1c01011e88b8706c80a95a14a346072c6e5072, 0x16a9c6ec81c8f9567800182041000a1d327f2dc2444a00c2e90659912ae46047aa54221392bbe4c5293a9d0600080050e994959ca6527a20c00082dc24200143a64fea00c199ea95, 0x5006092f501010810e20000200150060221324c7492003004002874c9fcb709110611666419e008ab2cd9ed037641e000084599906783004002874c9fcb7091128030f54a844271d, 0x7abf8221366bbe3a6a273b916002020c200143a64b6a00c30892f57e84426cd77c74d04c7112400402db090660080050e993fc2444a00c00808b466c38224487ac460490016c2001, 0x80050e9941999e8603fc2444180228004b40db35a4e5270c946d700180200143a64fe5b8488940182020c927161a2c04045a3361c1123441643269000805b61a0c200143a654018, 0x491edaeef7b91e10d40016cf0405d04002874ca0cccf40da8d8020840008c3d663dc005b3c101741000a1d3283333d0c07f84888300450009681b873ba0e202328dde002d9e080ba, 0x45b48cce543a65e849518995ea234131da260016da8f53c348808333394200143a65e8ba301fe12220d8b5722d00020f04041980200143a64fe5b8488940180101168d466c38b211, 0x33a305a0004194070e868f84c005c2d96e350c00020010c280b6874c9fe12782034906667a395a8f50884d9adc2ca485a26270f5dccc3504000782020c200150060b6d47a8459a13, 0x2d37994d99080ce64e0d2a9dad85e95892004f0402435198b5c2ec049b0eeeb27854ea2d000b4caaf829b85a004f024ee7e1e169584000385ea2d328f400104f2a4a4ca0189a1c04, 0x180a022d0027820121e828924e5c8b46a338cbb2cc6c423ac2a2d00278204e019944d0e3c8109c0008279eaa705148fcad04972324e000413c18091ec563d813e812403b9f85a3c, 0x8ec702647159e480004f0205a18200f46e118ec702647159e46e0016900ee7e1e2b06e525d0dc00104f06014407c465f403b329d005c20000209e090f4144916902336640218b8ca, 0x3b9f8784f1b9209aba51330a43522a9d6603330013c775ca186a13514749060000413c7e0c029f0035396a32fab3218b6000827830401e82812f88cbe8076653a00b849002781011, 0x278f06e4826b0998491106a169c248013c100c04880771b92144b9300a0faf80392400104f020251d8e04c8e2b3c8dc0018168dc92772796c7a6033476382b16800209e16924b63d, 0x13aa16c5e2fc7e40d56fc846c515f21000c56311506000411eb2a0068d9228f2f9899cd64805cf00068b54be73001b8df0e37000442b3a3e4ce6600278211e848b4301220260ee7e, 0x39c38ee8a3502e2e83742114eaf2a0a068ea5aadc440b001dd141b42000ca6a7420c00083b9b8e68300a851c0a1b4ba800b0000416a0970040071371ce1cf93c20d08234180010ff, 0x13fc0201001c4dc738702c8abc351e0483f61805420a974beac5900800bc5c53b40485f55090000838c5d86f524390bc362cb14bc0097a81220d2f23cbc0038be58a783c000e26e, 0xb512400104f06212493db85ea665c80e1c022f1dd644f1f8d5445e0027804453b97800104f478066755c38a85901379ba9131090009e0800ce8678180565001502c00104f00e1c6e, 0x4e59a162d00278200a2f29cd519b3171007300278125a3f1a800104f028065e8740c05664317800100427806043ca187c0286978009e1686212493db85ea665c82c48f42f010f286, 0xe3d0bc00044793c10169244b662f200f2862e0d9947a0910092000827a3c0a16c64126a3b9f9043c8137a4249431fdf64900068e8e63d8b892000827a3c181692414737d025301a, 0xe075e83d000423c9e24c245ab92f048e6773f2090c3c1b84cf04d6dae8b21c6f3c0a8730004458483b9e000108f278241120474f4132ca00e6004f04024402000173091eb85ea24, 0xeb98cc008f1fd05093db85ea0b332e41600849fd72b8201edc2f5331fc000b399fc00084f0428c1208c763813239e4e6003db85ea740587416008f2789309169cc44825c5187ae1, 0xb23248165992466734a6a626d4f9bd4273519d548a553aa0f400104f020242c8ec705c13239e45a004f0423c2d248f4fe774113c16121b9e09aba6119972860e04dcb123882c002e, 0x4c2289e4d2428860787dbd1dced369e000088f0423a4d98246623c1f241990a039e0011e040413c803c8da6091988f9f30a01a9c725c5d148a89c24800111e4f04d00791b11e607a, 0x39e0000b2811948b21a1e000104f048162d1ec7422493c1fd06ab7cc2acc035d29c72390027810041f25506004f0423c08132554e3e292ad22363f800209e8f048162d1ec742249, 0x8e84492393c01050c82811948b01a0a0009e08048162d1ec7422491c9e0084f269214434182c08c6f03a9996f63e97450e3729ac50008f0423aab7cc2acd092ca44f0c8268f20e90, 0xf97400b65b8d072004f0423c0b168487b1d0892472780229c50f86702a125d2793490a4610c0e20d2fc491eda2c8a0009e08028168a6414070a46107c1a882e800209e0902c5a3d, 0x7c3e8065f579bd6020148c9c66b000a0165d2813d905d00278202d1c900245d7c3e8065f3aabc0c5d002782003168e46e341809d60f63797c009e084781509112f9881a06a60ea88, 0x2e848f07f132e89441851e000104f0202478670a0162d1c9009e8a3582a12222e8dd2aaf1f109610019185987f00278200b168e46e03579bc0cb03e0c874cc3c000209e168e46e12, 0x168e46e40140c0fe98450689a9c09a0e0f063713400103587d10bb069fc009e08478162d1c8dc802827a28d60a84888f0300fb881a960d42d347800278200b140b4724027a28d60a, 0x4815c9a008f020eaa4238cc7c8398a0260362400020b1031ba14b55941c663300278211e058b45039200dcba7826a88ea4825065146b0503612bb111b1cc970d0a0011e4f1e0ba0b, 0x3a864500b0a2d9021b100c9d814004782019141ec162b2b850ba1a4b9b1760d063e82800733b4446c84a6ecc5d00478110226869cc2284d99189b101f4ae914a0d8ae008f4852e91, 0x7d270123c000423c084f0f906959880e610d1b0092893450f0780008478ea19141ec16140d8e4571d2b854ba1aa6a5e9c6c112ee280c0a000209e1402c36e10509447190d800211e, 0x5fa31836684b85eb1a01b561c532b0fdb0c20a835f078000413c283d82cbab60eb84142511c64f0008f0ac34f9a688a9c5d000223c104f0a0f6471e3e59f1a1b55e127aac02acc1a, 0x80a0f60b3a86490141e1e0fa8c3fa61e69736aede20d06075f439060023c080d190f529954b6572c3f800209e8f011ea0ab34657c094ea60fa004f040ea19141ec90141e1e1e874, 0x998f04433589f0843a5941d20320bc7418008f278115784d60b9359d4de703c0047810104f1409ec8141ec163e41a566203984346c024022836261cb86040a90bf034223a050011e, 0x8278100b060d1646e141ec670e5a914740ab33e0f23123c1862004f385ea650122874004f040160c1a0a006077aa16cc33000223c10141ec160c2813d90470a3e59e36981ea6332, 0x8278020b060d0507b3a3e4ba475b8cc3a0370c0c143100020209e0583068283dac8dc317cbfc8e2719c640201003d5940a81c658e092d1f8463337919fec5380cc0100580a46600, 0x141ec1601188c19f1a8482acc258c0e4125d4e07cae9a0c80400088f0413c310082c1834141ec56475ba0436250cc25c2f58d07406d560bd21c4f1f94d10c22b09db0e4180c00008, 0x3381138f4465a860004f040087913105743000278020b060d0503084b85ea22338116e8c0da71e96a0d800211e4f004280c0582acc251c88a9cfaa689c121a5da703e3000278200c, 0x827a3c283d86ce801181fc280c0582a322704aed301f05800209e8f02036010a0301630054644ec41f20e6280980d860008f020021b18598f2801b0fa61310d8013c0114385ea30, 0x70bd4e8670d800031e4f041f20f389d912ff1a0d43c6e5cae1d2e2158685e7b4b330240630b3828000082186c505be48e4a3d8300008208f92a0b000a0f6010d9d016e17a99c0200, 0x847818f90a464361f3800c16ff7a9100c3d5e8b8d21874a5834140002188c205be48e4a3d82c0010008d0ec270f86c1ec36282dff003707c00104f00cbef50f8013c1081be0247b, 0x90f97c8d3204e8f118ed2096b8630a43c0000c78200c0a06c1e713b22468350f2e570e973b88ff0233a5a42fd0aa400cce3085000104f02019190d9c0060b4abf4883e6386c009e, 0x292603c0000a7820088f05019090d83ce2761507cc2aa01bf43c06a49f294626f86c00108f27802080606c1f094852a921e0223526360f80020014f478101b0603cec2a3882dea95, 0x29f81a6b028001afe3883dfa9b031b1340d001bc0efd4d834d89a0680010fe7ac31183e871a134050ca6c3e717c0482a9f76d648e05001a176e721a10eeb01007c011ea552d234c, 0x989e501301b02c00014f04018140dbe40a0381c381e71011d9120b7f90cee8a10014009e0447821097aa54263d172d94eaf200acdd5aae576bd5fb0586c5635d07a9348a38693852, 0x5464b45429b802a004f0400205054658a706231c1af8091319504711a8b468118a5a6a31c050009e084780a0a8c82407037c010247b3a19c16980603400f2789b018008f020c87f, 0x4f0502a120d85000104f051f20505464123d358b8b61b000413c087c834f63323854009e08020020d4a81415191f2f98ec5321c018c40a111ec4c8ab942aca538f4cc14002782005, 0xd03428004e82c16008f0345a825c1cc26000c0e41a004f0401a1202814011e082780a0a8ac6412144c04c7a9c17068b63902800209e8f014151904851300d4a9ec2a74320340010, 0x1a90d621b000b038b90c000209e029004509055984a9c2d9ac2a00084780a084f02c28cf8514407303d256641a998466935b34de713a9d95278ba0a0013d1d08a18922d088007a2e, 0xa3c06e400886106a5601b442ed5fae4962045044000508478109e00846cd090a3c06e4067c28b203982452b3299cd26b379c4ea773c5d14914185186c643483ac4dc18002e4c0b4, 0x72880145e27030011e0800418146fa41bc1929a59ca6c07af02a0029379ba620a000211e90a61224d0ca591e55098023c138110023214c03122526f374c411000502a3d088440001, 0x81536434e1104c18f30305120194b1b4acbc6703c1c0789b302c0700188c6df0a000031e0823c327644a4042585caa8680654018011e008413c050883028df0a98d1edd0c94cec89, 0x99cd66f389d4ec28900c839ca0a07b85eac39fcf67c0e00014a65670d98b89a400681c008f020209e02844f607984c665339acde713a6737c06f505598b85a403e8180002c780210, 0x92088b280038000a9e84bd44459402ac080e000223c1000a780e113dcc2633299cd66f389d4ec180e4786512902c394146170bd5873f9ecf818000447820014f030227b03cc26332, 0x8711c043a32b01043f7a1618653079c5b276879c852e4078023c054f01cf40c8496422f5402ac0815004780a08069eacc253ca006c0c000413c0508c080e0c9148c1c0ab33e00695, 0x238ad180d06075c2120003cf6110001c209e0903c00104f020227b0383418e17a80c2a1d0781118471f3c15c1c038000a084f478200103834220c708543af501b39f07a84964f6cf, 0x480100126782414004f020200f0abd52a0a060f9f50246024260b048000b1e0827810030a88aaf09ac02816fc460f82a0007a7820080183418e10ea304c3e7a2b8381500020220f, 0x58001205b302800050882014090946a120c2e174168c1b02400088f0441e050827814791b4c0f531994cc780b2e385ea24133d1396a09001bcdd0a02c011e0402812791b0fa6131, 0x148c9c8070002418123282400140500586150004c18091f85000090503c7413000281ee109000120c4f0080400018121c0900030129e02010000c4f0400603000281ef5060001509, 0x10000a07040180c0002825e80500020160c028484805000200a0b1102000078f1e810000501416028f0100611040481e10038042a09071641a8267aadaa470eb01e8532c3642e76, 0x100406350080008010a28c02000280c241c020001003022d40600010202248010000c02098ec04000380a3c91]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 1581345 113568 autsM_0 autsA_1 autsB_3 specs_3 [] 9 9 511 63 324 43 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 113568 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_1 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 1281952) = true := by decide
private def ptags_4 : List Nat := [0x5e4710005a471000564710005e2710, 0x568710005e67100056671000526710, 0x5a481000564810005e2810005ec710, 0x5e68100056681000526810005e4810, 0x564910005e2910005ec81000568810, 0x56691000526910005e4910005a4910, 0x569310005ed21000568910005e6910, 0x5a461800564618005e2618005a2618, 0x568618005e661800526618005e4618, 0x564818005e2818005a2818005ec618, 0x5e681800526818005e4818005a4818, 0x5e2918005a2918005ec81800568818, 0x526918005e4918005a491800564918, 0x5ed11800568918005e691800566918, 0x5e2520005a252000569318005ed218, 0x526520005e4520005a452000564520, 0x5a272000568520005e652000566520, 0x526720005a472000564720005e2720, 0x5e2920005a2920005e672000566720, 0x5e69200056692000526920005e4920, 0x5e2628005a262800569320005ed120, 0x526628005e4628005a462800564628, 0x5ec62800568628005e662800566628, 0x5a482800564828005e2828005a2828, 0x5e68280056682800526828005e4828, 0x5ed228005ed128005ec82800568828, 0x5a4730005e2730005a273000569328, 0x568730005e673000526730005e4730, 0x569330005ed230005ed130005ec730, 0x5ed14000569338005ed238005ed138, 0x5ed248005ed14800569340005ed240, 0x9906201091062010890620100569348, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010994620109146201, 0xa44620109c46201094462010b946201, 0xbd062010b5062010b4c62010ac46201, 0xb9882010b1882010a98820109188201, 0xb5482010bd082010b5082010b4c8201, 0xa44a20109c4a2010944a2010bd48201, 0xb54a2010bd0a2010b4ca2010ac4a201, 0xa44c20109c4c2010944c2010bd4a201, 0xbd0c2010b50c2010b4cc2010ac4c201, 0xa4a220109ca22010bd4c2010b54c201, 0x99ca301091ca3010b5483010b4c8301, 0xb4ca3010b9ca3010b1ca3010a9ca301, 0x944e3010bd4a3010b54a3010bd0a301, 0xb54e3010bd0e3010b4ce3010ac4e301, 0x920c4010a4a230109ca23010bd4e301, 0xbd0c4010ba0c4010b20c40109a0c401, 0xb5104010b4d04010a49040109c90401, 0x924e5010bd504010b5504010bd10401, 0xb4ce5010ba4e5010b24e50109a4e501, 0xb4d250109c925010ac525010bd4e501, 0x9ca25010bd525010b5525010b512501, 0x9a506010925060108a506010a4a2501, 0x94506010ba506010b2506010aa50601, 0xac526010a45260109c526010b550601, 0xbd126010b5126010b4d260109c92601, 0xa4a260109ca26010bd526010b552601, 0xa25070109a507010925070108a50701, 0x94507010ba507010b2507010aa50701, 0xbd107010b4d07010a49070109c90701, 0x9c927010ac527010bd507010b550701, 0xbd527010b5527010bd127010b4d2701, 0x9c928010ac528010a4a270109ca2701, 0xbd528010b5528010bd128010b4d2801, 0xa4a290109ca29010a4a280109ca2801, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0xbc000000a40000009400000084, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x5640000055400000334000001d4, 0x5a400000594000005740000056c, 0x674000005e4000005d4000005bc, 0x6bc0000069c000006840000067c, 0x6fc000006e4000006d4000006c4, 0x78400000774000007240000071c, 0x894000007bc000007ac00000794, 0x8bc000008ac000008a40000089c, 0x8f4000008ec000008dc000008c4, 0x91c000009140000090c00000904, 0x9b4000009a4000009940000092c, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xbb400000aec00000adc00000ac4, 0xcec00000cd400000bcc00000bc4, 0xd2c00000d1400000cfc00000cf4, 0xd8400000d7c00000d6400000d44, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xe8c00000e7c00000e6c00000e64, 0xf0400000efc00000ef400000e94, 0xf4c00000f3400000f1c00000f0c, 0xf9c00000f8400000f7c00000f64, 0xfa4]
private def c_4_0 : List Nat := [0x57976eb198a002ea1474b58ab75002855455ba80128830f4e0007c26cdcea4435308f0c30f151664d00339e45d9b802db0b865d556ac0bcd8016db75bcfd389a4de6d0d00434fc7e, 0x8b8000e107bc5800cf7997a2a001e1159f14005b4fd7abddbadf70b8dcae7749b5f2fd7fc01370314c16109a008743e23128a4562d178c1ff0a7c0b4e078514487870829b9a806c2, 0x5b4fd7abddbadf70b8dcae774be5fa730dbfe009b815060b084d001fa29388a9aceac32f1e22cabc28101a1bbb5dd5f78bcb022e1450074a68850001843b54a80aaa0003a9ae55, 0x5b4fd0e87936217abdd128d49a552e9d6eb7c36753b9e4f6e171b95cee9369f53d40144ea94aaa0005b4fd0e87936217abdd128d49a552e9d4fb75be1b3a9dcf27b3e72348aaa0, 0x15bd5820b8c0586c5041c6400d78417a30000faf97e3a86802432372001416d72294290b861f5a40026db514a255ab0388d5287d4000b69fa1d0f26c41409a512ad581c4ea94aa4d, 0x8a02000944188d62005795563180402c22f6040009abf5f5b61a8d50210fc1c521d1c4340c432325557809f6f107b0643148a810da94710002c362820e42000c0d0e8b1011c00cf0, 0x2800184933c06c18897708466df0d0009b6d86a3540843f2f97ee2519d1c6a41a06a16083e05a6eb128bed5e556b158bac204000066c49bec004d5f5b61a8d421fa2a0801011f6b1, 0x26a10fc88410edc60026db61a8d4242e18cc771f4aa0b8c388007c10a0c2ccc2a95d6eb70030d280d0b3b8f800b69f89a848dc723b1e92391403c2886840820da262833858d8a0ad, 0x4246e391d8f491c8a086a341050012dc36035e0e57a8322820004db6a34047e7188072935e944086d4a2dc000826c36da7e4246e391d8f491c8a0282de2a759bb8864e30a940016d, 0x280009a08b6a11da7e6d58ec850b3da2d36ab5db2f57dbf5ff0181c1e130a1405c0d4000b3594a000b69f89a848dc723b1e920223f229002000d204020000875bb0e808005b4fc4d, 0x414114ab560711aa018c0c5109851e81000b694158ab85c302ea000134116d423b4fcdab1d90a167b45a6d56bbd5f6fd7fc060707848dc723b1e9048a4d2894e16d8a0468a06303, 0x92800001562ac38ea550654000009f8fc002a08512b3039acdb012800002a22680003400980002ab05000111a954ae7f52b004c03149c0040001053cc020009930608309802da4d, 0x3f021821f141e5c2c72988096d55a1614400008c558ab5137c2104778a80a075dbf86e37001f8107b2630c2104829e54400009f810ac558714a50553a9407b263a58653100411105, 0x490f534a5550dc324f6f8418a283c8a8c2e1599aa2c370000558ab0e2693a3d1e8003c5735acd400000ab1561c0fa494a505528062370b8649e357437c20a277424f1153b4586a00, 0x2f1e04e892b01e2d013aa8801153c1da2c5600004fc088743e21118944ebf5caf5746e000082158ab0e07d4a35424d13535500ddd47b74880ac6a590d400011aa126935562ac381f, 0x9a9554aa0552ddbeea0817d8b092789dde0724af46a002f9e4546170accd5162f800fc083d93032c308414f07984adc007e0443a1f10280dd447b264e186100c9e20a50000ddbf15, 0x492ac00083f12d24003f1451400099346a3d2f9fc6e8142a1c007ea1214007ea0a040001a19fc00014517c00011aa14feac558713a3d2aa487a0000ab1561c1aa350287284d1343d, 0x773d0bcd27138d70b9188e9acb534b48000145b8c00da7087620e2001fa1ee1001fa1cda000e072b869001869406b14007e1db08000196304007e96aec00083f12c88f22580184de, 0x80bd1707730c0172cc188c40008a6c4c0001a54480008a44440001a2430007e8f42c007e8ec0c00018e3bc00018dbb4004b5db058492792ad147638c0a02df4a1dc1207440293cc5, 0x60b0924f255a28d87623a4580c5019c910ec75894e8836903416027d460000152b48004b5db0524f255b4a2a3776bbe070b8fc328f11895322631361369e31002ed83151bbcd9f02, 0x7bd40d197fc0a46ff001f88923001e4f0e090800144b399c89b18000c514c34a1e4f0108492c008a5592c631881406331a3e0286200041f898b74a4680073393b1d66e8c80096bb, 0x18a48180b9337428cc30339107112ace500000c9946a639498005a9249800014f26ccf24000c4e67290bb1d67469461fe0b6e85030fc031bdf4ff001c8e6ec759d1a518493b828dd, 0x1c4d80001424b40001b0ca0011818a292473393b1d67469485ff287738028dd95bcce26f9bb39eb2c2e18daeff00005372c0005906b19538e5600040c254007f9c8e6ec759d1a518, 0x533b9e87c91b38ccc2962a428ea6b964240000a75525954800628a49461fec34a12d8a78094a1e92367199852d965896a8e7f800028b470751c0084c2a6c6215ad56a00008b1168e, 0x4d0f66a91918f99c3e00005349a00006693400369c231452498437883384c549c07910b304ce800929697e30c21ac0d9c4d85c8e3f39003b5df18003fc628a4930d284b3c9e0240a, 0x5480124ce614b25b3b77049fe31454f2193da2cac4cf337ae9621b54851d2d72caa4000151cf4012d9a4d43c6b59cf0001218a48f1287a48d9c66614b6c41e35ace7600494e67534, 0x8c552ad2b76800107eaacac0001ac3bc0001a9bb400083f56952009dbb824ff452a646bb80b06573d5347c370b9c40ddaef53002566f79cac0012452499cc296cb153262d06e7b38, 0x865144ca69dbb824ff45249072a79bbcdeb15d4ac00eb73085daaf2b95542d70a3bc00d274861da00adaa676ee0922924ed919ad9cf36105a5b385480176ed7a47d835985bbe0757, 0x91c0a02f43b8150aa4409b970b975b983eed0280002a452001530c534eddc31494b669459a89a472b0d859e6077abf5753e47c191e00158391e8f0005c688f9f0025b349ac8c62a9, 0x92e40477000051a12000c524121f014187796b099c88918a57005000c4243e029e514929d4d26b236718198d96c1a43e1405c202d2a419dc00014e87c00ff492995213479fd84ce, 0x69b98085a59a74007e04274990e87940611057a0c08b759950a0003f020024c3da11b0d9181a5069d0dadc321c39b994e584e80118bf0e0e64cb347800028c460021aec759d11a00, 0x3b0c51e3a71af838291ca9180b312298e6e976bcc28a712002086469b50d0a700020fd1a2815c988359858326d03bf14c0004140f6734e8857c3611b98a000041f8987b4185832cc, 0x9ac8d143186514f0c313014086d759bd62ba148000a314524a5b189cb0a06ce85c8cec038fa20ee8d69091864b629e05c9e84accc82400016729296b099d233b80d111881c2e3e47, 0x1222853380d81408313c9e21237084da58b3320c4002418a2a19453c0a5e72a4191c36290024848da70c42693591b39143186514f0c302a0c08f3599724c684e91c00246d3862134, 0x20fc4c1480002ac120000a0a1f12c0a001201514299c010363161bcce53a0f4f24ca64e91c0a0004468f6160d86408e523accd05a6a11c0008009f86023422f87288410ec8e00, 0x188000af318a44151a1a8a47a240e3987cb39508cbe121c8cd5adb1432df449233f07c001e82a34357321ca85a4d350d03e00020f63d001cce44d1a800151a438d47a5f2a4a96631, 0x711c007e1e118000a438c47cab394699f2d9a2683b35341a964410009014793c426140e1f0000a870509038f314c68623e0ca0e70991b4b4be122a0e466a156b6c824f142c1e249, 0x1f000fc4520801144630b60c842638c4003e558910e0a8b01cd476808a0000543828481c188f956728d33c82465145529182f8488e10818a18f0b6547cd4f97b92448001202a130a, 0x81c601200028f848871a9ad56935dc7d830b2a17607180f09912b2048240024438288e3e249ad771f60c2c6f038c0f800df8d1240024438287cab3946850941890512bb15304bea2, 0x1fa624b000226047000065e3e001fa5c35000240a1b06841049384874bd2d1400012414a314081003bd448008d2ee3ec185a8a07180500014871202634491425082bb8fb0616a2, 0x4e0a000098d02848cf142508d2d608d47c47259366661340fd805f559e2130a32038f4875a2c114d40f81830f105001541f2a87c000817a28002c15a410e0035075645f00022644d, 0x240a0a392ad26793c06e130a0721c6b3c448de30be8188616db8f8ccd6cf050000a09051c956793c425261b2a1925a356c4e1803f1a80269359442615620728050d8310d40001, 0x1f802df4a1445e371e26cc8c73c9e2122f001f8023c2126c6e003f1459e8917a0058c73c9e2122f00004104a1a9d86ef27b8b116ba178bc00793c0ba12ba160dc007e2292a0235, 0x50f0360d4124d1c1d96c60a7034f42d6b1f901aa44ce1f0f48acf9481064ee1e00011272280011251f0000a09052245e721e2ad260c1e00014720f2adc67816424780017a50522f, 0x110c8000151bb14a741e000153d860bc3a8911b8e8a270e8005e5a434b162460e800120a1e0745e7293151560c961e0c9090500012051e028360d4124e481d324b6125e0e8000a09, 0x228815ebf8b8e8281222800133d760f0e81475114000902874368267acc7a369b0ba0a3e00014121d0da4d040d054f4e62590bb078db599d02816021bce2dd6bbd5e463450c90cbf, 0x6b320b211690440058203107c00048143a1b49a08150c1938e8a3845388f0b3794d0eb35190000a0919074369341034150c1f0108b4545388f0f29a1d66a3200014121b49a09dc16, 0x380f800054c3489e70800c80017272582e0004844150c96918bd4788c4a9913a79cd28c5084243a0004814153d0e86c1a824a8ca4d241b9907d093c17a5ad914228d1056a9f49d07, 0xb80012ec75b6ce8d2750507c0039bad805a1fb6064000282556110506c1a1063c142e197f0f8e6407636dea320a00a0017001c8e6eb761b8defe200000a110bbf814e819061d500, 0x4106c22793c19a130a32039688710000220a8605cf278174268a1096a0c8c17002ac3a8a0b85c0009792ac220a1c38a69353a85d0629188c87c6c103b95e680f87028a8143a9ac5b, 0x9a0a462329a8f8482863909b0680fac9681c36241ea3a032f42e000481414174106e1820558768a27418a4625e190f822646c1a07e1f5a0701e284821d943a632d88628000141217, 0x93b924a24000240a0a0ba0836890e87c58205688000050ba2458110e03d3eca293212e6214ac19e4a1000024d24687c000a865144e1d000240a11054302e820d881561da289cbc83, 0x9b890f8732bb78ba1a140c04c834406c3400041ed7cb83aacc6c23730a0007e398843483599100f010d000027e041ee6e4c01becec6c1d911bc883c099871b2bc71671d10c7a531f, 0xd0000a060c3c45ac824139e01a0002609050a82000090504438a40b960d2eb6e00430d700802340128004007e00820987b0d21060830b2dc32732bb99666f36bf002003f020987b, 0x63804162a652f8a4221d25db82912020ef010080112361a33c804a4a02000050485d041b4484415096389e5a1f0e27d1801040695c524b8a448cf3bc049401001fa2824000e834b0, 0x5585c2289128e0731a4a4b518be120e8eeb8068001217088342008598100ef504000120d0884212015585c4a388d4b59e5603bd4100002825561708829041b448765a1f0e2911820, 0x95385e71006cd0eb3507000466f5d034001e2a4b41400009245e0800024150c08804f27890d16130aa3cb4200e43c457d12a8d32a113008002e11050041089068e0381f008001201, 0x74bda32100002402ee0a03e10dd788cce0be7b0ac20000082820eb2d08c22b0951bde60a004b4ce5a11af9683908800020a0715c421057bccda1000024ae5008000033d11b8db438, 0x678f404ee080cdcebe1a08dcc030002402cf1e80c053768bea146501000020504a325a820612548100180964bc2e8e9c0be10844000104cb4184977054281084bd4ba066b3c4b665, 0x8253e494103006da0f4a9c2f3884d26a7506bace66d77055de03000040a0941030932d8c232070b0187c251f1d1ad7ccf108cdb603000040a0996c62070b462081849089ca3e6b, 0xf4f0e5180924e060c85c7cd6cf0188466db018017cbf1d00c0001029253e03128e0729396c6118be818e8470b0900a3e6b678f46ce6010000209062325a49523ac2002368080005, 0x3a348389f2c2c00c6f37345f4f8328080002178383d3c39461c70311c2e3e6b678f46ce601000024901071420309c303ed240d14712a42bccff349a9d41aeb10954daaf010000a09, 0x8405030fc04000020604924e473763ace8d20583dea0a000087a197e820000302a4c0c0001024360300008060200005128314919e72d9a1066a0300004100a012ace473073b1d623, 0x280e0700008020601c98e4732e01dd6f32d0f432d403800060601498e4732e1c40eeb681680e0000925860a0500006051ba541400010180209021240e72399c5d8eb3a348100a, 0x388287a16673c9b6cc3002800060181404090380408084a8d586729e9bce63c0502db6f50a1e9af066498c9ccd050000c03028080209020212a35619ca7a6f398f210cb0a13df80a, 0x200802c3008000406018940400018150403000080eb3010000829020000407678100002048140604042541402000081206008d58673]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 666115 1281952 autsM_0 autsA_2 autsB_4 specs_4 [] 9 9 511 63 327 39 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1281952 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_2 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,1,3,2,5,4,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 506784) = true := by decide
private def ptags_5 : List Nat := [0x5e4710005a471000564710005e2710, 0x568710005e6710005a671000566710, 0x5a481000564810005e8710005a8710, 0x5e6810005a681000566810005e4810, 0x564910005e8810005a881000568810, 0x5a691000566910005e4910005a4910, 0x5e8910005a891000568910005e6910, 0x5e2618005e9310005a931000569310, 0x566618005e4618005a461800564618, 0x5a861800568618005e6618005a6618, 0x5a481800564818005e2818005e8618, 0x5e6818005a681800566818005e4818, 0x564918005e2918005e8818005a8818, 0x5a691800566918005e4918005a4918, 0x569318005e8918005a8918005e6918, 0x564520005e2520005e9318005a9318, 0x5a652000566520005e4520005a4520, 0x5e2720005e8520005a8520005e6520, 0x568720005e4720005a472000564720, 0x5a492000564920005e2920005a8720, 0x5a9320005e892000566920005e4920, 0x5e4628005a462800564628005e2628, 0x568628005e6628005a662800566628, 0x5a482800564828005e2828005e8628, 0x5e6828005a682800566828005e4828, 0x569328005e8828005a882800568828, 0x564730005e2730005e9328005a9328, 0x5e673000566730005e4730005a4730, 0x569330005e8730005a873000568730, 0x5a933800569338005e9330005a9330, 0x5e9340005a934000569340005e9338, 0x8906201005e9348005a934800569348, 0xa9062010a1062010990620109106201, 0x9946201089462010b9062010b106201, 0xb9462010b1462010a9462010a146201, 0xb4462010ac462010a44620109c46201, 0xa9882010a1882010998820108988201, 0xbd482010b5482010b9882010b188201, 0xb44a2010ac4a2010a44a20109c4a201, 0xa44c20109c4c2010bd8a2010bd4a201, 0xbd8c2010bd4c2010b44c2010ac4c201, 0xbdaa2010b5622010a4a220109ca2201, 0xa1ca301099ca301091ca301089ca301, 0xbd4a3010b9ca3010b1ca3010a9ca301, 0xb44e3010a44e30109c4e3010bd8a301, 0xbd8e3010b54e3010a48e30109c8e301, 0xbdaa3010b5623010a4a230109ca2301, 0x9c904010ba0c4010a20c4010920c401, 0x924e50108a4e5010bdaa4010a490401, 0xb24e5010aa4e5010a24e50109a4e501, 0xbd8e5010a48e50109c8e5010ba4e501, 0xbd925010bd525010b4525010a452501, 0x92506010bdaa5010a4a250109ca2501, 0xb2506010aa506010a25060109a50601, 0xa4526010a49060109c906010ba50601, 0xbd526010a49260109c926010b452601, 0xb5626010a4a260109ca26010bd92601, 0x9a507010925070108a507010bdaa601, 0x9c907010ba507010b2507010aa50701, 0x9c527010bd907010bd507010a490701, 0xbd927010bd5270109c927010b452701, 0xbdaa7010b5627010a4a270109ca2701, 0xbd528010a49280109c928010ac52801, 0xb5628010a4a280109ca28010bd92801, 0xb5629010a4a290109ca29010bdaa801, 0x240000000c000000040bdaa901, 0x64000000540000003c00000034, 0x14c0000013c0000012400000114, 0x554000003340000017400000164, 0x594000005740000056c00000564, 0x5d4000005bc000005a40000059c, 0x67c00000674000005fc000005ec, 0x6c4000006bc0000069c00000684, 0x8a40000089c0000089400000774, 0x90c000008ec000008dc000008c4, 0xabc00000ab40000099400000914, 0xbb400000aec00000adc00000ac4, 0xc0400000bec00000bd400000bc4, 0xde400000dd400000c2c00000c1c, 0xe2400000e0c00000df400000dec, 0xe7c00000e6c00000e5c00000e3c, 0xefc00000ef4]
private def c_5_0 : List Nat := [0x3b8029d4fa80014aa60e8794f4f004367747a4d329b4e004524a55a68020d1492cd2954b57d30002a19881b34b000fcbcbfa50021b3ba452400af648ce900089c965c01241ad2d47, 0x9d98d5c2f1aad5021f0aa9c04c7749883e0052a981e1d0faa03e003cceea28152a989e50078752e81001e676140aa9ea200643a8c73c0040a067d3f410f2009dcf0f0003b9e0f2f8, 0x31dd26234800d06a699a4d0003e9fa08a50051a7d3f4b8020c8040002774f3ca042a97482e86a81004ee9e790aa406a3d5ca5c013ba79e608ea0a07d1e341bae5020062ba27879, 0x6e294013b3cd3c2aa7a8a02883501215d2f82802c90045e8f8d4004b218463e001dd4ac5343c1d13ba29e4f015a8a9cd20204224743c482d60d464bd128143a0d0874001e0f9783c, 0x44b14d0a6004ee9e7940514ee81a31e12f40a0d0a866a0aa9ea23a173e17002152d5deeb0f8e45c009dd168c80a79e4ee4852a597e040b0a81aec5ab81787c17359d27117000d673, 0x4a308e2487c1a800ea3bbb278ab650dc5eb745210804c608e8013ba79e501453ba068c784bd028342a18e82b51539a85ca674be0164852a5808b5760e0d2c517000ee02042d47a38, 0x754ee9e79820514e0c3b87cfa80242952cbf023b0747c35002774f3c9dd4e150f41190ea7887c18123eb58746a4225c9e52602085e52002dd0849263052e001a0dd10b9414188852, 0x1f8b800773c2043f3d0f80276803ba060f08a79e45d04643a8281f53948fa0c353e1e8161d294cccd44c2462b8102594651362f43e006b1c5284f263054a00751ddd83a3d8e8002e, 0x86a9d1ea10f2353e24350003e77973ddeb4f4000a2ca78a8c61d0f5a2c91f101ec451d120f2853e24290025c808b4569f2f83cc6113284cce962e022bcab4a188025c808b4550c8c, 0x3a1c55ae27c1589073620f82c35708f4003c1e8f0010d4053ca478501f542027c12008734b1e00080a7948e871713e0dc4802258fa0086a029e6a01075f08d4f920089643098f000, 0x2aa30f000241ac14961e8021a802909cd4080ebe11a9f240292c861309c007886d3cee8e500f156b51eab920bb13a85c8757115d88340ab5e780b7609c00771e2d5014f290a1c827, 0x4343c8d43a029e8152d287e9609035fea50004826ef090015ec9180e5aaa5003ad7e4e408021a524009c7af80423d4e871225098783eb94eabe0904dde7800098aaaf3e8014626, 0x241ad2cbf0203420ec138014a81195287e644b3f81a3b002bd923b168c86cfb19000aaaf648ec46291b37d4a0013c350e802907c7af80429c3c8d1e1e174a52aabd92231c8d9bc78, 0x449a18aca4cd285ee0678dcb8db17801c0cf2b0dc014f0a0bd4e151780074ea3bcf0f6ab1b8bd2e2f002ad6a829e1902a3558a14883b001483e7786d3d0087139e11c3c55ae51a3b, 0x7c4e2fa641903487c1dc554a5c268d0ab628f07083641308e46610e8002783148902f92804d69617800a42f359cd402f0053c4f0629120ee965f8101ae776058207c7f8a8763c, 0x17d220d07840ee12a04d17476001d07c4e2fa43e0ee202aae134682eaad8a931c1308ec86111876000f89c5f4883149034c9d0ea4f269c8ec7400834d66d379c268d06768bfcc23b, 0x4b17400278341e103a848ecb05b1d001a4d13416c00e2719d87600a68bc4e5235880aaf80429d361e4c96d244521a19849409150e2be1d0004e1f17d20743b8a494aa2f000e83e27, 0x3708d6a264f8743ca7090005e278341e10520f8e8ba810917a130a8642c2400179484f061d175f0080fa04ef142d9854e9b0f264c8ec38a51464c200498212001b0b2da38800900a, 0x7215848b00d000aeae110956a270041e101f000783b252da64d0ac630f034b51f0720a1b51270ae1a00495226a50c1e11092da6cac1e001dc3e5213c185e12a4120143d2ea1a4a3b, 0x212d4ea34e9b17a0c7506c2ac66f97036004b2fc081306bb43a0009068d72e7b44a9e80024585d15104461d0f88068001292a44766e7b1203c1d4f9c035090fa347826561a19427, 0xd0054e14700dd9f0565aa8b83549ab90a460d8029ebd6d0682a5053a152a1412b819e882c8680012643a9c2662d2b1103c0d000341b89cb802484b004001a0953d001d243ddec02, 0xa784834487bbd8040425a9c5ca3362f418ea0a9e49c316cacc5a3c5c8680147a78492cbf02035ceed0b1f1d8070d06c2ac875384cc576586801474b53d7e0d0239c24ed0b1f1d807, 0x333b4020051270ae2600281014f1e2acd09a8487c4aa2480a04a00091a18c25754f018ec128002a7e79094008c1f0a56c240051d014f021b9183b101ad530e8943e23100d8028e80, 0x1006c46366a0305aef1200100af1d88c35090f86c48005cae8781b0053d0e5ba415cf2dd0a868001200d1e9e800d06dec4835a8076764f8900e25472243e6884b15a2260c321d40c, 0x140029ea7520095457302f44a0000b31f012a78914e027b0944e281da895457120015ec91b0ce05033f8a0006b102bc4e001200592af0da4046366a0b05aef128029e0164b315e24, 0x86a010e3fa7d292cbf06bfdfc7c1200002af64d2500241406c6c79272052c3216a3838137d8040001a48929ec9662bdf148141e68a16a32585451778942a0c822f4289d519b0acaa, 0x20bdda7b148029e04761c00e9f17800030d438a036801f890aa3b1f08e9ef85c3ac44167239cd82e000061a871406d003f12154763ea7ba9de04738d42a9014800bcff7f1f05000, 0x8f05804f453854640014c183e011dc24b05b17000021286a1c374f400fc48551d960463e148345cb8778b05200a78119668651c00e9f17000360186a010e3f12154763ea7848522e, 0x7c39da8023629d369472924aec81ea6420187d10c006421b007a006ca042c791d0029e0117154b63206bbc18604e0c8014f008b8aa5b8a8a60d1f9045e31198d46e391d2c3e17ad4, 0x8304864047b12086bf0e83424000953c6404768a60cf6240043abf1419d341d000b8d6430053c530600849f0321d03450430b3d02aa7013b426674d0c8000114c1a9e321d034505b, 0x2d90864f8a7a049c617a2f486e70aa71485717000046c5190c000114c18241d1fc7e41158bc60b642190b8b1195e938c2eb170005306009207f208f8c800294b2185c200e8029e29, 0x5390029003d9ea770e802a00101848000114c1825149a5369401000a60c01a78483a3f8fc54b7208bc605c79a2c668d26944a6552b964b44c1564374ae12000b8241d008a60c3f, 0xa700cdaa21f000534e00d412c861f06c3e20934264e5b151604c031739c2a3219b39ba5719000534ea82192c3e0d8803f092d898b01568414ae1472274ac320054019010597d3a2e, 0x6239c920330bac3400a7006a08c930c898030d39c5c2d0dc9c5403005402a1a0d88c6ce16815c340014d383f098fc8091480d3383400a7279445726000524e24800524821802a001, 0x72360e80c29bb01e0f005393e5300540180c000041209005402a150012098142714810e9798457cd629844014e5014800013913801500a050014e51130014e5392000321f0748679, 0x1b25d65a08bb4b62633854b9050f0500600a7268b80064bac22612d968001a1f0c8923f018444c156eb38ae03005384c260016d54111b2307e00148fc22003b87486110a824a44e, 0x8c9a8228c1b06c406c52278da571f80c0001369b4000319126326a08a30f2360d88024151fc10289d51958d80007b0c345d3500053172e8029d180d0029d1507800643e0e90c340f, 0x218746400a801008001900c861d091b8daa40180006322d1a80600649a8e212738502b053500064112d961486c2b9c4014e4e1b000320896cb03f51958d400a726c7e00018c89279, 0x37324225b21169d647240fcac941e9c40c10760f4000103018014e4c9c4003206b9cd41464bcc225b21020b84733b048e000684c10ed04002a00d06800d4493c9b801500b1a80004, 0x41a2d0a461c0001afe64abcd42a7d1147239005391a450016cd8712ba548244601100003191b992eb2d044b6421e84890027985ce26422b007a000a0402efa0b802a002010000632, 0x769dd8a68321a59e0831225ae3c22ad4543510af0100002009e639000a0c8711c000900306bf8885e1c811ceec35050ef0567bb426386a9c06ee0659bccae91b800fcc6342207838, 0x40402e191cbb00e0579814006a0cbe83200018346e38041a8f2e7025215e45180200003068dc707c2432408e7768520a083f3589c95281198208000049a460000c1a7c7fc1472e7, 0x982192d00bb2caee1358bc1000a70bc5e000280c1a1273854d4ec3bbb42608683f80f053419910d81e0416c2a1a0897817005391c10000a0ce5c04000240d03041d8070000c1a48, 0x681dc12130b8f020890f9a212ca3595dc205000a43e1f0000c1a0509020f8ed3bb9c2a6a038e1a0ff82aac8ab5318a868d85e0882e0038970d01300014060d0939c2a6a0ebb0eeed, 0xe8f40abf6c030904c051ac16c42c09d5e1b11840000501850d4fc05802a00b050003a3d02afc06e7769a9d66b051cca409001e8f70104000060d028483ae7350540e083e0e1dac9, 0x72030ad01050fd15091087c3609000f40abf3589d5e1b118bc001524028160b000747a055f80c2017553104622352f20a34080007a055f960aed32fc04188b360b0361f13c242e00, 0x90107c4875808d4ee3c82832442ad215e1b11808003d02afc060804848086d1f1212aeb01004d4ee0503982fb2a0710492099f402000092802001e8157e1d0484016c42c05c5e4c, 0xf148ec536a81830ec0800400090101406e705032020300024066a0a8520a030002098098487c360b11024014e4802c00082d8981200010747a055f8bcb0552d82000011e8157e03, 0x540100800058a23643020001b028300d0180034bc2d46018001b050ac0606005390e050000436126a3101802808285603010029c8f018001a6116a3004001e8157e01010201203, 0x939c2abd0100c9e06042a83a0961105a0984a01c5038388fdb45903800864264824000882850684f42020006a28a600c0082c10d44919a1806000086c0415032f411050a0d00602, 0x462745a5f5501c0003068083e612dc2422554b01c00030600a0300068a9188608984b6060000824e70a80c0c140180002bd0939c04150193c3a0603badb20803000026b1d8200001, 0x1002a0291d03800120e818041f84c2a170c2a830180014d281800030083e030480c0109089552c090001c060c092305caa620d82afd0180006060516c7e5f030000606050481a07, 0x12840002d6c8da05033f83800015eb50a2c92192c3a0c000040602030357ad40a1a873056791ca0c2429006aaa038017e0e1901800022400c00120e8083e0703424060c138397e43, 0xa743824000100c0e8c4f258180a074cc2012249e5f21408000b4d9218b422e60dcc42400a74bc220014cc82000073645a2a0d8380003010292c493c83828510dba4202a80838014e, 0x60281c608001000010201417201d89c2000a747c16000802d18af020203a04000080203080ec40120d82c26150b44810c91b350142d16404160014c442c0014c402a00a743c2600, 0x706821238e4682406000a63612005423a100000408240f8252c0b2d90e4242072f6466108024002940840002991038014e92030000200931c4e33a81c000201810b66c0801d1896, 0x581427210580016059004c00090281400090582c00092d8440009011b004000301c085504800080712018221d18cc00c00008100624060240c0d5eb5050143502c1e5b1cc84bb1e, 0x1000020901af5a91e0a1a8720900024221004800120705c7012000484c24090002c12078d024000c0486812000604cba0c000241e0c0002c18099182c000706030000b028381600, 0xc02040116802000981810040001002bd0080004040890808000102c9203000080686010000a0603880060001808220905034c101]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 666115 506784 autsM_0 autsA_2 autsB_5 specs_5 [] 9 9 511 63 333 36 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 506784 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_2 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 1178032) = true := by decide
private def ptags_6 : List Nat := [0x56671000526710005e4710005e2710, 0x5249100056681000526810005e4810, 0x5ab210005a9210005e491000564910, 0x5e2618005ab310005a9310005ed210, 0x5aa618005a86180056461800524618, 0x5e2918005a6818005e2818005ec618, 0x5a89180056691800526918005e4918, 0x5e2f18005e2c18005ec918005aa918, 0x5a9318005ed218005ab218005a9218, 0x56452000524520005e2520005ab318, 0x5aa520005a85200056652000526520, 0x5e2920005a6720005e4720005e2720, 0x5ed220005ab220005a9220005e4920, 0x526628005e4628005e2628005ab320, 0x56482800524828005e282800566628, 0x5a9228005ec8280056682800526828, 0x5ab328005a9328005ed228005ab228, 0x56673000526730005e4730005e2730, 0x5ab230005a9230005ec730005aa730, 0x5e2c38005ab330005a9330005ed230, 0x5ab238005ecf38005e2f38005ecc38, 0x5ecc40005ab338005a9338005ed238, 0x5ed240005ab240005a9240005ecf40, 0x5e2b50005ed248005ab248005a9248, 0x566b50005e4b5000564b5000524b50, 0x5a9250005e4c5000564c50005e2c50, 0x5e2f58005ab350005a9350005ab250, 0x526f58005e4f5800564f5800524f58, 0x5aaf58005a8f58005a6f5800566f58, 0x5ed258005ab258005a9258005ecf58, 0x525060005e3060005ab358005a9358, 0x5a9060005a7060005e506000565060, 0x5ab260005a9260005ed060005ab060, 0x5e2e68005ab360005a9360005ed260, 0x5aae6800566e6800526e68005e4e68, 0x564f6800524f68005e2f68005ece68, 0x5a6f6800566f6800526f68005e4f68, 0x5a9268005ecf68005aaf68005a8f68, 0x5ab368005a9368005ed268005ab268, 0x5670700056507000525070005e3070, 0x5ed070005ab070005a9070005a7070, 0x5a9370005ed270005ab270005a9270, 0x5ed278005ab278005a9278005ab370, 0x5ab280005a9280005ab378005a9378, 0x8906201005ab380005a9380005ed280, 0x9146201089462010b10620109106201, 0x94462010b9462010b1462010a946201, 0xb44a2010b188201091882010b446201, 0xb44c2010bd4a2010bd0a2010bcca201, 0x9ca22010bd4c2010bd0c2010bccc201, 0xbcc83010b4483010bd682010ad22201, 0xb9ca301091ca3010bd483010bd08301, 0x9c8e3010bd4a3010bd0a3010bcca301, 0x920c4010bd683010ad2230109ca2301, 0xbd4c4010bd0c4010ba0c4010aa0c401, 0xbcce5010ba4e5010b24e5010bd68401, 0xbd125010bcd25010b4525010bd4e501, 0xbd685010ad2250109ca25010bd52501, 0xba506010b2506010a25060109250601, 0xad126010b4526010bd506010bcd0601, 0xad2260109ca26010bd526010bd12601, 0xaa507010925070108a507010bd68601, 0xbd507010bd107010bcd07010ba50701, 0x9ca28010bd687010ad2270109ca2701, 0x93d87190bd689010ad229010bd68801, 0x631820004b18200043182093d8839, 0x6d18200063982000439820006b182, 0x6aa0200062a0200052a0200042a02, 0x4b282000432820006d20200063a02, 0x43a820006b2820006328200053282, 0x6cb0200063b0200063a8200053a82, 0x4990a0004190a0005d3820004c382, 0x6990a0006190a0005990a0005190a, 0x6a10a0006210a0005a10a0004210a, 0x5d10a0004c10a0006390a0004390a, 0x5b18a0005318a0004b18a0004318a, 0x4c30a0005d20a0006ca0a0006b18a, 0x6dd0a0005d38a0004c38a0006cb0a, 0x5d1920006c9920004c19200043992, 0x52a1200042a120006d9920006d192, 0x4c2120006aa1200062a120005aa12, 0x6ca920004c29200043a920006ca12, 0x6dd120005d3920004c3920006da92, 0x5d39a0004c39a0006cb1a0004c31a, 0x6daa20006d2a20006caa20006dd1a, 0x6cb2a0004c32a0006dd220005d3a2, 0x4c3aa0006db2a0006d32a0005d32a, 0x5d3b20004c3b20006dd2a0005d3aa, 0x240000000c000000040006dd32, 0x64000000540000003c00000034, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x334000001d4000001c4000001ac, 0x5740000056c0000056400000554, 0x994000007740000059c00000594, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xab400000a6c00000a6400000a54, 0xadc00000acc00000ac400000abc, 0xb2c00000b1400000af400000aec, 0xcd400000cc400000bb400000b34, 0xd0c00000cfc00000ce400000cdc, 0xdec00000de400000ddc00000dd4, 0xe1c00000e0c00000e0400000df4, 0xe3c00000e3400000e2c00000e24, 0xe6c00000e6400000e5c00000e4c, 0xef400000e9400000e8c00000e7c, 0xf3400000f1c00000f1400000f04, 0xf7c00000f7400000f6400000f4c, 0x100400000ffc00000ff400000f8c, 0x102c000010240000101c00001014, 0x1084000010740000105c00001044, 0x113c0000112c0000111400001104, 0x1194000011840000116c00001154, 0x1984000017640000154400001324, 0x1ddc00001dcc00001dc400001ba4]
private def c_6_0 : List Nat := [0x11088002211b5448256b08800216a8904ad71100042226b884004b2613000c406130000f799389ef4258009a4b263d41e000702d900c00034160c6502c000e07b241c00b15e169d5, 0x64802d978c0697464f0069f51a9b65e6fe26008403016761380180682ec02010065b45625a13401d526de6fe26cb8d8003613098003a133684c00061306cc02139886447393400bd, 0x5b2fc42b819850684114379b25d1e3a4aa002f974bd032e801cae80e901bc3400339a6281980068321900064336e8c80189013d000d6083cc00180b3b1ac0027b2569a36480349a6, 0x2362b164020ba08c002ae2714c8070ec438b5d10082e81d801a0b55c0c96cbf25179aed309905bc5d0e3ddd4e41d8ec00141a10450de6c97478f72f00176d02315404be640c85c0e, 0x6e3382433002d5703219ad97e147a84d9ad21389c00d05dbd1900e1d8c08cb55c0c866b65f8501e4a2aba082286f364ba3c748a000142009dbccd0e84c38f02a801a0215b2e864be, 0x13b4174215aae0642e5fbf4765e6f35c38137887000562bbf87600683a1a6e51590d74210ead5bc2e7e958aefe0e801cad368b8c362b0009c42b65d0c97c33163a056cd6d8444e00, 0x5a104019dcf900004e27b26c563d1d934b7bc0deb0565c189b0985c361f10f3682ede8c8070a04e300e8705c445c345c6215b0c97c116b86c24f20d000221a78844004020ba05c00, 0x31d86c1628e49e0026868957e2011b419d20deafb7c270009a1ace9048da3206834ba8d512d88ef0717591ab250009a1ace90747955be92db8cb763edf90b864ae393ca1180162, 0x2368c81a0d2ea355ab251384cbb0b041b42d0182604086131808c1628e00600023e9c0071ec040800023e1fe0723bb408006530d8e4f1cb8006fb7f81890ed0180072ed1f01a0239, 0xb08e400b157ac2c238000180869044741200351ae3c08000100c060074a3c06007379dcfe80111c888850cca04000138b09989800800e8f439fcde2a74f728a19b008002686b3a41, 0x1e0ec779c154000403120c5081c2ce687a91a09034927800095ead91e3a48842ce6b07ac1e9247091c865e8023800d0698f120000403020c9089aacc8e0042a0d094c1e80164b3, 0x4149687244482000389b4d37456596fec09d3dca0bc00dd6ef7a56000100c47af4741064840e226aa87a92a932548200004035789f1d04192103859c1a273447954db2191cbd004f, 0x8e476286338f324bcb23c3d5b5d3671b8f29e472b9248000100c09840e617319a9923b14311c64a0823a3a1f5d5682000a752a9aac47000100c472782090628442c712d2f1ea463d, 0x2610381c82246553d4d0100004c2072381e822b0489a494e247af43d5a080001812383144cdd5baf205554187a8c9000020240c08840e0735f85922686237c4c1000030240864, 0x56d64c800030240808840e2175f2413e463d4117e5143a518269253211e3b1487f30e2ade5d77946ce4f1b8fc8278000c6237c4cc0004321e985f00154f534278001204522762248, 0x416ea55362a8200009021909f081c1826c6c8d1d6463d3fcacc00002024c9080413d66b2b012217282f1ed0455dd4a8bc0004c20104f59acac0483d48c7a823fd0e8aa187ab28e71, 0x2fc8caa759b468d86500516408b45558ca0004810aa759b468d86400026105e411564660000e269361cac967bab01ecbc001c57d64b3b013c0009840209eb259d8090642f182867b, 0xadcc1266500026104f04120c14394192465fa2c80ca8191499166000010130827920c14394192463d2fcacdf4790514110b9819517565424e1eadacd75008e9e99400090250e5065, 0x840e216601ccd4bd34321be4713ab8f4c73f8491d1d0f56ababa5e00024bc08840e073589a4b8aa6591a06454949978000904420bc5591a0873589719503229328e1ead49d78bc00, 0x3024085e04420710b1c98262649c23ba71a8cab0e1573000271d43200012608791e7f2537980000902420724f1c42d5913abab55d5d471b213c631f1e53cce472f93ca300000809, 0x85d0cbe48a451152a893555028832cecd000048f6104f30121045fa29a21ea954558c000020240d08278f4c0484117e8b280442d594756ababa8e364ee6fd4e9c3a2a8a404f4d000, 0x2420a8660000e6b069002b55d5e3400012601e82210479fc94d08232d110c87961b6b540511940004049821068410e6b00885aa55126aad59028832d38ca00020248e601ec209e08, 0x49d38ac0004982465e84194d272878e0ab2d3c820d4a399a8ab52f479a8000932c207060919565a08adcc1206a00024105e3048cf337dd4209e483dd0cca0004c209e6032c3cd069, 0x1c458bc60002b154abaf17800084ca6931512b000120404178c1233ccde70563a9b2340800010120685820bc60919e66e56df9561038328e62e693943c8f253544cce66a1c8a9288, 0x2020723892cfcd66f56536631a4da711d501c801226f989ac004f8845c906a00024ac0623980bd161c4b4c46334ce3a66d8ac39446900188c66434800112293230ca002b0260d0d, 0x31589047300e67e663298a5b3e3f19e124800018ac090411cc0399f998ca62968e22c8c4b5049000049580c473017a2c3827cb4c465331a4d46f1c9927048e99b62b12510e40009, 0x1c810131132000903d43d1cc0000411cac952a9ce5b1f97c84f85e00158114f4da72a04f0011cbc48000e4130f238000c56048208e601ccfccc65314b47116242352f438819c7200, 0x3f1ee3fc4de70f7dc2e0704d400240187256021908e089125cd06a9fc7e8e553149e1486444f12b5aa9a78c4001c9222e3d339a61b41ada7cd400a149ce869001580d0696988ca00, 0xa7d051110a919eb15b501880056240e41204ae1aa0d2d339568f274121a374b3d99c000902158c8388d9ecd5ba3500010472402408563225cd15c9119470628d9f8f739dd1a8c400, 0x31cc40c00240e48e4f34578bd2730506923d9fd70d49fad98800082392072062b0112e68ae188c1272acb63e7d33428c86aad8180047040e52c6998190004704158c897341893896, 0x3000904f23820bc064b1a2b83d304fe8e5f431aa7895ad5013c60000208e561c8192c6896994ab2293980bc002382072482b13cd15e4a97a4e3d3047e8f494301a4262831861867, 0x103e4a0528207c0004048e49e483049c7a388d9a8f7460480010472b1228f3a4a020004703158bc553ac7e63243f18000060411d2e5e0011c10392b0192c5e3049cd2642ac88fb1f, 0xdc810005e1c9580806241824e3d8f820be0998c24c71843a1a965029414080007bb1f23722aeefec406834005e1c9580806241824e3d8f820be0998c24c71843a1a97a7dbec82c1f, 0x6f03c0809758340c550f8f4105f289604003001220a20000e64e1f0011c0c5903000ad2d068008e062982400390311f4fb207bdcbaeb679824e3d0417c3e0d2c16408df1f8eaf2e2, 0xd03404e2d03000064d0d1008da02712b3a41b1d92cd67b4da96b6b020008c4d0d6748240d013895b0d8ecf69b5db6e04da3d2ea355ab2eeb0060a6f8b48a026d6b59fae028bb5ed8, 0x2b9500e0600134359d01b201c04192fc8c060b10481a06d0b5d8b60f1289c2611ae05cde04be9c0d4128f80eb903801dcfc24824001918ad410002686b3a0364038824a270988046, 0x2091b41b1d99289db4136d76c036403808325f8180e456800c004b0805597b7d101c004d0d67406c80701064bf07ad8824a270988046d00182cec6d0b4101e11ae1d22e6f02478e1, 0xb681adc0bb7af6e015b8b101000025b16f6db75bee00605af43c230a822eec4bb01eea07005d00eef04002e77203802d8bc6408c1cbd030000618d090008002680c06000d67481b0, 0xcd60f1198c261f0b86030006d6cbf804200100341be0402003aa07cb020080605af42a1e11badaa090bc0008002e168b70104803aa077b02030080001f018c040631a0700602f77a, 0xb359c0d8cce63736f3cd6600c00018074368203580c00063005ce621911ce04000d8020100754080126116f771bd5c2de06b6db80200ea804983602116f77ace66f038c086370428, 0xc6e3b0590c1e470985c361f10f40e09c6009007540806682ec420706089d0d312b44102dc6634601d1a00876d40400002cc14b759adb1a84d7e080033d700203803aa0c1158ec84c, 0x2809eed8050cc58e81590c0400ea80408065db401821038205c0916b684e05013dc16d42eb31bc2f5f835a22a0400002dc670501a0012095ae0b00007aa04032eda00c111331981, 0x800020c60109cc432239c0400ea8041822260100cd05d8216cba190b80e0216e33038dc76086190c1e470985c361f10f40eaf888d171845ae120dbc8020000b41762e038c9b427, 0x40401807420100006d80100007000400004059e01000039d01003aa0c2608ac764008084d66cc646cf99c85a31d8c]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 666115 1178032 autsM_0 autsA_2 autsB_6 specs_6 [] 9 9 511 63 215 53 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1178032 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_2 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 517552) = true := by decide
private def ptags_7 : List Nat := [0x5e47100056471000524710005e2710, 0x5a8710005e67100056671000526710, 0x5e48100056481000524810005e2810, 0x5a8810005e68100056681000526810, 0x5e49100056491000524910005aa810, 0x5a8910005e69100056691000526910, 0x5a2618005e9310005e9210005aa910, 0x5e46180056461800524618005e2618, 0x5a8618005e66180056661800526618, 0x564818005e2818005a2818005aa618, 0x5a8818005e681800566818005e4818, 0x524918005e2918005a2918005aa818, 0x5e691800526918005e491800564918, 0x5e9218005aa918005e8918005a8918, 0x524520005e2520005a2520005e9318, 0x5a8520005e652000566520005e4520, 0x564720005e2720005a2720005aa520, 0x5e2920005a2920005e6720005e4720, 0x56692000526920005e492000524920, 0x5e2628005a2628005a8920005e6920, 0x526628005e46280056462800524628, 0x5a2828005aa628005e662800566628, 0x566828005e482800564828005e2828, 0x5e9228005aa828005a8828005e6828, 0x564730005e2730005a2730005e9328, 0x5e67300056673000526730005e4730, 0x5e9330005e9230005aa730005a8730, 0x5e9340005e9240005e9338005e9238, 0x910620108906201005e9348005e9248, 0x89462010b9062010b1062010a106201, 0xb1462010a1462010994620109146201, 0xa44620109c46201094462010b946201, 0x9988201091882010b4c62010b486201, 0xbd882010b9882010b1882010a188201, 0xac4a2010a44a20109c4a2010944a201, 0x944c2010bd8a2010bd4a2010b4ca201, 0xbd4c2010ac4c2010a44c20109c4c201, 0xb4c83010b4883010ad2220109ca2201, 0xa1ca301091ca3010bd883010bd48301, 0xbd8a3010bd4a3010b9ca3010b1ca301, 0xb48e3010a44e30109c4e3010944e301, 0x9ca23010bd8e3010bd4e3010b4ce301, 0xa20c40109a0c4010920c4010ad22301, 0xb4904010bd8c4010ba0c4010b20c401, 0xbd904010bd504010ad104010b4d0401, 0xa24e5010924e50108a4e5010b4e4401, 0xbd8e5010b4ce5010ba4e5010b24e501, 0xb4d25010a45250109c5250109452501, 0xad2250109ca25010bd925010bd52501, 0xa25060109a506010925060108a50601, 0xa45060109c506010ba506010b250601, 0xa45260109c52601094526010bd90601, 0xbd926010bd526010b4d26010b492601, 0x8a507010b4e46010ad2260109ca2601, 0xb2507010a25070109a5070109250701, 0x9c907010a45070109c507010ba50701, 0xbd927010bd527010ad107010b490701, 0xa4528010b4e47010ad2270109ca2701, 0xbd528010ad128010b4d28010b492801, 0xb4e48010ad2280109ca28010bd92801, 0x40b4e49010ad2290109ca2901, 0x3c00000034000000240000000c, 0x6c0000005c0000005400000044, 0xbc000000a40000009400000084, 0xf4000000e4000000cc000000c4, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x55400000334000001d4000001c4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x774000005e4000005dc000005d4, 0x7bc000007ac0000079400000784, 0x8ac000008a40000089c00000894, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0xac400000abc00000ab400000994, 0xbc400000bb400000aec00000adc, 0xc0400000bec00000bd400000bcc, 0xcdc00000cd400000c2c00000c1c, 0xdd400000d0c00000cfc00000ce4, 0xdf400000dec00000de400000ddc, 0xe4c00000e3c00000e2400000e0c, 0xef400000e6400000e5c00000e54, 0xf3400000f1c00000f0400000efc, 0xf6400000f5400000f4c00000f3c, 0xfa400000f9c00000f7c]
private def c_7_0 : List Nat := [0x13490f1b2000876251d8c006d37396c4007a1cec20082c5241310ed7ec000319413d5f000e470a8af0020a78398e884bcae80218d887c38010a8643a18008341eb8007a44ce713, 0x8710d3d5daf5996a8054d909b67388c9e47e5425c26374a09444d211000341b4ad9c01603c586b908848eebca9b1ae8910eaead6c84d388c9e4a84b88c6ecf69596cc00279897965, 0x89c14f15c8442476225d10ec70aaf5a0facab3da84400495a6d400359b1ab69004c62d151dd8ebc7db3a4acc0406285541eb4001007e69598009049079a40089c14f15c844247648, 0x5d578904a402a61cf1ae8d0e4a83fbc82c1f85d961e8656ba0201f0042e1b0b00339261f0f8022622829e2b908848ec8645b1c29caa1af1f6ce07b41fd420082a01241e10b56d000, 0x31a7a1c002796074ad868022b188ba840086a25390c00a65350c007a51e914aa49180144a31140022b21284400112e87a3f1db0c44002290c8ce51100227053c570770884889429e, 0xa3000b28b30185868c0044c441f7abd8904aa2116a0f1a89c88cf2a5a1a9e950b0d1eece49af518521a002261f241168e43a2542a319508ee1b0e4f59578341390930cd130d0001d, 0x21a85751a1ec71131f8e8f401131a0883ef57b495ef268ac5886ba6ea307ac344984bac455958aa936984d7ab7a306404b179a71702619a6044007a0b88e193b0640042219208ee4, 0x80226340f8887a458cd1c86a15d0ec440089888681f1e8ed7443994d26b363b2ae1a2e500f400f47abd84eca6e87486f79045a2aab00434acc23b000b250651580113110d22b16, 0x49b5a07695c32974d32d84e08d91b00091645f8497000809487a0061a6c7e024f2e938b81b0d801130fc526e011daacfa340044c3e34114526e011daacfa22004c402010000412dd, 0xa390deaf67b8ee1a9e5e09c641d211899a971313400f47abd9ef207cbee2b1621bf1fafe3a3fe00361ea79742f26d919ebe38951a036000fcc0c31e80241158b10d16c41b4047b02, 0xafcc97133a1122833f2a1d96a472a002c316a1c557000898d0441f7abd876f75d10e65339a4d66c543b2d48e93000d9e83b8695156ba61280862ea3914a8007a5909a54003d09045, 0x6ea32ce1f55a8445192a5196a3d1fb11865b552c0a42669a514e193135032007a4522a3d8b10e2e9e5d4605f191e802c1612a4562c43872863248a33756a3f6194cb6aa2a002c161, 0x381bddc3b004dec33f21d1a8078ae8ec6c00898d127158b10dbaba508883ef57b2ac32f91b3ed6afca3109fb1b53bf9ff1c131d2011e8fc06045b81b8608190044c68938ac5886ba, 0xa2116a119a3d4943537c551f5567e561fb597f568e95b0a13468771b0004e1d570d001131107c68938ac5886ba6e86670361dce56aef1e8fd16c44530ece5a553b8a652072503200, 0xaf9e03e000ec38ef5fb3a2cc2606187c01130fbd5ec220c9228845a851ea3521b54e4af77cd564ea17dd5e551b7e562571c7ed66591e7f56a5e74adcc23e71682fca219003d1eaf6, 0x3b8d81ade65814cee611000fe91118d80137b0c5a2ad8994da6b348341e11098521d5d6740248440f3fa444222004dec3168ab6265369acd20d078442614ee6f32cde666f888001f, 0x359b1ae43001c43072798fc016a0f875015e0f802c21f8b4c8450a8ac24a10d84282b933130707ac90f801e847172687a009bd85b116994566d359a41a0f0884c28456966249ad67, 0x9c3164b39941e2532b96cb89080495a50eaeb303260ee0f03d50911092001379c4e6ce873bda46ccc06bb8147e4808090000fd9cef610e9e2b850844261463aeae91165568407ec8, 0xa5a18a8124aa402a6567b9cd054003c69e154a950001fb3d857453389c87ef179a208e53002e887690fd9cef61643405e78af0d81a4d1d5751ebc51820a6004404168f0379340137, 0x10ed2480fd9cef613a0fc30c21d1e04eed082b080c42f90566740014c86480fd9cef61478ea2a788b108a8476e098d612798552282119d0009040880d6003ba1c4020005848a46, 0x3a2207e186124cf0362c2502aad5a021d457351c11ce20703800b96e16128000fd9d101821da5ac483bd85eaf613bdd6826082b1262032a6d2e3c29311260048354242379a609693, 0x39fd2a910d0852474001fa246a0010ed2d62407ece77b083990d02691ca68f1d1e04e2f76979885f20acc1c0008325b86a21021cc53002209a10382d09a002990ed2d62407ece77, 0xda01241e3e8020a7839c1a0f0884c321f10889a8e8e5369f546591c2b8ee650220ce800829e0e70683c22130a36b9946383e81106640f358fa00829e0e70683c22130a3728c7077, 0x84c2a190f88444d4743e809ca661c28d001a02a1cfe911180800774f068b292575a4cc00829e0e70683c22130a012012496b407806a26ab98cc02000680477518e0040082a0d2a20, 0x43c14e7696ab2046123fb382af323861106c00414e6788341e11093a1b21b0a319411f5d5e2e8c43268ab430106414000d56bc3614632818978740043e2111028020a7839c1a0f08, 0x5002c278af571290821426180202828d4020041501673b828140082a01527839c1a0f0884a1c4074119fca090360281ac6780c862580823cf85916bb014000a1286477190003477, 0xaf0d9523a0a834f8f163b686e71339a1c60d0009c623100116c223a3b74845418800e27217bc446006b122ce77b0b21a04d2394c042717829da1000121eaf6133dcf85e6217c82b3, 0x59808001f21da42048b39dec20d010c5eaf61388c4cf705374f86b5604880f362054408a05002d2d62ab5440652926c40000109c46ed18802d3612393862ac06834016123da5ac78, 0xb48382002440601478af0d8b2940aad010584e300c2020007c87690859c04881f920ee2749b7414000f90ed2106b122ce77b08283053010c558f57b09c4cf78ac58849d20310be41, 0x4a9fcba5ca00bd74c10204db20d004dece961dbbe7e0c14a54fc7907d005e5b2d2e982070b3681a00010650e0a0000832ae0400032020100005058a482621daf808001fb39dc8648, 0x16a083a00211895e1800038100a8a0413c124a83c2e076d05400080503008146c848000a8a59d166030b0c2000050201a0e000341227b3a02bc0d004de7e3bb3bbd2c0d770ac1e7a, 0x3698d5c873786db6801987c0137b3a5876ef114f8913db0cfe700da04e87b3b5cb72785f08a2d431a8e4743a954483cc0ee4f8a05a810e80076ef9bd9d2c11068323eee3003d3e2a, 0x1039d6e072da783e00102980e6d6d295b6171a88c40006a2e49e230001888da4185c2c6469880016740579320c3f2541e960fa794c5b032ddb44419a0d901e0f8000eda7387c3e00, 0x901812950785c0eda090026e87b3abac222240603a804b0edde0d4a9f81eee0f8a060996db203c83102980c4473818000736b9c40005721c189507d9d2d610c1e1007eaf0a1321f, 0xf0d55ee823878004f4e8906ac80f000240ab38540003054dc02120044c041904038141509278b337111207606b3861de0c0a2583aee6c83c067f1500c0003022980600050200419, 0x2e1fc430d850611ae10889c00393b8692466b488408ae488301e0770084009e78380b06e6128058356d88000c26a15c3e0005020060e0c80a26ba081666e22240eece180e88d4e80, 0x103b0980b0003016b3100010eae049e2c30683c22136740035189e4b011b214098801e70139fdd6211842a17120281400875703413674627808d90a25826c13c5860d0784425000f, 0x2e155de84488147a015b4654201000d0ee1a7a43416012b25940c209898383d56bc89c353a80400770d3d29e86a59188b451ea59e60b6cba408265d375c89a2c90a2b1605800180b, 0x609c01e11778161a2650044005f08a342200583848420003d5ecf7869d9403d1abc8380004028040e0c8326422028f6660b00078100a0103832038983008d90d25826d36087ce00f, 0x6011b21a4b04da6c10f805140b10120221870804001e0402804190700e260c02364349609b4d821f0583c028a9201439233ac8893211004440000f02014030c80a260e06011b213, 0x1aa9134420200014080f44c3202021c002c86dd88dce7211a55e010007a26030106414083803c18046c8680210461744448779e8302a1187552301aa9002000f028100389864040f, 0x570341367462792d61022541e07783684c170b28134c10e02c825f45a24785e59010011441a55121b45900a285058010eae06826ce8c4f25ac2046c85026d3608722b160f8f5e430, 0x480002124a814001200804000a04008320e0606802ee782300a260228134753d900020043ab81a09b3a313c96b081018950781db4170b34d821c0fc55123d8b14942908c8100087, 0x3c28074080002c1803040083e03000141003608300006040482a8c0400002020c8180c000280806d3058001205058580a00090552c0b0002414da048000a0a0403c1400028283c07, 0x3bd9d2c9569436155f85aba1e5907a7940076d05c2c7669b048eaf3109576991f01c000807065340c0002004195782c0003898148ef2040200113070202403030083215271d40835, 0x25804000102bc802000080c182e0080004153a8080001030083204010000e0a042c40e00008181826038002a03058182513008641808051e2b87e404206a2484b200e2c588040038, 0x38080209]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 746529 517552 autsM_0 autsA_0 autsB_7 specs_7 [] 9 9 511 63 213 44 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 517552 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_0 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 641824) = true := by decide
private def ptags_8 : List Nat := [0x526710005e4710005a4710005e2710, 0x5e4810005a4810005ea710005aa710, 0x5a4910005ea810005aa81000526810, 0x5ea910005aa91000526910005e4910, 0x5e4618005a4618005e261800569310, 0x5a4818005e2818005ea618005aa618, 0x5aa8180056881800566818005e4818, 0x5e4918005a4918005e2918005ea818, 0x569318005ea918005aa91800526918, 0x566520005e4520005a4520005e2520, 0x5e2720005ea520005aa52000568520, 0x5e2920005aa7200056872000566720, 0x5aa92000526920005e4920005a4920, 0x5a4628005e262800569320005ea920, 0x5e2828005ea628005aa628005e4628, 0x5aa82800526828005e4828005a4828, 0x5a4730005e273000569328005ea828, 0x5ea730005aa73000526730005e4730, 0x569348005693400056933800569330, 0xb9062010b1062010a90620108906201, 0xb9462010b1462010a94620108946201, 0xb4462010ac462010a44620109c46201, 0xac4a2010b9882010b1882010a988201, 0xa44c20109c4c2010bd8a2010b44a201, 0x9ca22010bd8c2010b44c2010ac4c201, 0xb5222010b4e22010aca22010a4a2201, 0xbd083010bcc83010a48830109c88301, 0xb9ca3010a9ca301099ca301091ca301, 0xbd8a3010bd0a3010bcca3010ac8a301, 0xac8e3010a48e30109c8e3010b44e301, 0xaca23010a4a230109ca23010bd8e301, 0xbda83010bda63010b5223010b4e2301, 0xac8c4010ba0c4010aa0c4010920c401, 0xbd904010ac904010a49040109c90401, 0x924e50108a4e5010bda84010bda6401, 0xbd8e5010ba4e5010b24e5010aa4e501, 0x9ca25010bd925010ac925010b452501, 0xb5225010b4e25010aca25010a4a2501, 0x925060108a506010bda85010bda6501, 0xac906010ba506010b2506010aa50601, 0xbd926010b4526010ac526010bd90601, 0xb4e26010aca26010a4a260109ca2601, 0x8a507010bda86010bda66010b522601, 0xba507010b2507010aa5070109250701, 0xbd107010bcd07010a49070109c90701, 0xa4a270109ca27010bd927010bd90701, 0xbda67010b5227010b4e27010aca2701, 0xbd928010ac928010b4528010bda8701, 0xbda68010aca28010a4a280109ca2801, 0xb5229010b4e29010aca29010bda8801, 0xc000000040bda89010bda6901, 0x440000003c0000003400000024, 0x840000006c0000005c00000054, 0x13c000001240000011400000094, 0x17c00000174000001640000014c, 0x1cc000001b4000001a400000194, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5ec000005d4000005bc000005a4, 0x62c0000061c00000604000005fc, 0x794000007840000077400000664, 0x89c00000894000007bc000007ac, 0xac400000abc00000ab400000994, 0xdd400000bb400000aec00000adc, 0xe0c00000df400000dec00000de4, 0xe5c00000e4c00000e3c00000e24, 0xefc00000ef400000e7c00000e6c, 0xf2c00000f1c00000f0c00000f04, 0xf4c00000f4400000f3c00000f34, 0xfac00000f9c00000f8400000f64, 0xfbc]
private def c_8_0 : List Nat := [0x28c0e0b0467800040757b2c004d85c04c867341943e312c356050d663521ecd69999c8e673ba1a0d23300220cf68998000c0f8c49e310031d900e32800c86533044c80065b889a4d, 0x80991bc66038313ccb85426110667b41aed86cb68aa562a800acdb2b001badc2b00190c726288aa652b18042493ea94265500154be21249f94c132a8009b0282c0e08d000136028b, 0x4064a05412994009f5810cc0002683440302817c004d8595536ac86438a30f2fc44aa0026b5db0d96d19137146e455bb166fc5dc11870c64be6734160ca1f2f8000e0c5f17c004d, 0x4b0014aa6539252a0026990caac5c39128e5300647c543280128954b109280026adcb69f12864a8b8000486e545b80010b03000d36ac002dd70b92526c004d32145aed86cb69b660, 0x58050e8615304cfe8053830ce680895400c9650854e00321880e0c4f2980095241d152a8249d00014099fd0024378e876743a0009a964fac028452826c58a50013432502a0f84a94, 0xba7ca6000a0492a53001f4fca718800ce68070380055320303e31339a0b04f29a0422a5531fd00240f800289f0b87586a600138a42a5280182c26192cca0032154be654aa94109f, 0x7130e0b61e0ed1a5c02af800c965038989d57120e0b61e0ec0a5c5c80194c92627d60b84eab890b8003013ec965038c81c051488093470ec04614d98170001894cfe8053a980053, 0x5b0f0828d2e0157c00532e192ca0713172be609c16c3c20a34b8055c8009ac128150582572b9182003202c06614d90d8200532e172ca64930c8be241d11a4320a6ca8035f00192ca, 0x1480170c20a89c4e006532498c31e33d28ae6089d1c501d018a427000f08294469704e062833c00ca64930a8931d234a4066180194c9262d97cc1610013aae23b0400c9650389870, 0x6532498645ca9026816109d402967a9ca8720182d3659161ac666c14228388d578bc4e0027148506c0013502b8653249865322817ccf2a1cc16032ca6c586c1b0a5128d290bc38af, 0x48a2c70e651b9dd01f00134aa650fb25944c07299702729945aed81e3651eda142755c485204c2a952bb6c0c2c2d87c004d32074ae0a05a795e1301255362c2196c5000269954cb8, 0x892505028000a1e2280044e0e2806245463814002265d310e0500026940a83012b91289145b99cee84aa8c7027001e8f67c12080004d32154ca1f06880be502a198642506205c894, 0x5e2f50a4a0d2b8cc0026084d233330e0da4465af17a862506d5c2100241329a60808841b3b235684a330009a3012a5122382f800b6530b288aa000b849065300135c8e7730a400ce, 0x263319a28740a44253128b0aa38369c4883a57a74802100241329a01108f05202954004d1005c3cc8639301a551917c5821350ccd266369dc70904ca6982420d235664a1080088cb, 0x3b9e0362d0012d688617118f0760d0b800bc5e9185000320344e1f1007a170c0bb1d900e260852a53192040eaf62315824b108009a1f101901a270f42e19016841a050d87b1d900e, 0x268c058fb7d15400502d8485c00339a022ce30974b83a310b4004d320343e201387a030b63b22050c260382e2151a78245303aa9563216124509d01028b22d108005cb3429185ab2, 0x29234382f278bc00c4628241200339a01209000e88e524688c8e005e2f4085900134d067103319a1236a519cb73191178bd02110004d090e0bc5d1c894b61200188c639091c02400, 0x7f05c5e0064b281c0e001341a1f101913eb03039536e401adc42002687c40cc669901a210619cd011168b8605580c2dd0448143052b71298ce05e2c91c2e09192106ac1178340040, 0x19953617161108e4102010001b399dc8404372c43404002949c89450d88e000894864224686cee4a589d834440009036765901036003fa004832001345c2c72be9c8fb7e095fa54, 0x339a0220d32148b81a478bc100332a6c2e43190893a1555aa89215001344a3c17194101a001343e20663345a21339a0220d320111e41291703a251e140ca08020009a11101905e08, 0x668b44267340441a6402054368f2c869283e3285c76322711c5604000c8443200275823b55aa8923b00134c82f0400cca9b0b8b08647190893a3a55aa8921b001343e20663345a21, 0x19854000d3201018c965131268e0aa612e42469700a1b001343e2066334c8ce0d0842a00268343e2066334c867340b4420e02174348f2f265340801908ca150b91008002687c40cc, 0x220012a3854aa13c4920274660026834c80406325944c46b90b8e502abd6c0a160193a5b24018004d0d834c80406329921f103319ace0a8851e2f0400cda9b1610d483840899128a, 0x150ad100d0010480c46292c1800479c03c0600134c81f10034080c64b28981b0ab912806728a466212223d6c411d810004d1610c5c4401910004d4fa9010384aa05d0e976ba9d8eb, 0x60347a9c56bc070ef2d3b85487060009a517239452e8032502a5c0d8c05c104681578bd2505400c9652d898054686c0004320340e9c568e0720255aa85015000313c381d271043e, 0x623147e0d00250a20432030ba8e48a612e02032b47c07623147e0c00134a2cc66a500864062545a3854aa13c28038095a0c00135c8e514a50a204323a1d2ea75bb00c15339a0225c, 0x631302a0026810c85172251ca0c1605436384f07c7aad0600006452d87c004d16010c89c4a90c5c830406c004d72394182c4a14408642ea3922984b8095a07068f81093280782a00, 0x19008154e2b46631072d8043f001344a30478e0004d101143e3018a9026310013418f632bd408ad4e054c8f4798cc4a061800c8a9f178cc001f1094ce033000f06e83108018ec8, 0x2ba78c41c10afce023188007e0c02054c89c568cc623810194048e57af17a4a249c0285b1404cfa7e1215cde0a080e93a4c002ad54281400078214191026a9540a0920022850f244, 0xe46e95198009a38660199a3e6720c6e1e0013418040a8e062640706198060f3344ece040dd060e0019040580c02410960c00008150619138ad328cc40311c0fc9867341602213, 0x212c1e000c40815061901ccb460784026042581c00060102a3132039968c0f0800eaf4f0e1608362315104b608cce0191195c0a6f1c898742a4209800994d10872000a0650619, 0x2a038004d0219018151883832cc66b384c0817830004d663359c26172dc609f130009a035626c604341898004d070c4c8200c01d969b16079808362314867425a54c29d0c8404e19, 0x6c851b4566f0e0b60e2b84016bf08000461d5f838006404078400e178b82a1a1c1c2161786020004d320203c20070bdc894728f8520674054004d3207840cc66821eece7c2502e3e, 0x800018320d1709c2b0e800180f339a0221a00134c80404271e09477ab5c8e514ba1d2ea75bb1dc51060b82abf438d1128a1b0640041059702a0026820ca044e0f11e700bb5db020, 0x2b83800083281138c65f848a2201e0e11e7007050ae5b0582c004d040117ec6082b4c8cc03334822d4680978bd25048000832811381028a502e700c8757e410a9711a1202af17a4a, 0x998952a8012e97646040009a083299008ad0580d381f16395c83c2a05cea5801038000832830161a07144b817380c83a474c25c840b00134161a083cc1065023d878f5479c1e80e, 0x5a8a00e14329c04a49080009a1f16038004d04010c89c4a81d6a031610cb60300081b6ba5d9d52a1354aa08c0b001340864042715a650580c3e2c72b9078540bb5db0206cb69b60e, 0x6bb61b2da1002018043202c06ad03ad588c51612d06433a1853a0f018009a516bb61b2da05880100c02190060e081f4fc441220cae3807b18060026945aed86cb68162004190260e, 0x2583d601241a8426c138040040026894260004080c8030126c08ad03b118a4b07ac11851199c0209d570580a570900034232b84000080602d06433a1853a0f078009a2c058009a51, 0x13250ba3d09000ce68088118c02042c0b206080ed06922e0cc2400268c0200026b341e0026b300600040300802339a0305804844ae220e2fc04001014410043200c049b5681d88c5, 0x135ca1100008060f0433820061c0dd0610000118c020183c102d0902420380320c6e090000810043209938ad2287d3e1008000ce6808820125c2e90012000402408c6011917e12, 0x1a0d5101000014182319028000208be9c8fb08024000204010c8c604841c811052fd3aae038480cb5028ecb8050002c90830900008c60802410120517080984b9081400623149612, 0x286804b005138683544a286c020003412020183c10043202c36830710d5a2d0380800090286804030782018105827cc00b67185100d528c82c0d002612e0d068000a1a04030144e, 0x2030202c020001808080100801e4430096c0200013e40800018100a07040e00c210180004f20400004ff0380004e30280005000200004d6018001808]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 746529 641824 autsM_0 autsA_0 autsB_8 specs_8 [] 9 9 511 63 221 37 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 641824 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_0 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 777888) = true := by decide
private def ptags_9 : List Nat := [0x5e4710005a471000564710005e2710, 0x568710005e6710005a671000526710, 0x5a4810005e2810005ea710005aa710, 0x5e6810005a681000526810005e4810, 0x5e2910005ea810005aa81000568810, 0x5a691000526910005e491000564910, 0x5ea910005aa91000568910005e6910, 0x5e2618005a2618005eb210005ab210, 0x526618005e4618005a461800564618, 0x5aa61800568618005e6618005a6618, 0x564818005e2818005a2818005ea618, 0x5a681800526818005e4818005a4818, 0x5ea818005aa81800568818005e6818, 0x5a491800564918005e2918005a2918, 0x568918005e6918005a6918005e4918, 0x5eb218005ab218005ea918005aa918, 0x5a452000564520005e2520005a2520, 0x5aa52000568520005e6520005e4520, 0x5a4720005e2720005a2720005ea520, 0x568720005a672000526720005e4720, 0x5a4920005e2920005a2920005ea720, 0x5a2628005e692000526920005e4920, 0x526628005e462800564628005e2628, 0x5ea628005aa62800568628005e6628, 0x5a682800526828005e4828005e2828, 0x5ea828005aa82800568828005e6828, 0x5e2730005a2730005eb228005ab228, 0x526730005e4730005a473000564730, 0x5aa73000568730005e6730005a6730, 0x5ab238005eb230005ab230005ea730, 0x5ab248005eb240005ab240005eb238, 0x99062010910620108906201005eb248, 0x89462010b9062010b1062010a906201, 0xa9462010a1462010994620109146201, 0xac46201094462010b9462010b146201, 0xb1882010a988201099882010bd86201, 0x9c4a2010944a2010bd882010b988201, 0xbd8a2010bd0a2010b50a2010ac4a201, 0xb50c2010ac4c2010a44c2010944c201, 0xa4a220109ca22010bd8c2010bd0c201, 0xbd8830109c883010bda82010ace2201, 0xb1ca3010a9ca301099ca301091ca301, 0x9c8e3010ac4e3010944e3010b9ca301, 0xbd8e3010bd0e3010acce3010a48e301, 0xbda83010ace23010a4a230109ca2301, 0xbd0c4010ba0c4010b20c4010920c401, 0xbd904010bd104010acd04010bd8c401, 0xaa4e50109a4e5010924e5010bda8401, 0xac525010bd0e5010ba4e5010b24e501, 0x9ca25010bd125010acd250109c92501, 0x92506010bda85010ace25010a4a2501, 0xb2506010aa506010a25060109a50601, 0xacd06010a49060109c906010ba50601, 0xbd126010acd260109c926010ac52601, 0xace26010a4a260109ca26010bd92601, 0xaa507010a25070109a507010bda8601, 0xac50701094507010ba507010b250701, 0xbd107010acd07010a49070109c90701, 0xa49270109c927010ac527010bd90701, 0x9ca27010bd927010bd127010acd2701, 0xac528010bda87010ace27010a4a2701, 0xbd928010bd128010acd280109c92801, 0xbda88010ace28010a4a280109ca2801, 0xbda89010ace29010a4a290109ca2901, 0x34000000240000000c00000004, 0x840000006c0000005c00000044, 0x13c000001240000011400000094, 0x33400000174000001640000014c, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x7ac000007940000078400000774, 0x80c000007f4000007e4000007cc, 0x89c00000894000008340000082c, 0xac400000abc00000ab400000994, 0xbc400000bb400000aec00000adc, 0xdd400000cdc00000cd400000bcc, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef4]
private def c_9_0 : List Nat := [0x8924e206a22d04fe8204b014e3c0d8ddfd002986c007e2994c007e255040101884a625134502a7f40004a5e49f03cfc007e2144c007e89c40007e25c040101881f8fc000e8791a8d, 0x881a8934149a05040352af8583716000fc8f408844e2c7050952b0211d222dd4a98058003f12cea3294bc1e29d5081684003f12e52f05081c6400160c9a62c002d11b4054ac22711, 0x1f8a4520006d4883a1234153f9f8025310890b150a11901cf2f2a1002831094bc224a1030b11232001f8822c0006c5901884a624a189a2864073cbc836000dad152b089c462495, 0x5065310890b112a119018f0f21900036a441cfc0341540b06e9534921929340a3c085e2fa95ba213636c42000da927f41540b106015a23414933491180a73f8f038377f400a437, 0x108c80008108840021799d46421001e414f148c046400049e0e8f14850442000a28028000e8794414004be681405b8816000d8843600520856141884a6242c448c91a094fbc80c21, 0x52001e4de76afc1c7d2ebf1faeb6b03cc84460d04dc90460007a351b910010a460dc000b0f0513e370e064641109ba0100576870001e05a7c28e209840641a770200ae71b8019ee0, 0x5049f1078c48985951a6c7e604413000067ea919af5a093ca47178b41384c16891462d00285521b460155ef374039494188448b29b301dd10db13a30011d4da6c00cd6f018e290, 0x3f5dabf22175ac5b3ba3d36594ab245a475e8bc0111892562048a0b045a004182d40b70e2a436af79ba044f26f2fdd7413180d78963208800a1030b45e4c481c5ac5b370894a22, 0x482f9ae6e223048e00549a8b6484416536db3989d5e2f002dd060b0e28432a90da3140167e8885e4c62975ac7747a6dae5922255922d23af444003516c90d62c9c1344c004452a48, 0x178005a7d62bd4c42d003d98c6816801060b0e28432a90dadc442f1685926852c8fd368830088002d628b400fd2eb58b6775f23d36d73c16488e91691c5a007e9759ad607990b677, 0x30a112a6a34321922d0f970bcd40f801bad80f85d341f00335bcf57b170f8dd779c45a004182c38a1548644410668b4ba447cbd4c21649a54d422000bcf6627da4cc244002dd220d, 0x572b07e44001e4086f79004d89916801429f0f08801290087c00830daa4161c50889c4100f8b5f244309752ac83502c00f969184ee956a1a088003d834c4fb499845a007128488f9, 0x7c3f0740e5fa1cb824000400ef000828284c070c1f801002b9583f260000e2d781b1bce5220781a9b23b9cf4f81d2b9583f22001a2e23a91c000716bc0d801502642e778026c740a, 0x2a30120431423c2c008522c48001f8e06efe1a858001f110400e0406b9408000f8880e2416865e0de759b002164da64ee010001c5af03611020014d9dc48da12000ee476d9306024, 0x3f4083e003f4502c0000c0416f2781e4160000c040f1094a2a25130580036830587c440700adc20de0c8102c0a09b9c020048adc2613002802f001d0602c85121fd58353cbf95c7c, 0x2180022f76737c10c0341798e43000060340793c0043f00005531388c4a20168a8c12a5335459271c8c46c7030001fa32380000552e289c452a6a249a1904632ae860003f40c5a00, 0x1a80552e289c46241488015e6eea08682e32521a0caca1d000021b1faa5c51388c4908148805a2a356f2fcca350005ddd00040e86aae8b0f5aa431a80086e0043b8ea7905245e301, 0x54c4e2312424402c1f8a8b4603529cf66b169f4de0b181d418713983c6c7f089d90c8a6a84b10fe159e02c011149c7086003f4e87e003f4e07400008d4750103c42528a8944c6a00, 0x1a895b8da3b094000158acc80350007c5a30000042a1b0042a3b2f0588056d10a80215341b02c000105c46531380aa4020005804362250a7d141d89a508c80471744a9e05800020b, 0x2313e1f01610f8a63b7f91000011b901644c4d89dbadb3b13c00494d9300029440dcc04724800fc778108206db8217996c93491c007e87118007e86910001e0ea605882481620830, 0x130ec52d72d800fcff9a0ed63021040dab044a9808e5b001309e54001f8406c8542e188487c361c4f001ec8c46000d11037340adf2fa97999420e0825c8c000d806270b1b8d61844, 0x2a2dd2207083945e7b173ec482b060002aa13c3c68263482d81e0652394307a0633d40490bae5b2ec2b8ec725551830007435a6cc60024930a8cf101186ee22016cb6002d8d96237, 0x3f12c9aaa718acac002d8302aa15ba448c1067b81ec730cae1b0502b2e8a00006381804631ba0ccc33532626b726164180070118a8d15b8bcc60029c05d42f00055420c799e5e301, 0x6796c18e039b74ec500aa85ecfb0b8ad409d1b834800966024007e212d4ec7736b754a732d3c55a4b13bcd10092524012002a909c4d13a908007e2b308844588a11902b32be48400, 0x3a0a0007e14209125f20c452a27000f04ed8068007a286c830005023024a6ff7a0ec56375890012002333cb60c701cdba760aa85b009188413a1707015a6bf1719558c23c8240046, 0x2051e401f125a23406035642b97cca60fb50cce62274103d6c76141f030035417cb048018000ceb3c00de4993580c002870b90d628004bd42fb293644e0f14385c94113801a0e1, 0x55820f2f10600036015027ca6060bbf872553f82400ff7e9f40c000d8062625220c208200194e7b359f4da6e3a9c8fe773c1c954faff1d95d460300005a2c223024570101b90a203, 0x31329f26506000360101c4a21014227d409304b09c40c0480056627cbe81c0c00004371301825850195030612b824b0400d68cb85603001fa5a0d0006c0313018258501500908840, 0x3ebf80c000da664c0c001fa4009001fa3e060006c02038921220090614e7b35034fa6e3b2b8ea723f9dcf072555180c00010d80e25100b4560284613885732984ce63171c468866a, 0x488ac44107d84c8c0c00004061b0344a20168aa1184e215cca6133988822e911c0723495219a812000180437128805a2a841b4f62d3e8f0ac0cb70493242149148e4925061ddaa1a, 0xf2481e00098542811598ec4cd7668841e3176ba17605272380a000a85042c0700bc26773013db447132cc1e003d1edf80e0006c0284060801223379ddb826392b01a000d80c02b7, 0x611789edb058002a6023b2d082c3397d6c0b0004c0a1f1b0805ad582310c047028002a1408a100a401a09016fc0e8b06689028001e0b05800168b4f8d9fe194888132d53b82c001d, 0x2c2a141904c224f6e098e4ed5705c80344fbf00402000cd1a0214808004f260783aa207b702e2639219585d01261806701001ae26393b55879078002a141901426213bb00c00b, 0x1049e502b04950281a0100800150a0c8220e7d3f02405043000467448cc548455ace27016114c76ff010002a14190441ce6741e4042f26b456a6f028002a1419015800261388d002, 0xe0881407738400e000180802b702880b24f1a895c43b1201872060009846d6030000401820c06a266e368ee050006c028403024182006b69b62639298ba5c0131c04000d805080c, 0x1adc06000101410020000c0e060480404464883020377d9007c611230808020001806012802400060da840e000301c0a08030000401101649e35610ec62266682000030d8192213, 0x802008247c010000c04e2010000606009500600020186e040000c0801100100003028100002]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 666115 777888 autsM_0 autsA_2 autsB_9 specs_9 [] 9 9 511 63 201 39 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 777888 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_2 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 767648) = true := by decide
private def ptags_10 : List Nat := [0x526710005e471000564710005e2710, 0x5e2810005ea71000568710005e6710, 0x568810005e681000526810005e4810, 0x526910005e4910005e2910005ea810, 0x5eb210005ea91000568910005e6910, 0x526618005e4618005e2618005a9310, 0x5a2818005ea61800568618005e6618, 0x5e681800526818005e4818005e2818, 0x5e4918005e2918005a2918005ea818, 0x5eb218005ea918005e6918005a6918, 0x564520005e2520005a2520005a9318, 0x5a8520005e6520005a6520005e4520, 0x526720005e2720005a2720005ea520, 0x564920005e2920005a292000568720, 0x5ea920005e6920005a6920005e4920, 0x5e2628005a2628005a9320005eb220, 0x5e662800526628005e462800564628, 0x5a2828005ea628005a862800568628, 0x5a682800526828005e4828005e2828, 0x5ea828005a882800568828005e6828, 0x5e2730005a2730005a9328005eb228, 0x5ea730005e673000526730005e4730, 0x5a9338005eb238005a9330005eb230, 0x8906201005a9348005eb248005eb240, 0x89462010b9062010990620109106201, 0xa446201094462010b9462010b146201, 0xa98820109188201089882010ac46201, 0xb5482010b4882010b9882010b188201, 0xac4a2010a44a2010944a2010bd88201, 0xbd0a2010acca2010b48a20109c8a201, 0xa44c2010944c2010bd8a2010b54a201, 0xa4a220109ca22010b54c2010ac4c201, 0xb5483010b48830109c883010ace2201, 0xb1ca3010a9ca301099ca3010bd88301, 0xbd0a3010b48a30109c8a3010b9ca301, 0xb48e30109c8e3010ac4e3010944e301, 0xbd8e3010b54e3010bd0e3010acce301, 0x9a0c4010ace23010a4a230109ca2301, 0xaccc4010ba0c4010aa0c4010a20c401, 0x9c90401094504010bd8c4010b54c401, 0xbd104010acd04010b4904010a490401, 0x8a4e5010ace24010bd904010b550401, 0xba4e5010b24e5010aa4e50109a4e501, 0xbd8e5010b54e5010acce50109c8e501, 0xacd25010b4925010ac525010a452501, 0x9ca25010bd925010b5525010bd12501, 0x9a5060108a506010ace25010a4a2501, 0x94506010ba506010aa506010a250601, 0xac526010bd106010acd060109c90601, 0xb5526010bd126010acd260109c92601, 0x9a507010ace26010a4a260109ca2601, 0x9c907010ba507010b2507010aa50701, 0xbd107010acd07010b4907010a490701, 0xbd927010bd127010acd270109c92701, 0xb4928010ace27010a4a270109ca2701, 0x9ca28010b5528010bd128010acd2801, 0xace29010a4a290109ca29010ace2801, 0x34000000240000000c00000004, 0x840000006c0000005c00000044, 0xc4000000b40000009c00000094, 0x14c0000013c0000012400000114, 0x19c000001840000017400000164, 0x1d4000001c4000001ac000001a4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x6840000067c00000674000005e4, 0x774000006c4000006bc0000069c, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0xadc00000ac400000ab400000994, 0xbcc00000bc400000bb400000aec, 0xc1c00000c0400000bec00000bd4, 0xdd400000cdc00000cd400000c2c, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef4]
private def c_10_0 : List Nat := [0x5850ee77000b4569f4f80080fe7fc28c90f85c31cb0186c0a1d048341e124225145744426b0582007f424e509003fa3c499b00066fd729826a007ec6466fd003f6673400394c133, 0x4d89a0b3aa0428750039643278e48a37238d4924ad8002b0a24a60c3cef0a322ea170c729361ae0870753e3229a785a2f5027800d84a0893e002892892e026a7cdc0b3b9fcee00, 0x9b1903ab85c948e46e42824281c111d144b32837d4a385100088c965965ca00564da1e9e8d3fe146484c2e18e580c36050e8241e0c9e003066c498fc9a3ad8300acdc7570384bb1a, 0x81394630882c186200564d93c6a7fc00c911890753e327339dd2ea75bb170b929134e4a217a6086c73e344baa3188f4e8ed0920d6c22188026ca01ea8ca07409031540203345a200, 0x3fa0020770027c44326e37d4a3811001da61308005a2f500b4004a9b124eec02110800ac9b278d5111892457123e134ea63102292e2818801c0e12e9f000ac9b278d4ff5c4260101, 0x8f02000ac9b27a226a18928a2427f991747480449cc4d72875cee9753add82d370501a80308710a9419070001c112c8ee2e1c28c38005d2c8ee3809295ae2e190195e2e00389c728, 0x99871a65b680b56a2e188e0e82a368fc8c7b3eb1cb231000b1345822b1c70005b9e458a3380e862003b2b4a42e001249472168000a0b03835a62200020121401a041605680240008, 0x3fa0016050ab30202218975a0303b1e4a22c5a9b09c455e8c001331c0a8e474288b16a6c181388a9918000fe800a9b4e038391d0583800070923f5a9ec8c55638e000803fb302015, 0x1f0e942ab670a89e723a2d4a2220002038093fa002a0b3e0c0de6b02b30202299b41b25d16ad45c25151d0827d611f8a85a6389400b566194f2b720894fac24315086c712800101c, 0x3718ca81d3d99c4a250018cdc1712800fe800a9f26625683645a33331e8e21d151902a009996db63337154a87b12800380899824fe800581444153e330601037894b6d36d97464a0, 0xa9f2665b128ccdc632a95192571534c422d0015c32911500267007f924cc1d793cd1cf4143d5f8f67bbe1f2fa7d894007c999fd001502095b5002dbfc92660e99d1c280a8026633, 0x199b82a0099b983ae78fc9a3ae86c09400974a8a03c00999f02a2d18365b50012971fe49330751a280f1a52ed203120d0881485400333718ca82e2b865a08f0f0c000c9659645c00, 0x99c01fe22793cc3cf40cbd45cf612801cc1673ba044003318dfb33198ae00ff0e00038220a854001578c7a6c1d3305401330a998c63315c01fe150005666200f0744b1f7fc820054, 0x678c0001567afc382a78c402c2a000559e1c5fccc4a54888b8ae190f219cc2289395cee9753add82d4796caa2a6506cb4433ead4f0126b320be2a000b82eed77329de43782e45a00, 0x6db64b638000a860156781c287f400c5bc0c0534c620009041ac31000a860813f8505a00150c2661567afc4a54888b8ae190f219cc228939dd2ea75bb05a8f01954f603004641001, 0xa80c06005fb3c5430018b40a311c1505c7d2c165943a1f23086455700c001567afc542d028c460382a1f4b0e523ab87c000aafd9e2a168147054188c0fa59651605c180d2447400, 0x570e80003049fc1611660240003180c44c9113b3554212711586310000c60d6662a44e4b48a1c4045618c400030d96522260cb15ac5e18000063b1680006d6711785400018dc2a00, 0x178dd4e2f0000cbc411d8f14e3715ca2632921192652b97cb25d2d21802607721000066e4d84c22084090400cd551388a50618fc00db3322403331982536541d0f80059173288645, 0x92311254173283418488480003180bc8eaa5739480fe39ccce81209ac4c6370900006db188f85e3a2390154fe7fccce90109c08c7031b8bc0003188f9b63f2f10dc4cc54935363c, 0x2094154330000c242f6d860206e4d820601e11c9c3b26188000626103306000018404637789802000018a84c3b489885011411e0721071840006644806660919a6c300017b6cb230, 0x43244a427142c188821914c7a9d080000627138000626130026815940ac86ff624060702178006631090bdb62b0aae4545121aa8240018848dc9b19934eaae288cc00124d8c598d3, 0x808600134154a020123eb95888609898c6180000c2613004d1b7350aca02018448adff018140dcaae5c14420009a0402a2a090983c910b09d8818004d02a2a16b6e6a12178602026, 0x15000065e1400006300f08e4e1d93074013408049b61814440fae5432a44c630a044fe180000c2211004d080fe7f99202168118e090683c24a2aa3a04c50009a36e50182040dff02, 0x17999881913a4424009a06024cb1619832230f0bc00031188c013409440fa130a358fe111600268180836ca8890b3c43c1d13065accc548a04ec54385d2c29498c94c8441930588b, 0x18381c00409fc2810004d022cc05a6c2a0804801c4e41402000db08048026e4d8203a8904b31524d00801366e0410422cd40834120000cd402003726c02090080268120c0a9962c, 0x120026815940adfeb280946050981c161106120026815044a25331130483c42994aa5f2b974b25a12004d02415040b44c184104800031206000031c8480009080240010940382000, 0x6a0c86a840e800121e0c899e2011409daac53485c0467160026815094a26329330ac4864540a2652b214b25f2d970900009150240134370541012330ac48a8218a801340a8ac48a8, 0x110001224318742c1d004d02c2211c4222bb544a6272b8a4b22b2d8b4ba2f2f210a188593dc602c009a090c60900bc43c250e89832cc1715058c60d964d2c50c258ce290f80920a4, 0x583844071222480ff8040605048341e12513a051000a03350020003824705412000441d08044100e5482402e54481cfa58038003a10088201c090b07858196306cb269628503067, 0xf09832bc10018d2072cb143096338a43ed42e24126020100002060b0784c195e08024c6143142e961487d48d41a17138931a81c00160f0644c270db180c009a004121d080459808, 0x6011a804000180e060015232250381c00010e0400a07004d004890310233007f818013400a2480c17f3fe030281c102b0631c1c210908944e8ba0a11100bc02029a806000042cf1, 0x8b8ae024481004007281174b82881000019a0185c5701225d02b318100ee6738100001080440c2e2b80912e58811cb2b46504cac69490680e00008400c2e2bc40fa130a2f9000d, 0x503092ba5c1442000040101c0e00028080b0384c1add06800160a3e030000a02018160b00024049b0500011340a8240007040200006020440e00020400c00010a80800030080400, 0x138040002008284203000081c0d3480800010408c040001005120100018020402804000c050341c49011d0a2020003814020602409340404092b939288a4031b2cc04000183c0600, 0x30081c16dd008000401]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 1581345 767648 autsM_0 autsA_1 autsB_10 specs_10 [] 9 9 511 63 185 40 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 767648 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_1 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 1566128) = true := by decide
private def ptags_11 : List Nat := [0x7c0630007534b0007324b0000f14b, 0x526b50005e4b5000524b50005e2b50, 0x5ecb50005e8b50005e6b5000566b50, 0x5ed450005e9350005e9250005ed150, 0x5ed458005e9358005e9258005ed158, 0x5e4d6000564d6000524d60005a2d60, 0x5a8d60005e6d6000566d6000526d60, 0x5e4e6000564e6000524e60005a2e60, 0x5a8e60005e6e6000566e6000526e60, 0x5a2f68005e9360005e9260005ed160, 0x5e4f6800564f6800524f68005e2f68, 0x5ecf68005a8f68005e6f6800526f68, 0x5ed468005e9368005e9268005ed168, 0x5e507000525070005e3070005a3070, 0x5a9070005e70700056707000527070, 0x5e9370005e9270005ed170005e9070, 0x56507800525078005e3078005a3078, 0x5ed178005e707800527078005e5078, 0x5e9280005ed180005e9378005e9278, 0x4a902000429020003a902005e9380, 0x6a902000629020005a90200052902, 0x531020004b102000431020003b102, 0x3a182000539020006b10200063102, 0x62182000521820004a18200042182, 0x531820004b182000431820006a182, 0x539820006b182000631820005b182, 0x5aa0200052a020004aa0200042a02, 0x64c020004c382000642820006aa02, 0x5290a0004a90a0004290a0003a90a, 0x3b10a0006a90a0006290a0005a90a, 0x6310a0005310a0004b10a0004310a, 0x6490a0005390a0004b90a0006b10a, 0x5218a0004a18a0004218a0003a18a, 0x4b18a0004318a0006a18a0006218a, 0x6b18a0006318a0005b18a0005318a, 0x4aa0a00042a0a0006418a0005398a, 0x6aa0a00062a0a0005aa0a00052a0a, 0x4ba9200043a9200064c0a0006428a, 0x43b120006da920006429200053a92, 0x6db120005d31200064b1200053b12, 0x43a1a00064c120005d3920004c392, 0x4c21a0005ba1a00053a1a0004ba1a, 0x6da1a0005d21a00064a1a0006421a, 0x5d31a00064b1a00053b1a0004bb1a, 0x64c1a0005d39a0004c39a0006db1a, 0x5d2a2000642a20004baa200043aa2, 0x64c220005d3a20004c3a20006daa2, 0x64c320004c3b200064c2a0004c3aa, 0x10140000100400000ffc00000ff4, 0x10440000102c000010240000101c, 0x11140000110c0000110400001054, 0x11540000113c0000112c00001124, 0x1194000011840000116c00001164, 0x1324000012440000123c00001224, 0x13740000135c000013440000132c, 0x13ac000013a40000139c0000138c, 0x143c000013cc000013bc000013b4, 0x149c000014840000146c00001454, 0x14c4000014bc000014b4000014ac, 0x14e4000014dc000014d4000014cc, 0x150c000014fc000014f4000014ec, 0x16640000155c0000155400001544, 0x17840000176c000017640000166c, 0x17dc000017cc000017b40000179c, 0x24440000243c0000242c00002424, 0x24540000244c]
private def c_11_0 : List Nat := [0xa2582400241297d0a0013ce4601189e10485f128e85103424006d4a01e1000289d010a30009484543b81cc0002d1f40e250028d421d650942a853041c18773e9082a002d1508507, 0x840d87c234b2f0363f55050688486000ad013cc0a06153009d4709854206c3e5e0fc28844b0ca170c0006c68b485800266703a5800120404cbe1b190d16814002310c36098002413, 0x2882e2400139d0a30f33a3017110006c52b287802030213c0d470d840d87c238743e20964b00036aa1a44000144243c003e118fd790e00428930d00054ac7980c08c10313a8e1849, 0x410962e002f20c1516001ece8438a8022714898022823139b529120910cf71400150ee12299ece8438a00024214206564b414070a6760614c004224c44b47d89085226b05c4c0074, 0x13c320296390962a120986c589411c3906144b002271721126225a3ec4a2c128c06512372ea084a2500244d60b8c0022e774a0d9181b592d063170004a2a272a4583289421306e5d, 0x91fc1c5b02a40000e8c17e1d16480b4146a35001069016a40010d84c50550e000381e7007000de70069c000773e9092c00860544e96278962a120986c589411c39065e0a0500015, 0x56181483a58246a0e99a12218a85000120745978661b998005844864cc000ac3029074b1a86a1d12164f80c0e80028960941e18908ab283a414d0740096839045066458308200, 0x1386cf66726330006a4b2a43694460e196004b109181b87a69d4a9003a4c487592d062674601d340074bacd4004b04c30d16833c3a66148c5283e102a4520066338cc006532d9a1d, 0x2c02176006630586c563b21025c74b259cce003392c18430819c00090159b073d8609867670003c164233400c161b158ec8663a5d4c97633000d850b05025c522c9d86a658480b07, 0x60b6198ce522c9766243c0604608189a08a28307c34a75d80182ce52331025c5d8480b07130822a7436c297600663059ca477bb564d84b32c4c20512510c1f240b976be281cc6f15, 0x79ccf47e23044b089400b438b40080231120f040009683c060460054141a0068b419e1d331052c12838941b01300292a010880400122e9b81a102d878a6848b0641a00613118400, 0x3381c5a006131d902875325da28000a40228130a000123d9d22a7f26428221007a551c2814000247f0281cb66f0783c006d338f8628508001a2d0678760e96090060c0d2e840e00a, 0x72402c8d340141e0066b522a28000a424c263b2192cd3dc54fe4c08a40e90a080400029090a0cccf68345d4ed16c1c1e1646814d00e07800251507a3c1e0009098307b8a930d28f, 0x909cf7152613ce44103c3cce41000544e2d093aa2a4f394240f08338f836aa590c482004b2a528361f08d181b4d2a9d431590b400ec7704000290903dde103333da0d2698a05b07, 0x11ae1361a558a8820012934762d36a5056b315064a2740590400b91126d3e27168004a1a502884e25002c4661b5828072225589400100a8b4d4ea208960e4f3901c2000353a82a2d, 0x2d800862a16991123611968fa0b21800744420ae46c4011ae0b47d218a8be89058e80042248b17067460e442583d82c820020908922c128e888b82008558a20d09400411d1117240, 0x1111e8634400c160001824ea921100c005236088060050894740b15acc64b1018ed58225109c380201000740b2110444a25009c16002196c5a6d4a0e4d6910582c004011ae13622, 0x65365b8da6d824002909345a0cf0e9980462439800e263f8440631339846c070022d0a35018001ea1083bdd4f0763c9e6c984b218ec20102de8634400c122b01000ca8a0482400a1, 0xe8259edd68379a42869808000b0a8401eef789a844f27609416002ea08c02313c209274288184a0074854210978bc8440074ba9c20276025c0dd078000ee97100812dd6f37c1600, 0x8402400020a0a42507131fce8118680cda360399d0834018007c3f202f00e000a00994e404b95bae66f39dd002002ec04020002c04150803ddef171889e42501001762903849d202, 0x80028260b034026200800282909026000f480984306058347262448581200653edfefc7f3f41e002005052120488416261c805121604800ae7a0502c000e09448b115868dcd28f, 0x409720e960280800140080400290100d200900879783512164f80c008002829018262c024804a308400864020001050520e04c60be0148058a6090003828298302c025823140e60a, 0x802d8052844ec104a19281b878b14b090480002c161b158ec801809b026510803ea70bac83409432521a2e289d0a0730402800c14097024053a1b61a090030548c90180002c1, 0x8820cbc842f82006007d1e0aa1202a10ce328580c00c10100800c561808000160b6186c563b200403052844e091f88d4ca51982cce8c48004004b1c158f2c080c089b032c1ec100b, 0xbe8f05509014226d2443526763a244480900005f4a14e1e0aa274e930060909014e86d8680c00017d28538274e93006864a43e1a2c289d09e72030240001630087c071180d181b, 0x5f830001208a450893428bc140000b1804fa3c154060a038302405489521a03000058c02050f806fa4e1dcfa481c1156e0c0000c02fa4e31804c2049dcfa86241157c2e23ab41400, 0x7d009846667b4006d1038250c0c0c2b8fa4c26afc0400018058c027d308cccf68344f03e0382818ae2facc1c1751098b44c26afc0e00018058c027d308cccf683442c324ea309a4c, 0x4a11c8abd02000064b6013512640201cc4870301800014325058475e81c00031b0ed82a65d0fc08000181c02027bbe408030000802f80380004017b00c00017a80800010100400c6, 0x132640e94050100001249297a0a0006040822ec06050382418461b5401c00030313112640201c12774a0806cba60a9880040000c02455e8b90c131c2d4120031a201007000040c04, 0x4a1dc082711a641a2005a5d182a858180002022840c774a09c460c4606d065e068fd085f0401000ba5e0f81a00018d816ba060000202022852e0a4c89cfa0622818000200810fa8c, 0x4c82432083e92d7a97238595eb21a304260b0000c02020302932083e92c089823a79801c04abc1200010984ea104000040300810ee94032844c2003a6426c15aa9054060000c0202, 0x2048080002018120502800020227024000403044100000808e2060000404040302932090c82064345a0100002018040c0a4c820fa4b0591580474304c76b6040000202018100c0a, 0x81062d56b35d64a5200e4da634402858a34bad59a04000200c0345a1478090000c08890180006044201800050199c0c03000c868335a018000304010968b3e070f64c26b000600, 0x4010300c7a01000040a67008000205308080009008081006020286099499d84801000140404369500e1b508100009018180a02]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 1581345 1566128 autsM_0 autsA_1 autsB_11 specs_11 [] 9 9 511 63 194 27 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1566128 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_1 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 129456) = true := by decide
private def ptags_12 : List Nat := [0x5a47100056471000524710005e2710, 0x5248100056671000526710005e4710, 0x56681000526810005e481000564810, 0x5e49100056491000524910005e2910, 0x5ab210005a92100056691000526910, 0x524618005e2618005ab310005a9310, 0x5a8618005e4618005a461800564618, 0x56481800524818005e2818005aa618, 0x5e2918005aa818005e4818005a4818, 0x5e4918005a49180056491800524918, 0x5aa918005a89180056691800526918, 0x5ab318005a9318005ab218005a9218, 0x5a45200056452000524520005e2520, 0x524720005e2720005aa520005a8520, 0x5e2920005e4720005a472000564720, 0x5e4920005a49200056492000524920, 0x5ab220005a9220005aa920005a8920, 0x524628005e2628005ab320005a9320, 0x5a6628005e4628005a462800564628, 0x524828005e2828005aa628005a8628, 0x5a8828005668280052682800564828, 0x5a9328005ab228005a9228005aa828, 0x56473000524730005e2730005ab328, 0x5aa730005a8730005a6730005e4730, 0x5ab330005a9330005ab230005a9230, 0x5ab338005a9338005ab238005a9238, 0x5ab340005a9340005ab240005a9240, 0x5ab348005a9348005ab248005a9248, 0xb1062010a9062010a10620109106201, 0xb1462010a9462010a14620109146201, 0xad062010b446201094462010b946201, 0xa9882010a188201091882010bd86201, 0xac4a2010944a201094482010b188201, 0xbd8a2010bd4a2010ad0a2010b44a201, 0xbd8c2010bd4c2010b44c2010944c201, 0xad083010bd682010ad2220109ca2201, 0xa1ca301091ca3010bd483010bd08301, 0xbcca3010b9ca3010b1ca3010a9ca301, 0xbd8a3010bd4a3010bd0a3010ad0a301, 0xbd683010ad2230109ca23010ad0e301, 0xba0c4010aa0c4010a20c4010920c401, 0xad224010ad1040109c904010ad0c401, 0xaa4e5010a24e5010924e5010bd68401, 0xbd4e5010bd0e5010ba4e5010b24e501, 0xbd125010bcd250109c925010bd8e501, 0xad2250109ca25010bd925010bd52501, 0xaa506010a250601092506010bd68501, 0xbcd060109c906010ba506010b250601, 0xad126010bd906010bd506010bd10601, 0x9ca26010bd926010bd526010bd12601, 0x9a50701092507010bd686010ad22601, 0xbcd07010b2507010aa507010a250701, 0x9ca27010bd907010bd507010bd10701, 0xbcd2801094528010bd687010ad22701, 0x9ca29010bd688010ad228010bd92801, 0xc000000040bd689010ad22901, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0x55c000005540000033400000114, 0x5940000058c0000057400000564, 0x5d4000005bc000005a40000059c, 0x674000005fc000005ec000005e4, 0x6c4000006bc0000069c00000684, 0x9940000089c0000089400000774, 0x9cc000009b4000009ac000009a4, 0xa2c00000a1c000009fc000009e4, 0xa6c00000a6400000a5400000a44, 0xcc400000bb400000abc00000ab4, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xe7c00000e7400000e6400000e5c, 0xe9400000e84]
private def c_12_0 : List Nat := [0x328e012a10d868b6ca40a309235228155ab15309c82bb629aca42469addae4f0480044210487d9edb6709ce0dc59090a4d80480040db0f820a0760f8004009289dc400009850f923, 0x6e374de41000a04e4107378a4a10d8698e270003c7c2639948002e501c8f809100a04e0f6f0f482a10d8698e090009c502210b6482005532c3e22100005c7c3b1ca469f5000d2a9d, 0x5c08400130a23812000415cf0130a23810005c210ac143c020002e5027e460913880049d3300ce6771c9054222108203edb67b34dedc59090a6d801000cc1b0d1710236569098c24, 0x8cc72351b20800ac574c8e400312393d48270037dff0f88bfa2422813b602ee783c9e6f47a82010001144044007fb7dc0e188bfa27148ab8dcae411001d6211080010b7049e0b059, 0x3c0e43642142f83d0f88c4844b72c165321b0047840410d8783e595b88836003ba54061f0047882245f06c84ba0f86c00df70384361764389fab74513084006fc3a251686c463b17, 0x200074043a01000f4793cc360001085be0870385c4270d824e8780f9f534971a814e40e2b2a81c00080981cde070002e1e0f87c00df5f290790e20c363c371425c3e00012813f23, 0x2881541012b781e26399dc6c1f00158aeb910001d27b048380002073a4f6090100004216fb81c2087138dc80e764022ce67739ddee80dbd5ec047b83800044b158ae343a04c2886, 0x10839be0870385c4273c27026140485c3c8f8b2f81a04000085a210737c10e070b89c6e40fbb20116733b9ceef7406deaf6023dc0400010b4420e6f821c0e17109c121f3a1e0fa97, 0x484c2e1e0a2917d0e20c363c37082303e0f01b3958d62a995a6040022d0e4e0f8002e1e122f8280010839bee070b88102702081ea0d04809267d4b8142600764022cee0dbbc1a00, 0x823004881007d260f01b3958d62a995a603003ac100904001beeb813e1da857e405f2ee7d3c1f61b7a958aeb80400008024f0bc609f0200004210737c10e070b884e04103d5260d, 0x1b7c04274b9e40b0a498801b1e6590415098403a000f01001bf0183c0e0d048283c00372d2901c00082d8da6e6f03400df0b87828a48745882f1868263c37018c5daf07700c00be, 0x8043e2c270a25cf2010080004fd4680d14150b2380600013f51261313240600020080400013f4128a01b24c464640080004013f4128a3098d90030002004020000a1f11114480400, 0x41a1496200980006eb8043e2c472d25dd214080001009008281a008888a240a00008020541a14ae565c024000200814f47b168b93e08000040805000091a150b238080001ba5d4eb, 0x65040088109854f47b168b93e100000c04ca0bb7c208d23a5cb45d6a4622e2207c22130b0ab54d00740110e30c102585a2e50054000233818fe4338c304096168b94015000082004, 0x4a018b6d4728781cc26830cd8220000906482bae042000181102a00b858361f0507984c3351b14c1b000080883428e43e0022919201b0010c88900b00004043d1ec302e4f84c0002, 0x171e0420a1109d2e9a1a960e4914c0de31171e2cc222a6f06000030804c2e040c06c5c786fb81c2e3053904e1e0a08840a45f30e1c282a43554372db4444000100c20130bb7d1a76, 0x289a97a100a0f136b51604c00dc08040006f38374200001040088109b7c30713a90c88481a2a5468518ae4a21b658ecb6af020008644549007eb60d80004030804dbe0440a34301b, 0x3c060803f63af42e554dad44c13000140202021f902130b1e0684421aa1523151ae9546a1daf55c101e060002d170582c00010040a0340810fc4421aa15231519d4f434051e036ba, 0x20aa9871f908624421001a8d2a70c0000401018286e3b8c42e2f0907c201e00010040a83428d02600010040a81021f82683428d00800010040a0340810fc445190d52a81884c2c7b, 0x222a152131888468780d8882ccb3d06014bd0805078242829ca29b5a8b026004d2d056240010c88a91d8e96222000140203012048843542a426313ac302c7b0503d5c971e1002e1e, 0x73b983e00028080213388605a783f01106492b2e036000100c021341059c0e138810fc19742803e0a71851c90e86b9dcc18000080205099c4087e0c9ed3e2d0b0000a020080d0243, 0x1014060140810267e38a0832160c0b4f01b0509c3e974d8d8b273492606f188b8f024b31481000216f2d024585984800010123442000100c021341059c0e138ba014e30a3921d0d, 0x500540003010104261313288e972d175a8120d1c4ea4a09ae4647f512940c506ab2cd03e56b10da1200085a8334028d4a0728b5596671eab5886e09800080102988c27b3a0542400, 0x5c8cc26a3528e0a2ab5d0f42200010144204101e0fc323fa894a0b280cd74bf4d8f978c4119b422cf661782200010140203091f82a7b3a1e1be0a21910682754c312e0f078005a2e, 0x39a486e3b86b521c071e3556c06121fc64060000806050200442123f1d4f4df0509d2e203c04438a04d0c922721b8ee1ad48701878d55b01c58805a8cc22000100c40973f328b411, 0xe8b53e0f000080c090080c08623f1d4f4df0505c3c1413a917d0e101021a105d0395a6058348a207000240c060008402040280c04123f03cea7a08b7c14274b880f01d5026c3833, 0x3f191be170f0504ea45f3021c205c9021aaa2683822c1699ac0a000281002090300c0407311f8f01d16a7c14170f05148be20900211f56c802205000ecca666b0440001028100e7b, 0x201a0100800040302818020410b7c2e1e0a32984a45f438c263869f9800e2001c181067a38be0b6880400030b9b0d6c26d0780e00008241e0a028140002030240204018149c62]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 666115 129456 autsM_0 autsA_2 autsB_12 specs_12 [] 9 9 511 63 126 38 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 129456 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_2 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 522672) = true := by decide
private def ptags_13 : List Nat := [0x3a04b0004e04b0001e04b0001b04b, 0x5a14b0005614b0006a04b0005a04b, 0x524b50005e2b500005c14b0007214b, 0x5a6b5000566b5000526b50005e4b50, 0x5a9250005aab50005e8b50005a8b50, 0x5ab350005e9350005a9350005ab250, 0x5a9358005ab258005e9258005a9258, 0x524d60005e2d60005ab358005e9358, 0x5e6d6000566d6000526d60005e4d60, 0x5e4e6000524e60005e2e60005a8d60, 0x5e6e60005a6e6000566e6000526e60, 0x5a9360005ab260005e9260005a9260, 0x524f68005e2f68005ab360005e9360, 0x5a6f6800566f6800526f68005a4f68, 0x5a9268005aaf68005a8f68005e6f68, 0x5e9368005a9368005ab268005e9268, 0x56507000525070005e3070005ab368, 0x5a70700056707000527070005a5070, 0x5a9370005ab070005a9070005e7070, 0x525078005e3078005ab370005e9370, 0x527078005e5078005a507800565078, 0x5a9078005e7078005a707800567078, 0x5ab278005e9278005a9278005ab078, 0x5a9280005ab378005e9378005a9378, 0x5e9380005a9380005ab280005e9280, 0x529020004a90200042902005ab380, 0x4b102000431020006a90200062902, 0x639020006b1020006310200053102, 0x4a182000421820006e1020004c102, 0x431820006a1820006218200052182, 0x631820005b182000531820004b182, 0x42a020006e1820004c1820006b182, 0x62a020005aa0200052a020004aa02, 0x5d2820004c2820004c2020006aa02, 0x5d3820004c3820005d3020004c302, 0x6290a0005290a0004a90a0004290a, 0x5310a0004b10a0004310a0006a90a, 0x4c10a0006390a0006b10a0006310a, 0x6218a0005218a0004218a0006e10a, 0x5318a0004b18a0004318a0006a18a, 0x6e18a0005d18a0006b18a0006318a, 0x5aa0a00052a0a0004aa0a00042a0a, 0x5d28a0004c28a0006e20a0006aa0a, 0x63a920004c38a0005d30a0004c30a, 0x5d3120006e2920006da920005d292, 0x5d3920004c3920006e3120006db12, 0x4c31a0006e21a0006da1a0004ba1a, 0x5d2a20005d39a0006e31a0006db1a, 0x4c3aa0005d3a20006e2a20006daa2, 0xffc00000ff40004c3b20005d3aa, 0x102c00001024000010140000100c, 0x110c000011040000105400001044, 0x1164000011540000113c00001124, 0x132400001244000012340000121c, 0x136c0000135c000013440000132c, 0x1574000015640000154c00001544, 0x15ac000015a4000015940000157c, 0x198c0000198400001764000015bc, 0x19bc000019b4000019a40000199c, 0x19e4000019dc000019d4000019c4, 0x243c000024340000242c00002424, 0x24540000244c00002444]
private def c_13_0 : List Nat := [0xcc00dedfe1e2e3668dfacd4f4285a90d9a00e6ddcff8ccce739afb7300e6ddd8cff9fafb00331f6a910dfa00cd42779d0df9007da20dcd00cccdcc00c7c8caf8, 0xefceede100eae9ce00b8c420116dcd0094a020c4007aa011b800f1878700c4b05f5dc52f00cdb72d2fb82d003032b8cd00cfd8dde673de9ae5dfe1e2e46b92fb, 0x18f4af8ce1e8ebce0a0016188ce7050b10e1191b0a0500f18066070700f1b8cd7e360394a72707001119020300e18be70203130b07081c02001618108caff0e8, 0x8fe2002e31b72e00cc2de2af8a9565e20018168a8a00cc2df187667807e295e2005663659069c4e11102e200191baee10007af0700050a10af00f1f210001016, 0x706ee3e76387e4e52e6d940ea68eabe92c1aaae200482b95e90099720be500cc2de26e6563e3e1929eabc41ce4006e6956e300cc2de2646395b6af2ef1870354, 0xc43c3db76b9cf922c7f2b9b7004e4cc3f200cc2d78bce422e8ea00f7b7e800f110e4f5ebce7016188ce400e7e8cece00f4f6e400929ec4920089f18900cc2de2, 0x89cc2d90b7f41d992e6d0e9f933824a4f4001d1aad1d00e289cc2df2ad1d0e996d2ef4002d1a992e6d16170e0c9f8e8066f2f20072242877f200c6cc94a092ea, 0x288021002df4af1618909558a7884a599c7b3b3b002d706e69e7588f2e720b91964ff400e289cc2df4af6e69f594a092eae11b3c59a8764b4b001c19adf500e2, 0x580058e307580060546e2f4bf1804382a7115800956e0a4b0010f3956e052f00cc2d2fe2c6894b3b1df59990952e586816170ead0c66782128006972217f7735, 0x72331f6a911272007da2127200dd66660058dd665800cfd8e69a66002d58909597626056878a70e52e6d940ea68eabe92c1aaa58005887af6e6260e1ab1c1eae, 0x1a006d940e8e007b846e7c2572008e427a6d252500e6ddd872424f85a912420094a0258e00d8dde6cf9a73455284840073e6d8ddcf9a615043a782727b00ddcf, 0x62608a0400286e69726070ce1aa58deb45ed76ef3af00e040400e704060f0b09081c040094a0273aa73a00287270e76e60626958e1e52e8e949f931af23824a4, 0x2d6e695206002804040058662d04f1877980066e69453876040006662d04f18028587987070343a79b360600662d04f18028587987909538459c06002804af95, 0x6e6959ac0f0007cc2d280809c6893b0e002d646354b68f2e0900b05a5cc50800cc2d07f5e3af03f1070028cc2d90955a56891d992e680e9f932438a407000472, 0x200d00161805905a5c880500cc2d0835789ebce40fe80d0800c7c8cacbf933246a910d0d003f41bf0f0006cc2d070ee30f0e0092a09428cc2d89b7eaafe11b34, 0x76401d7f1717006882224a7a1d001d0c4a0c00759b0c0c007aa00c1d0069765a5c4e4cc01a00cc2d786b0f0f0005690f350f006e6921765a170d824a0f00687a, 0x480c00cc2d6e656370e78e2ee5e11c920a000a051005000a1618905a5c880a000406cc2d695a70ce89080f1aeb0c080076c6cc2d6ee40ce817bc3df9c7b90c00, 0xf17808070381900a3507009ca1480a00f16b78ccc4098146a79b3408000406cc2d690e080af181780c350600cc2d0570ce69e30af0a60c35789eecee0a00767c, 0x2f0a004b0a0e006260528a690a00050408530a0800016f96070a0001916a070800e70b0700060114158c01008b16180101000604cc2d05070500060407890700, 0x22297ea7341400504682a71114000405060e0f030a796c1050b8942210000406050a6c790e0f03a78f292210b843100086f110009095520f00f1100e0e000e0a, 0x1617152cb332b2b5551500565d5f38c5bedce01fb2b63217005749155d5f38c5c1dce04e2abbb21f1600c24c4e2bc3c1b3c9d7371fba1500f103678114b894, 0x160016566390690d0d00956e0d544682a7111600b80d340d000d118fa0200d00d47e7115150016155e3917186547bec0414dba1500bd23b5b13118005537bd17, 0xb818504602a7111100191ba3180016d8cfc8ddd5d6e6dedfd0d1d2d3d9dadb9acc0e0a158be77b8417b83da27d0b170049575648c21700d8dde6cf9acc909552, 0x1500e6d8ddcf9a331fb251b4b5611100d8e6cfd9dadbddd0d1d2d3cc7bdedfd5d69ac80e0a8be7150d7116176e11b83dbe18490b770d00a29d4f2c9118003c3e, 0xd0d1d2d37b730d11250c1213d4cd0c00e1981c1eae1300514483a8131200e6d8ddcf9a3032111561507da28f68121100e6d8ddcf9a6d94b451b15bb22685a912, 0x2e0c53916a0b0200060405100a0f14020e0309942e8be76f960b0c00737b0216259ca1450200720c0202007b73b8128ae1f17402364294a72227130200ddd8cf, 0x4020107010003029d020003027704000804021f020002cf040008030226030002d80300022d02000605040a0e0f8b03e71014020994]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 1581345 522672 autsM_0 autsA_1 autsB_13 specs_13 [] 8 8 255 63 175 37 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 522672 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_1 hmB_13 chk_13
private def autsB_14 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private def specs_14 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_14 : autsB_14.all (isAutWord 7 1564528) = true := by decide
private def ptags_14 : List Nat := [0x5904b0004d04b0002d04b0002b04b, 0x4d14b0002d14b0005c04b0006904b, 0x7324b0003b24b0006914b0005914b, 0x5a4b5000524b50005e2b50005a2b50, 0x5ab150005ecb50005e6b50005e4b50, 0x569350005ed250005e9250005ed150, 0x5ab158005ed350005ab350005e9350, 0x569358005ed258005e9258005ed158, 0x524d60005e2d60005a2d60005ab358, 0x566d6000526d60005e4d60005a4d60, 0x5ecd6000568d60005e6d60005a6d60, 0x526e60005a4e60005e2e6000562e60, 0x5e9260005ed160005e6e60005a6e60, 0x5ed360005e936000569360005ed260, 0x5e4f68005a4f6800524f68005e2f68, 0x5ed268005e9268005ed168005e8f68, 0x5a307000563070005ed368005e9368, 0x569070005e507000525070005e3070, 0x5a307800563078005ed170005e9070, 0x527078005e507800525078005e3078, 0x5ed178005ab078005e907800569078, 0x5ab180005e9378005ed278005e9278, 0x569380005ed280005e9280005ed180, 0x429020003a902005ed380005e9380, 0x3b1020006a9020006290200052902, 0x6b102000631020005b10200053102, 0x6d90200065102000539020004b902, 0x62182000521820004a1820003a182, 0x6b18200063182000531820006a182, 0x52a020006d982000651820004b982, 0x652020006aa0200062a020005aa02, 0x653020006da82000652820006da02, 0x4290a0003a90a0004c3820006db02, 0x6a90a0006290a0005290a0004a90a, 0x5310a0004b10a0004310a0003b10a, 0x6d90a0006510a0006b10a0006310a, 0x6218a0004a18a0004218a0003a18a, 0x6318a0005318a0004318a0006a18a, 0x5aa0a0006d98a0006518a0006b18a, 0x6530a0006da8a0006528a0006aa0a, 0x53b1200043b1200043a920006db0a, 0x4bb1a0004ba1a0004c39200065312, 0x43aa20004c39a0006531a00053b1a, 0xff40004c3b20004c3aa00053aa2, 0x102c000010240000101c00001004, 0x1114000011040000105400001044, 0x11440000113c000011340000112c, 0x116c000011640000115c00001154, 0x1544000013240000119400001184, 0x1584000015640000155c00001554, 0x166c00001664000015a400001594, 0x179c000017840000177400001764, 0x19940000198c00001984000017ac, 0x19bc000019b4000019ac000019a4, 0x242c00002424000019e4000019d4, 0x24540000244c000024440000243c, 0x24740000246c000024640000245c, 0x24a40000249c0000248c00002484, 0x24b4]
private def c_14_0 : List Nat := [0xd2d4d60107d70700d21f111e8207120700ea01171644804c00eb1b444c7a4400b06d1b0082191b010100eaeb68634ded00eaeb888e4dec00cd64eb00c45fea, 0x2200dbdc1200eaeced010217b7447367220200ea4c0116176a024412020017677316071d111231a6858b6d50929678461200988d256d00293193310030317c31, 0x2c00db0e15168599403f768b00595e8085005a5d5b5e00afe95b00595b5eaf5900d20e0e00e582b08200b6e5b5b1b4b28200e3e45000e0e13100de222200dddf, 0x2d5f1a00b72305006803766f72d212140d228198e048a67938538704000405031a03006874263b008bebea01e9171644856773802c2511843b4e7e2c00998e2c, 0x383723d2db12dd0f2d8f1f32008c868f5e1c0da1625c515b9f4e5754ae2d00031a18ea2a756e39327b2300eb1b1a4568812e435f794b1a00eb1b7b7d4381664d, 0x432c595e397166634f8460101f850f088c971c9b902b08000a09082108004ba6c32e66003738a54b00e943cd4300e9a34300403faa39002c68743b403f0405a6, 0x8003259086d5e2c67a534630acd64890d1f002c32595e3971e9454d474fac0a002c32595e39714366634f608408090f0385726514776c2b0800595ea0090032, 0x9b3e41ab2100685965728024140d066c98a0da2b209b3e41ab2100db0e1516108e59805a5d5b1f0034356b10007398100a002c32595e081f352563aa0a24cda4, 0x290c001f211d1e2568595ea01f0034358f25001fdb2134352d0f106561140d5e81875c515b7f4e5754ae21001fdbd3d5d8d968595e210fa08c971c0d2490732b, 0x234b745929000cd2db1222dd1fe0a637658c0f21000c4cdb0e15168e850c006863590ce94d4fc45f83a2121fdd0c0008cd6489a4db1222dd0a1fa6e236e30cab, 0x2a74990e13001bea18332e052b950113174405008d671313000c376a18160118007423180069a6346a19181a0c000c211b4c031a18292b6903002e05712b004c, 0x31e35082e603030003e7e8030008035e13688e0e0709ea0192961617184644847c672f0300464e7818001d1e096801110900035e0805d21222dd1fe0e2a6e3ab, 0x392495a64a367a6c141a00abbf27a619005a5daf180002d212dd0e1d1e68635954a09e521300b8b90900b0b1b2080002070e68634d0700888e4d0700b7c3c4cd, 0xf1300d212dddb658c0f080002d2122203d107ceb308d0cf09bbbd13888e545918a4a919391a95154a7a070007b30802d2122203ced1d0cf138e18a9a4598854, 0xbcbe1f0002081307d21222031a24b0a6a2273aa7ad301a0002d212220307c5c6243fa20e6871451a00020e1a880e0055561a1a00db15167e1a00d212dddb7297, 0xdddbbac609c7e3c8e2c9ca0e6859450a713e190002d212220307cbc5dddb1a13b0cce3c7e2c8c9ca0e6859450a713e13001a02081307d212220309191f1300ba, 0xb009131aa21300baacbcc2bec1c01a001913070e6863523cad71491300130702d2122203dddb19b009ab1fbfa20e686359520aad424971190002d212220307c5, 0x130002c4c5c6eadb26071516100e0074714507000713c4c5c6c7c8c902a2ca020007c4c513c619020e681a45710200d23c407b4a70940d1a00190702d2122203, 0x3f0a592604a61a380a00d212dddb0f1a8f62701d544a9d1a00d2db120ddd9a0f1a000774181800023437a6190002c4eac5c60ea6a23837131a070e00db15166b, 0x13161038a60a000e0a0105000201d2db121516221003a6193813010002eb054c014d455a16179d10118a0100022b190aeb0c07230a0002d212dddb2b0e081840, 0x353b59678d0d040002050ab0911b12ddc31908dba638040f8f0d1d1c675974a12a5c58a804000205c3a6380a19b0911b6b0d8d5974403f040400021bdbc31915, 0xd8d935051e0f6b140d06878dda592074a1539c9f480e0500786f3d0e000235d2122203190825860d1d1c676259a15c5853af9f4e5457ae05000205b01b910a04, 0x50001c406000105ba05000503010100030a050002031beb2b070c2303000402d21222031905a6e238e30bab2a287477591467030002d21222031908dddbd3d5, 0x4020106e201000301220100010683010007120300030235020005030713030001ea0700061905000504e30400050609]
private def chunks_14 : List Nat := c_14_0
private theorem chk_14 : checkSymLeaf 1581345 1564528 autsM_0 autsA_1 autsB_14 specs_14 [] 8 8 255 63 141 33 ptags_14 chunks_14 = true := by decide +kernel
private theorem solve_14 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1564528 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_14 hmM_0 hmA_1 hmB_14 chk_14
private def autsB_15 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_15 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_15 : autsB_15.all (isAutWord 7 1566640) = true := by decide
private def ptags_15 : List Nat := [0x564b5000524b50005e2b500007304b, 0x5e6b5000566b5000526b50005e4b50, 0x5e4f5000564f50005ecb50005a8b50, 0x5ed150005ecf50005e6f5000566f50, 0x5e935000569350005e925000569250, 0x5e7058005e5058005ed450005ab450, 0x5e925800569258005ed158005ed058, 0x5ed458005ab458005e935800569358, 0x564d6000524d60005e2d60005a2d60, 0x5e6d6000566d6000526d60005e4d60, 0x5e3060005ecd60005aad60005a8d60, 0x5ed160005ed060005e7060005e5060, 0x5e936000569360005e926000569260, 0x5e4f6800564f68005e2f68005ab460, 0x569268005ed168005ecf68005e6f68, 0x5ab468005e936800569368005e9268, 0x5e4f7000564f70005a2f70005ed468, 0x5a8f70005e6f7000566f7000526f70, 0x525070005a3070005ecf70005aaf70, 0x5e707000567070005e507000565070, 0x5ed170005ed070005ab070005a9070, 0x5e937000569370005e927000569270, 0x5e9278005ed178005ed470005ab470, 0x569280005ed180005ed47800569378, 0x421020003a102005e938000569380, 0x621020005a102000521020004a102, 0x641020005b902000539020006a102, 0x4a182000421820003a1820006d902, 0x6a182000621820005a18200052182, 0x5b18200053182000431820003b182, 0x53982000439820006b18200063182, 0x53a0200043a020006d9820005b982, 0x4c3820006db02000643020006da02, 0x5210a0004a10a0004210a00064c02, 0x4a90a0006a10a0006210a0005a10a, 0x6a90a0006290a0005a90a0005290a, 0x5218a0004a18a0004218a0006d90a, 0x6498a0004c18a0006a18a0006218a, 0x64a8a00064a0a00053a0a0006d98a, 0x6da1200064c0a0004c38a0006da8a, 0x4c3920006da920006429200053a92, 0x64b1a0006da1a00053a1a00064c12, 0x4c3a200064c1a0004c39a0006db1a, 0x4c3aa0006db2a0004c32a00064c22, 0xff400064c320004c3b200064c2a, 0x10440000102c0000101400000ffc, 0x10840000107c0000106400001054, 0x132c000013240000121400001104, 0x135c000013540000134c0000133c, 0x136c]
private def c_15_0 : List Nat := [0x120066565569743e40416a225800be7c4100bdbe2240003d3ca73e003e3c40ab3c003f3d3d00413dab3d00575559ad550056585aad56003432c6c700a4a530c6, 0x910008900e0cb1b05b0c00646f235a0033c71e911d20001d201d001b1f9f20001c1e1e00201c9f1c00335a33003531a55a00bf1685105900bf84160014161285, 0x5b90c8c954809a0202008a9529c900561266c7590c5b9020710a1aad9a54c800736829ad000e44b1b05b5b001266c7715a0c0c00bfc0120c66c1910c00928623, 0x1e0805a78d800a1a689e514862824c606f37af0e5cb11a00375db137001762b362008a8f48800059c005809e1a0500c19f80008b96225b005612596671c7200c, 0x3c27b00c3a4a5305d005655135c00151314811300bf8485bdbe1069742215001311158511001abd341a00376a343400a46a323700c7580266553e4177595b22, 0x97c4a28638439d0100c1c25d0028c5aaab3b1f00555d1b1b00c6326640257b1b1b00223ba432258188ab8c871c46399d1b1f9f1b0088660681007baac03f9406, 0x42957e7d3b5d008a952a4200bdc71a5c881d1e121374011f4268091f008a952b4200bd6349429da15e1f001a127416131b281fc75c81881d1e118f0901c0035d, 0x7b0054c75c8812166e227a32532eb34e2d7f86033200c632668114877a2d50b3b25f3200c71a5c88688a095e00c71a5c881112bd631f5d5409681f00bd636b54, 0x2c4b49839d4f3aa801008793282e00c75c88125432b4beb5b640b77ab82c53b9babb7b2d504e5fb32e2d008765065f004e50b2b35f5000ac64502db32d0003bc, 0x941e54a63b22904a361d06bf1fb047392c06009370062c0044386f1f00989c391d0033c7126d111a00c71a12115c881e1d1f5e2d1513745b811b402e6e752801, 0x4aa63b322793ab4738b106007e72783b737952320068733b2abe7d2e00561a885f8c472d00bf851f00563d7111025d068a95303b6dbe427d060002563d71115d, 0x6671261f00031e208b5802060012111a5c696d88067a7e1f502c038692240300646f242c00111a7e6d882c5f271f00563d711a9406091f811e11026d902d2e54, 0x56713d3c7a24075a91c004c1998e18170d0bae0400241ac76956713d7a3c33504e0787931f07000789998e180d43ae07001ac76956713d7abf5a5065701f2400, 0x6c140a0c001a9b8a95572971140087931f0e0015078b1c88698c870e0ba531a0a3460b0069140e6635a0a3460b00698b0807000356026633046d04001a33c769, 0x1046915078b05060333a055940b3d3c1f0ca90e6c237697170c00010433a06915078b0a148f490fa30e00010415070333a0550e690c06948b054f4d76b32352, 0x15070640373022a57c253faa060074960806005655697413304034050001030604158b0769050c668d55803ea00a774168510e823b4ca72c01007379510e00, 0x55c06153e0877410c3021a00e0a0f9f9895274851a79c1d620daf6160b305001266557267563e4159106a5b1e080a8d0680272a980f00bd6a0c0006878c4506, 0x10212115c038830bd636b055d54092e737e2a020001025c0330bd1681116b88120513961b282b98092e792f528305000105580c02308b0200011e888d5655, 0x700090504070700041509000601022901000609940600022009000809061f0800021a09000605040b080003550600030504a003000504040002c70500023303, 0x2010304a90100063c0400063d0300010704190100010302520200050206ad020005017901000708040a050004058b0400040569080008010798]
private def chunks_15 : List Nat := c_15_0
private theorem chk_15 : checkSymLeaf 746529 1566640 autsM_0 autsA_0 autsB_15 specs_15 [] 8 8 255 63 135 36 ptags_15 chunks_15 = true := by decide +kernel
private theorem solve_15 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1566640 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_15 hmM_0 hmA_0 hmB_15 chk_15
private def autsB_16 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_16 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_16 : autsB_16.all (isAutWord 7 260256) = true := by decide
private def ptags_16 : List Nat := [0x5e6710005e471000564710005e2710, 0x5e681000526810005e481000564810, 0x526910005e4910005a491000564910, 0x5e2618005a9310005ab210005e6910, 0x5a8618005a661800526618005a4618, 0x5aa81800564818005e2818005aa618, 0x5a6918005e4918005a4918005e2918, 0x5ab218005aa918005a8918005e6918, 0x5a452000564520005e2520005a9318, 0x5e472000564720005e2720005a8520, 0x5a6920005e4920005a4920005e2920, 0x5ab220005aa920005a8920005e6920, 0x526628005a462800564628005e2628, 0x564828005e2828005aa628005a8628, 0x5ab228005aa828005a8828005a6828, 0x5a473000564730005e2730005a9328, 0x5ab240005ab238005ab230005e4730, 0xb1062010910620108906201005ab248, 0x94462010b9462010b14620109146201, 0xb44a2010b188201091882010b446201, 0xbd8c2010bd4c2010bd8a2010bd4a201, 0xad222010ace22010a4a220109ca2201, 0xbd883010bd483010acc830109c88301, 0xb9ca3010b1ca301099ca301091ca301, 0xacce30109c8e3010bd8a3010bd4a301, 0xad223010ace23010a4a230109ca2301, 0xba0c4010aa0c4010920c4010bd68301, 0xa49040109c904010bd8c4010accc401, 0xbd684010bd904010bd504010acd0401, 0xba4e5010b24e50109a4e5010924e501, 0xbd525010bd125010acd25010bd4e501, 0xace25010a4a250109ca25010bd92501, 0xb250601092506010bd685010ad22501, 0x9c926010bd5060109c906010ba50601, 0xbd926010bd526010bd126010a492601, 0xb25070109a50701092507010bd68601, 0xace270109ca27010bd9070109c90701, 0xa4a290109ca29010bd688010bd12801, 0xc000000040bd689010ace2901, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0x114000000c4000000bc000000a4, 0x9b4000009a40000099400000554, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xaec00000adc00000ac400000abc, 0xcd400000bcc00000bc400000bb4, 0xdec00000de400000dd400000cdc, 0xe3c00000e2400000e0c00000df4, 0xe6400000e5c00000e4c]
private def c_16_0 : List Nat := [0x9b4646004d58659d65004d589c65004d9b5800a84c4d004c0e4d4c004d584d00586566215800205867580020216858000e58570f0e004c55560f4d206768214c, 0x8e70330b3a847c453a004666aabe674b60010100654d9e46161019856700374c660065589e22316c4c00b9464c4600b8b946b7bcba9c9dbdbbb69fb4a0a14600, 0x6c19bfc0a2842da31d59a41d0099970b0951840065584c9e4b6003b368263e6c700065584d9e46abb4acb5adb2aeb1afb068004d243c463716824b602506036a, 0x158d3a00654d589e9fa0464c70856c19bfc0c1a2c2a3c3c4c62d0b1b2b5254a533a6a75900c72d2d005556c597980c2d00654d9e9fa0464a483c243a4c701085, 0x1d31104b60033eb3681d004d1d465937164b6006038e0b3a7d1a45329a8b6a1e2a694f151d000b78035d33458b7c3232008c7d3333004d4616373c3a82614f35, 0x4e2827745b1308077215245f772a2e1f838995380d82887a341300735c1815005b4b60048f0d0c9a7b32243d4f5c5e151f136b90864413007d5f1f3200654d9e, 0x860048f0d0c7d9a1f1c0060043c61823d765e0d0c9a8a18853548088c242f2c476f711718002047241c4f1818007d7b351800654d9e31104b603e0494934341, 0x370860610423648f474e430d0c11779a6e2f1e004d584a55561f6921226004282664474eb44311b5774f291e859a082f8f5a2c1e0020471c4c6c60281f004637, 0x6c19bfc0c1c2c3c4c62d1b2b4713004666184b180065584666601d5556139e9fa00418621e93a226a36c1c69615b212363a418001d555613464a1f69211e6c5b, 0x586546664b60049e3e266c088f9fa0a2a3010e0f56490ca48a7b13204a483025741300695b304f5c141300130e0f000e55560f0e004d58461d555613181685, 0x5504080d8f0600030b75090065469e9fa0a2a366603e4b010f065755035d75a40a098c7d7c8b3606000a2a1a480a0058659e4666603e266c4b04081303069106, 0x6d6f34175e69120a0011354a11000646664b600155049394430f49560e2827745b204a48257b2e0c90768f390a0003b3030065584666604b010f9e3e266c0609, 0x10e0f2909555649040d9493768f4308076c96414e275b2015174a83392a900400064666604b010e0f5556490494930a4e413f858d8b088f0c7b118c4f2f2c6b, 0x50400584d65010e9e031046168567bfc0c1c2c3c4c62d0f1b490b5466525d6c264042928d873b358204004d0146664b6006b46803b50a04030058064666604b, 0x58469e66010f0e031610676c85bfc0c126c2c3c4c62d1b495d0b525404365179020100584d659e031046166c850167bfc0c1c2c3c4c62d2b046a0f1b490b5387, 0x401023c010003017e0100030180040003023d03000201030300817f3c0300030201500200020e030001a90200654d]
private def chunks_16 : List Nat := c_16_0
private theorem chk_16 : checkSymLeaf 1581345 260256 autsM_0 autsA_1 autsB_16 specs_16 [] 8 8 255 63 72 38 ptags_16 chunks_16 = true := by decide +kernel
private theorem solve_16 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 260256 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_16 hmM_0 hmA_1 hmB_16 chk_16
private def autsB_17 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6]]
private def specs_17 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_17 : autsB_17.all (isAutWord 7 1817504) = true := by decide
private def ptags_17 : List Nat := [0x5e2f50005a6b50005a4b50005e2b50, 0x569350005ed250005eb250005ecf50, 0x5eb25800569058005ed350005a9350, 0x5ed358005eb358005a9358005ed258, 0x5e4d60005a4d6000564d60005e2d60, 0x5eb260005ead6000568d6000566d60, 0x5eb360005a936000569360005ed260, 0x5e6f68005e4f68005e2f68005ed360, 0x5ed268005eb268005ecf68005eaf68, 0x5e4f70005e2f70005ed368005eb368, 0x5e3070005ecf70005eaf70005e6f70, 0x5eb270005ed070005eb07000569070, 0x5ed370005eb37000569370005ed270, 0x5eb37800569378005ed278005eb278, 0x5eb380005ed280005eb280005ed378, 0x5a1020004a10200042102005ed380, 0x4c1020005b9020006a10200062102, 0x4a18200042182000659020006d102, 0x5b1820006a182000621820005a182, 0x4c1820005b9820006b18200063182, 0x542020004c2020006598200054182, 0x4c38200065b020006d30200065a02, 0x4a10a0004210a00065b8200054382, 0x6a90a0006290a0006a10a0006210a, 0x5a18a0004a18a0004218a0006d10a, 0x6598a0004c18a0006a18a0006218a, 0x4c21200065a0a0005420a0004c20a, 0x65b92000543920004c39200065a12, 0x65b9a0004c39a00065a1a0004c21a, 0x4c3aa00065ba2000543a20004c3a2, 0x65bb20004c3b200065baa000543aa, 0x121c000012140000110400000ff4, 0x1274000012640000124c00001234, 0x132c000013240000128c0000127c, 0x133c]
private def c_17_0 : List Nat := [0x121849608d2a2b7a8e00041e4e8d0084478c008730315555005e114e66018b00425e015e00118a8a008a6e1c1d708a001819708a008a7325267474002324748a, 0x8b558c523e86855200865b8600875a7f7d7e808182838b558c8e524a23124e40460119608d2a2b7a520087525200875a7f7d7e808182838b558c24134e414601, 0x80818283525e558c6641134d4a2f4100875a7f7d7e808182835e55668c5241462f1257492e41008c3e868566007f7e7d5e114b66015e00875a7f7d7e80818283, 0x1200410e1003613f1b0e0072401212002f2e3a2c7c3b3d7b2c007732303a0075763232002f3a3c2e7b772c2e002f3134752c7c3a3c7b2f00874141005a7d7e7f, 0x750e1b4e2349682e690f602b272a7a0e0031347549680c602b272a7a2e0041070a531b00410e695c021b530a09450e00411319651230330e695c021b530a0945, 0x4122254e07087d012200585908095a08000c6b0d106722000f0c670c00412c476207024e1271333449776b650c602227217a13002625652e12002c1913123134, 0x37002f2c0e18407030331b4e1411717f4f251400410e5e08074b42141870114f73252f0041190e5e4208070e00192c0e133031497722602827787939377a0e00, 0x682b690f600b00412f2c4e234933304c24140e48630903565d682d2e0b6a030041142f2c0e133031495d37220260672903483a00313077282729782900252672, 0x4c3033530954562d0b00412f2c4e140e3a2349303332030b5d02691060271f20780300413a23492f30323324140b026910602b272a7a0b002f493330140e5f12, 0x70a3e0844307d4940011c156048290500412f2c140307087d7f01608d057a353878030041142f2c4e030b2325135030090e4051160300410a09450e00412c49, 0x39090041092c054e034930135b2402652e02007d7e7f808381820e00092c054e0384662330490b00412c054e033e080b307e7f2325401150090e511609004103, 0x25e08074203436e1c0300032c054e0b0e020f494f3033116c436f1a0200020b0e2c054e2325177343110f002c054e0223251330312260282109731e0200787a, 0x53538780500748a032c23250760090b2207003134710b003033710900741e21050700097a360500025e420806030041025e08074b4203114f232573020041, 0x8a03070b6009260e100d0f373134690300748a0b6007031124090c640900748a0b6007030e100d630f347211003033690f000e68890e000241880e001e050b, 0x4b03000302412c4e060a087d010709046005441c1d6d010003022c4e06087d010460090718196d050004050400032c4e30331b0900032c4e31341b0700740303, 0x3010206010001080100015e01000103]
private def chunks_17 : List Nat := c_17_0
private theorem chk_17 : checkSymLeaf 746529 1817504 autsM_0 autsA_0 autsB_17 specs_17 [] 8 8 255 63 88 27 ptags_17 chunks_17 = true := by decide +kernel
private theorem solve_17 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1817504 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_17 hmM_0 hmA_0 hmB_17 chk_17
private def autsB_18 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_18 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_18 : autsB_18.all (isAutWord 7 1042080) = true := by decide
private def ptags_18 : List Nat := [0x5e2810005e6710005e4710005e2710, 0x5e4910005e2910005e6810005e4810, 0x5ab410005e9310005eb210005e6910, 0x5e4618005e2618005a2618005eb410, 0x5e2818005a281800568618005e6618, 0x5e2918005a2918005e6818005e4818, 0x5e9318005eb218005e6918005e4918, 0x5e4520005e2520005a2520005ab418, 0x5a2920005e2720005a2720005e6520, 0x5e2628005e6920005e4920005e2920, 0x5e4828005e2828005a282800568628, 0x5eb428005e9328005eb228005e6828, 0x5e6730005e4730005e2730005a2730, 0x5e9340005eb240005e9330005eb230, 0xb90620108906201005e9348005eb248, 0xa446201094462010b94620108946201, 0xa44a2010b9882010bd862010ac46201, 0xac4c2010a44c2010bd8a2010ac4a201, 0xbd8830109c883010ace22010a4a2201, 0x9ca230109c8e3010b9ca3010b1ca301, 0xba0c4010b4e43010ace23010a4a2301, 0xba4e5010b4e44010bd904010bd8c401, 0xba506010ace25010a4a250109ca2501, 0xa4a260109ca26010bd9260109c92601, 0xbd927010bd907010ba507010ace2601, 0xa4a280109ca28010b4e470109ca2701, 0xa4a290109ca29010b4e48010ace2801, 0xc000000040b4e49010ace2901, 0x124000001140000003400000024, 0x174000001640000014c0000013c, 0x7740000056c0000056400000554, 0xbb4000009940000089c00000894, 0xefc00000ef400000dd4]
private def c_18_0 : List Nat := [0xb0d4a0b00733d3b7475767784151b5285193a5d6c00733b255d5d006b3c431b52111a5d5d003c43106b006b6c3a3a005c6210115f78328500733d3b3c3e1f84, 0x900733d3b747576770b40490a4112781d1e224d1e004748121200733b6c0b4049050a414a1b1d09620d03666522234c0d000205620d0008093a6e25244c0900, 0x1f234e0900733d3b747576770d09841b41521c400c4d85166a672b2a4609000984194d4d005d3a4d00733d3b747576770b40490a414a1b1d0912781e4c1f2358, 0x1d000d23223132551c00120b490a7247484445291b00090d12711200090d701200096f0d007309090074090900753b3d76770950513f1c840b1e0a411d124c78, 0x90b490a4a1b020f035c18083a0200090514066703000d0b490a4a1b1d024e1f285405062b6702000d1b0b490a4a7a44457b304e02031c660200020366651c, 0x105362130356632203000d236b33344f08005f60360600090243035c14837e827d0506381668531505006769370600090e175e050009183a1939266d1a274b03, 0x82572524226402000d0902033c3e1f7a7b23202e5b452f2144570c224213632c2d6a06000d02033c3e1f595a2f050012090d02050f727d7a7e7b140635611108, 0x20002790200027c040003020506010100010462010002800600027f0500020d09030705030025183c050002810300090d02033c3e1f7a7b2305202e065b8321, 0x10302430100090405020f324e0200030d0523030003025803000d0402061f282b54]
private def chunks_18 : List Nat := c_18_0
private theorem chk_18 : checkSymLeaf 746529 1042080 autsM_0 autsA_0 autsB_18 specs_18 [] 8 8 255 63 54 26 ptags_18 chunks_18 = true := by decide +kernel
private theorem solve_18 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1042080 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_18 hmM_0 hmA_0 hmB_18 chk_18
private def autsB_19 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6],[5,1,2,6,4,0,3],[5,2,1,6,4,0,3]]
private def specs_19 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3)]
private theorem hmB_19 : autsB_19.all (isAutWord 7 779892) = true := by decide
private def ptags_19 : List Nat := [0x5e6b50005a2b500005304b0001704b, 0x5eab50005aab50005a8b5000568b50, 0x5ab458005ab158005ab45000527250, 0x5a8d6000568d60005a2d6000562d60, 0x5a8e6000568e6000524e60005aad60, 0x562f68005ab460005e726000527260, 0x5eb168005ab16800568f68005a2f68, 0x525070005a307000563070005ab468, 0x5a307800563078005eb170005ab170, 0x527280005eb180005ab18000525078, 0x631020005b1020003b1020003a902, 0x521820003a1820005390200043902, 0x5398200043982000631820005b182, 0x5c20200062a020005aa0200042a02, 0x6e3020005c3020005c28200064202, 0x5b10a0005310a0005a90a0005290a, 0x5218a0006d10a0005390a0006310a, 0x5398a0006318a0005b18a0005318a, 0x6e30a0005cb0a00062a0a0005aa0a, 0x110400000ff40006e21a00064b12, 0x11540000113c0000112c00001114, 0x154400001194000011840000116c, 0x2534000024240000198400001764, 0x254c000025440000253c]
private def c_19_0 : List Nat := [0x4a4dea000a57aa069a3403e925371eb830a12f5fbb4a69d1a016c489000ec2952001aa5402caa54001af5e027af5e02d5cbb7c1830172edd, 0x38da72274014af547d24a6e98d0b181e12b623cd0052bd51f4929ba6402c60785215b11e800295ea819f4929ba68069a0614262457681ab8, 0x8e38f80526a81836359477c1c6805ea949f4c91bca3541d07811869a00bd503527d24a6e9901a741c5408cb98182724d0054a57a63ec4c1b, 0x34a43c18e40c859451300340d48d58caf1936de320be908140a80030881428006ba105480058c8440a444000d501b18f8758c870d006a841, 0x681a458c88340a24a2d724980006b920a177afa4000cd201b023175c29632225c01a065c7ac6828b8006a46a014b93408c607c9604d000, 0x305e80d62ac89d58d030991140825aec5a897342152d0c08034358ab831c89800a578d6260d9c6c8514e2e00d031a80ba460283b4831c80d, 0x4610001549c1001a0408006695b12f40c0164087b412196c4244dc0100bd49a06059182f428d2a7506ae12196b376f5fd54b59ad7040019a, 0x8f8300080864808002341808309063cc2021e0a4cd010034180a90e2c62c64402c82865b8400100c902002016c1800154bcf010005529, 0x1810410701000a8040004d2c020009a640c0030c04381]
private def chunks_19 : List Nat := c_19_0
private theorem chk_19 : checkSymLeaf 1581345 779892 autsM_0 autsA_1 autsB_19 specs_19 [] 7 7 127 63 49 28 ptags_19 chunks_19 = true := by decide +kernel
private theorem solve_19 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 779892 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_19 hmM_0 hmA_1 hmB_19 chk_19
private def autsB_20 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6],[3,4,5,0,1,2,6],[3,4,5,0,2,1,6],[3,5,4,0,1,2,6],[3,5,4,0,2,1,6]]
private def specs_20 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6)]
private theorem hmB_20 : autsB_20.all (isAutWord 7 2072048) = true := by decide
private def ptags_20 : List Nat := [0x3b64b0003d24b0003a14b0003614b, 0x5eb258005e9258005ed158005eb158, 0x5ed358005eb358005e9358005ed258, 0x5eb260005e9260005e2e60005e2d60, 0x5ed360005eb360005e9360005ed260, 0x5ed278005eb278005e9278005e3078, 0x5ed180005ed378005eb378005e9378, 0x5e9380005ed280005eb280005e9280, 0x6b10a0006a90a005ed380005eb380, 0x4c39200065d0a0004c38a0006a18a, 0x4c3b200065d2a0004c3aa00065d12, 0x13240000110400065d32]
private def c_20_0 : List Nat := [0x69b66b1800c558501762b1400818c30010aebcd3a50800a83d04430804935290801c29851810401ca2cc0820072099c7, 0x71821411010010c100606018018184700216c18004514075e0ed14071f8ac0c01430550800819010051aa1400c6180]
private def chunks_20 : List Nat := c_20_0
private theorem chk_20 : checkSymLeaf 1581345 2072048 autsM_0 autsA_1 autsB_20 specs_20 [] 6 6 63 63 22 7 ptags_20 chunks_20 = true := by decide +kernel
private theorem solve_20 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 2072048 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_20 hmM_0 hmA_1 hmB_20 chk_20

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
