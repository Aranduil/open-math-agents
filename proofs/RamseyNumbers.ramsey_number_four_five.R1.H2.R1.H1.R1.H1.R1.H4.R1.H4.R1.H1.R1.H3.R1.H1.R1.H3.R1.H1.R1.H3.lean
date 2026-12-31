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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[0,1,3,2,5,4,6],[0,1,3,5,2,6,4],[0,1,4,2,6,3,5],[0,1,4,6,2,5,3],[0,1,5,3,6,2,4],[0,1,5,6,3,4,2],[0,1,6,4,5,2,3],[0,1,6,5,4,3,2],[1,0,2,3,4,5,6],[1,0,2,4,3,6,5],[1,0,3,2,5,4,6],[1,0,3,5,2,6,4],[1,0,4,2,6,3,5],[1,0,4,6,2,5,3],[1,0,5,3,6,2,4],[1,0,5,6,3,4,2],[1,0,6,4,5,2,3],[1,0,6,5,4,3,2]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 1581345) = true := by decide
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,5,6]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 746529) = true := by decide
private def autsA_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private theorem hmA_2 : autsA_2.all (isAutWord 7 666115) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6],[6,1,2,3,4,5,0],[6,1,3,2,5,4,0]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 55968) = true := by decide
private def ptags_0 : List Nat := [0x2d14b0006504b0005304b0003304b, 0x3a663000396630007c1630000f063, 0x3c663000726630006a6630005a663, 0x78663000746630006c6630005c663, 0x4da710005147101405548b1805518b, 0x526710005a471000564710005e2710, 0x5d4810005aa71000568710005a6710, 0x4dc8100049c810005da810005d6810, 0x51e810004de8100049e810005dc810, 0x5e2810004e0810004a0810005de810, 0x5a681000526810005a481000564810, 0x5d491000514910005aa81000568810, 0x59e9100051e910005da9100059a910, 0x564910005e2910005a091000520910, 0x568910005a691000526910005a4910, 0x5a6a1000526a10005d6a10005aa910, 0x526c1000564c1000564b1000568a10, 0x526d1000564d1000568c10005a6c10, 0x568f1000564f1000564e1000568d10, 0x569010005a70100052701000565010, 0x5d8618005d6618005d4618005ab210, 0x5e26180055e618004de618005da618, 0x5a661800526618005a461800564618, 0x5d481800494818005aa61800568618, 0x49e818005da818005d8818005d6818, 0x526818005a481800564818005e2818, 0x5d4918005aa81800568818005a6818, 0x5da9180051a918005d8918005d6918, 0x5a491800564918005e291800520918, 0x5aa91800568918005a691800526918, 0x5a6c1800568a18005a6a18005a4a18, 0x568e1800564e180049ed1800568c18, 0x5a501800568f18005a4f1800564f18, 0x49a5200045a52000494520005ab218, 0x564520005e25200045e5200045c520, 0x568520005a652000526520005a4520, 0x49a7200045a72000456720005aa520, 0x5e2720004607200045e7200045c720, 0x5a672000526720005a472000564720, 0x45a92000496920005aa72000568720, 0x5e2920004609200045e9200045c920, 0x5a692000526920005a492000564920, 0x526a20005a4a20005aa92000568920, 0x5a6c2000526c2000568a20005a6a20, 0x5ab220005a5020005a4f2000526d20, 0x45c6280055a6280045a62800456628, 0x564628005e2628004606280045e628, 0x568628005a662800526628005a4628, 0x45c8280045a82800456828005aa628, 0x4a0828004608280049e8280045e828, 0x526828005a482800564828005e2828, 0x564a28005aa82800568828005a6828, 0x564b28005e2b2800568a28005a6a28, 0x5e2d280045ed2800564c28005e2c28, 0x564e28005e2e2800460e2800564d28, 0x5e302800564f28005e2f2800460f28, 0x458730005ab228005a702800565028, 0x4607300045e7300045c7300045a730, 0x526730005a473000564730005e2730, 0x5d6a30005aa73000568730005a6730, 0x5aaa3000568a30005a6a3000526a30, 0x568c30005e2c30005aab30005e2b30, 0x5e2f3000460f30005e2e30005e2d30, 0x5ab230005ab03000569030005e3030, 0x5e2b3800568a38005a6a3800564a38, 0x5e2d380045ed38005e2c3800564b38, 0x564e38005e2e3800460e38005a4d38, 0x5e3038005e2f3800460f3800568e38, 0x5e2b4000526a40005d6a40005ab238, 0x5e2d400045ed4000526c40005e2c40, 0x5e2f4000460f40005e2e4000460e40, 0x5e2b48005aaa48005ab240005e3040, 0x45ed48005aac48005e2c48005a4b48, 0x5e2e4800460e48005a4d48005e2d48, 0x5e3048005e2f4800460f48005a4e48, 0x5e2b50005ab248005ab048005a5048, 0x568b5000526b50005a4b5000564b50, 0x5e2d60005ab258005ab250005aab50, 0x568d60005a6d6000526d60005a4d60, 0x526e60005a4e60005e2e60005aad60, 0x5ab260005aae6000568e60005a6e60, 0x5a6f68005a4f6800564f68005e2f68, 0x5e3070005ab268005aaf6800568f68, 0x5ab07000569070005a7070005a5070, 0x5a507800565078005e3078005ab270, 0x5ab278005ab07800569078005a7078, 0x99062010910620108906201005ab280, 0xb9062010b1062010a9062010a106201, 0xa946201099462010914620108946201, 0x9c46201094462010b9462010b146201, 0x91882010b4462010ac462010a446201, 0xb1882010a9882010a18820109988201, 0xb5082010a4882010a4482010b988201, 0xa44a20109c4a2010944a2010bd48201, 0xbd8a20109c8a2010b44a2010ac4a201, 0x9c8c2010b44c2010ac4c2010944c201, 0xace22010a4a220109ca22010b50c201, 0xbda82010bd242010bce42010b522201, 0xacc83010bc883010a48830109c88301, 0xbd483010bd083010b5083010bcc8301, 0xa1ca301099ca301091ca3010bd88301, 0xa48a3010b9ca3010b1ca3010a9ca301, 0xac4e3010bd8a3010bd4a3010bc8a301, 0xacce3010a48e30109c8e3010b44e301, 0xbd8e3010bd4e3010b50e3010bcce301, 0xb5223010ace23010a4a230109ca2301, 0xbda83010bd663010bd243010bce4301, 0xaa0c4010a20c40109a0c4010920c401, 0xa48c40109c8c4010ba0c4010b20c401, 0xb50c4010bccc4010accc4010bc8c401, 0xa49040109c904010bd8c4010bd4c401, 0xbd504010bd104010b5104010acd0401, 0xbce44010b5224010a4a24010bd90401, 0x924e5010bda84010bd664010bd24401, 0xb24e5010aa4e5010a24e50109a4e501, 0xbcce5010acce5010ac4e5010ba4e501, 0xbd8e5010bd4e5010bd0e5010b50e501, 0xbc925010a49250109c925010ac52501, 0xbd525010b5125010bcd25010acd2501, 0xace25010a4a250109ca25010bd92501, 0xbd665010bd245010bce45010b522501, 0xa25060109a50601092506010bda8501, 0xac506010ba506010b2506010aa50601, 0xb5106010acd06010a49060109c90601, 0x9c926010b4526010bd906010bd50601, 0xb5126010bcd26010acd26010a492601, 0xace26010a4a260109ca26010bd92601, 0xbd666010bd246010bce46010b522601, 0xa25070109a50701092507010bda8601, 0xa4507010ba507010b2507010aa50701, 0xacd07010a49070109c907010ac50701, 0xa4527010bd507010bd107010b510701, 0xa49270109c927010b4527010ac52701, 0xbd927010bd527010b5127010acd2701, 0xb5227010ace27010a4a270109ca2701, 0xbda87010bd667010bd247010bce4701, 0xb5128010acd28010a49280109c92801, 0xa4a280109ca28010bd528010bd12801, 0xbd248010bce48010b5228010ace2801, 0xa4a290109ca29010bda88010bd66801, 0xbd249010bce49010b5229010ace2901, 0x6a88311062883110bda89010bd66901, 0x835431108b1431107b1431107a8a311, 0x728c41106a8c41108b1631108b54311, 0xb354511062cc4110828c41107a8c411, 0xb3165110b4145110b3d45110b394511, 0xb414611093d46110831461107b14611, 0x735441907b144190831661107b16611, 0x7a8e51906a8e5190ac144190abd4419, 0x735062107a906210729062107b14719, 0xbc1a6210bb9a6210835462107b90621, 0xb41a8210ab5682107b9482108354821, 0x7ad2729072d272906ad272908292729, 0x73527290831272907b12729082d2729, 0x83567290735672907b9272908352729, 0xbc1a7290bc167290bb9672907b96729, 0x629283107b9692907b949290bbdc729, 0x829283107a928310729283106a92831, 0x82d283107ad2831072d283106ad2831, 0x8352831073528310831283107b12831, 0x7b94831073548310831483107b92831, 0x831693107b169310941493109314931, 0x6a928390941893109bd693108356931, 0x82d283906ad28390829283907a92839, 0x7b149390b41483907b9483908354839, 0x83549410735494107b9693908356939, 0x73569410831694107b1694107b94941, 0x629020005a902000429020003a902, 0x5b1020004b102000431020003b102, 0x5b9020004b9020004390200063102, 0x43182000621820003a18200063902, 0x4b982000439820006b18200063182, 0x5aa020004aa02000639820005b982, 0x543820004c3820006aa0200062a02, 0x4a90a0003a90a000653820005cb82, 0x4b10a0006a90a0006290a0005a90a, 0x4b90a0006b10a0006310a0005b10a, 0x4a18a0004c10a0006390a0005b90a, 0x5b18a0004318a0005a18a0005218a, 0x5aa0a0004aa0a0006b18a0006318a, 0x6da0a0006c20a0006aa0a00062a0a, 0x5cb8a0005438a0004c38a0006e20a, 0x6dc8a0006d40a0006cc0a0006538a, 0x543120006c292000542920006e50a, 0x653920005cb92000543920004c392, 0x6c21a0006e5120006d4120006cc12, 0x6cb1a0006c31a0006e21a0006da1a, 0x5439a0004c39a0006e31a0006db1a, 0x6dc9a0006d41a0006539a0005cb9a, 0x6daa20005caa20006c2a20006e51a, 0x6dca20006d4220006cc220006e2a2, 0x6dcaa0006d42a0006cc2a0006e522, 0x6dcb20006d4320006cc320006e52a, 0x240000000c000000040006e532, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0x13c000001240000011400000094, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1dc000001d4000001c4000001ac, 0x5540000033400000204000001f4, 0x594000005740000056c00000564, 0x5d4000005bc000005a40000059c, 0x7940000078400000774000005e4, 0x894000007bc000007ac000007a4, 0x9b4000009a4000009940000089c, 0x9fc000009f4000009e4000009cc, 0xa5400000a4400000a2c00000a1c, 0xabc00000ab400000a6c00000a5c, 0xbb400000aec00000adc00000ac4, 0xc0400000bec00000bd400000bc4, 0xcdc00000cd400000c2c00000c1c, 0xd0c00000cfc00000cec00000ce4, 0xd6400000d4400000d2c00000d14, 0xef400000dd400000d8400000d7c, 0xf4c00000f3400000f1c00000f0c, 0xfa400000f9c00000f8400000f64, 0x102c0000101400000ffc00000ff4, 0x10640000105c0000105400001044, 0x1104000010840000107c00001074, 0x11540000113c000011240000110c, 0x1214000011940000118c00001174, 0x146c000014540000143c00001324, 0x1544000014ac0000149c00001484, 0x15940000157c000015640000154c, 0x165c000015bc000015b4000015a4, 0x16bc000016a40000168c00001674, 0x187c00001764000016e4000016dc, 0x18d4000018c4000018ac00001894, 0x199400001984000018ec000018e4, 0x19d4000019bc000019b4000019ac, 0x243c0000242c00002424000019e4, 0x246c0000245c000024540000244c, 0x265c0000264c00002534]
private def c_0_0 : List Nat := [0x166c97af00166613ae00312c9336eb3ad65d66055660032ed235b160651c9ebeb400c8f12cdbaaeafac00309c28bbc31b2c38c9eac00ea3a9ea80056b08ea40056b07ea0005688bc8c00c1b235695a, 0x15aeefbc002358c4a4eec005683c0e3b9ee8008d230293b90015ace7390015a293b80015a263b7001a306a1e88111ed80059b28ed40056b27ed00059961ecc00785df38fb20015ac9bb1001665e7b0, 0x3b6edf36ec725c8d9ad0f376ac1a6721bea338d1018ea7b8ce582c273aeeb3bcf3bccf73ecff40d07bfd0000efc7666ce366742efc00ef9dd1d4e36ab42efc0056bbdef8008ca36293bd0015acff3f, 0xf184f2000ee43a8ce2f293c70021a87bc1f180086e1ff07c5003c2f0cb4f1000709c5c9336d6c8bf04a4737c3001c770f24cdb5b22fc1291cdf0800f00b4715c2263c1001c371c98f000078de538fbf, 0x5d18314584067cb297b97207723195f2800815cb231c80e5cc818cff2c00f1bc52d3c271dc3f220572c8c64818611820a42d145be6be288b15ff246b3b1ed1a5a76ac65f280057d7016bc9000a5ee7c7, 0x15d2d3ca70dc7f097460c17f360572fce0ec39f3d74002318cca4f3c007320633fce0005105ca5ee4775abcb1d43b6ae06f302c89e2b197cd000170aa06f30008ce2f293cb003c52d3c271dc3f295d, 0x1dfc15a9a319573003c55d1c570973f0d85f34195b95df43d1f04ec873d000051f3e068d82c0a87789e2b79d6a194756afd1002178612f0efcbf40004bc3bf2fcf0020572fcdf3400067ce0ec39f3fcd, 0x750583ada77b46976000f10b470d7371fc872c8c85dd8777c1f0d9c66465760000e4a61d15ff0c00f1173615745cc0060d84145740015df1574715c25cfc361419147cdf3e060b02a89e2bf40a48ca12, 0x77ccef400087220f07ca00173f1184609d8715c2f0e050e03cee5d8000290b5bcf0c00f1184608515ccb4f29c371d5f5c3c8815cb0a42d231be6be288b0cf1ad7a22de278cc02f9fc801d829211f0597, 0xc974422ca4769dd245703b5e70accd6f9da001c57092fef4731dd8af4800709c5763c55cc18f2819815cbf408bf47c1844a48d43a811ca33bd1001cb81617748a433a318103af4400f117a33ce3245be, 0x748005cdc2761c5f1fc5063ca067c40e12fef43af49955ab07c21daf05a37dfd022f0974b0a33b0c83b0e197070020f68c65cd74fcd350160a47e5f73b5f7001d85cdc570bbd0ebc5063ca067c4c9b43, 0xf157376018f1bca065d2269c371d70f20ed815cbf408c22de3339af810c00e9f623000763c55cc18f2819f1bc4715c2f1fd14bfd2c1fbd6555b5b03a0f0ebf256a7a891769655ebc119c8b7ddd26f0ce, 0x2952ff49cc819da7dd6438dd85b8180ae03768000683860df7001af6f1d832dda001d822ddf778be335e776000789e3334be79dd80008cf1111f19c306019615d20021d867c170c0071dc52d173003c4, 0xf288cf11f7ee7c75756e615831d4773b851f3dab69f0759206163ce0b02a7c627195f10032e5fb07001da74bca233c42952ff49f7ef6065a83a5758560c750b02a6ae278ac657dc0074bca233c4f2fbb, 0x5b98560cee144397a70781bce4782c5917989c6a22dbc77099291c384b1c3b3c1c6a0065f1816316c4f15c515d001f1769d2f288cf13c75756e615833b8510ede981bce479648086a265bc7dc00769d2, 0xf281a5a964f408befcce6fbc624474659f7001bc8ba2a32865667c60018460bc3f1400233c46118206816f1bc2000b4f0899f181a6101887619f070800173f11726155d5d172001f77c5d2f288cf115d, 0x7a4a81ad5f6f0006cc3bf24662a1bc6ec2b6cc006b5b4478666286a6f8a86cd8916db3000ee3a9b4f1800f108cc23c5715c20ebbd0edd2f281a7dd6447bd06f08b33bbf7dc0023308709c5f11d27dc3b, 0xf19e97683aef43b069b36286a6f1af044110008cf29c3f19e9f118a1a9be8ba2a2a18916c766b9965ac11245a45e7c122f067701100219cd99d26743c19c5d10a4c18006f11e6f0000edbc6b42b3a9bb, 0x7c1e83343c5955e1a4856255d000170658223000047bf2408b0008c5cd72c23c2045c27c4110008cc21c570bbb045e9f09d2f2818f19c30440023308709c5f13c57dc11044007c48c74bca57708061c3, 0x163446ad90291dd1dbcbeed2f2300023111301fd804bb22d815c0cf2709a789c638cbc5956c6b4ca815bdee9845782b215f06246933c00445702709a574ce7c11e33dbb594691ad8c33c00606056f4cc, 0x8688c445b06702dea338d1204823a9ee3390f15dc273aef182cf075cf5ac6ab3e1db3f7774138f4223000568cf574000e83ceeccf0015a30336c9b438721ac951186c8c33d00305fb7fd652ec5e22d9c, 0x89e29479bc0022e8a8c9624008b629325810008c6417206a1a871115cc00cdbb1c9743cdd956708bea338d13a9ce709ce8bbcedb232572003b6edf408708c23000edbb7cdbb1c972366bbf22f43cddab, 0xb1da00011243b270c8b1a5890b4680ae05699820f1d20e07675ddb38dd200011243b222c2d8143c6042b608510e1d738ddb2abc95c1f4171d20001122c90ec9817082d70c00625816f11e3262c70800, 0x7c5d92a5f70020472995590168512f76623331f10001122c9070dd1ec99424468645891a5c30009e06d5f5c05c3be007f0e977400ed88c5817305590045ab6548b241c3ecbabea9d26b16b1a05162582, 0x7681aed973775c3669f7821e0c19ca65075c21e77dc001705b805fd3a70800011239c46b8b4170be6e9fd3a706001817082d820006ac8c641da06bb65cddd70d60054111a606834760b4680ad94608cc, 0xcdd827dc008721a445da001730b59a6f11e1962c70c008ba2a1959a002298b4655cc006afb62319058173055da069dd70d9a7dd91658b47108f783ab823aa5ac51cdd82230000ac2c83737001ab23190, 0xcf0005cc2d835bc478658b33b0001a769f7eab38881a265bb7ce724780cd834680ad825705123d5fce800eab09c2858c31b2c3865ce4007681b4455f5961e27bb77188f781e4eaf380001ac496b1441b, 0x80e0ac6876c731d7ab1e19f1fcf400ceb1fc7c00c4967ce80056b16c580056b15c54006541a2333acf41bce3aac496bce000231a2cef1269d6b1473c60b3d8583b0f623cf4000f07588f3d0002e0b60d, 0x7fce9d0400173085fd943a4be80740001e76b8767321623ca771f3f00312069da06d1187bb7775c6cf42d8120b0a5820e9e780f3ecf400064ed27170cf8004471258713c5315c5a296c0ef5c17f27318, 0x775c606de46242d6c0ef5c1ea27076727b6001a7ce195cfc69c481a81a0d1d82d1a02b65182331f17643c7c400c4961069da821e4cf620edf3fc23406533cc18be6c342cfc00d05007f6013a742001fb, 0xedf39c917a7188f705b1194ef8a9b00b738003386541a76b12585a7cfc697c41b4461eedddd71bb6d03c13bdb97f0e97c4001a712585707a89c23c7684c74299a67146823989797c10001a7691187bb7, 0x883b7ce7247833f834cd5eb4014582ce0000ac2c8ba2a19740001e00accc745ca6503c1a1d55707223e3571ca7cfc00069da06d1187bb7ce7247817a33738279b13bcbf801fc163380001b069da4461e, 0x12f0e03c60a360ac72891a70b0695af3b0015ad2e250008c8b11e83a050f2251ca328c12f838007c48c069da83bb7ce5bf703b22420e0008c6541a7c7385cf3b0b51182d1e8ba2a195f10001a76b38, 0x70c2b0b5f1d234f60b501cb3f815e90681676a1eedf42ce4c0eca0e0008c70e0e19748cd749d3e28cd35047b4a1ca25cfe058d41a76a04d383ad3582d2c515e977335770015ad334b0008c0f33b8d33f, 0x5dc2d0ae0e1957b8160f0f0150e2348c0725dc0060986cd81505400231778386570c2b0b5f106a250f1ca331631a4686881b44565850e30e17b5ec0076a267a472d6d8205a1eedf42ce4c0eca250008c, 0x7fe014017b001fe801005dc000555e0dc005981505400055836145105400231c35dd9a0ae0e1957b8958261815d6e070dc150003c0e2348c072894002317766a0e195c30ac2d7c6058941a5ec00231c3, 0x1ac6a885d2c00cff48d2451ec3b23034a001665f749001fb7f500d200059b3fcfc005fd7a7e8bfcdb3f001de780e3cd8007f1fa401fa0017761a0e780be2fde1898007fe014020e003b25ed86000c0, 0xf0a04f1800719ae5b4180ae040e95def15e1dfc50005df0477f0bbc57075f10000e877ef3c2001e8ee46a817c1003b6ef92fee40056bb9ed80059985d6c00067aed3451d380059982d340086e1fedf4c, 0x1c6f17c9f43d1f4fb7f140086e19447d30021f87511f4400d3bced6fd000166f2bce0001806984f2800f21daedfc90022087911f200071b4cd3b5bf13c56c16f0b7c6d355cee85bef3c11d7c500018, 0xd3451f700081bcc0b3daf6c006b7d7f620a265bd1ac2e5bfd91a85d7bbda001a26a1ac3b9ff7ec58f640086e1f3a7d8003d3f44e9f5c0059974f580059983f540071bc906bae5bfc2175e81a82b6f7d4, 0xedf7a15f7800444ed84fde001e578589f74002ff36625e4788e3f6c00f3fdcef3cf0015af3fcf003d4719fb87619eddfb003c571bd5d6fd60596f3a85d7ee0ef6fdc0e7cb7ec0056bcbf2c000efae, 0xf9c005997ef9800599f1f9400591f160d85145f10009d0449d0020665874f845c6a59af9000f7bdff8996f845c669abf8c00f7bdf65885f845c669a9f8800f805cf8400695a7217e0000bf765d638fdf, 0xf2dc6f8c007c1dd2ff367658938de2774007c3e38d631ef1af8abddf90edf45c98548e3bd11719e98649e2409df960b1999f67b0877591ec3e61cbe7c7fe8c7b15c7716c6b187740059b14fa00059b13, 0x86606658765703b0eb5b774007a1af29cedf47d3d0b41edceb718a9241e9f95cb2760b1999f67875864007c3dbf75af7a1dd2a7e37248e71bcbf93d1ede1b86511774006bde8774a97c3db3b60df909b, 0x6f3e5f68121afebfb012001a86b065fb0000b86aeb9ee064ecfabeb00220870e9fa8006f4a57a5cb277e9f201204800275dafa4002f4bf7b7e40008d23dbbf8c00cd9e42ee19001af7c1e8f6fdd774a7, 0x6458b2d1c65bfee8b22888828fbd2f0e224609620b08d59560003effc1cc2348f779e2327ef000a62a221fc0002689c82bef0011e0a6245883d23565fb8001e06b893ed0007319a22f6800799ed6b62b, 0x831840032e4bd640f33b8c9640032e61164c1d5e5a811d00902a57f76cc1590004bc380f1678ca361cba80032e4bd985796a044a98ca361c99800307d232e1cc5d69ba8ea7095e4c07859838d9800160, 0x7162d613ef325cc23ccb7896400100169b07f1a80b45b7a3ee0007369d2fcb83860c3cef97d60811295c4ea500169fc6a16b16de80b73b61216cec00cb9ea5fc2e6133b85ba90009b06a0ccec0006c19, 0x3a7175800072d951dc6af69e8177b9fb5608da328907247b12c4d616962c8a222c50c916d64c55d3803163a7175f4004bf2e660386097d60c3cea3be8ca361cc72591a75873b71bee7a97fea5bc0b9c7, 0x6600033603f715f2988f6ed98001ed6b62b6f3e51ac2efb3eb5806af5e0a7bbea264ee5bd7d001cb65477ee46a7a3da177ed5817d4be348c2221c91ec4b13585676962a8bb143242916f1574d7e80316, 0x6f6298b4a857c761d1a969465f48000452ff4bbd5783c84800569cc6edc7ef72ef0212870a43b9dc6547763b3b215dc001a66a973cec00881d33bb2e000c1efdb8301bb000cd80d981d8741afe06a573, 0xeec3aef5b48155b5782d8101886e1f26098000116cd8a56c6af0daf5bc5d56c000ec3a047d25796ffb4a8fb98a165b36d1bd3b82b811b400011175af0ac6a6f7ee0015f5c05efb4000ec3a06a040ac2d, 0xfb58e179b10b06b8a62d1958e0012f29bbbfb43b628000449856fc733fbd4bca6eec3bf495f8146b0b5be33c005795bef43a0f3bb56c0057bc74bca6eec3a0efd257e051d82d682040615b003c704612, 0xadaf6d1cc5949a1a59f6781826000235d86d0000449856fc733d6f62bbd0ebbb1dc73699aa6818e1ad65235d8649af2682b68a03061a2001ea8185e269656488d6cc00d02035cc18066066886b68000, 0x15aef61671c9b56c008860388c38609830603c858cf0015a71e06731b06ede47716e6e098400bf601ed0a8cb57fed19d5e655920589800011f1c9856ccf5bd8aef43aeec731dda66a98e681b368973, 0x58006f5b0cd8a4304e377cc0239b82900056b24c9726c9f286f5b05e4cf56ca75e1c7f01e686100291f3ca4a40015ac9179c972629dc7f0218291d50e03c60d780015ac93bd8595b71e0c2381a5e15b, 0x1741600098f5819fa8a43b0cf00166f289b5b8a4003cef21da3a498000cdf5fd882a03660996c016174a77e0160015a819cc6c22d8a49832724c9561293265cccbf01766902a19d70fb5923055e65416, 0x56d73886234bc777e178003dc1d5f85cc0016c5d7bd5b001ae33ccf0017079deff705d6e1f829ccf0033bfb085058005c2193362b6f3e56b5ed798125f416cefec2141200170058cf8152f294776c1f8, 0x1708ae19f941633d785f580165e96c0731de21eda348c3dc045911c9f8ecd8a2f98e72bd8274cf0001985a0626c2c6b9813b1e47e0bf6380059968628006a5a519580000855f57d003e06a4655f400, 0x2601af5fea600005796f1a8bc175ee5cc00f95601ad96597d706c19eb8cf000e332fe5864cd6f22bf8fe45c01233c6b0bbec5806a5e16f1645d3a9806e1737a20b8287726fbc718120009dfa7c83a578, 0x4781233d806797367c8b2eccf00011ec89067c00f611e0bb5b595980b46b2ee280548bf9fe0673e81a4e9c55cd75316c631ac73b8c75c6c789cc7d70168ed7b59e001665e9980001233d1e5e1730bb5b, 0x14585620280a00060d870a18700170f71b87e0a7678004005c7b5800001233d8067be533c00601a057815679a76a1a21a73d06bea67800599696880067c8b2eda00006b5cdac16180001a8698855cc00, 0x3b5ef6d0001dc7588db4000761e2236cc0065965f5f4e6880062173161ac6a8856200033c12f95a06c15e2f015ecda7699a82ec6919de56f22b6f5ad79980303ef1d19e7e22361d88000280f18700187, 0x1a9dd0491e649ee165880001233d8868980048006d3e5681b057815f9fb369fe82ec69c55bc6f716c5f183a71a7531cc77d72731ed3b1f5c06760180000856d1a9694586d0001a55b6cdccf5db47e05e, 0xd356d5705116f5bf07ba1d7bc5700071988d3192d6fc4f19b01a9b40034cf3fbe1dfc264bd56480056bcd64800f15c6f53d5d6fd61456f7ec5d83b48f3e060a82c6f5ae623eb3a9880005dd220e6f5ae, 0x633cf147bef57c263000d6fc2ee7beef0a81d95f630007195c5798c055b4570006d34df55b8575bbefbcf1d1886d00056bc76ec00599676e0001475b623baef0751dbbe6d0005996b62000719886d3ae, 0xf575b1458a001bb577b9efbbcf4b4c814180b60462800d35631475beebbc6288f2a1cc273d1f4fb758c00d3451d6d8a0555ffb4856c1a90b46b6698a0018cd3451d6fbaef075ef8a81d95f630006d015, 0x5d9760015acaddc0001af21d8003d5d6c5175400ecc371790089b4a1634b69163573d7271916300057163eb95e5bc5d633b9efbbcf3ca8fb56300077f0bbc5b8a7630005718c58d6300163629630018a, 0x6d9b60008e26dc9c9400178c0f96260005a1d1f4884007a1af84a212389b72612002128852fef1c62749072e21003cb7d1c6400a97da21000a75b43b0eb5b84800f819a6a5ab2160a00176cb5fb00166, 0x3bdb60012f0f5f4eb8eb06613c9c00301b67d8110f56f6d800899f64bc787d3e53adb6809c8044ca6c1c8003dd8ba2a8360665a0a84876886267d92f1e3e56d8115bdb005428ce83c0a622c9800c9490, 0x7d9c85bc280f028000112a5c800326f75b6811c8d6d6566189849f61e03cf955e22db600221179003be26f95f47b88b4bd5e814150a73a84800c9df6400ef7d2150e419d35c800212721656db277d9cb, 0x5b4005ddfac9828f5d6d893dc5960a1d828001875b43a0675b5b40029c9c6f98700326f762e8a9b689028400ef61fbc815cb301af7b890329c6239e2779890a0008ba2a721875785e1dda86b19a61c00, 0x6c16f755d80b61f6db3f7eb4e0ba20774ec630006316f755d887db00b7b30dfafec7b4ed729ca9dccb1fb5b5776e4ed58fb88621761db6000784bc3d6b35b1c83c8d1870005833f4b580e3688281720a, 0x7e74ef5dde000e36fbb0f575b145be0033638fb006bc8f24e96e88f235c46f800633b30ddb6cfdfdcd5be1774b196071c9f3593dc590008c62f591640016f7f1d57621fd38ec881be00166cd1b60018c, 0x4998785de689ea7c3b8f71c67cf252922963da11a18f001e17cd9f6c1c06417b3017d214126a9ea7c1b31a1f300198f97b02145106da9d37d57301a6cf377cc00661de7780077bdc8ce354bdde001cc, 0xca9a17719877b2c6f81b1c9fb8a5967cda10005106f4df5737069be002016ebafec7366f88f77db72f9a1001665e57900179ec97b5bc1124179003c8275b03ba01161972efafec7b4ed72a7732c7edbe, 0x2917d217d7665aa730126cdf01a1900015ad1a1700166d0e15003aa805dfedf39eadba84a120019b7cc856a98b174b46e612003e56408b7cc00fa5da6c0ee77c00c2b0c7780063fafec7b4edce95e7b5, 0x8608f79219003bf5ee18003e977e01160bb0de12215ac58d5c6448f791e238e12001996a81238d5c6c61923e12001a163e12160e95e0bb68a15769dfd1617d1d9058daa2141557990001a25e1c670190, 0x5e70e77987000112a7b9687ab67fb0781905c1b16e8510497684800044a9ee48b791d3640e96e9a1000112a8b47108f239db64000ea98f685de64212edce9ce7abc3b0f6eb10864b462f1163c006c1c6, 0x3afec7b4ed564ca58cecc376197961dd5761cb5e40063e05eaa126c03761c583a5f965d8f003aa84837160e92efd8ebfb4ed72a7732c7ec127a9b11e1ac6915c271f9003aa8045dd2c727e5eb61c65, 0x1c8657adeb0016f757afec7b4ed729ca9dccb1fb58d5c581b938d9861c51d358700179619c761c00d389bfa98600018273ea5e400593afec7b4ed729ca9dccb1fb633b363c375e45833f4b1746a7c0cf, 0x660587e400eab09eb7396cb43d5065d118cd3f516600056b53630002fced661cc0f587001d57621f1474ed362006164003afec7b4ed7b30dd8c5932963ccf5bdd57602d87d87d2deb66a28478cf00058, 0x783b97619087d875dc5804991178851e1ef6a6241a209003aa848118870a2a7b9661b265fab327e982598001a02ed7874f0a002057a49dfa619f22210034217619001b058c5d839f92ed9784800eab09, 0xb59a6a8005998761c00c8d6beab09eacbbd0f546cb44630c9d474f61c00ebfb3ec7b4ed4cf0459ff97b0781d57621f72ca9ee59059170cfd87ca577ca8587734bcb160825fb33c00660118859f2a7b0, 0x3b4ce0adfa5ddef6b979fb6120005e3056582400755d887d6433fe574dcb821876a83cd34180ae047ec006a885823ac771890b42b1a2055a1a9895aa000851a46b695a98162577000215aa69a258146b, 0xcf8a22c32597197e7623e8217e1c571f7eb1682717c631a84800c731dc7a09001647ee09755d833c3c84b4d0e1aa6c02d0a6226a8007548b895aa6a8005955f24625001fb755d887d640622072a04, 0xefc8b609836c02b0f0c07a1d200166ea1ad003e17542d0eb4d0a6288271fc805ac85ad7b7221a4e30a03a001d5062040f03a79df61a4c10a03a00166749aa001fb591d5761aa8142d848293286658962, 0x4c1bf003a5e98cb0039e0fc3f0016619c67003be719c719dea81a242702d831b03bc67001c571dbc19c2d479bffbc67001bc5862d327ef19d6b611cc23ccb788670001a0620c84800163125856a2ec38, 0x3f2bb000cb4ae9d000cb47130003804c29d32ccb00380a76bbe97a74c1300039ec3321ae536c84006feb8c84000fdc5ae5361070cc80006febac30006feb9ae4006feb771400e5ccb6ffa76fc00e5fa5, 0xb69374d2ddca000adf9ee8133bc000e7b9fadc006feb1adea7ac136acaa94eeb0001bfaa2b1c9d3cbc2f252eb1002e4b8944c9c0032d45c98004e378c940032ea154b22001bfa86a10038fa86a1000cb, 0x31223dd159fb37002a13f4fd002a14751d002a14b12c002aaa854ccd0000400ecb32d002aa4fb2c001bfd96aaaa8004c29daef29ca920cac00450f59ef2a00322b0ecec9726ac6b0e7af0ca329002dc, 0x802b3402000460f949680cee7f02c0b000face51a9fe7f001143d5209e73b00370cdd18494f9c968003cface51a9ff37002aa4691a002aa4a339002aa3e8fa0012c474fda02800032dcd12c474fd, 0x4f54eab6a300133a8eb74cc00a8ec0e7ba04cd33002f1bbd4bbbc006fea9d0c006feb2cf400ca408aff25ac6b0ca2f0cec0002c08a02800027a48280001143d40a0412c474fd9f27a000face51a9e80a, 0xb8d48002bc4cd44b86e5b1f70de780e3d384fac052143ba6fc4f54ebd6cdbb9374c952b429e52558c053200144baafd4f6f4ba548be6d154932bb6a253d59c1548002a3aaeb54f548bd2c000143ba6fc, 0x15a248920005518e7918c006feafa98006fea61c0000c8708f432001666fe3d8f400cdc05ac6b0e7af0ca1143d520028104b11d3f67c524006ff7001405002b1520f43d000dc2b0bc33dd0eef4ed32, 0x9e44842414bcaf1124140032152136a98ac6c253a3c882dc92bc65f121354d2f2b25392c6c250048002b7bc3a150133af15550000e8940e8ec88e140003a44ea38002a0af9352c4002c4488fe3815448, 0x4d00401000ae449bc327b5ad8b10444dc92b187c2c4006fd668ec92001bfaa049001bfe6448001bfe601e00321757206c3e15ddfacaf37a02b1ac33b520f4524d2450f54807a409360c870a98638f41e, 0x2c4d22c40034b34ce4fa46aae1b06014a763480001c101b0601492c474fd9e0d2001183e5259feb61b06014a752c400078482c404bc1c52dd36e6931d0ec51f32724844110006fea72dc00c86d6b6137, 0xea0583db00f100898c1ee5f57517c718386b5d24bf4d5b22984a3219f208788e78814014d2c8930a76bbc9aae408443dc0dce4fa46a8105000488f74567d3dc001b06014a774080001737110b134800, 0x3a85d7b56e7b8bf1a9f86f4a7500005cc5d4e40022d0974fc8454002748b74d09001665a8d20015acc84400166ccc3a000cf755d85921f7ed62055a7671a3f9d88fa3e16ab157e977c58bbc61cdeff1a, 0x881404256f177485b94926fb871940003126158358713c5315c5b17c631ad731cd3f5dd49496335fd57605897cd5f62d6363d6764d6839f31490015ad857c0015ad59620015ad79490021f742032756f, 0x6fc0300c008821d26d69003dc2a3ed588007b9ed0ad490016660d745003b0e6037d0cd2fdb1500006141714574f31cc8182c89e2b195615a96932540ede195bf0722ce9792002fdba2d08f71140001cc, 0x436d44c537ae2dd4d0090010c02409002a132dbf54809b0e6fb5145c94ddac6734a6d54d537aeadb4d009002aaa8665368c79ba904516a002a132d52482c3b3b25516b1ac39ebc2dcb6934486dd48400, 0x250a438dd991282848a9b8b831259024005688a22800568a128400aa8cb98e96224b831096964dd0015a258960015a22489000cba86aa6fd52b3ac3c9545ac5cd4afc89bcdd36a7349d285a809beed3, 0x284a1002aaa85273740032d073080032c962580032ea1438b5002a132cfc2ece97352b471524872a026c3b3b25516b0bc2dcb69050240032cfc2ece97352b4732a024b530a7b02400a84cbaa9cd4ad1c, 0xcba86aa5494cad8e2000bb3a5cd024084827a31c003a5898ba2ac8930a7409a34052d49630b2631cfca3a93a452d30f029c0e230c00aaaa1464fc00299374a1a3a5e31c86984c7002a131cc7002aa, 0x716b92dd3611743414003f734b48e20e52fd37d5ef2318d5c1644724b1201b7e7ecf3afa315c5b173a5058a9ee477371990781623433c87dc3e275753880059a3e430001506e18a7e41c001a82b88d05, 0xc12ec566ee4eee4b087d3dac50d400cd058eccbbf9fe8c5716c5ce973718c6b1ccdc0a07461430541b90d3ee4ea20350db050740032ea13ecfb00287934330d30143400416f0b62d6b1137116c611400, 0x28000a844f13c00568a313c00568a01380032ea146c34000330d3010cc001384fc1436002ae736760c036a0a4a09c27000362e8fba10e8a0ce52da700d80032d173a000a84e82e800a84ba0d8004cf02, 0x8a9e8163b32efe7fa315c5b173a5cdc631ac73371140e074f046b393e8056c4541b8620d4274481c18036928fb92433a68e80d023a729bc02fe1384f28260c15260c471bce3c1bc27000ffbb52d51aeb, 0x2481c0c03e9e10c3c0619f007000521b0609e027003ed1774883858eccbbf9fe8c5716c5ce97342b8ab18c6b1ccdc457a3343eb3946aae0381d3c05309d0c0f8921b0609d81d00334ab85d83b48fb42b, 0x716b94d803071e8c302f4b11d074270740046125a602700334b492fef19157e318ba2a030c73880707400fb45dd220e163b32efe7fa315c5b173a5cd0ae2ac631ac73371141d01c100312c474fd41c27, 0x90ec52bf2701c00461253e68c308310d0273743613e97a365d1485321a7209c0032cc514c00aa8c41480032ea14a836000fc0d297a48a10d6580d000aa8e60d400568930c4008a92f8d62e8c7370feb0, 0xeba2e8a83f716b940536c30030bc1c30f3701d0501c008b83f716b94d803071e8c302f4055f0e56c4be318d7bc644726be2acdcb7ac01d09c0831c100383e078073eb39468481b676e690c3c09f4c454, 0x3271f41c00065f9fe8c5716c5f224c29daec09017260380d3dc45248541b8629f40e002bba7530ce4fa46a8103800f63d78349d0696f3b9af4bfbc71a318d5c923d911c99d3a56957c395b1e8f655e, 0xc4d61807142ef1574f16867170d0000be1f277c80bc00d3a204241809fae0bc0014427f54270016609c2700208145820ac2c62427003b317be16c1fc8030a07400c85731149207049b1534b66d74dc1c, 0x13c0096a8913c4f0003f1167114800aa845114005689511400aa8890fc0032ce70f80072d951dc5dd20344be368c9f81c900c4b13585ffc50bbc55d3c5a19c5c34001951774872c778d2307d47240312, 0x8c40bcdeb152136a9b3b3d5204500aac2f01ec3913c339063992c961f852028009505294053be08120eff148001fc80bec53000f5f71e70cf2aa28230cc002ed970f8fb9505714af813c559407f202fb, 0x78c1281bdc79df40ad2f0e62a7a0078c5b831c09cdc0bac6b0520f41ed0334432028ac02400c87dc7d12f8c4bb7340bced20cdeb0bc00a13c52904330280032cb91480032c8a13c00c84bb737dc7d12f, 0xac33b5203240d143d5204d8d118ea62508894c07003b3075880bc096c13902400ecc090bc0900321ecfe7fa315c59b058d5c1790083b48701a22ef173059773434793c8261d83bc8f2fe1deb97571c8e]
private def c_0_1 : List Nat := [0xdc2b102400c84cf325971941434be7fa315c5b17c631a8271f21588737b85cfaec29a25bd5c5d5003053974de4f20ef2fc8f291c78748e501e35241219a06589e77d02b01c395b00ecdc1c024c7a02b1, 0xd20d24e40a0015acc00b00166cbc0a0001433cc965c65f9cd2fa315c59155bd39d2317c631a01f1c01c00c841433cc94556f65c6534939d220e5cdcd01c7b0240a01c002c7224c29daef26ab90202800, 0xbd97c8cbb6c807000cf7e458077230bc00051155be18839d3cb8ef07400050cf0e8440280781cd25cc0bc571603a09c731fee1b2c296f701004e46a199ee07000c5f18c680e003e7fa00b0000af980b, 0xa9891a86860455002278a068150005dccf01c140700a0cfe10e5962fe203497387d932745b5be0e14c003b7d10e400d1e170bfaad434577a15c383300166d3c2f0015acc41c0001433c3a110070281c, 0xbf2f5d6150008a227c8f126a16b1516869c2c0ac6a60c3b2edecd205d0ec0015de9800591cdba809e605d9616a062fdd60ec3b000bd16996168001456f7a4732aa028181716400174597fc5700054, 0x2ed6f571977345e40139621a2305d3793c823ca4875400e62a335bc01c000ac6a8a4390001433c070700a0ccd25cfae5dc1df85880e62065853060ecf560e7fd6f274556943b1982a816061cfdc1501d, 0x244541d5db154002d0a8710540009b2721614c008aa28479bc0742c0e4005cfb3f9fe8c571605188c5f18f8085c6b1f826291a0698a81d001665fc14000cf053ae01c1c028333497302f15c5b170770a, 0xee4597f4606c591f80698a62d604167cc160017d0595b05800814112a7b92d0aa641c47a8538319373dc91a45518000814112a7b9c5da12ed816e8b42a990711ea14d9373dc91a4551640004490645ac, 0x5c059003b30589dfa7c8f24597a7424e7e57ccd2604606f97005800044902749e245d118000274112a5ca243e51649e2aa1616400277c8fa573867c96e9915e3e07f30816400047b3f9fe8c5716814a9, 0xc8c60165737a9b1624542a8b41a205765c4f809e23d961500016573ecc8b6046109fae0b1ea6c4aa18205180000449022fb35c187247e01a7dd1a061003b3f95a73488b6045909f5b61daa16400181be, 0x17712584625bd7e3a60016cbe694855ac2c62624794aa2fdb118800c48625ac3d0b22418800c48851e167891dc1880027578f21ca7f6192f9fc18400ecd811506161fe01a454000270b3ae18400ecd81, 0xc4f14c5716c7c63c5e10c671ec6f1d18c0069712ede196c1ef18f0616ce95ae01064bf65863003b76971259db0c1f061456b18c0072d951dde88105d0621f86dcf18a0cf69a516e007f0e9188001dde8, 0xd019c1c5105800044a9ee5e4641ba5cc610d0196870714461003126098306419001cb65477c49611886a0ad81831e474c1818c851cd6b6ec196761665a190f5b07bd7e2a8bf3a5ba0640072a29c4961, 0x34bae0700a0e46a8a416074685bd5c0b1a54e5ea6c45758828070000a16e0d1c9d389bfa8280008f239e5784bb0d0005e6037242c0ac8f775f00a028003b3f9fe8c5716058595cc601501d88461fa717, 0x7888f619c702800805fdf5dd07508f6c59e336030e40001ccf059151a9c20d00034807070cf02f15c583a1100a03a09c7c85623ae7a9b1f3fdc0770a455b23241d000d221588eb96f5713915c2807400, 0x7400cb9d3f47c8f401d0000733c0aeab09070375bd63175f9805972ec0a000cfeab090cf0a45723325b207000eb80733c3a3480bc5716070440280e8271f215880742c0d16f58d5c4e4572ec1268839, 0xb4ec815fe0f0bc75c3400007029645c1d57621f7ec1d7189c7508f38de207400029fbefdcd755d8ee18ac734deea05338298a01d0000a074d25cc0a0000a01ccfea81cc24375bf4b7e458c8e018601d, 0x1a9f927197691891ac1c0000702964051d5760cf0d0150cf4b1945883df20b51e8b034000070296405170755d887dfb33d736a00b699a76ab15c580e077232ee0871a016c9b91a49c3257b7aa2a88074, 0xc24337ac1c00007edc0e003afec3b1ec80a3000a00007d080a000cf01c0a755d8591fb050340700b62315f83166d1aa0381d2ee086c8681a4c98a8070003401c0a590145c1d57621f33c150719858d5c, 0xe400ea9f9c274b1760e2ec342145e6a599049ea6c4760a0390a0001774883b5bfb57980dc90ac396bc390008e23fdd595801ac39001916881d23c34001e4788e3074005bc0a5780e58e155cf4bd13aa, 0xcf01b150000b86b62054003b3757e569c3a09e0861d891a44400007ecc0bc5716c5fb70708b0e80059b173a5b9861f15ce1907000eb95e5bc0a071c60a00a0002802d734e715d2316c5c390a00001e19, 0x790192fc1b6585700007153b302f15c5b173a5d511173865b0801e90583cf86046201a09c5122c19110007542d110545cc5400007ecdd50b4441518902f15c5b173a7b7865b9801dd22c5b5820a27588, 0x6706300329022bfc9463ac33be780800329b486018b3902108494d89a063002aa36c62002aa42c6000177f8459003125842b624690b16b1600001c54ecc0bc5716c5ce95ce196c20005be1620271448b, 0x1f4001ee6b1807d0426c1f87b002a13807e002aaa850a1f400188710426c1d47b002a144075002aaa84da1c40032d241bc0042125362621b8007f41430027efc6d000166c3b3f9fe8c5716c5dfd77d39, 0xda952e8921d65c1bc00a8492248005689724800992732d48a2400037739994101f88a000bbc8c3f1888696c89002aa2e0860029d1f66420c0032cd7204009886f1ec7d1fe642000032cde1fc0032d0f, 0x25790422092ff090002588999089000cb224890015a288890007f13c5295e4131824bfc81000bbc8c6e1bcc2394892066d98f391fc8a040751bc00114351825b204001b8bbc8c80204b620c892406f, 0xf955e1b5a718cc0eff23604272edc071b5b5c1873243c160698a9cad35ea0e2308d1d72f1fe798ec87c08480d34106fdc2b1ac0413cd13520ad47d3620483224240f8fb99036a1a78320269964224826, 0xf9fe8c5716f95a75786d7542606bc8f24e90717b605947dc681a589070000595e757b36c3e51b46381426807422efd80f1f80d92f0980057be5ee5f87d5c60f4bc5c1e22708f7503600321817b3059b0, 0x69dd5820686986902f15c5b173a4597a8741dbb7150166e57b6520106a050f1d72f1fe3b2136d62f8cc0823171dc005ac5480712034d041053609aa6250881ee620c8260029d1fe640980018c166c3b3, 0x36adb36e18c0032ea1da44e000cba87680e000aa8360d800d9b670d80001fb30201c480d341031138329881c0015a21c32003b315fe50e82761da7dc2b0520261e8260032101fb315fe50e82761c44, 0x1da2f8cdba1634d560b220879520810707900321560815441e121d5aad47ab2cbe6f9c20eb9104d012881000e35444a3724512800bc39d20c00c86b4b4134b66d74dc81001362ac79944790036bdb47b, 0x5448800081b40e321d43aaeb54f554b30e11364721c00af6c154c87000e3560df12e462040001fb302f15c5b173a7b715057f943a09d87164166e57b111a7756081a1a61a5ea1d19406a050f1d72f1b5, 0x8ce011634d522b5a801c4fc1e1239be7083ae4413ccd04c481248002f1d5206d021ebd50d23aad3db308a140fe53e4cbf52e2428b3e081002aac9d3eb9ae75109000303b8322cd08822800be142bf6fb, 0x7a87611068698748be33152acb2c7924936ae409bc083070931e40007ad61239be709300007c87b302f15c5b173a457f97b71503a09d87164166e57b111a7756081a1a61a5ea1d19406a050f1d71da2f, 0xe4c9f002a1aab842780032f922600032f8325c0032f9125400aaaa1e0894002a1e4092000cbe047b0039a4db9bae79c20c790036f18c7b1e4630000715da7ecfe50e82761dd58206902f15c5b173a459, 0x144b8779b953edc138aaefd4f542ba4a400371dc8a3000cbaab732880032eaadd0a1000a0512c5af6c11ec922509525c982789fe179454ca000343a96a01ec922509525c982789fe1794550a0002a1, 0x1bfaa8cba84a82aea9a96a0e2390e2791e2b92e2f93e30ac566ed4f14bbccac002ebe538e51f8d2b0002913d4eef42ac006ff70acaa94f4a4bc53b2a000512e1de6e54fb704e0a450ee94f13dbd4a4, 0x2900012ee0b795615800754a8118f82904b2bc7c8ea491584b0004cc02fe50558ad4af002b3b3ef01300012c4cbfc4b002a132d522a1452b0a8000acaaeadbd53cbd2ed4e9504cca453aa055d55bdcac, 0x2609e27f86e5787e580614000142cc4f6ab50ed012f2722ae6243254cea314000512e2b9b70de5384f856aad3b4f6f42280050d41bf056001d51588a290501400048ed0229433f94f932fd4b890a2cf8, 0x716b9e68413413112aca3654b11e4411c00c841e120697a874798768cdd5ab2cb1e79be7083ae403104f34c4a001b77ddb75284a228f432dec5b8850459233e05f1b2740180028050b147b2489425497, 0x1b6adfc471e442a8843df84a28ca401800aab7c29000a877d28c00a877b12800aab7a10c0038dc51c2f0012d6b6049108d44dd4410cd6920420001e12047bc0830109300447001bf004010032138dd5, 0xa8a9e54c47001bf00802001c5bc07a0100110c0001fb302f15c5b1715057f943a3a42761c5969dd5820697a87611068698748ce2f0701e120360e04eedc166e57b6501a8143c75cbc7fa011634d23063, 0x1c5bc1d55113204c46b9890c944aba93d4eef404c0001f213a5fe714f1bc0761d22f8cfb75c5444c923a787c2c2370c013a14e43e29495490a748212af904c001593212800a929f11f85e515311c00, 0xcd2f60c0005395513030000e3564e11364704c0071401bc0040040001c1e120e9eddb9f957b1d1d50f1d72f1b5718797144310af02b47b24804b5ad8250950093725c982789f11c13b09592cc8494802, 0x22ae624133c96a30d80004ec1b30360e04e0c13d21eabab54dda8432432c2a2df0c000a96a00c03000371dc8a228413552ccb0430aad4bdd776ddc432432c2a2df0c000ba2f6c98430015453430c1322, 0x805ba7a8161d8746e6338bd7b6501a8143c75cbc7f9e60981c07848018020079ae6f9c20eb900c413ccd04c413282c10c3432dee20d923458f817c6c9d002000a02f08114013b32c14f6ab50ed012f27, 0x98007543c0b7da10c001474d755ea0b82c059bdea4670e000ecc85f94130506d09c3d22dea6c02e09800f85fa04c0001f21ecc0bc571675717edce91504415fe569c8c0e827821871a069161a6d3459, 0x775e56585b2f8ed64c26003b37543c099fdd21e87e8130b5886a1b009c5122de4064bf06d960640009b3a695a61445b051fa098007543cecc26621a809c510f7490e1fa4005b69c436c08b790bf2f9e5, 0x795962f89c64c43001f60e1f0f7bdff8996f845c669ab0e0007dbbc0e0bef74bf6c48f719c42d038001f67a7bc765d6724ca3b202834ed6c49a271c40e00014749ecc27065d57e813401a87a42d0bbdb, 0x5000ecc267f4387f06d4e7e509800099fd145b8ecc270644316d736a3e522fbf1b5b03382e7a8761d0380e0001474decc27757e069d397a42d0b9ea6c7cff7038299c410c430004323de4788e310c00, 0xd2576d35d57e9002f5e10e05b171966441b0b9b0815842a83c0b0688901b001d50b42e7742e00100755a963485c445a644ed2d1936c0be2382d6bc3800051d35d570f400980000814008000981462013, 0xc202e645e90f1900b80001fafec7b76a58d2148e645e123c3800007057aa6db09c2f3fcd7afc3451ec70f5dbb7c4026d2c1b865fd7f05b6a58d217116448d785962f89c64c1b00007d2fafec7b7cfc51, 0xc220012c00d2d9b6441d1284a0000723d5c11bb764be912800719c42d04600051d35d510e1bd381887018001d57681a10c0001c51d37b76498afa43800007d2dd5ebfb1edce9865b98001167de00e05b, 0x7f3162ef1774ce9098005819572c777a05d6c0784bcaa8d2308895f1c83dc4b13585676957ec502a16f1562600c59d3c5ce90980001c1b0545109b4dd2c2e0cc270e0183a5b21297d12c18000073a619, 0x8d23057c720f712c4d61c7da55fb141a3158a716c7b17c7718c682600026581cb654778da321cb12585a51a20c7bd8116de47e0bf170ed6582a001cb654777a05d09a368c872c4b13585a5c505bc5600, 0x177802011742e000070601b055d5edce96c826d2c657e5c30bc2ad43363362a0b58f5dcbf09800c917a0a80001c1b3a7b7054857561912db96a5f970d9fce026098000996072d951ddb00a8784bcaa, 0xd2c856a42f2ed990483d10dd51784c135ef814680f224130000548506c26ec7af0ce15d11ebd2da90bcbb664437542d5b44d000761e1f6130007545c0e1ea0b4686cc3d0005b774380002e16c5c8042f, 0x11bb710dd56295d897b972c2600165cd81d61c1d0001b0548509bb185443ebf440cdebd2da90bcbb664120f44c7a84d1d87862fbc048006c5ea1d878299cb7d9f42f04d0001506c26ec7af0ce15d11eb, 0x9d001003213cc4e0032110441000071f44d00028d3451fb43d049650748f13000050570f40001dd50081506c180496557c1d23c46edfb185443ebf4409833d35ebeeb4b72d63244020000757d650748f, 0x1d510536139c500cad090240032144c030001569c1411068698697a874f94bc798768be337543a1634d1508c520060701e00448e6b9be7083ae403105313404e28030d0cb7b16e20d923458f817c6c, 0x6c5a6650761d01a8ce2f8143c75cbc6d5fe79801092b9026f020c301e8032b406072d6b609395c424dc7b24894254972609e27c470dac2564b32125200400716f051132a787c2c06493c36003213c430, 0xd2deb00400029c6007b3060120a95f0748f004007180a005b96c00206c127e4bb0d0010001415002001c6028027544cf941569c0b05315150440eb16604272ed87c5c581a4688397b1644d2583ed35ea, 0x857afd13090cdeb6b163fa625f95cbf0bb90480067fb003800005d506012894265955f0774d23c4603bba10dce0180a00007edf23fa48b72c060000a754010398a58c43d37ba816110b4020a41506e28, 0x54000548b67da0325b206000ec1cb77be9c3f100540001faaeb812057b7f3fb1857afd13090cf237ac18ef88bfa5c872c12000375734b060007181567fb005400119f96441500007eab5b57c46edfb1, 0x5e01b891721e01c000073a41b000010441a00001019c8ee40600012ea8110381a2a7b97e5912a99014d9372455791cfeafe904800ea80ec2433054067e418644b406800c458b0600003b0906015c8c8b, 0x10280e019f9eab090498d073ab06df30bf4b070000041a0700a038067e58d723aac2412ebbe986d72d3878d2dcc8182f1ada06381c000010280e019f963446723aac2412ebb5b5c05c6b9b71a42b, 0x70000041a0280e019f904bae7201c077e986d7226c281e34b85a1a8133e05c6a0adef05c00f575b05c17000010280e019f9eab090cc12eac1b7cdb2075775f45c07400044a9ee5ba6c990325e422c1d, 0xf5730e44bc1c140000e0040af94d222c14008bb058590480002bb303800007aa0280e04b090cc067e417054182d01ceac1b7cdb26e9775f45c02800004170280e019f904be972d728148bd2c6a1ad89, 0x6d4a73a9d98008f2fdba04400039897082c060000040a623e96761bd3817000010280e055a8621cb8148b00bae3486a625c20b0020000e018060000a0040e0497305221fa46a5806b22d890540002be0, 0x44028d2364bc1500002005c804400028010381562002f94d222c270080001801028022741505da86203d884391abaec1e0406c2e0608b0441c82c3847802001a76946a19a0b07000044a944499659c4, 0x5cc140001202c1404c0002c010180202be9c5c175c81904d73f99fd1740b0000b03b1602c0002c0ec540b0000a02c0b0001ceb81d000120283d07000007e50481c894120000a0040ef94d222c2707000, 0x6c1c0180b00812050110048b129e4184bf79596238bed39c4091e8294eb1a8cc8520c2742400007d0424000130298807000064140482e06c0005c0b06c19000170730705c000480b0503905c000480a, 0x2dc79e6b434c428b14280008a2a02800004b62d6ae4494dc83b189351070010000380b1fe9dca52034c2709c00ca44d0666409c0001d040640001c0802000064065c40600019019b2098000740a04c1a, 0x1f82899c29000071d4280001e12005012f0716b92dc79e6b434c4a0b16e2158abaac270000e02c27017260a04d1fe9dc88290342a48a660340001d060a80003b22dc0d5c980d0a40007848012f0716b9, 0xbc1c5ae4b71e79ad0d31282c5b8856222abad6fd52942b28290000b0a0290a0000392c1fa690a40001d0809c000380b020100312c0a12034c19994100000e02c0c0412c09cd50a8290300003922c972d, 0x324181a9811a1a50ec2bf54160fc712181003c090a1480a4033c84007c10002409581f082fa07c00c84ae0a400dc2b00a0000380b02125360270a00fc9429480d30642a03c0001c6e0a8000784801404, 0xa148100181a8163c98100c090a4c91a1a50ec2bf54450d40f03c0007e409582103c0005c0b03c200300c0000e0212034c1908020000071bc6e0c43220020000120500a0981305c0e0041a06c1c0740d, 0xa148480d30642900cf21000f0804f1481f00400048140700a04c0e074260181702cc90606a604686943b0afd52266d07c3e0800095e410942308afe07c0004c1a03814048010281b0700b05c1d09806, 0x282c5b88ac010000380b0040318b390212034c1998c070000e02e9d1fc4d0346200e6a0180001c6000c00048140281302c010681b070170381d09806324181a9811a1a50ec2bf54160200d0400c01409, 0xc0000c140106800c0000c058a40300004050121a8050001c0901d06004000260900e3240300015090010040002c0e00734ce46200c0601c0501125360279a0010001e12005cb404bc1c5ae479e6931, 0x1008118c00100003008121cc0200003029a5]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 1581345 55968 autsM_0 autsA_0 autsB_0 specs_0 [] 10 10 1023 63 1110 79 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 55968 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[5,3,6,1,4,0,2]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 235168) = true := by decide
private def ptags_1 : List Nat := [0x5e471000564710005e27101c01b18b, 0x568710005e6710005a671000526710, 0x5a681000526810005e481000564810, 0x5e49100056491000568810005e6810, 0x568910005e6910005a691000526910, 0x5e461800564618005e2618005a2618, 0x568618005e6618005a661800526618, 0x5e481800564818005e2818005a2818, 0x568818005e6818005a681800526818, 0x5e491800564918005e2918005a2918, 0x568918005e6918005a691800526918, 0x5e452000564520005e2520005a2520, 0x568520005e6520005a652000526520, 0x5e472000564720005e2720005a2720, 0x5a292000568720005e672000526720, 0x526920005e492000564920005e2920, 0x5a262800568920005e6920005a6920, 0x526628005e462800564628005e2628, 0x5a282800568628005e6628005a6628, 0x526828005e482800564828005e2828, 0x5a273000568828005e6828005a6828, 0x526730005e473000564730005e2730, 0x890620100568730005e6730005a6730, 0xb1062010a9062010990620109106201, 0x994620109146201089462010b906201, 0x94462010b9462010b1462010a946201, 0xb4862010ac462010a44620109c46201, 0x9188201089882010bd462010bd06201, 0xb4882010b9882010b18820109988201, 0xa44a20109c4a2010944a2010bd88201, 0xbd8a2010bd4a2010b48a2010ac4a201, 0xac4c2010a44c20109c4c2010944c201, 0xa4a220109ca22010bd4c2010b48c201, 0xbdaa2010bda82010b5242010ace2201, 0xbd083010acc83010b48830109c88301, 0x91ca301089ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca301099ca301, 0xbd0a3010b48a3010a48a30109c8a301, 0x944e3010bd8a3010bd4a3010b54a301, 0x9c8e3010ac4e3010a44e30109c4e301, 0xb54e3010bd0e3010acce3010b48e301, 0xa4a230109ca23010bd8e3010bd4e301, 0xbdaa3010bda83010b5243010ace2301, 0xb20c4010a20c40109a0c4010920c401, 0xbd0c4010b48c4010a48c4010ba0c401, 0xb49040109c904010bd8c4010bd4c401, 0xbd904010bd504010b5504010bd10401, 0x8a4e5010bdaa4010bda84010b524401, 0xba4e5010b24e50109a4e5010924e501, 0xbd0e5010b48e5010a48e50109c8e501, 0xa45250109c525010bd8e5010bd4e501, 0xbd125010b49250109c925010ac52501, 0x9ca25010bd925010bd525010b552501, 0xbdaa5010bda85010ace25010a4a2501, 0xa25060109a506010925060108a50601, 0x94506010ba506010b2506010aa50601, 0x9c906010ac506010a45060109c50601, 0x94526010bd906010b5506010b490601, 0x9c926010ac526010a45260109c52601, 0xbd126010b5126010acd26010b492601, 0x9ca26010bd926010bd526010b552601, 0xbda86010b5246010ace26010a4a2601, 0x9a507010925070108a507010bdaa601, 0xba507010b2507010aa507010a250701, 0xacd07010b49070109c9070109450701, 0x9c527010bd907010bd507010bd10701, 0xb4927010a49270109c927010a452701, 0x9ca27010bd927010bd527010acd2701, 0xbda87010b5247010ace27010a4a2701, 0xa45280109c52801094528010bdaa701, 0xacd28010b4928010a49280109c92801, 0xa4a280109ca28010bd528010b552801, 0xbdaa8010bda88010b5248010ace2801, 0xb5249010ace29010a4a290109ca2901, 0xc000000040bdaa9010bda8901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xa40000009c0000009400000084, 0xcc000000c4000000bc000000b4, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x774000005e4000005dc000005d4, 0x7cc000007ac0000079400000784, 0x82c0000080c000007f4000007e4, 0x89c000008940000088400000834, 0x8c4000008bc000008ac000008a4, 0x904000008f4000008ec000008dc, 0x9a400000994000009140000090c, 0x9e4000009cc000009b4000009ac, 0xac400000abc00000ab4000009f4, 0xbc400000bb400000aec00000adc, 0xce400000cdc00000cd400000bcc, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xf3400000f1c00000f0c00000efc, 0xf9c00000f8400000f6400000f4c, 0xfa4]
private def c_1_0 : List Nat := [0xcf544bb27a98401f543ca0aab57cfd62695a9ae8270469d4ef42003b56f4000984cb3e0015909139e006687a3fc4673158ec5e37199d0063e4b2641a10239c0053f359b004acb99a, 0x180300cb87f8f3440095cb25a26bde0f0f7ac16842d2eaed46bd53afd52c157b0d62c55ab1e82c847b2e84007db2d940026c3e0f052bbddeb118ac5e331b8ece0a03d2c96ac45d9d, 0xd28027fa38f88c1a69d20027e20051a3460095cb25ba18007ad17fc159f0784c2e8a5f8698ccf42000f5fed1670b60b072bbad46e953aa55ab159d013e411f11948ee910682ce687, 0x196a0012b964b6a573bd546f72ebe5f6fda6560583cb1d38025752b9d46f57bbe5f6fd2c96cb84a150eb7b4c009f970c42e26e90e7a522e9401a51029c461b70e94011f7008c30a7, 0x95cb25aac0f37c2d2e984ca6935ae4aa53a8d4ea86b0c50863567dd40001e271f17f56005f2fc87aa004d9428a1aea4015c2b9f5daf77a03cb41b2f9950091510dc964a9b2cd12d7, 0x6beb001a795cb25aac13079be16974c265349ad73503c392c17cbfd66a75bae69265ac4a289f9b612d40005e346aeb800bf5f6a87cc1858bc7692d6800aef4599683637516b001a7, 0x326bc00352a2db50005609b4f2b0f37c2da8d6060aea14c8d53200302fd7cac0f2f34f2b964b5be16974c265349ad7353add74a9a4996b128a27e6d84932007a3d4b41b489289248, 0xf2c42d2eaecc2655e9a57e6b60b0d8ac764b2860ae9050ea46bad5fb345e99002b34f2b13266d17fb39556273d46bc0883420340efc8f844412936049320049a84411f8188ca20d, 0xad58f1964c6d971da023a685e469b17500eb07e3f1e00ae4ae592d97607015daf57ec1a70f491783589bfe063cb0d8ac764b2861204e32a481009426c001a795cb25aac4ce0f0f82, 0xc069e572c96cba61329a4d43bb0469871e257f8d578bed8eb75d2a4d35894523f36c278f004d8bab8056c4015c95cb25b2ec0e02bb5eafd82a353aa4c265349ae22af61c5562c58b, 0xc7ac43c8d39cae592d97576bd5fb069ea353aa4c265349a8775a25abd85d6cdac58ab563d05908d65d68034f2b7fcaa3a35d6afb624fd73ee44650803909ad00304ec10d6802b981, 0x964b65d5cc0cc265809a0766b8f589cc3c8dd6a6b640a818d57db1d7268007617cd8bbb2005730380c7ac43c8d39876572c96cbb4fadd80289e76d6801f7031f0d571b0005730380, 0x92890256d680133a795cb25a9a2a8556273d42d9f0f90144cb69225e3e5e2d98b5e664dc780134157cbe257a7d444cb692259cea2d5a991aa95512bce182608234e02fc78034f2b, 0xd9810c2730f15e48f47aeb1ca5a0d825226524139aa99006b6b981c069e572c96cba61329a4d71e7d2bac43c8dd92486f362eecc018f4ce9caa15589cdf2020220c1a077e04de62a, 0xd88de87e2b8600e688102b5a004ccfcc45c54984e61b7a3d8fc570c2a1204723249b02d5f2fcea3b8981b1ebc11bf0561214ca71e0026031c38f004ae592d4ce3f5b2eae607001d, 0x94eaa3c003f2b8264094ed8005a039fb6a00c7a667e5c54eb5588d841f80e0dda420005a0d6d0440d58379063c150101527846c210007e0ab66040540b680041a10261194ecc013f, 0xdc8027f23920841c6adc002118f4ccfcd6622e2a63cac0dbd1ece12b8620468480248e469236099b7003f055b30244204099248498c31aafb6c1a8f041db2860ea9e2d123478011e, 0x4186808b67c16227111aee4013f35971522306ab0fc8311068080a58379f63c1503e4fb70063d333f35aa611b5dbee044ac0dbd0fc57886e610009f97152ac0c2a142211ac8cc00c, 0x3a90009954cfcb98f842c76fb93581014fb8fc08200f956e96cbe5f96549131da90013f3420c40078fbf367ba0918376009f988b940a0d0a862d1e24e9235a451b740058ed00e7e, 0x265533f2e18a8141a150d49442aac4e7a88424d862a89a6401131103506040540e2600da01db6830d011f1132c44c004416ada10004ccfcb8a9c7c2163b7dcab3760405292047e, 0xbddf07b7d6fdf83dbe002671ea92e188d740a08d85d42a1d128d48de0f5bfbddf08f6e67db801b6fc0d3e032584f6f8002a954a42829356f400d9a4ef0012bd30db1e00a7dcc6ca4, 0xa3523783d6ff0382083fefcb6f6e0000c45ca05068543a24453c03149f5e0560cbdb8200119706c62a05068543a236df83adf82222031c1a16e20e0000d47f0cefc012b1b54af551, 0x964b42a3697572a551e2001533f2e188d740a08da8403a19c288572b3d9f21ae180036f42b86139c2002906c5537f000099dbab37ca9e06dc01b756264b86235d028236a127e8744, 0xb6dc0099526df819aa9547872c96e9a5cac0b26400995266b6fc0a95445ca9a05053f42a1d1384ac33ed62038e1f0c01c395f106d52b9deaa37b170947b7c69b7afa4cbf70c012b, 0xef1060d46a92866ae2914247c5004d8bb389d70c8e900195901c4003d2764a6a70c01b7cd2642cac4a0545d51a9d52ab561e896b10fac8d7403023acf8000cd4b25b74d35d5592e, 0x66a592d4cedf812ec0d76a380af54ebf54b07143d001ee22af61c5562c58bad58f19a0b2636cb8e0c6707e5dcf49c1e654011b6e00e060701b7cd4b25b2e984ca69354cab128a5, 0x49f0782cd5eef588c562f198dc7672592d4c878505d0803cbe6542a210496510d5668a5e854684397330be008a454b63b59288009923240ad151a81914bd7e2883a3491a584296, 0x9aa52682ea8d4ea955984c88400211773c89082b0dc1d1503dff1d1a8257042006687b83c15eef588c562f198dc76736f2c96a664e5f4a0baa353aa55661329a4d66c5d0803cdc5f, 0x9aab2681dcfd542a256f2580175ba66aa353aa3120168c159f0756ac567404f8fc815a526b1dc8c0d05be50e540943cbe00cd4b25a991edef0788bd60b158bc66371d9c2f90a6c28, 0x9b074ba4312c9e4acb078cca46e5b8288600cd26484c4175d6e951a9d5201b7964b4be1e4b2b26c1d218a9123320b51704f2f8026c5d4cc021f2a948d762bd5c1b886095d10c001e, 0x170c2eb513b56ee953acd52b156218036f9a4c90a00c4175d6a374a9d50be43b460acf83ab562b3a027c7e40ad29358ee460682df2872a0321eb81e1080099620ba012c968792cac, 0x1ec9e4a0f141a08400cd26484432f8f73b7bbd108019a4cb10be2e2f801324221ede00c40f0c158a56ab50665257121e0f80a868927f459786e1163bf0b25f0066ad182b3e0c7ac4, 0x56294552814a8cd40844800d6a921264be8d30a94dd25930a5466a041b8019a0820d08130449e283e0a425fa35059d1f8063700057279283c50682f8033499212a4c46b17251882b, 0x761d0009430e68111451a2c292885bf478031b88506747e018e80004450c59a45a0d2cdb8e068320e7c4148a4d7122c002206ee12c0001c4582fb1a93c12bc8e089160035aa5322b, 0x5d8ed660011c65b6200d9a0e60a5900117196da88366858881440004a88460a6d9cc36a2002c6481b1136d44001188b708b001acc4a921265588d4a294e88401b05f64f589148fbf, 0x81cc36db11a2f702182ae56609901329866a5030fd44a2d1d1200371acc4a92166932893a28964b10dbb1b618dc2a0d02182ae566097dc823403262493f154b9186aeed51d00106, 0x461d0006241a112c086dc85461a0c839f0e2229d0006b312a4859a4c9b8e8895618528a50820d08134b021b6fc8a28c3419033ddf072238b4f46e0018b3540a0d0a862b142a0d14e, 0x1336e2e1b0f2c51600803103d1f1013cc674002c6001b0b0ac4ce93700132a9311acdd0062134e82390c7c4009341ac00624c9b98900269ad524256234c2a5de9d015208f885463b, 0xaee21b351af62aa75fc5d52c18cabd871b58b163ab563ce682c828b2995160f421747cbb5f8386b058a820ca0075b348c8b00195004632800dc1e11da23e8bb38282c7337000e82b, 0x1bcd66c5d0500d5a802b16c0015d43e1f3142d96c006b21264dc650f1d2d182b3e0c2c2639b101a5232194001eb460a3f67c18584c733a028e800211af4f9a964b532b1800584d2e, 0x4b0f85f2a6b344204a28ecdb642001c15a10054012c002da64caa54a1091aac35e9f352c96cbb039f4d60268379af1124004c9954a4230a35586bd3e6a592d5896e5d81cfa6b0134, 0x82b70ac0516434b6002153ea17f2d9945c4d589080042c3cfd329462098ca0021572a13f4c8588a942d801339a211af4e6556234c2942da488a15a8d4ea955ab096b0deace808eed, 0x2c4500c59393b47865001083e1f006867e5c310bb4b0058914b6280c3a1eaf40d928d2912c4500c59393b4785b0010b433f311705da55891600a75406c567e7a3d9b6470e085207f, 0x67aac548d004fd006226829c72012038d48d001084824001082e17004fcc4452d9705c613ebd0946b26829c06b003d1eb3f3e9860010743683f065d99432a3460ecd6009f970d291, 0x9f9888a5b2e0b8c26b2385dec80252350684491341ae38f87cd6008004d9cc213815bb050724800421389c013f403d8b65c310b8c28d8004182ce0184e0c640fefc1d23904689829, 0x800408a47482693f06048910a8009a899c4a7136d32990010838a20000cac804f8012100082493319098a50b1a018920c9a00086464c1125d32009047c42920013415208f8851a00, 0x52b69c617358027e622e5028342a18b88b44d4294004d46a49061f06c85240090c7c3e9a004fcc4a7541a11a99004fcc44535a9d50997abd0326b0016e7e5c310b8c26b3429d508d, 0x3b93c1b203082c7a3036a1c420c48ae00c3c879b4012b964b45d2e22cbd633126cceff7ebd3eafb7c49000b73f2e1885c6135ac49a994d1481a6442a0d240a519aa4008073fa2a27, 0x54d56af5aac28c00f8958f552f02a1fdea177920028a90043d4c2554800da4f51a8c006b49542eb7495cb25a5b182b66c470bcd5f334cf854a8a651800d692a84acb7824d60ca4d4, 0x68c084a59532e8012b128f11cac00542a32bbadd2a754964b71155abe2b3f58c5cd2b58c9ae831b369be3a739c9d89d16a9001ad2550a8caeeb74a9d50b6a36ae81a833292b89448, 0x35a8d246d54ab0c350badd17476052f44e10952e8012b6d3ee369f0ec551c355e800da6b49542eb7495cb25b9f9a4d66d379caa5465b27cee78470bcf5f2b57b4f85efb6b09ca449, 0xc04d26b369bce786470bb51ec4a51800d692a85465775ba54ea85b36a8cc2a9562eaad58ace809ec166b6a36470eea14c6d0009c212a668010684d9835f8058a0d4a80639304005b, 0x23a59824a68b6c17055cc81661f5980094db05c8c3a0c28999a2006b3085e055fc506ac1001ad2550a8caeeb74a9d50b755ab562b3a023bb42a54532e80092a85d6e92b964b7039f, 0xcfd633b8b9a568bb8c9ae831b38c74eb393b0811d160f3ca088cb3001ad2550959b600b31ee0d538236800db0035a4aa15195dd6e953aa16cc2b151d56acacac2eab210d020d09b3, 0x964b73e7d7a4d0204a9aaf5ac4e832ef882f5d8012550a8caeeb74a9d52ab57b3d62d35ab6682da47b73bae2fa001f6e4ee001b4d692a85465775ba54ea92c968f70788aad5f058a, 0xbadd256fa56258ecd44804094ba679f9ecf409959b715288d578960016cd70059ac5f4ac30a4aa175ba4ac8ebb5d0412c83426cd82d14b00200b35891cb66b7d2b0c292a85d6e92b, 0x31801026b49540a40d3ba58006d35a4aa15195dd6e953aa16e00b330ac52d68c159f07565656175590868106842eecc8ec12536c17232883186812a204010059ac4b661369ad2550, 0x8a5cfe156880062be1a9061ecf0036df8487c124b2978a0540a7f5d800d6926a354b6614b18e3f50badd256fa2536d5c1318ae97c355d0022915878f17cbf1dae80081368289e63, 0x56379f400532386ad10016cc29631c7cda6b49542eb74959d9aad4482e90a038a8d57c8e188755c5e58069740035a49a8d52d9852c6da85d6e8ba5d84da2ba004ad9eae243e1e049, 0x7f002a0780984652cc12bf4005b35a4aa15195dd6e953aa344c29631c7c3afa6792890fd7c1fdfcfc09845e0cf001640b147f00094487c2d034312f3f4007e6dab826cf67802aa15, 0x3c16ea32bbadd2a754689852c638f875f5225d1b494fe42a0c1d0072af5b42545b3028bd0003c212a87094540345a8206e52cb9401198e03e0000a81e2eb7495bf5f8057f4516c35, 0xbadd2a75468c7c3afa5eb599f2c96e7e69352391900dd7cad7601ad900d23152cbf800e47b1199e002d9ad2550a8caeeb74a9d51a2614b18e3e1d7d33d7a7e6dbf57a0035a4aa0cf, 0x4b18e3eba68875f4bd6b33dcacb612b1bcff2c98c005b30a58c6ba35a4aa15195dd6e953aa3463e1d7d2f5accf3bc88dafd29bf9eada3e92dca8072800b6614b18d746b49542a32b, 0x18355a8501992890f83fbc0345e5d84574002eab570358ac0d3e960018d668135a4aa15195dd6e953aa556ac1512d61bcf3ac87740432791d5a43001ad2550a8caeeb74a9d50b661, 0x5710c006b495408781c0075666336dd6e92b9125860d56a14066ae4b000c6b3409b4d692a82e89ed56a0cca44a243e0fef00d179761159800d692a8607001d31accdb75ba4ae4496, 0x310b8604a242c4e6f8d1010928e638d46600182933436175d11f7517000b66b95a4aa175ba1b5026321a986a8a18355a897199495c4a24125f0300018d026b4910d669627b506652, 0x31802a07e7a3d81a4657358645b000c08e557a10c0150cd546a462170c066435895546f44815c660019b52a076cd546a462170c3445230a395c041a8c98e4300351ab503b66aa352, 0x499ac94472a969ea910c9b4006324be1f2a235802a0770681df8910986452f0318006750a8e6aa553aa1885c3021ac4e7a227a386a932dd5558633b8340edb816cc084f0014864ae, 0xa81dc0e0d48ed0da0019d433551a9188604a2a96b02c248e00342a0eb789e00a866aa352310b86033279b5624a23954b4f551a455419198009e33a866aa352310b861a230a395635, 0x5f0d48232618cc0061419f814fa8f8751e0019d433551a91885c3027ac4e66d292040e83050123e1d818d4b2b627800db507e205060a024090200a818826fd243e1e015089fd0200, 0x6290c013f7a9f432ab5406854ed6693c0033228c1e8f62b91c2e90218005c30a818aa39aa913c66b12a90d46f44815c6600278cea151cd54aa754310b861a2309b4a4ae6da3dfa31, 0x805de430000c05c33494fc86b1399374a994d1481a6442a0d1a0a022adf6450803d4af27005c5c00898ab66ff61828451f0e930c445000cd242e18114864a2d309221b3093cae47, 0xb8e6b1ae0cc8647621299c1315990660014040d04a000c00e47000b8e6b1ae1bd8491628ac46c4dc8137643000b8e6b1ae1bd28300681d23b94da385a3300215060a023ed200f, 0x198005c7358d70664a4a0c08e0d7e1341404810cc0068d985c24f93d1249a00171cd63a321b10604706bf20404346cc2e127c9e8924a002c4e7a32510e32b2069a48600098acd243, 0x238005c2f1f3486600171cd635c378c1ea7d0536820c4022404ed27912daad7630b4b0b6629246000171cd635cb38ccc4d56a5a0901e7c250923023a6c1a8118002b86f970ce592d, 0x4a0d73f349acdb640a02286061d278005d5c37d9db02d3135ad01e24a51f06b242609a00170c0e6b1ae1bdea7d05369c0ad0831066bf5aa888e2d3107930ab241b4940017361ae4b, 0x6c35c684a000b8943039ac6b86f26919f2b51793e5c2d6b8d16848291e8349146965942f001a52207468005c7358d7137a421ee9a67a004b25a52000bab86fb398aa32cb407aa52d, 0x2f97e8e1a3f4600017570df67589cc5ebe5fad89449185a03c524a23a5c6d178005eb65f2fc9449181cd635c311351a1a4768f48431193376b8020cdf630000b928c421934002e, 0x294baa352b3da05e1b4da3956491a865ee575085d52ac77c31e20100800840100802b857021f46800ae1bca52eb3da05ed63bb0922130d8c066ab0c8a652ea1e0c0001a15075bc33, 0x5e128a2497e6cc08a00c335da7700572cf683794a5d51a967e69351aa4dfe3228979f813d9ca808a1d4c335677000b9368e5592464de2f145f813954a4584f00108582c000bab86f, 0x17075533612b79fe491ab617cbfd71dc002f1a168615c3794a5d67b4004eea03d2a47801000b97cbf47180941e5e145f8122f0c480cc68098f400179686001ae59ed04f0f1dd7cbf, 0x9b047cbf1ac51950702945f80100572cf683794a5d51a967e6935b48bcb4301a0043a7750240661a7e42960de1a8f2076c93db6dd7177138f20f41a101a0b91804004e233989c00, 0x2d6b1225182025b40f75bc4787a18002b8578a4553e56422001005000bab86f294baa352a9d52cf68b480528c40f09b115754db31558b6e2eb56ec6682e38d77639179c0820d085d, 0x3d168b0c818001e2ed078c0015cb3da002610f0bc366f294baa352aed7abf601841d78ff2d0f1416102d8acb63b2014002f00984375c3794a5d67b407554a149815ea7d512000715, 0x294baa352028d57cbf3aaf03a8ad735860335015c6ec9028005c5a03324bc3b18b20660017570de5297546a4051aaf97e4ab3da002610f2f03a8ad7358927b550bc36f53ea889030, 0x1692498b00e000853fb3989b36ab5db6df70770614ea80dbd838e1710840a0017d70df67b414a5d9fa8d4a6935009840b369b86272f59db55a848008005d5cb3da002610f0bc366f, 0x2d0d220306b921ea7f0ba00664207141bb0413850110b0e002b8803f9bd5edc250517eeb1a8f07642003fd864c1d80134e2280cc002d24ac098514d0c0002eae188de050c3d490d7, 0xe2a14e1919b88422490870002e0e0bc02a70d98528344816a20a80cd70c46f19b5c8433000b9ea614a570ded84d9190042286d23c42000b4924c580cc002eae004c42f378712861, 0xd0a9de42000b8382f0da50b4c2308d22033ae004c46f55a30342a1db786a4c5f928660017070022fae01528614696984330c885c4330008449211080150ab4d06854226f0cc0001, 0x31c85f2b130d70f7bbd0cc013f2e18a81411ad0a894317800b40739870002e17804383353a44b4946206050f574194020017072b801310bcde1b4a16984330c8a4849b470b46600, 0x9f970c4a71806194f72c8cc013f349940016132c70f830f608ac001700522640e0ccb0420b4fcc4a70c3dcb24465138002e008706658589cdf00d2cb288950311d08400173122859, 0x91b0840039871620d7e04e7e5c3168c87027801022842e0005c486b8b492b621800aa164e908002e2700588569f970c4a73290c601819b5d949d24151ee33000b89c01210cc2c58, 0xb802421935d36480abe084005f2fd6c4a24908000119908cb2b0b15962730f5ff048541e0c080a7dc041fa8956bc4a33000cc9c010e109627306bf0b81ebfe09351fc182b6625, 0x9939030821b0de01208a18080a8100c002e19a5002422aac4c202cd26d570835938002e19a50061c48986e77a4edef4cac27908002e19a5002642f19484552d5ce251042a0c0603, 0xa95470d43c2d08381ebde0b083300502821c000bb36735880c02940e06936ab24c20c61a000bb360300be1f21923a62104825b5838001700466943080c389121008ab9a58ea01afc, 0xa254a2510a895c0943385086e1c5fe985a9b00803360300ac4e61a118cf50428410ea062229d03400cd80d621a119cc0308a8188e81e35a695443000b926ca228088400cddcef544, 0x4a004fcf47b05d4e68022408cd8168dd784c11384860003ed01a370066f4c1ca150e887e7a3d80e1789440d09f0d0005d9b4da385a03005cc0402000bb360101868369430954b573, 0xaa18802550abe962f85b3e4da47191455c1a000bb360330a50021a2194a5c550ac21f0f92380c019b170052861018688655d42c610456bb0cca8d06ab9b63120af886001766c0661, 0x238d062b40d0005c014a184041a3f00cc46d06ab9b6327eaf86243000bb36943080806620d59ed01d00bd9e8173f01ea35258af06835503fc5425748a8019b17250c20201d46a553, 0x18005d9b4a1840403a8d48348e1aa6ea7543100455555610c08a186334540041ecc1adb2180004f47b16c2e7648010540017250c20201804347e7a3d80e17150dcda0d21a815cd7, 0x818241200cd80e5c2d292f00a4c02803360201804fcf4da86220a11aaf8c0bc0636f6c121500336550b510c41ca1d0834001766c0294308080751a90691c35152c4aa347a3d94217, 0x1804fcf47b0380e0d0b87b4668810100e000100c021a7a6d46818500241dad0f024007e708341c001766c020301069ecf41a06120466c6d6216715014c479b407647245e0386a84, 0x80812b1038cf500e2b07b0583050350604d78544af30100305836da6a3e0a41ecc4a1236028019b170240eb1018cf50020098b49081db5c8465468355cdb189057c0e000256202, 0x7a3d830574811814d802b58c4ae6d8c97c4018b419826070005d9b011cc06010d59cfcf47b060ae90233601262538b446be3aab9b640090ae520a0007ad009004feb816038033603, 0x3f3d1ed80c43a6a809c504eaf8bac632b58dd06388c8bce1edb0d607945092305828002e01804047303868147e7a3d8305748119b0056b038a32305940f002000b80203011cc0e1a, 0x221c81864429c4565f6122472ec8286042a802803360e288285a03119901a0c3a834019b050b406015e2c04644ae59de8f60485d4e0e0066c5c026200c035031544ad811354aa767, 0x7a0601a0017014140265310060115888dcc2330bc0c7e06803362e01015940a1adcc06011988ecef47b0242ea7048017cbf25028002ecd82804c4018045abe07130a37f06ac40a16, 0x9f9354e181039012001766c040300815aeca050d412b10694246b9189c41866d30885ea77a0600a0017015aed858836472429834019b1700c0e0202b28143500834c80c336985ea7, 0x1700c04c400815b62b571f9e8f67084c2ea72909a5d88605471553c5d531957c6d631d5ace68116463db601e322eafc7c0d000b80a026200c12563a59812001700c04c400815b62b, 0xa1b92881f92131940a1a804002ecd8241a030131002056d8ade8f60ba9d2a52234b9ac0d000bb36030131002056d8ad620706858c41c53d08309aa1b92881f92131940a1a834019b, 0x2e8401e884281a0eca260140001010bb36524a0db1f74bd26eeb76bd8b65d77225e161792600c019b008bb0ea41eb1004001766c0203013100adb15825620706958c41c53d08309a, 0xc5e3012000080807be2d05830f4048000401170140ec4df06c2c187a014019b008f456289281c019b011480a1b0b3d1ed2e6a3588c050066c022edf3107a2bc1b09972593e087e1e, 0x66c02022900c0a36df5d02d7597014019b010045c0302a441264620f6f783bd60b3a1e2ee799725938401e880341d944c028005c010166c0609620f4517bc1e23397ac162b1d8d, 0xb8280001cd8d80a06e12454e5a0c3d012001766c033f310728543a25146d474a3107b90a4e4a9793a6e532b96cbe600c2b928fc505da70180001cd8f67e64538a24b26cc8450806, 0x7902c4e237dadc700b0066c0202320151a3a030286c620e50a8746a46f07af9791644efb1c2dc1d207182c486a05803362e1d8f1704c061f01c000281814177aa88b09e06801e8f6, 0x11d3816e110865c4080052a980b0066c0202028186c620e50a8746a46f07a096f880140b48c418512df8e15a174070410080000b3601028186c620e50a8746a46f07a096f880740d, 0x88024002ecd804040503021883d0481c506492c99d0110b9a9d62c040005c01cd821883d028194ea815c9dd22c0cba81200cd8040405310728543030da8d48de0f412df0429d5068, 0xa150e8d48de0f412df33a34140d0caad3c372c21585bd03000039b170080a084a19d1a06056fc1236310728543a3523783d7a85d00f0790501a00170073602042506c670281b6a34, 0xa95440af53f8282e8003168af1003001e0f20a0180004cd8ba5c520282890306b81400a75406544f6028005d9b008080a084a19c6c06342700804000b8039b010140c084a0d8c41c, 0xe6c5c081b2500c3d53aa0562c9382400010166c0c3dde6218189a40728d42a1820002e00e6c04c41b54aa32e290728543a352378050329d5068a702c42e2030005c01cd8098836]
private def c_1_1 : List Nat := [0xcf5b64b2774db81e48b89e500d5771180a0000e6c04061e9fdd4f50485d00eb0a024002e00e6c04f5030f5d4081b251b209296765c5dcf5464b27a983ea8794055c8d58d05681200, 0xa1d128a36a3a518949038a1346592c9a2c13088803e87920300c0002e6c0590c400f138ac88782d8b6fe30518dce6380c00cd8b802040159c0c3d6c8206c9404814c569ceaa6d85d, 0xf059bf9dcf0280005010072008c40b24e295380f13910b3cb3b9e048000aaa5405407910b0743ce704000059b029883868a153a8744a2d1e934ba681c002e028073602031883942, 0x7c674a81583b291451248c95c04000140401c862010a204c98140701e27221e0b37f3a5d0784104080000b360504e4011886ec9c4918a4828c41ca150e8945a38280005010040789, 0x30000d9b03d080c0003e6c0d43030000c05a20180007015440e000366ea40700010039b1b018000417310080002007363d020033602008145c04c46400c070400f13910f0586cdf, 0x203030142c010001804040080f7c0100018060300018041c]
private def chunks_1 : List Nat := c_1_0 ++ c_1_1
private theorem chk_1 : checkSymLeaf 746529 235168 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 468 50 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 235168 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6],[5,1,2,6,4,0,3],[5,2,1,6,4,0,3]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 779892) = true := by decide
private def ptags_2 : List Nat := [0x5e471000524710004e4710005e2710, 0x5a871000568710005e671000526710, 0x524810004e4810005ea710005aa710, 0x568810005e681000526810005e4810, 0x5a2910005ea810005aa810005a8810, 0x526910005e491000524910004e4910, 0x5aa910005a891000568910005e6910, 0x527210005eb110005ab110005ea910, 0x5a261800562618005ab410005e7210, 0x5e461800524618004e4618005e2618, 0x5a861800568618005e661800526618, 0x5a281800562818005ea618005aa618, 0x5e481800524818004e4818005e2818, 0x5a881800568818005e681800526818, 0x5a291800562918005ea818005aa818, 0x526918005e491800524918005e2918, 0x5aa918005a891800568918005e6918, 0x527218005eb118005ab118005ea918, 0x5a252000562520005ab418005e7218, 0x526520005e452000524520005e2520, 0x4e4720005e2720005a272000562720, 0x5a292000562920005a872000568720, 0x5a892000568920004e4920005e2920, 0x5e722000527220005eb120005ab120, 0x4e4628005e2628005a262800562628, 0x5e662800526628005e462800524628, 0x5ea628005aa628005a862800568628, 0x524828005e2828005a282800562828, 0x5a882800568828005e6828005e4828, 0x5eb128005ab128005ea828005aa828, 0x562730005ab428005e722800527228, 0x524730004e4730005e2730005a2730, 0x5a873000568730005e6730005e4730, 0x5eb130005ab130005ea730005aa730, 0x5ab138005ab430005e723000527230, 0x5ab438005e723800527238005eb138, 0x5ab148005ab440005eb140005ab140, 0x8906201005ab448005e7248005eb148, 0xb9062010b1062010a9062010a106201, 0xb1462010a9462010a14620108946201, 0xa44620109c46201094462010b946201, 0xb1882010a9882010bd062010b486201, 0xb4c82010acc82010b4882010b988201, 0x9c4a2010944a2010bd882010bd08201, 0xacca2010b48a2010ac8a2010a44a201, 0x944c2010bd8a2010bd0a2010b4ca201, 0xb48c2010ac8c2010a44c20109c4c201, 0xac883010bd8c2010bd0c2010b4cc201, 0xbd083010b4c83010acc83010b488301, 0xa1ca301099ca301091ca3010bd88301, 0xac8a3010b9ca3010b1ca3010a9ca301, 0xbd0a3010b4ca3010acca3010b48a301, 0xa44e30109c4e3010944e3010bd8a301, 0xa20c40109a0c4010bd8e3010bd0e301, 0xac8c4010ba0c4010b20c4010aa0c401, 0xbd8c4010bd0c4010accc4010b48c401, 0xb4d04010acd04010b4904010ac90401, 0xa24e5010924e5010bd904010bd10401, 0xac8e5010ba4e5010b24e5010aa4e501, 0xbd8e5010bd0e5010b4ce5010acce501, 0xbd125010acd25010ac925010a452501, 0xaa506010a25060108a506010bd92501, 0x9c50601094506010ba506010b250601, 0xbd106010acd06010ac906010a450601, 0xa45260109c52601094526010bd90601, 0xbd126010acd26010b4926010ac92601, 0x9a507010925070108a507010bd92601, 0xba507010b2507010aa507010a250701, 0xb4907010ac907010a45070109450701, 0xbd907010bd107010b4d07010acd0701, 0xb4d27010b4927010ac927010a452701, 0xb4928010ac928010bd927010bd12701, 0x40bd928010bd128010acd2801, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0xa400000094000000840000006c, 0x12400000114000000c4000000bc, 0x174000001640000014c0000013c, 0x334000001a40000019c00000184, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x8a40000089c0000089400000774, 0x8dc000008c4000008bc000008ac, 0x90c00000904000008f4000008ec, 0x9440000093c0000091c00000914, 0x9cc000009b4000009a400000994, 0xabc00000ab4000009f4000009e4, 0xbb400000aec00000adc00000ac4, 0xbec00000bd400000bcc00000bc4, 0xc2c00000c1c00000c1400000c04, 0xcfc00000ce400000cdc00000cd4, 0xdd400000d0c]
private def c_2_0 : List Nat := [0x4e2a55b071f9550d1d33801ce3e03888410d542cc207419be228859e00266d45201e6e004c144a2004c12c96004c178bc004c174ba004c1349a004c4de6c004c4da4800924f13098, 0x5180a780099a766935924d896e928ce1749f9b97890276734d46b801084cead5b154f4e8738f9ce0099a7496e928a7e6f349ac926d382f175a4486728cf2e71f4f1742733ae04215, 0x7990000e9039e5e64086c7420704b47ce00099a7496e928a7e6f349ac926d382f17574e769289993c14ae40421572b41255b99e4ca4e77374d402002d9d07a203cee60099a89a4d3, 0x8fb887c118690001334ecd26b249b12dd2519c178ba9f9b8080e225702880486734d46215c2a9ba673c9fca8f26b8f81d0d01001d0ef1f1e9e4dd003a53e079bb327870743bc807a, 0x1492936c5608a9b6a96f83474362fc7dc81608c34800099a7496e928978804824b5188552000005334ecd26b249b12dd2519c178bad3518800ab86a09c949b62b0c50db6f8e8685f, 0x7f15c01389cc2a753b2a801305720002669d25978bb349ac926ce928ce00440522e8942b62be0743773395225589008000299a766935924d896e928ce0bc5d20349453c1000d72d4, 0x868ddd04a2ebd9742b2bab4d46e6d30c01334e92e6935924d804402a945925d33b355a0099a88f2404e92cbc5f522e894c1272b442a35c8a4ce00102d0441a542d6086a2f8004e33, 0x12884c57a115c8006bb80faca31388007e31badae00014cd3a4b9a4d6493620154a2c92f175484a6291484e88eb0cfce0841a8faca6180266a44e92e6935924d804402a9459242, 0x99a7497349ac926c0220154a2c92f175484a213148ac3713d9742b73b69c091370d5c8ad1395dfd221a0d400c915928df109115d9a7a76b3d04357f8d4004a42328d46e72398dee7, 0x81054ce0099a7497349ac926c402aa35d85e5119cfcdb54834751333800bc5d6d2a0226e2b92888ea04434b6c472914def52b800bada372a0225e62b288a0886a5cb6f5729bcae00, 0x2a944cec933802669d9a4d6493620154a24b761e5da5e33b1538cb25291884e032d044a8552d4be6233802669d9a4d6493620154965e22bad1aec3cbb4ce4951819527e410a206b8, 0x6216e088486ba1aa1161bb1660461800f24e2faa98600014cd3a4b9a4d6493620154a2c922128bc5d7a91596d033a3d5aed3cab400c54e11008f5590755a0099a7497349ac926c40, 0x720002d1b8582018a86c211ce00014cd3a4b9a4d6493620154a2c9221286af62b978baea569bdb6e648b0c8b1067bb226665c40818169130c008f40bb57068102e59e0020178ba9c, 0x5183c1c00201a8f30476868b67f5a361fe0e0700006c83c97cbe0099a7497349ac926c0220154a2c92f174cee46839c004599b91e8a46425cb6e75112546050c4721808072a1b084, 0x3739a1e6f73838bec835410345b593602c0c90038008401c11641a2f802669d25cd26b249b008805528b2494f62e979866e731bdce922243c6a571697d44b807321a008471255d15, 0x924d8805528b24bc5d073148a354d889d68f7695d44b859124c87951c0de8182b800bc5d073146b331001146b9548a8ae0099a74044b9a4d6493620154a2c91abd8ae5e2e92888c3, 0x7203801334e92e6935924d804402a944aeec1a9741c9b113d8bc6f3d36d6866102e06a00014cd3a4b9a4d6493620154a2c92f1741cc522bd86a5737b6e20cf2b80005334e92e6935, 0x3a669d25cd26b249b008805528b24bc5d1a9158acb569f8c4e01a8001d334ecd26b249b00880552f175c4d756b80c435004cd3a4b9a4d6493601100aa5164978ba0e6295c6a67, 0x87821904e590342d201a800e24e7093800029984db22d45a6d74221a802669d26808c6db54b810ed95384c1c0099a766935924d8ba5e25808805528b241c3531b80fa62753288802, 0xa6d3aa152a995cbe71333ecbe00074cd3a4d3c0b98a4a16a91502259082aab94517c00d9538e8269c2b8001d334e934f0026daa5c06f7b2512a35538b5169b62aea10df7e8e88411, 0x2613001334e934f002070d4bee6338b8fec54e1285aa45408964215cad0d035004cc1c665c1e93a4d3c0b98a9c250b442a4542d0447f003654e390926cce009983a949d26808def6, 0x3c0b9388e3f88940b3168857ab53423800b210ae568684700266a45d0acfe0099a7498029a4d649366ca9cae5f5032838122948caa952f80088397548ca4952a97c0098291480098, 0x848e10d12881bcbe0099a749b349ac926c352617d1c8f294e0aa7f2c256122d45c214042043506a004c160b00075328888f004cd3a78319fd1c7a332e040b45a8891c0099a74c64d, 0x2f800f4665aae040b5001355a637b1bd231859801b6a909ab401334e930f0354fb2405349ac926cea2902521382acdd40952fb655af9918b0deba7e840be001c24624ad002410af9, 0x61802669d9a4d649366db990d104a874aaf657230dc1c752f401334e9e06a9f6493405349ac926c4c2f9612e1c2aa81188d59b64f8f6821bd06db884621a1d1c27148b5660fc5102, 0xa854aa65f51332aa665e80068287d97c01334e934f0021ab253e5f5eb659eae04870250f1a800141d09c419e002f83a669d3c0d53ec926af4def64a255871e0521952bd000250aa8, 0x162e820b57bbc9983e1f000988c46acdd45859802669d268094ed95698cf03574af414137304926914daa1fb171601d48bd004cd3a4d0129db2ad31d28f09c57049cc6f2bd35ed4e, 0x2694812909ba80711237b6e2e8659802669d3c0d5d2029a4d649366ca9d7a4c599547c5849a45d512480f801334eaf4984d0129db2ad319e06ae99a4d649362acdcb0ea7c825404a, 0x9b3a8b055469f230f637af401334e9307c781aba66935924d966ea65160aa8d3e3d8deb503a0d74b3000fa669d26b6d1d101a9e22e385235444b5793307eb5004cd3a4c1f1e06ae9, 0x5d0895c0a4d8b5cc6f7e8400ec38780886e83928998203828ce000240cd84ce70c50a8728b1c8003e99a74f03574cd26b249b2cd7a5242955f25859802669d260f8f03574cd26b24, 0x75287c9d3c0d5d24d01399b46f45d35ecba7ed380e220854136aea90b4155338355904e2497d84ce6f940e00099a749a7801289995527199be4e004cd3a781aba49ab3070f9b48b, 0x3c0d5d24d0388936a85722c14bd1c1389c0099a74f0357481d904d598895c0a6a8f9508b4d8b4e00ea500820745a9be9af6a7542a55327124bec26737ca04e0045dfa6f5e80266b3, 0x5c5541c001f4cd3a781aba5664d07139748b70219067f521c294c31c328dc74a6bda9d50a954cbe486eb38e00059ccd3a4d1f0389cba45b80fe7851332aa662f800e0b3070fa669d, 0x1accd3a4d3c28c40b8591e8ccf363aa432180281a3a05000081c9a1f4cd3a4d37b6d1c4c373989c001f4cd3a781aba49ab3075289ca45d22d06e0431c22e6fa6bda9d50a954cbe27, 0x2700e707c018000a3e01039347f99d286a9d269e29af6a7542a5532f89944205cad15689451e9bef2631402c037400c00494e09972fc1003d64db3309800b8aa97c003e01039347f, 0x78148fa4913001b4a809124007e072b47c0026189b4a8090d401334ecd26b249b4e00661441f10ee964815c00e65bac8a2600260a60e00130a48f02802669d9a4d649363c0d5d23e, 0x658094ed99989a949d29230923536bda9a95275395b50a954cbe8a142e5f9075102c2a20ab55d48baac0b19a0b00260b24e003a592451a800060299a766935924da70266ca9c6a3e, 0x9b15404a76c94c9d05568fd2d3c838a8a6000129db20399a766935924d996eb059552a4e5694e0a3f4b4f20e2a0580004a76cccd3b349ac926c55272b52a8a1441e78412980006eb, 0x2b5f44e31002669d9a4d649362a82c04a76c89806537a96092597d24826b704889d2ba5b210e71229800b26214205a4590041666265c2e60e153100054826996401334ecd26b24, 0x550a024a17304c2a004a255ea530000e669d9a4d649362a8c928957a8c801334ecd26b249b154160253b644d4a0194d4213053a4db4da7542a5532f98914815cbf1a511030c9a632, 0x1bc04d334ecd26b249b155ec8d36ba5928f0a80004d91302c645207055ec9248b9816000129db20b190395a8c294cc4d4a01a74a6e936d369d50a954cbe8a40ae5bd078d054b4a2, 0x94ed99989a94034e82dd4ca0a94cb049195369d50a954cbe59110416efd09a2573070c066440b0009a66a45d0b0b20001809b20b0a94de0a799a74da92749891a0a2ca846400, 0x53b644c15192e844104dbf5ee9248c621e8d21cdc2a0005809b2a799a7498493500c649b090896c1305460640005809b2a799a749849351645807640c800a774b24cf0f0e1113615, 0xa80005334eb654e0b3b930921519210d4e8640b1360974b24840b00056669d05930ee0253b644d349ac926cba1104136fd7ba49221a733a518559b938872319002669d05930ee02, 0x134cd46b91489c000b45aa0444901ccd3a273b9a594b661c38381d7a870000b1322d50223fccd48daa500d3ac961b28dcf6a6d3aa152a997c2a275b330ca270009a66895c89c42a2, 0x5b1a5920941b29d4f0219611b1913800168b9989a94034eb695022521fc38380aa856c6964b0d070d21ba8dcf6a6c4a9c8da83aea44ea9aa4be2832b3038001389a661510ae02a00, 0xa8a4646964111ec6d870683af40a80044b7299621cea7a840265627394880099a7498039a4d6493674b24a6052a8c801334e930060a9bbc0a429004cd3a1c2602c4c03521fc2ab7, 0x1055342b01ccd3a4c02a0da85246bc00a0099a74980b01055342b018c8d2d017014a658873d4744e6d8140032134cd3b349ac926c557b014db0e02800162601ccd3a1c2609c44b7, 0x14800380b45815b4020aa68573313528069d3b9b9d2f6a6a512b4e75c26a02ea9342a65f32a05d8270002d16056d0082a9a1589807334ea0da88c46b2dd6f0171b9c0f627070000b, 0x5d36822f70dae20c160a80016260180a669d9a4d6493645855347f15815b4a8088704e2929a3caa0864434d21b7a8d5960e700e571060b014006540bb0720015c39d23934b299008, 0x9b36950151104534fd7ba44370e7a94c8a5550b2c1ce0452e606190a802662602ae8069d9a4d64936193a5b4a808bf5ee6e0d94dea551aa85960e7005514b9818643800544cc4c05, 0xc80a2699a74b0f6821b52f0e0e0000a2699a74381513961ed0436a5e1c1500056669d0e1dc0a039a4d64936753e4a4556a14cad0e6c24c4e0099a743877130157403014d26b24, 0x1bae662602aea1f23040e9a8c5070a4001c998980aba018093af52993a1ce936bf4207349a69a0e61d09c0015998980aba0580c049d9a4d6493626071d4522ab5088084d2805a1c, 0x870c8001c0accc4c055d02c06024e89ceee964a545aeb4d888521187c8c10c86a0398a2e54b7c0cb4559404e000303e2a06004cc4c055d274226e7e8440005130a522937e8a4009b, 0x2ae806024d888109a640e46a29220a40002998980aba4d889340b01a75d6f591838eec5172a5be065a2aca044001146b0e368d400cb6283872001301608f699ae8049d4d324346d, 0x192521c1036bf42a0013872662602ae93a9b0dc11ee94873a4ee7365320101c000702a0b1300e669d9a4d6493613955ec32168e45235373d44e00878984ef699a766935924d8aa1c, 0x263ade9084d9d05c2291a858a0651aac9060608a4001c0a8144d334e8ddfaf736909d227004cc4c055d00c049d4d324647729c38206d7e870013313015740b012742a270e0b534c9, 0x5bafc98854d90e1e6e1c3f45200998980aba01070841a4d09c00150282c4c0382255d7084307000051305438278710853040a8000a1c0a89e1c427b92a66265d02c06024e94d2a94, 0x78130649b218a4001505ccd3a4c3730e1e32004cc4c055d2a5b62a510581b1f0b0007e348f8a8013313015742a102897028140004d3351ae4542a004cc4c055d0882a0b01a750c0a, 0x78130dc9b8786c5200138144c29823dc6428841381817004cc4c055d0a152db152882e0c8f830001501a85960a19002662602ae844270a80d3b349ac926c2965bac501627155ec8c, 0x840a4989b0d846130f4285c00050585406eb4342266265d281ea1b14800520399a749c1662b4498160002c5c0c0b0000a0c0b3dc18000accc4c055d00d3b349ac926c557b411188d, 0x2ae80e107ec5d2427004cc4c055d070341c004cc4c055d0082e274d04064fd1424a00170005c2a050589806377ea4a00861732c4e0013856662602ae81603012742e9a25059d686, 0x78460dc0c0005c2b33130157403012680f3719321188d143c0380c80460e80200009342799a742a179ba34068c78131d632140980aba1103054a260080c0ac060002a179ba366626, 0x4eb15a24c138002a1746b5121334ecd26b249b154168601329d42d2c38038000a82e669d9a4d64936062191adb7d1549c0c000082a0b1300e669d9a4d6493665bac5cdb27155ec8c, 0x8b29ea2d2c06d500b0002c2a860285a101746b51200299899749d260705a9b0d8461e1100425501b0e002669d9a4d649360aa34aa0b4303004952707098e0168584e3a0b0000733, 0x2627e0c000080a0b0280131260580004030280131250180266031301574020602d96eb1d11454a21028c82369080800020b856662602ae816034ecd26b249b2191a556a2402d08, 0x375782a004c5702a00028088c4711b5a936693d967c2f062321c3b088ac8504088000a0211d26cd65179188ed693cf8188c870ee954ca7d42a3542f94936d504279746932a01d811, 0x4000ee7b35cf67c1c74030105254020013d58870004c9e8567c16a0948221787c60b0927b5082e0001054ea9164d2cf94a0b80131400b0000a020656abf3eadd824e4c0aa1db55d, 0x400175047b81cb0e8879d0500001054f966b2844a29a0409916ba8208936301e43c4e00028082a7cb359422514d49db4a818089acba588c506748b898000864a7d18c306564993e, 0x4324ee7b35871e2272c425f2953ac381000702a0bc224d09c0008a4d64f80800014041104054f851b352a4e9ab2d304e2841ba21a693a43e305818a4a9ecb6ad40e55166550ca5f, 0x104534220d4380e7c643becd65140c1ac318836e2e3da20aa8e2b1f8ce3e2b003014a4fa40ac0098a28a8000287c60b05c4bdba1d6d140c532d5038a4000287c6086316b0a00011, 0x874252a170000810112ea68993d0a9482e299f05a82306b0c6203da1512942aa651e9f50a8d50be2b5d2c4caafa40a4000808975344c9e854a41714cf82d410d0ae1c7403c5c5600, 0x358704e33000164e2e3e324640093ca0c24b95366586d170000564a5d96da15a559edd6c3e21ed6296489c567b588b40098b48ac0098b40a40002264f42a1714d2edb4ab71f10e58, 0x182802a00028464e614fb250e077030c9af00a8013162040000f590a81c00110b8b4103219b253e8c03cf450265d22c0e003e21d92273dac45000010880e9b1846050316a81c007b, 0x8854653d9f05a8207461f0a2f0653aacc3cb2d10602a8c51d24173d1c560ee8a384a84f71aa41e0f004f55f480b8000a02038441959afcfac16193984108764a7ec6152c3a9f209, 0xa64f82d41a253c5550a3d442f542f8a12eea290b51665138704e005d069345e2db7c5a00014f6cd65a55329f50a8d50bef18219450000159aca914936e025e45a697500080980002, 0x84ab49c1500380925e5383c001103854653d9f05a820f1321e8427870c0b0e0249793407003aa12522738060004aa521227000ca7a268709d2a9484a2e102d1300004329ed9acb4a, 0x6289800020385448264d879b6c5188f6c96d8f5bcfa27065c67c1e00262e027001789ca775c783c4d3ecf8181e0001cbad953ab4c44e493ae3d642694a7c0c130004ef807974b0a7, 0x6db8062243eb58280001026e56eb6d82be0707a45247d8c050000203854481e4a161f09b0a0c0bc4e53bae2022269d826b15f3a4d4096502400026d8998aad1ea7dd676180008c47, 0xa7d42a3542fcf81816a0d1055470bae962650a800040504d264f3e0659aca072e949b2914946028000101c1372b05babf6d0a174a4d948a4a3009000081372b75b6c15f03851b25e, 0x281c1349b349ecb3e0605a821407a4862f86c978802670316882aa385c505b16b105807000082809a4d9aca078836cbc4e6ca9c1e918c0542117802101e00010169327b3596954c, 0x94cae5b2e331e9713258085384f97cc26214000080e09a4d9aca311ec4020000132dd63d078000a02a4c9e7c0c0b506cd65a5532894f0a8aaa147a885ea8282fa2973030c0240002, 0xb999105e27b7020000281e93270483c20b05c9a01e00010169327038241e100a2be7c0cb3596532b96cb8402153270bc4e88249b21136330912f6118020000101693279f032cd65, 0x4409596639ecf81816a0d0a862aa305ccc7a5804138215d84e20950cbcc22123aaf140240800004100781c4acb31cf67c0c8c398a411000080e0f12b2cc73d9f0302d41a150c5546, 0x9f0311a0e8736c760f088000e02028283f0e0ebe81e3b2025192d9441b24ef53d871e81a080000407b0026be7e0780004070789510cb31cf67c0c0b50684106cbe08007000080e0f, 0xb50ae7c120000822a74d08c5f49a552c22000101cba5e7336c4c914fd92964ba54f8fc0c08800200f080000e0208974bcdb1327c973d9f03c184046c381e000281c04d94d08e9327, 0x3d1e438f40d050000593ae560af5c190240003840260a0203626110001eb201008000e0208044141f090bd22c936cf8183e0736dcc09291621e10000080f4bb2db69567b70f8520c, 0xb00e6be030001c200406c4c0800010ec809a058000e02080283e13870183a11090502ac92308c06d913178140023974060b2649da22331935b2a76daa426030018496d90a80160af, 0xe06c08000100420034952e94231315cba040001c0a020500d1a0cafcfac1270a82d3ef81180c000701028210e0302ec15f0204807429f5042c030000824154fad16446238ec067a, 0xd64193eafd82c208b18c4dea10180004100080d254bb6d2add6f1381019719f00400070280814010800d256db702e974a46838fce93b0b8089a2eb80487d1ca6d943d3a9ede90f, 0x60001002b302c0009008087a0a00010029c0080010060482400060181cfc080001002a9030000607070100001065667c0350a709a03000140403ac8327d27afd807a257d00c0002, 0x2c020636008000101b240200008088e010002c08d9058000e092002c000401c380e000181d1a0300010169102000140c0202646e62c010000b00808620c0002c1965058001149, 0x4010181c340100010180f0180002030e004000802c9c06000080814f40100006013d804000203824a603]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 746529 779892 autsM_0 autsA_1 autsB_2 specs_2 [] 9 9 511 63 367 41 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 779892 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_1 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 898720) = true := by decide
private def ptags_3 : List Nat := [0x5e471000564710005e27101c00f28b, 0x5e8710005a87100056871000526710, 0x5e481000564810005e2810005a2810, 0x5a881000568810005a681000526810, 0x526910005e491000564910005e8810, 0x5e8910005a891000568910005a6910, 0x5a2618005eb410005a9310005eb210, 0x526618005e461800564618005e2618, 0x5ea618005e8618005a861800568618, 0x526818005e4818005e2818005a2818, 0x5a2918005e8818005a881800568818, 0x526918005e491800564918005e2918, 0x5eb218005e8918005a891800568918, 0x5e2520005a2520005eb418005a9318, 0x5a652000526520005e452000564520, 0x5a2720005e8520005a852000568520, 0x526720005e472000564720005e2720, 0x5a2920005e8720005a872000568720, 0x526920005e492000564920005e2920, 0x5eb220005e8920005a892000568920, 0x5e2628005a2628005eb420005a9320, 0x5a662800526628005e462800564628, 0x5a2828005e8628005a862800568628, 0x5a6828005e482800564828005e2828, 0x5ea828005e8828005a882800568828, 0x5a2730005eb428005a9328005eb228, 0x5e873000568730005e4730005e2730, 0x5eb430005a9330005eb230005ea730, 0x5eb240005eb438005a9338005eb238, 0x5eb448005a9348005eb248005a9340, 0xa9062010a1062010910620108906201, 0x9146201089462010b9062010b106201, 0xb9462010b1462010a9462010a146201, 0xb4862010ac462010a44620109446201, 0xa188201091882010bd862010b546201, 0xb4882010b9882010b1882010a988201, 0x944a2010bd882010b5482010bcc8201, 0xb48a2010ac4a2010a44a20109c4a201, 0x944c2010bd8a2010b54a2010bcca201, 0xbccc2010b48c2010ac4c2010a44c201, 0xa4a220109ca22010bd8c2010b54c201, 0xbcc83010b4883010a4883010ace2201, 0xa1ca301091ca3010bd883010b548301, 0xb48a3010b9ca3010b1ca3010a9ca301, 0xa44e3010944e3010bd8a3010b54a301, 0xbcce3010b48e3010a48e3010ac4e301, 0xa4a230109ca23010bd8e3010b54e301, 0xaa0c4010a20c4010920c4010ace2301, 0xbd8c4010b54c4010ba0c4010b20c401, 0xbcd04010b4904010a49040109c90401, 0x924e50108a4e5010bd904010b550401, 0xba4e5010b24e5010aa4e5010a24e501, 0xb54e5010b48e5010a44e5010944e501, 0xac525010a452501094525010bd8e501, 0xb5525010bcd25010b4925010a492501, 0xace25010a4a250109ca25010bd92501, 0xa25060109a506010925060108a50601, 0x94506010ba506010b2506010aa50601, 0xb5506010b4906010a4906010ac50601, 0xa45260109c52601094526010bd90601, 0xbcd26010b4926010a4926010ac52601, 0xace26010a4a260109ca26010bd92601, 0xaa507010a2507010925070108a50701, 0xac50701094507010ba507010b250701, 0xb5507010bcd07010b4907010a490701, 0xbd927010acd27010b4927010bd90701, 0xac52801094528010a4a270109ca2701, 0xb5528010bcd28010b4928010a492801, 0xace28010a4a280109ca28010bd92801, 0x40ace29010a4a290109ca2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x1dc000001d4000001c4000001ac, 0x5540000033400000204000001f4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x69c0000068400000674000005fc, 0x78400000774000006c4000006bc, 0x894000007bc000007ac00000794, 0x8c4000008b4000008a40000089c, 0x9140000090c000008ec000008dc, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xabc00000ab400000a5400000a44, 0xaec00000adc00000acc00000ac4, 0xb3400000b2c00000b1400000af4, 0xcd400000bcc00000bc400000bb4, 0xd0c00000cfc00000ce400000cdc, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xefc00000ef400000e64]
private def c_3_0 : List Nat := [0x4626f7f004626d7e005c4f31800460f279005c66b7d0051eab71004d2d33301176aa00be4ce8e0099cd28f71010e0a8c299802aa84578080400b8d1e481d16b9ee200925a44d7c, 0x7a12672ef7780106a20e0b2773e9e28800da6e04ad600b4daad879c24d4ff36b5db66f3d9c4f2756a005a4f23847951d26e383df08003b1e22d83004609382005c67181004608380, 0x26e140079134669b7bb246a997ab1c72c31eafc8308006f37e687f3309a9b7b58532f41c0e8b05af5b50027f6a2eb79bf349a9fccc63339e66c264bcdcfd381fafcb657505ad4415, 0xc44a4d38900275ee16373971000425f0f226a6def094cbd4d43a2d9b23da041c3800187477a104f85925a44d86003bd096a559e708bb5e0ac6c3543ac006377e29d52504788d7ee4, 0xc3000d6a4518684e854409a9b7ba65e83a1c168b1ea27001d019862fa104f7c3ce1cfebc92c98563693a1e518947e2882d0248ce2ce47d849cafc359ac00b35a80f140011b9066d0, 0x3f17c7094c60004e6b5228c347440220f45f422bc221b043ec2818c362d3e1c4e278dd86002853e6e4f801b6f4c5e2c00f56e96316003c8b06560b6c5e2ab6afdb0947112a4a0840, 0xc36de98bc845e2a2e449f0644d562fcaf91000b0907dc8000d6a4c606cf3198d09d461a4fe34beafc74d66c694e278dd8f0046c38535963800a45186928988d94f1a00139e4d787, 0x5f9387a92c60006e58476300186439ad0a7f5228c34793a17cba98c60dc3c8e4e14cbe0074a84a78c0009cd6a451868f3198d61b1811c7e44be944c6346e8ec3000361a57821f614, 0x43ec28186de313e4d718c9647d1b93400a45186958b4331a5309a2c38c009c4f154b0000d8695edd043ec28db3316158e33044062893e0889abf26801b6fb7a62f18834d0c95857, 0x8ccded9748d4e2eb39bb4763f3bbbc867978914f84e941d48cf44d004fef2653b3604e0013c926969051770e0a001e44f863f934fc841c09c01863f89cd6a451868f2740886cbeaf, 0x7b9d00133139f8be6b0017c32973299dbe5f00291281b32a5cbe00999e66b369bce0fe4d20bf8936db94e6d9749ddd679769f5def0274a270ac27004ccf2c2738e093353fb2edb72, 0x1a3655a6510000e89e72849c6f89095956bb5e00c4036c42b5b26710000a8744f38cf2384e484ac8091000fc8f0fc8400190da91c60026cccf26b1c150fc744f06436a435800dc70, 0xe9d13c0b0939646009997c4e7f3593647212b2adac6a16bfa4600269ac3af77716c462d563f8d92300028d64d999e696382a520e89e9102dcae90952a92207b96c4681562f02c06, 0x3702a667f3cc6635359b291461a100743f1d8fa79112012935e2167808d6d16681d89a00351b16cb6004ccf22dc84449a00054cc9a6b101fc3b234a270ac2000028412399934d67f, 0xa2d8000a99a90f3354a4da6f3826b09ce499ca7110554bb602c768b13400f14f058ed164400015333ccd66c7f1013538690eabc9a00054ccf3359b290406e26a115e1b34a789a00, 0x4d86d069f0e4964c8543c9c692857ca4d285000dca68e470009a20054ccf31b4e2d8e89e71a103e858cc696c00054cd394c26a9146203cb09ce49a7b85114e428790ee3420be2b16, 0x54cc9a19529e584e72484e2b160a1dc9e786d230f65e11395e6553c000400a999e546a40d1356c8e4da60369a2f21584e7248622c7625b9516552680015335228c34203c9356c8e, 0x470813683268653478371c10a13063f8d26d94c2615283949da65e804104b25930300004063f81800461e51c9a41bc90a4e19249023d42800f28e41b3de61c344964d2993ca10a00, 0x4d1e24a87930924eaf941a6525e0002a66794708136832686534780e4964d27944a4d2686a978000a999e51c204da0c9a194d1e018a10e4950e86930da4eaf941a6520c0002a6679, 0xd0d90c7800134400a999e43a8457810d35eab57ee157b05bedd58aedb2b35cad56cbc002688015333ca3936830ca68f00c2f0755e04041a6140c00134400a999e51c9b0c9794283, 0xd0bc3e9945bc8e0a182b556c608a178002005415aa5c5b0000e687dbb020a1000582efc7980cd106458009a0b054cdc6203ce246c3311af45114961265b2e97c845ef2428014a87, 0x73b08f2414281cd0ed083ec9e335fab0ae8500080153352b8d324d05c15aab6304510a003cca6e72892c9e4c70000309a20054ccf25e92c9a4f28949a654d057cacf0e305a150cbc, 0xbd1c082af065d2f6b6ba9a0817676ddc4b78bc92c5ea706000400a2f30a667973926e47020abd0a0c26c950c78930cc17278b4a0ed2a864ae580c00178181a054cd4ae3500813284, 0x7c1e66b360ca752c232b9edc03d3c000184d1002a6679422bc32414f308e8190008015333cd181935a11fe6d43a2514bcaf34905840c000745ae72f0009a20054ccf25e6139c9372, 0x3a1053ce305b94f01642a85faca24064000a99830e89e2682dca164584a994d3c8955c10316419b06361a9eea1003edc86c4580266792024d9407083ed0a00061d09a0a99a7816c0, 0xa6cde9d380cdcaa13bba5467975a94faed539fddea978bc9e0dc5573b60ec1900134320a999e4194c3fd366b36b95d2eb76bbde2f29e78848f000054ccf3359b064fe0c268b5cefe, 0x202b8f0000530a6679739270717063c69819a7b869d163c2950e144ea1842780002985333cb9c93838bc58ee0c773c5c2192682df9100197198dc2a9e0000a99832984d3ccd4ff36, 0x200e54ea1001e0400a99830e89e71a1046f70f9e69019a593416e9a55246cbd1ab006e5c53b28a0a1000641533065309a203cb09ce49a7b869c780992d082f5daf06a3653a1f1437, 0x1013419480cd2cf0744f3e1c60b423a5cb4aa4a850cbc0b07dee6f7617136107da2c0eb60500015333c8329019a59e0e84d4f02dd34aa4b0040e3420d846bd7b8d43f8a50ab960b1, 0x550d1621903869584d6123ef81b52934000a3387dc42f25341ba177d880c24d00395f86d10000f6811e864017dbf5ff018157b43042fc1ce416d66c3c4aa0c00029c40b0002a6679, 0x1a2c5521926800a43f54ac86878000297c070d04158fb89b182e095286e423f27b74120041ab89aa91a2c9546b1c0ea685f4a37dde671fa5cf66db593400070785df66d0020d5c50, 0x8cc6a361c608941d1241801067e71cd2d333011750600051ed023d3c3897c4a6e20d060041d1d06004338e322c47c69b01d8da0c01210fb8d857c3c00014ae419358e093da04f0aa, 0x509625133aa0c004d418381c00070d28e7c4338cf08f0e9d1ecf7619bc1c003f5550ce33e23524a50f039821c7b3dcde0e000284a0e89038000a409ec9a3d41a690434aaa950c97, 0x73252864b58b1acd809094017149294340e00134f681070fc4b4701008007b408fd0d198d20d821ca646e9b359b1055e2513094000a0e5313b4d37895ecc70fb9c924b27c584a00, 0x1a24836c7419fc709b04841aac62091d68090002ae2502931d8c83081fd363829002e20a0721ca08363a48017112a115e1b041054a0e85068a00448094000ab89ac707f41b1ca03a, 0x8ca0e34c1648701f1b89cd44d361390536d06a92cdb0e04802e20a0d8d0fe384d869469950905a0d52492f0607713e9581f01a81f8578b03d7e4f2480168b5032840171050089a25, 0x46090b6005fafa5236d82c4f9382496d65b3d98e000b8da16c008c58d2400b89c0e000b8dc8da00b8d7ca4008c104820020901aa41004601249005c414022689468920d9481249, 0x2f46cbc008c469d800b8e11d2008c465c2006636942dc005c50eda005c50ccc000315ed0c10bd99158b170eed33b800150e69800150b6600230371b8009241248008270c12d9ba41, 0x93bbc0171933b40171929dc017152178011812894003720940000c248dcef802f211b8ed043b81d0a0d140089024802e2a577002e27b5211c090a76802e2e36e000e0346e385d2ec, 0x42371dc257c90c085e480684a008511e12722e3d9f20005409ec00053fc8e0042370e18268030a0496eac84a2c2f1ddb40476c29de477923252217989401714f3cc0118943c80118, 0x128d506bb2480014c712802e37a0f800920cc02bda182198be2c0c00030e18268094681f85425f273393756aae16030003438608e2435aa11d21f7387c000a5f2100070c13401850, 0x53895064f005f5b0d7bfe0672f178165e000b8de1fa008c5ddd2008c5d5ce00c034304af060ce2c4b3d04c9241282d57cd7c38fa0ac731104000a6331c01713faf80118202d400a7, 0x6eab8580c0029c4a83258003e70c1342fd7d2803178b32490c820006601a182c19b43f1720af2e97b73dd9d2fd2792e2d7953178281f005c546a60003082bcc034305835313de050, 0x282adbcdf321989f6b5800c58ce6b048a000b8e14a000b8a5c9e00b8a5886000607c4e3f31b1c82008c0e07000b88e0be3800460701f000303f7e385f7045068104964385425f272, 0x608181fbedfb00b55b420a000053e896000607efb7e5f140ca3a279e896b51e00d6ef6418f0017dbf2d5c04f6a338cc3c0910cc81630459a6b61e00014c532000181f13af87080, 0x381c000c0faf9077dbf6004eae5d1804c3c3000015121e000181f20b7cca4f218f09610170595acd03040000c0f905be652790c4e38673600c50561904a2b080a914100002a0264, 0x2814000793fdb6d8cbb95d2eb76bbde14896bc99cecd82800230a220802e29408000181f2090dbe65278400e16673600650532403407000303e416f995c0435f35d9a5012a0cc07d, 0xbf07418741196df07b3795dc01961b016a3e30b559e8b2705401714e830000c0381c001f1c5f57c27bf5ff02071d041bcdf9f8fcce633313ed6bf2d95c82a00d055e9822801c0171, 0x13d04271b3307400039f91e15139dd98ed1b08ddebd06231e435949a4705458b406e5319b05c8620a800ce3d54ad47cd51c0000ee10fbb04e00b8e1236c20e87c0007479fafabe, 0x1ea3046c2130acca3a0002a26650001c2adc1d19cbccc0c89cf88dbe8fc6859125fa860c615fc8250b56068b3a16981a13d025028260004627860005c68c50004628841005c6843f, 0x460da6f0002ae2af3f38d4b1941c68c01c73122e573201a604c202293221136800157171c6e6a979b10204042c250c0001fb45bd433310564dda28b0580003855b83a300d8f8da, 0x70bb02a5e1d19d5e042584db83d1c92918ab2cbcdca50308b0c98e363106e6f590b000070a97874675781096136e1f1b43d1c929c28c55bb0b2f372940c264360b31cc41b9bd6479, 0x2f054ceaf02370188c948f51a5537a00a668593d854800001cf25e0a8e8ceaf02370588d2c83118554007154b21f0b0006f3e8a8c4b24000014eb3e80014ea37800aa1e559540007, 0x2f19d5e043c8b1987b0ca34b255061bcc262649f47c1c590b00083312c8c4003c9782a3a33abc084b6e0b17c7776bbde4802cbcd1b29950e4952b992adcb3130cc0cb2c974b45800, 0x57b38087332228000746055b82c278e8bce1761e4ca6f721f55f8e0212cc81339b38948d37311ea4e40000d65d3e800f263359e400e1762bf1c6202305ece65aad8e079000e82adc, 0x66084528d7292896045798cd65300055b82c278e8bc0c46200eecc76bbde52945144a2002898cd6510001d5e04348a988511f2a1643528800a668593d8542a00371044f32b90fa31, 0x4191f6040a061b63a331a9309a378e4b28d28802318c1d0000e5e0ab70742c27a08a253329f55e0425990e66c671291a21661edc2ecc73107c466a0b000510ab705882278e8bc79, 0x57b08fd7d5f5f9c26234bb19451288023060288000e7e6e3b85851be94c9f7e57dfc1181323ec08140c040cc3934ce41d8b5b04001712c19801712f94c0007328b0fcdc77068faaf, 0xa0617c3a2e94400600e9a5b4b41b1440007161f9b8ee0d04022c235abc1051301a614043502cc2684c039343908002308e34000c069380dd3461102d9ba7630801e674300000e6b, 0x2522d800f3d800164b351e4000728a3c3a74169d8ec00b8a20ec00b8d30e000309803a6800370a26113df4a77e680b431837814400da1a0d978610001db8ee0d020a2c208995f626, 0x479a04e1d381d29af8131d9fc7b7283d163b321c4d4ce7b99cae996d850760003a3d1673362fc0a91400ec7600b8a5500000a0160e050001c581028a3c3a70a6898ecfe3c9d0d016, 0x41c6994c10e532374d131f836112fa953d913a070000728af8ae8f34058240b2599e42035e2ec6c2b1ae290ab933800150d338000e8f5315c34934d8dcae00b8c88ae00038405851, 0x916da0dd1005c1e8b010001454743dcba5b7f2b0d85b005c4147f528390e1a1a24c7aaf35974231338802e2a50d26810ac5a0f4e211611a53c741e80014c6808e4089838802e319, 0x47b885e092dcd4ff360e900e89c67a78244878824000ab8b8936d06e920121d3a2713cf10902401714321c34a1519a424747882401710513404090e1fce21b90a4cfc8f710685ea3, 0x49f9c6a5012c95e6d4321c7a1a0423534ac5a078b2ea7b844d2c2010001571010d012e3529f10e828c866341a44a0c3f352fcd881376ab3e05382401272584a024000ab88d00521, 0x1b08c6a0fc52fc700a0001ca28f340801e6545808df21352f176641b0d460735cc1ce4090001d7c235e0086e5a2e30404008c0080400055c4127e011acbe5d89844c68101002e20a, 0x16040a28f340ed7c5733824140207bf1ca0303090e90a5e951a02f5e0cc563542adc120003af91e65011bdc9215e0cdfcd02e808000733824a2be2ba3cd00b25c84dc035e2edcace, 0x30000c0f0300040fc72818e8ac6695066d0030000e7e30a3d7c65082b17878059bc5e6c05040000732a3cfcbe1b08d7a6f720d6423019828d4645b9cce50708001fcd02e8280007, 0x80000ebe3bbb5def2049f91e610319cbc81090d8464b3caf418031a95252ad5cb416a3354b6472030001cfc6147af8eeed77bc82006408d8462b5e831182894b20d2fe818cc88cd, 0x58000e0901b71b43166af8eeed77bc8c210611782e045797478653a8a052bb5c0b8e40b82078848d058000e0901b71b43166984964a1723576211aa3154b72305c00602a4a55e69, 0x9803000212a9bc320003b34c90a14b94420c460a988f52703000071e194ea1114c41f8e5862d842aa64a3064456685c00075f1dddaef7900db86108309b40918b341611041955e7d, 0x76bbde4036e18420c26d3b8120b0b9f55e0c0d02022cd0c050740b0001c06dc30af812da3bbb5def20830816173eabcbc042584c1873673f0521979a36532a1ccae64ab964b6632e, 0x3282808dc77050063f2993da4dfa19987241281a41d45c5ad8160057828a60a00020a2af299acba1132820000704af8eeed77bc806dc30841840b662b0220832abcfa030001d7c77, 0x7b20c1a0070bb2371c8f02ec920b6a48a56106002e36c05801b8ee048219a180a028220d8782800dc7702410cd0a060345101b85d86532028080b3ee38749f050001064288259a18, 0x385344cfe340801e8b3a3c4f273360157e91009120e010046002010000c120a2f10c4e0c3e8355e0a0001c4ee176030fb8e8d8101a69620dd6ab27b20c1a0013830fb0a84be4e4b2, 0xa10060003824060a3f23c4e680e90ce0743b5344cfe3c8042c4a45b001e010001c147e018244e433b23c3a70a6899fc681003c02ac3208cd4f7008000e0a3f00c1227219d91e1d, 0x399f8d0121003d8e8b02a4498448381400033712c1264851a5e6120788014000081c067a90b701009301a4d50a048000607009ea42085306920c2089958efb27060298b299741200, 0x181c10093f1a0dc0533819ca0207808000802b70a2605794ca8090001c0ac24794422af3294cba08000240a04028000e03021a91e040001c0ac2478202264028000207258241408, 0x50001007031a0c2c213898a60b685b45a0900019b8080001c060200814fc8f0ac84d0434089c6c495de286e355aab80c00011780a000380c0a08049fa4202139d9fcd0b51580400, 0x212c1800050240a06010041acc3eaec92351bac81600008107865239d44af65a82800090281008000482812000300404085794cd67d1e194187531b6998250b8a062bb17459a6b6, 0x3e9ddb4ed77bc8161e79ca6552b064b01c03000386eb66e8380003060081205030200207050381ada6602c5c1e728a4eeed77bc8207d12b11545c11375c8320600018050304c1c00, 0x403050044c01000041061018000407610080001041a004000081c06be010955483008000c0202004077dbf10ca6be5abd906625931c7c02000180a0901820140d]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 1581345 898720 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 390 40 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 898720 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,5,6],[3,4,6,0,1,5,2],[4,3,6,1,0,5,2]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 257392) = true := by decide
private def ptags_4 : List Nat := [0x5e4710005a4710005247101805c08b, 0x5a8710005e67100056671000526710, 0x5e4810005a481000524810005aa710, 0x5a8810005e68100056681000526810, 0x5e4910005a491000524910005aa810, 0x5a8910005e69100056691000526910, 0x5a261800562618005a9210005aa910, 0x5e4618005a461800524618005e2618, 0x5a8618005e66180056661800526618, 0x5e2818005a281800562818005aa618, 0x526818005e4818005a481800524818, 0x5aa818005a8818005e681800566818, 0x524918005e2918005a291800562918, 0x5e691800566918005e4918005a4918, 0x5a9218005ab118005aa918005a8918, 0x524520005e2520005a252000562520, 0x56652000526520005e4520005a4520, 0x5e2720005a272000562720005a8520, 0x56672000526720005e472000524720, 0x5a292000562920005aa720005a8720, 0x526920005e4920005a4920005e2920, 0x562628005a9220005ab120005a8920, 0x5a462800524628005e2628005a2628, 0x5a86280056662800526628005e4628, 0x524828005e2828005a282800562828, 0x5aa828005a882800566828005a4828, 0x5a273000562730005a9228005ab128, 0x5e4730005a473000524730005e2730, 0x5aa730005a87300056673000526730, 0x5a9238005ab138005a9230005ab130, 0x5a9248005ab148005a9240005ab140, 0xb1062010a9062010910620108906201, 0xb1462010a946201089462010b906201, 0xa9882010a44620109c4620109446201, 0xb4c82010ac882010b9882010b188201, 0x9c4a2010944a2010bd882010bd48201, 0xad0a2010b4ca2010ac8a2010a44a201, 0xa44c20109c4c2010944c2010bd8a201, 0xb4c83010ac8830109ca22010ac8c201, 0xa1ca3010bd883010bd483010ad08301, 0xac8a3010b9ca3010b1ca3010a9ca301, 0x9c4e3010944e3010ad0a3010b4ca301, 0xad0e3010b4ce3010ac8e3010a44e301, 0x9ca23010bd8e3010bd4e3010bd0e301, 0xaa0c4010a20c4010920c4010bd68301, 0xb4cc4010ac8c4010ba0c4010b20c401, 0xbd8c4010bd4c4010bd0c4010ad0c401, 0xbd504010ad104010b4d04010ac90401, 0xa24e5010924e5010bd684010bd90401, 0xac8e5010ba4e5010b24e5010aa4e501, 0xbd4e5010bd0e5010ad0e5010b4ce501, 0xac925010a452501094525010bd8e501, 0xbd925010bd525010ad125010b4d2501, 0x925060108a506010bd6850109ca2501, 0x94506010b2506010aa506010a250601, 0xad106010ac906010a45060109c50601, 0xac926010a45260109c5260109452601, 0x9ca26010bd926010ad126010b4d2601, 0x9a507010925070108a507010bd68601, 0xba507010b2507010aa507010a250701, 0x9c907010a45070109c5070109450701, 0xbd507010ad107010b4d07010ac90701, 0xad127010b4d27010ac927010bd90701, 0xbd6870109ca27010bd927010bd52701, 0x9ca28010ad128010b4d28010ac92801, 0x40bd6890109ca29010bd68801, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0x12400000114000000c4000000b4, 0x174000001640000014c0000013c, 0x1ac000001a40000019c00000184, 0x55400000334000001d4000001c4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x674000005e4000005dc000005d4, 0x6c4000006bc0000069c00000684, 0x7ac000007940000078400000774, 0x80c000007f4000007e4000007cc, 0x89c00000894000008340000082c, 0x8c4000008bc000008ac000008a4, 0x904000008f4000008ec000008dc, 0x92c0000091c000009140000090c, 0xac400000abc00000ab400000994, 0xaf400000aec00000adc00000acc, 0xbd400000bc400000bb400000b04, 0xcd400000c1400000c0400000bec, 0xe0c00000df400000de400000cdc, 0xe6400000e5c00000e3c00000e24, 0xf3c00000f1c00000f0400000ef4, 0xf9c00000f7c00000f6400000f54, 0xfa4]
private def c_4_0 : List Nat := [0xba800fb1bba000fb1ab9800fb52a9001d51fb9000d7705a2202371001f48d70005b8b0885a046de003e8f6dc009249660829a422623391cce64003ecca46003ec9a10008448cfa7d, 0x36af2ec00188edfb54aa802a2334fd50007d28d44005a992f29e003e8fe640051b1e656f665c69aea8e0cee918b9c654600a6c224b4ea7dc9d5518c54a3354b9d56e975750023b1e, 0xb9cc263188ca8c0158ab89cc5546a34cf731001f6b330001f6b523002d512a3a7c924b30414d21131b8c8e6755bbabaf1510e9edcea3003f55c33bc002ecbc0ea795d70bb800fa48, 0xaaa858aa2630ea9e003e91eaa001f4c69aea8e4cee8c6b9cd29e093fa20374f002858a31a780231199a000fa5099800fa5698800fa3e1f00112b551dda114d75472b725ba48e9f6f, 0x518fa9edb99baaaa5851160003ea7a10b14d75472b77491dce6134ac09eaf4f000fa6355631b4d658ad16000a1628eab40036b34b5325d9b4015936aecda003e922b2001f5be9f71, 0x8c466e7748e4fef742a450e8f45be0026a96a55ec00855380ef400348f8b2d62d4c9785a001f48e50635e4012492d3e116f944a6552db8de0007d965c4007d93dbc012497a3e9e00, 0xa6c224b188cdcee91c34a62fd7c313bdb77f301cd958000024e888bf8010e980f5f8014d844963119b9dd238b042a9ef41a77a1d306205df2086e163cefa00755361125a754ea550, 0x4b60665516b34cd4920b60b08ef7de0c0cfb0006924096460cdedbc200020f7799e7060004015f782000f9001a34b093e205b22976bc1583cb90449189df025f020e8162a3f30200, 0x7785420d9c30029b0892c623373ba47138a9438693496029b9ff850007842e84e00302a84e1309800755361125b76018b81001f49f800053611258c466e7748e0f9006975600349a, 0x42c30010c3143a210c004229b4e75495f77da842ea459a9b6cc4fb001f6130abe8029b08928f900698c466e7748e5f5f64cc2a60349a4b61b0eef6de10b8fb0018820dec38001182, 0x7dc96df2894a083680bb068fd5463b9c841d4f8cc0065354c4d0416b2c8bae7a88cd769e0d86c007d239418c68329057a6800194b8755937c82800d0453299000f8c50c4055afa1a, 0x924950491b78cd3328344a4363300202ec1a08268d06b0401704af7f2ac706800311401e1a360d6006ce194100658d0d6d874974d0007dc324925b7ca2532ab8cb69e99198cc0124, 0x924950578845bc386a364a123294cbbe667b405520e1819801465892496f108b7ca2537999b6c361b001a8ca5a924950433845bc383b944a43776bbd458ee721175641b003ecca6a, 0x3d8c7005a4f2ec3a1c001f47e516a168001b199629b0892c72e9739a07144847556e4730ac55cea596d024c2264187000c577184b2000d8ccea6c513183917411b6dd70ad1600059, 0x1f4961082a05f61b0f88c4adf28af4aebf7119cbac34f2c104d563899f99f64090cc007db1160007db00cc001b0e4fc3a000dcd438000d87036003a8ccb108a6baa3925ba5ce681c, 0x2f1b400c04f26d7a2b34000381b415f4770d2c43e251132802269b2c000381d0dcc47c3392a0a6708bed01df0d3cc3e231220b098057142f6267e408306600acd45fc4100074361c, 0x6819ec5500070363a83b5cb30bbeb8cf261691d46ab0428b532147b25d1a063a8002881450d846b04c80036e16816cea000e06dd4d7329fd36681a8f0c2e183298b6d00b0652e93, 0x2a800fb6721000373119b1945337535caac2acb366465291099c330006c66c699b5dd4a29895cca55995659a550006c393119a898d337535cae652ab8cda3a2c9d57b033d029348b, 0x6dc6390c055128c3a950ea004eae44a75005bab570368018cef31154001d0d870672541422814113ad5de32b2d12cd452151ad149b4decaa76b5b8ed87cb6c19341521000fb6a, 0x1ab8d0a1a449d848e829a74fe9b501a5465f49b240a065614c016e30ad146005329080a00007036e81aa14f83a12c1d6e534c94c001b0e3860c753b2d512100d061da85370a9d675, 0x6001d701021e4c2f96818cb8cd5c800f81483ac8000a062c8180060c14f2b200030348e06000381b42a586a1f5a9e4550153002b275500026551639d4001c0d908ab0bbe8ccea7c, 0x74381b85df5af42a450e8f4529800381b2142efb34b9dd06655063aaea7b901654d210d48912351e07dc8a9741c804ff0600036422ac2efa333694cf6a0530681889472c9b0b9, 0x11a7844000e0385a86170003a1b0e25e8086368896c9e17088001b0e1b4fe9e102c960c0118392e6d00070366d592041e864b888da00100b960b20006d82c01827c40b0110b5ba6d, 0x6f3ccec6e44a9f0ac400074361c1135f0140415b98b70471b56085538693087370b1e6b9002051420368003b40112e4da8a5b03c44005a2201cb900074381ba02192e225a221762e, 0x85df434893b07dbcb00541044c7ac9d572000e87037404135c456ec0316e0b963aa10cb02601d937e100f00aad1100114b607b24001d0e501882c43aa41a9a01029e2c7000743740, 0xa021504d74b2896b87212813ebc10108001d0e06a808565e1484000d870664285df418d729ded72850fad455041128196c706000381da02c10ca802aa5e60d14c1196000d94ef6d7, 0xac830001c0d908660c400692c9a511a4aa620c2d4ec5c71b65247b06965ec06678003a1c0d8cc18800d25934a2a0208d2423b171bd8749035de197b3140c4200074381b19831001a, 0xe06c19258455466b53ba0834084b402b2c11427c843b678003e6f55108001c064961077aaa08f2274002020f719800381b1983144800d25884cf92a091f082e2d4f210828a13eaf, 0x87d8623628958cb0522bc1ac8c24d1202cd023801dc797ec015c287c9e1f4aa1b3400124411b1829e141b0007d5ac924b264112200ae143c1f251361e0e6aa4c0d810e140108d800, 0x4142283553b8cd6acf400ec84472c5ef0149a251a8a33001f67f40771e56ad02430450814fac478aa022692c07079bdec58001f649259349e508284c28fe6c23bbca15e94d7e1b60, 0x4f30a6aa1349fddedb009858068319b0926f8025806044aa54010bbecd67ea134d09af43a2d1e917b211bcec845537930200d2d9149a36004570400801eaaa159b0001d0e06c1925, 0x5ad158201a3a8a917b3b07d30aa42869a0b14a800faa134a12007866b187e503db0912fd24a6c6c2b0fb61a0004f308feee601a0326c2ba1092b18033c013544a3808854b07d6200, 0x8da84d2cf30bb8f71fba92200ae7c334f06c1f800fa9585df66b3f509a684d7a1940f651a2ad60efda39f290fabd928de9b5107d9e003ec2efb359fa84d27f4f2559e61a135e8650, 0x11ba002000da787e013c804014d54a1cf04d043fc96054612c001b508fedc95001f6177d9ac62331a8da84d2951fbbcb4d78f986ea48802b9f078360fc007d4a8fe177d9ac62331a, 0x6834800ee9aa2578196333dea7001a59a000058ad0acf004d492ac7b8bd448c37a58920040288068c0027984c600b6cf211be22440574d804001b6142efa4b4f00412841e29d606f, 0xa45e40411693715cd2003b9a47b803e18c6c3c370013542225b2aa42d28ecde4c0bc04ac010003e2a6e364010bbea84d261694015cf8319b19a786c000fa7f243093cc0341b0ae49, 0x6ca2402000da8510b4612ed3cd8779e4228044b6560a411971d0230006c127740224963c53ac0de2374360001b442d18c5a5d804ee3f69004010bbecd67ea1349fdb1426bd0e8b47, 0x4e80265512d34cd2bb0006e177dc02d11001118ba04754e8f84600088c1009d002d1103008a10ea000e0586e861180036885a42efa011f1a447323ab5ab26a7da90789d25bbcf211, 0x1680040b667c105a0f430b4001a043c1b68bc1825e0006115d3ebc103c0007d423614408281ec309f6e3f040745e39c0084733a430202d27db8003e968a218839edb000441d53a3e, 0x4d58c2d6d9d8dede4c29de21f14a11520816801847516b01168d12a26f43c152a5ea7816801097a4fb3c40f55e1bd1a002b9357af73d22c00c218210228dbd0b53e574580c16f1, 0x281ee0eb53e1bdf42d001f69b2692c62331a8dc72eb724228af42d2c9edb67637a61fe080d401340740a28402d001f69b2692c62331a8dc72eb724228af42d2827d6ac1378ade22d, 0xa6c224a84515ea3119b9dd23975b95f810a90f39db0f0bfe0c5a3f16800fa8451536f52692c62331a8dc72fc08badcb062d1e93d8a2d001f69b2692c62331a8dc72eb72510b4b451, 0xaa96984575b8b43e6f538d0014d844963119b9dd23975b90b6dd801a3145a003ed3508a2bd49a4b188cc6a371cbf021521ebadc89c4f6e1d16a1076bcc30343c96a0b014f8ac6800, 0x9a5cee9756d259c97c3cc81832131c89a6360a20428000d88d76da85df510011a0b93abe6dbbe043d00800381b61151cd073b1cd2ce47e052fe8e1e80036236d0053aef6dc2efa3e, 0x6608c01703bad1de790a000370bbe88db4bb00cc6dcc5b80505c01000b98cef7d8c10611449703ea417000382e6da257811bd20c40304f8b8007637ba54e1f1027c5c000e06e177d, 0x1bb8860987184824000e1d842894386860000e06efc203b22420087b88000e970080209f4487c40000e06dd4db779d8ee9871ba542c50907c409f1700038b0428dc2506090026559, 0x170b8001b58a005c001f5558c200006c02ea6ba8c282310048f3315a048001b00ba9ae1451b6dde7637d55d2c809176b2cc10000381b00b5dd50bbe8b8f2625a3698d70508816085, 0xbecd2e7745aa0024773a3aaea01901ee42a69107c6ae40a000b2951d094021200070370bbe805d4d751850461274259c2202aa645c63609e5bf053d00400d6663505c6a640b80003, 0xb7248b80f0006d6b0bbe96600121756460c107a7de82b0780192b207a041e00ac81cda30003a85afb3d8b8001b85df6aa3e548b4782300052aa3e7521266016d9d0241400070370b, 0x128042000061deaa12079e4281f7ba2420100055410804487c28000e06c660f311e6177d06210340808259ee2d3b848001b0e0ce177d0605034084d2590a235a9bc1e1f3bdfc122d, 0x8f5c942693f968a2503dc1dfaee3e1e422fa4222494d94d88c001c0d8481e3306554ee59082583489118e84a010800036d250db846000d870660c3b966aa1285df420850d224843a, 0x688582eee7e9e41c0779008005726a6d583c16800fb0bbecd67ea134940f6ee3cd080543a45168e02001fc22ee0cb19849e601a0d8788015c92d008800fad285df66b188cc6a371d, 0xbe8f054a93c3adfe35028052e7201000361c75188f30bbe967027b5a16804c21292d16891e5e804003ec2efb358c466351b509a4fed28ec7ae423610450802630b5128e213a0be93, 0x6b832974c0503d884b988fa66c22d040001b0f0a5bc0f00074380265d001885539e152f3050b2080e00070363385df66973ba041d57590484048591008001c0d830660f09040050b, 0x4003c001d0e06c040c07556808229dedaea011376080f58214420a6f028001d0e06c05404114ef6cb0704152f3078b2080e00070209a061e00aff080003a1c0d83804cba0208a77b, 0x820281e9a42850da058001cf4ec76854040008015ed55042d5001f028002159183d9d9553b85582fc089ec200015a7c3e2a6d8440100569dc56f9080003a1c0603aaa02a020834b9, 0x414d2e774755d643200500038020286d0e826b94ef77e58085ba2c038fa67796329de678038003653bdb5d8e225001c00020d871300500074361c06009af404114ef60eaa9dd4022, 0x503112b5059e4c40e2aa88721317badda6e0500006777a8380002028703685910290eb010a5d05311f556f22051388720c6115d36378385c708106002aa3e995659a0c000703607, 0xe0190e0a1e2013877bf930180002808e66930329280904800381b028090e0a1e2013886bf2580e822aa89561334989c2b53d980b2940301800020e06c0a0743a09608510c89d076, 0x544cce2013917d940100014041b0e02afc967421d383c03a000c0304ad4f20b6f839ea7254018001b010700a06438287880bf3a13807411cc12a52f1ac520c653dcc209000143602, 0x828055598a888ac2acabc50f93c99d7e0c00018041c4880800010ed00140003c201200030724a0700018370b03000037d0300038020d8150487055f8789c740187ca252d54bcea, 0xaeca6575c9fc36594187cba8911a2c4a8d13a49f8352fa5245305b088027c9608000020a0ed041e0000828120698d54182732bbc1e0c0014a660e078000a020306dc2ce2d8380009, 0x3ec924b2693ca2532b964ba9ed7414da6f389ccea773c9e840b698719a900a20886034404d04966153c836040d001f434084b401ee5b2419174f538048007d924964d279420a130a, 0x214592c1a08aa8f100240111c040044e291508800fb2492c9a4f284157a532b6bd7e6d2cb04de5d619c53ec5393558e753b9e4f4205b71a601a275a87d546f631f2c9064d0542000, 0xa0354f244332f808003e9a9dc109220a130a92c9a7f0da043cf3115ac4808982dc592c1155230483256318f004003ba7f403cad542044028834084d3f02a1868c08cc04001f464c6, 0x9701c0007030725007000240f6f03800020206018083b1883408000d818040404010000a008301206239e44e08aca7d8028040015cf814020007d924964c462b0409eee50a0a7e04, 0x60141e1c0d818020a021dc0e2777ad46476a25ee8b49a30100009030280a0c01012e0073f9dd00a20c980d4ef6a9e4ce5e5fae08607000040e020481836043b8ec62a2959aae34f, 0x8834046709000200c5a844000d01014c0100003c1aa2068001a0c0283c381b03004142777ad46476a25ee8b49a303c0008049dc1a000201c100005004360906071dc581301c0009, 0x8080a0c0e018140e19200f6762dad51e7905c04240006818388f06800220501178220006819aa1100034046a0680024110240c08000902022bf04000220a3c844000804dc01000, 0x9004bce83b16d12b55c23d86790590c070120e018401000700c0204804240e6aa40d4c6689dc0f800b0c4fe0100004381b02818040c04838647b093a12c5e6a9a9448c3bbe82400, 0x2008010115002000883020b8010002201083940200068040413008001e0c40008001b02830380605008120e]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 746529 257392 autsM_0 autsA_1 autsB_4 specs_4 [] 9 9 511 63 343 44 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 257392 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_1 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,6,5],[0,3,4,2,1,6,5],[0,4,3,1,2,6,5],[0,4,3,2,1,6,5]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1303984) = true := by decide
private def ptags_5 : List Nat := [0x5e47100056471000524710005e2710, 0x5aa710005a8710005e671000566710, 0x56481000524810005e2810005ec710, 0x5e68100056681000526810005e4810, 0x5e2910005ec810005aa810005a8810, 0x526910005e49100056491000524910, 0x5aa910005a8910005e691000566910, 0x524618005e2618005a2618005ec910, 0x56661800526618005e461800564618, 0x5ec618005aa618005a8618005e6618, 0x56481800524818005e2818005a2818, 0x5e68180056681800526818005e4818, 0x5a2918005ec818005aa818005a8818, 0x5e49180056491800524918005e2918, 0x5a8918005e69180056691800526918, 0x5a2520005ed118005ec918005aa918, 0x566520005e452000564520005e2520, 0x5a2720005aa520005a8520005e6520, 0x5e2920005a2920005e4720005e2720, 0x5a8920005e6920005e492000564920, 0x5e2628005a2628005ed120005aa920, 0x566628005e46280056462800524628, 0x5ec628005aa628005a8628005e6628, 0x5e482800524828005e2828005a2828, 0x5aa828005a8828005e682800526828, 0x5e2730005a2730005ed128005ec828, 0x5a8730005e673000566730005e4730, 0x5ed138005ed130005ec730005aa730, 0x990620108906201005ed148005ed140, 0xb9062010b1062010a9062010a106201, 0xb9462010b1462010914620108946201, 0xac462010a44620109c4620109446201, 0x9988201091882010b4c62010b486201, 0x9c4a2010944a2010b9882010b188201, 0xb4ca2010b48a2010ac4a2010a44a201, 0x9c4c2010944c2010bd4a2010bd0a201, 0xb4cc2010b48c2010ac4c2010a44c201, 0xad2220109ca22010bd4c2010bd0c201, 0xbd083010b4c83010b4883010b4e4201, 0xa9ca301099ca301091ca3010bd48301, 0xbd4a3010bd0a3010b9ca3010b1ca301, 0xac4e3010a44e30109c4e3010944e301, 0xbd4e3010bd0e3010b4ce3010b48e301, 0xbd683010b4e43010ad2230109ca2301, 0xb20c4010aa0c4010a20c4010920c401, 0xb4904010bd4c4010b48c4010ba0c401, 0x8a4e5010bd684010b4e44010bd50401, 0xba4e5010b24e5010aa4e50109a4e501, 0xa45250109c525010b4ce5010b48e501, 0xbd125010b4d25010b4925010ac52501, 0xbd685010b4e45010ad225010bd52501, 0xa25060109a506010925060108a50601, 0x94506010ba506010b2506010aa50601, 0x9c52601094526010b49060109c50601, 0xb4d26010b4926010ac526010a452601, 0xad2260109ca26010bd526010bd12601, 0x925070108a507010bd686010b4e4601, 0xb2507010aa507010a25070109a50701, 0xa45070109c50701094507010ba50701, 0xbd107010b4d07010b4907010ac50701, 0xbd127010b4d27010b4927010bd50701, 0xb4e47010ad2270109ca27010bd52701, 0xa45280109c52801094528010bd68701, 0xbd528010b4d28010b4928010ac52801, 0xbd688010b4e48010ad2280109ca2801, 0xbd689010b4e49010ad2290109ca2901, 0x34000000240000000c00000004, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1b4000001a40000019c00000194, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x89c0000089400000774000005fc, 0x8c4000008bc000008ac000008a4, 0x904000008f4000008ec000008dc, 0x92c0000091c000009140000090c, 0x9a400000994000009440000093c, 0x9e4000009cc000009b4000009ac, 0xa4400000a2c00000a1c000009fc, 0xacc00000ac400000ab400000a54, 0xb0400000af400000aec00000adc, 0xbb400000b3400000b2c00000b14, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xcf400000cec00000ce400000cdc, 0xd2c00000d1400000d0c00000cfc, 0xd8400000d7c00000d6400000d44, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xf0c00000efc00000ef400000e64, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f84]
private def c_5_0 : List Nat := [0x2a349277b439940ab93222824050013484be450140a00bd05d0e972b869c2c72cdec00c66d95ef40072af420b537965b8bd00019caf3080256a93375e400720a25c35071a8e0fb78, 0x862fd8e8b2cb3c20835c83c10f13d001009210ae4004d8542d060084c6ce64d00019caf3081c16af63490800780ba5c3579510156a107f994e21345c04c0050005d2e1a47af5066f, 0x159fc56001603100bd001c80a863c0d4f50d3e9bc448f02800f4ad1c089b67a000ec4adc3d000e414bc25c350702909447a5a841fe7109c057a0500194c08b5e8012e573d21ca866, 0x1ca445c0b7f40422312e9ec16001c88da0390013622bd00136202b00014e4863c0d4f46f0703c002b112b476254833c600e8203c5e80070001c2e3f83800df12ab470ce16af6080b, 0x5e82e242e5a835fce45f04c7262332318c007f405c8ce3897472b56315d7c003e288083900150d0a217000fc7983a4016ae1d091a22e058005e2449031fd01090c8ba7b170020e23, 0x809c40a002ca42446f6836e4a5793b6c004d9234000a21c9c1e4cf001363ece004317cb52a1bc5ca21cbc9ec0935a517c0006bf9c8be098e4c466462f8001783868f30e879f8563b, 0x819802800603a4bc0a00436553ba803c02010000414e900800f0860f83c00058683c0a002683c1e00260d42878078000a720785e0e1a6320c6abe9ec75113c674819edb5a834c4fe, 0x26d55e40026d51b80000850e0be5a9a19edb0033c08f8031ad20cf0025d1e0634be19e00388d52e10033bd7c0002035dc35003a414c00a034e3030818910140025dd20a601c42087, 0x220016b51a90101a3593ca1f0e48084e520658a20c42f42208e833220ca043130a8c5e0018211c4242b29108001195546840018908940f2a50430220dc5e21688bc009d521108800, 0xabd5aa6dc794759d20913424a70342d45e97438400d0172bbcc013309dd42aa408b4883a1642204182fa245800300140351a90cc3c3442afc886119408c2001897d4661002754847, 0x742d10484001349682000a4baa14080009453a0009b44308009b492f8009b3f220009b1e1d0000a01abb6ea352a9d59b8f2163a5802f80840c488160001a60438bc000500b6ea352, 0x9e8aa78e938111be6b12aa81e003488952440020c0a01160ea79468ecfa8f0c2217e814a0a5068543309d12e067b2116a715f02562530f1ec5800692d104b10020e186f34a4c1281, 0x111be6b12aa888005a814020f3c8a162615f900ba851940822313f984004d2010000b1078140282428ca001c1ea00c200090c9003200448d02c00014028316218f00f1fcae192c, 0x16184f074308019e703a1a5ec0635a40e800679c11edf021adec7400014020f3cc3a1e2b5eba56a2c309c0d0df358954c61001a444a5340000a01079e61d0f15af5d2b5161848861, 0x9c4e5633a68b4810167ab44007e482012424690017ea1678f42c806880210de1e09d5ccf0021014c03315152cb3015da8aa00188b2d554800e82c420000a01079e61d0f15af5d2b5, 0x79e580660543a1e2b5e98554d16598a020d479f516b909ac5a8bf508719ed100021f20736245a800028041e79054ae5d2f98cce68c03343a1e2b5e985546080b5020624ba326e13, 0x14020f3cc3a1e2b5e98554c033344e4bf50a099eb14284ce400678f55c3c133759e0026c361d0f88446244833ad10a72209516a86099c8004d51300e44c3d2d50c13390000a01, 0x9d9cc835e68998bce3ac3aeb462530c0f009082306000aed71a200384ece6414f2d50c5e4ca78007003025320406ba93200384ece6412a1acdce1481a4ae064f1e0449e00424e673, 0x2a2d19a4b25802a0064b8101b0177188268c460009a4118199f0c2532d50c5e31011df01099811673001c2767320a79ec305a950d2a66fa3d3e25021e060002a1a4b2df530013c70, 0xcb25bc56348000a01079e4e43030ac4e2134292c808219afce0997b3ac72104b8e400773d90096002699860413992d6a5435b7cd257608c0004d3999860bf50904bc8c3c2185033, 0x4ba3c841902000080d0b390080064b78b67300004f30e878ad7aaa5f9c22469020354af672019a41639c20fe36348002c15841cc00013cc3a1e2b5eafce112048c12e8f3ea2c84b9, 0x810d4008f3e888600030814020f3cc3a1e2b5eaa8e4301c8119e4b098254235299cd1e7d0e2e40c00009e4610e878ad7aaa3494ce604691080c102584c12ef020010092139080004, 0x600b0f0301a900727284184367f46a44785a222c4e00838849da7b001a438720005a0e0b0c9a40085258a07200028041e798743c56bd03218ccc016100c29847248b6b1429c4c811, 0x370a1427b00018f086308cc50b12a0005854600b000063c218c2050083cf30e878ad7a403330058301a8e4e47b412c5d06e1a80066122239c108200014020f3cc3a1e2b5e8190c66, 0x50c3a1e2b5e8190c2c052600e7818185627108bb1cc700d855817a180006a063c218c2050083cf230391ec14c07aaa410cb50980ae33143581400028041e06431e060721a98504b1, 0x819800a2e1e41ebf508d060006a261240736be41e00269041400269300c00269480a00028041e798743c56bd032186a2c2a12d420a4c2480e30371b5f20100014020f3c9509635, 0x8d6763a8eac498522fd2a9681a6130004da344a8f118743e2052000d6763a8e8280a74861f106686fad8d64a7c130000137ca860353a1b8751d051f05044180009a491a800df2a, 0x253a5807105196a1513cc76a43a6748244d092930ae87938c0000570ad8b243659300030008146b3b1d474144c049f0a90c419a1beb635929ec4a004ec751d2907cbf4ca552ca800, 0x6002a391d1d33a40791834c0ab13884ccb51a9489a1252518087013122098b62a170a8008e2252a552e0000e547a31c36540001c30f42a0017ea11a130011c43c9c94000081860b1, 0x8e8e8a85c07931d0610dc21e81c4516d2c2f81bb820024b808011c8e8e81ee86034d12982d0712af517c0ddc1001a5cc2003383c1e000082a391d1d1e4e265a8932a4672e0000206, 0x6995098b13884cf833508be041131a349800008086b3b1d47414300317098a16793000730e26036c86e968b8005fba0ba1317c082263469500012322385e000081860d36002a3879, 0x81860d3010d6763a8e82898093e17162612917e954b1553004009d985ee0836a48c200039b12261004ece25c092600e1176170013b813b422084c1700001010d6763a8e8280c30, 0x209258041000040a02429dc0c3a8e829806e18431064c363884e6d541300001028090a777ba9cda2670130003a8e8040a02429dca41e2fd32954b18000020501214ef0d950781200, 0x28090a77030e5a6cf19ba07200048040a02429dc0c1e181e48230000040a02429dc0c4c38104ce791f925c06c132ac92000081404770313082791f9c10a2736ab09200269048200, 0x95818692c740a40200180249201028090a77031e61c0a87b0056bd1c9f098847033c4ebf5216c0c000081404774289812798743c56bd0302980493e28d085a67afc9800049e49201, 0x13a58014301e17043248009a4824000021e1f8e44cb0138f5b439000043c3f6cb807827580e4004db58d0004db48c000010159812000080adc0600006ca02000040a023b8249230, 0x8ec31074aa5d3e9b4e1c8000c0901005076f1f87acf0c14da23a30675aa403491db1a126250e5d0702412544433c1152e8f0d15d86ff5a9883c000bdb48a000090d744527b0c8600, 0x5f130e1148b14801128ac4c980001005c64506a5c34107d924000db2034004da8562b2cdadd8da362afd86c0450000872791a829443a0000802798743c56bda344873482f8e4003a, 0x379156a0d4b86820fb0680004013c998150e878ad7b172f1316a522bb2cb2906c068a400010051ed70b94800020f0e8f0798743c56bd422d4a4cf020100001011e61d0f15af49317, 0x432d41a3e24b192e7d080b41a003884206100000408285a8cd0c1e1cb6d9ecd7419c1a00008083c393cc3a1e2b5e8e8f004511981adb74b35546767afc080001004f20a3c1499ae3, 0x3c8e4080d20840840b4b9f471050cb6a0c270c2b922260200002020f04084043c8e41a411f1a5b50613ab84c910ac1416180580004040f1e4720d208f8a6675f8400002020a03c79, 0x1010f2392582ce00f05800040105b34087925a84cc5d7403438984906cb6d96616816000080816cd3c811425d7419896da8316c36cc489681a00010e4f2042999d420b00008021e, 0x6a86ded948b80365b74228e21208c102000008101aa13b92c0a0f2316964bb3191dd0c52883c0001021dc0a4b06a8588ca2396d76b328191d00f00024040bb3810e048079dc1a00, 0x161e81e0026dd01a0026dc416000202d060d5083e1853020000c09008081e0406a841767b7c7420ce2d48188ca44c84b61b493a0e21208c101e0003024020205d9e3ace904841e04, 0x7ec1038114c03400040300404405a176dee366dc01772b9836eb76331501eb5698e8202f82044c68d058002017bb840000200a5cfa1a1c4142000008080c04b7c3a1e2b5eb8d9a2e, 0x40ad00a786d8741600010041f060d8f0fe0f00008383d4003c00040080880665a174160f098bdfb020e045300b00004040403101685db7c3a1e2b5eb34cc0d17875a62c078000202, 0x300802bc8eb3a41213cdbc2e78430a888e90b800020203010f36f5e0146ab4749c42e000e84028000136c2835080000c04b78fc52b4029e1b61d0780008090302d42bf07dbc7f67, 0x5e4759d2090c8da126251e6de0f508502e1d0290d682f38c1022634483c000200869791d674824278430895e3b12b603a00030040479b7af23ace90486572d984c6653547cd83400, 0x9048646d093128340b42ba17e0f6511cc8565983c000200af23ace9048646d093128344631955640f000080c0b3cdbc1ee85f9c42f0432049140b0000822634485c000600810040b, 0xb415ae19161f9ba230b800080205a140a790785d423f0d1447a9d0780004015e4759d2090c8da126250698ada2b06800010285d764728b142e0000918a0c40b800080200af23ace, 0x82864fc94129616e1d0000808010782c9685029017ebb284187a9d1fc3a1e2b5e8f8acb71615db2c82a8740004008081e0b25a140a405faeca1061ea747f0e878ad7aae1f1d9c293, 0x830f53a3f1f2b82e033e88840dd01800020405a141e405f92c0abb284187a1d501d82c0382be1c81906251666a0180002020205c160f25a140a405faeca1061ea747e760eb2d1616, 0x283c96405f80ca3061e140ea9c1f8f95c0c0ac14307e4a09448de0180002020202c1e4b429017e0328c187805282707eae1f1f5262210b78180002004040b4283c80bf258157650, 0x603c16050780016045a02c0008019c01e00058110a0c000200648058000e39040000c0901812df67381216885388140e00018080a9804049e2050000c0e11780140001010101685, 0xa800060400808724842ad15a3b828549c7f4c268621282054000302008030e878ad7a39242d0e2cd22932c91816c66341d000110ab45aa1826170000c084842ad082d34304c2c00, 0x480c0802008682b6fb3da0e0480b0c16817b50a41434515b2da38272680c000186872480b05c2a150005474150000c0801010e490855a06a0c1d0a8e20a3b279f93618191fe0831, 0x4c06c22fc0300006040080a0c1a030261c39879c0902b5a2157a0a0eba41c7a2606e2e98068480c000181002020d018123924214742e3c334201463028000941d9e181f170240006, 0xc2b92220020000e03018000403021e47270242d10a060b8e83a05018000403008e4e079030e85c7851334205203000060401004f30e878ad7a3924215687003075d20e3d1303917, 0xb0b00800030157a06000180a2b030000c0203c3c0c000380a1c060001c0479028000607020100002009f51e04828155c201b3640800008dc42da0280002023ea3d72970cb6a0c21, 0x202019e002000782c18130180002071d008000f020080203168e1f4010003c1671018000607011f40400040100a06]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 746529 1303984 autsM_0 autsA_1 autsB_5 specs_5 [] 9 9 511 63 304 43 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1303984 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_1 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 1166112) = true := by decide
private def ptags_6 : List Nat := [0x1801738b1001b38b0c01b28b1002d18b, 0x526710005e4710005a47101401748b, 0x5e2810005aa7100056871000566710, 0x56681000526810005e4810005a4810, 0x5e4910005a4910005aa81000568810, 0x5aa910005689100056691000526910, 0x5a4618005e261800569310005ed210, 0x5686180056661800526618005e4618, 0x526818005e4818005e2818005aa618, 0x5e2918005aa8180056881800566818, 0x56691800526918005e4918005a4918, 0x569318005ed218005aa91800568918, 0x526520005e4520005a4520005e2520, 0x5ec520005aa5200056852000566520, 0x56672000526720005a4720005e2720, 0x5a4920005e2920005aa72000568720, 0x5689200056692000526920005e4920, 0x569320005ed220005ec920005aa920, 0x526628005e4628005a4628005e2628, 0x5ec628005aa6280056862800566628, 0x526828005e4828005a4828005e2828, 0x5ed228005aa8280056882800566828, 0x526730005e4730005e273000569328, 0x5ec730005aa7300056873000566730, 0x569338005ed23800569330005ed230, 0x569348005ed24800569340005ed240, 0xb9062010b1062010a90620108906201, 0xb9462010b1462010a94620108946201, 0xbcc62010b4462010ac462010a446201, 0xb1882010a9882010a1882010bd06201, 0x9c4a2010bd082010bcc82010b988201, 0xbcca2010b44a2010ac4a2010a44a201, 0xa44c20109c4c2010bd4a2010bd0a201, 0xbd0c2010bccc2010b44c2010ac4c201, 0xaca22010a4a220109ca22010bd4c201, 0xa48830109c883010b5222010b4e2201, 0xbd483010bd083010bcc83010ac88301, 0xbcca3010b4ca3010b9ca301091ca301, 0xac4e3010bd4a3010bd0a3010b50a301, 0xac8e3010a48e30109c8e3010b44e301, 0x9ca23010bd4e3010bd0e3010bcce301, 0xb5223010b4e23010aca23010a4a2301, 0xaa0c4010a20c40109a0c4010920c401, 0xbd0c4010bccc4010ba0c4010b20c401, 0xac904010a49040109c904010bd4c401, 0xbd104010b5104010bcd04010b4d0401, 0xaa4e5010a24e50109a4e5010bd50401, 0xac8e50109c8e5010ba4e5010b24e501, 0xbd0e5010b50e5010bcce5010b4ce501, 0xac925010b4525010ac525010bd4e501, 0xbd525010bd125010b5125010bcd2501, 0xb4e25010aca25010a4a250109ca2501, 0xb2506010aa50601092506010b522501, 0xac906010a49060109c906010ba50601, 0xbd106010b5106010bcd06010b4d0601, 0xb4d26010b4526010ac526010bd50601, 0xbd526010bd126010b5126010bcd2601, 0xb4e26010aca26010a4a260109ca2601, 0xa2507010925070108a507010b522601, 0xb4507010ba507010b2507010aa50701, 0xb4d07010ac907010a49070109c90701, 0xbd507010bd107010b5107010bcd0701, 0xb5127010bcd27010b4d27010ac92701, 0xaca27010a4a270109ca27010bd52701, 0xb5128010b4d28010ac928010b452801, 0xa4a280109ca28010bd528010bd12801, 0x9ca29010b5228010b4e28010aca2801, 0xb5229010b4e29010aca29010a4a2901, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x9c00000094000000840000006c, 0xc4000000bc000000b4000000a4, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x1f4000001dc000001c4000001ac, 0x564000005540000033400000204, 0x59c00000594000005740000056c, 0x5ec000005d4000005bc000005a4, 0x89c0000089400000774000005fc, 0xbb400000abc00000ab400000994, 0xd0c00000cfc00000ce400000cd4, 0xef400000dec00000de400000dd4, 0xefc]
private def c_6_0 : List Nat := [0x160f978371b329180006229160045a31141a450024933a2524182899089aa0c001a625130dc526400a4d067d3306444925a4b0300069573547f1100446646934802893306144e00c, 0x348fe9c00348c49144298cde6b23351000c0670da88004581a000034830628d471fc1e385abfc006918bf800691c98d9463003f9ff0032328008b063b8906c490651a8e07c0d6a15, 0x72b94008d4706aa200522954c30528024b26a8001dc487f3fe01445ad3cb0cf670da88007712118634b3f9ff00a22d69e5867b386c8c00341a254a7801fc631c0f98f44a73be8800, 0x1ebd584b91a040f50e003090009868021a5961200121a7c1ee18107bad8763b00311021a051e900f82ac31eab81dc3400112b2061800143543a1b72b9c010c86c38d0e600399ce62, 0x1a6228aa8865cf2536c987727940ec00690eb9652492d2f8763f1d80076c55cb11020a1d80076c586c3aa4b92a2d9ea3c5c8021c3b62844cc7b5b3d4680940548003b62ae1ee64, 0xe800188b349caa219529b45e1d3c8c446395f0a87ee60e8001872a8a75380b11800d20c36d424f2852875cb29249697c2a7334950230e8001911992945e3b539c9500053aa060a7, 0x119b0328e469b52c73571441d078403ce600399b45e494b1cc008b062943aa71788cd81972a18387200030d28b528754e2f368c52c701c81d9423000311669369caa2190e9b0e031, 0x3c050c89c64b85f43e561883e4d712c124cc1a0b5349c001a4188b528754e2f119b0e46da849e5129399695c0e03bcdd6140ca391a157197958d31610d249c000311672528754e2f, 0x93ca2525a57038328e46a71e40f78bac52d413c24a2f30a175c0af0ab8d76202724d9834162613a00459a41823391b6a127944a4e65a572943aa7179b01c07758a5a82784945e619, 0x622d4a1d538bc466c3981ce46da849e51292d2b81ceb14caa561947234f0d413bce132c96cba5f304e3c81ef14eab07c3c5eac865314e000d20c45a943aa71788cd873039c8db50, 0xca351d51394a4e65a03ab81ceb14851381c109ddb0e413a76080f818b086920e8011669061c8db5093ca252732d2943aa71788cd80757039d6144e085c819a89dc5a4449a740069, 0x34104da726331ce64f4e37a709d000326e9c001a66c7300032687200076966d00032944100074442f0022c2829001a4823f730a0001d1408c00690622cdb5052c9e501d538bc466c, 0x1b13d02d344845a40034af87ee633c421e96150a176c4320f584901a8ad1ebb001a57c3f7319e210f4b0a850591b309203c15a3d7600412f14e0b5c8001951538003b32528021f10, 0x7436fa001e55cd2070bdc08e8383dce00062391c0006235c000458381c0045865a400463b9a84831d117c231439a030f880a8522f3423c609d52ae46cbb693e1330c10a253200, 0x73494003a73c3874007d3953261823a5d0ad179888ab66999a1c000ed020800064fd320036249a430702381eb65a83964407581c74a27a02074004581c0e006a23132e730be9ca8c, 0x234a12cfe7fca5de502391470d068d3cb2b26414c8c0056ad4a14f280011613948024f26651c80efe384a000a57d1c9ca99931860927568bdde4623000d23993800d33593000cf4e, 0x31ca24c46781c88e2f54118001da191c000ca11180048460ea4a466a91e4e63943c05e3a00230903a92af9fc385ad3cb0cf670d88e0092af9fc46228e1fae4a78f954f42e8e00125, 0x2cb09010d32054eef727175107642108368f551c44824001a576be1fb98cf1087d25142862204c80a0abd5847746955680d77350be470011891251c2f96afea79619ece1b0e00127, 0x28000703a241b146d21f3811cb50794000382439df4e587185a847000e88c38775112cbe11b9a030f880a8522f342e46c2440a802b00700e000695f0fdcc678843d2c2aa48a17647, 0x348ea263a00074d3121d000903a1c11cd892693811ca7079b96d0a5a8d86e0e2801cc6b27594452404d32e062b1c000187f318009038239b1a4e04703d6a3a539b86e36519407ac3, 0x3601d94d253a4ca063670dcb0ad5a9ac9e4a1a9d9305a572c01c016b004001d00804000c429d8006c03b29a48e7024c8e5a572c01c51758a5961564b846a1e49140003a8a11c001d, 0x2d2b81cf1798f00200061f8fc00231b1a4e04703e1407650e126012c958fe63239695cb007145e2f34c0f03caa008000eca6929c8c3756ad49e766996886ae5d03878f33f8021446, 0x671510a007d3953261823a5d0d4568bcc44577b784611000e08c0173be9ca6174ba0fed456989a4453b1eda6110080018863f8008c383624da407702394eca07804dc7e180988e92, 0x42c95a838088000211738e05f0a8099a9d095f14dfccd6715070007700422e71c3562228734413b0f150a5fc68482e4562447be06a566120102c4040e000e76aaf85efe8553cb0cd, 0x3f1651800008452cfe1c2150c542cc94fccf77a9c305319bf5640b1e3d10c00008452cfe6a2769cef77150b3033f33d4e0b298cd78b221a1800d1671610a0068334b0380000422e7, 0x18111268d00239c0083c1ac422779b60781c4927c6045000b88a6b170007515430008efe249e55cd228839c08e8383c2200008452c8636349c08e5383e148c2394492ae008007085, 0x75bc4b51914c685c452832c90440aaa9c8c9268b8006c4b01c6c592b2c126987987878af228011ce0079b12c0778821d62900a6d982e22a3580f313898de9f1946c5c001e0f924fc, 0xa327c0069a3a6c000ca2a34001100b811c0f171414a566a9945f07170029d258843c2a56004a12c50000448e2e572952c6c03969942e00239c00f0891d0d17009960e2f4b1b00eca, 0x1400536564027d64f51a8f18a9f000445cd238295ce8d2b2029c4136c9c181d17998a8f8622ec14824f801160d4d8003b4d0e800194c060014a475f3564e2fa4235d49b4fa34001d, 0x11451eaaa0d950bcdc0a001eef52a2a80071520ad5000088b9a47052a7d10e746d38826d938303a2f1400536b26d3d4c43c44b758b0c1e000222e691c14ae746d38826d938303a2f, 0x4e2597c23734e0ce9d6f850001117348e0a573a369c0c20874da2f93a7d023c33151f0805d850220034af9cc6787c40d14945051055105bb824d306c261ac64b0a8121a40aa22513, 0x8524e17739e55cd20701dc08e5398c1e7e7895c6e453c338944f6c05c00113949a4e012d394c25b74ba0fe626926ceceb094a5e6d305868f60a0bbf02e00220f5f81a001ca4c73, 0x590410e742609510a30502dec110006816bd94862041a0053a4ac70b800d8797d12dca110000422171c2151859538499e9b2c06816bd9486204010029d78f30c4017a1a00044e526, 0x939e4b4e54c98608e9740bcc4b83b120f4b60834c30446fc14462e00348222223bf8927908800708567964440069004b0117f0cce43842a324c599385dde53842cd521a179209612, 0x6a9585c0000b48227017294f28da7494184187c403a6d340be4ef76e0f08a89093b972542e309ea55088010eda08150005e313150e4e0aa048a0069bb4bc3c003482270009c82926, 0x729ce48c33850c67e9301c6e733c27094e554ce2733d2b1da76560022e7876001a67456000454e8e70004ac45282f91a2f2319cc7082914800cf66b38b26700231fc4500239c0ae, 0x7006102f2b1452c07758a46e782513db0a97215d6e022232c0400348080400088b8a47907006102f2b1452c0747381e40878b288e868bc6634b38d8f53cf350094ec00088b8a479, 0x3a39c0f2043c594474345e331a53808dc37251e064b38d8f53cf312808001153808dc2e291e41c01840bcac514b01d1ce079021e2a9191e0d6216c09c4ab7491206e00088b8a479, 0xf3915e43138002202379d85c523c838030817958a29603a39c0f2043c5d62923a9cf0405eb507cf3139b8aa9864855c4cb1b00d26e40f10d5e03000445c523c838030817958a296, 0x37a39c00117148f20e840bcac514b01de408758a4061c4f09de63d55a4c781e70abc8603000445c523c8041d0817958a29603a39c0f204279e2eb14a9c4a6e501547ac960aad265f, 0x758a5c2af218700055129b806003b0445c523c838030817958a29603a39c0f2043c594474345e331a7580807206b8706c9e13894f0a0200f97a02004723c3600361e65e0e0002202, 0x4b01dd6f21482004bf01a48903555a4cdccc16871964c00800228e700045c523c83a102f2b1452c077902004bf78a9c06f31eaad263c0f0700600088b8a47907006102f2b1452c07, 0x4619e4c735392d38d29c1b29c3377aa4a602003ea505a363280e020000404fa01a58e05a03b2802000100422a746124060000845ca7f30808001153a39c00117148f20e840bcac51, 0x2c89c00698944c9ec78a06d0e8831078010f881a1dcbd2bb4c9edf0da1d10620e000d31289d4514e609c3e20680caf18c0b8a3b8361243b75106208800e8751580c00fa012589272, 0x9920d087c3e9300c0038a914c300300115510cb98270f881a0060615355df06093b9a86001800d35145398271087aa0d019088700c0b4abb424d40f37836ae138c4b0c7030010081, 0x74ba0fe4b313482877561c0b61217b525218733e4460b66431ec64053d0061001000072499cfa83498886c925a4b00c0069455443203031b0e03f18bbe68399a80c0003888ec0c1b, 0x8909648f1280c00b34809822000126da8ee1093e009507b689a1f4b83c000412a5c1e00013811c2e01818cb0b8503c06008441e1266030005e9646144060000809ca99239860867, 0x1a9da4796ac4451255a4421e0c09150d0d45e275fd0c6e3dcb8c27a9541a0045830180005bb81a125a0300001011dcd403691e48a14282f9054e14495cc0c8843c541d17891f00f, 0x947e432291bae520c7e83ce8100b40c1e001d45832000111d5cd588c953adf0a000040101a9c0c0d17a59a4792899c66b4091602efd518601e740805a0613000945903078000202, 0x1a9da479030345e962899cb0171984c1818723edc25d0a00004e52399c1e796918cfe4a078000299820505e473949833188cc68cee59394118851c1606653539642f1b0d34a3a91, 0x80806a7691e40c0d17a58a26719ad02413058150e1004bd00a000083c041401a9da479030345e962899cb0171984c1818724a5d6a93949870850293142e3440ac14a2028000202, 0x231e40a000100d5c2e2326c08000080806a7691e40a9b04d385125734421e0c6a3ba026876a7600bc7f142182f15371ee544a97184f50200c00020280d4ed23cbbd7c537f0881200, 0x24a0f20775b4962943c35080b48d8440c620fb6d308f130d134060000c020401352507903bada478202d0528e70251c2d90a9984aec4f0200c00020180a000201408000100cca0e, 0x539f918b14a07c9a98048000202018101e0517ca0f20775b29a4b14a218a3178cc680c21041acde9527c6d80402fbb80c000080c0404941e5a4b14a084d66f191295208000080601, 0x3c81dd62958b85924d040000a0301010020617ca0f2d25399cfc630415cf0b419018000501808080117ca0f2d253a500c67461f8c6083c0c968096c894aa98030000203014a0f2d2, 0x8100a03010be507903bac52062882198d24738162940a8b1c6cb4c24840344982400010200c0a02031445f283c81dd62969239c0b104055c6cb2702000010200c0a02031445f28, 0x6013680400012080400010144402000200e4e030000404ae02000020302014042f94250f2b103bac520628821980970b24c41f71ac1242d1a2680200]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 666115 1166112 autsM_0 autsA_2 autsB_6 specs_6 [] 9 9 511 63 253 49 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1166112 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_2 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 1281952) = true := by decide
private def ptags_7 : List Nat := [0x526710005e4710005a471000564710, 0x56481000568710005e671000566710, 0x5e681000526810005e4810005a4810, 0x564910005e2910005ec81000568810, 0x56691000526910005e4910005a4910, 0x5ed210005ec91000568910005e6910, 0x564618005e2618005a261800569310, 0x56661800526618005e4618005a4618, 0x564818005e2818005a2818005e6618, 0x5e681800526818005e4818005a4818, 0x564918005e2918005a2918005ec818, 0x56691800526918005e4918005a4918, 0x569318005ed218005ed118005ec918, 0x5a452000564520005e2520005a2520, 0x568520005e652000566520005e4520, 0x56672000564720005e2720005a2720, 0x5a4920005e2920005a2920005e6720, 0x5ed120005ec92000566920005e4920, 0x5a462800564628005e2628005a2628, 0x5e66280056662800526628005e4628, 0x564828005e2828005a2828005ec628, 0x5e682800526828005e4828005a4828, 0x5a273000569328005ed228005ed128, 0x5e4730005a473000564730005e2730, 0x568730005e67300056673000526730, 0x5ed13800569330005ed230005ed130, 0x5ed240005ed14000569338005ed238, 0x569348005ed248005ed14800569340, 0xb9062010b1062010910620108906201, 0xb1462010a9462010914620108946201, 0xa44620109c46201094462010b946201, 0xbd062010b5062010b4c62010ac46201, 0xb18820109188201089882010b546201, 0xbd482010bd082010b4c82010b988201, 0xac4a2010a44a20109c4a2010944a201, 0x944c2010bd4a2010b54a2010b4ca201, 0xb54c2010ac4c2010a44c20109c4c201, 0xb4c83010a4a220109ca22010bd4c201, 0xb9ca3010b1ca301099ca301091ca301, 0x944e3010bd4a3010b54a3010bd0a301, 0xb4ce30109c8e3010ac4e30109c4e301, 0xa4a230109ca23010bd4e3010b54e301, 0xb20c4010aa0c40109a0c4010920c401, 0xb4d04010bd4c4010b54c4010ba0c401, 0xaa4e5010924e5010bd504010b550401, 0xac525010b4ce5010ba4e5010b24e501, 0xbd525010b5525010bd125010b4d2501, 0x925060108a506010a4a250109ca2501, 0xba506010b2506010aa5060109a50601, 0xac52601094526010bd506010ac50601, 0xb5526010b5126010b4d260109c92601, 0x8a507010a4a260109ca26010bd52601, 0xba507010b2507010aa5070109250701, 0xb5507010b4d07010a49070109c90701, 0xb5527010b51270109c927010bd50701, 0xac528010a4a270109ca27010bd52701, 0x9ca28010bd528010b4d280109c92801, 0x40a4a290109ca29010a4a2801, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0xa400000094000000840000006c, 0xe4000000cc000000c4000000bc, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x56c0000056400000554000001d4, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x774000005fc000005ec000005e4, 0x8ac000008a40000089c00000894, 0x8dc000008c4000008bc000008b4, 0x90c00000904000008f4000008ec, 0x9940000092c0000091c00000914, 0xcd400000bb400000abc00000ab4, 0xcfc00000cf400000cec00000ce4, 0xd4400000d2c00000d1400000d0c, 0xdd400000d8400000d7c00000d64, 0xf0c00000f0400000efc00000ef4, 0xf4400000f3c00000f3400000f1c, 0xf6400000f5c00000f5400000f4c, 0xf9c00000f8400000f7c00000f74, 0xfcc00000fbc00000fac00000fa4, 0xfd4]
private def c_7_0 : List Nat := [0x7a801e6f47abd001148f9747cad42828074ba653642005b350a71f000488b118a000e8850dc4400e9754e1d71985c6e1b1f8748223218949229258ad3820c85c12d70004624c974e, 0x473d400f50852c24188f9a0ba3e569ae989b4706896944700092355653001111b1e51e1b25a5696007ac7cde128892248ac6614896bb7a800b8495ac90005d1f2b50a53092f19a4b, 0x3c8d9ea00984bd1c00a1d12714574baa8d48a4d297140763b9e2f290bcde8f58f8c9328e7b0c8006f094446c483c8c8e60269ad4a432003a5d4ec773c5e4f32e8f95a850500d5299, 0x698b42273908016a9b16c200140a0c1801389cd0e88325fcb275409751df6fc47521fb32a4bfa67009a40a6b069b4226f097abd8ba3e56a141432002d9a84a1b0290af6000485c74, 0x1a1f420c8974c932016e0f4be02422e0004b5d94898c3990017eb89c1a242a7540d0fa10644b8c09925cbcded35a94a60005e14c9ac4978007c0330214c0006733ccf2e00420a435, 0xea788e0098070e0602f47cbedc2385c3aa50b80108ac0b94936313a1e46c17001c1b83523a6c627453054387b540bc8e001e97c04842f8014ea817cc000bf9c2e2611f37bd54ea8, 0x3b8012c970ca09261c3e9ddd2ea25bad1232004e12e967339c2613004e065065fc66851d4146d70e673b1ce0c8980702eb325cca5e472f278629f298d89aad18800a43556178004c, 0x4b25c3339743a5d53a8dab0d6c46a17464eb3b5394a001e91136721a8ca811b000c427389ca94e47a3bb0d58445280062139c25d2d391941a874416b0c4a77a2b91ca0b528027422, 0xda708a00619ae36e874ba8654076179dcb5789a1e51f799145cad4e12a3a004b25c327a3e87058cc8d80062139c2592e1937a94ea7a3e8c8382c66878ba4a4e2940031099bd4b38, 0x66ba800a5749d4f5241929400e874ba9d2004b25c32a544bae48a5001316a5c75d394a001884e70964b86672a58dba1d2ea9d474e47622bae9c720030cd6e8a01796a688f9155a4a, 0x9ce12c970c9e8fb451638048e47282c58002e126111b3d1c8003109ce12c970c9c8cca537ba9d22d3b13236eba70b4005c0d26e3600528c85b402e125362d002592e193d1f4382c, 0x7ebf827399f4027b029e410260009ce272e89d4edd33d164fdd62c003a271399d4ee7a1387cfa1d0b868b001389c8c4262d4820e8106a1d10e42c9d114de448fab0d0774d9782600, 0x3017e3eb5370c400c35610858007d1d4e2f590c7cd017004e058713a84d7e2d5c399cec7384c1901c0bacc96472f278669f298d89aad09800f42d16801203216802702c389d5f6fc, 0x6d0508c8622800e618429d0c621520c800fa3a9c42625330746435261cd6618302163e4312801f4753884cf09b0c1a10b1f218c800fa3a9c4265e160c5a225049e04a007d1d4e213, 0x6109866c66c884029820119b446002d5a652238002e256002184fa3884cd03e22a6d6a333a02806c631b696e7028139746e2280010ab613e8ea71290d4b2d8008c866790c0298c63, 0x3a9c484355a91400fa3a9c426681e824cc1d398610a3621ad84a00162101209003e85a753884c2e25604b99ccf4982184458f9b886471e91938742996430c6282e51a140b80010ab, 0x53be85a7538a101225239782231688c400e47289c4a006733c3e1f003e85b193a9c426178e47a412291c964d271291412463305c00fa3a9c4121d4d9ccb2183ca144c436211800fa, 0x6a158de007d0b4e21318998de703710da6ad360c400fa3a9c5880a428d87cb63800062667d05d4ea81a1f45a753884c4a473747cc0d14c8408ccd37802644b374bc8c00099142ea8, 0x848960f053900062850711800c45690c62007d1d4e23621ad85a007d1d4e2131685d4ea81a1f43e31340f4be9939095a31f08048dc432321598660b800126f3310d5a85051c800b6, 0x252716c761730012964ba0c327d4423c48376cacc7e40003e8ea4a4e2d8300e4b25cf4150c9d8662e649f506c01089130d9591007eda200003c4a4e1d800a7541c8e4007d1c4f409, 0x41864fa2458b607e24000b5f475388b10872361181c7660128e8b61703800177d1c4eafb7e3f5fd008104cd05c1e8b1082d231296c9c391d85c40601b0ee007d1c45884169188075, 0x4cee450bbe8e2757dbf1fafe804085a0e56994e44007000262d3b9142efa389d5f6fc7ebfa01020719648853747c487a53aa0142507001f47524a6ce21d84300de6c7b2cd2c97, 0x3b9141c5d1f0c50a2424c91366e170fce09606019ae0e003e87e7a5442480a7128fc010782900009b0ec21803f00215f471189b0d64614b91ca0c3da344a582ba745c00162108c24, 0x985c586c1897436d44e03cdc432525a22890a95594b92805c00431583ce80f00039d0132e1963631249b2148969a592e4c21065068c1b95162170004df4713abedf8fd7f05e0102, 0x8ac58985a602a629175b00c7d110b8001ce80985c125c32c6c62493602a150b69c461a6e1f438df108ac4a26090005c1ce8098b0123d212d46a558542e2b0d89c3a2510048001ce8, 0x8542e1b0e8844a27150b8b0125a1f9747c2423444700354b448a491c00024105b124ba4900335784b24802148c4a12c8a000704d6c9c158fc0009073a0271b24c2a170d874422513, 0x8844a2715160249a3135b91ca5836a28180b8892108455c9193449462549645000500ad224801c825142008c00073a0262a08a6da25f228001ce8099a0ba3e5a89084240004c1ce8, 0xb8001ce97404c2e2c08bb1dcf02f1ac48311f92822000b8241ce809c2a170d8744225138ac587045602a423171e8090811002d536112221034110005c70241f84c1ce88542e1b0e, 0x2e8fda8592d03d120f00044120e7404e3624160fc2f0a44a592e19460e0d62218b51364d3710c7aa9888dc2aae652e49e1700391ca0b1c0001d1b120fc26e8163a5d84a770c5e06b, 0x8c4663423358fcf26803031ae0f00039d20975c6120964ba24334e058001ce80982422170782cd623a60b214892e258b43f3c81818d70480256e472a592e0b058002e11073a02631, 0x54bcde8667bbe1f2d1083759a053228daad61385c000f2d02c1c098c46634230b844d6130c030f02a69b88d0150a37402056a890000a2b1e42e00073a412eb8c24e9d2e088001c09, 0x49a309e0f0003813188cc68460b74bac1e175eaf8b05b46065244e5530476143a2d0140102b540a000784c1ce804c62331a358b0460b74baddaef78bc822194905c4874400f88639, 0x319407e240002c140e74825d71802a2923198d1add0d56b80c7a5f1fac25cc0280ed26af0800474b40b800131802a441d198d1ac16e8099a07cd3210a8641400039d20975c611491, 0x18002a6138000a240582813184883a331a3589da2121bb34c424000263091073a5d6dd5a18c6ecd1b801228a278dc000b073a0260300b74dc1269b00be2700039d20975c611491, 0x75c607ed428144dc4315a2972740a83c000e04c62331a74badd06b11815140f0a0fcb0173a12076b0028002e0b0c0280a0e04c62331a119add0131204180d17097c4ed3180a8fc17, 0x3b580e0068accaa1f0004c1ce8028c442098c4663414113a5d66628cb99e1f499fd3a19272282e0009839d0051882c122c333381e681f34c842a19050000909839d005189999ce9, 0x30462331a0a089261140a64380d0003813188cc6828223426dd03e09814620b318c94842109d030030b87c240749a044007000501c098c46634224d87c0a0b08331c6dc33821240d, 0xf834e82b0f264225a0c841788b4392c78cc571080e000a03813188cc6844684dba01607671803e13028c4cc910c01908a4213281a1908248fecc6e1905edb068001ce8058240ece, 0x140f29048000b2803800260e743a413188cbae340b028c42822038fda80f3710c56740c1e0b4bd282459415028001c098c46634141104dd0051882dd2eb340f9360767244cc60, 0x7f845fcfd09068442c9504400077dbf024000281e58d08642e62fe473f65afb7e044000503c321678398d41e000702d1c0e000340b31070001a0785834000b02c301a0003ba0e20b, 0x84a10661d4e338b253189411ab90a854000503a0a190b75ba5f6fc7ebfa0303099086a1807c7c810919a70a6310a1411ab90a85c000767244cc15650500005684102600028341609, 0x1a9085c0a6a050ce92658642c8d5d93c14000c02852e44e160188d05000300f0e9994ea81889414170031410e4729b4100003815050c85badd2fb7e3f5fd018184c300f8f9002e6e, 0x53aa06803000340e05058601e1175ba424fd7f40606130500dbcdf50018d47b48a88c6611033c101d188b0d603000140e184143216eb74bedf8fd7f406060f098b42a089705c5884, 0x108c59a261404060e1008000a016f37cd4010001414a053aa0023451030000b068140e127ebf9fe7d49cb838a7540d014000682ce8791b01800070682c300f08badd2033ea4e5c1c, 0x78050a1e973399e0810a84c6618fb7cdc0223804000d058141803030cc24fd7f3fe03030990c902d00a853041008001a050382c14015103024fd7f3fe03030980c0c343e0652220, 0xba404000082802000100432010001404016f37c0803000040e960080002074b8080009070340e0b0181802e9954b5d72c0d88c62010002c0a0d0181824fd7f3fe0303098281833, 0x694c06000080d3801000180801158040003068163e060000c0c69018000c074d81800020881c000b010340b4c29018000503cb00a00008101d2d02800020995010000206bac0400, 0xc020b020c40200008081a4a008000205]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 746529 1281952 autsM_0 autsA_1 autsB_7 specs_7 [] 9 9 511 63 214 45 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1281952 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_1 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 906912) = true := by decide
private def ptags_8 : List Nat := [0x5e471000564710005e2710005a2710, 0x5aa710005e871000568710005a6710, 0x526810005e481000564810005a2810, 0x5aa810005e881000568810005a6810, 0x564910005e2910005a2910005ea810, 0x568910005a691000526910005e4910, 0x5eb210005ea910005aa910005e8910, 0x564618005e2618005a2618005eb410, 0x5e861800568618005a6618005e4618, 0x5e2818005a2818005ea618005aa618, 0x568818005a68180052681800564818, 0x5e2918005a2918005ea818005aa818, 0x5a691800526918005e491800564918, 0x5ea918005aa918005e891800568918, 0x5e2520005a2520005eb418005eb218, 0x5a2720005aa520005a6520005e4520, 0x5e8720005a6720005e4720005e2720, 0x564920005e2920005a2920005aa720, 0x5aa920005e892000568920005e4920, 0x5a2628005eb420005eb220005ea920, 0x5aa628005a662800564628005e2628, 0x564828005e2828005a2828005ea628, 0x5eb228005aa828005a6828005e4828, 0x564730005e2730005a2730005eb428, 0x5e8730005a673000526730005e4730, 0x5eb430005eb230005ea730005aa730, 0x5eb440005eb240005eb438005eb238, 0x910620108906201005eb448005eb248, 0xb9062010b1062010a9062010a106201, 0xa946201099462010914620108946201, 0xa446201094462010b9462010b146201, 0xbd862010b4862010a4862010ac46201, 0xb1882010a9882010a18820109188201, 0xac4a2010944a2010bd882010b988201, 0x944c2010bd8a2010bcca2010acca201, 0xb48c2010a48c2010ac4c20109c4c201, 0xace22010a4a220109ca22010bccc201, 0xb5083010bcc83010b4883010b524201, 0xb1ca3010a9ca301091ca3010bd88301, 0x944e3010bd8a3010b48a3010b9ca301, 0xb48e3010ac4e3010a44e30109c4e301, 0xa4a230109ca23010bd8e3010bcce301, 0xaa0c4010920c4010b5243010ace2301, 0xbd8c4010b48c4010ba0c4010b20c401, 0xbd904010b5104010bcd04010b490401, 0xba4e5010b24e5010aa4e5010b524401, 0xbcd25010b4925010ac525010bd8e501, 0xace25010a4a250109ca25010bd92501, 0xa2506010925060108a506010b524501, 0x94506010ba506010b2506010aa50601, 0xb4926010ac5260109c906010ac50601, 0xa4a260109ca26010bd926010bcd2601, 0x925070108a507010b5246010ace2601, 0xba507010b2507010aa507010a250701, 0xacd07010b4907010ac5070109450701, 0xbd927010bcd27010bd907010bcd0701, 0xb5247010ace27010a4a270109ca2701, 0x9ca28010bd928010b5128010ac52801, 0x9ca29010b5248010ace28010a4a2801, 0x40b5249010ace29010a4a2901, 0x4400000034000000240000000c, 0x94000000840000006c0000005c, 0x14c0000013c0000012400000114, 0x19c000001840000017400000164, 0x334000001d4000001c4000001ac, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x784000007740000067c00000674, 0x894000007bc000007ac00000794, 0x8c4000008b4000008a40000089c, 0x9140000090c000008ec000008dc, 0xab4000009ac000009a400000994, 0xadc00000acc00000ac400000abc, 0xb1400000b0400000af400000aec, 0xbc400000bb400000b3400000b2c, 0xc0400000bec00000bd400000bcc, 0xcdc00000cd400000c2c00000c1c, 0xdd400000d0c00000cfc00000ce4, 0xefc00000ef4]
private def c_8_0 : List Nat := [0x6a990c80037bbdda1a2321a8400359b1d2eb2b504006f90c1e0d178b4917b3f518dd3e3a1caaa800037af64b1517c513e1f1431e7e00379b48e6e76c10006a34b89e00078410de6f, 0x2507036025c06c001d49c840402001e90b42370617144a2ab094714109094001319a8a0033998d0d02f87d466600192860a61b50c34400255261a0848402d7a1800300e3219000c4, 0x4d0004a3769338d1460019ca489a10946ecea2000de994f8ee840082a2112000a1c8628336a084c8200050e43a550946ece41000de3b2b4bd92ea2816960842883512920a06c9400, 0x16839cc18000e84c7e428754800411b50672189d9349a002687426550946ece4d00289464faaa842344b48a89a001b57014419c862823a2680882001bd3544a32654942204160f06, 0x251389eb525000de3b252d15a5089a39925733128001b3686028b8409c00448330010a7410920006d242e1049a011e90a18332b0c89549868212100b5c3000188e948aa3f2b06e18, 0x40800de41784860f061dd05b4565688ca8ac2713d6a7e001bc832183c1a2ef06d45876565694229152526c4a7e222d5304211a81a02011800de417128884234b340407e001bd583b, 0x5ac88984020b809400378dc3473201194d3d144f92a002e1757e82001389eb540800df059e0f08eb83f000de4183c85e1066b3687904a00ecfc232b2b5ce5440ab046002713c98b5, 0x11b5a08b81e414eb2391361049b44a55c040601289c282794c4a5e469cd9e0510371bea555168662a730a800ce339a1a44f001bc8130754c4b45e56938006f561289c4d27c14eb23, 0x390e4409d578c46600378f478bf829751031001bc46d6822e1b03c829d646f1913c9049b44a55c04015205584f1297867187a3d463197b3dc54007c0c47abb188012c9e1e8cc006f, 0x12a115a777c928660013cbdd44e068acee770009e6eea9c1685eb72700154a61d0cc0081560a84665422b41001392500a0d6eba8664a138a12c9d188c4006f3aaa0783a4e9280081, 0x1a35c9400378c446f1791295ade6b8785ef36141851084ec26190d879dc7a59589280087881dc007713a12601e98928006f40ab046331ca754c3c12c1508ad3a9dc660040ab04633, 0x84424ea815611e090a5d396310c8d436390f8e9de3c528fa32408d001bd02333908cfc3c5c11e08e5771595ad72805d1a92298711488001bc623311928eaa91e2e1724782395dc56, 0x272adb660150009a4c70128006f23919c033001bc467e408c46672251cd38a644418eb0884a3570d870208501a604c1d4ba9896a170d871dc7a59588c4006f119f8624a39a711106, 0x15000de233f0c480339ec18eb0884c2a7d188646a1b1c87c74ef1e8f8a9710462ae8a48c900a8006f119f8624019c1a1109854321b0f3b9d67b3e1520980ba82129b0ac142987a59, 0x16ab44a83688894e393d0700402001bc76465e8c4006f90c1e0d2469c965d27944aa572c968a8006f119f855079241878b823b4e4b2e93ca2552b964b446003788c6240150f076b9, 0x83c18782a238c62f248b0f62b3f8a158a0ad1e800df2183c18782a238c502b87808df4a37dbf1fafe7fc020302010893e56198a562eb210b1c498220f4007b818cc003a1caa84400, 0x83c8649061e0a88eb8780c5023d94ca24cfa51bedf8fd7f008449fa0b1c84296cb20c202001bc472183c18782a23ae06281920f65328933c146fa7dbf1fafe012812c4221000df21, 0x23c11dc9d3f08c7232393b49636388642c0e45249660a0830d088b1094d2219001bc463c410447800378448f045d044006f829d5132391105b06b36045d2eb138a0208008800de23, 0x3f070323c5c41046b94582020b60716014760e800de02208f170474e88d62eb24839da4b1b1c41c000e075261c001bc04411e2e08f04771f924933805892ed0b000de810110478b8, 0x11808823c05101723b08838b6de01000d66c2dbac1c0037808823c4e88d020a3920c442516ab414000c858461d050841c0a001bc04411e2e08e230816d08112b1418421001bc0441, 0x2fa3918670e800046f57361ce5f230a83200010b84cae0b000de8308919aec6201160f2171c19288e02941fc797e879f8fa7d844000237aba782a47100bede08800d66c75828006f, 0x550b1886e098a8805f53030006f011a0ced23a11826d7201960eb683156841300008deae3419da019693ad8615478748c136ba5080650638d946306000046f574f0541d203783a00, 0x3c1f4aa1f4e84c006f060ecb68908800046f052b8226833831a0d2391e03255098a8805f6f030006f01119ae4022c1e42a383078614209800046f052b82c743419da0d2128641829, 0xb1196e4083c8649064a064f22d3ec984f2894858000506b8dc2dd34864006f064f27a2a20059068e2f864f07d1fcf938270b0005a2253064006833b40be13130b54c16001a0ced0, 0x2f87d049d0b001f313978784ead0880004b405028006f0885880b74e118193c06000de020b1acd8e983c8455062b8c41942170c0fa1600058d66c748305a273e83000023784418ae, 0x70a1381907000040c050593273111e01c9c00a50fa050687450ae6e87e8a8e0b0000530744c4d61f57074005b072d01c00011bc180a08cd85a783e89e613798cca701e9accd6134, 0x700004d75e9942cd60b000de6d3706ddeed3e9185e304c8580011983aa621e422b41a0e001bc180a0b41e4324154181c2d3e89e4d299403000020b485280c05264e622069e0fa1d, 0x280956ec51b83800512fae13a261c3143600010441c7d47095606833b402c0037845280c78bc81c275687a308e79c684b1183225051284152121617c72191d86c7a1f1f3b9491920, 0x3c1cc18943e87d5cb0144c26eea994e01b39998c2740988a0a245e4e35c2ecd5e14c120037cd277359b024012197cf0021204b5c0200378081811073e8ea7d7dbf1fa167f06d605e, 0x67848080b5585880e171188080037808120c4e04c76d644a083016001a8d2e4098015c8505811a812001a0ced007000040e4c9cc44013e826308e8c8a15c13a28240002378393222, 0xa1270ae050cb8d8c650b800df188a1e0fa528ac650f168b858006f0144d1c0e42ab8120c0905416404e04c76d644a09343f09000df0715418ae3105800046f89a381c8557025a08c, 0x1bc0513470395c94048ecae79a10144407001bc12723c0fd384022815c60500008df13470390aae4a02418040905926221001c1eaa3fb542e35203582604001bc0507154188c3b, 0x244d1d1804831d519611d4fa461d8956ec6200ad42a7218e52e07001be269447460120c023aa32c23a918769c3c9001ada631940800011be268e072b8120403c18eb07141014c04, 0x411013ad709b586e4c3901000023781c0913470395d14048322e3b2bc5a2afa3ebec4afc7e82c80b75c8dc26d605800046f072155d131502dfe4680406043310231981505800de02, 0x7827460fa7d81c006d373bc2c00062dd720f09b582400048dc987207800045728ab816003781013063ac1c3c278431a12468501c0002378241913470395c040382e0c7544c1c5027, 0x6624060153a01c006f4a010120c038160c8983902109c848fe14ac39118a82227a982c136b014006f01010123b059e6840511014006f0202418071d82c2440153f88c317ebf02cd6, 0xe83dca05001bc8c1d001bc801b000aa48fe9305df4187d864006f7e060006f7e85c006f94054006f1d834006f010300aea9ba5013063aa260f38201196ed71f834b4ac5f150a44f, 0x51891447c0301800022403000040e0240e1f7f3e82efb0c02c00023a02400024281c01219e06c3ab702800120402c16432f00834161b3c84808000202418050383652150c86d38b7, 0x5b876369c0e01e300e6146996372601952ac2b8d1d81436d0db0640580004660300016f3018181803001bde40c001bde206000103809031ed50a01d00d46030001038090383072d0, 0x12d01e0037c541a0037c58180002040140a00010380701814a25f03030a05e5c80c00040581d5a10629a0ced206000048605800080d028700e030d82ca25f5c814000406814061b, 0x28180a001be0e0c0000407060500006040e01400018280c00050180422730080008050e45c0e090580e280e05315921a03030ae0d079596e080926c723a5400c005c2eb042400, 0x28100c826009c449b09168043e0586810167004c0400012c8040002270f20809000060c048a022000183232030003407180180012070607c1a000080cea0c000140e07000141209, 0x1c22d80400002026280800060600c0e111789dce030001818091801c0001010359606000340e0e010000801050440c820103c36d76f04d36080080012371102000010600c1211, 0x10040c1d0080002110780400010881dce02000100a030500810010802cf21b2d84d6c01]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 666115 906912 autsM_0 autsA_2 autsB_8 specs_8 [] 9 9 511 63 222 38 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 906912 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_2 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 1308320) = true := by decide
private def ptags_9 : List Nat := [0x526710005e471000564710005e2710, 0x5aa71000568710005e6710005a6710, 0x526810005e4810005e2810005ec710, 0x5ec810005aa810005e6810005a6810, 0x526910005e491000564910005e2910, 0x5aa91000568910005e6910005a6910, 0x5a2618005ab410005ed310005a9310, 0x526618005e461800564618005e2618, 0x5aa61800568618005e6618005a6618, 0x564818005e2818005a2818005ec618, 0x5aa818005a681800526818005e4818, 0x564918005e2918005a2918005ec818, 0x5e6918005a691800526918005e4918, 0x5ec918005aa918005a891800568918, 0x5ab418005ed318005a9318005ed118, 0x568520005a6520005e2520005a2520, 0x5e4720005e2720005a2720005aa520, 0x5a2920005a872000568720005e6720, 0x5aa920005e6920005a6920005e2920, 0x5ab420005a9320005ed120005ec920, 0x5e462800564628005e2628005a2628, 0x568628005e6628005a662800526628, 0x5e4828005e2828005a2828005a8628, 0x5aa828005e6828005a682800526828, 0x5ed328005a9328005ed128005ec828, 0x564730005e2730005a2730005ab428, 0x5e6730005a673000526730005e4730, 0x5a9330005ec730005aa730005a8730, 0x5a9338005ed138005ab430005ed330, 0x5ed340005a9340005ed140005ed338, 0x5ed348005a9348005ed148005ab440, 0xb1062010990620108906201005ab448, 0xb14620109946201089462010b906201, 0xa44620109c46201094462010b946201, 0xb188201099882010b4862010ac46201, 0xbd482010bd082010b4882010b988201, 0xac4a2010a44a20109c4a2010944a201, 0x944c2010bd4a2010bd0a2010b48a201, 0xbd0c2010ac4c2010a44c20109c4c201, 0xb4883010ace22010a4a220109ca2201, 0x99ca3010bd483010bd083010acc8301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0x944e3010bd4a3010bd0a3010b48a301, 0xbd0e3010ac4e3010a44e30109c4e301, 0xace23010a4a230109ca23010bd4e301, 0xbd4c4010ba0c4010b20c40109a0c401, 0xbd504010bd104010acd04010b490401, 0xb24e5010a24e50109a4e50108a4e501, 0x9c525010bd4e5010b48e5010ba4e501, 0xbd125010b4925010ac525010a452501, 0x9a5060108a506010ace25010bd52501, 0xb4906010ba506010b2506010a250601, 0xac526010a45260109c5260109452601, 0x9ca26010bd526010bd126010b492601, 0x9a5070108a507010ace26010a4a2601, 0x9c507010ba507010b2507010a250701, 0xacd07010b4907010ac507010a450701, 0x9ca27010bd527010bd507010bd10701, 0xa45280109c528010ace27010a4a2701, 0xbd128010b49280109c928010ac52801, 0x9ca29010ace280109ca28010bd52801, 0xc000000040ace29010a4a2901, 0x540000003c0000003400000024, 0x13c000001240000011400000064, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x89c0000089400000774000005e4, 0x8dc000008c4000008b4000008a4, 0x994000009140000090c000008ec, 0xaec00000adc00000ac400000ab4, 0xcd400000bcc00000bc400000bb4, 0xd0c00000cfc00000cf400000ce4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xf0c00000efc00000ef400000e64, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f84]
private def c_9_0 : List Nat := [0x592906ef66a1ec3cd364360ab40003014e3a1d8cd54f6692f8fa5569d0001052d9899ec26c15d48be19c1c00a719b0066003495184733aba1840060b7cb705004160ef7003dcfc7e, 0x8040604f7399687ade5b164f67d7b16400d364164b2001f10d83400032e0b08969fa2f1a8cbfe0101813dce707a01687ade5b5057c7b69b20b30700158c6d2641ee820053b0280b4, 0x2c96cc4cf611b1b0590041d9705844b4fd178d465ff0080c09ee73a01654ec0a08ccf6b4593d5a6c81835192582c8025af67a3486e6c44a3424064ed0400cb82c225a7e8bc6a32ff, 0x7a34870c0211ad18054fa74243800349ec432cb2e5b178d464fad3350e108a7028613e38000e06eb05a08070002cb2e112d3f45e35197fc0203027b9cc86a7601f282430032e0b07, 0x5a204686a004b5a69a0a10c005965c225a7e8bc6a32ff8040604f7218e0f8c0211a8d6da4c9c9a69a0a0e0007467230ec0572a7cf208731a800cb844b4fd178d465ff0080c09eef6, 0x8d465ff0080c09ee7c601cc846a3a21d3a345416c7c815b84da2c72a324012d219c118194427840b411b5136121abd4e8002c9f1972d8bc6a32da4c858867267230320d442d4464b, 0x8bc6a323864bd9e8d25f371a2355a22424864c27862190b831089569b747421159540e8c672a94c4c2695ca6b81c001a4f47b0c164b3100d5a6350027d3a1268800b2cb844b4fd17, 0x994ce689d9ac7e2ad16a318a6380032e112d8b9fa35197fc0203027b964705a310f46a7c351d1bc87398d150350032c705a969f87ab68bc6a32f6690d4e08969a682e3500165972d, 0x659f8e05565161a89b3529d8033130dd6c4a26284e800399096c8c3b0201ee635000c6656516400381acb58a930a134012d3f0d57b0b86c3a23128a20997178cc6e391d8f4ba6131, 0x53b004c7d5b34ce0580013884a7600e46e4c51930003521b11a4d3629549a001c4b46a825eb2cfc4326964e8da391618c943529d8033130dd6c4a2628486001a934b23821cb504bd, 0x3e960b25649b3832172f231283f209817435001346a4362349ec3896a097a7e26160e6744d0642e84460e50c9b2c000dc2458a1800702aa3126193a0025a7e1aaf504437b131a4cb, 0x268d65b2e97870cca72c0007035969fa6c51310f56c8c2d36e6f389ccea773c9ecf886f306a767eed68934006007a7d2e1a218006b0f969f97b0b874347000968d470437b349884d, 0x68960004d1acb66cdb9ba60cca76004854eb790cd68b214260000c440a878b4150025b369bbcdda0c3e8dd3cf5448482400268d5b6ec33300fa7b7b2600103834112a007fc00e800, 0x1a001028d0ea84012d4f86c1e9879a84ee98004b66d3776bb10e88688c9e8a1001347035969fa5d084ac0a027497898d4a74c0009a381acb4fc583a406049581c20cc98438cdecf4, 0x1a1089a9d43cfc66d17b12c012d9b2d918980c834693779bade488079e512ec140c9643400034321a268e06b2d3f4ba109581404e92f132854e3ea00150a966e074684b4e2916a55, 0x80c092b03841094ec0259f4f633762d1642a090a1e4120012c9b2d3f16068351c1d203028190980a74ac21eceb3e8a9d87d004b46a7e1c1d203024ac2207369c4e6753b9e4f67c58, 0x9cbe851a0019edf378a8001253b005c28004b42412004ba6c7e1a8e09a581a138252f9b93142427b300947c3d8ce0a7f338196ed65216c1cc85a95424002c0d09a381acb4fc74, 0x7c3e4e70c90c2e44fa91c903009508f90a1d13b3c3a0042230381800048507e3d1205c840aa7c3008739cceaea0a800247a0d0540a196e2f81ab61517c68c14b1ccde5d70a70da15, 0xda110cda4d9c5acd70b85c00190da7c3600381c9b43800049bec13f0d2170c8699a1cb6881e0ed127944cb915488d400123f3e1f2fb82bf250fd94cb05434004ae542a00048507e, 0x5bc90b61d002753c190c8002415141f908180e1099d0c9089a17229248c300009054507e7c3e42e4e21432430b913ea463450c9012840e0999c17000a03adf1ac5e307613ad8709a, 0x211cd5018422310c266d084e26b522dcbedc0b274260b77824001b0d2692699491543000091f82e4917a042a280c02432a809b1c3a42332d9aa102a2dc1200091fa192185c88a523, 0x5a21c788851055183838adc1c176e0100cb0098002c146b05c0012049f890c0239095c15000487421512309e502428d9c2c15ae82600091f9f0f9140542e4917a0413177d462170c, 0x4084c361a442690e991004c00094204c783a5a04c001209a65b0da4220412b3442883c155a28d18380c3301cb70eb09be863d3002600552ac801d000cc2e8637860008440824fc13, 0xe801b2d01c06000121287d184867354582d180c5e215000242ab4438f108a70d8680a9a46a9046da2b9552c050004c123a4229c369a10369b09911869128d0407d4ca9298540009, 0xfb60446c5687400290c2e488e3741d43a003b1e1e418002b164b3220e9401300025047e0981566880da1076b4438556e8d070a45a180f0742c176b8e06ece02801e4dc770186305, 0x7180c00123f025047480c080b03241098019000489340098002409411f80a49275007cc1098750a19741140c7545a9cd8cf0821c4205002316c1008000fc4e2200d1c190c8003acf, 0x5b878007e04a08e9018101606134087950df29040cca7600756889588e910b003878007e04a08e901810160613339cd6ea760040061d5a0cc42cc0f00048376b874000e3c274060b, 0x201ee60f00120972006800b646068209f0403dcc10002dd1a100e80024190f024fca7600ecf4b4590f1101b460543a1500048fc09411d2030202c0c26810f1e98073332a02052, 0x188581cee0700024fe84c2a4125049ce0a0f000480afe84c2a4125048a20a7302800922f08a0412003f025047480c080b03098642a73332316c1b0e948208f4b068d40f0f3ccf005, 0x21a3d2ce20d02010000283ce61141165261b4023072860e2a1b464109ad481100014e60f3f18826a86083918100da3d2c650d30c1011000480a2f288e1341b400ec4ab243add1a29, 0x283cfc081e90a170c040000a0f3f046190b041d5d4e808054a23837269b41b2b2014821040000a8c5b1681ae00a8013e9d0104000120283cfc118642cc4a8609241c8c5b040365a, 0x1c26836806c84404e90201d3e0200040d2680326d1a02222380400028e1b2e834368ac21520440005091fa190b960a87a62462d8365a21ca1e729069d1108780c0a069a4c8801e00, 0x6e00c00053f0082662543041c0400014247e8642cc43d0780950c1248380400029fa190b1e988a2384d06d0002750400c04428e55caf1e00800054c9584283080000a7e8642c7a51, 0x14c4511c2683680080100685030302c0e018000a851c05c287164368ca24558380005043717c0c319799aaa6f0d818000282008511c2683680081f8041307095ac8d5b8500c03, 0xd810c4132d10c3b26799e0eebc5d830cf2706a2004000280d6c8c0d810b46221bcc1a5e41a69322006801cce52303000052ca4c0800040480a0341165261b400705d176f4604c03, 0x781fc280300014247e010f408594101d9ac8100bcfe850b01c00320a1fc0e00090200a7e011396e486f0f408595e10594941f9796a6c6e3900ea55f8c8287f018000a023f00d18b6, 0x5082c081b1c8a514040004810053f00890de270f4066465104c0bc018000a123f0087a8201aa1822f018001005091f8044e5b921bc3d021650403301e5943f2f2d4d8dc03aa85e22, 0x3000052002800050a020000516018002408029f8043d2413904596f00cec780c1864cf393980f2a16502c7e9d5a81150aa0301db8020001424083f00890de018607a82271da4d27, 0x604010140c0100800020a6f804000292818000203818240902000060403a840600013f80e00020140c13020000509]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 746529 1308320 autsM_0 autsA_1 autsB_9 specs_9 [] 9 9 511 63 168 43 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1308320 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_1 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 507616) = true := by decide
private def ptags_10 : List Nat := [0x5e4710005a471000564710005e2710, 0x5e2810005e871000568710005e6710, 0x5a6810005e4810005a481000564810, 0x5e8810005a881000568810005e6810, 0x5e4910005a491000564910005e2910, 0x5a891000568910005e691000526910, 0x562618005e9310005a9310005e8910, 0x5a461800564618005e2618005a2618, 0x5e6618005a661800526618005e4618, 0x562818005e8618005a861800568618, 0x5e4818005a4818005e2818005a2818, 0x5e881800568818005a681800526818, 0x564918005e2918005a291800562918, 0x5a691800526918005e4918005a4918, 0x5e8918005a891800568918005e6918, 0x5a252000562520005e9318005a9318, 0x5e4520005a452000564520005e2520, 0x5e8520005a8520005e6520005a6520, 0x5e4720005e2720005a272000562720, 0x562920005e6720005a672000526720, 0x5a492000564920005e2920005a2920, 0x5a8920005e6920005a6920005e4920, 0x562628005e9320005a9320005e8920, 0x5e4628005a462800564628005e2628, 0x562828005e8628005a862800526628, 0x5a482800564828005e2828005a2828, 0x5e8828005e6828005a6828005e4828, 0x5a273000562730005e9328005a9328, 0x5e4730005a473000564730005e2730, 0x5a9330005e8730005e6730005a6730, 0x5e9340005e9338005a9338005e9330, 0x910620108906201005e9348005a9348, 0xb1062010a9062010a10620109906201, 0x994620109146201089462010b906201, 0xa44620109c462010b9462010b146201, 0xa9882010a188201099882010bd86201, 0x9c4a2010bd882010b9882010b188201, 0x944c2010bd8a2010bd4a2010a44a201, 0xbd4c2010b54c2010a44c20109c4c201, 0xbdaa2010a4a220109ca22010bd8c201, 0xbd483010b5483010a48830109c88301, 0xa1ca301099ca301091ca3010bd88301, 0x9c4e3010b9ca3010b1ca3010a9ca301, 0xbd4e3010b54e3010a48e30109c8e301, 0xbdaa3010a4a230109ca23010bd8e301, 0xb20c4010a20c40109a0c4010920c401, 0x9c904010bd8c4010accc4010ba0c401, 0xbd904010bd504010b5504010a490401, 0x9a4e5010924e50108a4e5010bdaa401, 0xba4e5010b24e5010aa4e5010a24e501, 0xa45250109c525010bd8e5010bd4e501, 0xbd525010b5525010a49250109c92501, 0xbdaa5010a4a250109ca25010bd92501, 0xb2506010a25060109a5060108a50601, 0xa45260109c526010acd06010ba50601, 0x9ca26010b5526010a49260109c92601, 0x925070108a507010bdaa6010a4a2601, 0xba507010b2507010aa507010a250701, 0xb5507010acd07010a49070109c90701, 0xbd927010b5527010acd27010bd90701, 0xa4928010bdaa7010a4a270109ca2701, 0x9ca28010bd928010bd528010b552801, 0xa4a290109ca29010bdaa8010a4a2801, 0x240000000c000000040bdaa901, 0x6c0000005c0000004400000034, 0xbc000000a40000009400000084, 0xf4000000e4000000cc000000c4, 0x14c0000013c0000012400000114, 0x19c000001840000017400000164, 0x5640000055400000334000001a4, 0x59c00000594000005740000056c, 0x5e4000005dc000005bc000005ac, 0x6bc0000069c0000068400000674, 0x71c000006fc000006e4000006d4, 0x89c000008940000073c0000072c, 0x8ec000008dc000008c4000008a4, 0x9a400000994000009140000090c, 0x9f4000009e4000009cc000009b4, 0xbc400000bb400000abc00000ab4, 0xdec00000de400000dd400000bcc, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c, 0xf3c00000f1c00000f1400000f04, 0xf9c00000f7c00000f6400000f54, 0xfbc00000fac]
private def c_10_0 : List Nat := [0x3faad90fe19cfa8f489fd028342a1d128a87535182953019294093aa1556b530000812127355000ab640ce7d47a40a994ed32b49a66da9801f6fc3f45800b3590f9fc007f458fe7f, 0x3fb2156367f0ce7d47a40a97255404fe805e38329e65f24b254c5e00008e4906480190ab1b3f8673ea3d2054b92aa00293fa0275c46f79b24065e5317800e00f38400e0709e5c000, 0x19c5a7d47a40aa7f407fc02a70970ae4bc5580c0a110383c120a5f002ad90367f0ce7d3fa3d02902a5c95500142f2d4bef3381bd4c9c0117800ca769a0e0003f928e0915c028be00, 0x571e81400138f1b853001fc84c12a10c94c721000fe42299258c420021e4070001fdfcff8040467162a9bcc2571ca84de0066371b6cb3098400fe19c58aa591e288de003fb2156fe, 0x7f0ce2c0a0f17814003f97d90ab7f0ce2d3ea3d20553fa03fe010181462071a8246e0b1d8f47cdeb93810901070a422150b2982848396d828007f51201425a60b012649053ce18ad, 0x50da2c5219c350c53108f118396e9e448de4586434974990014003fc350c39458583497499007200138f1bc3c001fc6d1619c34a4b9490b0a68c180f1e8530006420f42980156c8, 0x1c8009059660d800144f27c3614001fc72ff19c027d47a40a86cb90f384c1011e0cc00d2699b878003f8e467161b4fa7f40209be311c8d46c6c0086a19fc532e885c039001fd90ab, 0x2ac186ca22b9f9b6cb231b942951e8e444b45b8a01efa1c800ff474352185188d46e38ff8040a070482c5866852ac186ca26e330c26e2ba51423d1c88968b614031f457000f47c8d, 0x2b9a4b200333e1f27c2b8013c9f0d954007f290e4007f19c5828851b1046c001e45866852a8d872695e9b0f8cc5e1f88ccb1b000ff474352185188d46e38ff8040a070482c586685, 0x6bbb41e0f00214360a37220aa5f1eae4ba6380a65c0d7119c1667a3907d6072001fdbe9b280397e7a001fdff0038000ae0b37800fea55890006892f800b2b92f174b20030380bc00, 0x2f9bd725d80b80e00f462687a633c899648b6705876d666b60d40c63a4494ac271b974a40f83c007f1f9419e6e001fc1436290cd0a5537ae428596197c321b671b99a881c1c8c603, 0x95cb050297a83c00a558928bc002913814d80e4acbd2c5d8a494b12c800fe4a2500038316f870005119294a4003f944a2003fa91604927000ff190b000fe0a198d8a4852a850b2c3, 0x198001ee805154de0b430a9f0f93e0c4000f740290a082a9be30860b1489cfd18844013b04020000a1983e2f3e088d90a0f001fc82360002866361c83e30861e0589c3129164bc1d, 0x4303dd03c3490454445a980f86b5ea50900d4a869408d4e8c840fd7820024737214800f87c9f0820007ba0223186cec54110003dd00a18a4866662b976782c9ebf86200430f1c260, 0x3fd08c0003fd38be003fd2cbc004c4c8b2003fc68a40007ba014111b45e30861e058d244208a8a4bc2316d28bd36254361a502341c3214bf5e050252f822003f940a000050446d17, 0xa198e8a3c34918b685271545146a890aa5075e2f6105a853061649863add44d21000fe492480088bc5e96cb6000503dd03c348467c6c662542085222f08ccb4a0548c003fd10c600, 0x5954840008cfa8e0f7402a90661e1a4847c35b2d280d429117a48662542a42000467c0a07ba28f48334fe81182946e392b96cba5f3098966925ea6534bf4fa81c20503824168260, 0x8c5c783334ae46c00088c572921b0c4006f041546c002ec05c07010bf86200050d81f178c05822003f92c1e000503dd0119f51c84311b21a902a05000233e07ba01442430d8ae85, 0x434602c0f19ae43c244cb8442740286d5a9a1f1dd5c360002a2f180b03c66b94338442743b0915a240002a2f180b03d0c2a9e1067a1e491541633000446317430cc6cb9208a86200, 0x70878e82153091323613a6834975024c124372200243c073a9ae7b03055dc09000281ebf7312478004ba81266821be900090480015178c0581e335ca19c2213a09ceeae138001517, 0x9b89c007f9b09c000a0aae5b20f1c94e661ea3b8dfd490f000ff4a0f00014090a878e31286c3a1e2112054007f88090007f88884000980b80e0217f054000a18c5e30860b03c66b9, 0x10b240cf203000fe3f108003c277f0b0820999c3a1e2410c4a27148a854a63132351a0333294170204228c341f4ca40f00e0bb5c1c003f900660099ce6681e049c26b3a154044f38, 0x4ba74662042018000a0f03c4efe160181c1003811d4060005412314b270421f41838000a078383c277f0b00c120bb90f802262f1d64f0300024177a05c000e0a89dfc53048c5a0e6, 0x50183c150903d24082a82c822a460f9160506ba42e00050782a0649020aa100381016ea03000141e0789dfc2c032d498120300014f1791ec24000503c4efe99854123103278aa1a, 0xa821244c0f03c4efe162d53a841000c000a0f0182a084903e6627460c07cac3db95fc2c0b9309ebc4fad41c0245904a6091880c18e7760ecc8af680e804000505c3c082a8101000, 0x33171a80e0045e30162912a36c7288ecad1c3083000080503c12000204810000181814040200006012a818000a014cc1e0142804000242a282203000c412080125c0633010001417, 0x8800100106128660e63a2d66511c0d5f60f000040433384043a0e289b838a4088e5a20e000087a8144114188b384043a0e289b838a4088e5a20c00028e1019fd1e8148079c572e2, 0x639446afb7e1f41e0004004140302128180f4a045025a22a098e07289595cfb1a83000080083d2886250458ee7368a45cd37c1a02200040041f182946c18511c3ee38352a1854458, 0x12989c477728b45eda07000100a01804084a06014360f198398e8c288f476ad7e0d4180001820020c0d92a30952946c1e3d4111d8e511c16238610780010030501018052529d5a6d, 0x19839286d4a81d50c50c86074fd03800040a46ad112338bc610c162946c1c94369152a814701d50c51106474fd2896238d55b8a020f60780014338b81436953691d88a74123c6e22, 0x4c8141ae90680008030083dfac673051c8c333844000c041241e0004004040603c60a51b430c8711c6dbec461348838000704b0418000380812a501000100200828064a062d1540f, 0x9304db0148fca24129952b40a754c814007f93850007f8f04c000f0103002e7778a4a148a3848007f9183800080601c120601004140302460a51b430382250a3c729029603601623, 0x60841000040240e0605010040300c610c528d8340a32a3c729029602e016e41aab4f6ae75098209a02800180204018080a018041a8690c881d182946c24112851e491ca44963a29, 0x7202c56f7008000a0a010047a3859bec6a010000c0a010500916b20d8d518fc1d804000c028080e70a4404521d5c014000a00d1c180004030a00a000201ec604000100f548240005, 0x601010f40200008156401000040ab3018001208050100606010046916]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 666115 507616 autsM_0 autsA_2 autsB_10 specs_10 [] 9 9 511 63 172 63 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 507616 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_2 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 1751968) = true := by decide
private def ptags_11 : List Nat := [0x5a471000564710005e27101807118b, 0x5ec710005ea710005a871000568710, 0x568810005a481000564810005e2810, 0x5e2910005ec810005ea810005a8810, 0x568910005a6910005a491000564910, 0x5a931000569310005ec910005ea910, 0x564618005e2618005ed310005eb310, 0x5a861800568618005a6618005a4618, 0x564818005e2818005ec618005ea618, 0x568818005a681800526818005a4818, 0x5e2918005ec818005ea818005a8818, 0x5a691800566918005a491800564918, 0x5ec918005ea918005a891800568918, 0x5ed318005eb318005a931800569318, 0x568520005a6520005a4520005e2520, 0x564720005e2720005ec520005a8520, 0x5e67200056672000526720005a4720, 0x5e2920005ec720005a872000568720, 0x568920005a6920005a492000564920, 0x5a932000569320005ea920005a8920, 0x564628005e2628005ed320005eb320, 0x5a8628005a662800566628005a4628, 0x564828005e2828005ec628005ea628, 0x568828005e682800526828005a4828, 0x569328005ec828005ea828005a8828, 0x5e2730005ed328005eb328005a9328, 0x5a673000526730005a473000564730, 0x5ec730005ea730005a873000568730, 0x5ed330005eb330005a933000569330, 0x5ed338005eb338005a933800569338, 0x5ed340005eb340005a934000569340, 0x5ed348005eb348005a934800569348, 0xa9062010a1062010990620108906201, 0xa146201099462010b9062010b106201, 0xac462010b9462010b1462010a946201, 0xa9882010a188201099882010b446201, 0xa44a2010b4482010b9882010b188201, 0xa44c2010bd0a2010b44a2010ac4a201, 0x9ca22010bd0c2010b44c2010ac4c201, 0x9c883010bd242010b5622010a4a2201, 0x99ca301091ca3010b5483010bc88301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xbd0e3010bc8e30109c8e3010a48a301, 0xbd243010b5623010a4a230109ca2301, 0xb20c4010aa0c40109a0c4010920c401, 0x9c904010b54c40109c8c4010ba0c401, 0x924e5010bd244010b5504010bc90401, 0xb24e5010aa4e5010a24e50109a4e501, 0xb54e5010bc8e50109c8e5010ba4e501, 0xb5525010bd125010bc9250109c92501, 0xa25060109a50601092506010bd24501, 0x9c906010ba506010b2506010aa50601, 0xb5526010bd1260109c926010b550601, 0xa25070109a50701092507010bd24601, 0x9c907010ba507010b2507010aa50701, 0x9c927010ac527010b5507010bc90701, 0xbd247010b56270109ca27010b552701, 0xb56280109ca28010b55280109c92801, 0xbd249010a4a290109ca29010bd24801, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0x334000001140000009400000084, 0xbb4000009940000077400000554, 0xdd4]
private def c_11_0 : List Nat := [0x31321ee00012790200083a4540e4598cc4c808000500c44180c2c808001da0904800048104801eefa7e3f404094586c462c6780800027d3e5f0531ca4812007ebf1f60204841b602, 0x68321ee003a1c9aac80005c8204352453e003d1f1d27a00041389d40840001705274001705a7000024e2742e184f05c00190ba7c2e0008205eee914035106030b2020001503d1663, 0x3a99d84c30005df6fc0002806d97d800f4d5589a5b8f97d001aadc7cb84ec787235400773ab91f2000bbddc24001be120d038b54007139b54e2000b9000669483e00017208113e91, 0x808002e2505a28bac53299d9300001f4feec7f8002e117f00020cd6cbe938817e3e5fa8a12aa86e3558040009c4097546c31281cdeed7e800048d37800ee0737b89243f03801c8c3, 0x6489c00104e205fcff80405808a4b409ae7c13ab5daee77bc206b018bb02a484309c002c0db3e06004e205fcff80404f076812c15c2b1636e0400148c5b102000092c96003a9d67d, 0x74834c288188d450be35a3c84b84112434b34d9cce6000809cf47c7f2045ae70798d163711ab60c00814120a000b81208006e1d8f0e481001fee53e000209c40bf9fe272eb14ca67, 0x1268fa001392896b8398002e1217801ca1013801007e760400010139e8f82d7f2060ac0831cdd27d3f8bc1a6167b1d5a9429bb5dcf07783400024a25000273d32dae103e3f90306, 0x292ecae0017a450ac82b8b83c5554078007a138bce691428c0b1027b9a96258001f9007a138bcb46363984cad866290d658592449658003a5b6cf30b1d7c672d290fa753438cb400, 0x1487d981f002c15c21158b19e21003a9d67e318001a1e4e204b0fe08184c20006878bac580194b461002a5923533aa0b4004e2053afc66b65fa58001e84e586587894b82b8780050, 0x343c0660030a71028a1287dfcfc10aa86e355807c009c40834201f7e085c01f00275f8d97c884000d31a71029d30a283eb310bb0284c1920c3e000a8cc9c8610800c29c450944231, 0x138bd02fe359fd7ed930a285ce71a8a15ae9009881c8b008002e033f8001a1f3d09cc22f450b902fe4b39e04dc7cb657ee3198d450ad74804c40e459ac00b0570a868ed7736d9eef, 0x2215681d643481c000105c800306a11209e1201016ba6d128e2d22584d1c0300241081c068001a610f9e84e2f40a292cfe171acfed900ac15c33153b5dcdf77c0de001000343e7a, 0x7004dc8753b3783e003b9e1bc13003fdcc7e403b01c001217112040005c040307278080b6d378242409a9438c53f201d80300190ccc90e000485c5284c001701829f6117fc01bc41, 0x2ea2816000b808080a018459ad9093984a0b45235da072eb0c22000b8485c4a4284800020b80d3c0b0f84850da7309008890e308ec78720100011169250828000082e9e05af0080e, 0x2000060b3d0119ad9731a424ca08800080305335b269681c416000b80c50ff72828001701b5850126cb98f4dc3b9d5c8040005c060405045780b0738026e43a9d9bc030005c4a0b, 0x48c14085106adc140f3e3f81a007d3841e00138bc14002bae5760f27a19442b0200006040582822d50180006040584820e508800f27b7482c001701810167a088a194f86f104d4b4, 0x8ac064291033022001588868cf08800f40f3e0441e003d005fc8424ae0085108800f5050530002d57083c22b15c15408a3289fd200f001e8150507b5022000080c4ab13d0757057, 0x4885daa4a0f80170570b800f4116aae02412000341e813d2c4ae120b87c3c96142e5422b0900072251f911c6dc3f8a000a7608d04a0060384aa7f5187c01023505c000249848000d, 0x4e2053a1f13b65fcff80ab5daaa142ac22323c1f5d8e33405490920880178e02eb00f076720a0007f553e44e001c0d9601f00034f40f0f9f04e126aa457057090001a0f409e9fc12, 0x6cbf9fe0152ab5dab008855d814190a122204793166290ca1c38562a348220045a6cb229000a0a48250064828b600f8500050a188219602090e3b14001fd010a9210c15000356012, 0x338a0007a3e078000d42a28b07a0f05daa12000041aaf4e03cf4e70188d70175c9454411002701e0f00034249c40a743ead13b65fd01088ac58cf81888fa0d0004938814e8343e27, 0x671a8080000bf8f8d605c10fede01800020d08a701e7a01ae02e0428a880200088041aaf76a0514127f055fe1e2eb158c6708800228114044000106abd14127f405fe2c0f1758ac6, 0x628440001691c590d10680002034e835fcff07c10fede0180002e009be5c8de3b03c000101a75f821730bc20e0068000203068bdb4e68282c06000080d94d6021fc14d90583400da, 0x7c1a424d159af42611530743ea008800aa1132b2422002893d761300005bc750983df06968acc861209000241e5315422c56499424000e8e1401e0029d5811530746ca009000aa67, 0xcdf0e019801f2f819800022856c05b4e3798584703188016031760589c860b00026a01580208e03c1d9c829000d46eb01400004950f000b81262870005c0e048000107c11bc0d, 0xe2243c24142b5daee778a5e0da18b48e2900b40c54160000c3c89142b5daee77bc1e2f27f8a4629019b106ac52d194620000955683a5015c6a0034b81f233003fc5228158c46631, 0x6dad49c13004103ce2040fd2408003b6081e71060341b380fd241800391566e0da6c3600012646a00640c462002484d6c3100009182d000b450aa15000f07672078000101c05fe11, 0x24bb5dcef09bd8300872018dc1a013c5e41300009300200018dc8f4a0f0340038020100079bd1ea18000042c2f6700db5040f0a908312484c5aed44a8cb8e82a0d4308e3a0215623, 0xc3e40c00008242cce04019c806000043c1301818dc8f2304974d922818001222a1048aa1404800bf0c0498412002fdb25c0c0005e10148580001018585eda674103ce215211122d, 0xf02016dd723a1cc2a422245a1a1196d4e03000040cca6b010200a0882c14000080c2606823685e100887112bf120a024900b0180033691c42c00200ac24000084c0cda1784178e0, 0x641c8e81d0fab422325808c68cf040000ccc061811e9b5f1083282088002e4a0500002090300dd0e66cb340ef96eb717a5f53894466f04000068103000120101818142f6d33a0b04, 0x391d03a1f5684464b0118d19e0a00024020601bf8109d10b99b2cd6baf40ee4029b51e455d134a0cc2f2204c27410b8328a4b99c10000300406fe0402dced765c09f2da5f8292285, 0x108160231133c040003331a60c3000928c72980800017302c14d55882800046d408140003005fc083fbf1b20b6bb2c14da671b010000300dfc087e1fdb20b65b5dcebf052450ac8, 0x733659a8003b9182db029b4b68f4b2508a3d5d00800090300c02087f0290002743659a7f03b75c8c1029b4b68f4b2508a3d5d008000303021fc0a3f20016e739a450a2e182b44ebf, 0x68100800008080c03080141e0d3fb65bc6a4fad00eec0a1357683238c9828a1f00c00020481806100283cfed931854682c3781c00060127416e502800120601805fc0801275f8e8, 0x2020327402000100c14020001004ff01000080101038020002810080001804040f]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 666115 1751968 autsM_0 autsA_2 autsB_11 specs_11 [] 9 9 511 63 221 33 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1751968 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_2 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 1166112) = true := by decide
private def ptags_12 : List Nat := [0x1800f38b1001738b1c02d28b0c02d28b, 0x5a4710005e27101401748b1802d38b, 0x5687100056671000526710005e4710, 0x5e4810005a4810005e2810005aa710, 0x5aa810005688100056681000526810, 0x526910005e4910005a4910005e2910, 0x5ed210005aa9100056891000566910, 0x5e4618005a4618005e261800569310, 0x5e2818005686180056661800526618, 0x5688180056681800526818005e4818, 0x56691800526918005e4918005e2918, 0x569318005ed218005aa91800568918, 0x56652000526520005e4520005e2520, 0x526720005e2720005aa52000568520, 0x5e2920005ec7200056872000566720, 0x5689200056692000526920005e4920, 0x5e4628005a4628005e2628005aa920, 0x5e2828005686280056662800526628, 0x5688280056682800526828005e4828, 0x5e273000569328005ed228005aa828, 0x5687300056673000526730005e4730, 0x5ed23800569330005ed230005ec730, 0x890620100569348005ed24800569340, 0xb146201089462010b9062010b106201, 0xb4462010ac4620109c462010b946201, 0xbcc82010b9882010b1882010a988201, 0xb44a2010ac4a2010a44a2010bd08201, 0xac4c2010bd4a2010bd0a2010bcca201, 0xbd4c2010bd0c2010bccc2010b44c201, 0xb4e22010aca22010a4a220109ca2201, 0xac883010a48830109c883010b522201, 0x91ca3010bd483010bd083010bcc8301, 0xac8a3010a48a30109c8a3010b9ca301, 0xac4e3010bd4a3010bd0a3010bcca301, 0xac8e3010a48e30109c8e3010b44e301, 0xb4e23010aca23010a4a230109ca2301, 0xba0c4010b20c4010920c4010b522301, 0x9c904010bd4c4010bd0c4010bccc401, 0xbd104010bcd04010ac904010a490401, 0xb24e5010aa4e5010924e5010bd50401, 0xbd4e5010bd0e5010bcce5010ba4e501, 0xbcd25010ac925010a4925010b452501, 0xa4a250109ca25010bd525010bd12501, 0x92506010b5225010b4e25010aca2501, 0xb4d06010ba506010b2506010aa50601, 0x9c926010b4526010bd106010bcd0601, 0xbd526010bd126010bcd26010ac92601, 0xb4e26010aca26010a4a260109ca2601, 0x9a507010925070108a507010b522601, 0xac907010ba507010b2507010aa50701, 0xbd107010b5107010bcd07010b4d0701, 0xbd527010b5127010ac927010bd50701, 0xbd128010ac928010a4a270109ca2701, 0xaca28010a4a280109ca28010bd52801, 0xa4a290109ca29010b5228010b4e2801, 0x40b5229010b4e29010aca2901, 0x3c00000034000000240000000c, 0x6c0000005c0000005400000044, 0xbc000000a40000009400000084, 0xf4000000e4000000cc000000c4, 0x14c0000013c0000012400000114, 0x19c000001840000017400000164, 0x5640000055400000334000001a4, 0x59c00000594000005740000056c, 0x6bc0000069c0000068400000674, 0x9a40000099400000774000006c4, 0x9e4000009cc000009b4000009ac, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xbc400000bb400000aec00000adc, 0xdd400000cdc00000cd400000bcc, 0xf0400000ef400000dec00000de4, 0xf4c00000f4400000f3400000f1c, 0xf8c00000f7c00000f64]
private def c_12_0 : List Nat := [0x1d58e760012048813a8001c3704940ce150001c1c0e001d4ec770e83800fa8341c0e0e1b940ce07000562efb50b1c900e000560e0e03b1c0e000745c1c008e3e9e2290a8f0bc15, 0x39860da7203119946f250314606000f8a85751ad4e447251bd440b2a00198b62a0f800284c8f9307a138acf884418d450002ca607c7b140acf884410d0500077bb9dc00210790277, 0x5a949980b2627ca800399b88e544f95000b1629507c000701dc0e171391cce874ba9d6ec0a9d4ec5a0bb79be774a0c40c283c1e4300600038100f630a0005b493c1dc2858b147c54, 0x701d4ec772d05d28de6f8c4b654369c8f07c1f2d8a4034f9bc1a530631940ca518140a00589d02652001f07c57229d1460c2927d944b1f000dc73229f0005b0c1b8e63e2a1d024ca, 0x229750a2e10a1cf6352080030404c9f8222d622611839088001c0733870f2785da5830de5d14978972014800073c9e030a801aa90e2e16888ba60431e80252000dca0941f0001c07, 0x734924ae8933a64eea75bb00c80768146e501f19c90240805c38783c94882ba4a861bea91f91d5487170b0465d30214f6010080178971f8fc000e0399c38793c15d789708b7d5241, 0x290000ee0910b80d1d8fc7a412120800841e308b800070738246018444a151385c321b0e87c422205031083c6100801c0671e0c5666112018000e0485cec05000380f2370385c4e4, 0x208000e0182b8082527e405fb0281c10321e28184bc441e2498e49008001c077e3f4a4671b8f1424e362b95e1627a80d60d4f864a6450c80176730d14c00ba39064320055ab15a4f, 0x4aae87e1820aa576aa438b046853d8cc9a000c2a5763f2390400d1690286c000383838783c875c0527e1b0d6fd272846e3e120412443330d8ca9a3f93482b425a144e27000888c85, 0x3b3986c50743a5d43e080910048018dc020026a48a6110195d50bb0c00c005326af12e1154aec9e35429f8421100135548729a5c22a95d91550851614c00222ba29760a16a2ca600, 0x3e844000708a5cf27854aec9e3554214fc4110a544e00039e4f0110c2a576470880174a82304400073b284a46c27014000e0b8f4ce5e0f00c000707381c2e20085c38783c89dc805, 0x1f0902248291b09c180001cf0790e8455487108605aba541f90c4019994fa220880152bb108b0fa851f8cc467e1080176a95d2a08a210001cf27808af12e270c10174a84b1f86821, 0x6392488b011001b6dc6e96c060003b8002030c01842527e3f9ff000c878c25e190040018033805c76338dc420003c222509898b80c060001c1c1c3c1e40a090c0d8300003b806e50, 0x3839c0527e3f9ff00148f0bc1c3613902091f30c2008000380e017006042521119d663750814924e61ab95e0827a80d61b6834c282339914e41205b240a000604d962300078a061, 0x29c4d843030017abe5f95c0a000701dc001028200c1c049e0f2d1690280200070546e501f30cce10040000e0101b800b080342430771e250ea050000406e00282078773aa500a00, 0x28dcbc6712144885660304ae7001059640f0a2c53ac806828d21a0633c0400200e99e0a000380e1c2f38006c31483d64930db39aaaa0688cd26a27931506d6a008249b010000e52, 0x73bf5d0e903070040a0185088671e0c98eea75925d8c3773c0020050a04521400039c0e17138c0c1c290142c0a0c91142811482800b75290c14000383802e070b89c6060e3f1fa52, 0x1b0202c000701c025c05285023c33870f079320745e6346a3860150001c025f2e1206294050001c0722204c2510e1e4e23604018008d4723c60020001c1ce070b88020571b94a4fc, 0x18868005e33880320003838020231860380d22080c2180001c1c013186038022e0282a67308dc5e88448341a00039e0f21d0c0001c0701804045c481885e1f030282a610e024f271, 0x650e408000e9a4dc0b05800300b65288941266274740b00335484c0933136ca1c060000e0380c02022e17de4f37a3d42c18182445e1f0d070f071033d82a080b0000e022f9703261, 0x2fbc9e6f47a85960057b0202a4240a845e251e19120910e0c0c60b341b408a3370319aa40992d38ca1c0100007070040481179903825482446063059b4d05f1993d38695204c089d, 0x18828324202830000e0381006010117cb8150590862050c9583871058001c074f00c045c40a84402f1e2c0c8904889438281818c161b36ae54e4627ae14c2b058001c0701804045c, 0x3c9906c2f089400a712b02c000701170bef279bd1ea670c815ec50050001c070097c140c210700a712b020000707004045c0227816092c030c22f448206e050c810000700808be5c, 0x6c16410000081e30040000404040402d02a115004000700808b85f793cde8f5058ddecf77c015f209308bc409048834600b000380e1c049e0f236048001c0702004040a0e0242e78, 0xa1dca46c27034000b0403820c70b80c78940e0300c1e100080c00038201c0b0831c2e031e250ac1c061e10206211480c000201e3271011903e0c0001dc05c05800020804001acd7, 0x248f18e120001c1a118d850ee523613822000397cc84217a0422000081e340d000201c0b0387020c70b80c7894030141a5f01190842f40818000b040380e06028418e17018f1281c, 0x338f062c7291241a0003044ce0308800160d0401c06312917c931b638f0060005a05422a1e00c060003804100e0883db2da0917c848117a412226088001a080581a36143b878a45e, 0x481df8090001816fd04800080b018dc0c000181408060517a321e02000100e33a50200600038100b0187012101f0141805000100c0d02c6404030c80c000d058200c110146c2812, 0x28300e06008381004018945eb3322241e3b2aa4c0600008281314008000c078902400010482e2a0100024031600800140b020f0180003005840a000280a61028001204058c41400, 0x3008080200]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 746529 1166112 autsM_0 autsA_1 autsB_12 specs_12 [] 9 9 511 63 146 51 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1166112 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_1 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,5,4,6]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 513696) = true := by decide
private def ptags_13 : List Nat := [0x5e6710005a6710005e471000564710, 0x5a2810005aa710005e871000568710, 0x5e6810005e481000564810005e2810, 0x564910005e2910005e881000568810, 0x568910005a691000526910005e4910, 0x5a2618005e9310005aa910005e8910, 0x526618005e461800564618005e2618, 0x5e861800568618005e6618005a6618, 0x5a6818005e4818005e2818005a2818, 0x5a2918005e881800568818005e6818, 0x568918005e6918005e4918005e2918, 0x5e2520005a2520005e9318005e8918, 0x568520005e6520005e452000564520, 0x5e4720005e2720005a2720005e8520, 0x5e492000564920005e2920005a2920, 0x5e462800564628005e2628005a2628, 0x5a2828005e862800568628005e6628, 0x5e8828005e6828005e4828005e2828, 0x564730005e2730005a2730005e9328, 0x5e6730005a673000526730005e4730, 0x5e9338005e9330005e873000568730, 0x910620108906201005e9348005e9340, 0x89462010b9062010b1062010a906201, 0xbd862010a44620109c462010b946201, 0xb9882010b1882010a98820108988201, 0xa44a20109c4a2010944a2010bd88201, 0xa44c20109c4c2010944c2010ac4a201, 0xa4a220109ca22010bd4c2010ac4c201, 0xbd883010bd483010b4883010ace2201, 0xb9ca3010b1ca3010a1ca301091ca301, 0x9c4e3010944e3010bd8a3010bd4a301, 0xb48e30109c8e3010ac4e3010a44e301, 0xa4a230109ca23010bd8e3010bd4e301, 0xa20c4010920c4010b5243010ace2301, 0x9c904010bd8c4010ba0c4010b20c401, 0xbd904010bd504010b4904010a490401, 0xba4e5010aa4e5010924e50108a4e501, 0xbd8e5010bd4e5010a48e50109c8e501, 0xa4a250109ca25010bd525010ac52501, 0xba506010a250601092506010ace2501, 0x9c926010ac526010a4526010bd90601, 0x9ca26010bd926010bd526010b492601, 0x8a507010b5246010ace26010a4a2601, 0x9c907010ba507010a25070109250701, 0xbd507010acd07010b4907010a490701, 0x9ca27010bd9270109c927010bd90701, 0x94528010b5247010ace27010a4a2701, 0xa4a280109ca28010bd928010a492801, 0xb5249010a4a290109ca29010b524801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0xe4000000cc000000bc000000a4, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x774000005fc000005ec000005e4, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0xacc00000abc00000ab400000994, 0xbb400000b0400000af400000adc, 0xcfc00000ce400000cdc00000cd4, 0xdf400000de400000dd400000d0c, 0xe5c00000e3c00000e2400000e0c, 0xefc00000ef400000eec00000e64, 0xf3400000f1c00000f0c00000f04, 0xf6400000f5400000f4c00000f3c, 0xfa400000f9c00000f8c00000f7c]
private def c_13_0 : List Nat := [0x2a2e5be0063be5ba7b5c2e4a87b003e4c2e471b2158dd491ec801b3c1ec004c009b5ba00542a4a6c7001bce017630018cc756001f2fa48ab1f6fc7015daed87eb65fcda7fb75be91, 0xe114bcbf06070002d13af45a003ea109c1a55138006c070553efb003e58c1130a4474e471b21588a639ed747e6fad1f41a4207c4c6c4f854f60036aa8a66c0a8353efa003e58c02, 0x16cba3027001f2617238d90ac488e838642db1c3683420b838007cb18227b05ab4041c0e001f2c608985c8e3642b0161c4f37438007cbed74c60882d3c617238cfc4e0f8b55478, 0x2709cc8c70da0d082e1380038f930b91c6c8560c128273e97ca8ba5c014da4c28aa44e000e3e4c2e4718c128c8560b8f88541951724d1c280462743ab8342c5309c004d542a4a64d, 0x14c04f04516001aed82b80038db48be5b43a6ca287c780cb5db04c003e58c026fae070006295c4e007c985c8e30e09d8c2c0137d701c002bd280b22afd805516001f2617238d90ac, 0x160dc96645031816021c2c86c4a448e0004511084887a1c0015e94228b000f948871b6277238db50516366084e2bc0c521980a80441c000e1f2c613871b691828b1b50426364af03, 0x89381bcdc2e365b46100442227c00451cee373394f6006b385c4f08041a290e89c44c2000e0dc968a2b800383813ab190c965b344445271e18c0b010455a4c000704eac6432596cd, 0x3b8d8fd1c090e0011a379c184c309048001c3f0f0e47e000c06e5d4a0a8fc000e2856a4a3e8004eac64130ae38631ec227b004198cc3611595e9405915787b001861e7b899f1aed8, 0x250f5301300130266309800541b52aaca6a41584cbc130020d082e26000382f1b2605e0013ab1904c2b8e07c193c0e0001c13ab1904c2b8e192cb66a2874618b462331b3d9f44244, 0x3acc0e000e12d8e4d20098d81735904a09513000384b639009a5221a584c001c09d5e13638ac9c786304480926ea0568fa0d2104c1f3627c2a1300130362b0007070271f1e05e13, 0x70702703a8114301b8e8f04c1530986560380038381384c964d638ac9c26039b0be5229aa83e791f9092c07000718c4b638ac9a271b85c0c5e359c576501b240e8240eac0c60a, 0x229e83a000e09c6e646300808542f2ec6c7445874946b0e8000e2709938f0c6059157ec02a84c00071c1304613162fd8055098009823138a85a5f050e8c80e0aaf426006130cac0a, 0x2a88c001c0981c704c1588d3cc71512c7c940e80038071c09c26373231816020e89560042a179622e0717c260012830bc25000704e131b9918c020382c701d5815418c1601784844, 0x57884100f149800e000e2d46c4a4484c000780385ac091113812000e09c0e130e9398c0b11914f04b268916004281ac0e000389c3a4e6302c46451c15418c12f090887a120017ec0, 0x683d8b0f776be048104ca8c7e250001c1069368fc48000483d581d0004c0e087304c00130e03dca130001c10e3098001027078000e082e02400077102000076b385e10083024ae13, 0x1d14991d8511ea206ab8a4054b81400130e03c0ee9753b21aed1204132a31f89c002662898010b84c284c00098741e1c040240e37578e814e7748f1e2ca663a9e6ce763d19ef5, 0x35af84280430d85c653f80c06000483c50390b1682400048649ac70d878a07f068001e1c0481c10254531e0f0f841f04d13864562f188c89ccc12381608024028fd46aa0a14d4405, 0x63044143a1481514e82bba8f0eb769014a182520828000483c50393a01400090782006f280bc60457578e8525b018001009078704a8a2d8658e1b028a55e4d3a900480d550fd3412, 0x18003808052815e4b6380c1a1b35a182e203600c001c0402940af2580c0c5236050000f0481c100363044143a14a280ac42b05428683614c866b3c0109ab6050001013078243803, 0x483c3803043c5e4221b934b6c6058296206291b014000e03c1203043c5e4221b96d8c0b26838aa6c5814c086b05000140301800121c0782140af1b92c9af1790517636480840674, 0x3a0c9a0720b0003a0903820060f0e0508cf17932998ce67889824834038b632683451cd21b34d64d46a85400074da70921400020120378bc844c7051e01a0a0001c809b4e1241a00, 0x59e004ad0882848104d2987e180000c120f0e0200e0a78bc84414121182a210b0dcc874630086cad5d8442006531a07e494e85400030e81c10090787028f17932998ce678890436, 0x11054f05d6302c04ad0c1d5a01b080ec341500188b21a0d000380f03824100378bc844152eb18f0020c1d5380b568446e0a4d2983442399b0680e4406c000901821e2f211054bac6, 0x211ccd01f071d98206108582c000481c10030aaa4d40a78bc844782e82c049e08860209a53108d00e032c43400038202aa9349c4da17211a030000e81c38090400de2f2653319ccf, 0x9b9c0a00048200e0378bc8440a0a9a950a90d0508c874f0c8c818088414c164ca75260523804a2a7582ec9e010001c1003048282a6a0d0508c9e438c8c8110c0414ca978bc84431, 0x300010030631804045801000070400c120f0e31828461188892680730442133a0d90402032c40c000191c2846190cd1813000280a0175828000a0e03dd40a000140213740280001, 0x88410e9a530fc04000a0180c000e0040a07078240646118880c5b1b8c8741343a741a3f3729824a75b9280c00038200609078702846118880c670b9a090c11081104363a0c86a8d, 0x80004031180800020480c44020000410c602000080132004000200824320100010380f1b810000403250080001014122902000021c0182810063c17496c605bb5dc02022b5de71, 0x10200c040b]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 666115 513696 autsM_0 autsA_2 autsB_13 specs_13 [] 9 9 511 63 135 35 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 513696 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_2 hmB_13 chk_13
private def autsB_14 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6],[0,2,1,4,3,5,6],[0,2,4,1,5,3,6],[0,3,1,5,2,4,6],[0,3,5,1,4,2,6],[0,4,2,5,1,3,6],[0,4,5,2,3,1,6],[0,5,3,4,1,2,6],[0,5,4,3,2,1,6]]
private def specs_14 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6)]
private theorem hmB_14 : autsB_14.all (isAutWord 7 2038432) = true := by decide
private def ptags_14 : List Nat := [0x3614b0003604b0002e04b0001e04b, 0x5a6b5000526b5000564b500003a14b, 0x5ecb50005eab50005e8b5000568b50, 0x5eb258005eb450005e9350005eb250, 0x5a4d6000564d60005eb458005e9358, 0x5e6d60005a6d6000526d60005e4d60, 0x564e60005ead60005e8d6000568d60, 0x5a6e6000526e60005e4e60005a4e60, 0x5ed260005eb260005e8e6000568e60, 0x564f68005eb460005ed360005e9360, 0x568f68005e6f6800526f68005e4f68, 0x5ed268005eb268005eaf68005e8f68, 0x5a507000565070005ed368005e9368, 0x569070005e707000527070005e5070, 0x5ed270005eb270005eb070005e9070, 0x5e5078005a507800565078005e9370, 0x5e907800569078005e707800527078, 0x5e9378005ed278005eb278005eb078, 0x5e9380005ed280005eb280005eb478, 0x529020004a90200042902005eb480, 0x4b102000431020006a9020005a902, 0x6b9020006b1020005b10200053102, 0x421820005c902000541020004c102, 0x621820005a182000521820004a182, 0x531820004b182000431820006a182, 0x4c1820006b182000631820005b182, 0x52a0200042a020005c98200054182, 0x542020004c2020006aa020005aa02, 0x5ca82000542820004c2820005ca02, 0x4290a0005cb02000543020004c302, 0x6a90a0005a90a0005290a0004a90a, 0x5b10a0005310a0004b10a0004310a, 0x5c90a0005410a0006b10a0006310a, 0x4a18a0004218a0006590a0006510a, 0x6a18a0006218a0005a18a0005218a, 0x5b18a0005318a0004b18a0004318a, 0x42a0a0005c98a0006b18a0006318a, 0x62a0a0005aa0a00052a0a0004aa0a, 0x5428a0006520a0005420a0006aa0a, 0x5cb0a0005430a0004c30a00065a8a, 0x543920004c3920005cb8a00065b0a, 0x65a1a0005ca1a00065b920005cb92, 0x543b200065aa200065b1a0005cb1a, 0x10440000102c0000101400000ffc, 0x11240000110c0000110400001054, 0x117400001164000011540000113c, 0x11c4000011b40000119c0000118c, 0x15640000154c0000154400001324, 0x15ac000015a4000015940000157c, 0x1604000015f4000015dc000015c4, 0x18ac000018940000187c00001764, 0x19a40000198c000018d4000018c4, 0x24340000242c00002424000019b4, 0x2534000024540000244c0000243c, 0x255c000025540000254c00002544, 0x26540000257c0000256c00002564, 0x275c000027540000267400002664, 0x27840000277c0000276c00002764, 0x298c000029840000297c00002974, 0x29ac000029a40000299c00002994, 0x29bc]
private def c_14_0 : List Nat := [0x5800b2becacdcbccca00e9e3d84d4ce40709a0e400e3d8d3e4e6d59ee400e3e4e40057f2f38ded8d00eceded00ef23f300576715f200537d067d00e9eaec0606, 0x8dd589d67e8e16d7310075d253079ea009eb56edf08d00f24c4d2f156590a95209312b44d58979957a1f3100ced8e3e9ea8de4acca06d19f0709a2eef358cfd0, 0x9e8d007e79429e00d20e9900d8544f8d0b5752428d008275428d00537c5cb12324a6b2bdbec9adaeb0af75007c991e5300557f094c0053f24d4c75d2d3316139, 0x378d0076a74c098f16dfdea98e374237008e95373700d5dbd3d9a900769f09a7008a903aa2001323296b1c8a5f4c098d8f162da7961fa0008dd2d39909d55752, 0x44396c96093700627d76a737099e3700e29ee1d5e0d39e008e627dce4d45ac7bca37a54d005156458e007d5862f2231352f13176a061a28d5f653a8d00627d8d, 0x96161f5d88084c004c0f0957527a444c002d498f7b096c00bdbebfc9c2c0c14d008d7d5862f23752241ea6b1393700b2bdbec9adaeb0af39008e4d8037370037, 0x66c002f30aa5800526e241e3937b14c005c870637002324a624007d3131005862f28d37616e29152f308ec36bf14d31a6a5761d8b606c4c7b904531004c098f, 0x9166a02b7295080800688808a00056651c2e6d9400908d2e8e007b971c8d00e3736700316761356100b2b3b4bdbeb5b6870031f24a4b405861356c58006b94, 0x2d004e78060600314c5808b7374987618d242d574a4494648f0908003158b737876124574008080067374a4b8e940908960800099c7a069e1f08326888d3d508, 0x510952002d0832394461062987b8b9babb4b4c0779482b7a961a4e8f4e007e88364e00d2d307d50700d8594c0018bc4b0037b14400a4a3253200080631575240, 0x7848a1b300029302f6ea83c2f00082d3239444e6e3b6106315f6d1b3e563100082d323944618706314629b8b9babb4b4cd207792b4e521b9309655f334e007b, 0x614e6e3130071a220907005e89090900082d32394461064e6e3b2f87b8b9babb4b4cd2313009077e797a7f410700082d32394461064e6e3b2f87b8b9babb4b4c, 0x8d1a0b1c6d22007b510b1a007d831a161f229b81341600201f9b220008715d21168916000d086f9a1f1a00ec10100007090d00e90d090007990800082d323944, 0x17368f7f19212d16000d086f711c1700070d080feb10030c0a162f176f711c1600081f7f853620638b1717000d070feb100a96899a221c2c2d2f008a5f0b2d00, 0x200b125f9c1f1200ee8aeb1f0f7320001a2c17eb56ed43ee8f121f001a0b0f80644317000d070f16561aeb100a3e629f28432d9638100008070a0f164c542f, 0x110400090e0f0a72566a2f2a3000898f382f0009739c0a2e00096b538c20730e0f72512b2e6a2b00ef096b125320730f515f56452e92120009494851720fd220, 0x6228101210002d090f0b707690381200141d8b600c100007161006040500096bef04edeb0fd2e573d9e620da53110400ef096b123b2b2e1f30d201020b0c0504, 0x90f16705538190016191d6d970b160009212f700a1d00092d21700e0f0a6a742f962a16000d07100513376922192c501400080d0705020c010b1a8086043e, 0x7d4a0912335cb114391aa4a382251200097d4a5cb139a4a32582161400096d970f0bd25a82592512000710142d121c6c10000d08071005010b2d901c193e1212, 0x2a107751431000070d0f175a751000070d08054c5bdd0fe5d4e6d5dc0500080dd90500080d070501020b0c107d061290a13f989d283437020007067d123e1200, 0xc9394dca4f44c4cec8c5c7c610000708050f0a525b5626a6394d441206c31200463e537d1200070d05257a7f10120fe55ae6e7e8050008745643120008484163, 0x3000501233239447d8c923505000d07080123275a0f59181b6a050007080d05120110254c14a539441e8c0b118401002315a5b78714000d07085a5550240410, 0xebed1c139a6538217f1000eff013f11000516d133a650c003b3cab0b0003057d0640060002017c0500020182030001030100070d082327595a260f03050a0c85, 0x804061c0400010607040400016c08000205480200010d08720200030d050240474662298c0101000701060b0a010009996f373d700f516d0c10820a0a0010e9, 0x2030d017301000401050307060300090e0f726d4245770600]
private def chunks_14 : List Nat := c_14_0
private theorem chk_14 : checkSymLeaf 1581345 2038432 autsM_0 autsA_0 autsB_14 specs_14 [] 8 8 255 63 157 29 ptags_14 chunks_14 = true := by decide +kernel
private theorem solve_14 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 2038432 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_14 hmM_0 hmA_0 hmB_14 chk_14
private def autsB_15 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_15 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_15 : autsB_15.all (isAutWord 7 2072224) = true := by decide
private def ptags_15 : List Nat := [0x5e2b50005a2b500003e64b0003b34b, 0x5a6b50005e4b50005a4b5000564b50, 0x5eab50005e8b5000568b50005e6b50, 0x5a4c5000564c50005e2c50005a2c50, 0x5eac50005e6c50005a6c50005e4c50, 0x5e9350005ed250005eb250005ed150, 0x5e2f58005a2f58005eb450005ed350, 0x5a6f58005e4f58005a4f5800564f58, 0x5eb258005ed158005e8f58005e6f58, 0x5eb458005ed358005e9358005ed258, 0x5a506000565060005e3060005a3060, 0x5eb060005e9060005e7060005e5060, 0x5e9360005ed260005eb260005ed160, 0x5e2e68005a2e68005eb460005ed360, 0x5eae68005e6e68005e4e68005a4e68, 0x5e4f68005a4f68005e2f68005a2f68, 0x5eb268005ed168005eaf68005e6f68, 0x5eb468005ed368005e9368005ed268, 0x5a507000565070005e3070005a3070, 0x5ed170005eb070005e9070005e5070, 0x5ed370005e9370005ed270005eb270, 0x5ed278005eb278005ed178005eb470, 0x5ed180005eb478005ed378005e9378, 0x5ed380005e9380005ed280005eb280, 0x6b182000631820003b182005eb480, 0x651820005b9820005398200043982, 0x62a0200042a020003aa0200065982, 0x652020005ba0200053a020006aa02, 0x63282000432820003b28200065a02, 0x4c38200043b0200065a820006b282, 0x4990a0004190a0003990a00054382, 0x4210a0003a10a0006990a0006190a, 0x4c10a0006a10a0006210a0004a10a, 0x4398a0006b18a0006318a0004318a, 0x43a0a0004c18a0005b98a0005398a, 0x5ca0a0004c20a0005ba0a00053a0a, 0x5430a00043b0a00065a0a0006520a, 0x5438a0004c38a00065b0a0006530a, 0x42a1200065992000651920005cb8a, 0x652120006aa1200062a120005aa12, 0x65a92000652920004c29200065a12, 0x5439a0004c39a000543920004c392, 0x4c3a200065aa2000652a20005cb9a, 0x65b2a0006532a0005cba2000543a2, 0x4c3b20005cbaa000543aa0004c3aa, 0xffc00000ff40005cbb2000543b2, 0x10440000102c0000102400001014, 0x1544000013240000110400001054, 0x18840000177c0000177400001764, 0x1984000018bc000018ac0000189c, 0x1dc400001ba40000199c00001994, 0x1dec00001ddc00001dd400001dcc, 0x1df4]
private def c_15_0 : List Nat := [0x31005e5152ab5e0054ab6c5515ad3c645c4fb05e005c5e60b45c003cd366403c0038c062a9674a4675661a660038a7a846d3001519d21500cc78d2005450ac54, 0x356060001f2425336d9f070e79781860000ebf0e006c9e51ab573526279891b70dd219755c4e95350097b7230d33d2281291815335005152923300313335a5, 0x3e4647010100877e2d2d003132a4bd004c49cb9362bab7b8bcb9bb4c0072bdba0083b4b4007e67d3b400837e3a6700b7b8b9c1c2bac35a00585656005a56b156, 0xb0bf005697b75ab43101c872a92a5787bd407b0100b1b259a900975a9e4c745083b7b8b9013986039a872a62babbbc0100443e9ba936469a9a007b858bbd2d42, 0x9e42399a7d875c7403010008cc78be03030031567b8532bd2d423e9ba7474200bfa97e67b43e5a88c2005657bf31835152abbf0057569ea45283bd7b40875c30, 0x35c7463203fb13dc062392a20007ab73900010831827d5239117b0800116d9f0e79781811009f6d1111007e8367b4527b855a822c88864308005601bfa9c231, 0x88633d0f00208367b451527bc15a6f8ea1980f0a790f0001207b11325152a12000208775456820003f177978186800cc17161869684817000ec0c17e9f383f00, 0x8e020001080f975ab4202c84026d3f13d20100343151523aa1a087304e5c4d2e0202003111325152a12c007b85112dd32000030f318367b4527b85c15a6a6c2c, 0x1c20009798261d003154577e081d802c2e200800404445669f31329b2e005a8c2c001d0f1d00920603cf90ce3b127c0f00553cad08005e51529e316001b41d5a, 0x2734d7564a93a3ec0653a00026b9c549e6c1008005e5702549e6c15755c0830242592964f02001d802cb7b82e4ab962babbbc3000becb200411754a2e00bec8, 0x1b40f6f0502000c250c002325279725000c33280c00515233913b75150c710c005c4e953b0008529e6c3a1002cc12a23151ab5baa53ae81b421020008526c15, 0xacad530800025651520105b43182a136a0087114754d4a4eb50500021e56150675734d0800c15a6fae8e536e8d0a05000851529e6c313acc1012a50d020c7e, 0x1b05000508025c4a0dcb7262383d2d869c1e0d004acb72627738060d00877e5c0d3d7406318237c1c45ac77fc62ac506008663060d0005080256758768d3450a, 0xb755c4f9608000508242502560c54925591269907040b790b000256050c085480302e75d2150a080009188f70530a000205080a5c4a0dcb726280383d2d8693, 0xd218050005241f2008a9d2992609643e8a894805000224255c0596995d61b7b52a9f081f05001cb1b25908005c242696956105000256050802000c2554082492, 0x9f0e19d20c000b9798260b00b723b88286b929cb62babbbc0b00504c115758b04b2b9d090002056d9f070e09d207001d116d9f840413d2070002056d9f070e79, 0x623e09007b2ed350640b6c4a72623d0900857b090b0e5811d3514d6415711a1679be0404007b9e6c35100c0d2043650e005720d219645cb05d6194af220d006d, 0x81c7204096c744904000c400d090007051d08571cb3565a04090d040041218b09007b2ed204091879160b11500a04005758760b007b2e0911586c745c496472, 0x702040180115632a457a99e2c5c4987cb623e0a003e09a7a846090005079a4509000507a957a4b33659a3080005310700040283050005040400021d5a075620, 0xaf07005c5db00b00a5a6340a000504bd2d5773070005c062392a030004010301000407050280113256a4575ba96ba342cccd34d1d00a74af032f7d8745030005, 0x43f0c0009026d0b00075609000204076d0c3f74d25c18877917084543a70700476808000408090787155c74070001040509640306070a2acb770b5d5bb65f5c, 0x3048703000305022a030002050a02000902110200010c7203000d01040787060301000d04090b0717083d45a707000d0c790d000d0b180d000cd20d000b09, 0x403014301000102ca0100010cc90100030b0d1704]
private def chunks_15 : List Nat := c_15_0
private theorem chk_15 : checkSymLeaf 666115 2072224 autsM_0 autsA_2 autsB_15 specs_15 [] 8 8 255 63 146 28 ptags_15 chunks_15 = true := by decide +kernel
private theorem solve_15 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 2072224 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_15 hmM_0 hmA_2 hmB_15 chk_15
private def autsB_16 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6]]
private def specs_16 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_16 : autsB_16.all (isAutWord 7 514720) = true := by decide
private def ptags_16 : List Nat := [0x5e4710005a471000564710005e2710, 0x5e871000568710005e6710005a6710, 0x5a6810005e4810005a481000564810, 0x5e2910005e881000568810005e6810, 0x5a6910005e4910005a491000564910, 0x5ab210005e891000568910005e6910, 0x5e461800564618005e2618005e9310, 0x5e861800568618005e6618005a6618, 0x5e8818005e6818005e4818005e2818, 0x5e4918005a491800564918005e2918, 0x5e891800568918005e6918005a6918, 0x5e4520005e2520005e9318005ab218, 0x5e2920005e2720005e8520005e6520, 0x5e8920005e6920005e492000564920, 0x5a462800564628005e2628005e9320, 0x568628005e6628005a6628005e4628, 0x5e6828005e4828005e2828005aa628, 0x5e9328005ab228005e882800568828, 0x5e8730005e6730005e4730005e2730, 0x5e9340005e9338005e9330005ab230, 0x910620108906201005e9348005ab248, 0xb94620109146201089462010b906201, 0xb9882010918820109c8620109c46201, 0xac4a20109c4a2010bd4820109448201, 0xb44c2010ac4c20109c4c2010b44a201, 0xa4a220109ca22010bd8c2010bd4c201, 0xa48830109c883010b5222010ace2201, 0xa48e30109c8e30109c8a3010b9ca301, 0xb5223010ace23010a4a230109ca2301, 0xa49040109c904010ba0c4010920c401, 0xa45250109c525010ba4e5010aa4e501, 0xa4a250109ca25010b4525010ac52501, 0x9a50601092506010b5225010ace2501, 0xbd906010bd506010b4506010ba50601, 0xb4526010ac526010a45260109c52601, 0xbd926010bd526010a49260109c92601, 0xb5226010ace26010a4a260109ca2601, 0xa49070109c907010ba5070109250701, 0xa49270109c927010bd907010bd50701, 0xa49280109c928010bd927010bd52701, 0xa4a280109ca28010bd928010bd52801, 0xb5229010ace29010a4a290109ca2901, 0x34000000240000000c00000004, 0x840000006c0000005c00000044, 0x13c000001240000011400000094, 0x33400000174000001640000014c, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x6bc0000069c0000068400000674, 0x89c0000089400000774000006c4, 0x8ec000008dc000008c4000008a4, 0xbb400000994000009140000090c, 0xc0400000bec00000bd400000bc4, 0xcdc00000cd400000c2c00000c1c, 0xdd400000d0c00000cfc00000ce4, 0xefc00000ef400000dec00000de4]
private def c_16_0 : List Nat := [0xa9aaabaccb64ba61cdbccebdcfc0d0c1d1c3d2c43c3900287125366b3739a76c512c3700282e2a7225a751385c1a1e89380036386c3800a6a8515100a5a652a5, 0xd159f36003625b25334766b22282a239f6c0071722e6b00e0a5284154676836195c360028133871a9aa25abe0375c1aac3912188c7e6360414100e0e1e2e3e4, 0x1c6b25006c2ca9aa251aaba5ac2841375a5468195152a735165e2800517c8a8b7d4051007173281c2d742c208e2c00b2ca1a6c003625b25334765c6b28226c59, 0x93914d1c4a94204c7020006c1acb252e1e93914d1c9472cc21964a4c701e006c251ab3b45356b53ab67ab7491a00366c28254138676819250036281e2aa58d25, 0x9391624d64901484230c86216b731b1e00251a85cc211c00256c1acb1e209628911c71cc211a0025207a1e1a4e3f921c3d6e28001e1a204e4b921c4a6f20001a, 0xcacb1c1b6b1b00cacb1c251a85221d1b7383922d26748f1f1b00251a8522732d1b748f242b26a01b00251a8522cacb1c1e2e23741d9027299f1d00ca251a85, 0x56b3b4b5b6b7427a335c6768191d001b251a856ba921d4d5dbd6dcd7ddde1cbabbbcbdbfc1c21d1e437a335c0b6768191c00a3a4501e0057c41d00d8dfd9da1c, 0x1e21b2b3b45356b542b67ab7335c1d04951f97230d591a00131f69112004029d1f001311186a0f984f079d20001306196a12059e1f001a25851c221e21b2531b, 0x425f61444710027916a0111c0095971f10001095131196a11b0e0e000408981b000402969913170ea010001ab9d3d4e010011b01006d96421b00251a851b1c22, 0x39e12149f070069186a0e0b09020408079c130f02000911a10f001716a107009699131702079c02001a69186a0e0f1e1c1b6d425f80480e001a69186a0f1b6d, 0x102071513196a0b0a059b03049a050001196a06059a05000102196a070406080b0aa212149b07000102070604196a9597120d0ca208000102196a960b0d10, 0x48080002040305062fbabbbcbd5634a5be51395212897b8c3e7e0700a9530600b8b92f05001a5804001a5503000102020002196a07131505959f03040d0c9a02, 0x4d3b9480400b00040305062f92754030800b0002040305062fbabbbcbd56bec039c118c36063c43b30750a00040305062f6130753d3c660900040305062f7f80, 0x40700010306000201676819010002030405062fbabb3307960843090a1802000a02040305062fbabbbcbd600bbfc1c2c430753b3d650a00040305062f60630b, 0x203040930055d75672f3d0d82473c8131770c4488030002040330753d055d2f483281783b4546870d000b07083d0b000a025b0b00060708300a000108080001, 0x804bb08000603ba08000507e4050006035607000406072f06000103e305000104063401000a03025d040007060503000b018501000108074301000801030100, 0xad0300030704ab03000704aa03000103c90100010506c80100050704c70500050708c605000603c50500020508af0200050802b00200020ab102000a02540200, 0x2030106ae0100010603]
private def chunks_16 : List Nat := c_16_0
private theorem chk_16 : checkSymLeaf 666115 514720 autsM_0 autsA_2 autsB_16 specs_16 [] 8 8 255 63 103 33 ptags_16 chunks_16 = true := by decide +kernel
private theorem solve_16 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 514720 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_16 hmM_0 hmA_2 hmB_16 chk_16
private def autsB_17 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,5,6],[3,4,5,0,1,2,6],[4,3,5,1,0,2,6]]
private def specs_17 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private theorem hmB_17 : autsB_17.all (isAutWord 7 2071920) = true := by decide
private def ptags_17 : List Nat := [0x526b50005e4b50005a4b500003764b, 0x5ecb50005eab50005a6b5000566b50, 0x526c50005e4c50005a4c5000524c50, 0x5ed150005eb150005eac50005a6c50, 0x5eb350005e9350005ed250005e9250, 0x566f58005e4f58005a2f58005ed350, 0x563060005ed358005ed258005eaf58, 0x5e906000567060005e3060005a3060, 0x5a2e6800562e68005ed360005ed160, 0x5a2f6800562f6800526e68005e2e68, 0x5e8f68005a6f6800524f68005e2f68, 0x5ed268005e9268005ed168005eb168, 0x563070005ed368005eb368005e9368, 0x527070005a5070005e3070005a3070, 0x5eb170005e9070005a707000567070, 0x5eb370005e9370005e9270005ed170, 0x5e9278005ed178005eb178005ed370, 0x5ed378005eb378005e9378005ed278, 0x5ed280005e9280005ed180005eb180, 0x4b1820003b182005ed380005e9380, 0x4b9820006b182000631820005b182, 0x42a020003aa020006518200053982, 0x6aa0200062a020005aa020004aa02, 0x3b2820006520200053a020004ba02, 0x632820005b282000532820004b282, 0x4c38200053a820004ba820006b282, 0x4990a0004190a0003990a00065d02, 0x4a10a0003a10a0006990a0005990a, 0x4b18a0006a10a0006210a0005a10a, 0x4b98a0006b18a0006318a0005b18a, 0x65a0a0005c20a00053a0a0004ba0a, 0x5c1920004c38a00065b0a0004c30a, 0x5aa1200042a120006599200065192, 0x4ba9200065a120006aa1200062a12, 0x65b1a00065a920005c29200053a92, 0x4c3a200065aa200065d1a0004c39a, 0x65b2a0005c32a0004c32a00065d22, 0x65d320004c3b200065d2a0004c3aa, 0x10140000100400000ffc00000ff4, 0x10440000102c000010240000101c, 0x113c0000112c0000111400001054, 0x132400001164000011540000114c, 0x17640000155c0000155400001544, 0x1ba40000199c0000199400001984, 0x1ed400001dc4]
private def c_17_0 : List Nat := [0x2004b4d956644067d176e1e2089170046484c004e4c4a974a00b36553ad602d578e518c752c313548956645055b856c0d0d004748964800ad606000655329b3, 0x4e009c9a7d00a2a3a49b9d4e000d4a5276988c4d4b2d01025c3617ac40575d27069479160d0040419140003f3e9017004a984d4b014c619206457d940242b117, 0xd0011136802000d2e534a984d4b017d5c4c924445946442027e196e1e208901000d2e534a984d4b013617ac9e40574e5d28a694a7277d517579057d004e997d, 0x7751a232b0065710e863d25917c773e1a7b1a005264284600b168020d1500101215681000134c424363940f14685961123a5b2000ad020d6766461300141569, 0x2a004b3a5e50264b000f1468125b4b9e5d4e413da686a70e218b41003e354b003d4fa1a09f4e3e00a5b04f3d0001101511690db2209846526466572e2b504d77, 0x120630f140268124128562a5d38863c251a7707280001630f14680e0b84237580072f7738000f146812024128564a4b5f3f2686500e0b388a622a806b2d0377, 0x2f0e0b800100011511b22b0f574a106920751a23140001204a282751750f1407026877122e562f184b5f3f860e0b800f002e140f5d59251886700e228218004a, 0x1814ae070320647e1b167f0300a914ae4f0f1d3572851b167f2000a9020d5e555d542618000faf14006a990f000120101511b2692b4a0f571407772d2e255686, 0x8185935537588309010030338d16000301a914ae4a98045c4243940400a94faa363bab5e407a5d7904040001a94f0f02550d543103776e1e03001001a9026915, 0x4f496502180300344965020d036812691a0777252d2e868e0b0e2f800200020d681269495554317707711c0f030001a90f144fae0304655342431694961d442c, 0x664505966c74191f7382220400a903030001aa0f144f1cae490342430484961d34446418ab8a530a162c68768e063278030001a914ae4f0f1c42438b040001a9, 0x53ad6057044c2d66956d441c6789880c0400ad6002491353ae142d2e8e2c672534045a471966730588890c04001c218205006049ad021353252d2e8e2c314895, 0x11690db24b5f3f2686500e213987080099a86f3e4934024243298f53773524527608080001051511b23e0206000315110d10134c434661595b3a05000103b365, 0x20001b0050001600400013d0200020149010001041511b205066057020200030405101511690db246065e5d172a0886278e0e2e6d7707060003011046080515, 0x201039e01000104053e01000204054e]
private def chunks_17 : List Nat := c_17_0
private theorem chk_17 : checkSymLeaf 666115 2071920 autsM_0 autsA_2 autsB_17 specs_17 [] 8 8 255 63 70 31 ptags_17 chunks_17 = true := by decide +kernel
private theorem solve_17 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 2071920 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_17 hmM_0 hmA_2 hmB_17 chk_17
private def autsB_18 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6]]
private def specs_18 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_18 : autsB_18.all (isAutWord 7 1305376) = true := by decide
private def ptags_18 : List Nat := [0x5e6710005e4710005a4710005e2710, 0x5e2910005e6810005e4810005e2810, 0x5ed210005e6910005e4910005a4910, 0x5e6618005e4618005e261800569310, 0x5e4918005e2918005e4818005e2818, 0x5e252000569318005ed218005e6918, 0x5e2920005e2720005e6520005e4520, 0x5a4628005e2628005e6920005e4920, 0x5e6828005e4828005e2828005e4628, 0x5e4730005e273000569328005ed228, 0x5ed23800569330005ed230005e6730, 0x5ed24800569340005ed24000569338, 0x89462010b9062010890620100569348, 0xb44a2010b9882010b4462010b946201, 0xaca22010a4a220109ca22010b44c201, 0xb44e3010b9ca30109c883010b4e2201, 0xaca23010a4a230109ca230109c8e301, 0x9c904010ba0c4010920c4010b4e2301, 0xa4a250109ca25010b4525010ba4e501, 0xba50601092506010b4e25010aca2501, 0x9ca260109c926010b45260109450601, 0x92507010b4e26010aca26010a4a2601, 0x9c9270109c907010b4507010ba50701, 0x9c928010aca27010a4a270109ca2701, 0x9ca29010aca28010a4a280109ca2801, 0x40b4e29010aca29010a4a2901, 0x11400000034000000240000000c, 0x1640000014c0000013c00000124, 0x564000005540000033400000174, 0x59c00000594000005740000056c, 0x89c000008940000088c00000774, 0xdd400000bb400000aa400000994, 0xefc00000ef4]
private def c_18_0 : List Nat := [0x3b3c0d0d0042434417170050550f2b560050592755002d5d7d28742b710e546d6e555400326f5500327054005455562b2b0032755d0068723232005d5e5f2d2d, 0x75b3c006162632f2f0032241822472a1f79390d0c3b0073260d250c38240006050d06007f050500323335191825234e241a481a00117c3a004b4c4d2626003a, 0x31290032173b79696a6b74752b50593c2a2857291041280032790d2b50592a1b39330c3c0032696a6b26797b7c0d2b3a1a063b3c3f033b002f053b0d3f0c3d04, 0x1000100f0f001614134510155310002b20313b0037330f3100595455562028003217696a792b0d6b3b28201c1333470c2a392000262b2930524a202000646566, 0x7e01002f4922732419410059494134261933313711510e19003218223137511f4100322d161056122f116c36340d220c491b31372b271000321429581c0f1247, 0x491823342f111b0032181900321b10003337283b0e176c31161210190d36400202005527491f73262421234619190032102d46411b33010d0c3d04075b100001, 0x1030d010002102d5d7d1b74501a19492c160200212f111740161600122e175a112100025d7d741a1954491b00323335181a00021059491973261a1b1000321b, 0x50d0c0a3d0b0760050002100605160d490c013d07045b0200062f2422160010025016283c10005955012d1600022d100159100032062f052d75017449221000, 0x9050009100900021217203a111382817a100002092f1114170900022f05294f063133171109000233350607070032800d291826254a38090700321c06000206, 0x9020606000f070c0f00080d0f0007020908080007020909000e07070005020e061347170f0e000229093014671720150e371d1e3e0e0029800a0d09000507, 0x2d01000205062702000207010100020e3f02000206051f020006020e0302003273740d757677781c330c0a243d3f0b04035c03000f08052b392a060006054705, 0x102]
private def chunks_18 : List Nat := c_18_0
private theorem chk_18 : checkSymLeaf 666115 1305376 autsM_0 autsA_2 autsB_18 specs_18 [] 8 8 255 63 83 20 ptags_18 chunks_18 = true := by decide +kernel
private theorem solve_18 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1305376 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_18 hmM_0 hmA_2 hmB_18 chk_18
private def autsB_19 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6]]
private def specs_19 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_19 : autsB_19.all (isAutWord 7 1305376) = true := by decide
private def ptags_19 : List Nat := [0x5a4810005e2810005e6710005e4710, 0x5e6910005e4910005e6810005e4810, 0x5e4618005e261800569310005ed210, 0x5e2918005ec818005e2818005e6618, 0x569318005ed218005e6918005e4918, 0x5e2720005e6520005e4520005e2520, 0x5e2628005e6920005e4920005e2920, 0x5e2828005e6628005e4628005a4628, 0x569328005ed228005e6828005e4828, 0x5ed230005e6730005e4730005e2730, 0x56934000569338005ed23800569330, 0x89462010b90620108906201005ed248, 0xb44a2010b9882010b4462010b946201, 0xaca22010a4a220109ca22010b44c201, 0xb44e3010b9ca30109c883010b4e2201, 0xaca23010a4a230109ca230109c8e301, 0xba4e50109c904010ba0c4010b4e2301, 0xaca25010a4a250109ca25010b452501, 0xb4506010ba5060108a506010b4e2501, 0xa4a260109ca260109c926010b452601, 0x925070108a507010b4e26010aca2601, 0x9ca270109c907010b4507010ba50701, 0xa4a280109ca28010aca27010a4a2701, 0x40b4e290109ca29010aca2801, 0x3c00000034000000240000000c, 0x124000001140000006400000054, 0x174000001640000014c0000013c, 0x1ac000001a40000019c00000184, 0x55400000334000001d4000001c4, 0x594000005740000056c00000564, 0x79400000784000007740000059c, 0x89c00000894000007bc000007ac, 0x8f4000008dc000008bc000008ac, 0xab4000009940000091400000904, 0xcdc00000cd400000bb400000abc, 0xdd400000d0c00000cfc00000ce4, 0xe2400000e0c00000df400000de4, 0xe6400000e5c00000e3c]
private def c_19_0 : List Nat := [0x186c6d296e38192b262a014b3c310f13567270710f0058595a2b2b00536f38004f505129290060443b19361241133e37005f5e2d36003637380a0a0060732e60, 0x440f0060150a0f61626364652a6618443b199136921b1293949596971a113a0f00600f6162630a15888f2b898e8d198b4401310e0b4b2a00600a1568696a6b37, 0x4005b5c5d2c1b000a1505095b39061a00332f157f1a0e8015002f33157f0a30204a8182838485860c283e520d1a002f330c0c000b1c30150060150f87901819, 0x315200a05095b39061a000f047a031c42040003677a2f330b0300038a0300600f0a7e04207d421c7b297c285235092f0c0d3e04000a0f1a421c29284c35041b, 0x282652270d3d0d00040f1a3b202a113f401404002a121c0a11133209330c0d4e1100413e132a00601a043b1c0f616210638c0b8b420e20006790101c000f4455, 0x7404000f0403872b0a0c010300040f117a0325420300040f0a0c010939020d420506571100252935280d00332f0c250b6c2e3068696a6b0c00332f290c0d0c00, 0x5509343923083b361008000304301400120403781200126013771200600a1304180c42090d0d0012607613000304751200040a0a00030f1100464748240f0003, 0x798b922993949596972d454d1d1000600312080d550b2f31191079080029281e52461f10001314600a04100b914a299228934d942d9597960b000a030411140d, 0x3041108070a09053439230644010257010010072f330b070003041108140a090705341b54230e013b07000d08080055084210080011030a0460141312198c91, 0x201074401000113601801000103080202000f2123164922174302000107040201000c4455150200]
private def chunks_19 : List Nat := c_19_0
private theorem chk_19 : checkSymLeaf 746529 1305376 autsM_0 autsA_1 autsB_19 specs_19 [] 8 8 255 63 61 28 ptags_19 chunks_19 = true := by decide +kernel
private theorem solve_19 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1305376 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_19 hmM_0 hmA_1 hmB_19 chk_19
private def autsB_20 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,2,1,4,3,5,6],[0,2,4,1,3,5,6],[0,3,1,4,2,5,6],[0,3,4,1,2,5,6],[0,4,2,3,1,5,6],[0,4,3,2,1,5,6]]
private def specs_20 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_20 : autsB_20.all (isAutWord 7 1112224) = true := by decide
private def ptags_20 : List Nat := [0x526c50005e2c5000526b50005e2b50, 0x5e3060005ab258005ecf58005a9350, 0x5ab260005ed060005a7060005a5060, 0x5ecf68005a8f68005a4f68005e2e68, 0x5ed070005e3070005a9368005ab268, 0x5a9378005ab278005a9370005ab270, 0x62a0200063182005a9380005ab280, 0x6cc020004c3820006328200063a02, 0x5cb0a0006a10a0006210a0006990a, 0x6cc120006aa120005cb8a0004c38a, 0x6cc1a0006dd120006dc920006d412, 0x6cc220006dd1a0006dc9a0006d41a, 0x6cc2a0006dd220006dca20006d422, 0x4c3b20006dd2a0006dcaa0006d42a, 0x6cc320005d3b20005cbb2000543b2, 0xff40006dd320006dcb20006d432, 0x1764000015440000132400001104, 0x1ed400001ddc00001dcc00001dc4]
private def c_20_0 : List Nat := [0x2081008b1a38204001810a140018a0c00190040203f0614388041a146340807854a1400c0b336254a8060c8ab000f0d3d7e65e0078f8cbc, 0x120008352a021500141141af0c8a744d21c0c1c42580280050464a0d38f0d3b262910611012a60e280274618300782858950280058874680, 0x240c0010a780800214d8200f0a09022d1021100080049530704002941af049338540861888080020d52b080400970e4d090051e0a442c495, 0x804111020018202140800ad482c5a48280303da2d201400304042040011a905cbc90400607b45e402000404183005c70320d9b98060162d, 0x0]
private def chunks_20 : List Nat := c_20_0
private theorem chk_20 : checkSymLeaf 666115 1112224 autsM_0 autsA_2 autsB_20 specs_20 [] 7 7 127 63 35 18 ptags_20 chunks_20 = true := by decide +kernel
private theorem solve_20 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1112224 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_20 hmM_0 hmA_2 hmB_20 chk_20
private def autsB_21 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_21 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_21 : autsB_21.all (isAutWord 7 2090144) = true := by decide
private def ptags_21 : List Nat := [0x5eb250005e6b50005e4b50005e2b50, 0x5e2d60005ed158005ed450005e9350, 0x5e3070005e9360005eb260005e4d60, 0x5eb278005e7078005e5078005e3078, 0x5e9380005eb280005ed180005e9378, 0x6a9020003a902005ed580005ed480, 0x6a1820004b9020006b1020003b102, 0x64c020005d382000543820006b182, 0x6a18a0004b90a0006b10a0006a90a, 0x4c39200043b1200064c0a0006b18a, 0x43b1a0005d3920005cb9200054392, 0x4c3b20005cbaa000543aa0004c3aa, 0x64c320005d3b20005cbb2000543b2, 0x10140000100400000ffc00000ff4, 0x110c00001104000010240000101c, 0x1164000011540000113c00001124, 0x1984000017640000154400001324, 0x2424]
private def c_21_0 : List Nat := [0x4434080026e20100141a30e0531e0404028522cf808d1c20601102040010304001829f0c010453e00f1f08100018910021443638030686c6, 0x541c043322460a04a8680348a20c002498900c999412003090a1c0050874e0c0a012a4181403582ddcba0c7c082060058a560802a15180a1, 0x12146ac0201b380a001860a04fbb10040030f01fbe02ede3d02003010404007121829f762038086653a8522458c12003c31a658b02830502, 0x101067c0800208100060852a040028118182071e45a2e1c040015eb4807006108408009152ccc300020cb850006103000c081001c0ba]
private def chunks_21 : List Nat := c_21_0
private theorem chk_21 : checkSymLeaf 1581345 2090144 autsM_0 autsA_0 autsB_21 specs_21 [] 7 7 127 63 40 11 ptags_21 chunks_21 = true := by decide +kernel
private theorem solve_21 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 2090144 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_21 hmM_0 hmA_0 hmB_21 chk_21

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
