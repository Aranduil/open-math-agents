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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 666115) = true := by decide
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[0,1,3,2,5,4,6],[0,1,3,5,2,6,4],[0,1,4,2,6,3,5],[0,1,4,6,2,5,3],[0,1,5,3,6,2,4],[0,1,5,6,3,4,2],[0,1,6,4,5,2,3],[0,1,6,5,4,3,2],[1,0,2,3,4,5,6],[1,0,2,4,3,6,5],[1,0,3,2,5,4,6],[1,0,3,5,2,6,4],[1,0,4,2,6,3,5],[1,0,4,6,2,5,3],[1,0,5,3,6,2,4],[1,0,5,6,3,4,2],[1,0,6,4,5,2,3],[1,0,6,5,4,3,2]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 1581345) = true := by decide
private def autsA_2 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,5,6]]
private theorem hmA_2 : autsA_2.all (isAutWord 7 746529) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6],[6,1,2,3,4,5,0],[6,1,3,2,5,4,0]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 55968) = true := by decide
private def ptags_0 : List Nat := [0x1b06300047063000270630000f063, 0x7266300066663000530630002b063, 0x786630006c6630005c6630003c663, 0x564710005e27101804b38b1c06318b, 0x568710005a671000526710005a4710, 0x5a481000564810005e2810005aa710, 0x5aa81000568810005a681000526810, 0x564910005e29100059c9100051c910, 0x568910005a691000526910005a4910, 0x564b1000526a10005d8a10005aa910, 0x56901000568e10005a6d1000568b10, 0x5e26180055c618005d4618005ab210, 0x5a661800526618005a461800564618, 0x564818005e2818005aa61800568618, 0x568818005a681800526818005a4818, 0x564918005e29180051c918005aa818, 0x568918005a691800526918005a4918, 0x5a4c1800564b1800564a18005aa918, 0x56501800568e1800568d18005a4d18, 0x45652000494520005ab21800569018, 0x564520005e25200045e5200045c520, 0x568520005a652000526520005a4520, 0x45e7200045c72000456720005aa520, 0x5a472000564720005e272000460720, 0x5aa72000568720005a672000526720, 0x4609200045e9200045c92000458920, 0x526920005a492000564920005e2920, 0x526a20005aa92000568920005a6920, 0x568e2000526d200045ed2000564b20, 0x45862800456628005ab22000569020, 0x5e2628004606280045c6280045a628, 0x5a662800526628005a462800564628, 0x45c82800494828005aa62800568628, 0x5a482800564828005e282800460828, 0x5aa82800568828005a682800526828, 0x5e2c2800568b2800564b28005e2b28, 0x5e2d28005ded280045cd28005a6c28, 0x568e28005e2e2800460e28005a6d28, 0x56902800565028005e3028005e2f28, 0x4607300045c73000458730005ab228, 0x5a67300052673000564730005e2730, 0x5e2b300045eb30005aa73000568730, 0x5e2d30005e2c3000460c3000568b30, 0x568e30005e2e3000460e30005aad30, 0x569030005e3030005e2f30005aae30, 0x564b38005e2b3800568a38005ab230, 0x5a6c38005e2c3800460c3800568b38, 0x5a6d38005e2d380045ed380045cd38, 0x526e38005e2e3800460e3800568d38, 0x5e3038005aaf38005e2f3800568e38, 0x460c40005e2b40005ab23800569038, 0x460e40005e2d400045cd40005e2c40, 0x5ab240005e3040005e2f40005e2e40, 0x5a4c48005e2c4800460c48005e2b48, 0x5e2e4800460e48005e2d480045cd48, 0x5ab248005e3048005e2f48005a4e48, 0x526b50005a4b5000564b50005e2b50, 0x5a6c5000526c5000564c5000568b50, 0x564f58005e2f58005ab25000568c50, 0x5ab25800568f58005a6f5800526f58, 0x5a7060005a506000565060005e3060, 0x5a4e68005e2e68005ab260005ab060, 0x5aae6800568e68005a6e6800526e68, 0x568f68005a6f6800526f68005e2f68, 0x5a5070005e3070005ab268005aaf68, 0x5ab07000569070005a707000527070, 0x8906201005ab280005ab278005ab270, 0xa9062010a1062010990620109106201, 0x9946201089462010b9062010b106201, 0x94462010b1462010a9462010a146201, 0xb4462010ac462010a44620109c46201, 0x998820109188201089882010bd86201, 0xb5082010b1882010a9882010a188201, 0xac4a2010a44a20109c4a2010944a201, 0x9c4c2010944c2010bd4a2010b44a201, 0x9c8c2010b44c2010ac4c2010a44c201, 0xb5222010ace22010a4a220109ca2201, 0xbd083010bc883010bda82010bce4201, 0x99ca301091ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xac4e3010bd8a3010bd4a3010bc8a301, 0xbcce3010bc8e3010a48e3010b44e301, 0xbd8e3010bd4e3010bd0e3010b50e301, 0xb5223010ace23010a4a230109ca2301, 0xbda83010bd663010bd243010bce4301, 0xaa0c4010a20c40109a0c4010920c401, 0xaccc4010bc8c4010ba0c4010b20c401, 0xa4904010bd8c4010bd4c4010b50c401, 0xbd504010b5104010bcd04010acd0401, 0xbd664010bd244010bce44010bd90401, 0xa24e50109a4e5010924e5010bda8401, 0xa44e5010ba4e5010b24e5010aa4e501, 0xbcce5010acce5010bc8e50109c8e501, 0xbd8e5010bd4e5010bd0e5010b50e501, 0xa49250109c925010b4525010ac52501, 0xbd925010bd525010b5125010acd2501, 0xb5225010ace25010a4a250109ca2501, 0xbda85010bd665010bd245010bce4501, 0xaa506010a25060109a5060109250601, 0x9c90601094506010ba506010b250601, 0xbd506010b5106010acd06010a490601, 0x9c926010b4526010ac526010bd90601, 0xbd526010b5126010acd26010a492601, 0xace26010a4a260109ca26010bd92601, 0xbd666010bd246010bce46010b522601, 0x9a507010925070108a507010bda8601, 0xba507010b2507010aa507010a250701, 0xbcd07010acd07010a49070109c90701, 0x9c927010bd907010bd507010b510701, 0xbd127010b5127010acd27010a492701, 0xace27010a4a270109ca27010bd52701, 0xbd667010bd247010bce47010b522701, 0x9c928010b4528010ac528010bda8701, 0xbd128010b5128010acd28010a492801, 0xb5228010ace28010a4a280109ca2801, 0xbda88010bd668010bd248010bce4801, 0xb5229010ace29010a4a290109ca2901, 0xbda89010bd669010bd249010bce4901, 0x728c41106a8c41108b5431107288311, 0xb3966110b4165110b3965110ab94411, 0xb4164190b396419093586110b416611, 0xab587190b4167190b39671906a8e519, 0x8350621082d0621072d0621062d0621, 0xb3948210bc1e62107316621083d0621, 0x72d272906ad2729062d272907316821, 0x7b127290731272906b12729082d2729, 0x7316729083d272907b9272908352729, 0xab98929083569290bc1a7290bb98729, 0x6b12831082d2831072d2831062d2831, 0x7b928310835283107b1283107312831, 0x9bdc9310731693107316831083d2831, 0x82d2839072d2839062d28390bc1e931, 0x7316939073168390b39483907b92839, 0x5b1820004b1820003b18208356941, 0x5b9820004b9820006b18200063182, 0x62a020005aa020003aa0200063982, 0x63a020005ba020004ba0200043a02, 0x632820005b2820004b2820003b282, 0x5cb82000543820004c3820006b282, 0x5990a0005190a0003990a00065382, 0x6210a0005a10a0003a10a0006190a, 0x6390a0005b90a0004b90a0006a10a, 0x6318a0005b18a0005318a0004b18a, 0x5b98a0004b98a0004398a0006b18a, 0x4c38a00063a0a0005ba0a0006398a, 0x6c1920006538a0005cb8a0005438a, 0x6aa120005aa1200052a120006d992, 0x6e2120006da120006d2120006ca12, 0x6d4120006cc12000543920006da92, 0x6d31a0006c31a0006e5120006dc92, 0x6cc1a0005439a0006e31a0006db1a, 0x6d2a20006e51a0006dc9a0006d41a, 0x543a20004c3a20006e2a20006daa2, 0x6e5220006dca20006d4220006cc22, 0x6e32a0006db2a0006d32a0004c32a, 0x6e52a0006dcaa0006d42a0006cc2a, 0x6e5320006dcb20006d4320006cc32, 0x34000000240000000c00000004, 0x11400000064000000540000003c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1c4000001ac000001a40000019c, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x8a40000089c0000089400000774, 0x8ec000008dc000008c4000008b4, 0x9a400000994000009140000090c, 0x9e4000009cc000009b4000009ac, 0xa4400000a2c00000a1c000009fc, 0xab400000a6c00000a5c00000a54, 0xadc00000acc00000ac400000abc, 0xbb400000b0400000af400000aec, 0xbec00000bd400000bcc00000bc4, 0xc2c00000c1c00000c1400000c04, 0xef400000dd400000cdc00000cd4, 0x100400000ffc00000ff400000efc, 0x102c000010240000101c00001014, 0x10740000105c0000105400001044, 0x112c000011140000110400001084, 0x11540000114c0000113c00001134, 0x166400001194000011840000116c, 0x177c00001774000017640000166c, 0x1dc400001ba40000199c00001994, 0x1edc00001ed400001ddc00001dcc, 0x1eec]
private def c_0_0 : List Nat := [0x54c4ebc000a29114e823bba8ba8ec314c5e1a56fbbc004cd310b6ee002a3ae2c3bb91207c1603dac44800a2ac3a8e8b14c5e1a56fbb800a2a8ebb400a2a8dbb000a2a77bac00a2a76ba8009d68a4328a, 0x4dd51549596adc70d03abc939bcc615b0584f85f299476eda4680a151c00bccb52999e6894b6f0a1bcc00691a0bccca52dbc286f3001476e8a1bcc000d83c64af2000340cd9bbc400bbef010eef00151, 0x48d5f0d539bd99ebdc541617c4ed7e1a8a2231aa1a8004f91618c156def7002f3bd16c150a54faf6001a4649a00f539bcef45b05418d3ebd400619821f2f4000581594260c7cbcc00a29d8750695a53a, 0xa2ea3b0c53178695bca20028a54552761d41a53abc46a5583b0e9c71a800a2952545d8750694eaf15a53751c3bbd46a0d8b54e59e68990bcef45f8881a800a29d8750694dd3a5a5475443b54af1bd59b, 0x68af8bec000ec8c6befa0028a4c9150b6f146e769de782855f68af8be4000d0b5692f80004208915bd8004f56c10af5002ee45af70b4224c9560014b18dbf704ca51c00a2952544421a8434453a08eee, 0xa15a60027d9faf90028a44aee2884ebc2efbe45e52efc108225293243c630b51052800a29d875069bf00044aee2884ebc2ef5a53951d56162f518ef65f89d61982be412be9590d032bed9e1f2f90015f, 0xaaeaca16fc5a53955858bd57e18c9d6f2afac6ad52800abaadab4004c53204ab1002ee10822bd93243c2d4411616285002a346d440b4154c9bd05283002a3a368cac1a6ac6b3a1af9ad27fada80ade83, 0x10051bf6ec5e4d800a2912bf1694e5472868da307c508585faf427534001234443207c004d136a8eb8b0c0f0581f6b00f0028a2884ebc2ef4494aa92b069a83a96a6aca76a9eb49dea8ad678aa6aa, 0xb55410953110a248435630380f1630694a5b94c2305e4a1a61a57f14ca200013045ad52800a2aef28912bc04e5280f48c1f0d19e68934108224cd31480241b1384d9aa490170ed904900058d2406d24, 0x28a44aef491544453abbafc1082254d32110a21b1ac6ac13045486e85e28800a2912bb81a0614a5b94c5585ea35a6a306914d7f231aa584636b000a294c6f45e55800a292444512bbaef4eafc08932, 0x4510c3b0f5c6ad80028912551114e948492fc112b31b9100b4244cab3000a24e948bf1544904454d12446eeab98a6a03304d2155812acc000e81a58eae0028a490e0755d11a5480028a75dd31a524, 0xd03666af5002ef6283c0d03364eef001580d98d10c4571aef0015110d484dd524e6b75a5590d18a0eaef668b5679a2bd53e15058bd2b700063299b1bd4003806e6a4634f8541617cbbc004dd391dab7, 0x492b3bc2b64e6b70edc6070d4725cdbbd16ad8001608c6218421aef002b3bc0a2565930d03210598adc00bc04ead993ad8005455210d484deb711593bd4765659300043116ef0eaf564c330d59a64c00, 0x1f15fbe15b1a800bc58a0ec3a71efe00148bf2fd002b3138451a86a000441b9100b4244caf600112bbab3bc0a2adaf6565ab0d013669b629ab6000a2492b3bc03b7183d070d44e516725cdbbef6000a2, 0x112bbab3bc0a2ad86a5484ebdafd4e515382b70ec397106a002f71616c5f91518c126a2fa065c7454001b9100b4244caf60028aacef028912bd86abf539bf8e00951646c589d97c9dc542758861278, 0x4d020491aa45534001334c41003c146edbf48d690d1204b06c2859a688b5454005a563492fc064244cd0f002b3bc0a244aee1a90f1a8004543bab96343c1943c00a2969629a80d013574a36f5c117915, 0x51c004bc342d59e55400448a21a80facef048c346283badd0f4cd314b1204d1c709124bd59a45539becb54f9aabcc17bd1551513400112acef01a9230d12c4c5332898a0eeb703c3a06d521381f68998, 0x490241b922440361a800acef02886a48c346283badc0f4d01971d1243d470906e489390d947002b3bc06a48c34beca26283b03d34065d073112add0f6aef566939554a651db64f8a1048582097062086, 0x4fc60189b451c00154575ed34001375a07643c001a9391d967598a2288002886418d0f5d45915d7d28800160565f50f001b64f862184591617528800448a2acef01a80f48c346283badd0f4d01971d47, 0x6f1c0681a4285550018b0f03a631cb73cb5664214c535059470015154947635ab55444bd5244dd0f1d8601893b6d85529917488154ec00a2951549ab761d471c690e90f6a0625540064d484dd0f1ad34, 0xe9611d86f4ddaa1914c17aa36f53318c14485350028a4453a5204208d30381d6748694c000565470cc354c1584883c0b5cc741314d4164c000565205543c630352d5994c0214c00058da962c6318435, 0x759d21a4160028a545524e9cc7418b058330d55c1d8594356d4d8644a14c2185e5fda61a4160028a545520f03a72d616a9cf05876164644354c4d85e4a1a6218695fd3a0028a1b552544424803362c3c, 0xd59b47400bc06a109524e04e1b1395987643c00bc06a2884e0583d0edc643400a29515493b10816761d471d8d6ac690f03a4dd0f1d862561af298160028a5495164d301086d4d42303d174750f058e0, 0xbc04e11552112fe43c00bc06a10d0f4744e0583d5483bbc5920d83566d0f0006a4e47659d304f8591617e47400bc06a4344343d1d4e47659d304f8591617e43400190636dd300006a138160f55263036, 0x5dca4e800bc10f4c0244e000a2930bc06a449104591b1bc595b86452c5ea91a6a946914d354c0006004375dd5381350004e11552bf0444c000bf6fc10d0f0006a4350f4e4761bd674746e4340043d0d, 0x4413701ba1793000112bc10d43d3803d320b53049042a15521390d0028abc11243d3849042089524cd31139364f94b6a85e4eaa469944a96a61a67614ea79dd35aa278276a9abeaaab6abab1380001b, 0x435541a912111241093008aee4391445c574c000a290d550444911203d32bb82d08d30488354846c6b18d6aca604dc06f05e4c000a280f449320b6ee4346a4c14c4fc5e165a64a06914d7f4c000a2864, 0x3d2206d3151dd66a5c838014049d7671b96f0a1a691e4ac5e5a06d4441f10d185469b0dd1e00022091d751c00a29d6748694ec00a2afd1aafc1b50d551124cd31439204d83362c3a06daa5846f4e000, 0x478595b57f19053559280511e001304e2fd1aafc1b50d551124783562c190f161478005600f4881b47817739ca7598b6a420051d76e5514451c1ac6d9d55c598a3179bc47800104435454d0dd5100158, 0x15d3800062045b44c0005a1661d91e001124c2fdbf08203eee08c8200130bf2fd4e08208c820028a4c2fc4ece04351245d1e1a5a61794014e8c5e68ea3e904bd96208820028a435174c2fc4ece01a912, 0xf13c5c43a275cb73d375000003d320b6ee06818725cd4dc9d615812193b0012861c864dc0003d124c82dbb86a2091e4355408c214c13f4d1384dc6f488350c5994d0004793815d7d4e0001649d5a17b, 0x489400011203eee1a8824790d551345013f5f8625441a71c890e93c4d0001a8824790d5013f1893403d124c82dbb94a0618d058386bc6429922544004d00f449320b46a2091e4355415d3b6adc718811, 0x61581219340006a2091e435544480f4caee4d0445006c4c01a0614a4fc574ed300002d1a91e4e0624c1b608551635300006429922544004346a4fdab4e0214e00003d124c82d2090d5506a59d211d835, 0x8c225f94a6bc3c070d462dc9735ad0d4861812259d281614a0013044aee0686a2091e435404fc626a02208d54054645452266c355280015d38220d46158172dcf21940001c9735342758361c864e000, 0x8c125ad370006a5281644aee2091e435524fdab15c234e03872dcf719340949d4dc160014a44aee4c06a2091e43554189a808c22635c70f1af055515480044aee4c06a2091e435540694050d3f189a8, 0x2758361c864dc004c06a2091e4355444aee52816065cc7413718952635c7110226d815544160006a4786244aee434235ac5750c866105659c6b181b45480044aee4c0160654a1a8824790d4fdab6c457, 0x9e15c0010d55130059171a88247857529526ac6d5adcc741b14d06115567548001a8824790d0591715d54189515ad3c1b58d71c3c0e9af190a6561520016b4f042544000f1370643a4514a001cb73d34, 0xbaababae7a9e5300028a14c820010d5506a44882479300591747057baaeb529525715dae6c172abaaeec22216360570afabfb00160028aaf5700028aaf163001342758361c8657400569ce221856047c, 0x44ab958c55275424f91660c824e567190636f67b4c11cbb82d549327303a06dcb1540044ab905953435541a985604824e476165674f916190636f67b4c11cbb82d4c9527303a06dcb58c000694054800, 0xbf11d15400435121555d58d5203d1cbaaeb54dd07395c22185604821540005953435540e81b73d53001631555d05953435541a912bb82d549327401b0e937548000586a44116165630001654d0d5506a, 0xbb88204e8cbb05e52dbe3286e000164346a4485515d434fc621b882a32ec1794b6f8ca15400a285e178000586a4e46e4746d1bca21b8001a8164e47659c6c1b8a21b8000590d5506a1553f189515ac6d, 0x572ad4c532ac5476a48906d6128800a2aac57000a2ab454c00a2aa754800054ca03dbb051430028a1a5390028a6991d0006a1551e2885e6f1ba328a20001652dbe328a20006a1551e0590d4491750d3f, 0x506aaabeab572ad4cab1051bc058001b9631a855478162885e52c153280f6fc14288002886e58c6a1551e05912bb11da92b0a3139209421649d6154161aaf50d44baaa6acaeb549539e2a8ad6a9aaaab, 0x1b9ccbb9834a0a2435cb448000b41b4c90d0001a225cc288001546a1b800bb81a1a800725cb35055001121a90d058554786e58ca25315617aec476a4ac145a32eaa9ab220aeb5495350a78aa2b5276a9, 0x57000679a22855c0011e15d56000164a18344d4203d4c0dd5273055229420008906dcb5480052c8906dcf53000741ce228d473d4b000164a1130b51249437505d07388850800bb82d4353273c1950400, 0xa5296a5e985995b15c7e48d80001d8759b8380146e5710001673dcb0dd7000055229630028ba32ec1789d60d565715f1f95c000165595c201235655f220a122a994ad8f67dcd0b43746d2e0d5505384e, 0x4a52620126000165098249d2860d13ae6c1aeac20c03f571637301b5c019bb9315c4246e58063d710028a4d98f0028a60180002c1ae5334c41003c146eec06febab0abb286bfaf2bda3126a3a8fa4693, 0x698816118227582001a167cb5698000582d03d4c0dd5258dcc530004969660c0061182275710001644eeabae8cbb2eda3d834a14249d710dd4b5041b5c01949a9064d42000370c03f63993002784bd2c, 0xbaab2bad539e2b564d53000160feeabaeee0dd936082d505327214760400b0d295e94c74dd13817a002ee08d4c00113baaeba32ecbb68f50971275814958353182a4291a51ac50800a2a936b0009e12e, 0x5c413045be570005c458274545b92959d4808d710007d205a36e40005953a32eda3c5ebba9064c30a446e6b1cca5183571844488b5c0194c82d6e1221f48168d5c00054161676e00005aa3bb28cac11d, 0x5700005a99ae2c364d470028b44942001424491200129449120001644eee6117a0fd5c4a1120b4374c94151dc8448000597a6128cbb2eda3d13bb981ae46eae9cc0c2915708b6b170a501960d326e558, 0x680b567800a651b4b9c869835a2c005414e139c80014254eeabae7861147606c4b15ba5685e6cd956eca4701be32995001a2690b56ec00058376e800058306100054d5c6040005aeabae789e5939ea7b, 0x3ea4001c80f29b0027c44e8ba4d41a5e982186a071cfa6400731d021a980027c731ca351cb1a91c0e43b53697002ee0b54143532219cb06541002994712f67a8e53e930004e534340d9a0a38000d19e, 0x1f9794a12f65c255e400a892ba880005882b0ec4a76a7b169c0de9a5687ca74009f11320a991f15a21a97a91c2a99d2750e0a9c00a951b112a653aa60004413950a98000900f4c82da9400a6d1b5041b, 0xb12c56e95a179795dd7a65c8c65400449815e6c4622c522dba741ce351970001644aea54eeb57278b1030b1437569b21797a002c3476c4a9e9db168cbb68fa4292a69aca7295a7983a7ea0a86a25e89d, 0x6ddbd002a3bb1bda3153be54565db2a0676a3944a0d1b0500f51400a2a769d800a8e8da312f9e1a1a4a769de76002a3a0c4e4614e0b4354ba920028aa01b20028a9fd970014265553baaeb9e18451d81, 0x5edc472dc60386f61d5e2040e0027c46d4f6792fbb82d4c814a35bd9d9c60710d6c59e0003b065b1a34009f11bbb82d4c8146f6769ddc60710d6c6830001a065b19dc00094246de760027cbb94fa1423, 0x6313d2268e0d03268a8e001a5634432057da380006c176b9bd0001404020091b562800515c117a7c4700f44d314628d62834695230cd1e4f40e0e5407116e1040e001a56287f515c11795a635b11041b, 0x1459f14f46e8303d1c0519e7045e038436adb75b83b090224551e5000e0014503c147045e2855a9f11c03810629bd7198c0edb10e9464f68e225345f4811f5a3038004e9cb0edcc0e810051bf2858a, 0xae44343914bc1191b46c9d6bab09235a4300fd9c2d5a268c7f201884a45314c000580d091d774c3f03400058144556c6a5b7064894c5140418a0e9b575dd3525460340d000165c01b6c4d4725cd0dd15, 0x10d14001457045e525111091e1b5b74d8000594517aeabac22498a156837600535b926002b803c224cd3109053445174706d9d50e1093d0513652568190530016d6a88c06dcc4f40003eb808933092c1, 0x6818734180001651d3203d4564eb99ed30a3127bb458a3e916b294a589d1516e59d4808c54002784b52e49c81450000340f4c82d03400051150351403400452ee9dd14001c14996c6a5b70648945136, 0x441166083006037ae6c19eec24c28cbb68fa45aca517149696060000394703510458184cd455685e705b318c126f9b017c1955d60294d4650180001651d33baaeb5140f4c9140c054b12c50dd5a179b3, 0x22970734d403400059474ceeabad4560830152799ea7b0dd5a178826cd782311073c8a1500061587275100001651d45a32eda3e900fe916b29460c9d4fd6e4a44508dd7150000594503aeabad4703533, 0x54d47606ebb1278b15846e95a17995034ca151be6fda5294a36905400142baaeb9e1846ed5351d81b12c56e95a1780d328a46f8540001606145ba947bac0d151289e2790c27a9ec375685e209b35e187, 0x12051b649c005b813055aa6d81c06c2271d26000816992500016bb912ba953572ebb11799e2c50c0375685e5e013701be3291600115509b2454004554265d1500054452f9454001527c4500050aea, 0x2a6749d43812d002971b88b70dc2530e07452900116bba8b0b5324a2a60956e04c154a5af1a81971d280001c06dc74a40045a9962125a2c2d4caee4994c49d286301c6c413055b64a00022c1971928, 0x94e046dc81153f04d6b6a1b41a81132932700192858ba6147621a41fd49000310d5a351c00462894d800a1a87a21290011245af965db2bb91da9d884a6864b5d3531d4089304ca8b0b51d00282a1130, 0x5b97ebf013571606bc192251a4f03a57000bb81344af965db2a04153291b6f9c8100a151d6a579b858000bf1c76a58b1a8816bd5854d5c0006354d6754c001d8635a55300116a9912be5976ca81bb94c, 0xa11294d95c600184fc4e60000054ca46dc851d8c4888b0e1536b9800017804dc06f8ca5c4004e45e5bd70000861f1605ac005698e4e5600012845aa65257e5708b71c1c3511b714405700045aa64a2ee, 0x72dc90e18e0014e5344260c3a611cc4703b60c000e81a73184001c67243c730d460c00bb96e04d7ebf08b71d8b1a81c35081739ad48aef5a567181820011245af965db24a281bb91d5ad712857062282, 0x44ef965db260d8e1391c5401a7303c065aa631c20c43551d9f4847ca057028593440a25d8635a06115dbe034ca484000367c0604e4713f6381a6adcc56423064804c9980840d001884fca204d7464c00, 0x4980046dc8545835a56755c762052254400160565a1830027c44c82a647c56886a5ea472ef965db2a06a66a98303d1c065334c519040140ea8e519460027ca991320a991f15a21a97bb9414851b60c00, 0x57116bb9466208b49d1b5444e04d3f49c0022d8b49c8146d9a488381fdb87393455c00bb82d0713249db104c156d9270011644af965db24a281a0a844a5365711dbb96e04d82519885c08b5442d49932, 0x499cb49c194c91a0b58446d4d1395c4fd8c04cca51dbe2851d0011647697bb9cb6a8195711a5358449c004488ba91884980044916be5976c928a0682a111d4a5365716b62170601aa4994c55d2747400, 0x51d4617d8c5f8e017c009f06abb91356886a5d410651b4c91a49c3a535476315854db55b01117ca26ad3f56c231bd7b57c7e17c00a5e7c03d1abb9416111b5344e49c0044916be5976caee4a28147697, 0xa98406d45f0010d0e1ae54400a6d0d46d0d001162882d055184fc4e4a00046c0e054a200116a5c5fa6d0d46c5f00116a5d12be5976caee72c194c91a0b58446e8b5344ea053f04cca4f1be2885e28588, 0xa5d84a6dcb0940017d1d5cd165b6a64f9c80e1af1a92809549a2c250017e71c894a000100440e03c714380011245af965db2bb85f289c84a28ba0682a12864a56b4d9705c44e2853f51cca489535458c, 0x130a0516001141509da6457619704952d6585f00110275860e0591616915c005a057159690e000bb91d17d3e5b42504d6e4fc45094004591d17d3e72112be5976caee6f025535184d82da2e82a1129, 0x201250014f5344e474009f11320a991f15a2191d495d675453530530027c44c82a647c56886a5ea472ce075d4c03d1c06443465250027c44c82a647c56886a5ea4675d8a998c6a8a62d41868dc80d51d, 0xa5d5c00115a051015d35285775455700149051c154400050ca6fd490015657c80691a22d535001819f2f914d975bdb2a057028525094575fea64a1d84a000530e075528000539f11c475354415648efb, 0x201730012e0702d63158649329d86328daf5cc005152e488a17057718d2e00110559710017f110407584400115450540951b289440b53e4c85f4595ca192d4f45f00142450544a1390942d4c9575ad41, 0x74e866092175193000544514c4711d10d82001141505f7217f4b59669835600001511472025bba8ba642d441184ac31680806847f6189d111395c5591a97307013055af5fc00441565a48a15d7357da4, 0xd1a20c8006a9c048da56351e6506d1bdc1560a3655985f07d65800656f8694814f8310d54e65400689a30cc815393e139950011e18994002979f0551a99403c550027c0643b46594000544505fbb92d, 0x6f81104400705ab18c6f5a4630008256886ae297a91cb701aa0c91c542ee5046a04d8446dc16ad3f5354708d586906f28d5f68c801f97b0c8002095a21855a5eb849c19bb9334641b0e94e7213e65832, 0xb36cc18c00b1ec90c8009f1131f15a21a97a91cb0440f470194cd314643a53a8e6aaa608032044009f11356886a5ea472eee1a9410651b4c91a0e94d51d8c56040044110027ca982da2d131f03218c13, 0x160fd39a667c44ef965db2a0411378c67e15a000164683f9f11325ef965db2a66814e41130cdc3548d2ddf450400386c60c804b2d1a002df012e001000b9ce138400386e8ba4e1002e385a25b3acb, 0x30c977dd9d000160fd39a667c44ef965db2a04113f4de31804370c325dfa67000386c6b861eb88f76580005ac60c8633843f4e6999f113be5976ca81046353c4d7240bb8f40856ae1b88da250bf7d95a, 0x67490670d52de146780005ac60c863469030fe7c44d5a8f40765899670000591ab183218ce10fd39a667c44ef965db2a0411569038f5966700735c902ed9d568000583f4e6999f113be5976ca81044dc, 0xc8633843f4e6999f113be5976ca810455a8d4f135c902ec088f49924ee1b88da2fdf624c0005ac60fd39a667c44ef965db2a04115059c35cbb67941000160fe7c44ef965db2a66814e411468c3372c6, 0x2dd4137cc87d49a2340005ac6384935043f9f113be5976ca99a0539044d5234b756a4c3aee1b880a670945040005ac60fe7c44cd5234b75680a368bf7cd9c000160fe7c44cd7240bb7c95a00016506c6, 0x5445693a040f050105056a6f4a16e58c5a8000d2f86895a00010051bf5040045514152a6a4d164713346d21139294d8b7000545e45323493000160fd39a667c44ef965db2a0411b183218c933548d, 0x461311382206124329496d0a16515a48d6a0027c46ca25240f52400455141500f2dc14a991c47693a041063d416f5a72858c569a557d716216a61c7f6899c061946d1821098d538395a8000c4355399c, 0x6208161c5659c6b6356e1b83b651296b5360e41000114150551b91c1b80045514151465aaa64711da4e8103d184c4411382206124329492855a57d8d6503b0e5ad4900045514152a64711da4e8103d6a, 0x4593a00016095171380f449455b8455b5aa0f52404ab14ce8905d3a06dce4a437be69365d306c930001756c48b4900045514150b751aa64711da4d16a040f5a8144901063d416f4a16315a6955f47971, 0x7214da9af143da96501948ef2554000593009517139334e9aaa9445751d8bf03f651c853523bc436649205603c0ed554e8000f03a6483c000160951713931a253303d120f53a06d2974037be69365db2, 0x21c00741ce0e5300002545c0f4484e4e8120c16d6a836606f9a4d3649997a5db24a5160d8005e5d36202222da90d8000593a4c02545d1211555ba97abac3d9e18d0c036291a40c000095171140f0484e, 0xde7c4646d0000f089111b50e10950550371b40045d3062297a4daa21d6e5e0412858971195be03b691a5490a321c0045d3003c126a42221d6e6c68d104d471134001945a52307d83291346688720591, 0x622c522dba741ce35036001aa0d93e0951744af9a4d2653d1b51197a5db245a864a56b4d9885c1304d13105c871b4436a58b71d6e28c3b6519007c6d0006d5b9945a5231b0a44806d0000f0886d10ef0, 0x22c00455141511c476934594e4d929a5dc90e88700115151424529345a814700fa99462dc106a96d06e97a19284e457620361b5c028410000544755a6555f578581d9671b4000d93e449aa1b5815e6c4, 0x7003629000151145096d4711d0410fa4c0f5686d57d6c28d8274db6048364cc574f56b29000450544711d0410f4798d5f9400eca3000543280e03800450544711d0410f4788769c416343b6b5406516e, 0x471194b12f0d0b70011550854a0482044a3000544528ba4c2d055327041422c0045054470871391d0410f5688b0393e2906d28c6f3815e6257c1f46d00115151424511c4741043e93a056d2907c28457, 0x9f11061d746142562178499946e00f72d585a5235a019298610d8240900003d330916c4c420749d66290c9f67e4651c44c699fe80654b7a0460090005b1b52847c701c15dc81664b548c601896618000, 0x559775a52e0b4144c83c00139a198e069ab08d48068006927c44da01f1107214d4d9290f1cc7288a351cb0f00004cca6f8a6002979f00f4704e46d52051761a400a5e7c0958845c0f1395246c6000297, 0xa6c1746c0d000249f06015d565dc69bb8a22980d03400721784427ca5d63a6d5972c802d43a4654d0340d0007e2d5720f0ca2d4005167c44ef965db2681a4a087c286845bd78705100f04e472ee06857, 0x4341b03ce00004110d982dc000e43b6406d00115450545091c4741043e93a046d1f0a118069000245c5c05e19418000455141508b28d16035294d9710957847149138240027ca5c0d5394d4603a72dc9, 0x5080f6067c46ce053d414f9c06a857a9820620550800045d0fa4c7d1556b615835a567650765e15828595154001550fa4c0f5487d6147c6550c15400561a40d1236346f430006e1581f4816647d0027c, 0x46c8906dcf0800015d565dd69594ca229be6fd6218434001786cd1015c8a52c1873e9b080004f8180600045454509144711d0410fa4e8103c871386948c1f568341b5901f0a12ddc7065317502007c00, 0x1563540c04b2c63000d532ca880c550000318c340c834002d2b4ed40080385ad6b5c34002d2b4ed4b540200800b8ec600c030027c0811061d850958845db84c16449820000209f0340958845c0f13930, 0x371961b407000de348b28206d001424a1811f27cbe5976ca8128539459294d8201a4e1b18088d46d35cabb72dd378d22ca06020008f63533cda2b0d7334ab8106d0003418c69000d337cb3b1832384f1, 0x342a8080014246ac64a1396067cbe5976ca812847c459294d820020cd8d40734407001426047c9f2f965db2a04a14a139459294d82046ac6020af370d101cd72ae0502000509281a63d46a3501caf, 0x2dc000d0ae2b8000d0cc2a800805e9194890028a194650014232ca846ac66067cbe5976ca81284081e09e2ac551f5ea1e89f2bdfd21c000d0d01f400508cb2a1287ac551a055000341a0680028a1a068, 0x28ebb86e2338da8545500034358b70028a144510028a16c5b0028a198660014232ca84a0d51a51a386c621c892a8cd154ae2ddea7ba4c028653ae0bb84ccb88ce36a1521c000d0db33000468cb345ea, 0x1a4000d08516800a285a15400a285014000508cb2a1283551ab18a11f0871985b144551a4af34602144005bc78279f77f4d71a4005091a1f087198cb2a12835469386c6224aa334552ba0282cd12de4c, 0x93089371ef8346717400a286719c000d10322400364927fc870003425885000341745d0028a1745d002c60209e1e11a838652dc8580e101dc6984dfc210650011a1f45a84c5b1a5f17d450214000d0c2, 0x828cc2aa038405d194000d0a017400b18086ea7c44ef965db2a049e1e116a18865c0cb194aa3345d80c682ddeb7c85002000b18652a80827878468e12a0777c8b784069175fc2148483c87b72dd3aca7, 0x285284e516035294d82001c0801c005091ab1928354a832c5114055020651e8ae27df43320319c7d2a87784c08000342e877001f58405a19c0046ac61947d19ccc2de0b1940080e10174670011ab1a02, 0x6955f478505c587620561fd67689a46719546c0e295a96d5521ad29635360e408000502055e1607659c50000576205000115450544711d0410fa4d16a0493284070368602000509811f27cbe5976ca81, 0x6846a5cc1c04c156bc15001144545415408bb92d74d827502248532a182d45a8b08800151140202524d4f289444f8575c0514b5d375285154005218214400455141509303e93470104591d43c1f0215a, 0x91c65002e5b98e41600008855158008b6e48acea8b055002d2384220000800815001144545424c08bb822055705168104e8b6f14302000151140885524c0809510bb9714d407a2c2d4612b0c5a020159]
private def c_0_1 : List Nat := [0x9146b1623e8b0763961d901021ac008aa2c3a8760005608ad3912d41622a8b2db19c6bb5ad91d86b00034b607600034b686b002d2154651622a19e37388e591467000e939a5219c00b485591a44394f0, 0x2063c97d083ee3b21c00b78f038a4388d0998e642063c97d083ee18214003e8fc9788100142455141511664d284e45f722eea5c77435cb6318451d4d1e00045542152811f0a103477000151582202244, 0xb7804b2c3201a218aa2b16246910f090e47424e588c06002de012cb0c80687ad3b52d6b62d9b6adb2164221d098924338c060008591a42b7a639908738e248b4811625f864f941a1721c009926390a43, 0x35294d82018c872489325800368ac33e0724c000d0b3248000d0d321c000d0df18c000d0050140018ed234cdf2cc048b80540cf1930b2348de8240500002b4806010fd2140001832018008cac60c800, 0x214f027a4790e6b39623424a0990a7001079d27242ca0002d21549e91245160e58b09e000f03b2479b8ef2780045115508541f2812856f4e516035294d820014962580045115508541f2812856f4e516, 0x5bd394580d4a53608007b485527a461622a8b0ea2a0aa3b6473ba208a1062b8fa3e61d97e2f8e8e98cd079cc6321c9224caa002178e6e4160ae0026d8990a88228418aa0026e9c10a2a0001ac0815822, 0x7b480401863248932dc0045115508542a87ca04a15bd394580d4a53608007b485591e453c2461622a8b0e388228418ae3e8f98765f8bccf368ac3a6518dcd7334ab810b300114455421507ca04a1, 0x14b724c89024ba8da3830a3c97cf43e4ae024003fe5c97902308000d0f12e80045115508542aa6f1f2812856f4e516035294d82001cb33b646910653c21f89ca018c87248052dc9322662420818f0b3, 0x8f0ae3fc090026a9ad0542e712dc009c26f018c297cf92ba5e414fb9aa61224b3000aa9bc072cc093b4ee91c930011445542150aa9bc7ca04a15bd394580d4a5360800791a44194f087e272806321c92, 0x9f018721730d4370011458558184a56a14c1b19b1880045054095784712332949474646f83d0ed611883b000081582201885258a791a421607688a240250999093000aa9bc939c0093b8b325a6a2dd05, 0x450245ddc015c255e123650310008b28c24090000c58d5642414424001154505422d165bc3b4408a58e864a5394d9565a523bb8a2299c154c38618881881c0dd0d489910c4310001644057229c973437, 0x81864000e63a654188000ecfc346127c05b16c003f0fb9a03b00142151284e5c81f16b4d69752837000251a88864031000540929928c2400054450247016f0c5391452d634370d8240016d6a88c0dc00, 0x8005722ee2983c0d5c1049530e1860c5ab609a8065915712a5c62e0122a8b07686ce2118b68742a256402b50296cc1129da7948313c5b8cce6188642ae29788260980050807008d24a0de2c8d7334ab, 0x91e413962c870e740a4e95a5496cf63ee4f13c00b485593653954f695a503a62c162469123f3c0fa9044f000160b846001424546b0202215114158255fc37a05284e5104d4a10908015d772d51f03518, 0x1b48300114455421507ca04a15bd394580d4a53608007008fd16e2e1906c0024c13cfd16c00b485513e46900588aa2c86cea8750296c3b99cfa3e66813c00b485513cf091245160e58b04f0004fb4855, 0x2022151145fd284e4250dc57a05104d4a15deee299c154d68090800f00d5c5697200446020014261607009c6591a3f870f0904ad0a90296c73129db768468a61a1b0dc20c260014201c8500928344af, 0x368ac33e041180045514508545ad164a5364a139a04a1080dc0a82a000d12be050a80045542151145fd284e681096ee0dd1015d35284245dc80298b5705530e1860c5ab609980982109800455421586b, 0x2c8d237a0922800018892bc0b378d22ca08220001562a8b06293e491ce5f3ee68999091cc0040a48974e60ee4f1cc00020153dc5b1280045514508545ad164a5364a139a04a1080642e8d7334ab0a80c, 0x508070092818c872488a22c0045514508540556b459294d9284e68128420370d122088001154514215008088155ad164a5364a139a04a10822c19c4612873370d122073000889300a18c872488a22000, 0xf43ce712a8001ac083c24724c963dca028896000153f496294a70006b020f029c9e91cf79ae61288a02940099a609a1093be612880045514508545ad164a5364a139a04a10804a2224c0288b22000, 0x24e81285c17209e9be1f89c962b089288c512c0979a652bc96002c691c55426672b63c97d062b8f92be36918e58b21f39cef928af002c61622c898e53b637928e92bc003e0fa970ad000aa9b25a308ac, 0x44da01f1452856fbe5976ca82a10456319a0f5195344e4701a08d736ac1a00045720359f0420f51cbb823bf1ab5cc3d0003d10dab0f400720354fd6e138455343310d9a11400151151ac08088f08e247, 0x8007008d2378851b61127c43002d215442416749ca5842e5989cfb1964b160e98aa5239842002719cca087e4b3a4f29484200034b403d00034b3c2f0011550a811e89f8002f2c5e608c00720356927c, 0x8d80221401b22cab32cd0bc3d912d1918f08e0aa3a228969019d0f61f45a10cbe114c7701772f057094360c11c120497a0300017870457440955ddfe3244500114455421507ca04a15bd39035164a536, 0x13847131e70d80096a7411457440955ddfe328c06f84800114150256200f4704e46d490a42c5dddf23c45000341ec3600115508544507ca04a15bd39035164a5360808b20c6c0286401ed2154678b058, 0x7b0692f4797f818130ca701773109c5d818001be6fcc4130003c178704575dc182e44e11c4c79c180028a148520028a170490028a1c8480011515114508f04580d4a536a045d0d8485e1c115d77060b9, 0x5bd394580d4a53608007b4855008092c885378d220c8b1b00a19001b22cab32cd0bc3d108678b05891a448d8f03b2d191e383a0aa8a274968c2416692ba733e65d0c036228687b4481245210c84339fa, 0x8c009a2663741e0001d07a6807400455141501550928378b20f16b459294d939a04a10802413823830180bc1800007008839988b9a02f3f45b8b8640bc002b65a419049c42f00114454545087ca04a1, 0x951664c785ad10a05284e53528424200575b45f2d6ee299c154c38618316ad82660d83d891068126a01962c3c4a5360804e571c822e1a2aa5a8a0c2060660741e0f9dd31423798b104800059dc7642e, 0x4e68117c25bb8785ad294417115d364d5695b44e2849329824081c1200b554d680e061619be0c5ab609980853209873220581c0271186591a363c0a711cb839e38948e82581237083048001511550914, 0x9f113be5976ca8104499378c67ec1e000343201d000342681a0011550914152a6459934a139a045f72025bb87c28477440570917729929200b50f1360d4406641800115508544506b158086011664d28, 0x2ec9035df808c0005834931390fc8d9f113be699009976ca810444f3f40a37cc82681e09800059794e43f378dc9f113be6992649765db2a0411318c37e8230014218c1a0741e084000588d0083f4e699, 0x5a4fd084230981500056088080986791a2c160260006b08808158473c07191ce58b0588da3839c2694826000228b0e82aa7496a2809a279650109800151c81d44d7902600008055422142309899318de, 0x7e4030008db4ad3b5002b582685ad7098000588db483f4e6999f113be5976ca81044df3209a3c41e9310301804368942fdf9098001ac221580819e2c1624627a2787cf091c32098a03dca20840005539, 0x2ecd77dc0b000541586b020224e5697203219e2c1624611cf01c49e91e1f89c2100c892884b1d1e32bc1199416001082063c044000583f9f1130980326af965db2a66814e411320df236d2004da250bf, 0x9066f3962c8705840a3f96cff3fa70058000885602142054160980b2fc94368a5918588aa2c1d80c1884a8ce3088a243f21908506054009c67342c21001422ec9035df603000098060300b370c325c90, 0x20158b80408c2700008508560881691a400b8580122a8b07618a1d9450209e5b010002362eb4804240bb35d9d010000205608a46900581da1d40a5b0ec279842e000a8400270006b08856020f027a47, 0xe81700115450544711da4d167204e4d929a5e9b0e9cb09c004551450854bb82517d8072281459934a13904818581354415d28c37a5c6e435cb611275353c51c4004d5e6ad821bd7b57c7e56c2704800, 0xbc5fa4d1607c1003d1b0c13e4a414039366d4391058d03800151155091d69693041234590f142865ac3000054720350cda40bc00150125381705c00455141502746d1c476934581f4613605d2972e97, 0x50808030f08c63c91ce58b058010a50840b3d2360c0005085602022012461622a8b07619c2602cbf250da0304a18a4288a248c0fc864214180c001141502746d1c476970e8e072c1400115450546951d, 0x2a42b2c1e042411994110006b158080309e3c2473962787e6f01030408fc90c31294c295e6c42c300010200c899743b0c4001ac560200c278f091ce589e1f8f10890c3000c8997ca23ec30000221586b, 0x4545445142021a50911d0bd1b17c0fa4c1048e8143c1d4940ea5c6e050e06354e72c41065d24c463a393e29050430030981a018672241107803000544546b02293a040f0900c0c0f00a09e86247984a2, 0x5797d1bc03001424505417c251b86a045cf4dd8c219354b4444e41100114151151a8253501c4e28b4d6811781100114690256949d0186e1a811230060014273d372187f6181100159634591455e01800, 0x202245142150036eeee0945f201c84417920a9914ca3098375ae810053ba5c78435cb611275353c51c4004d5e6ad821bd7b0547e56c01001141502469403471500945f0d42f53406045596358214535, 0x159151500808a9345a8624c731624629c0f09d1b3c2470a48811a3639e528e16b4711d0410f55d88a04a11816960d852386527a6f87cac224a22602b025de994af00c001511400c014711d5680100115, 0x25801000070085b9300a378d22c86324a09008004505445406005184d82da2d16061291e00900115509141500103e934701009e814587c2851d43d1b5bc0d546864a53e4d8200148b00c06001421ad14, 0x1800048100140004854a4c020000617c096004e0040100114455421506b158080240617c25bb801a05161f0a1061935bc784e49315c202257721c0522ca600873704461606791a363c04739e47948b9, 0x3c004505409d1b03c2c2d1e103c00084f40500050802020134a22e010230100000915a04130001207c110001203c10000094505446c0a0001209c090000501c0643c05000061511d01c00049141511c, 0x151140400a00809014070480650813004394a0a1569a557c0ea5ce072c194c68e4f8a41410c0100f08c0b030a501000088561ac0a02001048678b05891a363c02891e382a4e8052748f22803e2786101, 0x352800c0c05a2e35ccd2ac2e0a803000081582203246900588aa2c1d86287633944fc40620030001ac08158f027a479466b3940b87cf542234030001ac089d0f091d8802c4502c0026c9c9c80b00011, 0x60d8500c0c1cc8816046196468d8f08e0e80523c02e2889e184040100142454088b916a18934a06413cdc20c0c001421500601c050400a02412004080080428d514f8605a55762183615780915a24c20, 0x4020400a06c0100002152970080000403009c20040000402a1802000024551600800004544512d00c0005c0100400004081ac02158050240a0400601c540102428d51034600815a55d3e5a49362178, 0x0]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 666115 55968 autsM_0 autsA_0 autsB_0 specs_0 [] 10 10 1023 63 803 84 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 55968 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[1,0,2,5,6,3,4],[1,0,2,5,6,4,3],[1,0,2,6,5,3,4],[1,0,2,6,5,4,3]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 1218480) = true := by decide
private def ptags_1 : List Nat := [0x4b04b0002b04b0002704b0000f04b, 0x3504b0002d04b0001d04b0003304b, 0x3c04b0006904b0005904b0003904b, 0x5a14b0005914b0007804b0006c04b, 0x7c0630003734b0006c14b0005c14b, 0x524710005e2710005da7101400f28b, 0x5a6710005667100052671000564710, 0x56481000524810005ec710005e6710, 0x5e6810005a68100056681000526810, 0x56491000524910005e2910005ec810, 0x5e6910005a69100056691000526910, 0x566a1000564a10004d6a10005ec910, 0x524d10005a6b1000524b10005e6a10, 0x5a6d1000566d1000526d1000564d10, 0x56931000569210005ed110005e6d10, 0x524618005e2618005a2618005ed310, 0x5a6618005666180052661800564618, 0x5a2818005ec61800568618005e6618, 0x5268180056481800524818005e2818, 0x5ec818005e6818005a681800566818, 0x56491800524918005e2918005a2918, 0x568918005e6918005a691800566918, 0x524d1800524b1800564a18005ec918, 0x56931800569218005ed11800564d18, 0x524520005e2520005a2520005ed318, 0x5a6520005665200052652000564520, 0x5e2720005a272000568520005e6520, 0x566720005267200056472000524720, 0x524920005e2920005a292000568720, 0x5a6920005669200052692000564920, 0x5ed120005ec92000568920005e6920, 0x5e2628005a26280056932000569220, 0x566628005266280056462800524628, 0x5a282800568628005e6628005a6628, 0x5268280056482800524828005e2828, 0x568828005e6828005a682800566828, 0x564a28005e2a2800456a28005ec828, 0x5e2d2800524b28005a2b28005e6a28, 0x566d2800526d2800564d2800524d28, 0x569228005ed128005e6d28005a6d28, 0x5e2730005a2730005ed32800569328, 0x5a6730005667300052673000564730, 0x5e2a30005ec73000568730005e6730, 0x524b30005a2b3000566a3000564a30, 0x566d3000526d3000564d3000524d30, 0x56933000569230005ed130005e6d30, 0x569338005ed138005e2a38005ed330, 0x524d4000524b4000564a40005ed338, 0x56934000569240005ed14000564d40, 0x5e6a4800566a48005e2a48005ed340, 0x566d4800526d48005a6b48005a2b48, 0x569248005ed148005e6d48005a6d48, 0x564b50005e2b50005ed34800569348, 0x5ecb5000568b50005e6b5000566b50, 0x5ed3500056935000569250005ed150, 0x5ed3580056935800569258005ed158, 0x526d6000564d6000524d60005a2d60, 0x5ecd60005e6d60005a6d6000566d60, 0x5a6e6000526e6000564e6000524e60, 0x56936000569260005ece60005e6e60, 0x564f6800524f68005a2f68005ed360, 0x5ed168005ecf68005a6f6800526f68, 0x5a3070005ed3680056936800569268, 0x5670700052707000525070005e3070, 0x56937000569270005ed17000569070, 0x525078005e3078005a3078005ed370, 0x569078005a70780052707800565078, 0x5ed1800056937800569278005ed178, 0x8906201005ed3800056938000569280, 0xb9062010b1062010a90620109906201, 0xa146201099462010914620108946201, 0x9c46201094462010b9462010b146201, 0xb5062010b4862010ac462010a446201, 0x9988201089882010b5462010bd06201, 0xb9882010b1882010a9882010a188201, 0xbd082010b5082010bc882010b488201, 0x9c4a2010944a2010bd482010b548201, 0xbc8a2010b48a2010ac4a2010a44a201, 0xbd4a2010b54a2010bd0a2010b50a201, 0xac4c2010a44c20109c4c2010944c201, 0xbd0c2010b50c2010bc8c2010b48c201, 0xb48830109ca22010bd4c2010b54c201, 0xb5483010bd083010b5083010bc88301, 0xa1ca301099ca301091ca3010bd48301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xbd0a3010b50a3010bc8a3010b48a301, 0xa44e30109c4e3010bd4a3010b54a301, 0xb50e3010bc8e30109c8e3010ac4e301, 0x9ca23010bd4e3010b54e3010bd0e301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbc8c4010b48c40109c8c4010ba0c401, 0xbd4c4010b54c4010bd0c4010b50c401, 0xbd104010b5104010bc904010b490401, 0x9a4e5010924e5010bd504010b550401, 0xba4e5010b24e5010aa4e5010a24e501, 0xbd0e5010b50e5010bc8e5010b48e501, 0xa45250109c525010bd4e5010b54e501, 0xb5125010bc9250109c925010ac52501, 0x9ca25010bd525010b5525010bd12501, 0xa25060109a506010925060108a50601, 0x9c506010ba506010b2506010aa50601, 0xb5506010bd106010ac506010a450601, 0xa45260109c52601094526010bd50601, 0xb5126010bc926010b4926010ac52601, 0x9ca26010bd526010b5526010bd12601, 0xaa507010a25070109a5070108a50701, 0x9c9070109c507010ba507010b250701, 0xbd107010b5107010bc907010b490701, 0xb49270109c927010bd507010b550701, 0xbd527010b5527010bd127010bc92701, 0xac528010a45280109c5280109ca2701, 0xbd528010b5528010bd1280109c92801, 0xbb565110b35451109ca290109ca2801, 0xab565190a3545190ab566110a354611, 0xa3548310ab569290a3549290b354729, 0x3a9020bb569310b3549310ab56831, 0x629020005a902000529020004a902, 0x531020004b1020003b1020006a902, 0x4b9020006b102000631020005b102, 0x659020006d1020006510200053902, 0x5a182000521820004a1820003a182, 0x531820004b1820006a18200062182, 0x4b9820006b182000631820005b182, 0x659820006d1820006518200053982, 0x6520200062a020005aa0200052a02, 0x6530200065a82000652820006d202, 0x5a90a0004a90a0004c38200065b02, 0x4b10a0003b10a0006a90a0006290a, 0x6c10a0006b10a0006310a0005b10a, 0x3a18a0006d90a0006590a0006d10a, 0x6218a0005a18a0004a18a0004218a, 0x6318a0005b18a0004b18a0006a18a, 0x6d98a0006598a0006d18a0006b18a, 0x62a0a0005aa0a00052a0a0004aa0a, 0x65a0a0006420a0004c20a0006aa0a, 0x65a8a0006428a0004c28a0006da0a, 0x6d30a0006530a0006430a0006da8a, 0x43a920004c38a0006db0a00065b0a, 0x5bb120004bb1200043b120004ba92, 0x4ba1a00043a1a0004c3920004c312, 0x5bb1a0004bb1a00043b1a0005ba1a, 0x4c3a20004c2a200043aa20004c39a, 0xc000000040004c3b20004c3aa, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xbc000000a40000009400000084, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5e4000005d4000005bc000005a4, 0x61c0000060c000005fc000005ec, 0x79400000784000007740000062c, 0x894000007bc000007ac000007a4, 0x8b4000008ac000008a40000089c, 0x904000008f4000008dc000008bc, 0x9ac000009a40000099400000914, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xcec00000cdc00000cd400000ccc, 0xd4400000d2c00000d1400000cfc, 0xdd400000d8400000d7c00000d64, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xf0400000ef400000e7c00000e6c, 0xf4c00000f3400000f1c00000f0c, 0xf9c00000f8400000f7c00000f64, 0xff400000fbc00000fac00000fa4, 0x101c000010140000100400000ffc, 0x1054000010440000102c00001024, 0x11340000112c0000111400001104, 0x155c000015540000154400001324, 0x19940000198c0000198400001764, 0x19bc000019b4000019ac000019a4, 0x1a04000019ec000019e4000019d4, 0x231c00001a4400001a3c00001a24, 0x23640000235c0000235400002334, 0x24340000242c0000242400002374, 0x254c00002544000025340000243c, 0x27540000265c0000264c00002644, 0x2784000027740000276c0000275c, 0x29940000297c0000287c0000286c, 0x29a4]
private def c_1_0 : List Nat := [0x4f5471003c4711c0026eb8e905019d6682a109474703b66800a41205902a48940104546699a002905019d66d3e0aae3000b82dda49b8009b66e9b40096a6e9b80096a6d9b40096a5db88008ee5a4525a, 0xa42706366e67540b8d1a3442a47147668830ee7446e7210921468004d13e20d9a0026eb8e905019d9c18d708d00a11c4f54720c810f18346a74102724851a002909b94067670635849d272669c20a11f, 0x49d1a6713f4719d66e744f94709c3ba6297a5a934812210d1a00292a4e95a52930019c4fc299d0004699c4719da413f49dc266c274f5470f2728f23d8f9836148466c0047d2210672000d0345c247000, 0x1525ec5198c009883c4fd3520662001404d882988009826198e62984008ed149b00096a4e6740096a4d6700096a6c66c0096a6b6366c63400481474f9270ed4048843634004853f1092700290a458d, 0x6a8bb98ca261e74a51404da6e28695624279d0009a93fa54000a022702940011946a6c9725d9c271124526a8bb98c6c1793e692626318f596741a03d45e74000a29d1364c8679d0000a83c62d3528674, 0x4ce6c9725d4651a692745026e5388d08694641661cc2746177090a55d9a81e94e000216402761ca223e636a8bba50002858f5942919d79458181054e538004f9a49898c4cd199c27146a6c9725d12452, 0x9d16761d8f0a9915e82006c196b14e000226442861ca223e636a8bb61c001cd180b18f08a94091675d07d9194959c00088242317806c1d6ca940026c9725d97a5f4ce64985365014e2114e0013628535, 0x50122106e4002e3b92e30025a8f6e40025a8f2e30026a59e62631870014e989a44f5670ed365008459c004fd3520d670026c9725d97a5f4663c8f533992619c11a902429c64453a450f13f4d66e20ca1, 0x57ee72ed18535495ec3d1f6e84bee60025a1cae80025a1b2e70016357c1957c005491d5543d2053a94d30b95485307db98009686bb94009686394c00946539440061e3eb8e6ab903c4fd21102e40026a, 0x2e6ee0025a1ceed000bb2f55b2f40033ee9bada367c28bb000ba0b92a5684aeea08da6bac00ba02b4aeea0017c6a889ba4004fe6e5026f9b66b66d2192e4c6719d6351ab911f592591825795651b9861, 0xb9aee221684fe6e5026f9b66b66d216351a2144253d642a2e46a53dbb2ec0025a18aee0013f9b9409be6d9ad9b4858d46ae64f5a410964bb17b2f6e9bb6ee20d4f2a19e68828b98004e5880f4534b19e, 0x66e4b9319c6758d4693f4866e502e6bb888bb1a4b911f592591825795651bc5a92eee957c6115d485318f1f44c5cd5f000cfba4bbbbd8f0884cbc2f1001b15cef0bc0005d5af1c6f00002b15917bbc00, 0x54aef63c4e13421bc2f1002e9bb56163c2c15d185840008590bb1616c04f584000681809c296ceec000600f2ee222e62eda9bbd8f13421bc2e6002ee27ee954eed1854845d4a0f47d4cae60026f9b66b, 0x6982c2f4000a6ec09d8e6781f2e4a86c12c69824bc4005eda9222e6000cfba6eb6859f09e510026f9b58d57c3c5026e9ad9b48a4b9319c6751a10c60692e49ca5995e55946e6584bb5eef1ba1610017b, 0x9f26b000bd33cd2a46545859d6719ba4ae528d2b5a01c08da69440092e4c66c0093e50949610008094c895a55f0026f9b51a9ad8d66d5f0f1409b961592e44f5a4946e62f6e9bb6f1641a0084b92a12c, 0x202535a65100153bcc5753ca1bd13cbd4000a8d262af4001884e829bcc009f64f6759c66e7c0fc8054e7c000b628ef193d9b6759cbc8009ee7d9ae7cbc4008ee7e9fe80a06e91cc525a5532267c00119, 0x1694b0c2beaf764aeabdc000901d69afa0015f1f2edbe1932ac3f4ad1e0f6f90015f308495a11ebdef80007f0faf6bdc004755207af60025a1f07c000bdba651bc992220c29f2e54ac1c0f42369af5, 0xbac2363e6b000bda46545859d6719ba48ab29251000800fd532ac002f6512ee7d93d9d6719b9faf9bdcab0fd181892bba2ee64af6120620003f2d83a9b27b9f66b9fa7f2028054e8107a63188885a062, 0x6fef90018f0882465c8c5e01b075b2bdc0006c1d6e2eb0012d4bc649ec009483c4e67b948001e0664be7b0013b4c4679480093e509400094252950cf6a59228e5000062b98bd2da5133ee8baae94ad68, 0x96d834657833c3e06ca86dd6249058450004743e1124a4511992e4c4856493453939c293ccf28d7b450004e47f96d35bec00512f7bec2c686f7002954a4d11d96508af950cb6510240b193bec000ac23, 0x399dcac4e180800931d0809fd419fd002b6741d0002b975a4c002ceb3e4b002ce37114002ce364d90003dbecb645193091a606ca8075b83424b280a1618d000151604581fd2496d190fa4b001141fc85, 0x8324e3600000ed10200092efc00ed101400374e036227aeabcaf80300c000200200c0000803014db00800b02c1b0807020da02000362ce36000450d97f6028420c93afc0024d930fc93800aa1e193400, 0xa06011de000ef3c22e0100036dde00800b60010040036c010080437001000d8374e0000db7b8dd002d236cdb000da36ed87e8db000d94524b015d0789ec021fd360e13c9dc860ec3600092c0836610, 0x8460d3f5fa001eb798fd7b800ae5ff75ac8b26ca052cbb3014002b9052b8adeadb36a9aac14002b9aa014b3414002b1384e1000d8009fd819deae9e27b8efb6ae0b85de002d8b7dee002d8b65e2000d8, 0x8b23438e34000db761e838aa9000fa3e63592c0036ded7b40036c0701c0036c0b02c00362a8050f87b9fa819d0830f27f201841f3430fc89dee000db7e227000db7da10000db7740483000ae8d381800, 0x2a8aaa2fab2b0abaaf8bc008bea88bc00451f4398fb8b4ea7d502416387d4007d60d359f5000db7d5f5000db7d1f40020b790d57900074dfc356ad000db74aab000db762a90023aae4148aa32aa512, 0x3c5ea795df440fc7860378400aa1e1820d37840036ddf77c00aaea9431e478d0185df2355e4000db78de3002abaa50cab512450028d0fa3d5e4405f47d5ea7c1103f0d5ad61300e033c62d8a4ea8bde4, 0x1e0c7b60192e0b400d6852073a1f5001e182a0e4010000114786a979227391f27ee008410b784003d4e47edf2000db7a1e4001144451278600391e3374eb39a15750f6784008d114aa402449e4800e6, 0x76601351d9001de385ee8321c8962683e2044d10396333940044113ae62b88000778e183004aa6ab7b90c88617880f74061478e4b87000778e17ba0181ce88520d92cee78de48710183000360e17b80b, 0x10f78b9fc841f33b10c8c2273f22575400051138ccfa8860f89400442208d0e4446a9884003620c78de47bd013a2177550c3de1087000005f5ae9e2b68e17b9d983c0492ddf7bce88300036def7bc00, 0x352bfaf5d50000eb540e000d8778e17b9f5396068321c92e0b755eb799db89d0135df4430ee7f1df010e5001f135ed2b58d7001f185ad235ed735c004422576c003621c830e17b8fb3a23577dd576ce2, 0x819d5b6a11379de3ba2744113884148ccee000d8835118d1faaa24b8c50135df4430ee74e05010ee000d87e5e94424b051de000d802dda009fdaea0675611782203c0f0000d80380bae9d502c00b62bb, 0x848de74c00004d8394e13b80601c09350d502a27888dc74cfe35df24220e8790a384008261a388ec8b9d3000d87d21b3f8dc000d8931d0939067cc0a000db77409000db0240a018dc018003600bae9e2, 0xafcdcae8e137000aeebd38400004d835235ac4077f4097b40a354e289e2282a2e370ec3700036001394f0385d3740067b40a350f288a1f368da001dd369f67e108368007ddf9425dd0000bae9e281ada, 0x80cf7841f743227355138cc12000db760df350d5ae8d97e00e440d3890d5000db37cf27a006355dc7b0e435400ae6b6ad4f200e2441cfd864f2002b9adab588d063f2183c80036002780043c000004d4, 0x2c033e0fbac4f03a1fe80e053dc04841f77650c89cd544e330480036c0c03000004e502cda3e0fbac4dc01aba78a06b68de3c0e881412011d902c00360013940b368f83ecdc01a06ae9e2b68de049fe, 0x3a009002ba754dc000d5369fa930dc378d5002d8b74de001ff75adeb60d437000ad6b97e8da002a893608754d50000b00c12356b5ae5fa04800019d33c0ee354003600103006ae9e2b68e1b02c1b08de, 0x36eb97fdd678adab6cd5052328aa3a749d8439127f20f38cda000d5368043bedc354007f201424da000db749d8420d50000b00eb1368f804800004d802c03048d4354f83eeb18d4dc025ed028e276a04, 0x768fb3de35864da78de44051282e333d106ad2288d8e93680036235acab3009d4768f938a0b8b8ed8c2b4409067d0d58cd0342e373680036eb9759ff78adab6cd58ea2a052323680438a2c7a11235400, 0x8ba1d3a9048d9e33cc04000120240b00cda3a207012a9aacfb7ba34356334450a83e4b78cfe3fe3735400360027680902c030120136a1176d1079234444da000d8025eeacab302c030080481e017f1d4, 0xd87d40a7680a000f90d4b23800b0240400e12b50d52b42f37835000db714de000010bc2f000012b4ad000dbb4cd5000d8024127bab2accda02c033ece88d6077fa03010f7aadf335507ad2303b105, 0x370ea3b000360e83a8007a9e5938e800006038e4818090121439400361f0390003600e03800a5435324c9000c9380e292cc9000d87a9e5aa0143f0e20000b024120100a00deeaea35324af2d0cd73cc9, 0x3b4163b00385004278983801326413000e53b4ec0bc03022143b8043a893058ba05800361c32e800394ec3b403850043a8083b9b56e4bb058ba3bc16000d8724ef000d8b40ee000e53b00b84ced00009, 0x199654fc2f2e02f001a362c860bc005a12b094160003c4bd2b4e4a09ec6462e5304d6c2d8b9690130003c4e4a05e8196298bbad1d206952003e64da3686f79292109089110d07054f5782014dbc324e5, 0x942e9be81dbbd4f949650bc98210a168d893442f0013b1fe5b4d8980003d4ac7f0f02a4e4130bc980bc00280a16314f1fc44474980003d62c9f4ec3c4e6eb5e937065b95f4bbb95aaba4164bc24a08a3, 0x5499347859324009ac62b98bd57d694b0240f42fba2ee951525859d6719b1783e54efa0742c1e0565954f3243c0a94368cb80bc005153b210c90026b4b03d5a42430862b98bd57d2b45c7f0f99b6719d, 0x3085695d8f964c94854b0ec7e48975134c90005f1314d5cc7e324000f84492920188002f55f18ae69ac2f1f0c91fd520f99b6719d93d611b25433c2f0025a1b06c000631b17c1b000b99684ac883083d, 0xa4cf3000c2220bd57e7d9f27ebd8f04783f3c8002f47f2d8c9548a3bca7d93d9d6719b9faf83c0c90025a3bcf0001935a4733bc002f4b60bd4757c3e1899b48128670616755393d61b9ca395169b9a55, 0xa9cff135b26641921d3c3fc00531591d48764546080ff00155520a019159528603f8000ed464f0fc55d80180184597ea6865520fc00087281975541fa9cfc0025aa84f90025aa78f80025aa58f70025a, 0x3f0003f1444e8b820d995191b080fea9cfc0003b3f1464f11b210fc001694a07963cff46d014e9800ec184f17e6ba9a22d5e6c8bc3fc00198a12314a4f159609b017c192f15e404003f1444e8fe91a9a, 0x2ae4514a91a6cf3a70f73e297a7e98a82993e6a2a92a63f02d3f8ff4054c409a05b4742ac0011957528871918a55454408003fc7d1d56d5298a21c656215514d010016f688753fc00522463f8003fcfc, 0x5a4ab000c95a0c22202f2f55f548ab66d206719d93d612ee54ba5533c2ed15cf263d283f07e5d94c134ab0014a5d04c3f00020045291533c80032568221523092b0bd472f55fb8e3f904f22ee44ba553, 0x918541d18b684874040052d5852556190ff00149918fe00078159153c8002acbd2da51ba2e664ae51224f66d9d670480024f586e5952e6ba0c90002f2f55f32568308ab1219b4819c1859d54e4fb9ca4, 0x131bb5cc72418005e65b4d53440c1a5e1030025a96d19611341c8510ad1740c004e54521d020012845442404006492c5c14d10c604a18f5614b134666c5781bdaf3fe9aa9d010641f0b53b50c873fc00, 0x5f4bca9c53061b1081020b5a30788718c00969a164d895e50327c632252c4181e078000782b4e51d0685653c1e0011b1591d55d5240460078785307768db82a81e0025a5e0a663cc50912846c6f13d4b, 0x910f73e245a5e9fa66a03e6a2a92a63f8634551b21c6e1997f5606d1bc5f5782f0016e52c5f119565c0656046e1c15e1b8005355a19c87000fe6492c3fc7d1d56e52c424046063d5a13067195af5e156, 0xa1a83a12e3a1e3f9fe419f6431780096a80120002f55f2ac7cbb8c96759c66c2f54ae59f2f64792c0fc2f000bd2acc96759c66ee38fe41bb87c0bd4757c485a4c21783e64ae83ca91a6dc2a48f3a72e5, 0xf52c6e5ab56c4f3f045692e447d481b47d1814c1b8000be811226f9b6ee5491db967d6967f66d9c6764f6341c0f5b956d2c115a4b911f1b4604895d0644800121570181b40045d1dbb8630002fa0448, 0x224004f6792ac0045c3d4b9489e6e4224000706f1bc001bc704896206c6f001215801a1bc0066d9c674480be6f9b64f6346e1b8001b86f1b8001bc704855c0686f0006017d641c0004895d06c6f00117, 0xa542a349a32d9436882b34800a542c34944688b6348004e88096d353cc005b54a100f20016f5304132400200a45f0bd0004845c3d4b02f46a709ce759da779e0892aee4590456504f08cfc1f5754c822, 0x2208d983f800a54b65103d342fb3dcf7000b6641a10b2946981b2a01d3dc85285813dc002d8f73f8c25a5b2241811fe5b60d191ce3b3dc006a5b133c9060d811fcfe001ba704cf2297b6307f3dc00, 0xcfa40885a1b11ec90461820fc804647b000c26c890605822888860c88000d250c3d510fe6981c2a4725eda95f1aa2447200144a552906ca95f08021a5b46583631358ec3f144721912558d4817c72, 0x24000361ea220005dd38294206a07b00295348f750c720f4fe511a606c1c2a47b3cc88479820fc45280a1929215918614c720008021a5b465838ec3f1cd182200051295641a033e906e87b4e9352007b, 0x788c625ada7205b03ccb04035000d804010000fb2d5ce04000394ec3b403850043808876ceab1c0f040e1044903480f00001b04d200001b00900022604490890d2449e7b0ec40440036ec53480036ec6, 0x3d0903490d7f8f18b8e32d60143090002398a10f2d4d2000db35dd23a4b50022f8d890000e53b4ec2b403022143b804380ea388c68d4cb040880004068035394ed3b0ad00c08850ee010e03a85c266ba, 0xdc00450dd3ecd6848dfb5214354b40c0de24000375e3240f67ee15398eb00802000dd79210750e67ee00428900024b3e81438890050003600b00c047e809049ee8524b791e3834da8d630415047ce17, 0x116888000012507b000b620070101226803c0a8533cc721ec6a0d488050e0024127b8da8d4e60dc900d400014dd791d7744f642a10240000dc720dc00450dd3ec027bcd6848df85037b50d52b890, 0xc81033834000e53b0ed00e14010eaae9e2b68e23823503cb10d0322c1c60c800284143800b024120100a00dee7be1231ad43547b220b48d45d268b52d00036dc72d400050a13309c2b8b4000db728ae, 0x5a0236982b202f50bdc166d9c67561324f21f47e4b9650d256960b46f11c6ec4a07d2131800082594884b2d0002d8800d5210f01f0a5224f1a069c4b104186457e2d0e53b4ec00c08850ee010ea2b0c6, 0xbd114574a18f13cfc1f9765304d13c001b84845c3d4b06f224b6290bd5a0236982b15d6453cc65ad9e1d03c489321c07d528740012c2d8f34c0661d1651d0001f4745bda02e074001170f46f4b0b6, 0xa3a8f2d1bc0a054488d20025aa2ccc0025aa24c90005e66d9c6744f224c60011893c6e1d16905aeeb955222400200a454c740007f28d521b8001226f9b46e1d18d4804f13c0013d694b0161fca35484f, 0xb3e027f403b44d70000c01eba34dd585089000db0340d000631799b6719d9be6d1f048460890f58d120001799b6719d0be869be6d51d8d4824f584c694ee71b2ed54c57a2256708c99628a964cca328d, 0x170990340c00282a18e53b0ed00e14010eaae9e2b6a876f16412c5b7200d000043800732cc80400c000fa0140c01c0d35c89ae9ea34dd583e2180ce775dd1448d901c0089de43d50b840d9000fb224d9, 0x6780c050e0024120100a7b8da7bcac16e350dce624089000143800902c0301212b50d516cb23048916c0036dcc22400004be16c00129bb14d9e688e53b4ec2b403022143b804380ea38aba2580c8d40f, 0x268b522000050e002c030103d2c89c0e033710be000d8008b200063178d21bd9b6719d93cc61b03d94d1e0beed1206e5a0236e85753d641e565b9c2bbd5c10f02a4853a689bc128a120c206ed444e053, 0x44ac01cb3338c82c048000d8738b0000d8004dd38a352c4c092ce8ae9e2b68e1b02c17a8d4b1ddb84cb000c11044002dcbf2c1cd2c000284143800b024120100a00dee84abab50963547b220be8d45d, 0x1bc3d1219b6719d0be4f3186e94ee71b2ed5a11ea6c23a75c16e8f80aef51e457a7d655914fa80f9a8ea4225224f07012c844854a6f16f518291f454681bb5aea54e088394ed3b003022143b804380ea, 0x9be6d6351a0be709ce759da779e0abb91640f13f49e6e651960884f0005e0bc633483d1bc4846a709ce759da779e0abb911f15c6d13d1812000bb46c1b4006e45715c001b4704895d0645700063178d2, 0x2451d200804d4888900282a1a876e9c2091470a259488541bc001feee0586e002e528c1618c0094ee754c570005e0be6f9b51a9c18d9ce759da779e0abb916413d4048a6e10e95655940844f0005e, 0x21d716b415054009681505400184745a47f188a34a17b159786988723c87000c430dc12ac001204f1799b6719d93c6115d181d16918c6e5ec565842fa1a88959ba32658a286f331bca3089a368fa386f, 0x15c59130001799b6719d13e4f121201847415d185a4631b97b1586fba0161892863c4e056f05d44c1f94b05400179201204f66d9c6764f18457460745a4631b97b158161898f139280bcab134896bd73, 0x164a12359e600542a9a8138000f4245a4b62f4744ac59bbae55ec55000b8105c16996507c4b0a5a72a9a8150774c82c2f59f13800185181d169091c16981f0b0561542968da169caa6e1b72ec4d0006c, 0x4b0472f54516423648620005708455599904612c1e8472f5a216457001c16981f0a59015c001044e15dc16981f0a5901380008455641184b02711cbd6785915c001044d53c4e155184b047200a42f53c, 0x800024127b80b00c048524b368e62400200800014dd3edef344a2620cd008d62561237ed4850d5270c72b8020016c67da35c0751bc0013c48179184b047200a42f6ea662f3678500d1740d00015518, 0xa5916eda71507706177594830d03d0b1452f46f6247f26002380ea052ba394ed0c9d51ec03020070da143b8312e89e0c400360012800b02412010030200a7ba14b409392e12b50d5168028d45d268b5, 0xc9184b13018447200a42f4f353eea5faf519992192ee594505ad76590350c8000a83d0b032ba92bbbae55ec320003d1fca35f57b04ee80c80013c481782f488704844d5914f1392a15c62705a607c4b, 0x1b031074344847048aeb0a8340001a0a5b60d0004612c164bd0c80013c480c43c0c822155184b13018447200a42f4f353c59230a164982141b05d8710c400178310f12113c480bdc1698200a9a86f019, 0x6764f18c3d0befa6998f6e86d33c471356e4bca60f1b65fd3b09ca1281860d4001f56c135224ec701a9215401a134000f0f748440134005c1312e03c3dc47002ef1118f0d4000545e66d9c6744f93c2c, 0x4ad6808c3d5ecbb0703169a531b2f5134001fca35ec47002eeb957b0d4000545e66d9c6744f93c48130310c81d0d1696a87416434000150bc240d1ba0d6e80d0001784805424058355904f2d86e66d9c, 0x5904e15c6d3c031291b0068bc485b21c020488150005e0bc1566d9c6744f93c340d4474ad6808dc11203d1349f478615904e586566ee58470b46f0570001f12921138000545e66d9c6744f93c340d447, 0x5a4631b97b4dd3bba12d4c4650d0001b4310f4345a4631b97b4dd39ba27b134002d8bd4accf0d4340012c4b930200f3191380c4001799b6719d13e4f1202f054340d4474ad680f4237044d27d1e18450, 0x4e0a447c3c0a5224f1bb6807012ca06f1b2541881501a2a99e53d2a2204d394ed3b003022143b804380ea044ac01cce31c10020006e9651dc4d0006d1343c0d03d4b12e4c8804e13c194340006d0d12c, 0x1c04a1e4a0489bb6c16560af40a8532f00c689bc6794f050aa3800b024120100a00dee7beba2b09616e352c83827433710080002f13c5e66d9c6764f055470d0b62f4481d059648236e9c1140610f480, 0x11d2b030001f04c4ac4702800055471783d021420283c51a7202000055470f4085085e47d215104002800055470f44f1799b6719d93c3447c480bc802d8a42f4744e0611659208c50705ba021210c4f3, 0x6e8d16ec4a4842a488542ac2c0f5196951a6859f2dd454a87f28c98135375eca06241e008dd3a1eaae9e2b68e292df035094045db84e0f01de10d8b300caf71a110b89e040010003d3ec3970c1000035, 0x4a4025103d50efb260a02846a631161fd1d0fa4a4852a10d6417c02002952d9430f4f30080200144a54024f08096d3600800512954a4a02846a631162011e0fe4a4846017d5400800004d8a0a86a1d1f, 0x14000140302cea84cdc01400016ba3720b83e144000404213248ca72c05000d804010000059364c3a0fb8460d3f405000143800b02412010037b8da84ad4354ad16e35008e624002000020dc0200295, 0x2f5930046e6f1a34dcab12c8b6ed220a413bad214e47853c535948367c02394ed3b00385004380ea38805ae9e28d40fb685c2649703401000fa01c9b32c050140001406038e48180901214014000c005, 0x292a5ba400500c6c0180000a4a96e6aa0a9000c04ba417014004612c0fc040025a00c030007314826460030027ab8801970020002f1799b6719d1204f93c1551d1f0d0080280c0c855705ba1582c, 0x96a61038000080c0053351d362092a1952e0f52d516e52d9a95a4c2034000053351e624f40c000070191902c000211a9800a000080180797c0800008008090200096a5e0240001c06970080000600407, 0xf00535280814d872bdc0f00001972e20265f61e603c00e4d5192dd440f42418d4398c3e45d24ba1a9308917040f9908a281904daf73402c3458b03c002dc014cd23228a01059054453295b403c00, 0xf13503c810fcb6461430f40d000014d65cb880997d1903d3451c1003a60990f0205444a46319a634a01105943ba0256480f0007f2165b4d011000014d53f6681000001972e20265f61c0e03e644cc0f, 0x4c00005365148204c0000547031190103d4ad170f8120000da0a850340000547a1919030040f40d4ad170f80d0000251c014640c0103d9700997e60b96e86a40d309413c0b603400030014cd1951c0d, 0x51c0c049194cc04b96870f663ba1a904cb60f96948c24244144d5242805f4d9515681b149a662c2a01400005190f136498a017d58540520698969829050000154700519030040f533504130f13550c81, 0x5470325c465330265f982ed6a97c034122d96808c9198c1c6982b04d35281366282a030000043c0a536620a004c0051c051f00c005190343d4cd4203c3c4d946208120012b45c3e034000080d01401, 0x4d41263da63dc832a18398c1200007019360ac2a62812000070080602c3d016e74d8c208e86a1eed5f09198c1c6982b0a98a030004b1180fc49a128301400008050324a96e9000c6c00c0000805b9c7c, 0xbb4145f015001786988f050000882abe4130000702c0600c3d0147c4d4a0031684d81204c2b0a9a96fd7a07020065ac048000180700d352813663da6214f72e41b60c815eaed67c2804c000180702d36, 0x1154f0300000c0b018070a828708f004918010529d1676a9782a41300002b9eed6a812000070180b008030f53528136016e703012088130542870aed5f1b505019071b1030000180201ee74d9a86141b, 0x5e1b308967064a46c81e00007019694d97a06c14055c00b0cf69978629bf23817000030641b080226b0150000b01807460049d1671154f0500002c0601d35281360f40c04d7a6141b3c012460049d167, 0x245a9bc2e806c0001c0600c0b0900c4d4a04d81d06d7a6082a0a18f6f42005ca898db1244170000601d354ad43ba0816781700007018034d96905c2a0a0130781d06db2080226f4130000601c03009a6, 0x540002ee304c0002c0a01c06030131f0120352b45e70989a459c511127153cc22a1a90300001c0602c03009352813604c05090176982c0a98b5e819055ac6448a06c1e18c13000064fe6e0780002e63, 0x2c0c068130ed362801f22c1506d80076e7014170000a008f06c0a40540004c0602c07008030303b4d8a09c240989a459d409c64292644914151951610d4f068a75417909c58639a822c130024691e48, 0x4601a0000a3c0126f8140b01a0000a6b1ad314125c8190000301c0602c0a056630303b4d8a05e429699780848e6bc17000070180304c0c0ed362801a5e42909c176f4216bc15314150000700c0a00806, 0x4d98f23421000671f9366296d0a0b7678200026c8f23d4693e8f934219535f052078005948668442299156982b07400624a255d881441b0000a3148e3c0126f9780502c0500002c0a0681b624520b2ed, 0x5001b0003a9b0ef096f128c6b5a0200003a9b03d51cbb1ac1e28c3f5a153094806a9340b486289281a420078000816f688671f8774d97463c3b231350800008176534215b54b11820000664d5880ec76, 0x60200202c0301c0a04c0e9940c0ed362826305417bb0189981907c8b069a65e01406da933c140025b6101b06c004d66c9725d4657906d8928a63620bb145aa4748f074690143d0782051da10ee6e, 0x4f99228c140000c00c07018124f8100ed365008404c000300601d3404800030120300001c065398c048000280b00807018030303b4d8a004c1428ee52ec0d5a03d07023011a6bb4120a6ea5f1882440c, 0x4d3614aed33c14011a998ca254ca45a425034684a08404545054000080601c1202c0a04ee5034bb14aed33d530101421820050009b25c975192ec146a969079180fc52468140026c9725d464050f425, 0x81301c1201817020030303b4d8a05f189b9ca409d9f9a4829a12a065a31947a99d6e0610154008001350ed364a867064000201700e65020000200399017000130200203808000070180a0080b0480c, 0x1c064d8070001505ca005c00028130080602c0c05412020a298cbb6a863014694a08620d44014000200601d350540000c07028130080602c0c0483b4d815020a298cbb6a863014694a0842194602000]
private def c_1_1 : List Nat := [0x19a635b16a1f011058010001404c02290020001405d530500000c0a02c5205c0001c12288140000502c0a98c0700003050050000500c030000804c0201c0305d8b5f0282901800c000180f67c1800017, 0x602c130100400003015a900c0000c0a33c0300002019690080000c0abb4060000103128004000041205483004000080c020060040100001972e20265f042603c14703a644d00f4d5195112918c64, 0x40201c121a0010000204c0b034020000200c0409402]
private def chunks_1 : List Nat := c_1_0 ++ c_1_1
private theorem chk_1 : checkSymLeaf 1581345 1218480 autsM_0 autsA_1 autsB_1 specs_1 [] 10 10 1023 63 656 74 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1218480 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 243360) = true := by decide
private def ptags_2 : List Nat := [0x5e471000564710005e27101407448b, 0x568710005e6710005a671000526710, 0x5e481000564810005e2810005a8710, 0x568810005e6810005a681000526810, 0x526910005e491000564910005a8810, 0x5a891000568910005e6910005a6910, 0x564618005e2618005a2618005a9310, 0x5e6618005a661800526618005e4618, 0x564818005e2818005a281800568618, 0x5e6818005a681800526818005e4818, 0x5e2918005a2918005a881800568818, 0x5a691800526918005e491800564918, 0x5a9318005a891800568918005e6918, 0x5e452000564520005e2520005a2520, 0x5a852000568520005e6520005a6520, 0x5e472000564720005e2720005a2720, 0x5a2920005a87200056872000526720, 0x5a6920005e492000564920005e2920, 0x5a9320005a892000568920005e6920, 0x5e462800564628005e2628005a2628, 0x568628005e6628005a662800526628, 0x564828005e2828005a2828005a8628, 0x568828005e6828005a6828005e4828, 0x5e2730005a2730005a9328005a8828, 0x5a673000526730005e473000564730, 0x5a9338005a933000568730005e6730, 0x910620108906201005a9348005a9340, 0xb9062010b1062010a90620109906201, 0xa146201099462010914620108946201, 0x94462010b9462010b1462010a946201, 0xa4862010ac462010a44620109c46201, 0x9188201089882010bd462010b486201, 0xb9882010b1882010a18820109988201, 0x944a2010bd882010bd082010b488201, 0xb48a2010ac4a2010a44a20109c4a201, 0x944c2010bd8a2010bd4a2010bd0a201, 0xb48c2010ac4c2010a44c20109c4c201, 0xace22010a4a220109ca22010bd4c201, 0xb48830109c883010ac483010bdaa201, 0xbd483010b5483010bd083010acc8301, 0x99ca301091ca301089ca3010bd88301, 0xb48a3010b9ca3010b1ca3010a9ca301, 0x944e3010bd8a3010bd4a3010bd0a301, 0x9c8e3010ac4e3010a44e30109c4e301, 0xb54e3010bd0e3010b48e3010a48e301, 0xa4a230109ca23010bd8e3010bd4e301, 0x9a0c4010920c4010bdaa3010ace2301, 0xb48c4010ba0c4010b20c4010aa0c401, 0x9c904010bd8c4010bd4c4010bd0c401, 0xbd504010b5504010bd104010b490401, 0x924e50108a4e5010bdaa4010bd90401, 0xb24e5010aa4e5010a24e50109a4e501, 0xb54e5010b48e50109c8e5010ba4e501, 0xac525010a45250109c525010bd8e501, 0xacd25010b4925010a49250109c92501, 0xbd925010bd525010b5525010bd12501, 0xbdaa5010ace25010a4a250109ca2501, 0xa25060109a506010925060108a50601, 0x94506010ba506010b2506010aa50601, 0x9c906010ac506010a45060109c50601, 0xbd906010b5506010acd06010b490601, 0x9c926010ac526010a45260109452601, 0xb5526010bd126010b4926010a492601, 0xa4a260109ca26010bd926010bd52601, 0x925070108a507010bdaa6010ace2601, 0xb2507010aa507010a25070109a50701, 0xb4907010a49070109c907010ba50701, 0xbd507010b5507010bd107010acd0701, 0xb4927010a49270109c927010bd90701, 0xa4a270109ca27010bd927010acd2701, 0x9c52801094528010bdaa7010ace2701, 0xb4928010a49280109c928010ac52801, 0xbd528010b5528010bd128010acd2801, 0xace28010a4a280109ca28010bd92801, 0xace29010a4a290109ca29010bdaa801, 0x240000000c000000040bdaa901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xb4000000a40000009c00000094, 0x12400000114000000c4000000bc, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x69c0000068400000674000005fc, 0x78400000774000006c4000006bc, 0x7cc000007bc000007ac00000794, 0x82c0000080c000007f4000007e4, 0x8a40000089c0000089400000834, 0x8c4000008bc000008b4000008ac, 0x904000008f4000008ec000008dc, 0x92c0000091c000009140000090c, 0x9b4000009ac000009a400000994, 0xab4000009f4000009e4000009cc, 0xaec00000adc00000ac400000abc, 0xbec00000bd400000bc400000bb4, 0xcd400000c2c00000c1c00000c04, 0xd0c00000cfc00000ce400000cdc, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xf0400000efc00000ef400000e64, 0xf4c00000f3400000f1c00000f0c, 0xf9c00000f8400000f7c00000f64, 0xfa4]
private def c_2_0 : List Nat := [0x97cc66150005f534af5cd0282a21050a87447fc043a6156540000a971ae9e00a7e2755505fa10140a00542fb639f86cc0a7a80029faac4d8ea057272fea000a85f72a361f115a3aa, 0xece5213a01cf27cd370b88bdab002fd401b974be6131b1dbadf50650f5906ed5a7498c60825c060b5943045ab00081ff0130a8d644f280d1c6e4589781074d5802fb7ea84bafe1b, 0x916ac00a05fd4190ca9706e5e3db1d92dd30b2dbe6366b46ad4b1a5a08a102bb4daad76cb6874c4a3861635600b1a42db6d002fd401bb1dbadf50974be613199cd66f38650f4ddab, 0x68391aa34220c0f52a9639e0a080b8b8cace613eca9ac00269953f388d756a05c8a2a0201eaf1ced02454000a0651b97ec8a86ad34b99f9c47a35533406844182e0f52c9505c202e, 0xc26b534b9a05054428a10d64d432bd128d48a4911c02e18c79440011cbaff85c461b0fad002804acad608e5d2693e27203d34e461044d60014025651b934b99f8f45071930d4aea6, 0x1a592e7d0ca80017eca5fea000d5b28dc9a9fc707aaf511e158038e002a0c24d32a7e711aead40b9141b94cd01a11060b83d472592a5105cae2e52bedba548e00140ca12eb2fb7e, 0xaacce6bab004aa566aca00323908d280dd088b0896d1c174a892314ea7400b201a592e7d0cc7000452245944003732941ab8e08e5d6fc4e42dd910d8b089927f64c35501ead144b2, 0x538daa353aa556af58ad6b0705936430071c001cab7ac00647212e1f4be61ab84b44af51a9d52ab5799d626b5a9bce272384456f5600c8e425c3e97cc05c4753ce46d38a8cdea754, 0xaa55eb15ad60e0b2c54e8025daa228ae1116110fadf90a85bb2593a80025ca08e5f72a3e51470012e50472fd84bfe146c3522911c11c004b9406e1f4694591c827729ab8e08a2223, 0xcdb1d7d9c0d4c6a353aa55eb15a8e4ab3b2b4b25c291c004bb5585c20fb57ac8e11c70d18e000d8c505c7000a0976aa5f308e27ea185c8e13203e1127622beca08c35ab53cc6a353, 0x4f8d8575196d4ea8c7115bedc1aab3f907580dd656b92ad84806598227400964b867240063e498b201c04910c7001641688c90013aa0976aa5f30376172396c2643303dcca7f3422, 0xc9d128d4881d2606001f0f5ab9300341c03d22c0e8946a4d223800504ba5f30d54708a9dbf612ff861b4c70f8863a7c883570274002b0d089d4c7004b9411c22a77546e1f0f612d1, 0x4e8006c3e68a9c8a2e18ca93400502767e9a5cd028271a10da87034f8d1706e1f3454e45170c6546e002767eb950268e340a0d0a87034f8d0f46e57ab8106e000d86b03818023844, 0x89a7c00b99f9ace2b84d27462d13d1ecdc9f094b5be30351bdbaa00400e0c1008c91d2be14094a90a863ec025f0ebfc020083ad0200983280019237a14604696a7c006e55279523b, 0x86b14c83780808040066008c4e6129c818860bb69f2540100198846081004544bb682e020000afa0200044ba6f700c238008fc884b03000200713500027e7b5ccb4606a37a801003, 0x12fc401d7c218002812c7804005ccfcd6715c2693a7a188040496c9050dedd818c2392064894020000ae67e6b38ae1349d18b44f47b3727c2edd50294770308471930f5f0a04a5f, 0x280c1192d6d849b4005aacc10b5002197e200e939fe86000a04a579321800b99f9ace2b84d1e93a01430b9a29f5fb0c502573c164c1f33990dea67d958310800800401d303fd3e00, 0x5ab68aef80fbe44e0f4b244080c2fc3002009f9c4af2676964184dc9231f20041afb24110649df0005fb25b41f29a0f246502335a430283e8241396b68002727245daff738642c56, 0x389ac6a3d53274013f3d9c4d6b9372e134011a8f54cd022650612c091192d92402316a9d6aa3c3a075fc14500100218a0704f2fc980f2cb116a005ccfcd6715c268f47b00a197470, 0x1a1bc50b542081ce3117b45ba6076a44321549380ac555f2d4002837e4819265abe1a2047cc314c565a8000cf948980bec37c800406461be4003109c79f00082c28620468ad4013f, 0x142fd9220270392281001047cd1228c4ba5d004b25412236490a5d000d0df925aafd92202eb9c4c0e63245026087108831588128240b8f9040020188bda3226e980ba9170054ba00, 0x570d00200018ff248533002305d2102202823317401178c18c840841174013f3d9c4d6b93700468ba4e9bf245d1b21902f810139ceed7f8c4ae50849894601002fd085706499f000, 0xcce6b379c331bf259d1711d387b000065c362e8d72666000065d2f985f6fd84bfe030b31c0e0b06c75d6b4581b75974006e9fae68141359c4f742a18055f442e80ccc97c90d41076, 0x1e911691696c207c84412184a0c361ec0126939a50c001f91a2882000057423371bf255bae206ba371fa9502004e0964d27629a5020000ae8365d974be61329a4d846eb5f8b32d98, 0xc5e471950c6d46a754ab562b281382bd7e6053c25695b09941f4af0022324504a2d0000c44258b20f554a0b0af0006c58fe40800ba01971b9741b3dd46a754aad58595875d644681, 0x4f61a2ecb95e2bc8d5720225f2e5f2353315dc8d53040a062338454cc0002032191500649288c27c0c005d00cbaa354a9be400f4889817200009ec345dc7e3a5d081121b1590, 0x3820400c9628e1020005960ea7b001771e0197638f61a330f506bec90890d8ac862f238c15a071af9ab562b35b57ae54f09229c17e13283e8cc002e8065c3e302fd720006164eeaf, 0x9819a62e1ad94d72ff1607612a3313e40001335badf2e97cc2625d5d08902e17156cbcb915b424a3d22b25020000cba5f30334c5f25dabd6ab0b9004a4ba01971ed023d88c307c04, 0x7cafdd62ccb5a57398b556f336b1c66ad939cddb7399d0992658123aa549e81000c4929b248000266b75bcbb2e97cc263339acde706e7c941ff3e29b8c6f399dcf5f200408065d2f, 0x588012e9640974032e1f29e122c4aeac8e6c4d802552b0a2540001335bade5d974be613199cd66f3840a2120505f8e0d939408000266b75bcbb2e97cc263339acde7164b2d9ad081, 0x1bcf9541d588010201335bade5d974be613199cd66f3837221209b5fac6721d1baa936004de492e01974be606698a21036eb7974dc6c3e8dc447552b8dc8c9040fcbc3d58b3a1033, 0x4993c92004da040266b75bcbb2e588f94f09228bb2d9dcc673339bcd2c40001335bade5d974be613199cd66f389ccea7881372fd62e171179c83b6317252225d075ff0028ac4006e, 0xb4ae7316aade66d79ab666edb9cceb389e756c04972007ba4c24ce002c5368100cba5f30334c6dd6fb2596cd682e8f94f0922e5ad2b9cc5aab799b5e6ad99bb6e733a4724cb02475, 0x58a040266b75bcbb2e97cc263339acde706e16345f31c3ab8dc8df2f229ba177c8006f3b9ecf8c44f80880cab08e001c2e22f2a1c02b7c800032e97cc0cd31b75bec965b35a0bb96, 0x3d8000266b75bc92233ba9d74222ecba5f3098cce6b379c4e4d915060f58a7b00004cd6eb7a0536b124be574a73b88809298e28cf64900174032e649c07b118601238004dae492bf, 0x335bade4911ae8452e97cc2625d37385c4882f2e456d06d8f502703f114252d3f000181362cb48c8100004cd6eb792446ba114ba5f30989b954773d8ddc2e244179720c15c81c013, 0x981b8cd6e98ccedf359bce092235d088f67e2ca6d2eaa1b9d54a3f04412164608362462b04002726c55000927b3f1640266b75bc46ba111765c6e5c8ae11201ea058a701c26c0001, 0x1e8d62ae481998000abf6128808975ff0b862ee1f105d0002b097e975ff0bad63924ba0055a846a490002a8141359c6854304000032e0458f1395d531d741b11afc02002e8065d2f, 0x68198003d22420dc86061ec00a161868ea00050054f2e4219aa353aa5558eab508f4886e0601208b2098b65a66000292c970781e0a140b3edbafe2a9b8000a53cb908490d08a04be, 0xa726c000c8aa18fc00056490a8c1b9ec000a389ac9a35619d4000a424b8cc23c864458d13a9ed861a2f9bf240c8aa18cc009738056445330cbe750002a5c845399b21913a8f4887b, 0x28028433502826b38d0a8745a39d5363d683548949ca1f8f0961683e3b2612198000a00998eae4389ae8141a150e8b4742329865f6a9ec18043f411a6375d93e9213a53f6982d, 0x268d4acbe2e800145d334b87ca76888c8b90c8974000a2e9ac103ea2a9da34722d26974d331e29c66000945d1b33000ba662e800cc6053b44369b5b8744a2e73198003114081ce9b, 0xf2ac6a3c65a787cb100154cee480950aa000565130960904d9d2c6f9a9baf62a294000a4da580e0f0b41536003304d360006012086600028bb7ec2510112ebfe170dadc3e218eab, 0x28eea72f15524f60ba600e1466b2c000a3fba8accb388f844a15d0f5740000cb5fcb98a2c85aba000280862482e4000a3ba9cba7f5281c1f050a858d4dd7b15506485e1454830, 0x52052d924281c1e4682cb42ccb00004145d3fa9c7c77508f4886e8a2c85b2d09a580e0f0b41574003ba9cba045c9b8dc00539dd365d72ac574b100004eea796b8174cb54b7464ba, 0x51dd4e5d3fd92cb66b3d46a43e37391562215c207aca3db2c192037000145d3fa9ec965b359ea3521f1dd742215c20dc3d6532e40cc062592f924281c1e3782b8c28162f374dc00, 0x65390f6cb00028e27753974feba4b32c0e0f1ac15c0165d00014013ba9cba964be4920780383d061c82c0428166eb80bc6f0fa919600009dd4e043304e5ae016ab16eb85d0d17400, 0x6fbf556d3278d200a92a1b8000a3f9a00f18488f8ca6461c2c000a389dd4e5d3fc5e143e079e522f924be400270faf9f200051dd4e5d3fa592f920383cdf050a05860dd56a907c5e, 0x76c9a50255c2dc3c29772c4000a4c258f228934a0167e00028ba7fb729ceeb1375bd744465830087e7cc2cdc00051dd4e5d3f9b8e2ba2232c18043304df207859e530918a848ca56, 0x1a9590ec522b447c4056c600a7e00028026e142dc4a7907974f492469544301811443aa4731945cd13f000156eb7dc4e373baddef07e588a16e25be3b24f7b06a5c1a0005006dd6f, 0x3c9f8fe05203442c2e8f014000a009b84a5d4d81e0b0a0a01172dd7da40aa1c81100000a3c864e28f1a9590ec522b447c4056c600a0500028dc5d0688ce27f141e56e0f129f8328f, 0x170b5fcdf2215106dd0c094010133882047e00028027a490843d012a80014013f1b8ba0d119fcf2b712814f49210c04cf020eb985c2d68cb4ca4482a0c2a0500028dc5d0688d6e25, 0x802d4381d49b2c04317ebec2e02000045afd1732c000a029b8ba0d11820e27f5c1e29c34a6529749d5a9147cd15a8028d485d00014012e9b81a2302954fe7e10ae04a1c7fb98ce20, 0x3708c10ba389fc50550289442b85ab44389a4fbfd0867203f94a05000b8632a68801a2a7170c654b50000600f60e2e05e3296094000a7ba4cfc177b0140001051b8ba0d11814aa25, 0xcd09400010524def0116cadea170ea4a046702800020a2e9b804e511814f2b712bdc5a95959e8640200004dc5d0139446055b87200f5170b65b2c6f9a8a8dd1280014012e809cb49, 0x72db9ec215c5c2e4d72a391c65e1280014e53fdbb2d017ba4c0a257b4acfc67092de05923edc32e83115c87ad788944caa402800020a49bddca7fcb05c647c5c33b3b97cc673339b, 0x968c56f65b865ecd72b4545b169a9daaa96babdb2b16dad13f5825000041425729fedd64cb0c97165b865ecd72b4546d353b5552d757b6562db5ad613dc8e3459782e74200001401, 0x3e3d0ac227240f27a91711d38470017c9ad53e00015962ed8abc71b0d7e5d60370028997041740001010144a1c803d45c2d96b7e5854353744a00050080ae53fdbac99612902586a, 0x16870b87e35800020acb176ab2c354b45cfa730923b492fd1da14526822a3549754cfc000080a562e16c91bf226e970b80005094dd962ee78052e0de7d7eebd00fb45a3d26974da8, 0x129bb2c5d2e1af287e813e83a5c0017c9ad03f000022d659f83a6b000280225239ad2c973c254385c169f88e00050044b962e91c1145a3d24d66ecf68745a3d26974fa8a5d37534e, 0x239df3ace099009edf20000154f38ae16e491a174000a3281d225c0053cba601f2fc8e000565804252e9b88e5c35cb836bf810f8f8250002b2c5d041e28b4ea3d26974d358001447, 0xa592e904a8705af720000154f12a9cee02cb11c7cbf2e2e5cb6eb228cbb98b85973372b366ad19bb4e72d56bb65b56040c91f4443494b25529e1e8f218e42c0f0000a016584aa7, 0x53c4a025fbac8a3c00028059612a9c8ee5a48f1759704094000aa7804059612a9c8e771f2fd723c2012839007a8845a1354b7ca83c0002802407bb3a5704190913cbd25128000a, 0x1611dbf3171979ba8d0b928000aa79c570b71a90494000510594410053c143ca954662403b91c94657f874c4ac200029e0aa954662478bab4c4207f928014f97cc08e005c9722e40, 0x9e4f90e000553c4a7116128803e1e160feff8008148516ea342f2d220610e5800074c4a35813c41013f801c8e36f979ba8d0b960014f200f878252e194e0ff80874c4a327b911c4a, 0x928816e1e1c6de4799cd66f382c24d308b3fa4200871095008744c864a800055b8e36f2011e67359bce04a2c250f0b0b9439fdc8e36f979ba8a0b96000ff8008148b028ce674e2, 0x53c143c2c2e4a931239283a7f582e1c855100d06a9137864e800a79526247251007c3c2c074c47f582e1c88e208d4b0000553e62471e3fe002033a90f251468651e831a960000a, 0x4f0ece800a79107ad02c000154f251007c3c12808a9312396172747fc004067522dcf27f7221c883d6815000016532580831b839990a168b84924438029e011ab24b45694428487f, 0x66968b0330028592221d800154f00808e25d248cc6a7f64a90ac27934a048330053c1471249dc4a027216194c93d9d0687943b8076331980005226e8a8769e1d80026168921c00a9, 0x14245840389106ad02c126331756881ff01309240001340195d0e3b0a455292480014913c8808000a7804156e1e09404401f128a8775c8cede3b220f61114112c85b2d09a582d05, 0x733e8481594414ac066a818014f050047825010cd4f09228b0e24024b2992275b8745cff80398ce246020e203f0733250372b3904e002015440310cb9cde2713800154f1e0cd4e25, 0xd9c41144010d4b0020053c14250109c781b04510c109229c4f8ca64a0c0c2018b9cd20e87319304220c68f409010029e0a0089c781b3882288603e20c4a028491592b73c8745c0e, 0x49401c595d8e0e0a107b1e4c0e00028049644d6cb65357941e00e00029115b04800053127018000aa789478270129cc184a25481151c361f10c7558d4ac4d5f008000aa789c7825, 0x109dc25b298e9782700008a0591c2ec4e00a78ec8a3e84894014f050088e06a8d4aa754aa982ad58ac824a00e84914e0a10d0ad68fa09838014f050088e06a8d4aa754aad5ab159, 0x2a9e022381aa352a9d501d64b7596df66b4096af69ac5aab56b04db0a16d070029e0a0103add6f2381aa3521289ce0a1650ac44be18941ff0033894000a70b89105e40b6c6200, 0x11542de70b7182ac1a8b561695909825f450030029e010500aa3525b1807c705cc51642d9684d20882809c014f010288e06a8d4aa7543755dcb6eac5c2b57404dd4a176485e6f425, 0x63ad8be3d81270383100028054fc78181d6fc55bb178ec6636a353aa55ab159049664c862da241e701f0e18a3d5109c014f5fbac8a0e0053c14022381aa352a9d501c3d129121027, 0x422d936bb198b438664b25c1e0782b10284c8fbed3c3b148cc01027919c7600362c808330000a9e06071644e57238f870bb18cce6b379c4e4663d510c400c54e0886600a78044e06, 0x23259bce39683c2c52738c40002a78280c3142038b2272b8f48908112d9372d1981d6404c91f476000100414844dcb4b22d7319838964bb081e071ba0a0a8b86850211f038001401, 0xa00002db968b43e00052f05622a831dd4920f990db050a050000a010181c272b8c5c2e22f161108450b28182b11206403b0000814060709cae5918a1076c350b285622903150237, 0x2f2f1ae5225c093cc1108ac006e7bb609e2700028054f03038297ec25ff0c57c3e2028000102a9e060709caf51a9d5062e171024b65e2c0ec8a3a5e145f61437aa03e184955ab358, 0xc91f45600a780814a103210299ecf95cdd96cbd92cb66b45a6d56bb65b6a353aa55eb15a04967282b71b59124f2403deec26211856000553c04010a65b2ea11ea9b3d9f2b818b639, 0x16b099c46360e400ca629186ed819800154f37546a754abd62b409844807aca629186ed818800054f050190814cf67cae6ecb65ea353aa55eb15a04965423d5b26c572d1981d6404, 0x1388870aaceb38244f458880002a7828299ecf95cdd96cbd46a754abd62b409b2596cd68b4daad76cb689cb206420ac4431ca0cc7b0c1c9849f1a71a2da9152f25dae1711000020a, 0x3754edd33aa5c26b57ba4deb1759c56aec09bc8e1559dbd3384e4f0922c0c00a78081414cf67f2d97cc667359bce11caf513754ec933aa5966b57b34deb1689c56ad209b55aed96d, 0x820e24ea21ae042d3f65044000553c0202388d8284e35afc382d2cb9828000553c0401388d9ca575f94200f5108b570140053c040a238182996cf65f319fcce6b379c112fc6d51, 0x49c046cbf8115cb26777c9d2410198029e0a01018e2363825920505f95c1e2b18800020a934a0480c3c0ac0001050b42478110029e02051c46c1411394aebf28241eace0a0001402, 0x2c17d0d0c628fc6ed405800054f050040c14388da0293110c4665029c01cc672c82df5292228506183d154543252418c60b0053c1402031c46ca13806032a03cc41b4180053c040a, 0x1502ce2363815cb22b7649c1e1c3cae04c330053c040a031c46c700413a88bf3a95cb25815a1986ca07b14be984b0de18036a0a8000aa78080c14388d8100b275117e7581308ae59, 0xa7828046741af80c711b3294270088658c983c9083cda598500002050069e06388d8280b150c466bf283fe002133ae0f42d733e848444186016000506032980c0029e02008280c14, 0x8014cce140c3ea5a130a000040aa7818e2365f938e0082265258e509d2612ba2e27548300c0029e02008280c711b2fc9c507fc00ce5305b2906c01bb3db8143d15442797e0542800, 0x2fc1da60304000114474bcc44172fa821e1700005d8ef0e050014f010280206388d8e00b0a15cb22b9383d3079132e0f4108eba4541c7602c000aa78081606388d8e0bf2714062ff, 0xa78081406388d810bf2702ce014662e407100a0001402a78041006388d8e02d09c902800a7828040105818e23638020ae2b07a612c790621a4e265c1e8201427510ea170e399e22d, 0x485e830ff8019c1670084a4ac11419103edb09860014f010280c711b0217e4eb7396e378b9ddeea180000a9e0a00818e236042fc9cff29c0120701087926b752050b86314c382e00, 0x388d810bf273fe00674802ce0b83d0613019418d4881f6d84c30000500a9e01032e0e236042fc9cff29a40e0180a091cc2d09c265b222e1a99a1800008154f031e970711b0217e4e, 0x8100c711b0217e4e059c1707a0e40526530a0402e2484c9c26d98f9aa40db2b050006232b482e00a78280406388d810bf2702ce0ff4814c2e187a84e125c0234808000102a9e06, 0xc14c2f090184db2030000a9e0a0082c0c711b1c0110909b3028bf2705930794880c3c2f883a0520300008020aa78100c711b0217e4e48c04421c492dc32343b2846a180053c1402, 0xa89b91152070b088382fc580e040002b2494481e0fa1a020000401a78280c711b02c10bf270100697c91e1181c1ac0526c941958ceef7704006000553c0404031c46c085f82ce014, 0x1808e236422fc0c5703000040328074e40800029200403810000a018089c1b3881c000201d3c1404388d908bf0315c0800050ac500f3c818000a01d3c04044064928900d1bcec35, 0x28054fc90101006238406d310982d1804001346a830980014020080e9e04046492e96a8a22a40b1f0e0d8850e0f596a24a840000a0100c08080325908bf07964472605800154f, 0x1d3c140404546a553aa0181d96cf5540b57cc67eb199ad668139b1393f388bce8480a000200c0406422fc460c930a01e5b3982c014f010d810080000806047c2117e280796ce608, 0x50080a0b040184790c8824b6e12c8e176090000c1402a7822a352058f80c0511dbf219104db8b6e370964704f434098a5f51014000a0180a9f51a954ea92658966ac09ac5641200, 0x14b1a1c19219bc10000200c4a2c038000a02018100cff28074c4a30300004030214c406552018000403814014f020280c08a8d4aa75402de8120ecf556f39fb75dae175ba0100003, 0x8014c40675ba905c637ab99f50e1211252c88820d8069088547e7a90c4c64010001808038481c3ab7040801000a780808030501402068481c3ab72aae06850519c46c9180986211a, 0x100414710080008010188c020002004045701000060102b941a0400008080302d3c0c0a00c240e711b10010ff]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 746529 243360 autsM_0 autsA_2 autsB_2 specs_2 [] 9 9 511 63 395 49 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 243360 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_2 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,3,5,4,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 243616) = true := by decide
private def ptags_3 : List Nat := [0x5a671000566710005e471000564710, 0x5e2810005a871000568710005e6710, 0x56681000526810005e481000564810, 0x5a881000568810005e6810005a6810, 0x5e491000564910005e2910005a2910, 0x5e6910005a69100056691000526910, 0x5a931000569310005a891000568910, 0x5e461800564618005e2618005a2618, 0x5e6618005a66180056661800526618, 0x5e2818005a2818005a861800568618, 0x56681800526818005e481800564818, 0x5a2918005a8818005e6818005a6818, 0x566918005e491800564918005e2918, 0x5a891800568918005e6918005a6918, 0x5e2520005a2520005a931800569318, 0x5a652000566520005e452000564520, 0x5a2720005a852000568520005e6520, 0x526720005e472000564720005e2720, 0x5a872000568720005e672000566720, 0x5e492000564920005e2920005a2920, 0x568920005e6920005a692000566920, 0x5e2628005a262800569320005a8920, 0x56662800526628005e462800564628, 0x5a862800568628005e6628005a6628, 0x5e482800564828005e2828005a2828, 0x5a8828005e6828005a682800566828, 0x5e2730005a2730005a932800569328, 0x56673000526730005e473000564730, 0x5a873000568730005e6730005a6730, 0x5a933800569338005a933000569330, 0x5a934800569348005a934000569340, 0xa9062010a1062010990620108906201, 0x9146201089462010b9062010b106201, 0xb9462010b1462010a14620109946201, 0xac462010a44620109c4620109446201, 0x9988201091882010bd862010b486201, 0xb9882010b1882010a9882010a188201, 0xbd482010b5482010bd082010b488201, 0xa44a20109c4a2010944a2010bd88201, 0xb54a2010bd0a2010b48a2010ac4a201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xbd0c2010b48c2010ac4c2010a44c201, 0xa4a220109ca22010bd4c2010b54c201, 0xbd083010b48830109c883010bdaa201, 0x99ca301091ca3010bd883010bd48301, 0xb48a3010b9ca3010b1ca3010a9ca301, 0x944e3010bd8a3010bd4a3010bd0a301, 0xbd0e3010b48e3010ac4e30109c4e301, 0xa4a230109ca23010bd8e3010bd4e301, 0xaa0c40109a0c4010920c4010bdaa301, 0xbd0c4010b48c4010ba0c4010b20c401, 0xb49040109c904010bd8c4010bd4c401, 0xbd904010bd504010b5504010bd10401, 0x9a4e5010924e50108a4e5010bdaa401, 0xba4e5010b24e5010aa4e5010a24e501, 0xbd8e5010bd4e5010bd0e50109c8e501, 0x9c925010ac525010a45250109c52501, 0xbd525010bd125010b4925010a492501, 0xbdaa5010a4a250109ca25010bd92501, 0xaa5060109a506010925060108a50601, 0xa45060109c506010ba506010b250601, 0xbd906010bd506010b55060109c90601, 0xac526010a45260109c5260109452601, 0xbd126010b4926010a49260109c92601, 0xa4a260109ca26010bd926010bd52601, 0x9a507010925070108a507010bdaa601, 0x9c507010ba507010b2507010aa50701, 0xbd107010b4907010a49070109c90701, 0xa49270109c927010bd907010bd50701, 0xbd927010bd527010bd127010b492701, 0x94528010bdaa7010a4a270109ca2701, 0xa49280109c928010ac5280109c52801, 0xbd928010bd528010bd128010b492801, 0x9ca29010bdaa8010a4a280109ca2801, 0xc000000040bdaa9010a4a2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xbc000000a40000009400000084, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1cc000001b4000001a40000019c, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x78400000774000005e4000005dc, 0x894000007bc000007ac00000794, 0x8b4000008ac000008a40000089c, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0x9a4000009940000092c0000091c, 0x9e4000009cc000009b4000009ac, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xaf400000aec00000adc00000acc, 0xb3400000b2c00000b1400000b04, 0xcd400000bcc00000bc400000bb4, 0xd0c00000cfc00000ce400000cdc, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xf0c00000efc00000ef400000e64, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f84]
private def c_3_0 : List Nat := [0x2829581cce2dc543144d28007d323913c9a2f17476cece000fb28042ac15078f80a56b733b610a9b31498f47915c8560c0269e236d225d28002e18a2a560004604100095d28fa7d, 0xa505156ac0706c38ef8401738b7ce98a4a644f0ed26712bc6d4c70a500156ac0e06d069d4d674b27053c6ce39d00299521d38b0b3a0019a2462288ee70007d044a09d4a073be111f, 0x2de0eee5597b39053b67636c2008754d9c001f60eab221ad4aa600b073af07e03c9d20591f04f21ce800fa7b1a4a4fc4e28b573a003e970dab56d46c44443f14ca2d5ce000fa08, 0x50520e0295d28007dce4724b26274acf4b79099c9a85590d65600ce0d8508ace000fb07772ad6e624da0e994da753f38905214ea151a9d52ac5ace910d6cece00236c2368760b9d, 0x59113400041a6e0eee6e2af3ec51a45c03a036a7524901fe7c005e114074000138d6439f001f639259319cf4854dc846a3c26acb3c00ce494ce2e42e7400621420f38000452830ab, 0x531c43ac2d08024b2633b610a2b601dcf11bcf80010ab05529b99dcf47cced842a6cc52615b00ee788de78007da537010ab05678c49b41d329b9f3f1074027909f06129cf000fac2, 0x1f6994d41c58ef0d00a74d2e24e68a304403a052e27233408c003e93460816101f44003d9f255a10067810ab05529b99dcf989366777c20bda109c5e0270cf8013a835b978b905, 0x3e821560aa53733b9ecfe862da292c98ce7a3ca15362b1e2c1a44c8c3086a4c00341a44b27c5da4003ed2b3fa1cf021560a6e674c49ba619e9a468dc5d8244098d13a7e208fdaba2, 0x42ac98020543e0f4a8bc961b9e13a0cc46173ba5d85f4545c00357788ce5008297cbe003eb156cbf1d8c9372a35135c59e001f4f526690b56c661da6e2e0042a28ce6613aeda400, 0x543e2f262fad9646122a0edb6c8b80010ab05130050f9317c4f9f2f8011483169864b9f00021564c0102a1f4a6de79148316c961a627639cbe5f0009c6193c96780125931ea4c00, 0xa545f444422e8daba586b49a0c9279ae54a4119d914fb1845c012616b49a4003ee8888788769126c9084985e2745e94007135a9348003e9108ab2d1802331a3c688007d042ac9802, 0x390e20a8b3a9c0441a5f24c8a5566330000855930040aa545f3ae7d343cbf265b0a0c2832f800fb9dd11108ad5d30ba1ba4671c8d8a4d3000fc851f9a9d9a6001f410ab051300507, 0x6c340ce4f953a070695cb38007da517f420855828980283e7599a222115aace171f90a8a1f8a1d12627b4198003ee888a4486bbf487267338007d87c98508a418b8c30d77b6d6c23, 0x41e7e2e62762e4d39d001f4e4854dc5cc4615db6f3c2345c1434701124d7c5522ac136001c8e98b1700499a4b63099936d2001f5994a2fe8410ab051300507d13388845d1b574ad2, 0x409d066230addb6ec02c23423573ad0d270001301d25a50221b0f02b7230c231679065f0052810ab0513005072fe8598ce87c99a50d779c9379d62afc65012e1c1b44c004984e8a, 0xda04764d4eb59c4454db30007d2f9301d25a5020e0c5612d80a0230c21594c4d684361ca6a75028d22a6dcee226ca868325a3b8805a2cb3d9a3d38000d2435a2c22e9b001301d4a, 0x23000faef8e989c34c4eb58b94e5353ea0cd0049611a11aad08ccd5606c8c002603a94080280a10acd08d436b466989ce69353b19c0041a74606971334007d612d80a02842b34217, 0x670c22cfb3a1c000d0954842c4f4ea012e340e2d13869380008c4c074969408029e1b9166018b423841bbc4e717897c004c0749694082f9c214cc673723662418c08c033bb362da1, 0x5a1a4be003e93c980e92820c4b75d80876ac40870be003e918980e92d28105f869c0c4b701339592a7486c38611da5d2b212793c007da51301d08d0c364a0841d304f4d22324d670, 0x56070360ea52050e3ba62693b4d322dc0a458426f42e727800fa4c0752811252313cbe050237102622220edb6c23000fa4f62918980ea50221b082fd329a444085c392a4e058689d, 0x742e8d4345a1c0004234ac1691738000c464c12790857c1a8d4c8c0f97c007da51301d08d093c1046052b0381ba62693b4d322ddce4534ad22e35583a486424b90c007d260208c0a, 0x21815b8644f268765f4990c007d279301046052b0381b0752a11a1219d0769e50191cee9348d56843001f4864c074201046052b0381ba525d26952fadce04523c64e800d0b9ce0ec, 0x1024a0101289d98e080028deb413b1b2005f0029d521f27800864ca5020142a562243828aee4d1b5cc90783a3081028004326038119c92828546442118007d265281046052b0361c, 0x23000fa0a960a25b84bdcba5f85bd4c6f133bb10c00ab5606c38ad07000113ca5e04506244028007d04528980e21919b805846841525868a0053d9f20d12ac9f86c39404613cbe1f, 0x3c000fa083a1392880001d1862a19881dc74001f45c0a0417c8a943a09206a4779b82cbf951102e813c0005c3677890e8003e914d8942f80188c31caf17c0127800fb4026000fb3f, 0x170e5e68c278908a9442000556a43800fa0a04220873d9f4fe800ea0d0a885f6e1d1284ea3d22922a19c7108003e82110430503988c31d0e5184f3c370e8801b2525050578ec88e0, 0x452d0365b4fa5c0103821d52a00a097d1a0004220f02a4210c14dc400ce5328959f02a3690a7cc2ec70288d2045a21c007d04220860a07212b8edafd86c765b35a2d2806e21d88c3, 0x302007226512d9680413000c06976200010054064e8003e820e8804a5188b41a1d148a000faf8db1a8c9dd920081a56087682a78007d22a6c0008441e040872182a069582090e4a6, 0x1560b0983c297c62dc13000fb4d1500010880510e7b3e23130f08746a5d289b4f3255426130010e0805220873d9f118988d4ba513684229e0540e82c04270700af8e8765206d3e8b, 0x35c14be00222023087001f49c4e00098100a075305445a7d42a278aa558c85f41e703c31932507cd0222023084001f49a80001f48844001f6a678001f69c450002810881320e9828, 0xb45a4c83eb54de71399d4ed2e275fa888897004d95ea2003421e444b800fb2d46800fb2c42000154c151169e83130201c5fa8544f154ab1910882270f98c5a43b424c2762abd841f, 0x520cbf5cae8a1054c152111b30994d26a26472887ceb7519c826963a74bc5b802a0e81a9510400080520cbf5cae8a1054c152111b30994d26b5e22d3c4c0eb154ac678b2556cf56, 0x2810832fd72ba284125c9c3e14000154c15021065fae57450824d8981c872089c612a1f191d6ea349a93ae6098f800080520cbf5cae8a1042607342423e09badd49d348f80008, 0x392905c00011b946280002278ca4103ad0203731186bc1d0917ea47991132d4068980141360280008050384c28310f128822c10eb8edafd86c765b35a040c317091e608001f4783c, 0x798b4f4c391344a923060a518430002194d42090c82009e10c488a6187040acb410c00a479834860040a4c8303798805ac320800467661c104041000ec88806d8f8007d1d8ec0005, 0x7804c86009e2ad58890da314c1f20800113c41c2d955cafd86c765b3098502e8c8f9aad420ac8865f311c2102d322284c003d035e8933b190005e2d374c400b428cbe000449a78a4, 0x9e32a16839ecf88c4c0535486a46a189ded83d19644d191950c40004351aacad09c02f22102045ec43100010ca85cf1073d9f118980a209b8e4433808186242180226d884170caa6, 0x9ecf88c4c0540d486e219696620410b9ba6291347425477c8c1a0c32a808600042c9a8d53d0bd8eb02b18800086a355950b9e20e7b3e2313014e97610d486202a641a177790c0008, 0x411c848bd13000113c41c2d94d56a184867232423432232ad0bcec739a486000435278ca122ca2e2345a4c20650002216ca391ea44d1d0951b1232f195d86400021a8d56542e7883, 0x360b4000842236168095490c94ba60a8d844ae5744e6751c0d2b04531d826ff32000dd155f8c840c5338025c3b2c3a4c8000442d953c9ecf90646260284c431da007cdbd11b85103, 0x6a3565467351e98eef2899c000891344a86a0002254ca13191a90b390b5685e7499cce000442d947233ad1b0241a2c4e067001a8cce784684ce0004328e4d4122c84e2dc0e0a1983, 0x3b60c6c0b800110b65099088d32354ce30592043c119705e44d13506a469c561093ada04804970e08800108446cb9a8ca3d04138a50b9c85a5b5a05c00a47785c2e00043284c64, 0x221617c4e29098b469b3195c9706abd4cc75888a26b1d3f2164a959cf05faa8b4b4672cbf14c6455ab03667003a13a6455ab036670064426640026aac2d001f71e26001f71a1a, 0x91bf0f2757d31ca40b000e0268c530c84ac41900146411c00010ca858442e4335625063ba34f67c46261c088b605684aa387d22d607212421140b058028343a29c0000891344aa6a, 0x2080011891c02d94110a0c826827dc1118201bb10640094ca0f61100021950b08e242f4633cf67c832182c8c3b2636ce0440580010ca858442f899ecf9064323130146a05ca5f632, 0x4a90ca459209b4aa200fb0464006230d703a2a80010ca6d3b0da5a2094800081d985a84300023133d9f11898ca0b82870327e254dc412d165d83b30b502e000402d94b36b8802882, 0xb800118905b282e32072ad12380c16250b71985c00080be267b3e23133240b650c8b141a12de8946a3e529041a4e586797cd94b359919000fb9829000fb95208001017653b464fc, 0x2f8c81c5c2cb8d3a640b80312fc53190b800c4e4907936b62b181ac709b2032c88506400c4d31ac45a7d4156ac0c06df4e153274b832000231392c532ac017c5e4ebd5c361603cb7, 0x7e891140d841c807111d0001017058c67883653118636120e872ef460ac9ed11f355a8812b035202b0002f138ac905d074c6b64f18450d53f1d50a909ab878c857aab6216d8ec967, 0x65081dc1718cf1073d9f118980933d060624452f4e4038899c000805a08563365081dc090b8c678831f264743645059e1090093cce004a93cf8fe8a1cc9e007fc54d64f000224f3c, 0xa5a0e981da69b0d6c238000b01ea5a0cda000405c16ca410c6793d9f20c8c4c1588066ee33a315a9814c9cd45805286226d08346204b338012c9f211b40095531a8000805a085633, 0x1592d182088bb852750001405133a800fc90122e62e74000202ed569a49003b733b0c6597718c00080599c281709329074c188a88a6ca7adf4151380c0f0ffaa1685a73001f4b06d, 0x1f36e83a2260088cb718cf67c810002194580585cce123a909d83b21b52f6683ca04146c265d88d789ecf8ea000437e204b40800fb7a3c80010560599c281709328e8183aaddbc31, 0x1d90da926341e82086488bd643115a3040291c89514f00c0ddfb086c9bc08000402cce1465160c6756885c24816a1e8207f17ac96c31460e5141802420080004328b00b0b99c2480, 0x618ae2e250002016670a05c24ca3996008633ab4420319ecf88c4c055047c932b9adc0040002194732c02cce140badcd802d14662a724018820000402cce140b8499458319d5a204, 0xa60aab95d020519428838264e275968d0115128001067651cc205868adcd8028d46490053924020000585cce1202298d425422365c9d2cbadd46902000161733848086a532303ec4, 0x2f00cee856045c52007702403138c93d90f0289ec2cfe8a240fc0625884fe0600020080b338502e12420c51a10ae4babb4c15097403013c9e420912800100b0b99c2484468c4212e, 0x3968e914211ed74f01101c00080202cce14650a6220907860191f0600010b76502cce14020a622097716982170909506a44517a2e2c7222e4a0f21c81cc7c078016e016b96a0606, 0x180010250202cce140b849940715881dd034ac101224781d914167f8e9009303800100b0b99c24254181028ca060a05cd783c4e32090c0f9a6a4452c8cb17118d5a28b49bfe2a56, 0x232dc980a0300010030b82d94319e4f506891c2ad593e10160384653930ae0aa0b80d604000202e0b6519c2414020967a839f11898070802a822b1f081aaee04c440c0324a411424, 0x1f6b20700020060b0b811041255ab0361c650196e583827534a7549640c0004018060b0b811041255ab038ca360145519a61b8b0a70e95d76060002016170220824ca9ea0e7c58, 0x400eaf5c85adc9c3c76a0e98d6af116c54fb1d4ac878b3d54be2d2d0180003a5daf123c4d939b8040002c2e030220824ab5606c0d58ae0e14c6a03d74195b4ea68b203001f6b40c, 0x58001003ab819e49e27629da074dadc7883a60cb18450706a9f8ea9098f190aa9705a5971a74c8060055ddb80c55d9ad8bbfde6fc79be01c0003ab819362aa60f11028174640c00, 0xa0d30983cc4119100c07ddf0d6e2761020f2b85c6e573090508e023723c0c0001a6e337502aac28003edd024003edbc20009ecf81e003ee1c18000400c0d0b5b9387950a635a9e45, 0x28bf9207e3b0d1ff051a8918a0500020070b4dbc80b1923808dc8f0100010037942c0a4a392400a000400c0c0485a6c554c79078140f261181400020180c000400c0c0b4d8aad976, 0x50081cf28591cdcc63540d2a01049c9e00509808007d84b200b287eb62100b0c951227f3b0846ef67fad49a3f499f81a05001f590fe3b16decff82b94cc4d2f32dd83d05800f616, 0x4491a924ca15128d48a3830000701a6c1600020280b7603b5a0d8bbcdf4f37c038000a04c50280002019380a000400c080685bc9362aa602a5c028c9ca06205e2111a02000200604, 0x5018400cae3b41a2461e32bc1ab063a9832131141d90a7972a478aa8b4b2e34e99020000300c040a020140eed7d2906c530c2b9860e28633221ac86384c0d00018080702879060f, 0x181c040c0227a53283e0d8a6ff3f1ac30156daa0ae604e0480005026482000020080c050382c20120f1b4188319ca6507c7f95cd6e0060000a0451be4d49509bf02400020140e02, 0x581466c3c99415c178909d5eb6200edc217000180403199406c535705c000b040300a104f54028158964c4eb630858000c0100c0e1228278886b65854000403d329e450a0000a06, 0x4bde22010cca09e01000201603010180a07888064e501984e3d46a25081e2757afc881900011060f261181e000100ddcc62805c00060101024150b8cd888c1c8540003030082008, 0x12e0672994398f81300004180702048b305099ad4c12000300f05099ac26000201470fc0884c260002818045519ca650e63e048000301048a0164785402010003016080281c2e9e, 0xa8ce519b072ac300f0001292890a8000f42a204c00050801018080581c0760c9d78c35c7c448d6120000c0a0b080100e0806006c03c763802593af570d7057c1644e13018000a06, 0x402c0c02018481eed30be2240906b0cba711b3600600040080c0500810060f769864e121c0ce5328089f1f9210f8251809000400e060281004120784e8d47ca5208396cb94b339a, 0x2970140004016a0090000c280800008080e010000605010c80400030140990030000c081301800090301f1c0600020121a048000c0a03e3012000304326080000c0883030000a0c, 0x14020203190020000810069d00800020501b8c0a000501c0259008000e03020b40e000381413550380010073c01c000802826a408000180409]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 746529 243616 autsM_0 autsA_2 autsB_3 specs_3 [] 9 9 511 63 333 44 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 243616 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_2 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,5,6],[3,4,6,0,1,5,2],[4,3,6,1,0,5,2]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 257392) = true := by decide
private def ptags_4 : List Nat := [0x526710005e4710005a471000524710, 0x5aa710005a8710005e671000566710, 0x5e4810005a481000524810005e2810, 0x5a8810005e68100056681000526810, 0x5a491000524910005e2910005aa810, 0x5e69100056691000526910005e4910, 0x5a261800562618005a9210005a8910, 0x5e4618005a461800524618005e2618, 0x5a8618005e66180056661800526618, 0x5e2818005a281800562818005aa618, 0x526818005e4818005a481800524818, 0x5aa818005a8818005e681800566818, 0x5a4918005e2918005a291800562918, 0x5e69180056691800526918005e4918, 0x5a9218005ab118005aa918005a8918, 0x524520005e2520005a252000562520, 0x5e652000526520005e4520005a4520, 0x524720005e2720005a272000562720, 0x5e67200056672000526720005e4720, 0x5e2920005a292000562920005a8720, 0x5ab120005a8920005e692000526920, 0x5e2628005a262800562628005a9220, 0x526628005e4628005a462800524628, 0x562828005a8628005e662800566628, 0x5a482800524828005e2828005a2828, 0x5e68280056682800526828005e4828, 0x5a9228005ab128005aa828005a8828, 0x524730005e2730005a273000562730, 0x56673000526730005e4730005a4730, 0x5ab130005aa730005a8730005e6730, 0x5ab140005a9238005ab138005a9230, 0x8906201005a9248005ab148005a9240, 0xa9062010a1062010990620109106201, 0x9946201089462010b9062010b106201, 0xb9462010b1462010a9462010a146201, 0xac862010a44620109c4620109446201, 0xa18820109988201091882010bd46201, 0xac882010b9882010b1882010a988201, 0xbd882010bd482010bd082010b4c8201, 0xb4ca2010ac8a2010a44a2010944a201, 0xbd8a2010bd4a2010bd0a2010ad0a201, 0xbd8c2010a44c20109c4c2010944c201, 0xb4c83010ac883010bd6820109ca2201, 0x91ca3010bd883010bd483010bd08301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd4a3010bd0a3010ac8a3010b9ca301, 0xa44e30109c4e3010944e3010bd8a301, 0xbd0e3010b4ce3010ac8e30109c8e301, 0xbd6830109ca23010bd8e3010bd4e301, 0xba0c4010b20c4010aa0c40109a0c401, 0xbd104010ac904010bd8c4010bd4c401, 0x924e5010bd684010bd904010bd50401, 0xba4e5010b24e5010aa4e50109a4e501, 0xbd4e5010bd0e5010ac8e50109c8e501, 0xbd125010ac9250109c925010bd8e501, 0xbd6850109ca25010bd925010bd52501, 0xa25060109a506010925060108a50601, 0x9c50601094506010ba506010b250601, 0x9c52601094526010bd106010a450601, 0xb4d26010ac9260109c926010a452601, 0xbd926010bd526010bd126010ad12601, 0x925070108a507010bd6860109ca2601, 0xb2507010aa507010a25070109a50701, 0xa45070109c50701094507010ba50701, 0xbd107010b4d07010ac9070109c90701, 0x9c92701094527010bd907010bd50701, 0x9ca27010bd927010bd527010bd12701, 0x9c9280109c52801094528010bd68701, 0xbd928010bd128010b4d28010ac92801, 0xbd6890109ca29010bd6880109ca2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1b4000001a40000019c00000194, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5dc000005bc000005ac0000059c, 0x774000005fc000005ec000005e4, 0x8bc000008ac0000089c00000894, 0x91400000904000008f4000008dc, 0x9a4000009940000092c0000091c, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xde400000dd400000cdc00000cd4, 0xefc00000ef400000dec]
private def c_4_0 : List Nat := [0x1db117c3cb300101390d9509cca799e2ca0057324361b0020266479a21c0c864b9d43b417ad08e420144d936cd028997d6400200a845671f205163ecd80136a5cd666008cccd0080, 0xb29be83421333418cbb2801013323a1806cf9a21d5c3b579548cc8b28317f01658b6ca00404cc8ec8434d26b379c21ec8a901831f015b2d054d42b32b992263a40aca00401508aaf, 0x1e242446f392964000643281e1c123e54e160b86231220020266479a21d9eae1dabcab6540c923c6f0dc8000809a21e351b99d063d20a148a471e00202664767cd10eae1dabcaa86, 0x43876831ea10a244cf66898f8ce2aaae491e0020268879007683421448a66472a4d99c7213a95ea850108d7f220059268873a8754d220020266479a21d0d202a5995e031daa58806, 0x8e070aeb90e00100e6641408f5fab5563e004046a371c8ec7eb563acc86c558aad5e3a00404d10f3323c823cc81456ec75cb10ce447864bcc9d1e0020194f427c880080904cc8f34, 0x2b11cdec973001011e04c964d27944a5ccc823942541b7bcbc3800964b836004047a351b8e4763e6214230121c0d91eab569014012007a1f9baf32b48000800db28a81b00202351b, 0x70490008046486464e1eb7570257b1e54aef0abbc00ae648964600402bd723e90801011e04c964d27944a5cd2a5c11e572d97c7d5eca12b248a4e6948000801f1189ed38f8007b2a, 0x9786c8f21919147ab3693804a3a7b1e4bea575b782aef00202408c04c963cef28492587e6ec60d6b9128e588ef00479bc6135bf1c07736358067152cb000807b3cc9c7e63378c05f, 0x92c9a4f2894989192077cb9e9422386e5e4f3f2598f180c9851eb91cbbc00807a485945467ab874538c508012e548181e187ccb8000306055f12e00202408c8f0264b2693ca252ef, 0x1f1adc0b82f9b1eca774894d2857e068eea56b1c5720040478fce17315d70b91d2e400808f02640f4a11f88ef7a1001012579b76305635b8572de278e5888f128652d20002023c09, 0x5a11474b311001011e5c8fdde2257c8c9ce17b95cdcd311001011e5c8fd2eef04c947c5469b255c463c4814c8e11088000607bfe4000403be3c0992c9a4f2894a325d20a12e5bc57, 0x57b495cc912b240080229387ad26900100f465150a6cf29801000992c79723f4bcb9de227a48994f71f1508cae5a0e8440040479723f778264b2693ca252223f385eee63c15cdcc9, 0x238264b2693ca2532a0d94c7e509207044dd8c0f4c06b7db78ee7f5a4444a2b3c1e000ab5d124f0007bcbca600400264b1e77ae47e9797089e718299e1c2c9902a4060c7f088011f, 0x93ca2532a0d94ca03f0e088f0f43f13dbb184b31cc07f888ac168d3c00100478f0264b2693ca2532a0d94ca03f921e0fcde308f8d6fc701dcbe6c59a9dac2538a154a1a3c001011e, 0x6ec60d6c954ace401952064007fa41e54ee90c82948f801b24008092c9a4f2894ca836537a1f89edd8c2598e6b0ca3c72b45980816fe5c8024a8f53a951a1e5980100478f0264b26, 0x2023c0992c9a4f28948fc8f2a0dd04a6503c50e8945a351d72196f1adc05f363d9d2697e1ddac7152d20320040478123f23c964d27944a6541b29940f0b9a0d0e8945a351c387e, 0x4b9dcf1155cc78c5259749a4f2894b9a552b6ecb4fd2f6480013250e0652f2e7a478c4b96f15d720004c9438194bcb9e91e314b1bcf63597dc0b900494560c469e00125078b91c77, 0x971dcf115312e592d601be202143f819b8f25317140611f17d8e0900201931e0e02444194b9dcf115314965ca9033e54ab30b461b8f20b964f29f650f59e982ab580080048704419, 0x23842b74797034d5501b172003aa9a546f31801000303405f30c060711e221b2f4523c662fca2465608801136e18c52b0110002c0a8987000808d46c32004047813250e0883297, 0x11002800954a940c72862f4014004c7844a946a956606101ca02f990858781f1546188e51d08800808f5024d27944a4120311298c68e80be4460c5ca9c14e48b3a46c60623746e22, 0xa0025921a53a6954a221b14465c5890c01402890e30b10b88d4c430023280098f1d5eac5101c898b0648694ea22c93000804e2907cc90020280098f49a4f28948888ebd01c300c63, 0x200131e8e0651843a0080e4b05d11d921a53a88b24c005011aa51010c011e8e066800911230868d5288044004047a381911230124c2191e18bb3908dea430047a381911131f28c, 0x26088ee03a0024ea23862c51c4731b80cc5c89a9c26168428800801e99d9a63002023d408e0664d27944a412063194400808f470334004a30864c7a9d446b15d91d921a53a88b84c, 0x510022ce916cd95cd6005014e8f1e09186211644c6c397828800802600c451e8e06680093ba894cf50308186b05da9d1e59163822c3d070b508590003626130b42176004047a3819, 0x69c88f138b4842c3c8431068308a08800802c93006228f47033408611e42a20603df0a6472e54e138c371c8661634588372c8021940512ed4c8e5cb58142c7c2dd881333461a237, 0x1bd50c5e11ac4c60040478443f8e066800954a9566722dc31aa5e2cbe5d016314da30cd0b9813e60002007e680698e2c9f0716400808f47033400488898512caa51aa559af4860f, 0x31adc7e1c5da883800079a10cb11728800223018e3d1c0c826021c32989aae82f07000f9a040438a747a89ea5e10ac43800a029d1ea27a97842b15b800b61e5828800808f0fc1272, 0x3a945ea863916c40b01100100098f0887e1c3a945ea863916c40b00e001011e110fe3819a0024c0635b86838a62f355405b1f2899c613239c380031195cea200200131e8e0644460, 0x3918d4a2200200451e1f8723819a002618b73016d4af551068bcb16888d0c150c3e1d6a03247d9c6000200131e8e06444b71f87280d06aac0bc355321830157c964c000404787e09, 0x7c42030a64708d72a705459ace93e33a06463a801002226144c10c23d00392e8f470320952bd42af8843ac30d28fa399ace119f0fab97498c002226500127201a94c000a00244460, 0xa8546a5532c075190caa0195206002023c1c049be55299452e4d271100100098f47280190e088992e289821847319d5528d5990c31217cc20681f1e035cac48b0c03800404328015, 0xe00006580ead412009349c0c008f024386f2c0883a8c031c8069224c8476ae2600c01198d46e975599d587b1cabae2b0581fd6590622600100090e1be97551155a3d1da65369d4f, 0x59ca2521b2992486b52d931fa1868be4b24900202660f313fc98004000e66496a3f4380f7f92400800c141f2c807924008001cceab2a94ca00d1dab02438b56a0cc4400400fcc4c8, 0x43c54c463000a23b154e994c60001aa5a2f9079450e608b4101c673da28762d5f944000d33278c000402a47ec82c4714a192daccb2510000cf47b86930008001aa666228e2943206, 0x288001c6716a28ce00549bccd160719c608a378001a664499800a91e0bd1b161d838ce8a378000649262a4a2187ec2cc6c20b4602e3a6224078510005872c4478ec2c005483cc678, 0x8f9a800035499e2d04071ec09065a1a9429f3619c008054834cc4c9988a38b30c99c00034041968694f184d71d702cc7e586419800035492498516a061a2f907c18debf33c585866, 0xd00a933b8cd46f3d9321b3311014e91c52a5432712a2cd2cc70819c0003402a60c663e810211586a14f8742a318de0001b8e2d043d810e7066129d28ea3e088941d11c3d5887, 0x478101b040680006801d89ec71db14cca033573048a720000d006a833f4de2a3ea35022738c3ca0710000d9904241c401158809d0e8d308d1a66f00200f64c9988a381946af0786a, 0x1a01528d1e23c090d5e014e8454a9c4000340034ceb55483cf64c604ccc5158ec011a291480006a90798da81833a34f0358819c002819c3cce000194552fd0c19cd506389c91a3c, 0x680006a90683ca24862b8c30d48598cea160212a30830b8e878900b000070b849d4ea0001b0980393a80006a90683ca2711d9d5029002c3408732425090001d8f1882815c54ea00, 0x4b90cb03a0000d68d4148e8d687140cec7621480006a36c01474005f8b870f91480006809988a38190310e5097948fc36d4299402e0001a016a86610fc99330b000060d338a42cc2, 0xae9050e3a358f946e042844d3160b000675e208000680832d0f8618b4153a7d3311420cb4290420000185d52291d0a0915baec2eb95e3f07614f336944002819d8ec448002010e3f, 0xb8000617288a0916385d8864170000d001743a34742b6a3646a3e7107c40c74b984a10e2880006807ec18e487468e86a2a6cb88c22087320a0170000d000d0b05c98b428c19fa10, 0x590c17438ed883c1f91d56425b37cba5e7b090b8a84f068a2004011c8e002291d824700202663f002007e170000d6a16000342c6a0b83400800185d6a861fa1d3a3b21311023c, 0x27c6138390d23cea004013c9e0001b50e400330a0915d3557864320000e166a00170c0723300007063000006fd2e0002c860b8fd0e3b48b108e3c55909be4428b152668071822c51, 0x98012e1735a31463e7bb84aea863914da116324000802291400036c23000801f0f800036ca2400802820c0081618ac403571204002e1c08dc681001446487391a82e624b961c27e, 0x404a1220040150a80009980a2320d2a91e1117c592000301702e83449ac7c6151b81c2692bc592c113a800a232439d502970ba0d126b1f380d89030b1cae5f53bd9da1312bad6c1f, 0x6488cc4e84f800b8901c20c58c87188d280001c112000288c90e13301d5209c2a0f99ad33e13d28130004ca232439d5900648a4deee12c4ad932d0d4c11f311e4c92800404a52600, 0x16338a84f573962437128906cf103001780c4f98a011516284000c0b1c8ee151c4413e000ba0ce45100034a2133d808983f1147032065e24478936186ca6944f85d0672098005c97, 0x438945e368b1f0a6160b961902500170710f7194446c8298005f163e3a1d2211b000b80d47805201b3e8e220250000d801b0021c0c914984c1a7b26089781b1e14d865150a41282f, 0x438582e3d3e458a6cd179151ebc008f400038294c00870b05d9058a0b0dc343a25168d47a416c7a2d8b334fa4e888f400802713800160bab96c361e801003d1b000260d2e0540c60, 0x4806d642034b21121707000260d2e0540c6043b0c4a3d1c45ca2c8119ec608a55a119e11071552ca62b961120e000d9a48a110394c8a004599a7d27444f60061894260d2e0540c60, 0xd0511ee2178e5c8fa380940017358f86e1535050fe968c15cfce11b801c50e1e96db4db270dd5c3700328b5236d9387a000b224ee618a89400064384c1a5c300541c3c1523dc401, 0x26070641607000260d438181c0c12890ef15311c93e15474403006003f018870b18a2a0f342386ea00d0511f0e160e49ee4638904800098341c0c0321c4a628a83cee68470dda6a0, 0x13800070a1280006c2098010137070001a13030ec1c3f260c8cc1662090183c22ab956842137d6c44343162a252f1740af6410840c0001c0d84271280006c1120000c198ec704409, 0x458f87a00030347e879a9301c135a4e04e2817980f91634a7872010080006d71c800505c300ccf9399d458a62c3e91678cd65cf4842f00202762c0056ebb5c20d783a6a3f3cc4a6d, 0x14800070d018000206068f404b41f1ac881a7e31c285770a9cfc792fb6dc4e03293c0001030663b1c1113026b414184c04c000040c0d5a1ac7c61429818e1a3115d4ee02f9100085, 0x368a4007530225926b51b8022698b13c000d030047a02149801644260691e1764161c2a773880e0c34a1300001030347a025a0f8881a2613c17153b8b9548e5fab052050b80d344a, 0x6454d00f440dd40060000818f80a850d40200170c01505be0040006818023d010a42601000040c0d1e809686b22068525c3002c98e04613cd26c0ac5920db71438224e382554e22, 0x328a9a0fc1a00800025484c2c1743004b86033320308d2c0f054a55986cde5b02165aa060004c2c174300404062e180ccc80a961a0f82d8a8faeb5d459a4305700800130b05d0c62, 0x468f11e074b07cdca506801522224c700819598d000160ba18040d5780c367a1e0891b1c0c8a400a92a0199e492695406980283400802301800160ba180213012a40c6207c762a8d, 0xd020a8a74a878e8f501000523c579509acf148011ead0d0109a4a4c8a4000d010582e8600818f4af120ec526206456040f16a381e006714c6029000082c17430355e291a1e8483b, 0x88a38195d430a83e67ad09a5501af010954c1d034f55387810000202920040018856fe078003897643f8180c000e8c6436403400010b05c040d0788a191c0cae852030d8f07aaf, 0x2e0086a2075d223ed2a3b399a053e028011c0cd068746a25140a0001004450c8e065740d06081ea234703cb8357c0111e3c04014080047a9c3cf5109cd1cac0181496744a814003d, 0x3900832488e320120500010331d8e07012040000808580e25d90773c4540800010041a04313840b47a4524142ba501000b0619945d1505000040d02005900a5830cb6237a81000c8, 0x54a3430358b834000202810e481110063ed26733d9a0c06aa51a18100d61092773408071118e5584a07800e415683e016644b224dc0d002713611060000297641e0cef80a8280004, 0x80a0439029020106338860d1a85574c34e13cf4231c068280353bc0ec0a00341f00b321f52c898b240f87674834000f010140872408899c0d279e918531b0301800111c8020d, 0x1b290348f55034dc5663b18220d003b14e2106800d66c7002800357c45c56521c2b05460639b83eeb04002c2ba838d40a00008100a0a2a0f818cf44ae8104d1e2f008001f019120c, 0x22b2c08000b0090e7220d7466481f8040c7a29898f8be670200800008080817289cac00506021600a449e81abe8e9204c53010000817390040451b0014180846b0c71170a9e9186b, 0x50280004010fe6a0e9c21c642f140401400020090e3f0084c76c41e2c00b662381400ae559080a00010fe6a0e9c21c02163912066419cceaba2c9e010648930040f93d9f14cc93f, 0x3282d3a0100020043f028190e7a120ed5e83188941400010fc0a7a43822b75dae106bc1d37095e87e04000043f029e80c87008a0b85319898f8be6702010000121c7e05050140027, 0x18141203000066805000068004000080601020080080020100012280cd0c04000064a0300006be0200004043f43cd41d38020140c7a01820483b4281c15629cd8d4e263b14e04c7, 0x1004e4010000c02050e0040001ad0040004]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 666115 257392 autsM_0 autsA_0 autsB_4 specs_4 [] 9 9 511 63 335 37 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 257392 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_0 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1281952) = true := by decide
private def ptags_5 : List Nat := [0x5e4710005a471000564710005e2710, 0x5ec710005e67100056671000526710, 0x5e4810005a481000564810005e2810, 0x568810005e68100056681000526810, 0x5e491000564910005e2910005ec810, 0x568910005e69100056691000526910, 0x5a261800569310005ed210005ec910, 0x5e4618005a461800564618005e2618, 0x5a2818005e66180056661800526618, 0x5e4818005a481800564818005e2818, 0x5ec818005e68180056681800526818, 0x5a491800564918005e2918005a2918, 0x5e69180056691800526918005e4918, 0x5ed218005ed118005ec91800568918, 0x564520005e2520005a252000569318, 0x5e652000566520005e4520005a4520, 0x564720005e2720005a272000568520, 0x568720005e67200056672000526720, 0x5e492000564920005e2920005a2920, 0x568920005e69200056692000526920, 0x5e2628005a262800569320005ed120, 0x526628005e4628005a462800564628, 0x5a2828005ec628005e662800566628, 0x5e4828005a482800564828005e2828, 0x568828005e68280056682800526828, 0x569328005ed228005ed128005ec828, 0x5a473000564730005e2730005a2730, 0x568730005e673000566730005e4730, 0x5ed13800569330005ed230005ed130, 0x5ed240005ed14000569338005ed238, 0x569348005ed248005ed14800569340, 0xa906201099062010910620108906201, 0xb146201089462010b9062010b106201, 0xa44620109c46201094462010b946201, 0xbd062010b5062010b4c62010ac46201, 0x9188201089882010bd462010b546201, 0xb9882010b1882010a98820109988201, 0x944a2010bd482010bd082010b4c8201, 0x9c8a2010ac4a2010a44a20109c4a201, 0xb54a2010bd0a2010b50a2010b4ca201, 0xa44c20109c4c2010944c2010bd4a201, 0xb54c2010bd0c2010b4cc2010ac4c201, 0x9c883010a4a220109ca22010bd4c201, 0xbd483010b5483010bd083010b4c8301, 0xb1ca3010a9ca301099ca301091ca301, 0xbd4a3010bd0a3010b4ca3010b9ca301, 0x9c8e3010ac4e30109c4e3010944e301, 0x9ca23010bd4e3010bd0e3010b4ce301, 0xb20c40109a0c4010920c4010a4a2301, 0xb54c4010bd0c4010b4cc4010ba0c401, 0xb4d04010a49040109c904010bd4c401, 0x924e5010bd504010b5504010bd10401, 0xba4e5010b24e5010aa4e50109a4e501, 0x94525010bd4e5010b54e5010b4ce501, 0xb4d250109c925010ac5250109c52501, 0x9ca25010bd525010b5525010bd12501, 0x9a506010925060108a506010a4a2501, 0x94506010ba506010b2506010aa50601, 0xb4d060109c906010ac5060109c50601, 0xa45260109c52601094526010bd10601, 0xbd126010b4d260109c926010ac52601, 0xa4a260109ca26010bd526010b552601, 0xaa5070109a507010925070108a50701, 0x9c9070109c507010ba507010b250701, 0xb5507010b5107010b4d07010a490701, 0xbd527010bd1270109c927010bd50701, 0x9c52801094528010a4a270109ca2701, 0xb5528010bd128010b4d280109c92801, 0x9ca29010a4a280109ca28010bd52801, 0x240000000c000000040a4a2901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xc4000000bc000000a400000094, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x78400000774000005fc000005ec, 0x894000007bc000007ac00000794, 0x8bc000008ac000008a40000089c, 0x8f4000008ec000008dc000008c4, 0x91c000009140000090c00000904, 0xac400000ab4000009940000092c, 0xcd400000bb400000aec00000adc, 0xcfc00000cf400000cec00000cdc, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xefc]
private def c_5_0 : List Nat := [0x775e6f4006e344f46f7f5e4001a0ba76f00011ad98038bb801a8fe2edd80174379d4e909ba80168d3ba3dcde5a6add0006d2bac5a030ba00286a2b95cc0143432a9561b44a943d72, 0x8180c1432c4726d44dd8043482b901d7b005e8af43a223e8f46a28eccc5abaddeec824e5d4009c6e36cf69c005e02e9c4e002874447d1e8d452e8ecccf75116aeb76bba082978, 0x44a2755603045355005ecf063895f4007808c493a0fbd80188e624de801435154ea600a1a3c7666a3d10bb46a2de8e457baa8ef682be3fae807369d213750050d461777bccf57c, 0x4e002868f7154ce57a2bdf6fcaa4e16af97f4e00286e97ba8c1efeba01cda7484dfc009c7f5d0ea073a4253800a1a3dc57aa9d22921aaa21126496990aaa2760305623944aec057e, 0x50d1f481da718a942eb8a934ba653aa151a9ba50caa5586d12a50f270015406555d200a1a3c7666a45d5c549a5d329d50a8d4cae9c4108180c1432c4463936ba54689158081d05, 0x600adfe4a1a4521c7b7f800a2ccbb5d48eb9811d5fe004e50d1f4871526974ca7542a353b9552aae93c031288525146ead47f8a056c07100198ff23bfc003b21b52ea0073b1494e9, 0x73ba696c060a18683977c51122109bb54ef1080a5f8fb3704000511c0c69714568d29600289ddfe281c53056ada5ddaea475d3fc00516652eec4781400eb4c001289e318a52c0077, 0x44ae1f0132abda5c00b9850094384c2972073b21d46bb110bdec2f00205083a96002868f73b15d32f76ad4872c973b4014347d2d80861a05228ed0050e888fa3b8a8d454e2510aff, 0x58811a8141a43420009750caac91e328a43f6388546ec7215af0167b08400f77c0865c0059809f41409b7d6600b98316a047d0505e747e8c182b19701c1f0217802e74343a8c7221, 0x3d0840010395cd39434786a58931d085a86d58b4060d33a42614bb3b0840014be34046045a884009ca1d1d1f447151a8b2693ca25210769dee61a064b05e387fb01822b1ca256621, 0x138e8b8e8499c84200a1a1d8173082710a207bbe05e735286d3e58bbac8b86f6a0c5dce36d9e814168815801437bbe0e6a5743a8142f000413839971c842851008d626d6a0d1def3, 0xb278009c6050d1f730d4b070b54381d747459040e4564986c74a44f34cb06818126f8b86fc546adb0050d12a50f158017308272868f10b010e560d4b070b50201da0ba181d1fad3, 0x1a3bde67a5d002e6104e50d80874f21440f77c1cd4a1b4f961646f0335062e31402a0a9e0050d0ec0b9a711e1a960e16a0403ae964746dbddf02f2c1cd4a1b4f171fb021803a0ce5, 0x4b8641409b7de2554b000209e971ca863944886e69c47a1440235186d3eba6a1b573753a259b6136f95482f17ab209241003e8657a6d97da6db005e8920b49b6c01148a8c86400, 0x42ad56e1a021bcb1094e9d0b8fd17802862144306e6104e23ce4561006d0ab551868086f49c24747469904017308272868f10a78732e449c8821a498e92c4969909760284c28ec21, 0x249e52acf2914800170a8361e760014486472380034048491c0e9523802862011be10e730da948200a1885101020bddf0735286c5e87118bc014310a2082f77c1cd4a1bb98bc209c, 0x845e30100050c42c144041eea32b06c200017d0c428860dcc209c479050ab50d11c086f962ba12303a341f5060609e0476291e9dd153e3c43c555c04000523e37e225e290022b0f, 0x290004316045a2d241628ec86b504000206a2a2d4820017c5820e938952f4b51217258b40402001160809d0a3b1780104940e89c00108b45e311a8e56a3cf9acd5eb0210050d1f19, 0x8a130f65e3a9fa4469019da46f358a3d52f509948008839a854e1b47800ab24440002e1a8a1f89876003a5cf4b3a80168fd2e178003427ab4ac00108bc105d3b83d6a07811d0eb09, 0x8c46a381d1b8958ae973cb076513ada03456b4c523e4c3dc82445e919a406c4589711e8850b782603002a5ea134780042108b45e311a8e1484a1d1bb15d2e7960eca368b4c7e4056, 0xadd9c1001ba89c020000825fc01001285c1241020011608084a4aa018bc101a2e9dc192c5a870097a623994cfab40e8f7694e904ac59543d826030037d40132b000a4aa108422d17, 0x29a4c4200929f4929309030091289be81e3043b045221004950caa1807c1e0771c08f0120004434aa0781e0409004aa5b2b040002001929f64d27944a6546a2a3500600084580756, 0xb0d8ac764b28bd540cb3044000f03c4a047817802c15f108002001929f64d27944a65474ba80d28c510844357a7e94c24b4088002001929f64d27944a65474ba80d28c596085a63a, 0xa800181a8903cc69d0900003253e8424d27944a6557501a518a083a026581197cc0ef32bd3f4421f18049c60c088010d34108002001929f64d27944a65474ba80d28c5ae046bc21, 0xc94fa10330eca8c52edf424aa0785e190e3d044001000c94fb2693ca2532aba80d8a9408dd9a866be8490caa5583c3712448982a692131006005a0e204058241d7c151ab91ec6e, 0x6291c5800018064a7d080e06cc0608d064e93888de61500044061000c94fb2693ca2532a0903034147d4b008b5160d9fae6348480011018064a865503c2efb03ad45031868480003, 0xb86d12365a8e0632c8a06494e938882f4f34838c462682b3c890668118bead699082200080064a7d9349e51299510cd4c51b00024110184003253ec9a4f2894ca834149605482b5, 0xcb1016e3103018234118c9e67a058002001929f64d27944a6543a212d03200080064a7d9349e512995104e2033d8c5803411bcc24000184003253ec9a4f2894ca822121621954ab, 0x80064a7d9349e512995104240b43054954b058002001929f64d27944a654412a0d82203432a956201886d20e344a852e261e415a0440a8002001929f64d27944a654413880c2b2c, 0x821281201b0040287180c0011042501603158d046e4018001603080064a7d9349e5129043fc953199d2c4208000442001929f64d27944a4100b62ba4772f42cc666751082c0003, 0xa8001601289e0c0e031901981200004068308800100101ce410000802c113804000100b9b84000030582c01163e82c000101cd8100000cd4060000c94fa1101a090a3b008001611, 0x4016030084486b50cb8df4211306d18ab012fe10350b4561a637019db8b61688400a9470784c0005b8ca24a8a42c9e7756b103e210000406993f900320005848a263204499877, 0x6d3d8aa2c00004060f31a645000329defa210002c20010894486b509055c03e33b096c1f62090337b0c80002100580c86b509055c03e6119d6c1f5906442261806c0cab5fa3c3c19, 0x1b000100b0800c02c4bd10a753c5a4f4cf3f190d00098a00c800010182c20110f8b132aa31c48eee6bd0c2d16fb55bad76db60c4000b0f83e2477735e861141605c580000c55b07c, 0x18399fb0e0e109f0a2661cc28c97b13870000800c6c3433a11681a34a886800080040621188d06c67422d03469552ac369b52954620001804100b08260641a40909fa499d4f27f3d, 0x30b8482550f2e03c000800ce8097b2a07641000ed54ab0d8ec000c0204df43b000400611009d012e3610c1fad31244a262f74264386149b847a3a00044161001a50422818b8dd634, 0x1600020033a030f0aa0781e041f0004006010ca503e0c3c261546007ad4e8078106400100186528385a9d0121e5ea280e1f00040061100ad4e83a0f8b132aa023e860147e8922513, 0x3026060000800406195a9d0121f0f20458991844a263a0f00052615b8e8000b040bc20015a1dc6cfd1e926433a9046e3f1d180005e0b08c605e000882e2e2f00040e80f038be0477, 0x24338620080c0cd82600004069b549543c0001804200b0c8790485218482ae04c8f984260da314eab1cafc04067d400260e14b9602700c800021e180e06215613807c1e00004060c, 0x5b19c4c0005b09045189b2ceec41301558b22281400030082d045162099322a02814000518a3072050000c020b41145889968b54d901188a866ce7e12054000802d044328a397e0e, 0xab81323e339f9841e0286d948c06afc7226188aa10160280016012513db231000080d0006800060141055c0671f2640a7906a3052b2130a82c067e014000108b65b82d1500002e0, 0x7b1b844000082dc0670f0f862d986b91b82a259244cc9578883c000080d32e00b858f8f44d8f124732abac62000080d32e03f309941a420a82c4e4da48aa1e0002c2001018650443, 0x59ccb2c76f369a4493d1b998f47d93444000080c502170264ce2c0f0882f087b01984eb1f0c43c0005840e66e7a31daa4d2133062000080cd6558026c0c0600005b2e47db70f508, 0x4c2c46c684d84dc6d816de9fa6c1100002030338530b13426da40203000ce06030000cc97b0887e3c6501800016f368f42200004161101889d6556f369a4491681902aa0d0180001, 0x468180005090c12805000640a21140782a06028000c22338c466c91f8f1940600164aaeb1980002034d8c554ab0d8c400030082d361371bea1a023e35a2a6cbd0c400030084416e1, 0x21b7dec682cadd22a3530fc38b0450e424000080c0a855a8b1541f023e8281958a640cdf7b0cc0c0008004061102a156a2c5507c08fa0a06562993a024769b340cd6edd20a946a1c, 0x51a65546f02401f414030edbe622cb9412000080d36a52c818000300840320542ad4e81f1602532aa023e9621403048769b342ddba35400fc78505632c52050004016010184532b5, 0xcb813257303087c82108a058341505c3d3a0e5e80a0001badc6f8511cd4a1306c203c0004814b4630aa084230763ace4190016cca6633b80b4637604800100080c0a855a9a83e2c, 0x780010110080c1610028969348ae576773d9f0c85c1d1ba64129421b50c026890ac1e000404016110080c0a25a4d22b95d9dcf67c321703c59126a1801200058441003008141212, 0xbe08c0c0c0b86e28ab0a024000355228340c000441605018dc5cc5289d5021a3b2a812000880c0a3712d26901d07a5012aa0606a248a1581400030882c200f02896b95d1710c2ad4, 0x351d06eb45e88dee6d101c9620c0da68d00f5583c000b0d8681e8bbd0e4beb307800341b4b22c1e000080d36a52a83000050404402037f2d45c37b84eae348a55369d4fa954c1272, 0x16da2794db54f69d6b9fd3ed832a95b6a76e065bc1c1409c441e000080d7a150da6d1a681cadc32000080d348b340e5701500004069855a88181b0900016050804402030481c86c5, 0x3503d460637aa80948a4c6e3b1f901d06e247e8b6d13cb54f6d73fb60ca836da15ba436f5e05026966fadcd0190002020110082c06050490d8a6aa452694740383c241a0c891fb02, 0xa4526371d8fc807b219148e48720ade8925f7d05026df7a9642a000184016050082486c53503d4674378657a23550682a064b2dcd0586d3c03015000bc0a0808044020b0182486c5, 0x58258ae92890228950b85400050839dfc74355d01e000080c20050582486c53503d54a3020182ae1681a028136f824002f008440a100182c1eaa0d06502093a2d086c53528c0c04, 0x829e814e339299e61606800020b0284006e134025b4d274808b4d00a3fa226a0528c1a0e0680034093383c2a140a800126707854305a0a800220933a102a57793dc2e1c530600005, 0x884016059d09c864a7f03400050582006010483530aa338481f3a0bba4ae5a0a02400f20a1ed20f3261c58a140000c021570834d09b06800020b02868120d09b61a0e902008b4fe, 0xdbbd34163437c300008814200b0080dfc740490d04375a19dce0d091b4e40cbd06cbe9a7d1a026df0c00006aa090480010088dce86f11af42a000080c120d0306d34a42c0500008, 0x9b69e2550c000160501804120d0a3dc300c7486dde9a0b1a1b4140004406010c0241af72b8310a1b17269de680b36830000282c20110080c120d73bf88674410dd68670abdc1818, 0x1704db0020000c0206709a1360906848b05a7c214401558b5c04140000c1611028241a145181830e92d2145c157f01800100882c060109522934ab4536d54eb5d3ed952b6d4edd6f, 0x300d4a0c7bbe0e6090000802e0030000601028201610048340c32013a6793f9e808000b0483428f7390090485289018c020000c0a11008241a147b819c2684d84840b136809fcd2, 0x380018020283412124103d6a0403b442e16888281d00020000c050a020046707de6f00f000200a0b74850000201805320d0004016080290c94fe06000113a0602000060c0241800, 0x602022147b9c8022ebe2080200008201603088402806068141948a4811ee72bd090ae090da6824fe3a1b5685f7d04dbf11320399b018030c8a01000100e040001410110a0545cfe, 0x14080200b70020000818ce010000c02b500800021408874020002020f404000101a050b8140001088304e050000c0afe0200002100a1a80600020040200]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 1581345 1281952 autsM_0 autsA_1 autsB_5 specs_5 [] 9 9 511 63 284 50 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1281952 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_1 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 521888) = true := by decide
private def ptags_6 : List Nat := [0x7324b0001d04b0006304b0004b04b, 0x5e2b50005a2b500007c0630007934b, 0x5a6b5000526b50005e4b5000564b50, 0x5aab50005e8b50005a8b50005e6b50, 0x5a9358005ab450005e9350005a9350, 0x5e2d60005a2d60005ab458005e9358, 0x5a6d6000526d60005e4d6000564d60, 0x5e8d60005a8d6000568d60005e6d60, 0x5e4e6000564e60005e2e60005aad60, 0x568e60005e6e60005a6e6000526e60, 0x5e9360005a9360005aae60005e8e60, 0x564f68005e2f68005a2f68005ab460, 0x5e6f68005a6f6800526f68005e4f68, 0x5aaf68005e8f68005a8f6800568f68, 0x5a3070005ab468005e9368005a9368, 0x527070005e507000565070005e3070, 0x5ab070005e907000569070005e7070, 0x5a3078005ab470005e9370005a9370, 0x527078005e507800565078005e3078, 0x5ab078005e907800569078005e7078, 0x5a9380005ab478005e9378005a9378, 0x4a9020003a902005ab480005e9380, 0x6a902000629020005a90200052902, 0x531020004b102000431020003b102, 0x4b9020006b102000631020005b102, 0x3a1820006e1020005b90200053902, 0x5a182000521820004a18200042182, 0x4b182000431820006a18200062182, 0x6b182000631820005b18200053182, 0x4c1820005b982000539820004b982, 0x42a020006e1820006d98200054182, 0x62a020005aa0200052a020004aa02, 0x6da02000542020004c2020006aa02, 0x4c3020006e2820006da820006e202, 0x5cb82000543820004c3820006e302, 0x5a90a0005290a0004a90a0004290a, 0x4310a0003b10a0006a90a0006290a, 0x6310a0005b10a0005310a0004b10a, 0x6410a0005410a0004c10a0006b10a, 0x5218a0004a18a0004218a0003a18a, 0x4318a0006a18a0006218a0005a18a, 0x4c18a0006b18a0006318a0005b18a, 0x6d98a0005c98a0006418a0005418a, 0x5aa0a0004aa0a00042a0a0006e18a, 0x5420a0004c20a0006aa0a00062a0a, 0x4c28a0006e20a0006da0a0005ca0a, 0x6430a0005430a0005ca8a0005428a, 0x5ba9200053a920004ba920005cb0a, 0x53b120004bb120006e2920006da92, 0x4c3920006e3120006db1200064312, 0x4ba1a00043a1a0005cb9200054392, 0x6421a0005421a0004c21a00053a1a, 0x53b1a0004bb1a0006e21a0006da1a, 0x6db1a0005431a0004c31a0005bb1a, 0x5cb9a0005439a0004c39a0006e31a, 0x542a20004c2a200053aa20004baa2, 0x4c3a20006e2a20006daa2000642a2, 0x543aa0004c3aa0005cba2000543a2, 0x5cbb2000543b20004c3b20005cbaa, 0x10140000100400000ffc00000ff4, 0x10440000102c000010240000101c, 0x1084000010740000105c00001054, 0x1104000010b4000010ac00001094, 0x112c00001124000011140000110c, 0x1154000011440000113c00001134, 0x11740000116c000011640000115c, 0x119c000011940000118c00001184, 0x11c4000011bc000011b4000011a4, 0x1324000011f4000011e4000011cc, 0x154c000015440000144c00001444, 0x157c000015640000155c00001554, 0x15ac000015a40000159400001584, 0x15dc000015cc000015c4000015bc, 0x176400001604000015fc000015f4, 0x198c000019840000188c00001884, 0x1ab400001a9c000019b4000019a4, 0x231c00001af400001ae400001acc, 0x2374000023640000235400002334]
private def c_6_0 : List Nat := [0x8d01a52009410c52c4a1000b8929cd04003f723948d40004f8626e51ce67e0040aca733e004f2753b9ebf0313c00321922c9e802753b0d4f000634cce67600539d2733a000225739, 0x2f89d040094175260853a8caa4175b107e7c4112c2492418a688003d04cf6866a155d8c36995a714300188e61c9c000723b6e218007a430c0f40094bca70ed773c25400944a6332a, 0x9581c0129954a1265d9a4d66d376ab70d839369cc88d5004a655284997669359b4dda8a02a9582cc3a2a800098530728a0018064b5440020d58ac000c03290418028483a184a8882, 0x25d007f411e888354294caa6d37414b959393d50c126b41a854a863d81d44a622110012b964b67e4b1fd06803d1106a532a9a4d66d37414ba84ac04d10e4dc50219aaad03ab00007, 0xf0908075800c865093a800fc0d205653916328c81956849b8d1471d850323f3540081590355a008b95cae00773c15800769a104007abd9ee7b003a9d6553d0027f2b9a4d6592d, 0x3b218741b691908e0d3f238a2bc00044268ca30012c2d15b2a86009c95dd465078492c8c2a84ce0eb9c25800300cb05ee0040ac814f60020565392bbf1aaea32849187509bae70d5, 0xa40022edd5f44e21118937400fc7f401ca00723948ce4003e0f6f479af28eed77bc578001e92502b29cd1c00f83dbd1e649410f558d57b20564fc7ba5a86dc3bb0890bc310428ca1, 0x3f13c013f4595c92bc00205648a9ca2c008a4584914005e45caf3f1ebb5c8e51240e0b0784c321d4118b74a4bf6f5208d4966301941b1801466912d81c0a00230a1cd49000b456ca, 0x37af07aed8a209c8e512504924f81c160f0986439ba4d292217e1208d20ce11003b4af1727980e348433300e6d2db00fc5229ba49e0048a89807e2914dd2cc001188ee660000864f, 0x9f8f674316008990c916088005c4cce580005e4f578007e4522e22442f001479f4e85e88004f0226737800894127cf8ce00120f5c84f00125cee82911000443d0142200028440a00, 0x34db8550f3519800312600e93004a2532a2ea4de5349acda6e6f77bc4de00944a654932ecd26b369bbfa0102821bc013c37af2824424cfc451776b219348025259a1b0f3704400, 0x6235036430037e26dd001b9473969800df0784c2e1b0f66c4223121a44dbecd004a186ca2a865a8dc1d334002294caa512b9a4d66d379e32193484981198cd0db5198002a959d8cd, 0x7093986ca2a865a8dc1913801281644188322abb1404e2b241609315138002294caa512b9a4d66d379e1e8df4125b320ecd84b4e170d8790d864126b7c86009444223126e949c043, 0x3509800eb2090c00623985c820072bf5fe22004f0452821cf422410880034413728e72410019cdf0784c2e51422737c822761904006737c1e130b704361f29954a257349acda6e51, 0x8ec6d4000769a0047a9d4e5406e3d0007a3f65a80000251a9c9c3f659e800a3538f49c006d36c740200228020100004054600800cb4821800aeeb21a24c4731720290ea32ce04c12, 0x219955ce516328c823620bc405f56aa4d6712a10130b50b310005f4aab4be00271b9a20d0f255526b38950809861859880051ad428c3002a57290518003c35482400117502800119, 0xb199722329b89ba0057418de7a8fc79410481089ca26a310d88cb63b305e3c66b45a43b549c428162a1597ad4000f090b166800463e6333000c7611219600831be3f1e504120422, 0x810896496573945c4839a9a8cdd6f28c463e4ba8c00e25094d46c33f0504aa84a8e8aa71518020c6f3d47e3ca082409ca2e691214cae6f08c7c976f001c4d129b0cfc456f0015c10, 0x8240844e544351464940ac98543518015d06379ea3f1e5041204e51221e8f3e9d0bd0e00570920c6f3d47e3ca08240844c46a28e8c494396d6543438020c6f3d3523f1e501250304, 0x72ab90ea31e8fd32cc9c89a8c6521b2d8e2f66b11a846618402c66548787e0057518d67e292e01a0308241b0a11f35000d81f1b1421062000b863258fd5c3f0021e0c6f3d47e3ca0, 0x4a8c00a64c085140070b405c870041a0902728bcde3d1109a8c6521b2c48291033cf800271d0147a001f0102431820007c4509256990402000a41f8fc0106379ea3f1e504120422, 0x2bc18de3f619e98600013b45e877b30c010637c7e3ca08240844e51e820f42f3e30048871e24d140739b0d942a10a8d0e0013ce19cc3002299427a2b3914004c22854a345000d8a1, 0x4a878e2a93595080985a85880006f278ae8283412042237b944d4621994f82f5932d022c10328c85f38aa4d6230695080985a858f8002ba0a0d0481394026f3d1f05ef66f0000282, 0x3e00148b0253183c715495028bd6f800f87453b793ca42ba0a0d0481088dee5135188665200b18ecc1e335a2d21d9c552542b0502cbd4a8013c574141a09021110ccaca3208c1ad1, 0x97cc26332034b25b1f8f2811087044b80c00944cc0d19030023528034540c008b46a51330301801063795d0504813944426a319486c36f2913c7c4a8918ecc66b11be100b199521e, 0x9382d9ece22a01620703002432292c9016003e4ea76020c3b40d2b964b60c6f5227a5c2445a21411e9048a4925042fca4be9382000020c0b040be3caa468785402c10009d009db2b, 0x3c0480c005ba89633942a1026795182470b042000d2cf680a1460b03add63391c21160091b80146852dce470b63f82416003e01a740276c18de885047a413e9d860a43774af8a61d, 0x588b866be0e800d23c450dc00ca34bb4523c23a4ce6a3108a400d0400b866be1480040296782c00083e4ea76020c3b60c6f9f2200cbfa40b04093652f878341b88d080736a141679, 0x8a3f09c2f490601000831bcf93a9d809da18040184869058759e3a6709d9429038cc7893398a842a303001a080170d97e33003b46ed0588b86cbf148000418769199c1d1481c6ed0, 0x25c84420076c15cb03108020c6f0319d3c690c0767cd32592404ed5047a412392498424d1a3583a005f49c42001eb903a000402c141800450166e3a0f416008bbf05e182e02c0117, 0x13800b28f07038001d831bd045782409ca061e888434624ac9029600bd8585f2015440711000110eb13188934840ac92c210001a0c6f0e88493419f13c3a003799c423d5047a7d20, 0x610b95429549c428162aaf4943e580180006831bc3a5724805043d7b41204e5592044543103085caa10d192c031d06c8029005193ca4540340664350404e9050a947c0300038fc25, 0x74921e42a00288da0703801225b038a40011034ae6935944a65536643266eda6d86c400076c51b4db64324361d00418de060e95d0401248f608b240bda04a44f0fdca2210d0e8c20, 0x102f2833b221247a4b8bb4d285e64d218a291e01c54d72a959ac34748e14a720481c00110307440bca0cec884b24c5d9348628f00e2980b95585e4a0ec72d6268a94a72048a80050, 0xe8a49051a2ce04e165aaf47c33000243a29103d964154d2041eaf22895c6c92c85ca6165d0a800cd4c2982e170001cae290001d04200001c221d004a0ba110001c0209000440c1d, 0x820542d084d42a190e88c4866345e9287cb019800a85526038562c638d001133eabc1833000a412200eb6c0c3d24ac902f64a279521507a68d6712a8a866e31e11c8b455a8585400, 0x540546600038243a291036c0c2a13518d67119cf59243020d8c699638a05e0a669591aa96c059be2a0032193481632c6c00038243a2014b6c5426a31c40c220b820310246a513ca9, 0x4a23502b2150541ea84d0e436aa2c9802c322aae97a4a19800121d1488054331e92564f654aa02a2a0007452336d8186e36178cc001d1002454a73d2a550151b800121d1502030a9, 0x8100003f250f9603f0025d4a1e1f800121d148800e491ebd80c334da511a2a1c8e836aa6926990ad7e0dd1858a3040647e23b89a24a0f25c700020bac6e00100243a29031247af6, 0xc101180c542683603000243a201481c662a034f5914831a658e1b053ac0603000243a201481c54061e92564817b235289e19a6c70da542b5183f20520429c018cc001d148806e17, 0x1800121d1488006331501992fc1b82030174a279360e0aaa07432622e86a0e000243a291001806c97e0602e9b0b00c001d14880540366a99301f018005220048740e2a0300df837, 0x242983edd60b292e535c89cfc145a9093e710d838001911a84d8100f8007a1a018181c000c88da20600259942c0180040090e8a40c3301860f436010bc04000700c540646a513c3f, 0x3b06c50643f2b4648e150009681594e4ae1a6abb9e0f37a3d40c031b85c421041a854a3e01802886c390f842002b8449201410f5ec81592ba170983c1204e5110868696a3039842e, 0x7ba0565392b8a958f37a3d45c1766a59302d15b2806001084106a1528f85c0025a0565392bbf1b8774b04c5476668e54c2a0020565393b84054a115001b8fc40aca72130829494c1, 0x91d4c81c01801f82a2b9d8cb484308478486938c622d0031db21a108005457563cde8f5108985c130bb34ca98a404c013a18869802a0012d02b29c95c06eb3150df837018009603, 0x1504caefc093ad9b46171d838dc41d102003001947a1b1d1909c7406a396632231f838007e048e621a3520ca12003f10c76a3224c4123a99038120000c545709bf05b4675a24c473, 0xa30b0ca0600208225701849f0ac3dbcde81200208aefc09335d74616994ec136519836106e20c2400a31d9f8820cb70ee1c0808d42130000dda684ecb25a2a9712e808b01800063d, 0x3883436c46a2404ab94f8501a0038be5f40d692ec76390a2ac1a000694972270a3ed3e0d002e02a0d5d9f4a846381ac360d0000504112b868f4125742c49090341e0902728884cca, 0x48f492f60280022120181406000e88052020383a3e068f462391b068000c0d03000c6014c82904112b8495d0b84c1e090272ab04cf3a33d0ca433db1d963c668bc3eca333182056, 0x4e034500ea33acc403001ac361e1faad68140700004b0508c01a00030051a0a000243a010c00e7a06000240a634c82806000680402000101c060500804001100818300100080521d, 0x3d1806164a1ad681e6203800090e804300e04800521d1002404363d0c41c000107452071002406fc1b861594646a51e60d7a3d47c3f4b9ac50030001c3a2014cf591480200d1a94, 0x7000943e710300020038043a290100c129408bf06e405605d18f3063d134f5158b19631620c0fe5a14038120000874402901024073da40d8089c638c5d610070a0fe6c180440001, 0x38a1c46c1800c0020038a43a01048141d484e00c933d61120c410a305808941e9ad681e061c80e00008800e290e80812054a1247a037e0dc80aca33cde8f5061c8c2300f1fcd628, 0x148742e0c000180294048000e027a81c00070e8a5e8070001c3a297981c0005102b00e00023f00a0001805920400028060300080021d1480806091e9240a0e9ed2184044e120c410, 0x38100a0782000040e82c14000382420bd038001c080a82400040e8201000048280430010000e10528240007048347c0700040140d06800180e0b040000300819360e000140820, 0x20082420ba008000e03008101834008000805100a43a370200012010326802000400cc003]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 1581345 521888 autsM_0 autsA_1 autsB_6 specs_6 [] 9 9 511 63 300 44 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 521888 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_1 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5],[1,0,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 249632) = true := by decide
private def ptags_7 : List Nat := [0x5e4710005a4710005e2710005a2710, 0x568710005e67100056671000526710, 0x5a4810005e2810005a2810005aa710, 0x5e68100056681000526810005e4810, 0x5e2910005a2910005aa81000568810, 0x56691000526910005e4910005a4910, 0x569310005aa91000568910005e6910, 0x5e4618005a4618005e2618005a2618, 0x568618005e66180056661800526618, 0x5a4818005e2818005a2818005aa618, 0x5e68180056681800526818005e4818, 0x5e2918005a2918005aa81800568818, 0x56691800526918005e4918005a4918, 0x569318005aa91800568918005e6918, 0x5e4520005a4520005e2520005a2520, 0x5aa52000568520005e652000566520, 0x526720005a4720005e2720005a2720, 0x5aa72000568720005e672000566720, 0x5e4920005a4920005e2920005a2920, 0x5aa92000568920005e692000526920, 0x5a4628005e2628005a262800569320, 0x5e66280056662800526628005e4628, 0x5e2828005a2828005aa62800568628, 0x56682800526828005e4828005a4828, 0x569328005aa82800568828005e6828, 0x5e4730005a4730005e2730005a2730, 0x5aa73000568730005e673000566730, 0x569348005693400056933800569330, 0xb9062010b1062010910620108906201, 0xa946201099462010914620108946201, 0xa44620109c462010b9462010b146201, 0xbd862010bd462010b4c62010ac46201, 0xb4c82010b9882010b1882010a988201, 0xbd882010bd482010bd082010b508201, 0xb4ca2010ac4a2010a44a20109c4a201, 0x9c4c2010bd8a2010bd4a2010b50a201, 0xb50c2010b4cc2010ac4c2010a44c201, 0xaca22010a4a220109ca22010bd8c201, 0xac883010a48830109c883010bda8201, 0xbd883010bd483010bd083010b4c8301, 0x9c4a3010b9ca3010b1ca301099ca301, 0xbd8a3010bd4a3010b50a3010b4ca301, 0x9c8e3010ac4e3010a44e30109c4e301, 0xbd4e3010b4ce3010ac8e3010a48e301, 0xaca23010a4a230109ca23010bd8e301, 0xb20c40109a0c4010920c4010bda8301, 0xbd4c4010bd0c4010b4cc4010ba0c401, 0xac904010a49040109c904010bd8c401, 0xbda84010bd904010bd504010b4d0401, 0xb24e5010aa4e5010a24e5010924e501, 0xbd0e5010b4ce50109c8e5010ba4e501, 0xac525010a45250109c525010bd4e501, 0xbd125010b5125010b4d25010ac92501, 0xa4a250109ca25010bd925010bd52501, 0x925060108a506010bda85010aca2501, 0xbd106010b4d06010ba506010b250601, 0xa45260109c526010bd906010bd50601, 0xbd526010b5126010b4d26010ac52601, 0xaca26010a4a260109ca26010bd92601, 0x9a507010925070108a507010bda8601, 0x9c907010ba507010b2507010a250701, 0xb5107010b4d07010ac907010a490701, 0xbd127010b4d27010bd907010bd50701, 0xa4a270109ca27010bd927010bd52701, 0xac9280109c928010bda87010aca2701, 0x9ca28010bd928010bd528010b4d2801, 0x9ca29010bda88010aca28010a4a2801, 0x40bda89010aca29010a4a2901, 0x4400000034000000240000000c, 0x94000000840000006c0000005c, 0xe4000000cc000000bc000000a4, 0x13c0000012400000114000000f4, 0x33400000174000001640000014c, 0x5740000056c0000056400000554, 0x5bc000005ac0000059c00000594, 0x674000005fc000005ec000005dc, 0x89c00000894000007740000067c, 0xab400000994000008b4000008a4, 0xadc00000ad400000ac400000abc, 0xbcc00000bc400000bb400000aec, 0xd0c00000cfc00000ce400000cd4, 0xef400000dec00000de400000dd4, 0xefc]
private def c_7_0 : List Nat := [0x2ab451a947e964900640a0400712506506741025c00964ba60389600422130a37bb000716ebc83e417549e6f230ec9a451f90485d600753add86d75002190d871c2180088490e271, 0x38c3092a13ba607325932924e41790a04cec4c000e30c24b21a44193cde4c810fa5e3f2090c8a46ea4c000e3110ec4a2697001c61849641066e966e8a1b8ef01a5e1ee96b1c02e68, 0x558e0687c7307044921a000e29886125b8ef7607dba268f47e407b4b1d6423991320824301aa646817340cf1046012156a436959248d0e1e000e74a0d80aaa520005c0f301e0f000, 0x78aa8662181bb4c0202c29c22008f1f128210c800e2ef7609a3c9686124ea396400c8234172acfa1c0303cf89978064670f07800e31e3ac7e41219143092396410646ef21c118048, 0x3c80c320038c966e3920a88220038c3092eb14371deec3c07c4d1e8fc812c75908e644c82090c072307a31261908c11804855889241a73b4cac0f000a1d8268f3703e2e559f42208, 0x2083c00d76c364c8560000c18f224000e219089244220180cdbcec148d00020138c1bc33001c52c212080e4e79930e4420038a5832c81ccc262b1211a0088310800e31e4b1d472a2, 0x14b79864a3c000e2a054108945e7998000342eb74a8657512000c879174680038c30920f62bbc3241643c8ba0f0040202ff370640071078452d0c2486468dc241e472569817662f2, 0x1d1094660001c4027309a5818b8303a8caa2291d4f0a05890826001487860de3c000e2730084d2c0c5c150c02910379864a300006878141cc18014b0040071240d1ba657507cc020, 0x3c28050b83e25d2d1e0080052c35c8a0407375030f0968f1e000711d10894c93e8001f0c62bbc320109800e201098a05eb88f1d43e9675194f8297d30c8401001818674069f00071, 0x5d87d6202840335ea0d731e0f99d2ca20216e042e223053a2c40801eeaf160b800c43e2803eb85e828d0965180cb9024091d849f1702800b07c8b90200411cc3e7c00004ac7d, 0x46000e2019bc9e4c3a09a5a184a64810f40f3980d44466f081b8ea0614970810028852ec2d8b88cc14e8b08c003884c1f0c00b71d87c40c94ea961980d18a05890802000f899708c, 0x4e8b05c00388066e9693c98260f860e894c9021e9028c6e3b0f8680f8cd70e976c7e405b90b6a452346965aa8e0d86c00927406d1a0038cde4f26148a1bcb81025dd51f9048e4322, 0x5a0e0140038c301e1300c9e6f264b06c5c0a6e3a8f0533d28c08010008014a07607c660a001f1700c19800e20f0db1003374b49e4c135ea0d720406b71d81f3382945022d8b888c1, 0x61bcc4c6839bbc18020003c020a86280e82f0104ddeec132e1e467010001ac3130327d3f415003a1300258ed3701155460200004150c6e3a83ca017875ba82130327c960780164b3, 0x10800e30c01124020a41ae41e2705a581adc778844cdd7919c36000082a18025ea0d720f1382d4096178983a13793bcceea01001d93e06a581e000082a180f01078613299a5a6827, 0x108b8f0723b10c682e001c4041b108b8e90c2480415118903408a3798cc28ea2995a603498904f0002a95a265319800e30c24b143234208b800710082a23126e3bcd0a32a95a2653, 0xd800e24293cdc33264b14c087a17000e30c01128020a88c49d532898ce60c99890836003880415118943004490d8b83c30754ca26332b4c192d6989a090ef01000e21b860089201, 0x9b8664c961d010f421001c618022506dbc010528c745692cc0bc9698b71de21170bdfce93388400735880c5c0038c30044a24905fc21001c6180225004141b0f0845ca3799787456, 0x186c420038905046732ba8360000859e6270780800718600414022506dbc2113bb05c423eb24ac5e00800e20105430044a0db7842279f4fe8141a150e4f44930b80071010848527, 0x2b054368f173247649195225549754504f157d458bb178ec66391a8d86c0001389d62312934a252564b054362e24d2255497509c66fa4a898a8790d801047317875b627133e85c00, 0x3ed5e352180192f313979d82e001c4eb118949a51294b084362e10800022e7f1305c00009c4ac347f2d9d91d1912a392a8dc5235158cc5a2e2e001c40296109d405118949a5129, 0xa4ba84e267c9cc24924598c486248b800a5544b68c824001885aa631000485953090007100a58ea0288c48ad021a321fcf2761304cb62a10cdcf62418c668b4a848a6007b334c648, 0x9000de2a603e536473b001eaad1519c000138a58ea561712a9149131cc1827950c848f5568b41262491a5c6ba270900132360252462002b9f22d168000271371d4ac32252ba912a, 0x1094c82125c42c489a5613a0ace1697c7ccc09000886e4d8b45a00858d60ae33788df2e1360900001389d4ac2e255229227951306496131cc18247a2b06ae31199cece036a49c212, 0x1712a912aa4ba84e120a8384c733c904ba5481254aa48372bc6a237184800714c959f50b20a08a88f12305080e07000e24a270f99c2400004e2752b0b89548a489e4d2894ca89832, 0x4e21551b75e4622080d60c115be5ec5e1080002713ac46241251c9a5129254a9d433a452448960b15878804ca544c0e2f2f8c2890e248fe25070000271934a252752b2580421, 0x79979d81587bf9d2652a18960fd380d9a4b53089a0a21001c4ac12518f0eb118949a51294b128494895525d5148ac5a2f188ca6a351b8e0384226062d63abe338a870bf4e2b88e0e, 0x228f800611f2f85c0038c3dfce9209943e6c4e249d04f0d2143400798b46f0f748b8e05430b485a0087c14e02e001c5d0fd12ae1da4135c085a0038ac4e64112000e20188c494633, 0x528d5a42e00389f4650d0012e2671048007100a58ad263aca2232989049463c073ccbcec5b0cc4224130b5601a178c6549c8a4562d178cc6a371c8e8b9123e08264fe1c070017cf4, 0x4e20e5cbcc640a0f44625132b3a866960b054368847a64825d81120108b439001000388052c0e3e8e8c1489b3242c32055266a2799878241a2da891eda0a8b8c88e668241c00, 0x209520443029f9262302800e201798c81430072e43cdb1344624ea19c4d2c1609026044337335f26304800e2ea2b1512c0c07104064804a4916871e95d740900289b46445b341212, 0x89039721e750ce26306da582c260401512ce170d542093701a040c45a1c823f6201400c64505c180066be4c60900004e2f319028600e5c879b62688c4a2656750cd2c1604a211e99, 0x11d02cf35183cb926944a4eb2a02904caa05c0980a0058bf85e05000392c0503008108399878040013cd0100000828ea3214b25d85c03000e20e02b0df441028000271798c81511, 0x7970ac7588c480aea19884482616ac13e09813f88ebb621aca0e8010000271010392c740b3cd460f2e1580aea3ac462433108904c2d4fac082c45e91cd8fc7413c1200009c52c0e, 0x9302592f31d171dc0f9e9d278069d00800013880a6e9693c9a7016029d1463a048000232054e460050000a3d25a29f40a14181d004009f49592f32e014000138a581c023a28c2cf3, 0x2c8480001388549288090021ed6839501ce63803801066a98c1c000101a4a750f3a84068119a9580900008e2060547a3f2010485d5223348c0c0038c443d128981800710149e6f38, 0xda299e170d8024a1b0c05ce0916a964360092b9036596822c301800249ca180d800e22f249cc34003880506062b494ea968887a24ea998cc1009480382a124cb8c38174922da8e4, 0x1382c14754b170361c87ba5ac20383a1aa5a09001ad052d88000013885462733c8e438000782c4e2c081ec3600388040c092b494ea968887a24ea99a40660807054341b718380125, 0x8786dacc820b1140205c999d41f10ae9cc4d0d8000419333a8aa58353284200079704000011c4e91e4b010320a3a87072a00dbc9ba650fba836008f1d4145b143b0360009039720f, 0x1048e81b5004c4cc305a5808c488c4a1ed6643743aea1987c464f741b04aae11801789f1288c00ec9f04d2c130000a7d3f07a5a80b9021983221001c404123a02a3c754b0103819, 0x118944edf0842d846f1280126df08040000236889daac3509c00025e394cc25000744ae511800021b091d188a009899860b4b08d70151787448514f8dc4ae5098018284080900071, 0x14010209e1c2b9766b1f19c1a00288415c477c2b454b77b9a420000d848e823112dc202b83040000274394cc280000a8a667544c66d06d19112cb0389c000117d168d47189d13e37, 0xd884162605800e213091d01ad66441c40410782e4d270580002710104c371189048e8311792e8b463951c081520894a02706ab13407229dd8e3d0680004123a1c9720d0dd168d47, 0x1a2d8a8e91988d4ed51b03400132b0ecc6406008c0002020100071940880071929d677399d08000711c84c00718904000718883c001305844f2a24b00c1a1905800e241068002474, 0x82816a130895841264b0ee7022024a41a230acaa29158b45e30071c27ca0406801c007e5601c0e000101c0e00008542a0038924460009280220b09882700d2b0ed6a1b078421ef2, 0x4b94814ea0f84000711d03c0071938340002389081600091d036210581c4c0d6ea5c3a56751500e003a0844c2fa2a5808151283588c3288901a000994080d00680016123a06c420f, 0x21e81cde08045ace909948e73301820240a018000446090026e9606c9a701c0a8283539088000e0b9ba5a701008854141a9c8400001188440007058666e96020364c0f3d039ace9, 0x70001545068001003038c01400018201474008512c08001c4940a0001c0745a325a8e01059d010000182a3c750225802743d03c0e00008580200008c808000382c1b370cc992c0f, 0x10000468010000eea0200010030200c0010018206a1100024140771840000f0401c3c070003c100904800020b4183c00050582c000d02ce00a000400c0a05000380601008001a96, 0x9780800050403a5c0500018ac08000140e0a9681400080283c0a0038cb01e000401c152b04000100d034a41000040144408000181b26040001e08030180011018095804000101e02, 0x80814100181c0c1800800020a0333c040000840061700800040105a180200020081a060380c200a22134181801000120d03a4006000100c229a010000a02]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 666115 249632 autsM_0 autsA_0 autsB_7 specs_7 [] 9 9 511 63 259 45 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 249632 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_0 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 772896) = true := by decide
private def ptags_8 : List Nat := [0x5e4710005a47101401b48b1c01b28b, 0x5aa710005e67100056671000526710, 0x5e4810005a4810005e2810005ea710, 0x5e2910005ea810005aa810005e6810, 0x56891000526910005e4910005a4910, 0x5eb31000569310005ea910005aa910, 0x526618005e4618005a4618005e2618, 0x5ea618005aa61800568618005e6618, 0x5ea818005aa818005e4818005e2818, 0x526918005e4918005a4918005e2918, 0x5aa91800568918005e691800566918, 0x5e2520005eb31800569318005ea918, 0x5aa520005e6520005e4520005a4520, 0x5e2920005aa720005e2720005ea520, 0x568920005e6920005e4920005a4920, 0x5e2628005eb32000569320005ea920, 0x56662800526628005e4628005a4628, 0x5ea628005aa62800568628005e6628, 0x526828005e4828005a4828005e2828, 0x569328005ea828005aa828005e6828, 0x5e4730005a4730005e2730005eb328, 0x5aa730005e67300056673000526730, 0x569338005eb33000569330005ea730, 0x569348005eb34000569340005eb338, 0xb1062010a90620108906201005eb348, 0xb9462010a946201089462010b906201, 0xb4462010ac462010a44620109c46201, 0xb9882010b1882010a9882010bd06201, 0xb44a2010ac4a2010a44a20109c4a201, 0xa44c20109c4c2010bd8a2010bd0a201, 0x9ca22010bd8c2010b44c2010ac4c201, 0xb5222010b4e22010aca22010a4a2201, 0x89ca3010bd883010bd0830109c88301, 0xa9ca3010a1ca301099ca301091ca301, 0xb44e3010bd8a3010ac8a3010b9ca301, 0x9ca23010bd8e3010b4ce30109c8e301, 0xb5223010b4e23010aca23010a4a2301, 0xaa0c4010920c40108a0c4010bda8301, 0xac9040109c904010bd8c4010ba0c401, 0x8a4e5010bda84010bd904010b4d0401, 0xba4e5010aa4e50109a4e5010924e501, 0xb4525010ac525010ac8e50109c8e501, 0xa4a250109ca25010bd925010b4d2501, 0x92506010b5225010b4e25010aca2501, 0xac906010ba506010b2506010aa50601, 0xb4526010ac5260109c526010bd90601, 0x9ca26010bd926010ac9260109c92601, 0xb5226010b4e26010aca26010a4a2601, 0xb2507010aa50701092507010bda8601, 0xb4d07010ac9070109c907010ba50701, 0xbd927010b4d27010ac927010bd90701, 0xb4e27010aca27010a4a270109ca2701, 0xac928010ac528010bda87010b522701, 0xaca280109ca28010bd928010b4d2801, 0xaca29010a4a290109ca29010bda8801, 0x40bda89010b5229010b4e2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0xa400000094000000840000006c, 0x12400000114000000c4000000bc, 0x174000001640000014c0000013c, 0x1ac000001a4000001940000017c, 0x204000001f4000001dc000001c4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5ec000005e4000005d4000005bc, 0x62c0000061c0000060c000005fc, 0x69c000006840000067c00000674, 0x89400000774000006c4000006bc, 0x994000008b4000008a40000089c, 0xabc00000ab4000009ac000009a4, 0xbec00000bd400000bc400000bb4, 0xcdc00000cd400000c1400000c04, 0xdd400000d0c00000cfc00000ce4, 0xdf400000dec00000de400000ddc, 0xe4c00000e3c00000e2400000e0c, 0xe8c00000e7c00000e6c00000e5c, 0xefc00000ef400000eec00000e94, 0xf3c00000f2c00000f1c00000f04, 0xf44]
private def c_8_0 : List Nat := [0x4a020ef00041df299b3f42000704ae712f964b65cfd004c020ef7f44e3019201491210004c014105984001307e8407070080026010080023afe77884920a3402800bc5eaf8b4be, 0x3a1054e006dca1b4a76ead8225b402dcf21453802506009add4e723c1194e0094368fedb08b75bc606d80250b73b96db6006d36db8606d001dee0311f800ef3e1f4007c3e9f82e7c, 0x95c4c00e042ca1b4a75b36c42b34c849b8116e8a8768189800f67620b700089340d82499069fc22bb55105b600038358c0d0012460995b00084a70c94912a7004a1b53b53b78227a, 0x733a5d4da7ecc6653342ce674ec76bb922a75b0ec6c704c8307600944aa56e09bce2733a53b6912a41084932dc15045ba3b000ec5481150022690488012091490b92000944aa7113, 0x2d92178a35c06c345847a9c00895209d24008bca255376d38257387ec5a6314994ce683b9aa4880192922476005b2446c3a5224800704c8312200944de712a95c5e2d1470385c4e4, 0x484a170b75384cd4781416926bc0d04c00903b9a4b4285ea5034a700375bc6053b70b2f42916400dd6f18170b72d96578a30d8688e8b2c80080b72416546dc00375bc606d24880b7, 0x14044f474208ec00b8541045000943687690098444c6c098025062783c5e4f348369bade3016426f47a8a1ec927b8c1a6994897dae13003d1ea367b26522f76bb60be2800375bc60, 0x36001c6442c800f273222fc8eae5794088002d110b6c15711c880066b399e5c1d80250133e04c0128954ddb41350434cd0f704e1fb109ccc6233a9944a673c428ed7c13004a1b53d, 0x5c00026e01da85846c292814ea8202dc001370041ff01814120b06399f211094b9b0a4194492c9051629b95c381a1293ca800225482553800a419212254000081f122361c2cd484b, 0x3087613081f16cff80c0a0905834221297399455c41379bc00b35d93c229c378d0de006bb60bece00380d8bd59b5db05f668004a2159af400103e0e024705e0007613083fe0501, 0x6b8015eac20b4c00ae559059e0009841c0e1711656e7c1dae209058341d50a0362f166cd37b6d380070385c43b09840f86f83c1a0b045c39092e6741bc00e01d92d9c6f24aa1406f, 0x2180026100ba00303b5328d10740a9b5be2b15801c0e17104c207c6686628be8a90836215238daebf20aa8e8ae57b60a0c23982c2ad951930ba08641d0007c551d022d800074ae8d, 0x81f0d80c29314f4003fa002e7800381c2e209840f8e32210cf4bf60168da155902c1cc72180026103e3296211072c8da0009841c0e17138c88be67b4ca0a3159fcee1521b7cf014, 0x84c2a162b54282186c59b6cde2b0004c207c21b8076b8824160d0784424e88034194663638b14564b27b1c5600329a06c336292c9a9b1980026103c0ecf87a6131c220e07b590000, 0x2901c187f6131c225f6faed54015311cdc344f934020063b0826103e0edb69718a7d064d33a8c026e0f8040047271b93a3e2680166c5290cc0043700ec26103e2e209058341e1074, 0x4c205d2e29d8ad2031bcf2562c2fc0e002e971a406041fc0c0070385c413081f0764315b91cce819884de01340318ec62f804003b218adc0e171391cce809840f82137a90d036, 0x9840f8e070b88b2b700894701232804003b09841c0e17116538e4733a16e7c008cc0e2137a90d036290318c0d2f9fc22df5daa89a6e5898078cb4f8dc02002c11cce1f4aa385c4d, 0x123084cbb0d07d684d0006d7c5220290780009840026b481887637138b542c23606c40ba1b8002610009887090331f0766509285846c03af8f2422dafc821a458dc0052202240e00, 0x783c5e4f37abd86eb335935207c613392eb67c0e548687caed543606be8d2fb173f104941887cdcb41f17c469d1c80022261c99072004883060682b001201308198762f498f16622, 0x8000fa68448101a00098ec200133240d637268340ebe3c96d7e1a49a505c01000042610358dc9a9033188f8b32b3099c395b290d00d3f9a4222e5da50340d000ed7c1308004cc62, 0x3c950b6485f99c3e53478dc0001052f86e4003a90d118021f01400052f9fd0d331ce1c5219a24904f28ad1564b1b800025444b14840a081cd56ac28028000a3e1248096670c01865, 0x1a9b8c6460f1c92a87010150ca214b0c9e235a80800351a2686a005825d783218acd344f23ad01800779f4020d050dc807324144dcae558d4684232849600c252781400778041abe, 0xc900cc1e001f9de0202bfccc4439c00a30155c0a060a060019a2505000fc0106828040501000fa305b24532ce02801de0a00835ff0d33110e6e08714602ae559c60503360319ec1, 0x52084091e919c23f241b48233228d4840200779f818020f064cc90783c4d61b79081e6f4290f1242d5d07800ef3f0097c590da41c2e20f001de02060797c790d90840484503000ef, 0x1d0a9ba113b1ec40471199c5e2d51961a48e2e030001f2399c4600779f4180248095b4120f1c0742a6e844ed379c084dc3f1ea05622f338d09cd94e97840003ebbcfc1e0600802b3, 0x1081661f11338421f003bc046b17a4c461f0f2cd7622132c03e000f00846b31109168230009c5aba11800fc7d0f0084eda580e12220003bcfc7d0f030049000895b52a094ace036, 0x49804007e70b883c0077804f21e60afcb40c003bc3c020607c026b17a4c342059aec4424130b1a801003bcfc7d009ac181e0109c5ada1c24532d412080000c010044a276d004001e, 0x11800fc050f8d912a410084007e138e1b420001f40291382641e1f0f800fa010f82408c70f80002a449059a81f00008fa3b4600c180000bbcf002003bc04015f164181e481ac342f, 0x3bdfe23003bcfa0200af8cc904a24c5c0c1086c466541860ee5b0e30048540495d10264590468a14c048220e07b581800211154a26001f5128f21040a6c55084848003f0c06c89, 0x72b9dd2ea161510ad72ba55168d0e105802e001f802ef7fc006ceb0f86ca86541a2c3009189c54cac280b0007e1b0a400275f368501114000fa020884400ad55ab0a027001fa0024, 0x5f0a45804210b0000c0f38c4624148b0082c001f4029138264120407b1c08003f3bd7c0c0f38e29157fc01cae774ba8585409a145cbf20a2c4a7416000fcef5f0303ce38a455ff00, 0x1c0d400c2088c59843040b000ef33030007e0281400be06079c6231209c502c53908142e478bc10c2158c414003f2f06200010041008001f4040317800fc6c17000181e7189c4624, 0x21014460c140905c2c1783d66cc188442a066a28c9e2c00005de060300166cc08855a80e2fb206200008081c0e0000802150a8006a314c9c02c0f6a03c00010783c00010b058007e, 0x69a012120b3283e000082412005f03912a4082403ca7718a01c000d8803e10000297c2c13b8c0a300f240341b5fb0020652d314241650ac45e0e64838007d09048007e180c000be, 0x1681a680c0244a280e05458df0a02400010a05000ef350b00002009b45000779a44a000086030000f8397c1e7188c4e2414810a8433a024d020000397c1f082403c25718a03e00, 0x3f3c828003f3cc1c0005212340a003be320a002f81c0905079c623138908429020240009070297c0c4801434545f898ae0a0003814be0f88018900d2fd80090d884762f68344aa09, 0x102c1a000501008000494852040200012f405038280d0c068140077bc4340077bc030000482a4e181d8141a1a8e0664abd0e03400ef9187000ef8d8680009029000a003f4983000, 0x8189d40891a8c866972585000ef81038007e80830000a0203120054908512a46d06c6ab006889b29e648bc10ca0a858c22d5cb55105b0e9784a98008d0eaa92600400010b804007d, 0x41409020640e274483496c906800020a0481032071388c180e81c102f060c28113094b834344b0905992ca04058007e3d068007d84060007e8285c00040082414190388c180e, 0x740c1e33660c422150328da84f018001ada09844040200008fa0301000060b6200c00010201c14a7170144e0d0000412190381c000404828020713a8028650b0bc1ab0088499807, 0x1811120d0002c0e70058000c080902c000302290100004005ba0100018220800005b4060000c080153804000a0481c04010288c180e8183c062f040ac060005024080701014460c, 0x1058341005010a802000403406020800800020200800b04b8100800030100a00038100aa4090e8e0040001c1404048440a2313830640e3840e08120bb320c2f0c4240a00]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 666115 772896 autsM_0 autsA_0 autsB_8 specs_8 [] 9 9 511 63 240 47 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 772896 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_0 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 522672) = true := by decide
private def ptags_9 : List Nat := [0x526710005e471000564710005e2710, 0x5e481000564810005e671000566710, 0x564910005e2910005e681000566810, 0x5e691000566910005e4910005a4910, 0x5a9310005ab210005e9210005a9210, 0x5a4618005e2618005ab310005e9310, 0x5e8618005a861800566618005e4618, 0x56481800524818005e2818005aa618, 0x5e8818005a8818005a6818005e4818, 0x5e4918005a4918005e2918005aa818, 0x5a8918005e6918005a691800526918, 0x5a9318005ab218005a9218005e8918, 0x56452000524520005e2520005ab318, 0x56652000526520005e4520005a4520, 0x5e8520005a8520005e6520005a6520, 0x56472000524720005e2720005aa520, 0x5e6720005a672000566720005e4720, 0x524920005e2920005e8720005a8720, 0x5a6920005e4920005a492000564920, 0x5e9220005a9220005e8920005e6920, 0x524628005e2628005e9320005ab220, 0x56662800526628005a462800564628, 0x5e2828005aa628005a8628005a6628, 0x5e4828005a48280056482800524828, 0x5a8828005e6828005a682800526828, 0x5ab228005e9228005a9228005aa828, 0x5e2730005ab328005e9328005a9328, 0x5e6730005a6730005e473000564730, 0x5e9230005a9230005aa730005a8730, 0x5ab238005e9238005a9238005e9330, 0x5a9248005ab338005e9338005a9338, 0x5ab348005e9348005a9348005e9248, 0xb1062010a1062010990620109106201, 0xa14620109946201091462010b906201, 0xb4462010b9462010b1462010a946201, 0x91882010bd862010bd4620109c86201, 0xb1882010a9882010a18820109988201, 0xb44a2010a44a2010bd882010b988201, 0x944c2010bd8a2010bd4a20109c8a201, 0xbd4c2010b44c2010a44c20109c4c201, 0x9c883010ad2220109ca22010bd8c201, 0xa1ca301099ca301091ca3010bd48301, 0xad0a30109c8a3010b9ca3010a9ca301, 0xbd4e3010ad0e30109c8e3010bd4a301, 0x9a0c4010920c4010ad2230109ca2301, 0xbd904010bd504010ba0c4010a20c401, 0xb24e5010a24e50109a4e5010924e501, 0xbd8e5010bd4e50109c8e5010ba4e501, 0xbd925010bd525010ad1250109c92501, 0xa250601092506010ad2250109ca2501, 0xad1060109c906010ba506010b250601, 0xad1260109c926010bd906010bd50601, 0x925070108a507010bd926010bd52601, 0xba507010b2507010a25070109a50701, 0xbd5070109c9070109c5070109450701, 0x9ca27010ad1270109c927010bd90701, 0xad2280109ca28010bd928010ad22701, 0xc000000040ad2290109ca2901, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0x56c000005640000055400000114, 0x5bc000005a40000059400000574, 0x89400000774000005e4000005d4, 0x9ac000009a4000009940000089c, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xadc00000ac400000abc00000ab4, 0xcdc00000cd400000bb400000aec, 0xdf400000dec00000de400000dd4, 0xe4c00000e3c00000e2400000e0c, 0xef400000ee400000e6400000e5c, 0xefc]
private def c_9_0 : List Nat := [0xb004d83e4a80400140985a1cf26c2f4b8160002e2247132142c0005c6c160009b9c28007884426130023026130004d622e17ac82600180c564130004544140b28c22000884d4611, 0xa045128e0ca5542a02da6d30324700026170ca70320008a89048758a61641241a206eb200231d49b1d14d2ab2001acd2ac5880118130a3a5180009851d08c00004221600051f6fe, 0xf029c699003017a6614265320060a64209900239108351845cea702abcf4b00ca5542500c241d000349a936e7000511813088551ce753ac53698193a90a950ba38000402abdce00, 0x4828c2d63e939bcb65b9b8809027000267723381da6c5b07814ad6aad01e102c3448c0009aa97a2808099cae9000140caf601e4f20009a39108351a9c0a0657ac0f2194c8f16c21, 0x349a9307974ba806e01f1b16c080536d1c00460451ca341a21d099348dcd498753add879749195e4e6209de20f3f30dac615a160aed02c001aade04829946e4814080b77880020d5, 0x5990442000a04c50268d44a391989a663b178b36c01148ec55320046050cec5750c8a6954700118130928d06884729c0a06583a4ce3c62ba8a6b60f02014e31e0011814092214611, 0x3319cf221000551083588dcd4a43c8cd5c86010fd5e210023028112c0f008b14da61d43229a5408005388510a802010008c0a04c228e45a6cccc57505db69550b297a3e0c07842d9, 0x11e102861aa59283228104368b5a89046dd4d8014eab342a5120510801640402000082102000423c2c2c5562100198d0ac2c001181408a6136ea1914d2a3c002c82aa3440854eab, 0x4329804035805c5a0a0f021c6a80004db0b6080985ae5730309681168005c21349ad520557008f081430d528560da487ebb240b18ed72f8840014020b8223c109a4d6a9632240aae, 0x162c9803229a956c1e053b5b4780004cee416b29448175b2c8008c09ba85ca902ab8047840af058ac33ab580173b9056cd6122b0008c0a2f1d4bb611dd00c06a8c8a6635b2b00013, 0x172b8f0d9591d9c26162041aa09053707c6c5b184002c5db7dac8030b54c200172f058c001a0468b2590011814753add83229ad8b80a76b69b2004605026ea75bb05c023c2057834, 0xa04dd4eb76435dad38642616240023026041704536155188530ea541854e0602ac15217168283c2471b90bc210023026ea172b0c20602ac02e2d0507848e372178c2004605158ea, 0x2f0703c244c25cd2380004c24610b8713c1c0004d6cca268981ce5308014a3a222a8bc004604c22a9358e130ea1217806ae222942e1e5b0e000135805c3cd85b0981c4d72978008c, 0x23026111e39c726b4b31874ea4d05d942626b94187d730840013088105c2146a090e381e39c726b4b25152c644948741b0109116b557078467b2237408000984424a31c0095c42, 0x6325928ea19074ac174d335940725b1c0e004604c282e10a9d561c1e198d0c67505d2a44192697e050e000268c0885438614405cccea4c070008d4121c422e00084241c4420c6e21, 0xa0105e2e0887148211c0f1ce0735a998cea0ba5464414d2fc0407000e1b003032b87000098404c0e728e00013020bc38a41729d56070336020260739442004605026111e198d035, 0x442e04625660840088418cc3800098105e111701d02860e05442174e27d3c730380026b6650404c4b72884008c0a04c223c331a06ac64b3a864174d3284c4b729fc1ec20e0011813, 0x20bd02860da1516360d800280417a1902a2038442aa30da509e511aa4930215b8c9540620ab836001282592ce251d4e8cf5a130420017a050c1c0e86c421b000bd0c81490cca04f, 0x170002813090955403842b80c704e9b1ff098040614248141e0706824144a004619d2eea29894008c0a0494cab01aa8d497750c8a6b61180028111e21516321b2adce6b630840007, 0xe800283c42a2c4232520e9568e343183600020bc0e1b1181c001417290463c42a2c643a55a38d0c611800282e5208c4ab66511c1c4d7288c00130a08446255b3288e36892aa263e, 0x2a15d961b0019cc097719704200020bc3607090203aa65580d546a31a5dc65c0e800082f0d8494607040444a1d33a5c485c0e8005eaa01ab9a806060390ec3689ac3a5562251664a, 0x181c00130a044082f0386c3cfd87891f91079a61e8f57b3ddf0f90ea19f40400198d0c60e8000e041786c3aa240a182a0a0e28c42aa032b94ed53b8401ec335b1058bb6b0ccba92, 0x3291084b7110002885458c858004604c48ea0f05db6ca12801181362891d411038842eca15899820e3ea85cc0c44a80b623000503685458c842000900d46b00106c00130f17116aa, 0x57860005a1392490d06416cc8a96b9c84600020c460b1628902223532f97227128b0240e51a210622060ecb80861a50305a2dacda0481100118ea188c1b0ca711e8a670112bd5ab4, 0x578540ca341bc44400098782e23650640013020c460b16289044860c0643cca118600013118984600140adca23000890ca2020c460b16284458154420c76940c240a0a511ae47e40, 0x58088001541a20d437551e48c4e57894001b072e446004601022184c3a848191e088b8aa6209c54b903a880c0a6a888008c02044309875090323c188c194d829b104e2a5c884eea2, 0x28902150e08400130f05d94b615899ca0e25a0430000981062110c2607824112194c071080db02b13039ca070023022184c3a9d6ec120f008311806444235105420a312ae80c05, 0x65418d9057fc1203038108c008c020c460072c0f0229875090302109220ceaa41a8c360e6a1741022118a8febc6b3208a714a088001472b788e7a52ad95e70212444600081e5bc22, 0x460502204188c00e584c091d43c0c084241b51a20390833ab55422620a8460c3e39a0f06129b194d1041556618002302813123a9ff0580c1205031280118130a42048ea6a3941107, 0xc8544b068386d44211188c0004188c00e581e04946791102988d51508c000605041aa220005194b623884001b8406c008c0a3a9d6ec770f9dea55b3c0b8345685400120aa882400, 0x188c00e584c3a848180c86e2513360542a00460500e04180c4b03c09220ce1c5184530ea120603223360960d070da892079373803600460500e04180c4b03c09220ce114c3a84818, 0x885430190023028ea19170a6b60c00022011205400070e844220003b14d26b630440016022280e000081008004604408301881cb0981e3a848180c84910670aaa808004604c0811, 0xa0040e1b750702e6c47c24250a518960d070ea884206701b920352893d0ca55ba4840093ab2c380000a880ce0209b920210000e101d00004281310ada243e898700016022103600, 0x36a19a4903f1289ed663a0c3e1d002302c0409850021b038703c8f0928c30ea3642614258341c3aa20308814e06a9dcdc0f4830c6a4f35a190692538a4ead66587c4000460102c13, 0x420280016020040e1b47849460611029aa0f61b44d63d2da9d4ad20d1316806002302c040985002070d880381e4784946187542614258341c3aa20308814e06a9dc1ee161b44d05b, 0x4000228c750200004098543c060006406aa020002a110180c008c098102c140081dd4eb76060381e4784946200e8f9dcef0328806086a03818c3689a0b6a6693c01403000349427, 0x58014518083941e00068041919060001a140ac5c1a000684c2316068001a130a0441e99068001e1389844000c00c481e0006006380d0002826041303000030caf414000204c1017, 0x748153405000200cb608800080a5d29c56100006c2c190380c0c085f8e4d20150a68b2915a18812dd669c81e000603414030302008010902d4688070a05aa200802340b058001e0b, 0x81c363d0280002072d8080019018197e0f081edba020080400080b01c365f1a99966012b284020001810141907afc0ac1142194c0e0126804000204414030c83c20bf159355682, 0x6830140b0180004030100010165080c00020283c22030801922b40480800063781800060d90c2000030400c000081cd6060001806dd018000e01328440008033341e0002a4c0a00, 0x20080201000050c01000040e6800800040302808000a07014000302010000a020a008000100c0600]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 746529 522672 autsM_0 autsA_2 autsB_9 specs_9 [] 9 9 511 63 207 46 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 522672 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_2 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[1,0,2,5,6,3,4],[1,0,2,6,5,4,3]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 1497008) = true := by decide
private def ptags_10 : List Nat := [0x4d04b0001d04b0002b04b0000f04b, 0x5c04b0003c04b0005904b0003904b, 0x7324b0006b24b0005b24b0003914b, 0x564b50005e2b50005a2b500007c063, 0x568b50005e6b50005a6b5000566b50, 0x569250005ed150005ecb50005aab50, 0x5ed158005ed350005ab35000569350, 0x5ab358005e93580056935800569258, 0x524d60005e2d60005a2d60005ed358, 0x5a6d6000566d6000526d6000564d60, 0x5aad60005e8d6000568d60005e6d60, 0x526e6000564e6000524e60005ecd60, 0x5e8e6000568e60005a6e6000566e60, 0x5ab360005e93600056936000569260, 0x524f68005e2f68005a2f68005ed360, 0x568f6800566f6800526f6800564f68, 0x56936800569268005ed168005aaf68, 0x5a3070005ed368005ab368005e9368, 0x5270700056507000525070005e3070, 0x5ed170005ab0700056907000567070, 0x5ab370005e93700056937000569270, 0x56507800525078005e3078005a3078, 0x5e9078005690780056707800527078, 0x56937800569278005ed178005ab078, 0x56938000569280005ed180005ab378, 0x3a902005ed380005ab380005e9380, 0x629020005a902000529020004a902, 0x4b102000431020003b1020006a902, 0x6b102000631020005b10200053102, 0x6d90200065102000539020004b902, 0x5a182000521820004a1820003a182, 0x4b182000431820006a18200062182, 0x6b182000631820005b18200053182, 0x6d98200065182000539820004b982, 0x62a020005aa0200052a020004aa02, 0x652820006da02000652020006aa02, 0x4290a0004c3820006db0200065302, 0x6a90a0006290a0005a90a0004a90a, 0x5310a0004b10a0004310a0003b10a, 0x4c10a0006b10a0006310a0005b10a, 0x4a18a0004218a0006d90a0006510a, 0x4318a0006a18a0006218a0005a18a, 0x6318a0005b18a0005318a0004b18a, 0x6d98a0006518a0004c18a0006b18a, 0x6520a0006aa0a00062a0a0005aa0a, 0x6530a0006528a0004c28a0006da0a, 0x642920005ba9200043a920006db0a, 0x4bb1200043b120006da920006c292, 0x6c312000643120004c3120005bb12, 0x4ba1a00043a1a0004c3920006db12, 0x6da1a0006c21a0006421a0004c21a, 0x6431a0004c31a0004bb1a00043b1a, 0x43aa20004c39a0006db1a0006c31a, 0x4c3a20006c2a2000642a20004baa2, 0xffc00000ff40004c3b20004c3aa, 0x10240000101c0000101400001004, 0x105c00001054000010440000102c, 0x10840000107c0000107400001064, 0x1104000010b4000010a40000108c, 0x112c00001124000011140000110c, 0x1164000011540000113c00001134, 0x1224000011940000118c00001174, 0x154c00001544000012440000123c, 0x157c000015640000155c00001554, 0x1654000015bc000015b400001594, 0x16a40000168c000016740000165c, 0x187c00001764000016cc000016bc, 0x18ac000018940000188c00001884, 0x198c00001984000018d4000018c4, 0x19b4000019ac000019a400001994, 0x220c000019e4000019d4000019bc, 0x226c000022540000224400002224, 0x2354000023340000231c0000227c, 0x242c000024240000237400002364, 0x244c000024440000243c00002434, 0x25440000253c0000253400002454, 0x265c0000264c000026440000254c, 0x268c000026840000267400002664]
private def c_10_0 : List Nat := [0x89442232800061b732700d4ec9c82c2a0d098441c010683c180018389a8ae9c001c539270a1c40014944a828006e37a64007d9a0d000859b832009386030000c86126180024e6493, 0x299584853002305b204c27400412ae2f30002c517178c0025d398ac5c001098c562a0097cc231348ac5e2a00974be5e008c4c627158bcc4012e99ce400181a864d076764320f0f, 0x4da6f350044e73349aca000351b319b2000c0d45e6a94462745b2f980f7306c9284b3b66b4c8c2743b40d2173106924600006226db99381582c1d1dd2e0e9d800311343a981cac, 0xc3b1b2c63b0e2272e97ca0167798cd42e0e4f2843b2a9486a74ab31ccd7e293121274000d24e768599a962b33001e9004d9d8003138139ed007a264e800439bce2700021911a737, 0x1d801b6082832dae3b04001acca1d020012e97cc6509c01018b09d390400e009cc4e692e4b1ac2006000d46d3663008001802804041a008003003028183605000600e080185c0600, 0xc128ae8a1d800e214150bc00819385154140036e64e09401c0530178ee6c0700060ed13630e178772a8393c3b000625002351c40e25041285e3b3dc5c808b17800304a179ed6240, 0x7b9ec86f57b07000db99381c2e27182010000c0bc02051da70aee3728d8548a51b9c661074ac5d4814594d6a1c1087c12090032d6a420e07d5e1c003ad928b00255363f263250200, 0x280412ab0841d289c1b2803e3b71a8c0e000c8703c205c120aab20f801b6790e00030db99381c2e2178243835851da13058441812000c021b64a0e1ede62a791d9daef0e000304a, 0x4e86c3805bec42630382c00180d4da500485bed26db4d30c20482a98964c40b08d602100060ec0b89cc02e290718d089e5f9881600982ad0401340400e9a04801b73270385c407, 0x402a46c380d04a52a10eca816000c4e81263323086c383b82c42090036cc6646d201521a0d84910a62108400180580cf8820d939107b2282c013a0d24c16c6383ecc8ab03841340b, 0xd2e4081602000c13a0584876077dae816000c02c129a37848ca210d040f44c3d8a514692c84800181b1a862b1200a400034906c42006136900380d06d86923104800183199134c2, 0x244a0321500060d41200061140b0018274db99024080b3ea0c900d70010010b86bf61c0d7f0340018161dcd8d91d41016000c180133a6d82c8c2722318f70b252b14cc202854ca64, 0x3b828722900060081510cdcf68628c604e412da402a004e9ca2e2700054423a20bed76210005484db0b230d8501129cfcc619290f4131080030462221c2c000c21cfa839bce1b735, 0x98300018032ecec5e1baf862000c3b1dcf063241186c140e4640a640b1e2632dafd88be2b0280018763653a728ba1a6e2c328c44c805484458003826c22310031456d21600030c6, 0x14908c44869230745d7daec62003ea0c902900035c00c003b18c29160dcc6bf62028c4830500030ec148b1dcf06302862610616cbc8a788c1aa0a003b18c2c1b990186d4c0a100a9, 0x4e930b6c2350c050000d040f489588fc50000c0102a0a6dcc81829210c4e622630a0708e280c94e7e521e82615000102a0a189cdb732060a444c61c90894516233092380036e640c, 0x54a00221e0045c02100c8716c110f080d2895a0c8909e0f000307b1c80134941d8e000044ea58c65b05848a22e528545034000605003391ac365b3c23cd43414000306f4d04050b1, 0x58dc9c783e05c14210a80008340f1c8646305848a22e3e0545004001c8d65b190022e010c9a020380f44950321d3b219118843c3c000c1d87400170907232000ec9439058787c59, 0x2d854003596828009a37854200a1c82c129d4b16c1200048a812004d1bc2a1002029b2369d02466fb6102162651eb11a223050013a4e52828140014028420a0001650029b1c864c6, 0x123890ce16e3785000519fd9e1d118408c1602abe260e0b0014a7c0808c0015048d40824519fc3c10391909ccf3e1103c004e9909ccf529103c00048d408390589064a33f8413a96, 0x610c3200062522a004aa581d000246a040b09ce4010c8a020a30b0003c15048d40864273682c2889cba5f148b81a6316018c83b198d46c40af5b904f816001a050280006038e3, 0x20246a0a0a8782c9d4b074c84e2d8a9b4a5140c9c63d1a2b1b63804801bad46fb89c2380011882801a06868000c24068006d33c8cac6db1c64000e1a06428044c9d0e173b89ca28, 0x8983092a73f03c180089a115a0f060000e120207032681d3b264087095dc4e871b95ce090001012631636e640c0501402680401dc2157104146e3038013a962c0540128138081400, 0x38001313078a54c0e07800120c2103dd8f80b3e9f20f0002626070e0392e9e2a858004716858e80f0780013130385c1e1c4f8b41e000c1dc380003848ca492e2a5008d5984c2c00, 0x13cc2741602001d8ee780958ef4793cc2c00038341e0989c8a470b92495b4bf323344f3012848010b37266391d06c7a43266dc823e0f000240e120203db6d863b8c705f1e4607252, 0x10003066488180a750d01800060b96910690d01800187606650710130429379ccb86e266719922173c45434a59d80800040a02400043881c000404c4e452303c2c1a0f924942463, 0xecac400f06800e2b80783c00823e13d64b42e8ccd60f00060f8820a028cc4d48a90364544034001438a6d5226050000e0404c2c1a0f0ca65b3220548e49259b8098cc012019a645, 0x780030149b9c65a03030981b33332440c000c1c428261bcb41480068682291511882674068003071968526eec63091a64503028e00d0d04522b03104d08060000c1a0300062520d, 0x2844000c3403800030300a260c210a54c0e0600006db0300004040180c00ec3880c6a366300c00149b9c5d92d018181eab49c5672754289806000c069221438a74220a33b498a2b, 0x982c34753d0c01e00088481c04060403eae0b000221207010180704b642c0f4e9d4201f132b81e000881c121207010186609868ea269da94461f5705800184884c000c00848000c, 0x3824140d793cde8100f859402607801d8ed7783400070700818110200db20f0507d2c17069d4341318828000908818044420200681a1485c00090204418076c83c88164ea58cc40, 0x70080c0a06bc9e6f47abd92c130abdca25f0584c00150b1088ed30a80196d12485800ca681202a00018382a4b0404c000e09008261200385c413000180732090000c1109038080c, 0x78205e4410a752c1a0b968807a3482c6003002ad4a080400022120700c0e131b0cc2a4b04395cee97522c9a54380583408000611c16000380c0305035e4f37a308ccd0618882a00, 0x3830140100800301400814201f4a2d85c24452b87c010006002050a1c4201f052285ca0130c1480a000f15c261f254140001849c608000181c0a06bc9e603018000e090880c08f4, 0x201c060e0300a06e8814041237633f200ff01000080301039d0bd6215812000181c12240180008030439808000400c24e4020000204558040001022940a00018248604000381004, 0x28040408258040008]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 1581345 1497008 autsM_0 autsA_1 autsB_10 specs_10 [] 9 9 511 63 217 30 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1497008 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_1 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 767648) = true := by decide
private def ptags_11 : List Nat := [0x5a671000526710005e471000564710, 0x5ea710005a871000568710005e6710, 0x526810005e481000564810005a2810, 0x5ea81000568810005e6810005a6810, 0x5a691000526910005e491000564910, 0x5ea910005a891000568910005e6910, 0x5e2618005a2618005a9310005eb210, 0x5a661800526618005e461800564618, 0x5a2818005ea61800568618005e6618, 0x5e6818005a681800564818005e2818, 0x5e2918005a2918005ea818005a8818, 0x5e6918005a6918005e491800564918, 0x5a2520005a9318005eb218005ea918, 0x526520005e452000564520005e2520, 0x5e2720005a272000568520005e6520, 0x5ea7200056872000526720005e4720, 0x5a6920005e4920005e2920005a2920, 0x5a9320005eb220005a8920005e6920, 0x5e462800564628005e2628005a2628, 0x568628005e6628005a662800526628, 0x5e2828005a2828005ea628005a8628, 0x5ea828005e6828005a6828005e4828, 0x5e2730005a2730005a9328005eb228, 0x5ea73000568730005e6730005e4730, 0x5eb240005eb238005a9330005eb230, 0x910620108906201005eb248005a9340, 0xa946201089462010b9062010b106201, 0xa446201094462010b9462010b146201, 0xbd862010b5462010b4862010ac46201, 0xb1882010a9882010998820108988201, 0xb5482010b488201094482010b988201, 0xac4a2010a44a2010944a2010bd88201, 0xbd8a2010b54a2010bd0a2010b48a201, 0xac4c2010a44c20109c4c2010944c201, 0xbd8c2010b54c2010bd0c2010b48c201, 0x9c883010ace22010a4a220109ca2201, 0xbd883010b5483010bd083010b488301, 0xb9ca3010b1ca3010a9ca301099ca301, 0xbd8a3010b54a3010bd0a3010b48a301, 0xa48e30109c8e3010ac4e3010a44e301, 0xb54e3010bd0e3010acce3010b48e301, 0xace23010a4a230109ca23010bd8e301, 0xba0c4010b20c4010aa0c40109a0c401, 0xacd040109c904010bd8c4010bd0c401, 0xb24e50109a4e5010bd904010bd10401, 0xac525010bd8e5010acce5010ba4e501, 0x9ca25010bd925010b5525010bd12501, 0x9a5060108a506010ace25010a4a2501, 0x9c506010ba506010b2506010aa50601, 0xacd26010ac5260109c526010acd0601, 0x9ca26010bd926010b5526010bd12601, 0x925070108a507010ace26010a4a2601, 0xacd070109c907010ba5070109a50701, 0xacd270109c927010bd907010bd10701, 0xace27010a4a270109ca27010bd12701, 0x9ca28010bd128010acd280109c92801, 0xace29010a4a290109ca29010ace2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x14c0000013c0000012400000114, 0x19c000001840000017400000164, 0x1d4000001c4000001ac000001a4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x7940000078400000774000005e4, 0x7f4000007e4000007cc000007ac, 0x894000008340000082c0000080c, 0x8ec000008dc000008c4000008a4, 0xab400000994000009140000090c, 0xaec00000adc00000ac400000abc, 0xcfc00000ce400000cd400000bb4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c]
private def c_11_0 : List Nat := [0x1a8dc3595001cae673cc9d06e0e1e48ac35a894792067c723f1e2280064e5210c652e496914612e4810c8a009349e5ee5944c2592995caa520072b99cee81a928f33200394cf31, 0x644b186b51402c040569914004533bc9e6f47aca864fc534ad90799630d6a2a140f1c2f67bbe1f2fb7d0a80042188c1c92c0008c42ce7b1716a31183219000950d4f223250859d2b, 0x66ad0b84620b8d92123e000ce9c478cce09a490685e783e080748324a21981d1780076345a118822f71b905a2f0025138344e0014ca719a51423b508008a981e0080ada2280064a6, 0x642b0500b7bad424156e8bc002a0ca3ccef279bd1ea454c0080ada508bd2a7c7bab0b8880e8899a2f00014040b0734dee0033a60041947815b4a138269241a2d20c74773e074a03b, 0xab88a40005839eee04c09416001a929585405839c045000a8328f338bc6a4556150160e700bc0067479291061293319a62111c034833c0d08a0033bc9e6f47a8a8328f228bc64a6, 0x6a098002616b05b00f09855be2600341ae2609855a8df0609800f62e11400e57339dd01c372600a5c6d370c62f000a8328f17b95cce77411416520e26004052e36854005630c2442, 0x2fa0d40510ea24440045b14c4a1000c5860e6a34cc87c00055b0d7330c4008d5aa602a32189bdc82c16800548e468bccef2799bde8327a9b9300522a14c25d440204c26000981c10, 0x408d8a0771b0011a8e0d1e8f6af1d8d088b4220007a3c3d0f4005f6185430d83e0001c106a17c008e4688958c30ab5c86663d3908422001f0340e68b4c2615322e592b5042844450, 0x2a03820e116800442a9919cdf2a19098002a46a38342611211186e248c9d07537b99ce2200098548d470685a051118db87c1eab01cd16a04c2a645cb2488362896916b6280880083, 0x168880022152351c1a1a8d8681d3c1bc92e67439c3a00190886a26152351c1a1a250f0494287510ce101392a0302a8c5ad5590a43a0013088548d470690259418b5584a262146c00, 0x5430de150004c1a541843cce4c2700a082e8cc40964f0c4be9a491e0743b1a2a9680f2337c52003c9a83c26002351c1a9887550711a88894852618502ce1a1a4f02011000f2ac, 0x1e80068493c0d8002246a38346f988755071428a45a84370d0d2781988064b51e2793a06148006042630c8002d5aa602a42173885a001e0213c2d0009852ac0704054b502820f829, 0xd1c0660a4b96c760455835a214182ec08001a125565306b81c20a0500108361480262f279bd1ea1d38a351c6f0d08852f61b2107a2d5611530b70f16d122200038202a5a814105f, 0x50d01a7d349e06620380c96a3c4f2740c04004c43a7111064080a1a2a0347043a08a21f5594c1ac40680150840d1c10e821987d36ce2802801310e9c44419953c9e6f47aaa1ec29, 0xe9c44419952a04279050cc3e0d450d108971d81d3cdb0080400a84991d220d5a8f0809e068015071989c14e0a068f16a0a000c0842e71034009e4e818140098874e2220cca95004, 0x7a3d5500400a18ecf614828f2455a8c180280689cca070080162d5240f926b31f8e148820381c00b26b0ec1a0098bc9e6f47a81002867b074e2220cca9500a19834683b4b8280131, 0x98874d8017339dd08e0d1cc6c1b40a2d124b050003208469f00a070000662e673ba0941c179b91e8d0c81001310e9c550220cca802353c92842cc67184020098874e2220cca9e4f3, 0x218b848910f8011a8e0d074000400cc5cce7744724b1d920b246c39109430000a010020a0c81d1ab50a86058e405000080198a3c140b29028000400cc4dc9803a3c140b29050008f, 0xb99cee874bac080a1aab0a92076b3e3f1c8f004000400cc5cce7743a5d614051e430ed1e07c684929aac140098805cce774028521d021e428b55b8b25f2794cc2512d2d8ee5cab, 0x2ca000e10150615ccb20810013100bfe006b2d86d4a1800004f2ac02234fc0e2ab80280000bfe630080c0a07048341cd61c2e1a8081d3f131125b0da9414000086612802c8100131, 0x100ad961800005ff3180406050584418280000bfe630080c0a07048341c083c21348147e8481000591b9557c392babc140000bfe630080c0a07048341cd60a3cab0280412a34fc0e, 0x35860b20a4034885295c4b4232e0500009318485084180c00002bc1ccc5ff001e348aea927af49ac90221cd6e673ba9d8ed12969dcef0c11d6058400642cba1585ce818003c12099, 0x96500be01864f24f26330060000965000a022351c85261e558100701c54186c818067c018002c136f060013100bfe006b7339c08ea763b5dcef051f86e6878028013100bfe003c, 0x47075a2130aae592504596c36514b8100003009ad6a9816018000398805ff0035870b8980200002040500cfcbc5e818f2ac0c95d10802c1415a3a1c2c0060027b319c61030001404, 0x101c03009ad580747a01100b25a140e0001805ff3180406046b3f4257a194782d580a81c1e090607000028044184a0cd0500006017fcc60101811ae0604560180e8f4002c1c05, 0x98820328f440280a615c9fd98cd09868c4d1599e082bb611580a0001a351c8502985103d0402dbe0c07b5010000b04db00b000091a8502984ba314402004000c848048f02855ae02, 0x1804d7317339dff00023a9d8ed012d5300612ca5580d968900a1d429c83c020004a5c050000662ff801adcce7023a9d8ed85c321b0e0380810050cc3d111030c462712010000601, 0x340d7e6b7339dd4ec773bc06b5012351c850201486663cb1cc20400389c6130280006017fcc60101811adcce7010f16a0694c0d7f2d753b00aee46bbc2a047110c0400343c00800, 0x11a880c0001808dc0135cc5ff00020f0f21c2e898c2ce2f0853e050000c02ff98c02030235ad40d2981afc292d85c321b0e87c422312024ba2709332e18e4b0200262017fc020302, 0x8bcba31198d18510c708820000135cc5ff007339c06023701078790e3a9d8ed8a45459290a45a5b098bcba30668cae18f1a2581c000298805ff00020f0f203371ac380566084bc60, 0x4a935040642a200e085cb282c010001c060237004d7317fc00083c3c8700acc66978429526ae41082159042e6904000026b98bfe00e67380c046e020f0f21c753b1db148aca62d2d, 0x1924060000c280a00020140cab61104080000c980c0000bf40a0000808060404890a66d0200003210200002fe0180002f10100262017f9ae0003011b8083c3c8700acc669784262, 0x180404970080008050106c040002014025b00800031b008000805]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 666115 767648 autsM_0 autsA_0 autsB_11 specs_11 [] 9 9 511 63 146 37 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 767648 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_0 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 1039728) = true := by decide
private def ptags_12 : List Nat := [0x5a4b5000524b50005e2b500003b14b, 0x5e6b50005a6b5000526b50005e4b50, 0x524c50005e2c50005eab50005aab50, 0x566c5000526c50005e4c50005a4c50, 0x5e9350005e9250005eac50005a6c50, 0x5e2f58005a2f58005eb350005ab350, 0x5a6f58005e4f58005a4f5800524f58, 0x5ab158005eaf58005aaf58005e6f58, 0x5ab358005e9358005e9258005eb158, 0x5e3060005a306000563060005eb358, 0x5ab160005e7060005e5060005a5060, 0x5ab360005e9360005e9260005eb160, 0x5e2e68005a2e6800562e68005eb360, 0x526e68005e4e68005a4e6800524e68, 0x562f68005e6e68005a6e6800566e68, 0x5e4f68005a4f68005e2f68005a2f68, 0x5ab168005e6f6800566f6800526f68, 0x5ab368005e9368005e9268005eb168, 0x5e3070005a307000563070005eb368, 0x5a707000527070005e507000525070, 0x5eb170005ab170005e9070005e7070, 0x5ab178005ab370005e9370005e9270, 0x5ab180005e9378005e9278005eb178, 0x3b182005e9380005e9280005eb180, 0x631820005b182000531820004b182, 0x539820004b982000439820006b182, 0x6e182000651820005d1820005c182, 0x62a020005aa020004aa020003aa02, 0x5c20200053a020004ba020006aa02, 0x4b2820003b2820006e2020005d202, 0x43a820006b282000632820005b282, 0x5c2820004c28200053a820004ba82, 0x5d3020005c3020004c3020005d282, 0x5990a0004990a0003990a0004c382, 0x4a10a0003a10a0006990a0006190a, 0x4390a0006a10a0006210a0005a10a, 0x5d10a0005c10a0005390a0004b90a, 0x5318a0004b18a0004318a0006e10a, 0x4398a0006b18a0006318a0005b18a, 0x5d18a0005c18a0005398a0004b98a, 0x53a0a0004ba0a00043a0a0006e18a, 0x6e20a0006520a0005d20a0005c20a, 0x6e30a0006530a0005d30a0005c30a, 0x6e1920005d1920005c1920004c38a, 0x6e2120006aa1200062a120005aa12, 0x4c29200053a920004ba9200043a92, 0x5c31a0004c3920006e2920005c292, 0x6e2a20005c2a20004c39a0006e31a, 0x5d32a0005c32a0004c32a0004c3a2, 0xffc00000ff40004c3aa0006e32a, 0x10240000101c0000101400001004, 0x105c00001054000010440000102c, 0x10a40000108c0000108400001074, 0x10e4000010d4000010bc000010b4, 0x11340000112c0000111400001104, 0x11540000114c000011440000113c, 0x119400001184000011740000116c, 0x1324000011c4000011b40000119c, 0x16640000155c0000155400001544, 0x16bc000016ac0000168c00001674, 0x188400001764000016e4000016d4, 0x1984000018bc000018ac00001894, 0x19bc000019a40000199c00001994, 0x1a1400001a04000019f4000019d4, 0x1ae400001acc00001ab400001a9c, 0x1ba400001b2400001b1400001afc, 0x1bf400001bdc00001bc400001bac, 0x1cbc00001c3400001c2400001c0c, 0x1cdc00001cd400001ccc00001cc4, 0x1d0400001cfc00001cec00001ce4, 0x1d2c00001d1c]
private def c_12_0 : List Nat := [0x8b980ef118b33e25143000210608b9de2d116fb3e26ce6d36d9add64b2d9e008445e23170037e10778bc4916da6db762e00841819f176731d90ca66c5c00cf841dd9e006fc20c0df, 0x25a68020063c204625040050a05008018ead488885e9284000c06d143719eda10881b6df0018158a825b6c00da6db6800604ca204ccf00180daf93e4001cff5abf9f6fd7e1dc0108, 0x4117c001d0db09840063c513317121e95a1a0d001326304c5c0060639743cc54406862b65687228003017094ac62c483c1e002c4de1289000c05c25a6580240d2b62200300055033, 0x64a2d9634669c566ce09850340e42858d4692307000d2480680060683442800098510a1300114da3438acceedf63806221a8417c10c53e870020030174462555178bea9611c40a08, 0x13208006a232b8d20e35000c0450e33c023438acc262816878c60a0b36d0b17071f55cc0230f4d61e001809633321f400602507a24770f000c0582c8f18a5c31a641477000048ac7, 0x800c013398b450f77b3d1eada6eb81c2e322b3c1416429c81ce457118c44f309ad58a8138e9124f00090d66b0011504d9098f8080e571195e6b178f50ec01d1ac0060638813288, 0x338ec8c004331c3c002311d7c1c00181ee1c7b079e8f500acc9ea43984cf6550328ca23b4b8040060263cce4511d984aa002b155824f001803c1c00914502d3d84ce66a0b13ce456, 0x3d90080001108d5a51000713c460328d3a3b23000021c239a0f61300800c01e143a5f4f90e11c9e8f4f08846ad238011eb30c13c006074870d0ea263ad3c460328d3a3b23801d272, 0x588dc5a4f2a801d2684f2700646000043cfa7c964386823ba9d69e231451e2d588e40c6739124aecf5409072000f3a9d651478b5621356a8d3a031c95ccccf541d88009400e40065, 0x342780c85230300c00749a0267b0f3e9f25932900409e01ab446063390c926e1da3c5ab9578301800303a43cfa7c96430552514ca8793b2a09e15100b4ce882488000e90f3e9f2bf, 0x38313cad4e9440649479985a4057ae45c070001c72010f3e9f2592393c302d6dac5041729924e0b233a1c220c000e4021e7d3e4b2470e0189e1816b6d62820b94c92703381c0e00, 0x3000021e0e11df4687c84c72072a0300c0301800021e7d3e4b23903951626f0e1a13cad4e80c76854604006000f165622d1611c3095411257c402a83000010f3e9f2590e1a02647, 0x6001c80c06001b4dc098810a91078e4006d6d2b5b80c10000c00c258ccfa9a02030000c389d822045aaa0360c000101a89470cc2200301306865060018ecf6f8851e0700168b6c6, 0x4d808040030005b2e874bcdf0031a02c02002782cca711f02c00282623d661801800c001019147c6d1a018fc076d371bcb7700e5c4e3062ed6c2e0ea3c02003684c187c429681eb7, 0x30009b2f37c44233138c45804003000804008d009b2f38844c04008d009b2e874bcdf1098543a170d86008010f8d00a2ae879c060d05823660503010020f0f6cba1e6f80182c6865, 0x1189548aa290ec00ad1d888440051a90ac3b001107832588d07200008745a0c1a000c028162c03a00300058e0b6600cca9b109dd9e4419032240f001817ab01383000c7643281600, 0x12a155a0d0dae41a00300e59e34202c4946321914c89a8b900004c1409c96b42280002654d828860030004b24014195367720000028a598307c400018098cc05888763e00180985d, 0x54a140a2900004c09b328e486164ca810a4a02a994a9f1a8d40060319bc943900004c00f010e59e40198f5642c0699536433b98d624a06800c001590b0e0cf2e9305063602282a59, 0x26330168b510a09c8a4b0dc1600301751e2863a4116ad152a448a81992d343500004be91840c1603000004c00f06b2596cd67050340232a6cee51490b86a44192f5606f2e0a48616, 0x6800c05d4782c54d35e30db0d46ab59ae3500180024c0117c14ad1a854228508800c00114930ba0d07808883c191e562304782d42121b80024350a8110a12001b0ec331a800c035, 0x2da1c227f0a840ecb12b844006063175865e3c8a1bae070b8dcae673ae5701d160407ab4371e0a0ab3d01022003003c040d64b2d9ace0a068525d260dcc69908a3c6a59388581c85, 0x1f9a40c0030004040f6d03516dd70385c61132a6c26770a2142c7940a00b85a5eb147a0d00015c81400180020f06a2c04da2e8a1143e2f94566a356a90b21b3cb0cbcaa4c3101438, 0x69b4ca9b03051c60f6d31c42cf220c822060031c423446844006006b71bce27003c000130008ca13069b50a16031710663420c8ea74268180001328090a16069f0267e032f58a44, 0x303c1602069b4988f1901db4dc488bc622b492dd62970c9098c1100180040d368c888076d3700c4c2f8c2108d58acc3e0f001800202069b40c4c6381c504419228220700004c002, 0x178c456925babd2e1920b181e00300040c5d02264040d369304a2450aa0660b00180020d0101db4dc36818985d220c81e8f05a842224468c424bb150110604000101c7d3b0100060, 0x3811f2070001804fa03800041e0300004e902000c00101034da062e9300e0431a6416ad07a29660a0d8440400301b5f27c803fdfcfd1031df6fc088001a0203b69b80b48ab40806, 0x38040c2845174c699050853aad28a7816b32c834360f2d9b820b11a0b074b4050007057539da2e1000180bac3621781e000a9d8d83a51a30a61058834000600980508a260881600, 0x32a6c2673050e0e4a30402c00e933a74100a000240609000280e063000dd6030000808ea05000040103818c00a14228ba9d56944164859ac0b21b139e586644d17812aa04800c002, 0x30194266805a6c300d428581c586292c4eb206800c079379281c0002ba43cfa7cbb1da1810bb9def078bc81a2c16ae9604f0b960a88e1b0fd7e0d0024d1a0e2a13c1a0074ba9d61c, 0x1c040403004ca9b0689410230533c1294429200a0c498b8040030098582d4cac0900900004040403818c00932a6c2668058355a05428581c582cb1496275901c0002008100e06, 0x8100e02018ec02000100c06000081c045f020000801450040002300185004]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 666115 1039728 autsM_0 autsA_0 autsB_12 specs_12 [] 9 9 511 63 158 36 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1039728 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_0 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 1564528) = true := by decide
private def ptags_13 : List Nat := [0x5e2b50005a2b500003b14b0005b04b, 0x526b50005e4b50005a4b5000524b50, 0x568b50005e6b50005a6b5000566b50, 0x526f50005a4f5000524f50005aab50, 0x569350005ed250005e925000566f50, 0x563058005ed350005ab350005e9350, 0x5e9058005e7058005e505800525058, 0x5ed258005e9258005ed158005ab158, 0x5ed358005ab358005e935800569358, 0x5a4d60005e2d60005a2d6000562d60, 0x568d60005e6d60005a6d60005e4d60, 0x525060005e3060005aad60005e8d60, 0x5ed260005e9260005ed160005ab160, 0x5ed360005ab360005e936000569360, 0x5e4f68005a4f68005e2f68005a2f68, 0x5ed168005ab168005e6f68005a6f68, 0x5e936800569368005ed268005e9268, 0x5a2f7000562f70005ed368005ab368, 0x5a6f70005e4f70005a4f70005e2f70, 0x563070005e8f7000568f70005e6f70, 0x5e5070005a5070005e3070005a3070, 0x5ab070005e9070005e7070005a7070, 0x5ed270005e9270005ed170005ab170, 0x5ed370005ab370005e937000569370, 0x5ed280005ed180005ed378005ed278, 0x4a102000421020003a102005ed380, 0x439020006a102000621020005a102, 0x6d90200065102000539020004b902, 0x521820004a182000421820003a182, 0x4b1820003b1820006a18200062182, 0x439820006b1820006318200053182, 0x6d98200065182000539820004b982, 0x652020005c2020004ba0200043a02, 0x5c30200053b0200043b020006da02, 0x3a10a0004c3820006db0200065302, 0x6210a0005a10a0004a10a0004210a, 0x4a90a0004290a0003a90a0006a10a, 0x6a90a0006290a0005a90a0005290a, 0x5c10a0004c10a0005390a0004b90a, 0x4a18a0004218a0006d90a0006510a, 0x4b98a0006a18a0006218a0005218a, 0x6d98a0006518a0005c18a0004c18a, 0x6da0a0006520a0004c20a0004ba0a, 0x6528a0004c28a0004ba8a00043a8a, 0x652120005c2120004c2120004c38a, 0x4c3920006529200053a920006da12, 0x4c31a0006da1a0006521a0004c21a, 0x4c3a20004c39a0006db1a0006531a, 0xff40004c3b20004c3aa00053b2a, 0x1104000010240000101c00001004, 0x1224000012140000111c00001114, 0x126c0000124c000012340000122c, 0x13340000132c0000132400001274, 0x135c00001354000013440000133c, 0x138400001374]
private def c_13_0 : List Nat := [0xd1ced0cf7c005ca391d2dbdc9fa54a2baf8e4caf0091a329dc008d934adb005ca391d2382b97a01d5facd2005c918e9b5f34ac971dd200d2d460005a5c60c05c, 0x3200667127cf00c8cb27ce005ca391d560d3afce93dbcf273271975923acaf00b836386eb70ecf00afd560d35ca391dc33347c276659ac1d219dce00cbcc7ccd, 0xb78a3616680e000306d6d451004241ba38005c91a3afcecf59ac1d3827777c51184241bd7ea719050c88180032383336b838006e9d050c8b851538003238b834, 0x636465c363003334b4340018326ad560130e901d039c8d5b50a87b252f77500027387c50001832901d6a03a3accf27777c2f50dc4138d77e5d51d593600e120f, 0x3650001832906a030e5006518bd70a1734d8645e5b8ea0722bd97b772f0e005e5bc0da64000e1832901d6ad5601350345e5b9faa290aa87b7343635745bd5000, 0xe0029a3ac5d642ba0730a29008e6d0a64005b6465299f720629006c8d066500a83f5164005e518b7313437b6357bd51005e0a17a07b436357bd51003234b4b8, 0xc8cc4f008ea02a65000e98915e5bc049614f181d9e62756a312ec8c9a8ca406200036231b7358e680a620064b63562006162c2610018326a90031d0ec9ca5029, 0x846c7d7e406c008b7813567b7e001617706c000c7012158b62001d21ab21000e9e312ec8c9a8ca4061000e9891185e5b4fc0496162a290b065219e312ecda840, 0x2c45ba03007c21a6643f24a22100a69e2564000e9891188a1d9e61313775c86d640a4d9461004f0e989118aba26121654d942a376cc8cb888a00a29026880062, 0x1e9032a28e68220bab6b5bb2287c3f407b8063571614890e00180e4f616a90b41d9e35038e680a0300184f61b40e901d9e356a0398914d940a8b6d062138a87e, 0x631c16148918001517844f00180e031e90a21d21d59b60d3286d7c881d00201fab210032035e5d6bb504316d1d000e031e903222ab5e5d6bb50b04316d180003, 0x1c226b705b09c0b98f964e4711b0c23b1100a0730b1c005e5db51800031e9032a20e185e5d6bb504312ec9bbca400e001d18031e90a2ab219b287c3f404f7b80, 0x7f6f2d1d00ce1d0f0f008b780f557a0f0068732b1d0042407c1100031ea290320e2a3711ab2122d5a56560d3289c6c626b84130e00031e900e37a22a3218a073, 0x5541bca55307721500110e5c031e32cecf9759480fc24c1c73851d0f00031e32970e4acecf595c0f1d8583120b17076f150f0033369b150015128b1200321614, 0x3761c5fbb04121e110b177f15b532976f4c369415002c6e6f3115008b7813557a11000e5c03110f6b041c158b7813557a0f00030e5c0f6b04121c110b177a7f, 0x41c125fbb15283fb569717d32162c6f0f000e5f5c031eb5323397b3484c4ac22c000e5f5c287c3f40bb28000e5f5c031e42bb2e3f9771483b4cc228000e5c0f, 0x30412150f0e5982177a7f63584443be0400030412151ea77f1f13d5d426000f0e5c031e464576bb045f59c066711515008826973d4a39c215000e5c030f76, 0x2b0f996db8336e9a0808000ec7270f000e0403c60e000304c50e0003c40400030403001e0e5c0f15046b76322b4497a7228e944c04000f0e5c264443bb5f0404, 0x55779148b682a906a060db1a8240500040374a1140c8ba80522b10500030415765c5e74a1ba4580140c8ba80522b1150074a105050046086b5c5eba15000304, 0x750da80c1500032024b10c000304150546086b5ca2ba755bc00c06208b980a493eae050003b19f2498493cad0c00767b5c6305babd5705000403765c7b154580, 0x5e568478140500054443767b805c1502a809230d6a322a6598944d02000304901e2a996d09090004035c0c902a1e66996d521b2209c3021a02000e88c71e00a2, 0x3f755115160ab1060110818c542586702f01000403b1528654671a19ae101000c130199519005a4934981a00047e7315000477715209007b760c0280a8230da0, 0xda0855d010004037da40a0a00040c150a8b737d065e389f10980f500600030cb1a0a4065e387210980f5015004d4b3ac210004240bf050003040c02767b0509, 0x903202a205761e6692499821abb1220a000403015c6b7632cf0f979248060004020c015ca36b05cf5985ac1d0d73787a550100040c02010575066b0f500a2923, 0x31e92669032a24998065e21abb122090001041c652a0b6d06000104120500010413178b020004020106a21e0566767b09523f800a5e57731487010004030106, 0xb11f09b532979d4c36940900060931979d4c359409000504036e9935090003a2901e320991060ab19921371806000104a2901e320991060b226dab37180a0004, 0xa7100037359d0e00018e680b0d000401065c5f090b228b070ab50d090004050d6e6d350d000e0104065f5cc725bb40a711440d000632979ddb330a0003065f5c, 0x10c06000403065c01a391cf0f3292974801000107010003221fb107000401090d1c065c0e080b8b8207590ab50100035cb1a959b510080800a3bb201f4543, 0x9103000306a30500030601ac0100025c030002050106036a8432919e985e5b31c09249020007012301000205075c756a84655e070006050403a3910f6e993607, 0x10302590100050403cf03000306]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 746529 1564528 autsM_0 autsA_2 autsB_13 specs_13 [] 8 8 255 63 160 32 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1564528 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_2 hmB_13 chk_13
private def autsB_14 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_14 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_14 : autsB_14.all (isAutWord 7 2072224) = true := by decide
private def ptags_14 : List Nat := [0x568710005e6710005e4710005e2710, 0x5e2910005e6810005e481000564810, 0x526910005e4910005a491000564910, 0x5eb210005e891000568910005e6910, 0x5e6618005e4618005e2618005e9310, 0x5e481800564818005e281800568618, 0x5e491800564918005e2918005e6818, 0x5eb218005ed118005ea918005e6918, 0x5e4520005e2520005eb418005e9318, 0x5a2920005e272000568520005e6520, 0x5e4920005a492000564920005e2920, 0x5ed120005ea920005e8920005e6920, 0x564628005e2628005e9320005eb220, 0x568628005e6628005e4628005a4628, 0x5e4828005a4828005e2828005a2828, 0x5a2730005e9328005eb228005e6828, 0x5eb230005e6730005e4730005e2730, 0x5eb438005ed138005e9330005ed230, 0x5ed348005ed248005eb248005ed148, 0xa9062010910620108906201005eb448, 0xa94620109146201089462010b906201, 0xac462010a446201094462010b946201, 0xb1882010a9882010a18820108988201, 0xac4a2010a44a2010944a2010b988201, 0x9ca22010ac4c2010a44c2010944c201, 0xb50830109c883010ace22010a4a2201, 0xb9ca3010b1ca301091ca3010b548301, 0x9ca230109c8e3010ac4e3010a44e301, 0xba0c4010920c4010ace23010a4a2301, 0x8a4e50109c904010b54c40109c8c401, 0xac525010ba4e5010b24e5010924e501, 0xace25010a4a250109ca25010b552501, 0xac526010b5506010ba506010b250601, 0x9ca26010b5526010b51260109c92601, 0x925070108a507010ace26010a4a2601, 0xac528010a45270109c907010ba50701, 0xa4a290109ca290109ca280109c92801, 0x240000000c000000040ace2901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xb4000000a40000009c00000094, 0xe4000000cc000000c4000000bc, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x224000001d4000001cc000001b4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x7940000078400000774000005e4, 0x89c00000894000007bc000007ac, 0x8ec000008dc000008c4000008a4, 0x9a400000994000009140000090c, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xaec00000adc00000ac400000ab4, 0xd0c00000cfc00000ce400000cd4, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xf0400000efc00000ef400000e64, 0xf3400000f2c00000f1c00000f0c, 0xf6400000f4c00000f4400000f3c, 0xf9c00000f8400000f7c00000f74, 0xfbc00000fac00000fa4]
private def c_14_0 : List Nat := [0x308004e412ec0800e52b400ca64062541c1b2c40400e53299126940640000512a88de2003219422b3002bd62b3588012ce5273b916f17922c00e5273b9cce777bc1e496001392c4e, 0x18cc4150a8004f022ec0d1089232c000c62cbc84ef0381c4425108198b06308854c48f002c1645600394ac4e292cde22080c111e6e24120010213986070400144ba13818018c61, 0x72a58a44e55ab15aae5a2c4908f2b05564f15983c169407800402238ac8005227194ae220abc4201500234f63a478012c4845ad1ca52272ad58ad573b8ac8f58040cc580895c2a48, 0x33864000f72938a4ab561c9e6f156bd042ae7b9c55eb07c3e4908d0c065241800074389324001ca4e4b14956ac56ab916b4589211e0f3916020f110874e2930e03c00b308040008b, 0x2492c9893188018c59799e176bd5f30584c476b15a42d0498cc03417801e62d16801087c1a0b400e5270612e98773bdcce707bcde29a094083e9c2ea3d3e30501a45e314aa845a1d, 0x603000c62cbcca478733a1d2ea75bb196cd6733da0d1179845ab332bd46a2a1c9108a8a2d9d88c0e15a181c00411742c242a8e40031250b5ec353d1f48034438d400351ca046a00, 0x3dca4e7739830e777a5dd09874ba9d6ec0caed7abe5fb2c189b66a759c9f67a81a0a1688be005e0706000c67316596f33c149d0cd74b39d4cf75b41d8d11793ca664328392694, 0xc8001ee5273b9cc1859840cc5873bbdd0e9753add8ed05865e68f1390404741301830004602d1e27019051c740389800e573060205873998225428139765f5e8997c5a5f8e0c619, 0x7dab9f8567ebf96ab65b86dfe900b85c00e55983de6f47b939f0ee77be9f8fd05a3c4e41011d04c060f0001ef30c3949cee78c08402259049de1f2ea3c601e342545c320ea50ce2c, 0x5ebbd2ee85f261d2bf7532c189b75b353aec6727d9ea068285a22f801781c0c0003dca4e733cc2ee757aad58ae5685c00e50c8402e660b8001ef37a3ddca4e7c061661e55ab1f2ad, 0x272ed7852580e4f6360c000162c0e1442e00062e8a4cb6613976bc4ba61369d4fa8142b330979610314890f60f002e820663018c225f310e01c00728301800733b89c0f0b9e17652, 0x2105c000b011ec16005d14996cc272ed78974c26d3a9f502841e170c1f8fe3f3dac020663018c22383103c00ba2932d984e5daf12e984da753ea050a8948a60c040c0631a06000ba, 0x220d9145510058287b0b9bc8620000c488452321d0c4d10001108923078000c5d138a45d1c8a436000794c3219000301eba2932d986a3f1fc7e0b2a8682c174122112460c801048d, 0xb878140006039745265b309cbb5e25d309b4ea7d400f0c8809ea352a98125d138a51a7b1e0f9003d129dc1200061381245050a0b80900078884531a1c120900039745265b30361e, 0x6613976bc4ba61369d4fa8142a35293c120e5329d500f0b95434160f9ed044722114d6631d8150605000306c3c2ea08521700231520f00030120e5d14996cc3c9f8fe3f2a8682c82, 0xd1ed05020b2cc2006332480e0a002e89cbb5e1b0aa2759840e802330180e034702800055d13976bc29104243636024000c5d138a4cb6603814051006c301e14c0c0a00062e8a4cb, 0x91b07c80300dc205112094ea090003012055d13976bc050f8c010811745224469cc780a000300aba272ed7809050f9006008408ba17148904a8d3b8f4120006015744e5daf0a40a, 0x591c8b06e1095cda04020000a0c69939c8af71ab95a0971029c20a00030241a0b208140055ab012005d0140a00062ec9cbc5eaf80ac06130c12c52f01400055d13976bc290241441, 0x27011e210330441c092c2b42aae57810000c02b4c9c0478acdbad44bb55bc986b37d32d770361b2da6db70040a360cc7474070000a0c118a4f60a00015a64e0526408974c01000d3, 0x8854120b0100c004e13974e8b30801804660380d1c0200014124e05174e810031980e921323c740b06a441600028309c4119828f66c0d2c8e45810874281038c0c3885048000ad3, 0x10000aca27008145d3a2cc20063301d24c91d320d8b22c008000502005e3020517412125c00c00040601406974c265349c4f02c02084780400045982416020580008aa59840cc58, 0x200938020000ae4040000808020002015e2036331d32020f110268a0a1c12e98]
private def chunks_14 : List Nat := c_14_0
private theorem chk_14 : checkSymLeaf 746529 2072224 autsM_0 autsA_2 autsB_14 specs_14 [] 9 9 511 63 97 39 ptags_14 chunks_14 = true := by decide +kernel
private theorem solve_14 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 2072224 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_14 hmM_0 hmA_2 hmB_14 chk_14
private def autsB_15 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6]]
private def specs_15 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_15 : autsB_15.all (isAutWord 7 129456) = true := by decide
private def ptags_15 : List Nat := [0x5e2b500005c0630003c0630005a04b, 0x5e4b50005a4b5000564b5000524b50, 0x5ab250005a9250005aab50005a8b50, 0x5a4d60005ab258005a9258005ab350, 0x5a6d6000566d6000526d60005e4d60, 0x5a4e60005e2e60005aad60005a8d60, 0x5ab260005a926000566e60005e4e60, 0x524f68005e2f68005ab360005a9360, 0x5aaf68005a8f68005e4f6800564f68, 0x5ab368005a9368005ab268005a9268, 0x5a50700056507000525070005e3070, 0x5ab270005a9270005ab070005a9070, 0x525078005e3078005ab370005a9370, 0x5a9078005e5078005a507800565078, 0x5a9378005ab278005a9278005ab078, 0x5a9380005ab280005a9280005ab378, 0x529020004a90200042902005ab380, 0x431020006a902000629020005a902, 0x639020006b102000631020005b102, 0x6a18200062182000421820004c102, 0x631820005b1820005318200043182, 0x42a020005d1820004c1820006b182, 0x6aa0200062a020005aa0200052a02, 0x6d2820005d2820006ca820004c202, 0x6d3020005d3020004c3020006da82, 0x4a90a0004290a0005d3820004c382, 0x6a90a0006290a0005a90a0005290a, 0x6b10a0006310a0005b10a0004310a, 0x6a18a0006218a0005a18a0004218a, 0x6b18a0006318a0005b18a0005318a, 0x6aa0a0005aa0a00052a0a00042a0a, 0x43a920006dd0a0006da8a0005d28a, 0x6da920006d2920005d29200063a92, 0x4c3920006db120006d31200063b12, 0x5d21a00063a1a00043a1a0005d392, 0x6d31a0004c31a0006da1a0006d21a, 0x5d39a0004c39a0006e31a0006db1a, 0x6e2a20005d2a20004c2a20006dd1a, 0x5d3aa0004c3aa0006dd220005d3a2, 0x6dd320005d3b20004c3b20006dd2a, 0x10140000100400000ffc00000ff4, 0x10440000102c000010240000101c, 0x11140000110c0000110400001054, 0x11540000113c0000112c00001124, 0x11940000118c0000117400001164, 0x1324000012440000123c00001224, 0x1564000015540000154c00001544, 0x15a400001594000015840000157c, 0x18ac000018940000187c00001764, 0x198c00001984000018d4000018c4, 0x19d4000019bc000019b4000019a4, 0x1a1400001a04000019ec000019e4, 0x243c0000242c0000242400002314, 0x245400002444]
private def c_15_0 : List Nat := [0x854cb7b5b633299fd1007c5c9e9f0004d19e0085d79e40419f8500853e3f9fd7004c89654c000c0d656500d26689001b1d1e00881c1d001d1e891c001b1c891b, 0x6da0022d93302295074085000a1020200557808d9004a6f07d800466b074b00c7424804040022375578040400d89e4b55111100707811d800252694d700aa1e, 0xb8b9c1d46c08db006c331f786c006c7c176c0055475c17d400331f5555001e4cc7c8c985ca50d84b963d3cda5f2e06a0d42dd3595000d47dd4005fd25f005a7b, 0x3c3d9ddd001e4c11c7c8c904ca504f730750001e4c1104c7c8c9ca4bd8503231dadca0387a59055000dc353f4267d8db1c88dc00486ddb881c4bd839dc00aa, 0x302b486de30c4b0e4f387523e400486dd8e300dc215376e1e200466b0ae1003b3a9de000cad84bdd07de9ddca02d7a5905df003a3896a032dcdade004f730707, 0x486d060e7d22003f2b4a580c224e2200372279952200923e3fa0950026259579005879d85800dce4e33f4a0c0d0a5d6a1a5d00486de30c4b0e2e4f387523e300, 0x3f486d0622000c0d0a256f25003f41622500dc1d88226b6f3f2e486d7306d96a25581f9d38235275052200809c3a5800589325269425001327945800dc5d9d22, 0xd84b50073c5d13941269440512005ddc6e49065d005f6a065d003cde3c002827945000aa1e4cc7c8c9d71150df4248e0e29d3420a05222d22500dc1d227b254a, 0x143cdc5349130d00455a132b533c00881e22e16e7613140048881e3b3a365f4a220d6e76130d000d0a4d566f77140d00ca4b073b30da2500aa1e25b14e719388, 0xb5b7aeb6afb01e4cc7c8c9d1120dd71104cad84b07302fdadca038597a050400424804e0466be29d3420755209040012aa1e4cc7c8c9b1b29388b350b425480d, 0x9ebdc489bfc56508c6464a360800c042670808000d1b10aab807d49e896510001baaabadb8b9a2afa4b0a7b1a810a94f181000c1851b0d00aab8b96c0700aaac, 0x912a16597a826ad3d6d51300c1aa9c13147197182a13009caab81f9015828616178e18002b13711400331f79923e3fa01300a9711200100daab8bac207d4bcc3, 0xbfc03b3a9c1b001e4c581f0e9d38a0222ed27352231400dd0f0e7f9e5ecdcecfd06064380e0004a2a4b9c107d4db08a79e676da889e03b3a3612651f4a5413a0, 0xc9ca4bd839dacbccdd6a7e1a9e684361ce0ccf10d0051000464a382e524f23100008104c0d209e555c47190d00a1207c741f20000d29197020000dbb0281bcbe, 0xc4f5b243b766706060042883b1c461900819b3d14001e4cc7c8c9cacbccd9d8da14111b0d1fe0dd9d963832a03f41108f0f10000f0673d22827570f00c7c8, 0x10393ba014383e40a71fa80e068f0b2d597a050500730f24760b001e4ca9110b592f7306265306001e4cc7c8c9cad20b050c7a0b00dc1d1946063d3b2f31960c, 0xa79e676da8891265465b302f2c9a54170bdc97348615908c1f16840500a0873416918c1f15830b001e4c4bc7c8cac9060004a2a4131e4c85c7c8c9cad8d9cbcc, 0x60005060e1e4c85299f331b0f050058803b0f00b9c1db083367e00e000504a2a406b9c1dba73329a89812302f0c06009a99290c0004a2a40506b9c107d4db08, 0x159182161100a0182b1000464a3b3a369d0f486d1fd90f009c9d330f00d201669e01000504a2a41e4c8506a7a80e0d4248e0371f55789e06004ea90e001e1b0f, 0x19e655b302f2c9a0c54170bdc97348615908c1f168401000504a2a406b9c107d408a7019e4248a865e03b3a37360e0f1f54102a97112b1791871606009a8d2b, 0xa2a4a6a7a80e0d424801466b0708a0092933659f010063d209004842dc2b085a0a08007b723521510800342a7a590907000504a2a4a6a7a80e0d4842061e07d4, 0x3a7060004060103030001070700a1a3a50700010602020001b806000501302f9905000501048b050004d75093050001a104000601b9040100811e0400060504, 0x20501048a01000502a90200060203a802000207]
private def chunks_15 : List Nat := c_15_0
private theorem chk_15 : checkSymLeaf 1581345 129456 autsM_0 autsA_1 autsB_15 specs_15 [] 8 8 255 63 141 38 ptags_15 chunks_15 = true := by decide +kernel
private theorem solve_15 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 129456 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_15 hmM_0 hmA_1 hmB_15 chk_15
private def autsB_16 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5]]
private def specs_16 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private theorem hmB_16 : autsB_16.all (isAutWord 7 642976) = true := by decide
private def ptags_16 : List Nat := [0x5e2810005aa710005e4710005e2710, 0x5aa910005e4910005e2910005e4810, 0x5a261800569310005eb210005ab210, 0x5aa6180056861800566618005e2618, 0x5e4818005e2818005a2818005ea618, 0x5a4918005e2918005a2918005ea818, 0x5aa9180056891800566918005e4918, 0x569318005eb218005ab218005ea918, 0x566520005a4520005e2520005a2520, 0x5e2720005a2720005ea520005aa520, 0x5aa920005a4920005ea720005aa720, 0x569320005eb220005ab220005ea920, 0x526628005a4628005e2628005a2628, 0x5ea628005aa6280056862800566628, 0x5e4828005a4828005e2828005a2828, 0x5ab228005ea828005aa82800568828, 0x5e2730005a273000569328005eb228, 0x5ab230005ea730005aa730005e4730, 0x5eb238005ab23800569330005eb230, 0x569340005eb240005ab24000569338, 0x890620100569348005eb248005ab248, 0x89462010b1062010a90620109106201, 0xb9462010b1462010a94620109146201, 0xa48620109c862010ac4620109446201, 0x94482010b9882010a98820109188201, 0xac4c2010944c2010ac4a2010944a201, 0xbda82010bda62010a4a220109ca2201, 0xb9ca3010b1ca3010a9ca301091ca301, 0xa4a230109ca23010944e3010bd8a301, 0xaa0c4010920c4010bda83010bda6301, 0x9ca24010bd8c4010ba0c4010b20c401, 0xaa4e5010924e5010bda84010bda6401, 0xbd8e5010ac4e5010ba4e5010b24e501, 0xbd925010bd125010a49250109c92501, 0xbda85010bda65010a4a250109ca2501, 0xba506010b2506010aa5060109250601, 0x9ca26010a49260109c926010a490601, 0x92507010bda86010bda66010a4a2601, 0xbd927010ac507010ba507010aa50701, 0xbda87010bda67010a4a270109ca2701, 0xbda68010a4a280109ca28010ac52801, 0x40bda89010bda69010bda8801, 0x540000003c000000240000000c, 0x13c000001240000011400000064, 0x33400000174000001640000014c, 0x794000007840000077400000554, 0xdd400000bb400000994000007a4]
private def c_16_0 : List Nat := [0xbf0040418c8b42be006609696a0bbd00b6b4b4006c49b4004894954a4900484996974a48006809696a0b6c00a8b4546b0009696a0b0a00090a09000a6b6c0b0a, 0x920e0037c099c18b8c42c100383f90c1004851c08c418653928535c0004842368b93415385c00051a6a75351004c9fa0004b9fa04d9f00b5bfbf00bdbe898a42, 0x1f735f60114ea80b90a913aabb9b6766adabac0800480f1b930f00489a829f806e51088d1f3c5908001a5a6e084b9c08004e4fa4a5504e00100e751a00480e1a, 0x96974a0f0048a0c1806e510e1a8d1f114e08739009a813a9b9bb9baab8b766adabac0800a0c16e80511a1f10486108575b2359080048084c806e510e0f1a8d, 0x2300b66c1b00a048080f1b3823994e778d358c3e798f2b08004e48363d9135004851c0402385539386362300514835429287532300806e510e11751ca6a7531b, 0xb12e002f2e7d7e302b00084e2345778d362b23004b424c8b403e892b312b004132894c003d8c41328a4b00403e8a2b313d00798f2b2b00b667680936009a823f, 0x3f263a8e309b272c218136007d7e303000081b23a0822f8c8b422f0025317b79283e399b2f000823782b2e41324c8a42230082454461b3ba025c0d5458afb0b2, 0x24aeb5bb04133a5c0400be081b23903609622624892fa8542400081b2390262bbe42248a7c2f24003f268e302ca6a7532600be081b2390a0696a0b622b64652f, 0x2b23001ba001021f15137374202400a8a9aaabac139bad13005c02696a0b622b551e7576200200aebabb01135c010082a0081b0480512e452b8d784e23002390, 0x1b0800a0081b042324909a4432830400802426bd223a2e9b783021272c8124004ea2a3502e00a8542600b5bb3a2400a0081b046e822390012402661f15097855, 0x94954a2f0004be087f8223512608006bbf2621260024370f79473e992600bf1b8e313e7924008c8b42230004be7f516d08903f8e990f46376f81180800bf3832, 0x9696a0b3300bf493247823300bf08042f51339a823a2e8e4932310f2f006bbf2180331b8e312e79393300bf48470f3194954a33006bbf217f983b793133b66c, 0x338e2e2f903a098c8b9697340900bf040880338e4e982e1b2f3a82880109715b6f15035a09000c185d737409205a09009d9e4d36002f0849330f466f100c5aae, 0xafb01300bf6b2f1b881809080444b3ba36b26eb11c710dafb03300bf040951987f323c901b00040951987f9a823c1800bf080480331b36093244820900bf0880, 0x804e35238d773d0400b40101006b18040951982f081b8833900113286305696a0b5a1c6f43277b01006bbf1b183390012f88040951984e08b336b26eb11c7113, 0x1b4521d1a700f441100015a5623252d30080004a008105a0400b4090b0f4411701000b4bf3146106f0b00a036090001be087f6d7019080023260800b44899, 0xbf0a0422327a0f3a312e05a1990b465e6f811604006bb4bf0104320f227a6348528d3c0561592b14561a050001480452088d0e1d11104e751a9b1c1e8f731204, 0xe0d0f155c71071e550700b48b8c097a2a84439697340f00b444701f0d7374200d006bb4bf213139790e00bf6b8e2e052321240b006bb4bf22323a7a05006bb4, 0xb2c810d0508230e03701e02720c128f0200b40c0c0001715b6f1d5a6e030300011d0e006b270d006bbf210b00012d0900010a04622b8e4e2e050b5a80a00998, 0x401025c01000205020002bb020003060101000117010002ae060003020404000106040002bc03000a04620709300b2c810d29022e9b02000a0462070930]
private def chunks_16 : List Nat := c_16_0
private theorem chk_16 : checkSymLeaf 746529 642976 autsM_0 autsA_2 autsB_16 specs_16 [] 8 8 255 63 125 29 ptags_16 chunks_16 = true := by decide +kernel
private theorem solve_16 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 642976 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_16 hmM_0 hmA_2 hmB_16 chk_16
private def autsB_17 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_17 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_17 : autsB_17.all (isAutWord 7 260256) = true := by decide
private def ptags_17 : List Nat := [0x5e6710005e4710005e27101003518b, 0x5e2910005e6810005e4810005e2810, 0x526910005e4910005a491000564910, 0x5e2618005a9310005ab210005e6910, 0x5aa618005a861800526618005a4618, 0x5a4918005aa81800564818005e2818, 0x5ab218005aa918005a8918005e4918, 0x5a8520005a4520005e2520005a9318, 0x5e6720005e472000564720005e2720, 0x5a6920005e4920005a4920005e2920, 0x564628005e2628005aa920005a8920, 0x5e2828005aa628005a862800526628, 0x5a8828005a6828005a482800564828, 0x5e2730005a9328005ab228005aa828, 0x5aa730005a8730005e473000564730, 0x910620108906201005a9348005ab238, 0xb146201091462010b9062010b106201, 0xb188201091882010b4462010b946201, 0xbd8c2010bd8a2010b44a2010b988201, 0xad222010ace22010a4a220109ca2201, 0x99ca301091ca3010bd483010acc8301, 0xbd8a3010bd4a3010bd0a3010b9ca301, 0xad223010ace23010a4a230109ca2301, 0xaa0c40109a0c4010920c4010bd68301, 0xbd5040109c904010bd8c4010ba0c401, 0xba4e50109a4e5010bd684010bd90401, 0xbd525010bd125010bd4e5010bd0e501, 0xace25010a4a250109ca25010bd92501, 0xba50601092506010bd685010ad22501, 0x9c926010bd506010bd1060109c90601, 0xbd926010bd526010bd126010a492601, 0xb25070109a50701092507010bd68601, 0x9c927010bd9070109c907010ba50701, 0x9ca29010bd928010ace270109ca2701, 0x40bd689010ace29010a4a2901, 0x3c00000034000000240000000c, 0x94000000840000006c00000054, 0x774000005540000033400000114, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xbc400000bb400000a5400000a44, 0xc1400000c0400000bec00000bd4, 0xddc00000dd400000c2c00000c1c, 0xe0c00000df400000dec00000de4, 0xe5c00000e4c00000e3c00000e24, 0xefc00000ef400000eec00000e64]
private def c_17_0 : List Nat := [0x385530003f1e2b30612b00a8a9aa4a00464a46004a1c5c5b1d4a00595a1d4a004a0f0f000f376f71360f006e70360f008c0f504e0e0e004f4d0e8c008c963f3f, 0xa2618410a007c6d2f5b0007047f0c4e0306825a008b7a6b596d581b525d2a134859002e627c202a665900504d07040d7f50000b03067e50003f617425380010, 0x5a50592c0003a214001510380a003f0e0f4aa7a68d8ea590a49192932b30381545552150595a4f4d03067e096c7b5b0a53362c585e1a265d48140600940a0a00, 0x80651b29268b790d322d782900040d673200040e46075a508b1b6d80371f3217544875600101003f0e0f4aa7a646a5a4069a9b9c9d9e9fa0a12b0a5545144d38, 0x5a50016b0100641780651a1b268b73790d3178722d0d003f0e46060f4aa7a6a5a42b0a45559a9b9c9d9e9fa0a1144d0485863d5d561c43402322662c3a016417, 0x137903002a52512824843a0323470300681d1c0e46741545570d181a8b7a5913482a5128247f8407034d0d007c5b137d0d0045554d041d543d472322521c430d, 0x559a9b9c9d9e9fa0a1144d04858629013a382c5023034001001d0e0f2b46680d1045036d144d11046b543703004d4e045a0c7f67873311001d1c181a8b034811, 0x60f4aa7a6a5a42b0a45559a9b9c9d9e9fa0a1144d048586382c075a50237f7a6b8b47402e37397c542a2860635f16125d03003f0e46060f4aa7a6a5a42b0a45, 0x1003f0e460f4aa7a6a506a49a2b9b9c9d9e9fa0a10a4555144d0486853d014144033a4723221f66524320720764163573802601005a506b07003f0e01444146, 0xe040001ab020001990201003f970221251e680200b695ac039804024249100200a30502810200b308959842491004003fb8afb2b0b103003f0e0f468d8e018f, 0x2111000f05ae10000201ad0f0007550e0007450d00060a072b07000805b80a000201b7080006078f060004020f0700053f068e0600053f8d0600020446050002, 0x3000201030200abb588894d4e0c0300030102b40200100f0508030300024d1800024f1700025a1600060704591400025013000661120007051006300600103f, 0x909000227090003080800067408000312050001030300050a1503000d0e11121314161718030108093e0c010006075b0c00076c0900067b0800018a01000209, 0x6770a00067d09000769080007720500051104000104010007044b04000102020006044c02000108020100020b0200090140010008010a010002190a000508, 0x2093c01000104038301000601053401000803060600067606000a04070700076a07000902012f0a00080909000502012e08000201030405082f090a3b358305, 0x701]
private def chunks_17 : List Nat := c_17_0
private theorem chk_17 : checkSymLeaf 746529 260256 autsM_0 autsA_2 autsB_17 specs_17 [] 8 8 255 63 111 55 ptags_17 chunks_17 = true := by decide +kernel
private theorem solve_17 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 260256 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_17 hmM_0 hmA_2 hmB_17 chk_17
private def autsB_18 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6],[1,0,2,3,4,5,6],[1,0,3,2,5,4,6]]
private def specs_18 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3)]
private theorem hmB_18 : autsB_18.all (isAutWord 7 515808) = true := by decide
private def ptags_18 : List Nat := [0x564b50005e2b50005a2b5000562b50, 0x5ab15000526b50005e4b50005a4b50, 0x562d60005e9358005ab258005ab158, 0x5e4d60005a4d6000564d60005a2d60, 0x562e6000568d60005a6d6000526d60, 0x5e4e60005a4e6000564e60005a2e60, 0x5ab26000568e60005a6e6000526e60, 0x564f68005a2f6800562f68005e9360, 0x5ab168005e8f68005e6f68005a4f68, 0x5a307000563070005e9368005ab268, 0x5e7070005e5070005a507000565070, 0x5a307800563078005ab170005e9070, 0x5e9378005ab178005e9078005e3078, 0x3a902005e9380005ab280005ab180, 0x6a902000629020005a90200042902, 0x6b102000631020005b1020003b102, 0x621820005a182000421820003a182, 0x6b182000631820005b1820006a182, 0x6aa0200062a020005aa0200065182, 0x543820004c38200043a820005ca02, 0x6290a0005a90a0004290a0003a90a, 0x6310a0005b10a0003b10a0006a90a, 0x5218a0004218a0003a18a0006b10a, 0x5b18a0006a18a0006218a0005a18a, 0x5aa0a0006518a0006b18a0006318a, 0x6e30a0005ca0a0006aa0a00062a0a, 0x43b1200043a920005438a0004c38a, 0x4ba1a00043a1a000543920004c392, 0x4bb1a0006521a0005ca1a00053a1a, 0x43aa20005439a0004c39a00053b1a, 0x4c3aa0004c3a2000542a20004c2a2, 0xff4000543b20004c3b2000543aa, 0x101c000010140000100400000ffc, 0x1044000010340000102c00001024, 0x10740000105c000010540000104c, 0x1104000010b4000010ac00001094, 0x113c000011340000112c00001114, 0x11640000115c0000115400001144, 0x155c000015540000154400001324, 0x19840000188c0000188400001764, 0x19ac000019a4000019940000198c, 0x19e4000019d4000019bc000019b4, 0x254c0000253c0000253400002424]
private def c_18_0 : List Nat := [0x553c9e9f00a0039e006e6d1d83008081839d9e859f81009d563d654b02af009d563d583f02ae009d563d7e7f6c37486210ad009d563d405903620048620348, 0x6aa069a2a4a54f50072c00ad9d9c9b563d5d602e3629aeaf33531c2161440223009d563daaabac811c6e6d83629f1b7a32347579112374452c1c005f450645, 0xb004c660323007a5c320b550b002520235364142e6e131b731400200e5323005e44021c00ad9d9c9b563d23090143462e3629af5eae33213a1c0a000a092c09, 0x70b000a9d563d09020b10009d9c9b563d251444472e64333b0b0e57367e7f374862100b009d563daaabac816c6e6d362a1d1a57627967137537740b2d452322, 0xa3a6a7ad0a251c2e1061360b083e4a0e336e6d54131a634da9a8070800ad0a251061369d3d561c2eaaabaca1a3a6a79c9b0b013e4a0e336e6d54131a63494da8, 0x4346271400a01c61281400090a25140b10530e52390510000910052c52020e572f9a38100039aa0e4e572f10004447280b005d60270a009d3d569caaaba19bac, 0x251510002d43080a100f2f2165156d1a127215005239042f00080a141d102e2765462130580f5239042d00615e282c0058543022009a381d000810a014250a01, 0x410902603f350f0008805a41aaabac990f6d83129f701a10024b216b31405906060008990f6d8012701a41839f65216b313068409e10000810080010141d222c, 0x6b8e868d888c8b1400805a41614702100008805a41060f356147020600805a414660010f0008805a4199060f5422217c7d786b3403060023183c55030300805a, 0x8789070008805a41aaabaca1a3a6a799062510351409013e0e6e6d1371631b194da9a8070600080625103580415a1c828499570e6e6d13711b1964707b208f2a, 0x927677aaab2607ac454898030831959703002b7e7f3708006d6e1107000880415a828406ad078a0e250f29435d0106000880828406078aad5a411c102a0e0085, 0x1f652e43425b0404000306909192767794079698070003080e01270100a04660010100a0435d010e0003069d9c819b919276779407969808000680996f415a91, 0x9090007040a0a008180615e280a000401240700900404009104040003920793040008030a092c011d22071f0d652e04176d121a7201000803060a092c011d07, 0x16010002096402000209530300010c6e0100020101000903010764532e1b137301000204011e02000c080a51380202000708030b08000104099a0c1e530c000a, 0x201080a050100010642010001065b0200010302]
private def chunks_18 : List Nat := c_18_0
private theorem chk_18 : checkSymLeaf 1581345 515808 autsM_0 autsA_1 autsB_18 specs_18 [] 8 8 255 63 83 36 ptags_18 chunks_18 = true := by decide +kernel
private theorem solve_18 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 515808 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_18 hmM_0 hmA_1 hmB_18 chk_18
private def autsB_19 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,1,3,2,5,4,6]]
private def specs_19 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3)]
private theorem hmB_19 : autsB_19.all (isAutWord 7 506784) = true := by decide
private def ptags_19 : List Nat := [0x5a8b5000568b5000526b500003c063, 0x5e9350005a935000569350005e8b50, 0x566e60005e6d60005a6d6000566d60, 0x5a936000569360005e6e60005a6e60, 0x5e6f68005a6f6800566f68005e9360, 0x5e3070005e9368005a936800569368, 0x5e7070005a707000567070005e5070, 0x5e3078005e9370005a937000569370, 0x5e7078005a707800567078005e5078, 0x5e9378005a937800569378005e9078, 0x4a902005e9380005a938000569380, 0x6a902000629020005a90200052902, 0x631020005b102000531020004b102, 0x5a182000521820004a1820006b102, 0x531820004b1820006a18200062182, 0x4aa020006b182000631820005b182, 0x6aa0200062a020005aa0200052a02, 0x5290a0006e5820006db020006da02, 0x4b10a0006a90a0006290a0005a90a, 0x6b10a0006310a0005b10a0005310a, 0x6218a0005a18a0005218a0006590a, 0x5b18a0005318a0004b18a0006a18a, 0x5aa0a00052a0a0006b18a0006318a, 0x65a8a0006e20a0006aa0a00062a0a, 0x542a20006e59a0006e59200053b12, 0x6e5b20004c3b20006e5aa0006e5a2, 0x2424000017640000132400000ff4, 0x2534000024540000244c0000242c, 0x254c0000253c]
private def c_19_0 : List Nat := [0xd8540021e429370e2c73aaa148803a78fe52000a962f8c780775b87105c81001e408e21001887e1c43806333872041c0700c180060e22386, 0xab7c584c4e4516004410f2149b872ac1a8402586621436a1500542658a37683dc58b00df44b002c61069d4040800e233eb32870e44a58047, 0x28c25852c00307100601190b410924ba4832a013275198880043c3906f4808918e29830200811043dbd22a165d0021cb621a040021f49b87, 0x714c19500080889ac8d0c673818c000a6b25f28207000410200a552bd0080060e2010180456c82a5b18a26be5040200307100601190b410b, 0x41844d642454024ba483120040714586e214001089ac858e7554296000a6b2a8e420a00083089ac85072700615138858e7554287000a6b2, 0x183b6101c00c139440e10001010c1db0c1394e089ac9ad00a200020c043b6113590d36d278412001061135907125718c1700a309614380, 0x1e200080cd83000e0480915a0da31020008b7061dd08200080e0485b8288d42b80c500101c090b704e241224044bc144800e444000e19607, 0x21c3662489e830600307022116628142800425fda0a14009041c3037b18905cd68a0800084860fb0184b180903002015704004027824006, 0x604482080400502f80800a06c83000c08746040030c1c985001c085480c180]
private def chunks_19 : List Nat := c_19_0
private theorem chk_19 : checkSymLeaf 1581345 506784 autsM_0 autsA_1 autsB_19 specs_19 [] 7 7 127 63 59 18 ptags_19 chunks_19 = true := by decide +kernel
private theorem solve_19 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 506784 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_19 hmM_0 hmA_1 hmB_19 chk_19
private def autsB_20 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_20 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_20 : autsB_20.all (isAutWord 7 1029792) = true := by decide
private def ptags_20 : List Nat := [0x5e2810005e6710005e4710005e2710, 0x5e4910005e2910005e6810005e4810, 0x5e2618005e9310005eb210005e6910, 0x5e4818005e2818005e6618005e4618, 0x5e4918005e2918005e8818005e6818, 0x5eb418005e9318005eb218005e6918, 0x5e2720005e6520005e4520005e2520, 0x5e2628005e6920005e4920005e2920, 0x5e6828005e4828005e2828005e4628, 0x5e4730005e2730005e9328005eb228, 0x5eb238005e9330005eb230005e6730, 0x5eb440005e9340005eb240005e9338, 0xb90620108906201005e9348005eb248, 0xac462010a4462010b94620108946201, 0xac4c2010ac4a2010b98820108988201, 0x9c883010ace22010a4a220109ca2201, 0x9c8e3010ac4e3010944e3010b9ca301, 0xba0c4010ace23010a4a230109ca2301, 0x9ca25010ac525010ba4e50109c90401, 0xac526010ba506010ace25010a4a2501, 0xace26010a4a260109ca260109c92601, 0x9c907010ac507010a4507010ba50701, 0x9c928010a4a270109ca270109c92701, 0x9ca29010ace28010a4a280109ca2801, 0xc000000040ace29010a4a2901, 0x554000001140000003400000024, 0x994000007740000056c00000564, 0xdd400000bb4]
private def c_20_0 : List Nat := [0x593dd121e72f575cb002f604afc61e480458c5cb8094b1b16e10e3f2ce719c301c5d271d4b90074d06f101be7a8194a9abe00080fbb797ef, 0x21be3e722cec1c5b6c8005129b17c6a67ba243ce56b4b478058ad554523a229014a9ab560138c84b004a6d0cbac503295356a0036865f1ca, 0x419da8d003e7badf9d9b53268010c667469d472a914a691ce486e49201326a622033b36a648006d2940f20355a7b56d68f00d8796512a7ba, 0x804000d1e4319d32488b14b2c780c18591200e9a0f419b5b957c4be4ca3c06822d508c563c00f24e9a0d2f8f20ccaaf321223400f343558c, 0xda042550201ebe163400d1ed883a1c4c61256c5550180083a1ed869729c4b472a3a88e003db0d204cee7664000f6c349313c531102000a9f, 0x1a29f8910081d9040066e2434410003338d14fda8495542864574780180468a7e081da093d3ab1ca8200d6f0700183453f0608286b01006c, 0xb810063c9943810600084940400c023453f079904f0a1915d0200663c99480726345087e2414107990480a1ae07003068a22ed2830030807, 0x9902800808100078c200ce0c180663c1030008e900400603ce35a8a7ee05b7303c14109202a0560802a1c850110a006671a29f8f1220286, 0x40c0810014184ca0c003]
private def chunks_20 : List Nat := c_20_0
private theorem chk_20 : checkSymLeaf 666115 1029792 autsM_0 autsA_0 autsB_20 specs_20 [] 7 7 127 63 54 21 ptags_20 chunks_20 = true := by decide +kernel
private theorem solve_20 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1029792 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_20 hmM_0 hmA_0 hmB_20 chk_20
private def autsB_21 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6]]
private def specs_21 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_21 : autsB_21.all (isAutWord 7 1817504) = true := by decide
private def ptags_21 : List Nat := [0x5eb350005ed250005eb250005e2b50, 0x5ed260005eb260005e2e60005ed350, 0x5e3078005e2f68005ed360005eb360, 0x5ed378005eb378005ed278005eb278, 0x5ed380005eb380005ed280005eb280, 0x6b1020003b1020006a9020003a902, 0x65b820004c3820006aa020006b182, 0x6aa0a0006b18a0006b10a0006a90a, 0x65baa0004c3aa00065b920004c392, 0x13240000110400065bb20004c3b2, 0x1a9c000019840000176400001544, 0x1af400001ae400001acc00001ab4, 0x1e1400001dfc00001de400001dcc, 0x1e3c00001e2c]
private def c_21_0 : List Nat := [0x884027a29a830c0642aec0c1b73bb4bf5103004760184030d8c2df100cb10c011b0c270200415c10068c2d964059a19a, 0x18c1e338d90500614c40f9070051924661801654d4986003145002ac461e0450045d508508059830500484a2621001c8, 0x184083041002ac3003082005116100144746003104005]
private def chunks_21 : List Nat := c_21_0
private theorem chk_21 : checkSymLeaf 1581345 1817504 autsM_0 autsA_1 autsB_21 specs_21 [] 6 6 63 63 25 13 ptags_21 chunks_21 = true := by decide +kernel
private theorem solve_21 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1817504 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_21 hmM_0 hmA_1 hmB_21 chk_21

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
