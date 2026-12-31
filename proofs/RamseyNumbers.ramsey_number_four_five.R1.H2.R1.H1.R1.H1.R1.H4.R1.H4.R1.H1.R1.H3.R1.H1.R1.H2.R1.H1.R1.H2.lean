import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 666115) = true := by decide
private def autsA_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[0,1,3,2,5,4,6],[0,1,3,5,2,6,4],[0,1,4,2,6,3,5],[0,1,4,6,2,5,3],[0,1,5,3,6,2,4],[0,1,5,6,3,4,2],[0,1,6,4,5,2,3],[0,1,6,5,4,3,2],[1,0,2,3,4,5,6],[1,0,2,4,3,6,5],[1,0,3,2,5,4,6],[1,0,3,5,2,6,4],[1,0,4,2,6,3,5],[1,0,4,6,2,5,3],[1,0,5,3,6,2,4],[1,0,5,6,3,4,2],[1,0,6,4,5,2,3],[1,0,6,5,4,3,2]]
private theorem hmA_2 : autsA_2.all (isAutWord 7 1581345) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 1685152) = true := by decide
private def ptags_0 : List Nat := [0x1000f18b000730630007624b0007904b, 0x4d8710004d47101000f38b1400f28b, 0x5da7100051a710004da71000518710, 0x5e2710005de710005dc7100051c710, 0x5a671000526710005e471000564710, 0x4d6810005ea710005a871000568710, 0x5e2810004da810004d8810005d6810, 0x5a681000526810005e481000564810, 0x5ec810005ea810005a881000568810, 0x55c910004da91000518910004d8910, 0x5e491000564910005e2910005a2910, 0x5a891000568910005a691000526910, 0x5eab1000526b1000526a10005ea910, 0x5eac1000568c1000526c100051ac10, 0x560e100051ee1000568d1000526d10, 0x52701000568f1000526f1000526e10, 0x4d4618005a9310005eb210005ed110, 0x45a61800458618004d661800456618, 0x55c618004dc6180049c6180045c618, 0x5e461800564618005e2618005a2618, 0x5a861800568618005a661800526618, 0x496818004d4818005ec618005ea618, 0x49a818004d881800498818004d6818, 0x5e2818005a2818004dc8180049c818, 0x5a681800526818005e481800564818, 0x5ec818005ea818005a881800568818, 0x458918005169180045691800494918, 0x51c918004dc9180045c9180045a918, 0x564918005e2918005a29180051e918, 0x568918005a691800526918005e4918, 0x564a1800456a18005ea918005a8918, 0x564b18004a0b1800568a1800526a18, 0x51ac180045ac1800568b1800526b18, 0x568c1800526c1800564c1800460c18, 0x49ee1800568d1800526d1800564d18, 0x568e1800526e1800564e1800460e18, 0x5270180056501800526f1800564f18, 0x554520005a9318005eb218005ed118, 0x59e5200059c5200049c52000498520, 0x5e452000564520005e2520005a2520, 0x5a852000568520005a652000526520, 0x45a7200045872000456720005ea520, 0x564720005e2720005a27200045c720, 0x568720005a672000526720005e4720, 0x4d492000494920005ea720005a8720, 0x458920005169200045692000514920, 0x5a2920005609200045c9200045a920, 0x526920005e492000564920005e2920, 0x556a20005a892000568920005a6920, 0x5a2b20004e0b20005a6a20005a2a20, 0x5a6c20005a2c200045ac20005a6b20, 0x5a8d20005a6d20005a2d20005a8c20, 0x5a8e20005a6e20005a2e200059ee20, 0x5eb220005ed120005a6f20005a2f20, 0x49c6280049862800556628005a9320, 0x564628005e2628005a26280059c628, 0x568628005a662800526628005e4628, 0x496828005ec628005ea628005a8628, 0x49c8280049a8280059882800498828, 0x5a6828005e4828005e2828005a2828, 0x5ec828005ea828005a882800568828, 0x560c2800568b2800564b2800564a28, 0x564d28005a8c2800568c2800564c28, 0x564f28005a8e2800564e2800568d28, 0x5a9328005eb228005ed12800565028, 0x45a730004587300045673000514730, 0x5e2730005a27300055c7300045c730, 0x5a8730005a673000526730005e4730, 0x5a6a30005a2a30005ec730005ea730, 0x5a2c300045ac30005a6b30005a2b30, 0x5ed130005a6e30005a2e30005a2d30, 0x5d6a38004d6a38005a9330005eb230, 0x5e2b38005eaa38005e4a38005e2a38, 0x51ac380045ac38005eab38005e4b38, 0x5e2d38005eac38005e4c38005e2c38, 0x5e4e38005e2e38005dee38005e4d38, 0x5ed138005e4f38005e2f38005eae38, 0x5d6a40004d6a40005a9338005eb238, 0x5e4b40005eca40005a6a40005e4a40, 0x5a6c40005e4c40005ecb40005a6b40, 0x5ecd40005a6d40005e4d40005ecc40, 0x5e4f40005ece40005a6e40005e4e40, 0x5a9340005eb240005ed140005ed040, 0x5e2b48005e4a48005e2a48005d6a48, 0x5e4c48005e2c480045ac48005e4b48, 0x5e4e48005e2e48005e4d48005e2d48, 0x5a9348005eb248005ed148005e2f48, 0x5e4b5000564b50005e2b50005a2b50, 0x5eab5000568b50005a6b5000526b50, 0x5e4f5000564f50005a2f50005ecb50, 0x5a8f5000568f50005a6f5000526f50, 0x5eb250005ed150005ecf50005eaf50, 0x565058005e3058005a3058005a9350, 0x5a9058005a705800527058005e5058, 0x5eb258005ed158005ed058005eb058, 0x564d60005e2d60005a2d60005a9358, 0x568d60005a6d6000526d60005e4d60, 0x5a3060005ecd60005ead60005a8d60, 0x527060005e506000565060005e3060, 0x5eb060005a906000569060005a7060, 0x5a9360005eb260005ed160005ed060, 0x5e4f6800564f68005e2f68005a2f68, 0x5a8f6800568f68005a6f6800526f68, 0x5eb268005ed168005ecf68005eaf68, 0x564f70005e2f70005a2f70005a9368, 0x568f70005a6f7000526f70005e4f70, 0x5a3070005ecf70005eaf70005a8f70, 0x5a7070005e507000565070005e3070, 0x5ed070005eb070005a907000569070, 0x5ed178005a9370005eb270005ed170, 0x5eb280005ed180005a9378005eb278, 0xa9062010a10620108906201005a9380, 0xa946201089462010b9062010b106201, 0x9c46201094462010b9462010b146201, 0xbcc62010b4862010ac462010a446201, 0xa188201091882010b5462010bd06201, 0xb4882010b9882010b1882010a988201, 0x944a2010b5482010bd082010bcc8201, 0xb48a2010ac4a2010a44a20109c4a201, 0x944c2010b54a2010bd0a2010bcca201, 0xb48c2010ac4c2010a44c20109c4c201, 0x9ca22010b54c2010bd0c2010bccc201, 0xbcc83010b4883010ace22010a4a2201, 0x99ca301091ca3010b5483010bd08301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xb54a3010bd0a3010bcca3010b48a301, 0xac4e3010a44e30109c4e3010944e301, 0xb54e3010bd0e3010bcce3010b48e301, 0x9a0c4010ace23010a4a230109ca2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb54c4010bd0c4010bccc4010b48c401, 0xb5504010bd104010bcd04010b490401, 0xaa4e5010a24e50109a4e5010924e501, 0xa48e5010ac4e5010ba4e5010b24e501, 0xb54e5010bd0e5010bcce5010b48e501, 0xb4925010ac525010a45250109c52501, 0x9ca25010b5525010bd125010bcd2501, 0x9a50601092506010ace25010a4a2501, 0xba506010b2506010aa506010a250601, 0xac506010a45060109c5060109450601, 0x94526010b5506010acd06010a490601, 0xb4926010ac526010a45260109c52601, 0xb5526010bd126010bcd26010acd2601, 0x92507010ace26010a4a260109ca2601, 0xb2507010aa507010a25070109a50701, 0xa49070109c907010ac507010ba50701, 0xbd107010bcd07010acd07010b490701, 0xb4927010a492701094527010b550701, 0x9ca27010b5527010bd127010bcd2701, 0xa452801094528010ace27010a4a2701, 0xbcd28010b4928010a4928010ac52801, 0xa4a280109ca28010b5528010bd12801, 0xace29010a4a290109ca29010ace2801, 0xb3143110734a31107b0a31106a88311, 0xb3163110b4143110b3943110b354311, 0xb3983110b3d63110b3963110b356311, 0x73145110941e4110730c4110b39a311, 0xbb94419073544190bb144190b316611, 0xbb56419073564190bb1641907316419, 0x62ce5190bb9a4190bbd84190bb98419, 0xbbd65190bc145190bb145190734e519, 0xbc1a5190bb9a5190bbd85190bb98519, 0xb3947190b354719073547190b314719, 0xb3967190b356719073567190b316719, 0x73106210b39a7190b3987190b3d6719, 0xbb966210bb566210bb166210bb14621, 0xa3548210a3148210bb9a6210bb98621, 0xa3968210a3168210a3948210ab54821, 0xa41a8210a39a8210a3d88210a398821, 0x735692907316929072d2729062d2729, 0x731283106ad2831062928310bb98929, 0xa3948310a3548310a31483107352831, 0x73149310ab988310a3968310a316831, 0x729283906a928390735693107316931, 0xab948390ab548390ab14839072d2839, 0xab968390ab568390a3568390ab16839, 0xb3149390ab9a8390ab988390abd6839, 0x73569390b3169390b3949390b354939, 0xb3989390b3d69390b3969390b356939, 0xa3949410ab549410ab149410b39a939, 0xab969410ab569410ab169410ab94941, 0x3a1020a41a9410ab9a9410ab98941, 0x6a102000621020005a10200052102, 0x4c1020005b9020005390200043902, 0x659020006d1020006c90200064102, 0x5a18200052182000421820003a182, 0x431820003b1820006a18200062182, 0x631820005b182000531820004b182, 0x5b98200053982000439820006b182, 0x53a02000659820006d18200064182, 0x65a020006d202000642020005ba02, 0x4c3020005bb0200053b0200043b02, 0x4c38200065b020006d30200064302, 0x5210a0004a10a0004210a00054382, 0x3a90a0006a10a0006210a0005a10a, 0x5a90a0005290a0004a90a0004290a, 0x4b90a0004390a0006a90a0006290a, 0x5410a0004c10a0005b90a0005390a, 0x6d10a0006c90a0005c90a0006410a, 0x5218a0004a18a0004218a0006590a, 0x4b98a0006a18a0006218a0005a18a, 0x5418a0004c18a0005b98a0005398a, 0x6d18a0006c98a0005c98a0006418a, 0x4c20a0005ba0a00053a0a0006598a, 0x6ca0a0005ca0a0006420a0005420a, 0x4c28a0005ba8a00065a0a0006d20a, 0x6ca8a0005ca8a0006428a0005428a, 0x5438a0004c38a00065a8a0006d28a, 0x5ca120006421200053a120005cb8a, 0x43a9200065a120006d2120006ca12, 0x642920005ba9200053a920004ba92, 0x4c39200065a920006d2920006ca92, 0x6ca1a0006421a0005cb9200054392, 0x6d31a0006cb1a00065a1a0006d21a, 0x5cb9a0005439a0004c39a00065b1a, 0x43b2a0005cba2000543a20004c3a2, 0x5432a0005bb2a00053b2a0004bb2a, 0x65b2a0006d32a0006cb2a0006432a, 0x4c3b20005cbaa000543aa0004c3aa, 0xc000000040005cbb2000543b2, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xb40000009c0000009400000084, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x78400000774000005e4000005dc, 0x7e4000007cc000007ac00000794, 0x8340000082c0000080c000007f4, 0x9a4000009940000089c00000894, 0xadc00000ac400000ab4000009ac, 0xbcc00000bc400000bb400000aec, 0xc1400000c0400000bec00000bd4, 0xce400000cd400000c2c00000c1c, 0xd0c00000cfc00000cf400000cec, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xf3400000f1c00000f0400000efc, 0xf9c00000f7c00000f6400000f4c, 0xffc00000ff400000fbc00000fac, 0x10240000101c0000101400001004, 0x104c00001044000010340000102c, 0x1074000010640000105c00001054, 0x110c00001104000010840000107c, 0x112c000011240000111c00001114, 0x115c00001154000011440000113c, 0x1184000011740000116c00001164, 0x11ac0000119c000011940000118c, 0x122c000012240000121c00001214, 0x12540000124c0000123c00001234, 0x127c000012740000126c00001264, 0x13340000132c000013240000128c, 0x13540000134c000013440000133c, 0x136c0000135c]
private def c_0_0 : List Nat := [0x6e0dc5b93cc79af11e29e83d210e0884d0be254e91e44562746b9dc824820770c14c856d10a3a82630d1da2200c0180020b3da0183ca228260003b8c13d83040010c1be7d2090003827144ec11000e3a07c10000dbcdf40f, 0x7aaf582706012a8b1040751ae2fcf5806000dc1b8b72825051eb09e1567d1eb0001868201601e826f589a0123faf58003706e2dc82685f40e2a86b8c34100b00f41349204a0a00042c91477413000708e984e186001e1c0f, 0x81ee41c9393728f31e6b9c73ae79cfba0742e89d1ba40c0255e72080a0475e79e83d272c21bce000f0d1b9e3056f3c000ab1ae9143a8bf3d6f38001e0748e90003c3788f1607bcc79af39e7b706e2dc9e83d17a4f4dea006, 0x46c5288f20746635c119c2466001e73c300cf11e2c0f720e49c9b94798f35ce39d73ce7dd03a1744e8dd211d46e8fcf1bcf3b07a0f48e10860bcfa23643c4d05591e1c47490e9f60a27b4521f342a3050e800786019e23c5, 0x73ae79cfba0742e89d1ba43b07a0f48434663810fa263b656c17a2c46c878a50e246a304558d73e8750500c1000410e28e2414284f68543a48ac608c1000875e73c300cf11e2c0f720e49c9b94798f351ba3f3c656c17a2c, 0x43c000ad87546e8050111d47a8f828a1d000e0dc3384182001e1c0f798f11e2bcd00ce41c9393728e59ce39773ae65cf39f740e85d13a3748305e7b9a1c087ced82b00c0010ebce786019e23c581ee41c9393728f31e6b9c, 0x3d625c5f800710f0e079c36fee01c0b82182f3d0ec132688790fa1e000855220ed43e0010ebc323a4451f21e4c8850ae0e41cc8890f000056728f18530e88090f00078670e07a1d43c718e109e43a001e195b0588dcf011d, 0x43c2fdc241345874c9a14a02407924a1e00027855a16708001c43c381e70dbfb80702e086095b17e9911b82c38e780f41e90ea13c21a038221dd19a0813c2acfa0bf000528772443e84d1198003a62786b8bf38c1d500a02, 0x6fee01c0b821822fe09a2c2683b90f8e217e001e19e83d23893126305a388003c33c071c712030e813d1b8e2000f0e079c33d07a421c1138e1dd322350e872817a364443887100023c388e922113a1dcf98e2000f0ce1c0f, 0x4b2074309ca46a00015874394878003bb774874003c381eee4e1b7f700eddc0b887043045fb8570e3880038878703ce1b7f700e05c10c143c2fd0ec1326887c710bf000f0ce19e01c4434810e14323880021e710f0e079c3, 0x43aef05fa3538e7a0f4a360e872817a5804207d30806000f0d1a9e93d0018e39c381e3890ebbc17e9912c82d4b00840f9ca4be1851b00000cf0ce1c0f1c4875de0bf774ef5df3bf780f05bfb80702e0860b8a718e35e121e, 0x7103051b8064687a0f50e248096c088ed42888070236000f0cf41ea00c95d2c81d46a000032634c4f0ce39c905a0bcf51c700001931a620f01d9019c70009893195c1c4001e1a624c6f2cf41e905a2fc003c381e018e18e2, 0x180001e1c0f386019312631da0b4e487640280c4b2343d2278fa0ab0249391a8003847184f23400071de1c0f386dfdc0381704018711ea3d08d5c40c14688dd1b01d4bc3b5102231c03b4001c778703ce1b7f700e05c1235, 0x389140800000c0a81500017a1cc151c2054001e180600c001e23cc81e0185fbca180f15e6bc6792f1de4006000018712634c4f0e079c36fee01c0b8238e3b4169c90ec80d0089646a7b0601d00a68dd1e3832163782a1f3, 0x9110f8204c297c0ea3500005421a553ba4110da132184441783038e8f08880047a8f88f1c70000190422c17a3b4000bf180388001e83d210c60000820df9c7b9b74e0a80e3841862fc004106fce9dd702a02007000010, 0x6dedc1b8b723b47891ba4445696c9a0e53e888077a37000019b78bc46a81c8f23a3c20b91b80044889482236000019b78bc0e47051a80000c7f44b2003e6df8df1c33943b6089020a0300211113bc410eea352b40b910911, 0x3b688c18a570004d12801221a7812700000cdbdb83716e48dcad0bd0e68211214a46e0000336f6e0dc5b922c2941811ba241788d5039e546e000180434767a8f411e084794f280048896c9a1f41de881122252088900022c, 0x13e898820f04b8928ae21321c438002374aedbdb83716e49383024526894086a3847a8f88f24e000961228ab49c709270002948912c00000cdbdb83716e45685e873384938fa2574704751e1e306295c000062b439d10103, 0x46c2ace104202476cf19fd1c0de9bdb7d6f83800000649c1c9b78bc46e95db83716e4dd1bb3786f21812293421c140869fd21c000f9a3648a8f51f1e044e47904b7d21c4d4feb7c6f64380011e40e7cd1b2000aa78d0601d, 0x3e87907095c00042c551d244e001cd0423b640cfa0122189010401e2b80000336f6e0dc5b93746ecde1bca374ae9385e07246a4386015c268914a520738e4751f91e3c40c00b25221c000f98e03e8914738f440e570001f3, 0x9d0491600000c570270600e68b0ae00000cdbdc8392726e55cbb982b82f46b8ab3e8914a520721647026a443827ccf29da3d2411cd226206570000066dee41c939372ae5dcc0c32b8760f41e90868d513a442948208611c, 0x180dbc5e0953e6dc1b8b7274add1d4a3674cdd9d410e0c0de1043792b871d04b7d4587f49aa000aa78d0602b13e851060006f6df1160000a0434fe95c000019b790e2b88b07694a1dc181199f41781c89a2073e637887000, 0x41891119b72736e95ba3a946ce99bb3a80c0de1043792b8de9bea2c2b80000336f46a0a46020c186139198121da9240f20c000255b78c309c3b412233466001199fd12c7380ba004660009a81240072c4b2330000191a829, 0x23837d03a1a0407a8211de3aa2851e80002c7888805140e7841023d0009552a13646e0000336f6e0dc4398ed48a1389a372736ea1d4a2c00001888873458914888006de254fe8964005706b8b23dc8b0000953e6dbdb8371, 0x2689145e8aa1803b4e1a3d4989390724b0287a82125723837d03a1b3ba088509d647a0000a37e3c243d0382239278828a57000df8df0aa0c6531012070a042ce3a4e000019bf1be48a2f4600ed3864d80b24b39218d07a3d, 0x180728f70421b027cfc1f22042c10d9043ba8680a0b0000058581d61600012bb7e3866f91b93412c188e52400841d5c24133a697d3024e49c00101a0112c95c00111458df8df1c38228dd1ea034022588880000c8b1bf1be, 0x3b2000033b24c4000030730e60011b934222df8df1c31550446025749c808f59ef16019cfc21a4b01e92f22a048154e9a59000018ad25800085a098ef4be98031a1a000df8e19be17ae10fc00000c2f45e8006fc6f8e1c11, 0x3b2ecdc839272698dcba647343bd3025f298964000067309900000672a98c003a674a76515a442167640000674ce95b7bb676aebdd8bb2766e41c939372ae5dcc15a1781c91aa0718042cf2b9a3e6768822263b240c17221, 0x41cdf40ea6143e5683ba5c2b40012424715cdf40020841e159039d2044df0000620d0925bd8004028084ba590004452c9fd0c4924a52604be530888002228dc9a2596de1cc300aa42ceb9d33af382ed9d2bb1180139daa62, 0x3a45680011112a965bf1be2b4dec5e8b248a2c80037e37c35c559f94aa259019ca3f82c80a9ee39225c5900000c255bf1be3869644b37b40625ce495a1782750a95a0000184ab7e386821be05640e74860022086720f5064, 0x54002078aa26c9083c8143a489ce390f0a88fcf122f23a0b4a523a4bc56c150006fce39c7bae0540411a0100004444ab7e3869652b8973922c91b9342b4189272403d01d609a604be07c5900012adf8df0aa4ae3b51e856, 0x164042078aa2687d0ff1363fe0a83320721671c8785447e784f111d03e3b51422e4080b47725249e84d2c0bd2b682d2f0a11e28981500046e4d0591fe26c040fa24c49052c7782a4220a8001343fc4d8ff82a3d47a0e6042, 0x736784f101f37c0011b8b22687d04b9ff1e2dbc5507226c91d2094b1de9850885f1dc81d2f38f216148e39102b68fcf091d3c48ec169110000183907200025dbf1be386724550ee02c749138522207851722f03e3c400237, 0x2103c5513405425c789ff1da4d92586440e42c291c747e474150001648dc9a1f412e7fc78b6f6e0dc4390aa222190df207216148e3910736dc91f9e123a78914a2405a8e85e95b384978118f33b63c40006440e42c29110, 0x9e788121d90a6808df00046e42ce38f11640401540f154704601343e8474709e347e8441591e454788a5816042920888001648dc0802a81e2a8e08c02687d076a454b02f4e102c084844818e13b68e2091c71e20011b8b2, 0x388440722181b0000e381074a7046040f0840ace123417a7e11b3706e2e99ba14a6ecde1bcb7a1b07b90804f1e68fd1191e3ca7886c000020e94600ef2066f8211c23f0281d320d2946f80001081e7a8f19db38810d1a0ee, 0x54704600f11b081ca502475e7091a1f8720ec1c93934c6e5d3239a1de9812f94c0540007882a46e2c80840f1547049a1f421671c889be4223606c0002228dc859c71e20a85901081e2a8e09343e87bc6c1ea3c610c279e2, 0x178002080d81643c4e301e3e852c151ef4328d84e911294091309c10c83c0fb1be0010404ea4440e9346f017736780f18c009e8d4e5111000360150ef4324091b0f10000a92494a4c097ca60d80002c91b9343e8042078aa, 0x2960a84e9cc488444fea590e4444001c6294091309c10c83c0fb1cc001040f9a150e49605e37e3d2300ea1c8294984a61cc02e90d0e02f13e8a5112061c8720001d73be27ce60008208545e24d42005c4f9df390000030bc, 0xa2d34920246bdcd035707206d5f2110001202e06d556120000060da1b40033f6825f10400080cc11020002485eca82c93f2000031502a0000030b9172000790e5148814f780040090c3a1e50010406c0b21e27180f1f4, 0x4300012214b3405099696424cbdd6493b29ab3d08800408ca4b03055ea5c4060007ae8110401303c8d52214b294984321e502e7383a22a09e790a617d2c44f88b3405e0580a89772f4c157a87d06412134a11018029ab80a, 0x4528617b8890d647d45ac50fa1a582869000b25479510d6d00358007ae8116e30b018c890414b0e88a82994a4c2190f294c2e24ec8a3052c053da008106686044a8f4da47d5b81b6a86dca311b5608600032d59e4982e28f, 0xc554aa800820c2d6e0ab21852d1aa44294984321e502e7383a22a0a682c6ca0a03c13cf20a8172338fc80a7ae031020692465c0b230565a5c43e8895161ac0014b488529308643ca1d16e30b7ae03108a0441053115053, 0x2e7383a22a09e790f79f729814d14876442849c8391156ebdd810c4163650527d10611d3fa9933e4b0aa9f97ae82102044644ba4b10440004688db5f68a4284385b08ca388fa8a0ae1f4222ae088000230810b2ac423000, 0x296529308643ca05ce707445413ce780a018680a12f72e24ed82acf53a2cc258001ae67c6711953412400049096131af8460010418582a1e2360a58b238c7d00f1be390445c79c31808d52214a4c23c0e61f60c8940fe9e5, 0xc8940fe9e502e7383a22a09e790f79f729814d14876442849c8391156ebdd810c4163650522639e27cf49e80881194c90723045c23a9a258554249f9096f5c260440008109197060a5c43ea89098001eba042aa0791aa44, 0x196c456e30b018c88538ab21882c6ca0a2104b14d11a236119aa35f4fe228418896aa13196af75de6a4b7179362d9c2b80000c2e025800820c2d6e02a1e2360a58b238c7d00f1be390445c79c31808d52214a4c23c0e61f6, 0x488529308643ca1a491970098c14419710faa2c348008202c8788d82960a8e31f403c6f8e411171e70c60235488730f41e9720e452814a75eec1308f03ec190fe9e502e7383a22a09e790f79f729814d1487642488435844, 0x14c89888570d255436a7f08c2e14d06e34445c852f0358f8df293b60a5843eb40516544902c70ae000b03e627600102171228c155a14f2140000306e0dc001eb8b311cbe597964170001aeb5e36e2cc003d7408b70a5a35, 0x7aef65edbdd7be81185a081643c46c14b054718fa01e37c72088b8f3863011aa443987a0f4b90722940a53af760984781f60c87f4f281739c1d11504f3c87bcfb94c0a68a43b2124421ac220cb09629d6e0ab21882c6ca0a, 0x1e07d8321fd3ca05ce707445413cf21ef3ee53029a290ec8491086b08832c53b0b5b82ac8620b1b2828e7a267ae8202b99f0921193f8830981a4b03402fac298c8dd132a142b800408c14b8adb5c8b846e8f950a1a400410, 0x398529d7bb04c23c0fb0643fa7940b9ce0e88a8279e43de7dca60534521d9092210d6c2c220a709632c2b9242f654163844001040590f11b052c151c63e8078df1c8222e3ce18c046a910e61e83d2e41c8a50294ebdd8261, 0x308d5485000820811853111a4351a32f82e21f41906906c21d34099000d14d3b4d370da5b59b90d20002b97f5b8c2caf057000ba99195e0ae0020802a1b02c8789c63e852c0f1be390445c79c33d07a4603907228d528244, 0x616110853d74108106a0992c40296d97e0880008530b410351eb8996445f84c800820f5d020d21a8be1971611a80020830b5b815cbda041325f99100c1a435059b465f0650b8b455e063cd81886dadb8d72f92c8cb5849a0, 0x2a29fdaa06d286aac6a00000c54c4c8008200a8788d82962c8e31f403c6f8e411171e70c60235488529308f03987d8322503fa7940b9ce0e88a8279e43de7dca60534521d910a12720e4455baf760431058d94147a4f42dc, 0x1e2360a58b238c7d00f1be390445c79c31808d52214a4c23c0e61f60c8940fe9e502e7383a22a09e790f79f729814d14876442849c8391156ebdd810c416365051e93d05ec9f1650148216d8ce2325f48b0d4534d002311b, 0x3ca05ce707445413cf21ef3ee53029a290ec885c83910885fcc9129132ba9918d4214f5c8b3052e0580a793963264c9face088001eba044105c4b091668064cbe31d22c00170b192c0458001242a0b1c85000820c8d7502a, 0x29cb109080000c538a700036c6bd809675b4c0cc8120000da5b51ba22e000da8b336cd7cd81b46cc458003d765ecb97caf82c6350004100543c46c14b164718fa01e37c72088b8f3863011aa44294984781cc3ec191281fd, 0x2fe4a44c90a678538a99132de599789176d6844d79896da5d99eb2c6105b0cd99c318ac17435927459cc82e05aa4fd0c0006c2d98c4a110008117c1712a60019e1b65e06548bb6b240bc490a045f2be0b596167a53800121, 0x1049c83a242a0490a906c592b20ca80e22edad390911a29f8688002a0490851520d8a3422ab621046564a280000183606c000018a91520010405384b2148900030a6226acda8b336cd7cd391636e351221472965293094c, 0x1b052c591c63e8078df1c8222e3ce18c046a910a52611e0730fb0644a07f4f281739c1d11504f3c87bcfb94c0a68a43b2123d0c298884436a2ccdb35f34e6adc839175eec110958156431058d941446d0c34d36e35189228, 0x3c87bcfb94c0a68a43b221424e41c88ab75eec08620b1b2829131e8614c44da9473562ccac1b66be6dc8d9a71a88618934d2485411222820e02068aac56a16c22a6c032ae56a00e2f8369393191363a553808001040150f1, 0x64452d15244294985562b52803a822b4d34e0646d2a524e7e54786d1a2000a5b2d5a8cf89e33a65265c0c800820110150f11b052c591c63e8078df1c8222e3ce18c046a910a52611e0730fb0644a07f4f281739c1d11504f, 0x14ca58530002f80640c8002fcc88da8b336cd7cdb8d448851cc914b454c48921501a2548362c924e4215b2ad08a3680c9a722cd35781941d4344002d969c5b0750002f836994a801d63a954294134368001926245409217e, 0x8205f9911ab36a2ccd2b3a36cd7cdb8d446a910a3992296529308642182ac0c8a61b41143880f25c4c95cb696d43a0492a64de2680c29463650007800522b2c758716d41c4000062b23ac002b52a4b255b1081b400208106, 0x4a07f4f281739c1d11504f3c87bcfb94c0a68a43b221720e4455baf760431058d941473d131e8010648bf0cb230c88da8b32b06d9af9b72363506880f2a00600c8a64f420d478a82589f00400000c2d80c80000c1a80c000, 0x80e1a8004103245f86591801ef5deca047b6f75ef8032c45c59fb0581301c018007aeba5781b531000df0803001040bd8c822aa5807800820110150f11b052c591c63e8078df1c8222e3ce18c046a910a52611e0730fb064, 0x4c2531150534528117caf80fc0c86a2e1314c24b1b085640989ead527e1698da6806c098000260d89a0130002e03d5418d4001040cf8ce232a5c688000d41c56d8b60006d4599b66be350db871000f5d021622e2cfd82c09, 0x6043acb6b576245fc130006c2d88cc8eb00052ca5261298ac89e8e8624cf4bf9996563a0001b6296694b6b395e266caa9425ac3a0002db36a2ccdb2e4612d3cb196b6d4cf4d28da000b85fb0d400040449adb6be6dca594a, 0x7180f14b0e88a8279e45b66d45995836c099af91b04c0016d9b51666d9af9b728e2d8bd94b45414d781723686c1b736c04cf61ed3e87bafadefbed7c2f8df7b617cafccd3bf51a86297230969e368ba2e77ccbd474178, 0x2182ac07106598420a92cd236002080a8210a5c8400025855566906000810b8b0525e038989536bebe4479701d65fd8dae306c21d3800e000cad7b0391149c47580036a2cca99b636ed7c740008204305592914e41c078da, 0xe88a8279e43de7dca60534521d910b907222add7bb021882c6ca0a44c7a4f404401000c5b17b190454688262ba810b117127445182c0781302c6d0e801c46c939582a6d0c3840c52411c2d88755c020000062ae49c00410, 0x300c602f00056016c2f31f0b6001fcaf35b26082d8008206486591801e03c002eb7f2110003f9806bc8130007b2f6c070008200a8788d82962c8e31f403c6f8e411171e70c60235488529308f03987d8322503fa7940b9ce, 0x39c1d11504f3c87bcfb94c0a68a43b22124ee41c892f7f6ff5ffc0204cebdd80da1905ed020ab21882c6ca0a5b6b30b11712744504c86c096bcd82b1b5249ea0384681216c4785e63e6842d80011e2418fb3368ed58c1082, 0x720e45d7bb02187305597b2e4ff5ffc0204c03d6d85b2e2c2d91af360a624d035c5e8684b83566b2bed811b101e002080087f2b94150f11b052c591c63e8078df1c8222e3ce18c046a910a52611e0730fb0644a07f4f2817, 0x6b8d50d0070000b6d749830bc001913f95e6c14d09602e0d71992fc1126807e08e1fca1c2d800820021fca047f61106c0b21e27180f02a2967d0df1c8222e3c601c346a910a52611e07d8322503fa7940b9ce0e88a8279e4, 0x2e2bcd828d0342614b035c68ccc8449a01f8d5047a874fe268970005b8c2d9130a7f28103a14b0b61f419070236d18ca1856aac80ab1a0284585ae2f461c590b819a66cb4d9f2fa2786919d12e00023c1ea6a236001a285e, 0x5942dc0c0195e6a413d1710fa0c846a6b1a060d8d961640c7047890110d10078006b8681abb58080340000d0342615ae089340c719588116e9f05b80024854165131000c89853f94087180f14b0e88a8279cf616b70a812e, 0x408b942202a1e2360a58b238c7d00f1be390445c79c31808d52214a4c23c0e61f60c8940fe9e502e7383a22a09e790f79f729814d14876442e41c8baf76043055a0b44c7a4f400f614c88c90cb230620971ad25e49c988a6, 0x4c810860ab448c454c9a220e11c8b84c5e8680cbb6b34e5a9aa2f03341300017b3244a44c90a14c0020830b0306480cc0480ac64641155302340020460ab84b8819000c2d91981030002080087f2f70073fb7faffe01026, 0x4c23c0e61f60c8940fe9e502e7383a22a09e790f79f729814d14876442e41c8baf760430558087f2fedee2e501cff5ffc0204c03cda91a1a42345304c1964614c808001041fcae536af70070a65b85ec221ac7f6ff5ffc02, 0x7cefa5f53eb7dcfbcbda045b01259100f328b79a31715e06b0d918d7e2d89b0969098001912dc7ce810a63456a4d40db946300cb4b22f72e24e88a2b001e0020802a1e2360a58b238c7d00f1be390445c79c31808d52214a, 0x45413cf21ef3ee53029a290ec849108087cefa5f506b2f6540922dc408b605590c4163650522639e27c260462344254832208a67d3f86d0902242e13816ec14b88b50900003ea8c246b3d4e8b516a000b814f59e2dc00410, 0x2e7383a22a09e790f79f729814d14876442e41c89242a05ec240d2152131650480000185d04c001040150d81643c4e31f4296078df1c8222e3ce19e83d2301c839146a941221cc294ebdd82611e07d8321fd3ca05ce7074, 0x174000ca0cd6a4d413e88616a001042dc2ca5f574b15328334c2b456a4d419008611e9f4358007ce8116f3152c217000410010f9d6c02a1e2360a58b238c7d00f1be390445c79c31808d52214a4c23c0e61f60c8940fe9e5, 0xe88a8279e43de7dca60534521d910a1244c4988fb3662c1ad82ade29e4e4b0088570c4d990ec1f2175428cd0005c43eac651853c472fa0d6002082080b8f9d020534163650506b16ac88231850922e8230007f2c9579961, 0x3fa7940b9ce0e88a8279e43de7dca60534521d9108cd594544a6b4066458440b055205c09c88e0bab442e800410b70043e74080a8788d82962c8e31f403c6f8e411171e70c60235488529308f03987d8322503fa7940b9ce, 0xc8940fe9e502e7383a22a09e790f79f739e8982605d2ca5f574b15680650c296068ad49a83205f43e44308f134a1426000410b70043e74080a8788d82962c8e31f403c6f8e411171e70c60235488529308f03987d832250, 0x3c6f8e411171e70c60235488730a52611e07d8322503fa7940b9ce0e88a8279e43de7ddc839175eec0860ab08c2a426046001041042dc010f9d6c0b21e20a86c14b38c7d00f1be390445c79c31808d5221cc294984781f6, 0x2343482600f0145942e80f000f9d022d87d2111f51ac5e0174d0983174c502e8007cefedf4bea7fd002010265b06d50235c6486805d35430a6dd6f3082c21740041030a1245d04c001040043e75b02c87882a1b052ce31f4, 0x5f412000410010f9d022d80543c46c14b164718fa01e37c72088b8f3863011aa44294984781cc3ec191281fd3ca05ce707445413cf21ef3ee53029a290ec885093907222add7bb021882c6ca0a3d27a16e048410170ca046, 0x905ec9880f000f9d6c1b54088202e1946a4d4206180090c88c28ba33e130b8b055dcbd8b818e5de120003224108105d19f098d019916136cc157b2fc2e01300017c814cda039b65f4130002080d45f5a017c814c86039b6, 0x2f85818b2dd300c9805049014001852db2f61a824000820021f3ad80543c46c14b164718fa01e37c72088b8f3863011aa44294984781cc3ec191281fd3ca05ce707445413cf21ef3ee53029a290ec885c839101e6d497927, 0x92c44d10a95bac64b000a00045df3a04152cb4669642dc5a96fb6b1f22184890050c2a40032d5ee5906680032e601a58a9001041f3ad80903480f23548852ca52610c87940b9ce0e88a8279e42346d586208344c44beb40, 0x10f9d6c3e90543c46c14b164718fa01e37c72088b8f3863011aa44294984781cc3ec191281fd3ca05ce707445413cf21ef3ee53029a290ec885093907222add7bb021882c6ca0a44c7a4f400f0906d48d0d25b8029f517b, 0x2984bc93931410170ca1856a4d420635b09867c8c97127445157b055dc50cb816031cd017f97635ad5c2600001ef9d022d85b86d4979276144c50405c328615a840c6b6130cf9715ec2a4003e75b0c88061b55b803c00410, 0x416365051cf44c7a4f430a098119f519f1d84244d07d06446cb884c000c29f3ade134651a809a000c29f3b055bc5c0b019430ab7d993456aa3e44308f16aa144d09a000d15aa183212001a335530a3b00030a7ce8116c244, 0x39803c261b523434824b5a6b6684078008200a8590f13e8360a59c603c6f8e411171ee41c89c31808d52214a4c23c0e61f60c8940fe9e502e7383a22a09e790f79f729814d14876442020050a901ef9d023e9156ebdd810c, 0xec884a88080b81a89f3e7408b616d84632849da840c81501d7d14536cb5023000820028043e75b0360590f138c0781514b3e86f8e411171e300e1a35488529308f03ec191281fd3ca05ce707445413cf2390722ebdd810c, 0xd4820beb4008c6d4262dc5ea580050008206d48d0d25b8124b02f20980000797b4105f5a017c0543c46c14b164718fa01e37c72088b8f3863011aa50488529308f03987d8321fd3ca05ce707445413cf21ef3ee53029a29, 0x4d0a240389a000d019497d098001912e92f61a8230006a4d40c980f001040043e75b0360590f138c0781514b3e86f8e411171e300e1a35488529308f03ec191281fd3ca05ce707445413cf2390722ebdd810c3980280797b, 0x62cc4182bea7d65ecb896b7dc335783ef32e6b1b53f116a0016e2ea3022a4003e77d2131f517b018ba8961553f2130003e7410130be09a62cb74c984c0008202e3e74085f0b03165d464c4412b30cd419699406c1a97b87c, 0x61e654b090a674ca8cbae62320019f33a348428003e76a2b74ca1606322680000f7ceb60231b50982d5a8add328268bdb192f85818eb2d5d4618260007ceb756c04636ac4c4d09a000f9d6c04636a811f48a9326b7cb2170, 0x906508f97b262028002080b847c0041001ef9d022d8232c310405c3281208d0d2344125888ba2fa685a035c2f86118b11900003df3a047d252df51502f667d7509a3264fcaa2df2e059182b1d5a4c258816b32860c9e34a, 0x246be8359455aa13000410010f9d6c02a1e2360a58b238c7d00f1be390445c79c31808d52214a4c23c0e61f60c8940fe9e502e7383a22a09e790f79f729814d14876442849c839175eec0861e93d00280784c2326d497927, 0x7de8116c14b48852930940328b79a8971098c2d9199333eb7d74af0358fc5a5b4a2d6130003e7408b78b8b517d2fa9f5bee7deb603a14b488529308643ca6d4979275d2178cfb2b2c2c71879932a8b7cb5b4b7e26b578970, 0xd6001f3be97d48116c04c6a103007b0b624c6cda9a30d646582c0781448ccf98524cbd8be96867445c2600033e61596126000ba591162246000b89615d267cc2b2c23200007b1b7ce8116f31c2c21ac003e77d2fa9f5bee, 0x29814d1487644213035be77d2fa9022d875eec0860ab36a4bc93b0a5b63208a9622e2344972de20ccac8418259acb17386d17223c4827c6662083680082043055906210a4d6686d25c001f3a045b003d85b1b36ac296d962, 0x5b65c49d3055bd01c438368122e57dae72e06096fb2730c5085b8b700023c1ea70172002080080140a86c0b21e27d0a59c603c6f8e411171ee41c89c31808d528244294984781f60c87f4f281739c7303a22a09e790f79f7, 0x61e6b0b49a97e2d858897720c00191b0b0d6f9d022d829652930864298cd05b91a36e518831710fa0c9781083586c1f8b616945a45b80010e0d934108000f9d023055f65c09cadf5606188a2f720c001f3a0429652930864, 0x3d0fa9f5bee7de1303586d616c8ccf95516e48c83305228589889a222e5a9b5967372244802df3266198cb2d1ec2014204c000c15021235e06b1f8bf35fcfd4d90d47eecd40c3f82faca48a0002465c43e8322c2bc084335, 0x3441b40030b62468c35800820028043e7408b61f482a1e2360a58b238c7d00f1be390445c79c31808d52214a4c23c0e61f60c8940fe9e502e7383a22a09e790f79f729814d14876442e41c88ab75eec08620b1b2829131e9, 0x10e1b56d8b6234349918b760a3d83e170210bec039b7512cd09597d62cd00af807001041f3adf30cbd17b8491ec000ca07d0644205b8007ceb79a8b150b864da0adf2c61700030c7ce8116c06a2e21b56f19410000188b0a, 0x23871cf191d0100020802a1643607894b38c7d00f1be390445c79c37207a0f48c07228d522250294731d7a617605307810c3ec190fe9e502e7383a22a09e790f79f70a68a43b212010f9d6c2040141318606b01e2002e194, 0x3d410cfa0071da0a8260201b087dd78e076078cf11ca39214c78800820431da383766e0931381762dfdc00e00009601725c1b0002080071da0a85938f386e41b83916e2431ba3a56ece98053781c0de4260000bee9805000, 0x520020802a0823c47b00716496014a451801311a0423d40806c02900001814829001041222071783d80041000e3b4150e7238864e38e11e2002080071da0a8591c6082300210081e2911038bc082002080b238c10460042, 0x1e27dc6c0003ec7b0508f1000e9d2aa543d07a4098d8001040038ed0542c8789d217835c20a15384e3d1b1031c276cf204213a002080bc13a8542080082001c150b20823c47b02942a409c7a3618040c261db48a1085e9c2, 0x3a479c2091d098790038000549410a8b2052274fa1c600e1080b9e94a656c17a5d4443c80b8008202c81489d38c070fa0071da0a92c0bc3827488e00838e1080b91d1b07a4ea23f156148fb0e34328704fa0604297507879, 0x72605d22a160c0ebdd826309ce5ceca647343bd3025f29805c0041000ee3ce1895720e449a8122682ad001d31868302a90d4a678ce382b47005c000b20540a44e9c60383612200700e002080b2052274fa0071da0a80b808, 0x13a135b90b2001040e1b9009ae45d29340149104e80017e728e49fb3f80542600012a95c15000820e3ce18950e605c60235396714149c148835cae24542c3d00b800821044e0b8f7202a9c8829001041c79c30e6e41c8b92]
private def c_0_1 : List Nat := [0x41a3786f00082001c4e8950ac964769d312c1a0e50234202b0fe24d4864d018a161bc000039f43da7dc7885213a9603ba3a238434e389d000274590d843e855220e51bc3c91789d00001c9a9343f69589b0d8001041b8371, 0x54964e4896394130fc0de1c61a0320ed2b483828041412749be0c0086108089dd1427c402a4b4829288607703a8b50f80500104115a0717838c0041012a9644b04c02e158768680c43786f0008207e06f041154378000bf, 0x4047e0218963d4108089d34001409a23842c1d43a80082001c2600502e961c221626a4d1062004042586f00082005dde21d0ee808260960980005fc1002edc03437176edc83004e1da1dc000067701a0000bf00f0400b895, 0x294855d7a277601d4000bf82001c0b805822300260de0ea3c839877708859dd012186014000bf098300e4a023f010cf50423a6470281c71e4002080e302e1d5b80736e2e110b3722688cc3a8008202fc0381700b044601c9, 0x3ee7b4790f20007cce08a41e4001c790318676c210de001041c79d818030c768e13c87808e0c3001041c79d820676ce18c046ae41c88ef0ea91115a5b15489ce39d41c2280e98234209785f0c3001041c79c346ae41c88f4, 0x4be07c6c0002048d86f09d00001c5f8053e8718090c01e43d8e18d8082748ea09d15a014000bf00f040029f438c048600f23ee8d4590e33a47902f8d721a7b4768f10c897d3094b1ec0020841138a8d80b9c11ae7086f029, 0xac7084e9ed6e01c826b71164855b91ff162440618de3c4109128163b675c519080010404a8170acdf92c9c913c3b4e98960c43b8e52604be1080f9e80ac0004e9c33923b86c04203c7a93025f03e3d8001e818077077a60, 0x847a82b0008202fc02810011044210c00a40002b05274e04008000820158840bd13c70c3904d164e94e39ff0149109b1103fc944f10523c28fc1691d476148004100ac7084e9081ec3b48e00838e108708c03b842000410, 0x3b46fcedb9a146744721e24c6991cb8100002fe0805200a3c91a8101c67480505f1aee95db9ed3841a06c89d43a7b10a86444e839de0750140005fc1000a70ce489e4687b47b0ed0a4158e90411542c4fd8520002fc60043, 0xa149b8371014dc9b98df6ea3b4773b76ee1a1de21d014002080bf01414802b90722040e11cd17a2ac21a453fe7a80a8160c88d8f9a150e4028004101ae40c778a04388347a0640002fe08390722e49c98c000a158210de, 0x1405c080ed1beee83ba0212c054281e00227c8819c71c67248121e05e8812c0bc4ba74811022000728f185502a002080bf00a0280b89e0983b9d7b770208087b0623a637c2822d02000208370760dc5bab730200005fc10, 0x4524341824c43e0580500000ce241100000ce2c0800000a2fe081c34ae25e089fc4008f40500017e01e0800501405c080ed1beee83b9c94040544b05038e780089f21cc08921a3c0429605e25d3a40c00280000e2fe08005, 0x46895c4bc1101419cfe1f24007e0798aa26874cf702f04210c0b2603aa7750d94a14238d0291c23c3911f80a000778eb0a305e0020800517e01ce1a5712f045bfb80702e087680a12c15432b8d4c0040110c147e144f123e, 0x420280041017e084768303848d05eb9048ae4455821001041b837102e139b90300003cce302112a19d00021001040e30170e61dd0b21d268ef01080000e0140e8113e4850328780569680e80000e2fc02c1003a044211c3, 0x1409810694c03a002080170e61dc1821d3a6ef1c20210010412181d1da74c5e82102e181c224603a0020800503a74c6b8bd38c8d0818a544a8d9102060e4390f723b0f00840003038c708730a540c074000070221080501d, 0x47c1441100017f040e1b7f700e05c138370a7f12338712c089c68100200005f80582001d2b8973862f46b9f813c7f10b09615a7ac2600017f0400e82138c7091a0bd1aee410bb92156439c9a4575e985d826372e991cd0ef, 0x4ae25e0884c3a6040112580f47c9001341547b8290620a00bcf58161607d405000086058eea1b2080580010244038431000470470e38520000144b8220aa7c9000e62688581100004504d0b2301be0880000700a43086a3f, 0x2740880a0200510aa5805e9141201e1e68350824d09813000007158130004101780bc000bf3b60ac00410722088000bf720074001c63e80440b00000e0480880017e7a8080008200145f80708404405243056074e1a34, 0x143c0670007147100a3887d432064000881118740c8000f99c50281880000512e1480001d04405c7100a0220581589d1bc130f982e0a08801624504807879a0d4bc8405f05000104055050000388050104b00b92882e, 0x3fc805160600ee0c01207512aef03000017e7644a8008208743a8001c4044170204960900f0684b60b03400000a868340000ce3880882e12c1d0ff0204960900f25b0c60007100a02018c1022948438c8802000001431863, 0x4764348e1e00c80007100a0200442b02b38818029064054058ff0680287b10aa5848a948120ae1c67404b0600000142a0960010404f06800018c33a230c8000028790c60007100a3880ac080113e6188172230c819c31868, 0x204108e909e082104004101542bcfd09e00025c151c20381e42a20b238020e38421c27702100000e25cfb1c23d87d00e1350241903c9344ac2bce91120a882c3c800488854330a240a7482a07900104003a581781e4e9054, 0x1420005f8081400000285f0cc002080d708217c0041012e0a8f60bc1b21052222b15e108f80a20820004b82a3d83643c8413841982f89e41e9800f0ef3b8104004101ae7b06c8a241e7d87a09e00025c151c20381e4f61c3, 0x1400743902242a28c0a1fe028002080ab1460005f9c31400020823412c0002902a1c4180260630000588189d022028081fe0c4130331d23ae258500a5416284f60a303c3cc572254263b8318c24be9812f14c098002080ed, 0x1c40443987706104d22875048ef04a8300010420887200038805010028188f98630c01300ba570ee8b03a872048ef0858e30c6002083ba0e40003189604295c3180003a05c111fe38428c318001c40280805205418ce1096, 0xc001d800609d049d5006000019d5806001041d60b00002fdd78af00042d1e8e30482b0000ab1582b85580000a14c5700017e7885600017e78c55800820e0855000820e044a80017ee003b80017e7283a80017edfc39800, 0x5c880162518269140401e04097c0300000a1d8040000a41c871011014158180730ea1dc4a8aa156e0c561f32048580325800c0007100a43e91057bad0482c0030060002fc030060010407680800c7282a8154783803d245, 0x7067e0e991c0aa4310b2580f48f00400002205c7100a0101a0109d31be0540400017e0540a8001c40280804302c020e1096056294e89c015c398f30110002742806300c020000520e4388050110200180b09d3e618031103, 0xca044f223c09e0400010f0a88e51884f0220010aa534883c03c07442604d250610ca968080000827482a0970541e42120b1ce0200001102e020030060000c00325700c0000401102e38805010086084398750ee2ac4a8aa, 0x1c271c0a00017e7a4088001c4028030520280a8041020568d8818060000140400800001ce301c3e8048600970c87d82f9d23a82c856a59406020080f101000003c101807a4f41350204d1c8a567204da08a1305a1e121861, 0x3820780001500c1c80e00000c0500a800028054050140000502902a010198eb815098274ef815000148150083842585282b02a0002902a01005061814000388088720cc020e91023b8050508151dc050000bf1b0054000df, 0x201e00fa264528884f8530627440800003e1953081f001040038171867d1c7b90722430869e005c0001582a02c0b40002b0582741580002a018e282c000090151c20560000e0170540000f020048002080d70400000a806, 0x9c0002184c02a8002680002a0181484c0001042104300001c9a8420000ac151f40820001681c0200c000007820e3ce18c046ae41c88171867d09a24405c3b4a53af7608549aa5338c760f49e83c873c269cb382800f79f7, 0xcc0002185509894c328000be1803104d0c61900000503e18c0002d0c2188000bf3d01840002d022180000540ac5282f8000aa131220560000781785500014c508540000b40e02e0a60001804d09c13c2800005a054031cb, 0xd01dc1805f0f2138020300000140200400017c3cbb00be0000e0a00f20002f8af0be0003201e0580a82b09e0ee0003a8542961d8000640cc1d52d0750001942704d0e81d40001c0588d8398000c81991486800019426867, 0xa1f45680015808856000038074560000ec10c5524a156000528620c004c550000c8199210a5000f5df3bf912c258000962fcb6d8515d12c00174b222ba2580007a0388984a800060078160a20f4000180240a682818000, 0x18c905c6a25ec0a32317a000db01438a0a4e087205e0800ba44384274fa0160842c0588610220b8e5a004a62843387429418d2d14b28a2c80a0003264fd610b200001c980b100001c950b00005ec0711f2fcf7057000, 0x2d2d25a6995346ce96e1681c800070c091c60018bc0b81838400046246c6c7000000e4946f80032403c6c0005b62585731230e2f578afa1b02f400170184c48c92df6a264c6c0002c0304610002f62f86080067ed00be8be, 0x148d8e400025a030e01c8d42064071c7029a92d87d267da03282f6facc03327dcfbc732ef2e0b71789af35afc5b03632ce380003521cc639b6b582e6398003526a0628730006a1032034071c70296c2de23e584bdb0f, 0x1f0b80f550439c000560c40543b86000c0a83984d12a138158410a81d43b04312c810568322e2b6c5e99430a3618917b1824f90417c1be2e8be97e6403816eb521c8be8430f968a398589455802f4001b611c3f9428e6, 0x541342702b12a1cd8d2bf1e84f0733171f23d8000051103d00000725a3cc0035a6b66847880012c810b8b365f85f0b1b391de0001507309a2542702b12c810b8adb31e651a835210c3e4c73031cebe8733362f858d9c8ee, 0x6dc5d0840008205ec6431b5404f48200080d01cb09021c240c0040680e586049020001880a8770c0018208750a8259021691de3c4b8adb30a6505683236c1c0723201d8584d00f3284d70cd0f66745f0778000ec10c3a854, 0xf0e3cf41c3720e44e587421c7a40fa2948827828a0a1a636476a60296984dbaf85f2b956c0e828e1c4b1b0816e4108434d34e5a58897e5e06d0c7b67208000da8b336cbe572ad81d0d7cd59a5622ce8bf15f5e06c0c42fd, 0x4ca260622825405918da7c0b20d400007294980a5a613e84d4440f930860073b205ea58cb0908636c9c9213c580220000d934233ca1aa321000003c1036a2ccdb35f38235e088173847151b0de3e8048170291784d529a00, 0xd816959ac2094370539284eea05450b41883f082aaa5400d49b85864e024002794f620c1a80082001d901856130440b9f426a7151b0354d03a404ac201200208320822714149c11789107822602e2786b98533e33934035, 0x110c24b1b201160257826906a6d0d803980e57dabc0b340ca46413d540024001b51666d9afaf05ea9a4da1b03400e5ab83500001e083092c6c82089c50527045e2441e08986ca0602e7d09ab8f720e451b1c319c42004847, 0x6ca40100000f040e0c1102e714148bc4880b87694a03e278da8b336cd7cdbaf81d02dc619f426a94c3c242026980a5a611e0849130d7452145050d31b2e3ce1baf76051c9801039613c192f90fce41c8a365cab6038c0c, 0x5f23a0389350244c12982e02072c048741da13c8714775e07dd826013c52c5b80264058cb0b1b62e4909e2c0004002081b51666d9af9b75f0be43f1c11aeb956c0e830822c013092fcbc1348353686c01d0392bed5cf39a0, 0x4000da8b336cbe5af9b75f0c20b19a7356ceda716b06a000a00cc54204c0000736ec20b0935636c389217b34e5a56033e69c4f0dcb3a01200003c1036a2ccdb35f36ebe01941102e7046b9c20522f12238f720e44e19c5, 0x2e7151b1c11ae7086f1f42600a45e2440240b8769470e2e3ce1b907224d5001cb4a61d0871e93d01e00fa6013c8a4a58514c2828780d91a689882309642009840092c204c1ab112f6c48d2b4c1f2218c00e75ea67c8432b, 0x3e001a835210c600732e80240003901d04470417829408b70013222fc111fdae57b86b49792701cbc498bfd6241adffc0204c680cc35c6d4da4cc9695e6024002041e40080100082001cda8b336cd7cdbaf85f2b9474411, 0x250260540c6a1014bf3fb174d6dfec047ff00809000644c28c281f12ccc9941b606abccbf19f024bd8b80120000220303215a5c4722fc68839c7a035000c8985096011019a2b0b5b85c0b0332650048bf2f30642b4b88e4, 0xe627c250000ec141030470000c00f0d906a000560150820a84a8620c00183984e09a1dc158666242f44b2042e2b6cca18569a5a5b38ee2fcf70071241decc97d1032c0c800481244407c00322614258041c580d01c7d985, 0x2e25f09e0df66c034b0902676be98096b35cc0c068000c80d43b84d060078528620c01302502d02a01827336610a7c721a80a2c7d9f26a18e654ce058076034788d05209cd3587f01a002080d50b0000028900a20004a847, 0x32c0ec0030a64461c0f80003c0c02b0ab0c41800a8060ee2f44b20415a0c8b8adb62407da716969ad99b485e31a330a000d674654ce0f11a0d70d026b6b00ec0680000a2501d8000c01883b8750a81044b2042d2da456832, 0xf9d6c30c0b8650368be100b6cd10b6408c8c1d99330cb7603c092facd4250ba6b86081d8002faf9d022d833e6597833d3585dcd936e5fc640b4b66094001f3ad86181b45b32317cb7d8b34f2bec156e9632d60619eaf2, 0x28236178be9076129f53513262c16f9705f4051919242c8af58813c2d6ce9b519501a000028b70940004030c7ce8116c05c3281b56d8b617c0ecbe20862c64d6e9605d46199319f32cbc0d617a2eed99b718e5fcd9cb483b, 0x286a703c0008203382e0001e2259023055e6685ae1a05e216461312656160b12db0b40004b305614160c2b1269c580ce33a0b2000c900f5bc6502c0000ac1883007702a018208ac0ec10c3a85412c810b8adb17a0340f992, 0x40867cbf2de328615a6b525dcbd8c798e2e058181b3a2d41fc0005a5ca5f83f0007ceb602d00003c1503a89601ac142d19f0b8bc49c8780b0c48611606746548b80d0000c00f0561561901a896408b6c2430a2c4319959a1, 0x328d34b4b6a1dc655b233a2ea164003e9624811a711f2d2facb9b697dcfc5f78830001880a8770c00184b20415a0c8b88480fc110789ad2e61c1040e4174d18c287f000259890480fc0343f8445e66b42cadc0b200182b12, 0xa8188300060ee0541801e1561583203512c8102c1873245046c1710761282f0cc2f620d9597d27aa7c440008203204180001a25902312090164bd8c12f42b90417530ad945d19522e164003120900344b2040b21fcbf083, 0x34816400193324644c5b012ce5c1a5aea7e26b42c8000c41800307702a2590200d0b224185058324360c89717d20ec253ea6a262db299522e0340005901a259020885b6120b89620d4cf0b534c316d94b92fe6d86f448000, 0x12c8102c8885b65c4b109033e3c5799a0342d702c8000ac2ac1801e12c8116d93a2e21219587819e240000620c01dc0a80612c8118501f0fc160c90d82e2fa41d84a7d4fada8bee326fbd6f8595e25c17d0146465919b310, 0x12a1cc4b3051300342cb12090b70b81605f8cc82d97e5bcb7cca0f46a03987c85b0000a81587312a1342700d0b2b704c3121e216c2d80001a1658904812c810bd8c115c8203519430a5f45d17e1c0c145e97a2eac044c000, 0xee055900967d2c49021ad14e3802534e23e5a5f5bee7defc5b5967350bf05b00012cbe97e9af14e0004c00d0b2c48240960b627d719855e6bd8cf85b00027d7d1b666cbf0b209f0005c0b02fc6646d84f8000541342702b, 0xc259020ad064260068596241203f19f2fcfa45b18569c47d841697d6391f71097de27d789ad14efc5b5967350bf05b0000c40543b86000c0342cb120905f8cf8964082b4190980fcc807210916cbc44f8b600018830006, 0x372248002e50d6c4988a0460abce0396830ada99d3696390241f052000248408522fa184088e20660f93783e000014408810000144909200025972af30642b4b88e468ac1cb0b0f2d2d34d1b6b6d26e45e0000c40543b860, 0x2c22d83f8f17f62602407e25e27d789443403cdae05e342d345d320334ff05e0094440497d1b628ab0c048006220243901d044704178294080099117e5caf709792701c4c58906b0a45c4491696d45a0d2afa012001b5b69, 0x5e26b453c0720640a0584a0bcd4593c0e81a0480006202a1dc3000601a1658904812c810190ad2c22d8788090e0391a332030a024000ac0ac0542082d0cc0a84a8620c00181587309c1343b8540ea1d82180d0b2c484b204, 0xa458d7d0f6012000310150ee1800305b012259020ad0642600685962427c090f10febc4d035c0bc68471b0780e3917d32036c148090005d0c84b1852000188300060ee054068596242604f85b0122582407e40867cbf0b6, 0xb60000288f024000310150ee1800300d0b2c482409640816c190ad024024cf9091d8390048001581880a8770c00182b0540820480685962416c04a08248259020ad064120788701c8d187619430a510d00f31c6c817a407, 0x408024b8b0518c4e8068596241216e1700b63c579af4342614d03545bcb65a705e34ca6da69400b6002080cb0bc0003b8600c405403096408024b8b0580e26006859624120cf97e2123b16f01207a650c28e31c020419a6e, 0x3426156db0a2c424204b2733e681ae00d0002ac2b0ac0822590200d0b2c482407e130024b893a60a16c9787f5c661579af633e024000410a81d43b0432e01acb033236c5155e07f00001c9106b0000c00f06406a15855896, 0x6b8620cdb686cacf8ba07f000810d29985e25a182afa2e21e00001e33e170bf0780b60000f0540ea0b43b896408c160380901abcc2d99f0b85a09c8780fc650bf1a31c6249b511707c4987000d000bcd7b19f0b60004b204, 0x80e0342c8585b6c28b109081267d868f1302034000540ea0b43b89660a02406ade5c65a0b81390b6b9478af30febd0d19a11846804936a22ec719583e01a001910f16141f8221ad40868c490786d445cb4b3a5e6614d0ade, 0x15eec0081f4084800308110c627929867452011050a244c8d8be1682c80f80105b5ea335781981123f0c42fd5fe24cde1015100f80017e5e46607610936e16c00322664bf0bf1a511cbc9350703300f47603e00025902305, 0x6140a4e082f4881c80b9c50407084e9f40848000b0610220b85094a0c62785683239628057bb002094c33a290088285122646c5901f2df5f8b747f08e10c3e54285b0001c8e29c10407084e81605c72c5002905e9105094a, 0x666cc0cd0fe11cbd4669981123f14387000001c998070000a4e082f4881c80b9c50407084e9f40848000b0610220b85094a0c62790216860a2b419171372c29912fa34a16d9f19e1d84247205b000810b43052e2be8d2b0b, 0x68cd28d487f000c2cb89680e4714e08170407084e81605c72c5002905e9105094a15eec0081f4084800308110c627929867452011050a244c1d12d14829601c0e82246c6e59f0693701284933737469c9230f5825849e31f, 0x2f6c48d59a513e25c0017b1a66dcbeb1b130bc0d81782e4db5b718a6986500989f00067c8432b1300018432030825c000d92e23189d29e1200005f9d811e0005fc10180084e32341860840041000a05c10c114ae25c10800, 0x34e6ad891162bcbc0cf9955e245db59af32ec06018930006d4599b6642c2438bf97cefa1f5bed7def61ed3dd7bed7cbf2f03686c0c436e6d8f85f998a126405fabf65ea680448fc51024c001b51666d9af9b7612c844b871, 0x6be2c4388426225f9781b4360621b736c2e8ce9949a5624579788f334050961897000fe4da8b336cd7c389a7356c488b15e5e067ccaaf122edacd7979602c0cb3897000fe5f38717f4ff5ffc0136a2ccdb35f64225c49b11, 0x7be6d4599b66be34cdb947294981309f412024c4b97b106c48d289f1305f49eaa013e000da8b336cd7cdb8b10e2109781b43605c9b736c7c2f8cba3616d4f94b4be65cebd4ccb571e6680a12c313e0004bbf97ce6d4599b6, 0x6500981300027e034087cefe438bd87b4f75ef9b51666d9af8d336e51ca52604c27d0498972f620d891a514426204af061ace0d8172600bb5b73e1314da96d1995cec80b18930005f49eaa0144001f3bf90e2f61ed3dd, 0xc62791aa530ce8a40220a36a2ccdb35f1a66dca38714c23c1130314447bc5208f00427c4995d2deb8809b1134e6acb336b6243a88b8912000d843a861f411584897000028108e22f80d18ca6c08a36d3a84500001443887, 0x4224817895e14e5d9b399c6b027c0032067a670538005e06d9022e55f2be0cf9952c245db59202ce5ad78ae167a64cb230913e000050e2186020e082e03a088fa0a3396280080422688002782114208d2694a46071430811, 0xbc1f3bf92fe6548bb6b422480c63676b06705b0003566d4599b66be69c7416f2ccf9dfca112fe631789af312db4538001626d82113449a5293026101e4a44f89080cb80c993f58427c0000f61cbc04fbf933e6548bb6b, 0x36c1484890032e2f58499330cc645fc0680e586048bd000b840caec2de6bd788bf00058c410f75b4a10c997c6322f40000510420800311632409708192cc2f0001b51666d9af9a7356458db8e2022184538b6408be0250b6, 0x12e000da85a3242ccdb35f1a66dc742e55f2064bf8982e0bc1789b4178000710083826d4599b66be34cdb9f41621089a24d28e1c4e294a0c20450006313c980e5b1134e6ac8b09f16cd096cb082522c85e1176d62f45b000, 0x40013c108a1046934a523038a704308110c62791aa530ce8a40220a4c23c1130314442913008f36a1c4a38b336c2c5af9b71a625c2d1922522d85917b1062885e3f97b0f69f415d130f75f58d45e0f7df69727def85f9bf5, 0x5e02d8004101a42c80005740852930842646ba84c19327e2c58e9645c85c49d3055741ac588000845ec9f0be2f837d5e8b1000064b03192f62f84c0007aef9dfc8570ae0000502e03a088619f4146388041cb14004021134, 0x7b8039fdbfd7ff008130198090158300a1c430c041c50420b8508233e81080e822268934a52611e089847af41ea800e587c2e0d702220414004430af0342bcc192681e82158c2834d61487c0fe0789d01e000344dacb519a, 0x2688002782114208d2694a460714e086102218c4f2354a619d14804414980948b12fe111fdbdc5ca624d600e164ff5ffc0204c604d00195e8d72021700f901586b192ce5ec5b34f6d00e01e0c62c45c53c3345f604809000, 0x3722448026607e0cd9e8811206301f8006c4d9cb9890000d85b3173102000710110c220419a6c06600036b116d65a8428000ae810bd9626681f0001b728c2401e00012e15d0200a05c074110c33e828c7100839628008042, 0x7e12840b2316c67cc33345ee6dcb82fb0700002bb2322867c5b00032603c1d97b102c644080032615df480f076fa84d17c5d467cc332d1020002ba045bb01da8887014388e0ad816472c0883c0f81b588b1910ad20b5409, 0x2e20f18287c63aca4af87c00015d6fbe97d4fadf73ef1c47056c0b2408d456e97007e0f03e31963a57c5e8000ae810710110c21285b2fb6686dc1f80001e0ec2bbe97d4fadf73ef5b0810050211c404430993070d456e8fa, 0x13c8d529867452011052611e089818a2211e049f480f076fa81c2df07e5ed8e97c2c8c65750a933eca4090000aeb7c0783b7d2fa9f5bee7de388e0ad8164c8ccf8bd3021f1782f53585c1f883f694d2d6f16b07e0002ba04, 0x60ab6cdab0b5b8580b80382f61b5889172d02f4d62fe5fe6385b8005e0c0cc70905dc6705e8007ceb61860be0da0e0000970ae0281701d04430cfa0a31c4020e58a00201089a20009e0845082349a529181c538218408863, 0x39623c5b97b0d40e08f97c2c0c598288606e0c856a6806e0002bad85b8810710083961b58886922e1fc438b72e2214b7305122400b82865be3e85b8004083880886116e1296fb052e02dc0000516e2dc003e7408b605b994, 0x1072c308f910ca15340b80dc09554825000c2c34b456226dc699462f6820648a20700004b857024c2d6e098408028710c30107141082e14208cfa04203a0889a24d2949847822638218408a000c6278502354a60c433a22, 0x4fc2702580082012c258000aec2d6e098408388041c5022184190ad094d18db8ff04ac44d4b4e61e6e0b091763e6e4b436b334bd46698063ab90b2025000d198597b4102f8be97c61e09584b1035009400057616b704c0e2, 0x15d85adc130388041cb60a5c1720861f2580e09c50221858884b5f0b9d6c86d06c6108baf75deba0b419c31c398483314100cc3700062215d85adc130218b017036e3fd428516beba03686e30045d54b1e2d012c46286, 0x4608a40220a12e0481c05740823c782264420dc12971616b70b2b112dc1b84383660a580b81ef1fe12d8eada06814536285104115a004b00015d85adc1303e42584b000b65a71a90dc0016e30b0ae095829600dc5ec5f025, 0xdc0d84384b2a6b9c5906d10a6081e1171224018fa860663e9a031d08a048000110c20d8438330660000502105c284118c33e81080e8222689347100838a704a50610228003189e4c22811aa5306219d110a414672c0804f, 0x444069122a20340004b8574080281701d04430cfa0a31c4020e58a00201089a20009e0845082349a529181c53821840886313c8d529867452011050314c23c110a264447bc5208f024c2d6e037070094b896560ac44b016e, 0xe0590be0293820bd2207202e714101c213a7d02120002c1840882e1425283189e15a0c8b89cb1402bdd80104a619d148044143643a25a29613d1914803a088349b80942483f9ba1ac0f987812632b90b09e710c82072a68, 0x3400040000234acc80d00005270417a440e405ce2820384274fa0424000583081105c284a506313c810b43052e20c85685b004c2c38164034c441f2dd0bab7c12af519a6000b80033e3b0849b704a0002d802616810b4305, 0x2e2b6c3f1a31245a5b50441e26b43c0170006e40badc004069853220fc68c0084435abc4cc35a6b668400800614c883f2dc4085f8cfb4b5e26b5b19b3378cd97eb6d002638b8ade002000be15f0024098e12630abd19635b, 0x1cc05c001b822e01c0007500c0542a0560821d82180912c6e42c8072900046093e2f837d60801000188300060ee05404896408034b8adb0fc68c491696d4164d28015f501c0b97e618d28bd84a23238c068000122590200d, 0x12c8102417b15c8205d1850520000680912c67d91aea0905f800817110308848ec60a0680d0000c40543b86000c259021710642b47201a0000a83984d12a1381580712c8119d17c2c0cd99f3055ba5b4b8adf5f464c430f9, 0x2590200901a068220296140bc008076745f19b33e03eb700b9602da62182b652e2be9819ae00200017801052c280680903e6497501703e0001480d616c8c0f82f0000687880d0120a585b230301644419e6980a40001a, 0x8cc8c048f33405084b2045d25c58293a2e01ad5d817000188300060ee0544b204002ba4b884661616191923668c16038e381300d938092feb781b087304035738090000145c80d000005912e90d4259fdc027f8ffdfe809, 0x2e6057199406c21c068170000147581700025902001246ba4b8b0580f0259106a08ccd185b230b00240c1a0686c35ab1a4330cf0b534f02ebecd333d034d64b91785fc02400190362c080d0000ac2ac2a0750821d821801, 0xee054008176ac0244b204246ba4b8b0580e38e04b220d4119892e33280d843b4701a6119835f5dcbd8d29a331c67403b636d05c80380009a188300060ee0540489640800491ae92e2c16038e3812118db0516a6cc18303d, 0xea259020015d25c42c3050d65c00493a5f2b6897993578d0ca280d0000244b20400248d7497160b01c71c0908cc880bb5600e161a399330cd0d86b2b5e2bd8d2990304cf16f3182d46257f2ff2f059db400700018830006, 0x1561901a80912c810009235d25c582c071c63189d1b6354d4cc02df69e178ca14053605c000561561043a8540ec10c4b204002ba4b8b050d65c00492380f0249d00d36cd4d831801604fd5d00d000158558ac0821d821854, 0xe5c006b565de6d8289b16a6cc1832ee07b036070170729c40380000a2280b8000ac2ac560410ec10c2a07512c81000ae92e2c143597001248e03c0927411806b122d05b9868175f2b6897980578c78a280d0000c00f056, 0x40f9c4b0573241788c09300e5bc89a95012002080c500e0004b20400248d748462e2c1603c091c702c048075b2b9cca18264ecae071a081ad59a19b6002000268770c01880a80601225902001246ba4b8b0580f026058e3, 0x301748f84a07003c0b000038004280950601d82f84d09c14c2b02b0e60781500640815c4b9e70126d459c06004b840a00d0000180a8010602541a86409a1583b04e03c1503982b05424c010020003640b061022284a5063, 0x3ce6048d31911a3040b000002fe5729b57f6110073dc7bcfa5ff30c7c0fb2003e27dd009f23f004cfc9fa0167ec0605493b01c0003106000c1dc0a81e0ac19055835060005fc80e7b8fedff400804099729b5408c156e971]
private def c_0_2 : List Nat := [0x63a65cb20855c8060000011581042a0760ac1d5fcbfb01cff1febff804099729b53244a40b0b130206602c0402c0005602a0381042a0760ac1d4280060020900f05f0a6fe5fd80e7f8ff5ffc0204cb94da8b23244a4090b1, 0x6ce1004a26b034000008ab0ac0c00f06406afe5729b502cb7185bfb01cff1febff804099020443586800c0190bc650a02f02e24e86329b030000009091d86dc0c80001c5edfcbfb7f8ff5ffc0204c811728986221b4c0117, 0x2e26dc0d345034000300060c40040a8777f2b94da8165b8c2c07204030d717a17060a5c42501a68c06000005034068000447f2b94d62f003460c0d0007f2810222e5358bc0d0af30fa0c8b997b622688cd1a96d6da4dcb66, 0x6101480b00006a078180640022ac2b0447f2fed729ac4082c8da80e7f8ff5ffc0204c0580c3450700f0a32f0034064d000e0001580f0641560c0300060c40040a87701cfe5729b56165ed6e0b2408d717a1642e0cb582908, 0x5c43a89222410ea553b1070f6a34038000381404a85f09a138298560561cc1500601c2b02085403c1d8320300028102b9b51666d9af8973ce025eb80d2bac44d39666d645cd59161a66dca3be780c050bf89f17e29ccbad9, 0x2fa5899aaf02ee6c8d62fe7e2d89b09690120000e05000c1a0160730ac138268760602541586603c004208550ee14c1202a15817c3c84c02a811ebbe70ae6d44b8b33ce6d8728096be888db80d2ba5bc039136226ac0b312, 0x4bc00a17f368b8578970006000070010aec2d9199f2fefa56c00f076fadf73ef012cd0069b75e0cd4bc1ac360bf9f8b626c25a4048000600040f0ab0c81581e0d301a00007001616c8cbf80f07615df4beb7dcfbd6c19f, 0x14830190000782b0641560d41800136e518d80136c2c44d3818000004031b5166168db3216beba0068020286498cae12be0580002a0381401201e0be14c0300e002024da8970e22cc2d1e71066d8019156beba06880d, 0x6221b44283322ecd4dc9a967a00c0001e01c00401816616c8cbf80f07615df4beb7dcfbd6c0b233ebc0d63f1030cd00c858328635a53612d20600000e0c41800307702ac2d9197f01e0ec2bbe97d6fb9f7ad833e2d80c819, 0x3ce5fcc91296be395889b74446acd389922c5380c80000200cb880d02c6d459b5f36c0600000e05a0542b0641561dc180010aec2d9185830c5fc1f8160000043b81505a038018160aec2d9197f5b003c0c17101a1616f334, 0x1440640000e05a0542b0641561dc180010326d42bb0b646058cf9a030c5fd94af507eb7da910232857d9ab0f612c40d40160000382d019616c8cbf8190000a80e05000c1a01602b0cc004260ac0aa0382085a16625c011b6, 0x82130008301561902b01e01c14c2f8240cc0ac1606800c1402a01c05400c0c0160126d44b87128e0085985a3ce20c6d01436c5fcc90e522ad7d110d1032265780bc36848578803000078008300ac190558351926dca30d3, 0x6a80600c00001c0782b0ab0c80d42e1435380600000e34267daa0160000242b81400000c038020120001501c002140030680580ac3304c0822b02a9b512e1c45985a3ce6d872b5f44403453002004000038030060002a8ac, 0x260000700103c158320ab06a0c02bad801e2c81019f5d4068c1b5436e5180981300003d9697c6522d5a8b193280800000e2fe6497501a03e0002a0760ac1d4208571302c45801a00003855856060078cf97127431806816, 0x158104070750a81d82182000404d6e05719acb406171274034b716a2c8c14132ef0d65e5b318c5dc609aa12c284aec148000025b8370260000782b0641560d41800e00200809adc68a0e00682519a0800001f01e04c1d97b, 0x280094669712743194d8200000a80e05000c0380082000404c093113ce0a4cf99522e060178b30666ddaa35f334691b5829000188300060ee0542bb465f0128198000020782f85301c2c88d02d05e0020804905a00055856, 0x404d6e0202ca15c613052f68200cb450945f46097c5eebc0bd17702e0080000101c1dc3006202a019780ad064d19879b73645a4b5b6666e659aa35802e0e534817000038008ab0ac0c00f06406a00809adc0400a4ca0cc, 0x58078008090480a80a00e030008b8b0501a3189d2dc68a308b8019018098448fc10e651438981366013fa7d5be0a4148008203281480003c0c02b0ab0c80d4133111985014d826000038cf9a0018064000150ee01830062, 0x3ceb7c8bb4b05e59ccbaf506c000038030280782b0641560c0008092e20600102903e0cc2c2d801e201750811646816f87c0520002a0760ac1d4208572e25942c0191302c4580330001585583000e134270950e61dc15803, 0x16067d9497c278af4098000ac2ac560410ec10c3a85400215c0c81a324360ca1405b047c4d1243262c16f9642e0c4184abd2d64f1a51a2674428cbae60340000082a03800c280060280240f80f0765ed6c0130242058886d, 0x78518188f0442888521615cea781a0b44fab4037834000028108e20226140d0cd0180e8cbb3e068209368340000144201a0002b00a0561560242080e0ea1500187608607c0980f0765ec920360b0650a001a6a2ba854993, 0x1fc6140d06c19aaa41d0fd05099c0200002425da31940ae81203adc61658070869674028170a104208c619f40840741113449a5283081101080031a60272388e0a6114672c5001009e8c0e289e46a94c33a29008829a28d3, 0x68c80022da5d06100200001438861808382084170a10467d02101d0444d12694a0c2045000634c228ce58a002013d181c513c8d529867452011050970ae81009346328d146983c0628887dadc6163c11308f662c807308e, 0x1042684e00c1300a8a50c01acb00c2206ca5900894d2a2c058080000c00e02a03c140030010be14c121b768c34c2bb055cebe0b80c2308b7d720040bc79c8d118532010000975b8c2cb017068c048050e2186020e085e, 0x116014000010aec14612ee5fc059780083586202d00a000260061805c8c74b20080001dc0f0560c82ac1a83001c0042684e02a018300620ae6dda30040642b42503804abc0d80085ea68044b554d20e5ab9bb5fadb8de004, 0x6b0a2ca49bb020db808a6900a000558110c4198320350ca11c0d8275aea905d8110001e855212022002080a8020001782f5340d60ddafd6dc6f00580009a018310a50c01300a84100a9a41c80b6a8a2cd006b5ea01400005, 0xc400c098050701296e2e42c8c40b696b69c0280000e0021883007700e00c048135b8094012f0008d14ca346364028190ad00a014000010821342704c0ac150070ac02a019a285704abc0c69b200a02c358c201868044b54, 0x4180351561902b01e0060503106000c1dc0a80701204d6e0051300e1780081825ec6117a2f882182af52fa5dc2518002eb9004000012050028135b8b900517060a0280001500e0040483006a2ac3205603c1dc03060, 0xa00184a87309c1341582a00e00c1600103c17c2980901c0a409adc00a0484c1e70143e44300450a0084d8dd05a020000140380040305001200c0382a0e61344a84e05604d6e00400a048f380805ed7c598981f221873004, 0xb0b71a29653280980880000801c0680d0000102b0ab00e4e80800000801c0f03018c02c00005028c140500000801cb88050000a80e05000c01c0484e09a00c00808026014052dc024010f38200045ec178b80080000e014, 0x120ccb297068a064132da018145aa80200015c0b182018d50d000c0000440a81500000c048155b807c4081500001001813028008b28980186000a80002600c038020040000200900e060098000280240680301601002810, 0x3e01c00002012b700100000a038208ac25801400005002038aa8060000043302b444004000010581a072801000004030503ce004000110380a800812002000010095d4014000070140500580400a0400a80300403426808, 0x180280302600800855158104261f9002000038020082000100000e0080780200000804803]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2
private theorem chk_0 : checkSymLeaf 746529 1685152 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1019 96 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1685152 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,5,4,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 1693344) = true := by decide
private def ptags_1 : List Nat := [0x5e471000564710005e27101001738b, 0x5aa71000568710005a671000526710, 0x564810005a2810005ec710005ea710, 0x568810005a681000526810005e4810, 0x5a2910005ec810005ea810005aa810, 0x526910005e491000564910005e2910, 0x5ea910005aa91000568910005a6910, 0x5ed510005eb210005ed110005ec910, 0x5e461800564618005e2618005a2618, 0x5aa61800568618005a661800526618, 0x5e2818005a2818005ec618005ea618, 0x5a681800526818005e481800564818, 0x5a2918005ec818005aa81800568818, 0x526918005e491800564918005e2918, 0x5ea918005aa91800568918005a6918, 0x5ed518005eb218005ed118005ec918, 0x5e452000564520005e2520005a2520, 0x5aa52000568520005a652000526520, 0x564720005e2720005a2720005ea520, 0x5aa72000568720005a6720005e4720, 0x5e492000564920005e2920005a2920, 0x5ec920005aa92000568920005a6920, 0x5e2628005a2628005eb220005ed120, 0x5a662800526628005e462800564628, 0x5a2828005ea628005aa62800568628, 0x526828005e482800564828005e2828, 0x5ea828005aa82800568828005a6828, 0x5ed528005eb228005ed128005ec828, 0x5e473000564730005e2730005a2730, 0x5aa73000568730005a673000526730, 0x5eb230005ed130005ec730005ea730, 0x5ed538005eb238005ed138005ed530, 0x5ed148005ed540005eb240005ed140, 0x910620108906201005ed548005eb248, 0x89462010b9062010b1062010a906201, 0xb9462010b1462010a94620109146201, 0xac462010a44620109c4620109446201, 0xa9882010bd062010bcc62010b486201, 0xbcc82010a4882010b9882010b188201, 0x9c4a2010944a2010bd082010b508201, 0xbcca2010b48a2010ac4a2010a44a201, 0x9c4c2010944c2010bd0a2010b50a201, 0xb50c2010b48c2010ac4c2010a44c201, 0xace22010a4a220109ca22010bd0c201, 0xbd083010bcc83010b4883010b524201, 0xb9ca3010b1ca3010a9ca301091ca301, 0xb50a3010b48a3010a48a3010ac4a301, 0x9c8e3010ac4e3010944e3010bd0a301, 0xbd0e3010bcce3010b48e3010a48e301, 0xb5243010ace23010a4a230109ca2301, 0xba0c4010b20c4010aa0c40109a0c401, 0x9c904010bd0c4010b50c4010b48c401, 0xb5104010bcd04010acd04010b490401, 0xa24e50108a4e5010b5244010bd10401, 0xacce5010ba4e5010b24e5010aa4e501, 0xac525010a4525010bd0e5010b50e501, 0xb5125010bcd25010acd25010b492501, 0xace25010a4a250109ca25010bd12501, 0xa2506010925060108a506010b524501, 0x94506010ba506010b2506010aa50601, 0xa45260109c526010acd06010ac50601, 0xb5126010bcd26010b4926010ac52601, 0xace26010a4a260109ca26010bd12601, 0x9a507010925070108a507010b524601, 0xba507010b2507010aa507010a250701, 0x9c907010ac5070109c5070109450701, 0xbcd07010acd07010b4907010a490701, 0xacd27010b4927010bd107010b510701, 0xa4a27010bd127010b5127010bcd2701, 0xac528010a4528010b5247010ace2701, 0xb5128010bcd28010acd28010b492801, 0xace28010a4a280109ca28010bd12801, 0xace29010a4a290109ca29010b524801, 0x240000000c000000040b524901, 0x6c0000005c0000004400000034, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x674000005e4000005dc000005d4, 0x79400000784000007740000067c, 0x89c00000894000007bc000007ac, 0x8c4000008bc000008ac000008a4, 0x904000008f4000008ec000008dc, 0xab400000994000009140000090c, 0xaec00000adc00000acc00000ac4, 0xbc400000bb400000b0400000af4, 0xc0400000bec00000bd400000bcc, 0xcec00000ce400000cd400000c14, 0xd1400000d0c00000cfc00000cf4, 0xd7c00000d6400000d4400000d2c, 0xdec00000de400000dd400000d84, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c, 0xf3400000f1c00000f0c00000f04, 0xf8400000f7c00000f6400000f4c, 0xfa400000f9c]
private def c_1_0 : List Nat := [0xa8e40caef2e53ea13098cca66799b1f96eda9c0ed17913c80128090f8816ca337e44017a1510128c71cc92441b0b28d565e9c0026d389b001ea7931b64f2006dc10cb90004990f8f, 0x907c7320572be220e0d0160391005eb07849246072824947a3f79072bef200bd60f08fe3f646e2da1dc9230394124a3d1fbc8395f720023d6e0ab8802e5719c000dd7ac790aa539, 0x9c5c017ac1e116edabc8ed28120fc815caf0706a2f170010896dbb9002f58fc1908dc79753fadd842e5c1989a9c5d2eb76bbde2e591251c59699099e4017ac1e116edabc8ed28c7, 0x450e58e281dbd6ca00100656166003cdc660b2802737ac7deec17cb15c2c732b2ccecd36b10026131b8000f2dbbd63f06ea7f5bb0972391fae0cc4d4e2e975bb5def1172d90532cb, 0xba32eea94bb08260004a024241f5b4094ea32b97595760010077241c9556775005d18e39133cee800140edeb740045dde81bd54b1f519c9e482cb2dd3ea13098cca6736b926acb66, 0x5b9e5b6cb2cdd5353559c91eee32ba2412120fad994a35580402001c95566b3005e8416644c90af35004d26f35988022eef40c0ecab7bd54b1f519c9e5b74fa84c2633299cdae49a, 0x1846e6a003cb6e2f623f004e57a3eaa9eb52c7d469f50ba06d6e8a20cc000da81990ae008bbbd0339bd63e07655bcc26333995c0022100801df17bd63e733098cce6570162060765, 0x3cb6e2f51b15c8fc013953ea057984dd96415bdd528c71cc9244f3718595e1a7a394be010045cf2dbb11f8af30bd54b1f51009ca9f50b9204c8b79ab1eea3b20266488bb34dc0039, 0x81a1a49175b9b882cb4516c3a19522a0c117000050d24bd63c7258659e58ec5492cc5139768b63d1f188392717005eb1f70ba4ca6333598024f2810ca4f2001e9616658005eaa58f, 0x902141f8e570740011582501e2d8f160013e488f4011700deb1e86924c16e3d1c9603a993cacd8f39194603a000e8652c1d000050d24bd63cc84175460b6990c845613000006f58f, 0xdeb1f83753fb09863892ae1874cb2e658899e26638a9de327b8d1e96231204283f1cae2c000037ac7e0e2e1d6d15c82ea7f6130c5bb861d3332c44cf1331c54ef193dc68f4b118, 0x4b001020f86258001d00a187102769e10c00bd21645231c24c301a580e000381d31c7000bd63c3a58b1128fc9965a050c0607c310c000e806f4b04902204859148c701a49a18001d, 0x7a2b430170063d50b057248181f13269144208c84206a532480099658452cb075002f58f0e962c44a3f007068693ca30b29c39c7109965e27158bc6a5960ae0463a0485430000c96, 0x5e004006616aed6600c784440194d10970540619922e11b95000d18c950a800bd63c3a58b11290c7e751c6a551a7d4002387a9f4f0d94918a4939452cc50c7133e8bae174a8cc217, 0xa0d0e8945a3d22949fa58740001bd23307846be3e8343a2516a755ac566b55d53d782e00bd63ea4010e962a3623f1290cea38d3ea038923d4fa786c98924174b151282859c84d431, 0x944aa572c96deefb7ebfe03025d7aaa870546510e5c882a002f4016be3e8343a25142e1d2ebd5558346612f77dbf5ff01811c2bc352342998211d90a04a800c10587000bd005af8f, 0x7a37cbefc2c2d8502764160017ac180519842a381458f6bdeefb7ebfe0302385786a46850bd068744a2ba1e8df2fbf0f8ef409e0e70a2c0002e1d00b5ef583466131f41a1d128b27, 0x2a381458f6bdeefb7ebfe0302385786a46850bd068744a2ba1e8df2fbf0f8ef40bcd5d2107324b0cb77154aa00bd005af8fa0d0e89452a3a1c0a2c1a33097bbedfaff80c08e15e1a, 0xe8d96c7303c4e2c7e00802f4014660f08547028b1ed7bddf6fd7fc060470af0d48d0a17a0d0e8945743d1be5f7e1f1de2c40874aa676da40fc2004c0d2ab61d874017ac18051984, 0x100800010bcbe814eaf8543b721c001169a110740015290d516150049a7e870b802f40100803077bc7805ae8ca0e12fb43bf512ff45c06042e5470289d0385786a46f46fa14befc, 0x1b94916860005d004a45264e2787e098ecc7618f8b0000420162072a155da108720d05212a8002e784caac94738a15400010d44d08859295000025805400010bcbe815fb38e02b90, 0x430002e018b01d62ed650589f0f4e9450e000b806bf42a0832150541990aeb7420d26ac74300100082a87c06588a218180743b28a04f4e94000773c2b10e000b806bf42a0c15ff90, 0xc0b9c4b83499d46c90005c0304661493a00084361c83490010c7f01ac40e54491cdda1086c3906860005ebf42a0a9d57342dccd6f3210dc12400afc580eb10fa190e7756aa5587b, 0x549d6102a5ba28d2417435c0017009486e8b64800eead561f558000b8056c8e281fc06b10395124ed39aacfa9d64c0e1a8428b6d14345ccbccaae90039720058a06cf205703a031f, 0x4d9689e000b06e1e87001dd5a7c4321800773ebf50c000b8056c8e28219731603ac43eac4383214ff41b26084b45bbce4246bbf1f6f04c9d4a3086d15cd2e83a8002f0a8b1ee9cfc, 0x5207124dabace0b058001e188d26c00014205226ae0c4681e0e8685000012780cfe11818515e074921c00018b01c9e114340d5e142780018118521800208b01d0cca7693d0e9e, 0xb715c68b73216d96ac0029d5423438002e9045908ea000085c40384822d5c522c909194c4fd34884b8219da21107a06403800078701e002d91c503a8809e7f01a1c70af039501614, 0x3aae0dc5c4e84d72b76d0ed0851b332e222802bb5890d18b2400173892996b90005c0275b9cd2db3899db2656bb85aad0ac052e0b8654eab0001700ab0ae51560002e0193ca2df29, 0x2923298a2a692e084f04364341b1b495be006b9b6061b6c80c9e4f000056eda1a35c0017008507e3857288ea8756324967e39330270328b2cb7711d8a1b2ed3f8b614870005c02ac, 0x43802360d854780990700003c205804c1f1b6e002065707c823c2d648003cdf1028960141f8280cb8649b954237d3ec4ec43bb65b8362faf076287b2f000010b8790e141fa411675, 0x6887944cb55261585b38ade143b26365c0003e9ed54df000042e840f241167546531454d0d92db3040413d78000b8043c1443b7c40b0512f1928428d99b8cb7003a420d779f4f6aa, 0x1fa4116754b949194c51534970427821b2361d4949e00008790eaf0a0fd08bcb3381b8bc000042e5165a103c87578507e20b337ddef706b804628758d9b2e23c1816ee0000042e51, 0xb81c665349993c0017008507e1e43abd784f1032560a281bb80c0a6fb0d709d069964368b24785f6349d86d3603887800bc0f0504013582881ec90501a18c9000042ebc0f21d5e14, 0x2ca32988a10d3450fc259d84cc3438003c1481bb8ca1f2aac5b21a1b49526000b8043c1428a29323b140d1b2ed16c85a23149840ca98851310e000ba889e8f45104ca000b8a0f2aa, 0xa09051e325e365da8011bf44e7762194003f1b495ec3a11ad194565e0010e1e0a0fcca930fac4aad90d0da4a650005d16752ca311421190a056f1498002e1e0a0fd0f037724d1675, 0x498a188aa5116cca000b8e916b42b311449820a293228648003e1a58b1000176caf0b2c3618002e8b20a89d0093491970d336b0c008a4c8c850ed5e0002e870f0507e654c928b342, 0x1f8503d251d194b28b5a310ac9811bd8506247994003a4526464286515968d62d194001700944768a0f0002e010f0510e6528a29783b0a0002e870f0507e656d30c6d25649651499, 0x80240ea0638231ae65000082e01328d87e1492a1ca4935a08dec7d313bdc21337a410e006526022b40005cb2562d35926001b49474651fa2d68200995930cc119f5ec87000082e36, 0x360002e010119428842886c76cb5837c32ef7b9b10e703038c76005bdc40d1143800043f0a2411675361bce0494653194e75bd34466138becd800008087e1432a1d081b580641edc, 0x18af4ca00191ad1e4f000086c1476c0846803fb6a2c623bbf476000105c7e141b194761e81bba4a6c482e1887ea15049e8f451046c00011946c3f0a0ee066c482e0143b001bce0e1, 0x8add6096618012c06401fa2a96000086c3f0a3b6043b11ae0de706d3a4f0617e8ec00021b050ca6f3823dd2877688c50617e99400020a0b49e6a90a1c00021f851703b1693e426a, 0x619a862bd379c1d265000086c3f0a3b6042332985fa28311e16e2300194e0625ebf44e65003a4de905c2f6e227143f4ca00010fc28651d8b5866a18af4de70748ec000290c7c646b, 0x438005a23449208ed6218eda8621f96dcc68303c8ca00012a87e000085ddccb288ec00024a0d800020a0b400020b804283f1b0eca223169957887908c57a6f383a44600010fc282d, 0x671748ee6691159c00653c88e4367398bee20000944a200009188c00054462d1b22490476b168866564a659ce007985ccf22f99400649003dc0003121c7ecc4d084268a6480004df, 0x1432400ce71189943f2396dac8c2d32592006928890624c38800ce2cb4944484c185fa5d3e399986940c819c000b905a4000b964b2003285532e007a31452015ac99cce00388c2fd, 0x5ee4f0000042e5275001989a71b8c003b14036420e71b0a100671800e6046cae1b63c718000491488019ce3670002f28718002f276700004a9548002ace713251ca22db807e8a, 0xa33d40002a23d00017a1bcc0002a0b500002a63240065648edc4e3313287e472db59a843731a0c0f23280076e2438551ca22d9b87f291432114b213bed52ce48b8dd4db781357ce3, 0x1007d2a211d9a4572036801d44b2236c8800463269a880f875d45925b6e08b236884766d0005c964b0040594482390dad0100188c25d7ec04008da5c000001a4bfc0017a43f80001, 0x36c02a865169c2029f7307d2108163bc48fb7d17e1c00008d610000154e00006a231934d79bd1eafe7f9b45b014fd2cda000127d3e00463269ad479bd1eafe7f9960101741b4881d, 0x50922000095d1b0000e04b60b06a4a1b0f46800fb7d17e3000462d51ae601c082d0f5486a4b130dc5d14e6000046917000042e518980201542fbf0c2b613b20502b1dc3c008c, 0xb954060803c5094993c3b4181084c2401025b05835250d87a4c008dc8e041a761a216058b150fd240001cab1691802351b4444898736544801020d3b0d10b02950fc74893e64512, 0xfa2932917340400173cb98006e690ed32771038148c1001a4c9203b800ca8c64d34db0e73405d1188917e1efc3b9ce2cc10409cb06d0046153128900225249301e2c7e849522400, 0x16c04bea41296c76997017c002d94b398ac612be9f87c13a696cf039af84a00329b5a5013717de4771d9f4b69a94ba9e0ce6daf98c7f13afcbe00753c1e0007e3c8b6691dbc80020, 0x543ddf2187900004a854000b7296734841014508c5ac731099f877001b4cac12dca59cd22f985daca23b58b4537e1dc41014508c4cc72f800ea9a4f0a8348a9286cee00369b9a465, 0xbcc8da000bdb0ca000bcccbe00329b5a46e6096e52ce2faa4ee7579229f2ed7e3c4341b303b0aea4070200d0b2b80182772dca59c7d312685af048afa34f9002a4802a63a684cea, 0xdb6a4a083b2162b903f1d800401331dd80054bc91eb7041da050b0d06dd9250705a36c1001d4f69a753c1df34b697cca6d60bead42c809940002b44040002b83e800010bdad8200, 0x438d93423203a8b242782f964db269d800172110800752bca59c767e2a0fa9a753c1eec147bc84a613b00032da0401a2ac1004a59c752bb044a6176b29e2477623cec1a49a78ec00, 0xadd0e00006deec0005e70c10000958ac0021df4363688cbec59a1c5b4b7910e44cf7540010e15948fd9c36118a18c9147adee2273c0193aa98584c1a0e90834007532ca4ecce, 0x47adc401507a5a40760015cec0d1c8001a200fa3d46e67d244da231697d8e261cab1f85d0680004a7560004c7b9a1c5b5221cbdc72004383550d7731c51f71b9ab13ac1163b21c0d, 0x9b43c46c51e8c2410e8943c00019e44800019d43800021e8f4010e903b0610f6288dd8001b2fc3e5587800764a4c8802a0f4b481ee000b92894001dc8a26997bb71b80001599ee00, 0x2f069489e22b7000fa3697e6936874487a231b2fca0c10033a112977888ec001d9d9b8da7bdcd82ec15be8da5f09cd026001dc3d3220098546c0f11c818a966d48a6a130044db44a, 0xaba900001b0a780002b027000dc9015c72131dbc0949a4c83c2b1b4e022041670c95ec5e0d2913c45228002f6376000ae39099d476813b305e04a4d2652c158da7011020b3864af6, 0x89a648b020d8541e96900b80080046402b200791400571c84ceadcb23b08a9c83a7900fa3697e690078d5948f6adc3e30733e2fa0a9d170b800acaf4600001ae43c0002acbd80001, 0x2ba31aec9a69f8324a379b176234491c92d629bb4c6616791400b86dc2072006bc8a2e8f198540c198886400080dc0866002b8e476133a8b9b4d75bc8880339ab1c5c001c8ec5d22, 0x1d114002e4615daec9a69f872196a3cde84a4791440088112608441640641695cbd41efe8d9f1fe68a5c7cce4400009407c0023c408b1c059c26c220b56444003aa108b248005ca2, 0x220f8aed764d34fc390c9288a9938c02a82b3c19e367c51954345437c700ae83442c8a00012bcf8001c87c2c4933c10ce0070c64ce67003b604783c0007020044082d25360696c97, 0x228554444769e0c6611dbdd32ad7c26c5c0017230aed764d34fc390c915446c0a91094858214d12ca140ed328107c80880017230aed764d34fc390c915446c2511ca6d6298005c8c, 0x6c8c9007f6114c00154c8ec1e8382276192203368d62d47289b2323730964b8260a5684c000b90e4441a0a426a16a39443164319cc45003bd98ea22000ae2e46325af4d251f83239, 0x4493c64c35991c002e228ed065a2c984d46b6a91d124f1930d665a0020c2a8e5114c64d247adc1e0686184002e1da65064c299a8d657448c986b32d0005c6a23b59aa5a2b8005a8e, 0x228b8cc0c5191c002e228ed065a23a64c66a3595d123261acc8a00418b51c32640e8631d912164a63001147615171648e8e510c9a48f5b83c0c96254188e00171147683351adaa47, 0x62b185e46000803e105895c002d22128568f45190b2e834919a6460023122640fa3c94754c8a894001720c8845089a8d64f4791e3e2b63929327d3d899f8260023226da253049400, 0x8500db2b60d8788c0016898764517208184448a34fa7b673f159292f3a072603d35c6400228b8222616918187c4a8c96c5503c8d247f130008a2e418444c4616c7a3e682bba0ea76, 0x1d8b4d5214119818444fa34f6ac120e0ea473b8980026228b85a329095c207c231556c0340180105816800b4be82b509390300002f422d00062c84b900aa00228b84c3290840f903, 0xa1bd7090119985a2e168000401b8c863e8315a518e095f9f9b4849a8b800020a198de905c5c446104a2c112d70710d007e8f3422a2b273445a00012bd4a1f05251ae0a000b88a26, 0x85d007e83d097f41938d4592877ca4442e005c45c3e401f97e2d0000802170a3a4de23482e2e20a168b9007e83d097f411a0acf2ee0500002026d35d08947288012c4810b80002, 0x93d8e5164948b044ef160002e01421486eeb8c89106cc17000020205051d26f118b5b6de420d5b4e44a1406502530705a00010045a2e6d35dba844a39464a6168000e1a810c80002, 0x35b2cc47011a0a42d116a2554432db9c6400090414c2d000084614749bc142d330b9b62c6d35d6e94638c9061290a98200a000042e5177cd454cb1900004010ba00fd42b02fe8361, 0x48395b66b160803e092bb1162ae90860cd1073814830d659e812000108c28896f921962c0005c02020a028e0db3588c590328b2c64ef6f890547b4529c400c53484202a00008280a, 0x51c0d6094214a06ee09061987a3dae05c240629c1200410b642180005c020205050d609423b8a42344b7c90cc1904800020a028e0231524012ef1904890890480004170a028e02a, 0x1d824000172a110b250080090621da641f203239c865d6687c0002048501470118482f022801dbd163f86000120b869ca1700005081c42a9a4a1a0b80004af5307c24000b8040414, 0x310ec46000506040180009824178100e12078b0800009330311a18000244cc8632f47c1400098e06f7482800260482400021185014700486160892407ddaaa00959ac437396d32e0, 0x5050468c648e69a043f92c93020eb947e3a0fa243e0013025d2e75d2356a1811a08d6441da1c30001302846043fc08023a1b2259c939487446000ab4814b81cb6c6c401e229dae0, 0x130e5ae803f456280602a945800050507f292eb39f636138a800150507c46243116c7e1f00348769970090002604a3192021cd34fcc28b45c0b03600ac61201180004a1010004c15, 0xa69f808000c1983e2905050542c2e8b472040e994b24d6681000365409dfa2d0009828ed65005263a1b0e43a041600012150c1981423150b06cbe543c026904d1c852db768f05200, 0x4792856180002840290c00014183301040290200012263e235226f0b8e605233f8a400090c19814140222122431ca2594272ebf55862108a6e24d0e8100018330283e044632472d7, 0x148186c31158a400c39093c56001302872180aba5ae803f16939156a2780c2a7623c43641d8ac0c0013060086b1d989c43f4c344b643738a400260481014120c042431f41844d644, 0x50503e8d4410d12ca2e9884efd0f80052180a81015218fa04882b1c8183e646488e9a74392b0080004898300490c7d0244438a42afa460f4da248917dd30e154c456000c0101414, 0x11448e0a81876133a9011eb707a5a40060001012a24721d500d4d0fdd459213c050db592f89a0600098120a0a06052040fba40cfa463147a6d150bcbf319043a2404000245218, 0x114401674a40cd7050ec267524874440f78004009a7790902db83a001e00020194401674a41a650500008a200b3a52151216c0c00020244ca2470558c06719b9c0d25e0e80201, 0x72069b309030001204008181a7532ca44ace792a5228f5bc981006000980809748042606948959cfd48880845e4d0180009098040c9110170849a0300026751db5c921d1103de006, 0x104ce80101803025b498351b6c016160e34c703c1b028004c04463269ae801018027e054096d260d152360585838d31c19878140003c24a80a0009808010323192026bd34fc19, 0xdc640c00130040a7c0900cdca5430200600008980ed80d42525163f8140026008180a6e0905df2ed008004c04048051802050140ed88b06a347f7682ce695562ac420500150160b, 0x30140a000189804020000c08a203000080101819066322184a6872600c000400824068e1da1c8882908c590c67301800260200db2b60b9b80c1a72078360300098027c528302c11, 0x10020290804000300a0c02000180504040000c08028e80c0002008182002000100c020d01000060200c384901800068c018000a046c8100002]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 666115 1693344 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 464 47 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1693344 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1496496) = true := by decide
private def ptags_2 : List Nat := [0x566710005267100056471000524710, 0x5aa710005e8710005e6710005a6710, 0x5268100056481000524810005ec710, 0x5e8810005e6810005a681000566810, 0x56491000524910005ec810005aa810, 0x5e6910005a69100056691000526910, 0x5e9310005ec910005aa910005e8910, 0x5e2618005a2618005ed310005ab310, 0x566618005266180056461800524618, 0x5aa618005e8618005e6618005a6618, 0x524818005e2818005a2818005ec618, 0x5e8818005a68180052681800564818, 0x5e2918005a2918005ec818005aa818, 0x566918005269180056491800524918, 0x5aa918005e8918005e6918005a6918, 0x5ab318005e9318005ed118005ec918, 0x524520005e2520005a2520005ed318, 0x5a6520005665200052652000564520, 0x5a2720005aa520005e8520005e6520, 0x5267200056472000524720005e2720, 0x5e2920005a2920005aa72000566720, 0x5e6920005269200056492000524920, 0x5ed120005ec920005aa920005e8920, 0x524628005e2628005a2628005ab320, 0x5a6628005666280052662800564628, 0x5ec628005aa628005e8628005e6628, 0x56482800524828005e2828005a2828, 0x5e8828005e6828005a682800566828, 0x5e9328005ed128005ec828005aa828, 0x5e2730005a2730005ed328005ab328, 0x566730005267300056473000524730, 0x5aa730005e8730005e6730005a6730, 0x5ab330005e9330005ed130005ec730, 0x5ab338005e9338005ed138005ed330, 0x5ab340005e9340005ed140005ed338, 0x5ab348005e9348005ed148005ed340, 0xa1062010990620108906201005ed348, 0x89462010b9062010b1062010a906201, 0x9c46201094462010b9462010b146201, 0xbc862010b4862010ac462010a446201, 0x9988201091882010bd462010b506201, 0xb9882010b1882010a9882010a188201, 0xbd482010b5082010bc882010b488201, 0xac4a2010a44a20109c4a2010944a201, 0xbd4a2010b50a2010bc8a2010b48a201, 0xac4c2010a44c20109c4c2010944c201, 0xbd4c2010b50c2010bc8c2010b48c201, 0xbc883010b4883010ad2220109ca2201, 0x91ca3010bd483010b5083010ad08301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xb50a3010bc8a3010b48a3010b9ca301, 0xa44e30109c4e3010944e3010bd4a301, 0xb50e3010bc8e30109c8e3010ac4e301, 0x9a0c4010ad2230109ca23010bd4e301, 0xbc8c4010b48c4010ba0c4010b20c401, 0xbc904010b4904010bd4c4010b50c401, 0x9a4e5010bd504010b5104010ad10401, 0xba4e5010b24e5010aa4e5010a24e501, 0x9c525010bd4e5010b50e5010bc8e501, 0xb5125010b4925010ac525010a452501, 0x9a506010ad2250109ca25010bd52501, 0xba506010b2506010aa506010a250601, 0x9c906010ac506010a45060109c50601, 0xb5106010ad106010bc906010b490601, 0xa45260109c52601094526010bd50601, 0xb5126010bc926010b4926010ac52601, 0x9a507010ad2260109ca26010bd52601, 0xba507010b2507010aa507010a250701, 0xad107010bc907010b49070109c50701, 0xb49270109c927010bd507010b510701, 0x9ca27010bd527010b5127010ad12701, 0xa45280109c52801094528010ad22701, 0xb5128010b49280109c928010ac52801, 0x9ca29010ad2280109ca28010bd52801, 0x240000000c000000040ad22901, 0x6c000000540000003c00000034, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1d4000001cc000001b4000001a4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x7ac000007940000078400000774, 0x80c000007f4000007e4000007cc, 0x89c00000894000008340000082c, 0x8f4000008dc000008bc000008ac, 0x9a4000009940000091400000904, 0xadc00000ac400000ab4000009ac, 0xbd400000bc400000bb400000aec, 0xc2c00000c1c00000c0400000bec, 0xcf400000cec00000ce400000cd4, 0xd2c00000d1400000d0c00000cfc, 0xd8400000d7c00000d6400000d44, 0xdd400000db400000da400000d94, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xe8400000e7c00000e7400000e6c, 0xedc00000ecc00000eb400000e9c, 0xf0c00000f0400000efc00000ef4, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f8400000f7c, 0xfbc00000fac]
private def c_2_0 : List Nat := [0xa2d22934b56e371d4ea7d42a352a9d52ab5630bb9e6b0300742cb79440dd81c421d134a71f1713eaa1a8d8ac5560a7c010476981da0057adcc14c005315aad005596b56004a9259b, 0xbe66e572c96df6fd42a25169149a5ab71b8ea753ea151a954ea955ab2f53f0585ae0c01d0b3cd5f2881bb038833aaa1325c1f2a540562a8d46cc14f802f8bdcdcae592dbedfa8544, 0x25d5020a2000864d64bb80042763b4005e34b65d8003c17c40c9608033742a2d114000be6371d7dbf66e572c96d3a854fa25428b51a454a9353a5d52ab5656d31da9fc204d3e00, 0x5f44928559951456ee6044800f86d1668a0060c48563b7c44800350a04d82eea2369808a3515592a5431821f1230bc436b35590a24007b515bc0b734489f120042476ee6f3008b45, 0xa3281838dc766e25290a2fa5c2b1f3e1b443269712d2f0dcc0151300c69ca773042224007ac90c069784c000bc5a1865e0060bba88da35041930d03cb800c1cdcae592e97cc26213, 0x5f2fb7e4fd1940c1c6e3b378fc8e4b2794cae5f0985ccc4a60da350ad9787cd4b97c140102e1d120066c864d2e3b9d23e7632b352e5f050040b874c000130082a1b2e005f2fb7e, 0x873862a0222a1d9ad2204c8003c2b0512a95002e97a1e4cae43f31005f3378dc727efb7ea3281dac1892f663324c87c7ceea207166bb30448001e0ed125e4399001621ea22c88731, 0x6e06cd495a2bc652453604caac3873857c9420008d635693a90e1b003a2206aa2802f97dbf51940c1cde371ced98a643e2a1f29dfaf777131b4dc352559329099557cb34a02cd635, 0xa2b65b68a6d3f886ee752f8260a974a70e56709b118eb4434a183a0d801911670a2088d2660fdc2000a02c110e75002657cbedfa8ca060e6f1b8e76cc43e2a1f365faf77713288da, 0xc7e453f465064b2794cae5d82ed894c70985cc86e60da6e228d42b65b270f9a436221ec8c4a53158b0d8031895948d4aa134a250017cbedfa8ca060e6f1b8e76cc6641b64218ee4c, 0x6439d3e97608e6067e32b9182004c1cd38060e0798ab33a30400f8be0a482d64e27dae27822dc6a159427c003c92c14622d113f53e0021935d095004e277394a002f99bc6df6fd8e, 0x692728b034f818381e62acd6e62708027b7ccda6269359b4dd2903a2a5d50294f9f9068a86401169f005f072409440dae23822dc6a134db48017c4c5167b9b9a4d66d374a1a8e6f8, 0x421913eb84b0693e00be2628b3dcdcd26b369ba51a49c4f8198a9f00415e267750027b7ccda6269359b4dd28c873b49ac9c70a4252154eadc6a2181384017c9ee6d31349acda6e94, 0xbe66d31349acda6e94349cc84d960a3d232987a19923a4e0602cb45c19cd200be4a2068482c2d70144dad46c216bb04013dbe66d31349acda6e944ad150cc1709a4850f6cba92103, 0x130b65a640f478c31e0027b7ccda6269359b4dd289f48b06072834ba8985b640f5a4976b27038354eb48019b6ca29c24326965923d1db09d4006d20d6edd0c84caaaa708013f3d, 0x6135c82366b16c017c94c10b45b6ba78289b5a884b400be0d9ac9b1c05206b81216c00f082409de602d000d29f9edf336989a4d66d374a246510360b4a523c538693cb8120d9ac3c, 0x5c6e05a005f3376f4c4d26b6d9b4f66e941e4ea7859004f6f99b4c4d26b369ba513e691e39d0c4c2d23e510360bdd14e121964b6c9828ed84d74e90426d65a888780021965923b, 0xd96d3698cd964b5721e1a5ae3616c84d200be06cb69b4c66cb25ab90f06a2c901a4001bbe26336592d5c87970b9dd2eb76bbcd26b369ba527d3fc26168178c3cb93abe1a852525b, 0x271de346900381c65660802f81b2da6d319b2c96ae43cb85cee975bb5dcd379bd4997ad74e8d8380c94c85180d48decaa22712f0844c2e1e0bf0f6425dd03d4f80154df2e244017c, 0x2daf6e12193859209e5f0e038154f97c86a86900038b25a1adcaf0019d58a9f005f0b6bd0da6d319b2c96ae43cb81a64c9f1aca64036458313c1d06b049a5c4abba26ab4b29d523d, 0xbfe0b01810d802f99b0da60b25ab85c8785b4daf4d328c347b0ed216b5d3c2c0e85a401547b7e13077008562bb2f06c007a30b99c0003c17dd0df0006ef898cd964b5721e1a63d28, 0x9fd0026354ea3c008fbe66f1a592d5c2e43c4ab7f20a8c8e4b2794cb65cb69c5e8df30134e9a4008f7c0543c0f4eaf86e166b4246b0710a95765742360b600be06f079bc6df6fd8e, 0x6ef898cd964b5721e5c0d3288fa3d36bd1ab5d3a360e032428c068b522ba2a9e1045f6fb8992f7211307ac82a80174225e2e8017c0da60d328cd966e1349acda6e942d5c8793e, 0x1e9dc9d1a0d802f81b4da6336592d5c87855904a6e01c0647e4c164827974382fa7d1e002aca6f81b4c66cb25ab90f2e18dc86472593ca65b2f349acda6e949f4ff31400a0d93c69, 0x9b4dd3cbe0e2e879382fb7c7a541e00154ac592d08a3d002d570221e002f8695e86c36000ddf1319b2c96ae43c2ac8253704da3d3abe160763d2645835824d2e255dd1355a594ea9, 0x8425852590006e663c0e8f56a9b10a74389a591818c7f019e5d11c471392ca71495401334c248844c73938001b99a4931349acda6f384137d4e8e21131ce3d0006e669b492626935, 0xeccd36924c4d26b369bce16a590e269505c4b1059e0401c74d20099a756e212c800781d99a6c7ab52ac2d6e220e35d34b21f9858e043d33cb2f10b45e1835063d4aa000da38764e, 0xc03de90c3e81a1ec919154001b74155f03c0eccd3698492550ca80e03c0c9d86058b6f1849e442b551ae4bce759ac4a6445596c01334ea6d30b75dbd4bc84162c5f8613c800aa3c, 0xdccd30921e074aa7321a64b61c5425c82295394c9ccf0200e3a3c0006d63334da4931349acda6eb32d94c9d385a964b60054aac885b0006c781d99a48aa692da38a84e543692ca7, 0x1c746400140c9b2280006cab334c248b6965390452cf5410ca8e87c2250e328ab40605b0006e669849108a65c4cb9d5097208a59ef744a206516688c4b60099a6124974d10caa00, 0x9a4d66d379c16c3a9e5f2e06469850999e033e474640011338f4018e9a4001b99a4931349acda6f382d87570be4f15550432a17168f8140c9b28433c28452f650c8000e453e6227c, 0x122a0fcc531995682800089b22888458603183421a83514000368e18000508a6a3e86028001007ed4348026698491512a5b0006ca854004cd245327138001b2994c00551e4cd2498, 0x4c29db20e142180b0c0a85c630d840e814836b3f0442800515d0f9328918a31004cd70be4f0c8b6a82715524696b088510a418a000228529db20e141f218150bc205000110a2144d, 0x1400406316b314450a31995682800100483f8530844bf6218488b4661cc620099ae13c322daa09c554c0a0528485089acbf1fb198444651ccceb41400266b85f278645b54138aa3c, 0x4c37c605f5a1e158be4f0f1ac31110d610364180db0c52388801088d20c0ad86291c6c000a84de922418285aff1a801b706228d826e90093e3231004cd7c9e1916d504e2a8f130b8, 0x409fe34290035a66220e2f83c3c4c248844e4cb388002688a0005519138b6a8110754e961488800322daa09c5599a6050821eb7db20e1109874f411000645b540a07a4e413641d33, 0x99a61a2c72db6980c307915f2cb350a40133110717c9d0f0f1303d5ba0e14596b0a14e27138004e1e4b100522e178c5a6d50109c00813fc5462000f25838ab41b61e8f92b8607345, 0x246c5e00138883d334926269359b4dc53383b978b69973b684a3907bd0520099888389d1faf83c3c4c2dc470a2c8a12c4014810051c6216cc0c061acc8a73668a400220e428b227, 0xf2ccc4c5021f4f6e78e8c0b70784b71bc561880052d613ccc441c5f2743c3c4926269359b4de70772f138b6b373aadb430078bd09090b0520f221082c58ff17801b0f4230598a06, 0x5d94cb84e14085eeda9c579155717d66b831ad884001bad0c4001bae8bc0133110713a9814b585eb72cc286273323140c7d3dba192301dc6852001788838296b166148499adc4ebe, 0x2e139cec3689484e00093e220093f39e18e4370a0013310a713a3f112dd6c2313800ab334926269359b4de704e2da9c24da3c17d9222004cd24989a4d66d371e088381e4e89c52a7, 0x1d3d1188d71c58a2e4231b99822002a1b41214001ef3310a716c276b90048b885a0c501180bed1427004cd309253a6484280008666b67b89d3898490fc465585c2048191b8a14e42, 0x29b654e3010a7130287c10d2a1246a29d055888fd0ed01480266921114db2a71826269359b4de70df2d8a04e009988538924c4d26b369bbdc4f3811138b63f20a9d8428131e1bea4, 0x9988538924c4d26b369b8a086544aba1f1380923514b62ac444a3f44a1da829000884333412156c27004cc429c49088605353b644eb614899065585848489e0886a4a22004cd2422, 0x9b89403383b979900100089082913ccc42bd4e249710b11a7402f68482c605491aa1b4130849002009988538224242c469d6bae052bd0a0e035238782c14083ec522e01008004e22, 0x200e5aec37a0b91b1571141c84737b3410001388a66214e24931349acda6e2900ad949383b9789c5b87b21b441200e5aec37a0ba2ae2283908e6f6680400229988538924c4d26b36, 0x224999ac0160b5fe0f000041010960400001044ac200000ca8100099804020049260429c1100410254b2648401000044e229988538924c4d26b369bad949383b9789c5b4cb9db441, 0x3b1d5e6b0314203213744600e026a31c6e249102816ff010001ea15d88c44004baa04c21000041084428952c9929970846454369bd41b0bc95c1c0792ec0af509307e2387a951472, 0x7b8088499738a89966b2d8ac80701000376303800100107a9cb82129bde8361b0131ce021f101864b669c8ecda5720c38bb01000020807a9ca741b0d8098e72e085ee220e2b97a6e, 0x7ab926480780002085394dee2ab301ec3602639cb83e4b80838af5da0cc4da629c80cc9078000208b35b40e5aac55ecf6807daae56bb601c001bb483c001bb701c00010403d4e53, 0xa225d5157109fab1104509c0008008094e0f4c84c84537b970dc763abccc4bb840702a9754430427e74088001b1a0840008215055c932404c00010429ca6f7010aacc07b0d8098e7, 0x320f95ef00e0552f0c2a1bdf02700005d0c91088800080094c1e960a00036330780010025394cb8f707a64854109889e4c5138715ebe5d81106606d2e60c8d450524d0e0582c0001, 0x6498892f36f11c040000d06c3600a02d0a02138a61e64163140c06000200c4d540180008111c9b5102a0b000014cb9c1e29000041141b0d80280b42a1004773e9310d0b62a584462, 0x6f09c000173b201e0f0004010019681c3ec80302688432a269f02b058001007a2888a86a6d01800010802c052d2f07d320200004280b42a100541b0d800cae4999132e70f8f90d0b, 0x40065a077683c0c095410ca89a7c0ac0c00080090885059904625969781600a0ab84a000f0757823000050a840102e8361b003cee865c42c441d571d1e6274989446cc058009247, 0x88364e4130011496db1200004090e8784c245104c0001418080d41b0d801625328890c7807c2ceaf30489848cd04801261323374120008020032d03bb41e061017c449a048180010, 0x5a0c121d5f04c1e4c02b641d0c0a85e100500004100203504121d580790761b002c270b53080f14425a68a8d9881c82600040080d4104875607579078166109b14fc22122b0a85c, 0x410050101a8361b002d6009079d44a1e541709ad9160240008008080d415f2c00b61b002c98866c8a058547c0491a8a5e5624c63abbc8c26c98c9c140900004100203506c360, 0x6c3e42f4412924120001004103003506c3600e84434255b2924a12a213492220280002080102c0d41b0d800a090e8957a1314044a84d7c0891a8a3a49a4eaf0500800086cbdca613, 0x3a1d95ef00c82800010401a8361b0134f02804800020203506c360180143c125b441f0780280010010101a820558586c009431341f443aae214f2308140002008c00c228823514f4, 0x453d1b1102c0852e05000041002110280a06a0d86c0a005d12925408c415a8d451c9e8d8931244a1d582f8d81593bc0e0050006e94110006e8e0b000080a06a087824255b0244510, 0x518210157a390180d01812280900020b8b05612c14000400426051526514a72e1c496e304800020203506c36002a18120f5b4283ab05c1d4c2f20280004010501a8205abadab00e, 0x24094381857af8d61693bc4e20b00020021302a9d322915132cc07b05840e0000808260553d36af5815264126e24360120000840052da6d5eb0097984c0a2a4cc296ca70a3ca981c, 0x469c9e8d8241744ade0e060cebe788581200008202605539701344039081741110b0ec250e2bd76660380002080104c0aa72e0268842a0d86c0a03c02db54946a28e4117a3624cad, 0x87810dc486c010000803804045c2990a8361b01321e09abd6114da344296cf2a60712e0a1082c2cf4720301a0302450080092bc4e20b0002002020394c8541b0d80990f2e20a88da, 0x5800200101021323e0a03e5b61b021844b63a2bde01c0aa5de85437c401400038040a990f8aa9b57ac0240008080040e0407932bf43a14b40c1f4c810000104008a642a0d86c04c, 0x820040f96d86c086114296c090a2647c0a7953038972a44016f40ac91e07004800200200811323e5b42a5a0a7953038970a03ec36043088120c923882a4a723cd100330c51700d, 0x3012834db33b012000383c0d4daf9dc0c000081c0808078243e774b50c0d42030002001038081f2d5b42ac36043088121d582f9708030bc8e80a7a1bcdb16048002e15780280010, 0x58383a0f0001412025b038000a028240e06582e0ce0b00014212d0500002040481c0c820f9792c051287446b0338140007008100c090fa580a5eb0d80ef0f181d8eab0788680a00, 0x280a14140004814f20980022063b048001011044000f08218200008026c01000028036108000200f8783c000f0a03c0004080045410000400358080000a09ab840000f022580800, 0x84804001103818d0040000802108d80c0001041500200018052e0100010023e008000a0e0e00c00020702c2c0200008240b078141cf4720301a8801c50040009814141404d300a00, 0x6010781d0001000080801]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 746529 1496496 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 283 52 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1496496 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,6,5,4,3]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 1480624) = true := by decide
private def ptags_3 : List Nat := [0x5267100056471000524710005e2710, 0x5e8710005e6710005a671000566710, 0x52681000524810005e2810005ec710, 0x5e8810005e6810005a681000566810, 0x56491000524910005e2910005ec810, 0x5e6910005a69100056691000526910, 0x56931000569210005ec910005e8910, 0x5e2618005a2618005ed310005e9310, 0x566618005266180056461800524618, 0x5e861800568618005e6618005a6618, 0x56481800524818005e2818005a2818, 0x5e6818005a68180056681800526818, 0x5e2918005a2918005e881800568818, 0x566918005269180056491800524918, 0x5e891800568918005e6918005a6918, 0x56931800569218005ed118005ec918, 0x5e2520005a2520005ed318005e9318, 0x566520005265200056452000524520, 0x5e852000568520005e6520005a6520, 0x56472000524720005e2720005a2720, 0x5e8720005687200056672000526720, 0x56492000524920005e2920005a2920, 0x568920005e6920005a692000566920, 0x56932000569220005ed120005e8920, 0x524628005e2628005a2628005e9320, 0x5a6628005666280052662800564628, 0x5a2828005e862800568628005e6628, 0x5a68280052682800524828005e2828, 0x5ec828005e882800568828005e6828, 0x5e93280056932800569228005ed128, 0x524730005e2730005a2730005ed328, 0x5a6730005667300052673000564730, 0x5ed130005e873000568730005e6730, 0x5ed330005e93300056933000569230, 0x5ed338005e933800569238005ed138, 0x5e93400056934000569240005ed140, 0x5e934800569348005ed148005ed340, 0xa1062010990620108906201005ed348, 0x9946201089462010b9062010b106201, 0x94462010b9462010b1462010a146201, 0xb5062010ac462010a44620109c46201, 0xa9882010a188201099882010bd46201, 0xbd482010b5082010b9882010b188201, 0xac4a2010a44a20109c4a2010944a201, 0xbd4a2010b54a2010b50a2010bc8a201, 0xac4c2010a44c20109c4c2010944c201, 0xbd4c2010b54c2010b50c2010bc8c201, 0xb5083010bc883010b48830109ca2201, 0x99ca301091ca3010bd483010b548301, 0xb48a3010b9ca3010b1ca3010a1ca301, 0xbd4a3010b54a3010b50a3010bc8a301, 0x9c8e3010ac4e3010a44e30109c4e301, 0xb54e3010b50e3010bc8e3010b48e301, 0xa20c40109a0c40109ca23010bd4e301, 0xb50c4010ba0c4010b20c4010aa0c401, 0xb51040109c904010bd4c4010b54c401, 0xa24e50109a4e5010bd504010b550401, 0xb54e5010b50e5010ba4e5010b24e501, 0xa45250109c52501094525010bd4e501, 0xb5125010bc9250109c925010ac52501, 0x8a5060109ca25010bd525010b552501, 0xb2506010aa506010a25060109a50601, 0xac506010a45060109c506010ba50601, 0xa45260109c52601094526010bd50601, 0xb5126010bc926010b4926010ac52601, 0x9a5070108a5070109ca26010bd52601, 0xba507010b2507010aa507010a250701, 0xb5107010bc907010a45070109c50701, 0x9c9270109c527010bd507010b550701, 0xb5527010b5127010bc927010b492701, 0xa45280109c5280109ca27010bd52701, 0x409ca290109ca28010b512801, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x334000001d4000001cc000001b4, 0x5740000056c0000056400000554, 0x5bc000005a40000059c00000594, 0x78400000774000005e4000005d4, 0x894000007bc000007ac00000794, 0x8bc000008ac000008a40000089c, 0x8f4000008ec000008dc000008c4, 0x994000009140000090c00000904, 0xabc00000ab4000009ac000009a4, 0xaec00000adc00000acc00000ac4, 0xb2c00000b1400000b0400000af4, 0xbcc00000bc400000bb400000b34, 0xcf400000cec00000cdc00000cd4, 0xd4400000d2c00000d1400000cfc, 0xdd400000d8400000d7c00000d64, 0xf0c00000f0400000efc00000ef4, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f8400000f7c, 0xfbc00000fac]
private def c_3_0 : List Nat := [0xc080d41800028afe9b96cba5f3085e016f816b28080396a28da203c00007e2151c0e0cb50a21a0b81004ca68556d264c533591dde4b30b60000e3620e6660098cce6532004812d7f, 0xda8d7024c20016ca1512dc47830002afe9b96cba5f3036a340e0f0e87a1018c0608f731c000144b741a1c510610b599237323930400515fd372d974be618044c699b31202dd46cf, 0x4dcb65d2f9860309319961d13344942f000005601437f4dcb65d2f982366332c2a26690bc315544da20104c4c2630e44aa67a98120e0c380010108861800442739b0a005ea856d83, 0xc4299ea908822dc7892f95c8ede613d93a27c480130ab2010d98b23be24012b2fa9d3023c4001bcc2124ac00bf95afc0180055fe432246c8d6d565755513865babccd870002afe8d, 0x52f7017f90c88548d44c2f0c924a86a7d1fc4cea7b3cc48009c7b44a34db24934a654bfc4a712f8a53a615643591dd66cc7409c7e036f340a5890017c8ede612c93a27312eb1400, 0x4c09c7ede64960c903958008e5f5325e572b0042d7b7fab2ba74afaacf0f0773dcf5e4b09f050665581bbd8cda321a14ea623e280180052371355abd5ab09285be012620fa7b1200, 0x200fc9f10738c486e127801164f6813c012b4e6214c6a53914beef64b08ae367b3c920727ab84b4360062c80982297ddec96f0d8d4f23500198c23b1a9df052c62c00777933256a7, 0xabd60665563368c436004864524931b51b0b15614f729952fc6c9d27a9c76cc61119dec92c0d60ae44322d04a66a1226636001004e3f4bc15bc592c0ee3f03720ccf8d11d800bec2, 0x5210cb53a57b5e793d9f2dccc236213c017f90c8aab57ab562463b7c1883e9e23003000abfa370e3644826ab57ab56076f83107d3c36000ccaa991d8030f89c002afe8d85e1b1436, 0x82ae02c100052292bda9e0c201b7dae10a1000598664f00234157fc048644360383c3a1e840608c89858ec9f332bc8c3ea95d10cb4b26b9986c00579dcf0f258058ae00845fd8c99, 0x54b682258000dac57fb181c1e1d0f4ce10182c2c8f2435498ac9827a04020000c0783b62bfd8cee787905966435498ac9827a040b000a43e6934ba653aa1510801c1e1d843e96e86, 0xf61b144f000dac565278413610000dac56527cb65d7f082f54384978e66131992249c6a2ac7e37359b24123378e6186aa2080006d6250908b025533d5209170618c0a261100d400, 0x3894d0c4278006d62bf8409e72219558d07448400036279a821624c960121e63610c4720058aff5cadd96c721b259a45599255e4d28350006d62bfd96c69b9d592cd3b490ed1211, 0x8ac0e2ef63e1f000101b58afe4f9d4ed12e5859d122070ec215e182bbccecf258058e4001b58afe6a96cba5f3027a25193186e101e4f000d8d410b15fe16e54884486a94c98b08fa, 0x3391c0036b158c9e9bb2596cd7f9d4ee793d9fd0282725ed08208985a463c11729d0f6470445d281349c5607058c1f41000572f5caaf3b9b9607c4a3d8cca62491d5647003c82893, 0x5ba1e0c64798d9ff081dc2dca70080003b390c15c6c009caf55cb643adc36b05c19c220003a056c10000dac57f0813e753b44c2dca91089c97aae043d4d0470dabd74660400160bb, 0x5bc190ab8a251efe0d7e365ef460b515fea210b5940401685213142e00d56cf2195512e527800ea78591240007043e5b6182715a264700022729b9d5fe76892736cf610088743caf, 0x204bd46cf9800e62a05aadc425c000403a1e2481efe4f3da1262a95d4c0868397a7964775995e1113379561cf814cb65c57000602cf22b8028f7fa22dd0e8327bea1146c15149e00, 0x2bd60b884352a5b409360a58c68003e5b6562e0025b2e2b8009c7b6d93c017f91e12432223802fe10038743c472bb10b87b5b93cea6b5901c011a2e1a88c6c14a78b800bfcb5452e, 0x27024009a550800e0003cb27154b15c0100100800020a8600400561a049340800040117f0391c9f5798cc25e5735560b8843410caaf8728a4129e03800200723822fe4fabcc6612f, 0x278001201552689e65830443813562c1704842b5dec0c370010628699a0001143adc38b05c19cca0008825e612832044cc427800201c57adcc812002c1706508000032c9c50ea807, 0x141c00009bf93d365797cc00331271ed546e00026fe0190c889f55abd5ab06a9181c88564f88054f927800137f90c880289272a80e9a918f822c6279e4cb06092c4d0b7373a9de34, 0x34000029a550249e6ec207158b451ae0e442341ecf600370249f840e2e1469bbfb18d84385b6932880bc19ea22062f9b05f3d800dc4f6b08a0c8133b10e40000a69546e278256ea2, 0x5c1a1128c66c684c41833384402501a0006e0493f08700e2e146014d2a936683ab19ca426b1c844b3744182e7f34b8cd000370249f843807170a300a69547b5a1c84c427d1a018fb, 0xaa55eff3b9d111cc56ac56a0f5bb0d76bd5fb00240009bf93cdd843413802cd6b22d9c3f51b3c0a0100004137f27a6cd0444f9789c4121339805400800124f3761002aa4d1c038a3, 0x4319d8804629d9637cb784c16f637002f96f0982e3868005a6d054004b09ea20e28d7022832d5fc13434009e00960fc78a3800860cb57f218290127800132c9c4e6e008c29380001, 0x9a596ce54b55aed96db75c6e975bb5def17abd910bcd650a88381d51ad0d0b13b31408c4372f1508424369520e6bc6d0e170ac10a8000e888dcb942369520e6bbd4b66e0007438b4, 0x331210172dc11e0d7331a0007a31318a8009d4f6782b00004132c4b26caea16b6165e569813e65342a0fc78a38e0ac651e87836240545311c86f06802589604a6f0a562bcbe6132, 0x803b0e070000041b71b90aa183c901787c9990c883c6891c01d82837038e01785c740c6f621c800ff75998e000373d5d66637000b6d7432f2021637000bc9904cf856546d1b01cc6, 0x2e9852e68919c1d8503b9d9e627002c1da1628000020db8dc8550c90486445e1f02478724e25cb661251c27c2b2a369b86c2812182dd1389c000174b2c7e275f374a052681400123, 0x730f938972509c00010483640271a61618e62f0f93250621e0f27157c202e15780f801202f0f93206631d0a04c39b80a000578118b1019140000106c8243222f0fae372154304ec0, 0x7e9fccc007b424fc5b0038e106637bd8a0000701a103e000041a42275fcbc9920b0012e686614982a6558cf274b22b9b4503d38e161713800120d9009e7370046141a00008344e34, 0x1328e68248dc70608f7e940000d209089d7f2f300c29904c8644271d158bb1f385c4413eb90aee62a2a5d5b576365dd8ccabc5e6f63e5ea9afa502d9991e8ebf37d9045138000312, 0x28000024ebf8358e444d97932a90f8a6c963138009d7f2f0241a4121301326113a6d45851d158ba500f07146667fb5ca80e6d0340026122f0cc00bfa6caf2f9810544bdc22983732, 0x821302aaf340018ce5199980001275fc1ac72226e914946c30a087331400001275fc1ac72226e914946c30ac27070790c6e5c2bc3866000049d7f2b0358e445bc003894582e1d667, 0xf05e167a031410cb70e295602433b104800275fd706e0b15a025000004124ebf8358e4415a6c4e1e284f8ad0c3a198f43e0b9a10c873709c00bc82858dc000093afe0d63910bcdc, 0xbf9784eda06b1c889b122643e25a4526943679b1024805ac2ea63ba95369f4e12000024ebf8358e444d9784eda122643e883c0d95e500e19d6036000049d7f2f09db48806b1c8809, 0x69c40fe31888c40001275fc1ac7220d8f0af0e2c170671b0000224275fcbc276d2201ac7223cdd6e309158b8b5818d95e4c39b806c000093afe0d63910380409ac1c8761b000024e, 0x72645e00008249d7f06b1c882b2f2bc987855a9de60e35991c10639cf8b82700004124ebf8358e4415a6cbc276d22048369f1e83e5c33264f21e718c55e4c39b8048000e0114abc, 0x38bcd8804881e8210608000020d639309d7f22158baec17800024ebf8358e442f0bc62af26381302d16800020d0e8714a40170318e4ebf979c0e126314085389428e238718c4002f, 0x3a09c0001275fc1ac7220905a4a79984bcaf13aace6767a85dc0b03a059e217000049d7f06b1c889b2f35c200e4caa43e29b258c5a000089c181c1693afe0d63910bc096d3805f0c, 0x63910482d253cc2106090400001120249d7f06b1c882b9f15a181713855ea10488400001275fc1ac7220905a4a79824573e2b4302e1c581d83aa530a6cbce40231080c00f8cdb4f0, 0x9d4ec573e33134f4580b800117f08000032c9c4e6c57004034100073430da0d00004124ebf9781ac72226c56105eab8f079252bd4c1b34ac0ceb85e4f8cc5c3d16012000093afe0d, 0x17388c0c0219358c27000200224638804ca112000100a31ab84800049a5b6aa12588140a00024d2db38aa8f37f0b9b4d45750cbe6131121609ae563154731b12000a82512002fe9b, 0x10e5e09409c58040004820329b5701cf2171380002100402618db13b1cc73a574ecf07915abe7c927826832190000410090836c48a6862f4409b2ba865e3a2090a60f5514c436a3, 0x484da3937098d54402001604aa67aa4520e0881445a0008134f4580500012100409c326d3515e5f3098a84c6aa3aaf4f00a38a99ea02510dde05a1c960a80200020021b519018aca, 0x4100263b98328412081f0a1488e9ea200000412080131dcc194a8f53c1a5501c48a17a8c034000484010195e89cea6336aa8d45750cbe61319900814e5630e6662d2ac6e3f35, 0x5b04692ae6d8a98e785786d60b8338080009080200219013998e0a0d26d4243310c074587aaa84802000205434b359434000082420080131c321a728815417054c6612f2b9a8540a, 0x79b544b724be846866235970051fb54220000808101004d224349910a91b2392a698f3a938743d3b94abd6f2a3c1ccd6bf79914c8ab831371110621f814000480410bd015230847, 0x439a56efb621cc64046286c00090400832aa0526cda11833e920fb1421544b80e068000204029366d088743c0f512dc92fa208c850c46b16f023c0c800120801004149b4d31c3a1e, 0x4120204065cc110502d541d078614508190f0b60b0000404080cb98141127a490e885bbe0388d48a8d70fb8f08816b50580012110caa834260d86400090400832aa0526cda11, 0x5b875350c908d2450091854caeb0580012020400414110cb9816d6180e882f5510983aaa0500002090102032e60882817060d2a8361c512dc500b0002146b81106c000207861ea1a, 0x63c8c68ad7540428110000404090402e0c0a86074389a5c06d0a347fc01281100004120204029b70c43a216e1d0e269702605a8dac2227ad525048104c160000824200204029b687, 0x5ba1570129184daca220105aad201a8006000848644130002404080082e0cb742ae0220a6d8495ef356b0cd67701ba4240004840020805c1814db860456e2142a893ab8909acc922, 0x1e828000101024100a8602e0c030e87134b84283068ff8025006000482004010802e0c030e2e10a1d56268220a8628dac401d109ea0c17362245f29af99cd3268300001040441706, 0x732113534493e0d8e526aa40c3e4a0e9e0c43b818000104820061003a6caf2f984c554637321134f86d0f4864d6302c000104820061003a6caf2f984c554637321134a9219353ce5, 0x5518dcc844abe0180e5490c9ae506000100300808121d5501d36637325508948221dac060e2d146ac8f35c58482cb1214520600002090400c20020e81d365797cc265310e2a8c6b4, 0x4d01d366373028160e0209874f5020000203048200410060703a0751b587e0a032a936635a39908ac070fa10f58d8110e9262b9496436e0100001048200602080740e9b2bcbe6131, 0x2b81cd41e4f118520c0001006090084010020326e74af03cec3c2b9f198683b63c2ce8db421ad74060004002030480886e5631552a3d4d31cc6db079b63606000241003008083aaa, 0x1aa42662098000608082a53c7a0fcc4af309784c00090182008020f2a9340705a11443e140f12b040900012020181c3ca94c87c2200030300c0004008060908136633b9d10e612f, 0x480c040608a6caea297cc2640a0f2a9340b420a0780e822492b348d81800080800c120203045365797cc264125482908620c36dca0f4946e680a0000c1006092a532130fa6c2400, 0x4c84c92e59983872d61fa8c0a168c814000304810160a04008229b3a98d541e591cd321372926665807a89ea252db587e3551bb80a7674038000600b98160003006180a000200810, 0x9d4e89b2342c56559f00400090100c100c02040140b0281802aa078782ee5632c81a492a9ce671b8e16926d782c64fe0100014180c0000c12040582004060084536a23a98d541e, 0x60100408ba0080002034200400050107804000280c1207028000a084d81400060082cd6060001410045781800010580cc60500024040a0583010100280d541e]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 746529 1480624 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 247 56 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1480624 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5],[0,2,4,1,3,5,6],[0,2,4,1,3,6,5],[0,3,1,4,2,5,6],[0,3,1,4,2,6,5],[0,3,4,1,2,5,6],[0,3,4,1,2,6,5],[0,4,2,3,1,5,6],[0,4,2,3,1,6,5],[0,4,3,2,1,5,6],[0,4,3,2,1,6,5]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 1013920) = true := by decide
private def ptags_4 : List Nat := [0x23063000130630000b06300007063, 0x49063000290630001906300043063, 0x458710004567100006106300051063, 0x4607100045e7100045c7100045a710, 0x45c8100045a8100045881000456810, 0x45891000456910004608100045e810, 0x4609100045e9100045c9100045a910, 0x45ed100045cd1000460c100045eb10, 0x5a9310005eb210005ab21000460e10, 0x45a6180045861800456618005e9310, 0x456818004606180045e6180045c618, 0x45e8180045c8180045a81800458818, 0x45a918004589180045691800460818, 0x458a18004609180045e9180045c918, 0x45ed180045cd1800460c180045eb18, 0x45a520004585200045652000460e18, 0x456720004605200045e5200045c520, 0x45e7200045c7200045a72000458720, 0x45a920004589200045692000460720, 0x45eb20004609200045e9200045c920, 0x460e200045ed200045cd2000460c20, 0x45c6280045a6280045862800456628, 0x45882800456828004606280045e628, 0x4608280045e8280045c8280045a828, 0x45cd2800460c280045eb2800458a28, 0x4587300045673000460e280045ed28, 0x4607300045e7300045c7300045a730, 0x45ed300045cd3000460c300045eb30, 0x460c380045eb3800458a3800460e30, 0x45eb4000460e380045ed380045cd38, 0x460e400045ed400045cd4000460c40, 0x45ed480045cd4800460c480045eb48, 0xace22010a4a220109ca220100460e48, 0x72c8311062c83110bda22010ad22201, 0x7b083110730831106b08311082c8311, 0x62ca311083c831107b8831108348311, 0x730a31106b0a311082ca311072ca311, 0x83ca31107b8a3110834a31107b0a311, 0x730c41106b0c411072cc411062cc411, 0x83cc41107b8c4110834c41107b0c411, 0x6b1651107b984110731641106b16411, 0x731641906b1641907b9861107b98511, 0x82ce519062ce51907b9841908356419, 0x834e51907b0e5190730e51906b0e519, 0x7b9851907316519083ce51907b8e519, 0x7b987190731671906b1671908354719, 0x731062106b10621072d0621062d0621, 0x7b98621083d062107b9062107b10621, 0x7b98821083568210731682106b16821, 0x6b12729082d2729072d2729062d2729, 0x7b927290835272907b1272907312729, 0x83567290731672908354729083d2729, 0x83569290731692906b1692907b98729, 0x82d2831072d2831062d283107b98929, 0x835283107b128310731283106b12831, 0x7b9883107316831083d283107b92831, 0x7b98931083569310731693106b16931, 0x6b12839082d2839072d2839062d2839, 0x7b928390835283907b1283907312839, 0x7b988390731683906b16839083d2839, 0x3340000011407b9894107316939, 0xbb4000009940000077400000554, 0x13240000110400000ff400000dd4, 0x1884000017640000165400001544, 0x1984000018bc000018ac00001894, 0x1bc400001bb400001ba400001a94, 0x1c1c00001c0c00001bf400001bdc]
private def c_4_0 : List Nat := [0x884622002110a2412a184600112184682418944400112090624110021a0580800130683814100a86422170985014010d04c0000ff0300e070204800130001c0406007d3f0030d, 0x7a2088ef700089e8f400089040e07001702f433a5e600428906a860008d0a2f1780044f342800441e4200104220620c00227ba080022120604a00113e448001108c241200089f023, 0x21bb52c1b2707842a351801048511091e8f57b1d8d246468403c210e3b4fa801b06c9d0736965c6b22d41c00f65f9b8e2a683801eaf62b3e400227abd400f6411a9f000113d9ec00, 0x4124d5a0c0600104f6118910a227abd08c693b180742b188dc7aa34f07914931f878008242891e84928951da36272a946001108deaa3300592c6000209ea247a088ed072493ca254, 0x60e0663a39320fe80790780082833f0e4745a9c800f47b3d50506823fdf8611f958c647353c0e4746718400f4413d8906b5e9a800f4413d88e6a5e11c00f511a14b82d061800022, 0x191291035003d9eae36a1556a0041215eaf6360acb4b02d000467a518004423099c80085118b8c2007a88cba38003e802010008846f542891f6fc7ebfe09063d1ec262e2e878c061, 0x4289066ce00215ec272d001ecf57a090445a300307e563191d9c7f263a514180c001ec2242891e8471aba4fc1845149786f5a85c644a43b3800f61121448f41aa04344d5e1bd6a17, 0x42bd5e827199fd903f239a9e02700090fe80791fc00233d9ec006081c08060a02060b4ce1d350c6c871ba5b4f80c000487f71801ea63318012cb0083500022410402000428e87400, 0x29001ec6f238005c336211400f4298cc00f4290b800f6411a04e007a2088a180007a070201a8c706139060f613098010a2211bd1ecf5098b8ba603d09c183f2b11cd4f009801ec24, 0x319582e4a52264aa5d003d0484a2500044240b85c00d270954ac007abd8aa55003d0484c26001149b6711d78da2694c00f4121349a00411d0a400519c8f6454d91ca4e022801ec70, 0x519ecd4f030001061813a6cba00411d4a6007b208d24600209e846228003d038100d4638309c8c013418604e4505010a453260b978472e830c6b0658dc2600428906e370033874d4, 0x118b45a007a090964b003d1ea3f1f800e41322918ba1e81c080653518e1361212ba5c64d5e1801404421a13c35218d400f57a10c86007b1c4d00009918e4454d848ba1e81c080653, 0x7b1b8dc0012204ac003904c8a462e87a07020194d4638308d47e4b303a5c6860d134ac043d9a5e03500208ec69001582e3225220ac0042890643200088481a0d000242d499800085, 0x1c001ea232f8d40085118c06000119e026000f40c70613940806a3099148c532e8d5f25a3024c4ae971a195c0a3d9a5e00300134348605010ac6e332d42e322522014007a998cc00, 0x2f920c2677796c26cf209617c5f003d5e84120801ea232d96c00823999c00f6411acc2007a20890480007802030101c0cf0098c06aef68abc70582d37cbe007abd8b058003d90467, 0xa8003c010181c0c5f073ddf06f011089c506512c4aa261044e0001108c2211003d0a050003d0484e27001e8f52110800483083d3e6f00089040f078010477358003c01018080e06, 0x39800467939000545930abce0000f004060803818be0e7bbe0d66f381c45459579699c3a6d32964860d9992e5f00088481b0d801eaf62c96400857b0a854004faf82a71000884615, 0x2403d3a8c370c17e74003d0a8540007802030397c5a70091cc724807af92a301c8003c010181cbe2d380080caf180d872be6eb28a08625aa07200428e47200428906c36000d484be, 0x7517c00237a978bc001108c28140007802030317c5a392c0a5f0ae1c8010af6148a4001e0080c0e5f169c0107209018725426905eec9259d1a235213746c1b460e4001e0080c1007, 0x180d9b6390017cecd1470d46cea3b000545930ac4ee003797cec9f470a8de0021139947600135eec93a8003c0101818722f2f0500e7057251eef809094de5f4f9089cca3a0002a1b, 0xdbb0f20021139987a00078020303818b0297c1dc72270c20d282d671e0844e52b6c2a79002757a153c000900f4e9d0001e0080c0e061c850bc2f3a1685ace3a9bdf0773b1201e8e, 0x2147a3d001e43c01018207252138610607031d1809d3c1342a1b393b5c87e40800487e3f0001cf74e1fc001a26a70f6000f00472270c20c06070316052f83b9d0f2140d1e93a15, 0xc09cf27b3f9480e42273b19a301bac91e000f00406061ca0c30273c9ecfe07441e910000f00406061ca0c30273c9fc105203a045459309dc7a8659330861b47a944288000884221, 0x72a60643a1eadd54f73c801ea232e170001e0080c0e39418604e79309d072003c8780203040e4a4270c01c0c8820978ccbc16a3d022a2caa9643d3c8003c01018200c88331787283, 0x40801ec8513098001e0080c0e791c9704a832f82108637c8fc0cbd180d5303a158f540aa2a20400857b0ac56000f00406081c98cb8f91f8080e06241841e67351d026301a8950684, 0xe800441d0e801e88224924001e0080c0e4e211e410393181874371eb34a46b5c22000790f00406081c98cb8f91f8080e0612a0d085f409089c507504c60b94c098703a1eadd50f7, 0x1e43c010182072632e3e47e0703204f0422707460db3f334a46b363c1bc7c0e800467c3e001ec82361b0001e0080c0e021c8fdf25c409e0a0423c820c6885912420980ea651226, 0xf0040602409280e50220f83a2a369e4103931971f23f03358fcce63a30a46b36055e0d83e05400f47a8f87c007a2088844000780203038083a6d1c971f23f5ca642281003d8da6d, 0x1c98c7e02409402615460e964980804c001e0080c0e1d2c8a8f2081c98cb81b2f94964cd1b854001e0080c0e020a84d024a220f83a2a3c82072632e018fcce63948d6f05c0bc2600, 0x3d0a2190008848190a801e8f52004c00f53282000f57b15c0c00428ec06000f004060603820723f319e43a2a2c84c4a8342055303a1ea2154b87b804001e0080c0e1d2c8a8f208, 0x497cde8e1fbe484bc4b978720004bcdf0f717a19b4f9578b1fa07381cc5800008250cf817b68dcf90194d5ae8030202615820113c190eb054e1e160010a2316078003e221298a1d, 0xba1b2461c80012f3073ddf02c1c830580006414180000824d6040394dd0151a130801d060ec0c1946a78560c000047ef931aec0c3b1f111a0400000582a70f0ec0085120d06800, 0x400d4000f30920123f7c98cd4354c0ac7aa055150180004c10080706100142f433a4140000c100e0957144bce971b208cd90502800f53214400091fbe472e31a1307644253c48000, 0x32000128312849082c05030a6627f03000530119c3a577299064ab2a988cab46aa18c40020960bcba32801ea6231000487d32000b61e5595c000134ba1c6351a2b4a2086a94c0024, 0x7285cd600339acaa6c36000ce261c249ca1736001acb9251ac00492790cce6a5c898aa385610c003e221298e6a0016c221e4919c00f41213c9e000081472151a1311a1921aed2c06, 0x12a0c0a8406168740902800c8097e8081200028247e190e90cd6d60b8c912090010c4c3844b942e6b000443c89218000a09219b0c6660e9d4d6110f224120035b084c551c0505e91, 0x16120c20f3a2803225000a860366d8480085118c4180086c04242541815080c048e8142a180d9b60500436030042015062509168dc0a150c06cea2403d404f0c951bcc43e0300012, 0x8dc182b140d1b83100215ec28140000b004a2b81c2c004000a142f2504a0080c346e0c158e814257c9c058301b378140086c04142c188b001003114dfc3100016030d1d0285612, 0x2a8e1563d0043414f92e024560080c3600051d0ac18371e828b8251616086417e81ce04f39abd2a0f05000e0301b3789e0080c021a3a1e9705851189815a0d218010422068340101, 0x2714482582f1cca6341e3215e69270010a3c1e0000a9356834a600801c0ea2c148bd0c7364b541c4e389380100028283a3d219d4582917ae8b6110f2409e0080c00cc653390c0026, 0x718d0980a64be0fe2b0c88e08040c8020201048583aa96187846001108c2c1600401c6356a965c82b00436002d2d160bcda050021a0a1593cb42d04824004f7d8089c04278020070, 0x11090381c004000a412c270460080064825811864010186c00b42d0cbf40e1204884ea2314be0ec4807a38320080c3600197e81c5a5a04884de2f43368460080016030d1d0b4b439, 0x2840323f1696872470a9313624004340b018000432631f8e85a5a0487042104e15049040201cd439170d152c10f040010186c000a5a168647e7b6d0bcfe091088cee745317c4800, 0x5d2682224004021a102c0a5f02c2e0660804039003200804340a102c0a4585c7c8fdf0123bae0e819004061b0002824425a168647e23080a5f0247e81c24773a1e16242080021b00, 0x7c9fc24f3309d020000e840124e7d808120086c1008092e0743a0086c000b040381032101fbe4807f0e80203000c84012210e8f448652084534090040600101e8743209109d4582f, 0x86c060009671f896100d96052f8341dd70301b379e07c0e8021b000292c20ce3d9fc327a3c0a8b28c6606c360080104bcbc0c8000a613a040010d0497020090043600050e864203f, 0x825f2630ec1008070612c42144e0b976c123111dc21004061a058002496f931876080403830fedf778e0420086c0003013f12cd0475d84c98455ab71961719128181624a241800, 0x8840200043412ce258ec48441200002b67707848001107c3e0086c0012ce2c0a45821004061b00028259c4b7c98c3b040201c187b3f864425b088790e4425318180080c340b00, 0x180021b000283042096712c582f43091fa021e8ac3cd70b8c90e2400014b6110f2403c00868259c3d1091094576b8ac010d8001412ce060b096032984d141f06891f604040814a24, 0x6144a60345868507e10874dc346e058625e1e8ac8616004340b00008760807060259c4b3f8655c2f01af0a62e032ec3a0086c00485e208304209673f40e02380f43c65280ace21a, 0x4507c40a5040021b00028259c0c2e3ec087001084825e289cca63c4aabc1e0e004340b0004b38960c1210460512980d160e0b3ec083c5c2a8900c00006020586c00124b121059c30, 0x44343009004340b000492d9c0c2e0207a1e070b04a4132a2c561a040021b00028259c0c2e0203c3d1092c5e8615b5c2e3243838010d80014185c04b3896fb010101c2c0194c2608, 0x2c00b07f3d978884a73084010d07c041d002e1c9ce56730bc4a1d00089040b05800180504a650e260c0000a090b8c90e16000221b012903c01000282418f83f83800088689c1800, 0x631603211004041f0d048302c18058443ab913154426363ab06e0b00024180e8006022160587572551307966c6430840009064000a1e2c178f67f109944c551c241cc170f0001809, 0x2eaa85c1800032010d0402416fb0107c280420960a2bc300a0063c2eaa86616004001205430689a8b088000b000702c7c44250443cc643069280b004341f0107400120c2e18d8e56, 0x3b9e08ebb1984c000e800300a090882df6040800826234a1e852034e0b914204ea30540300032000e04814220b7d81020020f858f41849a2826130043410098002df604010a0063c, 0xe000504830160e0804cf6da3d0bcf07709800050d808e82200014345a0b0000a1ace018021b0002824180e05bec040408044065c0986c32da3d0bcf077010000b0000be0b029, 0x581f0a863758583817191291204004000a09060208e7b0c060010006046030d02824461382011382e4d9180cd4318582e4a50860000c01b89a6550b0021a080600c020b2eb649808, 0x149dd627821004000380014120c0583802fd03840467b6d1e85e783b810000400804000b0080c18281a36402000182c0a09064021a0f00c04222309c1008180a835b247031edb49c, 0x380800028200c000d0303804050483016103b9e8f002000180403050080004800a41a000202c060606368080000c00340600006001402000070007014120c0588c02fd038402404, 0x180404080080005000087c0200010120047018000403]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 666115 1013920 autsM_0 autsA_1 autsB_4 specs_4 [] 9 9 511 63 356 35 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1013920 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_1 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5],[1,0,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 519968) = true := by decide
private def ptags_5 : List Nat := [0x566b50005e4b50005a4b50005e2b50, 0x5e8b50005a8b5000568b50005e6b50, 0x5a4c50005e2c50005a2c50005aab50, 0x5a8c50005e6c5000566c50005e4c50, 0x5e935000569350005aac50005e8c50, 0x5a4f58005e2f58005a2f58005ab450, 0x5a8f58005e6f5800566f58005e4f58, 0x5e935800569358005aaf58005e8f58, 0x5a5060005e3060005a3060005ab458, 0x5690600056706000527060005e5060, 0x5a2e68005ab460005e936000569360, 0x566e68005e4e68005a4e68005e2e68, 0x5aae68005e8e68005a8e68005e6e68, 0x5e4f68005a4f68005e2f68005a2f68, 0x5a8f68005e6f6800566f6800526f68, 0x5e936800569368005aaf68005e8f68, 0x5a5070005e3070005a3070005ab468, 0x5a9070005e707000567070005e5070, 0x5e937000569370005ab070005e9070, 0x5ab478005e937800569378005ab470, 0x3b182005ab480005e938000569380, 0x4b9820006b1820006318200053182, 0x6d982000649820005b98200053982, 0x62a020004aa020003aa020006e182, 0x5ba0200053a020004ba020006aa02, 0x3b2820006e2020006da0200064a02, 0x4ba820006b282000632820004b282, 0x64b020006e2820005ba8200053a82, 0x543820004c3820006e3020006db02, 0x5190a0004190a0003990a0005c382, 0x4210a0003a10a0006990a0006190a, 0x6a10a0006210a0005210a0004a10a, 0x4318a0005c10a0005410a0004c10a, 0x4b98a0006b18a0006318a0005318a, 0x4ba0a0006e18a0005b98a0005398a, 0x6da0a00064a0a0005ba0a00053a0a, 0x64b0a0005430a0004c30a0006e20a, 0x5438a0004c38a0006e30a0006db0a, 0x5c192000541920004c1920005c38a, 0x42a120006e1920006d99200064992, 0x64a120006aa1200062a1200052a12, 0x5c292000542920004c2920006e212, 0x4c3920006e2920006da9200064a92, 0x5431a0004c31a0005c39200054392, 0x6e31a0006db1a00064b1a0005c31a, 0x4c2a20005c39a0005439a0004c39a, 0x6e2a20006daa20005c2a2000542a2, 0x4c32a0005c3a2000543a20004c3a2, 0x6db2a00064b2a0005c32a0005432a, 0x5c3aa000543aa0004c3aa0006e32a, 0xff40005c3b2000543b20004c3b2, 0x102c000010240000101400000ffc, 0x1114000011040000105400001044, 0x11540000114c0000113c0000112c, 0x11b40000119c000011840000116c, 0x15540000154400001324000011c4, 0x16740000166c000016640000155c, 0x16d4000016bc000016ac0000168c, 0x17140000170c000016fc000016ec, 0x178c0000177c0000177400001764, 0x17e4000017d4000017bc0000179c, 0x18840000182400001814000017fc, 0x18ac0000189c000018940000188c, 0x199c0000199400001984000018bc, 0x19f4000019d4000019bc000019a4, 0x1ba400001a2c00001a1c00001a04, 0x1dcc00001dc400001ccc00001cc4, 0x1eec00001edc00001ed400001ddc]
private def c_5_0 : List Nat := [0x4bc3e12543434a14d16826001100fa5c00974c2643e1f001cce9113a000eb1117c44010e0695cc2388880100a30cc3800574380cea002289500a30c9d0010e399cc00733a1d42673, 0x1ccae0d5a27c4912001cc5837302881911001cce8980fb31330935c281a2f8808818b4350de200055a7c6f10001ccd6a306c2800380ba1e12002289500a30ba6400730fb319ace, 0x5e3148910001e50c2257000e66101ab50c91222b400730c0097856222b400ac56ab852ac001cce8970fc3d99107f97a0111890e05e6151834e80039c484a9f8983224002b27c4913, 0x10821211800454f2ac05c5c506d14000f2ac3408ca01c621b904091520d3a282021450000881d0517002898a428b001580b3408c445662a1a286e281b422074145400090920e2800, 0x880b846ad4c46400741c0be2a2e1baf22a0051ab0c20b5687d3023574402c5e8ac5400ac51984166811c54f316141588918280718882298a90a9d2045400ac059b4281132a85044b, 0x42a750239029b072000882104a400454e8ac30a8c17191bab43e9811ab90eb40b1108c6d8c45cd2005626044ae5188cc2500e3117682298a90a9d40a907205231a48c00519d158bc, 0x131050a26002893e378b8003e1700a90da4f360141e8156800882e5a1a400738a9d15869229d530396291044a228000e6873a87cae014c2b06eb4570882c9f521b4a01c62208a62a, 0x805542823301c404b47c64001f0bab0142636840108213000e6508a9d158752ba1c3e980085cd2ad8b889683730098da100420802005626044ad0f85c024f0eb0cd882028ad029e, 0x8788c44ae4015a28173742cd84e368400e8228000e6508a865161801158c04445800e62e1b9823219012463400302b03e98118890017134649e1d61a08a42b42a788319002b0146d, 0x11d12cc50ca2c00ed7c004a0cf373f4f6fc7d87c8b0e119d000cc66b38dc005aad96e3f28000a001170dd44010014003153a2b13e8b11a600200398048a508a9d1591a45a5c3e98, 0x3c804a0774b87d31078943d986e8333e0a2d5a85932368826400ff8240607025a800e6012822c6afe7f978d02c3f860ee1f83b320d0182c0a090345800e60128288882c3533cdc1f, 0x679d0dc227d828007345a6418ac05004a05e3a1d58a363a00178910cadc007345a6418ac05008025022218585e3a1d58a365b000d460222640073459e532020c159444445800e68b, 0x1aad4020039804a00a0c1d16cb7228b4ea0a001cd2219019856e00220b10cb6003b59e74371ece8007ebf1f05e678d4dcae7d9d0007345804a09906009580a7ebf16cb7229d45af8, 0x710ddc6ae0b1dc00730fb312f0f4c004f80a3a2d60b0683c46243816985460d3b8003ecc4c0586aae3a0017abe5f92c140039804a08b051dd2e1f4c41c480c87b30dd06351599f05, 0x5f41e0d055a8d82e7a43894ee005e804147c4c1dd6d111c4497c0039804147c4c1dd6c978787ca0e2718e02f093d0957a004590e2cc5122d8010a5189516003987d989787a60ee50, 0x34000e677008296a2d8722c1a367f1a17a42161590c0243000e6b7338097a00399dc020a891d458258710e10681aa61440c5a802262c1a981300039804147c4b87d310f661dd6cbd, 0x1cd7a425f1d58a385e8004643872f800735aadcfe43111d58a385e80198763b000e677008290cac342d55c2c5b90c5a7543000e6020c1a8c0425a80210686935da2d6681b9a8d5, 0x6f961110b860121a980037dc4e87239dcae643000e601272b198760f9dceb12128d4589851030ee003b2b0024e168d91677003198ec8271380001051dd0c506f9516a76572f46e01, 0x5eb184a4351a0006c7642e4781d44af400df268c974662ca247c064532000733f99c18c7001cceaa06fa58066b39030febf5c93464ba2c8f82a5a630007a1d44afc0024211fd7a00, 0x8584c1c003999d4a0d12800e60200a81bec65cb3464412d2283cba2599408883e9001c754f0941c00632e5be5944885143e5d0d096658584d9a001e07112c6002b97abd001cc02a0, 0x6f8045e402c8955c2e3fa4406c73398420bf5389400734c10112df2c8bc042145090882e2b09400733380c2890328c0480039a61be01502f4040e89158484220165121c5c8949865, 0x274b60f07800e6ae0115844754f88d7a0039805d4e9272181c253a914467a01a2004672e8b81c00519e9beae171fd8e673e964784153a78568800054205c539043a893e800e698, 0x5e8085a362b22cc2a31100c1e2362100a69b2a8441c00398049c0e1aab804162b34da82221355acd86cb69b6dc6ea817a2f1b294ce230183c80c429a14aa1c08a9c1c004ab103cc4, 0x19198b21533000e60e528095c01751399c506fba50c981290140595b0ed70310a969a00306a016c006399868d0000049c2d1b2d946a011c419c003518084a5001cc024e071406aae, 0x63888fa413f040aa5261a50360e0029cf01d3f000b89e091f4004e3d28c2ed3280a5402e3f9f4b2412d2782429001cca04e3d28c2e0c638b8ccb92787552893f104529e14801be4d, 0x759a40001270383e7a0ba8c8657572a8ff16160d07c505d1a47c00399043e174bc3c44c53a0f8b2aa040acf0aa0008c86805185d6c00398041ca5012b96c751190cf4a3018a4587f, 0x520898a742c8f14e2a15a9902a8418687c0039ab81c978787c024e3d05d46432b8f93c693f88856c53a16824081e2849865478147c002c9e01008001cc3e01270b0a08634ba540ec, 0x3d2005e8f002ad8a2245800e63e570392f0f0f8049c50433a5d669178b8fe911105d8aa335a2d48591e1014e5815015023e00281d869001cd5c0e4bc3c024e1f08cae87348355a7f, 0x4bc3ca0861f3a42ceb529a51e3f26c582e3e00141442e438be2078200f53a581542d420926a409a002c8540f0b3c160543b549e000734bc3c191485968b03f2c81c20781f8011617, 0x76990b8341a00186940d86c0023111f4827e08154a4c34a06c9a0076be0a8f97ebedf83e001dc1c0e0003a1054340380001270383eb61f1d19c870bc598a2207000e601270383eb6, 0x518cc00730733cdc1f1a0049c751b1ac063e0525844443f9500073008399e6e0f8f89ced6a355acd86cb69b6dc6e828464551a006c035e8d53202269fc881b290d02a632a8c86800, 0x5e88c8a2e3d00cce0214a200200398387c0a768049ccf373503ed56b361b2da6db71ba343a8d8d6032a009323562158a622220cc285b3290062855187022a719801da632a900660f, 0x2043946802c9f8202500038e602281d95c0a171fdbee070a60f4033e904b2890a880c88c1809400010703800c96532ca20e0003802cc3d804007307029daee008f866507787c4a75, 0x200ed825960054a2710a800e60e3b0095cdf803fca0231290d7cb651a00063314a2140c7332e4781d4489400014c0ed7ec0609486600071ccec025737dc050053845c983f8304a2f, 0x78901e45944bcde8f57b3dc4aae2b085148e4a8909425002002a5017244ce606304430a712800e60e3b14004ae128552c223f9085c0a0a800e601129d5be76803fc066b0c85d30bf, 0x430912c22211fc48004c10112df2c9406e15668845e2e45090480039838021512a94eadf3b401feae2b0596a9820224382160a54a629001cc020e3a854ecdf70141dc0a70bc05e98, 0x5b294cea3211585cc85c8f03a8912000e60107055be76803fcea24019ace4190ba617e401db04b289299c426062fa28623033a388406001cc1c750ab7ced007f9404aa5148ddd4e9, 0x1784d7a221745cc025098001c01280285cdf703853076111fd8cc129124a6c046b08423a450940047261c0c70b0984c00624642e18048681000730700cec0611855bf007f94086be, 0x70a19d2b63e3b1d7093583516370b2b82600071d80c230aa00861303000e60e3b01846156fb80a00312029c21333c385c255e8540050198bcc22500039bee07081014760308c2a50, 0x12294703f3c288803d210b9645860946169504824000e6f9da00ff0307dc0e15b0594b161f890000e2837ced007f8183ee070ad90e1317ab9222e0a800e60e2837ced007fb800c1f, 0x150ad02a65420c341600038ecdf803fc0c1f0485c48ae28381c2b6098b8fe22628dcd6a385290b23c538a85681532a1061a0a8001c0109b7ced007f8183ee070ad8a08717a002a16, 0x3b401fe060fb856c130485cd624570b8fe22628dc2a2f0b2a93c5a598ac24081e304a292380140a00071ccecdf803fc0c1f0485c48ae28381c2b6098b8fe22628dcd60d5216478a7, 0x1a818de7b020084647262ad1a22102500c00008141c840fb30dccf160189c3788a954422040e04c5721c641000073157843040000a0e3733d98350bada2cc511018000e00941bee0, 0x280410060c9386a09510b0142e0bb05601d192342400029cc1c06040649c171a825587b062941200029cc1c08030649c363a8d4062235008184d048000a7307020066b3090dda5e, 0x481062475784800733ab146c09000141c730321cf42356330f60d0f8b086a5638081000398040a08030649c351b1d412a2160285c12293015e13299a836020300002c2588e82600, 0x270d410121633cdc7b1b018142e76810268b42351aad66c365b4db6e3755e9a1526c82b14e09c2a000700446801891d5e13001cc1c05009386c60512f0182d502b1dacf17888dc84, 0x67810dc0400014242c168542c0039adc0418300540005398380206270d41036090b1da0a678b8dc846a010f6d56b361b2da6db71ba13629ad1615202c136480898c2400398141c01, 0x2f33c08351b1b8127b5784d166b06a68549b20ac538270480002053990160840901862800a8b1da5e678d8dc613d834269b0482400050320058ed2f0d46c09309202263048000aed, 0x56020ba03069e8120039818040c3c8200001028380c1204a1cf408118d46ede2f21058430a8180005090246e3809828582d5e0240012048e06e2e17af0260002838e601032102ced, 0x1115969145b10e16a33613cda1003a080e00008181c05060243e6e67b3108232ba1d68ad11458e83927048000639838121f660313e0d1195c1800398380c0c111581800398181cbd, 0x18406c192704800050380420a3358b4083123abc20000281c18a3168bc1410000140e381b13818000081d081f3e0bd46801c05c9c09001cc0a06070252e1f87b30dcae67830249f, 0x28395809119ac16fd7e3e1f4ae01158440f0800cc68d0888542954707094bc088000a07168c4081000038e6050381958ae04808248016bb4bc041b0c498102d98c2809001cc0e05, 0x2980c00730301c1c0156024466b5700806561103c800b5aa95885360a143802000140e73030395809119ad5c022b0881e102002dfafc7c011f41125aed1c1e10af10a4805800e606, 0x301c0a01072b15c02060d9084e7f1796a02000380cac0488cd602019598a0b010000a06038a0e80b000380a0703004041f3733d087c17ab0122335ab844428b1d05118230718893, 0x316c04000484010000500810020001c0284050001409038bc0e00028281400048140e2d028000602048240073519841a09000040407028181c0c1b2109cfe2f0205a560a9080600, 0x100406140080006040298c060002bb4080002024980300004066b0080002090211c02000281008000380410af008000408]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 666115 519968 autsM_0 autsA_1 autsB_5 specs_5 [] 9 9 511 63 252 44 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 519968 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_1 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 757664) = true := by decide
private def ptags_6 : List Nat := [0x5e4710005a471000564710005e2710, 0x5e281000568710005e671000566710, 0x526810005e4810005a481000564810, 0x56491000568810005e681000566810, 0x56691000526910005e4910005a4910, 0x569310005eb21000568910005e6910, 0x564618005e2618005a2618005eb310, 0x568618005e6618005e4618005a4618, 0x5a481800564818005e2818005a2818, 0x5a2918005e681800526818005e4818, 0x5e4918005a491800564918005e2918, 0x5eb21800568918005e691800526918, 0x5e2520005a2520005eb31800569318, 0x566520005e4520005a452000564520, 0x5e4720005e2720005a2720005e6520, 0x5e2920005a2920005e672000526720, 0x568920005e6920005e4920005a4920, 0x5a2628005eb32000569320005eb220, 0x5e4628005a462800564628005e2628, 0x568628005e66280056662800526628, 0x5a4828005e2828005a2828005ea628, 0x5eb228005e682800566828005e4828, 0x5e2730005a2730005eb32800569328, 0x566730005e4730005a473000564730, 0x5eb33000569330005eb230005e6730, 0x5eb240005eb33800569338005eb238, 0x569348005eb248005eb34000569340, 0x99062010910620108906201005eb348, 0x9146201089462010b9062010a906201, 0xac4620109c46201094462010b946201, 0xa98820109988201091882010bd06201, 0xbd882010b4c82010b9882010b188201, 0xbd0a2010ac4a20109c4a2010944a201, 0x9c4c2010944c2010bd8a2010b54a201, 0xb54c2010bd0c2010ac4c2010a44c201, 0x9c883010bda82010a4a220109ca2201, 0xbd883010b5483010b4c83010a488301, 0xb9ca3010a9ca301099ca301091ca301, 0x9c8e3010ac4e3010944e3010bd8a301, 0x9ca23010bd8e3010bd0e3010b4ce301, 0x9a0c4010920c4010bda83010a4a2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd104010b4d040109c904010bd8c401, 0x924e5010bda84010bd904010b550401, 0xba4e5010b24e5010aa4e50109a4e501, 0x9c525010bd8e5010b54e5010b4ce501, 0xb4d25010a49250109c925010ac52501, 0x9ca25010bd925010b5525010bd12501, 0x925060108a506010bda85010a4a2501, 0xba506010b2506010aa5060109a50601, 0x94526010bd906010ac5060109450601, 0xa49260109c926010ac5260109c52601, 0x9ca26010bd926010b5526010bd12601, 0x925070108a507010bda86010a4a2601, 0x9c907010ba507010aa5070109a50701, 0x94527010bd907010b5507010b4d0701, 0x9ca27010b5527010ac5270109c52701, 0xac52801094528010bda87010a4a2701, 0x9ca28010bd928010b4d280109c92801, 0xa4a290109ca29010bda88010a4a2801, 0x240000000c000000040bda8901, 0x64000000540000003c00000034, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x334000001d4000001cc000001c4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x67c00000674000005fc000005ec, 0x6c4000006bc0000069c00000684, 0x71c000006fc000006e4000006d4, 0x794000007840000077400000724, 0x7e4000007cc000007bc000007ac, 0x8340000082c0000080c000007f4, 0x8ac000008a40000089c00000894, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0x9a4000009940000092c0000091c, 0xac400000abc00000ab4000009ac, 0xbc400000bb400000aec00000adc, 0xc0400000bec00000bd400000bcc, 0xcdc00000cd400000c2c00000c1c, 0xd0c00000cfc00000cec00000ce4, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe2400000e0c00000df400000dec, 0xe6c00000e6400000e5c00000e3c, 0xf0400000efc00000ef400000e7c, 0xf6400000f4c00000f3400000f1c, 0xfcc00000fac00000f9c00000f7c, 0xfd4]
private def c_6_0 : List Nat := [0x210b0dee1003c1de1340800dc3c869ccf51b46a3a38181da0d30581e0021a813d000dc3479260773f46819c83c3d17d90400ab847800370f068981e000dc723a8d1e40079430dc6e, 0x41c70b8874512ae600372391a18863cde81b7aa1d147a4192ae400370f1c2c8b936e1a731dc6e383c001b9c2345a0ee7f0c79bd036f5b90011c8d0c1d8f03086000dc40ada351c81, 0x43a28c577001b91c8d0c0f150dbba9cdfafe3b1e1ff00bb21d141cba800b901bb000dcdb1e2a2e4f37a5cdea5c24d528553a1d469f745fbaca575001b87e284a5d0008e46860f51b, 0x54031f90d934fc921b2e26018001e2a11a8e0c5caeb7706124f4832c03000720a86150980317162d972030ca5f772b0ac6b67b10c87c223409ac25d95018006d2c8ac56002391a18, 0x2d8e94e7d01829b06b160457ca02c8b97856001b8923c79260085cbb396a94272402a60630bfcf63d1f2bc6699223f5fc3e0050ea21aba53d8e2122001f90d9f86c925c4c0f0003c, 0xdc72205c5dc45b6988fc4c8115394582f184196158003747a3abb001b8780c248f836fd7f3fe017680b6cac33241f558a756000a40a763b4f62c0f3115800502844c7b001b984b7, 0xb9d4e4f37a3d6371c1d945b651001ba4cf37a3d61d1b8e4422327944c66529959442e7220452591596c5e5d1897932605100499068a28944006232350c400370307920561ce370e, 0xb8258c0a4023c7e1678bac006e75ab87ed00033da81e2617d2acf0007cc24f4b33c0029671acdaef670024c8a67041def036190000c56498c48a0b945e47328800dc0c56498c48a, 0x39c6e651c6736c76cf68085d65f080355e8008afda49d3280dc60d00275a81f30a7124302324d3a000f12d2a9d001b8c4c693228743f71994cedc4e8343e880680188d82f97c006e, 0x1b81aac9349e540c3102653287ebf9ff003214514176db3cce3b683aca45f432fc22690040e0b0784c2c609b3299dc8670049914ca04bb1da6904800dc0c56188c851932282f31, 0x4d809cae433198006e062b0a262320264d2706caa53287ebf9ff0033b3cd2404505d84866517c14ae1d0fd6667001ac58115f280b22e5e328006e062b0c46434900120d199495c9d, 0xb944c80d9502653287ebf9ff00349013a673333900ae052d81a005b00db06b1604594be4ab08b0b6002cd6e11623603c4c012816c2e2d2e96c00370fc74b367002070583c261630, 0x1b81aa864102b6731a0318486653bcda561db89c0652b000dc0d642a0800cad9cc68c2653bc5ca021adc06d870028ac3a65b31241d2b00202d781c160c51001b818ac9349cc48a, 0x53b1dae73d8b0ac003703550c82056ce60c0b95866c3293b8ca8f078615a7f23994006e06aa19040ad9cdfafe7fc00a23b61949becb77030066516045407b173a8ca00662c09665, 0x328d0cec2432dc225b5f359a450338001a522432cce00add72bb1b8faecca003703550c82056cac78180c94056001b81aa864102b6737ebf9ff00288302e561999604488229cfb06, 0x54320815bae598185679d9ebaf4af57ec161b158cd62c2119deab9270b8869027000dc0d54320800c323d59ab827138006e06b2018a82056ecd67ae576bd5fb0586c563091ac7720, 0xe034006e0603550c82056c9c5639bc868124c01076e006000dc0d54320815bae59818f3b3d74cef4af4c4c8f5afccccb609b486c3379158a7123b1cee486b9e495724a2b000dc0d, 0x6a354c65600030dc64313f0e6c329bf5fcff80145def0661b094b02eb68d44e0e1e02e753f0ec86b421800fcfc1710ceea40c18d164300281422d27001f8733b4311a8779064f08a, 0x3003c000c16095b043001b818fc39b0ca6fd7f3fe005132188865625070f017081d4fc3b5a0b084a04a89c5c5d6cb15b4633435912aa2f03dcca51e83c00670e07000a0508c4ce00, 0x7bf0e6fd7f3fe0051814120d088510e188d473c81c1940bb0f02a11ba046007e42cec43001b818fc39bf5fcff801458653069901e622b0712e780105cea7e1dad086a0138b99ad9, 0x7bf5fcff804047c236c31008981a0a866ce2180152940e8a8001215b4c905b5988c006e063f0e6fd7f3fe005107c0a0906a7c22a50aa9d56ad57ac5648623ad02c4af207800dc0c, 0x51b11682c210002442161c858003f1c83c1e001b81efc398d0803b5a178000f7e1ce62c99a4f66b3a9bce4ba00063f0e6f20585dd878071dc62a221825921c28800186e7e1cde40b, 0x2890c006e063f0e6fd7f3fe01012f108a6f23f096eca3622d0585100030dcfc39bf5fcff80404bc422990d28991990c006e063f0e6fd7f3fe005118094f13e0b976025e3f07aec49, 0x7e1cdfafe7fc0084430e05de41e3317838000610df8732114c60253c05cfc1e6a35546c40f8b0eeb40c18508962687800fc3c228ac1c0e000dcfc39bf5fcff80404bc43181e02e1e, 0x2f09130537607866ce06800dc0c7e1cdfafe7fc00380d8097a18f2468391c0fbb019b2130abc47e941509056c4120004a720f2368e08120004a68392bd280e122b556460f000dc0f, 0x7909cc41f04a218a530c138282e47bc58cb4089a0be09001b8180d503f0e676339e02ef213bf5fcff80404bc7ebb1243eb4628b81e00061b81efc39bf5fcff80072188d06bc81d01, 0x47a2c401048b607a0373078006e1d870000c049ba1f428750de544115168c0f00030130da3bc8440d003f01a0904800ec673c05c127e2f26d340204800180f06a81f8733b19cf017, 0x8ac5a30552c0ddd8ed3515d04183ca2c4c904b11c0aa64b8803e00049b8180f1dd38454fa4542934a14d3696b4a643a211189c562d182a9606eec3509cae904b2088e050c299b497, 0xa301825a1c95d64a426b45161610000dc0c3abc81e3b2a9606eb20836040e95505072820a00018093abc8d457410611e036f27c422000024dc0c0f3c81f0e88444eb4fa45429313, 0x49b81e1e791d61d108887c4040ae44a295e8ad7e2f608c584b1625cd8cd61e000303e1e3abc840024a9546ed81215d041802a3cf29c588445af11000154dc1c815042400030eaf2, 0x14d3696b4a615d80824b161069702880006e0683c761e46a38de740c0dc3eb470878000c049b81f4e1d8783e22a7d22a149a50a69b4b5a53106582d3003c00791d506582d3003e00, 0x47a38f2030a009b01008b4d7c4b0100018090c238aa58a7bb1db503515c4c9602a5db41017b61e2031427c0600061546e392baa84800049b8180d07d38443012d3e90eca85269427, 0x6b22c307001901a2165901dcc9e2d8e862d5559fc3a0a49aa88a02001ba25148bc540600370341e3b0f080eaf22c0910402202e5706d01000186e0683c761e101d4aa37519603e18, 0x1c861480300030ae18001b88016001ba20140001de40a08000121b050000af5038000a6e04bd00a00049b9e60500030dc0d078ec3c20791d43f0e88444047a60306305a1c95d484d, 0x68001808040001a023f1c8360aa400c040004d2406000683c38020800c30985a06c1416618080009060883600260dc30a30c00018550c000040d078721c7a60052311101859684f, 0xf00013670e800040e07a600cd909855a2bd78940148a890640009ba028010d01829300300026e60a0006c15480180c000c070380009a0860000d0784000020b8651a0f0000a8e08, 0x21f2324a8d28c32003745440000609c3c0004cc832000602c1600014341e832c062810e0a4451a8e0700c321b0ebb2cc1e0f9bd6835031c5b23209a597a590180012290f8001825, 0x54b4c6c0a51c48c84a0f80004030c82e1a0f4192d46351b1f128560d07c00090d068011232158941e00008170d07a0cb018a043829110d8643aec98d981c1e8987d0470102d07116, 0xa000dd530c80013510a0000af602800050d0c43a80148883d06580182c329802360241e052fc3e202e00c0002bb9882e8a10000040305c341e832c06530046c048314087052221f, 0x5fb08345963af03c15a3a3440000100c0e1d242514ea90f15078ec468383e00048843c00370cc3a00012600e3e05811b0125fb4c901200030a60c0001c0af7a38769ef8b3052a819, 0x2e07d1a996101834595aaa45c2f001b8742e00026da2d001bad82c001bac22a00026c029001babe27001bad22600026bc2500026d02400026a02200026862100008b003038483e99, 0x24882100026ba2000008b00303a60400aad8844566ae03e854f120944c27b50a6d62a165885b6e1782c096308d92df65b85c5464a4612034990580004584c00c0e200556c4342, 0x8a143a482929c06000100c280c0da600e222e0203e8d4c8380c1a0f2a5ba2e0d00044030a0303607050483e99670683ca71200004030a030101b038828554ae0641421092643e22, 0x4a00400020185c02048682c02000a03008000105c06980097008955802c46944c87402009301c1e0b0880180c14196416000100c0e140d820180b07888495c1289c522ab10682563, 0x2c05838b40100012650100006110086e8e140782c02000080a7f4287012a81910a51321d00800dd0f010000403009d0f4050a011ee084c3e51a8e7d0380cfb6c85426f1052045641, 0x2b00c00100680514020003402010000640020185036980e082b80402920a4a70080002164cafc0a05000245005000042c030e8117e04001b87e04001b86803000041e184182c0540, 0xc0801011280200008440200020342083020000207020000401]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 666115 757664 autsM_0 autsA_1 autsB_6 specs_6 [] 9 9 511 63 224 49 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 757664 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_1 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 890528) = true := by decide
private def ptags_7 : List Nat := [0x5a671000526710005e471000564710, 0x564810005e2810005e871000568710, 0x568810005a681000526810005e4810, 0x5e491000564910005e2910005e8810, 0x5e891000568910005a691000526910, 0x5e2618005a2618005eb410005eb210, 0x5a661800526618005e461800564618, 0x5e2818005a2818005e861800568618, 0x5a681800526818005e481800564818, 0x5e2918005a2918005e881800568818, 0x5a691800526918005e491800564918, 0x5eb418005eb218005e891800568918, 0x5e452000564520005e2520005a2520, 0x5a2720005e85200056852000526520, 0x526720005e472000564720005e2720, 0x526920005e4920005e2920005a2920, 0x5eb420005eb220005ea92000568920, 0x5e462800564628005e2628005a2628, 0x5e862800568628005a662800526628, 0x564828005e2828005a2828005ea628, 0x5e8828005a682800526828005e4828, 0x5a2730005eb428005eb228005ea828, 0x526730005e473000564730005e2730, 0x5eb230005e873000568730005a6730, 0x5eb240005eb438005eb238005eb430, 0x8906201005eb448005eb248005eb440, 0x89462010b9062010b10620109106201, 0xa446201094462010b9462010b146201, 0x91882010b5062010b4862010ac46201, 0xb9882010b1882010a9882010a188201, 0x944a2010bd882010b5082010bcc8201, 0xb50a2010bcca2010ac4a2010a44a201, 0x9c4c2010944c2010bd8a2010b54a201, 0x9ca22010b54c2010ac4c2010a44c201, 0xbcc83010b4883010ace22010a4a2201, 0x91ca3010bd883010b5483010b508301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd8a3010b54a3010b50a3010bcca301, 0xa48e3010ac4e3010a44e3010944e301, 0xb54e3010b50e3010bcce3010b48e301, 0xace23010a4a230109ca23010bd8e301, 0xaa0c4010a20c4010920c4010b524301, 0xbccc4010b48c4010ba0c4010b20c401, 0x9c904010bd8c4010b54c4010b50c401, 0xb5504010b5104010bcd04010b490401, 0x924e50108a4e5010b5244010bd90401, 0xb24e5010aa4e5010a24e50109a4e501, 0xb50e5010bcce5010b48e5010ba4e501, 0x9c925010ac525010bd8e5010b54e501, 0xbcd25010acd25010b4925010a492501, 0x9ca25010bd925010b5525010b512501, 0x8a506010b5245010ace25010a4a2501, 0xb2506010aa506010a25060109250601, 0xa4906010ac506010a4506010ba50601, 0xa452601094526010bd906010acd0601, 0xbcd26010b49260109c926010ac52601, 0xace26010a4a26010bd926010b552601, 0x9a507010925070108a507010b524601, 0xba507010b2507010aa507010a250701, 0xbcd07010acd07010b4907010a490701, 0xacd27010a4927010b5507010b510701, 0xa4a27010bd927010b5527010bcd2701, 0xbcd28010ac528010a4528010b524701, 0xb5248010ace28010a4a280109ca2801, 0xb5249010ace29010a4a290109ca2901, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x9c00000094000000840000006c, 0x12400000114000000c4000000b4, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1d4000001c4000001ac000001a4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x8c4000008a40000089400000774, 0x9140000090c000008ec000008dc, 0xac400000abc00000ab400000994, 0xbc400000bb400000aec00000adc, 0xc0400000bec00000bd400000bcc, 0xcdc00000cd400000c2c00000c1c, 0xdd400000d0c00000cfc00000ce4, 0xe2400000e0c00000df400000de4, 0xef400000e6400000e5c00000e3c, 0xefc]
private def c_7_0 : List Nat := [0x712dc73239b48a6f3818ce5533a272dc01053c2bc0c0d1e8c607445bd0c70f17c87cc4a04f8b56e0082c1a0e563e4206245192bea8001893d3153000e07a3e1cbdea40091d1e4547, 0xa2226a809014993af9738f4c6f6500a5400044a14fa153f2189754002a84105479e00f539148c70a106adc0c027cd1000163f1f0ac944c019d2145badc008808b81ab05aa2f5904a, 0x7b3d8010591cda45379c09e72989d081ec003c01e0b068387ddc385785e11540685a007e43024f88323bc400f14480812ee770000c0d78bc400aa101e00f0547d4e45231c4914325, 0x749900c037fa7848f1001e1550503881401f7b48a712306bc6009428824f8a0002803e785501d1209800820b223ec8ca8f14a4e000a00faa8407803c160d078413c2e9457b51e231, 0x36802768904855fafe4502cda73131b4000b399b44631299f52a5436801413b9e4f6a3503c2a84e177135050f1448242a107ebf914e768c10166533a1dd45a43802760d0b051fc8a, 0xa1506803d1c548da590c3dcd6945085ce4160a1fa084d333849a00449f42a573f1c801059dd46a03d9e4f68745a351c70eb9f4fe8541a02a8f087368342cfe4519012ff5b82c4472, 0xa048a492593ca6546d269cce47d2caa90eaf35161dc154502dfefd3205800160aa242a005ea50507d001c8ac163f1c8007835860e600961f0da009dd46a1059e4f67d3fa1d168d47, 0x541a8b0e213a2d1c190b0027751a8416793d9f4fe8745a351e8541a048a492593ca6546d0b0e4fa3e761449a3458bf4acce29bdd2627350027751a8416793d9f4fe8745a351e8541, 0x26801170f35002432291c924a382c49e532a368d0a2b65322c88ae470649a0082ceea3439e5428b3d9f51a7f47a15068122924964f2995134da161f0e5d87d288d1fcb6531948848, 0x8341e10165a880d75439034f900049c8007d0b4160d0726bb0503e5023cd6380748e444684038001682c1a0e2027c8645231c23c9b0a864361c6a218d11ccd660dca8a74687492e4, 0x30b8ce6000c1c9c65b0d274e4002f8793e72000581c375088050ec070002c1f13bac6e003e85a0b06838383e276a05e112d9148c70721f3b06ecd1a145620e000dca8b31b8025b05, 0x38002c2082c1a0f082754c8aa9438001c1682a4ce47d5008073239ac889e4e373b8e400553547c7d0024c2d05391ccb3239ac889c3122aa4e40082c1a0f0896c8a4639358550c60, 0x200025a8743055c8a549c41c7112fc4922cc24a540078358692600178c14a8b00180c2e3438002d0539966473591119304e18915524d001c81c16828809a983701d0f22918e0728f, 0x268a03108854325b22918e0730d871a90ee445a392a1e7196c349019b392e4a2001c0087722b8805f0f2451a491b338800043ab96ae35696c34a5480c066926718ca6fc590d480ba, 0xa4d2a974ca6d383087433741cec0ba2506132d869b85f0f2703000a783c2e003319e040e0005a0b06838380e1f138dda817844b645231c0e540b5398800e000705a0b06839c80e7d, 0x870dd84382c2a43e8b352388618001388ada1b8000f489bcda0b2292c90500003d226f360b4160d07844b9bb2261cbe493092cc6513294cce566d23a0e6827000584007a44166f36, 0xc05a934aa5d329b4e39a1d28862405d0620000600f489bcd82d261407d4059232503e000c01e91379b41472324a07c0007a44de6c1682c1a0e200c2a9aa390709e4c28848ca170d, 0x3c4c2c008281c0e008301c0e00838580f37a45266d4aa5d329b4e0c07e110a8609c510d9443a532b3688140394a158687e8785cd2070001e91058341c3f089bcd8512894cacda27, 0x57b7c7a3400190cafe140002c070a9c50c2006bf81283378644e0003858e0850e88000180b87e2e18000602e1f8b0600016039b03e000c01c2d150c0002c078a0600016039a02e00, 0x7c2e16038c8f01538aa89efe32024a26f14864e8407d134800080d2110890893400160c07c2eb8192a89eff3c09e30151a1608abc678f46e57200002c8a60a04740b5a0dc0017, 0x3c09e3015451c4e08916825fc5411ae918a24f0a478e768c0a083d5b2bcf43a2c02de43a000e8b4a81d0003e170385928323c054e2aa27900ca0d2a3fce02d0e88d7475462787853, 0x7f024a26f14968281120b814e681d000f8c424b3c624a579a000160f85d28325513cf00d7f1442a8a7d3a58b04018f53c8f578b038245cab166352d000301f0b01c2e94192a89eff, 0x600e160f85c64aa278a1a6780a9c4de193a225f6ff13c61141408b81ea0329b94b045603ddf2571e8dc6e000ea44ae496394c001f0385c2c94191e02a533b228e2aa27bfc740d, 0x419bc323a0005c3e78370c86e000b8602c070fa5064aa3c13c2a7113c6050ff1d34c6e0d2a1c03a233aa31449e0c8f1ca5822b004e000f85c64aa278a1a6ea3c3f81237693a4bc37, 0x1c8e0b0af1a0002c070ba28e227203a4ce2d519c1229a14864223980b819034249294e981a87118340005cfad50714c00170b01dd4d33118df2f81c0e55eaa3c1602a7110035da09, 0x24b05904e28bf81a007029c947c621a0923b67ad8624a00380ac33642d87ae26592894000c05e30382c2bca8000b198cee9798340489200000e160c05c4e15388d01a891000a30f9, 0x14c8068861002400070b8602c991ca8874538c95236ee4e891ff1d8f47c68000c01c2e160f94c6e15451c44e34431da303920151dcf901189126f068a5d24d16904229153929c068, 0x14ad86c800902de8b01e02c00070c05c2c1f0a9c4680638094c6200ec61a43916aa8a8bb320a1dcd82711d7c1d0005df03955190caed1a0000e161b854e2271d14c1a064480812e7, 0x7a38130af0e17518c01a9254e060001c2e180b1bce2391dc60e8860c84000070c0583e170aa28e2340318d121d431da31191cc6d5454320a1dce727c763c4e0847d96be60c807a33, 0x370c81a000b2190e0b0007c04460325012000c460b206000584e370a8241602082a80c020007c0e160b89c6e090580912060685514657484606625d95428713788600282732c7ac8, 0x5128d201b180050a922bb3c6215762d45c4e6935c18150007c044f133582a0003858de8349850000d0b05420000481c2c71068000407178c14609000580409058541a020007c2e6b, 0x191e0be1e2624428000b81c2c020f8c8f0460a02d0e157187898a3382445e05491599e1927955ae0b0005c041f18bb16a2a27345ae080c8000e160b8083e323c11828877202c3448, 0x49055d4a80983c66dc694104c231eac9deb61e054000d0a0400a080639da4a7078ade8031e1e42a000481d481400040160b0005c3e02191e08c0b0a38cb61a2424016000f85c040b, 0x17371a43e0609846d769ac9e00f820f4f6b527308ba04569fc78355d05400020b01c2e0d0d28c3c8537a1cb6904c8e42a1b6982018ed0a8001a1307bcc36000b0241a020a05d0a05, 0x580e02058401a170a1c146e341b917a2a6db447c2204065a6c24104e083d5a81092914b170482c740640010059fd7e04020000e16010501a170f82c208772069466f0f2142abd, 0x2c3082a00058081a100b81c2c877205506e30f28ce0192fa4534491c9fc1e0806345d22a08b201e000b02c1a1704841c8e3249fd06d35404c1e1b6dc10c43d491ec6c125b310660f, 0x6c84ca4e90c8001a160403110e908830001005834febf0182818e9098458ec428028000d0b8403e0b5f9fc06bd69aa0260e213a6080a1ebfcf6b502139840a000603e0b0781a3045, 0x68152408282218a0309845e8190001c0409068582e10518a9a27024b7832054906c108808c0a083e1e848f612000580e020685c28a3151c1a6a8098386d041e8b11a1b0003418d3, 0x78197a2e6909846f0379802a77572b488b21e2e86c354901002f90080016070b008120d0b8541e065eb94c21e519c054d16f888141248814329269aa0260e628f466ab028001216, 0x42071524e653188e0a0000486445b01800010f85c16bd1f010623861014001873462351d8e0100001081e002000c05c3e0b07c600c011c0c5840100058280b0101c120d02869461e, 0x5e8f9a00a150fcde0f272d162080100012140380816010baf47c0a1528c5cdc0737606050323858ca6492c1e00048042e0b0101c2c140faf47c0e6eb4206050323858db810b8e011, 0x105c02390080016170082428bd1f03a0604028191c2c0100c48a97596004000c02c0217068597a3e0200a331b8e839f62881bf5e00844224060c018001617010042c070f8340a06, 0x80200be0020001808c6020000c046202000020704a6c0600]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 666115 890528 autsM_0 autsA_1 autsB_7 specs_7 [] 9 9 511 63 165 46 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 890528 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_1 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,5,4,6]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 1814388) = true := by decide
private def ptags_8 : List Nat := [0x3d24b0005b04b0004f04b0002f04b, 0x5e2b50005a2b5000562b500007c24b, 0x5e6b5000566b5000526b50004e4b50, 0x5ecb50005eab50005a8b5000568b50, 0x5e6f5000526f50005a4f50004e4f50, 0x5eb150005ecf50005eaf5000568f50, 0x569350005e725000527250005ed150, 0x5e3058005a305800563058005eb350, 0x5e70580056705800527058005e5058, 0x5ed058005eb058005a905800569058, 0x5e725800527258005ed158005eb158, 0x5eb35800569358005ed258005a9258, 0x4e4d60005e2d60005a2d6000562d60, 0x566d6000526d60005e4d6000524d60, 0x563060005a8d6000568d60005e6d60, 0x525060004e5060005e3060005a3060, 0x5e706000567060005e5060005a5060, 0x5ed160005eb160005eb06000569060, 0x5ed260005a9260005e726000527260, 0x5e2f6800562f68005eb36000569360, 0x5e4f68005a4f6800524f68004e4f68, 0x5eb168005eaf6800568f6800566f68, 0x5a9268005e726800527268005ed168, 0x5e2f70005eb36800569368005ed268, 0x5a8f7000568f70005e4f7000524f70, 0x5a307000563070005ecf70005eaf70, 0x5a507000525070004e5070005e3070, 0x5e70700056707000527070005e5070, 0x5ed070005eb070005a907000569070, 0x5e727000527270005ed170005eb170, 0x5eb37000569370005ed270005a9270, 0x5eb180005eb37800569378005ed278, 0x569380005ed280005e7280005ed180, 0x4a102000421020003a102005eb380, 0x6a102000621020005a10200052102, 0x5c102000539020004b90200043902, 0x421820003a182000659020006d102, 0x621820005a182000521820004a182, 0x4b182000431820003b1820006a182, 0x6b182000631820005b18200053182, 0x5c182000539820004b98200043982, 0x43a02000659820006d18200064982, 0x64a020005c20200053a020004ba02, 0x4bb0200043b0200065a020006d202, 0x65b020006d3020005c30200053b02, 0x5a10a0005210a0004a10a0004210a, 0x4290a0003a90a0006a10a0006210a, 0x6a90a0005a90a0005290a0004a90a, 0x6490a0005c10a0004b90a0004390a, 0x4a18a0004218a0006590a0006d10a, 0x6a18a0006218a0005a18a0005218a, 0x6498a0005c18a0004b98a0004398a, 0x53a0a0004ba0a0006598a0006d18a, 0x43a8a00065a0a00064a0a0005c20a, 0x65a8a0006d28a00064a8a0005c28a, 0x65a120006d21200064a120004ba12, 0x6d29200064a920005c29200053a92, 0x6d21a00064a1a0004ba1a00065a92, 0x64b1a0005c31a00043b1a00065a1a, 0x53b2a0004bb2a00065b1a0006d31a, 0xff400065b2a00064b2a0005c32a, 0x10440000102c0000101400000ffc, 0x10840000107c0000106400001054, 0x1144000011240000111400001104, 0x118c000011740000116400001154, 0x12240000121c0000121400001194, 0x12640000124c000012340000122c, 0x132c00001324000012740000126c, 0x134c000013440000133c00001334, 0x136c0000135c00001354]
private def c_8_0 : List Nat := [0x8b458010f2ec646c8c8d000111152a8a26102c451a4308c802251389801e8080400198ba1b460005f2c42a160083286140087160bf068443612ce66824be0004c3c120084c2e1509, 0x47a370a2c16548180ec7d74332523a40008da901ecf690ba3e002d8da308c8d46e3b1e00074ba5b8e2e818d0080a94ece2c47400364811dfa8d8e0021e1b8d80235178b4680115, 0x85160b2a492a212a39462e81ecf690ba4c000e8716725001e0eead9200148970d0255ac73d9e643230048644de90800924a48c88004c25a4642008802624090043e21100043c341a, 0x87a5215279423a3c007ec1a4f2804331743393801328c19ca001067e9e0f4ac03b2d7232938000ef403802408c254563c1c9344013146782e4c00902b5191e4a26e486b2149a4c00, 0x78140a000642d873200042d289b85290b32091c9a50338faea3e007ea364c003c1e8dacb4c3a40e75548724aaa35c8c011e3c1e996987481ceaa90e87243200047a408c2542e4726, 0x642d8728c489e86ee9649c47200753343cea0036d5a793b9f652003c1e8fadb00174b6e73e8023e1a8d8258f2485b3e1f1e56a31781130c80163017a5d3cdb3888cfab37920106ea, 0x642d9ad2048b006e2a51b4cb2757486c00067a018011b0d25d3c753986d666b12aa9a90683c32121b000261e1b0d28167292fbad9e2575164720b4ba9ce2ad3d1d596aa0386c0124, 0x2d480366a8c016c04525ca8452bbc472000db6cb65d8d8944a00128743095512a0f8583b3a44a00559d4f8a873064b0a712802171f87868130e8db1d9f24281ea42bc3106c1606, 0x2e1686a894890894223db545e0b5f2292e522b119e2450039ce87676399ba851f11ddc2232159e622002f85e225fbc09e22002d4ba5b1b23122354b274727c3a9c5cee639161dc39, 0x701d004005a8d5223650109324a2d17164265f148a0f16a9f80cbd0102c040031949e250002d494505b340f6706abb04c81588184c005a928442f3db54a0005ac3e21141ca6540a6, 0x8b8096b16130016a45012591235010016a024ea98ba5b1b24480261c9ecdcd576018e4a37496004005a8d922495b2207239002ad6471130016a5c2d0d52236262654002429cc8cec, 0x2c2884c001286db639130250e038e2ae0c912c0d53c964e9c44a000db6cb65d130250e36488d52c9d1caa080751c801285d5428cec5874900010603161947c38b9ddc721c800365b, 0x6d89434261ca1d56f47abd9fb063e3dcb040643e13ca70501c8ad23887846f9783bc2613002dd9235228012a881a100001b6d96cba1a0e0994b0603818b0d21c80150753b2add21c, 0x230011a8e1a929be46000763ae866170b40806340202a4c27d4ece362bcd086188f524450004e3c230d86a36251c80252254c894007a9236d4c5c2d39c4a0043ad412230006cb65d, 0xe4271e1186e3a33280024e5d2dc5d449552960ee508b23466ba08341a430198008b1189c508c5d2da9632195d2886c334694000e866170b4081829544106911862c6619206adf, 0x6b8e4ac003eb21ce5c0d8e56450402b9aeaf0395000500626540732800198d139829da9638940003017b4472000e8714c1b0006c26130016c271e118e64c5012a32511c832883813, 0x99652aa956168ea5f2b1901c6800168b6d13200020d66b8c0be000cbf60c98458c8b20009a6540783d1b4a92754abcae540026540692b800261c2a2c8b473402b8acaf0395000d6, 0x6b039308b191a0001d59168faaf390d0fcde5b34496500523d143c3e80080b6061f80090468f0e40009b21ce0c05171a2710004c3aae2fa292e6c05191a2e72e1b800c85b0e0d800, 0x660203a45061b8f2c86b1f4b47117040d6bc4c3b4a25341a09e44500460685a3f3a0dc71001dcf6ab370008aad4ca30391c2280026543c1e8b268371d52686389f4b46d769ad920a, 0x2291866773c8c058404425552ac61c99781023934706165ae5c85319371341628944009e4b99ca200878cca2cc3c9ddacac080cc010f19918a200663a0b85a52841a046161180013, 0x8894ca863351dd38e82f150001366444a6544a98cbc797418c00134aa219808852b0205f65ae5ac32180b11acf2492870df5f93cc6e13180148cf07950002c8914c00132a1a19808, 0x1c23d8ac80523400b66f130968f628291a00470e138951f9bcde00591bd143121a38de0009b3062676f928d04c08310d4002611d24680012496c449040ce009324062630004d989b, 0x510e006004316006a12da8a3a8d1300134a10195cba5b8e231b626018010c5837a4132a03a9a556af36960008d66030d86e740e9be4c27311842a480010c763aaad5c782fa34924a, 0x1a912e7513265191c0180006a44325ceb181316e3b1a1300006a44325ceb184f1c44c492510dbe9c3d8319026002910c973ac611c7e061b984e8148a8b8d2130010c5801899208e, 0x518c06326f12494c51c0010c033aa28060009bb44e0009c2936cc2a07418a4021dcf26b641b1ac5e15041da9845a0c64b45d89c9ebf13000266366020d40333b7c944c020100086, 0xe2212aa9561d4beca0690d6e370680026d121800a2263d165366d3c428d6271c290861c4425552373ab281ac55f1289c610ab882a00524941f11678b2244300164bc956439c3a0c, 0x7001ceaaa1c000140e129b5361500145360a06838da0a0004d400e0004d320d0014614263c1e8b215068e192430e828c6d601839308b1902800a9561d41c372180026561b800b2a4, 0x238f18ac016988c0170b361e61f0b002149b3d054b278050e0d69d1d1792ac873874180b3180c64de249298ac0179957e0b00229700b05800623a7ea3c740044a58bc3a738ed16b9, 0x57a55901d591c83e034525c62030004ca01f002593a6b0b800b45c73858007a0a964f00a4dc2816a40ec8c0288549d42c4926c99c03205800f07a2c87552752fa3d123235b8172b1, 0x9328c64010004c8c150004d980b00028f07a0a96416165185c067d00a2152403ac98be37320b578620fb00664e6180c00131c8cc0127199e0f462442a5acac3a8418048273803e00, 0x53008e3e24395bce0221cddeeb27828000187824351b92034f5215e0441c6d0509450f21221590eb2f02800135302800b9658c806000500c1a0b130208a15009dcf2102005972cb, 0x843361b0905000021a8dc901a7a90c14120a7f3050cff08c02030281c1014000995c220000824351b92034f5215e0282498458c8140000c6c1a7a01824352490af0c50f08838da25, 0x1eb942c0005005faf4068387c8040881806679994fed50901922ab0d054004925b8c24007e80c0e98458c806000088c14000086a362587029e90683c32120100004351b12c38120a, 0xc06410ab3402d807c329988014093bd8a1659279683f189040a0500004f8c739a104ef02d14990d91785800010500dfaf40ac6c3019042acd00b60194cc160f0f17e15002796831, 0x7035faf47abd9eef80abe5f4fb7e0793c4218b017e290f80156b239878000d071d0cc657985c00010531e44028a80800016aaac0c160000414fd7a3d5ecf77c055f2fa7dbf18e03, 0x3f5e8f57b3ddf0157cbe9f6fc028341c163981c0a00008280a020680c1c747ebd1eaf67bbe02af97d3edf8c73e1002e1c0f279681f212086207603bc5255633b06407000041405, 0x387884216005400010502528400e01e445a1aad9222c158540e004a461903626129a2de2e0d4ecb7112a1baa00c064d0150004c3607000040a097eaac0e0618ae00c0055b280c07, 0x4a1d41a0b160b8a7110e81590d03d9700c080004dd0060004ce2050000414fd018141294030543019041a016c03e198801409314562d6d00c000d07054e615000041409068382e7c, 0x6a8d41e2f62928988e7011c1e005586e23138a354602f6885400cc183542895511edd05c1aa95be1025131a48e630c428002d0d1d0883d850000a8ac5824120045c6812000041409, 0x6804008000081c1a0e010695016089d504ab5807004000082528a8042ac240f0a8341c072d1702c83383b00e00542bcd2160004c2a150004c1e0f0021c3a1888aa227140a1d4ec15, 0x1004020001c24080001c02c703800080703800070602000020a0181d8e120146c1ea8559d4160406020060009850100005004060763848051b07aa156750282d907b03010b8a7, 0xc102a01800040302b38060002008100c010001a0b040000a0401a880800068080e0a048200a05000041a75068000604498340008048055601000201201038081e080000a3609, 0x601039700200008340c0100008027b00800040564008000301015a003]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 746529 1814388 autsM_0 autsA_0 autsB_8 specs_8 [] 9 9 511 63 242 39 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1814388 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_0 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 1547936) = true := by decide
private def ptags_9 : List Nat := [0x5a471000564710005e27101001b38b, 0x5e6710005a671000526710005e4710, 0x564810005e2810005e871000568710, 0x5a681000526810005e4810005a4810, 0x5e2910005e881000568810005e6810, 0x5e6910005a6910005e491000564910, 0x5ed210005ed110005e891000568910, 0x5e2618005a2618005ed310005e9310, 0x5a661800526618005e461800564618, 0x5a2818005e861800568618005e6618, 0x5e4818005a481800564818005e2818, 0x5a2918005e8818005a681800526818, 0x5e4918005a491800564918005e2918, 0x5e8918005e6918005a691800526918, 0x5ed318005e9318005ed218005ed118, 0x5a452000564520005e2520005a2520, 0x5e6520005a652000526520005e4520, 0x5e2720005a2720005e852000568520, 0x5a672000526720005a472000564720, 0x564920005e2920005a2920005e8720, 0x5e8920005e6920005a6920005e4920, 0x5e2628005a2628005e9320005ed120, 0x526628005e4628005a462800564628, 0x5a2828005e862800568628005a6628, 0x5e4828005a482800564828005e2828, 0x5e8828005e6828005a682800526828, 0x5e2730005a2730005e9328005ed228, 0x5a673000526730005e4730005a4730, 0x5ed130005e873000568730005e6730, 0x5ed138005ed330005e9330005ed230, 0x5ed140005ed338005e9338005ed238, 0x5ed248005ed148005e9340005ed240, 0x910620108906201005ed348005e9348, 0x89462010b9062010b10620109906201, 0x9c462010b9462010b14620109146201, 0x9988201091882010ac462010a446201, 0xbd482010b9882010b1882010a188201, 0xb50a2010ac4a2010a44a20109c4a201, 0xa44c20109c4c2010944c2010bd4a201, 0x9ca22010bd4c2010b50c2010ac4c201, 0xa48830109c883010ace22010a4a2201, 0xb9ca3010b1ca301091ca3010b508301, 0xa44e30109c4e3010bd4a3010b50a301, 0xbd4e3010b50e3010a48e30109c8e301, 0x920c4010ace23010a4a230109ca2301, 0x9c904010bd4c4010ba0c4010b20c401, 0x924e5010bd504010b5104010a490401, 0xba4e5010b24e5010a24e50109a4e501, 0xac525010a45250109c525010bd4e501, 0x9ca25010bd525010b5525010b512501, 0x925060108a506010ace25010a4a2501, 0xb2506010aa506010a25060109a50601, 0xbd506010b5106010acd06010ba50601, 0xacd26010ac526010a45260109c52601, 0x9ca26010bd526010b5526010b512601, 0x9a50701092507010ace26010a4a2601, 0x9c907010ba507010b2507010a250701, 0xbd507010b5107010acd07010a490701, 0x9ca27010bd527010b5127010a492701, 0xa49280109c928010ace27010a4a2701, 0xa4a280109ca28010bd528010b512801, 0xace29010a4a290109ca29010ace2801, 0x34000000240000000c00000004, 0x6c000000640000005c00000044, 0xbc000000a40000009400000084, 0xf4000000e4000000cc000000c4, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1d4000001c4000001ac000001a4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x784000007740000067c00000674, 0x7e4000007cc000007ac00000794, 0x8340000082c0000080c000007f4, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0xbb4000009ac000009a400000994, 0xc0400000bec00000bd400000bc4, 0xcdc00000cd400000c2c00000c1c, 0xdd400000d0c00000cfc00000ce4, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xef400000e9400000e8c00000e6c, 0xefc]
private def c_9_0 : List Nat := [0x413d8fe000a865e05f0037dca160a82812eb2280190648a9a0d4ca4a875385f2f2dc7e455c8fc011a0f8c1a03000321926a640007c6143ce2a4f3073d000f37a1f9e600502843b52, 0x7f402023f2284cd0961800168b95c40a07048341e10e57212c8a008a844ce951f801f2f464191e67c8ac5a2f188c9a50f520e228603f4c04c3aa222814065f759fc34f10d000fe80, 0x2ca7c64db3f951e21a00064bebe782101232580c800c832105685b8a9f8d0b84b11194952ca7c24cf0caf80c09730fc00f97a3203441323ccf9158b45e311934be9f7520e22860fd, 0xa04ee8342194f8913d604f22d188cc6e3b1e799905889900fc0122a1c84640041a22150b1f431810d2443860007cbd22b166445cc8f33e068aa4820ad0b6301fae88c564b2e0ceca, 0x34d4838452d95924475f93a34dc6e9d8be003a1ddb856003456c1627bddec812280034f97d3edf8581f2d858000d0a65d389fbce5b40320b04031448fc1c930d00060f914ce67f3a, 0x7d8e54e7823b8cfe31a846aa2fd7f492012580c9a4f2894caa56645b106046762918d4a5610eca6a332000a8385299c005b324b0c8002da3c828732268405844190010991880c800, 0x1fd74f12a1a0002c64069f2fa7dc5a2f188c9910e4820b8c9f45a846a8f517ebfa9100a4c06950281d2d0904a6414b6626225c2a6200188b2d43100058f98b45e3119641a434fa, 0x409658aca35194002c8abe434c89bcda2d188c97cc4644390568487193e34cb7d3edfafe8040605038241a0f08349fd7e5545248506812355bc534096570c5651944800380915a24, 0x3f93d7f458d32e8efd7f522014980d2a0503a5a12094c8341e1024328b40e704aa896a6a2205450a962a8df0350d000fee456918a8b9520b45a0062b588c2352118007f641a5aade, 0xa8545f4fb47cd1680d5a9adf92d99cbe6530988b4001a18a2d5014028904800a9510281400090f22c001e0f6ec12001f2fa7d8685937641a62b169b462325f311910e5524105c6b4, 0x4ca7c02460025584071bab488005f869f2fa7dbf1fafe91cb62d2e8bc00f101602a204311ca128a8aa38729149a552e98410aa653a59208018cd72c90400f90d0b18024a25168c47, 0x450b402414486c3c3433bdc020049a1c441e0006c3ca00d800094c530d0820020afc34f9a2516a146a89e08e6b602a12439148816c6762bddb2342e2103804221182ac66d0040200, 0xa58048c511a06d6c04a69de9cb5a783402007c86858c0125128b4623aa036a003a4c40773b2d5ac1040b8036007bbd90246002fc342c6009288f9a85468b46a3d22934aa591d5039, 0xa4526954b540e48e86149186804a69069c54169696a6031c58891833465c91a03a882ad762164080028d3d6c0d3bad4a8000d3e57e2c602a04839a2516a08aa35448f4714d22934a, 0xb1456c766b205f015282504800230d288a050a11124028a196c103b3590238702bc0c1b00069f22c602a04839a25148d461a11d0c044206ca2040006858c012511f350a8d168d47, 0x984c665337d3edfafe80406391d8f8a0f81a2306d16140b0500046710d037209a18c49038241a0f0816ad8aa6761ba9ac5c37af55a370d8008c343b095aca3568e148af258b40046, 0x3ebcc480000811c41a7cd128b50a3544f8608b462331a8e4763e146034490713b375386e0da2c3c255685001520ec812a6333390360000811c544a8544c145a33e62d188cc6a5b2f, 0x370895a35003e40204710504832304562d171406916a8a90708a863b9d8d8716ca703a0a4aabccc43702146a3200069f32e9c4fe5b41a10c85a8b541b2a445190006220688b4007c, 0x38811161436009f8fd7f37539528b3fcdc1c8c0a10d195393a381b8ec7c08009abb2a4050a000027f123446a20020000204710504832188b46a0100069812396cb8f8d13b094e2dd, 0x4e0160b0001034013fb01f2fa7dbf247520286da20e05259385c4a84410e409800580a09b9c1400919fcee765ab4d384e09875aca20c849e41b00068027f600b1f2fa7d891a276, 0x68a4c523f9c04c001a009fd8013021c4d8140200026040d004fec0163e5a20b055480a1c0737c10a20ab6d8e112f2783ea72b9752a0400259303d2ba48220005d481c0508821c808, 0x161b94c5963a5c087a5709d3819753599c4e07a199a17020005923568ed5e734e06412ce07849cc0400068027f60011161391cb65c29689d8e2256e9b844ad00800340445804fe20, 0x970a408d15b0c5aa461b94c685151810012396cb852016f371f2fa7dbf03422020c5aa4640b59865e4bb102aa142144a0bb09384e6726081000016e08a469b6f3e5f4fb7e0e434c0, 0x2026880b1682c001a458101338a20a45a090006916041024c12d11f824001a458e5f2041024caa86009fc634523518685142025f0cd0aa8820d0711ac12001b94d460900006472d, 0x702810e26f84544903f8558e0b2f36db074292d416000086808a80482120f9a9070480a088b13c910f9094e864a8f416000d01150099a808040004be4082005d488a29073cc0800, 0x8480800f90080400fa0080400fb0d00412045400aa40b02bf1b8de4d874109c4b114bc735509842ae00800340454025f3520282c8a6c763b4f40b0006808a804d480a1c16005f224, 0x50211a9c4626c460b000040404048b2a41c05875189b389dd243d5fa9c363617380160001004080946a70ecdc6f1d44c92598f57ea7270d9aa0b000080283048000401440100001, 0x2511ea4165c3bc9818772880614000240202a902c1e4559ac518210eb7938760980002221e2c424002b1d4220001012a424073ccc2c03f859a0e26fb30da0f000240202a902c8a24, 0x202405520e02c1e4508a487a8a719fda016092a0b6131700d780300010120101548380b0791422921ea29c67f6805056b201a891c9d0e89938030000c18e8018000809011fc7abf, 0x8920063e45ac5562238b702400020247cc05413c8c0c08800023458ac8760c0000406934382d62226eb70ec0b0000406874989476dc59078160001026a40b0791406dd6e1d80600, 0x4584822d1278308c03000100209058449013559e9582c018f9162417b9c220002024020b08920063e45954763c562949a130002408010182c7c8b0909476dc59088240002024020b, 0x1d8e1181449ad81014000201e080000ce8276c850000927918260001845c4d035848000305c38220005824090d05800160902430160000808170b0580002028502c00040480c163e, 0x113300ebf578f4c08606a802006703d46e2a5981800030484404010605164133f84848b611330d8741d11d0c0d5023c0e10700dd02b36c8a8ecbb74348e4497481c000101030267f, 0x5c3c160003004040318034000712030000601845c6d13601c000302024fe1212018b03e5b01800030880812063f84848a8459b2a44503000120401004fe121203026145923474b6, 0x80002030216004000083526010001c180500808100f46028768d00800080d030080e0905841e887605481c1c02bcdbf11274490d1319c500a000604820000580c2310058002203, 0x40103300020000844066c]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 666115 1547936 autsM_0 autsA_1 autsB_9 specs_9 [] 9 9 511 63 151 62 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1547936 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_1 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,4,1,2,6,5]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 783520) = true := by decide
private def ptags_10 : List Nat := [0x5e471000564710005e27100c01d28b, 0x5aa710005a8710005e671000526710, 0x5e481000564810005e2810005ea710, 0x5a8810005e6810005a681000526810, 0x564910005e2910005ea810005aa810, 0x5aa910005a8910005e691000526910, 0x5e2618005a2618005a9310005eb210, 0x5e6618005a661800526618005e4618, 0x5a2818005ea618005aa618005a8618, 0x5a681800526818005e4818005e2818, 0x5ea818005aa818005a8818005e6818, 0x5a6918005e4918005e2918005a2918, 0x5ea918005aa918005a8918005e6918, 0x5e2520005a2520005a9318005eb218, 0x5e6520005a652000526520005e4520, 0x5a2720005ea520005aa520005a8520, 0x5a8720005e6720005e4720005e2720, 0x5e4920005e2920005a2920005ea720, 0x5aa920005a8920005e6920005a6920, 0x5e2628005a2628005a9320005eb220, 0x5a662800526628005e462800564628, 0x5ea628005aa628005a8628005e6628, 0x5e482800564828005e2828005a2828, 0x5aa828005a8828005e6828005a6828, 0x5a2730005a9328005eb228005ea828, 0x5e6730005a6730005e4730005e2730, 0x5eb230005ea730005aa730005a8730, 0x5eb240005a9338005eb238005a9330, 0x910620108906201005a9348005eb248, 0xb9062010b1062010a90620109906201, 0xb9462010b1462010a94620108946201, 0xac462010a44620109c4620109446201, 0xb1882010a988201099882010bd86201, 0xac4a2010944a2010bd882010b988201, 0x944c2010bd8a2010bd0a2010b48a201, 0xbd8c2010bd0c2010b48c2010ac4c201, 0xad222010ace22010a4a220109ca2201, 0xbd883010bd083010acc830109c88301, 0xb9ca3010b1ca3010a9ca301099ca301, 0xac4e3010a44e30109c4e3010944e301, 0xbd0e3010acce3010b48e30109c8e301, 0xace23010a4a230109ca23010bd8e301, 0xb20c4010aa0c40109a0c4010ad22301, 0xbd8c4010bd0c4010ad0c4010ba0c401, 0xbd104010ad104010acd040109c90401, 0xaa4e50109a4e50108a4e5010bd90401, 0xacce5010b48e5010ba4e5010b24e501, 0xbd125010ac525010a4525010bd8e501, 0xace25010a4a250109ca25010bd92501, 0xaa5060109a5060108a506010ad22501, 0xbd106010b4906010ba506010b250601, 0x9c926010ac526010a4526010bd90601, 0xbd126010ad126010acd26010b492601, 0xad226010ace26010a4a260109ca2601, 0xb2507010aa5070109a5070108a50701, 0xb49070109c90701094507010ba50701, 0xbd907010bd107010ad107010acd0701, 0x9ca27010bd927010bd127010acd2701, 0xb49280109c528010ace27010a4a2701, 0xace280109ca28010bd928010bd12801, 0xace29010a4a290109ca29010ad22801, 0x240000000c000000040ad22901, 0x54000000440000003c00000034, 0x94000000840000006c0000005c, 0x114000000c4000000b40000009c, 0x1640000014c0000013c00000124, 0x1a40000019c0000018400000174, 0x334000001d4000001c4000001ac, 0x5740000056c0000056400000554, 0x5bc000005ac0000059c00000594, 0x67c00000674000005e4000005dc, 0x8a40000089c0000089400000774, 0x90c000008ec000008dc000008c4, 0xabc00000ab40000099400000914, 0xcd400000bcc00000bc400000bb4, 0xdd400000d0c00000cfc00000ce4, 0xe2400000e0c00000df400000de4, 0xef400000e6400000e5c00000e3c, 0xefc]
private def c_10_0 : List Nat := [0x1b6c200088c6cf31c7b02080075638820100007d4a0833b854a0088c6cf31c7b3ddf0814806c3efb7ea55fd007fcec007388c4a27148ac5a2f198c4e800c46118a20007b440e673, 0x58a3da84d0ba05201f4b06c44d8080002217762e428085c05c007c78168205c310e562c41e04001113cbda371c20bc0f8c261a1cc63c592a89a3f29955108f9d868eaa5082e57618, 0x8944e291520c4078797bbe020390bb748f1698afd8cfb993f666fe9a3fe6a71804d8e93708000bc5c5885c00733e1e071106298e22888944c823c3ca1e353a23b74bc10551c0a655, 0x3cb090f1a9d11dbaba2f095def0380fc00733e1e071118944c8210310fd0e618d376744708000e63888c4a27148ac40783f312ad64872c17a34ca23c5a2f198c0fc00733c1f07111, 0x3e2452481240bce83f003c9e61540800e7113cc4a27148ac598d1e904864523924c665339a4d66d37929c57ecf289f000731fc462513209e5baba2e09620ef2f1e0007388c4a2641, 0x67a34289000444f2101fa14388846a4d285811868ec86458f91600804043b02819f00023361adaa681028cf000889e4382e9d1d2347c3a001229246204d871679d00073888fcf047, 0x3c35cd0208944deef87dbf5fcff6c264a6c33e284ccc52ab00da8b4800ce414688608c860a001900b72b2ce460609c80073889e63d1f9044a273190cca453391cd2493592cd8d937, 0x5020f96a88030a6540d47e0039bddf018001cc2111891e626f77c0fd0a1c7dc79fb1f7f095fe746e9e1b0d7340813253619f142660a230280039c44f2101fa14391e8f894e8dd, 0x80400e44d964c0f117800e614080fca01c824160d0784424caba3408062d0639c45e297a348faa72388c6c274038c069a72b6cdee44d98010003980d4408202180600532a06a68, 0x54a9c6a0300050200836005f2d70c080d001001cc20080e9b028500e4120b06341f54f07100da110932ae862c7690a44e3438b8d00f223ad0069a17900deb5432dc220e03aad048a, 0x6609c1600743a4dede701641c00398050a101891de8f23882000730a475f21882c1a0f08081a002851c0d4fb0f03ae99441160a6150b784321b0e03800e6014284062471a3d00e00, 0x23895940b004160c0b001cc2801428e020f90c1a00607042e99441058a5401e551b886e803800e60147851f2188e81d00103400c6c8520a80dc4574275d2433781536910702c4cb2, 0x244dd029200800e61400a14700b20ae81c4a08020d047984e272070c3e9f8fe7fc012a07001cc02850a0e016415d11de8f2388380073038050a14084264d2797c225d0705ca25b2c, 0xc985100e001cc02470b121e40e001cc02470b3d1e471058000293488641000398062326980e082135d01c00730805002851c02c82ba2382261319c1a2653999cd26b3607128ea07, 0x5d104200b001cc0e08070e2203c07000e60e208401c0000819d0ea3704000730082c1cba6e8e2200f8885d6287060380001398388206213a01c00398041c4d5d374703907c450eb2, 0x1206908b507895b4156033874214b85c00631db1508572a35c2800089dd082d0db04c65461b15aed52884400731d91982110000528920c8380001930081600038201607001cc160e, 0xb800e7128a454f20e0d04588b74c85580140b9dd081b0f95dae11001cc7a40248f9b8602facc2e00609ec6014000040e790706823388b4e428c13d85c9c496d03c1ab4088000207, 0x38400479070680cc4612dd32150a3002e3d200f83a1228a380819061d9942332a5dacd50f048000107831be0c0000556832d98024cb70334cc1200158aeae0e800ee840d87caed7, 0xdac1a84929aa82400009cc2002070680d123cc522a110905d827b16c598c240eaa9b41560338a611000040e0f06ad5dab42587400010398d80156d03c1a5d5a2d5dc4b0b800e601, 0x609ec24da078343aca76ad0506525be50818540cc5622640480001080081c1a3db0422060a85180990903c1aed09000e607091a150337a91908226994c42aa4b8e8240003861f265, 0x58201c1a030dd084f7c86024995415044d70a0006c1f54b5c441200440c6c3629882200009cc0c10010383411090dc2e77422649e360fbe5ae18112a404000081c2210010383406, 0x29355ac6d0b800025a07971de1d00004160807068f6104481032bb3d190448d0b800020b04008280e0d0400c6244810320c5db28c858468300073058201c1a088dc28770a0000273, 0x361ae6d0c800e60b04008280e0d0402e8420010c4190b800021705820040e0d0400c1d65194a48e6a864aa8d5e1ac32000082c100e0d225760402000160801050200c0b8759465, 0x5182400730202c1010201197209000041608010581c817a1c408003982c100e0d0400414049881804421000400009cc16173c8201c1a01050f61044025709a19ae480840d8883209, 0x1bc46247908c4e28ba4e454e82e56c598c25020001608010080073038040c1001059b4b707810125d5a9008cdc01000020705820200601059b40f569941c1a3d82508b50c8a0446b, 0x3802c00023981812ba202d9b25a048000404980201c1a3daf572090a8c092f5199312c09000040406980201e0e6d3ac0a5a731e46425520240001980201c810b1c5e8060001c0473, 0xd1ec5c68018d83c0039c4c3a00008582c00399002e000084c260039918280003ab4200001374180039804040404919724089c9a24080703c347b05969749c171a0063604801def0, 0x705c2c1a0e9ee241e10141f218130d93c05138a81ac96399c08000138c4e00048300c130205172170ec48201e10141f2184f88c88260001d2e2300009382000010120c0304c100e, 0x33b0d543a078005a326704c00075783c0055363541a0002061f2500d830180003ac0180002410f27e342a01c200d2104419280400c5a0582400010781800040483020060a04d7208, 0x1178040002024400c888201c1a4206c32228803c262302b6946160a9a804d4169b57caa1d00800027380800025204c000404832220807069081b0c88a20111083c26b9352694662, 0x363682c1518351726902800020a008000929950201d2b0d06d080900010120294ca8100e958683684010000802048904a0c010000eb50600008091003223100403834840d8641a10, 0x2804020001ca40a00018201c1a0180004043b80c00020180800041b0160879019fc10200d2102450081680c0b0180008021b0601224062b04a010d87c401304039f2196a8440a06, 0x101040020002808061c0100007040180004040300800074c01800038e8140003]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 746529 783520 autsM_0 autsA_0 autsB_10 specs_10 [] 9 9 511 63 152 48 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 783520 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_0 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 1415088) = true := by decide
private def ptags_11 : List Nat := [0x6604b0007104b0005504b0004704b, 0x5e2b50005a2b500007c0630003b34b, 0x566b50005e4b5000564b5000524b50, 0x5ed150005ecb50005e8b50005a6b50, 0x5ed15800569350005e925000569250, 0x5a2d6000569358005e925800569258, 0x526d60005e4d6000564d6000524d60, 0x5ecd60005e8d60005a6d6000566d60, 0x564e6000524e60005e2e60005a2e60, 0x5a6e6000566e6000526e60005e4e60, 0x5e926000569260005ece60005e8e60, 0x524f68005e2f68005a2f6800569360, 0x566f6800526f68005e4f6800564f68, 0x569268005ed168005e8f6800568f68, 0x5e3070005a307000569368005e9268, 0x569070005e50700056507000525070, 0x569370005e927000569270005ed170, 0x56507800525078005e3078005a3078, 0x569278005ed1780056907800527078, 0x5e928000569280005ed180005e9278, 0x52902000429020003a90200569380, 0x431020003b1020006a90200062902, 0x439020006b1020006310200053102, 0x641020005b902000539020004b902, 0x52182000421820003a18200065102, 0x431820006a182000621820005a182, 0x6b182000631820005b18200053182, 0x641820005b9820005398200043982, 0x42a020006d982000651820006c982, 0x6aa0200062a020005aa0200052a02, 0x642820006da020006520200064202, 0x4290a0004c3820006db020006da82, 0x3b10a0006a90a0006290a0005290a, 0x6b10a0006310a0005310a0004310a, 0x5b90a0005390a0004b90a0004390a, 0x4218a0003a18a0006510a0006410a, 0x6218a0005a18a0005218a0004a18a, 0x5b18a0005318a0004318a0006a18a, 0x6418a0004c18a0006b18a0006318a, 0x42a0a0006d98a0006598a0006518a, 0x4c20a0006aa0a00062a0a0005aa0a, 0x6428a0006da0a0006520a0006420a, 0x6db0a0006530a0006cb0a0006528a, 0x642920005ba9200053a9200043a92, 0x5bb1200053b1200043b120006da92, 0x43a1a0004c3920006db1200064312, 0x6ca1a0006421a0005ba1a00053a1a, 0x4bb1a00043b1a0006da1a0006521a, 0x4c39a0006db1a0005bb1a00053b1a, 0x5baa200053aa20004baa200043aa2, 0x4c3b20004c3a20006daa20004c2a2, 0x10140000100400000ffc00000ff4, 0x10440000102c000010240000101c, 0x1084000010740000105c00001054, 0x11340000112c0000111400001104, 0x115c00001154000011440000113c, 0x1184000011740000116c00001164, 0x11b40000119c000011940000118c, 0x1324000011f4000011e4000011cc, 0x17640000155c0000155400001544, 0x198c000019840000188c00001884, 0x19d4000019bc000019b4000019a4, 0x19e4]
private def c_11_0 : List Nat := [0xc06000fb110bc966c4d06042fa1d86000fc20888ac830c085f44511000f0a30c3e88a3b10bf000775103c42000c084cc9407860004e1e118f0a37d06042664a03df6002d21c1efa, 0x19da526db71dcef29001e60877800ce6c1e3b8009a4a8f1b800033b4a4dc763686edb00369b6da003cc44d903bb000944c8edb200359987622003c1e2ee793bc0c0600365d8ed, 0x68b14005257abc00ed66abdb4ad62b1dcccb57801c4e465801bce063801dacd6dbc58eae5b8ac46af658c488ba578019adb63ab85a2657b2c62425d3c400cd260c190b92210996db, 0x7dbf000f2113641efb00334c48f043c800f32312dc4e4103c400554101dc8002da2010e20019d2aef4a800f0a30438000d16dbbdbc0041a208cdb00158b646688019a62678019acf, 0x550b4be11371905e293c3f800182f044120245a5c1a1425118fcaa28aa800fd0c1e0943c25000940925001fc860397824113e9f8944a003cd162d2fa3014fe0015102097e801a2db, 0x22a69c87c1c8a8c47c00335724247989e8f57b1c820073da7414165398800cd5c9c88412089ece4007e0619efe7db70721b29848bc6e320bc52a37f001f81811365dc390d94d00b7, 0x7f0019ac55cb4c86d46abc800cd47b3d5ee04abc464623e001f8fe76315a6d46a9f0d64e360e436622998800cd5c9888662003ccd699039ac00fe76315a6d46abcdf8f208198d64e, 0x7fb60b0252c001bc185ba14b0b07b8a83cf8801cce211053e4f49f068594c5800040247a8000160b522ac0003f1f30dfe0066abcf8f21c2e872c569b51aad66bb3cc46b6c1387cc3, 0x6b800bcd66a865a86e69b39a0d60017832233235800dc771e8f80029a00167a003b8207100041de226db7040552d114200057b358acf47b4de8de6a3d5aad66b9f1e4431c0e574fe, 0x583bd0009790012497201f8a0ef0014ce8cb7337c003737191e6de78881c0e414914c28703b7400dd6fb60005857860e2ee3e35802122f9d03424329f000d70884c020100048267f, 0x238f4a82d131f148290bb28963254b7028260013ca0b63e000ca76189ec005857860c47c1c8ddb4d86eb7c241179344f61b100f100b03f0249e97310015e623e0e5ba1208b443620, 0x6989800262a0615e58311ec22f649b591239183717c750a10486a521801e6f47aa4c006549828a800311ec225857860703134991420a7b099acf37a3d44c0050988b0af0c2dd0a89, 0x311615e7b1310c260179b79d8103888008e4039150e04001615e4338a147243001615eec38b750a002c2bc305c6b10c00623d9615e1808898a8f649b590a4334990dc3d67355a0d4, 0x1884c00391b9b8245c3f84c26003704cbe6f0d04c00262c2bc30d609345dc1b2180008585786086262e004be1a121bdaace6a341a626001615ef36f3b0e2200d981c80722a1c4c00, 0x60065e311615e391904cc8fc11364520f09800f0a30783c001821adc4c04311615e1208bb806022f8e464131689cf0d92083554bd5210806001c8c83037099b9a21b2e044de7d, 0x7b04d0a0908bbc060079b916a45098004c04311615e1821adc06136e3b816277da25f4140f0c4dc303a90888a55e104060066b39a0d21b8b9b8ee1089c82fa5e0a062001d9144227, 0x180006e2f7e089b20f1289800042900c303762368dad870adc20dd0897cde1d09801881c1d178de0108000a4f36f3b0e220721150e5a0381000af2c0104c036f3b0207149880721b, 0x17aecf041068000801099480618090096ee16c3684c2f5d9e0820200089b20401034305f2900c5aaa4825936430e9f8ca3e010007846281e14659430388600021480618319b4b826, 0x7801b8ee0683400634802c1a000214830137e089b2022f07cdc64178a41e02000c026d911149f8040186002120107c1ab7080bcf07d250f100963f120040009948061870b61b426, 0x2f0d5ae760580132a817078004e228ecb6881084c001870b3db0da13371dc13160ac465f009d4984d58804005e09848d01300040bc470720426002ca181c10000781ec4078003c31, 0x6b8385c633417d5250278f448c3491d86a0b00009b8ee7d80c1a04290616e5d16004560b2fa31140c0600030d16d84cf41470b61b437170781616319a156a93e1409e3d158918692, 0x67b7806cd5c23c082578a54080070094ac8304010000166a3d9ee422a1cb4070100006182901004dc770344efb7d03d6e0c00978160e45804000b0c371dc7a0a38458d82f041b412, 0x601d380d5ca7484160aa9c04004e0341a001d0d93ca90a834000167b7804cd47810d645058a92ae04980d7070393d8180c000d83efd06000eea20382c000201860080f5b8100001, 0x180002f001000300300b3570c46d0098ee1022dd5ae7743a5d40c06ae484ba640d002007687066ae06800a4c67583000e171b940800018059ac45c23d9ede01010d645058a9c095, 0x5b8409eb360870200006808180170add88b4610742000068380cd8068001cc507000020669038000c013681a0002018180c003359cd0693b0e23706000020603000020302001e057, 0x3868000d0103002c45fb856e050e0e966c227814000d0600802e15bafd88c10293c3ab40280002024206400020083020cc5904ca2b36086430005a3083413000340401063117ee1, 0xb2053a3608800387450150126932100d49805024005408824d4924b90012007332ca6802a10924640487000f04215caa820386c00f00980d08390db05c45028b30060002064cc94, 0x7083d6e030003004011c80d82b22800c000e0303404190203002050d105c095258c872030db7d000960add64282794168e21687422fd48b01581724a49923d028002808412a0ce20, 0xa00c820b258240eb36083c52380427c7e797b400147307801e0842ba68d808040000401062cd821f07800089306801e0842b9590608048003204008340c05013812a4b0d8811003, 0x303020020085006410592c1207662c858135994406000701032060600420050103428032082c96090383ca04f042d026ac102dcc02d7b028c27e0901c000e0c818040c080041a04, 0x28018000a010b404000380404b40100012025b828000708004040c0982400060c13c0e000103020180706408060080d66c11c0e410951f9054a0b2582452a60b0553e06000383204, 0x18040e06560040002008580200010042a03000040609468040002018051c02000040a0410004000602065c404000180208008000c18]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 1581345 1415088 autsM_0 autsA_2 autsB_11 specs_11 [] 8 9 511 63 189 41 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1415088 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_2 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,3,4,5,6]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 1040096) = true := by decide
private def ptags_12 : List Nat := [0x564810005e471000564710005e2710, 0x564910005aa81000568810005e4810, 0x56891000526910005e4910005a4910, 0x562618005e9310005eb210005ab210, 0x5e4618005a461800564618005e2618, 0x5e4818005e2818005a281800568618, 0x5a291800562918005aa81800568818, 0x568918005e491800564918005e2918, 0x5eb218005ab218005eb118005ab118, 0x5e2520005a252000562520005e9318, 0x562720005e4520005a452000564520, 0x5a292000562920005e2720005a2720, 0x5e4920005a492000564920005e2920, 0x5e262800562628005eb120005ab120, 0x562828005aa628005e4628005a4628, 0x5e4828005a4828005e2828005a2828, 0x5eb228005ab228005eb128005ab128, 0x5e2730005a273000562730005eb428, 0x5ab130005e4730005a473000564730, 0x5e9330005eb230005ab230005eb130, 0x5ab238005eb138005ab138005eb430, 0x5eb140005ab140005e9338005eb238, 0x5ab148005e9340005eb240005ab240, 0x5eb448005eb248005ab248005eb148, 0xb9062010a9062010910620108906201, 0x94462010b9462010a94620108946201, 0xb1882010a988201091882010a446201, 0xbd8a2010944a2010bd882010b988201, 0xa4a220109ca22010bd8c2010944c201, 0xb1ca3010a9ca301091ca3010bd88301, 0xbd8e3010944e3010bd8a3010b9ca301, 0xaa0c4010920c4010a4a230109ca2301, 0xbd904010bd8c4010ba0c4010b20c401, 0xba4e5010b24e5010aa4e5010924e501, 0x8a506010a4a25010bd925010bd8e501, 0xba506010b2506010aa5060109250601, 0xa4a260109ca26010bd9260109452601, 0xb2507010aa507010925070108a50701, 0x9ca27010bd927010bd907010ba50701, 0xa4a280109ca28010bd928010a4a2701, 0xc000000040a4a290109ca2901, 0x5c000000440000003400000024, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x334000001d4000001cc000001b4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x7ac000007940000078400000774, 0x8a40000089c00000894000007bc, 0x8dc000008c4000008bc000008ac, 0x90c00000904000008f4000008ec, 0xabc00000ab40000099400000914, 0xaec00000adc00000acc00000ac4, 0xb2c00000b1400000b0400000af4, 0xbd400000bc400000bb400000b34, 0xc2c00000c1c00000c0400000bec, 0xd1400000cfc00000cec00000cd4, 0xd7c00000d6400000d4400000d2c, 0xdb400000da400000d9400000d84, 0xdf400000de400000ddc00000dd4, 0xe2400000e1c00000e0c00000e04, 0xe6c00000e6400000e5c00000e3c, 0xeec00000e9400000e8c00000e7c, 0xf0c00000f0400000efc00000ef4, 0xf4c00000f3c00000f3400000f1c, 0xf7400000f6400000f5c00000f54, 0xf9c00000f8c00000f8400000f7c, 0xfbc00000fac00000fa4]
private def c_12_0 : List Nat := [0x5dae9aedc6db655aae57ac162562aa74ce25121dc4c41319c01a71259f462902d8613e004fa80b65b00190da143e800fa7e12894009c01a7400733a03d38004e274ac5600354e318, 0xc8001c66178d50c7524a383419422800a190009046123a9ac6a120010888454590800d65dae9aedc6db655aae57ac162ca66b39a0d269c613e883c8c44a143ea09385b0285000d6, 0xc801acbb5d35db8db6cab55caf582c594cd67341a4d38c0505019321f44a140035976ba0a0a084d76e36db2ad572bd60b1653359cd06934e309c07198247b3f094326b27a08b605, 0x51acbb5d0643464369f48ab108ac15aae5786400934a1408a006b2ed74140c8a0626744090ac553b904788a4b970340064b2032281899c4ac70bb1920110c800c86d128458ec6, 0x1420848000c8691079248c44a1011801ac194e03828bb5d140c66b0909046750809c8a7a410f820006b2ed74b1582bc20ad5704000261a99848233a94000883c87492006b1593a1a, 0x8906800f57b06400a33085000d60828cc21000359aebb5d0412ad86d385b6dd6f37dc0100035976ba6485190190d08c843e14091328208318ba4563a189e7b47150ae9a08000703e, 0x65b29cee372395ccba5e2f57ec16108c9a2e18a64b6402000196ca7439dc6e472b9974bc5eafd82c22a13422644e3101c44331ac362c4313400823696c80053795000c43788c0110, 0x1719d101f2b0022aa2509cce80b05801f1067d100001a7c445f21a00065ef130d44596ca20135385424920aa822d864004817208da052a8005c314415000670e845106d1713400e8, 0x57a31d2b0752c9d6b3762d5dab6773bde00b07adde2550f8e05061410141e00329a0e6742b03cd4f479bc8c21f339205c184103c00883c87c3e001c0a0da6100194d0733a03cfa28, 0x2f0891466218d400580ba5cea5e0b2291e393400104584b97914921c984002e29920aa6d4145c060a2c408ec9781978fe8a490e4300007ab1c4f87d03c001a89c520a4032ab55d10, 0x2790cc4294015d082d19a1c30001714c16a452c5a00185332974cc5e33d7ad06034582d461b5446353385c4477219c0128a4397c5a974215c300007028c24f358d4d0842b8592e75, 0x38008ae044d1fca42d431b0864a3b0100062070352e8e2900934761f9fc9e4e3900800174104452574713ca29408801089a168a4000b52294a62e0c270ce6d0b8889077531c4de7d, 0x5488da0aa220ada2ab6a189aa3a011602e80270350c523e0584298318241c7201000bc5f4903400902fa18a49a2b858f87811008c6020002c30883c87cbe17110446c34319881a0e, 0x1c834060001024bc5f4da645a173a9902c214e0390263330146444089fc04002504cec1100044c89c0702932584b948587c3188412005229450365d2f17abe603294ec1662a186cf, 0x43c0201000640201000681efb7e3e1f2fd0080400025cb15ea242493402010044e28fe05810045301888ee42010005c5332270060e80404ec4443198bc213a8b50e98150fcfe3a, 0x101a4fc0c0903000261e200160008230843e142088a3a2781012992992cee853b07808002f9814409000410c8e2914cae9a020000210862ca14b384ad21002000400201004380201, 0x40286556ab95eb082808088829a3016771703cda824e0393a0535a58645006978fe761ca28220008050caad572bd610501011102e46114960c51078bc764509c7a394083c0014, 0x4e2740a96068789c7e4a05416000819428ad572bd610501230088829844162e13105145e48a889e0c3698d380e060010c971e04400100a1955aae57ac20a0202220a68c058450c0b, 0x130b10c0b000405a3013a1c080008050caad572bd610501230080b04844a45316224f2271e89534810f96122802700800100a1955aae57ac20a020223110531702c220c3b83cda82, 0xa194160202238d60d482648a2e25a10b2074b1b8ac0e050002865058080831052381a842b965406b03818dc7407018005a2c16c1a00061b504834e0149c8d050280045278300010, 0x189b9380e030002065030291c0d0a02cd60202108825407a109007449b08e11001b5049c02960b60f000408c37430280010328500c0a062401a9729a207c282d9b53805030002006, 0x2e2401e9236a009c9c4ea501c054b18c3c153f01c00100a0080c2f2e970ca04038b8908307931000400041109b140e08e8303800201432808080b030291c6b068450c5229a693207, 0x17036043b81400102914d360400050ca02031745e0403a65100d1f0a1005b061b538050100020040a0080c2f2e9700e450612d006b06a78b2962b0200e00080505c04010185e5d, 0x3034ae9a1691d02060017412070004004144ca201a42020180b055f41848ba5eaf00800082392e4603000021044109320d0a00948a55332a1acb8585e1307828152e52021f03804, 0x1700948a50683c90a66502197092bc1d0905168c130060004004140201c0d05248c43a4232219385216038f8631081000100201c2802522960d07848194c0803000030b868200010, 0x2bde0a40833f1fafe04121206d0ba713a557fc000701811da06353f80800100a0080b058341e12a452a9810080004008530325c0e020a014b82f21201143b491201805000402804, 0x40610014240200012e00400018100b070180004e20280004ac0200006028200c00027a80c00010181214010000c02048600400026281000025c80c00100a0080853170192e07]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 746529 1040096 autsM_0 autsA_0 autsB_12 specs_12 [] 9 9 511 63 128 44 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1040096 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_0 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 507808) = true := by decide
private def ptags_13 : List Nat := [0x5e4710005a471000564710005e2710, 0x5e2810005e871000568710005e6710, 0x566810005e4810005a481000564810, 0x564910005e881000568810005e6810, 0x5e691000566910005e4910005a4910, 0x5a931000569310005e891000568910, 0x564618005e2618005a2618005e9310, 0x5e6618005a6618005e4618005a4618, 0x564818005e2818005a2818005e8618, 0x5e8818005e6818005e4818005a4818, 0x5a491800564918005e2918005a2918, 0x5e89180056891800566918005e4918, 0x5a2520005e9318005a931800569318, 0x5e4520005a452000564520005e2520, 0x5e2720005a2720005e8520005e6520, 0x5a4920005e2920005a2920005e4720, 0x569320005e8920005e6920005e4920, 0x5e2628005a2628005e9320005a9320, 0x5e6628005e4628005a462800564628, 0x5a482800564828005e2828005a2828, 0x5e882800568828005e6828005e4828, 0x5a2730005e9328005a932800569328, 0x5e4730005a473000564730005e2730, 0x569330005e8730005e673000566730, 0x569340005e9338005e9330005a9330, 0x8906201005e9348005e9340005a9340, 0x9946201089462010b90620109906201, 0x9c462010b9462010b1462010a946201, 0xa188201099882010ac462010a446201, 0xa44a20109c4a2010b9882010b188201, 0xa44c20109c4c2010bd4a2010ac4a201, 0x9ca22010bd8c2010bd4c2010ac4c201, 0xbd883010a4883010bdaa2010a4a2201, 0xb9ca3010b1ca301099ca301091ca301, 0xa48e30109c8e3010ac4e3010bd8a301, 0xa4a230109ca23010bd8e3010bd4e301, 0xb20c4010a20c4010920c4010bdaa301, 0xa49040109c904010bd8c4010ba0c401, 0xa24e50109a4e5010924e5010bdaa401, 0xac525010bd8e5010ba4e5010b24e501, 0xbd525010b5525010a49250109c92501, 0x92506010bdaa5010a4a250109ca2501, 0xba506010b2506010a25060109a50601, 0xb5526010ac526010bd5060109c90601, 0xa4a260109ca26010bd926010bd52601, 0x9c907010ba50701092507010bdaa601, 0x9ca27010bd907010bd507010a490701, 0xa49280109c928010bdaa7010a4a2701, 0xbdaa8010a4a280109ca28010bd52801, 0x40bdaa9010a4a290109ca2901, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x1a40000019c0000018400000174, 0x5640000055c0000055400000334, 0x5940000058c000005740000056c, 0x5bc000005ac000005a40000059c, 0x774000005e4000005dc000005d4, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0xadc00000ac400000ab400000994, 0xcdc00000cd400000bb400000aec, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef4]
private def c_13_0 : List Nat := [0x72205daee77a01582a7ebc1ceff78ba200f275405e6eb813d141038204024793f1255e0057a8092a00006dcaac1520400c8402060e19412000080408620e00402042ec800320d068, 0xb88000793e92566b430178005f10a3042002f0811620002cd686231000d6ed773bcd0e070b89c8807ebc1ceff78ba200f275405e6eb813d1410382040f27d24a80006b34381c2e2, 0x72e80c00329ccca004aab0844654a4cc8656219400170c2083000622b89a4953970007e3d12454000f085921b6532c3c0047a406621001ad5e1b500a96e620f170407b10a14f85e, 0x16c067f150012aac428a8b8090310c840c321cd3046030012ea921108006030ad486004aab00c742191954644b81800ac0c1940c3019aa9160e572e8ba060025558834610d5406, 0x6934d0a4301960767520801769f2690c00c56319c8400101a03cac4a8fc0c2d62b18ce06001a0401e4aab07f057e8d500217f41878ff804060503820488206030000c2a5da7c9a06, 0x3e8080080340800c413106c90d56b085aed86c9653c2d5410d769f050d08e750300100682c0ecea940510c000610200d0ac4a8fc6afd829085a4110b25fd06650f196cc66b3da0d1, 0x80ace40c0001900685ba206a953512024cb31108969a012f91aba2d80cea3e1a2acdc0a10094387d58030282e3800c006225a857e4c061ec180047a40642000325940a00200045a, 0x37268242b08b1c1800449bc6804420f178bd31890006865828060640030de04192696c2562090124f368300080090b18e10159c864003432c1403032006a9535188084b4d04858c7, 0x289bc56003400dc0e11e1652a0c00019006801830226f02094b23c4a80c00bc5e98c4a001a9212a1100018d0cb05030408f48244620c0000c0c803403122241aa54d48431010684b, 0x5390c004b52a98ae410000c18a0031a16e881fa54c44b52a98ae310000cd0e070b89c86b03201cae6743a5d60c5ba207e953512c24a8218c51c5014a74180015b10124f3c8c4000b, 0x70830623c4a9a8c4042090cbc0e231dc2e053e26cbe1409b05480929ae406002b1554e460000c186870384623c4a98882432f2000c6a021e00e9c0a8598209072e41c0052a98ac55, 0xf164c408000044c2d210fd50760f01800686488d94fb7cb2d98fc7c335eece7b01400016a3e806233780c00fa0400c00036a375bcec7ab7c22e271a05106f0080400684001806e0, 0x32781c110700002c2619982200009a00ad56b35db0211320010d96d095b6dc049d81892010a9141c3ead43a87250387eb10700020a1098b8d80e000f40876060003c62048007876, 0x5aa154e922481c000101a001c0b03a213c210a0b580300b1c40e000080d000e059a008b60389040320380002800202c28b93181d0c711981c00011403ce214000040668378144226, 0x29a11024020816c32050000203401a00a0a441bc48cb0202c34255b0f0b2124b2d56434200b14e92429240a000080d00680702c220702829102465810342212ad956942c8b06840, 0x378844c064f021b22504831242a01228387d5aac43a1043929442f0a9c4040000814068005828421407058089e16b017e67050016cb95c0b4c69e0b0000227069c01c000080d000b, 0x4c0240001030e0a2521ca5c100011b0986660380004a55315c0c000100cd60500009bc03000080602000049cfa089a1000b1a9d8d41e2418806000080cd080039180ad56b35db00a, 0x7028183b1b8f93a150025d304422a6428000180814a072828000a01809c80a00038140c71028000a063841c00019a018000100dc00a00014040300818a207350e010770c1e0a83a, 0xc83cee520a055089911250347b0f984d29322034000105014060204818a2070895ca8770c8342815422642c22148d95aa94a1e494135183400010280c0e1142089281a309f02c00, 0x40241a010280c162b3b08c36ee7682c000e050300c3c1fa781a0001a001200030088608000080609068200c773c0640c00009500c511c0e93006000080205018240c51038441a78, 0x2c0201000040c0d050140602040242207441bd0804110a56c94090698e5e08004001407824240f0005016b60a000260f04810280007818de0f0003c0c880980016010281c1e00, 0x1402080100cbc01000041c132c80400010203d640100018020825004000400a740200008301c3b008000c0b490180001040540c00028501210028001e04638140001060287c04]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 746529 507808 autsM_0 autsA_0 autsB_13 specs_13 [] 9 9 511 63 126 38 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 507808 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_0 hmB_13 chk_13
private def autsB_14 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5]]
private def specs_14 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_14 : autsB_14.all (isAutWord 7 913312) = true := by decide
private def ptags_14 : List Nat := [0x7204b0006a04b0007104b0006904b, 0x564b50005e2b50005a2b500007c063, 0x5a8b5000568b5000526b50005e4b50, 0x5eb250005eab50005aab50005e8b50, 0x5ab458005ab258005eb45000569350, 0x564d60005e2d60005a2d60005eb458, 0x5a8d6000566d6000526d60005e4d60, 0x564e60005e2e60005a2e60005e8d60, 0x5e8e60005a8e6000566e60005e4e60, 0x5eb46000569360005eb260005ab260, 0x5e4f68005a4f68005e2f68005a2f68, 0x5eb268005eaf68005aaf68005e8f68, 0x5e3070005a3070005eb468005ab468, 0x5eb070005ab07000567070005e5070, 0x5ab47000569370005eb270005ab270, 0x565078005e3078005a3078005eb470, 0x5e90780056707800527078005a5078, 0x5eb278005ab278005eb078005ab078, 0x5ab280005eb478005ab47800569378, 0x5eb480005ab48000569380005eb280, 0x5a90200052902000429020003a902, 0x431020003b1020006a90200062902, 0x631020005b102000531020004b102, 0x6e1020005b902000439020006b102, 0x5a18200052182000421820003a182, 0x631820005b1820005318200062182, 0x52a020004aa02000541820006b182, 0x5ba020006aa0200062a020005aa02, 0x543820006e3020006e28200054282, 0x5290a0004290a0003a90a0006e482, 0x3b10a0006a90a0006290a0005a90a, 0x5b10a0005310a0004b10a0004310a, 0x4218a0003a18a0006e10a0006b10a, 0x5318a0006218a0005a18a0005218a, 0x62a0a0004aa0a0006b18a0006318a, 0x6e30a0006e28a0006e20a0006aa0a, 0x6e2920005ba9200053a9200043a92, 0x4c3920006e3120005bb1200043b12, 0x53a1a00043a1a0006e49200054392, 0x6e31a0005bb1a0006e21a0005421a, 0x53aa20006e49a0005439a0004c39a, 0x6e4a20004c3a20006e2a2000542a2, 0x543b20004c3b20006e4aa000543aa, 0x100400000ffc00000ff40006e4b2, 0x102c000010240000101c00001014, 0x110400001054000010440000103c, 0x113c000011340000112c00001114, 0x12340000121c0000116400001154, 0x132400001274000012640000124c, 0x154c000015440000144c00001444, 0x157c000015640000155c00001554, 0x176400001654000015a400001594, 0x18940000188c000018840000187c, 0x1984000018d4000018c4000018ac, 0x1a9c000019b4000019a40000198c, 0x1af400001ae400001acc00001ab4, 0x236400002354000023340000231c, 0x243c0000242c0000242400002374, 0x246c000024640000245400002444]
private def c_14_0 : List Nat := [0xc8d4cbd5ccd6cd7440400040ce818a174000b8171700527709ce00c4544048587d09818d1f4000545b404000d7ce4074001210740200e6750201110100d05757, 0x9598994d2796950068890e0e00c8e6916f5672343eaec45c68991c249c9100c791989927934748729100743fc800c791989948279374005702545b5fb8c4c7d1, 0x8d380e00c84d587d1009541a8d2e34386889ae8370061c005b80100f0e52581a8d2b35620e0095c88d7b34aec483619899cb249c1c1a1da31a00557a06cb00d0, 0x2c4a6aa1e39946d284978530d1c00d8071a00b762840909009899270f000e0f0e001c5b80100f52581a410f004d587d1009541a451c00c80e4d587d10091c64, 0xb8c7d1d7d4d6d50100c8910e0fb8bfc4c7afc034b1c18db4c2ceb6091c2b2e0e001a02c7b8296889e7e9476d399ea81722ea9a2e00b5c33e3f3334a62b008d1a, 0x462e353421aeb0409bb2b7b4b64100ae618335c49338aacb4992a42423a64000474aa93800567b0735006f8d1a2e004d1c2b00acab4e1c00570102405b5f0e4d, 0x78148086366b8b0a1400ad42537814800b431500141590140042495a7f0b420054790b0b0093484ba95800e67345726e2f37645200698a1a4d005b5401d82b0e, 0x6f00c6cad0e0056f00582a610001414d19be17b9a2ba3264429b61420061bb6100bcbd610001414d195b54d821392e8e1406456e420017ad582aa21d2d321553, 0x3e29537890680c150001414d173d1d9d243c3ba83c00ae01414d54702a2e3d15474aa53d0001d8aa8f1506336e1500583892aa497000d0e06fc96f00cad06fc5, 0x17991d640bad454f3766888c6e0c0b004e66880b124364366b8b0a0b0001414d1917d8dcdd42aededf616f2e15211500ae01414d17543c642f322e9d2470154a, 0x100c992119620c001d24630c0001d8dcdd545b414d521a811517991d0b2f30a2aededf6f0c383e299068060b00d88faa06436ead330c0001414d545b521a8115, 0x484ba90c00d02b960800040b01d8d9dae603db088079462f738645376e03000b01d8d9da2e350ce675037211db04084a790400536c2404007503041103001712, 0x4c030001031a040c810b12101579901413192c771300484b711500d8cb1115110017159953192d6a1500231d631500d88c6e061100080c0c000c3fcf0c003f93, 0xa11b040004b3e5aeafb10500d0d2c9d3ca050400950e030001d8034d080e0c2e353421aeb04004b2b6b401009bb704000b0104031a12100c81175811133e961c, 0xe0001032526049a05947b271a02085067181ba1aeafb10bb4b609206d4a53780d0c00c7510b005a7f0d080060e605000405d07c57e1e2e3e42b089f2526189a, 0xd0d001a02a8a6486d363b673185630d1400011a1325ea10b8c41e141613006587e7e9140098995e27105f10000b570c97943e1300010c8a7b260e1100172899, 0x126030e691000010c11106956260e0c00010c1a570b132610c40d1f3e33a61000adb8c4c7d01f17afb1b4698aa0b61ace29021409396d48aa43495b285378, 0x2781971a084f57020b673e181b557aa1e7e92aeba3ec11000c100103740f81b8c4d01aceafb12a0248b46db6093a39a89e22169a09001011100001055d250311, 0x50303000501040e060004012605000c100109259a2711043fc776920b444b055ae7125c6d2022a73433a80400068207050500e8060760060001100c09259a, 0xf000f040e1f0e000f1103330d000e0405030d03000ed011000ec40f0005010f0e000b026d0b000e1002020006034d0e00090c480b00071005ce090006038a07, 0x10001034f01000701100801000401280100120559050012057e090006090507100e0d1405000311053e0500050c7405000d0e069e06000b0f012212000d0ea8, 0x90503010a0100010263010001028503000b0f3b02000106310100010267]
private def chunks_14 : List Nat := c_14_0
private theorem chk_14 : checkSymLeaf 1581345 913312 autsM_0 autsA_2 autsB_14 specs_14 [] 8 8 255 63 142 31 ptags_14 chunks_14 = true := by decide +kernel
private theorem solve_14 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 913312 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_14 hmM_0 hmA_2 hmB_14 chk_14
private def autsB_15 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_15 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_15 : autsB_15.all (isAutWord 7 1112736) = true := by decide
private def ptags_15 : List Nat := [0x5a4b50005e2b500005904b0002704b, 0x5aab50005a8b5000568b50005a6b50, 0x5ab450005a9350005ab250005ecb50, 0x564d60005e2d60005a9358005ab258, 0x568d60005a6d6000526d60005a4d60, 0x5a4e6000564e60005e2e60005ecd60, 0x5ece6000568e60005a6e6000526e60, 0x5e2f68005ab460005a9360005ab260, 0x5a6f6800526f68005a4f6800564f68, 0x5ecf68005aaf68005a8f6800568f68, 0x5e3070005ab468005a9368005ab268, 0x569070005a7070005a507000565070, 0x5ab270005ed070005ab070005a9070, 0x565078005e3078005ab470005a9370, 0x569078005a707800527078005a5078, 0x5ab478005a9378005ab278005ed078, 0x42902005ab480005a9380005ab280, 0x629020005a902000529020004a902, 0x631020005b1020005310200043102, 0x541020004c1020006390200043902, 0x6a182000621820005a18200042182, 0x631820005b1820005318200043182, 0x541820004c182000439820006b182, 0x6aa0200062a0200052a0200042a02, 0x4c2820005ca02000542020004c202, 0x543020004c3020005ca8200054282, 0x6d4020006cc02000543820005cb02, 0x6290a0005a90a0005290a0004290a, 0x5b10a0005310a0004310a0006a90a, 0x5a18a0005218a0004218a0006310a, 0x5318a0004318a0006a18a0006218a, 0x42a0a0006b18a0006318a0005b18a, 0x6aa0a00062a0a0005aa0a00052a0a, 0x6d28a0005428a0004c28a0004c20a, 0x6d30a0005430a0004c30a0006da8a, 0x6d40a0006cc0a0004c38a0006db0a, 0x6da920006d29200063a920006dc8a, 0x4c3920006db120004c31200063b12, 0x6d4120006cc120005cb9200054392, 0x6c21a0004c21a00063a1a0006dc92, 0x6d31a0004c31a0006da1a0006d21a, 0x6cc1a0005cb9a0005439a0006db1a, 0x6daa20006d2a20004c2a20006d41a, 0x543aa0006dca20006d4220006cc22, 0x6dcaa0006d42a0006cc2a0005cbaa, 0x6cc320005cbb2000543b20004c3b2, 0xffc00000ff40006dcb20006d432, 0x102c0000101c0000101400001004, 0x10740000105c0000105400001044, 0x11240000110c0000110400001084, 0x132400001164000011540000113c, 0x157c000015640000154c00001544, 0x15bc000015b4000015a400001594, 0x179c000017840000176c00001764, 0x1984000017dc000017cc000017b4, 0x19c4000019b4000019a40000198c, 0x1a04000019ec000019e4000019dc, 0x24340000242c0000242400001a14, 0x24540000244c000024440000243c, 0x246c0000245c]
private def c_15_0 : List Nat := [0x7e793b2e2faa860086b80e53877c262600b88605e6b9b800866405b900e9040564b800b8b942b400b2b43eb200e6e7e700dfe670480a050b8f8e0902dddeef, 0x53313100b6b5b500d5b59542b500e7e90d87aa0eb43db23f6e81b33e6f821bb8004c7504aa004870048700b4ba418000b23db44139ba80422e268628a4a52b26, 0xbb3a5612a725146f47083a00567c075600463a4a73076e00466e074600c2c4c3b60037c1c0922c6084099200bbbdbf9200cd928b00b43d3b3f8ab30e05228b81, 0xddde3a00efe7263b3f803db3397b3a603a0075703d223e3f7933abac366000b4b872e7e6b531488b05928aebb6ecc53a3a00373a473a0060840947006e372cb3, 0x247933abac36240070753b860041396e3dba428628a4a52b84003aaa87e7e90db80e4139747d6e3dba42737c147c00b2b33f6e00e6df3a4c750a0b058f8e0902, 0x4139846e445d0d3d2e747dba173b8264402765530b270024b449553db26e3b3e6022670d6f82107d433268530b32003a24240087aa7c84b43db26e863f3e60a3, 0xd320991050ee8ea3a414349555673eced12ee27003209910e0536748d3a42b769370c478988332c25bb5c9e293a005673143a00577d0836006b6c0b32002432, 0x7f092c003209910e374789882cbb433c367425a610214425003209910e888956732543497d382d5d430052780849004955eced12ee4300d5953a00242770488b, 0x86f8230817710a7234566120c9962170c00149910175110003c460708491938215508004465ec0c19631900301b4b740808005e810707008c8d89883c360059, 0xda12396dd2120072db1200320910008f900e0c0024274c75320d099105e8ea3a0c8b07070007403eb00700b16f823f46071b07003209910e05252c8d8c3620c6, 0xad351900079b9c1e17000799981e140007147075847bb43db26e60070007240c104c48124edcdd03de6b6ce0e1e20ee3e5e41400c6cccdd5ced6cfd7d0d8d1d9, 0x2d57210007112244200007201528b26e3f3e93941f1f00a9a82a20001714c60fcc167a541934afa235a12b1b7e58091b00071714cc161934af1a2e2f961b00ae, 0x296ed3a23dd42da523001b14d5cccdcecfd0d11716c60f21585f1f22296ed3a237d42da521001b14d5cccdcecfd0d117c60f167a54097e831f222920d3a20ad4, 0x21001417c6cccdd5bc0f16bec0c11ba0c21b001b14d5cccdcecfd0d117c60f167a5421230979831f8422d4d31b00211b14d5cccdcecfd0d11716c60f5f531f22, 0x7406060025e6e7263b803d6e397b3126000cdcdddedfe0e1036b6ce20ee3e5e42700071284727bb41d119a79181a33ad25001b071d24005f53212300071b1f11, 0x1e25a8152893b23f25004c581325004c581112007e580c1006000712250c27264d1d9a061001290100257bb4313db22900074139066e423d8006001e1d4a734b, 0xcb5b2c139a030007011d26297ecb2c9a1325a8320b15286a71dc030300c6cccdc7cac8c92c00757e112900071d010c271012cb5abb259acdc7cac8c926000758, 0x2020007011f11226d010003e6017e580c270a0b090201000701062003155b4f13030014ccc6159b160f7aa9a82a7e58101500071e25500b1500070106201d03, 0xafa235a12b7e5802010007011d1876191c9d031a1229060600850605e60600856105060007181d9d1aad33b497410300015f830201000c271009020200e60a0b, 0x5249d06000502071c0500040219050002071b1804002301020200798321020024011b070d046f741091050ee8eaec081e730100070106721417c61c0f192e34, 0x302010100040258020004027e0300051b020302001b0607040811139f04000607021a0800]
private def chunks_15 : List Nat := c_15_0
private theorem chk_15 : checkSymLeaf 1581345 1112736 autsM_0 autsA_2 autsB_15 specs_15 [] 8 8 255 63 124 28 ptags_15 chunks_15 = true := by decide +kernel
private theorem solve_15 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1112736 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_15 hmM_0 hmA_2 hmB_15 chk_15
private def autsB_16 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5]]
private def specs_16 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_16 : autsB_16.all (isAutWord 7 913312) = true := by decide
private def ptags_16 : List Nat := [0x5e4b50005e2b50000570630003b04b, 0x5e2c50005e8b50005a8b5000566b50, 0x5e8c50005a8c5000526c50005e4c50, 0x5a2f58005eb45000569350005eb250, 0x5a8f58005e4f58005a4f58005e2f58, 0x569358005eb258005ab258005aaf58, 0x565060005e3060005a3060005eb458, 0x569360005eb260005ab260005ab060, 0x5e2e68005a2e68005eb460005ab460, 0x5a2f68005eae68005e8e6800566e68, 0x5aaf68005e8f68005a8f68005e2f68, 0x569368005eb268005ab268005eaf68, 0x5e3070005a3070005eb468005ab468, 0x5ab47000569370005eb270005ab270, 0x569378005eb278005ab278005eb470, 0x5eb280005ab280005eb478005ab478, 0x631820005b1820003b182005ab480, 0x5b98200053982000439820006b182, 0x62a020005aa0200052a0200042a02, 0x3b2820006e2020005ba0200053a02, 0x632820005b2820005328200043282, 0x6e3020005ba8200053a820006b282, 0x3990a0006e482000543820004c382, 0x3a10a0006990a0005990a0005190a, 0x6a10a0006210a0005a10a0005210a, 0x5b18a0005318a0005b90a0004390a, 0x53a0a0005b98a0006b18a0006318a, 0x4c38a0006e30a0006e20a0005ba0a, 0x6e1920006c9920006e48a0005438a, 0x6aa1200062a1200052a1200042a12, 0x543920005429200053a920006e212, 0x5439a0004c39a0006e31a0006e492, 0x6e32a0006e4a2000543a20006e49a, 0xffc00000ff40006e4aa000543aa, 0x10240000101c0000101400001004, 0x105c00001054000010440000102c, 0x1114000011040000108400001074, 0x11540000114c0000113c0000112c, 0x132400001194000011840000116c, 0x177c000017740000176400001544, 0x18bc000018ac0000189c00001884, 0x1ba40000199c0000199400001984, 0x1cec00001cd400001ccc00001cc4, 0x1dd400001dcc00001dc400001cfc, 0x1e0400001df400001de400001ddc, 0x1e0c]
private def c_16_0 : List Nat := [0x197119000d0f5a0f00429e9f88a08a8c500060874200a802020042508f02978eac8dad87888a0200a8a9978fab8e94958d96898b9700a842a4a9a1aaa202a302, 0x6006834f1a376377794d6c0c14760600509e3560834f374d6c07646e0c0676541406004fae4f0036398260003538823500509e4e6d0f19ae5bb005b1724e0017, 0x146122672a4e715e1650003032814e0006645f2427484d0037398339000206336e63341a6a352442005c87350002064f3445552448272d4b2d00029e42504e35, 0x334c424d30465c39014b09153a627b220100460c394b153a627b1f5c004a760c460006645f240d482f30007f8046300d480d00060242333d4b53394d41504d00, 0x2334c011909394b621521207d2c0006023a193339627b1e791507715d042651743f31681500020633795241682c4e744724150046394b623a1f227b09000602, 0x3d4b5339411450631a1d66010006024133392a1d637d1420611400060233665e1a6379142767742a2a0006020119334c092c4a76077104590a7d1a21662c0006, 0xb415205e622774b5010006023301af2a192c7714097615394b15000602333d4d4b531939411450631a1d661400021a661e217c2c0042b12a000602334c01192c, 0x3301939ca51a6377100100020633010fae5b4f0e3445552447262b4a01000602332d01871a637710570901003a3d85090006023301af2a192c6377b21409797d, 0x7005000d0f482e2f446974afb2b30d000287341b6478111500019d0e080f7e481408002e31801400030f0d482f080006939c9d0803645f24030058ae0e000602, 0x80078b329740d0008647919661e217c080008707165181f6608000892661f080016176e080006081505050006020135341b64050500930dae5b4414486b1705, 0x84771413041649623616001e21757b363e4b160093719b075a1400020824346a7e19232866771e217c080002898b8d8e909108234469aeafb1b219660d1f227c, 0x1f22696112377b4b3d0a000e0729137e2854770b1e7b613e374b1800625e3725610c0a7873290a004fae2344170002089394959698999a2434456a7e0f192328, 0x79545d0b040044690dafb20d00021916089394959698999a0e0f1404595a070a2344697eafb2290d840c125d61513238435e4b1c3d7b0a000e07830a18847828, 0x800060815080029116a08000110286907000208161704641b6a0729af84442804006fb107000216080a1b78199394959698999a1404135a510740680d232831, 0x1b7a0100030f570703003e3b8507000106030f070457090400030f07570907000244542309570f4f0e340a0005a5080005080500060104080800010607081584, 0x10203a701000508a603000135020001060802050aae0f04035786843c3456780c]
private def chunks_16 : List Nat := c_16_0
private theorem chk_16 : checkSymLeaf 666115 913312 autsM_0 autsA_1 autsB_16 specs_16 [] 8 8 255 63 89 41 ptags_16 chunks_16 = true := by decide +kernel
private theorem solve_16 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 913312 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_16 hmM_0 hmA_1 hmB_16 chk_16
private def autsB_17 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,5,6,3,4],[0,2,1,3,4,5,6],[0,2,1,5,6,3,4],[1,0,2,3,4,5,6],[1,0,2,5,6,3,4],[1,2,0,3,4,5,6],[1,2,0,5,6,3,4],[2,0,1,3,4,5,6],[2,0,1,5,6,3,4],[2,1,0,3,4,5,6],[2,1,0,5,6,3,4]]
private def specs_17 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11)]
private theorem hmB_17 : autsB_17.all (isAutWord 7 1039864) = true := by decide
private def ptags_17 : List Nat := [0x5a4b500006e64b0006b44b0003734b, 0x5e6b50005a6b5000566b50005e4b50, 0x566c50005e4c50005a4c5000524c50, 0x5eb350005ab350005e9350005e6c50, 0x5e9258005eb158005e915800566f58, 0x5ab358005e9358005eb258005ab258, 0x5a30600056306000523060005eb358, 0x5e91600056706000565060005e3060, 0x524e6800562e68005eb160005ab160, 0x526e68005e4e68005a4e6800564e68, 0x5e2f6800562f68005a6e6800566e68, 0x5e916800566f6800564f6800524f68, 0x5ab268005e9268005eb168005ab168, 0x5eb368005ab368005e9368005eb268, 0x525070005e30700056307000523070, 0x5e917000567070005e507000565070, 0x5ab270005e9270005eb170005ab170, 0x5eb370005ab370005e9370005eb270, 0x5eb278005ab278005eb178005ab178, 0x5ab180005e9180005eb378005ab378, 0x5ab380005eb280005ab280005eb180, 0x53182000431820003b182005eb380, 0x439820006b182000631820005b182, 0x3aa020006e182000651820005d182, 0x6aa020005aa0200052a0200042a02, 0x6e202000652020005d20200043a02, 0x6b2820005b282000432820003b282, 0x4c3820006e3020005d3020006e282, 0x5990a0004990a0004190a0003990a, 0x5210a0004a10a0004210a0003a10a, 0x4b18a0004318a0006a10a0005a10a, 0x6b18a0006318a0005b18a0005318a, 0x6e20a0004ba0a0005d18a0004b98a, 0x4c38a0006e30a0004c30a0004bb0a, 0x42a120006e192000651920005d192, 0x4c2920006e2120006aa120005aa12, 0x4c39a0006e31a0004c3920006e292, 0x6e32a0004c3a20006e2a20004c2a2, 0xffc00000ff40004c3b20004c3aa, 0x1054000010440000102c00001014, 0x177c000017740000176400001104, 0x1ed400001dc400001ba400001984, 0x253c0000253400001ffc00001fec, 0x254c]
private def c_17_0 : List Nat := [0xa669562b51004a384b4e985000534c4e0051559a4c005052549a4b00494b4d994a004c4e4a99380070100f32315f3700343731943100353832943200a8ab7070, 0x8f8b261400705932386c120e6e120070386c51938008395312781a9b71752312001214881200700e106653005139a2a3602b52a41a1c81838a2839009b715200, 0x4c0e6c2600a76722003e2743455b0e10662100700d0f101168260d00700f10a75f5e331100706338648e0e0d66245d582e353c6a0b90922f147379110d002122, 0x830300700f106826003d4425590f10682100700d432126116366380ea76c4c592e6a513ba2a360492b52a41d911c7f0704880d00700d21432634220f63665938, 0x4c1a0e5d243362802d086a05889b1314740d005b80050500700d4521254426594c645b33031a0003a669562c03004c4b3aa2a3602c52a41b891a20037d7a3f17, 0x1d6e91a71c0a7f720404003251380d2e618c130b14535f5b0a1d8b0b00404697140038618c0b1348130038979542414d961300648e0b0b00700d444525212659, 0x970a0073772a0b00700f2622140a00700fa737105f115e363001010070384a50040f106d0400590431040070595138124f6e0e643ba2602b49520b5c0404004f, 0x4b0b00a50a0a00040660693a0a00010463040001046b0600700f103701067e4b4e6f0100700f0a01262243010004700a01440b8d0c01007004010a0b0c8d4741, 0x453d577b05320336309403007003640e105d03000b700c0f077f873108175b821107000b700c5a6f31080f80110f00333630941100700e105d0f00064e0c0006, 0x100050b0c1819870700700705a1acad05000a040607053a56a0239f749e08853f1f7705009b9c9d0800700403060797653fa97caa297686741e05000c06040d, 0x201039701000104410100010447020006040a070501423aa656a09f9e08881615840100040703a2976548010201007004030106a93f7caa292876865d091e89, 0x0]
private def chunks_17 : List Nat := c_17_0
private theorem chk_17 : checkSymLeaf 666115 1039864 autsM_0 autsA_1 autsB_17 specs_17 [] 8 8 255 63 71 32 ptags_17 chunks_17 = true := by decide +kernel
private theorem solve_17 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1039864 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_17 hmM_0 hmA_1 hmB_17 chk_17
private def autsB_18 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,5,4,6]]
private def specs_18 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_18 : autsB_18.all (isAutWord 7 2070176) = true := by decide
private def ptags_18 : List Nat := [0x564b50005a2b500007c0630003904b, 0x5ed150005ecb5000526b50005e4b50, 0x5eb450005ed350005e9350005eb250, 0x5e4d60005e2d60005a2d60005e9358, 0x5a2f68005eb26000568d60005e6d60, 0x5eb268005ed16800568f68005e2f68, 0x5a3070005eb468005ed368005e9368, 0x5ed170005e9070005e5070005e3070, 0x5eb470005ed370005e9370005eb270, 0x5ed180005ed178005e3078005a3078, 0x5eb480005ed380005e9380005eb280, 0x3b1020006a902000629020003a902, 0x6a182000621820003a1820006b102, 0x52a02000659820006b18200063182, 0x5cb020006aa0200062a020005aa02, 0x5cb82000543820004c38200065b02, 0x6b10a0005b10a0003b10a0006290a, 0x6318a0006a18a0006218a0003a18a, 0x6aa0a00062a0a0005aa0a0006b18a, 0x5438a0004c38a00065a0a0006520a, 0x4c3920005bb1200053b1200043b12, 0x5ca1a0005ba1a00053a1a00054392, 0x5bb1a00053b1a00043b1a00065a1a, 0x6541a0005cb9a0005439a00065b1a, 0x5cba2000543a20004c3a200053aa2, 0x5cbb2000543b20004c3b200065422, 0x101400000ffc00000ff400065432, 0x11040000103c0000102c00001024, 0x12640000124c000012340000121c, 0x13440000132c0000132400001274, 0x143c00001384000013740000135c, 0x15440000147c0000146c00001454, 0x16740000165c0000155c00001554, 0x1764000016b4000016a40000168c, 0x198c000019840000188c00001884, 0x19e4000019d4000019bc000019a4, 0x236400002354000023340000231c, 0x24340000242c0000242400002374, 0x243c]
private def c_18_0 : List Nat := [0x860700757b7f076b6c6e07006f757f879a070e44490f0700261d4c0e006f0e14251c3a4b07070035480714006f7f87140e2e41070e009a261d3b9a0031360f9a, 0xd0d0096972500020f884230919293942968535c2a525b121400026d956a6b6c0f008889818a8202020076070e00707177787c808872797d83737a7e84748507, 0x17180c37080b401b0018171a5f1700181b2e1800605e172e00142b362b00883025260c084929683d2b2b00090c963f0c000d05260005963e3f0a0500994f50, 0x181c2065222458591a1a006263221c008b190335331c190048461c19001b3119112e5410110088020f423091929394142b181b5f3119112e5410140036311010, 0x471e0b0034361e0a000734472609002501093634071d3007006a320900259809400a0b0101000e1418171129285d15001b1718115f6a192d153b201a59211100, 0xc083d080007364926050001020200666788020f422a305191259293945a10261b4902001507090136492601001501141c1d01000a050101000a0b0d05050049, 0x80604434e4a120316553a6113272f030001020709051d6a459932968c8d8e8f1c2164235728691f562c2a3d393c0316904d3806060002010528692c091d6a32, 0x102042c01000205035d0200031703000318050002016901000402280200030e0211040002010e070905281d696a32451c2c1f96992156645723]
private def chunks_18 : List Nat := c_18_0
private theorem chk_18 : checkSymLeaf 1581345 2070176 autsM_0 autsA_2 autsB_18 specs_18 [] 8 8 255 63 56 37 ptags_18 chunks_18 = true := by decide +kernel
private theorem solve_18 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 2070176 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_18 hmM_0 hmA_2 hmB_18 chk_18
private def autsB_19 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,3,5,4,6],[0,1,2,3,5,6,4],[0,1,2,3,6,4,5],[0,1,2,3,6,5,4],[0,2,1,3,4,5,6],[0,2,1,3,4,6,5],[0,2,1,3,5,4,6],[0,2,1,3,5,6,4],[0,2,1,3,6,4,5],[0,2,1,3,6,5,4]]
private def specs_19 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6)]
private theorem hmB_19 : autsB_19.all (isAutWord 7 507888) = true := by decide
private def ptags_19 : List Nat := [0x5e6b50005e4b500006614b0003604b, 0x5a9350005e9250005e8b50005a8b50, 0x5e6d600056935800569258005e9350, 0x5e9260005a926000569260005e8d60, 0x5e8f68005e9360005a936000569360, 0x569368005e9268005a926800569268, 0x569270005e9070005e9368005a9368, 0x5a937000569370005e9270005a9270, 0x5a927800569278005e9078005e9370, 0x5e9378005a937800569378005e9278, 0x569380005e9280005a928000569280, 0x5310200052902005e9380005a9380, 0x53182000431820005218200042182, 0x6e5820004c2820004c20200052a02, 0x4218a0006b10a0006a90a0004a90a, 0x6e58a00052a0a0006b18a0006a18a, 0x4c21a0006e5920004c3120004c292, 0x6e5a20004c2a20006e59a0004c31a, 0x2534000024240006e5b20006e5aa, 0x298c0000297c0000297400002754, 0x29a400002994]
private def c_19_0 : List Nat := [0x44913861800110040284e9a48500d5f820a08006032c2806afc0850408040142c1020131c07120408052a95ca3a00e1d3d20e009735c4d, 0x427d04822026880f380b23a2c6c50200c1935186805cb564a160274f14018b3387410502dc208008d225921004d04140b2605030d72e8201, 0x9a102890edc4009a04e8b671438d640c04d02708bc63101871af9eb4360404d10283813845e44a14418d68745921819d3b5e880808548900, 0x5e0c04d08084876c08002220800238100020a1018300708c706000826420100020c0802a58bc606000820a101886018541020080e1f0c500, 0x203040610100045810004e8200080b40200186060018a0800182]
private def chunks_19 : List Nat := c_19_0
private theorem chk_19 : checkSymLeaf 1581345 507888 autsM_0 autsA_2 autsB_19 specs_19 [] 7 7 127 63 41 23 ptags_19 chunks_19 = true := by decide +kernel
private theorem solve_19 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 507888 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_19 hmM_0 hmA_2 hmB_19 chk_19
private def autsB_20 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6]]
private def specs_20 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_20 : autsB_20.all (isAutWord 7 2022048) = true := by decide
private def ptags_20 : List Nat := [0x5eb450005e9350005ab250005e2b50, 0x5ed360005e9360005e2e60005e2d60, 0x5ab278005e3078005ed560005eb460, 0x5ab280005eb478005ed378005e9378, 0x6a902005eb480005ed380005e9380, 0x5cb820004c3820006a1820006b102, 0x6a18a0006b10a0006a90a00065382, 0x5cbaa0004c3aa000653920005cb92, 0x653b20005cbb20004c3b2000653aa, 0x2424000019840000132400001104]
private def c_20_0 : List Nat := [0x1f80c3e110009a5010c01c20801a514208059c042001a030400810400670405d808464200698600774929e1c01c8787, 0x40429010030520400c14440020430c08a34139030040432c20026d504100310400438d844]
private def chunks_20 : List Nat := c_20_0
private theorem chk_20 : checkSymLeaf 1581345 2022048 autsM_0 autsA_2 autsB_20 specs_20 [] 6 6 63 63 21 5 ptags_20 chunks_20 = true := by decide +kernel
private theorem solve_20 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 2022048 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_20 hmM_0 hmA_2 hmB_20 chk_20

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
