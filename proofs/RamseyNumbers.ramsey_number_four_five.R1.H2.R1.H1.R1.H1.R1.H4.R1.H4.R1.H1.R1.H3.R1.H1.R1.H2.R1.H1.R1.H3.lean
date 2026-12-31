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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[0,1,3,2,5,4,6],[0,1,3,5,2,6,4],[0,1,4,2,6,3,5],[0,1,4,6,2,5,3],[0,1,5,3,6,2,4],[0,1,5,6,3,4,2],[0,1,6,4,5,2,3],[0,1,6,5,4,3,2],[1,0,2,3,4,5,6],[1,0,2,4,3,6,5],[1,0,3,2,5,4,6],[1,0,3,5,2,6,4],[1,0,4,2,6,3,5],[1,0,4,6,2,5,3],[1,0,5,3,6,2,4],[1,0,5,6,3,4,2],[1,0,6,4,5,2,3],[1,0,6,5,4,3,2]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 1581345) = true := by decide
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,5,6]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 746529) = true := by decide
private def autsA_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private theorem hmA_2 : autsA_2.all (isAutWord 7 666115) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,5,2,3,6,1,4],[0,5,3,2,6,1,4]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 477984) = true := by decide
private def ptags_0 : List Nat := [0x3604b0002e04b0001e04b0001d04b, 0x7214b0005614b0007404b0005604b, 0x4506300025063000150630000d063, 0x540630004c0630002c0630001c063, 0x1405348b1801b38b1c06528b00064063, 0x566710005e4710005a47101402d48b, 0x5aa710005e871000568710005e6710, 0x5e681000566810005e4810005a4810, 0x5a4910005aa810005e881000568810, 0x568910005e691000566910005e4910, 0x5a4f10005a4c10005aa910005e8910, 0x45661800454618005e931000569310, 0x45e6180045c6180045a61800458618, 0x526618005e4618005a461800460618, 0x5e861800568618005e661800566618, 0x4588180045681800454818005aa618, 0x4608180045e8180045c8180045a818, 0x5e681800566818005e4818005a4818, 0x454918005aa818005e881800568818, 0x45c9180045a9180045891800456918, 0x566918005e4918004609180045e918, 0x5aa918005e891800568918005e6918, 0x45ed180045cc180045ac1800456a18, 0x5e93180056931800460f1800460e18, 0x45c5200045a5200045652000454520, 0x458720004567200045472000460520, 0x4607200045e7200045c7200045a720, 0x454920005aa720005e6720005e4720, 0x45c9200045a9200045892000456920, 0x56692000526920004609200045e920, 0x456a20005e892000568920005e6920, 0x460e200045ed200045cc200045ac20, 0x45a628004566280045462800460f20, 0x5e4628005a4628004606280045c628, 0x5aa628005e8628005e662800566628, 0x45c8280045a8280045682800454828, 0x5e6828005668280052682800460828, 0x456a28005aa828005e882800568828, 0x569328005a4f2800460e28005a4c28, 0x4587300045673000454730005e9328, 0x4607300045e7300045c7300045a730, 0x568730005e673000566730005e4730, 0x45cc300045ac3000456a30005e8730, 0x56933000460f3000460e300045ed30, 0x45cc380045ac3800456a38005e9330, 0x56933800460f3800460e380045ed38, 0x45cc400045ac4000456a40005e9338, 0x56934000460f4000460e400045ed40, 0x45cc480045ac4800456a48005e9340, 0x56934800460f4800460e480045ed48, 0x568b5000526b50005a4b50005e9348, 0x5e935000569350005aab50005e8b50, 0x5e4d60005a4d60005e935800569358, 0x5e8d60005e6d6000566d6000526d60, 0x526e60005e4e60005a4e60005aad60, 0x5aae6000568e60005e6e6000566e60, 0x5e4f68005a4f68005e936000569360, 0x568f68005e6f6800566f6800526f68, 0x5a5070005e936800569368005e8f68, 0x5e70700056707000527070005e5070, 0x5e937000569370005e907000569070, 0x56707800527078005e5078005a5078, 0x5e93780056937800569078005e7078, 0x990620108906201005e938000569380, 0x9946201089462010a9062010a106201, 0x9c462010b9462010a9462010a146201, 0x99882010bc462010ac462010a446201, 0xa4a220109ca22010a9882010a188201, 0xbd622010b5222010b4e22010aca2201, 0xa9ca3010a1ca301099ca3010bda2201, 0xa4a230109ca23010a48e3010b9ca301, 0xbd623010b5223010b4e23010aca2301, 0xa20c40109a0c4010920c4010bda2301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xbd904010bd504010b5104010b4cc401, 0xaa4e5010a24e50109a4e5010924e501, 0x9c925010b50e5010b4ce5010b24e501, 0x9ca25010bd525010b4d25010ac92501, 0xbd625010b5225010b4e25010a4a2501, 0xa25060109a50601092506010bda2501, 0x9c906010ba506010b2506010aa50601, 0xb5106010b4d06010ac906010a490601, 0xa49260109c926010bd906010bd50601, 0xbd926010b5126010b4d26010ac92601, 0xb4e26010aca26010a4a260109ca2601, 0x9a50701092507010bda26010b522601, 0xba507010b2507010aa507010a250701, 0xb4d07010ac907010a49070109c90701, 0x9c927010bd907010bd507010b510701, 0xb5127010b4d27010ac927010a492701, 0xa4a270109ca27010bd927010bd52701, 0xbda27010b5227010b4e27010aca2701, 0xb4d28010ac928010a49280109c92801, 0x9ca28010bd928010bd528010b512801, 0xb5228010b4e28010aca28010a4a2801, 0xaca29010a4a290109ca29010bda2801, 0x8bd85110bd629010b5229010b4e2901, 0x7b1641907b944190835441907354419, 0x7b96419083564190735641908316419, 0x72ce51906ace5190828e51906a8e519, 0x73545190834e5190734e519082ce519, 0x7b94719083547190735471907356519, 0x8356719073567190831671907b16719, 0x7a906210729062106a9062107b96719, 0x82d062107ad0621072d062106ad0621, 0x7b90621083506210735062107b10621, 0x7b1662107b946210835462107354621, 0x7b96621083566210735662108316621, 0x7b1682107b948210835482107354821, 0x6a9272907b968210835682107356821, 0x72d272906ad27290829272907292729, 0x73549290835472908352729082d2729, 0x6a92831083569290735692908354929, 0x62d28310829283107a9283107292831, 0x82d283107ad2831072d283106ad2831, 0x8356831073568310835283107352831, 0x7b94931083549310735493107b96831, 0x8356931073569310831693107b16931, 0x7a928390729283906a9283907b96931, 0x72d283906ad2839062d283908292839, 0x835283907352839082d283907ad2839, 0x831683907b948390835483907354839, 0x735493907b968390835683907356839, 0x73569390831693907b1693908354939, 0x7b949410735494107b9693908356939, 0x4290207b969410835694107356941, 0x6a9020005a902000529020004a902, 0x6b1020005b102000531020004b102, 0x6b9020005b902000539020004b902, 0x6d9020005c102000541020004c102, 0x5a182000521820004a18200042182, 0x531820004b182000431820006a182, 0x4c1820004b9820006b1820005b182, 0x6d982000649820005c18200054182, 0x5aa0200052a020004aa0200042a02, 0x64a020005c2020004c2020006aa02, 0x64a820004c2820004ba820006da02, 0x64b020004c3020004bb020006da82, 0x64b820004c3820006db0200065302, 0x5290a0004a90a0004290a0006db82, 0x4310a0006a90a0006290a0005a90a, 0x6b10a0005b10a0005310a0004b10a, 0x4218a0006510a0005c10a0005410a, 0x6218a0005a18a0005218a0004a18a, 0x5318a0004b18a0004318a0006a18a, 0x4c18a0006b18a0006318a0005b18a, 0x6518a0006498a0005c18a0005418a, 0x52a0a0004aa0a00042a0a0006d98a, 0x4c20a0006aa0a00062a0a0005aa0a, 0x6520a00064a0a0005c20a0005420a, 0x6528a00064a8a0004c28a0006da0a, 0x64b0a0005430a0004c30a0006da8a, 0x543120006da920006ba920006530a, 0x543920004c3920006e3120006db12, 0x6db920006539200064b920005c392, 0x6db1a0006e21a0006da1a0006e392, 0x6db9a0006539a00064b9a0006e31a, 0x64baa0006e2a20006daa20006e39a, 0x40006dbb20006e3aa000653aa, 0x3c00000034000000240000000c, 0x554000001140000006400000054, 0x5a4000005940000057400000564, 0x994000005e4000005d4000005bc, 0x101400000ffc00000ff400000dd4, 0x1054000010440000102c00001024, 0x108c00001084000010740000105c, 0x110c00001104000010b4000010a4, 0x113c0000112c0000112400001114, 0x11740000116c0000116400001154, 0x11b40000119c0000118c00001184, 0x11f4000011e4000011cc000011c4, 0x146c000014540000143c00001324, 0x154c000015440000149400001484, 0x15840000157c0000156400001554, 0x176400001654000015a400001594, 0x179c00001784000017740000176c, 0x17dc000017cc000017b4000017ac, 0x18c4000018ac000018940000187c, 0x18f4000018ec000018dc000018d4, 0x192c000019240000191c0000190c, 0x19940000198c0000198400001934, 0x19c4000019b4000019ac000019a4, 0x1a1400001a0c000019f4000019dc, 0x1bfc00001be400001bc400001bac, 0x242400001c3400001c2400001c0c, 0x24440000243c000024340000242c, 0x253c00002534000024540000244c, 0x256c000025640000255c0000254c, 0x264400002594000025840000257c]
private def c_0_0 : List Nat := [0x1510847000a0d0842000a0d0f46c1e1190b45400a0d1246c455182312d0a44c00479104400047d21181100010f441110b50f00115449130b9120011d4711b17d1b0015254d512c15100154555562c554, 0x991d00283449410a90f46d1e5d54c47d0809974305770945342d1f00141a0d0f15174305495dc3a0950b47c00a0c281590947800a0d0f44114428580782553029159094740043d120741e5dc1e00027, 0x4303c0b5090b8000b82d4502d0011b4554947c37474b147400455495068343d120751046d0b48058509770d8254714b474b147c005068343d120751b4742a56c160711f48046525775883a14ca742164, 0x6d1f45d210012e5609247c0049541538c81e14f48d0c4a4264502009d49570a52a55f5a06f44c00a0d124402a1610a1600049541a0d0f4491046d135191547d1d5242e090535dc2e0028352cc81e14c, 0x42152002834510b4a571154264214600283120c1421720b457425290011b4402e0d9255068343d1209142115134855014c2542d21002834490f0911b440360dcb142d2053c253207a1590d49022570a7, 0x44c2e00141161210ba8343d1246d1d55c160e0372950b481195a91c228884d0380011d504584851b4402e0d925525500e038001465492047171304205c9080a47a0e03800101434380e0004a57115427, 0x43d12565140a9680581c4055d57cc04040043d125a0165652f07577259071184a469010011046e830d94e3214f0e10a480260dd08540551e800a0c3b151094202d0e0004411ba0d410b836161420e045, 0x1e1095712b1b46e57c1e0681e0006017d20180000b87a4f94446e83538c853c3842920098534210c540481e15c4aca91b81e0e00043d124bd5947c7840417594245a01e574c02495f4581c1510207800, 0x1e81e07515509770f50a4805352c2615508078000b87a4411ba0d444893e0e03d4292014c1e1e13159c8c405184201807800a0c6012109570285a0b94040043d120581c57c7800283320264210c18048, 0xb01e96740501000a64c4b0a0d204608c53c28424575416a29d01001100f51e53c7a0002e078b04411ba0cc853c360f54c4292009853420600e90950c461e1315a08c069180e0000ba8343d124411b, 0x4187a0014f490771dc004403d53a830b420425230ed4f434771e000298394588a225370e0000b910a0c1e2c0384283d0e54f420560b509078000e02e078b0a0d0f4487a404780701d461422248c4d838, 0x956a2240043d12074235cc7a0001e5682ea0d0f4491046d144283d508455cc255d9500e14e1e10843060424221dca85787a05877001684c4c81e87a0010f450254482456d6a0741706d5e0897612c97, 0x2994f59cc9540380e0004402e0f6831dc1e569120715b1e91b1147842c535d9500dd4430448515080ec2d42478002831dc1e569120715b1e91b440450b90f094895d8171e108181090881a5787800024, 0x78004411b0d88c511371209442116060890011ba0d120715b1e853440454c4b00e9500d88c51537128961e03a001174141a1e00046e830dc3a515081282d4243a0001e56a83448770702e4403d1e0b0, 0xe14a49c3652cc91e54c4a0a81b5650e80007858a0d1243c245cd155d91b0dd4b154c94214c0b43c424380002ea0d124411b0795a1dc1c4c55b1147a0e12014d760e88954037510c1121454203c0b509, 0x46d200e8b00f14c0d8371143a0010f4481d1194a114000785856a834490a0710f091730742e0e8a65812045576324574b9091e01a249610f000a0d0f4481e160245cc1d4555a4281c58d205d82e4411b, 0x16c5b56b2e0450003c3254c2a03b45d6522c174643c0014b2992e5908a05d190f000a0d0f4481e160245cc1d455100b83a0f54a5d91b0dc382c0395310815c2d424380001e162834490f091730b910, 0x3206d000240a9111dc005f97f3206d00045a0d0f0b912078241615a5cd155d83a075100f54a0e10b0f11b11816051630500055036544460028c114450010f4484505846114005c046118005b96f2e446, 0x6c1200165590b806c00a0c3842d0f4481e160245cc1d4402e0e83d499155d95a3fc27420600e509430124ac6f58c1706d65048001b41204800a35121b5836010f09181608c91b400a35121b47760582, 0x251374a50b464170780058d4a2941e00012a0d124402312d0a05000a0d0f449100b81e090585cd5a075155d83a0f54a0e10b0f0144b4884641232429591090645f42012000140785856a834490f09012, 0x11c19420190001404a8343d120581e08c2e3001f58508068604241e001584fca60b800a0d0f44816050124510a05d634557108047420230028343d12058124411b56c5853436079155c4c1584b84b893, 0x2982e2c4a758d5c07114438291bd0d4b07b0640059019299574568343d12074124411b5294349c361ed4d1617456cc00712a4386f0b80055d15a0d0f4481d5912d0491046d4b4fc36528372210b48119, 0x1211c1f420280028343d1206c1605171561152e563078000641404a8355d66454585d1773017506d14428291590906c00a0d1e0a1204245706c0007819064000641b06400a0d0f449575901d45419, 0x4ccc950ca70dd475348c0600005012a0d0f4481906c1608d5b0a9300796130021255715613f4251512563480a750d2f15c1900019a0d120510f06c1656c230a9300481e07c2824d084812e120b958c1e, 0x455632e4a905d6050d2742c1f0785507800401041b8935801e00014160c85d41b0001904a8343d120850918108098180581c598180028304821424494804a06460420263001446d6058c182e5182552f, 0x5012a0d120601e071612e01a5810907c6042018000190601b05012a0d0f4491b5993005961078c95a4b905d6042c1f24d084c84850c372a54d5208c0780005018a0d0f4481906d66059614c0125c940, 0x681655d150703d07948529092c42d51d0811c1a000144403d0ed4807800060144411b4394d1bc364981c0001906e830610a4501404910584b858047421160802724d6350d354dca9221485343d06800, 0x6c005e81e0780006d793001e0010f449785ec1d06c00a0c184501a42812125090881443d120581758c1700283061140641443d1206c1a5981605d6958cc945572068000641ba0c18428140490f44910, 0x300494242d4205405d6604c1c0f43951c13000174b557066830610a0481a125090b50815114088c00501b4401d581632e56545cc904d434dca7221475343d04c00a11030740043d1206c1e0757d5f0c1, 0x901405d7556c1646d10508361197432577455455115e5741505400a0d1243c1309014048171250908514094225dc17002834490f04c240501246d0a4802114d095dc4a05c000501244283064184281a, 0x4e89d058000527f054000501204e7e05000048139f414000129f0130028346d1243c1205013090150590a4801f14d085dc4804800056834490f04c24050120a04745108094205dc1600045a0d1243c13, 0xb941e002e43401d00013114680700004c7d0680004c19064001b4720640004c7e060001168205c0005281050000528005000551510541605c874e415001515501605d3821c170009d2713c05c004f53b, 0x2e407ccb33c1d3e22a844f939a1d8f4f008000b90cf0741eb9ee907e358bc208c250084df8321c884e63d23d07c007edff3e021002e433c1d3ecfc894200001fba81f002e433c1d384e28201f002e4, 0x822f93c1d35cde83422002e407ccb33c1d0782008a4308ce6860d739dfc08000b901f32c2090c1e088cf075fb894d639e1808c007f635b92e732c22002e407ccb33c1d0821c894f984a2a39cef8f420, 0x8800bb0cabb4200001d8ac1f002e4074cf07ccb0824f8bc2290c2337a21374ef7fc1d002e407ccb08a430822f93ccf07608800dd3c22108c00b901f32c208be4f33c1d08a08358dd83022002e407ccb, 0x2d4270000f2fc260000f044110006d31c110000f040100006d31810002bc03c0f002be03c10046bfb06c003c0004c4508c670940008c13090240006d1c424002d208c23002d407ed608ad708c00bac20, 0x14436000230483f0b8000942407019aceada6dde2ecbc0a0290a9ee7ac110b4267d8280006d3142d0004503cb60a8001140f2dc29002ad064240941c778bca6cbbacdef040117ddee098277a82800045, 0x94280b8370e43a0edef0e011671ee09c280001c066b3ab4290a9ee674360ec000485a0e8000485b0e400094240dc297bd9a0e0370001203c380e0001b4520e000094247b9990d837000120d8360006d, 0x61de118bb124001141303c6c120000a01ca6c1a066ad061ef0ec380f42e778462ec470000f6d9b52f8460001c0f19a0f400a6c1aab4180e43a6283c0001303c3b0ec001b4760ec0007019aceada6c24, 0x630530700004c451ac530001203c5d14800ace9b120296644b1358b144000485c134000480f1784b0002304849128001b44d124000a01c066b311c297b8361242e0f19911c0011c480a01ca6c1a066ad, 0xacc516b9b02b451000150703c0a29b06819ab4180f4ac0cc471282e759c80ecbb11851002b3a6d8a6304d11c00048330cc0003cae0f4001142327c3c000280729b06aad062b311c4a0f0510f45212d99, 0x680004c7f06400056b3ab69b06019068280703c14454154566bdae0f41800015aceada6cab2b4327544a6298b14856000120c83200013154550006d1d4550001303c81150000541c0f028a6c1aab418, 0x1384e0006d3105800015acc54ab41c15c520e58915c000543c072b314e9b066ad6284d0e99d6645115c00114b414400056b314e9b06454ab43d068ac0cdad0703c6299d13428000230483007000114a2, 0x1282e15da17245b1580004c5b16c001b47316c00062b3a6cbd2edb415c00056b3a6cab2b5ac15800056b3ab69b150191542815dae2acad159ad1604e169d96244a0a0000480f0d45a000121384e0006d, 0x10800056ada6c1a0cc4766c5d17800114131a45d0001210c4300028ab5886303917000054180a2b3ab45615dac0d1886303915c0005428acead2b0316c1880d057000120d034000120c4310001815a9b, 0x10040000150f01caceada6d880e43a6759b09c5e000131705c0006d1d05c0001303c8015c00114131a84700015062b3ab69b0a0570703c1704b10c4d0d05e6a0422f0476945d0c59c624480a00004842, 0xace9b17cad6bc4000015ab42815c18acc5e158400d05f621ad0c4310000f2bc5f0001517856061ac100316204000015ab42811c18acc1c178341005e00015ab42815c18acc4b10d89100316944000012, 0x6d13c40000120c4310006d14031000452cc2800015062b3ab69b0a04715c5c0c41914c551001c0f05e1484b6741800015ab4401585a0f5d91784a10000a6d8962c3a178000569b6b5af2ac5600015, 0xe8001b4c30e40009025142b3ab69b0dc390e8560a9ef0e011671ee09c370004f09d9d7b83615800aceada6c281444f1400013df01019b1482d671f20a44f000100c59b13440675f10a44f0001210040, 0x60370b825092b3ab5e07c83a044307883f124001140f2903f000120c030000230c0490fdcc0c00003cbe0e80009424aceada6c500dc391604e0e8290a9f2664360dc006683a0e0277c43a0019a6644b, 0xa6c490a050139c80e4587c0280004528050000180dc2e09424aceada6c4909c4e77839161f012400060370b825ab69b2ecbc7a44e00015060370b825092b3ab449040587bdde0fcbc0c1eb0984900015, 0x8ae312400b7ee00e4009b66b9a8e20dc009ce729d4eb0a000a380d03400056ad06024094370b81c0a02a1441a0e5ca040587bc18002ad0a0510a8180dc2e0943a2f1e80e400054180dc1c0b825092ad, 0x763001a3e3a4060020f828ee3723601800074068b405b4ad3082d5b5c050001d804490000d038280e40008e9ba74280dc09a7edda82dea8439b86e21244e142689a4e10a000076051400034ea213800, 0x87a273b4500001d3880537a0d874d783c06140200800015858bac200800007614390d47e0580005192056000e43522e14400076ea3484e34659b98dd14050000f33be37332308f8e914000b9ee813800, 0x8345e18067158fe1a0690800007654878221a4003b4db9906800067348d139a4d19c00344d297467002308d8e53ca3e180000760a868fc3e6307e8cc158d2934e635a3117800140229525e3b4560001d, 0xae46f3da2eae87100234b246f0029bb16c8b1ac71b80007420801fc0161a828e73e60d1405e088e19b29bab6b3af2bda3ebfa42c0a4ac2a4ec31acedb1234014008f2941ac00074053882086a0a35e12, 0x89cf01d000076007f0740887389e0e3e4f088e0d390730001d801fc1c6041cad71ce27908f93c223834e41d000074ed3da0d88ce73e60f1cc00b48721c800b4ed51c800aeebc1c471002adad06eadab7, 0x1d3747138668b5c7202c0c02809a3e90a4a931acda80aeb0164234e9590296a5c2035a0f3e4fe3c25a97ccd346591cc008323f33820000207f200014731d022b5c711ca040140007609864e43da0d, 0x1c405b5c728080986a0a39cfc3e4d68c0cd9064d158d10240007471b5c7202c0c02809a3e90a4a931ace180aeb9a005374733b4f61d20f35a0c8fe6e080cc3ae4c924d3024003e4fe96a36334d196474, 0x240a3740c1cc74024000747483e143e4e488c740001d39e23390f6908740001d3866e358d983e6f3f8da7fa3687e56330730001d3c2273b4f69380c0001d86a0a39cfc3e6307e8503364102800074e1, 0x1d630924fb34e23930208a2243d4750001d334d27ea1500cfb34c2088e4696cf51d400a6eadacebcad29c1bab6a7acaadea0ae6a1aeaa2b36cc1d00081a393340c001fe8d8cd02800014719b26d38668, 0x74098cc053840a3fad183e273ac0cb3c749b4023ca3e82ccd1d400074053840c83cd60287538002376209263e34cf193211914ce00800074cd34a0b008033ccf195e45338020000c9d8751d40007627, 0xaf6bfb02c2b0c6e1bed183c763ac7481e2e8e8788a0ce91a60346498f8e33725c868fb1e4003b0f59dc780029baf2b3ab6bdafec0b0ac31b86f0140a030fe1d2d11d87700076b3acf1d800b12d01d800, 0xae6a1a4c6b3b4771e4fe1e8eb82aa9850dc1f6baa8ea8a96a71d4000761481e2e8e8781ee61940ce3ee17890e31f400334d286e293ecce91a5b38c7b00210910cd1e800076b3af2ada6e8fa4292a4c6b, 0x2633014fe0287a384d598e6c82aa98529bab6b3af2b4a70dc3c28f1bab6a7a901beb7a8292ae6a1a4c6b1f6baa8ea8a96a71e400074098cc051d6639b29bab6b3af2b4a728f1bab6a7a901beb7a8292, 0x3b4da008739bcdd34e1a88216928e533a3095c671cc000747989e0fb4409384d598e6ca6eadacebcaf68fafe90b0292b0a93b0c6b1d8ed1d2078ba3a1e22833a46980d19263e38cdc9721a3ec7d0001d, 0x374d31ac20900da1d4000760f3acea9d28ea3e901ced71ca26b44098cc05b3c749b26280a92336938c06b394ed86a6e374750001d02633014751e60f89c7d030779b2629b4d69d28ea3e90a4692a4c6b, 0x14eb3aa74a3a8fa40758ba348e668334d2acdfa00477a4a931aced1e26e980dd33a3a1d40093e3d394770001d83ceb3aa74a3a8fa4073b5c7289aeb026331d642b265e34a303961a8886ea4a6c9b693, 0x166c9b602358cd9263e34e4c080f1846453387e0001d83c79898058ba348e668334d2a6eadace0b0068f3ca90a4a931ac78980ce8e8d6082453c47d000050287a354790001d1ced71ca2683eeb02633, 0xa3c6eafe901bec0a4ac2a4ec31ac763b4748ba3a1e07d334d200660338750006b356498fa9537296a6a98a647d0001d1ced71ca2683ed1bac098cc751f47eacc6e1becf1d075000098cc791ced71caeb, 0x7ecfb3a20c21cef86a4f07ae70780021c88862e434087001f983cd5220003acd83a60f7f2e434087001ff8dcce1fc00074cd348019207b1f80007473b5c72bac098cc05b460f898753866ca6eadacebd, 0xa96a70780007405026331ceebb5c721d4fe028793860aaa61398e6c370f0a3a8facebcad29ca406eada9ea486fadea0a4eb9a846b07abaa8aa3aa2a5a9c090022e8e8781fa619407f3381e0780091236, 0x9b2b3af2ada6e8fa4292a4c6b828ef1b86f3f62c1d61c98cce1e261960ec1d400334d286e4b3f0e396c780001d8b20a3bcfd1e8f81cccd3487e004f533a5b1d400940e808261960ec1cc00aeaa2a8ea8, 0xa92a61cc000763a8ba6cacebcab69ba3e90a4a931ae0a3bc6e1bcfd1e8751cad781c7898cf81f8ce1ccd21ee5b3d4730001d85e2438c7e0001d1e0ce85c0338ccd892503f07800078986583b0780001d, 0x8ba39030cd34aebb5dfa82e481c8f70047892e5b38c01000ce082513a078002307e8cd1d400074098e0053866c9969bab6b3af2b4a70fda3eb6a7879a42b7a820aaa692ae6a1372931ac1e8baa8a9c73, 0x85001000203a078870780023e82ccd1ec00a6eadaceaead29cabeb6a7ab0adea0ac6b9a86b20781e0007a8ca6d8eeb33486e9224b1beca38ecb1e8001e8d2956583687a0024892cd31e8000740a828ee, 0x34a55030009c66034cd28f2583687a0001d8a2eb8922389cf51cc00074098e0051cc0a3f6651d4f70061a358ee9c07b3ac010001d014098e0731d40a3f67b9960aaa4dd3b8011e81e9b47b1e217bacd3, 0x83e381ecea3ae74a3a8fa400cbb2d7bb87288a26a4a931ac7a21e2e2200c002348e4f534a6022000bbc1e36a02960cd21c008ca5296cda34a391e8000760f8e07b3ac0c88e27b3c749b47a3d65296cda, 0x1e66c996bc078fa8ba398e887348ce96c8822400871fb3c4d6844870001d3acea39670868f13d26e1ac00074098e00183c79b44051eceb354ea3967086aac3eaabaa87303020375fb8c4ce0300007473, 0x93a5abb0d2bba3b22e49bc08c22800bc6f223000bccda99a3b22cce89ef422c003b2f322c0039249908d23d660228008b888220008ca5b1e8d28f239930d31e8000740183e1aab2abaa80c3707302638, 0x34a39220890023b9264c34c880025e982571a4ec07800074090060f8e0790306b0161aab073370f4aaeaa224d68323f0826e1e88822a763ea7b07a6d00ad71ca0233649930d300800074738e08822a23, 0xc01000ce0821c3980c0001d026380060f1e40c1ac023ccf186a653ece1358872264533a28bae2089e1e3b0020001d0240183e381e40c1ac023ecfc98e76384d63d08908228bae2089e1e3b0020001e, 0x1c87117a03024000800c39a310240007628bae2089e1e3b0020001d014098e001b460f1e4021d4e13566c9947ba6eadacebcaf46e3c4dca3ebf1be1aa42c0a4ac2a4ec31d8748ba3a1f4cd3481e032eb, 0x1cce63f276008001fcfa21e51338090001d0060f35ce20161a0080935820030f102a4191c50158020024191e4d180d114000846453380c0001d00a1a0060f35ce20147f024f102a369064714056b5c67, 0x24501d4893940200001388d63a8e602631344090001d0080183cd738805378f39ba413a875024d297a601787a968f517800398fc9d85e00239220090001d0060f35ce201402378f39ba413580a1d409, 0x28751ece51dc730800c374fa7ee313385e0001d0080183cd738805024de904751ece5078d297a6096a5b3d40900239956588ecda078000760f8681e14075224e5024000740183cd7388050085e8681e, 0x35c02024d63a87b8fa4191cde86856398d18c4020001d00a0f004e20140917850028751ece5868730800c374fa7ee31338090001d35ce29045037a1a140000760f35ce217a4191cde1585e0001d83c05, 0x7808024d73aa7001800076eb88e141f809000781fcdd020000740138aea13ae60080686a0a35c50398d69064708631180cc0180000801388de9065335c06160d1bac08964ef3747f01800074010160f, 0x800076eb8b00400c72b62d9b6adbb70cd3300700c0007402004e2014d70240a1d4fe3f4f79c21a3a8ee1ec09000060080138a4191cde3f8691a0090001d00801388050180a1d4d23f8fd3de1a3b87b, 0x11bd0140004c0f1940400015050170603916c5d009bb00c0004c630080007c490880100400074010180982a483780290653144010001d018099220a01403008013880a1d4fd3b8f71ee5a0225b92ce3, 0x21820000150501706001018390200a6180c2101d0798d07c0004c610780004c451981d000452840c000150181c6bd860240a0001308c7c024000543801c30020000480f110070001208c59018000ec48, 0x60390c821100220ec48011ce644071040004845088220000f2908664435088000541405c180e44a0b81c00c0507c40084327240500012104210001505017060010181f0fc5a081860741e6381f0000f, 0xe8496442a144566a81d1601e74c10735b92144100013160580006d1c058000232a85600015050170600d69c3a005af09009761c90404e6f1b1140510001319050000232e84e0000f244490001505017, 0x180001445e178001783b12057011916f4520918a17800054226bc096a82f61852614591780011413164590006a19190164000482f0bc000540c2118f144000542205017060010e40d100210c84169c07, 0x600d7403a73de90686100015769c41645e000452785900023144510006d308510001505017060010e40d088411445e158616a80962c521658a10400054600f03b12057011bd644241498a1840008c83, 0x344008432725a11445d009b8184590fc3d081be7481018c0008c981880008c8e1040004c23188050001505017060010e40d014221045b1740200d8f144210c85e1388d1845674c10749c02140300015, 0x84670005b10185198000541803428099d11945f2b5e17602d0a000114a3194000541405c180e4021745b18c03180410140d1202a0fda47c03a0c45c68992214640001500c6005017060011884101439, 0x1ac009e6789e8fc1a80099c691a4009a269384690000fae4680000fad867000157c5d803028000150600d041e2171a20a00b0380919c3e0bd9f038000483e0f800054180345c0c410199f11740c615cf, 0x600d041e21703102c16124856f405189b56288f0199402c000540dad467ae0681a6ba1a837a12850591243c6ba1c6e1bc70a2c990ac2c26d84058001b68a1c00004c45a246f0006da206e0001311686, 0x60011382e0345c0c4100e43d0682813c5b1002d09d8a674430d0091980e0bdc6098000480e038001b44c038000600d040397880b0e80b000150600d0383d041e20a05b1000b0b426785cb1940b00015, 0x6b84c001f1670400dc00060011380d0402c074587742c00015060011382e0345c0c4100e42b7c45d031a90bd851342161db21502c000150345c0c4100043916c401980e0bda971c0c1699c0ac000540b, 0x8800054180345c0c4100043902c2e13826058416f4220b0490a19016c400698a0ac0902c0003c9a0b0000540b060011382e0345c0c4100e4260b0070e8371740c131a60242167d850bc26000151740c, 0x161ce6783a139b50a0000540b07018004560345c0c4100e426024580a1f11740c62821699c40e84e788260005b1018a0a0000540b07018004560345c0c4100e4227c437198070f82b098000545d031a9, 0x182c109940980005418034310043902c56070260f41a0a02b0241613c271740c675aa10c360d054785a01380b0001506805215900ac0005418034260f40b070011585c0c4100e4287c45d0318a74c21, 0x16c5d00826128510a02b70404125a409800054600501706001188410140d0ec10691c00e850215a20ac000543f1699c0a0000541405c180e4021745b18c0318001188410346402df17c0380699c64dca, 0x690350004815d9c628520b0000542618c031801405c1800462104050344a0181f0ec4815c040ade20743a615a20cc2b0000f04c121142b0ac001b18e788440ac000546300c6005017060011884101439, 0x5017060390305d00c3c0940d0d4576bd8b168120004508cb2014000541405c180340301441180630982b0b03515c1262c03000150e40d6284c0cc35000150600d0b01262c2c000120d4120000f0d444, 0x5017060010e40c00c3c17425048216844e100050343b120570104c0f5d8738510e9ba6c41e08c000541405c180e40c174030f0250040d0484a0b80607da10ec5723c4c0f433215d8199940781200015, 0x480100c050343f081bf6f8622341e041c27685108c0005418004822341e034502408567c1e00015050170600100c050f0250e40d1740c04840085a1138236bc3d6b8471705075c51711b92081200015, 0x5c180e40216c1200403015b86340e098000541405c180e40216c030f001034210c82309851761c90404175dc2214230001505017060390c8210085b0480100c05179b8234260001505017060390085b, 0x170470480100c05094391285162dec100200001505017060010e40d00823098622348207820128516543110833714020001508c1405c180e40216c0103462079c20403170d95080490c0200001508c14, 0x542000c25050170600d07c236285207c000541200c3c0941405c180e40d11c50081af0c884648231482000015050170600d170030f0391683d080231003275c20000030958b07c2300015050170600d, 0x8000541405c180340207c5700c3c094390108f211a16b82e0cd8a010000540207c0412012050170600100c05035bf64c620785216808654040001500c3c0941405c180e40d0801f0c9af6b83d07c00, 0x58020000400417000040e41400003034150702e128311083372812000040340d00003060040000306c0300002a100300015050170600d0e40100c250f0050480207c3b12057010400c9ed6b8510f5d8, 0x13432084400f41a0600f04da70f03a6745309d8c78c5c04c0005414034021343203daf04c0004c0f03c0003c812018c03c0003402050240944f67427060000500305432084401282e071c90580001002, 0x405c7d82403c4607c000540305c140080d1581e1383c06c3a0c82110051161df7d9a909c10044477c81f000030541405c32084407119e1601e00003054140343208440699cd1701b0001500c020500d, 0x79d70405c739ae0fc2502c13000030541703402050201381e0bc591343208440090516b9da11c276601e00003054140c821101a172424080000501505c0200c0d04c1b0e84d0c821100560784e07dd2, 0x645d134320844006c241458c178471704e7b1e30143a185ea0fc1b000150501700c0d008130645d13432084407244e178580398711c5c13de30143a799980a41b000140341500c320844004c1b0e81f, 0x15008140340305c4d0c821100131741906c3c0784f77c471398c178090398704c000501505c0200c0d06c3c04c191744d0c821100241458c178471704e675e30a43a7a81e00002050170340305413, 0x4c02628576758b12c1f000140541703413009cd069e309c5d059f31600e679b1164576618612c1e000030544a0b81c7241b00003034150c4420cdcd058000500303415100210c81604c311083373413]
private def c_0_1 : List Nat := [0x6580e084000541b058230985a0ac0004c0d6298b15c26001ce69c3b08c000081409025081f009c210000209025061f20d8200000d0081405c03054167341a78c5d09c1e139f5091a10f01f1281e0000d, 0x6a82f15866760010000303413050170541b0581e0e82111c2a0682b08d8a09025025d70a0221581e0001404c020545d065e40e19c0943c631b00d02b0000d00c1404c170783a06c160842b1759b015ec, 0x581b0781017001174190858c12c430d0230f0056c1a30f41a139ce7943a0580004c0d66d9c0a8230000304c0d0902502d9b0a8210000d04c1700c150105c0418a090250240b1203f004010001500439, 0x41b090250240708c2708018068666a42f01c0011c5c7c818000030080d0501505c1b0241616c071684b69c1815c1a199a90bc070001404c0d00c150585b6282615c07169a706c000340305c1500814, 0x744550443a68de2094160000305413034170501616c070b81c019a102412614576185a02007000030541303402050160b45b01c31108520cda611c5762c24095f213c2701c000080d0501505c160b45b, 0x285b175d80ec10045f706c3a095a402800055f075c1a06c0004c020541400c0d05c08048060702e128072f40a0ec5715030760660e8096dc0a0001500c5a0200800015008030341c0b84a0fc3d17dcb, 0x400f00003050020540d05c191745b028072f5a30d0650585103db711c5c7b1eb0140f00003034021083a03da403c000500200c0d01cbd7603b04011691f70e816000150500200c0d01cbd1282e07016, 0x29af15d8a6b833078000500204c0d00c0a01cbd03c1e6bc571518a6dc4203c0000c17050020540f01cbd09025024167602d72de11941e00013054170ec38619aa0bc16000140345b1740f090257601b, 0xb051039d8041d706c1a0cc056581e0001400c17034020541e0645d16c0f1380a01cbd0ac38040117d04208c057b1dc11c1a195b00b0000501505c130345d16dd31642f7b42a7b1960c42b0001303415, 0x9c1800431108526cdf41500e6180f0001305c0d0540902801614200bc1a6a4010000205417034140284f11c2a069a90dc2f1486606c000500d078250905b175d806c100400004c170540d0501e16c5d, 0x28010418a07c47004000501504c0d0081700c0a01cbd0c4421483362c57151a96dc58139c50400005c0d0540f158096a857005a90cc010001400c0d0081704c072f40f1381e0902502410059d80b41b, 0xa85113c010001505013034170045d16c0f0f00a08d9b0e02a0adf1144160001505c140340204c0f1583c028010a45309d9c1484b0599b004000341505c0a11c1a631a9024160001505c130340f1583c, 0x15c040001504c0d03c010f45a028250f18b6b857058000500205413034170045f0f45a0fc0a16c5d064280943c015b065c471700e7b00f0001504c17034020500a03c3c1580116c5d0583114833671d2, 0x4001000150500d04c0205c03010560040a0582809c0f17c3d168072f4240242215c18618550f9a001c000341500c02050160045f0f43f0102402dd77642d010000540404c0d0040a0582803c5a0d58b, 0x1480f00015008040500d05c0301c0a6c01c1584f6ac2a1600b7500b00002050040540d01c550442d7c42a13df00705c6c00a0000105414008ad01c00004150500c0100005c15028011680f0105601c26, 0x54020500705c031444a11c571719b108526718b0a45b065ec78c1d164bd681eb1380b0001501c14010020340a02c471704f7641c0280003402050030280b1501914c0f0b9e1118bd02c0004c0d62d8a, 0x615df064bd68c0c000150303266c0b0000d010130284a02c10670230a8310440a0000d04c0401c02050030280b1299b108526704803c5b065e36a0bd0440003413050021484b6298c064100000d04c04, 0x50130545c15c47004050f80e0182f76dec0e85b62c38169c70280003403054010500a0f41a0cc0b1282e0700c15c5c691e00e801000010540d05c13010020500301c0a0683302c066581d0702e12866, 0x6301a10c366583e0382f7180a0000d0540705002028010f033049b01501903c0b0000d05413010020501700c010143c11c571700a65842148330498b65c5b0a5ec78c512f5ca79c4e0280005c0400c0d, 0x105c0902400034520480b02c0003414010020140a04d9c13c2a02c000042502800004240140005c0404c0d0040502c0a01808659970a80100014034020101300c1505c0702c0a004050f18a065b0, 0x10345c01c000040d11c030000b004010000705c1505009008040140a0340100c4f08c210a81a0e1f10b4660382f750010001505c1302804050030240501c020b81c01866615df064bd61dcb0d803, 0x700c0104c02025860040000817018020000103457004000080800c0000c14010020140a0344f0080001c1416c070000301407028047c007]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 1581345 477984 autsM_0 autsA_0 autsB_0 specs_0 [] 10 10 1023 63 709 45 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 477984 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,2,1,4,3,6,5],[0,2,4,1,3,6,5],[0,3,1,4,2,6,5],[0,3,4,1,2,6,5],[0,4,2,3,1,5,6],[0,4,3,2,1,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 636064) = true := by decide
private def ptags_1 : List Nat := [0x5e4710005647100c01d28b1000f18b, 0x5ea710005a8710005a671000526710, 0x5e481000564810005e2810005a2810, 0x5ea810005a8810005a681000526810, 0x5a691000526910005e491000564910, 0x526d1000526a10005ea910005a8910, 0x454618005a9310005eb21000527010, 0x564618005e2618005a26180045a618, 0x5a8618005a661800526618005e4618, 0x5a28180045a81800454818005ea618, 0x526818005e481800564818005e2818, 0x45a91800454918005ea818005a8818, 0x564918005e2918005a29180045c918, 0x5a8918005a691800526918005e4918, 0x526a1800564a1800456a18005ea918, 0x564e1800526d1800564d1800564c18, 0x5a9318005eb2180052701800565018, 0x5e452000564520005e2520005a2520, 0x5ea520005a8520005a652000526520, 0x45c7200045a7200045672000454720, 0x45a920005e4720005e2720005a2720, 0x5e492000564920005e2920005a2920, 0x5ea920005a8920005a692000526920, 0x5a2c20005a2b20005a2a2000456a20, 0x5a2628005eb220005a2e20005a2d20, 0x526628005e462800564628005e2628, 0x5a2828005ea628005a8628005a6628, 0x526828005e482800564828005e2828, 0x564a28005ea828005a8828005a6828, 0x56502800564e2800564d2800564c28, 0x45a73000456730005a9328005eb228, 0x564730005e2730005a27300045c730, 0x5a8730005a673000526730005e4730, 0x45ac30005a2b30005a2a30005ea730, 0x5eb230005a2e30005a2d30005a2c30, 0x5e2c38005e2b38005e2a38005a9330, 0x5a9338005eb238005e2e38005e2d38, 0x5e2b40005a2b40005e2a40005a2a40, 0x5e2d40005a2d40005e2c40005a2c40, 0x5a9340005eb240005e2e40005a2e40, 0x5e2c480045ac48005e2b48005e2a48, 0x5a9348005eb248005e2e48005e2d48, 0x526b5000564b50005e2b50005a2b50, 0x5eb250005eaf5000526f50005eab50, 0x565058005e3058005a3058005a9350, 0x5e2d60005a2d60005eb258005a9058, 0x5a3060005a6d60005e4d6000564d60, 0x5a9360005eb260005a706000565060, 0x5eb268005a6f6800564f68005a2f68, 0x5a3070005e2f70005a2f70005a9368, 0x5eb270005a707000565070005e3070, 0x8906201005a9380005eb280005a9370, 0xb1062010a1062010990620109106201, 0xb9462010b146201089462010b906201, 0xac462010a44620109c4620109446201, 0xb5462010bd062010bcc62010b486201, 0xb9882010b188201089882010bd86201, 0xb5482010bd082010bcc82010b488201, 0xa44a20109c4a2010944a2010bd88201, 0xb54a2010bcca2010b48a2010ac4a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd0c2010bccc2010b48c2010ac4c201, 0xace22010a4a220109ca22010b54c201, 0xbd083010bcc83010b4883010ad22201, 0xa1ca301099ca3010bd883010b548301, 0xbcca3010b48a3010b9ca3010b1ca301, 0x944e3010bd8a3010b54a3010bd0a301, 0xacce3010b48e30109c8e3010ac4e301, 0xb54e3010bd0e3010ad0e3010bcce301, 0xace23010a4a230109ca23010bd8e301, 0xaa0c4010a20c40109a0c4010ad22301, 0xbccc4010b48c4010ba0c4010b20c401, 0xbcd04010b4904010b54c4010bd0c401, 0x8a4e5010bd904010b5504010bd10401, 0xaa4e5010a24e50109a4e5010924e501, 0xb54e5010bd0e5010ba4e5010b24e501, 0xa45250109c52501094525010bd8e501, 0xbd125010bcd25010b4925010ac52501, 0xa4a250109ca25010bd925010b552501, 0x925060108a506010ad225010ace2501, 0xb2506010aa506010a25060109a50601, 0xa45060109c50601094506010ba50601, 0xb5506010bd106010bcd06010b490601, 0xa45260109c52601094526010bd90601, 0xbd126010bcd26010b4926010ac52601, 0xa4a260109ca26010bd926010b552601, 0x925070108a507010ad226010ace2601, 0xba507010b2507010aa507010a250701, 0xad107010bcd07010acd07010b490701, 0xb4927010bd907010b5507010bd10701, 0xbd927010bd127010bcd27010acd2701, 0xad227010ace27010a4a270109ca2701, 0xbd128010bcd28010b4928010a492801, 0xa4a280109ca28010bd928010b552801, 0xa4a290109ca29010ad228010ace2801, 0xb4143110b3543110ad229010ace2901, 0xbb9a5190bb985190bc145190bb56419, 0x62d062106a90621062906210b356719, 0x735062107310621072d062106ad0621, 0xbb566210bb166210bb546210bb14621, 0x629283906a92831062928310bb9a621, 0x7352839072d283906ad283906a92839, 0x3a1020b3969390b3549390b314939, 0x641020005b9020004390200062102, 0x621820003a1820006e10200065902, 0x6b182000631820003b1820006a182, 0x43a020006e1820006598200064182, 0x43b020006e20200065a0200064202, 0x4c3820006e30200065b0200064302, 0x6a10a0006210a0004a10a00054382, 0x6c90a0006410a0006290a0003a90a, 0x6a18a0006218a0006e10a0006590a, 0x6598a0006d18a0006c98a0006418a, 0x6e20a00065a0a0006ca0a0006e18a, 0x4c38a0006e28a0006ca8a0005ca8a, 0x5cb920004c39200065a920005cb8a, 0x5439a0004c39a0006d31a0005d392, 0x543a20004c3a20005d39a0005cb9a, 0x4c3aa0006e32a0005d3a20005cba2, 0x4c3b20005d3aa0005cbaa000543aa, 0x40005d3b20005cbb2000543b2, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0x12400000114000000c4000000b4, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1d4000001c4000001ac000001a4, 0x33400000204000001f4000001dc, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x69c000006840000067c00000674, 0x6e4000006d4000006c4000006bc, 0x7240000071c0000070c000006fc, 0x7ac000007940000078400000774, 0x80c000007f4000007e4000007cc, 0x89c00000894000008340000082c, 0x9a400000994000008b4000008a4, 0xac400000abc00000ab4000009ac, 0xbc400000bb400000aec00000adc, 0xce400000cdc00000cd400000bcc, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0x101c0000100400000ff400000efc, 0x111c000011140000110400001024, 0x1174000011540000114400001124, 0x122400001214000011940000118c, 0x133c0000132c000013240000122c, 0x187c000018740000165400001434, 0x188c]
private def c_1_0 : List Nat := [0x572680013b4f0ea1e8124da67000ed994164e6660013d4f87a99400795e6990009882045917112630011946044988003ecfd06a61002602516f5b480980005c16e20260001575608d97c005655a2365e, 0x874f338a5e97e601448c89ce4479209841b352638a2640a5e77955379813210244ad001253b4f4664ac005515304de6001e4795e6355020a14449c1e79e6699c7941a683c8665655a235e5000040480c, 0x148f31448c9ac942126c9a4569ac005516a04e6c0021d89e5e97cf306cd498e282326a0a54a5940d9ac008762797a5f98e283cc8c38913090f49a5e6159e59a800874f4542699a400874f353c139a400, 0xfa3f01a9ac0057e1d3894497a5f98051232273cd2b14a6b3ecf43f4849b57654d2e5ac46358ec8a0291aa6a44cd70d8064452b0026d5c80b5d5261726d000a71617548c0b9b400874e297a5f9812b, 0x2021d38a601448c89c94210f401cd498e28991e74a852440233ce6c1595053c1353c0023103445100a54552d630e4704b13c1991000263230e4479219ac297955404d6a4a953010233a8ff198494f92a, 0x14457d4f97a5f202602321d38a27149505d9544b96a118d68a029441130d9100021d3d15f3894497a5f98051159505a4133e8fc9b97202d754985c5400029c585792302e6e001695eca75a40097a5f, 0x4480006cd4091130a5635940d480008748d3ce5e97c8c38a273911e4826106cd409263412289902979d1340004124ea4f4664100057e1d3894497a5f98051232273d1103926b06cd498e289912a79d10, 0x441041488d3cc8089cd68a1203ecec3f6614492a0a4d84442c0b0005042c5915d02c730d9724b16a29c2c001625040b1cc365c92c5aca75040058d650b07040d2a0008c37d120a545158399b92c4c866, 0xa5454794a59433036693ecfd98424449100014457d4f97a5f2021d38a6014510234f3410520b1e711a644bd064ba631a85635d6906cfb3f4db9b92a5c97c0ac364582c0021d3895f5125e97e601454f, 0x11a6b35a280a4de08c363511301d040015f874e25125e97e601448c89d4f0b0833cc06352638a110148e44790498429799e50b000874e25125e97d5f980510b0833cc0635263991e789e2853c802326a, 0x5112b234f457c830b0e297a5f9805189c52410564fc703501b3e8fc9b42c0008d2326308e2940d1143a2a0a43558d4b4a4701993e1c000874e257d4497a5f980524ac8d3d0831448c89d764ba6c5a954, 0x7d88307a2f8e236341760cd0b158654782c0006d0a50b340007d1f520c00790d01c00057d448762738a5e97c8c980514ac83234f40b0e4479219ac1b3526308e289902940cff79c494f13e1982c0021d, 0x1f381633078643410e0010e8122b4110400070411f881e06439f720df643800078700b0644147e8ba2f155271185642d4507d0e0007e59c521fd1e410005115f0b07e8ae2e7e07081e068e8647de39, 0x119314ac00438708581e442068460784c7e82214416098566582c55834d4839124a8521592e1e4ea84110001203901f4a800790550c902480009ae6106d120001e43870191053407e56e328ba308c510, 0x3926b985125054452c9f0312c3b9fd154e53a047190005042c584043b94a7f455394e811d4b001785dc0d528000400859944000f04c008504001946d3926b985124b0101ccf04bc005e57a0352c00052, 0x3c10614544534008cc0a52c001911d0b0701563c8290e441f88f5f720df6440001914d474511fd67440001c2064a2098210e002048ec55410000b10443870440d620c647d9f77e1f91f9fb4ad2f4c47f, 0x985124b05527c108f20a5254a3e50e1146d35d4d98c298f506144045852c000645311d0b0709ae61448554b23c8290e1146d35d4f0314998c298f506144045852c0011d3d94d53c0035cee98c660a63d, 0x1b6644152b362623902e0954c440004121d8f0e28f5287f0837e9f67dd040013f7f5040002c1911d41070440554b23c8290e4bdf88f5f720df6190001c0451452b4bce44c47f4bc001911d0b14b1c26b, 0xb055410514fd10844d684e640a6144b0d8356157b6177ba188661b4bc791bc48994ed4c1617bc03344d1000ea8712f0023b4a20682209829e97ad2c001e77a1ea4a0001921d3882c155041453f79c45, 0x53e63031490300034464874e20b055410514fe1e844d684c2987e14882158861788a1888e198921b8952f4414a419443d4ed1994a00064874791be653b530584102014c52800874f28991000064874e2, 0x1921d3882c1553f410510325e97cd1844d684c298521585e188661b4bc66994ed4c0805846f418d85100c0021d389e71166441663344001921d3882c155041453f8f0d14494a79c451b66441531510f5, 0x97c80874d689e280a42c0c92042c481bd23510001900c4765e97c80874d689e280a42c3aa104c0324810b41c204fd0a4fc0003073131264fc00874e281a07822098320f83530002651993b4f07a20000, 0xb926000640311d97e5e8762735a280a53f198ed51135524d89ae614481a040e5498575ed7c04c57000640311d97a5f4fc6651135874ed2306f48c483926b98410498575ed7c04d490013f1900c4765e, 0x3882c4752797a5f231451585729d7b5f0a8474005f57e2a05700064874e20311d97a5f2305779e6498cd4448e4118d84986348cfe0ac0c000648740c4765e97ce215de79926335112230e4118d849901, 0x145671485b5f0a7035245cc5a0300016c0c0b064874e24745515d7c29d7448c113f0fd0340d00064874e20b11d155040305159c5215c5b2a1255eca75cd23044fc3f40d16c003e8fb035230000c1921d, 0x168d69880d474dc434035b56e2510d0002c3e8fb06d1d0000c16c9f1909f0000c5dd78280640017a5e4a016c000b07016800031f3812058cc090a00d0b000350d71140d0002c1921d3880c4745541057, 0x302c1689f3586c989194600d41512434514042b170565f57e0d82b0000c27c6d3606c3902e48c350ac2b0000c1682c27c6d1b00d42d120ace4500210ac004050a3f90711d23000250b83950c2e0002c, 0x21d8ac7f430001691745844149274305514cfe14c000b05a81e068b9048bdf820df77d9270000c27c6c1b53a0b8000b05a27c293582b10c390b9174584403512390564997d0d82b0017c5f8a749800, 0xac001682c3584345d161100d448533902550d595682214c000310c1c07f8b9f881e061963a7de397d88307e2f8e0d84fe36448d71b1430000c1c2640a2288da278e07f8e62c4a22d4fc004a23a7b128, 0xcce04517c00cfa3ec13530002a0555f14b0005a148565814a0000c0a11745844524005ed7d29d440009f0ac530005a0b00c0a4d61b06d0ac2e4b853989194600d4151243451149233902150d5756022, 0x38d4d0002c0305a530283586c29d2d2a14b5f0e31591e3a41653543195313a4000b0f597c8c534000b05a29c0d3520652e0714568531151491e2054354a5f530001682c29cd452c0d81a071456835839, 0xaa358dc1e1583353d1e3548c058f93a400548e31554f002620a917458440a8000302c1694c0a262358830e5f67dce95354f97a5f98ce90005a0b0a738d4b1455241260158f53541653c00169f81f851, 0x4790257c390850a4055247c1411e033ea028055f000d98015f0000c0b05a541120a0d698839360d51195b0000c0b05b1914c540005301b3e8fc02d4c000fb3f40b530000b00c168a7530e98d23616c64, 0x120513f9ef4c8001682c3a55b5411257d61360d51185643a0a57c000b00c168390cc1f8f20a47a3d438461485c1b13140451584000305a0b0e956d5029cd620c6c7d9057ddf87e4511f9fb7f5fe159ff, 0x448a70e403019634c852478e7491401654c5f1620cc8536d18564224900057140205400016f5b4934c8005a11400c030002c168d835446158d64c904991ee4b1ed4b0000b05a81a07360d5158524c915, 0x15803410030002c168a73a5125415b57d2c490fc0e51d1585c5f1012a05100c030002c3cd12478e639c595f033465180895a5608c398000b00c4492539c0f39c000305a0b0e906cfd57cf4038144755b, 0x9921e89de787e2881a11881490ae0784e214794552a14888e78562385e24862258651086c804bc66429350e43900159568e60cd174582239c005440329d7b398000b05a29ce94495056d5f4b039490e6, 0x5a8fa458fe41901240002c3e8fb04c580005a14d4547856511260e517458360e4000302c1685347945159279123c0e63e914e982a3f43a400346c9051d41642146433f8580e400914283a4001682c, 0x16e3607a37034d702e653a86e0780081606359e484612822098a05b89e0b8360e840395e00b1b8ed02c0016ca01c9774f86e0e4001682c14d1e514568f24449d265103910c351624390924465180d835, 0x50c029a0ee394470080008cff42002235544843812509008000b05a08d083fcd89866b54de62a0244e10000802000230dd5308c0097a5f98c390000c0b05a16c645401e3582a0341e0005a0302c54064, 0xc1c160514fc3f41306d741602d1ba643a428912288da278e07f8e62c4a22d0b400371170d06e0000c350d7116651c93c4e079160001680c0b09f0ac283586d418d84486c20df67dce30e54d5052d, 0x1a0e900145581434307081d04819e7990a055d5897d522a1743654f39400030143680f088db3640050c8c205595696d5b8822800003160514700b4113e8fb04c1b5d0581fce94fe440b400366620d07f, 0x1c0e514940448ed530d547021411e71b2644e8d92a1743b400030703582843c513f8474f53e1a1040000c50d0c16d4c57146204ed0000c5156050d0c1c14e55d5897d4f548a80517403cd9991e73acec, 0x51980ed0021d3888c978e352ce52056c4b85119e074da06114e90015c4a5681bc514b8a03940051560430700b543394e923081978ed38c515a0a81557c0b400031453a5602052919d432315a5650c, 0x390e25508d3cc0e51ced8188081d2d148845ac840000c1b0464e8ed0021d2a014550f3234e90021d388e9344a852d7c38cd49783298c320000c8762755a5e344d498e280a0d10021d388ed3452d200d1, 0x8751238a5e230e43a4840388d3d01b03d4846ced166063588034a070a52d0d85201d13038000325e230e92121d448e4388f304c0e51d1a3b459818d6200d381c294b436148064440e0000c875129788c, 0x1640035829360d519c4c4da65164000321d4489f2a0143cc0f575425c436358da1b0370890536c070d800874f33889f9902979cd83ac6f1a13c0d8000321d050f34489f03cf436429378df0880f0000c, 0x472077b4477b9ef038000309f0a0293846f000d61fc0d164000b4328740e5588c3d4113e8fb06c0e0021d3889f0c9120383655859394815b12e1446d81e060c80027d5623059488590000c1646c1b53a, 0x321d3889f818d681c280a4d435c581545199480575424d1153d5592084b1e8520453b40d0016459000f21995956822164000302d0ca1d3889f038d1230f504459990281bde77a4dd35c10818ea7ae65, 0xc86d818d681c280a52a820de14a094556b82c07834df83a10120673f9543dc01004004b9383bd43550f71a0320002d8743203859050fa3f01103800038a80b432874e2165e7036640de624583416400, 0x27c70858070346d0dc289892e4e11620d430d0437d95452d087dce37e02416452124ff090004004641852164000307081a1135a0784c28850d48545501c00030a80382d27c09448141c0fa3f01152d7c, 0x8511282615360d582c528356c8387e558673aa10004000300a1c09f0a06f034d435e6b986069941381c58145425b1435586a4f1381e4590009f7cc0a1bc0a0000e0b49f004247cc0a1bc010000c2a02d, 0x46a1646f35cf297e65069561acf51a8001c20681d12354525b00e3ca5f548113f0fd06c6a0007081a07146088260a82c7e8351f838483aa10038000b49f038010ba0581a113587085a0784c2916608, 0xb49f0a4281c0014b90b36138149121e872408244214212d57089001a8000302d27c290a0700042e81a071a92e4e8d814a6b9851240813164584e1575615d1e84b0150340022160000302d0b89f0a428, 0x3e8fc0c8110d8320000c0b49f0a0581b0d016000030580b49f0a4281c00181a071a86f44814354fa3f052045150d80e160000307081a071a8580b49f0a001090d435cf2156654c0798406f0000c160a8, 0x3fd0854c8d551210e049424020000c0b49f09009028090000c0042d27c70160d61b06d0b8320900d3c4f297c379ae610681b0d02400116370340d00006d4f5ed7c04c1b0002d160d60b8a827c6d44814, 0xa0d61b5063606c148021452d1540a15c095ec13008000b07f044341b84404c000b2619ad2604d7b5f4a7028001680c0b09f0ac283586d3611220df67dd061b0e30e54d50d2d008e8040085781608c09, 0x2497a5f230240000c078051f82808c240001f50d1508c000b00c1681e358831b1f67ddf81f9054ac024794319531014000302c27c2b0a0d61b4d841a6b984024c8055b97024c020000c0b05a27c2b, 0x47c320005a18e640d1e755d580d8479950a0dc004ed3c1a0360011e3541f0d0000b00c169013511d540d620d194606c7d905429f74342447c4780e028042d0b9fb7e43200157560220b8007f5fe7fc2d, 0x35d1d1b8001695756058991e70d8474f93d1a06a0011745822160004052209449001322516e5c0930e0000b05a44837034d48185181c370002c448dd43c040dc000b0d45402b4482110d010c81f0de5f, 0x85c3619c6f0ccd5481129981a19836000f6199553e416198000b06f3ad370255501c141bc000b0684e0ec1bc070546f0000c4e9551c4015cc6f0005a0b00c89e280a26479cf5544e6005734cd7b1c411, 0x305a35150476000b42b358831b1f6415237dc380956039df87edf90e000168370e052144e4354d43f943091500ac491a8362311745959568220e0001682c4788c3d55a56627092648a1e71ba1a86618, 0x9901f9161e79e1f8822188a23892254408c1b8440002c358389884345d16110380005a0d4321444541438000323f8381a81f404490965e0c8001682c18cd45402b44838990341a9e70da2d8b06a0002c, 0x8443465180b8110005a0b0110e0d620df67ddf80d48c095194602e094001682c1103514e6407c3379d608193f81c320914a144550d8f25481109485450110002c3d555044110005a0b03514e4449c38, 0x82856014000302c1681e014281b032035054487e49c34118563614507c050000c27c6c0a0d00c8000b05a030d61b00d16c640a82a00011168d835446094000b05a0d411358830e1f67ddf80955956858, 0x148365655a45d16088160002c168164b94528143090520d8e33582a0353a15457004135ec010005a014e30585515c0329d7b058003e55500c1629cf13617b0a833058000b05a9780581a07820248251e, 0x82a978f5068f63b80119c010005a0302c005125411d360160141f4785649ce6828524386c4c4514885c15d55004000b05a0860039c1f358837d9f70b5f87e5fb07c000b05a005123612e514a050c21, 0x418793a8130000116a64014000b05a358254480d00801479451580a004000b0113580150c65418010002c168d6095120a80d9866b00439230e33c81b06813048f01ad3a15457004001682c358254480d, 0x1a0b00d8241a0001a1681b8201a0001a16a0706c000342c8181a0005a0582c0940d4480d00013030010a016000010145a030110b2348d89f542358de3807a3938d281560681d4a1451e4b5439940b, 0x145024044c9950a07c000b05a148d54091202051020000b05a36106448083505107c0038114020080000c27c2b1b06d42c1e0005a0582c0441b0680d35112361021491d52960829305121000c794d403, 0xb8220815a018000141306c5a058110342c4f53e995023511d448d87a5eb7b5ee08448841301580302539050a803cf35086802400059ef3f8210000c27c1f0a26207c000b05a27c2b07a0681c1f02115, 0x4c0d058d4448d800c1f409e97aded7b82118c480193b4f0731e91c41c2055d581a0030000504c1b1680d058110b1023511d448d87a5eb7b5ee0844884130158524540307e6541c095a89401913378f3, 0x1680d351024491d148d8454038280e1fa0b15a0d83a101e4674f93d558061a0f85501500c000342c0681b16816045021491500c7e82856351123600e4760b8360e84067559533dc14018000b0110141b, 0x1b04ded08800035eb08400034057a405000150240308020000114250012c200001406c5a148150000605811454140000e1e40f0000903665038000181641409000031681b14406000110582c0681b, 0x88240b42e0d0357c8380d839470100140009410040000b0f50e40006c01054360d80003409200380002a7c4350000e11c340002a7c02e0002a7bc2d00025050160dc2a00015044d50940004c1b7b824, 0x48045a0040002c27c2b361120081e85807419433590b165564dd531a41e000250b42d0005a479451580a0b4000b0130880d01c24000250b1120880001801058230840006a0a068000b2160400001421, 0x16803178360024a94cb80d400965b40d000958b10cc0096e5c974ab0b8000482e0cc12000030244a0cc00045080b800044153fc120000e088251980b00009030060880d01004002053580b0a03338506, 0x270a5110450009f260a2658440001406c8f10c0004c980e00003c0506810090210b41e0100b6f8bf6ec2e680330d2530d43621838714430d80000c130e4430005a0306126c8a61c390000c04c950e000, 0x6944c2a84c000340cda5121ac680491284b13000038080a8111e4bf1d43d60c4b000080a84012800050110581b020080000e1dc490025b2c048001d7760cd11c00765da334460001b05045244450009f, 0x2883810dbd6e9b71144c14853319a5710482a8340cc556a45700256154ae771de30855001dd77cc2154001680c04c032286126c5314c000305a2746222d8c14c000501b04ca62489e65c520004611ccc, 0x194000cc5b681b369d9d1605c18c552e4c6685db738af19000755d631463001d3750c5170009665a120b16cc5b0005a030589509d1888b954602249962c59001a394c580000f06810090210b41e0100b, 0x842d0780402c5819465002461a034958671a400731cd2d868000056f43615c5700057919cd0d25619c5700257960ac19c006dc0f0401a084240b41e0100b15c58194570000304e53698590d0b332064, 0xe052118473306a0006910c05068210b40f079b719445288381a84c0d0522a9a51300015cb66ecbf0cda22b46910dba6dc0f0141a040240842d0780402c4513053319c16a8551a8001a40f0141a04024, 0x4c961b000715ba9583319da17085730caf1adde160c11ac002bdde724c72b5c01ac00729cb30c57000576dc0f014210b41e0686910c651144c1a9a52a8ad0d1a10cc4c0006910c0f014210b41e068a2, 0x3c0506810090210b41e0100b701c50d9a811c533246b0d80094da61ac0011847330470004c0d9be03c050842d0781a1ac349286c1b4a11b8a41bd940d80006c142406f000132686e0001406c8e1b400, 0x90210b41e0100b6ddba131be0d86d0d4c60d0331b8b814e4b6e5a7934c893a4f942511bda97042e0b8000d46f2ea521bc002e0ba6786f0006b321a7170633106e0006c2e0581b4009299c1b000131b7, 0x240aa688300005a94e4650c516acaa239c517c871bd9a0c0546046f0005a13c7c6406f0005a94e4a50c5627c35270a524593654881348e635a21804c0005a0b2077e2067dc327d8830d80003c0506810, 0x6148f1ec4e6f98f1801c0009a29192130000305a94e4627c280a51513027271c52a88f6398513c270005a61d931504c0000c16a5392a4627c280a451454561306f1849b2dc8a61d931744d28c3066581, 0x27e619ade278ccf06442076596d24a2dc602648969c5e21895618260002c44a619ae560cc176001d0001c0d2560f01c0000c1689f0a0291451550c5691a4a94c2f0981c0e8302a45e0e4272201d1f04c, 0xa6596d2460a1a46fca90a0000bc280a000118ca75dd83342f0000c16a5619c332dc892646069da42f027781e20a046329d7760cd0a4000305a22c9d1898b0a00032cbe6d8270002c1680c1ad12008d4, 0x17886254602648961802000010b0111acd844a1627c3201d0607a6899c0242e65198d40dc1f33828928302f59e73c5b0e4be0a00096c74121e0788ce1e04160839001d0744c00c0001680c2dc6026489, 0x1b050910280000c1301c070005a0324a94cb718099224bc69c5e2189561807000110b0011680c0783636112008d402a1627c3201d069a26742e651981c9866b09828781e133c191081d965b46c64a, 0x6810090210b41e0100b08012008070d01d1b03314c2769c270002a0382709c009286c0d0c809a5619c27788280c19e2f4270009f0ac1f1e65b0e43b0a000321e0784cf0980000c130a41d0001327019, 0x1c34028a50641d1b027050291a4320a400110430c8006e1c00d4340cda4675af120292e05c311d5758c50a4000c19e2fc290000f014210b41e068a6050286601400013278280001b05092050000140f, 0x585a06c1508c501f591054000c1c22edbc73cbf0d80016803184350000503c1a040240842d0780402c200480201c340cc29160320a4001b9a417063310320000503c1a040240842d0780402c2004802, 0x9c6c0c1a4228350d8692cc38288436a052120156b4230181f0acad12dc712406000010c42b0002a0381f07c000d0331e41f27c2b6b99f1dc402fc750f58307c000199b01800680b79299e08c0001801, 0x3808950580a4692cc3828843955a8148bc121b16b4152b5c71244a044080001161011001ae6c8ca054000a8080f8080000e1d80e0002e0a40503c1a040240842d0780402c200480201c34958670cc1d, 0x304c0e0380094c5903800018580b8290140f06810090210b41e0100b08012008070d25619c336905c18c55021c8708c715c08000060140f06810090210b41e0100b0b8200480201c340cda418c5c, 0x1ac34324c8959a7190670d80e926479200e0005a00c620440000c0106c1c004000cc34918a90200003c120141a040240842d0780402c200b80201c349583319c29018580200e3206591da70da4892406, 0xfd7f05c000942c9ac25000250b26108c000180f0141a040240842d0780402c1b0701f000031685f21d8a070000301325c1b001c3054b505400749e333815001c011c0f0141a040240842d0780402e53, 0x19c15719e232c0a001cc734b405400030132740e0000603c050842d0781a040240100b08012005c011c2822c11038536ada7120c80981507e460d1b505867708010002208c250581705800958170cc18, 0x842d1a4381940f068100901e0100b22835028140540000c5a17c87624140000c04c9b028000040a1b4476e0010000103c0506810090210b41e0100b0c80e22c11028a50645307c1469e46320260d256, 0x228350281400c000301300c5a1809917c0e00c0021c896200e000060200f0141a040240842d0780402c011a4651a83810c45694482a81569c160388b0441c004002c9b00bde278ccf058000180800405, 0x1008020000d4f0020000f080050401a084240b41e0100b04806020016919d0a40201c349586700e471a2480da49074010000503c1a040240842d0780402c0602001674120800201da406c0392e4c, 0x80100c01000091e8030000100c010000d4ec03]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 746529 636064 autsM_0 autsA_1 autsB_1 specs_1 [] 10 10 1023 63 513 46 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 636064 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 255920) = true := by decide
private def ptags_2 : List Nat := [0x5e47100056471000524710005a2710, 0x5a8710005e67100056671000526710, 0x56481000524810005a2810005aa710, 0x5e68100056681000526810005e4810, 0x524910005a2910005aa810005a8810, 0x56691000526910005e491000564910, 0x569210005aa910005a8910005e6910, 0x5e2618005a2618005ab41000569310, 0x526618005e46180056461800524618, 0x5aa618005a8618005e661800566618, 0x56481800524818005e2818005a2818, 0x5e68180056681800526818005e4818, 0x5e2918005a2918005aa818005a8818, 0x526918005e49180056491800524918, 0x5aa918005a8918005e691800566918, 0x5a2520005ab4180056931800569218, 0x5e45200056452000524520005e2520, 0x5aa520005a85200056652000526520, 0x56472000524720005e2720005a2720, 0x5e67200056672000526720005e4720, 0x5e2920005a2920005aa720005a8720, 0x526920005e49200056492000524920, 0x569220005aa920005a892000566920, 0x5e2628005a2628005ab42000569320, 0x526628005e46280056462800524628, 0x5aa628005a8628005e662800566628, 0x56482800524828005e2828005a2828, 0x5e68280056682800526828005e4828, 0x56932800569228005aa828005a8828, 0x524730005e2730005a2730005ab428, 0x56673000526730005e473000564730, 0x569230005aa730005a8730005e6730, 0x56933800569238005ab43000569330, 0x5ab4400056934000569240005ab438, 0x8906201005ab4480056934800569248, 0xa9062010a1062010990620109106201, 0x994620109146201089462010b106201, 0x94462010b1462010a9462010a146201, 0xb4862010ac462010a44620109c46201, 0xa9882010a1882010998820109188201, 0xbd082010b4c82010b9882010b188201, 0x9c4a2010944a2010bd882010bd48201, 0xbd0a2010b48a2010ac4a2010a44a201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xb4cc2010b48c2010ac4c2010a44c201, 0xb4883010b4e420109ca22010bd4c201, 0xbd883010bd483010bd083010b4c8301, 0xa9ca3010a1ca301099ca301091ca301, 0xb4ca3010b48a30109c8a3010b1ca301, 0x9c4e3010944e3010bd8a3010bd0a301, 0xb4ce3010b48e3010ac4e3010a44e301, 0x9ca23010bd8e3010bd4e3010bd0e301, 0xa20c40109a0c4010920c4010b4e4301, 0xb48c4010ba0c4010b20c4010aa0c401, 0xbd8c4010bd4c4010bd0c4010b4cc401, 0xbd504010bd104010b4d04010b490401, 0x9a4e5010924e5010b4e44010bd90401, 0xba4e5010b24e5010aa4e5010a24e501, 0xbd0e5010b4ce5010b48e5010ac4e501, 0xa45250109c525010bd8e5010bd4e501, 0xb4d25010b49250109c925010ac52501, 0x9ca25010bd925010bd525010bd12501, 0x9a506010925060108a506010b4e4501, 0xba506010b2506010aa506010a250601, 0xb49060109c906010ac506010a450601, 0xac526010a45260109c526010b4d0601, 0xbd126010b4d26010b49260109c92601, 0xb4e460109ca26010bd926010bd52601, 0xaa507010a25070109a5070109250701, 0xa450701094507010ba507010b250701, 0xbd107010b4d07010b4907010ac50701, 0xb4d27010a4527010bd907010bd50701, 0xb4e470109ca27010bd927010bd52701, 0x9c928010ac528010a45280109452801, 0xb4e480109ca28010bd128010b492801, 0xc000000040b4e490109ca2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xa40000009c0000009400000084, 0x114000000c4000000bc000000b4, 0x13c00000134000001240000011c, 0x17c00000174000001640000014c, 0x1b4000001ac000001a400000194, 0x334000001d4000001cc000001c4, 0x5740000056c0000056400000554, 0x5bc000005a40000059c00000594, 0x5fc000005ec000005e4000005d4, 0x8a40000089c0000089400000774, 0x9b4000009a400000994000008b4, 0x9fc000009f4000009e4000009cc, 0xa5400000a4400000a2c00000a1c, 0xa7400000a6c00000a6400000a5c, 0xabc00000ab400000aac00000a84, 0xaf400000aec00000adc00000ac4, 0xb5400000b3c00000b2400000b0c, 0xbc400000bb400000b7c00000b74, 0xce400000cdc00000cd400000bcc, 0xd1400000d0c00000cfc00000cec, 0xd7c00000d6400000d4400000d2c, 0xde400000ddc00000dd400000d84, 0xe2400000e0c00000df400000dec, 0xe6400000e5c00000e5400000e3c, 0xefc00000ef400000e7c00000e6c]
private def c_2_0 : List Nat := [0xb154ec77364d4a6164ba4c6cb9f995983f677f8a50a004614f3e0046596ca00464c66200464c260004654ea60041a12a19e00492472fa80011849978025f5046230008342216499d, 0x45001184020001128a45cb912000f0756e1e000d8782568a2001147f1f10e004321d112c430031d065805e0c00a3d269146002328d45002328a82002090080002050510410025e85, 0x83969a90612a642e8107220019f96c49f8864396daa7c442058081003f224864396f3f2d6aa2120150f06d128183e38caef203e4c4734525e589518a0400150d87966974a87c5698, 0xc65245898a7d24018d8d2ad064c5fa74c349002331348002330cef000703c8b0067f1d087d579016058c1cb5066a1f04b1b4c8391400cfe38783f193fa4e8014d293542a220a8b46, 0x45a81fc866a654593a8d1332a0049a349861a82fc0b95006602993002332b890023327860039f3f6145639354245d110545a351e9527c15329c86c2c99de5a0d621a94840629418b, 0x7f654f9103c8897b1a35a2000eb8d9bb2a0073e7f1d9ec9c4d0cfecaad8171a821e72600403f41d1b829f32a0073e7f1c5a0d64d6cb355e574079402fe34d435e4c00843cd434000, 0xc9802a27c033655045a4800ce1f58aa8003fcf2fd10472023d148b44002a2aa450007f9e5fa15cf9f1e63b219b78d85108aa4cc32392ce07e638699e526b899c65e73934796a2686, 0x51914b0f45500146de07a8c005c2eb88b800a8a48663c78e7800d6508a4138273e0c6720000fd168fa8a497eaa6b284e23214826278244e0dfc33a4c82485801b8b264255002a2a7, 0xfe8d924c3b376362c17b4342009248ceda30057565a20022d1e452c3900c9417cb0580c49a3485a1000fd7e88a8a4aa48a9854d173147aaa40280fcd26d3714e79ce092e3550d13, 0x9bcca67358b8011ed408e94003f5fe85aafe44c4f48e22796624e437684005626445c66bd20007e326b685bce217a381ea0d11303ec9681d8591ad080064d64344c7ebfd0a809fa2, 0x980a6637fbbe0a6533bb60e6b759bdcf4e00465daec004035943a55f9162f1344961c87c8586b4c3314c9e2e00a026b4c004035943a538845f24235b60f317a026a2e00980a66317, 0x51cc962a9c99855400aeabd460045e76a12404a84ffa3aed7962275fa3f4c5cafb54528651c4c8a587222000881faab4280143594232d2c5dc4d912a3b4fa608c4caa170d4b82e00, 0x97d553e8f4019cc31051acd3a64125597d9f0345614e609159aba800232a95400675acff42924765300230a6498f9240117a024a85a6a209d04b1a29da8fa1004c03f315545c015d, 0x2547e3b603950883a820c019d0ba591003458256fa150acca685d44bca47918ea5ab13d383d91121c2140151a964d5353aa4beaae7cfd595eb130ea40040a8d4b26a95b54ea847, 0x759b9031b0c0c64e9a14a0401a860b9d079fc72d901a942274848f1f89d811003191d684001852a3f1db01ca843c541080073e7f1cb6d0aadfce6078480d1bd4803264055b9c37a1, 0x6c10908004422f3b404969908275897dce3b89b9463954200117a601d01319d50b58621289a2476357f428f284006a182e7cfe396c834227cb4fd4081980e61e204008673e7f1cc1, 0x54aa2bf825b54ebd8301d50675573d5ce285acd6ab75c4411da861324411000713608a616a220008cac214019d0ba59168801a1502848ba85ac12d3d455393901c626897f200f29f, 0x58ac152a832204019d0ba59020929a874f2fa8d4aa681006742e964201916888ab58668340e3b219b01e47259c8d6181994c4e5f31990ae69fcbd401ad3f132d204008bd38a6a352, 0x418033a174b22d03404969908065b00e85444151510d67f94d065300674a6d67fc68803b7544cd6530009d625fa39d9ceea1dc4dca3135c691000ce85d2c840322e61314087ebb32, 0x230828400230a8540037176234180226e538a0400c14b824a6000ba591684032068092a169932b6a200d05454414c628389b1c76381acb82e0018c4d123b1c42d0e1250cbc80e7, 0x68bac019d29900d28144286fe890182424fe93ad900790327db110661704ac76e2ec4c8800134a8847431c019d201a502a14482424fe93c9196803e27db3102e08906502a211d088, 0x3cb618edc5e080b800c3d8ae763a3bbe8a829bd92e984a1597056ab35a6d14200232d7420050a893700178b920004c2633299cd6ff77c14deed83b9dd63000349c66f188b8007c3d, 0x99cd62ec147970a59f50178f3103e0957c453723a255b2a211ed5b003814a6a0cbdab60044bad1e5e28c4d0d586a97801446889472fc7a1bab000110d9f6f335d10013098cc8b8a0, 0x675d6bf91db0f95c8808ab800ce85d109675e997f3098cca67358ba5e300ab9dd2848f4356ed96eae5bcd64288a746c227f56c00c34690ab800436742e884b3af4d185fcc26332, 0xcad8b8009d2e2d2004612894006e2f0415b006742e884b3ad1f20502ff4d3098cca67358ba5e300ab9d0ae95b89a26b85c3ce7e210a12955a29d690b2d0e052834b8002a211ed68, 0x899e614550a2751000ce85cb8d67f9033ec129e3b212f4b645d7a62e0033a1744259d6bfd34c2633299cd62ec14bc60145c9c4be735b421298cad740d32192c36531397b495e5b98, 0x1ba62b8006b4c2313134ccab6842531a382a8b8033a172e22d2c8850b58231344baec57364cc2e931b44cab6ad003ad179d203052f2f2958ae6c9504c2e88098e7e64ffa10474b5c, 0xb43d98d06ae09614d1115a8019d0b971169644285ac1156c5e813741516261a44bae8d6a4212ad0f666d2ab92792cb8583a68c9c00a10d225b8bc303dab90a9708c74d1b50028014, 0xadc90a8033cbdb269d22170019d0b971169675a2142d608c4d121a56c5e8127592034b0134da9b8bcae3d8c6555c360445500429e66331802b90a9708874d1ae0011740592252c84, 0x29280b8002ae742f514522ca6a93391d3e5c006742e55a8d4915534594d525c23cbf508f4f80ea0cb030855110321540055a8a2916a9ce85ca69250b58121240a25e2fe4027d6349, 0x96184e2f93880250f235ab4019d0b94d2ceb2ab04ffa23b3263162b9dd141202e3fad0865e37c5488004811f9d5fe95a8867f691bae20593cb2b689038c6002ae742e5c20304a67f, 0xd2374ba0b072d8c6006f174ba0040219fc896a974b2fc8913cf6c0729915a561b1c5e26b47b08485d003f100867f226247b72990e20b35a35e43678801f880433f913123db94c8d2, 0x8983a372c3e02cd70f498895a00aeac4226980a20015dcee8916095899dca897f048e2b60303e36710000c191a388033a172e244aac1299fd2ca0d13ae40765fa3ec463442262611, 0x33ac53f56abc810b593881a4803c9909c49d229e5c8d52c21a2609005456ca8ad11484e2388033a172e244aa632fd74e2803fac5169675afd10ad581f04acc31802ba8058e762a1a, 0x2e22cc60004b99131343395808a0c1546c1549a34ac426aa7d005c0022812e6604bb3c1b4894caa00974b73e53000fdd6170067412090005caa5c4898ea3524554d165304d515355, 0x26bb4820033825cc8972c4d8053970f1d68f90280f893790888b095c894fe0035909a48d111f00009733003053970f036913880012e644c4d0ce5600d9268d2b109aa9f4019c008a, 0x72c4d80673881cd6fb30a7e407c5001c000973300ce713f8e4b88989a19ca93718f51fa69028100224ebec82e0528b4201966c300e775f47c8a4dcf91e8807002e5bda7268011841, 0x60398c25e1fa6a6164ba4c6cb32b307eceff1497800e644b00923c2d9852e800da80c20060944b89f308025e0874a5c805c00025803f1ee989a0004b9980281e69dfe3d00025cc89, 0xb81d1e7f0380012e644c4d0ce560481aa4d75e9a61182f4c66735338d844fb35dbdc76da14e2736920b81782d3f80012b8212f586412fd6cce000491d825e2f0025f62a9d4ae763, 0x113ecd6e30591d3a412380100096005c8eda5d18040ed649dc8e0004b998036113ed13134339640e016af08ec1ac1848e003582d269a004b2561134a5d2c002017d02d64400012c0, 0x7298c0e0e4b2686c6b4311dab200bb052ef308925acde2e9d8c2c9283697420238001284283b4a0004496627120718400097322626c0038388ed1128e5f84700025cc8972c4d8036, 0x4097422972e80012e644a040f5d31c4d80171e69dcfa664a2c232f59284505d004c262470018c12e644c4d801703a208e3c73941ffa708b25432f038003e76649400009733011313, 0x3b10a851fb631d74e11812400b65bd8b1c0109b9c2600aecc960b223895325d00025cc8972c4d80173181ebb3223e99160e59176580b4d28c44070002580173181e6447d33991313, 0x4781dcc89729fea28a540548a55470e4a00003825cc8989b002e8b451751013248452e3cd3b9d925097a84920004b99128b453000e5d44396261705cb0dcf94a0e5e83c60925acdd, 0x45a28bb32028388f121cb406c2257bec161300025801773226268624a3e40d54001ebab10380012e644c4d0cc00b9251f206a81dca503084d10070064c848d4e888c20004b002e49, 0x1138d3a4b318000e097320140d5282d8300f893f0f6500001c12e60a8309250003ee22782480012c00bb9aba13d122f4c955891e64aa0a9c560a83204c015d03825cc8960201fab1, 0x433552ba60981dc64b22934bd692a992df6d228008f338c50a6b389c990000973301a2b81c94caa0004b002e9547b9914557c1c472454711400096005d1f20433552a07731f12636, 0xbe13400096005d1f204ae9826e644941fa866a98c8a360aa289a672f11400096005d1f2073224a0fd433552ba6229ac84fb11154783d94cb914290c4ad506e22800c6096005d1f20, 0x1080e0b014448a000981c12c00bb991fa64a91c8b51b15ff1d8fa0dca6792a1dd66b86415da7194a2de27389a35e72d4bbd536f64d210dafd3acc5f496420053d268d21108008c, 0x72789da3922d0100e00025cc892122e40a0403f5141303b008a4d11276e24b71cfee13db74ecc9405b0174724598208a002122e40a04501d1a4b268f680982680084074e32c104d, 0x1080e0922b2c9a002122d141303826303d22b04805f34b587a002e021224500109168a04b998120501146c0e683447a0e0001c8409733008a3626809128b9028100fd098e44afc, 0x1e109168a283fcaba71cb40aa002101e1655044bd4255003fc1c4245a280e096005dcf24201ed43a52a800848b4504cbe7673940004203825ccc01ed01a0981c894044d1e0a2163d, 0x20800848b4504c0e091e9149ac101100be8d6b104d35bbfa607a002122c7aa04504c0e0973300785501234ad2e1cb403fa77f8f4004245a2826072ad8a8523b60156c550002580e6, 0x208f0848b4504c3fa77f84c0009733007a3607109168a0981c2e4560900be916b694d249164648284253b4820003825ccc01e8d82e4245a2826456097c80d6072474a4908ae9be2d, 0x240e0700301cc17039081c3d1b104792e1c84e809902b20a10a22ae89a2324b5c5a07003697423268002609733007a36208f25c392101e809902b21168a42129da450002580e6, 0x3bfe803d0b8c426d46fa2d00215244214241aa6626103dc497c180c9d21af5330f400ffa0699748b098ca28369742872234cc3944191e802809b098000e75048380007399d1f209, 0x3fc26a019096290b1c90400ff1ec8083a64584d40321145214361e8000f207fd0124171884d76418508d06db20189e641004806a3789bf65480108b5ab1069048f64b50d408200, 0x97b9c7200903708a130b8e5750b130e40120458551e9f97090b2d9228000eff390c9ce139784942420001dfe4145e9862426a9c824e750cbc820003bfd00fd448e2290b39195e842, 0x1904c8400038e680929ba0a8b14448f0268b0de99425b2067daae05da0162fda30c69582a66169cefc4523158bc60f45b8d822acc44100501314f1e80280921eb413041214507240, 0xa2a2c19a61dc4dfb2624a029415a34209a002167d0d40494dd054522bf50126a551964af458874c450001d0d40490ef4c8b0d04d42b3190b0b44097c69a8ab3c1cd7e4500285ac12, 0x37904003b2d37d742a1c8000f40490e482422067c8ad04c1342617190bf4d2c362f5f2023a2fc5e000390b3f2fa024880452684c2e321669a591a37809f2bf399140086a024a6e82, 0x702ec5439000a5fed6430e626fd209087200211e20910061ed6d1b07908011a92030f6b68283c840003a19fa806b10634a036121d4410001d0cd689bf4f08082441406c3d921f31b, 0x7e85438534fa54304e289145d1b18b0481515486000897eb306315cf86f1d075a2643e4500109a69e37876289f0c144a7a10a87400f97c100840017e3b379c14b59ff2f1cc50785b, 0x672002ed55d4803a0003d44eaa945921aa900e4404a65542f80a1c00681006221194e8184808926bd012547e3e6887000423a0743114431bdfad47e16030000c07b429f288600089, 0x38bc72337fe9c5351a9602a981aad5d0b590e9c864e797b704077670740007a8bfc3ae797a85b8203bb382eba66c8010d554984e75a0e8000f1444d44ea815487142dc08880eefd, 0x399d1f02f000be2889188c83e1eaed783c00a024b4c8b098f051a23b17dce320009c62fd188000e86390c85e1f3b04dce8bd309c76fd17802bb5e0f04d17a65889c5e0014d7c3c00, 0x1f8f9a2310001e40866a10cd8d28d1e05e00038788e1fc0d7665809a4da713917aa516b2400a0d090903510d1444bc1ca338acbc100b2198a7f3a9e4f8160055bcc16566e82c0007, 0x6912c3000a00acda98570345e0003a2d3ef9752acca4b0c3754c0d0c0001740490782617140cb44a08a1d8be2c160000e2c399d1f22c0001c2ebf178c5f22c37cb0580049af40495, 0x5e0252ec1708785e435c3745a1e00451aa89403956208178000e6c961bc60c40f000fc085887400070e8781740490b117a613ac53e762fc81ce3b7ea1a28d57006c12e50c1885f1a, 0x21959e61e00025cabf4485c3d14592410c80903503c005c360463900061829700cbc12760eb957e890bc510c1e5924101206a0c800898a2f12e1245b843cb1618846a2d7d8780007, 0x88020ca264fae57c4e190000e1860a5c132f00af064d66e0e43d5b3ba48c0ec740212a170984a281b1e10daa62881944cc40f00186f31b8f0000704a5d821e042c501a2094505e1b, 0x1790d70016e0e4020003804ea763407744e55fa2d123558c50426c7d80400070c24402bc0f1d46476340bf447236386586f1803d282f0001c30bc48878ead66e1ca28d544a00c4e5, 0x1825002008eb5cee7d11c3c6400039c8d8dd178000ed5501c8d8e1961bc600f4a07400070086178910f1d5acdc390e6284344b55ca80313f620111327d98b92700400070c2f1221e, 0x1c80128be02938f69f1c80178b87107464dc1c8740007391a1aa467c17cd30219001c2dd1687400070c2f03c75009a03b2021ae1c44617c51125972b90642d6908db4213da55f805, 0x51a454921180002185e07846390aae44d0f2f882a2920a8000e68193845b2c7d8c078f84a2f8bf5d57e8a1e1507a1c2a00039bc8cd51e0000e756b440e4268a2e512e51c9948cd5, 0x1dc31d390f000773d43c7200038984630709ca291d70158f4fb118000f2c11c0ce51d3d08c00d7510c01a23190000e185e2443c156ba89b82d3436c4630082e528460a802592b, 0x3417d65324591d2aca0b85400070f1d4032f24102a2a945a8120803405d7e1c431c882d47f968020003878ea1848af0021d0aaf526d11909846391e0c01afc1d48512e50112d4801, 0x9bac90547a287000095fa5522c10406800010a826c553a928430ca9b85d0495a2a2c23475920192087eb9c34180011f4f5b990600007b154ea4400ab58e4698c85400073ad8aa752, 0x9bd15041c000042a09b154ea4186b38438ca9b85d04950d5151628a3ac8300023c6055325e07c380000856c553a906038ca23c634f325e08054d70c0001362a9d482e954586b4e28, 0x2b22a025014413022008008f749967dffa70eb5cc0206308c00010ad8aa7520e3288f320f875ae60103183c008c0a8d4c60e80012174aafd161c60a5c101c0058aa752142c83f47, 0xa3d1505378c5d0682a10400040045d8aa752d14c8ba4702b224625014413022010010847ba4c8a8f7198758d00100600001b154ee7520a824301e11b2a6e17412557f4545d1f445d, 0x8089484741531c8b049002ad6509c8d2118a49912090001cd05f59054008b008089409772fe5e080d284580900006c553b9856a40942061941c010080162a9d4ae6174aafd8a02, 0x501d890cf104303a2d1b1243c000705d7e315c1103a000705d2a09a880aa554aa87124bf0eb9e5e080d284161a0067c661a0e8001c070ba5516bf7855a0da21299528be028700007, 0x5048090d650e941122198759e2d1b1240a00038382ebf02c40c42218814000e0385d7e951299528be02814000e03804044a0ba541351a9552aa1c2a3a0352144c59248b5f9a058b2, 0xa35329c3d168de4a1a000380202250159c84a8a49522a4584700fdc0a0040b504cac1a6d538400030081c12809000380e01011282e955fa2c13514954aa9550e15243160d3a03c05, 0x2a4021ae8082242000008089405674bd82e77767d098ecda4b382a14c783800038380a1a24101215154a2c3400038380202250159cd6509ca291d44841d054c73c0d3187d4dd0545, 0x2bcb730195b040000e00841081a0e284044a773b010ac743580ace0984a281b0ecb874194c84800370b2603a000706838a16b004044a02b39255254d511611aaa4240d4402caac20, 0x2a1f8ed61af2c5f5604584c2400050080340a8d76e45f0c040001a0e3594210bf82814000706838a16b004044a08211d0ee761501190560488f18d3e4a6533c34d72938c4ce72f69, 0x8004044a02b39255254d511755595584054802d5d02a04cac5a0d36a4c0a000704014050104924a905a2d8297481d81120d139500896a4510c0800038200a02804044a423a1dcec, 0x45ac530a31082c00094482800020739412000285c1000010397e05000073a020001c1c01011281410041a00a840a900bee87622ca89558bea107e139a523150d8040007070281068, 0x2810027f21976db181de38150002a57127e0310e120052a9b4b080001c0242129d80d00020140102824268b58a01fc0b01832223568034483807bf0160058ac0480d000200a13, 0x3c83000010481414080980c20358883056fe4035240bb700b4060004814100209b407a38080485c154035240bb1835e387708000120a038040afe1c22cde0f0ab92404f4fa784815, 0x2610dc60b00180d4d703000100105038053709a09174505d1e8c0d01a616c06063f81f12081dcc0ec0180014a2868642000048200a021aa013f205d830562d6bc70ee0c0000622fb, 0xa840d705800805f34b58080007008100a0391e65339ac601b389c819d8776ba8854bb9036900fe8682c08bd0610c2c8d010000ee3889b0180000810988d0200012050081c6b3a, 0x883c00073403c00072402c00030222c0c0805a9d1a0e040000e43070001214058000a091a820000848018000e54810000323c626402b9810300605b181a1fd3bfc060002824760d, 0x381402005f3900a05000240a3802800024f0080002520600182e70682c00080181116060583c140c080bdc4f80382800072301c000126040000a7f028008b0348100d40583daca1, 0x302004040100006a20100006800400006c4030000c020100011160604028160c00b88200e718040001]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 746529 255920 autsM_0 autsA_1 autsB_2 specs_2 [] 9 9 511 63 442 47 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 255920 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_1 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[5,4,6,3,1,0,2]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 366512) = true := by decide
private def ptags_3 : List Nat := [0x5e47100056471000524710005e2710, 0x5e8710005a67100056671000526710, 0x5e48100056481000524810005e2810, 0x5e8810005a68100056681000526810, 0x5e49100056491000524910005e2910, 0x5e8910005a69100056691000526910, 0x5a261800569310005e921000569210, 0x5e46180056461800524618005e2618, 0x5e8618005a66180056661800526618, 0x56481800524818005e2818005a2818, 0x5a68180056681800526818005e4818, 0x524918005e2918005a2918005e8818, 0x56691800526918005e491800564918, 0x569218005e891800568918005a6918, 0x5e2520005a252000569318005e9218, 0x526520005e45200056452000524520, 0x5e852000568520005a652000566520, 0x56672000564720005e2720005a2720, 0x564920005e2920005a292000568720, 0x5689200056692000526920005e4920, 0x569320005e922000569220005e8920, 0x56462800524628005e2628005a2628, 0x5a66280056662800526628005e4628, 0x5e2828005a2828005e862800568628, 0x526828005e48280056482800524828, 0x5e882800568828005a682800566828, 0x5a273000569328005e922800569228, 0x5e47300056473000524730005e2730, 0x5e8730005687300056673000526730, 0x56923800569330005e923000569230, 0x569248005e924000569338005e9238, 0x91062010890620100569348005e9248, 0xb9062010b1062010a9062010a106201, 0xa146201099462010914620108946201, 0x9c46201094462010b9462010a946201, 0xb5062010b4862010ac462010a446201, 0xa9882010a188201091882010b546201, 0xbcc82010b4882010b9882010b188201, 0x9c4a2010944a2010bd482010b508201, 0xbcca2010b48a2010ac4a2010a44a201, 0x944c2010bd4a2010b54a2010b50a201, 0xb48c2010ac4c2010a44c20109c4c201, 0x9ca22010bd4c2010b54c2010bccc201, 0xb48830109c883010a4483010bdaa201, 0xbd483010b5483010b5083010bcc8301, 0xa1ca301099ca301091ca3010bd88301, 0xb48a3010b9ca3010b1ca3010a9ca301, 0xbd8a3010bd4a3010b50a3010bcca301, 0xb50e3010b48e3010ac4e3010a44e301, 0xbdaa30109ca23010bd8e3010bd4e301, 0xb20c4010a20c40109a0c4010920c401, 0xbccc4010b48c40109c8c4010ba0c401, 0x9c904010bd8c4010bd4c4010b50c401, 0xbdaa4010bd504010bcd04010b490401, 0xa24e50109a4e5010924e50108a4e501, 0x9c4e5010ba4e5010b24e5010aa4e501, 0xb50e5010bcce5010b48e5010a44e501, 0x94525010bd8e5010bd4e5010b54e501, 0xbcd25010b49250109c925010ac52501, 0xbd925010bd525010b5525010b512501, 0x925060108a506010bdaa50109ca2501, 0xb2506010aa506010a25060109a50601, 0xb4906010ac506010a4506010ba50601, 0xbd506010b5506010b5106010bcd0601, 0xac526010a45260109c5260109452601, 0xb5526010b5126010bcd26010b492601, 0xbdaa60109ca26010bd926010bd52601, 0xaa507010a25070109a5070109250701, 0x9c9070109c507010ba507010b250701, 0xb5507010b5107010bcd07010b490701, 0xbcd27010b49270109c927010bd50701, 0xbdaa7010bd927010b5527010b512701, 0xac528010a45280109c5280109452801, 0x9ca29010bdaa80109ca280109c92801, 0x240000000c000000040bdaa901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xc4000000bc000000a400000094, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1c4000001b4000001ac000001a4, 0x1f4000001dc000001d4000001cc, 0x564000005540000033400000204, 0x59c00000594000005740000056c, 0x5e4000005d4000005bc000005a4, 0x8a40000089c0000089400000774, 0xcd400000bb400000994000008b4, 0xcfc00000cec00000ce400000cdc, 0xd4400000d2c00000d1400000d0c, 0xdd400000d8400000d7c00000d64, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xf0c00000f0400000efc00000ef4, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f8400000f7c, 0xfbc00000fac]
private def c_3_0 : List Nat := [0x538e844b84442d4af5029d43e1545bd8040a8a5fc0155bfab116a40da214c1ebf800ff550ca214c2185a95ea763a85866f784c11b80b259b92d0d0a5fc00a75207e940095528fe7f, 0x5622d481b442983d7f001feaa1944298430b529d4ec0e803edee600985a510625a58190d021b976dc1be04017faaa394e3a112e1110b528141a750fbd916150104a358000556fe8e, 0xa507d708885814040d3bbd82a128d604007faadfd18c74286c1c88530e4701e85a90eefb7b84c2cf4c04680cc561119080c9397c1ea1c0800fe0362b08084642600015542dff0181, 0x51e18d6415c2600a028d61c00ea6da80d2055c618000a868c620dd33e1400150bbd8150d648c70729c2000284d192130600aaa3702b802c3a2815053db0400aadfd18c7c0a394e38, 0x57800fe1f0d2b4ef841c014e40760c808c964d615eccb0961ca4af00054a0525c01492db87376206529000a8522b1a8bc436d374def4493381422393e95f0e300a01f2729000329a, 0xa849e828c12de1c6b07a8e4e6057800fead3901e21202811935820007c1a0a7a32463839485e1c7288374cece005551ca70fc2c448c3b8e11b4a0d2b50b82c22be34b787048c8f6, 0x5329ea340bca4969a67441ba6757800de488a338001a56d554e22859d54a3a0a849ea0d078adf5273028cd78660802aaa747214714a0fa34350b569dc448c5780970c1673d996fa, 0x2d6061d140b02deefa005555e1953306161e3a9d98f7f1d15d6c6e01e0172ce878cc6f06670005a6780338013946b04007faaa151ca757b1d177f1d0891b0b52868eaad60c0dec0d, 0x6e19c980009930628226000feaf0cb06aaa6670858e381ce003c7742ae584c52321168b120af56e71878c1e8da05830d4fb9397dc8a103b0800af0cb06aaa6670858e381ce00eeb7, 0x7a9906c003f932572c96d55589b5206d3aa62babc015557931588b5206d82a60f13000afaa86582a667084988c26002aaaf0ca9982ce10b1c3c383bbe80c715cb084ef46493060f7, 0x351107a8110add7a0612099cccd2308401359b4dc88003fd555e1953132572c96a76994dab55cea762bbc4b4364090194d0071108d005d8986c0035968ae1e5b1b806b96e8d82d0f, 0x4d14c8c3f65b7c144d7a110007f264ae592daa8853c6935bc46c003f932572c96d555e194ea98429c5296842003fd555e1953132572c96a76ad57a65365f3199cd06d0b2d3c67069, 0x4212c04468e45c0e12001feaa4c95cb25a214f29c88f12da96169b1b27594f52085504dc0f8096c57001feaa4c95cb25a364e8854e9eab55e994d97cc667342c42d49383b868883e, 0x961d4007f9595c014bad9109800300846ccd22000fe3c1b000245610802aa1209000ff56264aeaf2c96d329a214f29c6c9d2226de21a2dab616a53a95c1a0f32bda4e150909a04da, 0x3ee00c05ac09f6003f8ee04000907600007d33580267d800247f2a8eda6fa000b99c257c3e000120e338015bae15ebc753bb098a00092bd840097586613257800fe12b01dc007f, 0x1809e46270022e8d3100048ff2fb45a67d6a9ecea793b98000247fb454298d9a7d3a5e009cd2ed04c7ccb800c57c3ee071c604004cf97c802165f8e000247f2a8ed990b001fc9703, 0xb3d72e566afd96c164b158e6800091fcac3c4b4cc007f094c25f68b8c2cbe66b949a753b9e4f67f40a1d1662274686d1c311449264003f84ad171b94c25f3a9dcf27b3fa050e8b31, 0xb45c6e536934d11665920c4f88e9186d822d152d162419b800fe12b44c25f3a9dcf27b3fa050687459889d1a1b470c451249b000fe453634e6a00091fe612fb45c4ac3c99b341860, 0xdd2982395d918da799ac56a0003303d42f235d28007f094ca612fb45c4ac3c9a4d59a60b94da4d3772ce0c86a7127cf00f8bcdc00e5721e22a0f50a883738001fc252f2b0f19a60, 0x72460f2738abf8f761003c1da7db0800247faa9b08acc4a83e1c150bbb6be003f849cee404118da96aa800fe12993c8d73097da2753b9e4f67f40a0d0e8b319b498cb24189f11cdc, 0x738208c6d4b0700130b45c6653779542c26bb9589c8e75d1e8f22571456306299000247f039b08a95b1000fe12994c2d171791aea172afa86c217871941f27132ed8046368726b0c, 0x69bc00029103f6185b780025f68b8dc8390b2f87000123fda2e372994a2601c9b9b08acc4a8942ec0783b46e1c004ca51309bd566e0079378d61750cdc007f092217cb80e0959845, 0x9ecfe8141a1c868b31784dcd845b1541995fa507001627eaee2c29a8000fe12231b66afd001fc256835872612f9d4ee793d9fd028343a2cc6652194154770b4a9982f05782ec8c6d, 0x20951ba9323879241c00048ff32944c25f68b8871e4551dc2d2a662f85e4d72ba416eb76bbde2f57bbe22ea11b782342b078e9b838001c8e17ef000048ff32984bed06b0e4ea773c, 0x9d4ee793d9f4d59a60319aa4d15334e2a0003f92a9400094d66e00094fa64003fcf642003fcf0dc00091fed17197cca501c2b0f268cd305ca428b319ec52da91854fcc11c0cd68b1, 0x3785c316384942a0007b32ca05000178b506b180272c11c2397203b0d8400391c2d1904749078de9386151a0b111d840139428846cfa9d4ecdd21994dea0e2a8000247f9ca147856, 0xb086ec69da79aac965b359ed4000954ece003fd4acc004dd52ca0009546c8003fd3ac6003fd36c2000e4e674859d8846d333733643329bbe9bd4aa8585cad83c11c201a722492f0f, 0x3356e4cc59d4ecdd219930976e614b5a2c48a8000246d610003950b50846c753b8019a960495e989eb086ec69da79aac965b359cea002b9d4c15c61578ee5700026b6090052e989e, 0x9d540007f233f80077783c83950a5d313d610dd8d3a81a7902c966b3d947b7f66a59a05c7f431a829062fd241f78000c8662d171fcfe0052e996142c0184bbbf801e4fa8142db05f, 0x1dcd61c7860184fd7d555bcba60d2872d36c105a0b111e00007735aec72b844016bf0b2f99a4d1614e0001037f37de0000e1dde4f081b7dfd32b0d6a990b9097cdcc5a81dc013b, 0x17600007f88c5494d86a91c9400108d8aecd2b800ee6b0e216a06e90ccb00211b4cd9afa9b981bcba72529a6d820b40b623588e452889306c106547481ee313c604ca0086b68c781, 0x945a0fc15565a6e370b7c4078d942daee56cb75b4a20040865472a5c009b50d313de20730532e200051a80d72a004a95cae001fc8a45003366e639012b0066930984ac6c0801bcba, 0x441009c6a752b80096421f55c2f9ca3158850c9591ca7528894a004c25a51683f2b0329a57564acf380c12aca56cd618e8e112b800844b081b200b43a5384157000fa51408615c4b, 0x74574c15c82000a27d422595ce90a86e509a568be728e429594e5279ae0d45e7532cc8f58701ce520570000b0e8d03404cb521d9e600441a9822f95875d12c96ba400513ea614a81, 0x8a98ace8a626e9b54a754e9f52a89680011b404400cd200248000669aa08af303c6989b20536a8d0a716a9ea6a8d4ea440004ae5957ae55abd6057d31374daa53aa74fa95455e00, 0x44304d4406d17808a64d95880003f968a27d300614a960a86e509a568be7285471594e5279ae0d45e6d32ce0f452028a40060ba45ecdb45744d5c30000a27d570610288609a8805e, 0x5c1986015929000040818fe246364960b29486104a4d4c047ccd4a6a900001236148006bc096600840d2487c9441360714a22ae23f20631cc80ce83900007f3e944b452420602281, 0x8506080005db2010385c178002f1cb7d70082d0018af82b42cbe56003017c392b000ca1c2bd30816120000ee6b0e194ae9d0dd32c74fb259acf65203f984fd66a5b0063080222f0f, 0x2b000801c108da66447d336b6c545d418e1a061b98326908ea648e9b839742c2546094000e1dcd6409cd2eb65622100007735870ca402b532fe9db0bc19a9608169765e040b99d0f, 0x612d58c4525001f0cd4b4df0226c002190b5212e1623a2f000b50042069003e4a360b74a22c47006621328b40066a5a6f813184300089345ccc5a0040dfc3f89200c61a64960b2ab, 0xe12aff4cb0bc26f802d0bc80d36c338b8c341ac1a1062385c9f1e23800b44269ad59c5a00341625c8616c44bf2d000801c2552e9885b5584d7634ed3c3764b359eca562d3e0bd00, 0x253c8d61c23be673503748664f029589fb3766256bedf07b046f0e1241c2e5e005288ade2e00174bc22b61603e27800941ca5d310b7fb0bc26f802d0bc8f4a21429a05c238029685, 0x253e58f390bc2068164719400122a980001c2511df339a81ba4332781018ef227971b05e20aed84d36808cbc002011c384a7cce6a06e90cc9e0f227b1db0412f39d84d36808cbc00, 0x8599a392681360808b24019aca3061b000470e129f339a81ba433278179f4c28599a04d835905945b32c3ac46c9019400400e1288ef963ce40c7a472e0746c0011cbd0230254801c, 0x3100921407dee47005fd851c89900001c201288ef99ca2ea06e90cc9e05e85bea38666149976df329b22c0c3da8c36c1120ddec1c001288e1c7cce6a06e90cc9e05e7d308cae6, 0x772882e5e00071b61b0b11c94211b4cc88fa66c99dc630605d3e47004bed44a0038dde4781bfa6047003c9c64077addf4cd4b52e5e85703c53a2f7eafc74811e91e4d147c1e58847, 0x385cfd078e9ea40fe3a4c215032f000683679408c09503c724d5bae375df03915766c1782c6e106f2380038db5b91d12342f1963840898d9fce31a001f4212038c8000a5a78ca00, 0x308008e340e52e5f4c42bc49465b0dfc3606b127572dd0b3b1ea2f5e8e84481863487a54673518861389407a0023d2e5f4c253c2c247000d0383679470c1024a91cbcec9140c8e00, 0xba7cc2001e91c686110ccc88757d3341326a8030c66e45a7e422903cc9bcba729702ed869bd490235881c003d238d1e4f98e409f539a8499b06e90cc984bb7301890a36b030528b, 0x4f9a8c73823801bc1c0b83db67a7245cd03d00182050b4a83c68001a11c7a07b44c2e36230bca3860813ea4d729125585360bb9a0b1b3d1be3b083f01c0021224d1f4cd93489bc63, 0xb0008e4abfd2e99619b99436859781c38db5b859de2f5f8e9202e16444d8000387068f210ccd9a473a826a06e90cca6ede5d3947aa20336d6e35238000e34790859b309a4ddca3d, 0x580e4a1b01c001603bc8694b97d31e161038000e1c23d2e984a32d86fe0e9b8581f118c05c0cdb0b0008e4abfd2e99619b81cca0e0da165e1c3601972dd8c059d82f5e8e85890, 0x15bdc56008a18d9b166111c00070e5285cd841ad47c175836c727a5c07800070e0da972fa6215e303b09a87efe4ec4836632b324b0594a2ae1909081499c508fc803d4a5c2c89216, 0x5a5f4b42871e26a0f4453a1b038ae3ac40ab6c620f7a9c9283e24359a863158015a910d0e11e310005a5f4b42871e26a0f4453a1ba65840a786dade36c30a91c1a0f7b244e631, 0x5c3702a2b078c48ece0f002974cb0c8184cd42cbe4d257c098f8b58f5285600a5871e26a4e86e996142cbc2c070f44456ce7c11c1f26319899ad66bb0891160f0015aaa0d1615047, 0x2205842cd31c98d4fa9981db03e6a83d42970d0c4013298484ae6ea80ac001603872974c78d843c5222cddb0591f33c3c00a5871e26a4e86e9961428580e1e903099a96318401117, 0x79f0fa6184970bad86590c8e003c1e6403d000583c2166ccc122b9bbe8886a31c99c8315083c7b15901e462000b07842fa66ccc122b9bb78634a35390881c0801646db0a8c4001e, 0xa811c00160e589fae318802655a98485f26ea807800070b07843337d334122b9b8c5c43d7211d3f340d17132d82185800160f0859b33048ae6efa18b887ae43443e2ede038702eea, 0x531d844000e3c42ce723bf9841008001c43d0b39d74de038719a96022193e17763a8647d5ec3cf61033925ea238617444935a10c2000078aa30c1673fdf86f24802655a98487006e, 0x2010d84d15db7e40240d9e8910f6b1ec5e000dce6d02f0d800a27d110608f2817e1d588b0db6534ad51a39e986140a483276b03c36003f05530ac274408e00608bebb5c133343b01, 0x720f420000b071e21e18840691c3040ab75c932545efe7838e41220317a4828ae818015ba81ba424724d0e8a8e988a05000095009200094fc8e001a4724d02300583c3103871b0d3, 0x5db7c6e2800586b41ea604000160e3c43c31030406860810a1e0d32030976df901e970dc1b8180168b88182c1c7887862348e1820526915c92a179b46c7ab86e0cd7ac71c8a000e2, 0xb040621c1a3e880c23d480100003818d2160e52efe9d4b01410e3028002c101881c0c69720542a0003818d2160ab843c15000580e0634ae1b8280e3c184fa4b52d3a150c3b02a00, 0x34d5542179422174ce9b0622a2307bd41c000b041e015028380a000b3e67210780c40e063487010de5d39eaa5c612851ad30bb6cf4181d08d1cf50703e300e0005838bd638e43000, 0x5820311e816d1719781c0c690e021bce7aab09428866a582eec940501d0c2c2487c0f45dc84cbd5a0e810003f849e4391c0c176dc231b4f2b49ab887c0f000142c1018b780e06, 0x8108848d8143d8902d15358020002a8020c200ab138047d3c9c4e434804012e02ab00c00038580c69080c40b6897dc410e45c370691c915c86618028002c101887010fe71c80f408, 0x9994020002a599a0956069c89d7d03c00015db9e40076e43cc80e3dc9a3826a5a141c006b02084d807001ad162402000df5d86c5007000150ea000aedbee373c8022ac4e06828fa, 0x24800665223e8af265d23058030001558cd4b030033486b896c143e3e8612942b105c0e00014024c5603c42854ec003484048000a100083984cd4b025580406434280f35bc9defa, 0x9b80c00050093158093500de28710ccc88fa668324cba340b22e0100004986b0180c0005009a95934018869885b0c001cc2633e006003fabc1c00028055934353352c680645e1e0e, 0x49ac112fa6216c2459bdfe006a5a839f008000240203083c88afd8e42cccd803b9a4d0f041ec100002ab002874e00c20a022bf66e1a6c2ec0f0087b045a2a12359265404800422b, 0x970180b2fa6585e05222d8e9f64b359eca6a1fa759e190d164100e001fd2cab54820794b4f270b6080028d405b040000d2e00821b80901a153ae10d4dd09000080020077e8240001, 0xb8600012bb85c0012bb058007fbc054007fba84c0005502a4d6647939a387293458f61100048fe1d9ccea76859e4f67d3f36d01be4bb8d06e943bad16ed46bb8caf17cbd5ec1e00, 0x5db7e38606e43c1e18865ec237c0a044000697014020e1b04012f029115fadc87dc576df07c30221a0a5f2517b0c471e46b349750eeb498d4a6435e2cd9e1f04802e574bd04c2a16, 0x50000205970f65f4c42a720761c03fa3f1217319862614c9a2a66048025c01048465f4c42c0ec2f0b1bfa9f1fb25285d666231ace39b2ac07e01004b80c09008d820f07f5c5ce07, 0x70d820fd6faede171b9062a17b375f2423223d189345a18280001034b81236083c1fd7173c800ebb8e42c147a91dc9c6c1330b62c0900048ff2f0d4ccaa3b6617e460a93034cca0, 0xbe810007f09118dacd4b030097e61c544a040002414090001a5c0e1b041e05222bf6d2cc5db7c15412491e426ea85ac4a0db6846df70268c9600a001fedc11001fed80d004b80c09, 0x67b0840bb088007d490700014fd5db7c640d000240cde5d39c6ac24b34c28238302800099701a3844b4dc6824923c84dd50b5dcdf60d09b384b6d0b330221722dbc2ae7b85e4097b, 0xbf03c00f9ae83800060286434080400114a3042801e9a4c1041000970040a090311238f2023e4b88ca8360dd2123926854498d1e900d07044a43d5d39e1a23612a59a0c0200012d3, 0x970040cf26c035a611610f976df800e4648d6d0081a00008165c09031487aba73b39848c66a581a0c8683401022e048012e03012b80ea81ba4247248218371a18628b7b98df2fa27, 0x1a9da34f63d1ee320b00014032e034011878013047424473d8167b8c808000104818f2c286b34181300018120597361e4110693c28df7eb0814d34633814000481530a0208440009, 0xae0201cc10784804fa303080ebb05008012e02826008c6c091a2f62a0b454d605000120597361e40d2784414137381d76529bc01988c16498040b01000120169b61b4691f189dacf, 0x3309a4c010000a5c8505000052e02a701000014bc0e0001d840800014ba9803000080602004b85610018000d2e028240204014d006219995c7acd7d23018ba934545802004b81204, 0x306806000080a5c9d008000203350040003014baca030000c0f67018000604b300c000303d90060001cb8054f018000803b180c000202018020704820157f66a5a6e0c1ee022a5a, 0x80300820820100004046500800020304a6806000081832010000c12054c0100001]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 746529 366512 autsM_0 autsA_1 autsB_3 specs_3 [] 9 9 511 63 363 41 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 366512 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_1 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,3,5,4,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 517792) = true := by decide
private def ptags_4 : List Nat := [0x3904b0003504b0002d04b0001d04b, 0x7324b0003a14b0006314b0005314b, 0x564b50005e2b50005a2b500007c063, 0x5e8b50005a8b50005e6b50005e4b50, 0x5e9358005ab450005e9350005aab50, 0x564d60005e2d60005a2d60005ab458, 0x568d60005e6d6000526d60005e4d60, 0x5a2e60005aad60005e8d60005a8d60, 0x526e60005e4e6000564e60005e2e60, 0x5e8e60005a8e6000568e60005e6e60, 0x5a2f68005ab460005e9360005aae60, 0x526f68005e4f6800564f68005e2f68, 0x5e8f68005a8f6800568f68005e6f68, 0x5a3070005ab468005e9368005aaf68, 0x527070005e507000565070005e3070, 0x5ab070005e907000569070005e7070, 0x5e3078005a3078005ab470005e9370, 0x5e707800527078005e507800565078, 0x5e9378005ab078005e907800569078, 0x3a902005ab480005e9380005ab478, 0x629020005a9020005290200042902, 0x53102000431020003b1020006a902, 0x439020006b102000631020005b102, 0x649020005b902000539020004b902, 0x421820003a1820006e1020006d902, 0x621820005a182000521820004a182, 0x531820004b182000431820006a182, 0x4b9820006b182000631820005b182, 0x6d9820005c9820005b98200053982, 0x5aa0200052a020004aa0200042a02, 0x6da0200064a020006aa0200062a02, 0x6e2820006da8200064a820006e202, 0x4c3820006e3020006db0200064b02, 0x4290a0003a90a0005cb8200054382, 0x6290a0005a90a0005290a0004a90a, 0x4b10a0004310a0003b10a0006a90a, 0x6b10a0006310a0005b10a0005310a, 0x6490a0006410a0005410a0004c10a, 0x4218a0003a18a0006e10a0006d90a, 0x6218a0005a18a0005218a0004a18a, 0x5b18a0005318a0004318a0006a18a, 0x5418a0004c18a0006b18a0006318a, 0x4aa0a00042a0a0006d98a0005c98a, 0x6aa0a00062a0a0005aa0a00052a0a, 0x6da0a00064a0a0005ca0a0005420a, 0x5ca8a0006428a0005428a0006e20a, 0x6430a0005430a0006e28a0006da8a, 0x4c38a0006e30a0006db0a0005cb0a, 0x4ba9200043a9200064c0a0005438a, 0x64292000542920005ba9200053a92, 0x4bb1200043b120006e2920006da92, 0x6e3120006db120005bb1200053b12, 0x64c120005cb92000543920004c392, 0x4c21a0005ba1a00053a1a0004ba1a, 0x43b1a0006e21a0006da1a0005421a, 0x4c31a0005bb1a00053b1a0004bb1a, 0x4c39a0006e31a0006db1a0005431a, 0x43aa200064c1a0005cb9a0005439a, 0x542a20004c2a200053aa20004baa2, 0x4c3a20006e2a20006daa2000642a2, 0x4c3aa00064c220005cba2000543a2, 0x4c3b200064c2a0005cbaa000543aa, 0xff400064c320005cbb2000543b2, 0x102c000010240000101400000ffc, 0x105c00001054000010440000103c, 0x10840000107c0000107400001064, 0x110c000011040000109c0000108c, 0x11340000112c0000112400001114, 0x115c00001154000011440000113c, 0x1184000011740000116c00001164, 0x11a40000119c000011940000118c, 0x11cc000011c4000011bc000011b4, 0x12240000121c000011f4000011e4, 0x124c000012440000123c00001234, 0x12940000127c0000127400001264, 0x12ec000012dc000012c4000012ac, 0x15440000144c0000144400001324, 0x1584000015640000155c00001554, 0x15bc000015ac000015a400001594, 0x1604000015fc000015dc000015cc, 0x16a40000168c000016740000165c, 0x176c00001764000016cc000016bc, 0x17ac0000179c0000178400001774, 0x1884000017dc000017cc000017b4, 0x19a40000198c000019840000188c, 0x1a9c000019e4000019d4000019bc, 0x1ae400001ad400001acc00001ab4, 0x23340000231c00001af400001aec, 0x2424000023740000236400002354, 0x2454000024440000243c0000242c, 0x246c00002464]
private def c_4_0 : List Nat := [0x4cd412009b51c1332048026736a3d78120900541ff637e3f5fd63001551a0db6001d0c3618027535a83d1ea4ca8ba26f399c3a000553d08ea200a3d426b519b026a00068b48556b, 0x627d175b7b8c490dd640006a4b37294155b0016c77334414456c83102927361d12d5c7c0632000fa6f93838de9b0028e5699802a163a3a38ad5fb0586c558ac826b75d990028f5e, 0x4752e94c815cd8c40a4993dbc1a0e399900064220a36bb6349a26104031175d26bb0482779b2000f7769304eecae801874c44146d76c2d912654ba4d29968e99b48766964338c23a, 0x52a303ef100548f4e76c105b23719a7d000a57a3052f1003c1e24178000d080165bc006e340e0d0001286db16e00391ca36b68003c286cd7800c3a614510d1695aed85b224ca6749, 0x1c9bedcd3af5c1da5e76800f439099fd044d24bb522380a03d30a50f8a4ceed002aceb5278830fe4d76a00700a52a303e2933dc001523d3c0726f788d9b241798e084834fab8144d, 0x1b01801660281400c0608140c150280180c10a3000164b2bb400e84c110b66f0cdb45a98003a0aa7aa88e4de19af5b6dcd3b7bb5d85245104261407bcd303821294ce1f4c000aa7a, 0x34d9818270f5cccd6f3ac5030765940006379a582060030598481ebad82008fc8242c175931d83f66b7834c10010644ec2630400192d81a3e31903ae452103001a6cc0c139ccde, 0xb8910b66f0cdb530003d545e171003a2994b4c5251d33a5592a6ed86d500b0faac46ad138ac5a311a8e4780c553d064df651547c4acd758fc9cec7d0c0924f33278fe130a206ae98, 0x86c3e23138a86430aa3a032e40099dccc639222c2e8007e18cc6009a142e6002d9bed619745b45b7200321874c2d9548932a4d2e950d87c4627158b462351c034780c0074261f932, 0xa283eea00ba949140f07802e05e0983d049124dd400ae3c0468a0046ac04744001105aa6a1801fafea100217319a5068f45a1512874100019909861d32e444ba4ca936476d2e9405, 0x1ca98336d078028d414c3a285008150d1ab0a25bc7303535babcd3ba905d8d9b80d8bce7098b0feba0783c0146a0a61d14346ac288395350a010281db9a75eb7bcdb0381b2fdb242, 0x34dd04625b22ade0eb1cb399a3f76130927f5c8300c0015348321b720b688b06c094e8000332130c3a65c81f51b8d24eaaba5d2a1b0f88c4e2a190c2a8e80c07800aa7ab5a62e20f, 0x7459980c0003a1916474001908442848aa7a11ba0014406954f42364002a40b61802da1716a61b35e20b15b04c0db1154000f0d18a98000b5e8f52603c00c3642600c0f698a8e86f, 0xb45a698002f1742549001bd4c0d758000d50994ce934ca5d91dac3a501580b086c3e23138ac58331853472cb1e150963ecd75bcc9c3f7d3b09e49182e53c0c0a9e0a69314b000144, 0x1559400b053252a4ed02d9ec96db553191656c8d9ced81b894ce736984acc7719d9401525d028f25414d9800a6b6bf2a558acd6ab8094a105e6d81c10836bf33b4c14682d07eca00, 0xcdb41eb0a2180c00055dac336d7e4eadcaa69b00c1399ace26e60003000ce83a835603975864e95eb6d26ca0c5caf8c0522c124c0000904cc0681607ecc9f300014c94b2865a2d2, 0x3064c0c3b99d41aab421ac442a69980000576818326b15078ba66540481c6c6124078155921000664f040cc00b6815da06a497836100939cd6b6488b08ef7358010885091d4016b, 0x23bee74007136874e80038db6386d802677331a10bc1009219228127278001209a190c001c910863877a10016b11b0cea0d1534cba2209039b4c2480603866541b02a3c591ac016b, 0xb00e6c350b1b02c4c186c7a1f1c88c4e2b168c18000600330ee7336db6c016b0330cc67506aac466b4f179b610092196c919d19ad081218e0f2db0011c7876b40006e33713a1ee4f, 0x99302a55fb0586c76286c3e231360b6d963b69345da05b226410ce06574a75b26b99d81a1fb7810008ac5a30db0046a38c18f3040133b9a511a4460002d6606da99437411d4abef0, 0x4a16c70e36809c3a66b4800862c71d74010d87ce80060532851a087a3d498c1001818152afd811a44b1ccac36286c3e231360b6da2d2040ae6c9a051689ede0d071cc08001811a44, 0x329a043b80000cc1619d41b33b998c728855c69b71388ceabab77b982de4c2f2d8ee140a904cab21134d9e1a1f1b13a0032a741c65001be6663080490c5d3f1e4988ab48aade00, 0x3c97ccc2c121c6f17900048267bbc0004e1d335dc0133b9968a843bb001873331978201243244f2471c206ea000330cc7331c9d41a605b05020152f1dc564169b3ccab20d0f8d972, 0x8d36e27119d4ccc039aebdd6e9db85caea2b69ded3a0061b3cbec924decbc91085ec0049619d41b3331da6f37a431b0343254a7c283a5ddec007957846f40099dccc668bb5dc561d, 0xb998cea0d442ae34db89c46753330575eeb7b92d828100a978ef7b11369641c121b1203cb9001865e69b3c4865590687c6cbd801873331932eaefb4dc8000660b0ee6633a83510ab, 0x26add94ef08df04e493306864da548e828bb6d001245908df0000660b0ee49e4e9d41aab442d82810611dc2b7b69a484865590687c6cbd80044da59070486c4813af6004e81982c3, 0x5b846f8493606864a94f85074bb54800442bb8328724d773040060033058773999d41a8855a76e49e225edb42215bb9944d4e802f60660b0ee733b91113c9d3a83556606997d9379, 0x481b09c3e0030cbcd349090cab21b0f8d83e000198773319d41a8855c69b71388cea66a92f218d02c7bdd552004e8198773319d41a8855c69b71388ce81f3330305a65f64de49a86, 0x56be42a3a5a2a401361312d6878062a400c076816c8996703096534800062486e994009d300198663b9cccea0d442ae34db89c46740f54ad8281061178ee151f08856b24fdc0481c, 0xad82000f5300f9288d224c93a0f9d44626c076816c952052a456d34cb38181529ab44e24799e6355b6d99d963a54800c03e60548149446bd4880876816c89d07950b4909b2a49eec, 0xea414a0600274c03e46a501ef522196653a88c4c0ccc6e8218e526d84a351c3b47a45209081800601f2511af5223e1f49d07995ee08603b40b64a92a534b51589d32ec060e8a667, 0xa0d18a28804034680f221bc0c002a9e842340001a8346441468f3498c2e876c580841000302747c8d4a03c0c4c1a129e8de22018009d300f91a0f4a3d488657b8189ccd6f2a5342b, 0x531d1a2198ac4e221e044361e1e005d14cc031dcc1e7468864bb4458270c83e06144245e0f0a1b21e001fd04452880172be228f8010b042356021078008c2d53020000685cc66947, 0x7e548d08805a0cb638119f4fa00641181088062408a5936a743e544400120451a9b53a00631e04490001d17c454400116ae111d00046179bd4c0b328026334079800063b983d8174, 0x7e3b40b64a93208ceb169f414833e80106a5500e10600b23b40ac82354906af460e1100c482fc16830016c467c410e920003a11524a40fa20009d061d08a355220c0164768159046, 0x140a000a60f548cb6d16d4128ed02d90fa986ca0d8a2a14311a631130adceb4061e0ce352a2301428002983d5232db45a9476816c84c7b3108a4d0daf9ce0c2c9b43e54460290600, 0x87c46263e69b459915270f430cd79b7cce2b20169260a1f0007752150959af3273e88a4f3c14c525a498287c0030079da05b20a07c0c28d945000532503d5276816ce65b6da82f4c, 0xa3cd2630b1a0b4886f1d8000c1eb215cd4c0ba1d4326f140003d52b257ddb6002980504646ac076f01c8faa163b0832c4b922be99cdf27335bc1c0f0007752afd807350b1d86c50d, 0x7fd0a8f0d87c46266099bb40b6447454326f1f0304acd1534d9818158f5be9f79900b49305094013376816c947990f8188e273e998452789516ae798a4b4930509400552d918c000, 0x505c004637db45b7376816c8600ba1c98f6621149a1b4139c18925207d18540506c0147a823a65337f82e846086c3e2313b5c544a65058028e60b5ccdda05b21e99025128026550, 0xfbc4a41334200581b001e9e03928991380c301bebc2162bc58c922287c009245914360030118de19b68b42e87b9a62c8ed3eb640aaa0db1454c4698c45626739f0189f570d51854, 0x57de83e7422a4948220e19950240a2c804000d9d022533c0883e00228b8daa40886c00600b9eaa2f0108e4de510cd7ada1bb99782668400b02e003d3c0725132270181b37db4c15e, 0x2285124a4170715008004cee663230b4106faedbcbc02073084a29341e4a8270e99804000a87c22a82f870446714800e845492917a220e2c8cc6c1e094005e37cccc601011745569, 0x318042012431a058792a1f87081bba292247008000544b9978100461038022552a4c581d579984e01004cee663218e2f42500178054499dccc62934010597a2a09c3a6602000e825, 0x2b5a5285b71b40561d2f9c4cc1209890f627001d14c6f11060f0e81288da0e31597820124322898763f1046666040008a2e710100151230bcde020000802553d08c0200015126773, 0x1800c77386c3e23138a80a2d188dc748c2f0229810d38f89e405e90840248a261da4408000a8b6502b18ed227219e50c710d399c82e1489c00370e38ca68b1c1e55e11148005463, 0x8c46e3b330206453702f00d0c88340100008a218ee70d87c4627150145a311b8eccc08740189c52d311861d004005c056c96791452002f040248645244065d3809640819091ced22, 0xa2011089e199c46a1f52a4c3a01004ccc6682d0746a004f4cee663420490c5d2d0a8662b648cc001009219025a270cd4633000683ae7372943633000228863b9c361f1189c540516, 0x36a902237003bc4054460cc5c6d520446a0077088a68b088cc010a9811474ee040000843162940800462bc4004005ccc7154e44c031185c321c02004cee66300c361f1189c540408, 0x10020012a80820423365080f2af0db244478570441000218b0dca50db24447857044660095404103d1a8b0dca5198b8daa40882001019510c70ef1e8008839420206a2c37294662e, 0x9039cd7638b09121b18514ee260f800ea0db998cbc1009219628a48da102431c1e4100001006160800802633491c96512995cb25afd7f40204040fc120d09974bc6e0816d74a879, 0xf8cc1a46010045f0381402850b0409c02000585cc7733a834040181c0a0142858203f7915218e21a100cc00e6720b838c91000016173a8340263b980a07028050a160869974302b, 0xb800561c2d24d486d088d0003329a2c2233002190a33198028a3a0687d2c522c0502abd5c11c66001d098cc1c521b4221f0042cb46e0b05c010b1a1185a6f0100016176198ee675, 0x1d2b82e00564886a0031dce170c8744627178cc6e3a0207ccc0817218e0f23322df03e2b6a47c34665409028155905c0063b98081f33858102e3322df03e2b1a350cca8120502ab2, 0x682a0d84e0a0557a1600172c80f004cee663858101e023a8342e1b3405858540200036330d800c77385c321d1189c5e331b8e8081f330205d2c14080552aa72916241211a91d7a45, 0x430592ec215850be0712a96ee1d579c4580700011a2d2bca185533b998c363322df03e164205c521a0e391c42d0b000cca8120502ab214800a05531a108638149e4bc860b8005634, 0xa452a974da7005874f3aa3c1a02000040860b5cc6680200800020b6198ee67502035390381402850b04346d779431c43420230bc4e0400011a4d1151801e0d03810000469346e779, 0x38bd420b6b0907ee9791b146481310af0fb63264b24b0aabc0800030080e1a730b838c605801c8e50d01c00067e5a8722f50810010b98cd28e02a1a356021010000c3b85d1e6931, 0xbbe5f04e0b8000c02152503c441c82de0d6120fdd2f23628c9022215e1f6c64c96496155785c00060c8bed816003ad2819078000c020f345a56b65db128c022549db67a60127510, 0x80d3a1cbc2884462c489914623d9d3226d8ba36e68ec86401b0000808165083c2ed31586036397835c441700018041e99a39f2f86f93c9cbf2d0283600030103c2ab62505ea1, 0xac566b55c048e560a1224d66f389ccee793d9f4fc3a3124380120001312801d00541fe1c0001804040f4e82f15b6b71d6a11cbc28844894502e00030103c0f0b2842e1b7cbe09c17, 0x75bf2841e8441e0a1d5857adcd3a4d9418be0fb1601020f8000cb90f1249ae1b30c93e1f000080c094a3f03d439aa626ee16cce2733b9ecfa7e1d18b61c03c0e80004067e07ae952, 0x101e161c9a4420001011a56b605482e1f0005c569a310282e004c9841817000102efca10703e0f0b0e542040001804177e0103c1fa24f2873b9ace66f380f8000c020205c1294, 0x5857adcc569bc4187f26ae9000a048000c1b8a886841e8450e01518141e0a240000a4f249d49a23131080005157e5c6756d3791225140d8003e0407858437434bf136f00d85c4617, 0x7800b66f0c824000403004020003078500402a3d44ed605d032a6020000c1e0207c13327cbe0384ea11bc1f6d020000c020f8103c178a86c42092d9bc49739aa1e6f389ccee781d, 0x6dc6e3a1326311d3228fc8242050000404060483ec8ed02858d239b89102ef011bf18aea20ba5e4d52408884fb6334cc22e0d030d8a40992cf213001287eea0b800c773998e4887a, 0x100c01010151e5768b4ad6cb2d9541e2f2254aa669aa0e6aafc0bd5816d65190428f2ab908f6b305014000104815f2f8270140006010241f64768142c691cbf2e2f09d1122514, 0x8e97806103a229222e24a90060002004040561dccc733423ec9c7506aec206c5e05428444f23c16d344861cc9f18098ee0f00018541a1002c01030502800098241814000081a1009, 0x802c2000010100ac331dce660a81402857905a18e20b00004040402b0cc7739982a0500a103cea0d47b4e922bb8064d61000004040403015867506a3cc7739982a0500a1085b71b, 0x1820c7730540a0142079d41a8f1789da65d15860240ebb1c98489089313e771303c00010301004056198ee7330540a0142079d41a8f018405e2735b4c561811340e49f1280c0003, 0x800240008020141a0a0000c026a040000601510140001010100ac331dce667506a3c15028050806080782da65d15860240ebb398e4716122422304f9dc4c03000040c02020158733, 0x1c824000205014100300812d87ab588e2b7110d08383975d7adcd304dcd0ec5a9bc6a80caa9fd055624b85223619050e75702000120304014040ab65aee31510d08387a11c1e0b02, 0xa64e2733b9e4f67f3e03000040a0200c020b263140e2a7e16c124818b8012000300c02040102a6ad16206e6f389ccee780918b8016484c16c160001805b2e16c380780b00028de69, 0x8000333008000373010000a020080ea4edafd9ec006a858ec2dcb10040006020180004018200a4475db45a040000814030581a74078834836060000c04010302c13409abf2d537, 0x80204]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 1581345 517792 autsM_0 autsA_0 autsB_4 specs_4 [] 9 9 511 63 328 50 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 517792 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_0 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,5,4,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1693344) = true := by decide
private def ptags_5 : List Nat := [0x5e471000564710005e27101c01d18b, 0x5aa71000568710005a671000526710, 0x5e2810005a2810005ec710005ea710, 0x5a681000526810005e481000564810, 0x5ec810005ea810005aa81000568810, 0x526910005e491000564910005e2910, 0x5ea910005aa91000568910005a6910, 0x5ed510005eb210005ed110005ec910, 0x5e461800564618005e2618005a2618, 0x5aa61800568618005a661800526618, 0x5e2818005a2818005ec618005ea618, 0x568818005a68180052681800564818, 0x5a2918005ec818005ea818005aa818, 0x526918005e491800564918005e2918, 0x5ea918005aa91800568918005a6918, 0x5ed518005eb218005ed118005ec918, 0x5e452000564520005e2520005a2520, 0x5aa52000568520005a652000526520, 0x564720005e2720005a2720005ea520, 0x5aa720005a672000526720005e4720, 0x5e492000564920005e2920005a2920, 0x5ea920005aa92000568920005a6920, 0x5e2628005a2628005eb220005ed120, 0x5a662800526628005e462800564628, 0x5e2828005a2828005aa62800568628, 0x5a682800526828005e482800564828, 0x5ec828005ea828005aa82800568828, 0x5a2730005ed528005eb228005ed128, 0x526730005e473000564730005e2730, 0x5ea730005aa73000568730005a6730, 0x5ed138005ed530005eb230005ed130, 0x5eb240005ed140005ed538005eb238, 0x5ed548005eb248005ed148005ed540, 0xb1062010a9062010910620108906201, 0xa94620109946201089462010b906201, 0x9c46201094462010b9462010b146201, 0xbcc62010b4862010ac462010a446201, 0xb9882010b1882010a9882010bd06201, 0x944a2010bd082010bcc82010b488201, 0xb48a2010ac4a2010a44a20109c4a201, 0x9c4c2010944c2010bd0a2010bcca201, 0x9ca22010b48c2010ac4c2010a44c201, 0xbcc83010b4883010ace22010a4a2201, 0xb9ca3010b1ca3010a9ca3010bd08301, 0x944e3010bd0a3010bcca3010b48a301, 0xacce3010b48e3010ac4e30109c4e301, 0xace23010a4a230109ca23010bcce301, 0xaa0c40109a0c4010920c4010b524301, 0xbd0c4010b48c4010ba0c4010b20c401, 0xbd104010bcd04010acd04010b490401, 0xb24e5010aa4e5010924e5010b524401, 0xb50e5010bcce5010b48e5010ba4e501, 0xb4925010ac52501094525010bd0e501, 0xa4a250109ca25010bd125010bcd2501, 0x925060108a506010b5245010ace2501, 0xba506010b2506010aa5060109a50601, 0xac506010a45060109c5060109450601, 0xa45260109c526010bd106010bcd0601, 0xbcd26010acd26010b4926010ac52601, 0xa4a260109ca26010bd126010b512601, 0x9a5070108a507010b5246010ace2601, 0xba507010b2507010aa507010a250701, 0xacd07010b4907010ac5070109c50701, 0xb49270109c92701094527010bcd0701, 0x9ca27010bd127010b5127010bcd2701, 0x9c528010b5247010ace27010a4a2701, 0xacd28010b4928010ac528010a452801, 0xa4a280109ca28010bd128010bcd2801, 0xa4a290109ca29010b5248010ace2801, 0xc000000040b5249010ace2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x89c0000089400000774000005fc, 0x8ec000008dc000008c4000008a4, 0xab400000994000009140000090c, 0xaec00000adc00000ac400000abc, 0xcfc00000ce400000cd400000bb4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xe6400000e5c]
private def c_5_0 : List Nat := [0x10c8e49255e4984d27941c19839763ad096000214f25b46abce14b94532ab27aa49a2f4da9d4a675f004cdc064163351c0a998010a521aa61840a322c26600924962e008bccd0a85, 0x650010a160fbd9300d0890a24e6470cc660083b38baae465899c0042c62331800214da414b96ec2f1310a15c8c3bd89de7283d8c0142039d94b62001804cb21f101796100214f25b, 0x76209091519800511a8c2f06626778cc0085a10a23518491eec6ca392b96c5d503683e614c29484ce19a39a83d19800844b66b3801421446a30923dd8d9c775717594a06d1854a33, 0x920010b232cb398252094b6141b41c4e2c380d246320094cad94004296cf35f10d8246928b8cc41264c49c8528471c19ccc1e8f40085b19ec503310c8e49255e4984d27941c19839, 0x44a61be12924a62263971fd99307e8200cf65420e64ea1209000121004134a13433010f641c58349b5111652006fcb615119220c20ea54496652400225302492801b6f398ca65f2b, 0x2253022848010a3d91af125179349e50ca1225c824a46b3072518ac4e5a16842a1520f0d424b80042c8e2f2693ca194208ca60e25c6689036828acb4330a4d048aac1120019a20, 0xa9946a4df15bd00085468f92f1f250ad98512ac54ae870fa9d50a950025e800429462a842b869ea0f08bd180052ec0d5c090480224f58c81d5cf500174cac08c8010a591c9555855, 0xf08154870614432578a854001e102a9becc0a04014067e83000852e0f52e5984bd29751ab05404020000818f801000a4350aa242a00429707a972cc24828d8c46e3af4a65569b54, 0x57b826757ac564975aadd72ba5708019fa02002a9501204579ec832b8010b518fd4298f3a7d383c0042878151fa8531e74fa70280014318ac18af0e829f00a00214045c1e904b309, 0x8a8655412043d9e80008019fa7c3f418b800108ad825700214824a662bc3c3d0010076558a8780085ab55e515893c5e4c15002147a5c8c46e3a020ab04150921238443e0f18c167f, 0x7b0f016004280aad2d0ab2a4f268b8f4af5f60a5de81500558c67f7a3315e3b15c547219483d001562e2a95012043d9e81b0b381f0ea399f1fcf400216acf4060f11c89213d00084, 0x141c198821db819cde321fd12805804e24fb4b0c0faad59b2c8e0b000558297319fc48102e331041986b280123552404824002142a02afa218263059fd5e5c3e2a9f02009020a489, 0xa5ca24f268b82c422b6f828008505164821528b30954b9449e4d1784d7d1a0c058010a1505d2e51279345e30578dd7d111d60828c7095790a668e1102800850a80816402bb28b679, 0xb1c44442f3422cae003184222220010198df18c445e154b83020940a8010b512c929594c7993e9cb50a8010a0b2887816001dd45829718c46142f080d1200b002142a0a20945984a, 0x1e9c00085055429f5194531e727a749a2e5b0021415510115cb62810c5e4d27941c1983b6f0c4f2ba458b61e5700241742d890c01e91458004c39759e40085055429e0205b7c2a31, 0x352404e254b3757ee52d0e0e2c8813f49c02003b5e43a4832d2000261c92c90001c0af5f0500a3f1d8dc607a9712064211184205050d458010a511e8f400852bd7c140260b7ca2f3, 0xa1104b24a57b307a515e249b6398ac4c36840b23d46a854a824a093f8be1a0a00214ae5b0110494af01000145b8fc763718459c0af5f0125c481088c3d0212169717ab75d2ad5e30, 0x18b79ec2805a5cfef441381f07812000483b0146a3142608a14c796f2e85b121804522390000a3518a12f12439123044cf1739ed04ec12000722f6e8992e1b0943048004280a3518, 0x48a944a0c0021405428d4601424661f018925e099e2ef199dcf62057260ba4267369a88e291846ee7742ec70390021448cc0110160424483050f1131d5720c0025c180c000907639, 0x368e582f7b0bc45077312b81800b19b40542318e480314708840aa1c800051a8c50978921784a22390002848028d46284cc3e03178921cb052e2f0902222f67e1fc0cf85220e2c1a, 0x2d800da0a06220051a8c50924201e939ee630908a22a1340f40020a106c9c60523bc32578aa089c006a981d8f13d15c00a10cc55aa8227000f80857189e2753033c7a0005008480c, 0x3e075ee790021504527bb08f832581e00085015094c7b550281888381b59ce066a61007c7dbdc08195195cae004280a84636d96d54a6111ed02c270148e000319b44012114454268, 0x441c07a6d0150954a63d8e0a8cd3e3dc32d57618070003c8fc78bd7b09ceef05b9c8a800015094c7b550281888380f4db1a8c15cf079190fc78c25eae957152a06471161c001608e, 0x1eab8af1206a3d46a854c946e528a44c307000044d2a22b800051a8c5087ebd478c01b121e800140c4400a3518a11b47a701c0809c8e7b8fcf8085ea3d9a3c7b0c01b121c000140c, 0x1ba8db80d0e800f67761260d6800eb2e16830e8001838579f014880146a3142581c154a649018ee3f190f1fabd5d2c45c78890b800f665994f000429f1600a06220051a8c5084008, 0xb21d2c7a13bb85c004283070af3e00a3518a10759cf866990d68087c485caa4903c60910e800140c440801089570f45c004283070af052200542171083aa610021123d571b96325, 0x79981cb15188c1e000146a314289315c20f118b9520f0021514bb1d0ba2d144114476880daa832321bbfd6e061700008371b8009a734c0dc010166818daaf190005c3a170010653, 0x1e45978ae0d2454aa212985e22e002143a0c1c2bcf80a44008840f1002112987b1ec36e4323e1063c6a2b8dc0f00214841d060e15e0a4400a3518a12a94c92031eceefc61261ec64, 0x107440087b06c5c424c224f6e43fbe1063c6a2b8dc1d00335602e1700284aa530400c777e074000c1c2bcf80a4400a3518a10741ecd580b94c922a03c00028d4628420043d83683, 0xb261d4d42f028001d0503d820c4408820af88970fe32000281ec106220051a8c50902125529924102e2bcc70f16af4602771874000a0622005421c2bcf80f0ea04245c5503c0085, 0x4280a851a8c45e4d27054aa5820043ea0cb696cb80d30544c87e8e449081e004280a851a8c45e4d27054aa58db96830008501508140c4403d821d192a950202dabcf808173d8841b, 0xd458640042a391242170001e0a0146a31425407c3a8e153e96c63202343a000150950a40500e0905039d14a2a0021405425407c151a8c108da9844a691a2a2025d6c4f01c103a00, 0x48a95e2bc12814000a0146a31420787464360f80c5d0482ad07e05b12f122a5788941e0007828054251aa40f0539300a04c4c8d8000a0146a31427d2d9ec6346900762e0fa3d5236, 0x9349c152a9603c0aa3548740f0739379c81a31cb604af288900a0007829f4f61918c36cc0e8001e0a0146a301f17015f4b6319015e050007c5c0a0146a31421500e0f045a016c43f, 0x469005ca68bc9a4f2a961f8ee17a802c2b4f058010a972c9fe5af861144f4ea5385c2e0003040b8f93f888008557b3048510f0740085015080aaa208e44488078010a02a146a3117, 0x9349c152a9618e5a8d18af16c2f3f3f5f0526393d2e773abc4160042828051a8c5080aaa532481e1d11234800b19a5df5062c9fc9ec7560bc0a004280a851a8c015240f052a83a22, 0x500a3518078cde2263aad42a0002a0405420597024aa058000a810500a351805b6c1e315e0bdc4155b1f8160042be0a4fd6393cea970a8010a8d441041e00428150202a146a3117, 0x146a3142092a94c92080c43a63878b57a3013b8c0a00428301402a1104a2cc05b7c2a173bc180c755205400850a830a2416602dbe0a015094cf1041d60c1700214185120b3016df, 0x101404008d46014150283d2f63120cd98f1131d56a05000541802a1015820b7b89104af3693954a60c9edaaec30014001502b041402a101a0c083ba981600a1018eaa4030001605, 0x57188dcda30a942af60ba1106d407801d8ee0c05c006b34b982a00060287c7c131d5720f0002c0a029c02c000c4282e6e0b0002d0b360600004059a82c000202a281400014d00a00, 0x839c806a30180004053dbc02a9f0bb2ec47283874000542a9434e87714838980b80004050502d0a0c311755ecc4e4fc693b9f4f02a00428301405251f12e881f2c01ef1521dcf628, 0x1414f1533c1461f112387c8d44121806a2b836242400008dc6f6d35cbe220003c3a2231054c2af77b4050263b1d1701d000080a0f0eb653e03570a04e8d5e98046ef110000b62, 0xa20904c2a16a34de2812000142b1a3dc5a0002a954ce9740685400050143a2478a981e22142bd983e130d11cb27487c385f54b583426000080a60b0b5d104860464d512348453c28, 0xaf090000a8c0780085050080a1d4b9641f43a20f8562d44b7c3c1f2aa8d50a94e0241200050080a0fa1d103aa678891b26057b305ae9150ecbeae682780e1d000280a1d78a981f43, 0x28bdcfe266c920d4c00e0010a59231a18e2600078040a062140aa6048752e59a1d12391e90486aee9acd6ab75cae89126a354c8a4a1a0e4504c5360070001a08c38fe80890980016, 0xea5cb20fa1d1198f73fb084c7a6cbbde048111845087138a56628002140a0a0103deecc0ea5e87443f899b26a0e165847a53ba806167b0a0000a02a14041d4b83e8744530251a1c, 0x621496597c334fe66223141e0005a14180a010168744a283c3a972c87050519dd1a79479f522922b3d2605c5d4f80c121f5724c4609000080a9c9f8b800a7a50ac000505214041c, 0x308194aee808602a0005a14193b9f4f0460001014140c42870f409a1d10ba9f102601e52abb4eb224ad576b75c0e800140542808f409a1d11529c2ea7c409807949a61a41c503800, 0x6214144b2c8703b3f11b61ae7a04d0e88247c1fc58c10a86c2e167b984bf16031ddd81a5cab92a01008010a022920da4240032dec6b0c00012080180c000202875b07a04aa93e15, 0x62c11c7c02039f61500028040504d0e887a0e075aed800a618420071fd3f123099cd2c42291d8c0100014140c428703b3f1182687442c92ca4f8669fd8215018803001008000a02, 0x80a0aa1d128b46a4d1e901c00030ecd13e1f60e18000080a0151bc1de096ca7cbe034f32c341b0b4582e0005014040151bc1df43a21fc5815113653e5f01b6030660b3702a00, 0x118a4482501bd824010001404017805cc29e6c28c1203129e1ed120880c001b0b06a2c250021c48486189000874610c480006214967c0c2256604138960eb83a08c000a583e06a1d, 0x11528381d1a9f096032fa75aa197b849bcc01291d3615000080a0153025b09e12b78241132c480600050080a8506026874400bbde0a3a50542e61113613c180e074f84b16abd8462, 0x30000a0c00bc54c090d8954a222f85deedf3e0199e0600078180a028093ad7a1d10583e00a98131c8f48242122e3015e4821c895617000290a0c0101687441602402a6103c5e0a3, 0x5308287448e47a41210a819b0033705c86c08c848af12018003c0a060080a015302687448e47a4121032702e43600483006001a4cb120c00244860b8000a01530240cde09034d312, 0x1b65e343a24723d20908480c5f6c1118a1706818000c02a1402a60484896a515044a5127c2000c00028310a0900a9840f101a251c4b1112454c0291adf00300078140c028081201, 0x428187c036c805e2a604b4dbccb090215ef730145820d00078040a060150a0900a984143a24723d2090a24b2066f300365a6485cac168b018001e050300a850102402a610224b28e, 0xa1d100c2c1f00db20178a98131c8f482421b0ab0822f83e2bcc0180b14c2e0300030f900751cc30004283096587c054000a010140c036c805e2a61aa0c55142f8693c11000141402, 0x1a834000c4280c96526682c00061702400060080e7a060001818859e01800030082e7406000041739018000a0a0650e880900a980c2c0686c22037c300f8127b804001e01014140c, 0x2e9894e120002802034283020112c928a3097bb30d0263f84e221000004149744084220000828188501824040510424b24b293e19a0f33112210f62840cea84f0942000018299ab0, 0x2808128501828209f3702c1a71611f212aa0a3dd08511a065aac157bb0c0120000d0a0c05004120208364dc1210424965266840000c4280c020a04844b24a28c25eecc0f9a890c0, 0x4180401024160d38b08f8f7661fd03116f3d8d07d6cc1cba623b3c80c0001014140c00a140606048413e6e05c241a7c38b08241128b3090962e9894f400203a82be02000020c, 0x7bb304c6c02000080105214180901014166e65a7db21110022124b07911f0668843d8a6734279a0070200018014280c140505836127c38b080c511a0455e200a2a9821976354c00b, 0xc0ecc02000020c4292806000084402000280440010000c140184804000401a14a403000200a024f8140006049b81000038180c000200d040700024040c4280c166e6c8109451, 0x100203031b0020002008060113004000303bdc060004009b202]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 1581345 1693344 autsM_0 autsA_0 autsB_5 specs_5 [] 9 9 511 63 274 41 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1693344 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_0 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,3,5,4,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 517792) = true := by decide
private def ptags_6 : List Nat := [0x526710005e471000564710005e2710, 0x5e8710005a871000568710005e6710, 0x5e481000564810005e2810005aa710, 0x5a881000568810005e681000526810, 0x5e491000564910005e2910005e8810, 0x5a891000568910005e691000526910, 0x5a2618005ab410005e9310005e8910, 0x5e6618005e461800564618005e2618, 0x5a2818005e8618005a861800568618, 0x526818005e481800564818005e2818, 0x5a2918005e8818005a8818005e6818, 0x568918005e6918005e4918005e2918, 0x5ab418005e9318005e8918005a8918, 0x5e452000564520005e2520005a2520, 0x5e2720005a2720005e852000568520, 0x5e2920005a2920005e472000564720, 0x5e9320005a8920005e492000564920, 0x564628005e2628005a2628005ab420, 0x5a2828005e8628005e6628005e4628, 0x5e6828005e482800564828005e2828, 0x5a2730005e9328005e8828005a8828, 0x5e6730005e473000564730005e2730, 0x5e9338005e9330005e8730005a8730, 0x5ab448005e9348005ab440005e9340, 0xb9062010b1062010910620108906201, 0xb9462010a9462010914620108946201, 0xac462010a44620109c4620109446201, 0xb988201091882010bd862010b486201, 0x944a2010bd882010bd482010b488201, 0xbd8a2010ac4a2010a44a20109c4a201, 0xac4c2010a44c20109c4c2010944c201, 0xace22010a4a220109ca22010bd4c201, 0x91ca3010bd883010bd483010b488301, 0xbd8a3010bd4a3010b9ca3010b1ca301, 0xb48e3010a48e3010a44e3010944e301, 0xace23010a4a230109ca23010bd8e301, 0xba0c4010b20c4010920c4010b4e4301, 0x9c904010bd8c4010bd4c4010a48c401, 0xbd904010bd504010b4904010a490401, 0xa24e5010924e50108a4e5010b4e4401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xac525010bd8e5010bd4e5010a48e501, 0xbd925010bd525010b4925010a492501, 0xb4e45010ace25010a4a250109ca2501, 0xa25060109a506010925060108a50601, 0xac506010ba506010b2506010aa50601, 0xac526010a452601094526010bd90601, 0xbd526010b4926010a49260109c92601, 0xace26010a4a260109ca26010bd92601, 0x9a507010925070108a507010b4e4601, 0x9c907010ba507010aa507010a250701, 0xbd907010bd507010b4907010a490701, 0xbd527010a49270109c9270109452701, 0xace27010a4a270109ca27010bd92701, 0xbd928010bd528010a4928010b4e4701, 0x9ca29010b4e48010a4a280109ca2801, 0xc000000040b4e49010a4a2901, 0x5c000000440000003400000024, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1cc000001b4000001a40000019c, 0x55c0000055400000334000001d4, 0x58c000005740000056c00000564, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x774000005fc000005f4000005ec, 0x7bc000007ac0000079400000784, 0x8ac000008a40000089c00000894, 0x8dc000008c4000008bc000008b4, 0x90c00000904000008f4000008ec, 0x9940000092c0000091c00000914, 0x9b4000009ac000009a40000099c, 0xa14000009fc000009e4000009cc, 0xa5400000a4400000a2c00000a1c, 0xadc00000acc00000ac400000ab4, 0xbb400000b0400000af400000aec, 0xbec00000bd400000bcc00000bc4, 0xcdc00000cd400000c1400000c04, 0xdd400000d0c00000cfc00000ce4, 0xe0c00000dfc00000dec00000de4, 0xe6400000e5c00000e3c00000e2c, 0xf0c00000f0400000efc00000ef4, 0xf4c00000f3c00000f3400000f1c, 0xf8400000f7c00000f6400000f54, 0xfa400000f9c00000f9400000f8c, 0xfcc00000fc400000fbc00000fac, 0xfec00000fe400000fd4]
private def c_6_0 : List Nat := [0x20596c0d26b812cc00308f86ca3b2800c264340dac8003f1fc3563003eec36200185d90c90501c6fa20582c200308f06ca3b0000c8700ebe801409a48002120532dc60071be8c261, 0xb19c0fe7e02361900d6d2d2d45b2d1997aa3249980064385a04ecb2ab09865bb5000c362b19005a7034da17abe2dda400643807ed0006934c096700588c3633f9f82ae21f860e273, 0x6d035badf26040f00d00588c366b1d90fe7e710fecf6933188de9d38da0e44413a653410330016ecb2b9c801623f1fecf63b29c0e61b390f4ccc9500401a9c642cca458519980162, 0x1d81ce60400588c3633f9f8de71599a57aef643c5e06f005a2d4b264000f269b42f400ed772cc0061723e9cae638802cb6069b58086f00588c366b1d90fe7e311bed01f200d96e27, 0x1a8ec7ea233000c2471b1c07a00385a04c2f00309865b130011c8f198340162309f8ff63b2598cc0d379005a2f3801166695ea41df68782c9e2271315536cf1e810006169811b2d6, 0x2e880001f239550c6a0058830045903128472ab2d0c4616b14405b352f83432358800061b1590e07159835de2fb43c07af133320aa73232fd8a5b5f0c8306b0c000a846539180061, 0x29a0d5219189acde00308d4989c35002c4610c010412278ce9e13977ce16737924d64b2693ca6552b9600c8c9423a183a20000949a8623000300433080d4944b8318e0323135bade, 0x434d44000f1210ea9000804c1f0c0110ca206135bade2ea880162100983e8624a7e230d0232cdf128a45a311a8dc7a3e71361f03ca20000816cf38800c3620c4421f0e352a9603f, 0x430b41a3200588300410289280c5931e3e038f46d524626a8d0caa6d064646b10002c411159ad5400b1446251a8a4622ca9005884018020983ea201a7d8e49549f1880b2dad4f617, 0x2325040180211e222624a7c066f892891e71401b0f81a109ecde006eb7a248e478a14400b11848c9423898929f394344110879be1c0d378004018020318e0319135bade2e91800a3, 0x1a7d8ea9879a954662aa721a26870351e88150d10e6c271216ac42d9ed68170c001aed62e2a80061b10ca6b31982a65d3696955520019035128f3315506261a21c9c485c2a40162, 0xb208166ef783c4605713010000d5500d6e27590c1145c6c008ac7d180001ab713ac8662b483683c30600c00061724b9cb30734c44020000943ab710000c36202440302023250de32, 0x1918016230d058d42a1d1a894518000c3648ad86821858c45ed1359835def017d81e6f50c000c3611ea8c30b377bc1e3602a9c03000a13eac01800186c4040c1006d6051cb55403, 0x30502ac6000556ae600058808e07097c3163a451c60463013528cb2a80d749f24918016223011c0e12f862c6a301a7d8e0c352b0c0ab6d938c000b118408e07097c31631b58146d1, 0x3ea21156a1f59546ad5714c7c00afda0703e2128d14000a221100001831968800050842e321f400ec7dc32686635190e01d3780006143528c8e6a0000c28a35b934d40021594cc00, 0x4723c66640185146cb268f800617a3c9e0ef599a8c8700e9a80061a4ac694f476bb9e4ef7828400f67bbe13e0030bf5ff01814120b078457cfa5624284ee1345001787c099f4015a, 0x3491c001d23954d2a31711c00613f1fc354196b1a852f34cc2d1323ccccde00309beaa3ea0a798d2da13da5eb3983be64f099bcdea3e00184c1591f3e6aa8a8827d430f331aa1b0e, 0x90299601000faaa7e3fd243447329d2955f349bc4a72211c0acbc3e3102e5b5d8f800492b95890a62b0004a1d39250846f00190d03834800fc7f0d454cc64381bc8eb1889e62768, 0x3b9042e9b5d83cb4c923801787c6205cb6bb1f000e90809000c30b763edf90c9048669407fc92012581c9a0b27834a2552b96429c6fa1c10878a3050007cec7dc324134a0199f401, 0xb81936c90790400cb51934ca2534ab55c533a000155d8591dacd72e11c00611e190e0558891e2b135ed641a6f23802b75a37800c2551e195fa257fc0609058384abf093f8f890a8, 0x10804000b09b6c8e003082a9241632c69465238f5463c2a9c08200211905c0d23800c20aa0c2c8e7421190e02e42036be49a13904afa72b99faff80c120b07849fc7c48541dd4c41, 0x1090400e3b1850180e6e82806a326a79140a00185c76306039bedd66015464d4f1944881460ec140030006ba0aaa906c75937852b8840657d6ecb23a0034056b154fa7b24168ce8b, 0x5bb2c0ad96b0ec78554e2c4fa7b2db083e1e419b0480a0038ec614052dd96410181426474235924492aaacfa4805000c21a71d8c28b76580c0ad96b0ec78554e205627d3d8911e6c, 0x1350140023be53f414219d12486023892a323800fac02aa3800ab542849a89005091267005056ecb3921092ab241f4ab424491c00e3b1850184720800c2e3b1850340aad2201847, 0x5c8f40061313e53f4123c41130f345901b42874347a6a0e8f11481120717247001846a3b53a28004d340344a6800319428900279144700004c0e3b1d56b214052002641ad2488e03, 0x802c168b5248d40030d253c657eb9294ff72baa02e9813a1ce6800186826223a10cf5f1ebf5ff01811f490775404c8e0030989f29f88226c90f340361d0d1e875f43c45204481c, 0x10800df5a44576bc3d00456c349a0d90302e06d0a95131ec4484fa050001401763ee1934a05903a2d12adc0200308280355a091dd668b20b8d52d6350a5ef659cc1df32784cde6f5, 0x8bc62331c824160e123ec7490775404c420030804c161aac401563ac8507af94fa261e21ae11c06cb519340200aed788e0030d8c29414403082675bb2d00550d434fa7b8723cd821, 0x1f120eea80b86d766d3988c483b45b41b25c0d800c2fb32cf276fd7f3fe0302824160e1285c26c669129e4fe745b8f890775405d76232d22c7a0030beccb3c9dbf5fcff80c0a2313, 0xd8bdd6421e1d0020030bec43637ebf9ff01811e4ff0482c1c24659e4ecc41b348f44a1b001c884702b0f87a0030bedfafe7fc06050482c1c24659e4ee17093f9e6c669128f48470, 0x6f1743000b101292e07097c3163a451c6046588f408001ed287a00009869954a6d4a9d501e802c40100800c001ac554fc7f703842a010018402fb32bf6ab3c7f1a276ff80c084363, 0x4a21892b21f02ce29b67c2c8c762991d5e3d0012c72952380032066991801624a12500770d138ec9b258e46e951f000c362b1811fafe019558e94060f400b7659546000b158c18dd, 0x4e940ea430ab882a0056ab8a63d00588c2047ebf9ff0132cd677369e40e0b06090f5f4401e0c1464f6eb78ba1200186c40432cee79359b3f5fcff80c0e0b060958e1218181005a3d, 0xaac98e64b18e4ec1a08a01b4020b865a802000f4924f299495e484b0dc72991c802c40427854a43a3b0442a00b1048086512974a4df3b090206e1d002c43827811b4991d110ec98, 0x328099615168190c0200588c202658548094021945a3d03124a6b2579393637238180162021d87a0265a50c849b186832b24028016066781800e07097c2a00b1048086512a187a4f, 0x2b848ca6403015b23b4e20c480600186c4047ebf8043c4a01ac6551315d8e803d02cb6db3d8202ed303000c36201011fafe2a898ae063d16cf6080cb4c0c00010142cd203002c404, 0x23f5fc021e250aa262b8183e0b3d85518911d8ccc68b03818000130d88240432bf5fc021e250ab53a95469f4da5d240c2d120b1b8150008cb48b05802c46101011fafe1e250aa26, 0x30d88080d12cd676189b4f1f53d1e4fa453f918180002b1184083c7f2a9fa66b2188060400588c26441d8c06aa460ec080030d8808657ebf824021e0184a64b183006c701002c461, 0x308181a259acec31369e3e83a1c200b1821200588c206092191a153220c303b26bf9fa0600588c2367e8f5fc381da042a00b11840c910689453359d861bb369e3e864361e93c2400, 0xc800c29a670ec320030d88043c7f2a9fa66b2188061700008c362032182b6432195fa1b1e8b1fc40278e1aa3b49268922460cd4a9360b002c5630c0309a651237c1c503a8540162, 0x6fb396c5d2a33410593d81801623085cc96301aa90910878644434478921cce8695076554b8640082438dc4400015882e64b180d54140c93048ac478c4543466a6568822d0888a97, 0xc19442241637d9cb62e9519a082c9ec3600010502800308f02e0030d8ac60355031bece2e8ed9a9304164a87b0b002c56309002c402030482c173258c300c0a80d54193286c482c, 0x66820b8236c8c454375a25cb4150004806aa2a020b2321b802c47b19000c23b15000222a118a401623588c0162308921cce868ec38930e000c30f11002c510108000562b180d540c, 0x66974225e660143813650250a4c288841200b11d8420015024c60900008261300589001c0004806aa0b971b22a1ba0d2e1f2a89836000b04806aa0b83030140a86c42220e1315829, 0x308fc6e006eb78ba36001846c3100008cc2e00185e02900185de2200589661c000085c1b00008140a00589fa1600185fc150058a5a110005ce02f2a8300006090601803550582a1b, 0x60000c09060442aaa0b59014270d880382214bc45e2e188ad34371aab01200308d46a000302418150b5904e360d82822200e08852f1178c5542e261e158374e91132101588c5600, 0xb0942a0e122345483318e13a444c840a421048006c0c268582a11128f412066f940400e321a5d69a158a86e2e6a8380061200b80162340ac01623a88001623284400090328d0c1b, 0x18098920e08068644b2d2941c00b11e820000304828b76580d543013124945852038000c070300061728380061720300162888240006060244e4f1e936c8180300018091b1347a11, 0x550c04c1809885b61a2d8c8100f668200006090519603550c16e260c08420c40d0143c3211b31205a1433434000110442000c0803c1800588d82000588f8180001824145bb2c06aa, 0x5b86c5a020518828020000884020001808030e034441b148c1e2080001806e60603436b70f89808000359024146580d543004b98180e040111e341008432a2018000c120a2dd9603, 0xa98040009044481200018241200020180630810280600040b85a640905014000104410000180810030058a020800010060801800c2ff040000615020000416018000c03020203a94, 0x50102e0c000080ccb05000020a01000020200802c54901000020804d2c0200008100401001869a02000040602a780400010180aa20100004080c00800c352060001208008040001, 0x458240009028cc12000300522090001412080f818000c008100464418a9b20502800060805014b010028001206011c804000400c4c09000080cb7040001208008080c24163700200, 0x24020c0101c02000100c6402000180a0204028160200010026300800180415010000600809180c000240c02]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 746529 517792 autsM_0 autsA_1 autsB_6 specs_6 [] 9 9 511 63 292 40 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 517792 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_1 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 1415088) = true := by decide
private def ptags_7 : List Nat := [0x526710005e47100056471000524710, 0x5ec710005e8710005a671000566710, 0x526810005e48100056481000524810, 0x5ec810005e8810005a681000566810, 0x526910005e49100056491000524910, 0x5ec910005e8910005a691000566910, 0x5a261800569310005e921000569210, 0x5e46180056461800524618005e2618, 0x5e8618005a66180056661800526618, 0x56481800524818005e2818005a2818, 0x5e8818005a681800566818005e4818, 0x524918005e2918005a2918005ec818, 0x5a691800566918005e491800564918, 0x569218005ec918005e891800568918, 0x5e2520005a252000569318005e9218, 0x566520005e45200056452000524520, 0x526720005e2720005a272000568520, 0x56492000524920005e2920005a2920, 0x569220005ed12000568920005e4920, 0x5e2628005a262800569320005e9220, 0x526628005e46280056462800524628, 0x5a2828005e8628005a662800566628, 0x5e48280056482800524828005e2828, 0x5e8828005688280056682800526828, 0x5e922800569228005ed128005ec828, 0x524730005e2730005a273000569328, 0x5e8730005667300052673000564730, 0x569330005e923000569230005ed130, 0x569338005e923800569238005ed138, 0x5ed14800569340005e9240005ed140, 0x890620100569348005e924800569248, 0xb1062010a9062010a10620109106201, 0xa14620109146201089462010b906201, 0x94462010b9462010b1462010a946201, 0xb4862010ac462010a44620109c46201, 0x9188201089882010b5462010b506201, 0xb1882010a9882010a18820109988201, 0xb5482010b5082010bcc82010b988201, 0xa44a20109c4a2010944a2010bd48201, 0xb50a2010bcca2010b48a2010ac4a201, 0x9c4c2010944c2010bd4a2010b54a201, 0xbccc2010b48c2010ac4c2010a44c201, 0x9ca22010bd4c2010b54c2010b50c201, 0xbd483010b5083010bcc83010b488301, 0xa9ca3010a1ca301099ca301091ca301, 0xb50a3010bcca3010b9ca3010b1ca301, 0xac4e3010a44e3010944e3010bd4a301, 0xb50e3010bcce3010b48e30109c8e301, 0xa20c4010920c40109ca23010bd4e301, 0xb48c4010ba0c4010b20c4010aa0c401, 0xb49040109c904010bd4c4010b50c401, 0x9a4e5010924e5010b5104010bcd0401, 0xba4e5010b24e5010aa4e5010a24e501, 0xb54e5010b50e5010bcce5010b48e501, 0xb49250109c925010ac525010a452501, 0xbd525010b5525010b5125010bcd2501, 0x9a506010925060108a5060109ca2501, 0xba506010b2506010aa506010a250601, 0xbcd06010b4906010ac506010a450601, 0x9c52601094526010bd506010b510601, 0xbcd26010b4926010ac526010a452601, 0x925070109ca26010bd526010b512601, 0xb2507010aa507010a25070109a50701, 0xbcd07010b49070109c907010ba50701, 0xbcd270109c927010b5507010b510701, 0x9c5280109ca27010bd527010b512701, 0xbcd28010b4928010ac528010a452801, 0x409ca290109ca28010bd52801, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0x13c000001240000011400000094, 0x17c00000174000001640000014c, 0x1b4000001ac000001a400000194, 0x334000001d4000001cc000001c4, 0x5740000056c0000056400000554, 0x5d4000005bc000005a400000594, 0x674000005fc000005ec000005e4, 0x6bc0000069c000006840000067c, 0x89c0000089400000774000006c4, 0x8bc000008b4000008ac000008a4, 0x91400000904000008f4000008dc, 0xab4000009940000092c0000091c, 0xadc00000acc00000ac400000abc, 0xb1400000b0400000af400000aec, 0xcd400000bb400000b3400000b2c, 0xcfc00000cf400000cec00000cdc, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe3c00000e2400000e0c00000df4, 0xf0c00000ef400000e6400000e5c, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f84]
private def c_7_0 : List Nat := [0xa86cf34e62835f26a7d344bef900120fa1e3f210834e0052e7549373c94c12a480274f751d24e0f25304a96009d3c54a11a48028e7c95caaa548a4d2e994ea7d42a31000440f87c, 0x86ab03614861dd88473e8c0401f40ac10a0720acc8e006a3f4b33d000f086d47c80275495652dc53b79298f21b0abc5e0f9a7365093f1087a7ac26c8002a512a20da03102ad29c00, 0x87ce9e2a50a1e400e2884e91f4ba4ab1b26e78a94f414781e50a557ccf5ba472c91c013a4d28ca4850052db26e789e8f2e2884e91eda703e67a59239e400c79d1bde2a53c9e822f2, 0x4e150f2009d23ec0e28811cf2acb3596c87ab1d86c447004e8f2a45611dde893d1b842a645064f4009d1e512a45611e1ef1529ec32f245888f40023bbe1f3a3c9b9e4a60a9e40047, 0x108bd6e7a004e91f118944cf3349a91d4c9d381554ae10d148b6c31f26486461fb50b60031954e0092db11ca14681ac08fb599286a7f2d80274a44d9e432a64e954f2009d26d48a5, 0x88c4a26790da94de6e23829ccee0a82de89523168013a47c4625133c91cb61b52a70e0547098cc87a051698ae60ab41ba6a028bdf4b45b928747e2a000c8513195186e31e848fce0, 0x1a800ca6e3d04428f872004d20c2f2cdf6c41a928fe9b00395a20c02005fc7a00151ef3a47c4625133c86d4a6e37968b6f67a054b40023ce91e78232558e133ac2cb6002a3de748f, 0x60a988e508928a4546d8a8005232ac566012a0008f3a47a88b23c31264950d6f9e094009d23e2312899e4a8f72d2993a6e29295c2654d82588e5088519ee4009a4bcb37d8d4947f, 0x2530c503300065420c04b0dc6481937e1816198006b3a5286516a60d07d8422520a8283372824f45451348c869588a800522fac5f6692a00274a50ca986a8b0fb0844a41d06904e4, 0x25000e06e7b8cc00359d29432a6458a9ee2244b0870332aac8d6045998c22e50497dc6fb188a800110a36c22001ace94a195322c54f711309121a4123d44591e189328119b11ca4c, 0x2f968006c352fc0a007304804b45e304e24381204ea5801bb99e6c31b5c04000a8480a0281808013a150cd4c4747a91ee6f25055c8f406918b6ee4a82ca8009d0a866a6733d8145b, 0x74a94ee0987014013a9d80a788223cfa8141a150e894519a98320a4543a8c0d612904205004e91e35410a866a60ca28a82144b083c381c80814e3090c0940568968aeb901001f4d1, 0x12b00a1b52a8d349c2882800029d23d4c0588c4a26854e814013a5300946884587c0a0023cea76029e20a7d40a0d0a8744a2815d46e74a94121987519160c6129044020000a7405, 0x8dc723b1e8fc057676163fd0e0f01a9510a30f03400e8639181400011f223128a456a94d8b5569948a5014013a01008008f0544c051189008013a012b00a1b52a8d108a0f008013a, 0x6339c8a21001d4b2265b034420d00164eb118909a268704049ce1c27a184200228b900120051cf92b953f08ac606c46242e89ad49e0d00034e6ff83ae8e9025e0a01a00a39f2572a, 0x1160764f630b8000233874a0b6160000510069b43a50110856c8712820542a0051cf92b952010c3b150028e7c95caa21118944cda21129616a2200008147506884cc4f0e2d41a00, 0x420d4864b1e3e49ab64b9246d0f0b378b04f630780002289bc1b10373298e3e3a9644cb95b0e8e2351d93d8c350035db0683a2f46a00379b83c7e8c9309aca0f00004660e2d46600, 0x58098000233880a0b610000042e19a48fa83268f46aa0239d58e67298756c3d000085cc673bb484186bcf4e6677fb1cec4700255021d1a8000511894522a6f06c422f180f1f50651, 0x1e800042e491346a26198b18e7576bacec260000a200d36874a02254ad81026000784c1e000084d10069b43a50112a56c870409800024944625148ac5e303d8c9309a206531c3e26, 0x13000fb1911001429e53aa8a41e000083c2688034da1d280894eb6438201000010792026170cc58a70691c6af924c3de616130007af924861e6470031ceae70c059e90f38329ec48, 0x8ac5e302c170cd58080d87844261aaac964d63324ea0e383b01000150b01a2e198988e3d21898013d0c34dce063a83a0047000a8582e1989a7a170c3d44c00199c486b5638941eed, 0xead8440001084cc6d7e028f00b6a3fc0608001f00a2a16036c161b158ec9650459844139eba0e2033a82dfe05000085c2a198d4963c7cb190e49128c95a2200008f805154462514, 0x10c8c4b7eb50ea5c1fb304a0001016727c9a4d66d379c4aa592d974be6131110d4864625bf5a8752e0fd9822000080b393e4d26b369bce2552c96cba5f30988693864041d41467, 0x9c9f269359b4de7022562684a35131d41467368756cfd3214d38a70b839a3000208800023e01669359ccda6f38112684a3556084cc6d19bf014123c059e85668374c89c078120226, 0x6a0bc540019b4d284213000042502ce4f9349acda6f380519c3ab61307400027e9b4c8534e0682eac53b441c0480098000202ce4f9349acda6f38954b25b2e97cc2629a128000405, 0x5f00c7a0046b000e2f000742025028b958a71786d3aaa290b8002502a7152511780004059c9f269359b4de701d080484c6115096552c96cba5f300d4c816034e2a66651618b800b6, 0x7e1e0246d050cc4a220b3d0acd06e970c90e4e030090109000042502ce4f9349acda6f380e8402426308a85c710e0f45e471c23972634e06836ac0e00118be0191c0010168bc728c, 0x2cd26b369bce04425090d4864625b51fa5c320fe1cc34e330a66119a501cac0caad3a5202800042502ce4f9349acda6f380e049581a04270c812000080b393e4d26b369bce04266, 0xe9b4a45548901324b23320924d87bcd5e341100156a82a87400023e015051b8e4763d1f90485f246b3c8a4968935a64f6a195aedf6cb75b4380001015047c280f12a120000a727c, 0x1d0ed702500008da7c02a0a371c8ec7a3f209092c8cc8910824926938880002092880a8b3e20a371c8ec7a3f2090a24749f0e99cdad41124c7c404b12c8cc8910824926938740002, 0x2a0a371c8ec7a3e954c99cda3e6a32076425ab4c6e220000832125118c3a0545a1cf8828dc723b1e8faad2667368f9a8aa070884a406b011a2b31b0740005411f196cd168a584ad, 0x8be8120c8748a47250600004190921c389951015167c4146e391d8f47d2a676a1b4de20612c4740159994829f08b25ea3b210dd6a220006424a2438703a22290740002092890e7c, 0x930040002091f00a828dc723b1e8fa1c389533b50db2090865161d1103064e379b3c12283c005f52287c28f60100008321251015167c4146e391d8f47e4121612c64e3a00accca9f, 0x3313da61100008247c02a0a371c8ec7a3ef96a254ce0c000080a8b3e20a371c8ec7a3e200faac1200010490e7c02a0a371c8ec7a3f20908712a6736b50028a1c8906d277a9e24524, 0x100013c635035c0e1f000080a823e0ec9e940e802de130c802b157048000a124380558881ca283609060c822780cc3c020002a08f8370b2010c3b0c800047c02a0a371c8ec7a3ef3, 0xa2cc3f04020500002029f1051b8e4763d1f904864567b45a6d56bb65b6dc180c8753c861b880a03c3231d401707c243000012b00a880e9f1051b8e4763d1f5b1c43eb9508e0368a, 0x4146e391d8f47e4121912b0320e0b420320001004f8054146e391d8f47c3a860a081a82d33ba03200010753c05442b0f8828dc723b1e8fc82432228191d0a00d83d16a10f4247066, 0x5807800023e015051b8e4763d1f053f4ce0a00008027c02a0a371c8ec7a3f2090d9e4524b45524d69ab5a8136bacdb2b56daddbab95d0c86a4f6faf2284e3084864000200860f805, 0x4146e391d8f47c327822828201d4a200cc2d3a8793c2056190b8a06bc380e0415afc140001064f00a3a9f08a01082005a054146e391d8f47df21a4502d2e1e870ac3c00612b8704e, 0x5064201d3e015051b8e4763d1f699c4ccfd0f2b0341345045b8b61b379ea510f8001c0680078000202a08f8501e31c3a00011f00a828dc723b1e8f875a64233250320001004f805, 0x3e015051b8e4763d1f0082832100710ccec700800020a0c8403a057ead822ac440383c398022808178283800020082832100ead9fa054107c9e1a098711411638d8def5088000401, 0xe839fab608319ce3b210dd6a0e000083a0e5b3f4027c02a0a371c8ec7a3e6627bf16a3708000047c02a0a371c8ec7a3e4333b1c1c0001004f8054146e391d8f47c8466630280002, 0x18c29c05e0b80160b92004c000baf04800103c0dc3012438440002009f00a828dc723b1e8f8418c6627ad42000011f00a828dc723b1e8f8ec84b50800004013e015051b8e4763d1f, 0x904864554ab026b35aadd72ba125622040170b31a1edd840ec300739a29fe3013c242e0080b5cba1800008f8054146e391d8f47e4121912d8ce117c84158880b43de8dd8408d5c13, 0xb8000a823103803016b980260001044187c02a0a371c8ec7a3ef90803802b63899c2e21042b110200b3d1ba235704c708a0781e020800008f8054146e391d8f47d6c71088301c01, 0x4c2e73393060c310d000040541020a07c8dc723b1e8f845f2100091442660985ce672608606889572fc2c042225c320008015e82344b0a08041c228300002a08c40e00bfdaa5c, 0x7166a80608830f91b8e4763d1fab026b35aadd72ba125622028390b22a080402000041106038f8054146e391d8f47c1059aa066ac09acd6ab75cae84958880a05a1e1a3881a0806, 0x88301410070040a7c0985ce672830108a021a22584160a8e4529845330980f6700800023e00408210504c2e7302a08a00608841e81811a2d12c20d8e514020000814130b9cc0a82, 0x6be0600006a6050000806041600800018d01000019480c0001a3808000105009f801000281c0102844180601350088a1ca2016037f808001101350180a070041e07808100006, 0x10140c03020041a01000065001]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 666115 1415088 autsM_0 autsA_2 autsB_7 specs_7 [] 9 9 511 63 194 45 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1415088 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_2 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 511904) = true := by decide
private def ptags_8 : List Nat := [0x5e4710005a471000564710005e2710, 0x568710005e67100056671000526710, 0x5e4810005a481000564810005e8710, 0x564910005e8810005e681000566810, 0x5e691000566910005e4910005a4910, 0x5e931000569310005ab210005e8910, 0x5a461800564618005e2618005a2618, 0x5e66180056661800526618005e4618, 0x5e2818005a2818005e861800568618, 0x5a2918005e6818005e481800564818, 0x5e4918005a491800564918005e2918, 0x5e891800568918005e691800566918, 0x5e931800569318005ab218005aa918, 0x5a452000564520005e2520005a2520, 0x5aa5200056852000566520005e4520, 0x5a472000564720005e2720005a2720, 0x5a2920005e672000566720005e4720, 0x56892000566920005e4920005e2920, 0x564628005e2628005a2628005ab220, 0x56662800526628005e4628005a4628, 0x5aa628005e862800568628005e6628, 0x5a482800564828005e2828005a2828, 0x5e8828005e682800526828005e4828, 0x5a2730005e932800569328005ab228, 0x5e4730005a473000564730005e2730, 0x5e873000568730005e673000566730, 0x5ab238005e933000569330005ab230, 0x5e934000569340005e933800569338, 0x910620108906201005e9348005ab248, 0xb9062010b1062010a10620109906201, 0xa146201099462010914620108946201, 0xa44620109c462010b9462010b146201, 0xa18820109988201089882010ac46201, 0x944a2010b4c82010b9882010b188201, 0xb4ca2010ac4a2010a44a20109c4a201, 0x9c4c2010bd8a2010bd4a2010b50a201, 0xbd8c2010bd4c2010ac4c2010a44c201, 0xbd883010bd483010a4a220109ca2201, 0xb1ca3010a1ca301099ca301091ca301, 0xb4ca3010a48a30109c8a3010b9ca301, 0x9c4e3010bd8a3010bd4a3010b50a301, 0xa48e30109c8e3010ac4e3010a44e301, 0xbd8e3010bd4e3010b50e3010b4ce301, 0xba0c4010920c4010a4a230109ca2301, 0xbd8c4010b4cc4010a48c40109c8c401, 0x924e5010bd904010bd5040109c90401, 0xba4e5010b24e5010aa4e50109a4e501, 0xbd4e5010b50e5010a48e50109c8e501, 0xbd925010bd525010ac525010bd8e501, 0x9a50601092506010a4a250109ca2501, 0x94526010bd906010ba506010aa50601, 0x9c926010ac526010a45260109c52601, 0xbd926010bd526010b4d26010a492601, 0x9a50701092507010a4a260109ca2601, 0x9c907010ba507010b2507010a250701, 0x9c927010bd907010bd507010a490701, 0xbd927010b5127010b4d27010a492701, 0xbd5280109c928010a4a270109ca2701, 0xa4a290109ca29010a4a280109ca2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1d4000001c4000001ac000001a4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x674000005fc000005ec000005e4, 0x6c4000006bc0000069c00000684, 0x9940000089c0000089400000774, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xbb400000abc00000ab400000a54, 0xce400000cdc00000cd400000cc4, 0xde400000dd400000d0c00000cfc, 0xe3c00000e2400000e0c00000df4, 0xe7c00000e6c00000e6400000e5c, 0xf1c00000f0400000efc00000ef4, 0xf7c00000f6400000f5400000f3c, 0xfa400000f9c]
private def c_8_0 : List Nat := [0x4c97e8ebe0c1a1225b00218f01da3801ca6135945acbd275180086580068b4406370b67044ba8ac5b0001c03440203818dca28012a960c510011c0080400d56b1ae860076c14e705, 0x1b52800d58ca40bc5aa45254ea81a0cd445a0007436a2a4801240a6484026e0a4001b8dd2d16800e530b5632902dd1cf099538d150684885d1c922651800e52d9868d19483549cbd, 0x2d002941848d16880403b947cb035b54d06fa41a4429751149a4e85988400214ba88983a5eba0003c1eafda4006a80688046bb71ba1237ad9d07108311243534b49664737800f07e, 0x37884a6f00693116c30983401194952026dc648341a00773bca6003cd2a8804038628ae548a007cb0341adaa21299397c210007444a837801ca618ca4105440c244d05a3e2284421, 0x6e9c0de007298632821f034d6d60e8814e6800394c319410f81a6b6b244b69a5e880f1440c22426920b2306a4d42968001f2628826007298632822da41ab46a2060b4915eae4d014, 0x8ca0a34e53cc6ca6f27a3d9ee4d428f56ea2740e1f0a7540cc700051aec503167ba0005d2f2fd6e007293546230e2dd4ea81e8cd7ea22f13400b84caf8241d2f30d442a5980018dc, 0x341e0634404941674909a9c1a00729863292410f81a6b4885d2a162d358b678049bd6638780c4a64d3f8c4009842a1c38a819a5d443a2680232821e8d538bb5f910bccf510c46200, 0x4ed12251357965b6120ab45c26755b784a500011470db268007259578e0010644444620006a749cbd4c944be1b5f319564b33c65049048d28301300394c319410f8b60d35a45ac5a, 0x84c5a1517861361c7887d12251357965b612701c9a2e133aadbc2d2bae82600098353ae525c18f31483c61db1584c5a15178643a1e31269e288508922a265f57ae512590a36ca000, 0x35cb434e84c97063cc520f1876c5613168545e190e878c49a78a244a26af2cb6c24e00a224a2b1052d99247098020c570522c140006a75ca13a192ca1063cc520e9953c61db15, 0x391fda2e11101500500050c1a130d3e4f24b5e14058e028d10ae13003e424e017050fe570003686130d3e4f24b5e0b8e4a74d1fc58b868889001747204ba5e19284a20053ab86850, 0x7ebf8c2bc35881a27f182000a174da39025d2f0c940050050c34f93c92ce6fa7dbf1fafe30af028d035b442a304005400f917050fe140050c34f93c92ce6fa7dbf1fafe30af0262e, 0x422552b964b65d0728001f2733cbe9f64b7e275fa617f05401430d3e4e6797d3ec96fc7ebf8c2bc028b15aae1a01401430d04d7050680800aad028002b430d3e4f24b39be9f6fc, 0x3599564c92401400ed773be39088ec9a0f278f3c23e509048645239214694574e9692a960c0600125021680036259596057003b5dcef844720ef02849a4e290d0919451001425250, 0x638482640019810a0a002b1c828098013a5905378d8ac6f8a0b0bb05002861302855da1830a7497068a41e311584c5a15178643a1e31269e2891289abcb20a6db796c12211b562e1, 0x4005d023212b78d8aa549b44a000550c34f93c92ce6fa7dbf1fafe30af0842c100b9a048002b55c34210000b430abb430614e92e0d1483c622b098b42a2f0c8743c624d3c51014af, 0x11000680a050000a1d2106a331a8d89044910536cc89953938cc900385d1c92260280029183381400a1814141a7c9ccf2fa7d92df8fd7f18578421631c4c481288860d102801f27f, 0x6aa0dc0a000a45ccd1700014050e90835197694de01883c26151a8d89044db148961b0e880c49c3026300c4a8539b444008ca499e104aa582e30000a5d8eb3909400053229d506e, 0x6317c34008c81414644eaac9c623d2480420004640a0a4c9393a7e0681ccc900e8000a0a0d1913a4e4fb14be1a000141499541393a0d37068001d2106a331a8d8901422100b9b664, 0x546634f07946de8f67b869f01d10274fc0d3301d201a000149cc56317c400002828c81d4e8e58ac62f874001d4b8c9589820074003f24aad30320e8000a0a0d074c8204e8cc9c9e, 0x1a80800ad570cc42000d01414625586d5aae19880001a7c9cc0a0a3cd2a8856063a5d4700e8000a0a0d055f2733203442664803400050506034614e8743400258803a007694c3005, 0xa801e0f12b3cdea0d0041a33282b82800027c9ccf34a1b5116056063a5d470028000a0201000140d4e80804000e869f279398d80a4e0552a88156d8497020490082cab108c9307d, 0xe8013a050c3b4a60d85c321d0f1896434450c9107aac6d08c34000126168190c800049d02861da131e981a88501845ae1a00061da5306c1e130a8dcaa352b8643a1e312cba5d470, 0x298360f0985054341d10114261c3b80c2c8b491a498d45c0442600010a1a8690e18d24d34c840b2d70e0000478062616828119a5b49231b5c241069880009d02861da441eab1b423, 0x2625116160980194b02286800024e815da530c0342688a22552c1745a4c9813002740a150c3b4a60d83c26141a09cc21b31874ca213318cd26b361813116c20804c00024e81430ed, 0x22848f021003158c5f1000216d56b330d4300e000043606ac01a00012740aed2986026b00d36c6d2b9cc1e553b84cf2150b86bca7b0e7a4fa20f69f8c5ef401cbe28274a10c02469, 0x6dc2e1a1c1291a1c2c18440e869188489894458581a00831e414249505656bc1483400024e815da1829828260d83c26141c0d0543a202c8e18e780cd11aad635248420a0000820d3, 0x1800041a97ce41ab01b36c14182989674f016118e8120985926156582caaaf608700699018000469262511c160e000c04a6085400024a23c94130000815063cc1c310985035601a, 0x408180c008280c06000503406130c14c48f5783c5e6030000c1a0a210981cbc2b3a5d4700980084267c8b18e0b22d1c28e70709cfe0e003b1d67205800040a0d36c0642163b1d672, 0x1a2bd00a506a4026a64082010000107c5ad30980006027cd142e814986c1a00019b886e65a90414008280c044213039f270139fe8a861f290dce66ca9482af0306c5ed303001f2a6, 0x829080c1a6502c5806004140403213e44c06040f90d44a2810fedc1a1b900dd0781800020181884267c8210d4402399b86e040020a037c9e5f4fb7e3f5fc06210981c0a72b614841, 0x3c006880c023741e9b3b17016324c2a87a0b0001944971d82c00060180a0a181f2c0f001a203011309acc669329982801050100c0c181f2196001a2030480803001d2ea380200002, 0x19a5d607800d1018046e83ce05307229a4f00c84c00030300866973c00688b006011ae12a28ed08520f34d06c823838000303009607807806880c04158b88a068000602034147cb0, 0x6a04c00030341404181f1e003445803008d79c4dc14126e82c1a13190a930a369b0c88546a02c000201c140c181f2c0f001a203008dd06d152ea2099d4f63a09800040382818303e, 0x5800050501818303e3c00688b006011ae12a294e71370502cdc092d84d2ea20a065e09048a25144f050020a441e31028000181a0a023c00688b006011ae12190a930a369b0c8854, 0x3c514160d00d10080a540ccf60c6e83d32d709174bcc446844260001c140c020c0f92e7800d10080a4cac018d709288ba37622bce24c6983400020300cf001a2011600c2d834dcdd, 0x3c00688040504cdca705835600c6b848a6c3081c45a8b6a389e060080000c0382808303e05834147800d11600c0235c24535404d8610388bd16d471bc0c013000180705010607cb0, 0x1834080400034154408000160682d281a0000828f20b00005f20a004140c02018607c7858006880ca2811ae1205264160d099b812a7199f0205d2f311181100800070503008303e, 0x80c0829034c41056080004dff0009800270505bf4260009c1416fc09800020a09bec260000829f413004140410020340601053947cb03782501453fa41221e088000206028140010, 0x2c07051f02c00090239816000400cdc0900414060406840040505b947cb00635c241109821a8c425020000482808060d050040a06083947cb0a29fcde09400cd44970635c2408, 0x18441e0205838040006008e0020001c0c05510140011018cc0e0001828027f0180010030681c060007828028008800180d0103c1e000601012dd060000410068301800058096002, 0x2020297402000101012be01000040f00a340200008402c010001c1401408040005]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 666115 511904 autsM_0 autsA_2 autsB_8 specs_8 [] 9 9 511 63 193 44 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 511904 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_2 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,5,4,6]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 1814388) = true := by decide
private def ptags_9 : List Nat := [0x3b04b0003704b0002f04b0001f04b, 0x526b50004e4b50005e2b500007a54b, 0x5a8b5000568b50005e6b5000566b50, 0x4e4c50005e2c50005ecb50005eab50, 0x5a8c50005e6c5000526c50005a4c50, 0x527250005eb150005ecc50005eac50, 0x562f58005eb35000569350005e7250, 0x5e4f58005a4f58004e4f58005e2f58, 0x568f58005e6f5800566f5800526f58, 0x5ed158005eb158005ecf58005a8f58, 0x5ed258005a9258005e725800527258, 0x5a306000563060005eb35800569358, 0x5a506000525060004e5060005e3060, 0x5a906000569060005e7060005e5060, 0x562e68005ed260005e7260005eb160, 0x524e68004e4e68005e2e68005a2e68, 0x5e6e6800526e68005e4e68005a4e68, 0x4e4f68005e2f68005a2f6800562f68, 0x526f68005e4f68005a4f6800524f68, 0x5ecf68005eaf68005e6f6800566f68, 0x5e726800527268005ed168005eb168, 0x56307000569368005ed268005a9268, 0x525070004e5070005e3070005a3070, 0x5e707000567070005e5070005a5070, 0x5ed170005eb170005a907000569070, 0x5ed270005a9270005e727000527270, 0x5ed178005eb178005eb37000569370, 0x5ed278005a9278005e727800527278, 0x5ed180005eb180005eb37800569378, 0x569380005a9280005e728000527280, 0x531820004b182000431820003b182, 0x439820006b182000631820005b182, 0x649820005c182000539820004b982, 0x42a020003aa02000659820006d182, 0x62a020005aa0200052a020004aa02, 0x53a020004ba0200043a020006aa02, 0x65a020006d20200064a020005c202, 0x532820004b282000432820003b282, 0x43a820006b282000632820005b282, 0x64a820005c28200053a820004ba82, 0x6d30200064b020005c3020006d282, 0x4990a0004190a0003990a00065b02, 0x6990a0006190a0005990a0005190a, 0x5a10a0004a10a0004210a0003a10a, 0x5390a0004b90a0004390a0006a10a, 0x4b18a0004318a0006590a0005c10a, 0x6b18a0006318a0005b18a0005318a, 0x6498a0005c18a0005398a0004b98a, 0x4ba0a00043a0a0006598a0006d18a, 0x5c30a00065a0a00064a0a0005c20a, 0x5c19200065b0a0006d30a00064b0a, 0x4aa12000659920006d19200064992, 0x6aa1200062a120005aa1200052a12, 0x4ba9200065a120006d21200064a12, 0x65a920006d29200064a920005c292, 0x5c2a200065b1a0006d31a00064b1a, 0x64b2a00065aa20006d2a200064aa2, 0xffc00000ff400065b2a0006d32a, 0x10240000101c0000101400001004, 0x105c00001054000010440000102c, 0x11140000110c000011040000106c, 0x113c000011340000112c00001124, 0x116c000011540000114c00001144, 0x1194000011840000117c00001174, 0x12640000124c000012340000121c, 0x1324000012a4000012940000127c, 0x13740000135c000013440000132c, 0x143c000013b4000013a40000138c, 0x149c000014840000146c00001454, 0x17740000176400001544000014ac, 0x199c00001994000019840000177c, 0x19f4000019d4000019bc000019a4, 0x1ab400001a9c00001a1400001a04, 0x1b1400001afc00001ae400001acc, 0x1bc400001bac00001ba400001b24, 0x1c2400001c0c00001bf400001bdc, 0x1ccc00001cc400001cbc00001c34, 0x1cec00001ce400001cdc00001cd4, 0x1d2c00001d1c00001d0400001cfc, 0x1ddc00001dd400001dcc00001dc4, 0x1df400001dec]
private def c_9_0 : List Nat := [0x9c9e52b339c3a669363c80254799ca5671337d3be6aee7a3d9daf874badd200954e66739003ea54959ccd15af47b3e27200951e5df397739dd0ea76ce400ef95255de007d4a8f2fa, 0x98bc9e6f580c22130a8845e34e87540a17117c3b6070c893eddd0486c4df8f082c3a28068301800f17f41e1f1594a543a9b0303d78b11f018001d23af03a001896962d40ea54012a, 0xc800f2733a37c1e003c819e5168bc6a653b9acea7006001e40c06004f00cf28bcca6a06004f00cf28445a2f1a95cb2612d97cb80c0098cf00d378445e472893c99e524928180129, 0x8002e1b409587c51423502c156785c001b09a7da07176800041b05011800e010011202072ad801611b5004003d25892eb0006414ca58820847c4c22092e90004c2ccd4a800333d, 0x77000f27b5c06c14a25e1cdda0003005360252060349c4f9ac02003fa6c960200158a8190da192ae95c3001cca061f13001008000ceb2a15892884e100845b4800962ed00a042e47, 0x180e008e75a2cc106900194d29132800f2734b1e8906e36a6dca783dae1da1b0f3b9228b21089a8ef580e5ceb21c800f27a6a234743b0d8299aa22b1cd78ef001e40c612c3891c42, 0x9188006a5a1840079030e52e734b1e936693534026b437b6c6e1245010c2912119d78d70503870c91c000f20672384b268472d0006635244d4003c8192ed409b40cae237b69c816, 0x21164ce62001e4f4963980872970d8e0c2b87682896ca72820927c1c000a6546f18400791ca5ce6963d0e096703fbb5c861310fcce912c0e001174719c007903341c2132c989ac90, 0x2aa60c40a54300240e14345189a32965882400019129d2f9ad1662001e40c733d0e0f0614b00872e537924f8b96f158c4894080cbe510622d842412000f256042a1801306351189a, 0x1c80870783089036894097c3ae537925407c5cb78160c2b145840c00018f29d399850202259c03a6b6f2f140e3691541c2f5dab4b21d001e4e67a1c1e0c296010e4484b3837978eb, 0x1e67e0c511e848385e2b02a311b39d4cb3568e45ac12a94d08cd0b09000ba580f0720006b22802a1c0000c0c511e8a8560ba05088e289083ad4120002a1667874007903258f473, 0x12f0700c001e40c96121c0f44b06288361a01214e8eb73278d636001e40c0c51258f4240d86936a146924b4854710848004b1e848973d92048001226d1a3612000f2062d1811e36, 0x1cb94e2d9690c8763c6ab3c7a39001c8d8d96e0ec72003b0f8c8635e0358e2c07315245b1c0000c8e4796c6c00031fd364e23a0448003c818f49606288484b371c06d3f4e9adcc74, 0x9e9ec18241b0089617729f4da5844a44b601000192c7630a20b69c44891023923b79785511a11800e12001105b448d8ece538a7c70d40a8e472001b1d91239371b5ca3900018ec9c, 0x9ecf82e24a0adc325f3f9cc62c8560b8be003ccf420542b33460113f17c01178c30dcee875465d849001e5368d399699117618250e1c4c870013da104048009ed000e17001e4a801, 0x2f91e2c8225800f31a8da1d051d90c7a411f2f800f2e7843d1eca67f91df2fd7d87000799ecf82eb70cab82024a0870925f30024e6583fb80960900321320904800d6726c1800079, 0x321543275648285c7b4baa996481ba21525c10b44d2005d9f81c6400004333d3f8601e852a98800542b03c02603b9d5ba0100030124b21180013d9f05e00180ca3526404292e441c, 0x35a14340b9e9ed469760aa490270a22138be20919a614001e4320d0dab1833f1a8c45ae759500d6003c9d402bc3f864c869070a1469a0d828947d5c2207e4162250b06900005787f, 0x150d060e75905000010a09d787f30b78aa6200800c48607309802e31000c41b42188000d07308c4003c850e60f5d1f4aa7c5c82c4e0031030ee140a000f206009d4d27307ae8fa55, 0x3b37828003c8641801321d0ee610a03850840d82806bd6f14406003c818320c321dce8610a0a0580e0181014b8540c8261257174805b13b59886301800360a4a3001c27001e580ab, 0x2432d10411fb1d1e5801800f2190600cac550a09c60613bb241c2851a68364a52a20823f4a310b034001e4e674183241ca35286c60003c9d0e60a1728d960e18000f6b80509c0075, 0x563046a3114b9d643f001e406190614ca8c15e2b0523518b9d64340000c320c009ed2e532a1209ac15e2b13e2d148d42ab5168000c790c83006562a8504e30309dc680a1728d2e0e, 0x1af0a2812b32950c01904c56b15710868003c80c320c16ae0a65460af158741a8c592e715ac85a000300c320c1686c683f5e159ba77653a41095020b400791a00c320c3a374ac55, 0x481007e000300c027f4d808a8562893c5a810c0693e34001e408dd3a1dd482d001d4eca4020000c010c830062d3a9d994bc30958a2810d8d1d2084a810060003064182d3a9d8c201, 0x1e482532a30578ac148d462e7590a4007920af158743b0d462dd7395564c114904000601804ac51408b410416e9d4ecca20800f2743bb2882003c818060c049827a4b0c2f0b485, 0x3980806015c1edba2e15158aacb428a0101a7a2e552be4cbd86645593dc04000300c023f14af136022a158a24f16a04301a4f80800791f8a4e87664ae0a65460ab0563518b9d6429, 0xc1690a902000400790180468733a1d804299ea5c504d73004007901808a853428d0ec7439804301a4c935c82814800f22838234bc5a338a0000644270bc6c468a00079030d0ec74, 0x2d19c06003c804047439cf67c180ba9c6a24a080c0e8d588b84ccb0180004792f1689207001e404763a1cdc8e6389c942030000418b79ecfa800701000f206018041809304f4967f, 0x808f2034d9fc133d9f05e001c0c290eea702391340c08b99b82f02000e27250830000103008069b3fa00a24741a70dc704e86808a4721dc1200011e4e6743b00c50e4731c91a5e, 0x4496c220003271009f41914200002018e06c4e03000040081900090000c32040000c08030001804013fa6c133d9f0602ea7800403804281c0d82d9146d0e4e2fc707cd021a4c0800, 0xc80004753b394300006044de170b80004174b9d4ece50b80006040b86c24d0329a9c4170000c26126d848000201804080945260ea5c4b99c3683488f02e00008100602082203697, 0x330495e120001002020183030179f8654e07729dc66a36db44763a2e50835410a871782e072d82a000480ca4510e8700001020250667488f034000080c04a7180d40eb103802801e, 0x3030301208221381b231ec1ee53b970c8e25e1987c8f09000f203049d0600707aeca25715b041e003c83030170a848e8070f87992120001002090100c368328869cabc2e029c48a, 0x4080601024246f4e11820153bb78f8b92889416c20a8000806018240401091bd38465d9904abc652a4a2336fb306e150000408020480c246f0806c18751c8300001020080609, 0x5b940a730391680ba11014000104930f8b91082e80075fb78a20b0000c020404808f21b41944ae143e2e5bc083a01d922b0400002060200c1217091bc209c0d918187b2603c2a0c, 0x5e378460d2bd017e0f001e418733a3981600019e4120c010100a761c8d8306d44a80b61a1c3502c1c69af07a593201400049fa5c0a0500014da197281c0a0000818080c3c824209c, 0x1e9711c060000818010200c1206029dd345228991061d589107c8f040001005028000203010240c05078452e9d449d88e5b5e37834200695d7e05000100601040167e7237138200b, 0x81012053b9d5c8080da0ca24d0302c0a00060080879029dceae49f8200c730382e804d112e810000080c1809010100c053b9d5c89a5e038c8c9150b94ebf1995d9ca90b085a6d1, 0x150b814bf448f0b6c5030000a040102406080309cea230c0e4da0a0000c0805010040d3f13aa280325382000040280806011386c14100d2a0b63209a9c402c6a318d006000081803, 0x18740200050141684060000e092902c00010186c1400040100283008000e0928820000603af00e003c8080a0c0181002743b01cf6b87206c3c10038000605020041202138186c08, 0x8080cb1008000409038f804000500c04041b008000a029ec0600060201601]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 666115 1814388 autsM_0 autsA_2 autsB_9 specs_9 [] 9 9 511 63 193 34 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1814388 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_2 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,6,5,4,3]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 1480624) = true := by decide
private def ptags_10 : List Nat := [0x3504b0005304b0004b04b0002b04b, 0x2e14b0001d14b0003904b0005504b, 0x7c0630007334b0003c14b0003a14b, 0x564b5000524b50005e2b50005a2b50, 0x5e6b50005a6b5000566b5000526b50, 0x569250005ed150005ecb50005e8b50, 0x5ed158005ed350005e935000569350, 0x5ed358005e93580056935800569258, 0x566d6000526d6000564d6000524d60, 0x5ecd60005e8d60005e6d60005a6d60, 0x564e6000524e60005e2e60005a2e60, 0x5e6e60005a6e6000566e6000526e60, 0x56936000569260005ece60005e8e60, 0x5e2f68005a2f68005ed360005e9360, 0x566f6800526f6800564f6800524f68, 0x56936800569268005ed16800568f68, 0x5e3070005a3070005ed368005e9368, 0x5e7070005270700056507000525070, 0x569270005ed170005e907000569070, 0x5e3078005a3078005e937000569370, 0x5e7078005270780056507800525078, 0x569278005ed178005e907800569078, 0x5ed180005ed378005e937800569378, 0x5ed380005e93800056938000569280, 0x5a902000529020004a9020003a902, 0x531020003b1020006a90200062902, 0x4b9020006b102000631020005b102, 0x6d902000651020005b90200053902, 0x5a182000521820004a1820003a182, 0x531820004b1820006a18200062182, 0x4b9820006b182000631820005b182, 0x6d982000651820005b98200053982, 0x6aa0200062a020005aa0200052a02, 0x653020006da82000652820006da02, 0x4a90a0004290a0004c3820006db02, 0x6a90a0006290a0005a90a0005290a, 0x5b10a0005310a0004b10a0003b10a, 0x5390a0004b90a0006b10a0006310a, 0x6d90a0006590a0006510a0005b90a, 0x5218a0004a18a0004218a0003a18a, 0x4b18a0006a18a0006218a0005a18a, 0x6b18a0006318a0005b18a0005318a, 0x6598a0006518a0006418a0004c18a, 0x5aa0a00052a0a00042a0a0006d98a, 0x6520a0006420a0006aa0a00062a0a, 0x6c28a0006428a0004c28a0006da0a, 0x6530a0006c30a0006430a0006528a, 0x43a920004c38a0006db0a00065b0a, 0x4bb120006da920006c2920004ba92, 0x6db120006c312000643120005bb12, 0x53a1a0004ba1a00043a1a0004c392, 0x6da1a0006c21a0004c21a0005ba1a, 0x6c31a0006431a00053b1a0004bb1a, 0x642a20005baa200043aa20004c39a, 0xffc00000ff40004c3b20004c3a2, 0x10240000101c0000101400001004, 0x105c00001054000010440000102c, 0x10b4000010ac0000109400001074, 0x11340000112c0000111400001104, 0x115c00001154000011440000113c, 0x1194000011840000116c00001164, 0x1324000012440000123c00001224, 0x1444000013540000134c00001334, 0x155c00001554000015440000144c, 0x15a4000015940000158400001564, 0x179c000017840000177400001764, 0x19840000188c00001884000017ac, 0x19ac000019a4000019940000198c, 0x19ec000019d4000019bc000019b4, 0x231c00001a1400001a04000019fc, 0x2374000023640000235400002334, 0x24440000243c0000242c00002424, 0x2454]
private def c_10_0 : List Nat := [0x106c02008ea28321a0180c00e97c3fa0a2915002462a422ca4922149951e16148009e373d29c2d240012c5466484886e75510585400280e0ae7b5448852654785a460041ac42d22, 0x9a44879530421c00009a4447953041fa0000a4cd00f7d8011a6307a2800331a324e200009a4209434801c0fb7ec1418190036ce203000063f118643a2002004740201002280601, 0x7fc2e000c06000030c8f00a41158a80003118ac74666929238c8108a800028a7d9463a0090b262a0000c44d234453eca31100004bafb1a148c88e0844400845944220008a8522000, 0x88159acc71b3c0ae8f328348e0015301ae587800054fc6dbe5f4dd6f864071522b01c6e17135800c0823fdb6d6753d1d6ee78bc9e6c0003b1dcf07700018fe7fc0607027f8020b0a, 0x27939561c06a597cd63f994641059214b41a310c80075418a09e6a6b0005401349c5141d582f8b21f4613800011500e3c02349c5f68a6da761b0f8944dfac98732c5c4e23a90ef14, 0x3312862fb2380054016db30071e013f1f2fa6eb7c329d349c514fb23b2898f019140948459038640015004071e011a4e28a6db308eca263c1ab0e7d915f8f97d375be194eb5084d3, 0x34084b4000080e3c026d895962d26a29e054000a9aaf112b249c0015005f8db7cbe9badf0c970071e012741c1c53a548e5027095962d26a29e047000a9825a2a16d24b90f9380084, 0x7580e3c9d603b8d00d3d1a89c546496c92cd6b8e89c00008a9b6ea75bb980326600e3ca74a938a8c92d9259ad71d1a0000101168b60f4996c00012d060662137296180f8f96c0078, 0x6f865c2e258001b6ca719fc002b3431cd000150d456c934000028258040a800009e14a0f2700054016db30071e013f1f2fa6eb7c325c23938a0905912862fb23800022a1936d98ea, 0x1c780449268c9b6ca3f8e560c02a0015e810793400db23b349a4c6c92400326d8fc80d523800022a01c7804db660c88e4e2e9259a542aa28d0ca3f8e960c01900054fc6dbe5f4dd, 0x3fba1965b000a8a8db23b345c2c649fc000132238206400004543201c780449268e580db23b34a868233f1f2fa6eb7c32fb2db246ac761140b6000091c071e011e54c1034000022a, 0x6eb7c324620b50b8100ea022e1744188002a7e36df2fa6eb7c325b23b34a868230c9aa416a17016c9630941600008a9b64766950d04601c780449268c872c058391cae67396caa64, 0xc8086447669249a5434118b6d5208eda85c058b0c8557d88d1862568703ebc0580054011900e3c0224935b65b6a8ecd05423b34162c32155f623312313b0d87c4a27148b3f1f2fa, 0x6381b4c4249761cd125001b8de24800167b3b12c94b42380016a74aaf0647b3b12c94b41900054191f10850f535999ec5f283446400058a9ee19000a802db7e3e5ba034ebe9bf1e, 0xa882233d970c0c4208006447251ac325b209095642000a81709841520d076ab44b65e2d80054697e9c5929a1b16c000b2193d62540002c54190610d443e7abd832001502cb860, 0x30980a8325e1a4c8102a8297214921f0d87d1182800011516c38204c2fc0e71081b80e008299cc00000c323c0e0e00864427da94825b001048e6b3d89c820005970c00c703449247, 0x25a9d9e3e34001b0a21b9a000013000c92e17138c526d310d06ace370b4208139a39329c1e871589b1b8bd6264000061c5d7d88cf0a50798800e97c3f8522900004545b389b83007, 0x9110d4e7a0b27400801c09d209b0000cc0a85191100003c1cc8a7f00004c02936b00064970b895ce33232466693717420784c9a0389c13aa19e4432000c0296000c92e17138cd043, 0x81748c8e4428436401e9c8d84d169340001300a4da1c100597e970322020342ea50c60014b00fe9d3330a483315c89863d2c92da04634add6c202c800c681158ac00381f09ccd24, 0x36990fe71371346ac92c8acc6101d934006c092a5183b1d8011c941e91942630016842e3229ccb200300a4da7160190fe9b01964a05735c88866326adc9a00009acfe60149b4dcc8, 0x980524d0c1b8e2c001a2d5c2c23088c604029902d245b810006014b0100b81c19000010c0a5801a42911127b2e8e07c935c2a8221c5f98c00793a1188c000098052c001925c2e2, 0x4c0296000c9a18371c4080f7da60ba3d0e20070b248111121a36188607202000024d0c180526e38811f65d3ca281e03342688aa05a1007a4325a094e2c1f324ec2f0d1c87a00, 0x7588480f1320000204300a58003400f52c620c1b4fa2731800066014b0008ea75900dc7e259c49a6d45869f6892e988002278934007e300a4dc7c36090960076bbc800028111643d, 0x3e8b446b33e0bd3e120f8241200009805218369f4467c6a8e47e81260b5429f090b400630218052c0019b4c87d38a2d9223348d4f85d61140ae6b9106c868802000c0293680dd47d, 0x75024000b2482000018f01c002a0096cc061039514e9519010da180d1b096251b9c9622f02000022a0396cc2602a0c97895389b8300a5d0200814289b17209920100060149b4686e, 0x31c00804828241416bc5f6fd2f050002a620b4002a0a050001464bc4280082b25880c0a244cf188cc6a362119b498a5e0a00018e08e36db8de0a00054c90900016400500054eb, 0x12af4ccd12f15df6b1250bd389f0f874002a38928004a23bec9c2323800280c70020d67b1a8d84cfb16a69a25e2b8747ebe1807d3e40004152267422c81c3f00415226732a3c1a2d, 0xe8701a4025938ac36350b4de472b8c90e892a874009633158ac0000a289c00250d4e09c2092c00010810400fb271286a413822064400000430320005018e0041008e3253a543a36, 0x22158000b1e8f4006a329709c4f3d9d4aa3e0493c000b76154000b21938004e2e150f6190c80016a74a900884b3b3b07c09270021850220f5080e25800d67b141000007014301814, 0x3795c343f390c03a000685e180e0c958aaa8048f8f47527064000b0c864004b860382e9654358867a350a0320086074321c0693cac403d1d49c0d001707a563d15546091f158000b, 0x3821ac4e3d1a8500c000081008000a8c20800008c007004300e02068382e190638028080e91cf46a128d9a2902f95d10830d0bce4020001c04190a0301a17860392ca81b0d44c2d, 0x370353c2b3f960768e080000260149b01a180d1b81c82438b0a09e3d888707e0700066522c1e51a2208aa5183c07000031588c759233349b8a41047034000203821003d4b0301800, 0xa0001c6014834066d320cc6adc6f385c4594f0acfe5811b0d52504b04040100045406a95507c6eb95894486bc08000c02901838da646e379c2e20816842e3229cc1c00300a4da33, 0x70001b15371186819121b5521441148b08d0887c3c723bad57c480a000682e261c8281128a4c2800009805234368608c3a122085c4c4f9c828170c8007251529e02217002bd0211, 0x5980c254021b8e26d07855740331110a08406800026014839920d01860dc141a279c6e270924fc241d1f1042e4f85c228d01800026014834060e08060dc144f089c67e71371bce1, 0x642913e5e17a21621b921f02000008a8c0612a29d2a0b06860081f08095489f2f8bd10b10dc90f810000a8d8920d97d10100002cc00e141ecec44058005461301accc50070005401, 0x60103e0b0a8701a065f928821003000549908000546d06800022a0207cc0612a29d2a0d0c02c206c64a49181b322206e534302c000115040c0612a29d2a0b06860da710207c6a25, 0x602c00040581000020707c161c5f84002350682c000107804002a4b8400006010381c00030400c00040080e1b08045003d4b098f8721c0c16410000080c0b0b044002a360400002, 0x5d805f6422f04d48921300400080118c0603000081c0d138c4e60a000200480590e0ae090503c246419030fc4d048001c02030d46c2606a3cf832098310a9f1703c002a370300004, 0x202c02010001c100203039003d04828640c02a249403]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 1581345 1480624 autsM_0 autsA_0 autsB_10 specs_10 [] 9 9 511 63 208 47 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1480624 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_0 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 499360) = true := by decide
private def ptags_11 : List Nat := [0x5e4710005a471000564710005e2710, 0x568710005e6710005a671000526710, 0x5a481000564810005e2810005e8710, 0x568810005e6810005a6810005e4810, 0x5a491000564910005e2910005e8810, 0x5e891000568910005a6910005e4910, 0x564618005e2618005a2618005e9310, 0x568618005e6618005e4618005a4618, 0x564818005e2818005a2818005e8618, 0x568818005e6818005e4818005a4818, 0x564918005e2918005a2918005e8818, 0x5e6918005a6918005e4918005a4918, 0x5a2520005e9318005e891800568918, 0x5e4520005a452000564520005e2520, 0x5e852000568520005e652000526520, 0x5a472000564720005e2720005a2720, 0x5a292000568720005e6720005e4720, 0x5e4920005a492000564920005e2920, 0x5e932000568920005e6920005a6920, 0x5e4628005a462800564628005e2628, 0x5a2828005e862800568628005e6628, 0x5e4828005a482800564828005e2828, 0x5e2730005e9328005e8828005e6828, 0x5e6730005e4730005a473000564730, 0x5e9340005e9338005e9330005e8730, 0x99062010910620108906201005e9348, 0x9146201089462010b9062010b106201, 0x94462010b9462010b1462010a946201, 0x9188201089882010bd862010a446201, 0x944a2010bd482010b9882010b188201, 0xbd4a2010ac4a2010a44a20109c4a201, 0xac4c2010a44c20109c4c2010944c201, 0xa4a220109ca22010bd8c2010bd4c201, 0xb50830109c883010bdaa2010ace2201, 0xa1ca301099ca301091ca3010bd88301, 0xbd4a3010ac4a3010b9ca3010a9ca301, 0x9c8e3010a44e30109c4e3010944e301, 0x9ca23010bd8e3010bd4e3010b50e301, 0x8a0c4010bdaa3010ace23010a4a2301, 0xba0c4010b20c40109a0c4010920c401, 0xa49040109c90401094504010bd4c401, 0x924e50108a4e5010bdaa4010bd90401, 0xba4e5010b24e5010aa4e5010a24e501, 0xa4925010ac525010a4525010a48e501, 0xa4a250109ca25010bd525010acd2501, 0x9a50601092506010bdaa5010ace2501, 0x9c906010a4506010ba506010aa50601, 0xb5126010a4926010ac526010a452601, 0xa4a260109ca26010bd526010b552601, 0x9a507010925070108a507010ace2601, 0xba507010b2507010aa507010a250701, 0xb5107010acd07010a49070109c90701, 0x9c927010bd907010bd507010b550701, 0xa4a270109ca27010bd927010a492701, 0xa49280109c928010bdaa7010ace2701, 0xace28010a4a280109ca28010b512801, 0xace29010a4a290109ca29010bdaa801, 0x240000000c000000040bdaa901, 0x54000000440000003c00000034, 0x94000000840000006c0000005c, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x1ac0000019c0000018400000174, 0x55400000334000001d4000001c4, 0x594000005740000056c00000564, 0x5dc000005bc000005ac0000059c, 0x7740000067c00000674000005e4, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0xac400000abc00000ab400000994, 0xaf400000aec00000adc00000acc, 0xbb400000b3400000b2c00000b14, 0xde400000dd400000bcc00000bc4, 0xefc00000ef400000dec]
private def c_11_0 : List Nat := [0x800a8d6df00379be646f0015458052c42886012284c2d392c4000a2c1b04c2d4d9c848b12ac00f0b100481c0832c85962b100034152041a10320a001601a0a2a9e01400733fccd28, 0x2aabe00b56f9acb6e6279e8881934a0c284f002c5bc555a9660076279e074385193c007658b78aaaa0a2090c02511c8d26e23a749e8a0e08d1e4f002c45a8a1c37caa355128800af, 0x6194400986f1556a822c944a0bc4c000b00a411549b2090a724435350991e980026132334780164e5552e9844f371601476411546b20731989e005aad0b6820031d6e5d3700162de, 0xf0b0d46d09a0d08193680174559037814761ab98cc0a00395644f4c330a24d861cc6a9c2817d141e512a05a4f00430e69b4487088be5100186c43127000b580429045135c2ca05c, 0x5ac29046b3d96e16e63d05d52ae0426174592c3787476110247ada1100046764484454226e88800381d28c740036a60a2cc4c000144d36a70a06d0013d304d66430e69c1a97d508a, 0x59e1046f0f19c6ea652918aec73680106840ca0800135402d8e0b0002dc25705801049836835086d001bcec230dc3a1a9800378466f36a10260463a08001708825926d0013cdb00, 0x3ea7d1a2c63b70bc1014b4526083e8011a9a040cd268d00398463e8db1a2d1a8c2a800787abd8cc8f7b879f09c7c97130007339c36e8749e000b680428d67b85b987c6d50171385f, 0x21981a7d0001c1ecd33000260b63834160027889586d5b1bcf8985d1d95466479f4683e1304dbcc75b95082024fb64bc4231a8da0642a00108177abd8cc8f7b8d07c267c379f254, 0x112b0dab62a208080b4281dae7d5d171d26639a3416007439d1a002a13c44b6412b0080b428640ed73eae8b87f401992071101980022561510404279b5308f5d098ccc74284ccc00, 0x629803e940f800445480c087c763517138502f8791454000886a0a35260a800110049e2200456185c1f1d89e009040198ac2a88800225602dff0c8a8047c5c3b02c00018a804004f, 0x6f23c4c0a0008816543787e05014c2e8ecaa47898cc414e90924d91997526714082066005d23c4c6620a74846351a4cc82764a6838316110800d76c18ccc001f1d8b89c2f879144e, 0x28139848121191483c3d05d52dc0404d2c671602000411d1e4705851931485a3d05c20a9040159e4200160b23a1d00168b32d90400ac66028d6236f16168b32d82800ac66028aa78, 0x4ea90a04e1da8474001102198ac052081ade2ac060503821041636530f5b4d62211e0ac7372000433002081ade2a904703a3c864f45a1e29014001102c66cc56028d43520960709d, 0x2e2703c09568ccfe194284dcaa216864006229314660041010cc5c04984fe0900088108205b31580d6f154820a19a74a04e50b08747a0886548852584db80a00378aa412d0e87400, 0x420808661f02d740d3eb1d0a1372b089c9d1b11d4c270008810820501114a80cae81a7d4284dcac20a0b4d24722275c81c4d89c9219001a146271380044084102808a8451987c0b, 0x7339dd0af74824000800a080e0902055a8d53281c008202198b860039f80e0094020100005888108205010cc1913970129c2731500623f84172130bb5410002b0419c10000641422, 0x410102a66638f81aa00080011280393cec3e22c598ca78bc7deaf68cbde34f88e3e63b1e0500250072782a04668097d309c379340e00940200e4f1f1a83e98289b4d60905000362b, 0x47168227a08000020841035bc1505154168e1582c000800a082a0d6f1551c0b6e04452710580010320c1c4160004389c66505002460403802500822bd0242b3501000089401c1401, 0x9402016762282890a791c98d72780c0e090546baddaee77bc0ce815f04c1e000402e4612058025001042082a0a22a801a0b358ad1c106e195b659079e416000400504150502cd62b, 0x92920cf0107c0e0905834360f0f8444213118944e284e579f0260f00022500b3b114144891c986a41809ad4f0346c9e090586bae1eed883ba22ef893c226678a03c9caf3d84c2000, 0x8b90268609275e60c4534c060f004a01001059d88a0a24040de2e339f10c8127228ba036d04801280402cec4505040de2e241286087088001128059d88b2393040de0a1723e4f24, 0x470d4830153942069c82414200005ca2472447c94f01b809ed38808193a0909834220e0f0002c1e0b0000650083b1164724930289010378b91e6746c964e2307ba5d4ec773bde2f2, 0x5311c2215099dc2200941b06eab1e9022ad76c20d080508800102b47840012891c9014100799cd870234954c3d1b91d560f00020200a0a84cd40f0780010019402c15232419c260f, 0x940200212558d06e6b208ad1c12000225001058f4810248c04568d74a389a1200004166a412394c89092716e4d069ad4a1a061d41a0005804a08a1fb68bc033a84801280403c8a46, 0xc80017288090604501ea7556cb2b85c0001059a9048e448489a6b20868a09f3aa7418130002c029c2822804da2f00cea120002d385d012000400044a01e1002114220d220482200, 0x9402c1001470d49a6a44a71041d28054eaa80100db403004a0100f2281020110991032040002250010583c8a1035011041508a382e3426aad38e91e9411a914c978049618ac18053, 0x940041608410551c3426aad385054008bc960e314c47f600602e00944048217810dc7aab08800020b940211c0401c0483022840d380f821620a4544a944a0f002dd3a38232981e00, 0x4f221a43921a300c0000b69563f2baa02c009402c101e172dc4c0a229114a253483106840705970c8310180abf4a8c80a00940101e1722028582d4d83c00019423822350b9a82e00, 0x7b8d1f0ab7c8f40a0003810080005ca0080f0f27036f57b1adeef87c8140c341eaac0800940201601028785cb7130288a9c0da994a2534830e883070580cc8328c17e8b4d1884224, 0x1c1a80a0003806500b020151c030b910142d4b8f54e3526a714403000041728038200a8e01c04d64181142069c824148a6a44a0834154fadc4a03004a00e0b0f0140c9c0dbd5ec6b, 0x983418000080c1607940200a8e03048184d051ac8a2a4481800010400c1607032382a120a134e47535868180094010060822029c8472499d0e150a0bce4060000406074719cd882, 0x470140c020a9a88a35808454e1281c1608010002c060794004080602bf91c0a060449ae91a2711aab283d5ec991ea29ee022f3e1949660be850207daedf8fd0100011280181c1445, 0x1c08025f00800030582008010480400050101d7a050000c16010d81c0005030095c060000c020b3c018000101a3c060002820ca050000808e40280002030800800010400e5007, 0xc0500808a401]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 746529 499360 autsM_0 autsA_1 autsB_11 specs_11 [] 9 9 511 63 155 39 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 499360 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_1 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 1048224) = true := by decide
private def ptags_12 : List Nat := [0x5a2b500007614b0006e14b0006b04b, 0x5a6b5000526b50005e4b50005e2b50, 0x5a4f50005e2f5000568b50005e6b50, 0x5e6f50005a6f5000526f50005e4f50, 0x5e9350005a9350005eb250005eaf50, 0x565058005e3058005a3058005eb450, 0x5e7058005a705800527058005a5058, 0x5eb458005ab458005a9358005ab258, 0x5e4d60005a4d60005e2d60005a2d60, 0x5ead60005e8d60005e6d60005a6d60, 0x5e5060005a5060005e3060005a3060, 0x5ab260005e9060005e7060005a7060, 0x5eb460005e9360005a9360005eb260, 0x526f68005a4f68005e2f68005a2f68, 0x5eb268005ab268005a8f68005a6f68, 0x5a2f70005eb468005ab468005e9368, 0x5a6f70005e4f70005a4f70005e2f70, 0x5aaf70005e8f70005a8f70005e6f70, 0x5a5070005e3070005a3070005eaf70, 0x5a9070005e7070005a7070005e5070, 0x5ab270005eb070005ab070005e9070, 0x5ab470005e9370005a9370005eb270, 0x5a9378005eb278005ab278005eb470, 0x5ab280005eb478005ab478005e9378, 0x5ab480005e9380005a9380005eb280, 0x521020004a102000421020003a102, 0x539020006a102000621020005a102, 0x5c902000541020004c1020005b902, 0x4a182000421820003a1820006e102, 0x3b1820006a1820006218200052182, 0x631820005b182000531820004b182, 0x4c1820005b982000539820006b182, 0x5ba0200053a020006e18200054182, 0x53b020005ca02000542020004c202, 0x543820004c3820006e3020005bb02, 0x5210a0004a10a0004210a0005cb82, 0x4290a0006a10a0006210a0005a10a, 0x6290a0005a90a0005290a0004a90a, 0x5c90a0005410a0004c10a0006a90a, 0x5218a0004a18a0004218a0006e10a, 0x5418a0004c18a0006a18a0006218a, 0x5420a0004c20a0005ba0a0006e18a, 0x5ca8a0005428a0004c28a0005ca0a, 0x5ba120005438a0004c38a0006e28a, 0x4c2920005ca12000542120004c212, 0x4c3920006e2920005ca9200054292, 0x4c21a00043a1a0005cb9200054392, 0x6e31a0004c31a0005ca1a0005421a, 0x543a20004c3a20005cb9a0004c39a, 0x4c32a00053b2a0004bb2a0005cba2, 0x5cbaa000543aa0004c3aa0006e32a, 0xff40005cbb2000543b20004c3b2, 0x101c000010140000100400000ffc, 0x1054000010440000102c00001024, 0x132c000013240000121400001104, 0x134c000013440000133c00001334, 0x14440000143c0000143400001354, 0x14640000145c000014540000144c, 0x1494000014840000147c0000146c, 0x1544]
private def c_12_0 : List Nat := [0xa505f400983935f2caf300ee9298ef26337d0914a5683946f0f2cb40ee009892f15acc40c4c356f200929842f1005658c5f0009d09db71ef00de08097d7126ee, 0x37caed0080ed8000def509f70009e28bf6090005d0f6001edb716a8a331b90f04acdcf60f500eee28bd0f4de04057d7126ee00dad0f3f4269d05db71f400d07d, 0x70074794e7900099d3328ed00ed2814158d2800ed9d9892688c465658f012be4069cb28f1a5bc3b28009d9892d9da22a535ed14684656cbf137bced00748044, 0x733eff51b09939910f7c44c43c8c8004a41c6f7005658f050be4ace604ccfbc1b3ced7dee00dbdddd00eef79298eddb718a33790746f050404ac77900906807, 0xe93366939943450bca3b00c81ef508097cee41330796565846bec93b10475fc1a2cc36360093994110cacc5b41001409f0c483075433c5939945430bcaee00ee, 0x47c91b4acdcf6085001e09e28bd0802633a2909656464785c94c1b16cd8500e28b93990b5f5d45cb85438000cacc5b5f0079dddc6a09ed1e367480e256ea8b90, 0x4b772624bfc800098d9d8008416aeec8002e33be2ad96c14158d8d00cdcf61be0079dddc096a3b8598f49d26a539f3f272ca403b00091e85ee412633a2079646, 0x14f00b83ef00be63ceee616100888915ee00f69980105f0b6d00db710300ae2e338dbedd2a17d96cb9de3102036d0a02003bc83b00c8db712e33be2ad9b9652c, 0xf500036d148cbb10b70f6a449fa739547cc54abb0003aeaaf20d16b70c5a6a7ccc42374035bbbb00e28b8b00ae02036d6117ef9d6adedc0200179399804b105f, 0xb8c5f00aaf2aebb6a048c120cc916888964f500f056a742c94a4c50cebb00036d8b14bb8c8878128964f5aa0db70c5a7ccc35b700036d8b10b70f6a7c44399f, 0x59e99fa7a9f4ec1feb96a43888003bb73302ae14685f10885658bb9fa7a994ece931eb69128c81f4381f96810010146a920f04c98c16128889648800aaf55f0d, 0x158987e23302aeb269316694f1046a44c9164c4ecdb20055b273e9eaf4046a44c916524ecfb2005759878700a7875589003bb7818bd9da22f6a2e23302686f57, 0x818bd9daf6d122a2d3d6d788aaf2046a5ba7894315bb685b0056901fac5b5ac9164ed8c65b003bb7818bd9da22f6a2881589b24588003b81b78bd9da22f6a288, 0xcd89009399439900896def618900342ab3be614fdaa22289001edbdd036ade3454b356a0277d2a1cbe88003be502b7335b7d26a33c24c2b92281003bb73302ae, 0x431e1dde91dc346a9042f099c92a514dce43001b4c4acd990022da8b148c7e123f7f3f00b89a8e94f11e9baf8809dedc6a5442899934b356a027a243c91b4c16, 0x89b4aa1acf6418c9915c34b51a00621ac95c9634b391441d921a00cdce621ac95c9634b391441d92aa002a4dbece63a700b4895cb534b391441d9251005509f1, 0xb85543b451981d913418b55d18000955b889435198dedc6a1da718c916a6991800b489b8aa1a18cfeed0dad1d3d6d7d8c75c98c91b1800186091c9345cb51800, 0x9186d80419d148308f06a18000989b83fa218b16657e21207c4143475691a3e7b439298404448cc1800531d08976a494852c94300a5086a7c1b194acd1a0089, 0xdd036a1a430734491edea0277d1c2abe430098495448b1b64449009851b3f244490018db6a03ddb8f05643b1de998a1c2abe4300985658b151f14300e26e1a00, 0xb81ae36652536f14136a5d22da72782a4a8a13007d77a75d00535d530089349c1d92495d00b81888039249345300036d148c5200e2e4510081e8b889e518db, 0xbe2a4bd9650100db6a4351e35213e8333b3154699153d9010a96904656989f1d26027d01003c5d530051e352136633b9533c5d13002622c2c13c3c00e3146f53, 0xf6a2da011415e487900a1eedf3a53b00e5e70a008b8c1402004351e35213e83b33015b8d148c68d9f63ca257599fa9f41d01004313e851e3520173247d772e, 0x6e70311500026dd90e3c0e0033f6a23b6f0e310e00f6d0338d685759910e289f7436046a0e003368d08d01f41f1d04966a464785c9e75f50510e0e000e387a0e, 0xa2dad05786755511911f1d046a4442b6ab5e350098f1a53a35cb11006dd93ff6a20b4511cc0b00026dd93ff6a20e15288fb3183118005955862800026d1415, 0x86a5654a8150092984448b61500010ae631348e949bf11e1100146d934157830e0002d0d9daf66d0e3fa21528185786687534690ba7113504c96a4e4c16cd0b, 0xe30a09e6145854758ec39ea81e9840184124a508003a37cb180001e2e30a6a92080800010be2e30a09140e1115c8337968dc566a1500010be2e30ae61269151e, 0x1e7d2f2c2ace1e002724bd1e0008ddc8791800cacb5c150008030bdb6af0c454b05d22da7211001131130b00010be212e30a09150869c5114108000b081501e2, 0x37d774bbe2e1c4f8f15001108030bdb6a4015425acc07971d9e8e37248207009808db6a0344078f9f263982070008030bdb6a18ba49b358541e670707000803, 0x1000508dd0798de11030bdb6a1899ba8a2a1cbe110015080301050ae69e8e240500079808ddde15058b0313e324730500d0d9da04052271050008dd0798de11, 0xcdcf60080001dbd9036533b9052b2dcd074a760500012523bf070001db8a7c2c2e2523bf0500b8ba3103000108db036a0b0798150554911d1f110a1324a3a43d, 0x29080b62ce2b601a9aee100f19f6ad0b0001332d0829d96c8b14150001db05118a7c2a2113110078da13000129082d8f0b110001084e6276ce2bb821da780b00, 0x2ac0a516d2d40b0011040400010b033f042ac021da8b0214127e7f3e04000113110b3f210f7cd0f604a50400016178c0210f00d9038b33146c030001158f9503, 0x16bdbda1372294b8a04000103db0504132a298a0300010305db2122820400010403093f0b21a5dedc7c1b29080300033f0409da8b0214127e0b0b00d57f783e, 0x650532b90b4b8a2d2b4a077604000301040532b96bdb088a7cbe634f2523cebc4d0b0001082d080001b8ba30050001db04217c7629082d624ece2b4cb1040003, 0xdf1400100701326c212523c114000301e1130011071001217e7f3e120002041211000b04141000020be30f00078b0b00070402020004036d07000301db6b04d9, 0x20413680906df8e9ba1542056a90d00100701326c1229147c0c0c000204dc150906ae94170c0dc90c0013dee0150010011103041332683069585993147ca1dc, 0x1000204dc0200021502000603c3030002030b040e0300060711840700020b040341060002040f0109060a9ae8020001071004326c120c08147cdc150d010010, 0x703015401000201760100011201000105]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 746529 1048224 autsM_0 autsA_1 autsB_12 specs_12 [] 8 8 255 63 200 31 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1048224 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_1 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 505504) = true := by decide
private def ptags_13 : List Nat := [0x5e6710005a6710005e471000564710, 0x564810005e2810005e871000568710, 0x5e881000568810005e6810005e4810, 0x5e6910005e491000564910005e2910, 0x5e9310005a9310005e891000568910, 0x5e461800564618005e2618005a2618, 0x5a2818005e861800568618005e6618, 0x5e8818005e6818005e4818005e2818, 0x5e6918005e4918005e2918005a2918, 0x5a9318005e8918005a891800568918, 0x564520005e2520005a2520005e9318, 0x568520005e652000526520005e4520, 0x5a2920005e4720005e2720005a2720, 0x5e6920005a6920005e4920005e2920, 0x5a2628005e9320005e8920005a8920, 0x568628005e462800564628005e2628, 0x564828005e2828005a2828005e8628, 0x5e882800568828005e6828005e4828, 0x5e2730005a2730005e9328005a9328, 0x568730005e6730005e473000564730, 0x5e9330005a9330005e8730005a8730, 0x5e9348005e9340005a9340005e9338, 0xa106201099062010910620108906201, 0x994620109146201089462010b906201, 0xa44620109c462010b9462010a146201, 0xb9882010a188201089882010b486201, 0x9c4a2010944a2010bd882010b488201, 0xbd8a2010bd4a2010ac4a2010a44a201, 0xb48c2010ac4c2010a44c20109c4c201, 0xace22010a4a220109ca22010bd4c201, 0xbd883010a48830109c883010bdaa201, 0xbd4a3010b9ca3010a1ca301091ca301, 0x9c8e3010ac4e3010a44e3010bd8a301, 0xbd8e3010bd4e3010acce3010a48e301, 0xb20c4010920c4010a4a230109ca2301, 0x9c904010bd8c4010bd4c4010ba0c401, 0xbdaa4010b5504010acd04010a490401, 0x9c8e5010ba4e5010a24e5010924e501, 0xbd525010ac525010a4525010a48e501, 0xace25010a4a250109ca25010bd92501, 0xa2506010925060108a506010bdaa501, 0xbd506010b4906010a4906010ba50601, 0xa49260109c926010ac526010a452601, 0xa4a260109ca26010bd526010b492601, 0x925070108a507010bdaa6010ace2601, 0xb4907010a49070109c907010ba50701, 0xb4927010a49270109c927010bd50701, 0xace27010a4a270109ca27010bd52701, 0xbd528010acd28010a4928010bdaa701, 0xbdaa8010a4a280109ca28010bd92801, 0xbdaa9010ace29010a4a290109ca2901, 0x34000000240000000c00000004, 0x840000006c0000005c00000044, 0xc4000000bc000000a400000094, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1c4000001ac000001a40000019c, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5e4000005dc000005bc000005ac, 0x7ac000007940000078400000774, 0x8ac0000089c00000894000007bc, 0x904000008f4000008dc000008bc, 0x9b4000009a40000099400000914, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xadc00000acc00000ac400000abc, 0xbb400000b0400000af400000aec, 0xcdc00000cd400000bcc00000bc4, 0xe0c00000df400000de400000dd4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef4]
private def c_13_0 : List Nat := [0x130a12c5b301005c67130024a6c369264c0066b399ed01e0a91f2500120866d240018c070648cae592f190867f012d80863141f1022a920003a203248c00763b8518e006331caec6, 0x2d1840108af49000078498437000080cb717000d08d6301d8e570649246483f80968b607954087893098fc0e4ea85025c2387060c349a486e26001fc04b45b03c1c554e3315c81, 0x3f83c4ec21b8011a686301cf026638b86eb4610092e7f0e89cc82e002844c6846b180ec7078393aae2019d48301ca506e002510cd82e0031c2878170dc0a05001201cbd028056e05, 0x500dd1c2c182441400200f94c37003180ec73f8dc3a641700004045b0a00026342358c07638b8c26d218dc04b72aad97c1f31b343ace40b3c38d05c12c628f0f8003e284087c0097, 0x3814008d340241400342358c07638980a0a0f90c852517164042a5bae1183c289c80a00342358c0713014146d24a794037470b060910f8004c6846b180ec70f828502e219b4949e, 0x281c4e29650d8b47a078e076cb071e0de793a84cce1a20258a0c14300c060064b28b02c000784d220e8a0008a448a44c00669643e00753ae0519190ac6a97038011a68028298f14, 0x258e29000140e973f8a06a222c8a0007f4b8140f21140b00623140012e05160d8fe07019ecb4291d0ec1e2465838f06f3c9d42661200c1484764248ac03001ecf43b14800fe97, 0x6bb60883e540b8009e4f92850000281c3e28193b43cec0f0000a071407c650c0f2ce1ae66ec3dbd106fc49c11371b943c000281c501f194306aa5149883c1d87446201e000784c1e, 0x3726c1c2e000140e1f0f0add85e76b39dccf778a05a45528d4592178489a2d269b51aa5a171b9360e0f0003c050387c562816bb1da5e22a946b21913399eee77bc1a2d269b51aad6, 0x6b039aeb46cb6db43800345a4370005496880a801e0aa589cca672548446c000281dd81f76bb9de5e6733c641e528d45921780da44d16922da6d46a80cb428078b87c75550386000, 0x11c844c039107406000f0140e1f76179da32183183a7f140b516361f2808c2f480bc00050387dd8ed19178601e63074fe2816bb9dece67ac86c3557054e6371c34da8360022daa5a, 0xf8bdf2f8018ca190315c121af7828d5ed0652c1c3b08314258f0a0142c6e000181460330387c5e2b639d8ee13349c05436000140e1f018c97cbf2a8c000050387c5e2b4b9fc6a2c, 0x1b0818cb3528d406000281c3e03190bc6edd6f37dc0e171b95cc3552b9dd01e180cd162b013a4c4386020caa17412c95cb110094a6a4100000630010780a33458049a751c0000a07, 0x381a8541e00028460f3415036af45058140051828a81e5785814006e178b2540daad5e64120f4c610099a8e02a0f00007148aa89f5167e099fa187f405ff00028000a070f8780632, 0x1e9740a050000c3eec2f0a1db188b0fc98162e8d45ab545914480001c522a621017a2c161000006628a07c0a166e899bc186fb81c24c4b88c5835052b04e5855864c61e3204c4000, 0x322ac261931878000312badea3d12800061f12bb0bc28768fddc207785898f02e8d45ab5459144a000187df22b1ebe0baf67b89830201280006b057950400001c522b170f880482b, 0xc800061e7a9980a253108030266733da0ec76bb9df1a78c6de51c79c75e91e8fc805c3e551cc1c230000c0a2531059b8dd2c9784cde0c37dc0e171131c8977308c6a0a0f2b04e58, 0x1879ea6602894c4200c0999ccf680892e4e3e864e2b11f28054a12484cda190000c0a25310784018130892e4e3e865623e4e3d4ccce67b41d8ed3c9a86234072f05400018649e84, 0x4bad45628148b516190000c0a4c012f97e550100006070f8645697270c97cbf2a86400030387dd8ed1925c7e280c8000605129883cf53308030266733da0ec7688c44194b8c80a00, 0x304976100001020ba020000618110983200018141e2c0681c40020c8f4fe16052b024273202800031007dd85e768582aad1a084f819000140e1f0c8d4580f038000e1f028644002, 0xc7af5218a58c040000c1e2c0682832043f8fc50951e84028123c1c402545203016b900800067f1f8a07a722a1056261268690e100000c1405078b01a4e01010e254081c80800, 0x13d49c95051c80c143c03810c4148316e0a0002016b704000064e3e860a85258a642e40400280003028047e281ebd408b527028e45220a640800018a07af50305132712513d300a, 0x53870f88818804000302804089727009ea0a031c8a852588f810850c05d00040000c361a400200003028040897013d49c060a1e0100b6203822bb03000520c5b82c0003028040897, 0x18604c1910b140a000080c08c7011883016130080001019d8ee1363880e802311c0785e0b010000101b1c4a3d8ac5c48020000c0a070081040024bad47a0975bb0bcc60fbb42c15, 0x2f8ac305d008000203013e808c73b1dc2679310604c5f32bec381d028187caa58844a8a90100006010231cc4763b84c306513009f4fb0e0740a1f6733da0703ca6d401124a680c00, 0x1014027f00800020302058020000b7002000280c083d0280002eb02800040401930040000bd4080000c0804000080c3ec7020087e6b]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 666115 505504 autsM_0 autsA_2 autsB_13 specs_13 [] 9 9 511 63 119 40 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 505504 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_2 hmB_13 chk_13
private def autsB_14 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6]]
private def specs_14 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3)]
private theorem hmB_14 : autsB_14.all (isAutWord 7 1685408) = true := by decide
private def ptags_14 : List Nat := [0x3504b0004d04b0001d04b0002704b, 0x5a2b500007c0630006504b0005504b, 0x526b50005e4b5000564b50005e2b50, 0x5ed150005ecb50005a8b5000568b50, 0x5ed158005a935000569350005eb250, 0x5e4d6000564d60005e2d60005a2d60, 0x568d60005a6d6000566d6000526d60, 0x5e4e60005e2e60005a2e60005ead60, 0x568e60005a6e6000566e6000526e60, 0x5a936000569360005eb260005eae60, 0x5e4f6800564f68005e2f68005a2f68, 0x568f68005a6f6800566f6800526f68, 0x5eb268005ed168005ecf68005eaf68, 0x5e3070005a3070005a936800569368, 0x5a70700056707000527070005e5070, 0x5ed170005ed070005eb07000569070, 0x5e3078005a937000569370005eb270, 0x5a70780056707800527078005e5078, 0x5ed178005ed078005eb07800569078, 0x5eb280005a937800569378005eb278, 0x4a9020003a902005a938000569380, 0x3b1020006a902000629020005a902, 0x6b102000631020005b1020004b102, 0x659020006c9020005b9020004b902, 0x5a182000521820004a1820003a182, 0x4b1820003b1820006a18200062182, 0x4b9820006b182000631820005b182, 0x659820006d1820006c9820005b982, 0x6aa0200062a020005aa020004aa02, 0x65a020006d2020006ca020004ba02, 0x65a820006d2820006ca820005ba82, 0x3a90a0004c38200065b020006cb02, 0x5a90a0005290a0004a90a0004290a, 0x5b10a0005310a0004b10a0006290a, 0x5410a0004390a0006b10a0006310a, 0x4a18a0004218a0006d10a0006410a, 0x6a18a0006218a0005a18a0005218a, 0x5b18a0005318a0004b18a0004318a, 0x6418a0005418a0006b18a0006318a, 0x62a0a0005aa0a00052a0a0004aa0a, 0x6d20a0006420a0005420a0006aa0a, 0x6430a0006d28a0006428a0005428a, 0x65b1200065a920005438a0006d30a, 0x6421a00053a1a000543920004c392, 0x5439a0004c39a00065a1a0006d21a, 0x4c3a200065aa20006d2a2000542a2, 0xffc00000ff4000543aa0004c3aa, 0x10240000101c0000101400001004, 0x11340000112c0000111400001104, 0x132400001164000011540000113c, 0x1444000013540000134c00001334, 0x155c00001554000015440000144c, 0x19ac000019940000198400001764, 0x243c0000242c00002424000019b4, 0x254c0000253c0000245400002444, 0x2644]
private def c_14_0 : List Nat := [0xc700d158c600de7fd3dbd411030666742ac1c2c36c6167c544c65c2cd5c719aec500b49b330e9cd5002c18812c00ce53d400d5dcd2d3d4d3007fdd7f00d612de, 0x595f675ddbd39b0a3b98dc0064920a9b00c1c8161f666700de7fd3dbc6d4112c446b2c00de7fd3dbd44c1103062a6c61674038a05c0e2c9b8fc7412c003536b2, 0x20920d8c9e21ab00de7f11df8fd3db060345577441209f0d8c272821ab9e4f450095456b5cd5e0b32a165345002d3619839c0ee000de7f9b0a2284df00de7f11, 0xe04fb3a62a534500ce53800853008f6720536674d52ae0b3ab00dcde7f119b0adf42984e3bb57d414ab67b00de7f11454e4d7b5774ab9b0a983b3e7d45008f41, 0x11d3dbc5c62c7a455038bb614500de7f11c52c57677ad3db03067d6b18ae8b28218d0e149ea9465000dcde7f11457b8f95d381db0603ab575c503998660dd5a5, 0x4619007b625062006290d6d80c7b00de7f117671d3db75c6387100de7f9b0a3e987100719dd6500cd85700d6d75000de7f11459b0adf983b7d3e4a744500de7f, 0xde7f11455776717d5c0d9b0a259884470d00de7f1145715c676b7d765762d32cdb7506034019412092c7b2ae0d971b275152ac0d008fa3180eae8b191497a7, 0xd707c2f45000d1828280064d61350701922601b2896da452800d8d945005986d6d80c190064693b1800de7f110d59545fdc677671ad6b1826208f0a9884470d, 0x1671000d69554e474d59ba2a6d1070601b670057627f0d6964413eb84056251f555e477d1070732f25005c8a0b56000d69d6135070286257452f4756191b2800, 0x105e6d02d4c6c867700ea43e1f561f0093993770001b362991850e67000d70601b45007f0d69625725760ba19467718a4a4510796d2a25002671adae277100c1, 0xe3655278c8e2625004ea7a54d3600287f1fd3dbd40d026d0469646729361b3d85970e25000d696425185922551f7d3e4a741f000d25186859642245427f690b, 0x5967700f0ea2a44118000d287f1fd3db6dbbc6d402046964625725595d475155260e70291585250097872d249e260057620d287f1fd3db6dbbc602050425700f, 0x1a21831f1125b7264fc57a2c1f00729f0a26000d7f112e497a88310a662c2500725a491f00d612137818000d180d0064287f1fd3db04056d02d4c6bb25184268, 0xd271f423b919e5a221c54874628000d1fd613de27423b915a7e1c528727000dde187243919e3027001f97913a25001f689650d81f000d3597914243187f59, 0x7a532a14000d9e30871c840ad3aa9cdb14c6a4a93814000d277f2528116e34b3331f433ab065938753212a5f741620ad16000d2872271f309e831c215a544728, 0x1640389a6b110bd3db04d40e70a02904000d34b4bb3316700e656a371c00bbbcbec0d1d0cf16000d25143514000d277f2528111f6e34b3bb33169e1452466a99, 0x6021000d35631cb17f04c1c2c3afc4400b38581f6573202f4c117a20000d6573782f3e545a1a20000e10a0932f4c7a1f000d7f9a6b110bd3db5e5d1a0b007fbb, 0xb4cadb3407d30b262e2b5401b910447a0700186573781b5b01116b7a4b010001dd0100c0cbcdd10707000d35631cb12013de0c2140bbaf20000d65732f821a1b, 0x8040008d208000d350b1b666f040400167f111002d40e70a0291b000d7fc10b11105e5d1a0b000dc1c2c3c40b35666f381f580b000d187f35bbbdbfc8c9cc61, 0x114d6de0c960718733b5a7e22488207000114d60c96de3c5b7e233b827247070014204243187f07046573782f11547a013201000d3504341cb433161b7003, 0xd01077f680c093cbbc85b6ab3230b54ad6e17115a5547070001680c403c5b6a231e0b5d6e94d209090001687f65730b6e11783b5a7e2248540c000d3433b30b, 0x209070114101b6c090001683c0299890b230c0200094001683c076e94100fc66c5d7089150c000940437f07140e0877021102000d0701bb61b310346e0900, 0x70d350e000b7f0c00090d0702d650de0b13552f1a6a19480b00d613127c0b0002070d2e090001620700015702000701d613010007011402096e0b930e080301, 0x260600010b0c09120f766b403fb87541390826a80f000c09010d070b12111055c6751a37405d941e0f890f000d0e010b34b4bb3316403770766a530f2aa11200, 0x97914624830200080b01750f000f1208080006020765732f1200060207a0932f0f000c090d070b020f0611557c1a2f596a4806000b010c090f760640dbb8d341, 0x80f0101000b01020d0e12090c0503c6386b5c341dd5840a0100020b017601000c09010d0607120b0e0211107255751a0459]
private def chunks_14 : List Nat := c_14_0
private theorem chk_14 : checkSymLeaf 1581345 1685408 autsM_0 autsA_0 autsB_14 specs_14 [] 8 8 255 63 130 33 ptags_14 chunks_14 = true := by decide +kernel
private theorem solve_14 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1685408 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_14 hmM_0 hmA_0 hmB_14 chk_14
private def autsB_15 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6]]
private def specs_15 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private theorem hmB_15 : autsB_15.all (isAutWord 7 509088) = true := by decide
private def ptags_15 : List Nat := [0x5e8710005e6710005e4710005e2710, 0x5e6810005e481000564810005aa710, 0x5e6910005e491000564910005e8810, 0x5e2618005a2618005e9310005e8910, 0x5aa61800526618005e461800564618, 0x526818005e4818005e2818005a2818, 0x5e2918005a2918005aa818005e8818, 0x5aa918005e8918005e491800564918, 0x5e4520005e2520005a2520005e9318, 0x5a2920005e4720005e2720005a2720, 0x5e9320005e492000564920005e2920, 0x5e462800564628005e2628005a2628, 0x5a2828005aa628005e662800526628, 0x5e9328005e6828005e4828005e2828, 0x5e473000564730005e2730005a2730, 0x5e9330005e8730005e673000526730, 0x8906201005e9348005e9340005e9338, 0xb946201089462010b9062010a906201, 0xb1882010ac462010a44620109c46201, 0xa44a20109c4a2010944a2010b988201, 0xa4a220109ca22010a44c20109c4c201, 0x91ca3010bd883010ad222010ace2201, 0xbd4e3010bd4a3010b48a3010b9ca301, 0xace23010a4a230109ca23010bd8e301, 0xba0c4010b5243010b4e43010ad22301, 0xb5244010b4e44010bd904010bd8c401, 0x944e5010ba4e5010aa4e5010924e501, 0xbd8e5010b48e5010a48e50109c8e501, 0xa4a250109ca25010bd925010bd52501, 0xb250601092506010b5245010b4e4501, 0xbd526010b492601094506010ba50601, 0xad226010ace26010a4a260109ca2601, 0x925070108a507010b5246010b4e4601, 0xbd507010a49070109c907010ba50701, 0x9ca27010bd9270109c927010bd90701, 0xa4928010b5247010b4e47010a4a2701, 0xace28010a4a280109ca28010bd52801, 0x9ca29010b5248010b4e48010ad22801, 0xc000000040b5249010a4a2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x334000001a40000019c00000184, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x894000007740000067c00000674, 0x8dc000008bc000008ac0000089c, 0x92c0000091c00000904000008f4, 0xab4000009ac000009a400000994, 0xaec00000adc00000ac400000abc, 0xdd400000cdc00000cd400000bb4, 0xefc00000ef400000dec00000de4]
private def c_15_0 : List Nat := [0x9c9d9e9fa1a3d0cccfce9f0001b2a700a7b1bfc9d1d4dadb4859010100101c1679db00442e352364da008c8d41b30044b3b00044269b009bb0444400464d12d9, 0x999900449c9d9e9fcdd3ccd2daa31016796426982b9967682c9f004422257099009899439800449c9d9e9fdba32e3523649f0048a153540ea300485902a10044, 0x124d641753026b1e0d4a191f900d00090d900d0053540e53005e5f21670044832c276b29982b270067682c2c00442299acadaeb183af830044292872b1004426, 0x144b2b5b4ae004425ad00737438990001bd9000014783006b5929686800981e6800442929009bb0b3a7191f540044231f00010d1900449fa8a9aaaba32767, 0xd52900296b1f839099be242cad288b2800d95468af00681f839099be242ca6adaf29288b6800442828008390beae9c9db6d8a0a5a2a4af0001d79d00449c9d9c, 0x1c08b00af543654003683671f4836002829d636ad2c8b6b9d98360044262c6b2b9d001f99248b00289dd88b158916481f993696974236005d6263218b0001, 0x461f36005436464d893600621089007d7e406200369b62b3cb633600019f630001ca6200af54464d67109c8b9ec19016be211566ad893c8e8f41540062632121, 0x6462ac708281401700392d70700001b04d5302b100b07d7e40b000ac3ab00001a9a70001a88900368968af9b63b0a76800689bb3af0054464d89890036836748, 0x5436688389a717a8afa94d62b0ac2e70828140360044aba90044aaa8000117272e62170044234d64533507929342270044019fa8a9aaaba32767b16b1e7717, 0xc2c3c4c5c6c7c85e5f18aa003507929342350012115c80007f80407f00447374474ebdb238bcbeb4a1b5681c6b263c024da100b6bbb8b9680036545400015354, 0xa19f0d272e7f3b533c0d0044272e7f23806753465300272e7f80675c5335850b98885a0655560e5300aa9793341a5a5a00aaab961a345aaa005e5f18ab00c092, 0x144627d7e3c270d696d753d228d47262c6b2b2b00624d64077a8734429647007374313c0044010d177374474ebdb2bcbeb4b53b7d7e310d0068bab7b93b00, 0x231e26b32200440d226f7576381eb33a39652522000d58696b591e1e00442d2282816540220001440d697d7e623c272b316e763d228c9d4d64077a863442972b, 0x696cb31e232712460b35853900010d2d6cb31e272e2d0044010d3bae2b1e272e2d002b8e8f412b00443a262539652b004401bc0d2b226cb23bb4b52200440d22, 0x135103088635000409870900484d1232004401bc2d220d5869992327124635326d033e5123000199270d3238516e0e3f5232004423460b358535004401220d58, 0x610a040400013b52040e513e180706910400878618180001403f51033891068786183b00070886380044010d690b39231e26bc2d22586407094a56520a7c1160, 0xa60e711d640709523c51033804000144c0c1267f188e2557151b7872331d0001033e5118000a1d2a450e0012161c79060001231ebc2d220d58690b357f114b60, 0x622e708281401900060d0e1906003654640d076b840b0e0001270d000412305906005404040044010d5869bc222dc039231e26320b049cc19ea0aea268a406a5, 0x17190b0a717c2f7d131d0338060001491d0001521900014a1700015612000462307f12112f5b11008389a7a8a90617190eac620600365419640d076b770b1900, 0x722012009495ab0d0036540402b32b065f5e83640d07098412190b0a13717c7d2f0a0001a31d000d171700042e62301700045436830602b32b11640d07098412, 0x2b18038e66ad030036540307030001095240510338030004543606678302b32b0a6218307f8e2fad5b571a144c0d34120b8a430c9a1320056a05000155130071, 0x30616070590be590c9615575dad0d003608370a0c00014f0a003654079293420600039c639e050eb32b05009c9e17631059b33a05003683066717591db30a05, 0xc1ad6615572108005436030590be070d02090e101912080a013101000151010054360d02030616070590be96861541578fad1200015010003654022b0e003654, 0x201280300365401029bb302003654030590be0108850b981c09575dad010054360401640803850b981c5930620f1b7b090054360164030590be023a188b118e, 0x401240400080306160300070608150700088308000306060009079607000336540707000805030c0900030285030005011f080003026b05003654030b980300, 0x70302080401010001285d29add6010004012c040005]
private def chunks_15 : List Nat := c_15_0
private theorem chk_15 : checkSymLeaf 666115 509088 autsM_0 autsA_2 autsB_15 specs_15 [] 8 8 255 63 178 38 ptags_15 chunks_15 = true := by decide +kernel
private theorem solve_15 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 509088 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_15 hmM_0 hmA_2 hmB_15 chk_15
private def autsB_16 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_16 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3)]
private theorem hmB_16 : autsB_16.all (isAutWord 7 1304496) = true := by decide
private def ptags_16 : List Nat := [0x5e2b50005a2b500007c0630002b04b, 0x5e6b5000566b50005e4b5000564b50, 0x56935000569250005ed150005ecb50, 0x56935800569258005ed158005ab450, 0x5a8d60005e6d60005e4d60005e2d60, 0x5e4e6000524e60005a2e60005ecd60, 0x5aae60005a8e60005e6e6000526e60, 0x5e2f68005a2f6800569360005ece60, 0x5a8f68005e6f68005e4f6800524f68, 0x5a307000569268005ed168005aaf68, 0x5a9070005e7070005e5070005e3070, 0x5a307800569270005ed170005ab070, 0x56707800527078005e5078005e3078, 0x569278005ed178005ed078005e7078, 0x569280005ed180005ab47800569378, 0x429020003a902005ab48000569380, 0x629020005a902000529020004a902, 0x4b102000431020003b1020006a902, 0x53902000439020006b10200053102, 0x421820003a1820006d1020005b902, 0x431820006a182000521820004a182, 0x6b182000631820005b18200053182, 0x6d182000641820005398200043982, 0x6aa0200062a020005aa0200052a02, 0x6da820006d2820006d20200064202, 0x3a90a00064c020004c3820006d302, 0x6a90a0006290a0005a90a0004290a, 0x6310a0005b10a0004310a0003b10a, 0x4a18a0004218a0003a18a0006b10a, 0x4318a0006a18a0006218a0005a18a, 0x6d98a0006d18a0006b18a0006318a, 0x6d20a0006aa0a00062a0a0005aa0a, 0x6d30a0006da8a0006d28a0006da0a, 0x43a9200064c0a0004c38a0006db0a, 0x43b1200064a92000642920004ba92, 0x4c39200064b12000643120004bb12, 0x43b1a00064a1a0004ba1a00043a1a, 0x4c39a00064b1a0006431a0004bb1a, 0x642a20004baa200043aa200064c1a, 0x4c3aa00064c220004c3a200064aa2, 0xff400064c320004c3b200064c2a, 0x101c000010140000100400000ffc, 0x1054000010440000102c00001024, 0x11340000112c0000111400001104, 0x115c00001154000011440000113c, 0x1184000011740000116c00001164, 0x11b40000119c000011940000118c, 0x1224000011f4000011e4000011cc, 0x133400001324000012440000123c, 0x144c00001444000013540000134c, 0x15640000155c0000155400001544, 0x1764000015a40000159400001584, 0x198c000019840000188c00001884, 0x231c00002314000019b4000019a4, 0x2374000023640000235400002334, 0x254c0000253c0000253400002424, 0x256400002554]
private def c_16_0 : List Nat := [0x113b29607f161f5779091100e51116301f577909110016e316002e16607f446b0916006c7a111100455811e50031e4e4002037587ae316446b09e4005f7e09e3, 0x7300dfd60d0d00a9c6c8d0026b00a6a85400b1b344005478df0d1f0073500ddedf1600e0e10d00e2900c00dd0b0b000d0b0c670b00adc3c9d0111100e4111100, 0x1779705014ac5aaba5a7aa0100110b0a094c79701714521700c93f68046700d304660066de0887860e080078870867660a6600090e6786087800a4724f4a7104, 0x8b50154a000b5b59d30a0365627e792c5000a4724f607f044a00587a0917006609a44f0900734a7109140011016766463028e30900110b08066601094c4b4667, 0x1f44a4a5a7a94a14171820501f00312a504a00110c411fb51689aeaf44c7c454c56b4a312a5044007f60095000110c41b589aeaf444f72d4d50d161417184a37, 0xa92ea4545b00029b295b00d0d1cad2cb020200456c095a001141124453182bac8dab29aaa45459004a1853009f9e2e4a00537709440014171241001141890c16, 0x3a38a1380011891f41595a315b718d442b1f00115b4436719ba0c232229626c0c15b003731a171327100023720a1942271003b3602a12032229436005b37319d, 0x13028e30100a4724f6b0445601a189e04006c7f1a189e6b00112a298c3a000b09a49272130e5c7e76240e0011091d2ea4c7c4927254c5130e6b58703b390039, 0x4a18633864830613582a476e05070051740706000b5a09606338644a18390e3a01130451749307157d2f5221248a010013989926040011587a08066766464b04, 0x2f49520e275601000b8338425d1e2f6f7527550e21000e3e0e003c3da30e00117f5a187a2a3a8c6ea44f3b0a8e571d5f080f7c83250800827b2408000b017f5a, 0xb2bd91b4bcb5b7bbb90800120407000602a03b32a306003731a1a2320600010601005a061a096006006c7f1a06000b5a017f4a07081304742106108238435e1e, 0x6120e1623185010001106141741070e0c2316501807009899260e001f0614170706000b1f015b06bf2b4407713608624e190600113fa00a225726ae98afbeb0, 0x350e2213121f9ab6bab80e001112a4b4aeb2af1f0031209513001107060c105a23350e8d223112a49aaebaafb8b2b6b4100011021288cecf1200c9cacdcc1200, 0xd50d61030a7e76635c240600110e4407063510373112a9466da2d8322ad99cda2edb54060002a9dca4a5a712000607350e44023b29a3322a9a10000706100123, 0x70188021417042202001106010b0788023b32a3355bbf2b44220804624e190200070101000611900700110b070e44065a0153180c2b168d48593b3f688fd41d, 0xc001102010a313512a9466dd8d9dadb549523440c02000408063a2e9c0c000408a10a000201370800040804000611020132318c080007011417042204000611, 0x407050400110b4c1e194d5d05386a050004064004000406691300087e0800085f1200010c9310000d0e0c150c000408068a0e0002140d000c0a012301000217, 0x50500020e0a130505000b05096562331b4205000b050f8480331b42050081851c346a05000405100400070d1a05000d0e1d04001012080403030003d7030013, 0x40203012c0100050202000b0265020005040604000b620600050905000104030505001302050500050f81852d050080842c0500050101000c019701000304]
private def chunks_16 : List Nat := c_16_0
private theorem chk_16 : checkSymLeaf 1581345 1304496 autsM_0 autsA_0 autsB_16 specs_16 [] 8 8 255 63 138 32 ptags_16 chunks_16 = true := by decide +kernel
private theorem solve_16 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1304496 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_16 hmM_0 hmA_0 hmB_16 chk_16
private def autsB_17 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5]]
private def specs_17 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private theorem hmB_17 : autsB_17.all (isAutWord 7 1048288) = true := by decide
private def ptags_17 : List Nat := [0x568b50005e6b50005e4b5000564b50, 0x5e4f50005a4f50005aab50005e8b50, 0x5eb450005e9350005eb250005eb150, 0x5eb258005ab258005eb158005ab158, 0x5a2d6000562d60005eb458005ab458, 0x5e4d60005a4d6000564d60005e2d60, 0x5e3060005a3060005e8d6000568d60, 0x5a9060005a7060005e5060005a5060, 0x5eb260005ab260005eb160005ab160, 0x5eb460005ab460005e9360005a9360, 0x5ab168005a6f68005e4f68005a4f68, 0x5e9368005eb268005ab268005eb168, 0x5a2f7000562f70005eb468005ab468, 0x5e4f70005a4f7000564f70005e2f70, 0x5a307000563070005a8f7000568f70, 0x5e5070005a507000565070005e3070, 0x5ab270005eb170005ab17000569070, 0x5ab470005e9370005a9370005eb270, 0x5ab278005eb178005ab178005eb470, 0x5ab478005e9378005a9378005eb278, 0x5ab280005eb180005ab180005eb478, 0x5ab480005e9380005a9380005eb280, 0x52102000421020003a102005eb480, 0x5390200043902000621020005a102, 0x52182000421820003a1820005c902, 0x431820003b182000621820005a182, 0x6b182000631820005b18200053182, 0x6e2020005ca020006e18200043982, 0x4210a000543820004c3820006e302, 0x4290a0006a10a0005a10a0005210a, 0x5c90a0006a90a0006290a0005a90a, 0x5a18a0005218a0004218a0006e10a, 0x6e18a0005418a0006a18a0006218a, 0x5438a0006e28a0006e20a0005ca0a, 0x5ca9200043a920006e2120005ca12, 0x5ca1a000543920004c3920006e292, 0x5439a0004c39a0005cb1a0006e21a, 0x5432a00043b2a000543a20004c3a2, 0x543aa0004c3aa0006e32a0005cb2a, 0x101c00001004000543b20004c3b2, 0x1324000012140000110400001024, 0x13440000133c000013340000132c, 0x136c0000135c000013540000134c, 0x1444000014340000138400001374, 0x154400001464000014540000144c, 0x15740000156c00001554]
private def c_17_0 : List Nat := [0x28002f329124000c238a2300240a0c0022288f0a000a0c09730900a42f32704200424448963200434549962f008079361200100e0e000e12880e002d2f32942d, 0x8a17aa81a80b00a4b7788e8f0ba25f0807258d0b00b78e8f260b0002af73720b02004a4b9a4300513131004d4b9c31005553599e2e005254589e2c002e2c3194, 0x1002a4426e80281000747e160b0029092d65328166a507a7afb0b5020bb1b607002d0e8042020b0b002d0965320b5e6617b78e8f250b002d0965322fa50b1877, 0xa5a8170042092f2482280e6a792c2e31439a07509c44004c09077e6302087b0c5d790b1007000f0d118810002f32860b0009290724655d0c0b16105b7b080700, 0x9c440042092f4402450b82770710490c7933509c07004815a3624900a25a48002f0b8277102d0c6a792c2e9a31450042322f747e234418771744008aaa176681, 0x8709a706a6060078742d0e80122f3242338a25218f21000e092527617c032500070c440e793642092d496a3b333e9733000c0742092f450b82102d4979123350, 0xabad6b3f3c9d9e56060078742d7b0c44495d76091006a445873770665e3d274a2b92931f148e0600998c1f4a00403d9e9d573d002c272e450071a42700364c65, 0x802f0d00aa7d0a000e02804202002d7821062a0a06007b0a7478121f09650b0d11880a00a4a6a7872937661f0078740638770c44495d760910a4a670a937ae7a, 0x20d0c44115d8001af1f5f1506006db41f002d06020c44115d8001afb05fb2159fa1a0110018b3118f261100b38e110002770d2f65800910a4a6a90d000a770f, 0x9a4301a906004754647700d009493300200062d020d0c44185d800901a40f681e273f1d5e01004211800e7e630f0f000f01652f32860f00a4282d6e11002d06, 0x41980100755c0504002d02802f3377020002017e2d100b6509a4a6a90a0c15a20d83041a6064264689020049a4705e3d271a60151b671a001a20691a00a22d65, 0x3c0600010e100b0aa984286509a4a602002d060118026580090e10a4a60aa901000601182f32427717020001062d7e020e802f3242338a23092512796a04393e, 0x40a19057f02005c64190a0047469108000e856f0303000102777b2f8076281184a7a5666b0613a25a350a160b38086306009b9c4f0b00a25f088b0a00a36762, 0x40e050003017976314207240936286a2c2e439a9b9c4e0400020c03000106022f324207248a0928256a043e419e3b4814a362020001060280762811090308, 0x4a90800041004000703a6080003a407000309030007035d030005024407000601020706002f07a25a3d6c095d0c07002f225d096c401c9e9d57070005018206, 0x340200030696030006010208463a959c34030002075e020008030129010004050184010003060f030002047a0800080902ab0200040105090900ac8409000805, 0x301084e010002019c010002019b0300030802]
private def chunks_17 : List Nat := c_17_0
private theorem chk_17 : checkSymLeaf 746529 1048288 autsM_0 autsA_1 autsB_17 specs_17 [] 8 8 255 63 113 28 ptags_17 chunks_17 = true := by decide +kernel
private theorem solve_17 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1048288 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_17 hmM_0 hmA_1 hmB_17 chk_17
private def autsB_18 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,5,6,3,4],[0,2,1,3,4,5,6],[0,2,1,5,6,3,4],[1,0,2,3,4,5,6],[1,0,2,5,6,3,4],[1,2,0,3,4,5,6],[1,2,0,5,6,3,4],[2,0,1,3,4,5,6],[2,0,1,5,6,3,4],[2,1,0,3,4,5,6],[2,1,0,5,6,3,4]]
private def specs_18 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11)]
private theorem hmB_18 : autsB_18.all (isAutWord 7 1039864) = true := by decide
private def ptags_18 : List Nat := [0x6b24b0006e14b0006b04b0003b04b, 0x524b50005e2b500006e34b0006d34b, 0x5a6b5000566b50005e4b5000564b50, 0x526f50005e4f50005a4f50005e6b50, 0x5e9350005e6f50005a6f5000566f50, 0x565058005e3058005eb350005ab350, 0x5e9258005eb158005ab158005e9158, 0x5eb358005e9358005eb258005ab258, 0x564d60005e2d6000562d6000522d60, 0x5e6d60005a6d6000566d60005e4d60, 0x5eb0600056506000525060005aad60, 0x5e9260005eb160005ab160005e9160, 0x5ab360005e9360005eb260005ab260, 0x5e9168005e6f6800566f68005eb360, 0x5ab268005e9268005eb168005ab168, 0x5eb368005ab368005e9368005eb268, 0x566f7000526f70005e4f7000562f70, 0x5a30700056307000523070005e6f70, 0x527070005a50700056507000525070, 0x5e9170005e7070005a707000567070, 0x5ab270005e9270005eb170005ab170, 0x5eb370005ab370005e9370005eb270, 0x5ab380005ab280005ab180005e9378, 0x5a102000521020003a102005eb380, 0x5d102000439020006a10200062102, 0x421820003a1820006e10200065102, 0x3b1820006a182000621820005a182, 0x5d1820006b182000631820005b182, 0x6e2020005d2020006e18200065182, 0x4a10a0004210a0004c3820005d302, 0x4290a0006a10a0005a10a0005210a, 0x6a90a0005a90a0005290a0004a90a, 0x5a18a0004a18a0004218a0004c10a, 0x5d18a0004c18a0004b98a0006a18a, 0x6e20a0006520a0005d20a0006e18a, 0x6e2120004c38a0006528a0005d28a, 0x4bb1a0006e21a0004c3920006e292, 0x4c3a20004c39a0006e31a0004c31a, 0x11040004c3b20006e32a0004bb2a, 0x13340000132c0000132400001214, 0x13540000134c000013440000133c, 0x143c000014340000136c00001364, 0x147c0000146c000014640000145c, 0x1a940000166c0000166400001654]
private def c_18_0 : List Nat := [0x6960266c00670b6a6e486a009d6c67009d670b00766984159e02a0030900760b09030300208f1aa10303001e1b208f20009ead010200760201160100a7b07676, 0x5758902833356b6414710076713f279e616557336966169d00769da715169e7271387100769d6c575893384028706214a700760b676a156c575847936d409d00, 0x1a00a1a379a423003c39971800761458626b3a6d3d38235e479b4a9d25688218088808009c63771808889d009c5e5e00940b473d003a3d973a007671279d156c, 0x1796170033356406005658730500761571149f086960183a34356b5623251d8aa2a4a5a605062224040400760c1560691a878f8a2419777c80422500760c1a8f, 0x241e211e000560647f574421183a9321006d703d215e474199210076ad15040506627b0d713490576973183a1722632495682b754924006960242400940b8648, 0x697305187b6e6a0722759c5e46019b0a4b2a7701005a5b5c9b0700767115040506627b0d1e878facaf1b07ae21a834a9ab7c0e0f91040076150405067b62710a, 0x60290f0076200e1502a0030300058504696d703e383d0e00403a0400049ea00120020305067b01007601049e71217a16575874010076049e7134356561665716, 0x3010a1a56588a1b02001f191b001c198f19006b740457841a0076a80d0aa981aa0a00762003149e9f150f1a03001a1d1a000f046957588c0f006b8956582369, 0x14108d44698a04566b080076010e14076b58456080322f9207000e0304696d580844077b377f2c9a070076039e020e161a02001a588404720a1a00183f0a0002, 0x1150c7d12071908051057447f8d115943925f2d2e91070031329011007603017d0719080569607304436b8d7e13101893172292303191100044366911100076, 0x161405014d576d040a930200760102150703140e1b0d7d128e1043578b010076021503081b0f6b04696d88383e3d030056588a0f00760207150e0f9f08007603, 0x2790060076020315167405000151549803000152559802007601020304094d57586d7415010002016b6f4f03007601141605026973040a4c93754e5d96020076, 0x60b674705007609020307080e8c7b0c0f0700017883280f00201b880e00383e3b970800090502039e7470063e3b97070076010905020314703885930d788306, 0x7000602070508039e6a7322505e0500070260080076040615167207000302020004067601056b8593160d0360788326030005040400050a06000902056d076b, 0x40201980100020353020002035004000504028a020004200400041b05000506048904000576070c050001020778836c]
private def chunks_18 : List Nat := c_18_0
private theorem chk_18 : checkSymLeaf 746529 1039864 autsM_0 autsA_1 autsB_18 specs_18 [] 8 8 255 63 95 30 ptags_18 chunks_18 = true := by decide +kernel
private theorem solve_18 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1039864 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_18 hmM_0 hmA_1 hmB_18 chk_18
private def autsB_19 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6],[0,2,1,4,3,5,6],[0,2,4,1,5,3,6],[0,3,1,5,2,4,6],[0,3,5,1,4,2,6],[0,4,2,5,1,3,6],[0,4,5,2,3,1,6],[0,5,3,4,1,2,6],[0,5,4,3,2,1,6]]
private def specs_19 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9)]
private theorem hmB_19 : autsB_19.all (isAutWord 7 2071200) = true := by decide
private def ptags_19 : List Nat := [0x564b50005e2b50000170630000f063, 0x564c50005e2c5000568b5000526b50, 0x5e2f58005e9350005eb25000526c50, 0x5ed258005eb258005e8f58005e4f58, 0x5eb060005e7060005e5060005e3060, 0x5e2f68005e2e68005ed260005eb260, 0x5e9368005ed268005eb268005e4f68, 0x5ed270005eb270005e7070005e3070, 0x5e9378005ed278005eb278005e9370, 0x5ed380005e9380005ed280005eb280, 0x439820006b182000431820003b182, 0x6b282000432820003b2820006aa02, 0x543820004c3820004c30200043a82, 0x4c18a0004318a0006990a0004190a, 0x4c38a0005430a0004c30a0005418a, 0x65a920006aa1200065b8a0005438a, 0x65b9a0005cb92000543920004c392, 0x65ba20005cba2000543a20004c3a2, 0x543aa0004c3aa00065b2a0006532a, 0x653b20005cbb20004c3b200065baa, 0x100400000ffc00000ff400065bb2, 0x102c000010240000101c00001014, 0x10740000105c0000105400001044, 0x1544000013240000110400001084, 0x1984000017640000166c00001664, 0x19d4000019bc000019a400001994, 0x1ba400001a1400001a04000019f4, 0x1ed400001ddc00001dcc00001dc4, 0x233c0000231c00002314000020f4, 0x243c0000242c00002344]
private def c_19_0 : List Nat := [0x6c0c00ae4280208b190a0007d04840016bf161d600be1c38066d058b0064c1800b122246626980090c6462b00605890019346e2189731219, 0x14b5820165f6291400c040803b84080390408039763000c2c405f024521c587007500b0084c9a36c220a178c3977e1c003568400a1778383, 0x22d19b62e3c83e1001e3d0a5c004e3c1e3d0a280070d814e1a445b621820006421c007e1c7904ddcc5196a23a06dee5c1c0c039751020007, 0x9c2c22f0ab0ca24635b11a536f810552b58b36ee5d2c5600100e99050a038040ae8200dbb829a0a037bb749cd0054dc218001c360522008a, 0x183844c968de68ccb856c488c184242801e41f0500041284e617ac32891ca9211b0d1cec200509e8112652184009d41ea0762c73e08018, 0x6b41800c0c1800e18404154a9d5af62c85b4308b60800404154a9d5af91765cd9f469d5ad1239a140070c112a6a2169116c33231448e684, 0xc0874a040020e04080080a783000c38204001871610004]
private def chunks_19 : List Nat := c_19_0
private theorem chk_19 : checkSymLeaf 666115 2071200 autsM_0 autsA_2 autsB_19 specs_19 [] 7 7 127 63 49 28 ptags_19 chunks_19 = true := by decide +kernel
private theorem solve_19 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 2071200 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_19 hmM_0 hmA_2 hmB_19 chk_19
private def autsB_20 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5],[1,0,3,2,4,5,6],[1,0,3,2,4,6,5],[1,3,0,4,2,5,6],[1,3,0,4,2,6,5],[2,0,4,1,3,5,6],[2,0,4,1,3,6,5],[2,4,0,3,1,5,6],[2,4,0,3,1,6,5],[3,1,4,0,2,5,6],[3,1,4,0,2,6,5],[3,4,1,2,0,5,6],[3,4,1,2,0,6,5],[4,2,3,0,1,5,6],[4,2,3,0,1,6,5],[4,3,2,1,0,5,6],[4,3,2,1,0,6,5]]
private def specs_20 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6)]
private theorem hmB_20 : autsB_20.all (isAutWord 7 1047788) = true := by decide
private def ptags_20 : List Nat := [0x2b04b0002704b0001704b0000f04b, 0x2714b0000f14b0006904b0006304b, 0x6614b0006314b0002b14b0001b14b, 0x526b50004e4b500006a14b0003a14b, 0x5a7250005aab50005a8b50005a6b50, 0x5a9158005e9350005a9350005e7250, 0x5a7258005eb158005ab158005e9158, 0x564d60005e9358005a9358005ab258, 0x522f6800564e6000522e60005a4d60, 0x5ab168005a9168005a2f6800562f68, 0x5a9170005a30700056307000523070, 0x523078005e7270005eb170005ab170, 0x5e9178005a9178005a307800563078, 0x5eb280005ab280005e9180005a9180, 0x43902000531020003b1020003a902, 0x52a0200043982000421820003a182, 0x5a90a0006e3020005420200062a02, 0x3a18a0006310a0005b10a0003b10a, 0x5b18a0006218a0005a18a0005218a, 0x62a0a0005aa0a00052a0a0006318a, 0x5d21a0005d30a0005430a0005ca0a, 0x15440000110400000ff40006e2a2, 0x19ac000019940000198400001764, 0x19e4000019dc000019c4000019b4, 0x253400001a1400001a04000019ec, 0x264c0000254c000025440000253c, 0x27640000275c000027540000265c, 0x276c]
private def c_20_0 : List Nat := [0x1a0376cdf7798e1a6c600ddb37dde790a940c60c90181805cb7cc070e3c805975c406add6b800df776dab772d00c9977801f973e501ab5ee, 0x5b50c80e036d5732f55bf786cc808f3509b00e8c6ad664059751756dc994c00e03c800b0e4780ac39eeac9a0700acf646adb9348f1c0030c, 0x147848406089820184262080351e238c204002c51f140356dbf6ef5c320390d1c665cd5634010e5c06da3341332aefde1b320068e32a13ac, 0xacb16850d267240e00690027414f4a1400de16809ccf98b170a1005ad43cc448cc4180303a54c540805ad5b4c82c01c4010648080b5ab699, 0x2cba1515e1c0701a1ebbd5826d017ef0e820680380e04390611b276f6148480ddc766fbbcc30c359040970da9880050ac31201bb5a620010, 0x105c1e810006b0201c39010c23609dea69010037970b404e8206103a97689e207cfd1850200207801c00d201ed01399f31d66d20d5]
private def chunks_20 : List Nat := c_20_0
private theorem chk_20 : checkSymLeaf 1581345 1047788 autsM_0 autsA_0 autsB_20 specs_20 [] 7 7 127 63 44 19 ptags_20 chunks_20 = true := by decide +kernel
private theorem solve_20 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1047788 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_20 hmM_0 hmA_0 hmB_20 chk_20
private def autsB_21 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,4,2,3,1,5,6],[0,4,3,2,1,5,6]]
private def specs_21 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3)]
private theorem hmB_21 : autsB_21.all (isAutWord 7 1029280) = true := by decide
private def ptags_21 : List Nat := [0x5a9350005eb250005e2b500006304b, 0x5eb260005e2e60005e2d60005e9350, 0x5e9378005eb278005e3078005e9360, 0x6b1020006a902005e9380005eb280, 0x6a90a000543820004c3820006a182, 0x543920004c3920006a18a0006b10a, 0x543aa0004c3aa0005d3920005cb92, 0x543b20004c3b20005d3aa0005cbaa, 0x1324000011040005d3b20005cbb2, 0x253400001984]
private def c_21_0 : List Nat := [0x1c06dc30500610400f5030811004931050410061c60072176091c065a2470239061d11804560c24931510029420260c3, 0x10204e0400c28820030a11000c13430020430c07e03830050442820060410105430810401052c714011d78c]
private def chunks_21 : List Nat := c_21_0
private theorem chk_21 : checkSymLeaf 1581345 1029280 autsM_0 autsA_0 autsB_21 specs_21 [] 6 6 63 63 22 7 ptags_21 chunks_21 = true := by decide +kernel
private theorem solve_21 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1029280 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_21 hmM_0 hmA_0 hmB_21 chk_21

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
