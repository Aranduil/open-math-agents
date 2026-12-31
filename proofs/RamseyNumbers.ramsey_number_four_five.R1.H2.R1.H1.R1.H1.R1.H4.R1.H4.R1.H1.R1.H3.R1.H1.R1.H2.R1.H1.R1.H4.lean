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
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[0,1,3,2,5,4,6],[0,1,3,5,2,6,4],[0,1,4,2,6,3,5],[0,1,4,6,2,5,3],[0,1,5,3,6,2,4],[0,1,5,6,3,4,2],[0,1,6,4,5,2,3],[0,1,6,5,4,3,2],[1,0,2,3,4,5,6],[1,0,2,4,3,6,5],[1,0,3,2,5,4,6],[1,0,3,5,2,6,4],[1,0,4,2,6,3,5],[1,0,4,6,2,5,3],[1,0,5,3,6,2,4],[1,0,5,6,3,4,2],[1,0,6,4,5,2,3],[1,0,6,5,4,3,2]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 1581345) = true := by decide
private def autsA_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private theorem hmA_2 : autsA_2.all (isAutWord 7 666115) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,6,5],[0,4,3,2,1,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 255136) = true := by decide
private def ptags_0 : List Nat := [0x5e471000564710005a27100c00f28b, 0x5aa710005a8710005e671000526710, 0x526810005e481000564810005a2810, 0x5a2910005aa810005a8810005e6810, 0x5e691000526910005e491000564910, 0x5e2618005a2618005aa910005a8910, 0x5e661800526618005e461800564618, 0x5e2818005a2818005aa618005a8618, 0x5e681800526818005e481800564818, 0x5e2918005a2918005aa818005a8818, 0x5e691800526918005e491800564918, 0x5e2520005a2520005aa918005a8918, 0x5e652000526520005e452000564520, 0x5e2720005a2720005aa520005a8520, 0x5e672000526720005e472000564720, 0x5e2920005a2920005aa720005a8720, 0x5e692000526920005e492000564920, 0x5e2628005a2628005aa920005a8920, 0x5e662800526628005e462800564628, 0x5e2828005a2828005aa628005a8628, 0x5a8828005e6828005e482800564828, 0x564730005e2730005a2730005aa828, 0x5a8730005e673000526730005e4730, 0x99062010910620108906201005aa730, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620108946201, 0x9c46201094462010b9462010b146201, 0xbd062010b4862010ac462010a446201, 0x9988201091882010bd862010bd46201, 0xb9882010b1882010a9882010a188201, 0xacc82010b4882010a48820109c88201, 0xbd482010bd082010ad082010b4c8201, 0xa44a20109c4a2010944a2010bd88201, 0xbd0a2010b4ca2010b48a2010ac4a201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xb4cc2010b48c2010ac4c2010a44c201, 0xa4a220109ca22010bd8c2010bd0c201, 0x9c883010b4e42010ad222010ace2201, 0xb4c83010acc83010b4883010a488301, 0xbd883010bd483010bd083010ad08301, 0xa9ca3010a1ca301099ca301091ca301, 0xb4ca3010b48a3010b9ca3010b1ca301, 0x944e3010bd8a3010bd4a3010bd0a301, 0xb48e3010ac4e3010a44e30109c4e301, 0xa4a230109ca23010bd8e3010b4ce301, 0xbd683010b4e43010ad223010ace2301, 0xaa0c4010a20c40109a0c4010920c401, 0xa48c40109c8c4010ba0c4010b20c401, 0xad0c4010b4cc4010accc4010b48c401, 0x9c904010bd8c4010bd4c4010bd0c401, 0xb4d04010acd04010b4904010a490401, 0xbd904010bd504010bd104010ad10401, 0x8a4e5010bd684010b4e440109ca2401, 0xaa4e5010a24e50109a4e5010924e501, 0xb48e50109c8e5010ba4e5010b24e501, 0xbd0e5010ad0e5010b4ce5010acce501, 0xa45250109c525010bd8e5010bd4e501, 0xacd25010b4925010a4925010ac52501, 0xbd925010bd525010bd125010b4d2501, 0xad225010ace25010a4a250109ca2501, 0x925060108a506010bd685010b4e4501, 0xb2506010aa506010a25060109a50601, 0xa45060109c50601094506010ba50601, 0x9c52601094526010bd506010ac50601, 0xb4d26010b4926010ac526010a452601, 0xbd926010bd526010bd126010ad12601, 0xad226010ace26010a4a260109ca2601, 0x925070108a507010bd686010b4e4601, 0xb2507010aa507010a25070109a50701, 0xac507010a450701094507010ba50701, 0xb4d07010acd07010b4907010a490701, 0xbd907010bd507010bd107010ad10701, 0xb4927010a4927010ac527010a452701, 0xbd127010ad127010b4d27010acd2701, 0xa4a270109ca27010bd927010bd52701, 0xbd687010b4e47010ad227010ace2701, 0xa4928010ac528010a45280109452801, 0xad128010b4d28010acd28010b492801, 0x9ca28010bd928010bd528010bd12801, 0xb4e48010ad228010ace28010a4a2801, 0xace29010a4a290109ca29010bd68801, 0x40bd689010b4e49010ad22901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0xc4000000bc000000b4000000a4, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x604000005fc000005ec000005e4, 0x784000007740000062c0000061c, 0x894000007bc000007ac00000794, 0x8b4000008ac000008a40000089c, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0x9a4000009940000092c0000091c, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xac400000abc00000ab400000aac, 0xaf400000aec00000adc00000acc, 0xbb400000b3400000b2c00000b14, 0xbec00000bd400000bcc00000bc4, 0xcdc00000cd400000c1400000c04, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xf0400000efc00000ef400000e64, 0xf3400000f2c00000f1c00000f0c, 0xf9c00000f8400000f6400000f4c, 0xfbc00000fac00000fa4]
private def c_0_0 : List Nat := [0x2406157a20014040abd08003e177c6800040183b33a00c7db2d79a87e6f47c5ced733d5dd057b43a287802b55be2800ad5ee2000bc2fa4210ea35b4800bc2f26a129000a45a4bc5e, 0xa42512d14528fc3bc73091690002f71928966ca947e17e39b45bc6005168611e3800bc37e25b21f6b1f8bf475de2d738c002f52694d9d152f3456d18033b49ce52b3d4bcfe8342be, 0x4b252d3c646d206e5c974b007480017ad3c6c023691c8ddf25b2a5dd0fc3bb6799b771480017ad90fb58fc5ed9e4800bd6b32db302370fa9790002f2512d481b9725d2c01d20005e, 0x17b3bce0017a1fcd0017ad9cc001786fcb0071928966ca9771c7228b4c3ca00566d58fd6e66d3b8ddf18005ed16ec005e1fee0005e17da4005ea4566d57bc785c5e3752d20005e, 0x7c263019b25a2cc00e572f8dccb5e6b9bb8ddf179fd0af582c48de7251a67f670f8172e96abe7a5ae959213680cd980164b3590010b8616ba400974b007d10017abbd00017ab9cf, 0xc5847190272927aa002f6cfac002f6c7aa002f74fa80087dbee374b974c005eb6f2801c64a25a91cae5f339b9ab5ee1f1bbe7714dbcfe857ac08db17447ad3b30f84b2d579a4b5d2, 0x1016128af6801d9578fbb2003134c7b2e9602006862f9cfb058637640059250694dd80017badd7000e0812aeb002d7cce55b8cbaedb5bfa9b0dbe02ebd5c16cb0dd6c3ed311b5, 0xee867bc954b783b2001b8fbbfe0004ba5a05ef80167684cd92300a64cf047de00425805aee801b23e698f659db2f9cfb876043190dd8ed800be730cf7000033b200ba585cc0fb5db, 0x4b574195c9f87eb55bee800ecd169294d237c7db3355eb5a5aba07ae4ba585839ae78b9b1fc0fb48018101d9db003646f8fb666a1f6bcee8b8b5caed7ac162ecf6e5d2d1ef49a7dc, 0x529a46e1503c864200a2514275a001f1a2d2edf76b43fadd128a7e099f800451fd16b6003e3e1b2261bb2ebd8fb65ad2d5d065727e1fad56eb4003e1885cf86c8986ecbaf63ed96b, 0x345a4763e1f83ca51b9771fdf4b1f80076ee1f1a2d23f5ed2cd41fb646f6cb5f7f5e585cc0fb48018101d87e004ae5805d7802f7ae79d8eb5216c8dda962d7d838b5dae350002e, 0x68b4bb6376ca947e2ea2d6c5a61ed803b87e68b4b1f9aee80e572cedb654a3f1766e8a6d16f6c007e68b4a5d2dedb654a3f1748bba00ee3487a613a970b50d5d065302364b3415db, 0x14e6c018fcd771a2d26ca947f21cdd16b75a910b4e8034caba56192d3024400edf70fcd1690ddb2a51fc843dada2d6eb42d0ab4ce899438e032e25c930600a49196660b0fc812400, 0xcf66c001e68b4a1e3f7c09b1f6cb5f738b5caed7ac162cdd92313f01832572c561d0b4198566c001e68b4a1e3f7c09bb99bb444c32035fc2a572c2d66c019b0cda0bf9b001ce0768, 0x68b4a1e3f6cc881069133e3372c0197ce68610cd453d883b18807e000f4b8c4cd8025d2d1e9698922001fbb6929166cd20803cb9240068b4a1e3fc7db2d79a0f3e04ccbcd87f399f, 0x1bb654a461fd16b6f716898c299ad054427943ae5911a49010b2383c30800e29014d240068b4924bc3f0ddb2a51f8b84d45ad8b5a6614c8e2b41510b8a40876414cfc0049309787e, 0xaed738b223ac3bbe480c1d14c5b61001a30fc7db2d72e96f4b55a9d457abb5ce2e9f4b90c8e4b2794cae5b2ed21fb647a5c2d3e21a740ff7cd27a4b03f31a18fbf8b322001f9a2d2, 0x3a2e833df4c2652c751197192f80507e83a1c8800901835298085795818b674c8001a2d21bd42a2d9a91187f53a2516b6984c8ae44003f345a4c2c7db21f6b1fb647d2e968f7a55e, 0xb60dedb226cdb87f6fa6d3e440068d26947ea5d329d22c7e47220061771a349a552f207e6943c7ed91f4ba5a3dc89698a40183b32200693461e3f6c9f87d2e1ee6b399ecfb0bb8bf, 0x3a09bbe694b03cfc008c2ecea23efcf12a0ac90017ec02d2fc0122acb0bb87e68b49b2a5230fe8b5b16985335a0a864e89543ae5804b0528e265a01cbf22003f345a549a5646d56b, 0xb5db06e2364afc14851b154a2d3768e2400b1214cd4bf00336823605891de6a29afc00d1691f985dc91564cbc5ae57722371f43ebd60974b47f621eafc33684c266c918c9170b4f8, 0xb51976d6fdbd36a54fa8afc00d1690bed56bb60dcbe984cafd90ba0db01767c1b3c0a914230fdca7c001d6d56bb6311a6cb1c028f8852a94638a102962607c00265305f68b485f6a, 0x2ca4243530800d1691f85f6ab5db2db6e32d2694373e54d7e3f8a759a63678300a8745d3259c0d1119180003f1f1a2d217daad76cb6db86ef07792d80bb0c9521914b78fd8000, 0x5e30000d1691f85f6ab5996d9491bdb6956e600d5e0ee1b3117ee4a9d548b578a560aa495e1f800d23f3445ec01abc06ceeb55aed8371fc53ac5567b2d79dc24ae416c23226044c4, 0x4e8ae854408c88007e31301a2d2878dcbec452f1c8a2d4eb1000c068b485e7c1a915c8c400345a50f1beb5b31417daccb6da4dba956f5fdc6a755b917cf957ba0d6eaf0ac0d8aa49, 0xd69f936c4a9c88e6794a276879117e493e2a0d3e44822641e400381838b240087eb6d665b6d26dd4a5fe44010f1beb76c4509a75a742168e14ab2178a834657cedc409d0018b8e45, 0x3ae40b9085f100f2003a3645e361abc0e8001b8f87b2e3a000fcd16943c6ec03c91a8945ad9805a2b52a605f53c89800144d6ed8c2b65c56b6e603a080581c7c98000c068b4a1e37, 0x1abc0aacb67890f20068b48c03f3f1d0f22f3e0dad56b523c1df6c1f75a285464aed9c4b112e954531f001a4d1300fce87e6c8dc7d8fb62bf352eb5d27394acf52f3fa034e840e7a, 0xa4ec36f6ea56c6debfd95c6abb3b955f6974dadd4235872c08926000349a27e300fc7c623cb646f8fb65af3ad31ecba580801a18be73ec1618c3e0026c7e2fb55aed837eb451a69f, 0x5d9e09a14841f0016a699e86c8578151933f051e8016a32b4c6cf02a3259c2005990f400b55aed9d63ce46a679005aad76c1f0e3ad2a301112a9602c98f2002fc3f5bb6d75accb6d, 0x3e1d06a3b783ba5e553f1259e735c82d3080019e4002fb55aed8378a1d06a3b784be4c552710e270372047b5d64026000362aaf0fc008a5a8f4d32f9cd2893410d80af097c98a9d8, 0xb7646dfd3a9d54be60abdd50a8eac124c0003cf645f6ab5db06f141f1d06af07735caa7e2490c9c735cc9a087c1c759c0e31a1d000cf05948f0e02d9f001d917daad76c1bc507c79, 0xb1e50cc65f1e0922206a927858284bdc4063c800be730d1e401d917daad76c1bc50f27430758f4d34a24c6c7c78448a8740004fc0d98a0bc6cf077951764d25c10f800b55aed96d, 0xad4d0e7c5b1b058980e26d18e22b98400482623136005f41c44195ca600149dbd2aa54ba8d329c7c000fda75b228bb8e623d000e83f878dcc02f52e4b5a5f39a51275a230b8c49f, 0x4c0038d66b4daf99cb420d4ca943a6e3af14699fca8796736016419ec403e20022c930002a0d46c55669e4005e309d000741feb76d0f300dc5f92529e4f446a2516b62d30a653d5a, 0x4b2f41f8027bce7f3e7ee04db831288f0ab75ae1c3389c66293a00b55ef484727af53200a47192c94b35a6d684e60d79675eaee3ae988a1fc065497c919c1205caa10062ba32325a, 0xc0258eebd07a76d6654275799812a3003f41898802c115040d7ec46d42094ed258d1869d0017880c400237009832a13024d3baf4100f2a07e8220592817ec00017870bf00260ee99, 0x72800bd7e69001309d4ca349a670e98d08966413d96f244139ee1608cd59a0b68801a0c49db3400c92834196002f0c19200c04fe7cfdc088f06b75ae143387c662714c800261328d, 0x46b449a0a33d003aad9ee05f423c1adf0b8ec3e37138a5680130bd4c91d1a4d338752c946882a817cbfb4996e5792209d0b0da70d80d683124515568f15a005fb1192da91000bd7d, 0x362303748004aa8f1516ac16422c755400813c1901e1a9fac04b48002617b2227b1e7e5724151b4880939400984ca512c8d4eb474c0f3698c3ad10017b3cd20026132944b2f48f80, 0x421527f410f88164a05fd540056041de900001a611ac09152010633b8749a67600011a98a42f5a11a2682d1064290894348004bd1b8008a609f81c19b70b87c4e2b198da404aaa06, 0x4c2f53296054889ec79f920a8f2441241755678c6aa002f185835500044069860522aa47b5a13944db71d6e157b9dd6ed771f0cdde4e7b954151a60000bd72ab80130775e83dca65, 0x9139580c75044c341681b5400984ca5806c088029ab48925548e6513d98c6167bce89c5275b0000984ca5814775e859ef5532a12cc549d4fc400b291aaaa002f1007e2714282cc00, 0x46934ce1d31a13009679e109f8265bc9104e8142c2c110dd1a6a6c0a02e76d10026132ad27e973ed268b57355ece7438bcf568015a4f4c2652da56891cee0f9f950ce259f08d6e94, 0x151a21f3183e27410b04440a0622ffaeda2b40e104a920027f3d0534400984ca512cade6ed9a2473baf41e4f99edc23b9e0b5781bcdfef5caad0017b7ce50017b74d5002613a99, 0xbd64cbc536f3c3bd0e2579b22d8315c90e25680130994a2b508c046a749a9d002b53099b5f33956e4b253aa8432b02e157b9dd648c0004917a560b93628630b599b1292715e1d24, 0x4e8401f139d021b22d3689c3f33a40013a985298c113a000464924000402cd96015b89cce6daf47d0e2f3e480073c0d80c0003b2104a60000bd59b563f33add104020004ea60c677, 0x9251e90bdaa9978b6de7b67a1c4aa8013a65e29b79e2de8297896d002b53b24a3a6290bdaa8402ea52b7339b9ae8cb6d79c2e348eb9f1de8720f9aa8013a109d0202ed9368b6aa00, 0xb083e2611a340ee82cb8b1cae48535d00113089b16614b90698f1f6208a6363ba0023ebe7cafd89cd8f802e264b9002e2c4b88039bd55fb254d71002755a10aaa5aaa004eab42098, 0xba96e8004b5553a986cdd23056e6736d7a38c00131554b275b374042f41f1308b9e077c0c12afaab8c68230002b86094a6be8018f1f625c441acd5df0000832f179fd0e257abebd, 0x8c05ae86dbfaf41f4889ce274258c0012d18ba1978bcfe8578da16aaa753056b6a96f81d7b4144a1e682d44740bf5fc000a05cd8c82cbf000bd92be0002d554ea62cdcde3d217a56, 0xb69726174001797a561c601a0a0c0882da00bda0d184baa8013b558c566d58fd6e66cdbb8c0013a988c18cee1732f14dbcf0ef42bdc46cdf2da817b095a00ba008c1a6c8c0012c98, 0x4c5d03a276cb370820059c2e8002f5017b35c21711a56b666abd6baee8ab9c5c2000bcbd984b87056686011a0d325fc4181c2000486d5987454a87614efe00bddaf986546a7530a5, 0x46e013065eae06ab749d0743e2766880e00d05d00e000bda36ab8032e06d7cc4b7553a98ba07d4a632e03e61135f85822a0738a040ec5f12a124b0e2a2e800bde00cb814b7551a9d, 0xe048f192000412a96ad3de2791c9365f0070744a7f4109d19d33629835d86a1508048b3c8800bc3f0aaf6700ec9000bad95289c3c6ec8802e991ba000bd4ac8800bd49ba002f696, 0x4b3640f914ad68cbc537676b95dc964d1d5e2b650005d0f363bf30939582725031e0b709248654f930017820656c81df00e13448274674c13244c5f31ca0378be4800ec558a9666b, 0x14101f0d91bb1f2c4c0fa9b4a57d365800c75013050eccb001d90826654005e6ca552d5ad1daed8372b6011d812ecc24e3809e4e4a06389e040282db41d9090f92834a738800bc10, 0xead04340060366864151c4005e082552d5a388568f6632f16b95d371007e07890397b9347578ad93000412a96ad3640f9438be01d1209ba6099638800bd96b666ad7a2cb000bd95, 0x16010dccc0003cf705084d7970056a8ed9b34e224f602875bd1c5b2d0a60d109aa682aca0001e0e9c64c000803c9f22002f0412a96ad644e23f0ad1c81663764d4a265eb403d05, 0x1b8e00cd09b990a624760a054b31f800bd5a38e45b23f529007e0038e4726bd20100005ead51db366201c420d0ca032811c02c9f2eb55b0760b7e35888c89f03388a5986e1cc7240, 0x4a610814913d9a9529b6db25d2db59700d4b3aa47203b20000bcbd32f14db5c16d77888d2e4c25c38682801a243fa71505319a2080002f1c6b43f0a84db346748200f13efc96600f, 0x3609080002f0fc20406ca945a6d13eda1fb70faf42f020f2e040d0900e070002f0407e9438822260f052f6804087d10ac8d79c08b9301c3401a7f3210c48204e2d43c400017a80bd, 0x4c25a749d529725d305fa80c6d020058229173cd4a440005ed2c8d36876749d529725d305fa61a0a0761d68135bfa44000a1144d6e1116518ea00974c17e98682593b13938287140, 0x335d0366d93802f69646a753070a5dd0da1d5298e745c974c17ea02003e261608b9e8c913aafa0b092586d50700016435235b8ae0a00291d5d87500441e8042c9e12200bda34da1d, 0x5a8a9e81a0cb1e16bc7bbf8884b0b0887cf1880e4b45a002617a9d5bb1e10c4220b39ac35f92e60a22d168001a253b058b75987f02b700435e84b112a282257a002f68d46554974b, 0x4b03d3a987a1b5fd460b44c713a9c095fc004ea60222a1c4d9673811bf8017bba0a297d57a002854408a880127385ed2c14b916ae828a5f54b40016260ef7b4b2f41e8dc0274dab3, 0x1c21297744c2f480700018cee1d2d0013a98bda58e07793968701608c0dceec8412870004ea6071471c0024e98381def6965e83d3a5a51311fca03204a8c16138e0db3812968017b, 0x462f6964eb65308d1c19cb408c01017ac707c4c22e7a340d6e4a322814c2548d04164000275b2988c5ed1a3833969094bba258b81d2035d414808d18586c4e050867f20002317b, 0xba44c2346601703ad750320565059aa23e1a2642480004e901d918bda59b298468e0ce5a042138ef3659401f488f845ceff251fc0118bd8e1094bba25880c4b8b25442c441b02840, 0x5b0b83cf733800c65a128b5ec40002747094acdaaf78fd6e6421bb56d9870004c462f68d1c258ce5a3803c801689d227538128e0007f8c5ec70844e901d8c94b365308d33968114b, 0x2821a8cec248a95467000e0cf7b31e00e0653bad83c7f7ec3178f727905b3462e04e24aea1c8c19221cc6d033003210002e0f3dcfe00c087ce0003b98c2f5932f148fcfe8711b240, 0x3199c4c845b1684a404419c015932f179fd04411f88d944002b26545c31f84f43364925d522200017385ef0084000e0f67731a5ccf7bc022ce06535a10b42520431f8f6a08789e13, 0xa0332b26b329ed170c80a349ca42c6be472240b400c22942993e1420bd5d033263151a001c19d2e8624a90b1afbe205a006293891a00ac9978bcfe8711170c2ea909c49432200077, 0x3fa05a02106d012800864388f5ee215c90e246800715932f179fd0339dcc6975b169111416bd819408e2348f5e435f102d003149c488000e0c6b6339dcb4888a0b52ef6064700ad7, 0x3da192c5c5728c96984e3417f228ad688414175192c0006d0042523fbb1d2144e001028a64a6000383b98c3d143f8b8435aa046819d89ec1d96c4453401a96001dcc647af711b37c, 0x1c0b84f5a4680070673b98d2f5932f14d7cfe82203c8d2d251169626a8c0a5c8e450187f17086b53d65aa4350762205a00d44000707731a203c9733d64ca6be2f3fa09485a2d1a5a, 0xa190950004b18cee17bde0303144e430b45c5c28c404d4ea7400d09d8c8848aa30513a002e925489c000e2e8633b85e961e8642cb48d8a171464d25bbdd23109af22451065012c00, 0xb49ec0097319dcf667445d02f7bc022e9781b5a0b98964e89d50ad102e0b42d8099c00d0902fd5a001c18d3a274b1dc2f7bba52ed7ccc0605390c85968b8b85188096d071afc2715, 0x8a6e36d5adb9192c20902fd7cd30c11696e41aa75169600128b32f032293a001c19d2fb8ad118e88869a7c8a8da19bc5296002fc64a6440038dcce6e6ad7b8ddda50c0033f190c82, 0x978680c721b80070674372cf696e31d12fb6ad5bf6e8b0f9bd5029208bd7e9f100697c2f001785e2f0043c6faddb295642f15068caf9db8805e001c50a861354000717433f192fc9, 0xe55b85fb8eb9bce4373c0340d11098520d0826bc09c7e178025428591914c1f0694a78720019d0dcbdc75cf6965f0de2a2859299084a479bc00674372cf696e325caf80459c0b26f, 0x17802010017a4284000e0cfc6179978bcfe85a4d67b4bf2c6fcdefebebdb8e722cb1d8631bc005ef00dc007b33f190dcb4b0bcd2d90fee36fb61780070674372cf696e325ed36b, 0xe31ec5e6535da4d26fe4b64037cdc56908465aa7d1f205f15d3a8b008004822a023c0038e3196d274e4b66f9b8ad2a108465b2d53ed3128b454f6894ca721b0294048ba6f3a80201, 0x1c565266b3280628150b56a8e3fdc3117ad023a2c5e1a322801a14a0471eb97032d94c1d26431d04e178007114ad6e28ec4682f4f00d0a33238056b93618c5270cdd02f000e12e67, 0x5faf5a1c44599cf00d03502231b1104c2821504196c1d17800715932f179fd00477f96bde201e60bf68068b264500340d4088c6c261410e456ca40b074a30c6d939d8cb263ecce00, 0x41080c80d03332811b28949dea4378783b0c010013ca9199bc00380401c1c0f8e99c003800d64ca93178381f3f278fc2cd9038223a2f000e2b265e2f3fa093358045e070477e61cb, 0x8a3641c0fa0cfc9e090f882d693597317ea0321d01a0697c4636141cb4d78352c3c1164e2bc2004001c0542d45a3d98a2001c0bee801038225d30e58097e9333db57ad00be029781, 0x5973012bf320340c148882400380083805419f93c121f105ad0bcc5fa80f27e3d93917082b82400f077124f600ba216974c27d3b579fa86b1a59ace0e401c64c8bc0038008bc0451, 0x528b9b209004fe7a213d80070010700812153da952c2f04800f6a51c9e52c002ad067e4f0f882d6b2e62fd41b83cb90f2000f89e647b000e0020e013645e931c956833f2787c416b, 0xb797d956611149b4a05fab8002f016e06d6f3b22c929f0052ed2475ea7400098a0080359329b8d6934bda57a4745a383299000e07ea51725c0038010041c09ac994dc6b499ec9e3f, 0x529c5262746f376ca831104bf53301f012002f1f0f8002f180c0004cdd01314010bd3b6b42a0b99cab727d7aae0b9391c9f0002533744e8bed7cce55b9040242c517aad271d91c31, 0xe6e690d66ce34b3fa165be556184c80396565ea340038008240e02b599799cbb6af660562ea38f800008412602388245c623711ae8275ef35505620d2cc0600000802098a2653e10, 0x559950a823e05d168e2498000607c00420094fa3789cde868f9fc555800048ba5a3ae86e358653e001c0080271080242a603e2678a6e35f3c53d0a1ee17bc445a383260005d2968d, 0x5580070010481cc00e89054209309d180471371ac526b000e00260070085e4f9f954d0393d9acf800300bcf9694faf48e60001805e09015ad0bcce5a357a8e271f0000200840c0f8, 0x89054d76a4984ed7cc2b413956eb7995d3963e000027c081ad3eab3580070013e04012073003a2415ba5329cab0fe863caee6e6b76ab0072cacbf2bb1d5c001c004c00e0481e2f50, 0xc3927118cc5808000235da90a8200a2d1c4900800706bb55af99cab7027968201214ca01039801d120a9595d6f8f1f0ab3f0f8814ca0290c989193997e11d80080070010481cc00e, 0x89027ae32a0b38aa397803c6a7704800022059190080b8c8c800387c5af99cb3199d2a85099560941102817ec44429a10ed260240001ba52ef76be672add80c0e0babd4c32390b75, 0x781deb07e2497c0038bde01f070ba52ed7ccc08246407e59dc6400008e2f7807c1c2e94bb5f3303d719081646405812212f09016108c2d8c801416715472f0078d4ee32003e2d7cc, 0xeb980017b472149c5f005eee94bb5f3301817c1c0be60191d13432000e002f82a039e0772a8db97d75833c40b232010c0001c3e2f780c0dd2976be65369f51a954ea956191501cee, 0x1c0040e08984757e0a32464086b000e2f774a5daf9863b681e60082ea38c000bddd2976be6603027031980720f33d07ae20500e4017bc01c0c632ba52ed7ccc09549d4147080cea0, 0x1900070702a039e0633f1390400195eee94bb5f3073cb8a2089cf01a9357639001fa18f026a080174a58c8bf7bb5f3301811cc519a20301acf90c2d1709aa31c8009c5d0f290f800, 0xde35698e2f802f632328e49c5527bf4a2001c5a4eebd2a8389f3f1c800717bba52c043213ee0c61528a14bebd071e6240719002f774a5daf9980190e50514e5980f90c2e0749aa3, 0xe8542cd7c8f49623a00004714006432f68e51aa4b9d28d2c4062e9284dd5341518001406506d46a92e09234d0900e874001c006170cbda38cb8068bf7060ac2d01f58706624d98a, 0xc98c2a16c8b616003410016cb40c9e4017b19196d2bd8617c9acb791800001bd8c8cb691c9391d0c2897d963a053dc2c632d0b96c3a000e2184d85ded1c3232da4746c59ad4c05a, 0xad91ec23a002da122b05891600008e2f63232da57a3a791361460412d548aa2e80e348bd7ab13e8f7cb41888b0017a968c0e1b2934a4f80003225689016810b3aefc8b000e0021e, 0xdec646545e030785c3e27158c1d182d2bd0f06504b34aaaa44d05009280fb05870f082000e3bfaf2c2a80038008e8c17b19196d2bde2f3fa0cb791361479459a1121e0c98ed0b3, 0xd961f6d86e8917cce9c965c24a413989a33618e8000120848608200178603000201123018000023abd8c8cb69c02f4c08bc1e170f89c5630f282342d548d12e80c471a9f028c000, 0x27af42a6316ad83c2e81180017b19196d260278e91cfd0798c80265b0e800011c5ec64653013f0183c2e1f138ac60ead279200541cd17b44a7f3d4a9a00e21550144cb3914bd34a0, 0x1c004757b19195e64f7c452d2cbe6a392a6e27174f95a543c912e11493424bf59ad2033b500ac493730000037b19196d23a7993d96bd3071e028e26939e43a000e2f63232da474f3, 0xbda38743232da56ca32e4509efd07898c66000004703abd8c8caf327c51f060e3a88266c15a0a184d2e28c56001c004c0a2e38caf613360ac74657993df16965938f2f2851350400, 0x98b27282000eaf63232da4c0f83ba08c0001c006170cbda38563a19196d24d30168366c414519a5f2e020a1d16bb8244139bd181a113c494b660005ed1c323293c1efd41002184d, 0x27e0f0b87c4e2b1879288384a63288000232300aef66527e030785c3e27158c3c944756968cfe7afc4a9b84c21552cd35220da81f6245f20a8d0426bc894a12c769b080209440038, 0x8aef66c59ad47e291124464001c006f63232da4742b3014628f866974f84e6c290c6076fcc25c4d5fc2940790cacc49409b82cf01c82bec22cb448ac00011c180577b19196d380, 0xbda940e194743217d1044c17ed0500c91e1b5a0640038008ad4a075e976612e5fb4140321223e80a705948f0190e424320000864488fa029c16496c2242c750c80166b50c8640038, 0xa01d40001cc17406498a4682cc2293aefc60000e2f8bf039766058000055eac019440038bd9945632be4539a156251c5c16370e800380386e5d305f8c8017b2e8211c1b000e0022b, 0xe3b88becb300000238bd9451e6405d001a95158796c1d11c29ec600aabdb26b2c0007001bd99456b40ec32141e37144b0605212542756c81e6059021e0a2001c0042a167b44c460a, 0x8e0337b32af4a28f2c3254c6a5f810171a9601ca20000af4325147decc80ba00352a5830020d65800004717b328ac0f30488442502c897c2acb761ac003800decca2b8a4682a04, 0x29bc47e005e8ac32021d0ca28a5138640001ba52c057bc060456d010280c82705d026a0d0920dd8531d00070015e8aef6650c8e9a051362cd6a3f148785ca82fcd59622059a83200, 0x620495142360b06800008e17e0495ebc787d1e00002656482e800d361f448a65f810792b1f800326315def0174c080a9627625ad9aece60806834000fca4f11a14d98340032a8088, 0x811231a0972dd9cddc0d0000115ded7a19318d1a0811d02ccb40069b078873e890dea60e88d22f6090b5d8190024d02874daf8a05305cf0780000864577b1a19530c91f8f22aa6]
private def c_0_1 : List Nat := [0x4322bbdc822bcb0973770f873d18941485254b9d128800023432066f6041d019185b5f02e811a29f2d0716280fc000132064577b53010680b5f0e80c5b460d0012f95f2c7400, 0x4337b4aa7ccbd57a6e2765100006f78005d001a2436604403f00006f6641a0fca2be05d001a534aa0ccd4b285d1e65f68be8f2231a000022bbd94417400694de28325141f451, 0x1a000700115deeb4a830044dc58000e00278bdf2f996b4f8df5fdf4000ca2001c004681915dec7ebe28960bfb8ad2a0c011370fc005e6a18000019d84829462f8003202146e27658, 0xd1294e02000e0577bc0064e0695281c1d120a99d2a137480a09961a000577b0c8d07f6b32f3004bfe5b13712a0c8007fcdbe72c7e00e76e07e000cdec683f3c14629b801160ca9f, 0xa5dd0322bbd8380e670da392a6e38cc3be1e14f2d40a759a68828009011d91905af8941c8486800380c8aef78032f23020238294d2670701d2b120a84dd234192805020762f89909, 0xa33a43504ca848c87815071661a0000456e9a3008341b193b114120d000024c3c2f81653284f06400008acd202a5dd2f7094642dea1e55174ddcb08a624a120681a2a1b000e00202, 0x3619c587734a1f9632e8a987a914f02c1425a08f4003800f2c6e130a6bda6041eca06e001c066f60e0399e2495098d0003801064577b321e0a29f4c04c1c078906c00010152ee82b, 0xbdc26161e3727022e71e800022b3480a97740cded2a8c3621c64ec090b14c910202c14bea096c4a3a379f474000d0d0362bbd9dc6e8c438f72a37000043602a5dd0322bbd8482895, 0xac4836000152ee819159dc80695b1fc4c1a000e00202a5dd0322b0d06c68691b8e82614a3bb07a32788357d159c9280825852d9685c14c8c1a000082ca00d9e03400010152ee82b, 0x190b006eb6e0c474002f1e87a00008adb2a50152ee97be3d14dc2e1d0007002a5dd0322bbd86db3b80d0546e6e0b64c36001c0adb21552866f697172572637000e0320ddc0681c07, 0x74908963e5d8cc32001c008560d1f864340e03856241b000e0321be68e81bcb0d0380e158903400380086c054bba064577b52b647415168696c741e9608a8413255186c43a7a2744, 0xa8428f24171b81a001c5ec5602a5dd01a3f0cdf1b3cd0d3102a37a39b82c0200004040d648ac7e1be73b03298092a2847d220640038068ac041be77357ec9760641c071a3828500, 0xaf090aed071159200807c4c36002f3b28eda0d27c3057e2d7ab95d0d000bc611f2805a9e548cc3400010e00265e2f3fa15e0a9b96cb50b64d5abd0e9d5ec0311c6afc19000e00401, 0x903dd6f72487400645024d2a0a05c4e82d0040941cd93689c3f3312800bc934a9847c1a0da80c81d09440140b681be82250d000c8a602164e61d001792a9f0c714d95c16072baf5, 0x3b28f07168796c270f85de61d0003def130182220dc09125d608003c50e0f7bc4c920375c40241b00178c21a78a1c3a9f0d861b5c52bd72bd5d0d000bc934a984c81d12ae620ca, 0xd26c90f14f9284ab904000bc615f1e18e5005cf27aca2983cccf71208d40b80f068005e49a54c23e0d2f8f0c705ae5941b0418c3a128800c09306c388b90e62924663b734948608, 0x4a9b91221530500a0b59b599c1c19b0c1a001c004041052b6770270a9978bcfe857a440d0ca5c5c953664c10ad5ee5c3d408d09006646c0114c92243c58c3104000bc614aa4c103c, 0x141900a001c451882f02c982864140b0cab3279ec34001c0041cc41783f26d1a08449f343282c50640c800043800b105fb8b3054cbc523f3d7a3963f401c4f2457a24d19fcf5e457, 0xabdceeb76030007001040bd880d8a0380a1409a541ed1a093cca280f991641205a440a0000809882fa3048c878140a8cab3238720814000e0100d8a039882f890652a050d498dc14, 0x1014102f95018cbc523f3e11d02bd780c008a0205e06ebf33356bce13da59f030000406321e03006000e004018a0380b2a040bc092f032541ed1a093c3e20b5a839874e55dedd70, 0x6dd04e0f5ea76d685e613b94ad3b5bae157b9dd4629a650881652350140038040140db80ad1c2c0d178392c0f000e00202179978a47e7af473d00713ebd399ec8816c7449201a00, 0x281b5a15e3a54106e4bda48ebd0713e6408000e0020202eb42bc74ad140db6ba6dc10a54b87c2e625e91810004e93c1000015bf9badb5dbb9406000040438040bc0a06dc0568e16, 0x1fee3923d235681a90438c9c48a2b8118adc258c5e40d0017ab60d0000ad2473b82000011c0080bad03021b314b491c1c4f1cb467f3d342544c21ad2a1609aed1046005000040438, 0xe7f42bd7c052612a3c7115c08be05a463412088741e001c0080359e2f3fa15eafd87703ddb58c8d33dcd96b4d5b3a577968056f7873172f0b7fc00500070020081410d9529dce9c6, 0x2a83c000a035a8caa56c89c1a00010e0020504295b20d0bd678bcfe857af80a4c03c245a16901ecad0602e800a000082f59e2f3fa0b65a1fd2826090000401028214ad90685eb3c5, 0x501ad56be672add70abdceeb76328144e178a1dce9770795018f04a954fc0324c4e0611060000438055a8ca0613e82280d2a031e13e2a83000020082ad4650309f411406b467e85, 0xb9dd40a0c319d2ed77bc5e7711406a55060307bc1b0541a845777a2692e1a1200008020a035aad7cce55bae157b9dd6ec050618ce97701ee2280d2a9fa264e24846060f00008020d, 0x3a6e2ef14eb84806551b03d9e80390100600010041406b55af99cab75c2af73ba81418633a5daef78bcee2280d42bc006541ab61761126dea060300008020a035aad7cce55bae157, 0x8f02d12c92431c0a00018e0020217dacca06e6234adcae5db8ef700399c1d57892550b730a84cab750a4fe11a004df58204000080205055aad66503733956eb855ee775bb0341863, 0x20e0adc4c7f3735aae80239e09e2e9f7617d2d98d3a10705672080017b50090017b52080000c05c6e5a1abdc5e873c0a00020140800010040638045a48e075e8e49e67074f62eae, 0xb3d9402000180404380202410053b8438bcfe857ec207074482a674a84e8c71370a6d122b264a7e0a0000c7002020200a770383a2415338412a13823a79b5ecb7438bcf048000602, 0xe7f142fa34c8040038018080805041dc0e10338392b120a84dd30404aba3c01cb6db6fa0d08040004018e00202048200a770383a2415338412a13a31c78a6ee78a7a168afd841563, 0x200f120380014031c01c0e00050e0040e04000100201a34040004828ee0a0002007cb05000100301158120004730100000816d60800006d405000080604028051abdc7f36bdd0, 0xe020200c0c01048172c01000040a6500800020603000040401ba40400010240704038000e0a1c0540600038e004130100004054a808000a0100cce02]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 746529 255136 autsM_0 autsA_0 autsB_0 specs_0 [] 9 9 511 63 607 54 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 255136 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6],[1,0,2,3,5,4,6],[1,2,0,5,3,4,6],[2,0,1,4,5,3,6],[2,1,0,5,4,3,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3), (2,4), (2,5)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 255648) = true := by decide
private def ptags_1 : List Nat := [0x564710005a27101002e38b1803618b, 0x568710005e671000526710005e4710, 0x564810005a2810005aa710005a8710, 0x568810005e681000526810005e4810, 0x564910005a2910005aa810005a8810, 0x568910005e691000526910005e4910, 0x5a2618005ab410005aa910005a8910, 0x526618005e461800564618005e2618, 0x5aa618005a861800568618005e6618, 0x5e481800564818005e2818005a2818, 0x5a881800568818005e681800526818, 0x564918005e2918005a2918005aa818, 0x568918005e691800526918005e4918, 0x5a2520005ab418005aa918005a8918, 0x526520005e452000564520005e2520, 0x5aa520005a852000568520005e6520, 0x52672000564720005e2720005a2720, 0x564920005e2920005a292000568720, 0x5aa920005a892000526920005e4920, 0x564628005e2628005a2628005ab420, 0x568628005e662800526628005e4628, 0x5e2828005a2828005aa628005a8628, 0x5e682800526828005e482800564828, 0x5ab428005aa828005a882800568828, 0x5e473000564730005e2730005a2730, 0x5a873000568730005e673000526730, 0x5ab440005ab438005ab430005aa730, 0xa1062010910620108906201005ab448, 0x89462010b9062010b1062010a906201, 0xb9462010b1462010a94620109946201, 0xac462010a44620109c4620109446201, 0xbd862010bd462010b4c62010b486201, 0xb1882010a9882010a18820109188201, 0xbd082010b4c82010b4882010b988201, 0x9c4a2010944a2010bd882010bd48201, 0xb4ca2010b48a2010ac4a2010a44a201, 0x944c2010bd8a2010bd4a2010bd0a201, 0xbd0c2010ac4c2010a44c20109c4c201, 0xa4a220109ca22010bd8c2010bd4c201, 0xb4c83010b4883010a4883010ace2201, 0x91ca3010bd883010bd483010bd08301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd0a3010b4ca3010b48a3010b9ca301, 0x9c4e3010944e3010bd8a3010bd4a301, 0xa48e30109c8e3010ac4e3010a44e301, 0xbd4e3010bd0e3010b4ce3010b48e301, 0xace23010a4a230109ca23010bd8e301, 0xaa0c4010a20c4010920c4010b4e4301, 0xb4cc4010b48c4010ba0c4010b20c401, 0xa4904010bd8c4010bd4c4010bd0c401, 0xbd104010b4d04010acd04010b490401, 0x8a4e5010b4e44010bd904010bd50401, 0xaa4e5010a24e50109a4e5010924e501, 0xacce5010b48e5010ba4e5010b24e501, 0xbd8e5010bd4e5010bd0e5010b4ce501, 0x9c925010ac525010a45250109c52501, 0xbd125010acd25010b4925010a492501, 0xa4a250109ca25010bd925010bd52501, 0x925060108a506010b4e45010ace2501, 0xb2506010aa506010a25060109a50601, 0xa45060109c50601094506010ba50601, 0xacd06010b4906010a4906010ac50601, 0x9c52601094526010bd906010b4d0601, 0xa49260109c926010ac526010a452601, 0xbd526010bd126010b4d26010b492601, 0xace26010a4a260109ca26010bd92601, 0x9a507010925070108a507010b4e4601, 0xba507010b2507010aa507010a250701, 0xb4907010a49070109c907010a450701, 0xbd507010bd107010b4d07010acd0701, 0xb4927010a49270109c927010bd90701, 0xbd527010bd127010b4d27010acd2701, 0xace27010a4a270109ca27010bd92701, 0xa45280109c52801094528010b4e4701, 0xb4928010a49280109c928010ac52801, 0xbd528010bd128010b4d28010acd2801, 0xace28010a4a280109ca28010bd92801, 0xace29010a4a290109ca29010b4e4801, 0x240000000c000000040b4e4901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xc4000000b40000009c00000094, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x1dc000001d4000001cc000001c4, 0x5540000033400000204000001f4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x69c0000068400000674000005fc, 0x89400000774000006c4000006bc, 0x8b4000008ac000008a40000089c, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0xbd400000bc400000bb400000994, 0xc2c00000c1c00000c0400000bec, 0xcfc00000cec00000ce400000cd4, 0xd4400000d2c00000d1400000d0c, 0xdd400000d8400000d7c00000d64, 0xe0c00000df400000dec00000de4, 0xe5c00000e4c00000e3c00000e24, 0xef400000e7c00000e6c00000e64, 0xf3400000f1c00000f0c00000efc, 0xf9c00000f8400000f6400000f4c, 0xfa4]
private def c_1_0 : List Nat := [0xcdd9568658274da75429ed00042aa356a9d54260001e8016003753328030584c8c2e3900c0181b9c3de061098000782b0530ae253b82c0194c1604060b09c3c06009d57cdc6e, 0xa630574bb1508e5cfd1954c0003371d29b4ea7d40263820c3d50dc213e69800a62e9762a1abf446207cbe40003144d4547a5e03c6d3a7f3de0e6aa6000e6850fce800034da702d0a, 0x1b806eb3a1629b4ea7d40274c7c909ad5318cda6e331a9e8f7557c8026d370b55400033cae976331bce26c7c0a54c0003759d0b14c60d4c512c9a8a97824183fa980001bace858, 0x1b8066d9c0d5d795af89b2c25981099c4b661c020164ed7c0003371b6703575d369c743e2f0f6bba786c2d504a84c424278a15f22a14014af12485318a4b2521ebe00291954d4c, 0xb1df2c97fb3e02d050b55aee600018d4f69638094d44b6092c0003371b5cad67f0d5d795afab0f05402c1ca0d15267f3d9ccd5829b4e3a53ea01321289423eaf800dd96cbe673160, 0x459430200019d0f8bc2c4be606c08270f60c14cd70200723f5fce52a57c0003373acdafe9c42abe4b0b0652b733a16072f129a40ae386712c0003373f9d774cae5aed78bd585bf7b, 0x2a6080003374ee793fa0d0e88944da7117826b10b28483b2884d2f668430400389d8747600514df94001b8a2f11316a6a0f071fce70d2102171820000dd7747f57f0376b9de128df, 0xa9800066e4e26cd5984215c828f2829c10638fc9484079d660000337271366a608e0828f2829c10638fc9484079d66000482621b2e0001e05fb3775dd32b9612ddaf0dec10511c97, 0x2bb9b322aa6d3a9f5009b588416aabf5c95f1b1f0281a4a1e5261f1401e259e6312098867c800a86353e7800033d2f06e363dbfa70e50b3f5c854cc800075318cd8667a5e5546e7b, 0xc0e0a9b4e3a1f29e140d541289b4e1e42797cc421801086cbdf2062c349c85225800066e25cdf03823e05035973a5369d4fa804d389b86cbc10f95c28884f9001b80753759d0b0f9, 0x75e56c19ace5cf3a14b9800069c8506271820000cdc4b75cddfb81c15369c743e53c29504a270f2130de61f210601210c3820b55f20086cbc105853b91cc607c800dc037592e6efd, 0xb9d369c745e65e9f5009e63327b4b0c840fccb8003618083fa70164221cd44a5fe64006e1c105ab980000dd6745e65cf69619081f997000627130870c8b00872b994c60cb800dc03, 0x20e5dad99b0d92c79f001b89e58610e732003700cc4427ca172e9b0383e2d97003e40a0d8a65c006e3110984f90000dd64b7ce5cf89d4b895e131350992c7f0b03e5c4b001b80782, 0x19b8e94da753ea013a955b138bc663b1f90c8e49787c88358724f42d53579306eac00034e60b55ab002e23e08d5000062a990345079aa002a952a9000066eb2e832a1ccb6844ac1, 0xa9109f262cbd590a2d94cd0600f9ba743013001bb2e6120b072e00019b8979fa6d38e87ca7d402752ab627178cc763f2191c96acc4427ca17589b4e6081f289a0409600c98375800, 0x213af041802835fd380f0902cf784c1d8e5720a424b4ca60002c0707c335e009bd7c615f0012dfd300f0904e2d7beb80003184deaa184eeb4006e0192c6f9fa6d38e87b5dd3ea013, 0x4ba38a17a001b8064209bac96373a1ed77ad7f4e35c1e121629909af9cd0a16109ea98000192c6ebb3d9d026eb2c57f5e954e9ea981810bf9caac0f1520f4c0000cdc373d86d7674, 0x12dda7978b0cfe8363a1d928967b45aaf4944da711794bfcc46cfe6f9402600371084c735081c1faf9ac59bd7c20ba5963cbf800a0591d302f80001baee976bc5eaf77cbfdcf016b, 0x9c41ac4b9de844b9f134f0b1619fd06c743b2512cf68b55e9368bca0ecb4739a83c260001b4026d68812c6e743daecb1ad75ca49e2716c103c247b92c006e0184dd774258de993b, 0x8a496f8064737c304886b3420f7001b807a0d0e56c19a68586c764b2d9ed16abd12c273b9e4fe8343a2650929b12898e61707ce25c481b289ee00cda6d39369b85896003700da1a0, 0x9ee5f32fa54bdc0003370983ac27891f2b96213ea32617d0004c1d7d3e8006e01e834395b066a773c1284da161b1d92cb679fd06d143b5512f4944da70968bca125eec2671063264, 0x2600007824d8141a1585e0800170781e19820000cdc137bd4da042399d184ce20e62fe179c1306ca22600006954d9980b25bf800dca92c0e59d1920d30000337343413bd089678f7, 0x9c4d82a944e1e4c9ad92a88f8412406d0d4c001b806d02104def5339e0984954ea6cf57f330142a418d4dc64a13d9283687a6000066e683dce94da753ea156a904ea74c211cc9982, 0x3113d534c0000cdcf73a5369d4fa804ea6d0ab5489857a62a4b039611cf2c4c0000f2c174aa6ca615753eca3960000e6cfc0a94d28ea28e5800033704def5368108e782615302e07, 0xb058e799ab2596cf3fa0da2876aa25eb284b24930006e0184dee74a9930e6781c84c006e01b41ee7409d4c98eba6627178cc763f2191c96595239616b1361707c9c98007ce0b2c00, 0xb8c9c00037b931d67561098b0743a801ee133a85e6cfc188857a750000d2a53109d4ea003713026d039a8c82b9c165984f7bfbdc001703bf1a4537b800dc03686832a393a58677a1, 0xba3aeed6e5d0cc42fcb7800eaf7260c674fbb700006f726680eb53b713d84750000f40f73ad4cb1a1aa2e8f4310bcdadc00019d24fa1a9800066eb91d2c36e0e89ac56f613c6e047, 0x3dbf86875001b80613686832a74b0d4e77a1b058e7826cd5927f67a0da2876aa25eb284b248c584bd19885f84b0000c27a0263dcea85b7d4edcbd19885f84c0000c987542bdef04f, 0x18bdf42fa0e898aec254124829f7d000066e685369c79a7d6ea152ab562b4f70000c9778ba3aeec7519ce26cfc189e57614101f1fa343a80006eb25de2e9765d1e978319bbeeaa1e, 0x3c10b059651b08837f0b81e6d250a991284b001b806136812ceafa9b4dc670a5ee773958a6d38f4bca7d56a07ba90d2ad299309c9600019bb4195d0d8335580000cdc752584da1a0, 0x9b41289b3abc5ba415c908e60f03c30ea003700d38947592c26d0519c8841b6b25cb08b47141ba003712c26d026105464288358b0536e9d400b9331924a4c001b806136813096a9, 0x111ec2d5f2c0e5e3105194ccc411c366aa005d2ec40327ed540003ba3e8000375dd270fc3a851bb78bb1f060ba5d88068fd3a800066e681d2c37ab1daac968b3b740003373f1d64b, 0x3b8e2ce00370e0700001d69fc4b832543cbcc0858647bb0001fc4b5d2ec64fdc088ab40001baee978bb25cf9558307974bb19089fb550000cdcebba5e2ec7c4ba749613685543d07, 0x391dd007db3dc1bcb93001dd2df92948619e84378006e20dc000034da6c00034a25000034e5bc007575be826ddbc5daaa147f582ce1bb525844bc105b800034b25800033dda80072, 0xec2df0004ceb369bbee159d6eb7aab67ac06ed4325eaf03c347f1d40003ce3780075b75bd28de0da5eaa8b47140ea0001a391c0001a2d160001a5d2e003adba14fd4a26c26d0, 0x1ba9f810000e9d7a0000e9b780000f5176001bb4d74001bb47720000f2371001bb1f6e001bb19640000f1363001d4961368665acaecb95ec2006fd56c355001bac7610000ec955, 0xd0ca42498cbead300005e86d49815ca1300025bc5a178bd5ab0232116264c98a903c1b569926000033d49800d09b4df3adeac5e2f4f7b560465895e548695694c984ede001baa189, 0x13ca2640e3a80016d03ad96ab61d0d8f1764c75bb2171c968ae5a4d2dd34f767ba60f9a9c98c04f294c000067c3e00026d03ad96ab674c06d30003a92c26d005d9e98de0a4e20961, 0x1ba793b001ba773600342f074bd260f981c4ca2ad524a25c3d28005bf5b388526e53281383a65280000cf2980000ce8740004da00b3ad96ab67b0e85ee984ddbc367cd6ce2530a, 0x7e00278133a59c376a941d442fcb00c829377e00250752582f4226b9bc43b3c001d4961305dbe501b3ed9ce953d089928f10fca000752582e5136d089a76f10ea512f3d45a38a128, 0x94848199799eac5613004f02674b386ed578bd607132825b42ad524b3f1e2586b4dd0a0d02c2c2938b03f840225e3f0006e214dc00139e1d2ce1b4b5aa50757e2f5781f113edfc14, 0xb505abe5878c40426629a95bc0001a753a003a5e2f581c484cf9286802ea4f7ab58f458bb9593498ed2dbae990d3dc6ed92d4e4c602794b4001282584da13c3a59c376a7e3adbc14, 0x23000a0e85518096003758826000592ceb2809cdb42269dbc43b3d6e82c00133e3412ede75aec44347e84c00de09b412e7c0f0c1f6eb0004da097759f0e89d3a92e7160ad07a0e22, 0x2bac000b128b848f06f00017369dcf5be131b88868bd4b41ddc2b1492d1c1b391dcfb70232d61e042f455a6063aa5606d0179cd72056e800dc476800098214a80006953a800dc46, 0x6f84c968e74bec368d380f0a4c4b80fd50fc0000d1a8d0002ce47db81196aeb90c14c8fb004da773d4b41deef70002dbe1325a383618391f6e0465abae0721323dc000b680bce6b9, 0x9b4ee7adf09beaeadd6f2f5ee6a7e41928fd742354cfe3927d820908ad5d72836cbdc8261da8dba0090c166e05109ce500005af6e0465abae43059b81442737f000a85274bf4006a, 0x1025e6d3b9eb7c26940a3b018c07e278368d380f8a4e97e0017a209b4ee7adf09beaea723bdc09a555aa79d0eb9409842f14f00142ac1dca000147f404e41a7e00016460d1c9bc00, 0x4212f369dcf5be135ea792d070d860e47db82d52aeb81a7800976f2f611369dcf5be13103f250723ebeee09e5aa55d6c690cdd3c000ddbd1a700a149d23e60048192c9400210bd, 0x1e285ba0005b405e1739ce0006853434a41074b00752f004da773d6f84e1f707825df5750a4b1f93113034e6789bade50689480210974b41c31032894dcf280002da02f39b381afc, 0x9c5c207283932c3ed6720de6e3c50d4c000b1737a780005beaeb369dcf5be139fd0687446ea5e109e128b86ef087dc2529bb7a2f281897bb8200e604b9963a74ce26328133595937, 0x61415d25a0139004004db7460940f25e79399c5bc301b7d5d66d3b9ebbaa625941ddc85ea98026d3b9ea2df5756f84e7f41a1d11bb454a07ade970c3b820c01d3a5360e0d8c2730f, 0x351a2e0fc94cc46e341347d4737a9801f5759b4ee7adf09cfe8343a23768b46a38c1376f4a22c3d494bc22941b0c4f27338a98084a377843e5f2f0037c26723bdc23921a5cdcc97c, 0xad422bf48a4d2a977c749491a1b0c1c8057075c70040085d2e96007439ca55f00078d501ad0012e8e0f15290e8ac0001753234f182973554c012f6e8c26d3b9eb7c26fababc21f2c, 0x9b4ee7adf09b74612f0125a0e1e4bcf0361877524e477b84721eeb2f4a1c8020037405070f25e792f7d5d44a3794d24012f7d5d66d3b9eb7c273fa0d0e88dda2d1a8e30a9896b13c, 0x4f515d6720d8492c8d6057ca43a74a7800976f84ee0a86ea9dd6c0361d8296f0c0221aeb0029e731c025bd288b851d8ec003b29c8663043021a103b00090438e3ac00402fb01ba00, 0x4bcf13d0fb83c1f5750a4a658237e4c65026069e250008425dd2a735bac310d083025f4537850091b3780090438dcbc009646949d6004bcf210027d5d66d3b9eb7c273fa0d0e8825, 0x3b1d801369dcf52f089e279e06fb7a591aeb94ca0aa20559bc01369dcf5f5756f84e7f41a1d1004979e27a1e6fb83c03618394a11749ca0e820c0378021aee3452401369dcf5be13, 0x379aa0e96014da773d9e061dc760a22ca0a734821ab0f69978ec009e1bcd507013eaea7612c3cd2a728159c476001bcd4960dcf004fabacda773d6f84e7f41a1d11ee723bd16e056, 0x7b9c951450882491358dbf13d033f87cec00379a92c764ecda773d47008e307283a07cbf0722cacfabab7c273fa0d0e88e26a922e1454fa904b357e27a627f134a0000506c413c00, 0x943a0a83e4b2fc23290014074c394000164636a11827f2a3a0a03a61bdc009677044fe00059bc04fabacda773d6f84e7f41a1d10d496839d93a8e38940ace8458f97e0e941185c6d, 0x3182a3802003c1eedf09dc1ab4a74a9e965e1fafca4678340a1a6385470294a00234300869d2c006074234a094a5528000b0a06e02722352800df09a38e2f7784a6e0406abdc0084, 0xa1d10c71c92ad68af7680bc933a5ca6c0e4900054923139924012182cdccd3a3a81dee008341dfa76005c0148437801f5759b4ee7a02379d9ef3c7809694840ddbd2c8d0a15202a7, 0x12c1929487f5168d472480017369dcf5be1347009a86f749d8c649230b908c15aaa036122f5bd2ceb33b1226fd680bd46fd00396603d06ce9fa0005beaeaf012cda773d6f84e7f41, 0xd894e2a81117d4d0e33d14000b7d5d66d3b9eb7c273fa0d0e89078357e90fd4a119fcf012bf80145a351dfa0005809f5759b4ee7adf09cfe8343a2239a86f7eba11a1b42119e049, 0x9dcf5be137d5d49345b8211832912d1a0e764682436a63888892002812dd01e2a1c52c1ba300016499b4ee7b45283a0c0a86a8ba8a0024809f5759b4ee7b06839dabe8d7f2118328, 0x9dcf5be137d5d49297843bce370233f9e025091d92b044d3405ec25ce08920005cda773d6f84c9297013bce2fe7d5d48cf012849f7703f2d9eed017ce972073b00108c1091c40136, 0x92ad500b9908bcec009b81e74800002ce4469b4ee7adf09dc0ee49013eaea7690cdc98267887d2abd3b0009904351598ad42698d44b50f130000b680bd00b92660984760002c0536, 0x9beaea76128ba1f7024808eb08351a52cd487158a08f713a0bb490b256632013109340037108e60f03c30840005b402a8a4a8001649014da773d6f84cee72b8118ec7584159a863, 0x46230000b4d4da773d6f84df5753b0945d0fb8124053113389ace5734dcc056742b1de591bb25443a71001965a28cd6085c283a5c40045b9ca65c9ab2c1a3d42b2c000b9b4ee7adf, 0x61192ff2503b2c000b17b40e6fabacda773d518959d8254a6a6b2e7e4e136cb001701e8c4d00017369dcf5be137d5d4ec251743ee09a713405ece4560952cb2d4d4b80f461d80003, 0x36de8bca06ef88e7b80016cb3b12404fabac82202673c85722e74000d20a4bb9c009d3aa3036eb7100016d017b2c8c2e51b2c000b17b40e7369dcf5be137d5d59770878957382, 0x129304cf13207d6a4b0002c8cd5399300f0892958c6d4260019676013eaeb369dcf5eef1674c04a1251a5d1c1f2592c01369dcf4ece27d5d5be139fd0687441328ce6257b83e6af7, 0x29a226d90039c091465800164925c1cd506013eaea2f13412206610a94ec000592c0449839a9de944b831d8d017854e64c0002c92029b4ee7adf09beaea7665b89d13725dc08d0f, 0x62cdad104d14e6ae91297cee76001980b25599a040b459800164b011260e6a77a512e0c7641a6d3b9eb7c261b09235d65574974eccb6cb402a733b000d50490365b2009b998e6d9, 0x9fdd5bf4109d0e88022492e0d074a1aabe9777d2018fd5f13208763b89842bd128ba6202001ccf03b3b800924b839a8044c821d9f5759b4ee7adf09cfe8343a241abf487ebbd2897, 0xb4a2d0b376b168773299af8545c463a41c5046a6608609e2ae0a1c46001176b45800dd683b000998d3b13001873b1d80003c41d8006ec3130006ec292c0003c1924000b9b4edf53d, 0xb31dad28b462cc1a5a1426eded607ebf2f34361661a8e0406d4e7d16874008b78cc9340f6b2753605b642eda145f411ca5059800160217875e22624e109763c559098df09d56cc76, 0x732b85c26000e0ae4e6092c0002136643a2f12a8d5c3824800041c12bc04a00058748c2e518bc000b014da773ea058e858ac6d904c00058085e1d788989363c262897642637c2755, 0x681cd84511793039098094c2ae9408e8b2cd2580146b9b8130000b0137c2755b31dad28b0e96952789be08c40d4ddbf5ee4819248c2e5192c00e6829549200058740426cc925a04b, 0x66c616e450e000162e12a044c4b9900838df09d56cc76b4a2c3b053114620be4d1dcee00058084cdf09d56cc76b492c3aa93c658c4b340800161d0137c2755b31dad28b25be55310, 0x704cdf098754770540949a4050b151c6a2abe2088d1006036b6699f80c2e0002c38266f84c3a02681cc99961280016266f84c961d010b83825784ca666c16204eed039a853596, 0x82a6ae0a8171b0be8e09100ef04631358ac82a9211b2b0c048001d0e28c4c4b35315ec4d0f288ee003ead40a40000704cdf098754770540945cc0651a8ad0362a387e4a46cb4302e, 0x1eba4a10436cf23f034ca0cd6094d2e11a30300fa56ab381b040f80900016250e09804df09d56cc76b4a2c961d09132423b30afa0a51090004a1c1337c264b0e80a6e62cbbe4e6a3, 0x9b8bc04628287146ae3515a06c5470607e8d1d8004a266f84c3a1254cdc5e023141438ae82394ac2e0002c4a1c13009be13aad98ed694592c3a12230bce5371dc4172be4fb3d9251, 0x82a10341c000482789090002413c084800023a04c0002095e82400015e02400010744cdf098704a1254aba6e62cb8bd462e1db19ba4d56a858a3424b900400170944cdf0987424a9, 0x9c11e24e0e9544a8513391221812800dc3913000260227420aa250c5a868205e094001384391a658329a1eb251286c1167538d85b0f12800056fb501447216f0940096818603a00, 0x823c4701c27096101d170bc316a1a08178250004cc04e7234cb0687ac3cbe2f0004c05041c0704a602707610f136b79c8d31b08cb026329a1796a7aa164b542feaa2c0507a6c5c00, 0x15a964b1040ec00132c0990a39991681a8f1c8001e5c480e4001312c11e2e66a9604c851706c316717c0c5e00011a1a70d1197562f5308bc0002b7da81b329983c5326170002602, 0xd8bc000b013c48c6d6f06a0636118e54f6a6b0225e860a016363d0002c0425823c45e4636b7835031b08d763949b59c83b9bb187a281f8500b0b178011e861d0fc00c6508f87a00, 0x3e5445e3d82938c2d512800240b09d448c3663938c2a81e80026269bb585e0005c104b050e1184a0009896082f13359cd3736b7a0636118ec4a00098bc4b0478a158c3d73160722e, 0xb38d48c1d83b150af11cb59cbaf2826d2087028f094d7531a4891d20000260b01094d4c542c0de24e30aa1aa351211ad47c0d8e5adaf4da410e051e4954c441e8002612014104a97, 0x4c4a6a4b06ece240ebc4ace55396010697a43c585e53120001301094d4960dd9c48bc0ec1d0b03788d4805672a9cb063041a6a8f4532dcbdaf8a26c1a400002c26253540d2c1b, 0x2b065cc40000480413129aa06f1428f6a296839013a7c07ebc3cd657a60b09e990f40013012144a6a81bc47a96839013a7cd78903cd6262e8b1541e8004a6a4b3c43640240e5cc40, 0x1d80016120ec148cc717d4508250d870e36f4b438086791870001209894d5031e8985f514b1003a1b72d9cac24730ec6a1d000480413129a87a2fa8a584cd681bc53a7cd78912567, 0x838795ebb319924920030d23e4000008f89d112c4ce06920f40012a88744a00098709e626b07400020902c4a1d829198ec1420bea21c4e9f0761908c0e1a67034903800015a92c22, 0x5c108c1048454d0d29059a44900008261d179f039070f2e930bb1bd9c90645aa92e05028a49ca34771fc5335670349000098745e1c88358982a2c085e64800048047c4e872a23d, 0x2992c000220074f848112ec3c940e418cc9d351264a051792d245453390ce168ec786c4b0000826663e08ace4b02c96e00951a9842525292c000209d9cf82239a4842545b298124b, 0xa0b4cf0e2000004253e25c761d0e800040b099f0801d7d12044bb0f253017e25c41ac58bbdf6f24c0e800077b2600004400e9f090225d87a0c94350bd3a1c331264a05398854a4b, 0x4a07c902f9d26c3a1b25a108167319a64a07266aa42352e80170b704130000b0991b304b000083a1b2009564089198c08942400016130159c3a25120dd08bb2307b31017841d28b1, 0x2b1ca20d65c162a856000960e1d0d92d081c32291a2d70a438200ca4afe267043910951d3900100168e9c000020e86c904b420bc80250e261281f511754e3f2b1740013012603825, 0x24000041d1287036405e1205e4b421a915072b18cd3252e9cafe0720000261d0dd9c99aa908d4e400128703e21521d4a2076b1740013010943a1b2412d086a838bd145d202f14e50, 0x84a40b525876bc10418d56f0e870c6679192cde84609203ea45a940a22c72c34281a194e4900001094816a4b0ed78208318c3a6a33c8cdf2525b045e75b79cd460716442260d, 0x12902101d0e08042960dd9c6eb8330c9dc1014c5464000c0ca3a320004c4a40840704c2f6b490cc48000083a25205bed4961d9a978208312164a725950a08438c38281a9cb846440, 0x37800d052531740002099203a325d2f06f670da8ca96f2b0c80002098943abc1bd9c369620420386652ad8a652722446805779c4182b3444cac00098703e25883585058791500013, 0x291bc4f0e8a8601cee2e8024b2485c48600e38524de00010704a40841994b26921203a32b506d14845d8164a5d839be17120a038e1492e80004480e8cad41b4503419308a8601cee, 0x10704a408419a481d195a836844da50e1490803a2a7000009776a0c1c0e00012870c8054a1bc001b0c4742c4a4392800020e094810833074656a0da1176bc93294a65d4a07cc8ac, 0x11203a32b506d148412902101c3317442a1251be4a70a49200002098704a408419a4a7019120ba2150876d41b4521020f58745430140746da30b439a01b0767144aeac480f0e000, 0x7983442852600026d6881604a1c2d145e4480002c26252042038321c11896e69214cccea88168a258790c80002099003a25195a9761bb392220d690150b04c7a8d85a3013cb06400, 0x13000263212902101d0e441ac5829bd490ea1c1c44cf499954196f0d822cea61188c00130109480d688161ea260e840d82e261cc4c00019305132790aa747a0793000033cae85535, 0x25c889800098083a3204108b0231287018104da61290d0febcf048000084632200744a1c7a831376f4c25010100fc36230a2110800020e094810811998641db7da92c0410488ac4b, 0x2043420c077cbca8000e8c84c082003008ef0c05236480004c0425204208458245bed49606880f0ba14108003220074360824301de189793008148d920001c129021023332510c64, 0x83bc3800178746426040704a408408ccc9b4a108c81c0044e240e21000041d1306c3825204204666211213094261903f221792d9c540c429ded21394d5aa21f97c5e000e8c84c08, 0x83c5542515616c7cd8130003a1c0348a4a4b04a55151a0b894001d0e00a1615429cc62af5d2ec962119a55da1b149f2263704ad446000e02da01d000748032130205e1c0242e2614, 0x3adc4a000993cc44e6e0980021332dc4a000104846254ec98360c0443830146889aa3243a994426683aa4a21400008261c0ed9d3a0c9312d088a06b3a30cdcb5fceb4934084cc2c, 0x8d8c80084608461a190b4087c000104cf82f190783e97a60c80106848986400012ed6a3717800261c0e80829232588c360cb3a112a8a8d861df0e121a579258e0d5762513418ea1f, 0x12a74f8321a46c2d390cd9d08244b8f8c21400008267c25d9d08241325c7c000e87004153988462ba1a000041c129f13a149192c46321f1852f06348903c9f5da92f851493502a34, 0x4283704141185d3b260d81067675c2a46c58874cc2023000701602098748c850ab081b820a4a81e9d9306c082ab3a1d70371b2dd431d2208c001d11851848506850001301052464b, 0x760500a239ccb02e9d9306c0833b3ae152371693cb0bb7a8784a000e0083a130a3090b8206855d8239ccb02e9d9306c0833b3ae15237168e4b0bb1c0798ef52708c001d0107026c2, 0x703a250a8500a9d0d8110f18084ae2ecc2511064000e0082aec0a01446259503e4c2a54944b8e012800041c0989428050ba764c1b020ceceb8548d8b10e998404a000e04c0415, 0x486550ee2f889b697278c8000c024604a000107016130a8500a250405d3b261906c08332359e30b8960b410000e02c3a250abb02805954e48c32074ae2ecc3681a3a082298d0608]
private def c_1_1 : List Nat := [0x40344a9d3e05e7246190f99a19b3a106c2477820000b0e9199c1908c3598450c800040b0e84c8cce3e09c5a6c4fd9e2e430ca0ddc671f000161d0104c8cce3e4604e2d362eecf17, 0x10703a08449f13a731185086190b0d062ba5d8cc6eed4f8389acc0c8003a1c010493a083988e721619ae83f01801a92f51308982c00058748c194506400020e02c3a13118500a15, 0xb0003a02041cc461412190570610ae8cc3483a74f8194b8887a6a0b1244eb6870d82c0009544c42b00074041c09820e6230a0953a7c0cc6064275d2ec663715d9e2e0604c784800, 0x558e8860a35a4a2f1b6d05cb66d96844000908c5c12000e0a866ed1200038310fbb032000e80838083988c2c285d0a842337685800020e820e6230a090c82b83084cc165806c968a, 0xa6d3a9f50a8d4aad997cb588e116746482030000cdd27a6d3a9f50a8be6a556abd6732576e184821108800dc03423588ec204a70f75bae0c43f5d764058709af084f4bc138dd9b18, 0x7a13822000e074623304b08502a95024001c198c43e217f824000209874381411820e6160cae9762119891da299980ceb0883190c7170349096ce45024ae1b541f06e080000cdd27, 0xe04c04110426d30093985f040f54bb6184f2c01a68b713880f8f408040001209d46981400070041d098213698049cc2ec2c103d52ed861600d34992dc4e203e2898a1b081350839, 0x800047c4b87868000107426084c02546201bbd0f8a25695c363f19000109b0319a2e230000838130e844109b4c024e61776c300c665bc5d52202794e0e51750e146ce16058001d, 0x4c024229b3985c20160708da45354a50c92225b3864345606ca4867a3b802570080038020e84022084d8581c234c024e6176914d52649112d9ca392b30364a0c2111e69be3bd5a01, 0x478fca2ad08000041d0982130090885136100b0399801844183c345106c9a84671a9e857478fca2ad00800041d0e02136100b0382298049cc2e236914d520115804001c010742608, 0x9985952582988da41600008381d0426012110a250681b009cd378203991991391494d64b25212921600070041d0982130090885128340d80536730bbb6100f0707a66cc511359c57, 0x1801800130100578084c05128340dd9c6e1e8426c0c665b81800020e87026084c26c12730b84428014a0d03767080581d0c9a818cc2c5b80400020e870261000844109b4c024e617, 0x4c018629b61214500f0bca8200001074381300af010984d9cc0cc2c103d52589a4c84e060007026020e82136730b80578980a250681e0dc22ce0652ac218532583d52ce320b5df1a, 0x55bd4ae07000700c170a81c0b1a028000202b5038001d0307184850683c2a17950200001b781800020e821369800af00c100f86528281380c56cd8c4d01ccc8b9140200010743808, 0x803c0002070057837359156c82328400002072f06f176d16cbcab07800161d0303826018c0dececd9c9183425053bda2dc110ec9c8294115c6da1e02800020700426bc1b93ca63b, 0x232e848ce2f842672b018d610aa2804400060103818593e2a86e10000759b182283c001c058181c1d010042b39230243e195e3fc1a271bb3940070503e68031da5c14000eb36300f, 0x1404400060e02c040e0e84c02150bce48c05052e8422476bfd9c296645c1e110b0609e968419c140009818044535b70af33061f1062f31860001300b6d4e4f1dc202c000e82c040e, 0x10bb452240493c069199980200900004380e010183a181089066ed14c5d101901ccc18454486400010e0392c3310891db081499e2e190000974bc0c89c3000010457421120440019, 0x1004228804b341e4d8bb3858105d2803e1603a44bc3c5581c001283426a26113058001c070cc42297684000010700830210c858129684088d47c591c49609000701c13010043033, 0x4b4e55246518dcf8bc5c01040d183144080000874380207029100715a581306844e8c822352e95ea43e0cc96512840914c44886878e303800020715a5842665294ca491048003a0e, 0x8345415950200001028706608000700e080e80426730a65984a91716002000384aa20800010020e029d52c2003800080293014000802010000e030083a0b008700e730a0542e05, 0x600400044e80c000500824060f0080012010eb3002000080c13170280010071580c000200ccc0400040040a100080012010101c0602000200211048003ac2428201000040700c05, 0x10040c03]
private def chunks_1 : List Nat := c_1_0 ++ c_1_1
private theorem chk_1 : checkSymLeaf 1581345 255648 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 580 51 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 255648 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,3,6,1,5,4,2],[0,3,6,5,1,4,2],[0,4,6,1,5,3,2],[0,4,6,5,1,3,2],[0,5,2,3,4,1,6],[0,5,2,4,3,1,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1248032) = true := by decide
private def ptags_2 : List Nat := [0x61063000490630002906300019063, 0x458710005967100055671000456710, 0x55c7100051c7100049c7100045c710, 0x45681000568710005a47100059c710, 0x518810004588100059681000556810, 0x51c8100049c8100045c81000598810, 0x45691000568810005a48100055c810, 0x45c910004589100059691000556910, 0x568910005a49100056091000520910, 0x520c10004a0c100055eb1000568a10, 0x568d100049ed100051cd100049cd10, 0x568e10005a4e1000520e10004a0e10, 0x4586180045661800569310005ed210, 0x4606180045e6180045c6180045a618, 0x458818004568180049481800454818, 0x5a4818004608180045c8180045a818, 0x458918004569180055491800568818, 0x4609180045e9180045c9180045a918, 0x45ed180045cd1800460c180045eb18, 0x569318005ed21800568e1800460e18, 0x45a520005185200045852000456520, 0x45e5200045c5200051a5200049a520, 0x514720004947200045472000460520, 0x458720004567200059472000554720, 0x4607200045e7200045c7200045a720, 0x554920005149200049492000454920, 0x45a920004589200045692000594920, 0x458a20004609200045e9200045c920, 0x5a4a2000598a2000518a2000498a20, 0x45ed200045cd2000460c200045eb20, 0x45a628004586280045662800460e20, 0x4606280055e6280045e6280045c628, 0x458828004568280049482800568628, 0x49c8280045c8280045a82800518828, 0x460c280045eb280056882800460828, 0x569328005ed22800460e280045cd28, 0x554730005147300049473000454730, 0x45a730004587300045673000594730, 0x458a30004607300045e7300045c730, 0x45cd3000460c300045eb3000518a30, 0x5ed23000568f3000460e300045ed30, 0x458a3800596a3800556a3800456a38, 0x45ed380045cd3800460c380045eb38, 0x556a4000456a400056933800460e38, 0x518a4000498a4000458a4000596a40, 0x45cd4000460c400045eb4000598a40, 0x569340005ed24000460e400045ed40, 0x45ed480045cd4800460c480045eb48, 0x5a4c5000568b50005a4b5000460e48, 0x566f5800569350005ed25000568c50, 0x56907000569368005ed268005a4e68, 0x9c4620100569378005ed27800569370, 0xa4a220109ca220109c4a2010bc46201, 0xbd222010b5222010b4e22010aca2201, 0x9ca23010ac8e3010bd622010b562201, 0xb5223010b4e23010aca23010a4a2301, 0x920c4010bd623010b5623010bd22301, 0xb50c4010b20c4010aa0c4010a20c401, 0xb5504010b5104010ac904010a490401, 0xa4a25010aa4e5010a24e5010924e501, 0xb5625010bd225010b5225010aca2501, 0xa4a26010aa506010a2506010bd62501, 0xb5626010bd226010b5226010aca2601, 0xaa507010a250701092507010bd62601, 0xb5107010ac907010a4907010b250701, 0xb5627010b5227010b4e27010b550701, 0x9ca28010b5528010b5128010ac92801, 0xb5228010b4e28010aca28010a4a2801, 0xb5229010bd628010b5628010bd22801, 0x6ac8311062c8311072883110b562901, 0x7b0831107308311082c8311072c8311, 0x62ca3110728a311083c831107b88311, 0x6a8c41106b163110730a311072ca311, 0x72cc41106acc411062cc4110728c411, 0x8354611073164110730c411082cc411, 0x6b1641907b944190731661106b16611, 0xa416419083564190931641907316419, 0x72ce51906ace519062ce51907b98419, 0x7b0e5190730e51906b0e519082ce519, 0x83565190731651906b1651907b8e519, 0x731671906b16719083d471908354719, 0x93d871907b987190835671909316719, 0x6ad0621062d0621072906210abd8719, 0x6b106210a2d0621082d0621072d0621, 0x83d062107b906210835062107310621, 0xa396621083566210731662106b16621, 0x835482107b986210b5166210a496621, 0x731682106b16821083d482107b94821, 0x6a9272907b988210a41682108356821, 0x82d2729072d272906ad2729062d2729, 0x835272907b127290731272906b12729, 0x731672906b16729083d272907b92729, 0x6a928310a3dc9290835692907316929, 0x72d283106ad2831062d283107292831, 0x7b928310731283106b12831082d2831, 0x835683106b1683108354831083d2831, 0x83569310731693106b1693107b98831, 0xab9893107b989310a3969310a356931, 0x6b12839072d283906ad2839062d2839, 0x7b928390835283907b1283907312839, 0x6b16839083d483908354839083d2839, 0x941a83907b988390835683907316839, 0x731693906b169390ac1e8390ac1a839, 0x7b949410abd89390ab5893909316939, 0x4aa020006b9820004b98208356941, 0x543820004c3820006ba820004ba82, 0x6210a0004210a0004190a0005c382, 0x5418a0005318a0004318a0005410a, 0x5430a0006520a0005420a0004c20a, 0x5c29200065a120005aa120005438a, 0x5c3aa000543aa00065b9a0006539a, 0x400065baa0006d3aa000653aa, 0x3c00000034000000240000000c, 0x554000001140000006400000054, 0x994000007740000056c00000564, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xbb400000abc00000ab400000a54, 0xcdc00000cd400000bcc00000bc4, 0xdd400000d0c00000cfc00000ce4, 0xe2400000e0c00000df400000de4, 0xff400000e6400000e5c00000e3c, 0x102c000010240000101400000ffc, 0x10740000105c0000105400001044, 0x10bc000010ac0000109400001084, 0x154400001104000010e4000010d4, 0x16ac0000168c0000167400001664, 0x1764000016e4000016d4000016bc, 0x1dcc00001dc400001ba400001984, 0x1ed400001df400001dec00001ddc, 0x1f0c00001f0400001efc00001edc, 0x231c00002314000020f400001f1c, 0x242c000023440000233c0000232c, 0x246c000024640000244c]
private def c_2_0 : List Nat := [0x3440013c50341c23400013c50704d00004f700500004f1404f000e237ce014050001c7384e3140dc3404f344d413c00350d9354313500035c320c4d435000358d70c8d7000de38c4f38c00384dd13ce1, 0x30cc26d4d90020f844c23080083a08810c3814c30020f840d5001a76a5a831cd1000d1354a435c8f204a4000f123c8f000f43d48f23c003c0f23cc8f35c003f0fd3e4a4290003e0fa3eca435400341c3, 0x705c2769dc775de711df715c62280038cbc2ed11384d72288f228003850f440bc2f0003850c434bc38c004391244cbb3840037deb800010040037cd9371ea37c00364dc7a4df000d97a0dc001f7344d5, 0x36450371cc0145f72c6025d262f000634975ecbb00001731cb264412280036450005cc0145f188094a041000e138cbc2ed11228e0100de3744110000228e32f0bb444e1388e0104e00008a761db765c0, 0x58875a8521ed4b0ec83484dd000d900440140dc7300517dcb720bc634875a8521ed26374000044072dc81f48710441000dc0045013cd9100417300517dcb720bb0f08404cbc5a8575343b20d2010400, 0x10400140dc3644f0044072dc83747b0d1cc0145f45c3b5e03e05887488dd000d9140dc7300517de060c6b07d263740037040105c83748404d6a2f04100001140dc13cd9101cc0145f72dc8374086343e, 0xd07b488de0004f140dc101e0721831106b4894b210de000dc141e0731c81806b1496a3740036450781c81446a59cbc00050370d913c01781cc72dc817c05228411106b07d2645cbc1ec43374361f53b, 0xd83c21016488de000dc0044f731cb720341ec973813b0d8e0000dc140400044f364de104bc781cc72dc80d07b25d6a5c13b1ac830f9175e04338000364011004f370412f1e072dc80401c62c3e058de, 0x1ec976543b20c10480e000040371e07301307c08634de000013704f36440105e0731cb720bc374de04c1f0218d5a99c0f87b10d4b4e0832f0003644f37001100dd104bc781cb720e049810070de52d8b, 0x3644013cdc7300972c99720104b8341ece1388000044f3704036450105e072dc82f07d21c57378e00f084385785346a2f00013cd9101c80ec830412038400140dc13cd9100de781cc72dc82ec441ad51, 0x780f007dcb730bc26462720521ed5660c6a3c40013c01100dc141cc2f00972c99189e0720e238c3e21cf046d22148f0000013704f365cc2f00972c99780440d1834b81c3c000364505e14d1a8e300001, 0xec83041213c4003704f4a91b0d0f00000113c50371e00806d118441ac1f46cbc000dc36440781cc720412f0f004c1f020f13c965624831040000450365cc025cb264627806a071283c800004dc36450, 0x3c9c8149cc180bc780201b44672d895d85f014344a1221f4f3000013704f100d9141c8149cc180bc780201b4460ec83041195945f3c800140dc0044f36440104bc780201b44672dc846cf00f0341f576, 0x13cd900440140dc780201b446731cb72013021890ec8304121594871487b544f2000dc13c01100d9140412f1e00806d119cc72dc83c460148f23cc3c4887d21d4d1445f594f100050364dc13c01104f1, 0x4c412f08a780201b44672dc86257617c050d07b4a13b1f405000dc13cd9140011008a72dcc265e0104201b446720f2388f33c060625650f0514894d21c8a00001140dc780201b5cb720521ed2a3cc00, 0x5cb720051e9cc258330d87d4e041000011404f365e0104461b4200146a10c1c464050004f100d914001104bc780201b446731cb720f10143b20c104652117c7d3c80500040140d913cdc005cc3c408, 0x13c013705072de00706a01433464360f8467207a3892b148f1480e2000403704f0f0345ecf1000d90044013cdc72c360f9e0119c80147a730960cc130217b0d07b4d8e200001731cb26441228003644f, 0x4e03e378f445cf10700013cd9004dc101e0071cb720051e9cc258333882002416378f4104e03c484480e2000d913cdc141e00706a72c050cc441ad173d00036450371e00706a3886b07d2b38800100d9, 0x485385c41018852211893c0080400013cd910001140dc2281c72dc80147a730960cc3c3c43e05887485385c41018852624f002041000d91404f1000172dc80147a730960cde01a81c3886d18857104dd, 0x147a730961880904d65180974a81300001140dc730091888a72dc81487b4a813000d9100dc0408a071cb720051e9cc258130217b5947b0200013cd900450100dc2281c72dc80147a730960cc3e05887, 0x72dc80147a730961885759c10000d913c01370502281c72dc80147a73096780081186d080f23c0f31816502000364dc1008a071cc72c05259c8104100201362cbb384840200036401140dc2281c72dc8, 0x37040721cb731e001496228081106b07cbc040134a8090581c380e121005000d900440020bc071cc72c05258090598b070003644f371e00204472dc80147a730960cc7b25d3604c0036401140082f01c, 0x200013dd707000100100141313c1605800701ca735c9739cf741d1749d3751d5038160580041907420ae058000240534c1300009014d6040000140902400350d83683202400015d6020003644f14001, 0x800007c1c45514090200001c014d807000070053681f00013040310700023c0935c900240001409348090001607016002013460883a0f318c7699a533dbf6f0ce070006f9bd6ecce05800290080581c, 0x370017e4d1009fa8220e83cc67ecc768dfc689fd7f9ff329ba6e4cb008003647a1e8003649e10400364960c80013cd90cc3100008014200000513c50101e1789e3791e5080050001304005799e708c20, 0xe43900040370b22b800100d92bc9e00002004ab2580014001188620000100cad240000044013c3e23c0010003004ba010008080300c00004df00c047b1ee7b40300040008012e08a001f800802000d9, 0x5084c2b80013c021304c0004f00c482c800228041d86f57d8f1b0af000500086c1b000140031bc6f00050370031d876000d92a4a9000503645f17c00008ab2ac0000c40004ad2e8b82ad962ac0013c40, 0x804781d48a01161279925705a2ec00140d91d47500050008781e000100d92d8b60004013cd90ecb8000d9294a5000501685a000dc2a0a800201258900148a01192278ae0e4ab17ca92bd611b18f2c941, 0x81ca8000c3168d530a0a82dad294008220916800258900148a012012b8a8168a52acb82d89e2ec6f63c450e5432f0390004f37003128bc0008a0114629592504390e40013c021144500004578bb2ec00, 0xdc3700002284a10001629097180051d46e18d56644412ecc161cc600003370be3040000403304bb0005018c63000501b86e000a425c6017c32558ae000dc25c97000503706018000004992640080cc5, 0x108f2e0b64c591110bb61ccb000162908a23d5b284374d43c111505e86c32800058a426462240052280423c6025cae2acb63195b284374d43c111505e86c318003704f110440004f100dc0f03c0004f, 0x1313150c5f3280013cd912449000162908a0108f1d4784c4b832c31585791bcce000d913c4332c003700327c9f0004f370340d000058a426462240053287518d5632c322acca000a4058ca1d5561046e, 0x16c922755934c0004c100380e0000213c350d40007c1c09425000a42e031538d2000053286b3189617cce2ad9b2e04550ccf000503646a33800140dc1ac6b000a4058c6258620148f3283427cce4d449, 0x858d86a8c934c0085cc93240037cd8360006adf1360d1354c2360007e200806027b1f07bded3600083e13310d6001044140f3500007c1c03c0f000a4058041d89f55041354c2294c38208a6495e5f872, 0x818d530a0f2c0dd3781a2cd450e92f50872178eb380004090303cde000da3500f069033740040904068da0001004c1a06800058b68220e810c3294a8818d530a0f8500e34cb42c0d42d4b16b212854d6, 0xd55463d8c66c9a104b234ce1388b46495e5f8722755806119075003dc943840007c1d07400070180600007c1c06ce2000a4058b627c341d8a58208a0108f3815e5f872274e5384008220e810c3294a8, 0x394f2000a4058041d89f538b6550a1810a88188a388b46495e5f8a61c89d40c1a414a717895568f0000162903433c9f014ca1ac76318990e4d18220e810c3294a881896188902280423cab50cb61144c, 0x1b18f630d33c0f22c0de2ccd86a8174651d018264019a6e0240882b3d92c2742b000130ac2b0001f088220001f070240900007c260980007c060180004c1705c00290160107627d542848a5797e1c89d, 0x58a43287624005228040d09f33cd20ac6e1e063585522d835645332c82b000162903433c9f014ca1ac76318393460883a0430ca52a206314d53082583c96188902280423ce12a432538b6550a10dd52, 0x6c0f00a60c3605a000130a429000d5308c3835b03c000058a4228b63483c2e005010d363d9b2ec3260ce1000a4014bf1158350c3234c00058a40158c2fcc063987268d200002300c000002004bf2fc00, 0x40867068eb19c0083e081d069178f3404e2068ea3d0003fd0419c1a3a4f30001f044110008a0108f4651a49c5a0a8f005c2d0a5983c80004c2d0b400354c3309b23c0000702a0a800168d5308c3828a5, 0x3c8000f0b88220e810c3294a8818d53082523cb03781a2ccd805d190750042c0608d453b43a2208247c88000130402308c0003e0e228046495c2505d5d0f43d4f80020819ce23b01a3f8ea198f5000ff, 0x6c003b10406c1b0000a060f03e40004c0a028000387629608228043501a2d5925707216ce93e000354c283e142d4b16b212854d6858d86a8c92d4002e20883a0430ca52a2063c811075003dcf82d088, 0x1d8782d8051ac631b98e011912c82b264bb61ca1104b84cc4560cf203a0883a0430ca52a2062288f3e0f92d1196495c0745b400f703c9406d743e0008381b174684001b000f43a81b0681b0001c07c1b, 0x2c0007c1906400058a42d8b80ac053286b1d8c6264393460883a0430ca52a206258622400423c6e1e063639912ecb261d3328441115833c8f80451949c0a168f00a8f2000a405890188960e4d1318ca, 0x130402f0bc0083a08294c5360f031c0b310da034c4000100340d000d530cc4309b76c8cd3100083cc4310008220e810c3294c581e06354c231db1690c831c000380a16cf03a40b069043e0000700b, 0x1d8c60e4d18220e810c3294a8818c5354c283c96188902280423ce2044b046592578191c9b6394f8310170bcfe408e96dc93198741c4eb6a82931d181b18c0f01548c150001005415000a4114355d0c7, 0x60000e4d129608328723189624005060f83e418000b88220e810c3294a881a0f22871060f005c2f3f9036cca6174e63a894198743b0b131d43518bc06000374de1781a3ac71000163c8b62e0053286b, 0x3cc2f000b5220d40382f000162901522896264c6014ca1ac2b2d8d20e4d129608060b42d42f3500e0600083a08294c5378173c0c40bdb60bc0007c1c0c02f00016054f22d8ca1d8962408a0119257818, 0x1ac2b3848a2d8d20f0b81d8393460883a0430ca52a2061880423cf2054184641d400f703c0650c2f2d1925785d250c73d0f50385b06c150001603cb61d8a583e0e8208a0102f6495e250721c4c70385b, 0x2a2062280423ce22d014648a64001d4652d4685a0b022664220001f0702c0b0000701405000364bd0bc0013c030e018000a40582b014ca1acc626496228b63483c054cf05400058a424096264c6014ca, 0xb4296600a0001c0a01c0001c0b82e000d5308c36bdb40b4d83c0130a92d0a8008220e810c3294a8818d53080f018ff4651a085af6d02d360f004c2a4b4270001309c130001c084210020883a0430ca5, 0x6208128c7f35d730a01700040004870a000295194681c4b45a0b017000a40582b0148a25804240ca1d8152ac5f5846c63cbb1ac990c9830bd87284cb538180e4d12946223d194682a0b81c3c12d02817, 0x65881fd6b0b05335c0a00050370520b000058a40114e0608a584788220e810c3294a88194f5881703c063fd1a08417000a4059870dca18220e810c3294a8818c523d0067d9e3bc170991d478190b821, 0x20a402862264b80c54d05400058a42280423c05240622583934608838c329604314a881899318ca1d86b0ac152ac5f2a4325854e1e06c0618f630bb60ccb0bd8728437088270281d05d0067cef0991d, 0x289618890265960c151650600e00000c40370b70c0001004f0083d0ac000202029016104322589005cb2060192d8226582700040008b908800290080582002862265535f46e0640013c4000c3f05c00, 0x381f0001f0300c000a402096264d360839000a4020201880a2654d045561ac96241335186c019824001d0e0002901602020028961889026432104275182b0e0b654d811b8630c17c644bb09c0029008, 0x82072838c583cdd3780d069b73ac730f40002016180960f1431320e820a53140c6d8d5308252401f1e15c2d4d4038de310b36a9450a43a491422501f00008058602583c50c4c2d80a18890574b5380d4, 0x290088220e810c3294a8818111ac602d80a25862240993483c0e42f075003dc0f019431158f2ed7c2681f2d192680945285d3d0f50385b06c1f00008030a5820962401f1c83d038f8351922d41f000a5, 0x80590003c302d80a258903501a2d509649a05706606c3f00008290162d8990297c268300f06029608188900f4b42d4e03500e0f4000200f8380a25862241926815d174f43d40e16c1b0f40008016, 0x5a0883a0430ca52a2060442f075000183d1e0b62640a5f09a03c300f060354c20960f188900fc0e3781a42c1e848d6514520e916508721c41e0000803a0f8200a25890649a05705e19c52000100781e, 0xe02b1144c349820c18f2ec1b0781b0004f0080112c1e000a40202005a0883a0430ca52a2060441d4000603c2f2d896264601acd20c00a2401f0f478078b4649a05705d3d0f50385b06c1b0000829020, 0x268a1644390bc1b00008290161880a2654d2d81b2843554d331e01b000a4020d5308a51889906d284682a0b81c3c12d0b4296b81b000a40580808099189561ac600294d2da0883a0430ca52a20625890, 0xa40801602015028622409909c1b535563449e2d8601ac1f5295d2446e18d8e64c3006c00140dc1c01f000a402062264275581b1d81b00008290160800a188902654d558b61806b06c172f0b206019, 0xa80a2654d07cd1354c2294c345d284681c6d02d04cd804c0005820645840bc2e0000313c011342a000082902006c340540a188990a89e5281f0b9315d43807c0013c0111838000501942e000dc2702a, 0x1e1630c1532842e1bc13044370e0c525d5d64ca6400390901d5d49d3d98561814470266d9496684e33134170ee214564e8140020f839001a039069033a85b0e400414ec17839000082901506c3418931, 0x829020354c26a88206c34054624c41e4c06c0aa0e258905043a36d3210855590260001001c0700016080a402062028995341f3460883a0430ca52a2062401b27cb60d0154c41e4c06c0a896518a9, 0x5341f3460883a0430ca52a206094b606c9f0d015258904c42a07930518781b0a958d530c0a10b86f04c1105006400b42d4243fcf64150a2740e01c2340ced2cc260fd2502c0d6cc130020f820711703f, 0x810c3294a8818110c0131ac7606c9f25c3405496241430782b1144c0d55263d9b1e0bb2c82f0743d4001900008058a4080131d86202899534b606c9f0555728435065332c81400008058a40806202899, 0xe50539d752543f00008058a40809064d0302862264781b153574a116c390b8e42ec925d426000d5309aa3620f852156b216324120000704105040000401204000020a4058201880a2654d07cd18220e, 0x25c340549601cff09100019435141e0ac4c0d43a5492f1e007000a4020d4038971889903d000901d3d90a274234959d02c0d01db301c0029016020202406c028991887854ca10b8bb83d930995d06873, 0x28995341f3460883a0430ca52a206354c283cb606c9f044192a40604212358120fcb42d4071c8733ac0600020020a405862028995341f3460883a0430ca52a206044d4038de04c6b1d8d53082506c9f, 0x3500b0380d3c0de6cc2d2cdb46b9f2070297cd237d01e7d4e07d8a7521420e807000070580f01c0000df003c000580701c0000c077bc0700007008017b40700002004df7b007000a4058080c01404c62, 0x7cd12960f821000900764c2657439068725d50527495178e802c00058a40202001c9006c9f1880a2654d2d8300506c1e153268a10b8b204c76019294a03707cd1354c2294c383e0825c34054b42d4ff, 0x1c00290080582002c9006c9f1880a2654d2d8300506c1e153268a10b8b22ec3704c6b07cd125c340549650d9b0782b0bc3d03400058a4020202401b27c6202899534b60c0141b07854c9a2842e2ec13, 0x68fe3a466018003ac5e1a50102c0008016020a404c7606c9f01929264624a0900294d2d8300506c1e153268a10b81f3460883a0430ca52a206314d53080b031b6034a664cb42d40735021039b43102d, 0x13c4703000058a40200a1889918c9a54c0b000dc1ec070001629008080131880a2654d07cd18220e810c3294a881a0f2d81b27c900c0141e06c54ca10189a0b9282ec07388b064d5d1c8e53e09d5d40b, 0xcc3b10c0d5d8be03400100d913c03014430ec335a17926c0d000080800902cce17c601ac2c5940c000503645102c0002020058a40240a1889906d4d04c060d09701cb61ac0b6386e031534f07e01800, 0x400088603c000087c03800290090200c02c5f1889901c050340034040004033704f70c845443e21cba2300d4e0052b44a4e4050000100c4f36450015384c4ad4e4481a968014001004f364dc00c05, 0x4d80600008058a40800a25862240990185f1d40c0341025d5156c3c0dd350a81e0e14638cb80180002020024a40180b3385f258905956f110c10380f4d9682e010045800400000c80044001000322410, 0x64000047d0540013c010d8140000829009018201e8320c40a03410049674e0ce0a81e4cc13000500045704800140011b41000050008011dc0d00001140031e40a0000829009018310c87a09c3425c07, 0x1815b06c631b87a0c8314e16d0e01c000501601b000dc00caa0680002009290060587a104320c5704d8280543c0d195604b601c00290090201904c7a0c82c01c0501400020a4024061e8320c41405538, 0x65c3c064000240829005054121809755813000020048d01c002900805809080310c8411e8130640501c600689756c6e18c1b0701d4e56e2c8050000100c8e0740029008024160182004c0501c9706441, 0x794003000024160800602007074133387503012500bc2c9445a01a0300002416080a405407074120a045131724d4bb304f104800024050181629008054120a14d2d813510190f0342698104c0001944, 0xa81e0e1673381906d33070124e4190005000c6407000140021501b0000608009020a40140c4e03859cce0782a501370481104c1555c190000226015000500086104c00140031641200009074070302a, 0x7c00008ac074003648b06400100d920c110000901820030b832c1159d8b0a00c000200200929005030cb2ecbf065665c8150458404400080a40240532cb80380f5dc190000c0640c000090202001938, 0x7c00080a4014bf2ec210058407c0002406080a40140c02c1132c1f62c102ecbf53421005840080000801280010000100ca20840002406058200204932c0c0640b0448f0108a0a13d0758a6586c07161, 0x1409290080300b0454c055616581c08c000240608005290080300b0441f62c04228231b14c584150719607c0001809014082900c0441f62c8a5dd8a05423000090800502c11040bb2fc1f53404229a1, 0x30190706f0496c5b81d064000242001816290050201f0bc020300b2fc451b023228226401d2697c05021005571d80a07131518bc08c0002420290051b0450080c02c115300108c0405d4d4cc0a08c00, 0x2c114cc135181a50d940f00200009020060080c0448a0ac0f0641d06146069436543c03c00024a40140b044170614e0600002408014a403c190ac020300b04c1555d330601d00020024160202307c2f, 0x24050301102c0f0081906c0e530020000901406020a403c0c02c11008355301300d96010305fd9525c0200009020a40140c02c1103c020d54c04c1a00d945383000c0000c9b00c00024080301803c02, 0x2c130554c02c000202000c1c0287602caf5800b0000808003014a40240b1bc1c0f0300318f1146c4e94c0380b0004037084030000200200ca40140a1d8972b94b084010c18002c000080817c03000a4, 0x706f0480b0d156005551b01306d6c0280000c090380b044b80480a1d931079404c01b02c0000c0b2e00a1d8bc0a9310380029003014201bc0a1d80b2294d580140843c0c1315e4cb02c000140329008, 0xc0906c7802cb82d8114c48f079634f80c030000280500c0e538040c160038002900500c9f08556038002900502803058200f0440d15652c21004b655c781b1635e88a02c002900500c20020091d80a, 0xf0bc0d19763933228c00d57a01c000200201809058112e02c1813f51c071313e01c00028030a81e4cc0e00002020162a40200020020090b06b1806c04c1b5a40c0000302c0e2e00c4c5300780b00016, 0x10000202004008000a401409028030840155c0b0000803409000a40140a00c0b0300702001534042296102000028a40140302c0c01d57530212294d02000020060080a00c16080a42d8b81ac6003807, 0x22903500800028090080100d334c0bc008000040901c01000012e0020000b014160800202006010015e0220bd900040029008014090280308004531610043505d784cccb00400028030240422961, 0x4004a427c010000200c0102405554010000200c0a0240555c04]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 666115 1248032 autsM_0 autsA_2 autsB_2 specs_2 [] 10 10 1023 63 471 70 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1248032 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_2 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,6,5]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 241568) = true := by decide
private def ptags_3 : List Nat := [0x5e4710005a471000564710005a2710, 0x568710005e67100056671000526710, 0x5a481000564810005a2810005a8710, 0x5e68100056681000526810005e4810, 0x5e2910005a2910005a881000568810, 0x526910005e4910005a491000564910, 0x569310005a89100056891000566910, 0x5a461800564618005e2618005a2618, 0x5e66180056661800526618005e4618, 0x5e2818005a2818005a861800568618, 0x526818005e4818005a481800564818, 0x5a2918005a8818005e681800566818, 0x5e4918005a491800564918005e2918, 0x568918005e69180056691800526918, 0x5e2520005a252000569318005a8918, 0x566520005e4520005a452000564520, 0x5a2720005a852000568520005e6520, 0x5e4720005a472000564720005e2720, 0x5a872000568720005e672000566720, 0x5a492000564920005e2920005a2920, 0x568920005e692000566920005e4920, 0x5e2628005a262800569320005a8920, 0x526628005e4628005a462800564628, 0x5a862800568628005e662800566628, 0x5a482800564828005e2828005a2828, 0x569328005a8828005e6828005e4828, 0x5a473000564730005e2730005a2730, 0x5e67300056673000526730005e4730, 0x56933800569330005a873000568730, 0x9106201089062010056934800569340, 0xb1062010a9062010a10620109906201, 0xa14620109146201089462010b906201, 0x94462010b9462010b1462010a946201, 0xb4c62010ac462010a44620109c46201, 0xa18820109188201089882010bd06201, 0xb4c82010b9882010b1882010a988201, 0x9c4a2010944a2010bd882010bd08201, 0xbd0a2010b4ca2010ac4a2010a44a201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xa4a220109ca22010ac4c2010a44c201, 0xbd083010b4c8301094483010bdaa201, 0xa9ca3010a1ca301091ca3010bd88301, 0xb4ca30109c8a3010b9ca3010b1ca301, 0x944e3010bd8a3010b54a3010bd0a301, 0xb4ce3010a48e3010ac4e3010a44e301, 0x9ca23010bd8e3010b54e3010bd0e301, 0x9a0c4010920c4010bdaa3010a4a2301, 0xb4cc4010ba0c4010b20c4010a20c401, 0xb4d04010bd8c4010b54c4010bd0c401, 0xbdaa4010bd904010b5504010bd10401, 0xaa4e5010a24e50109a4e5010924e501, 0xa48e50109c8e5010ba4e5010b24e501, 0xbd8e5010bd4e5010b54e5010bd0e501, 0xbd125010b4d250109c925010ac52501, 0x9ca25010bd925010bd525010b552501, 0x925060108a506010bdaa5010a4a2501, 0xb2506010aa506010a25060109a50601, 0xa45060109c50601094506010ba50601, 0xb5506010bd106010b4d06010ac50601, 0xa45260109c52601094526010bd90601, 0xb4d26010a49260109c926010ac52601, 0xbd926010bd526010b5526010bd12601, 0x8a507010bdaa6010a4a260109ca2601, 0xaa507010a25070109a5070109250701, 0xa450701094507010ba507010b250701, 0xb4d07010a49070109c907010ac50701, 0x94527010bd907010b5507010bd10701, 0xb4d27010a49270109c927010a452701, 0x9ca27010bd927010b5527010bd12701, 0xac528010a4528010bdaa7010a4a2701, 0x9ca28010b5528010bd128010a492801, 0xa4a290109ca29010bdaa8010a4a2801, 0x240000000c000000040bdaa901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xb4000000a40000009c00000094, 0x12400000114000000c4000000bc, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x61c000006140000060c000005fc, 0x6840000067c000006740000062c, 0x774000006c4000006bc0000069c, 0x7bc000007ac0000079400000784, 0x80c000007f4000007e4000007cc, 0x89c00000894000008340000082c, 0x8ec000008dc000008c4000008a4, 0x9a400000994000009140000090c, 0xacc00000abc00000ab4000009ac, 0xb2c00000b1400000af400000adc, 0xbd400000bc400000bb400000b34, 0xc2c00000c1c00000c0400000bec, 0xcec00000ce400000cdc00000cd4, 0xd2c00000d1400000d0c00000cfc, 0xd8400000d7c00000d6400000d44, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xf0400000efc00000ef400000e64, 0xf3400000f2c00000f1c00000f0c, 0xf5400000f4c00000f4400000f3c, 0xf7c00000f7400000f6400000f5c, 0xfa400000f9c00000f8c00000f84]
private def c_3_0 : List Nat := [0x78966a600a8d4b5d53cad9b580b0ab8daa596a801fabb96a98f1ac0abc5aa59d70035750d6a6f5a00d65413ea00e6b4009e4b167580049d3f560099d12b96fd4ea800573487553a9, 0xa2e77407ea368ad1a4b4e9ad56bb65b5aa9bb752c01673f5a11545a348e492794cae595daf57ec362b1d92cb47a452e994ed6eaf1d90c8e4b27946aeb2a69f50071aa00ca8082acc, 0x6d940122a9d8ac7640058c50b7138c203630042e042718adec60002114d48fb10008869a754d7d51062eec20001d3aa600221a51d4e00527379da48033949a2d228f490059f368a, 0xb5a602920005824cd4a99ed20050dac2f13508000415b4aeed56b90c482e5123a492400280c0f96b000580712b5000040b805a40122b25457765b1910d34e5f032cc00229a91ebf, 0x66d84003f271159ca100558fd57915168f48a55329baba8585256550a4800a1322a59a3050802030b181956ece18a84007e9155aaf45a3d22954ca6eaea161b32edc11da8a4ac4a1, 0x16cd41e555a4005a34875536600558fd574fa8038962ca347a78b0becb42034aa6c2002d884d4aab0802ac7eabc8a8b47a452a994dd5a49169f500712c3d50b208961490007c4d, 0x2c0f18751001f1043ba80029745ab678fd22abd268f48a55329bab49586a166b4becb296b5556a96ba8d4a9200a9daed600b100a2d6b0048ad4f8189382e7db5002443026858f96a, 0xd148e4926944ab49a6d398850d441d513e1003c22a800d4594a0bbaa0029749ce67f43a291c924d28956934da73089ea0a9221a6a2af0f0a186e5a96a02d520022d40510dc82a400, 0xd0e8a4724934a255a4d369ea4e4aa1844e44a7545b6af0f0a1864584a83500c28aeea400090261309004059a61aa002a54ba4e733fa15f112a90b769aaa400a5d27399fd08ec8952, 0x9249a512ad269b4f66b4becb355aba7d401c4087cf16c0dc80a0be619847ede28001c95430911bcc31e5b001a80b391f0610bb791e3cab802a08e138eddade31554014ba4ea7399f, 0xd369c894e5f544c2275787850c322c2541a80b59801522852e93a9ce67f43a291c924d28956934da772550c2272253aa2db5787850c322c2541a8a98d14d570052e939ccfe874523, 0xa4e733fa1d148e4926944ab49a6d3ea6a450abd9adabe1daa6dc453523ddb904f8400f0828003516219a9b20006a42cc56e001844ea9b6802af4ba4ea7399fd0e8a4724934a255a4, 0x500ce3f200c42c000dc655c00453523d7f184fd971952000400f088c00053508bd0b182a14801089f500aa391d0745c01524227d401c0921e2f1d14862311f190a4000cc6548014b, 0xd1cdb03a59be9a73849de167f87a0e23138ac58a6164434af85200a5d27399fd0c2cae3b5f42c014ba4e733fa12868b47a5d36070985c3e23138ac5d4a170154b50b03c47d5d089f, 0xc7e6334500052e9229b9618a122b9e17078185cfe82af0e8c04ee414800ae611dafa82002c18878bf9f8003c31143961600a58a671493bcd26b379b140014ba4e733fa1d11426935, 0x7eb80d9520024d369f506b0394b004883a50bde06f982be8c30785a4dc30d710e8024580bfdfa8a92a3d22954ca6eaed3617dbe2d459272591ebfb5835fb49004885227720c31d96, 0x924969745a359ed02714e6b31961840488506431c507d06d4a43575db809f5700076cf6814c8a472492d168d9acc658605013c0488c7141f6975290834406c7ea982bacab8001a17, 0x8e2402c626dd5c003c22b799caa2c9386ef18f854a00014c8a47240ed9e4b68a289ca146cd6632c3080d2eae4e22c0a42ce14595f4203629b58650abf43a00131c96b65000764523, 0x668bcaee8480003a205c2e4748713210fc7736299605a221a53a1c4e14191573ed95fa0b06c785e0c62a40ac500005c2b211c859ea904b96c80deb2801902447afd820da90b8acfd, 0x1e080001d3b9fa69359b4dc40b85ca107426439412039710bc58119c15dd03c22b5022009c15ed64947afdea1706bf5d0002c1a9a84900421c49d780449b0a6331092110009aa901, 0x19a3d7ee015834549f8c0422cb5841d1200008874ee7e9a4d66d377d4e0aecd2488072b919b80545047afd820d2aa7d90102b31040001e115a85000074fc7779bd466840b05d348f, 0x443a7e3b8804cb943241f29b39a79a833713b9c03c270a816ce8511404088a8800033773809a2a638ac1a7d71002a901730a9a8000e8804cb9089dcfd349acda6f382bb349250, 0x100003a773f4d26b369b880233834844002008874fc777cbe93673131c93cb9432c54e1c2e1810a9701a41c4d76a05642370b9f422007043c540b0d46da8001e11554ce1a139dc90, 0xebcd7084120dde8f20b3c8002a1a381e6002812586490035022be0ec762ee6740017c8e063980011472f83a1217a19a800220ec9acd13000ee7e9a4d66d379c4e67629cd65a7b99, 0xdc662e0008af83a2a73211e40008874ee7e9a4d66d379c0804d517450492f2619149cce248003a7e3b84669359b4de7044a8afa9c6a55339e4215c2104837a9831e8fd0b3c80011, 0x84c1cdb09000457c1d3f3a0c2546d988a80064350228e0eb1634549086c72862a001e4d408a3a2e397fc6412165045c00f26a0451c1d8b8e632330b212300079350228e0eae50c33, 0x84bf60e095005d22982115000490e80d089b109b555090045d901161af83a7e74185e4d447124c4c52b300bcd7849ccf29e7b21834097f9e4004908888e6794f3d83279003e93a09, 0x457c1d3f3a0c3183bd50a83c6dbc9a88e24914f2aa8480dfb071a02570b94e8dc44ef47001089f500d23f200c424003c229399c790032022c35f074fce830bc9a88e8b950f2de, 0x4387df800470750eb2014562874790011c1d5c2e5603a43ac804e8003f27ad4001243a844da7d401c4f21c3e8e00124221d3b9fa69359b4dd7ce830c62a8541e36d1c4e9d4f27a54, 0x2eac9b208358682b0f84800784e6dbc800f208874ee543f4d26b369b926753c6a135c8e8152385e3a42c24389d12c5ded190a89400251c3da2e00793a0929e7e095f509001243a9e, 0x3f4d26b369b926753c6a135c83b792392ef3701f42ef3002e6842f8ecfa80fc00074ee7e2a0ee69359b4dc933a9e3509af247045f81c42a712f097dbd8485e0a9f554fd0225c001f, 0x6a135c8e8150950cb104a5de6bb70485f81100054644f3dbf000110e9dca87e9a4d66d3724cea78d426b9076f2473f1e6864e8be12fd8cc5d0eb2013cc00340b9f6120008874ee54, 0x4b8011ebf0201c200d831d8001d3b9f8a83b08cd26b369b9259a4d6fcf44a50472e50c337147e40762a861e2a44e084e6c12a802753c128011c54248443a773f4d26b369b912753c, 0x2bd16ac7eac48ab347ad521254a2d531274fa6874001d3bcd26a7e9b4dc92541da3822cd26b7e7a25281547320780cd703a1121df29c0abc52f6e8b0bce2ff08800ec6d53164b6de, 0x1ab846a0045046a0a9aa18476165f16992498b1d8da5000008d69e2480247241c8003b70b94e05e57c30ccef349acde6c1d000464573c2e0f033f85abc66003f5c45e00ad844d2a9, 0x5f840aa0045046a1607cd76bf5e281106ac347afced522115000ce811888400640454a037c88570b9530e8b6870e2746a160ac842e3748a61e860212b86a0001bf5cc0c3931e1e2e, 0x2199d8a283ea9174071d2d04c006ea57581c2b802ce7eb4354227c528a062c75fc08182136bf54c16d64842a54003e5156708d40a9686fb9c4ca52a88570b9170b18f1d06098008f, 0x818d6bf5e1a8011411a3516a03b5480e2b14260253a913901cd2e42685a18690000cae0c2140cd2000615cae0001c55fa092605d2257003e5156708898fcd5b4150884d54d8e0257, 0x3e5144e6abbc78375514000e6603f42cf429b39f03c2d905b835003e515670889a8d4534a946a50b439caa215c2e5603a24ac84c00131a51411a3516a160ae80e2a094e9c9ccc3, 0x64a982c34898d4002645115f211221f00635081049c5377840008ab384604ce1e104fcdcb40a3585a5d071583a4ead4e441003e5141151af0a102670b8203c332e9b83ad62243810, 0x16de6be61bc57a15779a4d6ed36bacdee825274fa81420fa79ee0f0cb845a00b437dcf05271d45ae58eae0562d00099f28ab38448a1054c5892351d9f9ab68b184000b7549f06a5a, 0x44f8264551a8a2d01c5628094e9c9ccc07ec0c9416213d0a62d002284d46a28f022a916c5628053a2762c072526180601680022a94509a8d451e582e4f9b3d7493165b1b40883, 0xd5075f21050210389e4387c4c004557422f9130428c2da2d82a03c1daa55ede01c5628093a274e4350392930bc2fa79f60f10c15615faf040008aa3514797267138a10cb9ae06835, 0x11200f443303097ce62599e0e42000453c7337be9682340974b2cf21000208a088d48249013e93c73208022c453b010e07d5a09082002200cf835006a83a9e439cc46fa5c07c5a00, 0x4048ed1982e4932d2593b72532b96128dcb396cb943302a4c8940065066000f05c1894002084114115490a2cb6229d8e0b4118e8489e52294384340108001154840841c032756873, 0x602dd31e06989304a0017158605f398cf070c8002c1590bc49c1764244ac0f0028020734f2290c80919724925a2d18824a0332832e30782e0c06000713a8a211108229cd042ce86, 0x111cd3c8a0890484443e28c1efd7303016726338c325225438160008a2884443e104204a7d27438094f29da0cb3796502cc1c128001145108887c20840e66e4f29c38224aa8c1efd, 0x3990400100ca2a8d450883d523b1e12008410e27932732ebe892595b07c46ab20800089d4c1ccc0fb731b5764100456286e02a743200450468d45a800e2b14049b93a0f002802006, 0xcb5c4c1a0ac3c4c00d507515251c82d0a1178c84f2375289800160dc3c3200d50744c2d0e2740c0b00045401039a780c220583c32415a00a2c7638018001007864831624809f49e, 0x252fdfc2e130006c377b92801aa0ea2a4a3905a1538225ca185a9f08d40126e042a62c3b22a94428f5f8101a2e8310401aa0ea2a4a3905a153822431cc5a9f08d414e5c302a48803, 0xd50744c9d7d22a4a3905a705a854f846a009042a62cb61d9688a3a52ae4428f5f8101a2e64c702d5420803541d45494720b4e0b50a11a81cc44865c898126e0410552b6480ed4a24, 0x2829574451d2d49400d50744cfa2d22877251c82d382d42a7c94242812d4c450145894001d88496451e1e59d1f1a14000c847afd820d1715a38c43092c01aa0ea2822a55b9149400, 0x2855c6e451e338940020ea83a264ea2a4a3905a710a9f08d4094a92200c32d72855c8a3c68b78d019006a83a8a08a955e3c2800083aa0e899f48a928e416854f846a03b2d12806a6, 0x2708c74ad4198008fa8a168e0c97b8544c00d507515251c82d38854f8444c410c928763752ae88a3a5a864003b120dc96451e3386e000c89b541d45494720b4e2153e11a82a48803, 0x9a4d66d3712b505a3c270dce622303dd0cd80d09401aa0ea2a4a3905a710a26120b423504ebd4361a908dc01aa0ea2823251c82d3e9c0c83d523b9a4d66d3712b505a8552ae96e3c, 0x455168d4b08a3d7e0d1429488a930374b43e5d83c01aa0ea2823251c82d3e854e0641ea91d898482547afc960d1708a38b1309ba100b006a83a8a928e4169c4289848114f8641ea9, 0x52b21f22451ab0805e6f03c000fd5076ce0b3f5a11545a30e64f2995cb0539acc65822604ab74b5327c9cd3c1c4a178323e52b20623d6c3683419004b65f310c803541db382cfd68, 0xcb03c8b63221f29635270e64f2995cb14cc996859f9210c80354290ea281745a3668fd67b46632d4b0883df4542213553012d37486675e83c01aa0ea281745a352c220f0caa48854, 0x2c220f99de9c8270c8002333c68c01e00d50a4221db3a2817453f52e8d68cd6632c0f2293ac702671106a7c0ca84cabb7eeb02c159082c01aa08875140ba2d18539a3f59ed198, 0x152093411c6850280001831fa170aa0c4f7a050a8009e0f2e570871d09c000b0d3904c5b10a0d54af0b9b454fd1300016fb0f9655c2508898000ba1d12df7ab6094000b7c36cb61a, 0x99d0e897aaa850000b668684c14153ecb2de128fc228f5f8b42e0d7e8340003239f05a00058699ae40a3ecb2de6c894228201831fa170aa3d2c3c912885400058699ae42db78b2f6, 0x2df6f6108c974250002c42347c050000f0b2a59203078001a142db78b20f54a0806250680016167e830c6ec12800160d7d965bc1412859fa0c32bb428003580da4250002d0411, 0x15039fe1b0c3d054007538424187f8a8017a05098001905a09520f5002436ff092f84a4d224341e00911dc4a00c684c1e00058341ee46683006fd53050237a05034001412ae83e14, 0x5028017ab784c020a8082800100e8400011b3be4209e168a0b23040acc3e100027915ac2cc95023a0fae247241800022c95307d0ebab40d05021728a0006b362a56c5a0f9fc5a00, 0x128a42396c7e5f3598088031b8e08800320b4103552e41327d40090e04814ff0c35c20217d87cba8108000320b41035c8265027d5209093fc30d7052bd745e0fbec20000e0a8218d, 0x6b84269359b4de7044a8b0dbc6a343441e000c8941a9b4903de4a91cc9a5010224a94b0b08002e58619840000b0ca09520d07b902026421fcf0a0128681211270c54a47224541a00, 0x6a09cc10703c82c100006416a94100c1a44732edc016081454321533f0260005865040d733802cbb5480d904f6cc847b09530400019058941a8254a6c1e9f50249c8f204849fe18, 0xa1d12b97aa0834001954a081b6f00804001905835040f08881f2fa4dbb8e6167b2782a0d00064162506a09520f0184ee1158a0bc121026931c8f246030ae6e81b6df33f07800320b, 0xa851525467cbe88873213ed28882e178482256840000b06b9018e0083e5f4737b2782a10000341e0b00b9018e05da4a823b8ed442467402602f216c0549e383d840000d1283c0001, 0x725428a7ea351e9013a4d2afb4cbe536f7abb2192d2fdb504c000f06864167ca85168c443f59c85684e222c61311ae862247c04c000b0cbedec24382ea203609800320d0583c207c, 0x5804320f0bb90260c0f06876612c29506aa3c8120604000341e17085168d47b4d229f4aa6d3034000583c020d0cb90260c7c139868f1d85cfcfd1880c08b70b800320f068041610, 0xd60222415020001a49019b62c1d000352a9d03251385c030001b1c8e9d424e94e818e69c0d00016010783432177204c1810024d26a7e9b0ecc3378e47670123ca194a2c10ae00800, 0x4008d6fb36adc4227010001e0d00c5ac57017986391d829d410000c804160d079f006e65f0683a4930b0e2d4522d180c0005804320d72040260c0b8103461030483afd8385012a6, 0x4000020b3f9e07c4861818000b0086408b68b1b5f61f3f9e07c4861810000d05865409f0e1adf68d369196e7810810000d0124d2561018001a190583c084d3e2f9cc16703f40606, 0x3f878b6aa080001a010782c04fb0607cfe78b09647d5169830000b0c835f673012813e1c542e90e5d2c8c5acf50c030000b0c83404a04f870dafb398183ea85d21cba5918b59ea18, 0x683d409f080140f15479140e0007c520c452a840000d5027c206d354562805060001a0b012813ee07e810120a041adf66d0802000020403020080003420215516cb093080001a84, 0x20001a0b00a820e07091fcf0be1f01c000d0083c160c7da80086b0481cfe78b09647d516981000190a07c36ba888d00e000682c32fb5027c0e0403024281f0506d74737a8d00c00, 0x821200b1402800020b0786404031dafaa004321fc18fb6187c9cba728ac0c00068041e0b012801004490ee82be8e84808000682c32a04f831f6060201c12055bc596906388b81ceb, 0x7834049f50070074b4da7a4a3943a103e02000341e010586404a001d4076045f190247f02b0d4ac815b14acc05189006000082c320d078080c8b5000ea03b5f04aa3414f938f2ce, 0x808010198402000202d7c040000c020f1d8100003069f8060002009be020000c040d100100002068440600]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 746529 241568 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 340 44 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 241568 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 513456) = true := by decide
private def ptags_4 : List Nat := [0x5e47100056471000524710005e2710, 0x5e6710005a67100056671000526710, 0x56481000524810005e2810005aa710, 0x5a68100056681000526810005e4810, 0x56491000524910005e2910005e6810, 0x5a69100056691000526910005e4910, 0x5e9210005aa910005e8910005e6910, 0x5e2618005a2618005ab310005e9310, 0x526618005e46180056461800524618, 0x5e2818005a2818005e661800566618, 0x566818005e48180056481800524818, 0x5a2918005e8818005e6818005a6818, 0x5e49180056491800524918005e2918, 0x5e6918005a69180056691800526918, 0x5e9318005e9218005aa918005e8918, 0x524520005e2520005a2520005ab318, 0x56652000526520005e452000564520, 0x5e2720005a2720005e8520005e6520, 0x5a292000566720005e472000564720, 0x5e49200056492000524920005e2920, 0x5aa920005e6920005a692000566920, 0x5a2628005ab320005e9320005e9220, 0x5e46280056462800524628005e2628, 0x5e6628005a66280056662800526628, 0x524828005e2828005a2828005aa628, 0x5a682800566828005e482800564828, 0x5e9328005e9228005e8828005e6828, 0x524730005e2730005a2730005ab328, 0x56673000526730005e473000564730, 0x5e9230005e8730005e6730005a6730, 0x5e9338005e9238005ab330005e9330, 0x5ab340005e9340005e9240005ab338, 0x8906201005ab348005e9348005e9248, 0xb1062010a1062010990620109106201, 0x994620109146201089462010b906201, 0xb9462010b1462010a9462010a146201, 0xb4862010a44620109c4620109446201, 0xa18820109988201091882010b506201, 0xb5082010b4882010b9882010b188201, 0xa44a20109c4a2010944a2010bd88201, 0xbd4a2010b50a2010b48a2010ac4a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd4c2010b50c2010b48c2010ac4c201, 0xb48830109c883010ad2220109ca2201, 0x91ca3010bd883010bd483010b508301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd8a3010b50a30109c8a3010b9ca301, 0x9c8e3010a44e30109c4e3010944e301, 0x9ca23010bd4e3010b50e3010b48e301, 0xa20c40109a0c4010920c4010ad22301, 0xbd8c40109c8c4010ba0c4010b20c401, 0xbd904010bd504010ad104010b490401, 0xa24e50109a4e5010924e50108a4e501, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xbd8e5010bd4e5010ad0e5010b48e501, 0xb49250109c925010a45250109452501, 0x9ca25010bd925010bd525010b512501, 0x9a506010925060108a506010ad22501, 0xa4506010ba506010aa506010a250601, 0x94526010b5106010ad1060109c90601, 0xb49260109c926010a45260109c52601, 0x9ca26010bd926010bd526010b512601, 0xa25070109a50701092507010ad22601, 0x9c907010a4507010ba507010aa50701, 0x9c927010bd507010ad107010b490701, 0xbd527010b5127010ad127010b492701, 0x94528010ad2270109ca27010bd92701, 0xb5128010ad1280109c928010a452801, 0x9ca29010ad2280109ca28010bd52801, 0x240000000c000000040ad22901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xcc000000bc000000a400000094, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x1ac000001a4000001940000017c, 0x1d4000001cc000001c4000001b4, 0x334000002540000024c00000234, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x7ac000007940000078400000774, 0x8a40000089c00000894000007bc, 0x8ec000008dc000008c4000008b4, 0x9a400000994000009140000090c, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c]
private def c_4_0 : List Nat := [0x1884572fb045dc007ebadd902828a212ea0018b124e2e423a09a264d21000e97e5d9883114436ec00170e1d0fb39dd8011644a409a3f33375c8813637aea00095aa70008b4e10916, 0x39ddc01383e1cd73750aa2eed7600458d68548ab4851702b2a30a02cc66ec008b451e64d3c32aea003f5d41b7745bf2ec665c9ecf90a00ab422197d8040081414501a1245a455a66, 0x88024087765120f90a828015cb98180da5053582540a33102400fc74ce00376bc0543904571ec060c81dd800e97e5de708548ab43aae0787a1f134a09e20308a1409ecfbc001d0fb, 0x504615d190f251461f1f265a8008b4e02a1c57030eeb98180da464500fd94592e2a0f2f83b8022c1c02348c8d43e42890ca3b9bd50770045a700174bf2ec195685438ae0643e2683, 0x654155176bd2455a1e4a2ac3ed400328197967de800595c810df043e020ed0b4b92ef2008b4e9413b37ae4d86b6fdd8011641206284d651e6eb050045a7001829dd1691569922e1d, 0xbd0c62b7b8a056f17c6a0022cae45a455a648b87941184a28e321f1f266f8009c06470ad43030a25367dec00c4498f2f4009c20504390d45126311c8022d3800b5102820d4515c4d, 0x3510a8b2aa2520422a80122312aa0505142a801223156a2d0ad400c56f0ca2a94085140ba0d48ac32904b6ce7a190c2e12a80040a6791e2f0009c350381d56b5000d41cce002ae, 0x658022c488ab7a9a3f521b5b8e152aec8e3a08315934c3752afa001c14d808602df0008141452f6008b225204d1fdaee6d19d22adb749e5ba7b6f9f502e141b8d0ee544409adbcd1, 0x1d00206ce2591001167e3a6ef0d8ab4e14482237a9a3f521b5b8e15d91c742d62b26986ea50e8006c2ea912e652b1119c44003f1d37786815a70a600f2fa5a36175964352110cace, 0x14bdf020944d66cbd94cba552d9591001162a82da8d100936f7157e00af91428050743a000e9683a003f1963a602bd187c2b11488a4328e800fc74ddc783a3e1cd2e5622194588e, 0x2ab4669370082c749a220c589289acd8703c134a5d0c5950b07b2b89cca60bd40c15e6ee3e808e3020080183043ec0a067c3e801d2fc3c009f0bd974b57a008b4def6e97e434f079, 0x7e5dc22caba9e48800448541a7706329d2cf879e6ea510ca5c74000e0755a1c00459a80193da89a314480401166a155a201575e8636bb9deed96dba456dc14b7dcae171008022cd4, 0x26a267001570e95a190f144aabd74bf2ee1107b299f0f3c13d2c51000a4c88d5e8022c9e51464b03e4c95401169c2b95a1e8bc609a01220a51a95320c13ce08c9607c992880032e9, 0x2ccb1726f5e8022c4d44ce038ae28a0504bd06831950567aa2ed79288022c828bc6113380e2b95a1e2aaf422667dae410bd0020902899c0719505542aeec590f96178bd0045a2f18, 0x67c3c9e12004589a899c1466b379b4a2532a958715c0140a097a0d092b43c117dddc10a855ae4b06651048002b069f9f8820d45024ad57045f60803409862a0900113380e32a0aa8, 0x8c15474008b04ad4aebdc5402891d2b4321e8a0cd644f4b26ca81a10a4d1b172d460aa1a003a550f514a4d2a1f0d0022c0126a26701c571452629090e9d2fc5688432444b5dc220f, 0x8b04af76ab5804340974a60529346db08c485c82401160d04ad4aebdc54023a56b441814069de27147e20ca7104b824e6480242812008b5a95d7b8a85c3d14280512c2149a362e5a, 0x45628860ba0c24a40d191d2fc880156a6d2ea958e10148022c868ac5106dd700f8dab502bf20e0e03b1d32750d0022c3f359b1c81200458256abd8243889483447ede4f1ac1200, 0x37926065400024023428ad47646628a856f36f9e4ec6481bb8e854000e04cf32880062207811800894d08c88008b004123b1a136f7148a8e106534305c52de5b3847e05522d4da29, 0x2f8014ad60f1b948a97c178ea002c17df05f0045a6f14784547083103d26b36491614ad6039b97c7300004122b0e0a476344d1108cc51533ca2925a8156cbf2a209f80b322594cd2, 0x3b01cdadc080022c09008d038294d110e6319acde6d2894caa567579898f25f74930160e4ea99f61e961bc0ea46e1b4e6008b0c4705f260613a750045a6b379b3d0bea56b1d40ebe, 0x4123b1a0415c9343a34637b8a45470174621886010045a6e01048d038294d1108d359b1502059303e020008b02402340e0a5344428919242b3997d057b263cda09d08079f6a4, 0x6b998249e72394d24536b1cbcf656051bae0148c03688230022c4c148022c48080022d3b050028b5304829d6fe3782401629c828c69005002c5459388050eb04800120193da86201, 0x3d38d44a363948809c290022d2c854acf72a85930e2aa2c07d1e51004a2524c00005d67e04918380d572815a9e08999ae087d85dece22d9952c4020b388c0000826740a453ad3410, 0x31a2d45631f264b0a85359042932a0022ceb04ab4221c57079ae087d85dece229298b6a21f18532520045812ae56bec2ee27b35c3c5124148b6a21f1619852000255cad0f2595458, 0x573f8df3b9d166bb548bd56bd18ab55eb159ad56cbead0f020ab0a329ece41785a59f64a2483d9e4900005c5113299400012fd70be0002035fc5f0045802eb048701aae56878a466, 0x82494a86407112901f958cce4349818e490045802097f12494a80e22520481fcee7448001e4f0f8250022c017f024df2c9dd767459b4cad216895132bd6724d9492008b004121c, 0x4581a5444a407e4800458020924124aa1c06ab95a1e2b165ae6f044b2152b394a9544c2c07d1e0d0045802099d27a766637b5cac008b12112901f999c869301158e5500458907e, 0x2529d50ec0b0a1d0c4170ac0046068acfc0104920de4a543a5d828620b84cfb53858900024c28f64800005d67e23150909a158fdae10249f0f70a23001fe285fb107849004587e3f, 0x32800763c620ec0116a397c0116a4158004a76154000115bf88c0d049be58202413092540045a54490045a564800118027e15b5cb263253b0560023034567e00824907c3b3f0926f, 0x221ca0891099cc000115bf88c0d049528d492a958be6508129d2a80e1f0f6661329df01622411221333000020923129500d622484616534102666000eccabf3e194010a5f1ec78bf, 0x620b0263d3e8a80046068041254a3524aa562f8ecccb662929501c7c8ace67a12bbd88b5310a8d85e71a9622a40d8a8000115bf88c0d049528d492a958be6508129d2a80e29df016, 0x7caa0169e5316cc8e5058008c0d00824a84a8caa0540b5308d222b2b0a801168c15801168b8ac0001049508c4a540728c2b7f5241a5574958be3b62994202a3b29df016221c9d091, 0x143f838f9392d0b85b52030a8c0820982ca706000160123034122a45082c963143f8f8768129c0c54001181a01048a914202502d90f94f2990a5b20394800023034020915228404a, 0x5a8a4c05e4eb89481b008008c0d00824548a1012816e99d02ac963143f820a80e3e48013063e1e07a131d9e8b514980bc9d71290360c001181a01048a914202502dd2a82004ec963, 0x4f8fc1800a2929501c4802c4c0c00515501c5224026147938862346202c0001049181a2a9d228142b10590ac4a8dd8d50f98e8a0391f7f480200b74b20182390be09c7a131d9e0f4, 0x749a82c00728fd12441e2d16c020d8016a6c72c647e44620acac180000494f90639df40d38addb625302d4180000b9df4720680094f93d515501c09bc9ea294c830c0b5698983089, 0x54071480b7ca9df0060c354280c0051494a80e3e418a77c05920a40c04c16e90d839d00b000e02ee20d80002fa069c5b61800031f14553929501c2e060366c0934db0891c058e4fe, 0x53be00a5c038140007031c51cb41101c00b785b68446c092e9123c1eb080e184e81c01162386000013a1816ed512a300ada358497489118cdce160002c94f9061d8e8db060028a4a, 0x650715c0b0881a00fb0185daa060000423120318daae50a05cd86b6f8180001a2aa14e0b2e9a541123182c014553aa2949f4618c494b4982c003f093940e00a292950f90e02c1816, 0xb94c708603000f61085818014502818189a5206c0a000086df4036d840f70b0d80028e20b2062a1b004589a16000715c0c06000020c7d05428e20600008036d830000102d140e9a, 0x153e0465b392d054003b1784cb515000034503241721c0801150fa851282a14041f1eca7859d00c00a2818281b6b84014659d0ae3256030002c818a86c00017d00c0cd70b5ee2915, 0x74b104c3853ba01c46000145415231180005a2d2838a8253d880a72f1e93e8c663dc482949b9a9b4c23000800820000801175b282c190ac50800000c01f6040cb5c80004d22494f9, 0x38329f87f17c4926281780002fa01b9c0b454d11094a87c808b6472685c70a7461788e0000c39bf144219e064d00005fb0641439be67238000d450a119aeb90aa04689a8a92862a8, 0xa2dac0b4aa65b29b4e9d53c73509ed4681522316e8744238022d41230022d3c1c8028a2a08028cb3a15c64ac2f000040a06233e85e2a020180001233e9ce06a2b5d72470e0e5504a, 0x168a06572a4389017b5c4a1618a6876c511b104c387c3a1085b162d206710300002231a39c4600008168a0657071202f6baa6f715238ed8a256208866e7128004a367889400e6, 0x133c98831178000b451787054361b0000c9a25171f2b4388d98831238d80145252a00a261c29dd04d0704dd2360051694a8bd12a9628650bc000103514381554129940b088661c25, 0x253ac16118918d406c35b901600008940d451b3ad342f0e4481611178000225030168a4a5407054fe17c48aa7f1b000c628450bc00254d2245e231280002254d129122f1b39df013, 0x922b1ed250a499f42f000068a06058fc24a00e0144aac7cbd85e1453a7df445012196c241780002ac7b0502f0e17800023f12b90845b6309400452f31c4a000081a8a2517a2438a8, 0x1f8480a16bdb780a000082e8a061fce81410092800afe17929f225349fdc8e92e04dce05000041745030fe740a083fa948aa58acad1b8ec7e4012500700a2f34b9085219131a465b, 0x532a1405a178005656158028a0553244881c5424c4225005140aa656818161225171508b0e110260000a69941131c482400a28154c9e2e1ad34a00e02c003f0905af6de030000c0b, 0x292a094210045a6e21005140aa65684c2d7b8abc894368c8ad22211d3143833114515817098002616bdbca8a0553279bc5a1b0002605a2894571917871209a18deef013005140a9e, 0x17828382205a6888d7390a9421e4a2744e18808140022a288457199d0280a9e0984084d7110028a2115c66740aa552e371d8fc800a8590888001302d1443359b0947ed708195201c, 0x768b4420002825ae6f4d02c18409d2293e3936cf5c73e148c198b83704c0001048715ceb6bab4a411040793cfb0bb89ec5b76aa8f40b005140a0500006940556a982621a58ae333a, 0x128022d68098000a016b824de9a0e2b8164006011f4147b04c42cc7b860442980ae1b3738a96d8c412721c4a27ba03000921d8f56425004587c2200014026e309ea02b86c87cb692, 0x12d96af58acd68540b1022438ae16ab4101e851c954580faf01600025705a0002824195d054ea584824932bd6909d9ecb54aa896af58acd6854d74d02c095c058022d5b150022d56, 0x600018080400002080a811f4080001403380e2b55c080f065f61107b299e0d3782a153a391458cea2782000054d224de6510030000504b5c180aaa576593a245a492132657aab67, 0x744e6132040000a0b042e4189a118818838133a05c3b628b206cf1e95c96d058b4cd0435d844012f98ccc1e000582173380e031940d188a2cd6506001263b068000b380e08c417a, 0x880016089c830380e0001416080e830b2120680272a0361adc80c00014109a4496441394502c000505821720c4d08c412745131223b620349334628987048744b0592d9703c2297, 0x40a0e0416594120698e2469460f0ff13400d620291bacc3a000283810596518ec211b15945766afc6abb1c8f044000505820c762b2d843893b3044575f8d576391e090022d60, 0x7020b2ca31c48ff1340034d28cb12b4161c57049a6df0a055ec044b9e848ef02000020504038b2f66518ec41126124912c090362469460f0ff13162c95a0b2b92d98b7840840804, 0x9a0c808000283810596518ec41126124912c0e8101618110a5ac0400014020e041659463b10449849244b0240d891a5183c3fc4c58b2402b4161c573319a6e20c056e03058000a01, 0xaecb274481f888924caf05852e30400008100c020161614c24100002cfad53a9e8e4160002060203f11370100002804100d07165941231d8a24ad3f8449849244b25b2e0203e1b0c, 0x8a0d0a01b42b1828159a2901e5b972b25a2024130920e0002808100680008050554ebb2c9d1207f692484c995e0b59eca0d718c17820143ac140004014c458648340005020201553, 0x8101a0a074e416166b9080e0c6316c385c560095a9b0f00800080503408010702c2cd7213180e5b9c830385c563d99afe0a3ea1c02019fd0102010001a04008280a3f6bae42d6a, 0x280a02075101f399d02c73429e91a7e0200034080104014140e1fb5d7216b55ce2834282c268cd07cba5a4824932e827078001a040122c063f6bae42c348a03801394f00c0008, 0x6bae50416298e22a860c85c1cac11881880e00034040400b5ca6b91c2183216414542ea4b52b81c5073868b60e000101a0200b5ca6b91c2183216414542ea4b52b98caf2d8d0340e, 0x28058c010000c080e2101400020780c0600078080400068280a0400ce6740b1c85a7ad79f81c8d42a21098c5c2d8080400050141a027b20e12f737008000e020fc1e00068100405, 0x1c0203012b00200028083c020001004ad010000a080126c0a00018103803000101204000380806020001c0f0600c00010700cb8010000406072d81c000e0201c0e00]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 746529 513456 autsM_0 autsA_0 autsB_4 specs_4 [] 9 9 511 63 308 45 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 513456 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_0 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 580256) = true := by decide
private def ptags_5 : List Nat := [0x5a471000564710005e27101006618b, 0x5aa71000568710005a671000526710, 0x5a481000564810005e2810005ea710, 0x5aa81000568810005a681000526810, 0x5a491000564910005e2910005ea810, 0x5aa91000568910005a691000526910, 0x564618005e2618005ab210005ea910, 0x568618005a661800526618005a4618, 0x564818005e2818005ea618005aa618, 0x568818005a681800526818005a4818, 0x564918005e2918005ea818005aa818, 0x568918005a691800526918005a4918, 0x5e2520005ab218005ea918005aa918, 0x5a652000526520005a452000564520, 0x5e2720005ea520005aa52000568520, 0x5a672000526720005a472000564720, 0x5e2920005ea720005aa72000568720, 0x5a692000526920005a492000564920, 0x5ab220005ea920005aa92000568920, 0x5a66280052662800564628005e2628, 0x5e2828005ea628005aa62800568628, 0x5a682800526828005a482800564828, 0x5ab228005ea828005aa82800568828, 0x5a673000526730005a4730005e2730, 0x5ab230005ea730005aa73000568730, 0x8906201005ab248005ab240005ab238, 0xb9062010b1062010a9062010a106201, 0xb1462010a9462010a14620108946201, 0xb4462010ac46201094462010b946201, 0xb1882010a9882010a18820109188201, 0xbcc82010acc82010bc882010b988201, 0xbc8a2010b44a2010ac4a2010bd88201, 0xac4c2010944c2010bd8a2010bcca201, 0xa4a220109ca22010accc2010b44c201, 0xbd242010bce42010b5222010ace2201, 0xbcc83010bc883010a4883010bda8201, 0xa9ca3010a1ca301099ca3010bd88301, 0xbc8a3010a48a3010b9ca3010b1ca301, 0x9c8e3010ac4e3010bd8a3010b50a301, 0xbd8e3010b50e3010acce3010a48e301, 0xb5223010ace23010a4a230109ca2301, 0x920c4010bda83010bd243010bce4301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd8c4010accc4010bc8c4010a48c401, 0xbd904010b5104010acd04010bc90401, 0x924e5010bda84010bd244010bce4401, 0xb24e5010aa4e5010a24e50109a4e501, 0xb50e5010bcce5010acce5010ba4e501, 0xacd25010a4925010b4525010bd8e501, 0xa4a25010bd925010b5125010bcd2501, 0xbda85010bd245010bce45010b522501, 0xaa506010a25060109a5060109250601, 0xa4906010ac506010ba506010b250601, 0xbd906010bd106010b5106010acd0601, 0xacd26010bc926010a4926010ac52601, 0xa4a26010bd926010bd126010b512601, 0xbd246010bce46010b5226010ace2601, 0xaa507010a250701092507010bda8601, 0x9c907010ac507010ba507010b250701, 0xb5107010acd07010bc907010a490701, 0xa4927010b4527010ac527010bd90701, 0xbd127010b5127010bcd27010acd2701, 0xb5227010ace27010a4a270109ca2701, 0xa4528010bda87010bd247010bce4701, 0xb5128010a4928010b4528010ac52801, 0xbd248010bce48010b5228010a4a2801, 0xace29010a4a290109ca29010bda8801, 0xbda89010bd249010bce49010b522901, 0x34000000240000000c00000004, 0x11400000064000000540000003c, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x334000001d4000001cc000001b4, 0x5740000056c0000056400000554, 0x674000006640000059c00000594, 0xab400000994000007740000067c, 0xbb400000aec00000adc00000ac4, 0xd1400000cfc00000cec00000cd4, 0xd7c00000d6400000d4400000d2c, 0xf0c00000ef400000dd400000d84, 0xf6400000f4c00000f3400000f1c, 0xfa400000f9c00000f84]
private def c_5_0 : List Nat := [0x631d40021112469000344348924539a8de516317074cb5814e4800102984432563a054a7002994e335300248945d884403253c90005228b1a4800341123012159b2220088c90d068, 0x2c8a18ca62d0e854b4a480064451623d5a00341961a4492374ea5e02369c8ad1088a90701f1491ebb161d400da67b74d46f29318b239742b48aad00374bce43a8f96f48351bc7252, 0x22d2d084d582b8bc5e001a0892e09134f34b002d96e3ea5000d0753b9961a446eb3cbcda72382926f5a3a08ab61cb18b8c86593692002cb18b43a2e2d1965b5a000d10d222b5a0bb, 0x3c240814d000191aef82036980007019de8d00229100402001148d97cd27c0205049d48a000a207043352c00688691294753b8e58c5e682d0b5042f000d077220e8b8b71cb2186cb, 0x2b1bd3c27359c07456002b570e62b1c066274e158006886910ca753bd26945e4a2ec64ad362982489a5812994d06b9e094e02af8b037382404e5e0030d8d038215a9c0077b54c01e, 0x3443488325309920924e15c66c6488e0ae00343a0bd0d22228ac7506bd174ef5c0c95a775949080dd48884ac00351bc8a395b2e0000d02bbcea0034229d10d2233dcf0492014eeef, 0x1315924fe7a2c970a64e8ac66a413000c42031b9570003bb415ab20015cee61313752400211056e57001a8de425b90472ba2b001d05e2b0191b4c77c10ae6a37a784c6e348e44c00, 0x37ad04c005a410b4c61cad96e4c5a000d10d2224a962867c124866149de10ad152ecb45b4d2b400a615a89483349000d0262f43488564939c50a64e8ac66a42f000d10d88a24bc44, 0x3309212981533001086a0a8389866000aa4e6a31800cc659716c002d94d58b40017872b16432cb6ac2694e5c8458800bc392a8d4b8b16616d62005b2dc985e001a21a44131795a6a, 0x44b08ee4b860551404033f5f23c61000d0b16417184345b164a2c66100162b42c94590c800320b6536bb2000a965b30726a64000d0b6640d16800589dcd4b45b164a2c6662c400cc, 0x112599600379dd965e24aecca422bbf9f49088a4908282ebb558b0120a94a911707db89000366185d23ab054a6480b9200034110973e5dc31126521855fa8a0332c0068132c4893e, 0x74430ca620ab451488060181cec6a001a86a2492cbcd7000c860a66a0004cc237a41973e44b5064305330800bb86194c41568a28cc06073b1a80037c45247e1808176625c389ca4d, 0x9f43112150b229840013309aed06a09800686a3084ce832989a20c22398d45e210e560b629b5000624908170e5298892ce6004fa18890aa29100607031d80c003084c6f65cf912d4, 0xd8a80aac7f10c5e0034340ee0c222c4debb4915c50e748000d0266bb08880c68241620c001a04cd761111960c58ba01800061a996e606000d06232b5c84ab06110aeb07f18c1800, 0x542242c35231c0d47810a40006806098eed04842e7cd9862242c8a17ac476b62cb9e000535bc878964e0a8467317802130833270006521bf4d6000b228debb32908d62f16a854a9c, 0x31a589b253f284006874195fcfa5c18c78a64927559011988d48a1001a05e0c13240debb3298942285308854d872ab0cc61773e878900033dce6150800d0b164110aa5c2742e7d0c, 0x299386aae2b000d10b220c94eda3213838e54c14d2000340304c2f33c2c885673158000c17a41d06250ae0a2615d0bc00e27294cc6961106e30735c0005e9074188dea130b89ca22, 0x379cc722b5b30d225c1ab251e4d582b83a0c000c8629149000d00c130bccf0b88910ac6f3f0c8629248881b4640e389ca8f26a6930362b000d00c130bccf0b22159206a2f0e56cc3, 0x1914b61cc398a67638e8f06067034b0b32c0016ce82cb9d521528b15b84f2b00018b12f0e56c26683a0a662212c05e0024c3e206713000d026060bccf0b22444ac77421789492, 0x3c000d02f3b830a634929b65889968f0ac042c1fc0c7802001ec150b440f0002e14968e52896000fd7f0180a8a2b000d00c178ed7ab6218f072fb97a240c8a02958b01587c40ce2f, 0x5837ccf0e879202a7b240005e6a3b9897051308812670001a05e6a3b83008bd5b0f0a32f449e00c8a02be8ca7011298fee82cb218c04000c21f10339fc0058729c04270003edf265, 0x448542c8a38000d00c021bcfe262f1a45f0e878551325978f068bd178005845470bc000c179dcd404589c1d07f53088dc5172b90c804001a8fe773712042524c9b80077351fd4c22, 0x690a9a06272b7cc2fe7d274781c582b9b64630000086f061fd4c2f3b888e0df311e042644cb8cc0505f0bc00223238dc86027af8f00006010de7f530bcee226919c630e87a904734, 0x378bcc0705d994ee7821a58ac3444cacf0003b810de2f301c176652b9b1fcfa01175087800089a02815270e000020bd7665378314c60111dda02a7510caefa2ecb90860001a14c65, 0x6e1580004378bd766038188ca567ebf90c5f2b000082f5d9bcc070311dc846572ac0866b2b3f8be8635800c420729880060020bd7665379c0f06231881c4962b135132b38000d004, 0x30086f17aecc07069189a02415010006b021bcc02f5d9c0c4d0141dc846506159bca920bf9da43122454a2e0fb704800021bcc02f5d9c0c4d0141dc84562195d22e719a945c1e, 0x1a1382a020b886961a494fc2e00270545e20b9de06614bb52a911ead48e38620b8007702091a0b11d90d82b62d0e872595989000242f12c76435e8900049208e57424004b9080c, 0x5e92da02e1510c48003401086ea7fbc48841334f8d307448348600929f884002197882fc2eab054d0190987a003b8105e7f1812cbc417ba48942f001dda0284e0a85cb12d90d2c2f, 0x23f25efb4481514883b17c1c160a42a1c4407001d22f073541c0074af0b42f001a04877021bc84bb1a12cfebd130f0d2fc97bed120517000d00c3b810486f17a987aff209788434, 0x39ab8561d4783000770717962d02489872b606011d2672542d86ab49444b83539a55922b26a3d5c1d0a000d077020b876b61c83878c15e8e896d02c969660e001a05c771dad87224, 0x7b8cd4a276abbcbe1f6e85000770717848b11cb404c495d050185c1d30cceb222c356b111f9cdde9e1589d220c001dc1c5e58b4092261cad818044aaf19231339289b0b61ac22235, 0x10395c44d31a582800062c4de21148394c20143581c00110a9580e00010ee2407031761425075780c00179764925131eeb51f8e17c1d0009018bb379dc1c5e130c8920449245d2ad, 0x22f12a4a189a85e00022f12a6f5d8c45c00022541824132e0426435390bc6320bfc4c0006010a26160098006806010de42108cc282256394c2207e28a242389c5e29158b09000a6, 0x16299b43013000180e131a962511024cc2e8539b85e0017394a2204b8b8002229a605c00291787439582d8a6260003008955e0384c2e7419c622f352dc72495b30ca64e1aab81c00, 0x3097d7c1c00098846f0703008225308028213252140e03193576306d0b11e981b05000225308028e25d934fe306e99d24da0e23d30360a0001c0c58948b826350b8382f5c395d022, 0x131bc281c728801c2430a7c1c000a2b04c6f06071ca20530a9600e022ed4e2c0eb7c90a44508c5f344483800670b4385e0072ba062df538b00014131bc1c0c02084c8e471880a09f, 0x8599c4800341104c0037870180412084c8957238cc2502faf84800071083a6f0e031ca205318576326faf5a4310a0a948eb1189000681a074000e023fdf8140e000d03c0a0001804, 0x2c2557833108c45ce82715452cd542ac8c2100090182229a98402c740a18ccc140001c240614c44960a298087f1809920f3338b0000e06010de420e89044a64b18c28bb3f8c04cf3, 0x45068040200231100201000192f0100801349f02824ea06000080c0e0901c615c190a4e42998d820400090380e06084d43b5b14472a93b164eae84492e5ebd0a0380024070300828, 0x8ba032178843cce0e0001014e80883d380c0001032178843cce0a00010140704824000406195f4fe0498c287904800d0fc7f824c63c3c830008a0d23110099a4f81412750280004, 0x964b443294a2ec24a6101fc4826950a000e2701904800344a0420092cd27d110e2f5d4540e000052f97050ba0e0e000040906038d8530906400044a2ec2e328843cce12000115879, 0x83414cc3300008081785c34ce31001a23830001a2362f000905ce5721905c0004888369b170016c51140003228298a4581900395c864160003a5328961922900008121c0c8764c6d, 0x10120e061b0449429ad8a2240dc6034874001868e87785c1ae706800080907030d8224a14d6c5107b186800010103209061c42428120b8382c0d9b6331a178c23d1f900c5d00f, 0xc4087800020241871090a01ec61e000d1441d800d1391a800d13711000d14107000120c071b0449429ad8a2240d835365d06800120e061b0449429bfdfc0d3ea087c5c5ab28700d, 0x8c9b6342f1847a3f209ad0243360748845429c50c6a3b9d51677469e0f104742917101239ed1c4a2d68838000404830e212140905d3e1606cdb198d0bc611e8fc803487400f1d08d, 0x142d81ae8078d152cf650dcf8050abd41c00048341c1d929b659269688429291109a542414a5024205303400047c3a82ee85d96c4400068241871090a0482e0a3fd7a269f4fc581b, 0x383428ff7f1941c00020080efc7d1941a00010241819388485024170b0660d2e8997a0900008081904830e212140701a0e0bb3c1e7543a04f81a3ea08700d00010041904830e212, 0x8d0c05e0c00024040407065a00f4e2ec3a5b792f428140000812040cb401e9c08871765b38af454144d8766023934c666200e800d13210000d1270e80004040bc421e670c8000404, 0x9f0c5a0d907a7022793606e326d8d0bc611d8f47e4106829981c000a030180002008122618b401e0c83414cc0c00010120207030282618aeda00f4e16ce2f26c87240238fc64db1e, 0x928cda1b4e15416544006c00040103012070a2a8bc395b1509b0970878bea47789c360004810180e014d20d053334154d30b828325e739e4d82b209b4244d5b0e4280004808080c, 0x369c8a8805e955280706bc0ba0870a0d0a7400804000907008080c0a44436d04e19816113d1b0542b3695100554a01de0083ea086c1b000301c020244428170539d9e793601c642b, 0x70c60e8850f834000202030280184044d8238c1b4a8077699406f03d200207d410d8060004810040c00b4154170540cf44505800180202024281b0cb41386605844f26c1508e30a3, 0x4830080200c20281968044f26c1508e30a3369517a035da6cba0d0d22d001b2e0158ef50b06c000c0480808e76800d761400c20226c11c60da5445a002a5c7aa0820067806c0009, 0x2e019040600038180901010030805844d81b88a1c2015033702e1882018000e0200828018406e222b369500610092d82a1602819e0060000808f55c85c9ecf0b00004150b4102a00, 0x810040f018001202020040c036805c270300800080c0103812060d06e220184044066c3e848562a2dad8e8a341170b43a650e15e1f27b5806000203004018402c220336048b680, 0x9800260e0846826000803a3213000401c6d078001e0e88838000304aa812000884146110002c1e0619044000b07838561000018320f00028186c058000c0205028000304b400c00, 0x58481000010100a0a0301c10f7038000c040105c0c000281808180500020110483c260c0a028047d069309b1d5aa08ba3840afc0a407f814000a061e428000983c60130004c1e2f, 0x80081974010001c060400808ea01000101c87020000a040d010000804828720800024185e050000e02]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 666115 580256 autsM_0 autsA_2 autsB_5 specs_5 [] 9 9 511 63 285 53 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 580256 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_2 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 580256) = true := by decide
private def ptags_6 : List Nat := [0x526710005a471000564710005e2710, 0x5ea710005aa71000568710005a6710, 0x5a681000526810005a481000564810, 0x564910005ea810005aa81000568810, 0x568910005a691000526910005a4910, 0x5e2618005ab210005ea910005aa910, 0x5a661800526618005a461800564618, 0x5e2818005ea618005aa61800568618, 0x5a681800526818005a481800564818, 0x5e2918005ea818005aa81800568818, 0x5a691800526918005a491800564918, 0x5ab218005ea918005aa91800568918, 0x526520005a452000564520005e2520, 0x5ea520005aa52000568520005a6520, 0x5a672000526720005a4720005e2720, 0x5e2920005ea720005aa72000568720, 0x5aa920005689200052692000564920, 0x564628005e2628005ab220005ea920, 0x568628005a662800526628005a4628, 0x564828005e2828005ea628005aa628, 0x5ea828005aa82800568828005a4828, 0x5a6730005a4730005e2730005ab228, 0x5ab238005ab230005ea73000568730, 0x910620108906201005ab248005ab240, 0xb9062010b1062010a9062010a106201, 0xb9462010a9462010a14620108946201, 0xac462010a44620109c4620109446201, 0x9188201089882010bc862010b446201, 0xb9882010b1882010a9882010a188201, 0xbcc82010bc882010ac482010a448201, 0xac4a2010a44a2010944a2010bd88201, 0xbd8a2010bcca2010bc8a2010b44a201, 0xac4c2010a44c20109c4c2010944c201, 0xace22010a4a220109ca22010b44c201, 0xbd883010bcc83010bc883010b522201, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd0a3010bcca3010bc8a3010b9ca301, 0xacce3010b44e3010ac4e3010bd8a301, 0xb5223010ace23010a4a230109ca2301, 0xa20c4010bda83010bd243010bce4301, 0xbc8c4010ba0c4010b20c4010aa0c401, 0xb5104010acd04010bc904010a490401, 0x8a4e5010bda84010bd244010bce4401, 0xba4e5010b24e5010aa4e50109a4e501, 0xac525010bd8e5010bcce5010acce501, 0xacd25010bc925010a4925010b452501, 0xb5225010a4a25010bd925010b512501, 0x8a506010bda85010bd245010bce4501, 0xaa506010a25060109a5060109250601, 0xb5106010acd06010ba506010b250601, 0xbcd26010acd26010b45260109c52601, 0xa4a260109ca26010bd926010b512601, 0xbda86010bd246010b5226010ace2601, 0xaa507010a2507010925070108a50701, 0xb5107010acd07010ac507010b250701, 0xacd270109c927010ac527010bd90701, 0xace27010a4a270109ca27010b512701, 0xbda87010bd247010bce47010b522701, 0x9ca28010b5128010a4928010b452801, 0xbce48010b5228010ace28010a4a2801, 0xa4a290109ca29010bda88010bd24801, 0xbd249010bce49010b5229010ace2901, 0x240000000c000000040bda8901, 0x64000000540000003c00000034, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x33400000204000001f4000001dc, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x61c00000604000005fc000005ec, 0x7740000067c000006740000062c, 0x8c4000008b4000008a400000894, 0x9140000090c000008ec000008dc, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xa6c00000a5c00000a5400000a44, 0xadc00000acc00000abc00000ab4, 0xbc400000bb400000b0400000af4, 0xcec00000ce400000cd400000bcc, 0xd2c00000d1400000d0c00000cfc, 0xd8400000d7c00000d6400000d44, 0xef400000dec00000de400000dd4, 0xf1400000f0c00000f0400000efc, 0xf4c00000f3c00000f3400000f1c, 0xf7c00000f7400000f6400000f54, 0xfa400000f9c00000f8c00000f84]
private def c_6_0 : List Nat := [0x1d00008e3728e80a732c15d9e3a001b12c0671b94b89600595daefb3174daeeb40913769000c1329ab3bb9d85d12bbed00005891df6700031dcec2ed98000b773b01a6c108953565, 0x25a0f094b8020d088525800652f8c6d30281c120a40580e60d08854321c961d391c43f30170e4e54b878b2d21d0000ce372970c0004b194bf0281c120b06020e9ca05368c0c110, 0x82414623a85a587297852cad4c967dac96bf1d001a0cf255ac016a852ca10c92b92d66c900325a2122dbd90a1364801948509bd5e65eb50021004740150a582bb3e140073b980908, 0x180ee1648002e4b4e16d2cb20a0a5f29b0b06ceec3208354296003101a0e75b64240503b8164002d979880d098441cf22783cfc49480140ee04b000381a4c92c01693297e0503, 0xead2652da11a24b3685cd2965905426c406839e44f079f8ae496fa40b04b0015c92902b8002e9c59051f2163b9905e9b0db0c1aa1233251f0a192c8004555a30862f5b23c6d0a, 0x314180e6136024c96f80028157cb242c8f3a120984e5f33c001968a5988290aac9640006839e40f139912c00362103a570012d02d06795d386d0d85d36840e92c001c4da646057, 0x30836d18537d1cc4250341cad6e014940085238944c5c37c001209b258ad807344004b42b48749c2b85cd2815926c36d167b0964006f84d840b06429b80503b81840002019c10a, 0x69864004f23a8cae0034c40960025b49644a3615c609a25001644b42b48741734a04609b250502acf7cb258a1647838eea120918648e250011c385590c6cb6470016ebe228d9568e, 0x488dc6a565ea4da81b590b4524462830a2c7750956400622b970251e849aeb2002312a912315952a41a9257aad0026988251089de29a000b4522f7c26800190f9588e91470003a19, 0x6c0341ceb03802149603ba0ac083a01c010a6c3801a0e02b712c004b239889a0a0a4c8f80b2380065b48e894572fc0a070482a5e170c8712e0c6c18270da8e39269184654aa95a95, 0x2c8cb691d128ae5f8140e09054bc2e190e25c19386d0ba380e140aa59f2c90b23cfc55482fc0a0e50b6c980b61a38000d073ac1c000b8502af9648591e773f0c92c000384826c9, 0x103800bd5f1f8691189c48fc0007051f2163a200ad080aa3caabd5f1f8691189c482a0054aa8683400018b8e10a80028170aa59f2c9070591ea13a1f8ac5559afc0a4c6db0c160e, 0x82416d23a254192f0b864389657592380e07000380e336c2b81a7707bc9e22203801007e2a9dc00060a95810741980210e82e05400300a0382a2a7c058f2744015a107e2a8cd1e77, 0x3c0016a7d089e000173b9e4e8783f11cee003fa006a7e000cc74a32b129b0060139cee0006825e24a0003c66d80101810e71d00020140b3e06600432202e82428701c003297e0503, 0x32c9df5558c58233628d58e532a964b65d2f3c218f27a409f96a7d2f04dea7800124aaca5a178fc004321ec4f37a048f2008b195f52693c62331a8e4763f64904c0f0492ab29685e, 0x4321cf2803480100f62f0a9ea6d09a0000127a8a4286c400028755349a40155603561e5f32c0a070d824260b073f001fb29379fac47fafd84de007dbf0fe0095b02bf2a3f0022d26, 0x8140e090503a210c6a0b9b41d064b9dc623958102a90b1155ebd59ae5680e003c1bcbf5fabd868d58b158e907ea4d2e994da753cd36488540f26d110a9d2220004414e93c802c469, 0x80cde8f8320a066000682494ed1d080c8090021910077d03844398b9822cd818834124a768e840683480044d857034124a769504091110000c02738880014083d1f04007000be65, 0x3d000f4874302ddcec06940f880003fa94ff801f800f278974f2000a1bc80f67a178ee007c3e4bc6f00018c0151c9a4000744218d209198001233111a812006c310105a3a1a80014, 0x3e3b81a1100144147d080022d179048404173e220aabc040455e020005c0605913987256522a890363902001168b9f512553e0415c020339c7256041d00400431e900ed77946cc7d, 0x99c988f71b1155402003e8ff44a2d1a8f493f1ea2d178c466371d8f4824202083bc22173e154a0bc77021b29009bdc50403e8c8c4304ea7846080022954301b188fa003ea24aa0b, 0x8b81872150400066077d0241c221cc5e7a608b4f9b03101128403a3402000fa3fd128b46a3d24fc7a8b45e31198dc763d209080810c16b3b1db2505846487b0bd9807233e364a448, 0x3001b06a030540c000a1bc2c64143d9e85e0480066077d1a4ee086c020003303be81a7907821da20340c4a9165745c0c390a820000d3c83c103303be8baef101b8d021189522c8f, 0x5d838000603be8fefd421f09c0e000200c4f2a1f01a000401c1220048000c3303be8fea33c86016fd781f0a0525d824003303d540554040006607040240c0d3c83ce8640c0828b44, 0x5fa54987d39118420008b5d8614462ac2c2c7594c4cbf310d82c004ea60601600164e43d552ac8c1400040ce254fa786011001497cbf2a8400008030cc1aa33c82de00e2b9f0a450, 0x231c8b4480ea7d3c3025001a6d42d92000a91a0d57e3a0004442a0160d86ebf108002262390892a260f320580029935902200045aec302051c0ae0b0842c00109546ebe391304200, 0x4f0b44c00462ac9a2e1310dd6430008518ab2693c42000b04894160012918ab2693cce26181a1449d658709400130794468000d97cbf2a93c0062390983ca226801222133ab9703a, 0x2a0d97e43001c8581d16000ce264fa7860260019c1cae1f858e4480e898003f2d180e416001bc5a0e000186609070442c213390c4c9f16b5d86040a07562721d11812001709860eb, 0x20098549f4a90cc42c150009e4321801222608934c43f27b9008d7093dc6492218a9742a0014c6ea821800aa501910c6400182792455280b064432680086525f95070a621801e2a5, 0x39138904c5e2ecaa0d000180efa048a8620d3e1e4a4bc5d9541200048200c3303be8fe2a101e41610781f0ce5d7e8618c4017d495d531cc21ba5c1500012061981df491088e67b3e, 0x2980040186314800077d1fdfa09030cc8152a98e48618283618815241642a0017914c450000e462912180010077d45a2e39152c081548d558f159af56eba2c0045a3318150006238, 0x1ccca7b339f4d26b369bce272522c059b0e43781024e372bdc0a5e5d155253c14cecc4411b9c0ba0d0018ce61a2e80160531fb61c86f02049caf766178b0ce2c000c472241303a94, 0x230dd54bc1b0b000bc5d9544c0058054c46727aa956460b000240e6c310b4480e854009f4f0c02400040180efa3f834f8fd1885560521c8981a00048200c3303be8fe0d163f42ab0, 0x180efa3fbf5087c13131a0d22d8dc000d040180efa3f858405251bf5087c0f8b0c4160003412080301df47f0b0d9fa570b0001a063e0b0c47209138901d1b0004c2c1b2ac5800, 0x3914c00363114c401f5194c00364894cac5a6c39008587294c000502188242d6b82d4e3c461cc3c580013d54ab230d800370b0340c077d458f917130b054728d13050481b1592226, 0x1007d463e0019ce4c4178485a2e1235dc20b638f918304e87036cd058008c3e54b6c783e000104846550e87ab112000088c558c07a9d6d890480005891d624000b8888c170006c53, 0x1c6606040241a161b898ae533382c7c910907490562d361c82402161ca0400049221d24169b02d72110b646122a5ca3c12001ec28092303a1e6696c0091090b83ad8241688800, 0x7ebf8aeff013560007000110e890ba20ce060f9203a6b1f55405540300008874485cce7c440483a71419208e912b169c8d8028b5cac31daa51623539108c06460780c000e8b59a06, 0x2d02400060221d12170382042542728c0e000221d1217440180e0809074e2832413922362b169c8d8028b5cac31da2d4e23030003e4826074cc08000110e890ba20d8627d0b06c7f, 0x1691d5c912d01c000443a242e670309c3e79631204a2f35ab9f4282cd4aa63973ba0b807000110e890b8180e670489c3ea30300008874485c0e673e01824250eb0d06481691d5c91, 0xe9c50648272449e152b1d8813d832b27d058141206080001808874485c0e09310201607000484a1d3c888a8952682c00381913d7c7126024000443a242e7c3381c24250eb0d0648, 0x1f915b009000110e890b820ce7c038183a6b093e8fe317e825602f6c165cee82e02400fa1f8e5b0da179481200030110e890b820c438279c498be5f95410000381808874485c1012, 0xb820f8093b19c161f24074d67f7e8191040011481a00030110e890b820f8093b0c4ce074884886150ecf480839f356853fa0d0016000221d12170419cf8070302506482387d2215, 0x580008874485c0c723e0b01200038110e890b818e438189f010007d17c0e000221d12170301c107c33824ec0b0f9203a6b3fbf41b52aa54eaa39290bdb05973ba0b806000110e89, 0x12aa588ee16838462f4c8b860d9460151a341aae41000519d01b6677d950e6b0b9b04aee11a646019393108c4116a31f02f06800da89b41b1360fb3bb81a000221d1217445540554, 0x221d1217283101e6b3609c4a79078000c0443a242e50621c908fa1454aa91aa9d54722a100c4f21033ab84a611eb9dd05c0780008874485c0c724222010092395ecc0b779acd80d, 0x7d0110e890b818e5163e45c70395805400fa010110e890b81909528d54c862a0780008874485c0c844403c2052aa80aa802000110e890b819085f32c086303584107305830400006, 0x200e5bc020000808874485c0c724222020fa0583c2a3121ac2643f99b9268059acda6f389ccea76160c99d5c120703c000443a242e0639220aa3257b10bc137b86400929e0580010, 0x864389629182312aad230e98acd5ea4ca20c0dba98e110780008874485c0c840400812078140e090583244ac72445981ac5522295a1a0680008874485c0c720791404911fab89e75, 0x10240f0281c120a97831ace43633a21225607b115c252504c1b0b864389630462b48cd454aa828426b81c000443a242e0642020040903c0a070482a5e0c6b390d8ce88168b9ec0d, 0x1c08874485c0c72040086c67440b826c425024000705820040443a242e064206040a30380008874485c0c72040086c673581c12c4070bc0e0013894f209000110e890b8190808, 0x221d1217031c810021b19c524145034000443a242e063902004363381c24c457094940b232ad183d1835d3a2b058001002038110e890b819884a390d8ce1212ab952aa1e909ae0b, 0xd9259a0a000110e890b8200e0e088240c72010d8ce1242220140f6cb140ae2568c13a1c11b1c0a0001829b20f0003408874485c0c72040086c6703848162d04badd40a070001607, 0x43a242e88031c810021b19c0e120482c5a0d070440ad601b65c20c050c1184654aa87a3b6d808000443a242e08038382206440241a056b00db20c63abd8272010d8ce12058b53a92, 0x100202018a002000154404000080c08062901000028080c0003020140c070110cae64488040200014c40e000150c0c00014540a00014a00800014500600020080400]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 1581345 580256 autsM_0 autsA_1 autsB_6 specs_6 [] 9 9 511 63 274 47 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 580256 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_1 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 511904) = true := by decide
private def ptags_7 : List Nat := [0x5e4710005a471000564710005e2710, 0x5e871000568710005e671000566710, 0x5e4810005a481000564810005e2810, 0x5e881000568810005e681000566810, 0x5e4910005a491000564910005e2910, 0x5ab21000568910005e691000566910, 0x5e2618005a2618005e931000569310, 0x526618005e4618005a461800564618, 0x5a2818005aa6180056861800566618, 0x526818005e4818005a4818005e2818, 0x5a4918005e2918005a2918005e6818, 0x569318005ab21800526918005e4918, 0x564520005e2520005a2520005e9318, 0x5e652000566520005e4520005a4520, 0x5a2720005aa520005e852000568520, 0x5aa720005e472000564720005e2720, 0x568920005e4920005e2920005a2920, 0x5e2628005a2628005ab220005aa920, 0x526628005e4628005a462800564628, 0x5aa628005e86280056862800566628, 0x5a482800564828005e2828005a2828, 0x5e68280056682800526828005e4828, 0x5ab228005aa828005e882800568828, 0x5e2730005a2730005e932800569328, 0x56673000526730005e4730005a4730, 0x5aa730005e873000568730005e6730, 0x5ab238005e933000569330005ab230, 0x569340005ab240005e933800569338, 0x5e934800569348005ab248005e9340, 0xb9062010b1062010910620108906201, 0x94462010b9462010b14620108946201, 0x9188201089882010bd462010ac46201, 0xb4c82010b9882010b1882010a988201, 0x944a2010bd882010bd482010b508201, 0xb4ca2010ac4a2010a44a20109c4a201, 0x944c2010bd8a2010bd4a2010b50a201, 0xb4cc2010ac4c2010a44c20109c4c201, 0x9ca22010bd8c2010bd4c2010b50c201, 0xbd483010b5083010b4c83010a4a2201, 0xb1ca3010a9ca301091ca3010bd88301, 0xbd4a3010b50a3010b4ca3010b9ca301, 0xa48e30109c8e3010ac4e3010944e301, 0xa4a230109ca23010bd8e3010bd4e301, 0xbd8c4010ba0c4010b20c4010920c401, 0xbd904010bd504010a49040109c90401, 0xba4e5010b24e5010aa4e5010924e501, 0xb50e5010b4ce5010a48e50109c8e501, 0xbd525010ac525010bd8e5010bd4e501, 0x8a506010a4a250109ca25010bd92501, 0xba506010b2506010aa5060109250601, 0xb4d06010a49060109c906010ac50601, 0x9c526010bd906010bd506010b510601, 0xbd526010b5126010b4d26010ac52601, 0x92507010a4a260109ca26010bd92601, 0x9c907010ba507010b2507010aa50701, 0xbd507010b5107010b4d07010a490701, 0xb4d27010a49270109c927010bd90701, 0x9ca27010bd927010bd527010b512701, 0x9c928010ac52801094528010a4a2701, 0x9ca28010bd928010bd528010a492801, 0x40a4a290109ca29010a4a2801, 0x4400000034000000240000000c, 0x94000000840000006c0000005c, 0xcc000000c4000000bc000000a4, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x1ac000001a4000001940000017c, 0x1d4000001cc000001c4000001b4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x77400000664000005fc000005ec, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0xac400000abc00000ab400000994, 0xbb400000aec00000adc00000ad4, 0xcfc00000ce400000cdc00000cd4, 0xdf400000de400000dd400000d0c, 0xe5c00000e3c00000e2400000e0c, 0xf1c00000f0c00000ef400000e64, 0xf8400000f6400000f4c00000f34, 0xfc400000fb400000fa400000f9c, 0xfd4]
private def c_7_0 : List Nat := [0x50cfc01033c9d4f67819cf801033c9d4230683c22130a9f51617449fd0e8142a0cc001033e0685e7d4c00130990c86801048284400014c264340900026533600845b601000266009, 0x8700206793a8798a26870328033139e21c0013830f74000385683d8700206793a8460d0784426151055ab0633e9fd015f41874321800063c1e271a0800c04850d0001033c9d4663d, 0x42079095bc28584185bc9e6ea39829d6ea0040cf34223a0a86003a9e465420040cf27508c1a0f0884c2a1c2c88432170d87c3801033c9d4230683c228d3020c305e7d0c208bf0e, 0x6436cc10e002ad583086000ee7aa13ac0098819e4ea118341e11421e281d400819e4ea118341e110985261d5108642e1b0f4c001310e819e4ea118341e102f3e86286b77517d04ea, 0x38d0c014481a61d6183ec31d47929502865123aba860081bac307d8628006d809d0d83430040d30eb0c1f618ea3c9d4230683c221d43a34c084b457a74161f62d10001416cfa8600, 0x29238a2221088400291826d46394087442ca1080134a21ba043a4d650a40027388a534a22e8dd46810e8899622003c1e271a28008e5f5051001034c3ac307d8651287419f09de0f1, 0x212bd0c60240d17ce02a0f96a21003aa06793a8460d078426288aea19f0133e0d1f4430e168898a6f4018090e0471b16b491a5216747214c06800793cce829000743e96110004f45, 0xe8d0007948359ae6a358812622053259c5213830f622002b58a220935044000a10c5a781100156ac1008001033c9d4230683c2130eaa1824f81a9f1f688ae10c385a2240314de29, 0x10889d61e410bcea3e6436c3e3d31361380a133b98e450f800690310888ea29210e41218758790542208f16e3e001e1061f1c80206340d061d62f53009d0e9368dc010310888fa93, 0x153402ad15f9384c00562ac60a6528083e008188444751a06830eb0f20a84371e2dc3e2c0f00043031a0683022758790475a10dc78b720b10f21f295011ebe6c0103e00818d03418, 0x3cd0956ac1623460310f8f16e4162340682e34939e69752050a4c813001a0d10a8d0014255ab11a301893d1ea450974c40652aec782c0024432923fc85eaf6913dc49124544c78da, 0x1a19d24081000178dd2c8d0001e8188444792912db69e310c000f0788a058005bc0c3c7c861f430eb55ab062213a898822068a48328c26a7d48072f2f040003fb592219492643026, 0x861f4241f0c0844475100f1046134a798cd42582980b8163741e5946880001e55ab0633e10c0cce08490b001030f1f156ac18cf8290c3e848302111081046963350142c183017c62, 0x25a91424916319c6732205dc485328983c000f2ad58319f40e187d3e00808a918002061e3e430fa1855ab0633e108882414105090469253513c02312a4400081878f8ab560c67c14, 0xf080eeb4130f65426003d5ed2b154b18f2d0dbdc4c00743a4dc22000800320948f4c083108003cf41000206210f07800220f1f156ac860c4fb3e0c07dd73f4e080609e6c03014af, 0x2a0dc0020161156e3c8984624f71880211139544865079a9ea0d3408cac363120b1c2200958926731188003c2b148c0001e100b1ec2c0007840f5160003c7741098362490c884c00, 0x5bc24830a85c361e1f000804c3177364524220a7080b76d1506200100b07c31598f62611893dc6200101506512898f4789c6d1147c000f0b04026183b9901c7bc4a263d5991462ef, 0x6b18cce5540b80a0005035b80d00060781f8b4ca6f319c4e6753b9e4f424283d0ca25158a0a000180d89128cc0c8352ac66c8080a6653aa1be2814000f30482d08f81f834407907, 0x6d466351c1a970a8ad25054241776b4c1e6b353392e100a8016c0203b95baa807b18c8e4538b82a001e06050415bb6865128a4562f198d4706a5c2a2b49494690642a955b0080aa7, 0x318199edf5f1682a000d014781f0c0642aa05ba30362a994de6338124e6753b9e4f4241763364c86a03b799abc2b01c000f6fb340e635b378ae17000680a3c0c0ca25148ac588317, 0x894ac6441961ea5c1b97b1c48050007c34181e0140e151944915148ac5883176d466351c1a9515a4a4a9ac98976aa2428420b2bdd80e0280140b74686c5495991ac99314ba317624, 0xa01ec4b2290814ee820d8140020130dc22781e858002005060020c130dc6207088f478b36d11482ee1481c00201644c23127b84400200f150f42f1201645210380034180f816272a, 0xfbec562d7eafdfc497f87c001f5a11966860507c000b37a1d66460f800403d3020c2e0006051dc16003a1d26d03801b0b50281400200381641291e9810605000803c07050602c55, 0x5b96c6ac05692c3e00163dda2bf2e12468d73387c001e633b9662b169197e9e569242c0010014240a6c81c7a163c07d3c2716bb80e00100b03c3d630842e7890bddf1227c895f4ee, 0x39b9b81802848441604050420d0fa2518f71911d040d00080425760160bc2646a28641f000b0401e108f42e83439e242f71e4884a160fa7984c316974bcc00b000401e0f90456da, 0x1303c4ed40aa55286a028003c69651a8c8925b17c2a500a800426032a444e006cb18c894651a44c00381c5dc1f000143012038882c1437021b80d6cb19dc6638b2d2a69068005820, 0x1e884c06513bddac06458e4929e0b00042936a1802a00100b00a221e8840e607ba4d160d24ad53c141c83c00d76b1ac1a0057a0c18146c01c0022108600a1203858280d6e87db806, 0x63740c1f03000402c781b9bad8028887a2108328d2263009dee06458e4929e0300106d50304d282600080dc221e884ca6457a0d6cd9080189a5944ae8a45c60a342610000805822, 0x41d0418d86e1c5ba080f9996cd92715d14b929171828d0981800cb34b552a130f800582210981ee0d4592572c32e8400020028887a210301cc01649818002037014443d0a8595e83, 0x7360e4d534b5cbe1b5bd10a08b07000406a0303c0a221e831b072073719416131a41c000f1a8442138839ba9133b54be1b5bd10a08b070002c1004000400f028887a210305420af, 0x100140821310342e1c899ecf1121981800200f084443d0283c0c0e49a042e60875044a0c6c1c9aa5f0dade889d458ec0a0010014443d04039060e000803c221e81410af0303c420c, 0x803c05048843406418f47f13951d9011295874852c3f3225c2597838001e1008526960b872267b3c4486606000803c21028100c831ec4e5512958cc852c3db225c2597814001e, 0x8066484184000060703c00050f284101c41838000504a8570300a020000550ae0602d219d80c0010814121a0301400200303844081ea0c0c000f01412210718920800e0fcf00e, 0x12a3d7cad0594d9ee034084002002c466c33212e03e000483c2111440682a161b259001d078002e4b0e80184c32f05c0020030cc2d1f0b00040334422c6c4940058001e419e03815, 0x108cd16262136c4e491405800362aab450006130cba27000803c229945a313190c66471b924724a49934a24e260044a2b14110003c0541a582c1f50a397030158b487324f4c4b849, 0x1b028947a0dc86442410a24328a1d21478e12a969640a000800a330b8d83e1a0c0e0bc8a0ca1078e12a961622100080661f0d0d850ad6402884ce1489824bf0500040054187d2c16, 0x10800411289b517e26108004009210a428190007840054187c2d139544a5633212e02c000287858830f85834184b82942b8478c0562d09278b8bf7b91c2c000f0800a1f0d0606617, 0x5488c00050f2a9ce2a1880040b06a9045e00028802c080480467120bc4c32db060a1b0211706014d5411045c001001625134592526d43939daa5f1700041128988a2c210922d2626, 0x288170db0380413410614a24178992c440d56c5a2f1e8cc763423000783825904864416000803c1600824102e5781e820c29095b11210c4c5e311e17d3a2349b50240700014d023, 0x1700040050f0b046070f8648429142840c1c16bdd3c2e0c0491ebf2e0a0001e163de572a4724c4c2e00078401f95ca866171112e2c0d140000a2003b6d7016119e06617258a04600, 0x8944c527a0d8a904b71e01c0005100a05a7800a840e23048516a4b0692225136c03168e11e0bc001e1181c601c158b6400d4f12c102e0d23926491680058087bc805c180923d7e5c, 0x16014d83c4117cc3207ba401ad66b9a9260b050211ebd13970160002a0d5e0c6285024e6058004628169e012146c2d45e0b2a01c0e00028784028169e002a10388c12145a92c1a48, 0x5c0c0571817466391b05000581e038143f21913dc161249808140d0ea84108f5e8584602000285008050000e1e0282c040a50a3d7a25118a000e07096c460034b59ae6a090004007, 0x478ae2c220e25c8e02000800a1e0f8cc2e228b109b6312a8968a04000b03c200387e42f77c48844f97d3ec040a0b8d9f8fd7f3fe001d80a5e04190200800040636c08000287840a1, 0x9dca2781d9e8504214000143c020583818785506d041257c39c2480a05c3a29628a8a8b7090003c2000d04a4241136a2c41090003c1c41abe8225060000a200f02c3e02022857008, 0x4406a2c8b2e1e96e2a0580059207ba40348845a4c920a000b0401e05808252090bde4422050504aaf068740400160143c20903dc440a90c8a467855091b42a9bc9271259cc9a7527, 0xf0083e0f0c00c0ca15c2397c4218172641313cc5b451030000e021007c1e0308012251303000402c0f00a531308c4904777b86c040001024140b080181c02000803c020502e2222, 0x300008020c014000105010000f020382a01242be8252008000a07010803c040a8041e03062a81c188905d17132e0896f16150040007010801e030f818100419c4e24040001c0a20, 0x8200805048184c010001441130280010068901400050300526010002804a00100014025b80c000403808060200028125c0500012081382800050302116090000458f7040000320, 0xc04010f0a80200]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 746529 511904 autsM_0 autsA_0 autsB_7 specs_7 [] 9 9 511 63 232 37 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 511904 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_0 hmB_7 chk_7
private def autsB_8 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_8 : autsB_8.all (isAutWord 7 1231648) = true := by decide
private def ptags_8 : List Nat := [0x1403948b1400f28b0c02b28b1000f18b, 0x568710005e671000566710005a4710, 0x5a4810005e2810005ec710005aa710, 0x5aa810005e68100056681000526810, 0x56691000526910005a4910005ec810, 0x5ec910005aa91000568910005e6910, 0x526618005a4618005e261800569310, 0x5aa61800568618005e661800566618, 0x526818005a4818005e2818005ec618, 0x5ec818005aa81800568818005e6818, 0x5e691800566918005a4918005e2918, 0x5e252000569318005ec918005aa918, 0x5e65200056652000526520005a4520, 0x5e2720005ec520005aa52000568520, 0x568720005e672000526720005a4720, 0x5a4920005e2920005ec720005aa720, 0x5ec920005aa920005e692000566920, 0x526628005a4628005e262800569320, 0x5aa62800568628005e662800566628, 0x526828005a4828005e2828005ec628, 0x5aa82800568828005e682800566828, 0x5a4730005e273000569328005ec828, 0x5ec730005aa730005e673000526730, 0x569348005693400056933800569330, 0xb1062010a9062010990620108906201, 0xb1462010a946201089462010b906201, 0xac462010a44620109c462010b946201, 0x99882010bd462010b4c62010b446201, 0xbd482010b9882010b1882010a988201, 0xb44a2010ac4a2010a44a20109c4a201, 0xa44c20109c4c2010bd4a2010bd0a201, 0xbd4c2010bd0c2010b44c2010ac4c201, 0xb4e22010aca22010a4a220109ca2201, 0xb5083010b4c83010bc883010b522201, 0xb9ca3010b1ca301099ca3010bd08301, 0x9c4e3010bd4a3010b50a3010bc8a301, 0xb50e3010b4ce3010b44e3010ac4e301, 0xb4e23010aca23010a4a230109ca2301, 0x920c4010bd643010bd243010b522301, 0xbd0c4010ba0c4010b20c40109a0c401, 0xb4d04010bc9040109c904010bd4c401, 0xbd644010bd244010bd104010b510401, 0xba4e5010b24e5010aa4e50109a4e501, 0xbc925010ac9250109c925010b452501, 0x9ca25010bd525010bd125010b512501, 0xb5225010b4e25010aca25010a4a2501, 0xaa5060109a506010bd645010bd24501, 0x9c906010b4506010ba506010b250601, 0xb5106010b4d06010bc906010ac90601, 0xb5126010bc9260109c926010bd50601, 0xa4a260109ca26010bd526010bd12601, 0xbd246010b5226010b4e26010aca2601, 0xb2507010aa5070109a507010bd64601, 0xbc907010ac9070109c907010ba50701, 0xbc9270109c927010bd107010b4d0701, 0xbd247010b5227010b4e270109ca2701, 0xac9280109c928010b4528010bd64701, 0x9ca28010b5128010b4d28010bc92801, 0xb5228010b4e28010aca28010a4a2801, 0xa4a290109ca29010bd648010bd24801, 0xbd249010b5229010b4e29010aca2901, 0x240000000c000000040bd64901, 0x64000000540000003c00000034, 0x9c00000094000000840000006c, 0x12400000114000000c4000000b4, 0x174000001640000014c0000013c, 0x1ac000001a4000001940000017c, 0x204000001f4000001dc000001c4, 0x56c000005640000055400000334, 0x9b4000009a40000099400000774, 0xab4000009f4000009e4000009cc, 0xaec00000adc00000ac400000abc, 0xcd400000bcc00000bc400000bb4, 0xd0c00000cfc00000ce400000cdc, 0xdec00000de400000dd4]
private def c_8_0 : List Nat := [0x20504830ca040112984c4010390cbc9c0b111a6600081cba5e0030c4a2b167b4b25a9f460e25c00308c08c9f9680225158b44658002b919191100456521a14af9ec007b444c261, 0x61095daee2fa0c01334c30834c2001913132114cc00112a9a664001408584ea0013c8ec06800198cd68344bacd000843c1a4c33400cc6697598007420dd20074ba8be83004c50282, 0x49000c28327bb5dc542fa00c831519b538be220b07ef2400003c1a672700103369b40010338bd3280672ec342c5f20000610f0753ebe40060583f79200004f23a7062cd6832d06ea, 0x400a1dc541399c20d081ca538295f200008442865a0004193d005512ba045034c9b5022f08a4984730f3397657162b1000030b0870ac61000c22c1fb8de41261002066c36a492209, 0x7c8693ebe180fcf418791082a624000050224c27000804193dd2724e0c530e31120c0061393b5dca32fa89ec7e0d2f8843f223c9c600143b8a82733b4207159486852be4e001064f, 0x22a8800a25429c8a45001846237512307c381db79c600404c89ee93911d826460800aa83144c8d20b6819c4e2060b04004c2a30506003093dd28041a71dc540819c4e987bbe1ec77, 0x30baa25158b4a6223f4fba80061773b4ce267bbe0eef97428d3e65189190e8c053a800944421d263a43800c2301fa32543895ba000ed7717d82004013dd255991a4168407b0462e3, 0x5f3a10e004013d0e64370c5463734a307c07499b8006127bb8a8c176bddf0800819c4cea5f35658777c918f4b3053d90e94038e8b4313829c76870001c745a380e800d2498adec00, 0x1827c74003093ddc547bbe1006e43a8d3e6518cb0c810339dc5ef988a208c8c05251bc3a1d000c26e27bb8a8c14038cc810338bd108718448ee8700184d28c050e128de8a4587513, 0x3c2110ad07c99ca72d370697c2e14ac5e41337000de8c03b482a13591b80103371b020d0278009ea276bb87503371b020d01d0004c274c9b800614013ddc541d09d1e6708342252c, 0x3422d1c100294db077053e4f52d13000c2ed7713e5c817bbe1826e0819ca6b87ccb4de1a4faf8532a404ac243855b600a6e003bde0f130200006f4602956120c394de00309a1eef8, 0x6f3750c2600184dcf77c3e65a8c97a19d03e5f1c8b8860027d0c5c1c9c90c0030cb519111c27cf400308693ebe1f8b9e4f3099bc00954b25c5e6e00185daee27bddf12e409b84c27, 0x153212a0090ba645249008d106e4724e47257d479f71c7e25000617c24c00617ba3800618fa200069328c10e00308c060003089a5e81061a0f0844288cdcf77c3e65a6f34a300e7a, 0x2e301a2c92ea8c00643906d44001f0e48a45003d164d2130a1189b4b09d2aab598b52e007a2c9a49b4d09d2a2f59a285a1f64324b8960007c90714e9043e002b228562f5e268404b, 0x361c9445c103452c004724df2fa7d8647426340a147117e3f4704e7f1cc1ed20a84d2c237fb588b0051406049600184703800064511c6ec763c8890138d20f69054269611914e4a2, 0x4e920947f4b85c2cad64ac42c00308fd620069b90121255a5c003a4b448f096000e84c681421d280b4b2112c001d098d02843a5016d042939180f03b482a137a25c462a6b2ad2c45, 0x55af09810002d16ab62b0e8003a13258221643a5e072111058003a132582216438a1168106015d2224e2645e6c08025ae97000e84c9608c496eb833204ac0c3bba4202234994a434, 0x42a10346f4faf8c829223c9e613088002c3a982041810133b5dc5427ae91c9396be420000b0ea6081063a4224e43ae850224e2644a2f3624820c239879762c582b02457671ecb814, 0x439381eb95d2300ed20a84d60950a00020161d4c1a011371b4d82313bb82200130402c3a982111c937ccb57454770451a693d230460732375bc361f0e5501100058748e49be42130, 0x84c1088707a300ed20aac054236b2e972144724df2d04282cc6ab1aa8c8a3888a8940c0689741600993a4aa6905b41368f318d944724182c001108058753068215086d360a12827, 0x5d0ea60d0320d8e24b260511c937ca1508874603c0ed20a84d60c96444480de540f81600088402c3a9821508284a21c9c0f5cae918076905426b00589d2a0b0004450161d2509c8d, 0x6e8144600058281ed90b000c3070a000c30608802608e49889f3247d4964cfb083f25010000587530088511c937cbe9f60b11491f925934a0200b001864e10000582210059a0aab9, 0x371b04c276a2f45e2700170502f0006c40d114000542e7a09c00984c8bc4c0075bb01a1c0002c213040a14d616118e0e6573e0997ece27070f28a24058000b1097130d91289800de, 0x98042090508850dc812d0599ccb10970da9845b5032121293560bb1609c00470da2c32008415c2c000584260160c89cd8d2130941e0d480e0e6212bb119c7d2e834000b0c8702622, 0x2121530051093c36e0709fe10d102010000b5ea7888540002e60108241422140681c4e731c0ee104527a799ccf1f165be0d001b89e1b6693c006e4eb2c4a1b4c13c002649114000b, 0x730b02a9839884aa00171b53018128b0e6bb0f1740004080941e9839884aa0006840dd30408c158b140010882a0919008000583460ac2a2c6601082414221437205a8f37904c5815, 0x929d83429281ccfeb7450e158374f11da2c725848ee0c03384080002831a80c0048508850e11800618a034000b0803408555e975584e75afc1e4639810000b02034205575939585d, 0x829a822250a03158388408c8a7b1d93d48cf1f165be06002c45880790481800058122466899d4440d75c90705292ab052060002c083a8919a268111035d2eb7648a48460e0941f23, 0x350944e5d163984e0005c0ccc0435095d64e42204dc065613caad46c8484eb0638644e002e028e6550002e06815ea7824f50b9b0382627800862d31870000b0201a6010182050904, 0x328a45c2c4c04000617abc4303f149940c00058100c271104242eb7648a48461d1d50225291424725312e0342939ab014d4091658e77238cd3ca81881000120bbd4b200058180903, 0x49a050812400184a523abe49d1b7d469f6277e4622e270018632270002c248008164ca8c58028389e1111c328b4d8b44a0063b18b4cc1195c44000e10d16a8188700061303d0303f, 0x181dc7eb75c1587e00058c074374f11c9ac71f8010531059647e303a9dca4342b29170371a0010531058490006081644eeb5d93874753b928ac4963ae1424721a787e00021941e8e, 0x58094700a1108c0e3b38188669e219c4c61d0e8008e1945a6c5a33004c5040b092000c102c810683f3289dd6d25d9380e3a3bb700a1c4f29066b7239358e27001289233508cc0131, 0x3c09c3a000589d3c371b2a062270011c984d6889c013105a110a0434a301e076cb4826f4590953c642e0a9362d103284a001f10150a7218d566250020816040916500060809cd28c, 0x4c5a03a3c1dc8e4c688d0000b98a097ad418c4c1a333bb401205708e0aa31000e86627198016eb82b0cc000b98a3926f9273ea40e27da223cfc8e0c40131058748cd0129387477, 0xab983a009882d1c9302075a8bd189a5180a2e215a0840781dcc135939d92347c804ceb315a28901f4ea68642f449907c0100170ac5325a29a2715e1606a2b20b75369d1c0051201, 0xe80008010f89c621d3480400820906100655889c01310f8e8020468210f077139a5180f0a81da41f0002e62010221c3a18232109c0f0aa31a4070f802620b00811a83146029080f, 0x2002620b02004dc66438748cd036a109c6c07a300ed9690bc2abd12804008298804081d13848b2f5360985a1d0002e628202004cc87373517a0505381c2092d978d87d1189a2228, 0x6620468069192d199dc3a00988111c93683e4fc7d3c1dc9816004c41601234120a66368442804841ea130a8583daa2e58af53e210200003080b0e13e0f004c5a06c369f8fa20, 0xb04c3a570d036268703b79ba5c432f53c3e1caa0863d5534c6c68153d42ad254944080000cc426044faf870b195ca83a00988042c0442215aa1d4fac4a834741bcc84479bc82613, 0x5350140041010261240040441c4586c422d4d840004d23ac038004100408120305d1c930e10c74747ccb430b00b000080b0985c145c3a27886150002da8bd2e04c01310082d0804, 0x3633996bb3d85cb80e0ca2d78af26018008202018261227bd4b81003801040498a3926061c03447131d969f2700d01d0e0600208080b098480c800a8593c10050a40c000202cca27, 0x70824b6c5388f478a45297c140003005aa070000662044102c0c9f5f0e162548e2023a1237115a81b14345225b0300009314104c2480031ba090533044280f03ac4142e4c098581e, 0x5a08080a37085302616078d8096a22c2417630655eae2b135720d00208080602825c209004c40c074101014662a0c1180c10a6018004101c0c040082d3eb12a20024d47901484e0, 0x36025172d0c278103c3caa0051001000c20201001040a058100e01030357a2717265301e61891b42c09385b65e078000e0105a080806989981a8c13cb5a80504b84fa5b068000f31, 0xf1b186090b89116a66d03c04aa699446c0e54aa0e00301000c203018000c0198828080705a08dc0d5e89c5c994c07986247604900456719a090508852130a864361d0f6d0314c26, 0x5af406000281104230200010052f0140005033800a0002819c2080001c088202814000305b500e00410100e020909d0029018000e0a9882c0801030301abd4f09c5c984c8988a2c, 0xc040119804000203230040000816627701800080201804f4010000c14020d008000398814fa030001c1205000200e032d80c0003]
private def chunks_8 : List Nat := c_8_0
private theorem chk_8 : checkSymLeaf 1581345 1231648 autsM_0 autsA_1 autsB_8 specs_8 [] 9 9 511 63 231 50 ptags_8 chunks_8 = true := by decide +kernel
private theorem solve_8 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1231648 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_8 hmM_0 hmA_1 hmB_8 chk_8
private def autsB_9 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_9 : autsB_9.all (isAutWord 7 499360) = true := by decide
private def ptags_9 : List Nat := [0x5e4710005a471000564710005e2710, 0x568710005e6710005a671000526710, 0x5a481000564810005e2810005e8710, 0x5e6810005a681000526810005e4810, 0x564910005e2910005e881000568810, 0x56891000526910005e4910005a4910, 0x5e2618005a2618005e9310005e8910, 0x526618005e4618005a461800564618, 0x5e861800568618005e6618005a6618, 0x5a481800564818005e2818005a2818, 0x568818005e681800526818005e4818, 0x564918005e2918005a2918005e8818, 0x5e6918005a6918005e4918005a4918, 0x5a2520005e9318005e891800568918, 0x5e4520005a452000564520005e2520, 0x564720005e2720005a272000568520, 0x5e2920005a292000526720005e4720, 0x5e6920005e4920005a492000564920, 0x5e2628005a2628005e932000568920, 0x526628005e4628005a462800564628, 0x5e2828005a2828005e862800568628, 0x5e6828005e4828005a482800564828, 0x5e2730005a2730005e9328005e8828, 0x526730005e4730005a473000564730, 0x5e9338005e9330005e8730005e6730, 0x910620108906201005e9348005e9340, 0x89462010b9062010b1062010a906201, 0x94462010b9462010b14620109146201, 0x91882010ac462010a44620109c46201, 0xb9882010b1882010a9882010a188201, 0xa44a20109c4a2010944a2010bd88201, 0x944c2010bd8a2010bd4a2010ac4a201, 0xb50c2010ac4c2010a44c20109c4c201, 0xa4a220109ca22010bd8c2010bd4c201, 0x89ca3010bd8830109c883010ace2201, 0xb9ca3010b1ca3010a9ca301091ca301, 0xa44e30109c4e3010944e3010bd4a301, 0xbd8e3010bd4e3010acce30109c8e301, 0xbdaa3010ace23010a4a230109ca2301, 0xbd4c4010ba0c4010b20c4010920c401, 0xb5104010a49040109c904010bd8c401, 0xb24e5010924e5010bdaa4010bd90401, 0xac525010bd8e5010bd4e5010ba4e501, 0xace25010a4a250109ca25010bd52501, 0xa2506010925060108a506010bdaa501, 0x9c906010ac506010ba506010aa50601, 0xbd526010b5526010ac526010a490601, 0xace26010a4a260109ca26010bd92601, 0x9a507010925070108a507010bdaa601, 0xa49070109c907010ba507010a250701, 0xa4927010bd907010bd507010acd0701, 0xa4a270109ca27010bd927010bd52701, 0xa49280109c928010bdaa7010ace2701, 0xa4a280109ca28010bd528010b512801, 0xace29010a4a290109ca29010bdaa801, 0x240000000c000000040bdaa901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0x13c000001240000011400000094, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x334000001d4000001c4000001ac, 0x594000005740000056400000554, 0x5d4000005bc000005a40000059c, 0x774000005fc000005ec000005e4, 0x8ac000008a40000089c00000894, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0x9a4000009940000092c0000091c, 0xabc00000ab400000aac000009ac, 0xbb400000aec00000adc00000ac4, 0xde400000dd400000bcc00000bc4, 0xe3c00000e2400000e0c00000df4, 0xe9400000e8c00000e6c00000e5c, 0xefc00000ef4]
private def c_9_0 : List Nat := [0x77bc5e6f4222a4c84168a74101f2ea15a20067b40c9138ba4152d8490a464c38a002302f6c001aed832b5c00994d0dc6e008999e2e8c8c4644d1a8db7800de3399c01138a2322a8c, 0x5c98e5600798122a0043a2034f3000c9a6d433344008c8999dbceb763b5dcef1b8a4ca2d39049a2f13c2e17e6316800f06b0fbc400de898b4e4124a2306e296b952286775bb1daee, 0x2aa4e4321b3500a0089b786e294635ca91416b4456710826cceeb763b5dcef62a506a3695acd72801208e5824002f10a14960003e1d5e4ac00d154c5656415128c94d1003c4f0b8, 0x1c8ac011333c5d1805158ddbee06c3856c1c028000b13338ad3eb6220c9b4db330ac011333a303e2477871dceb763b456005f2fcc6240023226de1b8a5ae548a0b5a22b499c44864, 0xcad0e4008999d18398bb7dc1188cb86344c8da7ca871000ae26358a8d400054644d6cc61a97e2a24379306c0067b40c8350044c56f302a301ad72a2422915168000b1333a30d66f, 0x89a30ceeb763b5dcef82bcca8c284426170d870362112888b0002d8999d18051aa40729f26090e23615bcd249a39175a4ca4b978062c11a1168190c801e604633010663012099411, 0x33890e45d691787c033b8ac00da6d998320089a30ce0515bcc5a360b0d5203938a7c9824278654e2c028022667460e4d6f3023add8ed773bc589f392117cbf318b0005d0ea5d0800, 0x6b5ca83569999a859091f05a0079835ae542c040f6350019de6160c9105a9f168000a907999c564c7d1b1f6fc7ebf9ff008093d662c4c32c5c56540b400051f16c0677160000af3, 0x29145402d000f082a920800041466998009016b19e6046b9506cb36a160b47c0d224041866964006c482c15c4f26b04bcd24c00836832c000b2123e0d8000406b180800483cc2c2d, 0x55b2c704b061dc560016811e6160c8bc6e6c3391082294f8ac9841002cc3e9f2a35c820016bcd8ca90235ca8263601000f3480b58c046b9506c5933224fa1a3e1695c584eae4823a, 0x238dcd0df704a9c226162ad9653158000a67798b408160c8bc886c1b90456b30f948b0d22f0f9420400008ba832c00058ab1c12d4252001045a0479858322f1b9b0ce4414a7c562c, 0x3091c21f1bb7dc00600014082b3c2a520670e0dc64f1598a458873a0b47c5b4f1dd4c060790188c91a09d2c06002ada438202985a00162ad963825830ee2c002a52067224a43232, 0x7eaca1f0583c32150b138009e781e0080400011749ad2471783a863400c040060a14bc4e6923c041e3400800ae579681e000219c0c393c1ac98247087c6edf70018000433a405678, 0x10074aa020000a0633be9f6fc36009529017bf5650583c2a170c87810b0d22f0f80677018010110020000c6c0203c04273c1ac3824010000a0f33be9f6fc360f0e89d8815d8c44, 0x338f9e674343c5d2397d1b1f6df7e380084421b380c0002bf564e372ba1ce0400014ce3e482a556381d9b0d02f1906406000299c0c6c01241522f0c8c8066d3411c08a61f0ed5602, 0x1931852266b8b00006481ac722b003cc046746a9cf406481ac7217000c98ca92a0a5ae060001404671f00d1aa73d0e11ea81880c0005338f910870181876a82310db4db0b80c0005, 0x3837dc040482a45e473c2988a3a56071c22d000f0f06b278704840003ccce2b360b1202d168000a67798acd8df703e9f6fc0b9ac78277493c08440f2703a305e0b400310f2f43c00, 0x121305600338ac586c0b80004677980c2e2d619048e5763064887835bc45e24361300600482a45219223c54ca53a0e8acb1238005a17799a0e040482a4322f208002e037999c5a68, 0x15860d63064882b1f2619628160014a8b140ac00020b8194e2b0b800060233b0c1ac60c9105e9f3613c9824158000c2c3601800020ba9c561700008cec32bb183244179e1e26c, 0x1c89df46c0793df6df203f1c0e9021118c576187a589c0e85c00050b80c0467160598c2d068d47cd72a1b06c412383c782c00289464a238014c8b18895baa46a92482004c338622d, 0x9148e49259349e509d658f93c5b272c49a835d0503c000bb64aa0b3f05c000c2b1fc2e0001808ce17482a40c1953b0c88290e8a0185637018000565a947c1d0001406023385c586b, 0x5607800050300806a9480dc5e1933ca6552090c8a472492c9a4e8d0b0982f28148510a830e0a4003717b7174340e228f048148000a03010191aa9480dc5e190b4a654260b99e4121, 0x33b19ba570ab5ca86c5610c5c6a1680072290b318ae546b8b0006b3c0dc9e1c120a40005010191a0333a41523717c82521990ca82c269148e49259349c2f284e878524d589f8a614, 0x160d46cc7640d09e4d5e0507876228d000a25190878005c2e4c0340019c0606012343c2c169f4282d0007804064680cce2d0b0d0d6781b93c3824168007244560d0001e010191a03, 0x371b05c1b541dc7c02000143c02032340667163e9f6fc168d02c29139109e4d7ea157414138005a6701818048d0f0b0d8c62bb5c4c343589c9e4d960d0001e010191ac62b8b4ce03, 0x281ec3200028081e192e13c480f000141e67010fcf09f1a8da2a5763b20c81900014ce021fc54f0032f81800052e09006000299c0403032343c276195d8c192227c3a4f12030ac4c, 0x5e13432000299df4fb7e0087e033c27de71506a760702093f5fd007f8480005338087e033c3cd3e0d8aaf97e196419424c73e01ca07b090000a67010fcf0f34f8362a6404b1cf810, 0x103c24192e4160c5f33bcc3ac30682db20c2b094dc1d0005828ad6e9342aba218b8d41d00014040f09064b87d4193436000299c043f3c27de71506b0c2c190a2240e106386400ad, 0x64300c8224a87800b56b1345eac138000a6c0103c24192e4160c671f874d6260d97c2ec30a0789aba138bc2add0b8000a020c97174671f9fcf24e5d90c4e0056ab05e1e00014366c, 0x54626a2310dd204070000a0f3619c043f09064b85f82c18361d35bc44c1743a20d01e0c089986431021680e08b2410000299c043f22a987c3b232a044000297cb8270f0449a55, 0x74b8410e27203800057339dd008000140c677d1b1f6df7e3801e083d2be028d5383822dd0a0c1127d349147ae902048347528a0dfd007f8100005338087e787880c240019058de11, 0x49e60e0219c2c0f6e8504430749cc10df70385c4e40400024f30219c2a31351b8700f000100c6746a9c24f30b039ba15189a8dc38070000c8d093cd4e0433850607334b7c8ae0, 0x4010ce021fbcce06b3c37c38e0708440005070100c67010fc24f30403d860d4f80c3e2b1f0e11eb114155b20800014ce021f83c9e784fc54aec3078000a67010fd66574f970480f, 0xe09a3d1d018000a06618381e08338087e9f2e00c24a506158ee6a589549ab7600944299018000a02338fd3e032e019860e07820083e1c23d62a82a93486d95bb684a334c8480005, 0x60581c04338081ee1093893ee406854a8194e889baad230e94c1500015cc1500014b812000147e0f000141004338087e6b3c0dc38df70b801800028198608338087e03069acf037, 0x60441c04338081e9f0c834a8d70200024080aa6932be5f8802e000219c2aeb763b5dc0c04045ee02078482e9f0c035aef47abd8240002bc8300002bc02e000a99dbee00a8002203, 0x698d0409308202a9a4c8198e2a64008000e0b8109e1204055343706205801a26a09222306800240c08818040d07a040e106381c000c08834081203008c26363a08ca096403c0017, 0x18000203031bcd6390080004f90300004f80180006040104c020a6300400050080400028e01000028f80c001101008000306058240403834c6820d009121405b580400010302404, 0x10200802000300c041c6c2d8040001014040002c580a00014100c000081006260200004ea]
private def chunks_9 : List Nat := c_9_0
private theorem chk_9 : checkSymLeaf 666115 499360 autsM_0 autsA_2 autsB_9 specs_9 [] 9 9 511 63 188 36 ptags_9 chunks_9 = true := by decide +kernel
private theorem solve_9 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 499360 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_9 hmM_0 hmA_2 hmB_9 chk_9
private def autsB_10 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,5,6]]
private def specs_10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_10 : autsB_10.all (isAutWord 7 1043824) = true := by decide
private def ptags_10 : List Nat := [0x5e671000526710005e4710005e2710, 0x5a481000524810005e2810005a8710, 0x5a8810005e681000526810005e4810, 0x5e2910005a2910005ea810005aa810, 0x5aa910005a89100052691000524910, 0x5e9310005e9210005a9210005ab110, 0x524618005e2618005a2618005eb310, 0x5e661800526618005e4618005a4618, 0x5e4818005e2818005a2818005a8618, 0x5a8818005e68180056681800526818, 0x5e4918005e2918005a2918005aa818, 0x5aa918005e8918005e691800566918, 0x5e9218005a9218005eb118005ab118, 0x5e2520005a2520005eb318005e9318, 0x5e652000526520005e4520005a4520, 0x5a272000562720005aa520005a8520, 0x5e2920005a292000562920005e2720, 0x5eb120005ab120005e6920005e4920, 0x562628005e9320005e9220005a9220, 0x5a462800524628005e2628005a2628, 0x5e66280056662800526628005e4628, 0x5a282800562828005aa628005a8628, 0x5e6828005e4828005a4828005e2828, 0x5a9228005eb128005ab128005a8828, 0x562730005eb328005e9328005e9228, 0x5a473000524730005e2730005a2730, 0x5ab130005a8730005e6730005e4730, 0x5e9330005e9230005a9230005eb130, 0x5a9238005eb138005ab138005eb330, 0x5eb140005eb338005e9338005e9238, 0x5eb340005e9340005e9240005a9240, 0x5eb348005e9348005e9248005eb148, 0xa9062010a1062010910620108906201, 0x9146201089462010b9062010b106201, 0xb9462010a9462010a14620109946201, 0xbd862010a44620109c4620109446201, 0xa9882010a1882010918820108988201, 0xbd882010ad082010b9882010b188201, 0xac8a2010a44a20109c4a2010944a201, 0x9c4c2010944c2010bd8a2010ad0a201, 0xbd8c2010ad0c20109c8c2010a44c201, 0xad083010b4c83010ac8830109ca2201, 0xa1ca301099ca301091ca3010bd88301, 0xac8a3010b9ca3010b1ca3010a9ca301, 0x9c4e3010944e3010bd8a3010ad0a301, 0x9ca23010bd8e3010ac8e3010a44e301, 0xaa0c4010a20c40109a0c4010920c401, 0xac8c40109c8c4010ba0c4010b20c401, 0xac904010bd8c4010ad0c4010b4cc401, 0x8a4e5010bd904010ad104010b4d0401, 0xaa4e5010a24e50109a4e5010924e501, 0xad0e5010ac8e5010ba4e5010b24e501, 0xa45250109c52501094525010bd8e501, 0xbd925010ad125010b4d25010ac92501, 0xaa506010a25060108a5060109ca2501, 0xa45060109c506010ba506010b250601, 0xac926010a452601094526010ad10601, 0x9ca26010bd926010ad126010b4d2601, 0xba507010b2507010aa5070108a50701, 0xac9070109c907010a45070109c50701, 0xad127010ac9270109c527010bd90701, 0xa4528010945280109ca27010bd92701, 0xc0000000409ca290109ca2801, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x5640000055400000334000001a4, 0x59c00000594000005740000056c, 0x5e4000005d4000005bc000005a4, 0x7ac000007940000078400000774, 0x8a40000089c00000894000007bc, 0x90c000008ec000008dc000008c4, 0xabc00000ab40000099400000914, 0xbb400000aec00000adc00000ac4, 0xcdc00000cd400000bcc00000bc4, 0xd0c00000cfc00000cf400000ce4, 0xef400000dec00000de400000dd4, 0xefc]
private def c_10_0 : List Nat := [0x3f8023b4250a3940a51005d0d43001bce0e8a10022507954c27210a0006820000819d8010044a0f138ecaa72109f4fe80001c1059d3f002192c1b9f000882b0821820007dc490312, 0x475223890c78be599037a3ecf399ddecb43a9a56a9f1a8090ccf002b598c7741a8a8cf6780156ca16b3c006928b3d8e0027368fb427047522387cb7cf479389518ee61b90cfed6, 0x2f9443cb05c0d8f4008ea353e1e3b8009d1da128522389117e46e0a1829f27f3d01ceeec4fb1c0e003bbb19ee03d1edf27700339d859678023b22399dd9ef676c8ceab4772d44a77, 0x91509d1235095040236ca6956613500d96ac760bc40007da049c00274763c91a148470a103c823f430c218ee164c11cf4e838b098049038009d1d488e284a18f4840f208fd0c3086, 0x8c1b6331a8d9a8c29b3d150fe819f080003a1e2fd02000b861447f0044c9c876ca68313e1d121807a0044e38993500040078993a84e84fa84e2540bb650c3a24300400003c4d0e1b, 0x3c4d0f14274562d17101bca2d94c9a8c4634d85cf47f430f1c6d20881c000710145b2548993a29152091078ec5d170780019079607f00462331b8d1e8000789c509d158b45d0e20, 0x3144d0f144d93a2a4820880743c2885c30a510000a23153150a20056ac4e4335b95000905b814e4d02880064b1530d0780089a6d0e990b858409018ac560331000064b1580d04000, 0x3af92c202c97c301905a75f26104a7078000344db29a3086136200001c40064b0180007102f8c43c2c81936170c2940c00038817c5c31cc1f25b04a9538191e00224201c0800063, 0x7c9f0f62d632f1886c24b0c5a008901d7c061e2252c202ccc14a097c89cbe3f23b3152c3168c09ad61680224fc993f602ff28802252f974c256e996c22128f8542e18a15007c9c00, 0x480f001120301d7c961017cb330988f14a890b825f27c2740c5a5156a3c7ebc32285401f168000e965f080b3301e2942e0644cc60651478b542a00f8b400075f2584059980f14a09, 0x4dc522a41102680e905b815961209b4dac442839c2600890f05a3889819b2614dc522a414d21c68ac01aad942e7616c46277c89c0112168e226066c985363a1021c9082530586232, 0x5c80cb6ca6f04888d402802243c168e226066c98537148a904409a4381c661d56290060565049a844153d40a008909c5a3889819b2614d8e84013482482c13004485a3889819b261, 0x8a3fa701b09b7846e99accc2e009bcd8260002c491832a01cc82969f27cd21e5b01c01120b8614b07954c272100080401127e3f40c008901c0c2d1c44db29a308e9363c098cc0aac, 0x7d04900e31399d58f4279c9aad12f09c000564bcc9e726bb44bc2700016248c20a58cc77100000b12a02319c17468d030414b198ee17002d4ea767b06000058933a808c7e3f40f15, 0x1204900f37c1c8f2f1100000a010ba30594052c45eefa1204900f83cbc4e4747a0e800058923058443ea58da1e720e0010c87c345a008901402200ba32808d160d10ea54f9dd2c44, 0x2788000050085d180315d014a123f3e8240002c480217a02951887844251b0a1a42c40b58600ceeb44b0b888f2018000b1200d010f0884c2a16174623458a51009c5a3888bddf43a, 0xa023056fc7e848413e194ea773c9ec6048ff80c120a1e41115f4464401d4a4f3036da29e0510018c5038000b12460d03d064b12890a80f00225148bc5848007f27d322010001a8e3, 0x1bf0642b7ecea7612104fa302403a488afa4039098645680c01120280c03400ba30573a9dcf27afc7e8484118123fe030482cf8641e41115f48003b5c98576e01c0005890042e03, 0x4601e452311c522a327400c2c9e67378e641a11c55a981f309804906002240500d01180743c50153e8a8ac82ce0380230c81202800058900406164f1346e95038000b1200d011817, 0x65b5d626b183ac2e0002c48034003bf80d0884c2a16030b2786e984604a1cce88111b5110900030351a2e024000280e5201a001e448c43c8e480c15ca24b27930300005890068087, 0x20888a0f1551a0240002c4818070080c2c9e463f8bc37032152a500eac17036088000b120380406164f0306e98094fc88e20b844180002c48061600a786e95429780eda719604255, 0x6a004011202805194008a1c640c8a4540f229181a0102824143c030b2782447530e5604937159841700016240146500228719032291503c8a46068040a09050f08c06164f2610a95, 0x548d00e0089006269b303662915121a8f4a1290f476c101802240500a3280030b2780f22060450f141948c46068ac020504828782447202987249552a02ea4a11a576ce788ac5e5d, 0x6184401120081627148a890d47a4db654252501bd0f2291a0d2e1c0ca312c3211a99bc2b22b481800890048e484aaf5866f4980cb13099a84daa306b85b8792e909f28a9a09450b8, 0x2512d882614a9c1000009bcdaa10b8022401018dd7a58982540e11452741abc0931094c3379b5421600014b4084429468194604800018917a27144dc54c024351e9426f018307c48, 0x7c9ec4ade5c11268080044802070880c6ebd2c4c25f3199cb82c600405d1e519a40e5b2b018022401018dd7a58982540e0d092f1884a619bcdaa10b80260bd4aa2d289c043e42ec3, 0x10c540f4281c00030380c00503701c0e0003c4e3a4d03800031250936286a8a9e8480700006240701a4d066f0e0206f134d830c00300006249741a557ac30a83424c62ea6cb133, 0x40b12019b810a13628c1e6568ab8e641330683a965f2341202073c0100089014111595c32290b9c428260c0d4b165350d8ae66de1183c010884830011283c765539039959a08, 0x6191d081907294040978038000102848dea13306d5e150001402034783d708d1aa315e0259844de6650848000102c491eb8468d518af011cc82be04bc0f07c7c84400051a0cd640f, 0x6c56236f0380005890481003070c82a4820a119cd1391015a955e83578ea0a201cad629834011207054240801af98623204cd9b3421854000589054240801a315eb23990462be, 0x268dcb0bd040000a0300c4a82af462853ee87f1c005144dc54a4414d2f8160404bbc0e0089014060883ce40e106c00c0112028200612030362b2b8a4b1fd2d974bc1cb2110a9ba08, 0x28a6c487a35181641a1530d9a40038000b41890180eaf04025653a0506862229daf4e64756930aebc048000a095902012000d08854dd04802254100822289b8a980486a3d0200112, 0xa0816240798cce65349a86c561367024830328a6c487a35181b0431530d5c650480225418ace2280900506240999cd26a1303c56711403800034102c4813339a4c40c0757904cd03, 0x488c14fe0406c1cbe9d02e76ad209c9a206004480e091181814fe0daf8904c2baf016000080e254103824460a912853ee8921c252be6f1124b289349c1400a08240e0e050280001, 0x8600800020444a1602000081112850080006a083004000080e820603814111250a7dd01f5c238683307a315e370101152f6208040006a0a1c100003006828f038028312028180e32, 0x401044486e01000040e0f008000202010000e0501448683357aa48202005040c07010040ab8088d4ccaf008000202]
private def chunks_10 : List Nat := c_10_0
private theorem chk_10 : checkSymLeaf 746529 1043824 autsM_0 autsA_0 autsB_10 specs_10 [] 9 9 511 63 151 43 ptags_10 chunks_10 = true := by decide +kernel
private theorem solve_10 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1043824 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_10 hmM_0 hmA_0 hmB_10 chk_10
private def autsB_11 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_11 : autsB_11.all (isAutWord 7 1112736) = true := by decide
private def ptags_11 : List Nat := [0x5a671000526710005a471000564710, 0x5a6810005a4810005e2810005ec710, 0x526910005a4910005ec81000568810, 0x5a9310005ab210005ec91000568910, 0x5a461800564618005e2618005ab410, 0x5a861800568618005a661800526618, 0x5a6818005a4818005e2818005ec618, 0x5e2918005ec818005aa81800568818, 0x5ec918005a6918005a491800564918, 0x5e2520005ab418005a9318005ab218, 0x568520005a6520005a452000564520, 0x5a4720005e2720005ec520005aa520, 0x5a492000564920005e2920005ec720, 0x5e2628005a9320005ab220005ec920, 0x568628005a6628005a462800564628, 0x5a6828005a4828005e2828005ec628, 0x5ab228005ec828005aa82800568828, 0x5a4730005e2730005ab428005a9328, 0x5ab230005ec730005a873000568730, 0x5ab438005a9338005ab238005a9330, 0x5ab248005ab440005a9340005ab240, 0xa1062010910620108906201005a9348, 0x9146201089462010b9062010b106201, 0x94462010b9462010b1462010a946201, 0xbd462010b4462010ac462010a446201, 0xb1882010a9882010918820108988201, 0xbd482010bd08201094482010b988201, 0xb44a2010ac4a2010a44a2010944a201, 0xa44c2010944c2010bd4a2010bd0a201, 0xbd4c2010bc8c2010b44c2010ac4c201, 0xbce42010ace22010a4a220109ca2201, 0xbd483010bd083010bc883010bd24201, 0xb9ca3010b1ca3010a9ca301091ca301, 0xa48e3010bd4a3010bd0a3010bc8a301, 0xace23010a4a230109ca23010bc8e301, 0x920c4010bd663010bd243010bce4301, 0xbc8c4010ba0c4010b20c4010aa0c401, 0xbc9040109c904010bd4c4010bd0c401, 0xbd244010bce44010bd504010bd10401, 0xb24e5010aa4e50108a4e5010bd66401, 0xbd125010b4525010ac525010ba4e501, 0xbce45010a4a250109ca25010bd52501, 0xa25060108a506010bd665010bd24501, 0xbc906010ba506010b2506010aa50601, 0x9c926010b4526010ac526010bd50601, 0xa4a260109ca26010bd526010bc92601, 0xbd666010bd246010bce46010ace2601, 0xba507010b2507010a25070108a50701, 0xbce47010bd507010bd107010bc90701, 0xbd248010bce48010b4528010bd24701, 0xace29010a4a290109ca29010bd66801, 0x40bd669010bd249010bce4901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x334000001d4000001cc000001b4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x69c000006840000067c00000674, 0x88c00000774000006c4000006bc, 0x8bc000008b4000008a400000894, 0x91400000904000008ec000008d4, 0x9b4000009ac000009a400000994, 0xa1c000009fc000009e4000009cc, 0xa5c00000a5400000a4400000a2c, 0xadc00000ac400000ab400000a6c, 0xbd400000bc400000bb400000aec, 0xc2c00000c1c00000c0400000bec, 0xcfc00000cec00000ce400000cd4, 0xd4400000d2c00000d1400000d0c, 0xdd400000d8400000d7c00000d64, 0xe0c00000df400000dec00000de4, 0xe5400000e4c00000e3c00000e24, 0xe7c00000e6c00000e6400000e5c, 0xf0c00000f0400000efc00000ef4, 0xf4c00000f3400000f1c00000f14, 0xf9c00000f8400000f7c00000f64, 0xfcc00000fbc00000fac00000fa4, 0xfd4]
private def c_11_0 : List Nat := [0xa318514a7001d8c64c0a2e5141645001f6113a9ec2074311842e6100345a546003ee8ca7089d4de39538001e113d04400fb539b41e753d9bc203c3a29c00fb381d8983a5ca987746, 0x11a343412122bc1200941e4f4101d1782857261201acc568309409338a53e5d280751009002b17c4a250006691338241aac5f1281a00941e8f2ca658319400944a572007d9954ed3, 0x941e8f3355c95cc03606b4255369b80c3a474ea4d2c37252551c800b940001a9b12801391787400c46280c0600150c1400d0008868570600251353c9e8203a2f050c13604a80a8cc, 0x15110d495142a85650571506aa5048007e404b94001283c9e820686517818a0571403625441a92a2818a10061f27321865306001369c1ba5400360680c629d400dc3e994d14d1000, 0x4ca68a603001e4f4102e030d495142a152452f280282518ab806840d9383e8261b2082410032a50793d04172221a18cd495950a06a2f50a200059340501800654a0f27a08024d00c, 0x4801ff283c9e8200355bf4ecfe3018c2803004a0f27a08024b80c441046c032180c0043172a15245218013a2b540e12696219315c430004018362f2802825182b806314ea006e1f, 0x639287c0a2f9a80062944c4c40097cc0c400944d66cbd2b375bce36fb89c06000391cae629801732870ca8264100159bade7037c260001bfe50ab7ebf9140f311d4f6130822ce817, 0x5cb8dc413684de573a964ee5b3c974f4c53e99502840b3501d10ae5f811884b02874d204000080ebf440026f4435514e86a00340e888251d0007e4487510004c3043a74000097e08, 0x9aae40860684da6f2b9d4b2772d9e4ba7a629f4ca6740a102e6943440100041944d4ac137138dc91d9c47e75209dc8a79239ec927f25a049a83270581d8c600039ca6609403cf735, 0x4a9f85ec320000a336682807e333f32480a81c0a12640004dda04a1f1f9081d3f0011068262455a33198006c434400140bf1f8fc00ae5f920d4000636e6836068c086a0300008328, 0x181a060004815e6ed03f31d90982907450a1421a86a0b121643a009b4dce945278026d3768101023f270748e933f0691a8e13164bc2a2000188c5279380136681a8a24024138d030, 0xf004000b1a088b21e004d9a01d2c8d0fc951a8bd801d0008d1a24250495e1d004d9a0d169351acd96d18081442787460a000a201a01000c1406a34164743321078ba82008040048, 0x998dc4e37214e3b3873c7e75209dc8a79239ec927f25a049a83271106d8c010000c120420ca26ab9683466d3795b4a752c6a4ee5ad69e4b9b33d3136a7d3299d0284012a3303adb, 0x76cb5f4f097355aef131365e6096d00db66d3c9e82070060a80200943a9d8ed773c1e2f301970f27a081d8e03a0480264f40195146b31d00c00a2590e40600944d40609208100256, 0x180915c1b0f8718e14002848e930fab84409180005e325087800381424d2a364007d5c22120243a0066b38aa09000944e8b0180250b99a8053cea7a96deed068cda56f87634a58f9, 0x3d840f4332111c70a1241acd84a0a000e47116128000e2001c100a63920009334828800b0702484005f9a89c0520000501e198014e5b09b84ac013180d182645830281d0f2546c80, 0x81e884400582480000382014c72100028d0008c8405f210312a484e8dd004f3f9784e20000ac54a8278006c95240001859472344c0c00044f610241e8840053804ac5b09b842811, 0x15914a0a916800405f20030104804000be20508dc18113d99c204c3d2480e080531c100040274be951b93cfe272f20c0a370028412342a2554acf18955484641888468d29800227b, 0x5786a2f1d8c47a3320064703d1b34c688070159a0983a5e298760800254909d278ac010690c1c18001028428d05397c800c298205e31832fd41071690c5444550aca008000d85aaa, 0x78bc81820380b52a2a1000002a70a341d4eb763b5def1790307444341bc222d000054e14683a9d6ec76bbde2f206044f66f080e4dc67148b13820001b5e80c00051a0a7008801012, 0x8eb623d219002000146829c02ea75bb1daef78bc81820178c85a7008900f66f1b040726e339e058122c1904e830113840003e1f4203600080102e168b4000153851a0ea75bb1daef, 0x82c5a50fc19bfa01018140e08083ba4c0c0600415f6e96e0488e384202000a704371d305008488e38420040001043a1d30519c5926690300400a700851a14604081a83814359263e, 0x1f24c400000b428cd46b36176ba26850349357ac05e1e021a06aae28b2562c32912584200001808793d040080000aed744d4217c5e93041a1240a0a00108481b82000016e3a1d2fb, 0xf8915c27000040c202b2ed744d02044667b499a4200a3d2b8160e0482800060095976ba268a126694a07414925703812340e8000c56319a0068c0e899161d003428cd46b3604028, 0x20c4e2915140c942af18868a6a00a2188c455505000015aaed741546a3c42175b050000103080ac137138c3a140518c068c1322c4e2f0f285c8246307c36b00500002bb5d1352630, 0x5dae89a07329d9a661a301c000600aed744d05386244109c4da1148a850d092089ec207a2101cd2b014068be070001814e109b42244189c522a14498f834080a0000c0a7084da112, 0x381a054950f0b80e00030040eea2db41eaf6763b414ee77bc5e40c5dae89a113d9bc207a370f0ce781490928ae19024160f000040c075dae89a733b03cea7b37840786e050000206, 0x1c023d0ca1018470c2e01800472184a46438300007031c1d45b683d5ecec769d8d0ee778488ef1423c85c0c4a8a814000081974bb2681dd4f52db41ecec76829dcef78bc8180f, 0x3a8f014000301c1411379ec206e231e9d45b683d5ecec76bb8244701280160919038b40c00018227b081e8044e010000c0700ba8b6d07abd9d8ed380287a0c2c8ac3cee5bae09a0a, 0x601c0c0a089ec207a0211d08a101048ac330a1081cbf010000c0f089ec206b361282800060280e3807800140632b4c19463b184180000add704d06000020605044f66f081b818b8, 0x7084c24d0208106408341640a251123c2c235a010008e468980a000780812532a1659e2211a34080003044f602010001e07060280c103d009c2130917d084202afc160e04808000f, 0x4281a0418944e291583422130a85c321b0e87c40124405a1cb22502824000a0301c18017084c2408020347e90058001f114282400070103d084b340206208000280c070603c0401, 0x9014000107a1008000081c1847008000c0a0601c1ee10984808085000550a922804000a0301c180107808126602384261204280882a439644a05008001406038301e02023842612, 0xc04260180008066381000030100438060000c0a8c0180004050180c0001010103e04000040cae008000407020640c0001010022400800020f50804000501018c602000100e0c, 0x1006020086c0200018151603]
private def chunks_11 : List Nat := c_11_0
private theorem chk_11 : checkSymLeaf 746529 1112736 autsM_0 autsA_0 autsB_11 specs_11 [] 9 9 511 63 170 40 ptags_11 chunks_11 = true := by decide +kernel
private theorem solve_11 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1112736 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_11 hmM_0 hmA_0 hmB_11 chk_11
private def autsB_12 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5],[1,0,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private theorem hmB_12 : autsB_12.all (isAutWord 7 1568544) = true := by decide
private def ptags_12 : List Nat := [0x5e6b50005e4b50005a4b500001f063, 0x5a2c50005aab50005e8b50005a8b50, 0x5e6c50005e4c50005a4c50005e2c50, 0x5ed250005aac50005e8c50005a8c50, 0x5a2f58005ab450005e935000569350, 0x5e6f58005e4f58005a4f58005e2f58, 0x5aaf58005e8f58005a8f5800568f58, 0x5e935800569358005ed258005ed158, 0x5a5060005e3060005a3060005ab458, 0x569360005ed260005ed160005e5060, 0x5e2e68005a2e68005ab460005e9360, 0x5e6e6800566e68005e4e68005a4e68, 0x5a2f68005aae68005e8e68005a8e68, 0x5e6f68005e4f68005a4f68005e2f68, 0x5ed168005aaf68005e8f68005a8f68, 0x5ab468005e936800569368005ed268, 0x5e5070005a5070005e3070005a3070, 0x5e9070005a9070005e707000567070, 0x569370005ed270005ed170005ab070, 0x5ed278005ed178005ab470005e9370, 0x5ed180005ab478005e937800569378, 0x5ab480005e938000569380005ed280, 0x5b182000531820003b182005ed480, 0x539820004b9820006b18200063182, 0x3aa020006d982000649820005b982, 0x53a020006aa0200062a0200052a02, 0x532820003b2820006da0200064a02, 0x64b020006da820006b28200063282, 0x3990a0005c382000543820004c382, 0x6990a0006190a0005190a0004190a, 0x6210a0005210a0004210a0003a10a, 0x6d90a0006490a0005410a0006a10a, 0x6b18a0006318a0005318a0004318a, 0x53a0a0004ba0a0005b98a0005398a, 0x6db0a00064b0a0006da0a00064a0a, 0x4c1920005c38a0005438a0004c38a, 0x6d992000649920005c19200054192, 0x62a1200052a120004aa1200042a12, 0x4c2920006da1200064a120006aa12, 0x6da9200064a920005c29200054292, 0x5431a0005c392000543920004c392, 0x542a20005c39a0005439a0004c39a, 0x4c3a20006daa200064aa20005c2a2, 0x64b2a0005432a0005c3a2000543a2, 0x5c3aa000543aa0004c3aa0006db2a, 0xff40005c3b2000543b20004c3b2, 0x101c000010140000100400000ffc, 0x1044000010340000102c00001024, 0x10740000105c000010540000104c, 0x112c000011140000110400001084, 0x1164000011540000114c0000113c, 0x11b40000119c000011840000116c, 0x166c0000166400001544000011c4, 0x178c0000177c0000177400001764, 0x17e4000017d4000017bc0000179c, 0x18840000182400001814000017fc, 0x18bc000018ac0000189c0000188c, 0x19a40000199c0000199400001984, 0x1a04000019f4000019d4000019bc, 0x1bb400001ba400001a2c00001a1c, 0x1ccc00001cc400001bd400001bc4, 0x1eec00001edc00001ed400001dc4]
private def c_12_0 : List Nat := [0x78258f0071f61f8e5d6d368e004324667c148e00f81f8d008d8e8f1f1f0072734425677d17f600736e73003717847300030b787d2e7200f67171007172731171, 0x71842e377d6e0b5500545559b654005d6d36fa0071f61fb88df78ee6e7640a108f1df85e6e37f90044257df800777c2b8f0071f61f8e108f6e67448e0037155e, 0xfa5466506e3677161f1d842e7d8e58a11a216c8a120e69974ca1007e82293f93a100b18c1c8e00a1a2a328590071f68d1ff7b88ee664e7f9fa5424558f1d5500, 0x59267d1f1d99102a0f7e6a1b2097894c7e00542273a273005e6e37b100715559fa544366506ea12226a299032e84a300711fb8b9bb8df7f35a6bc2f4c0bea200, 0xa6a73e3e00715559a310b14473546750982d83021fa21d237d55007110b15926737d993717501f1d832d7e949b400d57b08b1873005b820d1b2097894c0d0071, 0x73178d1ff71d158f6473007150984b10553e7d73028f77d5e03ce45e2559e3f223e2f1f0730071553e758d1fa2eef8f7b8b9ed5ebb35bde6ece8ebe9ea7300a5, 0x84b66553e3c2c5dd5e064e4a37c16141fa3002459e322a3a300e2e1a3006d664373007110086e6744080071553e730a75591726087d782c3564080071553e, 0x87309500800710873553ea367990b7559260916778f346409007108553e444b6ea38403758d1fa2eef7b8b91dedbb7cbd24eca5ebe6eae8e9a3005d6d34a5, 0x7a8d1fa224f7b8a5fae6eee8ede9eceaeb55008fa32ca642a7efa7005442a56ba700716e8403a6007167990b2659a3003ed25a36fa772422595500acadae4c09, 0xac00b9bba7007108095055106e675442ef5a6ba234028355007150080955167a8d1fa2f7b81d14e6e7e8e9eaebecedeefa546e840b2c7d550071500809558fa7, 0x59172378ae0071acd25aad106e6742ac006d6641ad0071ac6d66544a416e99ef6bc2ca0bc059bec9a7c7c8ac0071106e674a4298ef6bc2ca0ac059bec9a7c7c8, 0xbb0071097a5917027d8f26bb00080955adac42b97a5917237db90071ae08090a258f7d021d1fb90071550809ac3ed2d35a37ad105e42ae257d171f15d4ae007a, 0x55acae25c6e5ef1535b9840800ae550809acbb6bc2a2ca35c017be78842559c9a7c7c8250071ae550809acad10b9b15e2c35e6bb0aee8fed02ec1febb8eae8e9, 0x1f028f830a2b59237d0d9b6a0f450071105e54836b898b45570d405c940f0d0071105e54832018b0aa574c0d7b402a946b00b81523785500b2b3b45125000809, 0x7c2d194e33a894521b9f7b281900713e1f027c2dd210a99b6a13603140a88651199f7b281900717d105e5483254f0a952d0d9b6a0f5c00714fad10355e544255, 0x21f157d2698058a6a070500d24e65130561f57b5f292f38960500d260653a65008377225200714a2e98950a51007125453e4fad105e5442551f740223837d5c, 0x254a422c3e3d2e5d95240b7c141f1e8e5812531aa085323f7b9328190071106ca8124d6912006e67421500254fad453e195105070005b8740500713e3d104f52, 0x1938343d3e1900710799150b5923a310ac255d7741141f1e8e58242f53ab4c699a0c3800710b6c9d0e2f0077241a6c970e2400827b3f299324007108071510ac, 0x82507ac15194e4a42a6848d1ff7b814527c3426044d3b2a977b390660190094a03b3b0071106989040400712599a30b955923a61f7514777c2d4e000807ac25, 0x333300717810675c0f40912a9b330d5c00711094630f0f0071021e6d845461005aca5f00082519ef5ac2cac0be51190051b8babc5100c9a7515100c8c7510071, 0x7119092e1f027308919d321a886300711f0825334f34a6525402a55c00711f190908617352105e442367785c982d336328919d311b8833009c7f186300929b, 0x7119d50825515f09cbcccda7ce1fcfd0d15c353c52021e73a55443226e8e581c2f1a823f62930c1c007119091f02731e08992e6330289e801c1c00909a3030, 0x2d981c002419d5d61cd71f0825515f094fa6442f30004e672f007119d5d61cd71f013e0825515f093d2e52021e735d7d4f544322678e58242f53ab4c699a0c24, 0xc572016e5e4f2e73050100711909d5d61cbdd71f3e5a0825bfc1c3c4c5720144f8671e4f52732d0a980100711909d5d60825515f1c3ed7011f2430617333520a, 0xad7d54d5d60b6e353ed7ded8ddd9dcdadb240008710125e564acad3702811c003c3d3e190001080800b6b7b556080071082519d5d6091cbd3e5ad7bf1fc1c3c4, 0x35d78885473aaf0e00190c3f30760e0e00d5685b47300062930c0c00548c8a492d0001d53e356729903fa491470e68290019290c91623f2900017108df021e6d, 0x5000819521c050500080509ac4507373e05000871010e818d1f2ef7a721acad45050500d6bdd721007108011952021e6d66ad4b7d5422d5d624292d210e67b1, 0x871190e520516021e2538075d144a422c15228e3e582e1295531a0ba085323f7b93281200080519b81f74792c38165077a30e000871190559b81f79ad020a77, 0x230b0071080119050e520bd5644f141f16021e5d54228e6e58af1a8882323f7d0c0500017108190e520512818d1ff714d425d3502c1599a3100b5d7a41a10b00, 0x118746110011137011000815500712000823597974278f0e0005715e84030c0005080b1f161e25788402233474020071054f141f02a65d5402000508b81d7884, 0x9706396002000c03030071050811b8a723780312d521030005087101c60254830e780312d60964794f34993b3ed84b36d97cda2adbdcdddedf9d53396f766020, 0x108020571818d1ff7b8a70b2152acad0710b123425578e6e72b8f0d0a7e9b0300017108050203818d1ff7b8a72152123625072f344a427c8426043b4d2a7b, 0x8830e000c026d0d000609090004540c000b0606000a05780b000704080e0a00030502610800b8070700050408a7237806d5210700020803ac07170600030c04, 0x8240310f9802000804570400020c08090bb08b18080009106709000d711010000902050d0a0e0b0706044b980f401120888248090007060c0804878b4611000c, 0x2010b091b0100040103af010009030b1703000706040e050d0a0288]
private def chunks_12 : List Nat := c_12_0
private theorem chk_12 : checkSymLeaf 666115 1568544 autsM_0 autsA_2 autsB_12 specs_12 [] 8 8 255 63 171 43 ptags_12 chunks_12 = true := by decide +kernel
private theorem solve_12 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1568544 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_12 hmM_0 hmA_2 hmB_12 chk_12
private def autsB_13 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_13 : autsB_13.all (isAutWord 7 1308832) = true := by decide
private def ptags_13 : List Nat := [0x5e4710005e27101801718b1000f18b, 0x526810005e4810005e671000526710, 0x5e4910005a491000564910005e6810, 0x5ed210005ab210005e691000526910, 0x564618005e2618005ed310005a9310, 0x5a661800526618005e4618005a4618, 0x564818005e2818005aa618005a8618, 0x5a491800564918005e2918005aa818, 0x5a8918005e6918005a691800526918, 0x5a9318005ed218005ab218005aa918, 0x5a452000564520005e2520005ed318, 0x5a8520005a652000526520005e4520, 0x5e472000564720005e2720005aa520, 0x5a8720005e6720005a672000526720, 0x5a492000564920005e2920005ec720, 0x5aa920005a8920005e6920005e4920, 0x5a9320005ed220005ab220005ec920, 0x52662800564628005e2628005ed320, 0x5e2828005aa628005a8628005a6628, 0x5aa828005a8828005a682800564828, 0x5e2730005a9328005ed228005ab228, 0x5a8730005e6730005e473000564730, 0x5ed230005ab230005ec730005aa730, 0x5a9338005ed238005ed330005a9330, 0x5ed340005a9340005ed240005ed338, 0x9106201005ed348005ed248005ab248, 0x91462010b9062010b10620109906201, 0x9c462010b9462010b14620109946201, 0x9988201091882010a4862010b446201, 0xb44a2010944a2010b9882010b188201, 0xbd4c2010b44c2010bd4a2010a48a201, 0xbd682010ace22010a4a220109ca2201, 0xbd083010acc83010a48830109c88301, 0xa9ca301099ca301091ca3010bd48301, 0xbd0a3010acca3010b9ca3010b1ca301, 0xacce3010a48e30109c8e3010bd4a301, 0xbd683010ace23010a4a230109ca2301, 0xaccc4010ba0c4010aa0c4010920c401, 0xacd04010a49040109c904010bd4c401, 0x9a4e5010924e5010bd684010bd50401, 0xa48e5010ba4e5010b24e5010aa4e501, 0xbd525010bd125010a4925010bd0e501, 0xbd685010ad225010ace250109ca2501, 0xba506010b2506010a25060109250601, 0xacd26010a49260109c926010acd0601, 0xbd686010ace26010bd526010ad12601, 0x9c907010b25070109a5070109250701, 0x9ca27010b45270109c5270109452701, 0xbd687010ad227010ace27010a4a2701, 0x9ca28010bd128010acd28010a492801, 0xace29010a4a290109ca29010bd68801, 0x240000000c000000040bd68901, 0x64000000540000003c00000034, 0x11400000094000000840000006c, 0x594000005740000056400000554, 0x5d4000005bc000005a40000059c, 0x9a40000099400000774000005e4, 0x9e4000009cc000009b4000009ac, 0xa4400000a2c00000a1c000009fc, 0xab400000a6c00000a6400000a54, 0xaec00000adc00000ac400000abc, 0xdf400000de400000dd400000bb4, 0xe5c00000e3c00000e2400000e0c, 0xefc00000ef400000e64]
private def c_13_0 : List Nat := [0x1a8dc2c4900122926c0a0e2910009c4c284a3d000d86cb89eaf67938c261b0f2c1e60037a2806e30000dc603003399ed068b49a6d4230a89897790019cf47abfda8f37f3c1e4d4, 0x501205800603040ac10025d32090d2e938220eabe000021bfdfe00211113cff003399ed068b49a6d41484c366a4b90dfc0001b8cdc29018005852350a4de8a0180c002d231312e2d, 0xc0c868c10180050940d01908184bae0124a5d089445f2c23c30000d060a85a60acc66984b0b83aa05d88830006130c0ab3000a1280621bfc842c42400a8c12f959443c110fd66b2, 0x228de06470d10a220d265305e11000de8a03238685f42a79441a170951819122d44400158cd1aa11287400f44880c3000341b124286733da0d16934da82d019f9fc6f452305875, 0x341b19ccf68345a4d36a0b410130da5d601d1d3d996ca3f03410004bac07a1d001b0d06e719bd147e03238685f510750a9e12888ea3c1fb34ceba048212e9d57314ac4d592b09008, 0x78304eaf12f958aaa21611474835b100100042a5c80095b2e81c2c00355ac25001b84c936709d28e337a291a7e03240448515908669f3ab0040192a2897059100006434608880091, 0x219d4582b0d2e0323a3932d940d0c8011683158ac002c1ba2858006704c369758074743e650b0006f450184000370204e2649b399ed068b49a6d47938cde8a101f80cd739a404a15, 0x986d2eb01d3d9e2f0128acd06c0ca48320013b5cd44315800dc180421c56271308126f204000dc180421d22ce67b41e4d16934da8200986c329715800d09143880261b0eac19c6c, 0x338863239bc182b32abc4ac961d071609a048b8000d0729c5a006704c3697580ac74257b3c5e02b0033840050986c4ea452a5d606a2f8c874415f81400522894d582c003390e20, 0x499c44c05000219ccf683c9a2d269b50322c299b0f2ac028adc66f450b57409270ccea6a0a924962639ac968221da140a001614cf26c178c5062e4ba74a81c6097cacbb39ab47833, 0x78b9dd0e9753add8ee2b2e160170d8d012944d0702e000d930de34000c4a2994f118603f5329ccc33000c496222e265304511000b85b2eae04400229113c1900360e21500015b091, 0xb85032850b06d2e1700338543a518642c5637b000c190033854cf68345a4d36a28d60321a01984c02a86400310c9cc445177b399ed068b49a6d44b1415e98198a882a319391e0e6, 0x3b0582c001833560c72a13d825f2b2ece64021a7832003f3399ed068b49a6d47914c5eac168c42eba170249c974e95004c12f95976ad1e00800d76733da0d16934da825783c4e631, 0x180341ccd008e48abb1710002004f108624039abc025c008002cd76733da0d16934da825608512eb84c86c980946ab17430250341c846680480b1578709e9b00800285544050006b, 0x180400aa5594c06006c9e0040004014306a0ab399ed07900da2d269b505620719bd1401468c42e8521804007e6733da0d179009400d070b59a1f0c8049e626280400f23f009402d, 0x68b4826d36a06c5697580e9e2f7783e1f2fa7dbf1fa3d053307c23408140001799fc1e70489c5e802003cc027d008000212089f9b0d9713d5ecf21a1bc261e5800400016c9dc0451, 0x2809e46f450119ccf6834418b9038352e842a3006a573a03400321d2f41a0079b399ed068b49a6d4723c1ccf173bb1d0eb74ba8100000bccfe0f029c0e22902801e60107b399ed0, 0x3f82950cd5b03c1a6a3712c629e180fd18af10990a0c606801e6013f81404f237a2808ce7682064cf68344a89703ae4140f7a0a10c944783508b654068a2473aa54703c510340001, 0x34225440b33194eacd1f891040b0005c5082478e02e0040a386c1700069282451164c2900b000962f3a850006a370bc24007980404f2029bd1404673b4103267b41a2544b81d720c, 0x2480c00ce6cb94f0da7236db8dd6f37dc0e1288b15408003cc02026733da07f07815e4d1691bd14d302351da08128c8a89703ae4140c5b335500d349b424140b1d5fed70b82c0a00, 0x26010128a5e01808000d930688a0201000ce67b41a246099bd145402019800b000152293130200002008140a000803c228002801e6013f83c04050180800d93c020067b2892d52b7, 0x7da05f81d7e82000ce67b41a207038019ccf68349a606228a8ea6a6a011603a1f3c5ecca663c01866050c8f47c25869445962240c007000106807020012e760382408c803000681b, 0x31810000102808106a0ab399ed001bc8160768b480cd321b5102046b8ad6025101bc74be0701c0001798080a086733da0037902c0ed169019a6d4022c074f17bbc1f0327ca29f427, 0x20081de801000040af338804000102a440400008080a070181002006733da0d16934da80405819602a1d3c5ecf019228462965330d46e0619814453d1f0624b57941929c]
private def chunks_13 : List Nat := c_13_0
private theorem chk_13 : checkSymLeaf 1581345 1308832 autsM_0 autsA_1 autsB_13 specs_13 [] 8 9 511 63 109 43 ptags_13 chunks_13 = true := by decide +kernel
private theorem solve_13 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1308832 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_13 hmM_0 hmA_1 hmB_13 chk_13
private def autsB_14 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_14 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3)]
private theorem hmB_14 : autsB_14.all (isAutWord 7 1547936) = true := by decide
private def ptags_14 : List Nat := [0x5e4710005a4710005e27101c00f18b, 0x5e2810005e8710005e6710005a6710, 0x5e6810005a6810005e4810005a4810, 0x564910005e2910005e881000568810, 0x5a691000526910005e4910005a4910, 0x5ed210005e891000568910005e6910, 0x5a4618005e2618005a2618005e9310, 0x5e8618005e6618005a6618005e4618, 0x5a481800564818005e2818005a2818, 0x5e2918005a2918005e6818005e4818, 0x5e6918005a6918005e4918005a4918, 0x5e9318005ed218005ed11800568918, 0x5e4520005a4520005e2520005a2520, 0x5a2720005e6520005a652000526520, 0x5a2920005e6720005e4720005e2720, 0x526920005e492000564920005e2920, 0x564628005e2628005e9320005ed120, 0x5e2828005a2828005e4628005a4628, 0x5e6828005a6828005e4828005a4828, 0x5e2730005a2730005e9328005ed228, 0x5e6730005a6730005e4730005a4730, 0x5ed230005ed130005e873000568730, 0x5e9338005ed238005ed138005e9330, 0x5ed148005e9340005ed240005ed140, 0x8906201005ed348005e9348005ed248, 0xb9062010b1062010990620109106201, 0x94462010b9462010b14620108946201, 0x91882010ac462010a44620109c46201, 0xa44a2010944a2010b9882010b188201, 0x944c2010bd4a2010b50a2010ac4a201, 0xbd4c2010b50c2010ac4c20109c4c201, 0xb5083010ace22010a4a220109ca2201, 0xb9ca3010b1ca301099ca301091ca301, 0xa4a230109ca23010b50e30109c4e301, 0xb20c40109a0c4010920c4010ace2301, 0xbd504010b51040109c904010ba0c401, 0xbd4e5010ba4e5010b24e5010924e501, 0xb5125010a49250109c925010ac52501, 0xa4a250109ca25010bd525010b552501, 0x9a506010925060108a506010ace2501, 0x9c52601094506010ba506010b250601, 0xa49260109c926010ac526010a452601, 0x9ca26010bd526010b5526010b512601, 0x9a50701092507010ace26010a4a2601, 0x9c907010ba507010b2507010a250701, 0x9ca28010a4a270109ca27010b510701, 0xa4a290109ca29010ace28010a4a2801, 0x240000000c000000040ace2901, 0x54000000440000003c00000034, 0x94000000840000006c0000005c, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x1cc000001c4000001b4000001ac, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5e4000005dc000005bc000005ac, 0x7ac000007940000078400000774, 0x80c000007f4000007e4000007cc, 0x8a400000894000008340000082c, 0x90c000008ec000008dc000008c4, 0xabc00000ab40000099400000914, 0xcd400000bcc00000bc400000bb4, 0xd0c00000cfc00000ce400000cdc, 0xe0c00000df400000de400000dd4, 0xe6400000e5c00000e3c00000e24, 0xf1c00000f0400000ef400000ee4, 0xf6400000f4c00000f3400000f2c, 0xfbc00000fac00000f9c00000f7c, 0xfd400000fcc]
private def c_14_0 : List Nat := [0x600296e8d48a04a0c156a6cb0711e249424b1b09116542cac1527b0981ccc860080400392d234a0ad2c1c47892509256e00562b4b2ad002d96e5c5b0017c271e19e30003e9f83317, 0x1cbe848fb469404200339c442450d28c340057ad8b4be4081d44242eac8523c3381c00b85c97c48005b1697cbf6014182ad4d960e23c4928496365a22ca807000116c5a5f0e430bf, 0x1e8a11a840d3055a072306800432bb700e716e93470920d001369c2701c01170c4617c045b0e4b401578480e9259134343119a288a212ea34a03608269544400800f475220d800be, 0xc460021a050904421422c942486e01dba4d1c13c1cae56110a2364cabc20010045c300a121200e4d3508542b229879044e26260e8b009838cc8f2003800242e88401185f2fd80b3, 0x2306c6c104d11154111e19c1e006431d8c1c4193d86c50700004be5fb018232499ac721b80289fe227f3f010005f0f450680100002f90702004b30080004f6010001f09070017d17, 0x5fb0010dc6e8e526b3039289a3445090ba8c0719434af28a0d242704000048a5f371ba0f1ca4d66460d04156444e8dc988e0d0002246191f0ea440d0017c640880004be341c85c58, 0x2c0b97c0e5fb0182dc6e969060f3e9f8ca3333a3016b42e1510ca01004c28a9078001072079495e0f001a0e41d0d00198e50d83800025f021ec0e1ca4c10006d36c640e002f88202, 0x390e6080040610bb5e1f4fc13010017cbf600041002341c836c15681c8c01002f97ec001020d693390b81c1b60b71ba5a41ab43458292041e49462c8780200020e41b56868a481, 0xc057cfd7e3e1ef0281c120b0683808723f4984c0072510fc5465078012aa622038000180bf5f8f87baf97ec060b0d8ac663c0a070482c1a0e02039186c721a320ca104aa988807, 0x73b71d0de74b7dd4e175b89d8e3768200eee3c01c000180bf5f807358897cbf60305f0f78140e09058341c043607040fc165283c3a651f04d200d5895828595701c00442aa502800, 0x221dd321001801547c080a000925911c4e00451c1968101825641c00180c2635d85800073584c367209800644339050000180be1eebe6e37dbc0d0000602fd7e3e1eebe5fb01ccc1, 0x77b05e00d78b85e4e279b8de8087a8d81c100380003015f3f5f8f87bc0a070482c1a0e025fb000ee006b0988c663850d6131708836c864b28e4a220858ce1c0789c064f40a308e28, 0x2403126b403018000e512ac90444d038004649a68a0445303800070180602be7ebf1f0f78140e09058341c051709289665004000030101c5d7cfd7e3e1ef0281c120b06838097ec0, 0x6600c000143a206002002f803017c3f6050a7bbf2070b824320b068380807170901dc00d8743e21118944c100a11122291542011031606228020080abe1a0e081fc0ca2599401800, 0x33b5c52d9098001e07043401e000781c10cf07800020307b381e000080d9a0f000341e11068000e08358c8d0110000e2e0a07800042506800425e0600006110400006013481c0001, 0x6a35828846c0a8d8d90d80176bc31050000f04344a0394684c000f6882944b32802800080380c26930a1222e0a12028000f01821a2d269940725a3945c14040c08448af5935078d5, 0x150bd3e1c049f416210291d7423448b03ea702800042f0e0a83a16418156062162a130822c88116801a8140007040c47083108000e08339a8621c0003c10070080c14d16934c7a32, 0x1c5c30090001c0a01018201a242403022848b81030b657870b41213818f26d3f8ac3c10462f478060003da20a0b01418b25093c0a000780c0e0105059a2130da34865742284041d, 0x50000e08008301a2424018140b4983c72135b214b65c1dad51c5f03000100605104042f06898608e401082600040e872b607800100a010f45414058000a021787012720d2b41400, 0x980016050884400585684400090e03c000a04824000b02ab41a000500e2e0c0002c0c8d058000e02050206484020e56c0b0000e2e0402000041105000040a010000c0505a895a1d, 0x383c10130a2d8b4920b0f13c1814a1d10811583948102c9bd4a2d008002808098140e0d078280601022d8b4921e2782c915daf01c2b36a24322d370600013038206214000441271, 0x10000601270040003028092c0300004160d2300800010121002000203014120280014040280c0c1105854c479549640600020580c00008196604000280801008000a030082c180d, 0x20082808170080002090a1d80200008140497]
private def chunks_14 : List Nat := c_14_0
private theorem chk_14 : checkSymLeaf 746529 1547936 autsM_0 autsA_0 autsB_14 specs_14 [] 9 9 511 63 121 50 ptags_14 chunks_14 = true := by decide +kernel
private theorem solve_14 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1547936 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_14 hmM_0 hmA_0 hmB_14 chk_14
private def autsB_15 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_15 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_15 : autsB_15.all (isAutWord 7 1544096) = true := by decide
private def ptags_15 : List Nat := [0x5a4b5000564b50000570630002f14b, 0x5e8b5000568b5000526b50005e4b50, 0x526c50005e4c50005a4c5000564c50, 0x5ed250005ed150005e8c5000568c50, 0x5e2f58005a2f58005e935000569350, 0x568f58005e6f5800526f58005e4f58, 0x5a3060005ed258005ed158005e8f58, 0x5e706000567060005a5060005e3060, 0x5e9360005ed260005ed160005e9060, 0x5a4e6800564e68005e2e68005a2e68, 0x5e6e6800566e6800526e68005e4e68, 0x5a4f68005e2f68005a2f68005ece68, 0x5e6f6800566f6800526f68005e4f68, 0x569368005ed268005ed168005e8f68, 0x5e5070005e3070005a3070005e9368, 0x569070005e70700056707000527070, 0x569370005ed270005ed170005e9070, 0x569378005ed278005ed178005e9370, 0x5e938000569380005ed180005e9378, 0x63182000531820004b1820003b182, 0x5b982000539820004b9820006b182, 0x6d982000659820006518200064982, 0x52a020004aa0200042a020003aa02, 0x4ba020006aa0200062a020005aa02, 0x6520200064a020005ba0200053a02, 0x4b282000432820003b2820006da02, 0x6b282000632820005b28200053282, 0x4c2820005ba8200053a820004ba82, 0x64b020006da820006528200064a82, 0x543820004c3820006db0200065302, 0x5190a0004990a0004190a0003990a, 0x3a10a0006990a0006190a0005990a, 0x5a10a0005210a0004a10a0004210a, 0x5410a0005b90a0004b90a0006a10a, 0x6b18a0006318a0005318a0004b18a, 0x6d98a0005b98a0005398a0004b98a, 0x64a0a0005ba0a00053a0a0004ba0a, 0x4c30a0006da0a00065a0a0006520a, 0x4c38a0006530a00064b0a0005430a, 0x6519200054192000539920005438a, 0x5aa1200052a1200042a120006d992, 0x6521200053a120006aa1200062a12, 0x64a920005429200053a920004ba92, 0x5431a000543920004c39200065292, 0x53aa20005439a0004c39a0006531a, 0x652a200064aa20004c2a20005baa2, 0x543a20004c3a20006daa200065aa2, 0x6db2a0006532a00064b2a0005432a, 0xffc00000ff4000543aa0004c3aa, 0x10240000101c0000101400001004, 0x110400001054000010440000102c, 0x113c000011340000112c00001114, 0x1174000011540000114c00001144, 0x1544000013240000119400001184, 0x1774000017640000155c00001554, 0x19a400001994000019840000177c, 0x1a04000019f4000019d4000019bc, 0x1cc400001ba400001a2c00001a1c, 0x1cec00001cdc00001cd400001ccc, 0x1ddc00001dcc00001dc400001cfc, 0x1df400001dec]
private def c_15_0 : List Nat := [0xec89e9eb0200e74d0266ecd2e889eacacdcec9d0c5c78900e702e80200e74d66d2cbe902cdced00200e74d89edcac3c4c6c9cb00cbe7668900894eeeef06f04e, 0x65422cb727002b2727003127b627000268ee12664e4abe9a895f3bdb591380c5911d1b2c7f80009c9d06c5004647c18900eeef06f06600ee114d00e7024d66e8, 0xf10780f007778127800024e68ee4d12806c51b62789392fbedec159313aa51cc3a9c50c159f852368006c512726b6002f26de59260039d8b35431c1462762, 0x7446bf47851d21d7afad770a400068179a1a1b9c47004647c24600684e805f3449ee4d665865332b6a6f82460cbfa3404000de6f6f000f1074ee8000120f7410, 0x33382b6a1000a45ddbb561bc0d437cb9079396136a00024a106a581000024a684d776a83a37d6a0016079a98901b7d000d7da1070321996a00024a80685f4940, 0x2141a7100002684e3bdb59102c39bb38433c29661194b091481341b81000023b684e1038ee4d121158331000ee1211731100db603800023bdb684e4561bc3c10, 0x17740f5f6c3b410002384a3a6c630f170002800f10684e4934468c5e72173a08db5978401405010100141b9c4000ee12210002684e4a403b10493447467fbf1d, 0xa06100028c583adb61080e836a00104e476c80214145604700022c583a43bc6000518c0f6408951a1b9d58000210684e493446510f805e3a43bbbc4547000238, 0xd85353000e087c74003637b373000f56570e7c080797570047a62180104e616a39610002414e6c0f7460a66a613a640ea81c23af610002db61770e0ba79f1c37, 0x4100018c6a3d2a4f7441002139735650172ca60ea02223af10004e6810016c513401002101414701000f4710684ea6612a44ba483357738c7472532ede6e4700, 0x384e00021d0ec3aa792e4e006c21108c4e381763504225a6d8780b057a81284200016c108c4147a64e3d2a75744e005ca30e4e0045584243bc47006c41a64560, 0x637a470ba63000d852520002014a4c50754e4f0001024e5f3b3fdbdc3859662e91dd4e000201424a4c50754e5f3b3fdb38594d112e543333000201214ea63b3f, 0x36a6db8c0e7808050b881300023a43bbbc45330002014a4cbf30000102300f6c5f4a4c3b3f69db384e59668b91131300334f6c215255362e8cdec25978302505, 0x11348116cc00f4b165075178c089b1a1b9d16000f1036521700016c0f1348c011173eba5da43347451f64107b0d1683160013306c0f215e726b4252553325, 0x50c32e791600de6d130013481116255f0f1711000102164c4a75506b13481117322ede59783ba61d0e0baf170001024c52328a087f1d0e9e320002013b3f3825, 0x6c0f2171175b131047418ca6502ed8780b057a8128583d2a75740500521355712e1700010216ee66125f3b3fdbdc91c3c4ddc6c81600024a1113255fa60f1d71, 0x447810629307039d0300142f8c1000020552d8d90f5e6b713a490e3438da722a8c8e080800020f49465ca3b86b0e333a85b40814920e00058946490b00011116, 0x6d59774934c25531080ec3e0e1e2e3e4e5e67a1504857e220400cdce0e000205c2cfd1aad3d4d5d61504857e2423ae0800020b050f085e6b713a490edb385972, 0x4d8d0708000527340700ee4d1276040005035104d8527734395b13277353b32c31088e078f2b9784190d09ab0300050bc3148522aca0240800020526362fdedf, 0x4dee125126653e2f6f06c3c4c6c8364b4835b7b13a0800050103ee125104ef664dcc0e082f6fcf86060c1ff1aa871806000986f0060600f20c090003ee125166, 0xc370935b1a01c030001050b03ee1251084d07b231667b0c044bbdabadbf1e090005010b0206c303044bee1251664d26653e820c08adbf1c080001050b020304, 0x159b9d1a0c0004057f85353126b30c00040549090004050607199b1a1b9d080003014c070003024a06000b0330040001050203ee4d661204514b06c308077bb2, 0x50607c167705a663c8519409b0600060b6b0b000b01030904050607ac200cc10d19149b9d1b0d00090b030105040706ac20a57f85352db10d00070605040c19, 0x10206ae01000402031d020004030120010008090604050c7f85c1a2352f29b304000d0606000b0a23060600060c0600090304]
private def chunks_15 : List Nat := c_15_0
private theorem chk_15 : checkSymLeaf 666115 1544096 autsM_0 autsA_2 autsB_15 specs_15 [] 8 8 255 63 126 31 ptags_15 chunks_15 = true := by decide +kernel
private theorem solve_15 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1544096 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_15 hmM_0 hmA_2 hmB_15 chk_15
private def autsB_16 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_16 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19)]
private theorem hmB_16 : autsB_16.all (isAutWord 7 768928) = true := by decide
private def ptags_16 : List Nat := [0x564b50005e2b500006c0630003c063, 0x5eb250005e6b5000526b50005e4b50, 0x5eb258005eb350005a935000569350, 0x5e2d60005eb358005a935800569358, 0x566d60005e4d60005a4d6000564d60, 0x5e2e6000568d60005e6d60005a6d60, 0x566e60005e4e60005a4e6000564e60, 0x5a936000569360005eb260005e6e60, 0x566f68005e4f6800564f68005e2f68, 0x5eb26800568f68005e6f68005a6f68, 0x5e3070005eb368005a936800569368, 0x569370005eb270005a507000565070, 0x565078005e3078005eb370005a9370, 0x5e707800567078005e5078005a5078, 0x5eb37800569378005eb27800569078, 0x3a902005a938000569380005eb280, 0x3b1020006a9020005a9020004a902, 0x4b9020006b1020005b1020004b102, 0x5a1820004a182000421820005b902, 0x5b1820004b182000431820006a182, 0x5aa0200042a020005b9820006b182, 0x543820004c3820006d2820006aa02, 0x4a90a0004290a0003a90a00065b82, 0x3b10a0006a90a0005a90a0005290a, 0x6310a0005b10a0004b10a0004310a, 0x4218a0005410a0004c10a0006b10a, 0x4318a0006a18a0005a18a0004a18a, 0x4c18a0006b18a0006318a0005318a, 0x65a0a0006aa0a0006598a0005418a, 0x6e28a00065a8a0006d28a0004c28a, 0x5ba920004ba9200065b0a0006d30a, 0x4c3920006d3120005bb120006d292, 0x5421a0004c21a00065b9200054392, 0x4c31a0005bb1a0006e21a0006d21a, 0x4c2a200065b9a0005439a0004c39a, 0x543b20004c3b20006e2a2000542a2, 0x100400000ffc00000ff400065bb2, 0x102c000010240000101c00001014, 0x10640000105c0000105400001044, 0x108c000010840000107c00001074, 0x110c00001104000010b4000010a4, 0x1164000011540000113c00001124, 0x1324000012440000123c00001224, 0x1564000015540000154c00001544, 0x15a400001594000015840000157c, 0x15dc000015cc000015bc000015ac, 0x176c0000176400001604000015fc, 0x17cc000017b40000179c00001784, 0x19840000188c00001884000017dc, 0x19d4000019bc000019a40000198c, 0x231c00001a1400001a04000019ec, 0x2374000023640000235400002334]
private def c_16_0 : List Nat := [0xbb6044516f038100bb6044cccdce9702cf2a807e87117e00898a2a298b2a00bbc202c3020080811f208280008f903e3f918f00bbc297c302970097d092939597, 0x18044600b52570049521152000a080b0057580b0a590a00c444035f65336000434733440001a9aaab0100bb9744608f80cccdce02cf2a7e3d81134765030200, 0x280012a571e1382121a9a9998597e812c524d0100c46b4d034d00332c55810094967e00802a57135152c4585900516f0358002a80520b52001b1a861a00022a, 0x128098338199731a0b0a49521e116c683d1950545748075c70243d00681f147d70270f710e7a742e57009a11194c11000805495f1e5200c4031a009293951200, 0xaf405ab04db2b3b423364e6c597e3826882600023d5a40019280afb0b2b3b436b5b6b7b8b97bba7e0055730559002c3655730336002313435f0323000201922c, 0x5f005c6237630002800192afb0b2b3b42640361e7c5a58233a384a683d34738883371d7b5f007679394e004663043d00735f1b380047651a3600020192802c3d, 0x827b633b37562045064300565dcb2063434145372000c9ca430055431b1b0002800192afb0b2b3b42640361e7c3a5a582338684a3d4e5f162b7b630d0e727825, 0x36001b3321511b000226019280af405ab058b2b3b423361e7c3a5f1a1b5543161d83230002405a8026580192afb0b2b3b423361e7c3a5f1a1b684ac5c6c7c83d, 0x685359558c83373b164556090900321d6a395609414537550039276d390068535906321d6a630e74318d842743008c83373b16624556060600349f4000425e04, 0x1e214246594e1d4c328c833716620d0e7278250d006853592b83321d2a5c0d0e74318d84271d00373b628d76310d0e742a004a68042a47511e21363d09090043, 0x801b449a684a9c1e3d9e36400949c40404006853c5c6c7c80d47511e218259363d040c43203b398c6a32040068535951474e1d06326a4c04040068530308656f, 0x750f07411f147f4f3e3f7a0e5d71270c000a520533650900020423011298992680c4601a58031e13380d684a9c3d9e4006003321516f03030002230112989926, 0x206042301129899800b49541e111909680900020423011298992680060b491e1165096c68194c0c3a345748075c70240600650c243b3c707d071f480c0065, 0x736b210c0008090b0b0002030401066018104d0900020304010644815110080001a3060001ac040001ad03000280012623040609c4601a58031e1338424a0801, 0x6a40a0005090a0900c1610a00090206c00900090301bf0900090403be0900090604bd09000102bc09000c090805050008090a09000201040c2c18650c000306, 0xd0203990200030d02980d00010d0d00a3ac93950d000a0204b30a000a0301b10a000a0204b00a000103ae0a00060403a70600060403a6060001060aa5060001, 0x509180d682f544c3a34465766070f413b7d17710e747a2e0100020b069a2f544c220d000b030550466771170a0003055b0600060a020b09a8b4114642340300, 0x90b03056804542d50426670140d0009060b03053446500a040e667014040009060c0305683a04347a6e640f66701504000609012e358e04000104060b03080c, 0x201225428a22985300200020906a10200020609a0020004021002009a9b9d10000b090a504c2d0d0004029a0a00050b0c06096804542d0a0d0f0e777a350400, 0x208018501000d042808000208300200070b5408000d060422070007024b02000d02020010080c0707000d101000050304060b6622024254691c100006040b, 0x102030d170100070b42030002050367020002100e020002040200040b0a0609082254772d357a04000b090a506a2d0800100c0f02]
private def chunks_16 : List Nat := c_16_0
private theorem chk_16 : checkSymLeaf 1581345 768928 autsM_0 autsA_1 autsB_16 specs_16 [] 8 8 255 63 134 37 ptags_16 chunks_16 = true := by decide +kernel
private theorem solve_16 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 768928 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_16 hmM_0 hmA_1 hmB_16 chk_16
private def autsB_17 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,5,6]]
private def specs_17 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_17 : autsB_17.all (isAutWord 7 1043824) = true := by decide
private def ptags_17 : List Nat := [0x5e2b50005a2b5000562b500001b04b, 0x5eab50005e6b50005e4b5000524b50, 0x5e9250005a9250005eb150005ab150, 0x5eb158005ab158005eb350005e9350, 0x562d60005e9358005e9258005a9258, 0x526d60005e4d6000524d60005e2d60, 0x5e4e6000524e60005ead6000566d60, 0x5e9360005e9260005a926000526e60, 0x524f68005e2f6800562f68005eb360, 0x5a9268005eb168005eaf68005e4f68, 0x5a307000563070005e9368005e9268, 0x5e9270005e9070005e5070005e3070, 0x5e3078005a307800563078005e9370, 0x5e9078005e5078005a507800525078, 0x5e9278005a9278005eb178005ab178, 0x5a9280005eb180005ab180005e9378, 0x3a902005eb380005e9380005e9280, 0x431020003b1020006a9020005a902, 0x539020006b1020005b10200053102, 0x421820003a1820006e1020005d102, 0x531820006a1820005a1820004a182, 0x5d182000439820006b1820005b182, 0x6aa0200062a020005aa0200052a02, 0x4290a0004c3820006e3020005d302, 0x4310a0003b10a0006a90a0005a90a, 0x4390a0006b10a0005b10a0005310a, 0x6e10a0005d10a0005c10a0005390a, 0x6a18a0005a18a0004a18a0004218a, 0x5d18a0004c18a0006b18a0005b18a, 0x6aa0a0005aa0a00052a0a0006e18a, 0x5d30a0005c30a0005d28a0005c28a, 0x53a9200043a920004c38a0006e30a, 0x5c31200053b1200043b120006e292, 0x43a1a0004c3920006e3120005d312, 0x53b1a0004bb1a00043b1a00053a1a, 0x53aa200043aa20004c39a0005c31a, 0xff40004c3b20004c3aa0004c3a2, 0x101c000010140000100400000ffc, 0x1054000010440000102c00001024, 0x11340000112c0000111400001104, 0x115c00001154000011440000113c, 0x1554000015440000132400001164, 0x15a40000159c000015840000156c, 0x189c0000188c0000188400001764, 0x1984000018d4000018cc000018b4, 0x20fc000019b4000019ac00001994, 0x21540000214c0000213400002114, 0x225c00002244000022240000220c, 0x22b4000022a40000228c00002274, 0x231c000022f4000022e4000022cc, 0x23740000236c0000235400002334, 0x243c000024340000242c00002424, 0x246c0000246400002444]
private def c_17_0 : List Nat := [0x140022143f27151400554a141400223f2d345c08716614220022152708712200322b5a770827004b5615150022271456724561082200d42d3478d400677215d4, 0x450087212032686a10320032123200696b103200944f2200cdce15004b67060e001501060006cd5f0d0e010100d0b4b5b67eb7075f15009da6a7ad141400d414, 0x7c24137313006e510707001468876721616a7d0f770014874f6777204c69054f0014672021614c7d050f6b77003e405a61002120855a00143201454f004b4637, 0xaf9799350014870720322161777d11696b0f07000e674b15cf0107600700144422874f68773210456a0c274c7113193507591d070014875418012707681d1059, 0x6315d00e680700144287326868006321208340417d110f6b68001447153582938a4f61424200516106610067721761004b5617510035ad8c83164f00adae9495, 0x5a15cf624622440c014c13600700873f415a28624606430034377f2800143547638c8315d029188b8e43282a75110f7c1800d010127c2a00292a8e2900140747, 0x141318d207823f84878d28191800d38e2800b415d0d11800062a1210467138767a2f26531200148707823f84216422442d345c6201130014870741183f4328, 0x742b29940300150eb4565e09034d7d1a10556f742b299403000b0c5e1900130764674b01180014076482873f842113b4151262347f3c801825702d90301d9113, 0xa9a2b3aaa4aba5acc70707000704136772170700372e78130051372e5c07001487078248641318203221843e197d4c03110300150eb403040a727d4d0f1a716f, 0x17a54f61410700a0a1a3170096981300ad6347c8c9cacd3507cbc613c5c40700ad6347bdbebf9e9fc3cca0c2c0c11300ad6347b8b9aeafa89e9fb0b1bab2bbbc, 0x6d1d165418004041861d001b1f1e593b3c811b0014221f4c0d0b19362c5b1800141f4c44cf5f610d575056231c5c0d00030717001442359e9f471563d0079913, 0x545d1f1e1608816d391b79080007181dcf0d0e18001444220b19332c5b1d0014071844224c1f1e674b1d8601275d330881793a180014180e4567cf010c4c1b1e, 0xa0c4d1a555852292b94160003140e1f0d4c0c18001415cf4c0c16001703140e674b15cf01224408b7277b10b5b60e0014072244183f412d345c780601cf0c4c, 0x3e8d1a4a180200190540651b001716560e1b1a02555852292b94020017b41609025e713e020003160e1f4d181b0017b409025e663e180003170e1f16067218cd, 0x10002030505000815b4d0cd073f41090c0b05651f1e4e0500495d1f1e0a094e090002173f0d000314170e1f020d4c1d020003171656510e1fb4cd15d002191b, 0x20d0507031417623408801e6c110f7c76717a2f267009001702343c3d9208000506d007000115060001b405001402170d0522442d34785c01067bcf10b7b5b6, 0x29404000102172d020008050104010007170234080007140105030617028008041c2d91948f8831248907005c7804040006031f070007020d050612090600, 0x50117079b010002019c01000201048802000106031c01000517079a050002041305]
private def chunks_17 : List Nat := c_17_0
private theorem chk_17 : checkSymLeaf 1581345 1043824 autsM_0 autsA_1 autsB_17 specs_17 [] 8 8 255 63 112 27 ptags_17 chunks_17 = true := by decide +kernel
private theorem solve_17 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1043824 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_17 hmM_0 hmA_1 hmB_17 chk_17
private def autsB_18 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_18 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_18 : autsB_18.all (isAutWord 7 1022624) = true := by decide
private def ptags_18 : List Nat := [0x5e4b50005e2b500005c0630003c063, 0x5e9350005eb250005e8b50005e6b50, 0x5e4d6000564d60005e2d60005eb458, 0x564e6000568d60005e6d6000526d60, 0x568e60005e6e6000526e60005e4e60, 0x5e2f68005eb460005e9360005eb260, 0x5e6f6800526f68005e4f6800564f68, 0x5e3070005eb468005eb26800568f68, 0x5e3078005690700052707000565070, 0x5e707800527078005e507800565078, 0x5eb280005e9378005eb27800569078, 0x529020003a902005eb480005e9380, 0x531020003b1020006a9020005a902, 0x5b902000539020006b1020005b102, 0x531820006a1820005a18200052182, 0x5b982000539820006b1820005b182, 0x4c3820006aa020005aa0200052a02, 0x6a90a0005290a0004290a00054382, 0x4c10a0006b10a0004310a0003b10a, 0x4b18a0006a18a0004a18a0005410a, 0x5418a0004c18a0006b18a0005318a, 0x5420a0006aa0a0004aa0a0005c98a, 0x5cb0a0005ca8a0005428a0005ca0a, 0x5bb1200053b120005ba9200053a92, 0x43a1a0005cb92000543920004c392, 0x4c31a0005bb1a00053b1a0004c21a, 0x4c3aa0005cb9a0005439a0004c39a, 0x5cbb2000543b20005cbaa000543aa, 0x10140000100400000ffc00000ff4, 0x1054000010440000102c0000101c, 0x113c000011240000110c00001104, 0x1544000013240000116400001154, 0x1774000017640000155c00001554, 0x187c000017ac0000179c00001784, 0x18bc000018ac000018a400001894, 0x1be400001bc400001bac00001984, 0x1c3400001c2400001c0c00001bfc, 0x24540000244c0000242c00002424, 0x246c0000245c]
private def c_18_0 : List Nat := [0x3008063433b6c6e2b6d5d2a1a5e17362826683b003b431c6e006c6e2a6c008081018220613e36160e1362110c6563003e3615790a6100616315150080710101, 0x1a007178641700800101002f0181823b0317201a524b150e131665620c01000180204b151611621a00802f3b03574f6c2b1c6d5d2a1a5e174b28266817008d03, 0x152616620c6918571113651c00524b0e2600791f1f00524b0a1f002420571c007f710273757677171a151c1a007f711662114f1c0e6b1c001e1f6a1c00484b24, 0x13002d2e7013001c280c2420430e003e36160c62790a0c003e360e0c6918431113650c00032845440828009404280083334984878e868f8590911f001c524b1f, 0x3224841385130001717f73750276771a00011a181800011c1f8384928793860e8515134b18000e833384878685130c035226696b1e0e0083136f5f662c60670f, 0x1c008d8e8f130018011a0a2893921f777672740e00010a0e13931f920a000c24204313000113798388890a0a008a8b8c0a2420430a003e360a0a000161871586, 0x18030c000e020a00020a020001717f17020c02000c156132240c000c2432431611620c0018011a0a2893920e79130e009190131c0845373f0738400f13009544, 0x31291500131214353123295909545a19140014425909540b194614003a3d2313003c51060c000c0a070a000c0a18041100110c450c00110a0811000c1c11000a, 0x5b17001b0d47063006000d0f533d3a7810214a0f0035312514004130121200031c08450407050c39131430151617095c2329420c004d540b1700222756160035, 0x31c084507150c040513161d50065b094d0b7e13000c031c0508459697504e539a1299464a140f4d340927175b14000c171d17000c031c084507053d552906, 0x1001801020100031c0805459697014c98010001031c080c140d06373404797a7b7f7d7c0100031c080556120c450407150f130b095b1704004d587e100b3a0b, 0x110a0e01]
private def chunks_18 : List Nat := c_18_0
private theorem chk_18 : checkSymLeaf 1581345 1022624 autsM_0 autsA_1 autsB_18 specs_18 [] 8 8 255 63 78 24 ptags_18 chunks_18 = true := by decide +kernel
private theorem solve_18 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1022624 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_18 hmM_0 hmA_1 hmB_18 chk_18
private def autsB_19 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6],[0,2,1,4,3,5,6],[0,2,4,1,5,3,6],[0,3,1,5,2,4,6],[0,3,5,1,4,2,6],[0,4,2,5,1,3,6],[0,4,5,2,3,1,6],[0,5,3,4,1,2,6],[0,5,4,3,2,1,6]]
private def specs_19 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9)]
private theorem hmB_19 : autsB_19.all (isAutWord 7 2071200) = true := by decide
private def ptags_19 : List Nat := [0x526b50005a4b5000564b50005e2b50, 0x5e9058005eb450005e9350005eb250, 0x5ed358005e9358005ed258005eb258, 0x5e3060005e4d60005e2d60005eb458, 0x5e9360005ed260005eb260005e5060, 0x5e4f68005e2f68005eb460005ed360, 0x5ed368005e9368005ed268005eb268, 0x5e6f70005e4f70005e2f70005eb468, 0x5e7070005e5070005e3070005e8f70, 0x5e9370005ed270005eb270005e9070, 0x5e9378005ed278005eb470005ed370, 0x5eb480005e9380005ed280005eb478, 0x6a1020005a1020005210200042102, 0x5c902000541020004c10200043902, 0x6b182000431820006a18200042182, 0x5ca02000542020004c2020004c182, 0x4a10a0004210a000543820004c382, 0x4218a0006a90a0006a10a0005210a, 0x6a18a0006218a0005a18a0005218a, 0x6598a0005c98a0005418a0004c18a, 0x65a0a0005ca0a0005420a0004c20a, 0x543920004c39200065a1200065212, 0x4c39a00065a1a0006521a00065b92, 0x543a20004c3a200065b9a0005439a, 0x543aa0004c3aa00065ba2000653a2, 0x543b20004c3b2000653aa0005cbaa, 0x110400000ff4000653b20005cbb2, 0x14340000133c0000132c00001324, 0x188c0000187c0000187400001654, 0x1aac00001a9c00001a9400001984, 0x1ba4]
private def c_19_0 : List Nat := [0xd805a3c4e8f0a2cfa17e101323a73f84f63c8b36004c9f123459f42fd6020b58cd00c20064d5e1e3b6356a0263a0304001830830101ac081, 0x4802088625ac3720400265041e070d00800469486820018e12cca2d811313d52ada206788c824ce2003689b776f091000174f119011a0400, 0x2cceb072bb5b1600c4419357882402d0b0eb05804c8c68b5eb0392004c9ed9000c44414c9f11048f00c73e944003c8722500993e24695168, 0x1430dd29e3520048a990b1b3e81b156a8a9160296f922679b640255b12354d1de90016326881601ad327c4f0096d91cfa52c00b122758b00, 0x70a4a5542008a2cfa1791009109ec99959e00856acc194f21017f02848021163269ade491cb98c791618002d2287db7724002dfee7ca65da, 0xf20c0720a1404222440163090f118e05e21220112142010af61a5080d1a97210091891788488042a153e53b50800e1a02900c49927e183be, 0x4001b991cc17404001dcba6c58022141b4742c1801e64d5e1d5ec1416008f6ee0f8f0dc14b3c326880b867a38f06010eb4858078060c003, 0xa874884a6a2d1c9a2a39f2e8318401be4d3504406dddbc210002c7053e5f263583c0348c14085003878e003c913b23c057b05078006e4175, 0xc31c281000929f0a0058408001821c153271f1c2707a6ce5a96a060aa73868401b4204000818b1c3e39008246cd9c6c20007b858e0a9d34a, 0x20830100076820010170829938106d8913ac04004040e0a74c54a566e481800608241768de260ea59a81184903000c10482ed1bc02993e2, 0x80960200084740400108f0100]
private def chunks_19 : List Nat := c_19_0
private theorem chk_19 : checkSymLeaf 746529 2071200 autsM_0 autsA_0 autsB_19 specs_19 [] 7 7 127 63 75 23 ptags_19 chunks_19 = true := by decide +kernel
private theorem solve_19 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 2071200 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_19 hmM_0 hmA_0 hmB_19 chk_19
private def autsB_20 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6]]
private def specs_20 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private theorem hmB_20 : autsB_20.all (isAutWord 7 2081952) = true := by decide
private def ptags_20 : List Nat := [0x5eb250005e2c50005e2b5000057063, 0x5e9358005e4f58005e2f58005e9350, 0x5e2e68005e9360005e5060005e3060, 0x5e3070005e9368005e4f68005e2f68, 0x5eb278005ed178005e9370005e5070, 0x3b182005e9380005ed180005e9378, 0x6b2820003b2820006aa020006b182, 0x5d3820005cb82000543820004c382, 0x4390a0006a10a0006990a0003990a, 0x5438a0004c38a00043a0a0006b18a, 0x4c39a000543920004c3920006aa12, 0x4c3aa000543a20004c3a20005439a, 0x64c2a0005d3aa0005cbaa000543aa, 0xff40006543200064c320006542a, 0x101c000010140000100400000ffc, 0x110400001054000010440000102c, 0x114c0000113c0000112c00001114, 0x1984000018740000154400001324, 0x1ccc00001cc400001ba4]
private def c_20_0 : List Nat := [0x300819c04006864a0c002068918c040049046a431801240810060dca7ee5c0174f1f3d020249b7e6224382e5dcb7af9c80830a0808924c44, 0x58b478500118312a1001464cca840068183000ce115cbc9030004e1a200c0020674f0504001043e8028300062c690081000500100051c100, 0x6a54180040c205322c3071420300029d408128c8114c200275020184429060d1488500327068c000809944304aa562c580449450c001068e, 0x2020c080084da352a0c00302141000208e01000411906000832cd9b970200103084c334]
private def chunks_20 : List Nat := c_20_0
private theorem chk_20 : checkSymLeaf 666115 2081952 autsM_0 autsA_2 autsB_20 specs_20 [] 7 7 127 63 33 12 ptags_20 chunks_20 = true := by decide +kernel
private theorem solve_20 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 2081952 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_20 hmM_0 hmA_2 hmB_20 chk_20
private def autsB_21 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6]]
private def specs_21 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private theorem hmB_21 : autsB_21.all (isAutWord 7 2081952) = true := by decide
private def ptags_21 : List Nat := [0x5eb250005aab5000526b50005e2b50, 0x5eb260005e4d60005e2d60005e9350, 0x5e9368005eb268005ed168005e9360, 0x5e5070005e4f70005e2f70005ed568, 0x5e9378005e9370005eb270005ed170, 0x5a102005ed580005e9380005ed180, 0x621820005a1820004a1820006a102, 0x649820005c9820006b1820006a182, 0x6a90a0006a10a0005cb820004c382, 0x6a18a0006218a0005a18a0004a18a, 0x543920004c3920006498a0005c98a, 0x5d39a0005cb9a0004c39a0005d21a, 0x543a20004c3a20006541a00064c1a, 0x6542200064c220005d3a20005cba2, 0x5d3b20005cbb2000543aa0004c3aa, 0x110400000ff40006543200064c32, 0x133c0000132c0000132400001214, 0x1464000014540000144c0000143c, 0x1544]
private def c_21_0 : List Nat := [0x88a0990ca0300121114032191860005f99008648901082850074cae0e1c00614243b2623038056b048900b864a60b800b1aca5005cbc5ae, 0x167c18200685136281b0b22993830600cc28808100850cc801495531262db29364419c1a0050d5e2804a606d32d144da914e70187001c289, 0x241450102004844461fc0032120802002890889fc58d1c50006187871c51d0700387b90e00303060019268cc98300d5b13060038c1435882, 0x1810c4c0800209b81000413806001862208006240809e0841ebe2c040152eede160800307]
private def chunks_21 : List Nat := c_21_0
private theorem chk_21 : checkSymLeaf 746529 2081952 autsM_0 autsA_0 autsB_21 specs_21 [] 7 7 127 63 32 12 ptags_21 chunks_21 = true := by decide +kernel
private theorem solve_21 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 2081952 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_21 hmM_0 hmA_0 hmB_21 chk_21

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
