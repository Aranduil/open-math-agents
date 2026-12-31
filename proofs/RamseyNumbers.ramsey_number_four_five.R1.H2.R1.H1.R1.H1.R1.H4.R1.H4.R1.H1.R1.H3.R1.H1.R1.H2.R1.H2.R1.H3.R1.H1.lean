import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 432800) = true := by decide
private def ptags_0 : List Nat := [0x4e04b0006504b0002d04b0005304b, 0x5c0630003c0630000f0630005614b, 0x1801738b1c03528b1c02d28b0006c063, 0x1403548b1400f48b1803538b1802b38b, 0x518710005d6710004d671000514710, 0x51c710004dc7100049c71000598710, 0x4a0710005de710004de7100049e710, 0x526710005a471000564710005e2710, 0x5e871000568710005e6710005a6710, 0x59a8100051a81000518810004d8810, 0x4de8100059c8100055c810004dc810, 0x5a481000564810005e2810004e0810, 0x568810005e6810005a681000526810, 0x518910004d8910005d6910005e8810, 0x51c910004dc9100049c910004da910, 0x564910005e291000520910004de910, 0x5e6910005a691000526910005a4910, 0x564a1000496a10005e891000568910, 0x59ac10005a6b1000568a10005a4a10, 0x526c10005a4c1000564c100051cc10, 0x5a4d1000564d10004ded10005a6c10, 0x564e1000520e10004e0e10005a6d10, 0x4a0f1000568e1000526e10005a4e10, 0x526f10005a4f1000564f10004e0f10, 0x5a701000527010005a501000565010, 0x51461800494618005e931000569010, 0x498618004586180049661800456618, 0x45e6180045c6180045a618005d8618, 0x564618005e2618004a061800460618, 0x5e6618005a661800526618005a4618, 0x45881800454818005e861800568618, 0x45e8180045c8180045a81800598818, 0x5a081800560818004608180055e818, 0x526818005a481800564818005e2818, 0x5e881800568818005e6818005a6818, 0x4d6918004969180051491800494918, 0x45c9180045a9180059891800458918, 0x560918004609180055e9180045e918, 0x526918005a491800564918005e2918, 0x5e891800568918005e6918005a6918, 0x5a4b18005a4a1800564a1800496a18, 0x55cc180059ac180055ac18005a6b18, 0x564d180045ed18005a4c1800564c18, 0x5a4e1800564e1800460e18005a4d18, 0x565018005a4f1800564f1800460f18, 0x55452000454520005e9318005a5018, 0x55852000458520004d652000456520, 0x45c520004da5200045a52000598520, 0x5e252000460520004de5200045e520, 0x5a652000526520005a452000564520, 0x2d4720005e852000568520005e6520, 0x496720004567200049472000454720, 0x45e7200045c7200045a72000458720, 0x5a472000564720005e272000460720, 0x568720005e6720005a672000526720, 0x5549200049492000454920005e8720, 0x4d8920005969200049692000456920, 0x4609200045e9200045c9200045a920, 0x526920005a492000564920005e2920, 0x5e892000568920005e6920005a6920, 0x5e2a20005d6a2000496a2000456a20, 0x5e2b20005e8a20005a4a2000564a20, 0x45ac20005e6b20005a4b2000564b20, 0x5a6c2000564c20005e2c200045cc20, 0x564d20005e2d200045ed20005e6c20, 0x5a4e2000564e20005e2e2000460e20, 0x565020005e3020005e2f2000460f20, 0x454628005e9320005a7020005a5020, 0x45a628004586280049662800456628, 0x4606280045e6280049c6280045c628, 0x5a462800564628005e2628004a0628, 0x568628005e6628005a662800526628, 0x4568280055482800454828005e8628, 0x45a828005988280045882800596828, 0x45e8280059c8280055c8280045c828, 0x5a482800564828005e282800460828, 0x568828005e6828005a682800526828, 0x568a28005a4a2800564a28005e8828, 0x564c280045cc28005a6b28005a4b28, 0x45ed2800568c28005a6c28005a4c28, 0x564e2800460e28005a4d2800564d28, 0x564f2800460f2800526e28005a4e28, 0x5a50280056502800526f28005a4f28, 0x454730005e932800569028005a7028, 0x496730004567300055473000494730, 0x518730004987300045873000596730, 0x4607300045e7300045c7300045a730, 0x526730005a473000564730005e2730, 0x5e873000568730005e6730005a6730, 0x5e2a30005d6a3000496a3000456a30, 0x5e6b30005e2b30005e8a3000564a30, 0x51cc300045cc300045ac30005e8b30, 0x5e2d300045ed30005e6c30005e2c30, 0x460f30005e2e3000460e30005e8d30, 0x496a38005e9330005e3030005e2f30, 0x5a4a3800564a38005e2a38005d6a38, 0x5e6b38005a4b38005e2b38005e8a38, 0x564c380051cc380045cc380049ac38, 0x45ed3800568c38005a6c38005a4c38, 0x5e2e3800460e3800564d38005e2d38, 0x5a4f3800564f38005e2f3800460f38, 0x56903800565038005e303800568f38, 0x5e2a40005d6a4000456a40005e9338, 0x5e6b40005e2b40005e8a4000568a40, 0x5e2c400051cc400045cc40005dac40, 0x45ed4000568c40005e6c40005a6c40, 0x460e40005e8d40005e6d40005e2d40, 0x460f4000568e40005a6e40005e2e40, 0x569040005a7040005e3040005e2f40, 0x5e2a48005d6a4800456a48005e9340, 0x45cc48005e6b48005e2b48005e8a48, 0x5ded480045ed48005e6c48005e2c48, 0x5e2e4800460e48005e6d48005e2d48, 0x5e9348005e3048005e2f4800460f48, 0x526b50005a4b5000564b50005e2b50, 0x5e9358005e9350005e8b5000568b50, 0x526d60005a4d6000564d60005e2d60, 0x5e8d6000568d60005e6d60005a6d60, 0x526e60005a4e6000564e60005e2e60, 0x5e8e6000568e60005e6e60005a6e60, 0x5a4f6800564f68005e2f68005e9360, 0x568f68005e6f68005a6f6800526f68, 0x565070005e3070005e9368005e8f68, 0x5e7070005a707000527070005a5070, 0x5e3078005e9370005e907000569070, 0x5a707800527078005a507800565078, 0x5e9378005e907800569078005e7078, 0x99062010910620108906201005e9380, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010994620108946201, 0x9c46201094462010b9462010b146201, 0xbc862010b4462010ac462010a446201, 0x9988201091882010bd862010bd46201, 0xb9882010b1882010a9882010a188201, 0x944a2010bd882010bd482010bc88201, 0xb44a2010ac4a2010a44a20109c4a201, 0xacca2010bc8a2010a48a20109c8a201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xa48c2010b44c2010ac4c2010a44c201, 0xbd8c2010bd4c2010b54c2010bc8c201, 0xb5222010ace22010a4a220109ca2201, 0xb5083010bc883010bdaa2010b562201, 0x99ca301091ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd4a3010acca3010bc8a30109c8a301, 0xac4e3010a44e30109c4e3010bd8a301, 0xbc8e3010a48e30109c8e3010b44e301, 0xbd8e3010bd4e3010b50e3010acce301, 0xb5223010ace23010a4a230109ca2301, 0x9a0c4010920c4010bdaa3010b562301, 0xba0c4010b20c4010aa0c4010a20c401, 0xaccc4010bc8c4010a48c40109c8c401, 0x9c904010bd8c4010bd4c4010b54c401, 0xb5104010acd04010bc904010a490401, 0xbdaa4010bd904010bd504010b550401, 0xa24e50109a4e5010924e50108a4e501, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xb50e5010acce5010bc8e5010a48e501, 0x9c525010bd8e5010bd4e5010b54e501, 0x9c925010b4525010ac525010a452501, 0xb5125010acd25010bc925010a492501, 0x9ca25010bd925010bd525010b552501, 0xb5625010b5225010ace25010a4a2501, 0x9a506010925060108a506010bdaa501, 0xba506010b2506010aa506010a250601, 0xbc906010a49060109c9060109c50601, 0xbd506010b5506010b5106010acd0601, 0xa45260109c52601094526010bd90601, 0xa49260109c926010b4526010ac52601, 0xb5526010b5126010acd26010bc92601, 0xa4a260109ca26010bd926010bd52601, 0xbdaa6010b5626010b5226010ace2601, 0xa25070109a507010925070108a50701, 0xb4507010ba507010b2507010aa50701, 0xacd07010bc907010a49070109c90701, 0xbd907010bd507010b5507010b510701, 0xa49270109c927010b4527010a452701, 0xb5527010b5127010acd27010bc92701, 0xa4a270109ca27010bd927010bd52701, 0xbdaa7010b5627010b5227010ace2701, 0xbc928010a49280109c9280109452801, 0xbd528010b5528010b5128010acd2801, 0xace28010a4a280109ca28010bd92801, 0x9ca29010bdaa8010b5628010b522801, 0xb5629010b5229010ace29010a4a2901, 0x82883110728831106a883110bdaa901, 0x82c8311072c831106ac8311062c8311, 0x728a3110628a3110834831107b08311, 0x72ca311062ca3110828a31107a8a311, 0x9b9431108b143110834a31107b0a311, 0x7b963110735631108b1631107b16311, 0x728c4110628c41108c1a31108c18311, 0x72cc41106acc411062cc4110828c411, 0x83164110734c411082cc41107acc411, 0x831451107b145110bb9a41107b96411, 0x831651107b1651107b9451108354511, 0xbb9a5110bc185110bbd851107b96511, 0x73566110ab166110b4146110bc1a511, 0x735441909b144190ac166110abd6611, 0xbb9441909b9441907b9441908354419, 0x73564190a316419083164190bbd4419, 0xbb9a4190bbd641907b9641908356419, 0x7a8e5190628e5190bbdc4190bc1a419, 0x7ace519072ce519062ce5190828e519, 0x7b8e5190834e5190734e519082ce519, 0x735451909b145190831451907b14519, 0xbbd451909bd451907b9451908354519, 0xbb9a5190a3d65190a39651907356519, 0x9b1471907b147190bbdc5190bc1a519, 0x7b9471909b547190835471907354719, 0x83567190735671907b1671909b94719, 0x62906210bbd87190a39671907b96719, 0x829062107a906210729062106a90621, 0x7ad0621072d062106ad0621062d0621, 0x83506210735062108310621082d0621, 0x735462109b146210831462107b90621, 0xa316621083166210bb9462108354621, 0xbb9a62107b966210835662107356621, 0x735482109b148210bbdc6210bc1a621, 0x83568210735682107b9482108354821, 0x9418821093d88210941682107b96821, 0x729272906a92729062927290939a821, 0x7ad2729072d27290829272907a92729, 0x7b927290835272907352729082d2729, 0xbb9472907b947290835472907b14729, 0xbbd87290bb9672907b967290bc14729, 0x735492909b149290bb9a7290bc18729, 0x73569290a31692907b1692908354929, 0xa3d69290a39692907b9692908356929, 0x7a928310729283106a9283106292831, 0x72d283106ad2831062d283108292831, 0x831283107b12831082d283107ad2831, 0x7b1483107b928310835283107352831, 0x9b54831083548310735483109b14831, 0x9c1483109bd483109b9483107b94831, 0x8356831073568310a31683108316831, 0xa4168310a39683107b9683109b56831, 0xb41493107b949310835493107354931, 0x8356931073569310831693107b16931, 0x729283906a928390ab9693107b96931, 0x6ad2839062d28390829283907a92839, 0x7352839082d283907ad2839072d2839, 0x9b1483907b1483907b9283908352839, 0x9b9483907b948390835483907354839, 0x83568390a31683907b1683909c14839, 0x8354939073549390a3d883907b96839, 0x7b96939083569390735693907b94939, 0x7b9494108354941073549410bbdc939, 0x8356941073569410931694108316941, 0x94169410a39694107b969410a356941, 0x3a9020a39a9410939a941093d8941, 0x629020005a902000529020004a902, 0x531020004b1020003b1020006a902, 0x4b9020006b102000631020005b102, 0x6c102000639020005b90200053902, 0x421820003a1820006e1020006d902, 0x6a18200062182000521820004a182, 0x5b182000531820004b18200043182, 0x539820004b9820006b18200063182, 0x42a020005c9820004c18200063982, 0x6aa0200062a0200052a020004aa02, 0x6e2020006da020006c2020004ba02, 0x6da820005ca820006c2820004c282, 0x6db0200065b020006c3020006e282, 0x653820005cb820004c3820006e302, 0x5290a0004a90a0004290a0003a90a, 0x3b10a0006a90a0006290a0005a90a, 0x6310a0005b10a0005310a0004b10a, 0x5b90a0005390a0004b90a0006b10a, 0x4218a0003a18a0006e10a0006510a, 0x6a18a0006218a0005218a0004a18a, 0x5b18a0005318a0004b18a0004318a, 0x5c98a0004c18a0006b18a0006318a, 0x52a0a0004aa0a00042a0a0006518a, 0x6520a0006c20a0006aa0a0005aa0a, 0x6c28a0005428a0006e20a0006da0a, 0x6c30a0005430a0006e28a0006da8a, 0x5438a0004c38a0006e30a0006db0a, 0x6e58a00065b8a0006538a0005cb8a, 0x6c2920005ba9200053a9200043a92, 0x43b120006e2920006da9200065292, 0x63b120005bb1200053b120004bb12, 0x6e3120006db12000653120006c312, 0x653920005cb92000543920004c392, 0x53a1a00043a1a0006e59200065b92, 0x6c21a0005421a00063a1a0005ba1a, 0x53b1a0004bb1a0006e21a0006da1a, 0x5431a0004c31a00063b1a0005bb1a, 0x4c39a0006e31a0006db1a0006c31a, 0x65b9a0006539a0005cb9a0005439a, 0x652a20006c2a2000542a20006e59a, 0x5cba20004c3a20006e2a20006daa2, 0x4c3aa0006e5a200065ba2000653a2, 0x4c3b20006e5aa000653aa0005cbaa, 0x6e5b2000653b20005cbb2000543b2, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0xbc000000b4000000a40000009c, 0xf4000000ec000000d4000000c4, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1f4000001dc000001d4000001c4, 0x564000005540000033400000204, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x6740000062c0000061c00000604, 0x79400000784000007740000067c, 0x884000007bc000007ac000007a4, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0x9cc000009b4000009a400000994, 0xa1c000009fc000009f4000009e4, 0xa5c00000a5400000a4400000a2c, 0xab400000a8400000a7400000a6c, 0xaec00000adc00000ac400000abc, 0xbd400000bcc00000bc400000bb4, 0xc2c00000c1c00000c0400000bec, 0xce400000cdc00000cd400000cc4, 0xd1400000d0c00000cfc00000cec, 0xd7c00000d6400000d4400000d2c, 0xdec00000de400000dd400000d84, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c, 0x10140000100400000ffc00000ff4, 0x10440000102c000010240000101c, 0x1074000010640000105c00001054, 0x10a40000108c000010840000107c, 0x11140000110c00001104000010b4, 0x113c000011340000112c00001124, 0x11740000116c0000116400001154, 0x119c000011940000118c00001184, 0x11c4000011bc000011b4000011a4, 0x1214000011f4000011e4000011cc, 0x12440000123c0000122c00001224, 0x135c000013440000132c00001324, 0x14340000139c0000138c00001374, 0x1564000015540000154c00001544, 0x15a400001594000015840000157c, 0x15c4000015bc000015b4000015ac, 0x15f4000015e4000015dc000015cc, 0x17640000165400001604000015fc, 0x179c00001784000017740000176c, 0x17ec000017cc000017b4000017ac, 0x18740000182400001814000017fc, 0x18940000188c000018840000187c, 0x1984000018d4000018c4000018ac, 0x19a40000199c000019940000198c, 0x19c4000019bc000019b4000019ac, 0x19f4000019e4000019dc000019d4, 0x1a4400001a3400001a1c00001a0c, 0x1acc00001ab400001aac00001a9c, 0x1ff400001fec00001af400001ae4, 0x2324000023140000201400002004, 0x24340000242c000024240000232c, 0x24540000244c0000243c]
private def c_0_0 : List Nat := [0x8630acfa59a00164ac99ccb2b66000592b2764c0059239e73c005197feffc003f2b310ae251d97f077accc158847ae0a8003ac77a00d99001514ec9d9000fb1f91f4863108f152a816fe0eb598001581f93f2001535f63ec, 0xa88002a252ca5d506a1d30a6350c0059a82b662c9bff7e565acf59f00165e13c2db396761e44a3b079e1d43f8727bacf0003c07ae1d4423b16740042885c7dece0003c365ecb800b2b65acb000a54764e8c3cb36001f63f2, 0x39f64a289f88a50764b9cb00307a0d1cd3eb154008007fefca251eb8ad146288007fefca251ebb3f054e7d92843270e580183d068e69f58a31440059ab371be36c15b310b613bff7d87e6211e23cf50e43544b40000e9532, 0x3c50e6a1c8490c776999d289d0629abfa39a016149cb3c705a9b801000006cd415b30ffdf91eb3bd10a1c9d6834002cfc15b3073ec93ff7e5682251eb0020162a45039b072101f5002001ffbf2b41128f5c15b310b613d9f, 0x8230c615bfa3b90060a9d487901cf9411000732009e782a00218c2b7f500a091e93f87ee1e1cc7e87c0ea40682200208c47b2564eca9cc398001f9bed3f2fe8003ec82affec91cfb3166acdd9f002786374708350f2251d6, 0x3e104a009e582200208c1a3c2fce0e1fd825108f01ee89505610000822fb9fa41a895070ef599399006211e53e500a0d0007e6fb4fbc1c000fd1f74113f87ece63ed884758f4c068047ba0d0008630ae08bee7e87ee08800, 0x111e2380088f142bbc4700163ec645000163ec5c470010b623c2d00163ec2c470010b61680085b0b40041a84161a16800b1f5da10000b1f5d60d000ae95d6bc41200164a08c110010460d1e17e6fb6104073b10f2211e0, 0x829128e4c73000726ba1c90014aa36c6f8ad1d642c733ae76a384923b71580052aa6550e3ac733b51d40052a8df1b628008a374768fd20a43144ed4758ac00236c6f3a51440052aa594ba978078a000223d8d88e00223c47, 0xa5e000f09d68510ba034013d27ba1d52f001466a2bff8ad1ce3ad2ca5c002491e13bd1ba8dc8f92076e48d2c00123e48d19a8b1da8e9da3bf1ba488008df1c4ead1d0010061cd98a36000f09d98e1248003f18567263a800, 0x3f87ece642e3e0752035860015dec3442b175dc0058b3c277a1442e399004f91e587562c003f37da7f4f859c87f004f01e589162c005997e6fb6ce1e03b10eac300087912a97d770014bdf9bed3f879ece448802760f743f, 0x3d354aaf495aa75de3b9ee9007d4fb41fb0c002aa555aaf562ae55aaee002374703a7004001fbb2d64dfd000aef0c615bfa8030f20a9fb3b90ea241e93f60021442e3f67ec003fab0c7ccf940185d0fcea401000fea1d448, 0xa6678aa1c190011c0eec938dd61ac5c003a76320b1cf81e748f1befb0c000ed3ef7ea78cf6488aae78ab7d55a9f5baa9d50aa56300040080a768f63f5800002bd1cbb16002381dd8dd00e09c0190878ab7d4f8bd5baa81fc, 0x3c70a60c0009271ba0c58b82c76a14c2f3d90160f1e33f27f64a4663e9014004703bb24ec33f539700e00c843c517a4a1fc80000237419801040e79daa6efd69a9eca6707aa19f93c5251fa8008dd03a08419a6e7f29ac5e, 0x89d0facbbfa822006ba575af1002029cd80a002384393bb0fa3744480a73e0c1cbaf700e09d80803606425823c55bec1d4f8bd5bac25503f87a60dd52abd252a9d778ee7ba401f53ed07e02800afb5eebd8008dd03a0c9d2, 0x3bc7321c9fc3ce7562f4429127d2b2d628cd590f9563a874caa2533a6afd4f1c297de73402800a6f229fa800b2efeacd9e18e104400d74aeb5e21e1d687d0e4eec4e92701402d7a39afd6c300500166cf0c7087875a1c9dd, 0x3ad056ccc063bb13a01d8b80b066c31cd8ab062441e2adf53e2f56eaa07f2a955e92b54cfad77aab566aed5a8360028cc7680a002cd9e18e11b802d1900e020fa4423ad0e6421dd3a71d802800b2efeacd9e18e11ba08805, 0x852fbce6c1900106c02d98b2efeacd9e18e11ba08801ae95d6bc1de3bb0f2274033ad62e034193f27f6c355e8cc734fa418a9f256205503eb54aa9d77aab576acd5a83200002d98b2efeacd9e18e11ba08801ae95d6bc442, 0x3e906e0f800862fdce4c1b001066cdd1900e022421f43ad10803800b367863846e3a706e0cd1900e020fa41900166cf0c6e8e074e0d805b3165dfd4118327320a9fc8792262f1eb3a5596b1466ac87cab1d43a674d5fa9e3, 0xa395668e000aaa4689725cab2002610c4aaa0024ecc23fd308004e5a389010501da3800258cf9a1d46842899529470004d68ed468004b19873943991a2ba9023b000a3346a8e43e0000068cd2e83f0e400450a540222b007, 0x4800886b2cb03eb386e96442b630004c21ac3580057d9cb3e68702e03a0fd5bd860008c519066afa0027c4a55633de7a4f6aca002614f79ee002b1565ac40026149faca0026149eac4002ad205aba0026b4f9a39568004c3, 0x9d128274cea9d73b2d04ed18b3b9214f09e2920002370ea95c17887b3eb7c228355696800001e05ead6cf80059ab2c0f59a0008cc3358646b6314a58d08943d7051008235971a401e0281008f000130874d8d00019ac3073, 0x9d340a75cec9db3ba7849f48431546a7108011547ab405e4c01aadf49000278cf218b3cd3889a93e002594b340b2d25ac9e0013092020a9cb5f6cd199598b380f8da42e36d1a01e98b3127a4e64ac9112449e9cf3d51cc9f, 0xafa8cecd199598b380fa34490850b096242eac12e0d806a8dd2fab40e81192b24455446c4da82490002614e548082abea33b34665662ce03e8d00f4c598941e7a4e61b49213623a42f680b095f4512da8349e9cf3d674504, 0x93f3c8002ab5585ee4f800984829204c59cb39a7a4c4afa8ce83d9a332b316701f4689206da142c25890ba2b5603625b50693d39e7ace81d341274a94a053ac1acec5693b422cee50d67e7825723690a78a480013952020a, 0x4b897d580350e8ad12b046554a084dda2000574bdaaeb420003324049007519d7d0481d679a454ac1d28225c06aad02304555341c002332ba8a08f16240c9d13781e2be9384e2b41162215e5040001d48e2459e60012f95d, 0x4dca04af81e56caf0182645a63209a277b4e0001802f57d69800022b4969400044066aced2000504aa44d5a30008dd2006649007679507b468a0aeab0b441d08da44b440011ba40b4297d585a20e846d225a300090012237, 0x4149012401dafa8d11981eb4d6a0cca4eb52ad1639b55a499076da80007204fa8054c47ad48004dc57c0f5a6b4e6d569a653903bd635a8000acce45a70823b53726403c0bd5e5a70001d2d389a5242195c95f03cb22d3800, 0x4ac8e83a2b04c568ed2a48b500744d57d4688cd4904110d69cccdab57457c0f2c8b4e000da88b4c89386d5ab0001d149086b4e6d532dab03c3715d5a70016a96415fb5600172ab94e8b18991c85ad6a80026e2be9583a245, 0xb586d5320c81b56b5552c7390a00202c85aa07ad75af000ae93a934b5c000208ed5a56b400265568ae87795e03eb215e841504721402d22656b0000305261053715e03f69ad58001944810ada800097d2e20ab448dd20245, 0x13b6b4000401dea06d900044481d0aa65b621d8daa90b5a271642810816b4002144001dad880041490011033b48acc21a875caaa88e0755049584d5b0000ac2d420a4806641124803b5f51a233b576bd3aa7803f6bc002b0, 0x8dd2fab00e846d225a700097d2e20ab448ded38754c6ac03a2444736a11115eb569d5110002c63710adab0001d5580744896a1115af41490166a4d03a8d2d8233b576b40fab257226c44a934440011124db5b6c9642c6, 0x52607c21ace56659019a155be37043239b4e002d3a0ab448dd205ad0e8abcaec764915f51a02259ab2ecd01fb5eb38b20dc42b6b40020242c1d2d780041490122239236abcaec764915f51a02259ab2c0face2c83710adad, 0x3f6bd670dc2c88567980098482ad12404ae84e7949f98b396734f44912da62234045278182cb9cf3d40fcf09d0ae2774e99d73b6762b80008dd2fa229e769d110004156891ba40b4f6b52ba139e5395242340440c166acb, 0x4908d01103059ab2c0face56c59021a1556637019a395be21ad380046f69e78a0ab449015c4f303a576d0d7d468abd572280e8590112442409d503a702bc07d2689c5660c8442bd570001052409ca922bea34044b3565d9a, 0x2bb3c6734f45973c273cf5b4569e76ce99d93ad5c0009853a2d38009853bad10004b81cd20222044574632cd5969b06bab800082920237b448895c5a79e61d40e95d4ac8a43a17b55a888002224156891ba404ae84e794e5, 0xa0e19812034490ad15d15d08a0795697b2c41dd2cac64003b00e800414902becf32ba922cd022a0e00114aad2f73cc0020a48141c3acf34ac074ae874452ab4bd81d00161ab14a094328eb2d594663c12e2b80e690121022, 0x9d459275cec9db6891603056c3ac21aa35669bc1991e5bea344300c484030002404aea3d0aa2c46807e780414e4b386ea6c18c90a78a2c00130a4f5b200130a62dad00082a8d57d4449000ea42238a35228c52368592d12f, 0x52c074004c203a0740049f0e65ee3b2572348292015d2c4b36732cb9ce35e744e99d73b276cee45819919a3103c074002224149028d57d03b27caecb6b5b39a7a248b65310110669cf3d566acb46969c0f8d79d2b391ca6c, 0xb48acd52843b68b96da80008026875202b680008e5b09dd6cc0023b03ead81822c25c90842ce89dc00128a5216d3a0002da5b66d516000ac528250ca3acb5651123346aacc21a402ba0327a2cb59aa4e7a8d7060858af01d, 0xab2a3512d860ccae01988548008ad2ab350c10edb58c1acaa965acdb6607d672b61ba0c10aa572c635d0b5b60008cd1aab806758a504a1947596ac88548008959843b4b6191101d5556cedaaa54843a86326cb6c00011033, 0xb740027425c93a218182dfb720003d4b140a7fa594b39692d48d4b62ba9cc502911162313326a576afc6bc9d001274ff1fe00035939a40b1a112742e25c026adc0009408a5155620f2836db80043e8cd1ad6294128651d65, 0xb6d6c90fa334108d546a25b0c19adba0d96d6e2dda40444088aea5c06769559a86086aaad9aa5b6a3a92126c18d6f0005b8b0ca36745b91196e94327313e268aea91504a943c91c5616ec000a00880ced208c520a455a160, 0xb8000121a41506a004d5bf0016f0bdaad5561d2df00055cab03adbc00146a5049f45758907ce80eb6d80020843f6dade555b7a8110c4e823527d1507443e002aaa3346b618335b741a46aaca5c4580cc182dc5ba22ede800, 0x9d93d01eb920000f8214e972000223b0d71c002184b961819dc09dd709162dcb8a219045c60017113701e03f69ae2800060106e1dc400010017ad7b860003358625c0bae0db04816d6e100016c21506dc100010421a80, 0xb9236ed18000cc08920273b940fc87dc14b97180050e07e0fc005c7b809d137a7703c57904225088a52d1ceeb46002e355521f71ee05c856c0c0192dab9436c6b26fb343b912a949dd70ae1000b8e902e48b644a804335ca, 0x171d05225b8d72ae5800504a18205ca0002783c290b8c002614da9b40028d5552344865049f55c8a6b10664082da742540eb708005a3aaa8612e58625c4d5162dd06168c005c2b8f702e42b60600c96d257b4771912a18, 0x57368c004db5cab284d1991b6a0963a182344842151a45236c00022088b2a6d800b4746a6ddc2b8f702e42b60600c96d4dab9619a6ba424809126c2e550426a6d00004411137cd80014685b20d9b01ce6bcd700130a6c4d8, 0x1328c900c9d0613680021896283129ce80f5275572ac0ea83ee683293a0016d4b141e8603d20c4a73a102aae5588a43a2ad45568d1f91c23c8f0b12d0b980790ca231ae4b92d2b706828148dcd0009d95d92eb98000af821, 0x13c90c00555b84861208009b49051e243b7f36c6d8ed40686c4dd5550436c004db1b6b946d09a436a0aaa8db0003b8e42184374686d0ed468b1c104db00136920a3c486086df84356d36c6d8ee390861022c75c7468100d9, 0x4868d2e05c85cab295b0220640c13a23c4ee9613201e1ae858af28fb693b94a5c20f0909218009f3468172944860026d0db0cc8d27cd1a07e0b94a0db0013691b0db48371d052439b61004f2831b6002e3dca9b600141280, 0xb917255b0324b172cb123cb940028d232b817215b0324b05ed1491a44b72ee4a3c2c5368000dbb0c19921cd80880fd37a835016fd1a0210821015b2d04100c81809a5b5731324ee1ae858af298b857192124300019ac30db, 0x46cb050c204a356d839db22352dae3dc92bab0400236aab636e3a0ab9343a878d646966a8802048eb04502c100090ee5a18aab636e3a25b81722e4ac21acb08002431b736ae55c24796fc1082008672163dcb00171d12dc0, 0x40b555022182356da4fce8b7c1d12a4f355eab45b11f4188f01082047e472df8db0849c06d800486b046da18aaa8966d8db00090d60a361b736ae55c24796fc10820086109638db0008da6dd554308108d5b646c00121ac2, 0x3c8d91ca435828a156dc20cd6ad38234138a4019832110b7d5d02f5840003b87655cb040020523483529023b788f490a430002d83c20d4501991b00040b555022189d046a4f8db4aa94d1f075b782d9579212c68f46d800, 0x25c4d67ca2c5ba8d0182410014688d1214537200028daaa31120a184092824fa3c2436dab102155d3a11f875482002610c418800146a8c1884690c0c40001144e283b7e00279a290f33680020523436ec355543e95529a3e, 0x9050322451b3e68d11a243721144a055c1deb120947e9500f9614de9dc4e023522b10445c45733e4005554b84b89acf99f5409164f85ba0be7b8305b822507cfbac540e7b4a19e928e52cf9000a36aaa41b0c19ae425c, 0x4b89aa2c5ba0bc182dc4122266e000aaa9048d51a2432824faae452199025629d16f26b23f04257d3a24100135904a2b0eb35800555430972c306625c9051a501482002e027203e0853a2410009067cd864623126e0c4, 0x18aba7c800a3481910d55234485144a093eab914878ac41dd0220f9ac07cb0a749b80012ad1a492942820249ac00146d5548289110a069b89708d51a24327d142ae9ac1dd1da0947e07d2080055d6f26b23f03e5853a4d6, 0x5848148d49f1b687e6d0664188a0bd91f55d6fd4883406a31138023048afc620001889048e0c400081910a2448346a6e4f9a021ced94b62ba9d93d01e482001202482bb4040051a4513e43c24049035a7c800a348a03c17b, 0x6a1195a4dc0008c46da5c5296344f2e25c0101610004809206b25c019684aea281b600102a1faaa36ec30c44b84b9162415b8b781983041883c448c40000bd1920b0682196ea5510e90400205234b08622544a56f862000, 0xb980004e89c569721489990601e569ab94c4102e55cb00007c6bac8b9400148ad60f21d82089d560a8d6991cb8b720005044e6902dfdc00012c43303508c8315a29113c22959a902c16fc000359b8091432b408b41000024, 0xb9e0015a2ba03e35d5edce0836d1645d1000ad0182bd03e9b93a841b68a4d72ad739021901208194964902a62c24753a5d0000ad2e62ba03e0795edce0836d1645cf000a08e42805a44cae70000600bd5e81f4dc106da2d7, 0x2ba8aa8d0005c8b956b89910d2c5075d100173d5a2575749940fabdb9c106e85afb583bd542e45ca1d6c6a4e444282d600003c101645d0000ad2e7dd05757440fa0242d6bd5ea8f52e106da0795ca8f4e41205064c88ea90, 0xb9e0027d22c94a0bd6e2de1120c107cfbac528e50dcb0002d911240b96acd481990ee98c63242a356b0002b4b9f6b0182bd03e9b9662754ec1046b2934453c83adc3b5f46a8d0001acb76e889a1de8212aa5910a4812e51a, 0x49172d2223451b6cae7ab436b748202c403e07963da613ab4ae780046887d38a925aa0783c89d5888a5722a7b897443bcbc52d2f43a4beba40025b4b79737440009f1389c5492835aa0783c93236aae94d5c5b881dc8e2a3, 0xb5800159abc13a0795cdc506031949a6c0ef6ad4cdc80003110620d16c921200d64888d118a8d43f6b044dc813e27138a8303d748ccac3082a4c3ba1454c322d5a6cb5800118a1fb9eae817dd20008150fa31418311068b6, 0x31146a1f462831615ac41422ae909d13d36d432aa23810152dac0008285b218566a403ba30b9eb82c6a731ac66523dd2000104202e4555636e78004188c46228d43f7011a20d16c901222481ac88ad608b36b73ee4199, 0xbb2002d60c443e8290c4e8ba894ee9dd70817554358dbb000146dd69b6a948e07456175c0058d140b86eb00041b74c6b273b1b755702e108574c00040136b92ea80016c836e98d64e76344f2e25c0102ea000b3491c105d3, 0xbb2b712088625e82104000062b7443930064826ec800b5831146a0543f7603323441b7652024404566adc25c06769559a86086101552a5b677600028d9d02d929dd94b96ea6da86080a948e074561764005d70817554358d, 0xb3492410dda0008290c4e8bae10020a865c9636eb800b0d71d05a2d2381d1585d800031146db243f6b2ec586b8e8c905a2d4148610411c5601d129a3e16c08d238d64e76344f4bb5c17444daa2b58001042da5b60c504000, 0xba28a114876b80002e2a2cbb81d1585a95c2b4e5e88b36b2f14cdd10ec8a6d480051e9b81802f03e0795f5dc000922ed5db00087c625ac4aa83d2a28dbb175c5b20c0cd76adc5bb4b88a6dd0799b6a195811c080a96dd800, 0x4aa900065db4448ead095d18caad56a420e96ec000c451a87ed625541f762dda40bb63591123ab80319215ac000312dda4043f6b12aa0f4a8a36ec5d7b649711123ab8031a6ddc5983695164c04192fed4840082b925ecbc, 0x48176c6b5bb000951078b64197686b273b1a282eb2e30837000025441e956d60c451a87edd8b60f4832ed5c02bb6e53988c140a46dd8004a887c6228db5883edd8b64181e92acda55d27c3311c9b7714505cd5220c6e0000, 0x43e83d2a5bbb0d71d18a32416829040b60f5702eba19bb09b00695d44eab88e00d000a3539a7a14008c6ba914e00d0462df57603406800b8e864635d800035939d8d1412ed505d1bae001232490437000020f18887edddc0, 0x13a006dac1888150fdb693f6fade0754a68f8bdaaf46c57adda2846c002dddc7bb56ec0028d4337613625b0644c2e32b250c3aaed000b76a4c20843564a401788a5bf6ec00032061719592860816ec005ac188a36d9205, 0xbbe36010ab25743ac11ad6084115635df0009c95e8eb08608c102d358c116ef8001b00855cdde000869128c5bba00139dbb16d7190688a11219935adfbb00bc0f2bbbb400118a0c03d71845089576b7c17dbb0012d8aedb6, 0x97978a5ea6c43778462ddd4f40d0118d75aaae42102158f78c002534a2a3c4d257962830332053fd2ca59cb496a3ad728e9431782f0cbd97974555aac2f7788002239832fe605e100019aee8c64e489aef03206377ef0000, 0x2f72f2f129697a9b2f08c544a894000310cc9e50da250648940025b4d64b946a25238a3c7527104635d5d22500031942ab21ae3613ca790003a875a8550a002589fe93c8310686643127ee8a409d0a3d2a09b5c895c18ada, 0x39095106ae110e0c474ad656810d1aa1b04602d5f27a4ba36062a6e0160014e2a50667210c2e11d327800296532219428001162315aabb4d435d3c800962830ff49e4813a102a5751e9510689b0ccb910c49fba378d4badb, 0xc821ad65ca722f10009628312988b0628364f0004a694542cb140a7fa594b39692d555cb64182192d292134a8e4f11a2ba02d39aa439002c002534a226951886962814ff4b29672d25aaab96c8308d15d4809cc3d044, 0x9629cd2ba8f4a68304d2251409e54bab40f21e805a982c16910c00e0012c5029fe9652ce5a4b55572da5bcb941894529a85016a3c4d29254d2796dcbbbc48d507a34136198212e5568b587482304086138a3c2340391300b, 0x9660004389bb872c80000e5641d43a040136aa13c8004809cc07099a0743a810854b927c3980e0009cd2025751f2c67400e16c2792a20d1368954b2b30f0a610c03508ca5d5a16001c0004488a56c9ad5d8d844a001204e8, 0x9d09e4178879652ce5a4b5588a901187a41b2d0000c451a87c501c841aa8c2291e5072d4004e8966b7e5a4b5534a90da88c96e8365a0003901156acb70005ec3d1635468356204296a00149a9b13621947cb40001d43a29b, 0xb0c866ec0d74d88d80021f188a36d600db648dadb27abb494d39ce8969619195d80472d4072b20ea1d04d89a5512d0004e801a21843cb34b72d44d89a5af2d4002c496b2d40021f188a36d600db648dadb27abb494d39dbb, 0x98541a5c8009d16fade2532f62794fcb80012da5c2b19752ed588009d035adb5bc0f459123cb5000901050d6b0c922cd02296800006dac1896c91b240488032db2ae55f6f83ca5246c002d60c451b6c90fa36b6c9ea5a01e, 0x5c48d84d20e96a002aa8d64e627ac6ae05c426c22ae346c002ad00d1880010fa05b64312d600d46d2d2744b54e763558cb8ba32ee815059734225d50aa1743283087482b7806800a1ab696da314640c6830009854265d000, 0xa1cb8506845b58000460a0baca450c07aa1c0003a2ac53c1e44d2545c826d4f000ab419add20da1a002ad2404e68cd18a0c1142d84f25441b74adfd0900156902a5c5295565aa40970002ad5b2b1aac67420516c27906ae0, 0x46a8cee3a0a5049baec01f086af9702a3b1a8610d17b1943715223d1417600028f4dc0c00fab6bb00004d0415af7480055ab8e82a7425341c954454b25057184f5d2b76002ad2409d16c939d8d976ac6e8db853c8a95089a, 0xb762195f5c546883c43cb3964a093759f08ab8540aa4b1a4810c17b016a144500b001569054e8b7621ae380d4668d4185d25049b80fabea1cad92a043967761702a3b1a8610d17b1ae9795f0009677604d89a5af7600055a, 0x5b8b7844abe00156ac320550a4badea2c05eb716f08957c002ad2404e603674509a1aa150c25341c956ea5c757ca140058645a46c3aab057c002ad2409d09ce86a18b588b005886410b716f234064a140055a4153a006dc7, 0x4f09c2df51a4a62204e290bb40013aa7803e9e00055a40b6eeaa8d6968921075b70cd7600055a41a948335bc4505eeea000414812aadbb00156a4f80d9d16f03a87a2c8abd1e920a12002ad58640b2e142abe25c8391602f, 0x13ea12e1000ab481684dbbba970a84800b8494d28dbeb84002ad5da40b426ddd8693e03560a2855b708330222368d1149644ea9c00f89c56622044abdb84002ad205a136eec35d893e0340622b55eab89011b2f65912123d, 0xb662d9065c2044971230d6b66002ad586a1203502dd84b970960a2855aaaeed0660440cd1a229566a549009d1384b9555b35096cc00033088a42ed000ab5425062534a219811033b4b6f11a23c5661e421aad55eaa48e91e, 0xb66000455c6a120011ca2218b30523800ab403684a4641a94ade2471ac860330244188a11e877240ac123000ab48352399959a08cb1a2a48e002ad50940b6cedda189d02d86b5bc4a69183c99955aabd6716148c002ad509, 0x156ad95d196c03502a0eb964ba5dcbc97b2fa5fcc048f7051b23600156902a5341c2291b12e458b7120a3600156902ce84a683ad94b64aa8d84500db676d90c5bf0480d55a0455ca26c4ea825a4b5497a360009cd42d09, 0x3e079645e20000c017dc2bc40004d0eb5af7080028754a26ee0800ab561ad92be48d7465dcbc97b2fa5b0d64b88dae086606b6fc1223356811554ae50e826d52a4700156ac320545972d19a350cc0cc1820d5b8b7445a41, 0x156ac32be48d6ca5b0d64b88dae880d9772f25ecbe97f30123a229823153626218c1d2e0cdcb4a8d1068791108cc44000110a3d5202f10e7204fad55466d43ba9a1100004ddc44e4a5c458884cf7886d0880016d2f12b9, 0x40b556dc27356363523800ab422129a0cb0c81419a4125d6f5162dc05e9040055a1108301986646894529db250a08ad2ab3086b955509a0ea8d9208004e6a96db5be46c002ad586b648155f24696c3592e2364824b844088, 0x9d15565b5d11aca1539cb8b1a94e5dd02a0b2e6844baa1542e8650610c21d6f88800156923205b76862745554e6a16c6cb54a6a7957a9c0ea2194c24100156ad920511083129a414b955523db848d2d844000ab494d065b2, 0x620c845253b84b0ce40435acaf8002b35787202189e04694d5a2c41182692a2d710eaf80055a4648d106db9562002ad20c5b4b6c18c9e468b7c1929e00021843adf48e002ad088b6491adb24100156ad92051116ed0c241, 0x93d7850da2618cac4002404e62667458d03eb416001e060998070d7b5f2780055a4813a006dc7446866eeabe0009cc3320a44686462a6c18c9ed130d8042af9592b91d60c4192d65747202282358c88c000c54d84bd352be, 0x682783c2665a6a404da2507e002ad24111081528ce84a49008d2c19b48a033251001568445b240b6ee745be2356d939a47576ac65adc64cc22535ac01b0ac40055a5769ced95d140b6ee7420c53d2ee5e58d97aac55f266, 0x53c000460a00f4a4523800ab56c9128005629452383f07e002ad2b1b0c222d9205b7d7448d5b6480aec1fcbb5a28956d2db53d7566b8314660fc004c29b2894002404e62667458d07e9724f23546883c0f06608cafd0602f, 0x40ad02104554c8b8004e80eab4d4889b0805ed540744a62784529097c002ad235974002ad20c972002ad20d970002ad273480ac542d0941943529ce845802c432085b8b791a0325a2002ad0851334628bab10009cd42a47, 0x42e3625f03436aaf1320da97c0013b01e5a0361204e80eb2c539cbe390115630da4c8229062530e88b95417b136a6ae74be0000c43a87445c96d4989b5a6ac8212a608b6bc77a651ae3616822e0000c43303245c8989923c, 0xac15b804d6f012000e21ad2eee8682800a54744e8800885028e4cd9001569202735633a142a4741b42529a0c5a36b006a354476c92a5beba32ee8680b97d35c002404e626658a34b7e89ac6a184ec8d40f2d041f3a007075, 0x19a334004c21d03a0001102d0541c2384001466ba3a1386399ad8be1a5421bf95c7226d9db38d220e340050a722491c8800788e6ca9d0a00046096ba2a10002610d21a4002610be17c002610e61cc000cf9ba2d6e6e83000, 0x2ed421c6bb57be3989119c6c0e1466b8d0015d06f1b66a2f90cd38d001466ba38d2ec454ad384722378db36177854c88b876c20028c8e8386d85e40d26c2002610de1bc0028cbb672c3a0e1922718de05f0cd6c2e44004c2, 0x48e952df5b2ba32ee8c9c13525d282c733c402502cb6ae9419b09aca10e88ae38d2205a0a838570a002ad273480ac6d9285a1294e742474a96fa5b4d95a37465d9c1353464ba5058e678804a05ae9419b09ac744571e48d2, 0x1465dab8c2ec2f9ae110001466ba0de36c4405f0d2721428920de000d70bb3bb6c054c888d370e44000519ae8440b2b841a6569dd8e136cd95c60be1c2002610e11c2002610d31a6002ad4d94e690158a855a342529ce8, 0x24878e235372a6001f7c2939a490001d33bb1e88800090b210f50e100156a6cd745a29cd202b1b64a1684a539d091d2a5beba32ee5b205a32704d4974a0b1ccf1009a0cd84949ac70a3a0e18e11bc378000de72c440910de, 0x10429bb600010a1fd1e9393050db0002a74aa434513c31ba00d1b8e077602d43a674d4e91deb2f02dfcd9339f65a0b124a6e78cb2800a5521a289e18dd0068dc703bb016a1d33a6b00e1d9d2b2f62ce5c12816fe6c9d96, 0x8e725df842a3c162e0143a8e854ea19c435a5de99d356c07d60f1b82d0671cb8de001022201cd2a6001f6c27b304900052a90d1468d9e1b2e77a37470802440e91dd90f016a1d33a6a54cb29b66c078c92592822010e4804, 0x9327f5b0800ae9616c3d19b106dac4809b146d8005193d66c8bd1c72ca704d49747446d800404878724b2800ab504968a73480ac6d9285a1294e742474a96fae8cbb837364e88de1c2010eb1ea2491b628c873ce74cf3401, 0x8cefc8f0c1b8c90b2bad786caff5fe3f1af4728fcc2939878cf41dc3e07be454933d878c001f93fa7324cc7c9367c0ee1ef3ed0f2461e970a00237c6da8721aa238400158004d1e87c022a1d3290921636c6e3a8d9400498, 0x3fb198ee365008e14f19e30014aa3738790d46e3045d3e8fca3db613fa7c23e49b3ae78cf7c6739324e1e1ec3d3228f18007ef06ce7c0b70e0029546e90cfca3d9fd70b1f24d9c93c6e1400009a3d0fab046d8dc7523d9d7, 0x8cf24cf61e370ee14f448a3c600002387a5521a28d3ca3674a394628be74ceec05a874ce9ab85a6f4ee9cb87000012431d28e474e43d2a8a346cee9f48fd1edb09f63fa7c2331103b87a64638500146e954503e8021c247b, 0x5fabf85485546a89911b857f8ff8519370172f8a10002965089bb3926e000dc19c730e140055a0ca8d4315c7433774328006cb4a8021d63d51963e1fd3d0002281f46c34a804365a3721a3db843fa7c23347c936770eb9ef, 0x934fd5c29f20007d8fac9770a000d89c62f2e8d9c800ab5142950de5a29cd202b1b64a1684a539d091d2a5beba32ed06a0cb59434069658e6384fa1b138c5e4f1b613d079cf512490f1f28e8ad3ab004fec680a12685a865, 0x8ea7c8f819f3745adce1f9000d969546d8a319699c888fa7f69ac018f87c0f8000ac00268f43e010785c24653b10f2211f03c0d84e61f93ca799fac973ea7c000365008d86951e13bd1ba00c663994ce43c7e3fa7ca9a9e5]
private def c_0_1 : List Nat := [0x3f2002ad0de5a29cd202b1b64a1684a539d091d2a5beba32ee954502847e4e20088ac7d23a9e13bd1ba3851b91f240edc912840022852a3f2020fa4758ac784ef46e8e146e47c903b7244fc8008a14aaba54335a5dcf5b39, 0x480ac542d094a73a123a54b7cb46d95d1976378db1422d14a906a0cb5943406b656c2020fc9658e67a0f19e73d449243c7ca3a2b4eac013fb1a1ff0509342d432afd5fc2a42abfc46a89851a2326e02e5f0550006d8fc9c4, 0xae94a80314200067cdd16b73c4dc003f27d8ffcfa1eb8283780055a5a29cd202b1b64a1684a539d091d2a5beba32ec6f1b6a55140a11680aa7d032c733f3158f09de8dd1c28dc8f92076e48855000fddf89f40ca002ad273, 0x7d89cd202b150ab4684a539d091d2a5beb657465d97a364004e39372850fa8fd2036c7e50650d01a89a6b94528924d7f0001662ca4bafd0015697bafa09412d1aafa0002bc584931600023c5213f2000e09a92e8e88db000, 0x6705019c800ab490139ab19d0a1684a5348e9502abf27d87d17ebff3d6b46df5b2ba32ecbd1b200271c9b94287d47e901b63f22c06f1cf84508c5120ca1a035134d75fc5249b33a5fc000a414992e5240055a0aaffdf91eb, 0xaf308ebd1ca8b762c014593a0290511f4419436d620d57d2d806a057f10d1fdc333c21417d0aa8c0bf57f04b672bf02fc8e3ba7328d8523aabee448a614c0002cc938f429d9ca7602c07d6817f690d14c63390004d8a233a, 0x9d091d2a5beb646c8bd2fb5f6002b05d1b6c5c65da7338e6f5d02fb001516a7553aa15457d000ab490139ab19d0a1684a5348e9502abff7e47adf62d1b7d6cae8cbb2f46c8009c726e50a1f51fa406d8fc8b01bc73e11576, 0x61439583800a323005f115228c1d83800690d34be27626c5219d0c05d6c286610263ce1c004c2204408004c2180300000d331ec285f0e51a4c51bf943628002610e51ca0023055470a002ad2d134958139a40562a1684a53, 0x1a8631a5b452f89d89b1486743018f326198330004c21a83500034869a5f13b136290ce860314204c79930cc6280018e324198c500005239849185052000754eec7a6140017e31470e644c60194ec4d8a433a28630183b7f, 0x7102e09331e212174004c2212424000bb226499ad1260013085d8bb000304a031e6702e1860002764a5c40c122e4b1ae946001308608c10010182ed1b1a86300c81a63c9d91e3471705219d1432765198623d02217400314, 0xa546e031ef3bb0249204c0c11202e8a71703313b01903ed216817f0a40009b14866ace89d8cc00034cc315a1983500cb1e4ec2e0a43356744ec5c000686519a517c4ec4d8a433a1980017d38519834cc315a0ba5198633a, 0xb167400105291c17d7e33914f1897c8517e6492ce04d9261613b00b02c07c072d00e85fda415b632551a7020316d100b0001989d80b01f5a05fcc9b4814e0029a5360ba0017d38587d47e901f90b2bf02fc978c61790d307, 0x228f40b000ab4155f93ec3e82997da73480ac50280d7fea1684a0ca1a94d68dac48e8355f0de39f08e114e81447ad2a5beb657465d97a364004e39372850fa8fd2036c7e4582fa70abf57f576af35e8e545b14916425cb6, 0x2850fa8fd2036c7e4580de39f08abb579af508ce545b1488322cafe097436d620d57c81406cb614562ce80020a52382fafc8f524d9caf90a2130923f33cd6728d84d0ad1200b136288ce8a3940292c353d82102a8f1a214a, 0x5f4bee96b85a60bf57f53109614a3d48e3c94c82ed38a74059fb04ca794f4f353e3994fc0b000248fccfc04c001569202735633a142d094a691d2a0557e4fb0fa0a65f6be9c2afd7fe7ad68dbeb657465d97a364004e3937, 0x33e6e8b5b9d0a4002ad273480ac542d0941943529ad1b5891d06abe0aa005ffbec7e56ca74254b7d7465dcb601a8146f1b22f471cfa1eb39e4de11c22aec5085157987d5ea8f9caa4116e2cd8b148740011b63f22c05352b, 0xae55c2b88b80015deae1f614e29c00556ab756053800002ffdf63f239f66032c0a3a201a1919f3745ac530a7828018001c435a5ddce0a70006c4e317973a298000017d8fc832c0a3ad46cef414362718bc9e20a401803000, 0x8e11c4f08505ee2a6304693ec5280055a0921211a948000fb1f93fb7ed4a97d43ea3f4809bd21a4722e929f6a4c518000a7aee332349d126e002a6d60a550fa8fd205f42e2b98cc19800240d57a4555a925261980029556d, 0x3a31aa419e680d670fb9ce7dc6d800422846289f63f228c520db49c8d90c0f09cb8e0be8e8c833df5dc664263ea7b2469460010e2231e43de001f63f2294be89bc8b36c7d8db000a542e21f573a3f1a6901d13f26d80055a, 0x8e06da30d2a3a27ea1f49ca3f480fc8cc3da5180042e7e8738db00084508c510017d8fc8a355e36cfee381483c252a36146001052950b85f50fa8fd2036c7e2031e63de745c29f68d35ccdb0003f31e8661ed3de002361e1, 0x5f50f8f151fa404de3617137a691cf9b60007e4f7937abc7e0f340626e000e21ad2eee8ca50007d8fc8a34928d918ca50b85f4e14fb469ae65180014692518e36422846289fd94a290528000017d8fca0a14692f18e471e1, 0xa4fe0a31b6aed5e6bd58b39516c2900033e6e8b594a14d1b23184c36c000b89bd348e68a50007ecfc02614600156a11423002ffdf63f2b657465d946362718bc94a0a55dabcd7a39516ec5bfb7e06d8290002f2718d8d2a, 0x18c9752e8004e69004ccb146a8d01a1b596f636dfa18b8c94d1321b41f3a0f780e97c1d43a0c6524a65320402f6b49538ed3de00043cb3964a90bda5836c3215b23c1b47bc002a34b03b4db000ab508a118017d96cae8cbb, 0x586af410a5d0015696f20a9d16c91aa3441f2cd47a364bb6f1524b608a7225bab552567d519b5046b0d4d2bd0200400055a41e8d5054e8b654392ea18ba7635062e013c974002262f76f951dd1b6c7225d9efb1ab590d8ed, 0x5ac07c109b5588bf91b000578bf0b1afe000a655e17b0468bd7e0005c0a8ec697b430be40055a41543906a8f5bd3a006db2b78a92e89c8976a8ec6a180f08312eddd434978778ca56a8f46e25d00072022cb756b67cda823, 0x46c9503aab055f6d939ad003c8cc192d25327202197b54e9740008c13eb4d1b000ab482a745b20208d92a0b6119439065c04e63590c07ab6ca464f89f0e8a4808000ab4041054e8b652cd1b50e41a9757c9c813c83021ab6, 0x3ec300000e0e81d659af9068b4d4d04208a5ed5330700026c4d2a85f20004455db7c4681f8869640412e800ab482a745b20209751aa3444c4c147874238a491822b08b6d969ae13de0400055a9d16c81828f5641d00fa92, 0x5e467424c24038002b054d7403a0e2b5a1a22edbb1b7672ee5cf96b2da4b22c38e2242ec0015b22ee059c800984344688002305703932d0e40020243c39273e11b3800010c76a1b628001fbc0a3a31b6371e161a0011327b, 0xb580383a874a1a5ed06a2e5209618a2a8134ac81a235bba8640fad05276cadf5d19772d806a053b366ce897137a6919c4042ca7e4e7c221444d8bfafb1981c85d9ac3604b40e0831092705d800ac1536a2b2d31e6440e3cf, 0x2fe0349b0a2a8b4aa95d2da614c6d95be96c81635c9c905510a60623dacb57918f09304cfb460a6e6c42e81c282638d6929714504000b416b27089000ab5536b052a87d47e905454809cd58ce850b4252988648e951062d1, 0x8469cd202b150a91d0683446b42529a0c5a36b286ddd43207d684222fe0349b4e81449506611228252ccbb2d282002ad2404e6ac674285a1294d23a5419844aa6d600ca73e6cc2341a0d11aa0c5a36b286ddd43207d68422, 0xa409cd202b150a91d0683446b42529a0c5a36b286ddd43207d685b29d0952df4b601a8166cc238442889b17f28352cfcc6935a448b6c9c298cb40e1913624b23032c3ec2064b81c00052ccbb2d2da002ad54dac0194e7cd9, 0x292bf5961932832345781c001582a6d2a322630c9b8291a500a233a282002a6d605f4e16a28c328e50c9314132725e468b315ece893000a8ae0dc4186282002610c3186002ad54dac0194e7d2aa8b51aa3d48a9352a1f51f, 0x318065788490045a8cf3ce77e6c070353038002ad54dac0194e7d2a87d47e902faa8a9cd202b150a91d0683446b42529a0c5a36b286ddd43207d685b29d0952df4b601a8140e1eb3e86c8bd3382ca7e6110a226c5fdc2926, 0x4809cd58ce850b4252988648e951062d1b580383a874a1a5ed06a2e5209618a2a8134ac81a235bba8640fad04356cadf5d19772d806d2aa9b5817d0bb0ca73c0e1e23826a615b853925257ec238442889b17f6586446a15b, 0x847089fc0a226c5fc5dc6024c4f8288aa5eecac249882ae00a311ce2d467840b3532b1221412c3b861dd23d03462040008112cd4dcc0e0102001fdc728e01249e0a90a0bbc93000292bf40caf1092fec9f0516242ec0055a, 0x712bdcc40498d60084c0832d4679e13531c00080055a39e9cd202b1b64a1684a539d091d2a5be96c56c6a01c10c83168dac01c1d43a50d2f6835172904b0c515409a5640d11addd43207d6800d2688f41023c434816159c9, 0x32000b519e6a6e6070096001569202735633a142d094a621923a54418b46d600e0ea1d28697b41a8b948258628aa04d2b239f06e1183446b7750c81f5a1088bf80d26c2880e3f82688f41023c434cb48946924c4f8288aa, 0xa1a0d2eea194348d67425410c0383a8742f68b948258628aa04d293b656fae8cbb96c814c88d42b6194e78813e86c4e341b847089fc0a226c008a38968481240c9268d91a4a6002000ac89f0515dec2c3e8aa032fa5b98e4, 0x7d8fca2c4333947861a00231669dc0bcb2580640055a5a29cd202b1b64a1684a539d091d2a5beba32ec013ec8a106e8c9eb3645e8e39653826a4ba3a2004002ad01c4e690158a85a1283123a0d01a4d11e82047894d68dac, 0x3687e9f444f38a525ca126000448b68e40007221738f8511b8df0aa6566223146b3f42ec0012e038262370aa656620abb17130000970557d8fc8f0802102c5cac3816564b03ebcb130000c59a7702f2c960810004b80e055, 0x1ca7906a2e0e8a643aa903916fd2c31454eaa04d2d301a4d140a3d508af9591ef03eb40e85988470880e3f826c5fc1023c02c1489f595b286740c99f3765ac530a20a20d149bf20964e84c1ca176784010818c51ac72453, 0x8a674cc299836903620c457a2f383214d04e6a4943150920009701c0aafe09f4238445fc288983950f6299d33306d220bd12825040006429ac40a0800ab40fd20a054584b9398884813a2df5b2ba32ec2abec0036cd065ac, 0x41a8b83a2990eaa40e45bf4b0c5153aa8134b4c069345028f5422be5647bc0fad03a166211c22038fe09b17f0408f00b05227d656ca19d03267cdd96b14c28828834526fc85d9e1004206358e48d22a97bb2b09250423c3d, 0x2688f41023c4e73a0445beb7f6b15f0160a4071fc13eb657465d9ef03eb421117f26c289f63f28dc78401469102392358bb0013085c8b90015689303f4828151612e4e6221204e8b7d6cae8cbb0aafb000db34196b00729e, 0x7f04d8bf8204780582913eb2b650ce8190922e4b599f144144dd834bbb2d9f92f708e2108907266cd6461926000dc9f40e810800096b361062124e0830015692083f40a4b82ad98846004e8595b28675205b3418a790680d, 0x69775f946b1c91a4552f708edc9f40e81c8002ad2054820fd1612e4813a2d9a0cb580394f20d45c1d14c8754e6a40e45bf4b0c5153aa8134b4c069345028f5422be5656c8445beba32ecf781f5a0154009d0b3108e1101c, 0x4584b9204e8b66832d600e53c835170745321d539a903916fd2c31454eaa04d2d301a4d140a3d508af9595b21116fae8cbb3de07d68055002742cc423844071fc1362fe0811e0160a44facad9433a064248b933e288289bb, 0xb66832d600e53c835172903901d43a5bf4b0c515409a5a6a64009d0b2b650ce80d2688f41023c508222df2be02c14953a81038fe09f2b2b657465d9ef03eb421117f26cfb1f91261551b8f08021c820401000ab48152083f, 0x697755f2b2b64222df5d19767bc0fad05272d82a8017e405acc1bb3a014a11c227f1654288a226c5fc9f59433a064cf96b0922e45d8aa1060084c1ca108448393366b230c01000ab49041fa054584b82ad988469cd204e8, 0x4a942529a0c5a36b286ce801a1244380e0e8969490c5134864080490012cd5209a136b5c24800ab40fd02a2c25c905205b3418a790680d9d16b00722e0e8a6539a903901d6dfa58628aa04d2d32688f41023c54ea114081c, 0xb7c2483eb8b314f0de98e33c21c8d89797a4d606a0810008f2302fd292bc59db300341c80055a4e690158a8548e8352a5094a683168dac9d0035489b50922189a03401c8f51a875040a9d59843092002ad273480ac542a47, 0x4813a0512731116ce5ca9e9716fadfdac57c148070740eabe55930c44b2d800becaed5e6bd1ca8b7166c5939148740014242f65b024842372b48da9a05344c81923c97486c1001e090115682a83062059bb2e3142040023c, 0x564c3022aa62f6a68992a8002ffdf63f233e6e8b58a61082483eb9a7c41b4e54698c04497e9495e21702f2f28930a4a18a8674170005be66ebbc2846e2951817e94966a2100024107f5751612e0aa059869cf84631211136, 0x2947863702c000082302fd292bc59d81a0bc0b0304627ac4fc0d0001021702e0004820feaea2c25c1540b30d39f08c6242226c902740a29756ce5ca9e9709cedfdac57c120445be0a40383a0755f2896e8cbb3deb4c212d2, 0xb7e896e8ad19776355f0484ba9e40f2d003e17183b0c0a449d0d8bd01c1d03aaf90200d169845084b181023d5a44c800bff7d92d8cf9ba2d6298163f829444c9d81a734d54c31bc172179bd81a0013086785e0016f8c501a, 0x2cc34e7c238455dabcd7a395164b62d23409e40f2d08b660c5230c2723109b0a209007c2e3070a449d0d8bd264aa1f61136aa38c5314a0e40b00024107e222aedbe2341540b30d39f08c6242226c289205b3972a7a5c273, 0xeabe4080345a6114212c60408f56801f0aa0586230d0b873e11c220355dabcd7a3940b23743427e0680003f482222aedbe2349014f4b8b672e539a25ba2b465dd8db7eaf92e80e0e81d57c810068b4c2104554c1540081a, 0x31244995d733002e21205c7f073a1e85004a5f1e9825000fb1f91d381b00e1f1dba3f4869005c0003109e93c0a51c6391cf3a30281600007e9044455db7c4692029eb672e65c273b7e896e8ad19776355f25d4f207807074, 0x6180797cad00200d16984208ab4963132040068160aa31212195b37106bbcc01a50a10902e00339d4ca98d3004a50a19d2ba5a06800189002fcadf19f2d6f4c1285e186461ac82500073e11c22144005f63f21544f577b36, 0xb9c0c953ad2086140002b653410c18ad20a00004455db7c4681fa4197535c0d0250009041f888abb6f88d0554e6b440b225ba32ec034231890889b0a24816ce5ca9e9716fec6abe0a4005ffbec7e52d92e80e4f2c1c3a075, 0xb7c4692083f4816ce5ca9e9709cedfa25ba2b465dd8d57c21843810ba41b400025111576df11a4820fd205b3972a7a5c273b7e896e8ad19776355f0c44ec02d8601f01c1d03aaf90a05ed1729952072140ad326817800050, 0xba42040024107e222aedbe2341540b30d39f08c6242226c28939ad1480a7a5c50db58af8295b310e0c8070740eabe5590105a407ce40435a012569ac72fe070103f88dc8f0289e127d1a48916d938530313130e40004455d, 0x5a32eec6abe0e4c303680e5641d03aaf90e40004455db7c4692083f480a7a5c273a1ab46d62beb661c84088601c1d54988336a8b94d17b0e40004455db7c4692083f480a7a5c273a1ab46d62be13610c082d210c20c00010, 0xb1aaf80d27603c07d6801a000222aedbe2349041fa40b672e54f4b84e76fd12dd15a32eec6abe1881c93b00b61807c070740eabe42817b45ca65481c8502b4c9a00b000222aedbe2349041fa40b672e54f4b84e76fd12dd1, 0x1c1d03aaf9564c30162ef29000e121ce0b807d6817f02006841ad252672024ad358e5ec0e19e004fe00c96b08f0e2219db3ab00c010002fe7282389808e00012888abb6f88d24107e902d9cb953d2e139dbf44b74568cbb, 0x48222112d5db7d7448d2404e6a7968db39712ee5cd8d04a1783680e0ea008daa2e0645ed4d0020009041f888abb6f88d0550029cd6881644b7465d8064816ce5ca9e9716fec6abe8470885105204a02c550c40bc4d82786d, 0x55aabcbd8774308303301600002c010034a6904440c4abb6ed2024fb0c4680801eb78b064f92155a46cb1a75020002ad2430200000100348201a7424c49e07805800ab482c03000ab483801800aba00a74251b760080003f, 0x1569295bc41a91806a0502c4811e96303327eea5be2f61d48ddbb4a683914020034adc4f5c658c22422a9350226c0b000ab4814455b352a4b80d000ab48150c25cb0c19942a334188a097160b96b340c800ab494ade20d, 0x41e00c000c41109040125300602c080b697005939db30332d6e30894d60680e223004002ad2310380000f2d057e0bc6c266034000080024a6904440c44e76cd3b5c657622497adf032000012530202d84455daaa4680b016, 0x97202c0b2184b96181150d06607d598435caad84d23606002c000024a82da7425544a1eadb49f020ab8b115f4788fc8f01600127d56874020000010034a895539a9e1409703d291116b7d352bf1ae9981858643202c0055a, 0x47488863242abb6eec34c19812fc6c2400069512aa2504a0b25c83f5053702384700156ad4847000106e803f0015691982c001619205b5b600940000248a8e9110c64849012aa25b6c030085a1032000010034a8956740b6, 0x8e11c0055a9d08b0432dc5bc22843a0c41e0c82380000400d2a25501611d202739d02d85058dbad2e57189a086b880580000400d2a2251ad2d924dd803e2d80e5c008e0000100b4748886c2490329702380b00002c01245, 0x156a6d0520004b91605000156ade84900157405d5508e9700b04956e058000024a82da5cd5d01755401a551401243d24723413d488661160c56fa6a57f7346b8304321240055a45213c002184b96e824800004956ae92e, 0x4d4a48628744760580000b004952aeaba048592dda911401780055daaa0092a8401d41250d01600000801a544ab57405d5502c8eaddd8609207c0f2504928fc1fda651e1412e266234318290669ac156d080b00156914055, 0xb0c070035bb0202d88fa3c2c40815b8a00dab104d0160013a0012544ab5743d11a522ab0458745241b40000b00400d2a8c402c0c16f88625e8ec0b000abb5552e0024a89548d05293e02c018c4576ac93304102cb942f08b, 0x72d2e2a3a4443183680000405922a4001600d2aa25aba0b03302206611d65ab3b6c35821a3a444094634ee092002ad5b708e000010034ab5740b12e08e142ddd860920c017ade02c002aed550160092a2554b846829016, 0x58058020069512a84916c2314f4b90440ced2ab357210c182e55ac27c2480002c02c010034a88952024509376e5a06d0328e9112b24583182084048530572ae49800966e4bf9732f65e5d109e1543b0490000080b245, 0x16c2314f5c00da358392190e977462aaf4d89688e086bbf27408000ab489c39000ab48c82480002c02c010034a895512d5d0936ee740b6118a7a5cdc00da3590c2470a41e8082912c41084fac35ca10408000b6c3590c06d, 0x4e6afac6dd6baf2ec4d079ba2a840300000400c0e254abb61add8b6b800180b5c7092954622250da358392190e977462aaf4d89688e08611777e4e88100156904076000058010034a895462225aba042c301c09371c035bb, 0xecaec6b05e4b96e4330520060000100300c02e740765641052a0b6973700082bb1ac9551286db9a8624ead90a41781885e00001808002006954180865be1d80001600400d2a25544b576c301c09371c035bb0ec2dae0081, 0x600ad6810941286518160173d4428990e6a500c800ab55940b000ab531008000ab53d00580000558801800aba0092a80b02c04001dbb480018112cbb709700c8020015686d8060000180800b00400d2a2559d02da5cdc0, 0x1300025a222124000978305beb7842888000104202e510e002d6ce59cd3d2764c4b6539e7ad62b4f28274cea9d62100055a46820c0020a4081d84080000435aaacd50ec1d80055a9a81d8002400bc1b40009910aadc2f000, 0x4e48fd5a0430ea1153e210552264540009868c94428a44e46d152059bb37a625adac528a524a694e29862a5a068ab51021d2f6a442126f4f8084b123f0bd6f1080a80012a0ff8a60007fa624c798c2800026e236a964f95d, 0x15400261a32440816b14c4b5aa294421d9ba89e514de23729157a2a94d29c530c54b40d0978a84de10c212725ad68c190a80002a261a32510a291391b4548166ecde9896b6b14a294929a538a618a9681a2af44087410820, 0x43aa21200664083a55b9355163186221019e26c6daca54e85c108424de3900009b0eeb291e1611b6001282564240844d26f5ca10c6780099f3405da35080079648c40001040faca1760005529810ab696d9b516c0024f873, 0x130e625ad14132119205522ad16b120064bf0978e95601ccae92148044c004c340b68d4b0b645a390748009843907200093f1da624c598d31e64ccb9985752025751e5ec8fa97514a20628e442a8789a1351969a872000, 0x404ec3995d24c90102121196964540004308b46b58d2369ed4a2a945e4d422ab427600261cc4b5a280544c84648814528843a9bc218424e444c93218b1aa1d4a13522600261cc4b5a282642050e65752020426b6355b926, 0x278000544c3440a294421d40a44e6ec9f9bc46e79aad2f69649da910421093793b0009c8208435c09bcb127b0bc32d0213b00130e625ad40a1ccaea4040848465a5922600261a209896b45028a51087502a3215132089821, 0x9868810e93b0429bc21a7fb1aa1d4a13527600261cc4b5a4990c0d64408753927b0864d53e294b1a4ec000a89868814528843a4ec9a12693e46e79a2a5240c4200452789c821a6f5a4082d32c403c4980001f042b115e023, 0x520b491500f060af407800986882625ad514874541264303589d93c4e49ed6804108632d3e259b1a48162a2f03c2a00013b987312d6926430358542205148740f8214de10d3fd8d50eb95628cb0809651792027800093218, 0x3e08537a3c0861114a0335724bc182d6138804650ec4ce03c000a8b0d30d104c4b5aa294421d4e410421a6f4f80893d80f4b80cd482d225e0c16aabd2c0a452c8ef1b299c07800044b42c358d196a5162aa54b20cc0f11b, 0x50e10c9e000b0cb7c1903027607c10ab9278002c32724f61066c2d42760009a12126a854650cb4d4498000a89868810e80f24c9bd3e0210449ec9aa944b96340780008611143a9426a498004c343a2a033586440a294400f, 0x4e4b00208430640c16913e0016181993d242a452c8ca27c08539041086b48978304ceaf46c93d0009bc218ec4e499c0f92f5724f80013d4f69cc10da427a000114d84dea1c2193d0001989a1262780cd6e08548008a6c26f, 0x987312d6a205182a020843586acd7003293cb7c6b12f4b8a3cae91b9e62a0004c34408153fa871336342225c018acd498321500014528898687502a201516180793c27a4f9378430889c96c81f0640c15c80f00161810822, 0x4bf3226493d99933c9f4d051e07c0f5a628200020cce99f3400fa7218c9b0750d75904f8004c29964f4004c344081539a401329fc20ae15c07209e000986880540210449ec5400098688054033b48acd4384315000033586, 0x18ea8500148bc01043c0001322216a085458520004c39896b45000f29e88146205b0c2a11993c1ac504aec9f9ba8a27c91b9bc476d0a0001831c440854b29989a0c54b42a00025c28298862a221102151614100046c902ac, 0x2624751529108a03c0020a43086439c9f18b7748da6c4b40d09793cbbe0c89e000bbc9c8758435a44f00000f29e2a1054c39896b51028c40a4f0440d616c8608d95d9e7375152ad9bc4743c0854cc3153625a068a452c845, 0x10eac962a6e0600bc440a818a9684c59a598664540005bcb7d372c51241d897010b5a2627929b2381e05400001ea2c3c000987312d68a001e53d1028c40a2a1050784628c89e0d64f69cc108994ff32021a27566b894f91b, 0xb3404023d551e011c0055a1e03c0000021ac4f0a414a4593ee818302bb3fe7e2de5ba860a602f06a534ab9582685b40055a43c5600055a43e55c004c29fc534004c29fa5300055aa045280055a9f45200055aa004f000002, 0x2760000125c0cc20c115862bb6b565d9a02007cbe01d234b389d832262030b229a03a002ad2b82f8000010834b89982915db5ab2ecd2cd02007c6b81d234b393503201859045a9a0a4002ad01d03a000010220cd6186b5ad, 0x68b74c300030163406a1f9689cc398d65296b67a0859893da7c4f730a00006a1fa1f45e64510a302806b5594809e94687310a600c29305be0bec322d53a470c0000b8f724c28004802d95d81e2bd71d5811c300002ad4f3, 0x3eb40c380006a0b89713543c0b80018947caf03c96047a6280002303c8f5262c50f226d2b189000ac10fd8646284109a300e810d1f2d50461153818800087c17834b0c8c50823010c10d1f2b30460855e9870008b16e130, 0x5546182f1874c83190b988b0c8c50822d0861d169256136600004cf18934152cd39a3348c400001a616aacc4b5a358c021f518a28a7a8943d6355b93330c17864a5823e479552b026096c631873106294d02e46173d6281e, 0x4b047c8f2b0456ab95518531573cc482f564b400f985000034c04dd9bd58a504c4b5a3595b885b0c89d0807447c958af09b58a6140000d43e602c6985aab3114528cb5a53c648a01aca250f4c956e4f499ccc4b047c8f2b0, 0x31262919040a2c6000002308aa815a11d262a7d2c0ee3140010f27d08a624004c2a2861c004c2a246180000dac46025028a43e53d0f185b1a9f53f04530a00006d623012814514f43c326625ad1aca326ecde43eadc99885, 0x48431c8e0c64b096c1918b0002144ccdb5a84c017adf3140011422923a624004c4b5a28006a1fa1f3214727ea22100c3516a27454c3985000036b121f301376504de988a2ad68d630b2d139a7a0bd43d3f51130d44cc3d15, 0x27b332674cf31c62c0018e3261cd2e22c2600bd6f18e0009011115d9a09700f01f459698c98000da628aea2218d3413181e03e472d328f31c0011918551453d462343000350fcdd4526266f11d556ab4c52444441e43a201, 0xa481c0eca027613c0692003a002ad00d01a0011a2323000350fcc45156b4a78a030a62c2027150c0784ca444444f8c722923aaad568740f258d2580d0013266613d31c001191859896b45028a29ea311a18001a87cc5cc9, 0x27c000018ea1aea09668c52bb280ac00d276000200ea42c9b06b2cd59c374b1a151ba001212821341d8000500ec040ac00db5a53c23a88554472790c618a9b029000ab411c238002bb3cd1492008e00001d860cc08823a5c, 0x23e5742a9800015690e8dd0009714a0d6aab63536876000206c301d0cc08819da5106ae55981f0869c9728520ec375112574c83588e10f59caa90a96403a0017288303e9c8630dd51e4715513b4d89849f11b1ba002ad180, 0x23665c002b04c447062a8d330000ca8c632e0011d2632381d5211950000084182c1ba560c998901a5766414131d338a0800ab4624c4800ab4280c98000a0374ac14f31600003076300018000033012808d1800000406edad, 0x4d83a81280003a01816081b0c6601a824568ae82281e4e268d54980969404062af018000d1a972401e51e9a300046c3a2420a03754494f34600001806058206c30833169225a092283280ae88751ea08cb99800065ccc28d, 0x562204495a59b862c5400000421c5401e03eb42d32cf51eb506b11b2da2144080c04a9591c99818a090495a0300ac0290001020cc112b3086b943301d5728e40fa720a48881293b04a001112e50cc20c12aaa484470632a5, 0xb88a90e42c3546664da24b13eb54daabd534584d28009572a4da0005641053929736a68d33ab91b46940008b26881cd18000f24810387900000c2901e03eb42d303f59ea3c6b11b1503153626218c5743c4a027600001266, 0x59c46ccc9bd03a2d8df0000040c04412f56c2056f843066accde800276696cd2cc332694000521ac694544f205e46d2d1a500000c010d64d84ec290c60f12825095d9468612e26202d29a6e2b123729d1ccad0f26941802f, 0x94328c0b00b9eb56436819103619240225961984181f59cb36cd1be37a316d58dc4ae889328f0b186d55811c3de3c0005a34e410421ad23de000018020173d6d68109412865181696c21276da29df564369a503e0b101216, 0x42e3d552349700c800ab48700800000400ed680b0323c0084f59ed282ddcf796d61a7c084ab33b5215a29e33be7800b00000c015ad0160427aca094328c0b5590da06440a4804561acd0f02ae3c0000030056b4084a0, 0x4593f28182f298b70a69335146f8005862ae4b81728a0f04cca7ab32b00926e1bd47a1144e2e54e28000f0ed1d8ae53413037c001382b426a6f40013e1e05752e5862ae19819da5106acc4396d086a955511c518a36ac884, 0xae54781f07e7fc0013e18c98d3625c2ae6d4ff28f08210138dca5749286e0894d07f8005c4260a95341fe23ca8ce42b45ac3704eda649407cff00040c9bc4e9c85ac7f8000021084f87815d4b9618ab93c9fe6f8a414a]
private def c_0_2 : List Nat := [0xa080d4dea681d88200058654b370e40835886f8ff00003c07ed31be0004783ba060ee0000193e1e05752e204b0c55c421be51b4111108328265c6316d9432b51d4a394d29cda1fe5667fc17dc4578a940f1c8494b12e4084, 0x4180014628dab282c0013e408210111991e0576c315705eb710428c51b565040002ae4f90258605eb712e1304104712d8c61244b81728a53453c6423db628200013027c971025862ae3c2790c64c68e83ba145207fae2083, 0x4b9618aba8da088889808332e3195edc44c6584ff2a332e0009f25c409618aba0c5748880f1974e2a3c2020d0004f9020840446647815d4b88211620b418888cb8c652c98d1d077410001165862ae6f41718b5741140f271, 0x37a8f42289c5aa27000066b0c55d060234e210022ad3410002ad18530a001162dc05e7f8005860664cc6ea06ab27f8cb80027c812c31571e05752e084044820da997266375035593fc2100055ab967f80019927c8101120d, 0x463655e0ec0004f902157b0c7f89728a29e5603302e05e4c10620019098d3411c23c97d484d01d8078deabc1b28340013e40855ec31fe25ca28a79580cc0b84e0234e211548ad6418af0b020c000851480c813a8e906000, 0xec0009f157409618422401d8add2e11a5141e0a791f2b0198232144e032011a6b57e9c498034080b4c420001089009f204b0c55c781973fc82c9702e514614c994f31c562678664100bc9820d41847d002901909a0761bd, 0xecadc7625c2348209306608c3753814f24c000419582764995d02f060b7c93000410aed0593b03c20d5f8344100015b8f0576b6eac9939916353301a18a9b10580005eb7c182bf10608d04000aab634c9cc81d8000ae876, 0x987312d695d2c48a0b100000602caeca008e0342380000402c0cd8645a2a8aea400ec498000841e01d95b8ec24c8103b0001e01d95b8ec4b84683c1260592e8330442b053c90a6f42a084652c04d84c06326624c002c30f0, 0xf41551e83208ea4021043568b8c1a0995b0b507507a00000c0595d93f2806b2080f082c8e26cb423142a8662b00340680018c1e10580001600ec315d940a254414f08e19a7c8552c4800bd8c74b20d098ab957807904000, 0x132b51728eb01a0000180b0043592e15d55b2803d2894cc0344096424011c082904b01098a2a0132b51728404100000128851253c084db30a264b200000602c010d64b8998068812bb27e500784164713626b436abad0964, 0x684c55e2b903c034000030163592e15d9401e9448475100424f80db42478b220801a002e2a663de4c41926bbbe8200055a4405900000b0060086b25c2bb2813300d1021e8b228908eab490208062965488ca084115362e2, 0xe62a84cca00201e10591c4d686d572a20645ec21a9001c0000125c01aaed5b81a03cb415f81f06886d0badb08c57d488b601d27eac9210eca240700001600c6b25c2bb2803d010512a202394f01b3e42a9624005ec63a59, 0x46057d0400000400c23d182c4042e3ca0ab25880000300411e8c131941566dd87316c46d5815f2389ecb100001664c3c4c80e446c8e2af262002ad5150f4002ad51708e002ad50f0340000100301aadd2e26601d6180e204, 0x5c472077291428800bda085303b0afa0c01c002ad22b418002ad2c24100000100b01aadc0758d08f4600d51130d44cc387a27caec3316203d459682bf08007c1a2e2084a45041934fb320902a12c4000018029416ec398b6, 0x9896b4504c840a1cc428995282800000201a0b25d2c0064b69682bbab29013d87316c5f0af22f01c00006abb01c1244181e03eb400680000402c06abb56e03ac681a08f4468c186a2661c3d16203807a8b2d057e1000f834, 0x4cc868550c5512a20900ca55c964189ef23c96148042628a804cad45ca3a81880000655e5004f1405609004f001569150a000002c0715d1ac970070000160365d02c57607d600325b4038c98a0990900c707699c0380051c, 0xec034000020165880680e063619168b62ba9003b0b60000340703102171eaa91a4b8588000032af280390a002046c1880001b2e8070a0062aec0fad02bca624f80e00000c0580201a0b00704f0cc282504ba2ae35840a5c, 0x154100be4a0239378c2a0c10a264df2d4154002ad4dd2f8000ab93e03d6190c8c61ae9b0b1000238479558b60000080692f01ca703c073b760c40013025e46c8e29b01c0000100b01a55c075860625885b11b45e57439a40, 0x2f9282514a89bd29253ca60bc000011624e255c555860804f878185106114332e10bc5227d8734b88b01a9305ba178000022ae4f84285e314970c005e0000080f9be5a0998b688530a000018022c49c4ab93e4088610c873, 0x94128a6f4a494d29c550c646f2a02f000007281450b655c832c315727c98d2d97b2604c82aa90564110438aa00000c424a05142d95720c27c812c31572c41791f0c64c607cdf17b5a01540e85e00000c0113e1e017842237, 0x8811c0000206290039a5c27c0640682f25f2e93b03003eb0042000016358aea5c062002c301924c0c40c8000040c48d93e0bc970398310000081893e0bc9703983100000c2f0840f12802f0000060089f2041e02102f17c, 0x94e0343c1305be4bcab93e05e9ac5320b062000058020320c55b8471d89703991a0ec64e674c831c0640000b0040c55b81901a900398994b806823d11a3061a899870f5458422df57e0c25d04003cb893b0ee13c4c100226, 0x1ac1b6654cd27a0340000303328018a880200343b2df06020cb220c2644782aa580cc3210d80d00000c0cca0062a240800d05e0b0ab8a009e4d0900664b286865076000a254414f08e0000180b004064be4de94128a524a6, 0xab42ed1a81e080b243b000017320c706d00000c068020163589f17c94128a6f4a410b299204a708e1e00713095a0c462a0b4d20c4004a89552b01880000403568a4010a0640000300402c0c97c941378c98310213382380d, 0x29862a16236a58720aa0009913290f14c00006cba03d67c228a04e008050000ab48d11a8a036a0d15e0a00015691aad305eaf099a6f4782290909d112b585000026a44c4f0000f082c98269132000998c923e96042000, 0x9740b2dd8781544c05d8214de10821ad61540025d02c56caf4218204de2ec004ba0596ec3c2041540c85b2574ca46c8e216526a682197b4dea98100ef37a2a8002110583150b11b51e2d9080cf13426d728b6001568620b6, 0x4043100000b01a9689f11b0623580c8ecaaa1d9528841ba2ec3315824232d0a8bb0000080580d1ac066aa8311d89689f11b0eca94420dd0f04c16f0854d2264c986d990278ac0a037c07c552b636a6d93397b21e9785d800, 0x4221984e00000402c068d603355423878260b78428311d92eae1840964b2501a1204665c332d51ba3b4a7a0013827000002016034188d60323b2aa878260b78428bb58a930624ba1072c9091970cc99c6e8c9176002e25d2, 0x1b62700000b0040346b019aaa11c3c1305bc214189930db3207613e01c27162aa51083743309e1406f80f8aa422ad8da8434deb54101bd18827c4e00047aaf49a8c400002c0100d1ac066aa8470f04c16f085139712e902c, 0x1083745d86613c2802901f4222a95b1b50869bd6a82037a3104f83100002c6b019aaa5606592142a2ec0000b0040346b019aaa11c3c1305bc2145d8311d84f80709c1065602914f1976a01621553648552a2fba40cd2b299, 0x3102800000d01600818a2c1ac066aa8470f04fac68ec2f937e7009c9c538e7211b238abc4e000ab53844e0000163580cd5508e4f81892f0620000580201a4f86b019aaa11c3c00e26064c188ec9901b56f0851389303b2a5, 0x82199262e54222686480000402c068d60335542393e062a3c8d878238ac0420dd0cc64d5786d990b15160850a407c552ca36a10d690bb00002c0689c0623580cd5508e64c9f0832b02ec2913519613d3286d1402800055a, 0x1a0c5160851ac2ec3b0cb0592e833041422b946d8bb000b152609a1b6000058d61761d818840068b255d023196000058311acb145dcba03c0d164ad308a2ec0000b0040345009c0628b0428d60335542393e0a42ec16076, 0x2c0100d1ac06418a2c10a270500c99742ec3b040498b2572823136ae90902e0620000580d1932e84e0a01760c46b019aaa11c3c13e58aa3c0f11b238ad558045108b4cde8dd36a080658bb00008c1a2bc19600005802, 0x192000188191408103b04010eb25728830462ec17a924981984da09474958758744bf27c8d0dd23e3210a0bb00000806a2c574214172041760000580d0040c4429483fd3eccb8734302800000201a8110c0850e7378be09c, 0x17600006819062281020bb58a0796824f59207c418c90cc115699bd5221555295f4c6ac06c07446e2800000b01a0bc188a04085ec2aa1432e7f95e0ed1b4365340550004b890a895164c07680001a008189b506a7f902085, 0x5ba81c9a87600000806885118b746c00046e9583a8d7000008504ba082b943b1571b62684423b110000068a00580cc334ba0320c562aa503eb416515e086859582b35a4a406b8301763115e88c4a08dc3a8c4000370b0215, 0xe6468c98472b13209a92142aa446526c42c8090591b46e95c4303011099d5b2bd0143655980a0013080500a00007d62a4cba42200000201a280160330cd2e80c8311881d820aca5caaa810ab9060221010ea4be35c428d8, 0x2b0b592b0ca13e804078000042144082cb4ab94331571ac1d93623942c262e123b18ca1c9715801e03c000ea18a9b83b0001ac0c097ab652607d3723b10d6d12b4f20ea13c00002016034504ba2ae0b00c8310cc0cc27876, 0x1a02c1100f062270429482948b0b69fe9f73f28182f1140ce7f94c5bc818a69322c80b80000b2780880000b97403c078000045b4428811ac0b0ab8660440ced28255660c021ab6526b940f84f01e8891bcf225c0b83adaf, 0x1406ea8929e1d80000b1ac81012066b0c314494f2b406008dab00a4000058d64096181784f1060901aab408ab96cfa920a49b91dcb2474958758749e413c0000b1ac1784c11b9e43ac62a6c0a4002e28520bc13c00002, 0x4163153608a0000341889c01403c1704f11420ccc025014000068311380281700f09e0311ca56192198122b45741140f2710a41d8432821102280001e0809c5728eb4749b04d8c548422000002458214492650a032944886, 0xbc2291ba220f02711d0989b80d4330460586f411a4f0aa95d69874238be4230000040341889c0153703302c562888231bd046b401aa910bc0382aa5f0aa0000100d0629b0052b10bc229110832b03289aa654d00c04c000, 0x26a376d2833089692ed0215a09402a83025eaf4b00bb42a99c6c8300000080680a5620c51113546e17932a575a43288d91c472be42a8000040342300a5620c42f08a4441e04e0660aa374641334c81180000201a02958831, 0x9b820c0d51130c0ce8984130f4583d01a00000c0100d06128250ca302c4b80c80f014b8d721c8080b80198000160341889c01464c184ce08ea254406d0336966e1890600000100d014ac41889c0bc1e04522208c20cac14f, 0x130000cf9ba304f1445000ae9616c3d19b10710d6990b121566c9eb0136283d00031a704d4bc80aa0000692e08e00005ca508c0001984408800001ca108800001ca00660000180d0160081889c0140c2504a194605897019, 0x1c20120c9e724835c000300661125184608e0640d00a392312024141943100000d01632465000362718f119228467cdd18278c3240000b01a2ec620000f514295574392260040a00ca2ec0052a8ad4b0500003886b4c808a, 0x1763663a8ed1402ec0052aa867ac768ed0011d4f91f01da0000580d1b23680007a8a02ecd89c632507ce21ad320f286c800825142a04732ca35e188653c6d84f39ea24921e3e1d53fb0d9ff46893562e0b1ed3d924c6c000, 0x3ad21c9246d8a3004f31d3a67675f842a92f4d4a9d8b3ead8077800814fdeb00096cb47a1f008a86010eb1ea8da49228c6590f1f2999e63cf1f6009d33ef4d64bc1d828782153f53eb62e0f0ee00002c068bb1760003d4d9, 0x2cbf11f000034ce0da001140624120600cc224a308c11c0c81a0143606d0bb8ea3b4708041dcc34f51d61df21c9241e23474cf31468a562c5d80039f6620f57f1e04680057aaf63c00059b00304a088e1140012a19ea, 0x1618ab8000040344295300002cc113d000034cf8c4001140620bba5d07c5d8008a00c019844946118238190340285d9b81b447c9347338c4cc9e3c1176000069b1278000059922660000680b2424980019035a711e0121, 0x2cad95b000008380700000084a06f0fee704a00000600a50069222cc4c3000004208c28001a839de3180001308738e700002c6a0d4000ffdf63f22c0589ea97c00002cc896200002cc79600000084a15e00055edd958, 0xffdf63f22f8f1ce19c57cc624000010661125184608e0649e8c47fefb1f91b02f8620e19c57cc620003ec0020cc224a308c3102381927afc8d818030a4b5ff9866fa2505cb586e21c08b95b18061d9a18800002c69987, 0x9843e07c0000201e01813e36c4708dab036c000aba2d36c000cc13e27c0004e58633000018010020000008c42a6ffdf63f20665600d15e386621e3989314580b108073cd34c8997000008349910000084008000002cae18a, 0x72465c000300206d89f07832e1c88e11b55e1c8003ff002568b5b9c32e0000595a2b4000008c47fefb1f9197060040db13e37c4c4731c33de5adab97673c6c0c0371262000080780604f83911c236abcf78003303e0df000, 0x7d8fc8e28e86b25d8bc3bd262000008c42a6ffdf63f2262f14b00722b0068c418978e65ce2872000fb1f91b0002310a9bff78a581e38722b065c0d09732e0000109712e001f93ff002311e29607d80cc9615a73861888943, 0xffc1803308928c2314208e0640093d014068dd072252fca281c338a25c5cb7b2625685c8008a050819b7b724580a391730cef4988007e4ffc0d1c30600cc224a308c11c0c80127a028dd0723583105c9112622e4003ff, 0x1302600000d004ac4a38000134785d8000600cc224a308c11c0c81a0145085d8017fe2e4dd13d2621c85c8000041fc988002840c0198449461182381903402800bf27fe310dd13d0e46b0948b978e580c539e222645978b9, 0x38a6fdf21910002e61f0bb0600cc224a308cf18ad962312e75ea1113221f89433d3180000107e0fc0000598c3120001803308928c2304701451c96080684620000300661125184608e0640d00a38c4cc9e3c62b00000580d, 0x9b86440009c0626300013d3184f40058fb206300013d27a0009e93d00106a1059127a001f60011730f85dd190600cc224a308c11c0c80a28e068621ba27a260391313584a4ac188318644cb87e250d003900001a6a4cb800, 0x252d09f214032e1f9a020c000034d6a0900081d112080000c5038000042550300001657501800318036d2a02000034079fe00000c06802014ac4188309412865181625c8880c85e34a314fb80001a03c2f1a534a0000698c, 0x1767168c8300661125184608e06501a0c2f8f6c6920d312839ea95a30e83d0b17c00081db421600002cc820f00002caca0e00002cc6a0d00002c690d20002e40d1bf40d0f85d9c5a320c0198449461182380a28e824989ac, 0x15c880004c220a414000300662e5070d2a321125184608e0650195a30e8590f80087c2ee8cbdb7b45810f00017346405147034398af21c43a00103b2a438000069a04360022cc573948680000d336864003ec172068dfc3e, 0x13937041dc45628e4aea6234a9083a4a694e888da4ae95f2c0200410f2a5cda9a33fe720b0aa7346001729995746d54b1614e4b1c8f1c8506b56d7161000034daad534668c002074728980000d3648940020765288c00002, 0x8928c2304701451c0c9911067dd211feb8a8205106744c9112b5dc3fe3a84d999b9489c75000006008068833ee9d5370309412865181625c06407dc50156b8d1a92b5089c0000b006008068309412865181625c06407831, 0x56290841ab4a34720638c7001568638c700082abea334809206b2224857315d01f57aa3522a784e410547ad20ea225000c74d898ed450718e0010557d4f091546a4257407d390eb51ea003a8c742a4815850718e00018033, 0xfc4a1a0220446894903a976a5e1aa0ce1be9b8a90000140c01984494611823819404645019471d43d98e92000002ce78192fd08a11883062888670f54d89887b152848604d2a424dc9d6da27118ead49a0f60000340100a, 0x1767168c8300661125184608e0650180a28e3490721f79e5488a976414871a110528089da02250fce88a900040eda5138000041bd050001730f85dd190140c0198449461182381932220cfba0328e8200d21618039882ba1, 0x903484664337f0fecf085c8d28a4000de8143780000b01a155140002f8fb05c81a37e39d0343e176714390010600cc224a308c11c0cc1439e86611c2243486d0ea1e41a548a9000172624a91520010505c81a37e39d0343e, 0x94620c0b04125c9b80ca220bc314d2a3000081d3122f00081d3622e0002e61f0bba320c01984494611823819406028a3a274565d911ba10fc8b4000020e28ac00592b288a80013daf2378e7c22af508ce545b3960062c9d0, 0x37e501dab7e2b24d40000d2c227c00003004034460310140c04e2b19412841aca31060589701944403c2026e0bc6946285e00002c06d860922706b01926a6f51e84511827d0888c00000c0100d0620281809c56328250835, 0x2441ed9e32122e4b078bb264e1a4348009843c478800370671cb91100000c0100d0160684a8e706128250ca302c4b80c80a5620c4d69290ff1ce2532a684fc8699c53584d4a11ba33e609e3b7b2b8445cf07f00000c05ca0, 0x374609e3b9c25a61834800006068184a037e5cdda87b00000c0100ba5c1fdcb81a12a39c184a094328c0b0692846fdda9592285cde437e350301ae86900000c0580d004068184a094328c0b12e032029588311140048899a, 0xfe000cb1b238ef243d8000060080680b0340c2504a1946058970190141a5f64508e61e8348000060340100ba5c068184a094328c0b12e032574052b106239c4a87f72e1a4699906d51ce0a44a654fc8cd8ae38a63c3d942, 0x44000058021ac2150258601e13e6e11110771027800222b85701c82220000599c2fc724dc0ae1e31cc6b91100002ce098d352efc788000161e8908a015c000cb1b238e1fe281423e9128cf9ba304f1c4a80031a704d487b, 0x45821417a045656180f1110180951f13b5041406ea8929e0940000201635842a04b0c670bf1c908021c20ae43702ba398f11ae0bc0000204402c6b04f29052a7dcfca073fcae94c430536c31932da03cc716405f338982de, 0x38cfb004c501b3464b28953806360dbb5044450123621a6301bf02400002c120cd6ee090004c216e0900000b0043581122c10a812c300f04a20c330249b80d55a00c5741152b23903c9c4290860eca084402200002c010d6, 0x2a4711079eb43c8a1148d23128386f1cf43308e113cf4355e8e821bb2b169151cb30231d169056dc3d47b0ce45c89917a6e4601795c90d0e837c4fbb80485d81200000400c0680b0340c2504a1946058970192ba02818869, 0x2626b094c1443a871a11cf432878c39052810886920d312d35a057a1421f9a43df6da37c6726e048000be3ec172068df8e787c2ece287227b5e68fd200034641803308928c2304701451c0c9911067dd211feb8a80901a08, 0x744e84bb0240002e41803308928c231a887c2ecd851908e06501a1d43c34906a0e7445d90b3a11804c4c4025000fb05c81a37e39d0343e1767143913daf20068c8300661125184608e028a381932220cfba424105f012209, 0x4106c0d43cd30231c178f51ec3391322f4dc8c02f2b90e837cd189f76ea354991524adec1a80087c2ee8cb6c6da4141780000424c128007d82e61f0bba320c0198449461180d00a38a818739bf0486c0d40253888250f20e, 0x22889c82b6e19c37d370350000c0198449461182380a28e064c88833ee908ff203144235132444ad77140da80eaac0200000342e5ee1897b4394180332b6f161f0bba321125184608e028a381932220cfba423fd71501203, 0x6f84942800001a6d4278000e4fb0008b987c2ee8c80a0600cc224a308c11c0c9911067dd01947410068e220941e7adee3c5450350ad9891bcf68e7a191ca09611c224347410dd958b48a81abe07466e48a97641410199345, 0x4601795c8741be68c4fa8d526140960803606a0291250d23490698943edc1ee10943a140000b987c2ec0d3d40ccf11b80e50d2000058660cc002610d50cc0005cd190600cdbe0d42b6875dbb9222a1480003373045cadbc6, 0x1451db682f20a42498a1c0bc0005c830066112518463510f85d9b010011c0c8d241a6250fb6d7b84250e8520000281803308928c23047032808c88833ee31c27c141730f85d9474847fae2a034103c87a8f619c89917a6e, 0x2e68c8300661125184601451d0ebda30edb90e13110c0005cd190600cc224a308c11c0ca0301451c0d0803501482f0e5204875ed15a30e8703b1312e6e842900040eda83b0001720c019844946118d443e1766c040519, 0x8c11c0ca030340298e08817c3499911525224df609515c47c5b89300081db10b700002c0687a15c0000595012a000198449461188131e0e0201ae893000c71a28d21100005cd190600cc224a308c11c0ca032b461c3b087, 0x1262dc0003006611251846035464498250fc2545bbec156c78608d4204cd08a9296b624c000021562ac000300661125184608e064051470342b8b28b741a6e06d11f77e2dc002076402dc000020dc254005190600cc224a3, 0x30a881b6b40250218000b9a320c019844946118051476dc870988d50010505cc3e1774641803308928c230b10e02ada98871d448082b6e1264c4668000042c458800173464180330343946910210c1c1a98ea10ef687315e, 0x2e68c8300661125184608e028a381932220cfba42034f70af09369a2846c8001734640d030180398c3b8019a000290b71730f85dd190600cc224a308c11c051470343350e8d518061c82bdc2b6625a98861d470412b1d, 0x212434588701564818eb980806e42800019b0505cc3e1774641803308928c230d92b4375101316d8d483f12021a0005cd190600cc224a308c11c051476844a46eb6c1d41f98e0dd00000c014a094328c0b0c022a4a5a90dd, 0x1620005c90287c2ec848d40600cc224a308c11c05147032644419f74847f901a0816220055bc13721018e8f51be89917ddc0e8218004141730f85d80a0600cc224a308c11c0c9911067dd0118118e13c2805216e218608d4, 0x262c75b607e10c0005cc3e1760c0198449461185890d01451c23a08032644419f74846d0ff5c54063c87aa2645e1d2ee4aeb681046f9a395ef0546cb03606a09d27413edc14992513e00005ca721a000230b116200005ca6, 0x78235498a1b3722ac5b840638148000b9a32068731877b827c003ec0480d60a1cf8470883913daf35e800a1a3a116acaa2a0a02e61f0bba320c0198449461180d00a182350849026f83344309f0a4601e0a1b37237420220, 0x28e064c88833ee908ff203410068290f544c8bc3a5dc1be2c5e08803606a10ebdc2c087de7052000034788b10000904f8867d80d60a1cf8470883913daf35e800a1a3a116acaa2a0a02e68c83006611251846014149b73c6, 0x2c4624438b70fc30450b4b6988802800087c2ee8cb4668a880608001730f85dd190600cc224a308cf39e69ac16e000433ec0480d60a1cf8470883913daf35e800a1a3a116acaa2a0a02e61f0bba320c0198449461182380a, 0x1774641803308928c2304701451c0c9911067dd210c1142d2da622010c0000699e0a40000082406b050e7c230e50890d1d0b2a8aa2d13daf35e9f60b987c2ee8c8300661125184608e028a381932220cfba420a02182915b, 0xa0864290c73022184fbc61006c0d40691a48350721622a828c402400027c5cc3e177464051470600cc224a308c11d043d40d2580790d90d20005cc3e1760c0198449461180d0d42b6588c488710c0943f3c410c0005cc3e, 0x28e0686920e43e859ee3cf2ec828e19ac7441841286900081d940610001602cc930a4000310619381400007227b5e5f60011730f85dd190140c0198449461182381932220cfba024060901ac1439f08e1121aaf4742caa2a, 0x17746405147034218b034644025c30bdb1ca218000b987c2ee8c830066112518460341a44315a2c0f38d618568c0944abdb74270c348001734640d3dc2bcd21a28ab10c0004f8b987c2ee8c8300661125184608e0650180a, 0x8928c230b92501f8238193fc1221f0bba32028c88833ee51d0401a44057898b417c030cdc8405d03386fa6e10c0019c09f1734641803308928c2304703280c051477826e4200690fc2186920e0c28590506900027c5cc3e, 0x262e8cb9a167423946a8006702e61f0bba320c0198449461182380a28e0683f12810c185a010228645494b6e6bad04bc18512e2dc430000140c0198449461182381932220cfba0240651d040f619ce65370df16e00018033, 0x600cc224a308c11c0c9911067dd0120328e8207b0ce72c9b86f8f10002e61f0bba320c0198449461182380a28e068308be1ca409a014322a4a5a0b5d4566144b973744374000b9a320c019844946118238194060690515e, 0xe44f6bcbec1730f85dd1fa400068c80a0600cc224a308c11c0c9911067f80d0243c47189993c3e85606f03513e8a50c9cf6707e4284220901490d57a3a16550da2a0d22186a8dd04a254558f11b2b9cad0ea6000900000a, 0x23d6a96b163390a983c8000160346b09cb0c02ad282e48a8e86411e4280b8005ab0f29c4348000600cc224a308c11c05147032644419f74847fae2a024068211322f0e9770ffdb434613d388c752e58c1a80031804c09800, 0x34058d6139618055a59b862ca080f15020c2c4930b2b9d780c013e0019c16580873e110f5144ffdf90b00b11e6498530b3205739120a04157408600014c430530002b0822e610c0002c1075ce1600000d5726d53a132, 0x304f1054000b5c07c1fa8f0ea9391f88ba3427c0000a0600cc224a308c11c0ca0232220cfb9feb8a51d04035b94ae4278c74e81499c0b987c2ee8ca4240606834ab05240b83c886160a34e3a255ce27df2105246395b6886, 0xf706c540052491b6379fc1fe13aaa0a98bd2589f85f166bb57a8c200e002cd9e18dd06699007a86016cc5977f51c208801ae95d6bc4423ad056cc9e280d038eec5eaf5138fe1e98012524a9cd8aa7d4fd48000a000cf9ba, 0x7f067cdd1aa3847a8eb3e581813827000856fc4e704e0005963980700e00003d2a8a0384648d78367d0f1b613ce7a8924878f8150569d53fb1a24d0b50c4430a72f65dc2fc03800ae9464c69c135278aa6809a9f542a9553, 0x1cc30178138848be0d708aaed5e6bd58b39516c2c000ab41502a0004668c42405400000800bec3903260a1cf8470885104e31a704d48a8aed5e6bd1ca8b316ce81bb340f95e21ea2fa555a3b9b0dc138000013914a8a140b, 0x90efae009e009c000d89c6324f2827000006225004a005801df93ec0021399c40439f0882a0a21ea160fcc78a4147e1f52a816fe029c88a3b0063c9df3a90ea061ce00e002110f514415000bff1120b058058926165738d3, 0x7e4ffc009eb3886b4c808a2855d82ad7981473e11c221455e8e54598b6740dd9a07cef14f997d2aad25ce06f00c0003d52a8a013804456a5906e3a9f409c0003d450a555d0e41c435a6404504e8ea3b66c8e10087a8d51c2, 0x3fd714a3a0806b7295c84f18ece07a8484842884321552e3703a27100c0180000300403040d8603a0b0034dc10662d244b4283280aeab012498862a4252427cccac63908b169841591729725aa5acae53a2455082240384e, 0x5d61a05d3005e8454030000661125184622e4b1ce81d00051d2b04f49ab18449c85ac0300000a28e9581803308928c23047032808c88833ee13c63835406ac149dab112934038000140c01984494611823819404644419f7, 0x410ce06f1cf844064120010e4868c20351ea742caa2a8b47f82413daf35e8c88837d82e61f0bba3f480fc852027464fba42b8a8080d5b40837295ca7409e86c638064ac2900387552e1e5391551280306e201b6207466ae7, 0xa3f480fc8521aab9c270000600cc224a308c11c05147032644419f74847f901a081ea37d1322fbb81d0160001734641803308928c2304701451c0c9911067dd2101a12807466ae75d62840e80001451c1803308928c23047, 0x43a870b0131790138000b987c2ec1803308928c231b0350f38270000600cc224a308c11c0c9fe6701205cd1901451de09b90800b0270c030e335e7940262d01a40ab0580001803308928c230470327f8051911062e61f0bb, 0x27b5e5f60b987c2ee8fd20014644419f73fc51d040de6707e4e797d0a50890d57a090742ca9844540d47a806bb89b8aa0d003a8641612c2781786684e00c0001803308928c230802782e61f0bba32028a381a1ca3488104e, 0xb8aac5215a52ba13829a6354e3208ea1409c0003a87752c14c0000b00600806831138028184a094328c0b12e03337041da52baac42089d51e800ca8c809c00110a244ee0793a02c0000041803308928c2304703209009872, 0x1600c0100d062270050309412865181625c0666e08301f716d295d562888e404e4ac8e81705351ea587591d54e00c0022232a318642424281d08f2b00a600005803004034051c8062270184a094328c0b12e0333704180f]
private def c_0_3 : List Nat := [0x620005cc3e1774641803308928c2301a736250b9b9d3606200b12905c001f23e3386058001d0b2a8a85c80a0600cc224a308c11c0c9911067f8fbdc54040690ca1b162ae5599b903c07d5e03f502b4c9a28d05800c07800, 0x32220cfba423fd71501203410068031c1195050e797d8470890d57a3a06122d03501e0b818a6e5729d2da04109e31c2715556001c3487452e018002b64e44c8270000140c0198449461182381932220cfb9fe03e5501fddc, 0x9461182381932220cff1f7b8a8080d00638c81873c1443a73e11c2243461007a1b572acc0f01f390af01fa815a64d14682c006018000b90346fc051c6418f8c078000481c89ed797d80045c8300661125184608e028a3819, 0x90028c88831730f85dd1fa407e42951928e8200d0d00622500eb4038c39d060c06e20740000a0600cc224a308c11c0c9911067f8fbdc5404ae55981e03e7215e03f502b4c9a28d05800c018000481c9f60010140c019844, 0x17747e901f90600cc224a308c11c0ca0301451d0401a38c81873a0c43a078aa82c1f40b9b881e00041c8449305c00103a630580005cd190600cc224a308c11c05147034251ce34022a078000300661125184608e064ff338, 0x821380f02e7cc398af03a07e1845108d204db872a44018dded5923524018000b9a320c01984494611823819406028a38d241c1850b20a07e0007303a5ce0e8000b9a320c0198449461182380a28e4c494b4005c0005cc3e, 0x4a881adb41228030000010600cc224a308c11c0c8240261c89ed797d82e61f0bba3f4828c80a28e644419f74847f901208034018cb87e2506a06f3383f273cbec224355e8241d03091681a8f500613d0d8c703a9b93a5b4, 0x4566151039e6900c45126e4e8104270072aa018000b987c2ee8c8300661125184608e028a3b4118650d11b7e1a404c000300661125184608e0640501a1728a21f0bba3251df33d9258200d41b9080335c03e369050c8a8e5, 0x34028e220941ef209437f6fc50c060000481c89ed797d80045cc3e1774641803308928c2304701451c0c9911067dd2101a00c71104a0f3d68a06f1cf2fb08e1121aaf4742ca9848b48a801a1b018715031bf01e1f894013, 0x22a1d8078007d82e40318987c2ecb10300661125184608e0649995b1a809039001034028e2a0637e03043c1443a73cbec23844f610d1d0b2a6111500337286c2020c7c63043f00c0002e61f0bba320c01984494611823819, 0x1cc5790e893100289ce80703a0000180a0600cc224a308c11c0c9911067dc18a6e4e8104270072aa01c000b90600cc224a308c65c3f1283500b807be601e0005cd190600cc224a308c11c0ca0301451c0d0e62bc875a0070, 0x2624a4c439d00e28860825156df9a114001e0005cd190600cc224a308c11c05147032644419f7484069f33e3258200128c114401c4a39c6844540f00001451c1803308928c230474100d47a8871734640c9911067dd2101a, 0x7cc6c0d401604a30451007128e708a976664ec08a003000031f60b900c6261f0bb2c40c0198449461182381926656c6a0240e44f6bc801a32028a39911067dd2101a10f050e797d8470890d57a3a06122d00343603c0e81e, 0x32220cfba423fc80d040fa1c4018165dc0ea018002074740180007227b5e5f60011730f85dd190600cc224a308c11c05147032644419f7484068120062c46240600f38882507a281bc73cbec2384486abd1d030916801a1b, 0xa3283ce22094510f85d9eb40651c3f1284468ad102276648380780000e2e41803308928c2301a6de6a1b88d41cef28060001734641803308928c2301a17c394691026fcf20601a86e201c000300661125184608e028a3819, 0x8c2e68ca0987c2ec0d0c020a03d7622b30a25c5b82f01e000c603602c0001803308928c230470320280d0b9a3283ce22094510f85d9eb28e01c060c020a03db81854460944aa2d0180001803308928c230470320280d0b9, 0x846868dd9feb8afb0e845a00c0310dad211e6dd0cbc087c2ecf5d1fa408a42801601e0743f128350c91f022037e04c07800173464050300661125184608e0650119140651c0d3de6d80947b32472e8280e8000600cc224a3, 0x3471104a0f3d68a06f1cf36f08e1121aaf4740ddc5a00c0310ca1b780b48be88f01e2f8728d27bc1f809b4b440030000300661125184608e028a381932220cfba420061c89ed790342e68ca0f388825140de39f08abd001, 0x6701c86f1cf844868dd93daf35e8238193fc64441bec87c2ee8fd203f2148d4016a3251cfba42b8a0687315e6e2bad0d88f5a403c000030e44f6bcbec0022e61f0bba320c0198449461182380a28e064c88833ee908ff5c5, 0xe568b01876badc4b9a1976af81b71c51ecf6003800006004050b90600cc224a308c65c6f1b77d86a0810d20343945f51908e0650119140651deb8076fc864601156dce5c7b007000004050030182e41803308928c23197, 0x1ca0c05f43e17746419844946118ad16001e5cdd09c36ff42007800173464c3830066568063ec08928c2335d10e4f007800172fb0810d20343940180187c2ee8c80a0600cc224a308c11c0ca0232280ca3997350378db80f, 0x314e88d835d6e21c10e9e21bcce0fc9cf36e8642942272cc26bd0130360001803308928c2304701451c0c9911067dd211fe40480d0401a64c2858f0f51ec8bda41690277710e0df24c04c0018c03604c000b97d84086901a, 0xa32068728071a403de40e67d8408060300661125184608e0650181b2e6d743b13c0360005cc3e1774640d0e500e34807bc8386578733ec2040c05f00c014004018160e44f6bcd1fa400cc224a308c11c0c9911067fa8437f, 0x156dc50e9e21bcce0fc9cf36e8642942272cc26bd01300e000050300661125184608e0650119140651c0d3ff7d8fc80092c278200d8334438588e2209130509141a8312379e40e504adbd99219228f39b63a71ec074000b9, 0x6fccc8e187e792e88c50130002e41803308928c2304701451ccb87e68003c000b97d84086901a1ca0c05f00c014004018160e44f6bcc3e17747e905190661125184608e064c88833fc01c07bc81cc5780d9152eccc80e895, 0x27b5e68fd2008e51c0c9911067dd211fe438c98f10de3f273cdb852844ed58257a2cc23eee01d0002e61f0bba320c0198449461180d1762b4df9991c30fc255d101d00002c0687b0360005cc3e1774641803308928c2301a, 0x602f80d0e51a40cc224a308c01c98c3e1766b09481330e581f610201811c0c80a036f24e181d0e0200558871ba78809800173464180be0343946903308928c230072630f85d9ac25204cc381d7d84080600a00200c0b072, 0xae62e21a3fb03c0780001e8d2768edc9303c00290d239174969301e000745fc4333c20740000d0161fc09800018fb0008b9a320c019844946118238190340285f0d220401c9892901e04c4a97305ccc8438ca00e0005cd19, 0x18fb28fd2000232a0a1cf8470890d1d003a0782813daf35e9071732282540380302d464a39f7484580c3887048c908488f60d770350240002e61f0bb0600cd159186660900041439f08abb5798475e8e545bb16fb1f9469, 0x1728388a09500e0300187227b5e5f6001a321125184608e028a381932220cfba423fd7140d197195050e7c2384486abd1bb048cc860129648dbc47a1b5a4090000300661125184608e064ff00a17206a1f0bb02664441872, 0x1067dd212081bc73e1157a06230d11b2505828447b1d68c9b86702c0002e61f0bb0600cc224a308c11c0c80a28eccda082c06200005996058000180331724504a807019464224a308c11c05147048d00308c004800018033, 0xa3211c0cba14505681600000e03001bec0022e68c8300661125184608e0640d00a0485789882c32e7046522882861cdbb6f7bc864120001734661f0bb0488801803341c4504a8070061c89ed7908928c2304701451c0c991, 0x3a06ec0e81e0a00b0d60311d025d7637011e86d6902c0002e61f0bb0600cde4ba23140c40001a0142e4e08300661125184632f4642381940464501947058399b7a19162e59b60f60580000d00a1727041803308928c23197, 0x32220cfba423fd7140d01b0628a4740970a0bb1b808f436b480d80004801c0600a00200c0b07227b5e5f60b987c2ee8fd20a320c01984494611823947032644419f74847fae281a41a65ce08ca027050e79b78470890d57a, 0x360000602c03687df60b9312378e7c22006004051b704801e1f0bba32068e19c51d0f65b82196da3c40d8000020280180c058ce0390de39f0890d1bb27b5e6bd02400e059f60b987c2ee8fd200600cc224a308c11ca3819, 0x76edb41882e0000c0198449461182380a28e064c88833ee908ff2024068207a8f644c8bc5116968b770c48df7820c400003002028160de36e0900380c1730f85dd190600cc224a308c11c0ca03036e89ef976432859b8105, 0x600cc224a308c0c592831000008188310001c44135c062000160de39f088018010146dc0633804801df60b987c2ee8c8300661125184608e064a381a2626b09481b04a6fc17061280398c3905700d71b815b2665d90c988, 0x5c1c80080c058ce06f1cf844868e845a01400cdd93daf35e8120071730f85dd190600cc224a308c11ca381932220cfba423fd715042194360bd59ad21ea612da08f346a354193a062198828c30c2cc51002f0002e61f0bb, 0x2d464a39f7485714828316b686d052d25d623c0b00087c2ee8c905212dc41880005801c063ec1730f85dd190600cc224a308c028a381a04a6fc17a25360615119050c23541780005c01c5cc3e17746417b6f6e041417800, 0x1730f85dd190600cc224a308c11c0ca030340b81781b44a05913a2d2ec3990b0160000c0198449461185cc3e176fb01781b3600b80080a006030163380e4378e7c224346ec9ed79af411c0c9fe32220e8fd203f214812007, 0x3771680b07e25006c6000f4400b882b2500e0001803308928c2304701451c0c9911067dd211fe40480c478a4bb8a0122a5605c0b8002070a60b8000b9a320c01984494611823819406028a3a160c28280d8000580900380c, 0x4390038af160e800300001c018720600cc224a308c11c05147032644419f74847f901a081c401aee45b1f289917874006000060030e44f6bc8011730f85dd190600cc224a308c028038240583799c1cf84486abd1d0, 0x7f5662cf01b00000c1803308928c230470320280d0b915d1ccb29e2abf0f85d813382836c799700d06c02c6f8da03208c128975eabe1daafd1360b80f39a7ec0b000b315fc0780001a08806000abf53c0380001603454006, 0x4403c26003001026209cb0440000d8030600cc224a308c11c0c80a0342e45716587c2ec09c1b01870506d8f32e01a08c4d82e7340d8000060c019844946118238190142e40d43e1762b8b281383670506d8f32e01a8c9fb, 0x18000038190140000180600e000cc00b1ac0180000a06006819844946118238191734661f0bb00763e090ae8e65950699738278809806abe01e0dd5000a032a91248db1bea99fcaa925a2f1d802c06cef9da8ef058f20f0, 0x2e86a41817735ad6c198009844181800098440c178000267bc170000060901600000c064061b63de0680d81027c1240e02425f7656e0240000351602400055d0801b0000083981a00004cdb0160000280180c026000cc555, 0x88000cc00d088110000302ee6b5ae84400000c2084100066020041001308850400000b80b17907e0001613c0740022854206c002a054106a0021cc3e0662ee211eb0660000b02c0060b819833000660068330660028c82f, 0x5c024048003300340400900166c00c1201347a1f00808d364770d73385a0244730605dcd6b52010002610f4090002cd809a3d0f8045436ca004f41f02ca7ca0c8460000d41b00183e0e81f8410881100002e05805801844, 0x1de0122a11a3d475a439248da798e9c5228c72e0f04609013829809000140180526a414c0002c412148000030600c0001980600c00001605c5dc2800005c058b404e0000b06d04800000c230460006602404600005816003, 0x10154f5d19140020000080665e8d90018e70f06b8440aa000160160060b82a054000660068540a80023ac1b3647d0bd0338a1464221eb2ca150001a905e5d1ae044001308858330010e400c12067500224751da026210e1, 0xbc0000b02e2e81640000305e0bc0019805e0bc0002c32e160000012cb1cec7c2d88f0486c41787c7885dd8e0a8021868052491bcf39fc3b517a0b1d83be3c23b80f8a303c2a8000580580182e0100200019801a02004000, 0x1e162c07c21098004000010bf0f85d8548727edfd598b3c1200005f002024b28460901382f04600000404c7306a3601b0460901381d03f082d4c2f8000031ccb285508c1202705e06a0d81d03f082d4c2a8000b00bc2cb51, 0x9011807850060149ab84c0000b06204800000cdf0460000581716b01e0022856f012002b642c010002b656e00a00000c11b1f04a16c470131ccb28550bf0f8f10bbb1c150040052491b6379fc92c118241cd8b9134ed416, 0x828744f3b840b00bc2c8090120001601605c0240480001a020048002d667dab008000005f90050107240480f08c1202604e8280140000309c1380002400c064061ef36c5e42004e00066006840080000201b16b010000001, 0xc4000170162e2184000030be17c001980be17c004c21fc17c0004c80905004c153ac786033ee7e87a4f74020bc000009d08b21302404601e73ac1d82b0360202414012744271d63c2fb2224128303c02a80000249023404, 0xc064060100f04f89780e4263144c80e000058b386e000058b6069000004e805539a17ac7a1a844154000013a16122c8550bc154000010bc724343f87f27842f0000021202300f0be184313550d0000160620c4000069a4, 0x1c0180c80c36c7bc0d01b0e61bc388729901b40813e0920703a0c54169693491b1c8a3d4b07511226d1e2e50401153807600055c6787500055c5b07400055c0689e0e6000059930e4000cc00d1081c4001980163b037800, 0x3e07c0015703e07c0055a594b951aa7356eb709720510a8446d81f4202697f2a454e57c0f8002ae0345507f0001143cad304013c6587b00006c2481c0321d44daf95ca1dd278450461e43d00001a6f43c8002ae8443b800, 0xe254c0d80e09207147a960ea2244da3c5ca08022a701040002787674a2040001f33a1d80000303e07c0000e00c064061b63de068378710201e0394c80da4f82481c0ec84c8e11b0f4a494d87b9741fc1908c5a408021842, 0x10c0000188510a000cc10f10a000018841080001215300c064239ef0de4f8248729901b4db0100e21fc3c00e4b2994bda0b4d02088e11b1062100015710620c000c54b49841a0c6226a2c4180000c064120473de1bcdb073, 0xc9f09a0002604991c132000498130f02600001302024c000162f62480008702c230468131c823c0000301c2340008a05d320460000261c84500005854c438000021a4370811082144335f1020000188610c000cc0f7, 0x11e248420991380d03d4ba1402a054aa7154000508431520005089d0842a0000030382840008d5a42800009e13e00c038870f41e80001601400c3889f0000b8050030de2780001f13a0d01a0000061244e80013424c8d89c, 0xde0000181c038000030190186d8f781a0de1c40e2ca4a010c4526f03800007006032030db1ef03406c37849038084102ca08626d6904f064af44500010e1b44f88d13c01c4d0031261d03a0001140b83686d000d41d2886, 0xc550aa000660798aa000006c7c22434205aaa194362a80a8341082144336b02a00000d8f844869aaa1b9741d00e06f0e20858108a02a545e60150002355c88a0002841082100000d098710002843786f00086a2d84b, 0x1660000b0131262744d00305c20c5880013a1145800015c19c3380010e00c0d8ae0002354b8ad000058b507f0002742504a00027c498160da2304e80300e0284d09e10e1fc3680009e1d9b58ac00000c558ab0006607d8ab, 0x5222644e067160a685887a16610c5a8b642e86c448e3734c6c488b1000230488910000084889100000c438b616c000aba1216c00046a6416a000468a102c10c2180001a10c2180055010d692a636a0c8bda9a0860004f2e5, 0xea0005080713e21c5709e0061d41c00000363e12422434785fc1460be1843108102a2a8558ac0da12858b506bebfd0c88f1242644e2910f42c01c0b3086e690b8e302a0004e838070000008aa0fe2c4588000022ac368ad, 0xf20004e8a10400800009f4781d4000031041140009802c24c5700a13c2344d09d1421082100008a26d47ad30f64708d842534a98bd842000b956b04508a0005b0380ea2044c89c0860e00008d13a2840507b10200046a8f, 0x623050813104208001571d22080001f116204000870061dc3b8000021b4420866a08641c0451241e5d707b00004c3c8790007bcdb16b2d88683c8001082152c06d084224228751322701007a0f2204542a608a00005079, 0xe81ec0000110a2adb206f00000619d8f8b5160e5c243941ec278340ed2e83b8746a0070378810e2218550211042704589b0f410c703951220dd91b020d40dc000ae0d41a8000a106e0dc0009f4de26c000aeb5e22c0008d, 0x6e0021442e838074eec4c06e7ba0301d0010d4ea9dd8760dc001cca36754f2c4503a00000d8f8b51600ec22396378e521a8480561442e8670702f8610c40dc3707f0de1ec56a9175c2644e0a84361e85001500013c1a0b5, 0x60380700027c0180c82408e040628783de1ca641b62a6038248834c04707200e000034d3063000274508630c4000eb30a0c20002f9ee3ad0182f8006147ba0305f0007328d9fc3ac754f2c738f521df61db87c7e68fd20, 0x8740763704808c03daa8630482492c0851080d25d047604124258510deec41200002c5d43780001a684288003bb24cb291084510e3c481394768f642f0960005084b0920005085108e001b20850f62d4368ad01c27012000, 0x35620c000ae0d81b00008d52c1c80006d08a0e02280002c5c8318000030a21741c02a120078240a21ec3683808a23c49099138eb94887a0c62a05002400000c2885100066080851000006170150d11c21441c0c3018fe85f, 0x874186031fd0c40903184509e0d03b07b0e52e83b8850a21b00e0816460843a86f09620c52a3803a00023c063bb24c8804b8f1204249ec6112708708300011427a900692e8548721322a153d2f0de20e0a3a80fe1bc0000d, 0x5805817008010000cc00d010020000f80100200001d3b21321901d000492024140120741201d00157e12824000788f38e1008074000010aa054260680bc074f08097f07240a800002054340468510ba374708380741b85f, 0x9741d05581c0921c41088213822c4d87a1502a421aa71241fc29baa1c0e5c120355d6c10350360002841d835000230af0240000040a9cfb3164ec901db2f658e6c5901e1182404c8090502703606a0bc2c85801005400003, 0x766d5c448321607cd0b8b31c60edce31f07819d800300002741e03c0000b01708c1280ec000a10640c80006d1081141b88511e0384e0370002340183706e000cc0a606e000009d0b2a8a82645a0a40c0281cf09e0d03b07b, 0x3d473a43c3a802754ee4633987981e0008160d81b000a55031fc9d406c0000082f0b20202c0080000040a8547d8194e7c220a00c02904c27a86abc9d0b2b5ea2d22a06c1b44204506e1281c08510c23c490794361084ca91, 0x768e94790a60020a1cf8e7204663f80a4786384013b71e8290007f11b8f08520000042404601e12c198506b21440002c44a140000030660cc001980660cc0002e02c5e82580000211807bec090138e7808a8102c70836, 0x8c618c001f33b8c2a38061001010e7965a54fe205c3a890750f2c70398c282f8000a414c2ac6c938754f651b9267742f0003db24e471ec3ed1ae301da0aa0023d4833da14c0048119814829c690a400029c713a676e3d053, 0x268499360bc000498982720f0000010a8fb0329cf01e1182404e0781442f1f9a4147e1f0360be7381b000a8102c2f86139818e438683a81b02f800a550a2009e590e1b0003ffa5521e05d437f07529946e0d0000ea9e6, 0xa407e4329cf8444f6bcc5ab168a42985f3db24e099ec8d7208361d57f61bc9b85300073e8dc060d07e0eb86c86629c3786c0015357d06f000492af06c00000430c3a3dc1a00043f80e738308008d9270ea9eca3724cee85f, 0x4361084ca916b20c85821716638dcf08307cba18086707c0004e83e07c00046097106000278340d92e80e02110426c540a954e1b0000160d81b00000d0d81b00017b2d41b03600039e6d4cf3ac0d80002a3ec06c50a1f51f, 0x2250e806908a13c1a0720ee1a8408970261a40000a67c04c0001601400c0982e0e6028000ae15e25c000931345104a0003d87da17c603b4244000010a00cc25a1a3a16551545a3fa1b03688408a0dc2503810c23c49079, 0xa8b586b1d64acd59e95d2da614c57d557ad155ab5d6aad34d29b538a751fe9ed3e140000e653f0e60000083c3a146e031fd85c770348721561ec2283712486dda072000005aca1b06e0d25d064092c183900014219032000, 0xc0180000018e50bd851cc14c1861d1f114e000ea1e58502980009a13024ca48a500076ced4721400004989828a244000013a073e49c8e8f4244391d50c71c8ed06300075431bfb3981cc500683fa752170630014aab054d, 0xac61840056cac218400057a814b42b800a814ac2b800002742caa2a6147305306187477e140600b72e83687408e1243d87161ec445588b15415d840470002742b8570002685e0aa0001282db0e0b60004e85b0b60004e8a1, 0x14b5a8538478c6fec2b861a6159e98d68ad21769c53aa7b4f8398a687477e140600b72e83b86d0381244084f042c445508a030650c1b860300004e8180300000523d15400030d5facc18400061abf532b2061000186a054c, 0x87f0b8ea51b0a00ccfa04b2850fa8fd203f24f6bcc5ab175e8e50630311e4ebc723ba0600000102a151f60362850fa8fd203f2194e7c224344f6bcd7a3a1168e558b0a612cfa0330a018cf68910796551505e0e42823056b, 0x201e09f2fd292ce80800015c2883180011add03080003e69c2e8000027402283712486dda05b000151f643485e11c2b86f3d95ce98385a634e8f25380ba11c0054dac02e0238000020542a3ec0ca73e110364347402983e, 0x8b562ebd1ca07850a1f51fa40178fc8530967d01985007d0fe171d4a374f00c1dc044fd8eec9391c250348473b475e304403d816c1a07b0ba1dc3a0850c2204318972000411c01000000c080100000180c80c36c7bc0d01b, 0x606e581c8390002841c83900024c8c8500000b8c50470000b8bb0440000b91583e00146e948330001542f822036000258330a00600d0000580b8018160300600019801a1100c0000020542a3ec0ca73e1103627b5e50d1d0, 0x5e81840900013407c9506100028409012000284148290000b09885f0002b8520530000041e1d0b2a8a82f04f0681d83dcba0ee1d05581c09218c38821104270458501362283d32d1502a4c18432a2a9d98b511241a8703a8, 0x681da5d0770e8e9c0e0630d21c410b2d1145441c80015c2d034800126268a5839000004228370f286dd80290000041e0150a8fb0329cf8440f8220470721b42283707023c3ca1b08414c283af112cc42f9ae0521d409493, 0xd838c373e60e41c80008c37e1c80008d7d41b80008c1cc1b00008d6ea1a40002c30a1980002c3600e40002c3580a4000010341602c9d0b2a8a80c0660520d03b06c0732e83a3a7938190248710dcc684e0180000e42f04f, 0x24060148390cc1c8278340f72e83a0ab0381c4348821381b08287a0dcd981286a64a0400008c04a0940000102a151f643ea3f4829086539f0883688408a0dc1c08511e2483ca1b0842644e2916ac0c83d00e16085c348b3, 0x13049c1b00013ee2c198001186f00f00011870c0d80000e2796481a00027803ac50300029905c024000008150a8fb0329cf8440d8a113d4350fabc9d0a3f5ea2d520394040f102f0b21600d01e03722e90d23a4b49e94033, 0x108216a001b05ac7d7383302eecc4404404a169de0170000b84a85a0002840b8170002745085a0660000f01b1500c84c9467e619c4703306cf85cd03905a6cc2cbb262c1701680005c5e02e00005c5bc2c8001420b416800, 0x5a094440230b87e69082f0b01a4070001264582e0000142b84388d13a01c1182300028c5142449e08d5d27047a5fc473780460001285a7c60940002c0fc1680002e2b40b40003b06e1b41c0421121d4100aa08a2494888f, 0x162c6c1280e0000b0128250000083e0250013087e8170000040a8547d8194e7c224340dd0d8450f20ec478991381e80c06d124a445801a2fe2104280e3a1655150860701289ed798b562c180107f15021f51fa401780bb9c, 0x41f5aa83b000d65b1866004c881780005c008010000041ac010000021b4228925222c05988f1320dc1c04206485c448150a8fb0329cf8448690d8793a16551508410c2162d030020fe07180e0d84140bb9c088165af067, 0x42e4f6bcd7a4347422d0534361e418010b16519fc06fa801780704e70a2941db5708816017909062c981c80e0000b040039000d64178390b8199b8b811a80bc0009817a1980000b1a21700002e4141600010502e0bc1f322, 0x8811c25b678d23502e0506f2cb4470310002307385c000d65d69090b2d9c2c00005c0c4188007d8fc8bc0706b2c98848310000b0d102f0000040a8547d8194e7c2208a23c4c89c0f4060368925222c00d17f06e0e021032, 0x1540382f82905e0c4719ca07c1102384b8d21419686711c161bd02a036ef81500003e0a8150000da210250866001600000106e86c2288f0b6e783103b106c0574067076000460e8076000378547d81381d83170a2942c03e, 0x7c1102384b0551a4361870a0ef996861046038000010da114492911602cc0a8547d8194e7c224347422d08f1320dc1c04206485c2f030020fe2caa2a27b5e6c59460af4c2988120f286ebd0531381e80c01a2fe2243a820, 0x16000008150a8fb0329cf060041fc057a614c61113daf2868e845ab165180957a395655153f30bc1b44204506e1281c08611e2483ca1b08414c4c89c5222241907a1601d50b8181660681017f1540382f82905e0c47183b, 0x1362a027882152a9c492930ea1dc408aa3a1655151240be0bdd280b7980440949382700c308183ccbc009d1b1200d40d00b000029c981a00007cd781800004815af00240004c12b0240004e8110220001700b01600005956, 0x2310301f0000b4c3b040340001a4ba0380844d8a809e20854aa71241d03889c066061d517062ee942e818000274268180001d03889c0ee7f03038514abc40901363204c000ae16404c0002e0e0048000010692e80e021, 0xbc0c0083f84347422d13daf35e81e58b01d655150760681dc31cba0380844d8a809e20854aa70fe02c3a0711381e82188b07207c103a91a80b41181f00027803bdd0460004601605808010000100818068200000344b00d, 0x7560f4068000020381a4ba0380844d8a80ea0542a3ec0ca73e110770c62050d1d08b44f6bcd7a0780c0083f80de4902f38514a07c102f11200a40500a000029ca00a0002841e8290000299f8200000040a8547d8194e7c22, 0x1a000008150a8fb0329cf84417818010248fe03793daf35e8e500e068868e845a9741243b8630260701089b15013c410a954e1d03889c0f410c4587b157655150760140e82080d60a02800016142034068002d45ec2780d, 0x14000008150a8fb0329cf8448680707b1567422d03497412418010248fcece13daf35e8e55954541d80e0211362a027882152a9c3f85e7f00f2c58770c602c378138900600d00a07e04806b8514abc4118290140001715b, 0x13a098098000020542a3ec0ca73e1105e060041fc21a3a11689ed79af40f2c580eb2a8a83b0340ee18e5d01c04226c5404f1042a55387f0161d42487b156728923f3b381bc09c4803002836024036079822eb0885c0483ba, 0x1c0d4882817610c083201b03c0898c3a605005c0002e2dc078000a10ac06c0009b0d8069d530406a0680001e0360903607513611016859774f40480355d6068000340ee204554ba03808427813028f300c00013a0500a000, 0x62e174050000020542a3ec0ca73c18010248fce1121a3a1670075954541d81a0771022a805011030fe02787b15716a5d0490380844d8a81042a5538920fe1789ed79af40f2c5863016069498740e22703d043117501d5397, 0x220004e827030002610fc02e000128365e60440000102a151f606539f0890d1d0b2a8a8070349740701089b15013c410a954e1fc490740e22703b8811551682487627b5e6bd1ca060040923f3b38fe00501103005c2cba5, 0x1042a84d8a8152a9c4907f01602835011026051d281e0b2009d30177520fc0900d00e0080000710ed3c038000586a00b8000692e80e0211362a027882152a9c49293a8073df981174a0782c80274cea97485a0d005c0c2ea, 0x7f150037c3ea3f4800100f08c1202880809c7e5c28520ab270f61f591a0080000102a151f606539e0c0083f8a80fcc924220bc4f50d5793a1656bd45ab388a81e58b28c038278340ec1ee5d0770e82ac0e04910218c38821, 0x100084600e0000200101e014000020080100051986e010000050040080000200efb2119cfb303783281d3ad46cef4143c43840200200000402802b1e7242a04c012ce0eb0081c2010038000020542a3ec0ca73c18010]
private def c_0_4 : List Nat := [0xa01c010010060040002c006058020030000180c80c3df466974502f21000200000800424001]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4
private theorem chk_0 : checkSymLeaf 1581345 432800 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 2101 103 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 432800 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_0 G hModel
