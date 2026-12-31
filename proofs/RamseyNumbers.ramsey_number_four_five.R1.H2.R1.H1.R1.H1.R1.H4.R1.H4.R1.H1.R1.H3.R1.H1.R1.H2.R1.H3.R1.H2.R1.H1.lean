import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 432800) = true := by decide
private def ptags_0 : List Nat := [0x63063000470630000f0630006e14b, 0x1807118b1000f18b0007106300065063, 0xc03928b1c03918b1c03518b1c02b18b, 0x1403948b1803538b1801738b1403928b, 0x496710005947100051471000494710, 0x5d67100059671000556710004d6710, 0x59871000558710004d871000498710, 0x59a7100055a7100051a710004da710, 0x55c7100051c710004dc7100049c710, 0x4a07100051e7100049e7100059c710, 0x5e2710005a071000560710004e0710, 0x5a671000526710005a471000564710, 0x554810005e871000568710005e6710, 0x518810005968100051681000594810, 0x59a8100055a810004da81000558810, 0x55c8100051c810004dc810005da810, 0x5e28100055e810005dc8100059c810, 0x5a681000526810005a481000564810, 0x2d4910005e881000568810005e6810, 0x518910004d89100055691000514910, 0x55a9100051a910004da9100049a910, 0x51c910004dc910005da9100059a910, 0x5a491000564910005e29100059c910, 0x568910005e6910005a691000526910, 0x596a1000556a1000496a10005e8910, 0x526a10005a4a1000564a100051ea10, 0x5a4b1000564b1000568a10005a6a10, 0x59ac10004dac10005a6b1000526b10, 0x564c10005a0c1000560c10004e0c10, 0x568c10005a6c1000526c10005a4c10, 0x5a4d1000564d100055ed100049ed10, 0x4a0e1000568d10005a6d1000526d10, 0x564e10005a0e1000560e10004e0e10, 0x568e10005a6e1000526e10005a4e10, 0x565010005a6f10005a4f1000564f10, 0x5e931000569010005a7010005a5010, 0x456618005146180049461800454618, 0x458618005d6618004d661800496618, 0x59861800558618004d861800498618, 0x51a618004da6180049a6180045a618, 0x4dc6180049c6180045c6180055a618, 0x4606180045e618005dc6180051c618, 0x5a461800564618005e261800520618, 0x568618005e6618005a661800526618, 0x4568180059481800454818005e8618, 0x55881800458818005d681800596818, 0x59a818004da8180045a81800598818, 0x59c8180055c8180045c818005da818, 0x564818005e2818004608180045e818, 0x5e6818005a681800526818005a4818, 0x49491800454918005e881800568818, 0x4d6918004969180045691800514918, 0x4d891800458918005d691800596918, 0x4da9180049a9180045a91800558918, 0x51c918004dc9180049c9180045c918, 0x45e918005dc9180059c9180055c918, 0x564918005e2918004a091800460918, 0x5e6918005a691800526918005a4918, 0x496a1800456a18005e891800568918, 0x564a180049ea1800596a1800556a18, 0x568a18005a6a1800526a18005a4a18, 0x5a0b18004e0b18004a0b1800460b18, 0x49ac180045ac18005a4b1800564b18, 0x59ac180055ac180051ac18004dac18, 0x5a0c1800560c18004a0c1800460c18, 0x5a6c1800526c18005a4c1800564c18, 0x564d180049ed180045ed1800568c18, 0x45ee18005a6d1800526d18005a4d18, 0x460e18005dee180059ee180049ee18, 0x5e0e18005a0e1800560e18004e0e18, 0x564f1800568e18005a4e1800564e18, 0x5a7018005a501800565018005a4f18, 0x5545200051452000454520005e9318, 0x4d652000456520005d452000594520, 0x598520005585200045852000596520, 0x55a5200051a520004da5200045a520, 0x4dc5200045c520005da5200059a520, 0x4605200045e5200059c5200055c520, 0x5e25200056052000520520004e0520, 0x5a652000526520005a452000564520, 0x454720005e852000568520005e6520, 0x458720004967200045672000494720, 0x59c7200045c7200059a7200045a720, 0x564720005e2720004607200045e720, 0x5e6720005a672000526720005a4720, 0x49492000454920005e872000568720, 0x596920004969200045692000554920, 0x49a9200045a9200059892000458920, 0x59c9200055c9200049c9200045c920, 0x5e2920004609200051e9200045e920, 0x5e6920005a6920005a492000564920, 0x496a2000456a20005e892000568920, 0x49ea20005d6a2000596a2000556a20, 0x526a20005a4a2000564a20005e2a20, 0x460b20005e8a2000568a20005a6a20, 0x564b20005e2b20005a0b20004a0b20, 0x45ac20005e6b20005a6b20005a4b20, 0x460c200059ac200051ac200049ac20, 0x564c20005e2c2000560c20004a0c20, 0x568c20005e6c20005a6c20005a4c20, 0x5a4d2000564d20005e2d200045ed20, 0x51ee200045ee2000568d20005a6d20, 0x5e2e20004e0e20004a0e2000460e20, 0x5e6e20005a6e20005a4e2000564e20, 0x564f20005e2f20005e8e2000568e20, 0x565020005e3020005e6f20005a4f20, 0x454628002d4628005e9320005a5020, 0x496628004566280059462800514628, 0x49a6280045a6280049862800458628, 0x55c628004dc6280049c6280045c628, 0x564628005e2628004606280045e628, 0x5e6628005a662800526628005a4628, 0x55482800454828005e862800568628, 0x458828005968280045682800594828, 0x51a8280045a8280059882800558828, 0x55c8280045c8280059a8280055a828, 0x4608280055e8280045e8280059c828, 0x564828005e2828005a082800560828, 0x5e6828005a682800526828005a4828, 0x496a2800456a28005e882800568828, 0x5a4a2800564a2800556a2800516a28, 0x460b2800568a28005a6a2800526a28, 0x5a4b2800564b28005a0b2800560b28, 0x4dac280045ac28005a6b2800526b28, 0x460c280059ac280055ac280051ac28, 0x5a6c28005a4c2800564c2800560c28, 0x59ed280055ed280045ed2800568c28, 0x45ee28005a6d28005a4d2800564d28, 0x560e28004e0e2800460e280059ee28, 0x5a6e28005a4e2800564e28005a0e28, 0x565028005a4f2800564f2800568e28, 0x49473000454730005e9328005a5028, 0x456730005947300055473000514730, 0x498730004587300059673000496730, 0x4da7300049a7300045a73000518730, 0x4dc7300049c7300045c7300059a730, 0x4607300045e7300059c7300055c730, 0x526730005a473000564730005e2730, 0x5e873000568730005e6730005a6730, 0x5d6a3000596a3000496a3000456a30, 0x564a30005e2a300051ea300049ea30, 0x460b30005e8a3000568a30005a4a30, 0x5a6b30005a4b30005e2b3000560b30, 0x55ac300049ac300045ac30005e6b30, 0x564c30005e2c3000460c300059ac30, 0x45ed30005e6c30005a6c3000526c30, 0x5a4d3000564d30005e2d300049ed30, 0x4e0e30004a0e3000460e300045ee30, 0x5a4e3000564e30005e2e3000560e30, 0x5e8e3000568e30005e6e30005a6e30, 0x565030005e3030005e6f30005e2f30, 0x5d6a3800496a3800456a38005e9330, 0x5a4a3800564a38005e2a380049ea38, 0x460b38005e8a3800568a38005a6a38, 0x564b38005e2b38004e0b38004a0b38, 0x568b38005e6b38005a6b38005a4b38, 0x5e2c3800460c380049ac380045ac38, 0x568c38005a6c38005a4c3800564c38, 0x564d38005e2d380049ed380045ed38, 0x568d38005e6d38005a6d38005a4d38, 0x5dee380059ee380049ee380045ee38, 0x564e38005e2e38005a0e3800460e38, 0x568e38005e6e38005a6e38005a4e38, 0x5a4f3800564f38005e2f38005e8e38, 0x565038005e3038005e8f38005e6f38, 0x5d6a4000456a40005e9338005e9038, 0x568a40005e2a40005dea400055ea40, 0x5a6b40005e2b4000460b40005e8a40, 0x460c400059ac400045ac40005e6b40, 0x45ed4000568c40005e6c40005e2c40, 0x5e6d40005a6d40005e2d400059ed40, 0x4e0e4000460e400045ee4000568d40, 0x5e6e40005a6e40005e2e40005e0e40, 0x5e3040005e2f40005e8e4000568e40, 0x456a48005e934000569040005a7040, 0x5d6a4800556a4800516a4800496a48, 0x568a48005e2a480055ea480049ea48, 0x560b48004a0b4800460b48005e8a48, 0x460c480045ac48005e6b48005e2b48, 0x45ed48005e6c48005e2c48004a0c48, 0x59ee480045ee48005e6d48005e2d48, 0x5e2e48004e0e4800460e48005dee48, 0x5e3048005e2f48005e8e48005e6e48, 0x5a4b5000564b50005e2b50005e9348, 0x5e2f50005e8b5000568b5000526b50, 0x5a6f5000526f50005a4f5000564f50, 0x5e3058005e9350005e8f5000568f50, 0x5a705800527058005a505800565058, 0x5e9358005e905800569058005e7058, 0x526d60005a4d6000564d60005e2d60, 0x5e8d6000568d60005e6d60005a6d60, 0x527060005a506000565060005e3060, 0x5e906000569060005e7060005a7060, 0x5a4f6800564f68005e2f68005e9360, 0x5e8f6800568f68005e6f68005a6f68, 0x5a4f7000564f70005e2f70005e9368, 0x568f70005e6f70005a6f7000526f70, 0x5a507000565070005e3070005e8f70, 0x569070005e7070005a707000527070, 0x5e9380005e9378005e9370005e9070, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xa9462010a1462010994620109146201, 0x9c46201094462010b9462010b146201, 0xbc862010b4462010ac462010a446201, 0x9188201089882010bd862010bd46201, 0xb1882010a9882010a18820109988201, 0xbd882010bd482010bc882010b988201, 0xac4a2010a44a20109c4a2010944a201, 0xbd8a2010bd4a2010bc8a2010b44a201, 0xac4c2010a44c20109c4c2010944c201, 0xbd8c2010bd4c2010bc8c2010b44c201, 0xb5222010ace22010a4a220109ca2201, 0xbc8830109c883010bdaa2010b562201, 0xbd883010bd483010b5083010acc8301, 0xa9ca3010a1ca301099ca301091ca301, 0xbc8a3010a48a3010b9ca3010b1ca301, 0x9c4e3010bd8a3010bd4a3010b50a301, 0xbc8e3010a48e30109c8e3010a44e301, 0xbd4e3010b54e3010b50e3010acce301, 0xace23010a4a230109ca23010bd8e301, 0x920c4010bdaa3010b5623010b522301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbc8c4010a48c40109c8c4010ba0c401, 0x9c904010bd8c4010bd4c4010b54c401, 0xb5104010acd04010bc904010a490401, 0xbdaa4010bd904010bd504010b550401, 0xa24e50109a4e5010924e50108a4e501, 0x9c4e5010ba4e5010b24e5010aa4e501, 0xacce5010bc8e5010a48e50109c8e501, 0x94525010bd8e5010bd4e5010b50e501, 0xb4525010ac525010a45250109c52501, 0xacd25010bc925010a49250109c92501, 0x9ca25010bd925010bd525010b512501, 0xb5625010b5225010ace25010a4a2501, 0xa25060109a50601092506010bdaa501, 0x94506010ba506010b2506010aa50601, 0xb4506010ac506010a45060109c50601, 0xacd06010bc906010a49060109c90601, 0xbd906010bd506010b5506010b510601, 0xac526010a45260109c5260109452601, 0xbc926010a49260109c926010b452601, 0xbd526010b5526010b5126010acd2601, 0xace26010a4a260109ca26010bd92601, 0x8a507010bdaa6010b5626010b522601, 0xaa507010a25070109a5070109250701, 0xa49070109c907010ba507010b250701, 0xb5507010b5107010acd07010bc90701, 0xa45270109c527010bd907010bd50701, 0xacd27010bc927010a49270109c92701, 0xbd927010bd527010b5527010b512701, 0xb5227010ace27010a4a270109ca2701, 0xa45280109c528010bdaa7010b562701, 0xacd28010bc928010a49280109c92801, 0xbd928010bd528010b5528010b512801, 0xb5228010ace28010a4a280109ca2801, 0xa4a290109ca29010bdaa8010b562801, 0xbdaa9010b5629010b5229010ace2901, 0x82883110728831106a8831106288311, 0x7ac8311072c831106ac8311062c8311, 0x83c8311083483110734831107308311, 0x828a3110728a31106a8a3110628a311, 0x7aca311072ca31106aca311062ca311, 0x73143110834a3110734a3110730a311, 0x8b54311083543110735431109b14311, 0xa39431109b9431108b9431109b54311, 0xbc1431109c1431108c143110bb94311, 0x73563110bb1631107b1631107316311, 0xbb963110ab9631109b963110a356311, 0xbb983110a4563110a3d631109bd6311, 0x628c4110a41a31109c1a3110bb9a311, 0x62cc4110828c4110728c41106a8c411, 0x734c4110730c411072cc41106acc411, 0x731441109c0c411083cc4110834c411, 0x8354411073544110a31441109b14411, 0x7b164110731641109b9441109b54411, 0x93984110a356411073564110a316411, 0x8b145110731451109c1a4110bb98411, 0xbb5451108b545110835451107354511, 0x731651108c145110bb9451108b94511, 0xbb9851108b965110735651108b16511, 0x9c1e5110a41a51109c1a5110bb9a511, 0x8354611073146110bc1e5110a41e511, 0x73166110b4146110b3946110b354611, 0xab966110ab56611073566110ab16611, 0x73144190ab9a6110abd86110ab98611, 0x9b5441908354419073544190bb14419, 0x731641909c1441909b944190bb54419, 0x73564190bb164190a31641907b16419, 0xbb964190a39641909b964190bb56419, 0xbc1a4190bb9a4190bbd84190bb98419, 0x6a8e5190628e5190bc1e4190bd9a419, 0x6ace519062ce5190828e5190728e519, 0x7b0e5190730e51907ace519072ce519, 0x7314519083ce5190834e5190734e519, 0xbb5451909b545190835451907354519, 0x731651909c145190a39451909b94519, 0xa356519073565190bb1651907b16519, 0xa3d65190bb965190a3965190bb56519, 0xbb9a5190bbd85190bb985190bbd6519, 0xbc1e5190a41e5190bc1a5190ac1a519, 0x73547190bb1471909b1471907314719, 0x9b947190bb5471909b5471908354719, 0x7b1671909c147190b3947190a394719, 0xa356719073567190bb167190a316719, 0xbb987190a3d67190a3967190bb56719, 0x9c1a7190bb9a7190bbd871909bd8719, 0xbc1e7190a41e71909c1e7190bc1a719, 0x82906210729062106a9062106290621, 0x7ad0621072d062106ad0621062d0621, 0x83506210735062107b1062107310621, 0x73546210bb1462107314621083d0621, 0x731662109c146210bb5462108354621, 0xab56621073566210bb1662107b16621, 0xbbd86210bb986210bb966210bb56621, 0x73148210bc1e6210bc1a6210bb9a621, 0x73548210a31482109b1482109314821, 0x941482109b9482109b5482108354821, 0x93568210735682107b1682107316821, 0x9398821093d68210a39682109396821, 0xa41a8210939a82109c98821093d8821, 0x6a92729062927290941e8210acda821, 0x6ad2729062d27290829272907292729, 0x73527290731272907ad2729072d2729, 0xbb1472909b147290731472908352729, 0xbb947290bb547290835472907354729, 0x735672907b167290731672909c14729, 0x93d8729093987290bb5672909356729, 0xa41e7290bc1a7290a39a7290939a729, 0xb31492909b14929073149290bc1e729, 0xb35492909b549290835492907354929, 0x73569290a3169290731692909b94929, 0x939a92909bd69290a3969290a356929, 0xa41a9290b39a9290ab9a9290a39a929, 0x729283106a92831062928310b41e929, 0x72d283106ad2831062d283108292831, 0x735283107b128310731283107ad2831, 0x9b1483107314831083d283108352831, 0x9b9483109b548310935483108354831, 0x73568310a3168310731683109c14831, 0xa396831093968310a35683109b56831, 0x9c1a831093d8831093988310a3d6831, 0x73149310941e83109c9c8310a41a831, 0x9b54931073549310b31493109b14931, 0xab1693107b16931073169310b414931, 0xac1e9310abd69310ab5693107356931, 0x729283906a92839062928390b41e931, 0x72d283906ad2839062d283908292839, 0x735283907b128390731283907ad2839, 0x7314839083d28390935283908352839, 0x83548390735483909b1483909314839, 0x7b168390731683909b9483909354839, 0xa396839093968390935683907356839, 0xa498839093d8839093988390a3d6839, 0x73149390a49e8390a41e8390a41a839, 0x9b94939073549390bb1493909b14939, 0x73569390bb169390731693909c14939, 0xa3d69390a3969390bb569390a356939, 0xbc1e9390bc1a9390bb9a9390bb98939, 0x73549410b314941073149410acde939, 0x73169410941494109b5494108354941, 0x93969410a3569410735694109316941, 0x93d894109398941093d69410a396941, 0x5a102000521020004a1020003a102, 0x539020004b9020006a10200062102, 0x541020004c102000639020005b902, 0x3a1820006e1020006d9020006c102, 0x621820005a182000521820004a182, 0x4b182000431820003b1820006a182, 0x6b182000631820005b18200053182, 0x5b982000539820004b98200043982, 0x6d9820006c1820004c18200063982, 0x53a020004ba0200043a020006e182, 0x6c2020004c20200063a020005ba02, 0x4bb0200043b020006e2020006da02, 0x4c30200063b020005bb0200053b02, 0x6db020005cb020006c30200054302, 0x5cb82000543820004c3820006e302, 0x4210a0006e58200065b8200065382, 0x6210a0005a10a0005210a0004a10a, 0x4a90a0004290a0003a90a0006a10a, 0x6a90a0006290a0005a90a0005290a, 0x6390a0005b90a0005390a0004b90a, 0x5c90a0006c10a0005410a0004c10a, 0x6e10a0006d90a0006590a0006510a, 0x5a18a0005218a0004a18a0004218a, 0x5418a0004c18a0006a18a0006218a, 0x6d98a0006518a0005c98a0006c18a, 0x5ba0a00053a0a0004ba0a0006e18a, 0x5ca0a0006c20a0005420a0004c20a, 0x43a8a0006e20a0006da0a0006520a, 0x4c28a0005ba8a00053a8a0004ba8a, 0x6528a0005ca8a0006c28a0005428a, 0x5438a0004c38a0006e28a0006da8a, 0x6e58a00065b8a0006538a0005cb8a, 0x6da12000652120006c21200054212, 0x5ba9200053a920004ba920006e212, 0x6c292000542920004c29200063a92, 0x6e2920006da92000652920005ca92, 0x653920005cb92000543920004c392, 0x6c21a0005421a0006e59200065b92, 0x4c31a0006e21a0006da1a0006521a, 0x6531a0005cb1a0006c31a0005431a, 0x6539a0005cb9a0006e31a0006db1a, 0x543a20004c3a20006e59a00065b9a, 0x6e5a200065ba2000653a20005cba2, 0x5bb2a00053b2a0004bb2a00043b2a, 0x6c32a0005432a0004c32a00063b2a, 0x6db2a00065b2a0006532a0005cb2a, 0x5cbaa000543aa0004c3aa0006e32a, 0x4c3b20006e5aa00065baa000653aa, 0x65bb2000653b20005cbb2000543b2, 0x240000000c000000040006e5b2, 0x4c000000440000003c00000034, 0x6c000000640000005c00000054, 0x9c00000094000000840000007c, 0x12400000114000000c4000000b4, 0x1640000014c000001440000013c, 0x1a4000001940000017c00000174, 0x1cc000001c4000001b4000001ac, 0x204000001f4000001dc000001d4, 0x564000005540000033400000224, 0x59400000584000005740000056c, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x61c0000060c00000604000005fc, 0x67c00000674000006640000062c, 0x6c4000006bc0000069c00000684, 0x7ac000007940000078400000774, 0x9940000089c00000894000007bc, 0x9cc000009b4000009ac000009a4, 0xa2c00000a1c000009fc000009e4, 0xa6c00000a5c00000a5400000a44, 0xadc00000ac400000abc00000ab4, 0xbd400000bc400000bb400000aec, 0xc1c00000c1400000c0400000bec, 0xce400000cdc00000cd400000c2c, 0xd1400000d0c00000cfc00000cec, 0xd7c00000d6400000d4400000d2c, 0xdec00000de400000dd400000d84, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c, 0xf4c00000f3400000f1c00000f04, 0xfac00000f9c00000f7c00000f64, 0x100400000ffc00000ff400000fbc, 0x10240000101c000010140000100c, 0x105c00001054000010440000102c, 0x10840000107c0000107400001064, 0x10bc000010b4000010a40000108c, 0x10e4000010dc000010d4000010c4, 0x111c000011140000110c00001104, 0x1154000011440000113c00001124, 0x1184000011740000116c00001164, 0x11ac0000119c000011940000118c, 0x11f4000011ec000011cc000011bc, 0x122c000012240000121c00001214, 0x126c000012640000124c00001234, 0x128c000012840000127c00001274, 0x133c000013340000132c00001324, 0x136c0000135c000013540000134c]
private def c_0_0 : List Nat := [0x6612c573d7654db43086037cf31af8b0e6800358b4979dccdf8bef52c8a5f734d05dccc006b1693ccdf83ee05c0b5aaf33001ac5a4bcf456a59a63ed05bccc003ce79e977990006424f398800ce5a5990b21001c76de5bc, 0x120cacdf1c1731cdc00732d62cdf9994f67af3de73c87cc1856ebe54520c5c19536462b598b5fce66fb3a342cebcd8003556a812dee3d708a181ec735001ccb58b37e6653dc033d6fad25e7bce05c545a6b556a8c9914890, 0xd67ce8000336a8a5824bd60be179e4408e6fce400734e65ac59bf3329ee019eb7d692f3de7735e6dcdc2e738810d4c248310bef5b9b0007b0e4422bd57b8170eec086bee41cb0c91d44f5adf3800016cb4b3b64ad4c58031, 0x1ccb58b37e6653dc033d6fad25e7bcee69cd94b033e72d4f9df377b0e4422bb4e746f8e0b957044f79a000d62d4daa732700d25e7bce71cf5422846803ce8df3983824f5c173b000f3de76b166fac9a1b2bd6a2b75a330, 0x79ed259bf3329ee039a736e7acf5bea96067ce79df39000e019eb7de6ceb9e473c7c0115a984906217deb73d000119aab54e6e1801984b7afcf00002d08af639b80067bcddf516a0b8e0d9335415c24019b2a37c6fdccf36, 0xce80033a673ce600358b53e64d25e7bce66fac9eabc87cc11430b5408d0079d1be654d0856eb5663ad359eb2001ccb58b37e6653dc033d6fad25e7bcee69cf79b3d5791ce79abe608cb75f03e508a0c5a9f34001ccb58bce, 0x67adf5fd16a0b8e0d9335415c39425b6a7be8a75a000d62d25a9f3267bac82db806faf3de704669ad5025bd70c3020b532615c3159536a37c6fd14b99d660039933d6faf3de76b166eed1ee04be746f99534215b9d598e73, 0xd66003996b166fccca7b8067adf5a4bcf79dacc24831120f59aa05f0bcf220405b2d3ad5a6325160dcdafe7337c7073abaad660002d8e42d2c975a800e69ccb58b37e6653dc033d692f39a982dd6416f3a045d67ad359800, 0x68438cee362e68003993c1d62cdde41686fad25a9bae08bacde7bce6a811a00f3a37cd79c7b421d075db1733001cc9e7bced62cdf9994f6facf5c0734d668ad4b033704555920ad6bc6f9a1e75ce6cc024bd60bef21e6169, 0x64f11edf3ae686fb9b38fe7200358b37cea75f39b626603a39b0007d6f3115f35000f61d8a2be6600358b5379ef39146b3e64d259bbc175cf20229686fbccc193dee699d739b3015a321b9b756c42b8629d7770ee000328, 0x688d0ce0f39001acf996b1692f3da9bb80b7ccc22f35777ce5dc000d62d25a9bcf77016f99845768de1e7228d67cc99bf397d0b779b34237ceadd4b9e37e4f8b4383e7200358b496a6f3ddc05be66115da3ce451acd1582d, 0x2d0f0602bc480eb751585c722d34e0b9e278d89a40e837ed7b9a800e65ac5a4bcf66e241aa73ae76eb9e404508c17e013d6093cf40005c0b7cef9d80081101c2f9687acdf424f3b001ac59bb4ce739d739b326622c39d000, 0xe7cf21c9bda0b64f1a7b556508af5b8c37e4dc0170e46d8ee000735e64f3de7228771cf59eeb3d62d259b96878216daa85c80cf156eb8f37ee833a93cce6d89990ea1c8dcf9f000e64f3de7228771cf59eeb3d62d259bf35, 0xb82419e96880cf156ef3ecea4f339b626643a872373e7c001ceba037fcf8006b3e65ac5a4bcf66fad9e43937b416da9b55e74170483ec67a0b89e328d6e30d9ab6c1c9cd4006b3e65ac5a4bcf79ccdf5b228771cf59ef35, 0x661cfc00732e6bac59bf3e7825a19ebb8d66d279fb53d640b4173f2e7e00358b49e7ceb823337ceb9cf997357825a19eb7d771acde7f3d1200c39d3317be114654016c475f9f800e6bacf996b1692f3de73370b6d4daaf3a, 0x6facf79fb281c6d8ba0046e83cf448030686f7cef735000f3b99735d62cdf9f3c12d0cf79ff40771acda4b53d640b4173f2e8200358b4d6a8d14481bf685d0000732e6bac59bf3e7825a19ebceceb9cf9fb4d6a8ccc480ae, 0xe7a2401873a7e40b79f05c81101decbe92d0119bebb47b9cff3a9d7ce6d89988ea768001943431c6779b173f000f3c4873ae6bccb58b4966ef05d73c82d01142fb7d7f01279f000771acf996b1692f399bf35e7cf05d7168, 0xd62d259be74768eb82e40880e5a1da000d62ed1a9f35770d279b84608bac9fd05c76800358bb46a7cd5dc732692f39c0674e6e11822eb2d699d0006b16a7cd5dc34975d9d02e02d05cfab3a000e6aee359f32d62d25e7b37, 0x5a4f1946b7186db19b0e5692001e0eb166fcd73a3b4771acde796880af116eb90382e7f3a93cce6d89998e81cadc9dc000e65ac59bbc17905a1e0800e6bccb58b4966eed19ee740b8f05e4168768002044072d19d000735, 0xb617204674764185be84618e12dff3d74500cdeb73677000358b3769ad504834ae819d739b336602b9da000d62cdde73b469ad51a4f401219d739b336602b9a4800d62ed1aaf35d67cc9a4b37d6ccf73a3c1770fadc9bda, 0x692d29a9b5115cf49e8a5d15adcd988ab770f3a023cf6faeccb43b800012debbf64500cc190456e0f78643cf0002b43086081039de08336be6f8e0ba479c001f5be744cf04006b166f9d739b4a15cf4456b314bad45a9bb4, 0x804f642282e7b8f75163b8001ac44834b66f9d739b3115af4058121e74d49da34979dac824bb53aee8db31bc79c001fb84608b00b590002422b42fc0375e5a02484818cdf6010457aa0b4173707be8b1e7000d62cdf3ae73, 0x194179fcbce0000b4173f26c20c4dfb5ed660012e85be76ec51403106011464bdc7e40b5e7000d62cdf3ae73692ee1b93741582ade93b8001ac59be75ce6ed1dc090696d4b9d33115af382d85c8119d02fbaf0921206337d, 0x7aa0b4173f17e4d84a79bd37ee84733b00961286337d7bc8ab5980008c115d8c020c012dd86b3001ac59be75ce6ee1bb375768d25b9330156241e83d2698d2da93ced66f55c704608a6f5d8c02802d84748493ae8a5b3bd6, 0x3aee8dd31bce6a000250457fcec030860810171eaeb205a75dc8ba3379cc8003ced62cdf3ae73770dd5da3d06982b5a58906a3acc2d85c76302025061761acc003b4d62d319be75ce6ee1babce7a02b5a58906a3acde9349, 0x694d4f9973509631a01046e6cf0f9d85bd64f54b402d6faf85ef22a18c001a4eb166ef61fda262d0f75edb7d455cec000610c0fef9b000692ed359eb166f9d739bb86ecdd45834b156cbc48353e64ec1db0610c1021fd85c, 0x120d09a53d137eead07328768cdc259da805cd8233c3e7616f593d52d038c16b7d6c4f79157320001843040874617359800d62d4c4834be74f38003516a4241dc000768d2758b37ceb9cddc3756ecf3b598b0156d2d97890, 0xe65cd430860810e442e22b782d7ca78ad706c8ca06b3000ea4de39e7ae0cc193f26c0e44170ab0b6f9db60e3e6a0002584ae6cdf5d9b9e2d1cc8000c6d62241a134a768d25e89bf756eb1071bcd66ec025732d66000636b1, 0x692cdf59b4b686705d63aa37c839a5732e6a17dd7bc20905a071c02716d98228ab70cd909f6b3000e9b5905be6a001071be38212461b796cc4fc58324e6400358b3718da634cb28768d244834a685acd2e9be756ea4df9bc, 0x768d2da1a5d37cea1d5732798ecc2d8c3e7453df382d05cfcb990007044f5ac67fe74000636b1696ee1e76b37a0d0cdf3aa750d092ebb466e17dceb8f2d08a0188306fae0b9fbdf2844f423385e6400358eb618cca35bbb4, 0x18dac799090684ee1e76b37a4f40dfbab41c6f9d6337d31a65a4b676c42b85614f646d91ac13f27ade9bd84ae7a001071be37e240258c36f4d9c9f8ae647cec006b1770f3b59bd066e31b4c699d6cca35be73cef9eb3e67e, 0x64f7d13bdc6d4311da000d63ad863328d6eee1e76b37a0f4b990906846fdd59bee77cf5da04a6f4ec09f861646ecc578c6001cf7588c6651adb5bbb879dacde83d2e64241a11bf757cecdf3b4763cd82dbc3d6438dda000, 0x692ed1e70ea6e6dd4563b4001ac5a6060762f49e8349766f6857a2a6e4dd19835e1583102e9bf6c2fa1138327b8f38006b1698181d8bc47a4f41a4b37ce638f3abb37b42bd1535e37ed15d5bac27e50991b590baf59f4048, 0x6c26f4dfba16bc17817be9d6600114a277bcf98196b300030c653ce76c00358b4b698f49e83496f4ec1db060762ed061b283aef3875121726f31b93746608a8560c40bad79f41bf064d85ee227768001b9b75158f38003d2, 0x37aedc006b1696d31e93d0692cddda04a762edc303c376cefc57eb3ce638f3abda454d78df9c068aeadd39dae64d475905c768001ed22a6bcf58df9c00bce9f99000d62d30253b10c0f49e83496e4dd1980ac1c811d99eb3, 0xd662b1bb8e4e65cc8000accfedc49ea276f6f5462732000db19a02e05afcb5980018cf41da25d67bac59bbc47985a1e1800d62d31e90c6692cdda5bb464ecb89e698d3253ddb9436f4128ef3b17b4180b43c3768001d5ba9, 0x18cf41da25d67af49a4eb166e4f0ef3b7788000633d07689759eeb1698cdddfbb30945a1a93c40b701201add698001e18c67a0ed12eb3dd62d31e934966fad99713cd30ca1dbe99d6f9ccdf14fceeea1d567a37b9f1a2e7e, 0x750e74deb45740179a6000d63ad9a66b7186f0c003c3698f41da25d7a4d2758bce15adc9ba330158ccde23d7450d78dfb6137ce95138e40bcf95a60001d43a5e63c4000f4863349d63ad9a63c465ced8656b779cd300034c, 0x7d4e18b569f001ac59be9fd45a81e9000d62cdf4c699d3453f4e3da2d1a7f506a2786d0751bd0000d31a49bc37aeb1e1800698d25e71216e4dd055bb4000319a4eb166ef41e93b44bacf79934c7879cdd9e752d0edcdf342, 0x3b4001a4bb7786ea1073a3d62d05e834c44e89b4f85c810e9dfe05b37e76da9b4475e768e09da001ac5a59da0ba768003b03b5a882e3550b6129fd9da000fca043e90b6a59a23de3bba880034c692898636b16aad002df37, 0x7a40002d85cce8f4000121160dd1e1800d62769a6bd1698319ed3b34582c5af9c1384d1f9ab4b000319a4eb166fad9da6b7ce79d73be9876ef0de867ad32d05d467cd35a8d0767ed38f4871ba33b4d773feb5810170b5340, 0x780cf5b00467a0899eabd2000f45a6349d62cddd4e75ce6f0dafb637a42ad99363000d31e8a2bd62cddd4e75ce6d35a4b636562adba0e87a4e89c706005cfa1f92967a400358b4d7a23199bbd00b816d9ebea7d09741834a, 0xb68adc8b9c001ac5a6bd118ccddce3d07f6cf52ee9f001ac5a534d698d242e05b78aec9c88e308c121133317b6ebc2e8307d2fec0034c693ac59bb8e44cd8055b73ce638f3ab9c738003589da69af45a60c6692cdc588b0, 0x18cd259bb63682d45a93466539d49e0abce6cf59f3326e8f0d2e9c26be8ac17a2c7b4f847404a75efa0240607f2e2dd116a6c6000ed3d169831b58b37696d8ce0b9c3848399eba8278d8c0034b3b4f45a60c668ef49ce69f, 0x716e70003c5806395e1000698d25b19bcd62769a6bd166f9cc71e7578aea82f1be784e78006b16a4d31a4b63378cddce6731c79d5cf39f688181ce000698d25b19bc3b4f4758bc365ed7c55a2b6c0e70006b13b4d35e8b4c, 0x6c66f3589da69af44633516a4e71ed3b34ba2c51635f384d1dd6ba60c0f5c2384a75f0082f1d97d20c1edbde44ce70006b16a2d31a4b63378769a6bd118ccddce39e786cbdba8ab6e83a1e116867acf92e9c275eeb42413e, 0x738d2da63496c66f3589da69af4463337786dcdbab31156f09993602d089915b3d4bad29d7bfb08e121f2bdf060d8c0039c696769e8b4c1d0b75cf0e3786f49cf000698d25b9b74156f48006b169af160205c73c001a6349, 0x3aee4d1635f7d2704183607b6899a5000d63ad8ed34b698ed1e8bc37a4d8c7436300076b58eb6696d31da3d1786f48643756e63199bbc275e5a12eb3d6c60035b8c3696003589da69ae71a5b9e6c638de2c030b87680039e, 0x65c4f1a6349750ea8de34a000d30636b166fad8ed34b650ed1e8bc37a4dd46436369439dd7bd64ba8a19eb6927853dc99da000d8f58eb63b4d2da6349768f45e1b73156cc9e90c8662dd5a6b28810f35d90604ba315a53b5, 0x694839d4bb77566f1a6b44d679fc5593e6eedc1be22618ad2dea9681caf1463000698d2758b3718c76993b2e279a634c94f694839dbb4d7526f1a26b3156dc1133777a2505ed1dc6f2975e68e57ced2c006b166e318ed327, 0x64231b4c699d35a734ee9ed41a85a0ea3692001908c6d95b4a000463b2d1596ec918e31764372ce7b4f3b6c7cf3b173db3700031b681da001ac4630c6001ad99bb4918cd30ed32765c4f34c328d33adf3994fcef9eb3e67e, 0x65edd0623b4000ccd96b693b2e71a0b9e75000190ece73c00190ecd738000636cc6d2001908c629e8959eb63001001ff6ca08c115aa3ff0c0cdf9bb496bad2862b4b666d31a68006439cda600018d9d9a580018d9e5a5000, 0x1001ff6cada276b3decb69ad45a93b80ba181b1c0578431594b3465e765e18e367ad39e6393379cc5d634d000318553c3001015a8ba8090ebdfc3d67680c1dab6172676798b417840019096876a000633b864ecf4550af, 0x698ccc628c76e47680034d7aefd2003fed95b44ed6cb6a2d49dc0326c6ca462ba8090ffc623766eef09b03c37267619ef31682768003766ee38de1000d94ee1a8c007fcca59a32f3b2f0c71b3d727cc5a2bac090761ffb29, 0x1c7ab757eae7a4001ff3fddbad45a90477a2002024035baf14000c667ec9d9e8aad06cdd941bb69acf89eba8000ee1a334d000c846334468e4f0ddb3d66e0036540077011994800800ffb3deca3b411822bff66ed25a534b, 0xd13a2b45e8cda5b576b6d8db3b6b6dedc7a2315d94011ca31201b741d19cc0032118cd89e967315438f3b3d3dbfb9f3cee0dd19f061e7e7819fc62bdd776899cd3f23785459e02e770d19fd80018cc874be98d56ca358699, 0x605b5f939b6fe5409f397cf200030890096f1d983d71d0321e33d64519dc000ca160ef73b0006f8cc9ba1211d0cc73ac02190ebdfc0af0c0cf5dc04b79eef5e780008aee19f34627c761d6e7500031990bd2d09a1743e88, 0x80031199045094d49fd800642d89fde732d0315d937c1caf3c6240277c2af3b331ceecf73ca5d78c3a16e96b660de5bf05e576d55a43d727c0c9cbbf22a2f3c003628059dd9eb7c78eef56eabb78cf59fc0af0c0cc1aab3f, 0x1d0321fae73000df1eae767a79e5988ca162ef73c8007a6ef9be3b2cf22bd2eb3077a1295db557ea17b3c8007ab9e5fabc9576fd83067a0c2cff3c8002dae14a89507e59e8002dd2d6fd9bcabbcf2001c33e22a39d800401, 0x726e5cb4151cecfcb4782d666d4c2468f001a0c63b30090d55aa02d120d1b47800d1ba3b4868e001a3346e8fd1a00348e92d279e8003310badd5b9bce1579cde48480c0d573c8006439ccb43b26f8395d73d5ced9e455b74, 0xd09a1743e88d1253d12b3dd20aec24c0066011863b33d24001908c6d299eb41b28d09a1743e88d13a2b45e8ed1aff9fee8f577a4347800642318a7a256fba40000c6643a533d683651a1342e87d11a274568bd1aff5ff2bb, 0x643a533d683651a1342e87d11a274568bd1da3747e93726d89cb9682a2fc8a802d6a6d559f89008ccc5f1400195a3c0032118da0d94684d0ba1f4468929e8959ee927ff9d5a9b3212031198b646e44874980018cc8741b28, 0xcf5a0d94684d0ba1f44689d15a2f46e9329e8974933d7fe115a9b3212031198b646e44874900018cc8747e94cf5a0d94684d0ba1f44689d15a2f473936c4e5cb438c2a0fc8173556a8cf1a073708a89c2dbe1cefa4c000c6, 0xd0fa2344b63726b75d7b2e1d4dd4638486e8d21a06796f04f9a368ecf200063321d299eb41b28d09a1743e88d13a2b45e8dd1da3f493fe7faaef4839372e5a1c66932a0fc8173556a812b470007c2e28a8693000c8463694, 0xd11a25b1b935baebd970ea6eadcf4568b08effb46168cf39cc563ae6f0395ece8fd24390b486064ba48003af08ef27493407180c09ebe866e540193dcd240009f151690f701822b7d1a4800346d1da3c0032118cca342685, 0xd11a25b1b935baebd970ea6eba49a9b51660180640c780ba4dee9686819db49000d27a8b486b305c0b5f8e93001acdf6eb3000f77482967ddacc00693d3ef775100005c0b5f969f00011822c02d2600063321651a1342e87, 0x66439464060d6ce2f3aeb7000fe9fc0c7d6c0006332165cca342685d0fa2344b637263a9bab735bba2b45a5d75fa4862bfbd45a31ba3322d0321c5c02ceba480039318af3c620ac78c394723fad4400063321651a1342e87, 0xd9adff4793d6fe000a116d6bef60aaecd000cb99e8af0c0fe1fd3d808e394193df452d79f29bf05aeb5a6b3e27a545c66cc00031990b93d06ca342685d0fa2344e8ad163a9b9b7518afef4616879e2b198add75fa89e3374, 0xd0fa2344e8a6c7a2dc9968d18f17696d5dadb636cedadb7b71e8b7f80cfd02e05e6a4fcc23bd100031990e83651a1342e87d11a25b1b93d15a2d972dd1d4cc5b9b7518af3dfd8acd185a19ee92d6e2bdba330189b319bb3f, 0x726e5c7182e78af642e696000c846302c29fa675cec5d31aef636c7d785a3646bdd93afb5fec0d83b0b61ec46c82a861bb37f60035c6b1d2c53c1622567a0b00040280230dfa00069ad38de3f300031990b536aaca342685, 0x7e7a5b661bc77630dfebfe576f44003fb72fadc173787e489b6600018cc87473936c4e5c550e3dbdb7f73ee0dc3ba061ee26faeef71ee4dcbb9b58b5505cfc8a8226677adc003217a00b5f915144ecf35880008cfd0ec3fb, 0x8cd519984718ecc366000d94d25f9c0108c765a2e96000d24229d8688fcc006ca6a2d49dc0477fe129d43377a2774ec731752ca4006ca7fd000ed3556a6120233297feea19bbd13b1cc5a09da0003199bb5565cf445534f, 0xc874ce7b00031b44b29001b2b3d9da652ff74b6907bbb34ed000d9ad45a9047d9a0036669305ad51f084ad9a001aab5305c121f16cc000ff5ff2bbd2c00365329d2cd29a5b4cd98115990c9188dcd94800653b29ffc01, 0x6c5b600039e786d8b6a800cf7b2f67000643a6b65800e62e71cf37d7a8000631bb73c001b49d7738003653696d2003659da6539ef673d4d30e7b67b9cda0da768b69001a17426d1000c8743ed0000c87446cf00031b67ece, 0x1aa9946e8001aab5cedd001aa9a4edc00031b4eece001b3b4de9b001a6f6e69b001aab4e6dc001aab4de9b001b3b6e6ce001aab4c6dc001b6f556aa001a0f6f02cdb5b6c006d5db1b676d000766df5daed9000da4eb8c3, 0x1c7a0f68ed0d9eca79b73be7bcf8ecc027179d59bb3277031348f3e000f75c315027ce339f0006d3a379e80018da2f9d80018da2b9b000dbbaeb74732e6a0036f6df653b8367ed1da1cc8003693aee7b6cee8001ba35d6ba, 0x787b67a18006d230fa1000db2ed79f6e8d2ef49a23ac754c9d071c0770d0c48061672e40a0032716e45f93e13b216fa173e000f57a0bb805cd55aa04a0c2fdba1000dbc0b3a005a7b5d04006ca089d00003b56c4e69d6bd2, 0x59a4194e7bd31ba367badda1b47a1f44e8cd99dc6c2e8e7660138b1884f9ac73e000e189f38c2a0fc5c882e2d2cf1d7227e8e001b4f45e8c001908c6d33ae762e98d77b1b5e6c1d7bb035f6bfe8a001cf3c365dd1000742, 0x15500a00e8dd23a88588cae94000588ea7602c4000c6189a0d941bb726cc5ba8c579e2b3a4bc74bba882f3f97b211c183bc7bc70515b90d44000728e47f5d24003b518ad6071f476e5d20000c71d02bdd7f47001b65daf3e, 0x27ba5da2f4bd2a0036cbb53b1009c51d927bd21b3b2d1c7d2f4ae95000e1ba5bb808dd2c0038667da4c2374ae96001908c666ed4daab3d64eea055328d08cc8dde856ffa1f44689d14d8f45b93e94311b9373243d28000c6, 0xe9a0b348329cf7acf4c151d9efc5c96d02d5b45d7744378ee19d82dd2a0009eb8c7144f8ec39b7ba547a680076ba55c373e27ae309f38adb3ba34bbd2756d15939dd384ee1dd693378cefa6000e7ced4ec695804e2b741d9, 0xea20019a3701ca39203f51000ed5e2ede7a2d55a9bb80b8242033241d5d40003b36fa5b3a7800e99b57a700018c897a6000d2ed279f00068cd37a0b4d000f534decedb9cd7483dad2bacc006d976bcfb4ab8627ae309f74c, 0x67ac9d9f3d273dd49a313eea20006334867a6efa9000770fcba8b4067c547a88007e4769dabc5d19cef9b7512a2e17a916e80dd44003b8644ce072a27666cd9a83c3ea4001e2bf2770c999e22769dd45e1bd2d09b3f42ed0, 0x90f8b3b3b5ea6f142f4050c0f5c193c02a2df113b4e65ecd1b80e465e001e18b165edd472b2f000c899c0e51c889dbb377780f0de00007f3d4830753000c873a752000e2f3b676000ee1a9351ea20c9eb85d0c1015dab40, 0x6c43a197800643bb77680018dbb37600018dbaf75800643bab75000d31a7365e76000d51ed3b570cdf73b15164cd0063890660ca8719db6c4d15cf3c0000f69dc32f750f45daf31d9da634e6cb65e001dc3526a3b35ed751, 0x3a0b63230be179a46b1001b302df3778000197bda7a59db673b564eee3663f305af85ab8007b476997eccd260b5f93c0d9db9de2e8ccec16f9dc05e6db3f686d1dd3bab75eecddbbbb77ef0de3b55ddb7dd63cc4b6357, 0x7c2e680700e000769ed6cd65ed5de06d1da1b3f9b73bd18ed5beb9e6c42c5b9b7518b009c58c4ceacc997800d9af6b6ab7d76bcc5e2b62780d45a93b869cd19e8ecc0c0f5c193e1734761e000076b01603eb10bc6f5a86cc, 0x76af176f74f355017a805b6a2d49dc34e68c180073d605ef5dc804a6af009f0bbf3b2899eeb57000f59abb487360c1ab8006424f1071de73af68b435700016ddc346d20cbc073dd01c001b485b6a2d48238607ae0bc1938f, 0x780f75ce80018cc84a7b370c0e41e013c65ce4dd69683b3a320168b187a2b42685d11a1de0000650eb1d51d941d009970c37800002db516a41801784a7aee74003b578bb79e8b55ea0ee02e16e80c5b80037de63a41b13b3, 0xd6217da839d0b6eedcbb2fe6ee135b80e000df4b76cc77676422c02776001a734637ae74003b36faed602bc5dbdcc5b116e0b6ee1a339d7acf8c0700e000da5d9b7d76bb79e285b6a4181dc34e6a2e75f0bbf05e6f1133e4, 0xd81b07616c36ae001b4bc5d19ccb9df36d9fb436880e3ae30f6c32e2dccbddc3546a616c2e40701c0001885f092f599780006612c30bd72dc001b4f32d19cef9b6cfda1b47a73c56fba41abf316c4038b72dd1d10199185e, 0xe7ce7748357653b4767ed073a001a6f3e72ee4c073b573aeedaa84605cf89ce80005a115f0bbb000e19ceb9d000e75a6b9d001adf4735773a000633217f60b34837dd33ae7628aad31aef636c76c9af3646c4d7bb275f6bf, 0xd72003556d1d6e0034368bd9fac400686da1a2c00321d0da18006ced379d79968a001aab3ae7500101f98b9376a03b3a80064253e03800db2ecf673e2d36f8c006aa01cf88006aa6aaf84006aa6a8f00006aa73aefc0034d, 0x7e3afc003ed7de0b75f0007c7a29dab9380eca758eb7e86cbb5dbfbdbbaeb5cec27c3af0170491200c5f8bf07ac5582f33a74ef65e6a2b3b26f59db782a1af4006aa6a7af0006aa771aec00329d73b3f5be8bd7200355746, 0x72701d94eb1d6fd0d970312a88a99c954001a29dab9380eca758eb7e86cbb5dbfbdbbaeb5cec27c7af75f6c105aa5818954780fc59c84b452f5d9e3d30c0545d37376f06f35e800d55b03608006d3aff60000e8bb081702d, 0xd10001908c6651a134293cd0ed8b4414fd13a1c006b32a8efdf0b486805589f38608a766016bd001aed9f34027c5580068a76ae4e03b29dbbac75d6b7d73d0d976bbd85af4aa6be7c3af0170907e08b0ab33a2a8003453b5, 0x7fcff55dc0100011822c01802000220c3660dd490e88001d019335cd0fa1c000c6642ee1a9e877a1a23696d32d1b536b68929fa676be98d0e001b8be705da24000c6642f4343eb0d7e53db13713ae0bb55be7d5a5a3576af, 0x5afbca9a2a672ecc006b20b61720440100100601ede058169ed05a000c8600b26770d4f43ebf6b8f435916880900d6ec0300031b448aad7e00198375243a24003216faecde816880900d6ee87000c9ba03b86a7a1f44401, 0xdc05b1918e86c44f34c69cd345b0006de809015dc3550b7004000c6d7ed88ddb422807019cbe4000c8463061e82ee348033d32f91f73f07afa60b4151094df5c3402376765abb57001d05a9bb87b4ecf484016a80cdf73f0, 0x718fb9f81517160035ebc01205b35deb32a8efdf0b5770c4f9c5b3c7666f5dc8ae37eca9ab80018e76d953b3001acddf8453b3009ab800e82d4ddc16cd265b0000c6642169d9f416a6d5199b2d0c2d5df237d2d1b7f4ec01, 0x27a2b1d33c8d6bac80035c6ce4fb43800d55a273f000d559f73e8003b5b3b4673be6d9d9a56cf697b41a66d1cfa001b4e7ccf800200c05802001b4e7e80a001b4e7d802003a13726e6485b9800d66551dfbe3e9a4f419f4c, 0x6c7aefa66b23782add3374d8c48763833096181ebec8001aa998ec7001aa9996c6001ac9c06c57a66f055b66d64000561bd6cfb1400687d644f9d6ba727a395c16bfd64003556bfd7e001b4bc8378e8da49d7d7e001c6383, 0x2a5b4800373e85b35ba3762422b36396e79bb2072b8ed9a001b9f42156f4c5667e65ef33640e471db340069080ed8f5df4cd65b21e9bcc1586f764ecc6ecd85d38310bc390173e5d90001b4e88d9800355333d9200348407, 0x7c1b5800683660a59ebb90daa2ac64bd37782b11485a7d25af6a8006ecd98560e77a6f28e0ed5000fd5eb05bda6a59fc3dc192dd9b30ac3baf4dcb1bcda80001682e0b6171f56d3001d0474121190cc5eb384096185c2bd7, 0x576e85fb2dddc0003448e3d12003a0b53771b642d85c811b64003aedaee8cdebcddbcc8f6ced90005aca038fdbc0036bbfd3aed08a020e646ea76ced70004f8deb847a632055b58db20015d9dc7fcd08ebed70000b79e045, 0xda6ebb6bed92dcf1744ee027cd9055b82dceb7774be8d120007496d649ba40036475cfd9d12bbdcfb9c003ae6b02ade99bddc0501d0add7ece895dee7dc0001ef1dd6cce60558c97a6c90df93f6f3b9c003ae37ace5c21bf, 0x4f912ba23bc705b268e6c00200400018cc85f93f129e8959ee906a2d4f6cb8edacfd5d70ac7a62adb06d779ab75d13ca382894006b52d4fab6c8002d639d91ed700031990f410b45b1dc35305db59b082d6defc4a7a25, 0xd102adac22527c020003516a6d776b3fdd10d90ebb4275283912800642f4deabfd78a5a19eb7d088ee1fa85f6a60b56ebf6096d534f82e75db5decb927d2f294b3de010e10a0342730ca8eb9bc44bb9c040001d031dfaa25, 0x15aa5b698c7672169bb3672802adcabd337a110003f67fc17022351088001ac6836a6de19ebb8709b516eed57b7a27698ac010e0d12800642f55febc52d0cf5be844770fd42fb5305ab75fb04b6a9a7c173ae7a6021b0b6f, 0x770cbcb7353660d5198ed26b08955db85088b75cc3d3156dd9ad8c72daec872bd505a0b9f43df52c894002dd158dd9b38ab1d26f5e4b6f37fb4dc7bdc52ce60002dd1d2e85e49bf6de0015de83660d4ddc044760f5dfb3f9, 0x784dd42485f156f10653af7acf5dd8228788001c98ac6eced8006aa79edd80033d44ad89bb6d26e48940037867bd05dc362da4dd1980ab0922402fb827a6fd5d7bd67fad5198a2976c170753f27d2e14aab76000de341b3d, 0xd10de3a40c4e93b35bfed27ccf1c1925d734f19bf0e8da9a8817b48680d78a06d5001aa9986d4001aaba56d2001aab3becd000dd5e73b6156f54720e5797a20000ca1639f800373cff0073e67de84cf5c06cd726895db67e, 0x2a2e4b700006e6d61ce34b6c99e33e401daa6f5d6f3a379b64003d37066f09f3addaa0033c34acf000063678cf000194f36cfa003a1373d6f9ff43401ceb9f1e267de98e4f6ab741902bc743af788003a1393cfcdd763b73, 0xd78f037782ede0003556d6dde00348f3de779f758eb7698dcdac6d9db9a6f756cedd7a93766edddc000636a1dda00190ea0dd8003676ebdd60006369edd600352ee7d4daa7546ea001a977038c27a540b4b91dce0009f16a, 0x8afeba2800d55d03a00006d2d45a9b54d2675da134341dd000074cd2101db1ebbddcdcdac6a5dcef21d732f2ddaf1e06ef05dcc40074cd2101db1ebbddcdcdac6f0dc0e309e9692a0e47788006c7aef4874c790eb99796e, 0xcffd5400407d20dcdac38c2d2d73a6383de2d8f5deee65e5bb5e3c0e80171d6f45e9eee55dbba7b8a5ba836aea800063bb27b2fe4572dd7d0f2408750000318080100006f4dfb80655d345774f000cb82d36727dd3400046, 0x6e6d61cf93e758eb5ce39f000d8f5df31d49a479ef3bcfbac75bc07d20dcdac74c7185a7aa756d36e7f75eeddd8e7c0039c699d09a5e78cf9007aaf56718e0c9eba675a5a4debc8eac003aa93e75ae9f9d16ad7fd5800358, 0xe63a9348f3de779f758eb780fa41b9b58e98e7c9eb8c27c5a9c93aceada6dd06ebddbbb1cf80080fa41b9b587185a9adf4c704d8f5deee65e5bb5e3c00b7d15d63ba3822c195bac000aededa962a6dadc38c975800203e90, 0x52cdadf30b0016fe15dbdf77bb7c05800724ecb6fadd74af1ce0ee1000f19f2a29dbe0009e93e3b2761c4bac001aa9d03a0001b7f72ee1740eb371ba0000da5d63ac000c87713ac000da5d03a0000c87723a0001bc5b1ebb, 0x707d3de32dd78ef994b7336d4029fcabb778f791580a000d8f5de91e7bcef3eeb1d6ed3398ea473fb99d06eddd9baf4db4bcf19f200c07d20dcdac74cddcf219796ee81a1dd73c008daf022ef127aeb39d38c6b7b876bbe5]
private def c_0_1 : List Nat := [0x1c8f30058007a6f34558e56ee02c00363d7701f483736b002b6e00b7380280036901602c00364d1c30c05800e99a4203b63d77bbb48f3de779f758eb76e6d6378b9fdccf21d73a065e5bb5e3c0e8011423687016d99d693e, 0x1d05ad9837e0bda51a413e7400039f6db726039dab976c4e776c34d6aad4c2302ee94f64248900be17198b6b742ebc653a237cec1cf8001c63a998b6b000e01ac3776cc2b1e99bc71c39405bb244a315b50000162b1bb8ab, 0x5767752ebbc740001a6f3edb6e776c6d1da1b3d94f36e77cf748e7a726039dae8e72ed89cfe9f05bcdc2d8456a8ccdf939a0c0315e7ba244ee01e3e774ba705a03a0778fe74a04773e001b4be5d28000618c8660f94003c6, 0xcee001a6f3edb6e776c6d1da1b3d94f36e77cf748e8e73ede1b139301ced512e7e6eaf3b39f476e82ad98b30120e5f4f82d678d21cd3a00b6395e5ba0000e81e78473b6fd9d0add740001c23f52d6f3c003cb0c0e89fb3ca, 0x1202add035568e0b8243f2ceefd5cf05e5bae89e51dd4baef00700078aed59eb277a4f0f41ed1da1b3d94f4c73cf55fb2dd7ebb7c2475105ae7800355750cdd9f84805d9eba53f27bee14aaedf001a3c9ee7a000170723cb, 0xb8d4f68b32da1b3d94f366c7ced97f3d811a447239700003b9f6db73ae8de2bb565ed8d93b29e87b3f68ed068e0039f6db73ad376c36272ee4f68e8e01ced7686cf653cdb9df3dd22e7d12b78cfccc5babcece7d1d98374, 0x6d42ade98acd8bb25c705c016895a385be8ad280000ee7db6dceb4d6a6d1dcbb4ce84feda5b2773ed2997ba0d87d1baae7c80ad1c00369d1cf1461ec3000d91d1eb5810394b535c78a003616c3740001b26c473e0036db55, 0x653b75f73edd63ae94b6b7e64d8ba1b4a000d29dfe906c4f69e96957c4d28003c46c4cb80574c80faedc034adb9acb6296e7a6da855b97694001b335b3825099d397001aa9a1b6a0019d5ac7556c5007a667c7019e1a5b4c, 0x2d2e309f16a74efb40040874cf0de2000378e00b513d718f0c006aae78eec0073271ae340038677fa55c5800d9cf8b4db86000f01f0be3d665535eebb1205b1abbad716d29c33bb08bd320132918bac5ac6b7786d5c0034a, 0x27cfb4006aae96fb40038d653ac75bf4365daef6eebad73b08173f07e2e4f60ebc062241a3954092f582f3a77b2eedf6a2c674555c633b27c899bc3bb000e9d976bb2a9ac9e6b5837a5a5e43ed000fb5e63822d25a4003c4, 0xdbae3758ebad6fae7a1b2ed77b07616bc68e0b8483f17e0eedf1a2c674555c6325714fb42e3f73b0311d6b5827c8b00015471aca758eb7e86cbb5deddd75ae76102e7e2fc360ebc120e4dddbe3458ce8aab8c68eff1d3bed, 0xdcee01ac00b7f60034dbedd9cfdc006dcd37a9375eeddd8fb4003212fe5fc003213246480038a776efc00369554eec006b3714e28003bf6aee2d16169714001c9b63d77d30056902a9acba16c8700f20b4969000e4caa329, 0x6742b0a93bd7083175e8000600c5b8831000ebdeb228d640035573fd2a0034deced0dadfa1edc80ed8c0574cd76fddfdbc87f8d835440280a00352ea7804001b0bd33782ad133606c0000561bd44ed85b0800791aa5fe000, 0x380f4dc00abdc400063321dc5a5f4c6ab651ac34c8e3d5babf570e300031990a0e3764f19eb7d3afb8462c0009632995ee2000770ebbfddc200355342d8800359bd4d0dadfa169bd9ced5ac327781d034a8490bef5b59031, 0x2d1a8193ea177018425ea47afa95c2b842a4ea40032118db88dd93c7a6df4ee1d7dc2ffc6235b6e0898a8380dc20006332141da5f4c6ab650ea5a1babd61a6756eaed5e5a193bb80c2241c8353064dc1f902e6785009f339, 0xd325009f6add35abb4e6afd3c5a350327d42ee0486a4673a9ce06a8701aa47180018cc84dd93c6fac9cee1d7d94ffddc0c408a7619632c000319073dd3b8ff5ed9d7d2fa6355b28752d0f586acce430f56e9ad5da7357e9e, 0x7e600114153672f90006aae68f74006aa7e6ea4006b37a9a1b5bf42d37b39dab5864faf4486bcd880c907370756edc55bd31c6d71960e3001aa9f232c000c846320e1c7b85d48c5764df072b8e659a5f4c6ab650d0dd5eb0, 0x6f0ea5f9f40d2ada82485f384f59fc33a7605b4a93871c6001ea6b3d0dadfa169bd9ced593ebb752241f9ebc7baf78193f3001acdea686d6fd0b4dece76ac9f6e0900961875e6c47baec0191c041cfc9bcbab7c8548ecb88, 0x75da95f9bc0d2a0b8233df1c600359bd4d0dadfa169bd9ced593ebbdb8d6071bf3781d034ab6a09217d073d67540c018bdf18ade1fab853782b33b9426b60c40004b0c2f5df9800d66f53436b7e85a6f673b564faec71b80, 0x3b2e21bc9520620035534568a00071bd4d67a1b5bf42d37b39dab27d77cd5fbedc063b9f753ae753a95e0740d3e1242fbff7adac89eb3a70e54b39000d54d11ff8007a9a6f673b5e6bacf436b7e84c9f5dbf7db80c773eea, 0x1aec18bd4db9acc4804bd79b10191dc41cfadf93ab0b6181d83f6752765ef2287c8de5c41521c600359bd4d0dadfa169bd9db739abb564faedfb831d4bb9f753ae75238f390900961875e3dd7600cb4fbf27bcd14a8a28, 0x7ae54800031d66f53436b7e85aec71bc0e80da824a0e3bc549eb35e0bd021f602e6d8f9dedbdd0b6119b83257f2554733241c6001ed0e481017872b71060f59c79dc7ba001e00307e4fb02e05ed64fd59d3a92aa549c3952, 0xce4001f23e105c171f63e40000b42dbeb7c80039abd480a38f5deb37ce549f23e17800b425beb7ae180a90007cfaef4f82ed78fb02485e7eaf90000e3d77acdea152d3e0b8236bc7be240ef36a2a40035dbe1781cdc25860, 0x7b0ec76134a065ae5f9b9374fb0fa63c3378f22020006aef01a2bd469012f5db2d7c216c304047ae0cdc9b62db4dcf66bb68080035dbd40b63935e3ff64a241b51c2284ceb4a800e86c9f5dedcce5b9f563ed7da003556ab, 0x808d5de03457a8d2025890d76eb596be12dc0cdd3bd77b818353ea97466f1e674c7e1af913a2a678ce4a9ba700055072b736c8d609eee0719aa4001546f0ebb61ee027ae335380068af51a46bb75a551abbc07c211602737, 0x2a8f5362141380ce5f68003bc50ce137a384000a93d4e6baedfbc05d37b3b436b7e87b71f6bfb6b1a560405c1caf01d3b26120cb1960006aef01a2bd469024025ba7726d8b6c0617e70136a3b0d643a1d3800d55a5202000, 0xd2afb02f3f508e120ee3df71e0bc9e00008c761ec85e77cf192e9c078ee3c17bdf6beaec74bf8d2a000de3b777cef80034f7906f34a0006421733a3ec1c80b9b66740003185534f378f202e3ec05da95bc0463b0fd1fa000, 0xce80034be98cf79db67328e86c9ddab636c4d45a13d0282cd991b3915c701a83f40004f1e869f7cef40003217a0f400032118cf449e698d33a6b4e69dd3da8350b632d0f69943376a6d5751ea47e8cd73a3e705da50e1343, 0x1cbaa4003d41c6fd018eb3d0dadfa1327d2a0bf6e69ed280c9a2b367d616c306a1576771fb6a33b3d4f508006bce3c73ea30000cb503de7ecea750800064129ef6a0001aa89e69e000f033a694d2a003553d0d2800355352, 0xd77acdea05c1caf85e03260b612c483d7d88cb4ee20e646fe1af8e61cc0035532d65a001b4b2d65a00199b2d186501b13423aecb4001547a9acce136a7da24345686d6fd0f9ac0776ba85c869ed281819b4087d60b5b63e7, 0xd9da1b5bf43d76fdca93e4659a95b66a9016de1d48e681016dff94f1cc0035514f29e00063321693a634c94fd35a734e968726f69a9b55278124483433bc838a19c2674e159273908c761e9bbc15ad7914a287be53c000e3, 0x2a8f53599c26d4fb44868ad0dadfa1ea9669cd6038601c8e40ef228000dc19a8323bc000733d4d37b3b436b7e87b739ac0529ecd1fa3366eef74a900064fa7b54e946a0e9d9b1bd790f902db6cea4394a7800e6af5202e9b, 0x64ccd196000d76d81a73260003191d23a000da54fa9f000399ea69bd9da1b5bf43db9cd60294f668c9ca90e58103919aa2869c02ca90002a8f53599c26d4fb44868ad0dadfa1ea9669cd603bb545102072b7766cf7514000, 0xe1830b6a6d40035536b6d4001c32c95a2a7d96b29687ac75bb2d001d05dc32f2dcd4daa6c06860039a8e6062e1968ac965accc0026b4f75bd96800d14551da9922ffcd5ea6b31cc54a03e86db8a7df3eb79add0d1d14f, 0xcf2f59fabba452394720ab796db000362162dd598e73158eb9dd0e5d24fe5b50006aef00480330c2d89d8742809b53590e80c20014fb3365ad8ba105f09632b63b2d000da9ebbb06d61242feb20be003a1404da9ac87436b, 0x6d4da8006b7d62ca5b1bf23b4f7822b6c000cbb41b28da3b4367b296c6e4ced736e77a31dab3d6d5d1dba3306d8ec1fb25d1ca391dc8ac156f2ced000d06ca368ed0d9eca5b1b9365c76b9b73bd18ed59e8b1662da82ee92, 0x1d02bdd7861000f85e00326ae18597373e85adf64eb1652d8df936b760181bfadd3b4fa20202f0c2000aa061680e9dabb2ee85adf58b296c60389f156d92dcd9ebe17800c92eb6b05edb06435e3b6501b537e76cdac006aa, 0x6aee4c3084b7ae181d3090d76ca76ebee7e1afb58ebae6fadf5cea7e84e8113b9f6786f0a9bcc6728a91500065cd8fa1329d6fac430800780f84190617260cd4b3637de0cc001546aef01f086157612f5032e67a0bfa16d4, 0x5a2b269fb33000da74636b000a7d96b3372602fa622c666001f1b3d53faed99b2d0168b0b4b47747b0f69b4a454000199546aef01f0b930c3aec4804b7ae181d3408455d30053ccd7e395e26cc78a02dc000b000f85e0033, 0xd87b4da539f001c26d6b7e000efd15333000e2999a4a4548a80022ad14551ea686d6fd0db63b5454001ea6dce6a548733637cef21b033429edb0000c64949280032c4548e94fb3364fd0b5be86d62f5194e7d0c3cedc9b6b, 0x752001c53e3788ca5a1eb1d6ef90003c478ad8818be3000e2ba105f09632b63bc5000e7c73393788001c539f70cb254fa6b740ea400369740e80002a54e8b3ab73a0000e7f9a8e66c6e7c0038a2a802c30a2cd765a5a3ba3, 0xe29d4b8d7c6a954fbeee85adf433d4ceae4d9eac959c8e921d3e7dc001c53a97c6a954fb2765ced4c597f6d88e921cd57dc000632434860019098b316001b4aa554a00194edd71bac75d6b7db4e340038a753cd5f2061, 0x4d75c2d6800714fb9f7a9fe6afc16c2c9062a1d35d707e0001c53ee7a9a1b5bf437dea7de236c64e9491d19c2ff35df8000642670ce00018c949290006d2ac9f7800d9ce1b4db9f726f51f7000752fbb67386d36e4dea3a9, 0xb4176d675dad42e3ead340019ebe37c8029b06c5695b574c800715cd5f238d0c3a4800667cccc7ed68007e16b5cfb937e0001c53ee7e0551f7a9f5b0b26d6be367a9491d540b5a001f738a592b61f83ef53e185f2287, 0xf8df274cd5e000aa3666b64f7570007dce29dab3d7c6cbcb77407c8029e2ebbd57a3b62ed5d5a001f738a76acf5f1b2f2ddd01e06bcd76d291282eddfaac0038a67af8df200ad77b71fbe99701a7752ea7001aab4d69d, 0x7f231c2d36727c110003b875ceeb4d05b15af71e4a96456fa1cc000d07a5824be56c45b998b546a6ee15d844730110003d37064f9b3bad18e6f1d93ae1cbae40067fd57005a667c6979e3590007c6f90056af1562b1e9eb0, 0x75c17197ebc0b7d30053b578bd0353eb2d3bb53638447b6ee54b0ae7b8f4d128440002c064bcad6cb7512800577a5b41e84d0bb4367b29e6dcef4668d76acf512bb8093a3b48b53660f95b116e6a8cc75c84475ce602e2dd, 0xc21135d8e7000e2b5beb16539f79df3dd22551cf861e98f159796ed57ab75e6d4d8fa3ba6eae08811462f491ce2b856b83764ef5e3ed75763a5fc044000e29e32dd1cef1dfc8b0576ef0738007dce29b1ebb73e5b9e06b0, 0x50f3a9dc0007147185a22544a001b48b4168001b49c638c001c51af128895cc0007382f8e7bef956894000c6128250000c635e6bc0032129652c000c643c878000c61302600036917c2f8000c63626c40036939e73c0038a, 0x956001f2ef2de9bdc01804df3be802000de40137d804001bcb7a6f7005be1f2800714fb9daa4367af91f1a7478acbf5e16ee80f03539b11ce2f8e789892eea5cc225770568a33a07400019094628c0019095a2b4000a5a1e, 0xda45d0ba00189f142f4d7200175f295d6001c569667af15f1b2fd785bba03c0d4f2c24592dd6c0019092d25a001c539f788e4d93bd4e85a1b5be960003191f23e000f978eef5d1a00063242484001b4aaf55e003796f4, 0xd88001f2f0cd8400379628c3fafb0eadfbd1b00002e1c5389f94ebed7f8756fae7bd59a57361d00199f332e7d7e003795e6bceb870ee295cf9a70f2e85c57ab5f000d7ab87962e1001ca570ae1001ca7956bd000c84b3967, 0x1b0b625c9b9581b03000e53afedee4f60f9ab342e8610c4ae060600181adeae1b7a001f2dc9b920038ef25b93724003e5e3bc91f2800d9bb29f2f227ca00362be5d95c8766800e13c2f86002d940038ef1fd8a00384f0a, 0xbd187b156285d2b82f4e1e001bc96f6e2000bd7615c9c0db87626d661b99ef45cb5d3b58006c2d8972583dccc9eb976b5e6dc200170f2961abeb285f4daab9f6b000ccf9a5846d50019ab346c07538297ae0661ac27286cd, 0x4b29640038a686e7dc9bd46d9a1ba16b7686001c538676acf771bc56c5b9194b43d63adda1800714e196daced9aa953a28eae7b900038a70cb6d676cd54bcd418a8e4e95cf718006d2adf66800d9bb5ae0e0a5d7b89d4de6, 0x5bf517149671c2bd30f6e3502428c8ee57400026848e80fb94003213226440038adc7b91cfbc4726c9dea742d0dadf71800714d0d2ca43d9aa95c32ce5b750f72000714d0d2ca43d9aa94c59a39b5b8c0032134668c000c6, 0x33266400321292524000c649c938000c6448890000c613a2740038a7dced5f7a4367af8df23c565e5b93a6bc781d03538e739e6c45f09892e878a5ba0de401255aaf5fa90942e8d5ea8fae0e0ad6d3b575eb917435af35e8, 0x24e001f70e7dcc7bd242d09615145d6e700031924248000e29f727b776b46a2d10367b98000c63666cc000c61502a0000c63726e4000c614e29c000c644688c003212544a80032132e65c0036955cab8003212c258400321, 0x60bbb8003695a2aa93dd75dd400384f0bdce001f738a67af90a59992c2abf4b3c57c6cbf5e16ee80f03539cf1ce2f97eaa54e987a87ee355c65cd892a9b488c539b9ae723854101dcfa3655ba91eb2b64092795a00190927, 0x55c65f7a224151ba95bc8c91c42b7a0006d2add472dbaeeadc0038a67af934b3c57c6cbf5e16ee80f0353ef19bbb99244eede8001f712d29257e886f1000c84af95f000e29f76e7d85c25f23e3527baae0e0a5d6bb2d9dfa, 0xde3bd2f96f5dcd3b84ea1a3672665680018c8690d000714fb9f1e9665e5bba00e778af91120a8471baa4660a1743584ea9f5934ff7a80018c8e11c0007dce299ebe4d2cf15f1b2fd785bba03c0d4e73cb094bde2665578e7, 0x9b8b38546ee919bb80036939672c0038a7dccf5f1e9665e5bba00e77c8abc5d0d613b5151224eaea5267699995ab3b776f4deb7cb7a800714fb957e9667af15f1b2fd785bba03c0d4e73c738be7c8584cc94b95bb9f776c2, 0xde239f7348b1743584ed45dcc001c53ee67af8f4b32f2ddd00738be78baf1e06a739ef9157eee4f7ba9ddad150a892a289d36726777000714fb99ebe3d2ccbcb77401ce2f9e2ebc781a9ce7aafdeb2c35b12d36672ccccad, 0xa8d368b2ef5000c84b296500031926a4d000fbab14ea2b53a8003ee49c8e2b14ea2b5bd40038a7dccf5f1e9665e5bba00e778baf1e06a77c9bc77322449dbaa76c8b13bb980038a7dccf5f269678af8d97ebc2ddd01e06a7, 0x9d4001c53ee67af91f1a7443da599796ee8039de2ebc781a9dd4b987713a8ad14624e6c685cea000e29f74ad55fa599ebc57c6cbf5e16ee80f03539cf1ce2f9f26e6d85a3773cab54a9d30f3a9a1eab8d892adeae627524d, 0x95aabf4b33d78af8d97ebc2ddd01e06a739e39c5f3e4dea87942ceadcfb0b756b61743584ed759da52656800714fb99ebe443da59e2be365faf0b7740781a9ce78e717d87957281aef3aa55e8ddd4b435b0ba13b5d676949, 0x5e987a56ee355c59c70ad69d543f789f491842a474b426f3a80032126e4dc003eee86c9f57be4296a1540eb6ae6428b2ee59d4001c53ee67af91f1e9655fbbb616e754a9d30f2ce55d2b569d7344751aa1a4295a001c53ee, 0x7dce8152bb57dfd0c5f3277c6f919796ed5e9d35e3c0e81a9ce7cea752e6112d3e2b4339dc6ee91143cb0c880004a8d8cd5ddc001c53ee39fd0d93be47c69d3578be54afbf79004956bf746af5b8382975eb9bcd7a16fe29, 0x190dd20237376cf3855ef80919e5de3af094179fb3cb1c9c28006aacf39e4006aace7be00038a0c2d299f69fdea003a1404da83a057baf808001f738a76babd938c81d02bdd78c8000551d3b409d5a3c0068f27d3a80038a, 0xdebc29f33e6000e2ba133dd6fa19ea0617279f9baec7190dd202373e3fc91bf8c4d45d25d6b9a9d40c9c63e62a0f980038ae85adf433d40c2e4db9bb96d4aef9200018a121dcf1f000e2ba133dd6fa19ea0617279f9baec7, 0x18c0bc4805d76011f503560bcf28b432e1542bf41b5e6d0f44dfb63750e6c173db08dd28b400018cc85ab05e80c6ece0697650e505536364e4f0b4168000c9dab13c66a1799a3dd7d8f29f3bc744e4f00038ae85adf433d4, 0x8a118243ae774f6c2d85c0940c1fc3e95ba1140038a6e6115d73bae9212822800715d0b5be867a8dcdbf84578fd242280018c0bc481687ace3c239c0760cb8550afd06dfdb9368774d8dc98b16eaf3b398483b6d2055000, 0x7cccf7a16b7d0cf5030b938099fb63a5d155bd5ba8c86e8039b98451625a1bf9bb78fd2422800d54ed0dd80075ceeba484a2d00006284875cee8720e5094f61fc2dd7d20c1edee02a0e3058800715d0b5be867a8185c9e9f, 0xd1e1159f8b1cf45a0006aa66e2c40038ae84cf75be867a8185c9e7e6ebb1c64374808dcf7abe64ba2a822bb679c2af446f80902c4253d75ba181fabcb1ca1140038ad6fa19ea0616f62c73d39a162000a82266f62c40038a, 0xe85b25b98e8576129ef153452e11bb356000d5c05bc0066fcd9715467b01030be174e038ab34027cd2816bf2e84dcc742bb7aedff3cb6a1d0001d7b791d0500a9b5e1d0000aa3e36c45a19f34a162e68169bb000e2ba1154, 0x7cc0031162c5c0f44002f5c0db5986e6acd194184bc7001c76e13b4000e2ba13932a8f8d9ee7e6eadcddb0c56d1b4822b94001abc198e86ac975dd3d76feda0003577800cc05bf30c2f84aa3a701c559a013e6940b5f932e, 0x5d67f48640660f70b35dcd5cd9e6ec658621018005b2cd6b99745d8ce79e4005e6bcf78970ebd62f7d311de460ab8b9772dce600184307cd770800660c44f997761bc583007c9eb94f01800660c459c6f2aedc34f458bdd8, 0x98c08bf28300b8463e1dc000332e26cc1889776d6001b0b625c960ec22e66655cb79975e8fbb178b2c318d44003616c4b92c1d87dccbb0b9747800cd6c2584636cc19eb3d000cd799184afec739e8006c2d89726e564f, 0x41847b7049250a9cd34f0ab256316071f000fb9572d3ae688ea1f0a000e29f7e0a5eaed3615c95fbb11e3ee380cbe986e50cf5a8b30622dacc26fa6365c2bdef35e83c63c16fe2c7a2bbad8e711808308f6e092324942c06, 0x911adf436b17a873d948e701cf8cddb6267adccb43941919f9bc33e694dd1bab61df1019d4eb9de401255afdd1abd6e0aebbcd7a0f18f05bf8a715af4c3db8f8fe4acc0b9735b08ca591cfe90c181275d00001e078d77671, 0x1c1376a0a3895a001f714d2cb5c71e800642534a6800b7b2217d5ed0017b6d72e1910001f738a76af4993be365e5bb57ebc781d0353c060018fb1eb0500a00365709e1600c02f0de23c3f88003000fb9c53b57dea95673a0, 0x6c2430786f81812778f8007dc597654d8d94001f763dc7cb4d686ca9b049e86d3043c6ceb2e3d000fb9682d349a922b2eca0015c6a0a23c7c001c53ee592a7d573a0006abddabefe86c9df1be4d5e9ae569671c38f6470a7, 0x6ed5f7dc1c14b8efd29f5932b75be86d6273dea3291ce039f19bb67a8eb1e9464d1b2aa0a23373c9292e4a419ca800308ca591f8ff24000fb9c53b5d6fa19ea0e701cf8cddb623facf4f1b732d0e506467e6f0d29ba375, 0xe6e003436b17c4ca79a737000fbddd95465ccf5e924a4a4f8968ad8a89b7400386d74f4b6eb62e69ae8002d15b1cd39a000d209ed43bbb7df5d39a000b837218df31000e29f73a0e136cd82db4bcd7a172e64cd6abb73ec2, 0xd37b3b9a831e6817c0004b780d5c1980bdbafcc258002a812dc9a2cd20d8f5d96968ee8f61ed369412c0038b70daeb6e84bd7824197b62db417f638ca0960035d386dbbaef9bb62db417c258cad8e12c00386e6fcd35bec1, 0x80a002e1f2571600384b576ae0037971ee47c8b90b570019a33330f4580018330cb5b9a5880e600194f2a31e19400025f357a9acf436dcd36eedf7eb7d9dd0c2fc051ccc9cc919c29ecd0a93e764c929294db09600025bd4, 0xe62c798d84b6fc32b2b2f56359c602df8ccac4988660c70c5d7f5bac777bd76e20d74bd36ee215d3c7800729e57b74002f4e59ae80004b6fcbd58f656194c19898e6b5b9a1165be6219a574dd5b616fdabb07e4ae2edcafe, 0xcc0f998d2eec37c8c0038ae3d6cb98af500aeef84a2ad73c8791f2be696cefcae1e4200180b05c81cd000671ccb797912e6bc5cac00660e47c898d671e4600330722ce2bb97fdf0e460017f2edbf7c88003025e37e790800, 0x62599590302cc56cf94ae7e7800390f31e3d6c97af09e47cad8d734e6f76b2c5b3e7385d7430fcd7ce800709b677d170f39000c6aed61b5c0bbaf173700199795de55ccc42ec72b001962ed671ccab9af15d862fcac00622, 0xcafcf188666e740032be55625cf00065dce0c5d8e659cacc439d000e63c7ad92f5e13c879d302b67ce79e5dacb186d7466be7fd197030fbb1c84007095c179ef3320605ce5742e7cc597d7774600185f1130fe7e0018d709, 0xbb0c3d1666a5d1d2c00731007d297adb2097d2800731006bd6d931b63c010656566359bf3873a60dbef32efa621be730638e8cc5fa52feba97bf1dae25daba710f4a00177add2fee9400379ef6e8c003796f3de60032ef3a, 0x635d3eec6355ccc4af2e32c6400384dade97d3eec5b200b9a71ae6a618c7d72f39c657aaf25d960ab818a5eec5990d792f7c998d4002fd6058cb19000b5bc26d9310cd39a98fb0fe7376582ae9b69d3c005dacb186d705e6, 0x5c5c78006c2d89726de30e6276b734307b9994572ed5bceba72180062cbf6d9635000e2b98f1eb64bd784bbbe42c1af95ad4558cb0bf4fbb596187a2ccd4b99745e6c64001c5731777c7ad92f5e42c1af922ab5bc27a574b, 0xc876c9866e3b5bd2f70e6acd0c4986000d85b9f625b2c2fb8ed6f1e6219ab34b0f619766e5ae9618003616e7b65b8ed6ddacb0c3f8f66ae3c00187bb4b79b0b73e35d8972573308bcd79ef16505c2ba18bafc61988ef25f5, 0x59ced59ea5248750b908007156f1f7ec2dcea95cfb937a9a1b4deb7d9dd0d93b6c33862d292439b3c84003b4b79b0b73e35d89726f45e6b94c37286e15cb88b302dfc58f45775e5e3c00335e25610b7f116e1001b0b73ec4, 0xdcf2af39ba9b64fc319000c64ed2de6c2dcf8d7627316197e38f386e47cad8d737bb59639fe6bc2eba173673ce6001c56c2dcf6f1f7f21788e196c2ce7c6f9143f4a70c0013a2a5ae5d280038ab78fbf616e754bc85c32d8, 0xbb5c8c0038a741b9f61005007c25f7de6bd16cd72b05cd7992da2e6e557b57d5c4c65cd2e3b08ce7895712dfbf585f86b10e1f96388317e25c738a71be2fc6b8cf21000e2b73ec2777c26da2e34557eb39800c656f36168d, 0xe13c8d82e40e54bff98e26cd7895732e2bd5898002e5bd77657373fc4cb8313000bc178975f31001af570f2de537d7972e7e73ca80072bc7fce791dd8bc4c617f658cc8c3f91800e4789b35ae5bd77657073fe4600173312, 0x3ec7ac6437420a4707cca5ea4001c53a0006fbf9bdc1c14baf5cf215d9cdc0038a7dced593be480cf51b13a0dcfb0801aaf776b453df235b8a4ebaf37000e2af6ba0dcfb09ddbefe42b8713627455c8c002ebc65caf94805, 0x5fbc2785b7e62d82b7570c004690005c8b82c58c0000bcd7a172889000fb9c53b57a9d4ba1ed864faedf232fd5e02b5e6b21121ac3a7546b6600c61a48a01ac001052383e617754000fb9c53b51cef8cddb6201ccf505373, 0x4001b4ef25b8ae149dc1b64bf4012d15549eeba802000fb9c53b564ef92033d46c400cd2626ea4001c53bbc4b8a596f0c000fb9c53e480db9f61005007c24358895d6b84c06297777b5969a4c4dc2c003695b8ae149df8, 0x7a8d89d0003e12fbf85e6b004baef35b3e42b99829a45d97a6fd2e300400001f093017b719002b677117d002000e29f75edc65b9f613bbcd6ed593be480cf51b1005007ca570f0cea4cb6fc80260b993952fe5c5cc6f5ae6, 0x4b75178580018c96d2d800e52baf84db5c7ec17952e2bed7bd72b0fbb0cb4003ee714e8373ec2007c25dabef64fcdc015b5c7ec16da2aa5d7ca8c02e27777b6fdf5265a008005e6112b7efb2aa000fb9c573776ac9df2406, 0x4001c53ee80cf50013c52d0d2ba10e701cdcdca3786c2ed59ee7e6ebbe06437437673dd06e7d8400d578057debad70980776b46f6a4ac64cb4fb105e17c8f1322ac521acf58f9cd7992522fe181cc6ed2e6e18001f72dc, 0x692764ec3ac77cce19b800d54504e00007b4c9db11413b8de4df9c07a6f35a805e7a0f599a34e05e0c0de3906e2cdc300e57825040038a80c73dd07097de00ba170cbcd7a2d9f21112c158166bc817117d2f9e4991f22310, 0xc9de8334378f359ab251d24f5d89d8192e11a83da000c959d8ab64a001e83c10c0ec4251d86a0fd5e68006a2d482ebc1000d38de1bd7a6d380035008e11c003d0090d49a838f0bc175fcb500000bc183df6a0001d5e97, 0x721a8017b45000551ea3f468af0345686d6fd0f6e73580eed5071c0712003551413b00019394108ef41a73794ba2a9c81d8782dc5c783028200193bd0668505afb90782e3c183f27d8395f3bda670eb8a813e3b2761c49d8, 0x576f05fb0570c0f25e8000d55175e08007dce29e239f726f53436b7e87b70a7b342a4f9d93b6c385a55fa3ab380ea99bbae6c2680ec3e168acf15d9647ed02030164000551ea389754fd1a2bc07c3b71a722866efd42ebf6, 0x714fb9cfb937a9b71e2686d6fd0d93e957e8db0e13ab380ea8a914f66eeb8de1e3194c7b2b207668f9eea1649ae28d2b21f7a021c23bc17ea1a82eb357203c0094917a00035504708e001f738ad0dadfa1b277e8f85a286a, 0xda3174003ee714e7dc9bd4db8f13436b7e86c9f4abf46d8709d59c0754548a7b3775c6f2a02567b4680ec3797c2aedfb05d0c0f25ed0007dcdfade3da54569a7d95f7b4001b4aa2544001f75a49f2575ed000642574ae800, 0x66eeb8de3347ced846531ecac81eea0873b0f04d51a00d535d9a8a34adae243c87001a29c802fd70179d90483b2ef1fb0c9d70001d7b8f3b9ae00005d1d2f27450008bba5d9467619db3a2e800d70ca73de98e65b3c676d0, 0x42e85c003ee714e7dc9bd4db8f13436b7e86c9f4abf46d8709d59c0754548a7b3775c6f0f1b1e7a0f6a2ec877c2d155dbf60ba181e4a5d4ad551e80007dce29cfb937a9b71e2686d6fd0d93e957e8db0e13ab380ea8a914f, 0x75670103baa66e78dd7361378f415a3457ea21cec05d0bcf04d03f6720f29f63b20d40bcef0124baa25af0f07792448c8db1474262104c070f691f53e9aa5741c0007dd5967395f7b40001c2a7c851d4e5217a240e0000c6, 0xac5354aec750007205cc9c1720005c0b9c842e4003693907200038ad76f8d9784cd78f40005e8bcc19826000714fb98f5ee7e0df9d4dd4cac32ade29f73ef11c6b937a854b436dc7e8f9f5bf4364e53db617fd2acd11d1c2, 0x1c2c4f1b3d808f8443ba8e85b1b5beb16539f9e737563c469bb6f81563c3440110919dc173f57e4e6d6e85e5b2e7903bca922975443bc3bb4c8938b9ddd2723aa1747c266b2acbb4b5ba43c75000051362158e921c003ee, 0xe98f0b448ab52ce09f4ee9dd20019ebe37c8029e9b831568d0cf35b87c5db860001082172bc87000fb9c55e8bcc0e1daac97e0df9d4b1eba9958655bc53ef419eb27475d0b3f6c70d51d5b9c75000e29f73b564ef49ea061, 0x7c5ba5c705be8acbf47742015d31e9b837642adb335b784ecdeda9672c030e0b3a0180019080c018001b1e902dcf019780ad7701fa602dda7a74176ef7b2fab748ac706020639db655ba400363d205b9e06bb05ccbc05407, 0x158d75e12dd156f25d89bf72ae914b39d7b80300000ee7db6dceabb3baf6dcb29673a00390b5de46f6dcaabb3b6fe5ae800672a59f4bd72a6aec2d3b9159c8c001bf72aa5914be9e42003486dc738d1db1ebb80fb0cb73c0, 0x5768addd35d001b71ce3dc72caef90bf8748e779180037ece5e493f674c90e08b06cdc84001bf37cd9d9d0ae27ec8cdf800762f24dfb95748a59cebdcdb6003486dc738d1db1ebb80fb0cb73c07c5ba5c705be8acbc0500c, 0x2dc02935ebc781d0243ead699a676e34bcf19f200f55e182b1e1367156d742e38ed120b94b28bddedb9b7bf6b2eaed6cbf5d5a00006690db8e71a3b63d7701f6196e780f8b74b8e0b7d1597e8ee84d756eedbe46a59edbe8]
private def c_0_2 : List Nat := [0x7c9d31bb000714c7b2b0ca6e7d09e2bd28099fb5bb757a8f3b5891a0c2dd994ef8e8edd07868884c21df08e86adb6c16a5d7e5550ed2b46ec00355751db60035542684c001f738a76ab258f3f0cac3299eebb7c6f91e2b2f, 0xd0e46a130f46ccd6c9eedb001a413dad17775bf56800714fb9daeaf64edcfa13d28099f9ea6c76ea1848d0c86e83c00736810f0983533f1624f5bc748da51d40038abd17981c3f053f1d756a3a6ecdd8003ee76add993be3, 0x7d102d15976705cdc003ee714e3ba000a76adddad91a2edc914b3db576ad1dd5405b2589caf507d102d91f2ae65ca80032b6484ff99000714a58aabdb674ad049d4087c58b950006cce59ee39773aec79200078021763e8e, 0x5d7798bbf51bbf05c8a8daa1a49cf43da36627659115000c9195923ea2000a9b927d25016ebf87487779f00063cb756cd97b2e001f738a76acf75dbe365faf02d96e780173a2b807c802b4ea967b6aed5a3baa803696c962, 0x7b6a2ecb915e46fe0bb38373a679d6ba48168206d50d24ef691f21aac565165915000e29f73dc576f6dcb6325d779af40f071dd01dab1a71867b9f32370e325cebad7488208ac0b1b543493bda47c86ab159459645400632, 0x714e39dab1e52ca2dee724b2eaedfc0c973b319d6ba41b482286bda000e29f73b567baedf1b2fd78e01f200a2dcf034eea57eed31a5e78cf900740681d04e382d85ce8a21756f40c64bade83c563779af472a1e1cddee2bb, 0xb9d15edabb7b8ee9ca885e80f16d4add7d08adc13d32ec555aeb2475ad9f9191a64702c9a72a3967bed352e5974b8003eea6129c6b72a00131863bb97b62b54b33a72c50b918007f4ec9ce8ae774f71dca96ea1318003ee, 0x700f900516e781a7752bf7698d2f3c67c803a0340e8271c16c2e7457b6aedee3ba5682158f52e1b4b64b13e88168acbb382a5c001c53ee76acf75dbe365faf1c03e40145b9e069dd4afdda634bcf19f200e80d03a09c705b, 0xe81ab442e9dd4afdf6db4c6979e33e401d01a074138e0b6173a291535e251ed3957b6aeddd3dca5c3c1bbb5b235d407897664777f992381270f8b119b268283954ee25a280001b314129c50000714fb9dab3dd76f8d97ebc, 0xb858ba2b5d772e495a222ae066c003ee714ed59ebe365e5bba03e4014f175deabdb6454003ee7158cb712ebbd17998f3f0ba8b8c1c3b559381f2b31a194dfade31b53edda3ab3d701aedf1be478acbcb73d00149af5e3c0, 0x816325cef5175ae920ba08516001f738a76ac9df1b2f2ddd01e06bc7c80288d0a36b8d9f43e9d71c16c2e7456baec9bb29672cf715dbb9e7c291918a4000f6dca9db6ec001c533d7c6f90056bb33ce0d2a255d3ba09c705b, 0x792aec163ba1582ade13af001a4dd7abb7920b058377159a69ee296456fa0160007a6ec9158b07b4fdc00363d7701f9c2967b6db463bda000d75bb3b26ec001f738a76ac9df1b2f2ddd01f200a52ca2dee724b2eaec783f8, 0x1568adb6d97000c840680d000e29f1be4015aec62bb20b8e38176efa5c001c53ee76ac9df1b2f2ddd01e06bc7c802b57e9dd04e382d85ce8aa2dcabdb576ad1dd3dc6ecd9dc9750647cc9fba55444ebeb82d951600349baf, 0x318038070000b74eb6d1582ade9e93000fb9c53b567af15f1be4014f4c55b5b6eecbcb774072ee0f4cbc0d79aec06ed343e022b82b4b52000053d3156f01c73960b61714b00c764f6dc90c77b4036cbb3a01a000563d3, 0x1b6a60582dda687d6c8f1010e8aefabb568b16c2296d26fa06396d764ef67f00724e5f34d44b0a81545464a87e2302a0000f61f32905500112e4605413a43ab00540001502ae520a8001f712d29257e8669a000c84be17c, 0x43f244589e30a8001f738adc4baef45e663cfc2ea2e3070ed564e07ce3958655bc53ec9df1be465e5b9e86af0149af5e3c0e8045756885d4ed31a5e78cf9007aae80d0266c5228b4a9a65e9b831568d1bbb5b72f4b8bb32b, 0xa99d0cdebb750cf59386a19095853373e84f49ba3d41e03a2130870a800355351336001f738adc4baef45e663cfc2ea2e3070ed72b0ca0a8dcfa13c57a4cf5ea0c88ea95a0267e14c185ba0e801c3c34408736d09b4f811, 0x6bcdcfa13741e0dd75beb1653a194fd4043c282b84a2a129c051959b50b82f813922c41338e705d8410003012098025b278208002064182724e4000c636a280003ee7158c975ee2bcd7a18f31b7e195aea31a5c60e1da8a0, 0x156f39e5e325d7b8af45e64c678c7805453e21c430810af95b2c104c324e70b1eca64280e7d402080008c82140d2449c800715959b9f426e8f3855e775d7b8af35e81e1adf432e3bd219c821cf17f288820007156bd7a656, 0x1ba80c0038ac3395af76867a84f5a56325d77a2f32633c7ac594a0326a280e7a06a818596badf5c17a6d8a9d46f34cacd0a272bc180e0054e9e2bd1b500177eb0a24272001c5742d8fadf433d427ad281705e7d20bdb9b74, 0xb637023acfe0017b302af78ea000fb9060eb0556b800c5cea402a8b000465034914e000318ba9b6790182a54000e28eebcae85adf433d427ad2b192ebbd1799319e36e63c1bae1936a80f0b119511244da8003d83ea994aa, 0xd4a0008c8ddb516a4001f6ac15800027520b23eb0000714dcc55f4279cf292ebbc797adf433d427ad28173e9c64baf715e8bcc98cf18f06ea8e82a29fcb06d5462544e0a2cfb9060eab5e478674ea8627f2df0c51c4da800, 0x15698cf18f0028a32f7616406b7e38819c049e082c8f8e2000832d791e1880c8190007dcfb6028e2001c50ab4c678c7829f9223006eda9ae0b7c0a6a5033448fb642c82ea40a0004ea8600cc71032000fb875a249d50c471, 0xbbfac594e86bd04ace49f5d4a6c668d3e2b2b3285139272002d9db63f1a94003a900b1c4002633c63c2b0014c611c5d49f7c8205000471c60469d4c9cc8241a38800c617bdd4adfc831d56bdc70cf1c4000148e2a200a000, 0x82e3540038a6e62afa13ce794975de1dd797adf433d427ad28173e9ceefd7192ebdc57a2f32633c63c1baa3a0a8a7cdab1a4100514591a92305d0fa880cf7a6efa9d46ebb338c71c604e64e0b81ab6956f8628e8050003ee, 0x27ad2b192ebdc57a2f302e7e498dcd9e36e6e4c643741e19f9baec7808b251d05476cf3855ef8cee121fab9e708b742f3e97940bd2eb5e778774820145c77a4338d55175816be42c82ea40a0001ab961442701aa0010411a, 0xbd1798f18661e0354820743ec4160a904000413213a9208002d9e414ee7dc8348f208000fb9064ed23c6a800714fbba133dd6fa19ea0617279f9ba80e08aea19f8b127a051bc748da4050003ee715d0b5be867a8184070b1, 0xb515c12fc7400185ac225f4ca0003a1f620b054fa80074ef84dae5863446903ab382e21840d548de940408001084650341736a00132a64bcc4e4005e8bcc78c330f0208a2c9ce58108465034172080008d2075152449c800, 0x9d4ed9e70abd101996e8606d40b5f43cb734fc872bcf3c641108139bd2b8c40a8b3ea3792a5c05ef727223bb4540500038ac65b889cde95c61514faebbcd7a18d28a56771d328868e837a0ba09c617bdd4adfc831d46f000, 0x6ed5f7dc1c14b8efd2eccc12b57f8e7c9cd897cdbdb8805040800028f11e2814000fb9c5742d6fa19ea3730a8a7f192ebdc579af433d0c28e9c980e5923220267e6e9b1dba8f0028f85d38331d0d59a03682acd7d2ebd7, 0xdac3780038acc1b9f613bbce2f99156b9e4437800002741b9f61005007c26f35e8b66c1720081bdabeae2632605cd339e60ce388b912dfe1af4787dc7e20bdf89718e29c5c40800714fb9d0709b66c17205b4005019ea005, 0xe12fbc01306b8382975db360b6d1752e3bea0080038a7dce8373ec2006abddabef004205759801bcb708233d7c6f9149eea004001c53ee5a2eed2570b208001c56e7d84eed70aeb00bc27300de5ff6db20305e737e57422a, 0x5f4c2afa39a000fbaf6ee7d8400ddae26ea4411e2b3d6d0001c55f2dcfb0802803e137a2d9b05b6990319ae9cd18d18f9397777b515311c4b7b971265001829766645fc207256525ee4e4002fe5ed92840800714e8373ec2, 0x76c00063214428001f72d62ce9390f4dcde2e600038a7dceed152d180c73dea2af76acf5f1be478a39d3d8be730895db2c6adf4fca309d366ee24ca25000e29f727b80cf5073ad1777ba942a244d15175689d19d30ddb000, 0x38c3e6520c0cb1d2c8ce17004001c53eedcfb0801aaf300eece7df276d515125752928e12722ae12fbe9fd6538c586739461f3292498c04e5d2f05bb80002d70de2ce9e3e70b8f9000fb8b3ad658ce62b29af4288e34d4dc, 0x792ef52e8f9000e29f73ef76ae8384803dce01557ec280cf50e7802be499575f295c3afd96980776b4515368734897578c8494c9c30f446e4dd0b467e71a6ec0739420ad29ba9f66f0d877c3b6a8a8911c575292ee0ad4d6, 0x8003e4ebb2e690d1861e84d0bb4367b29e6cd8f9db93d18ed5a033e27c3e4002bb800d51aa849d30ca1a4e7bd9630db1e9c6c4c9d9b334d9c773a9bb5754395f3ea305ef5def85d0c03e59c3c62a2cf1148f90006f113bcc, 0x1c26d9df95c2d18003ee73ee4dea686d6fd0db66964b669e6e227000c84d39a7000fb9c539f726549f3bd4db8f13436b7e8653d9a6966d870b4abf4756701d533775cd85d937c27cf3c238f944a003550f91f200024abb, 0xce37a1715fbc4abf844e60740002f6f09c64df2d9dc45f4df00038abdb8cb73ec277601784bab7e9b7394ae10d037996e26e567d9156b968d8a582afac817e97fae2e63922f5af75c079304b685661dda2b7c001aaa2c368, 0x1b9f61005007c258337c5d779af45b360abeb20673b89cd1d0671ccbc3787f10e25c538bbb8c44b7f8c3d15ef71de3000bd179844ae6c4b71d6fb08c2fc658871acb1c6d8bf1c77000182dfae136d2f6805c65cd175e73, 0x6c778009059480040062c0027ac00800e53afd1630f8b19aa3a0005d6ba1895da8b0001c53ee73ee4ca93d4db8f13436b7e8653f4b36c385a55fa3ab380ea99bbae40c7430bbbee96745df000cb186aecf4fbb185d6fc00, 0x29ecd34b36c385a55fa3ab380ea99bbae6c2649ddded49489de35f24cacb175f295c3afc346326f8cb5cd40077d1d2ec617e96acda2bf510e1742f4297943b12e801ab15451c0010007d99a2b368afd44385d868fd9c8037, 0x380ea8f1ee7d8400f849527ce53d9a33775cd84de38d06c2ea4e8921e0cd4ef06a720da19606f8dadf0006aa79acb0003ee9ac524afd3f58d516baa2406c001f738adcfb0802803e12895cfb932a4f9dea6dc789a1b5bf43, 0xd2c5ff6e1c27567dd57709b82baed9de8bcdb9f612af44af134abf4380ea85f38d5f393b296475fe747256603fab99be09d4349224ccd850aa04b2ccdb38385be000714fb9cfb937a8f136e686d6fd0f4b6957e8db0e13ab, 0x60b6d3202e33ef7eafaaec5d2bab35e642737d96fb7cb7b711df2f78eb9298be583a2acda2bf50ee1742f368720fb0092894ed448008000a991d8d64e640bb337bbe000e29f70037df8297629f73ee4dea686d6fd0db623a, 0x17d6f73116f8b875edf4e5bcb9e3000d85b12e4de6bd172986e50b97b8574b7c000e29f700244ae7dc9bd4db8f13436b7e8653f4b36c385a55fa3ab380ea99b8be2a4f9df7f0900601557801b8382975de6bd16cd329e3, 0x5c5983116377a38b1f32f73d9802d886d3a2acda28870fd18a148005dcbfb38be6000baf94bcd5c58970d62cd1fcff303e65dcf34002ebd85b12f25d979ba3f9fe607ccbb976e2c79a00175dd9bc97af12e79cc188976bcd, 0x7567fb616c47ca895e214f7e9a55e6de6bd172b70ae21138b3306228daf44f63e65ef802d886d3a2acda28870fd18a56800be7ca2dbc348da00392f26868003616c4b9382af6bc679b79af45ca6f8be986e50b97b84ff6a2, 0x715725cfb937a9b734b686d6fd0db61c27567fb616c47ca895e214f7e979af45ca6f9b8444d51cc188a36bd1c58f997b9ecc016c4e8ab368a1f8374626f80016fae5c43544003ee715725cfb937a9b734b686d6fd0db61c2, 0x8371884a8708812b40038a5d6d15fa85d0bcfd9e529d4ba8dea4429000fb9c522573ee4dea696d0dadfa1b6c384eaf6e3c429efd34ae0a5eb7b5e3ec2dc7b1214afc60b942e5cadc0e219be2e1be916335ed6d44df0003ee, 0x380ea8a914f66eeb8de1353a0deeac0007dce29cfb937a9b734b686d6fd0db61c27567f8f63c429ecd256b3621a3ea53cad000fb9c539f726f536e696d0dadfa1b6c384eacf615278853f4abf4380ea99bbae66876037183, 0xc88bde569d0ab0ec5bdd8427ad16815018a81b8c19910e114a568007dce29cfb937a9b71e2686d6fd0ca7b6c64e70b4abf4756701d53372a4aec23bf67c2182c2000714fb9cfb937a9b71e2686d6fd0f4b6957e8db0e13ab, 0x73ee4ca93e77a9b71e2686d6fd0ca7b34d2cdb0e16957e8eace03aa66eeb9b08895d3982faaee60b9c7274888520f959cad95a001c53ee73ee4dea6dc789a1b5bf43d2da55fa36c384eace03aa2a453d9bbae379962d8b17, 0x714d89ea6dc7c60c593e956d8fb4e13ab380ea8a96a966eeb8de35f721a282eb35792180ee000d42f5071bf4063acf436b7e84c9f4a82f576771a835e66c3e4638f9001aa9a8350000e29f76badbb70575de65c0bd2f4225, 0x7dce297a3d4d0dadfa1abb1f2a84ee25d47b53e810007dce29cfb937a8f136e686d6fd0f4b6957e8db0e13ab380ea8f19527ce53d9a33775cd84de305852aec7c847b080f8ee3e1762974350783a0dea0b97b1250f1a8000, 0xbcd7a16fb9f726f53436b717ca974b18be86db121e29c56bd30f6e355d2b6fb6badbab836e1c27567b0a93e778853d9a6957e8701d533775cd85c6e58b62d42f7086a04d16149d80dc1dcc1c4f88052eac21512b255a8000, 0x7567b12198b54a894a93e778853d9a6957e8701d533775cd845f3503a2acda2bf58527604386e0ba178c1c1b7ece42043ca12aa7417ea046f10268b250ee13cacd5e6a0001f738a7de00800b7c753ae7794abd1abd6e0aeb, 0xd75b75a848860b409a2bf53b01b82e85e306fd9c8408794a7417ea046f34592959a7434c27c0d880254010007dce29f7802002df1d4eb9de52af46af5b82baef35e85bf8a75d6ddc56b81cfb937a9b734b686d6fd0db61c2, 0x9e00336e6c6400080038a7de004012fd008ed1d4af5c140040038a7dc009cfb937a9a1b5bf436d800521e96316a94a93e7db8f10a7b34385a55fa3ab380ea99bbae6c2fbdbe3a9de52af5ce8d5eb70575de6bd0b7f14e2b, 0x3c67d9b0ef81803c082c9c6f8001f738a7de006f8db25c6be303ee25d77a2f339f788e4f4b225d2af53436dc7e9adc3b74317cdb0e13ab380745d51e33ecd41f086a11115da80007ddd0c2087e8710e47db50000bad6f5dc, 0xb7b22180e31c84c6145e44c2abd977652c8d806fbb096119995735076b01964bd439edf1f1be4d5e39d358bec7a6bc4a69a92a878a5cedd6c275a80007dce2a033d476ac9d9e8616e7d08b467e728320dd80e694de1bab74, 0xdc579af40f03c6f10b73c065faf135ac97a1aec2a29f5167d6af5f9c85905d4df90004183a98d5ef024bbdc0b8ec6afc8007dd727226adabc0032de5c629560002ee5e17f656800714fb9f7801be36c971a9fdc4baef45e6, 0x701a0b40e808039f33c34b699b53a6bd0dcf6cf61108d5b08244e460e061e094ed1422840038a7c6f90055e6bd03c0f1bc42dcf0197ebc7a1aecfae307536cf209080eb080fa800bd379cbbe00000fb9c53e37c802b192eb, 0x642620c4000714c9f57bc47c6cbf5e16e781d0353bd07c9a65c000ad05a0740401cf99e1a5b4c84d05c506d4e9b082448700e461e0945a88843cd9dcac2c001c53ee64ef8df200abcd7a0783c465fabf5e16e781d0353e99, 0xd77806ff06c1f4606078a1000e29f763064fabde23e365faf0b73c0e81a9de83e4d32e0005682d03a0200e7ccf0d2da65e6bd03c213417404283a6ebb1438584d9032013ae1118731187a466ad136002e487b0f99470f000, 0x4d6b27192ebdc4f435d85453f79af41e327ae31c135b1e17e4dae586344684299e82f09a059cf141800bbae3b8f77d766713eb1c71809bb6c28484c89254520aed0b35e49e6b89b000c84a4148000e29f1bc42dcf01f200a, 0x10bb6eefc0b5d8584a599dce3437181e0bfd7cd81b10ccb989751e0001ca6f3de9bd0790f1badbf20004211933b02cfa800714fb80a3277c6f10b76af65faf1e0740d4ef934cb80015a0b40e808039f33c34b699b1f6a74d, 0xc60ea6d9e412101d6101e00001d082c20bf2001c53eec65b880a327788f8d9796ee817e571aebbcc26dd69e48e3abf4cb80bd04f9c61767c8029b30f0d78f0353e82d03a0200e7ccf0d2da674d4d6b25e86bb0a8c688d207, 0x849090003eeca394b56e330007f88687c82d8580038ac64baf715e6028c9f57bc47c6cbcb7740d32e02f409b75a4f9c61767c8029b30f0d78f0353e82d03a0200e7ccf0d2da66d4e9af435d8543eb9608d20710b05cf05f9, 0xd32e034174dd03a0200e7ccf0d2da609b75ad989f0f07185d8f028babd8ccf2424634952e02f7136002e3af721a1f2db40a848ea4c26420e841604c24000c84c218400002b0b6330f64334263300105a0542425ba10006aa, 0xe29f72ae7de006f880453f6c827bb476b0196489b028f50e780e64e39df26af17c9af1e9af129a6a4aa1e2973b75b09d028001f738a028c9f57bc47c6cbf5e16e781d0353be40149ad64e325d7b89e86bb0a8a7ef35e8, 0x9098cc003eee86e34a498432332e7d14b16f203198006d22dc5b800714fb9cfb937a9a1b5b8bee86e3400bef2c252e65a71b3332069c24001a1b5b9e01742747d90aa7f35a2e98432320594000d2fa619467b1ad9db671e0, 0xbccd418d3becb095180affbe8a2efecad62f866ac31155d8900a39f788e4ca93e7d2ce374abd42ffa1b6e3f4d6fd0c5f36c29e7091d33475670106baa3c681994424c66338760f6d95276a0e3e3f888c53a6993605000633, 0xa7c7240038a7dceec8239f727a59ea192d0c89f5ba4ae86db194000714fb9daadc208cf5f1be4527ba882000714fbc00df1b64011da00209ebc5900147768a80a000714fb9f7801be36cb715dd5c79bc0229f09eed175de8, 0x5f3220e4800714fb9cfb932a4f9de214f668894ecbae6c26f2f8db2dc4baef35e83c7a59b61c2d2baeb6e9832e67623d4f57c2d159e0f0124a754c06a1f3611b84de9c6f5e1f35f762f2d319482ba0906695cc6141ce4a3d, 0xe86db0e13ab3b2eb9e26957e8701d514f6680512d9a7ce5ab05f2af7de006f8aec957a35945b25d7b8af45e6d72b7f14af1b898ad1389d47c86a124cb43c726420951f5391b8b362ba0c03735e71f10868041ac58c723857, 0xbcdae56fe295e38ac4ea3e84932d0f285aeab596635068acf07cd843b8f2d1ece4ac4571a8000714894ece9673ee4db61c2789a54a96badbabacec048306fd67205d4608f5fb54d53ad400038a7dd019cfb932a48976e696, 0x97224866d5f9c8001c53457ea1742f3f6794a751bd499c6001c53ee7de006f88145d92af469c930857f396ac293019cfb932a4f9f6e3c4e8653d9a225d2cdb0e13ab3b2eb9b0e957e8701d51bc4b62f957b28b65b8975de8, 0x80dab1cfbc4726549f3e9644adb34abf429e7092db34756700ecbaa75c6f1b09c929257cc2350a8a3856b59a43c52d42ce31f211ec24e43b8cd99e3cb1f68f47d565900570e4800714e7dc99527ceaec7cd847aed7df5a63, 0xabe249084b5c66001f76b69da358a4d75a9a001c539f2dcf0197ebcd7738dc702eddf3900005b0b9d167180064fabf4ce826a0001c53ee17dd0c0a2af7de006f8aec957a35945b2dc4baef45e6d72b7f14ebadbb8af6e672, 0x5d77a2f36b95bf8a75d6dd5e35d4a4a719da52f198fb1a72c2879efc660000539f5d78cf6985c72ca5933e3d96ae94662ddb238cc0038a7dce7fa600a76ad8de2b2fd785b9e0740d4facb5ded30b8ddb1e8007aae89d72c5, 0xb8e594b267c7b2e5d28cc5bb647198007aae89d72c5ab8249084b8cec001c53ee393b6ba1bd465c551cfbe4015abf5934c6979e33e401d01a05a84e42dcf0197ebc028a4d6e6bb39e2f957bef0037c5764abd1aca2d96e2, 0xdb5d0dea32e2a8e7df200ad5fac9a634bcf19f200e80d02d427216e780cbf5e014526b735d9cf17cabdf7801be2bb255e8d6516cb712ebbd179b5cadfc53aeb6eaf1c6657d658d69db2c0cc94b3df372878a84849c73b6d3, 0xc53aeb6ecae3df9ef69e8253af714b267c7b2d5d68cc3cf4ab3d8009eb684ac682000cbb57ee25d77a2f36b95bf8adeabaecec3c055cb57a68411dd5facab033d80065dabcaa37772e2b1e9e76000318dd1ba000e29f71c9, 0x35ad999d0f02471ee930007dcf50aa743db4e7d973e4015abf5934c6979e33e401d01a05a84abd1b5d538e7b1f634e5850f3df9ec0038a7a8cb9f24abd1bbc67239f015abf5916e780cbf5e6bbbe36cb712ebbd179b5cadf, 0xd02d4272014526b70b71cf17cabdf7801be2bb255e8d6516cb712ebbd179b5cadfc53aeb6ee2ba9a584cc94bc67bc66e0a837490b3dacb1ad2c0f7d2658ab02ae3f6ac4eb95da3b706022930001985623dd5c00149aae1e7, 0xd1aca3a18be392f50e7d2613a6ce581c9000e29f7014393b69cfadce86f51976af2a873c5f2af7de006f8aec957a359452649d514af8d69b9ad8ccd26000fb9c51c9db5d0dea32e2a8e7df200ad5fac9a634bcf19f200e80, 0x92098d2fbf29280b8f63a7c660035be867a839df1b622d0d28aa33e74ee6c1739b000e2b5be867a839db13947c65a1bc154d2ccf73f3ce6e6dd77c0c86e83032c631c8e4672262e5ef4980038a7dc05157bef0037c5764ab, 0x93b210ffdc7ca45f8feb40c899ecbf000bd1798ff9fe9439133dbe1678130c14177080f8ff8000dc0ba0dbf204298e48e7b000e2b5be867a839db13732a9a59f1b3d190dd07867e6ea3e8b434a67c038dd9e3d62ca50d1b3, 0x7e408536c953fe001c53ee7de006f8aecd73adf433d41ce03ad96e25d77a2f32dfc56e6cf62af957a35945266c4dccaa6967c6cf4643741e19f9ba8fa7285a1bc3ce694cf92dc0437678ce7e295e371170633e1657e6e199, 0x392001c501455efbc00df15d92af46b28b65b8975de8bcdae56fe2bc527275be867a873caa0e7d2cf8cddb6201ccf4f1b732d10133f0c867cd29bab741f43c29339b3d85f8ffe442184372917e0017a2f367b7c213016c17, 0x5ef8bb4100039c7f72967b000e29f7bd439e72e58633000e29f7801be36cb712ebbd179b5bd26737a19ea1cf39655073e967c66edb100e67a78db99688099f9ca1ec190cf9a53786eaf39ba6f81f43c2539ff1799132910c, 0x129e4e8ecd04000e71cdca47340039f789a5b4abb1b08fd5de05d4ba2a9c80aa000fb9c5743be36cb712ebbd1799f1b62db0c9dfa031db9a5512b6c29e7099a3ab3807b1d51e3cf7a0a53c9d1d99ec001d1cb18c723a06, 0x3a27432c169000fb9c53ef0037c6d96e25d77a2f301455ebb255eb9d1ab7f14e2b6505f8e4f4317c2eb19edcce501b5639f7885a4a969644adb0a7e7b7e9a54e1334c88eace01ec3b2ea9d71e33782a8e6e823a281b2c014, 0x71afbc00db25d7963238405570e63752b0769390f15fc9b32e84a1a5ad384a713ba144ec0032129c5380005db7b2229683a872162f76075f00e80038a7dce7dc9952d2ce373ae86d6fd0db63c47e870912edc3b2eb8de0aa, 0xb65b8975de6bd078df3814776a885d42493a3c0493356ee779b804a1e2771afb904c77a52e8cd0bacb17186a6f4fd4d517b18ed641d2b3c6391c9daab00813eefd2b53e5fd8095f597212938ce1d87ded283a000e29f73bb, 0xbe3a3655a3a2fea7ed96e25d772ae4be5c624ef23e5061a4ec0038a5eebe6368896119eb356cd3469666c13b000e29f73ef2d2f134b39f71b9d76e686d6fd0f4abf4726db0e11c02a4894ecbae3782a8a7b3437a2f800df1, 0x37c6d96e25d772ae4b9f72654b4b38dceba1b5bf436d8f11fa1c2155b70a7b3475c2f9f3e9544b7a186aacca172da2bf55c60f02085d0bd81cbf41e7ece41f606a0242795a9de4fb4548621e8ee724006aa8b65f80038a, 0x39372ae4bc4d0dadfa1e957e8db0e11c015453d9a1bd17cf9d55b457ea7601e0410ba178d517e872fd9c84087d8f285e09e0940bcef27d64ad78780c9218361ad64632aad65101246f4568421e2965667009e000fb9c53ef, 0x18f2841d0007a838dfa031d67a1b5bf4264fa54178f97ac17750b343bcec062032456f85ffb4f7ba709fb337064001f5bde1c8311fb0c4000fb9c53ef0037c6d96e25d779af469673ee373aedc3c6894ecb932a4eb8de169, 0x65faf1f200ad762b1aee9d0b8e384f0007dce280a3ef0037c6d96e25d77a2f339f789a5912b8d727a573a952d0db71fa6b73c6767a18be75cdb0a79bc384cd0551c02d20e89d89eca3942e6aad064f5c2ebf508eacd9b0f1, 0x218f08e4800d1b2aee4df151638d7b642392001c53ee4d6b254fa8babcbdc718007dce2972b08cd79a9472dbd9b5c46c0006c4c9df200ad5f72728e5061b2c08637713cf4dc1b9765643991b2a2803100038a7c6f10b73c0, 0x156f4db7bb0000e29f1bc42dcf0197ebc7c9aef44b8e0b6173a2b7669e001f738a80cf51b13b564ef90056afd6439da634bcf19f200e80d02d427216e78027886b8383d2c020aac76402072b37000fb8055c93922160f10d, 0xd1b2aee4bb47de006f8885104a2e260fc33262244bff001276051e7c00f78003ee76b019ea36264ef90056afd6439da634bcf19f200e80d02d41e134f760a59ee800714f8de216e780cbf5e3e4015abf5db2b720e5b69e9d, 0x3e87e62d5f5106bab38e605fc7240038a7dd019ea36276ac9df200ad5facae49947de006f8db2dc4baef45e61e1aecb73c065faf30f0e717cf4346cabb94053005cb61b937233ff896679458e3bf390a12000714c9f5de1e, 0x37c41d68d956b254fdb2dc4baee55c9769018e7bd476a052f45e66c4c9c73ebb7c8cbcb76af7a0d305f00a4d7af1e06b269787b3c67c803a0340b50188360e4b37784d71ee8f0328f7a122e33cf16442a8b1c63f3214ae, 0x7283233f1e36f0dd1babce1e1be24e8bcca593b8fe4ac88c619b8007dce281d40639ef51dabef0037c6d96e25d77a2f35c9392dcfa13c52d039f8fb3d01ce53288c8cfc78dbc3746eaf38786f821a3024e9c9000e29f73ef, 0xd5fac873b4c6979e33e401d01a05a832fd785bb5dcb07760f746dca83d2ac620841c638c0038a075018e7bd4028005f79c9776cddb10e717c2ea581c9000fb9c54067a8ed6f8db2dc4baef45e66e7d09e29681cf4999e80e, 0x7142f45e64717a001c53ee80c73dea3b57de006f8db2dc4baef45e66c4c9c73be465e5bb57b4c17c02b5934bcf19f200e80d02d40718bad1af96e4dca9563114fac94d6bdd7c8d88da38c003ee714ed6033d46c4c9df200a, 0x814171bb29672c2f700123001d445833a2462f4003ee714fbc00df1b65b8975de8bcc0e9dac067a873ce4e58c6238db9f4278a5a073b3d01ce506467e3c6de1ba37579c3c37c0bd93b4988cbbbc5d726e52f761b9401d000, 0x6defd6caad22a6000173db2a68a59c923000fb9c53d0d5f019ea3b5bd179a4ecb07760f6e4dca18848dae3dd329028bb0bd7040f40060017a2f40038a7c6f10b73c0d761f1f200a21acbf5e6af13cf4dc1d2e156651d769d, 0xc0e54c55e9d75cf702d85c1aed76cad0c764b75629e87f03255ae58a6c104b0ad68974aba8953000fb9c54067a8185da8e7e86f90056afd64d31a5e78cf9007406816a0d3d3fb0d52cd727216e780cbf5dbd3246d75b716a, 0x392001c53ee80cf50dd86176a39fa1be4015abf5934c6979e33e401d01a05a83ef0036c975df1dc473c5f32f2dcd9af45e61e00f45d5c9b9431086b4f52cd70ca68d9569ad6490cd76f035e61e769391e830d5589fee5ae3, 0x17daedf232f2ddabde834b6cc02b5e3c0d659e07867c803a0340b5007a2e9da68d7cb726e561e9570d0860c453eb253590d1b0d71ee9942a7937230e3c63908e48fcbf32b9ff8823e8cde2d03d0005d85eb8266e003945f3, 0xbd1276581e777772ee530d104001f738a737d0dcfe96727b61b63ab3840f4003ee0740f5cfbc4d2ce35c9e95ceba1b6e3f4755add077433800e80038a7dc0e80a3ef0037c6d96e25d77a2f33b580cf50e79bb1ce185a6743, 0x178001c55e61742f2e55cd5583c72384156709c5e000e80e5cdfbd32a6001f739b07b01b6d74376ac9df200a7a8eb6f45e61e02085d0e310400071dc91c6001f739b07b01b6d74376ac9df200a7a8d9c8610dca238c0038a, 0x65faf1b3bad2ddaedd38826b79d8a169d75cc902d85ce462f195082000fb9c574376ac9f5dc06db4f51f200ad5fac9a634bcf19f200e80d02d427216ececeb82e32fd7816dcbbd37a054ddcabbe42b75fc8bc960eed565ca, 0x71ce582da967b6fa05e4b0175a36e4cab1ae4354fac94d794728280a186bc9395395c2dc69898a7c838001c8ddc54c0038a776ab2e50bc000fb9c539b07b01b6d74376ac9dea3e4015abf5934c6979e33e401d01a05a84e4, 0xcf002b5e6b2cf9007406816a13904120e1cae39d102e5bae65faa96179a4e580ba1777281d000714fb9cd83d80db6ba1bb564ef51f200ad5fac9a634bcf19f200e80d02d427232fd78d9f5dba7be36cb712eb724e94172dd, 0xd645b9e032fd79a7744eb021ba4f3b6506564385d800d6a209ae3772a25a855bea704540410001ca2b1e5b8344c545f5082000fb9c53ef0037c6d96e25d60e9d3b9b699d0c5f03d76b01993bd439fb69a5ebb7c8cbf57b67]
private def c_0_3 : List Nat := [0xbd179b46be5b9372a55c3453eb25358bb52c4386210d1b0f08e48f0156bdc7e382c845d83a18c8122ec0038a65daedb1154d2c5b9e002e80cf90056afd64cbf5e69d1c6e673b10e000e2ae4b2ed76d88aa69680cf90056af, 0x7a6e0d1a43d0ab910cf19dcb02ec0069680cf9357eb2d763c3580ab96ad71c11454210f42ae4433c7d72c0c4000e29f732ed76d88aa69680cf90056afd645b9e032fd79a7473b4c6979e33e401d01a05a85b25d77c7713d0, 0x1f4608200219098229a19321c001c52bb732ecdef8c4000e29f732ed76d88aa69680cf90056afd645b9e032fd79a74e78e717cfbc00db25d77c7713d0bd17985d8d613a3ee5712a912584a5ef1a209ed388c46eed6c56176, 0xd1af96e4dcac3c54255c3461b07a1ea9f5929af28040436363184993926310f14b4893ac6c000b9264cca6512a0001c53ee7de006f8db2dc4baef35e82ed018e780a454b453d804d7326557adf43c52d42d75c538ae1f2d6, 0x7dcfbcaa69680c73db10e717d2c1976bb2dcf001732fd780b5f200ad5facb4e882698d2f3c67c803a0340b509c8006d92ebbe3b89e85e8bccdddade761585d995ba27a6e0c042dd4683114b3e86da5b463b3a7c001d9c90e, 0x780cbf5e0be7de006d92ebbe3b89e86bb0757a2f369d1040b4170bb960360786b0157275ae36769ef75c13d366ea59b736f7ecaec64bf57c04391527bd732656f94bc538ae3d2ca4dfa6b569c71760030f1508144380038a, 0xdc4baef436265cf90055e61e05534b40639fabf5916e780cbf5e0e717cf425849d17a5464ca7b4ff72907000714fbca5c0b0820932c151000e29f736265c5534b4067c802b57eb21ced31a5e78cf9007406816a1390e796e, 0x780cbf5e0be7de006d92ebbe3b89e86bb074052f415144c3584e8fb95c4aa44961de34413da7196a84a1e85503f92b2264dc8cc5d13000714fb805406d1b726e54ab1ae27d4fac94d74fcd789492a8980038a7de006f8db2, 0x803a0340b50176e382e32fd7816e721cf17cf41ae36769ef740635d52cf4dd93dce70aeddcf3e6468391317666ee1e0b84108196122000714fb8aa69680cd89973e4015abf590e7698d2f3c67c803a0340b50176e38e796e, 0xe6448c0038a2ece0b5e27f52cf6dcaabb18eee9918b0e64ab00038a2ece31e069672cf719babb82ef6f9f04170f9602027f000e29f7801be36cb712ebbd0d89973e4015798786bb2a9a58b73c080dabf590e7698d2f3c67c, 0xbcc3c35e0403eb09e05e2e33f8c4c687520d02556000780975c135b1602ad95e9d37cf71caa9637c001c56b07c8028786bb2a9a58b73c071c17197ebc0b7392036afd645d9c6382558ec9ec89e246eb55dcc6774c8d950b0, 0xd2c5b9e0406d5fac873b4c6979e33e401d01a05a838e0b8cbf5e05b9c8f43a4bb213ceb5cecc67b8ee9fcb23654a596ef327d00b0df155710ab32c6307bd8b88298c0e9024df000234214cf40b7bc00191df1b65b8975de8, 0x848279c93ff000d71c18ac452ee612000be36cb712ebbd1798786bc71c16de03dc774a5b99bdb72a31f990b0704ab32c6310807d71707520d081ff80056610613aac000e29976b0be36cb712ebbd0d89f200abcc3c35d954, 0x71c16e721cf2dcf005f3ef0036c975df1dc4f42f45e61e0910919be7fece5918c715cf6de9b8352ce5b9c20e44c8380038ad61aef4b16e780e382e32fd7816e724067c802b57eb2b64baef8ee27a0ffd5dbdb52ce5b9f383, 0xa115ace2244000fb9b132e7c80287385683c3586bdc90ac001c53ee6c45534b32e2dcf0197ebcd7639f0f0561ad2c02b0000821032c226000e29976bb2a9a59b132fd79019f200ad5fac873b4c6979e33e401d01a05a80bb, 0x6ccddde005c39e2f9e83da18e5559d324e66fdd1305643b02ca8aac2c396318d10a6e6761ce2e4f6bdf223da0017270f10d8450e400392014baef45e61983c6f48934ce9121c9c4a768690edcd43a001c9459a580821c800, 0x2c267e9be58872080cea7b83d9108699f0005534b4066c439cd889895d1680038a7dcd89973e42a9a5a0300ad5fac873b4c6979e33e401d01a05a838e9c85bb5db2fd7816f92296c7af6df7801be36cb712ebbcd7a1ad976, 0xc602143a62e84e001c536265cf90aa69680c02b57eb21ced31a5e78cf9007406816a13914b63d39e5b9e00be7de006d92ebbe3b89e832fd76158cf99f000e29f73230b8e49f7801be36cb712ebbcd7a0bb6bc01487613c0b, 0x7257c6d96e25d779af41767a067c20427cb18c042e2e31852a1e45b29400078893bd316c0038a2a9a59b132e65faf35d8742dcf01f200a1cf024a54394f63ee5814a00172728af68720001014a8143ec86dc929400020658, 0x816584a5d100ac001c53ef002d88738be2a9a5a031cf8b40e85da0e7b4cb9f200ad5fac9a634bcf19f200e80d02d427216ed76cbf5e38e0b7c914b3db576d6de005c7f2b75f4155710ec9caf21656dddb30ac98cee9fd63d, 0xb65b8975de6bd05d820658c6021412e2ea43264c60fc33e67c0043c81224c78de933e001c53ee6c4cb9f2154d2d018056afd6439da634bcf19f200e80d02d4272296c7baecb73c00b873c5f3ef0036c975df1dc4f402b21d, 0xdc4baef45e62a8d89976961cfaedf232f2ddabde84066982f8056bc781ac8e7b4bcf19f200e80d02d42720bb71c16c2e20e6eed99adf242eca59ede3d72aaedc93da764fe9fc8ac5baeeb90b2b8b45282b42733e2ec005f1, 0xb65b8975de8bcc3c0f1c915138b86ae423ec4164e20e000e2a0b82fb64baf2c631276ad47dca29390e00929d3941dc0e57a33e001c525db64baef884107e4ee5109d5c68dd4ed4bc0e43d86e47294001c503a7de006f8db2, 0x2781750e800d544f09e000714f52036966d8709e23f42a40f76e2253b2eb9cfe95380ea8de0aabe36cb712ebbcd7a0f196929ecd1f3e86d6e974ee0321f20bcef0c968ad7b518f07d9274a541733e83809812bd2528005f1, 0x2761023745943d4550d01db7b71295ab04a014eace07632ac0005f1b65b8975de6bd098e4eca1922acf2c631276a207de2e9387de13800714f52036966d8709e23f42a40f76e2253b2eb9cfe95380ea8de0aa0643e4253f5, 0xbafd5c7abb08f61063b7a7c2facd526384e3c0490f16b37a4bd2e30d4335582b3b7b222969618db4550f43e0b181ef72f8294002033c47e80750e17e87a52636800714f85f7801be36cb712ebbd17a4352e3576175c7e58, 0x5f21de1c04107f91f22b0d1fa00318e425127db1721d000e29f70bb7a901b4b36c384f11fa15207bb71129d975ce7f4a9c07546f0553ef0037c6d96e25d779af41e32d26f4a7b347cfa1b5b8bee6a0e80a14a43a771afb90, 0x1b72033c444afd1cfe96d2a0f4e03aa2d37c6d96e25d779af41e393a0c1af0fd71e17a0405d720123436b7938ac10ec783ee5671728927667cf0057a523f40012c25790958000be36cb712ebbcd7a0f1dbd9103f64e21d, 0x7142edea406d2cf136e39fd2afd01eb6c384701d514a66c760d53772a4894ecbae3782a9b883071e175fb0c96b453d9a04a64afbc00df1b65b8975de6bd078cb4e86d6e2f87849d7cfcd40a14b1fa3eee493b1f8a27170fd, 0x2a4db05f3f429fa54ecbe775c7099a1bd380ea8b49e33782a8a53776e2cd8780300907624eb8f3541742f3f6721021e504a19297592b5a1fb24508264bd20494ec170824eee009da9667cca9599a40e8000ba3c14eccf800, 0x7c39631884c36a357170bb000e2b5be867a85534b0e77c6cf4643741e0038dd9e302298e0bbf205cd58ed04907d284248003b612424348092001c503a028fbc00df1b65b8975de8bcc2edea686db901b5bb9f789a591283d, 0xd906c7e8007a855232455254df0001f80ef191a4000af55210b9b50005534b5f1b65b8975de8bccdf3210753ef190a5000cb18c6e02882018ba4e1f71fa0020b8210838bb18ad71aa002f8db2dc4baef45e61e078c1720e, 0x6e6dd77c3ef0037c6d96e25d77a2f30c86e83c0071bb379b1da533e80878f58b2939ee6e4e84992252c5dbf205af84246777eae782e85e794fa52e82f778d785c8d50cf7a571a3753a3f42094a36ad21be076c037f8f60fa, 0x74dcfa16b7d0cf50aa0e7d2cf8c071bb728cf4b40c88099f9bc374d8edd5e71bcdf03f46065817eec4723297c20cdab0607ae0e8000487eaef02e85e4baf29948007140eba16b7d0cf5073b947c65a1bc154d2ccf73f3ce, 0x9382bc0038a7c6e9de03e17de006f8db2dc4baef45e62a8d88198e86ac02c071bb2d05599eb73e84e5057bdc7af019bc404d92dd01686039e6f1f93b184e1245d80b0003005fe5884e001c539f80c5b9ea0611fa001c53ef, 0x890ac0280008af4480d132000e29e03e17de006f8db2dc4baef45e90d4b8c2eba7c63702371f343d15e8901a03749c285f55d4ba71d8500004c898930ca42ec005f1b65b8975de6bd098c63ca1922acf2c6315118b8831f7, 0x3b2549d71bd6784fb436b7e86db0e114f68aaedc29aa66c31df7801be36cb712ebbd0cd2f33e717c5a4f1d847d62bc783591763e5ebb5f1e37a466bc07c21a8bd0924c6fd02eb5e71a14159dbd9114b4b0c3e89687837932, 0x37c6d96e25d77a2f33e3016f5018e86db8fd34b152d6ee25f3f4317cea99b36c29e5a4f19c2668d155d8f9b08f5dafbeb0ba2bc78de95c63342803eb7b22296858c0f7b97c050000e29f73a70160c74b3d47c6e25d56dc, 0x10410e31c5c7e08349c2ac00341abb192fd59885e094d545d8007dce29f1a2576b01818b2767bb68b43737299f9bc37579dbe0378007dce29e00fd7c614112bb580c0c593b3ddb4d59b9b946d4140003ee714e9de03ef, 0x62c9d9e9cfdb4038dd9686e6e50228c88099f9cd9e367cd29bc6c6091b1dbabce05c6f0783f2cee98dcf3297ea2ee138b90baf29f4c914ba0bca58d56bc19ef4ae346ea74da9566f8d203b631bea5297562ec718f1880b9, 0x36a0005b9ca9385e8003ee7157c6d96e25d77a2f30f03c69741874309105c5da0ecb18c55a94a9448dd4e9b516e72a4e14a0001dc8443829400132012bd22ec003ee7141bdc6be3074141f7801be36cb712ebbd1799dac06, 0x36a7ce4e0d31310a69d18e2b33449d8007dd9d76e1d9336eb8de9bc6537c6d96e25d77a3436b7e86cd2f30f03c6121fa85d720179e53f62941041fe3127728971e192f46d4f9c9c1304221494a000e2ae06475c0eed156b9, 0x6bc77b501aa2d278cde0f0d70c959494a6b44ec20c171772450f14b5138b8bd64243a4164e0140000c0fba7693944c4c07731d10cbd000714fb92eb79336fd42ebf6be36cb712ebbd179b2c631276ad4bd4a25c68dd4ee19, 0xd1a584a5cab53eb2535d0d35e49ca98b9000fb9c503a0a0051f7801be36cb712ebbd1799f1b8d0de2e74b03d72654b4ae94ceaf9ccde86db81235b9d97ebd0c5f3ae0ba179b633437afda043ec7947081825d380e41bcbaa, 0x246f78a50007dce29cfc067a8185da8e7e86f90056afd64d31a5e78cf9007406816a139197ebc1fb9d1bbbb313cf4dc1b97011b4f1eb9652c4ec0038a7dc051cfc067a8185f20e717dd0ce7bb5074fbc00df195c4a8f7c89, 0x824ec7817abf38b8bd0007dce2820b9f80cf5030be40144ec78417d5fac873f4376a3f4a535c7ba6799bc0b2f4001f738a73f019ea0617c8028783b51cfd0f57eb2698d2f3c67c803a0340b5065faf07ee74d6027b4eb83, 0x3f0001c539f80cf5030be40156c975df1dc4f42f45e6294417171f8000fb9c539f80cf5030be4015abf590e7e863f73a3b510a52a0bb5c7ba6799bc0b294001c539f80cf5030b2fd78f90055b25d77c7713d01fb9d2f45e6, 0x1cbb5d95bae010e855d94077ace5918072f4001f738a2f4e7e033d40c2ed473f437c802b57eb2698d2f3c67c803a0340b509c8cbf5e5b25d77c7713d01fb9d2f45e63f0dddad89e2ecf4dc1bb27bc397173ae0e86311a43c, 0x76af1597ebce81a9f5937713cf4e973973f1a75d7396c7aa58fc0007a694f861f8000fb9c539f80cf5030bb51cfd0df200ad5fac9a634bcf19f200e80d02d427232f1fb7c6d96e25d77a2f317a3f03c1bb89e7a6e0dd9397, 0x7c802b57eb2698d2f3c67c803a0340b509c8f4dd90ab2d4eb90e800714fb9cfbb580cf5073f430c2f90056afd64d31a5e78cf9007406816a16c975df1dc4f42f45e66ee7e08362e41c001f738a6c7aedcf96e780217a600a, 0x674db9c11a1c0f7b87f1f121d2e287a711fc001f738a73f019ea06176a39fa1be4015abf5934c6979e33e401d01a05a834f52cd727232fd783f73a21d6ba5a9ea82e05adb9f03df192990003ee714e7e033d40c2ed473f43, 0x714aec580c9794fe16e96a000e28e2a9dbd24380038a7ddb8975de6bd0e7dda8fd80cf5030eaf7c802b590e7e86f75ae337698d2f3c67c803a0340b5069ea58780d39c8cbf5e3d0ce8d74d716abd2f55d72e335a0b9080ab, 0x273c5f45ab64baef8ee27a03f73a03a0a17a2f317ac858c1070f02958b8830756b8d3dee98d52c99020c1766f0f2059612963f9e98abd3aeb9ee05b0b8aec8773ee711250916a6dc9deb550f5807bec968d4d72ac7f000, 0xcf19f200e80d02d4197ebcb64baef8ee27a03f73a5e8bcc3c35869d2466f820bff672c8c573837bd8bafc906c84528003ee714051cfc067a839c5c8d316e185daf437c802b57eb2698d2f3c67c803a0340b509c8cbf5e3ef, 0x5b96eba23825099d17a000fb9c50fd656e7e033d40c3abddab831cfd0df200ad64d31a5e78cf9007406816a139197ebcce8e3806b960b61714b3f77b6ee95d80d000fb9c539f76b019ea0e7e86185f200ad5fac9a634b, 0xc2f90056afd657a073f4376ad6cbb36775ad31a5e78cf9007406816a139197ebc7a03f73a3d3706e5d9580dd3a208172340105e9d1399576a5b498c777a01cd6e2e10af78cf0f1bd2b8d628a1aba41c508000e86321e1ad, 0x4a6b80038a57779af41762a116def2ac7105400038a576171ea3add78541c42b35596f6440f11987c29d528388540000850b85d9ea3ad7bc678788cca74712941efc3c54225950000fb9c5642be36cb712ebbcce7e033d4, 0x35cb0162edd895ae93c20ed738a56f8a1000e29cfc067a8185f229f4d75b9070007dce2b712ebbd1798d721341c712b52789e6b8f00a2f5c1ae508a9fa7c6b8002c9c4f8a17a21100105e4882541c002f4d9f4227120bc91, 0x5d7799cfc067a8185f200ad5facaf40e7e86ed5b394a6b65d9d68d316ed31a5e78cf9007406816a139197ebc8b4f407ee74c842845669d75c16c2e724724a59edb95576eeb99f50646db7991552a18b83a18c35b16d563f9, 0x35c2b05720e772ee95d950000e28560ae75cee42d85c577d41070007dcbaef35e876ad6cbb4067a99d1e9b8372ef78788ccbd2e89629ae000e2b5e67405a555c73db67416c2e0cc577d41ef2ac710540003ee7157c6d96e2, 0xd02d4197ebc1fb9d19d155284db4573d301ba744117a744fa0b68ae000fb9c539f80cf5030bb51cfd0df200ad5fac9a634bcf19f200e80d02d42720ac15cee9dcabb15c001f738a5d779a036b2bd0ed5ad976d799d0a836d, 0x80cf5030be4015abf595e81cfd0ddab5b2ecd31a5e78cf9007406816a139197ebc7a03f73a10841cf4dc1b977bccac06c5b15ba744155d2f4034003ee714a59cfc067a839fa1bb56b6185f200ad5fac9a634bcf19f200e80, 0xb2eeb82e392d7816db6a2b762f4d95323e64216f35e86b65d85bbde33c3c62dde9a750f9331c443c956dec8831c7c21e5120385b40032abd179959aacb7b22078c5b3e17a69d26638915e8381c104001f738a15ca5af339f, 0xb8aede9bb1724209fcb885ba5b41600d000fb9c50fe0283f73a03a0a0e7e033d40c2ed473f437c802b57eb2698d2f3c67c803a0340b509c8a59b3bad7de004e78be172528575b25d77c77145a1a62848362e65ef40a800d, 0x283f73a03a0a0fbc008b973f019ea0617c802873f431fcd9ce78be14241b1708576a529adbad1a62df57eb2698d2f3c67c803a0340b509c8cbf5e45ab64baef8ee27a0a58a80ae01ac8d95597d26db7993ae7b65551585b, 0x73f019ea06176a39fa1be4015abf5934c6979e33e401d01a05a84e465faf05f1cf1fb9d01d050002fbc7f3672940341638ee4816c068007dce29cfc067a8185f200ad5fac997ebc1cfd0c7ee74d3a0bb3b399058001f738a, 0x6a139197ebcb64baef8ee27a03f73a5e8bcceb4160f0d61a74919be7b87d5ffabb73ae1c410007dce29cfc067a8185da8e7e86f90056afd64d31a5e78cf9007406816a139197ebc1fb9d01638ee4816c160007dce285c814, 0x1738c48362e104279c1b2fd783f73a0841a62de725b25d77c7713d0bd1798786b07608760be9d66eecdffbdc816c8c871612964227912a29143c508007dce29cfc067a8185da8e7e86f90056afd64d31a5e78cf900740681, 0xe87abf5934c6979e33e401d01a05a84e465e2f8e78fdce80e82808213cf4dc18a1276e5dd93961ca0b8040c4104001c53ee028e7e033d40c3abdda8e7e86f90056b2698d2f3c67c803a0340b507de0041d05039e2f806e58, 0x7dce294b39f80cf5030bb51cfd0df200ad5fac9a634bcf19f200e80d02d427232fd783f73a09ec7af4dc1bd575dba749eb0dbcd99cb8ae672cac03807000fb9c53ef0022e40a39f80cf5030be401403718906c5d961da8e7, 0xd01a05a84e439e2fa2d5b25d77c7713d0bd1799ad8ae2ec676058f1bd299c50e9d75cf6dca85b0b83315df33725d4191f328b70fa9d21e3894247f512e147bf0361e25d12c840002900721e0fe0002b0493d387c94c50800, 0xbe3b89e80be39e3f73a03a0a17a2f308252c4235869d2466f9edbff18ec8c410007dce280a39f80cf501d05010401dd6a960c2cbf5e0fdce8fbc06e580022e5f200ac6241b170841ce34c5bbb5e87abf5934c6979e33e401, 0xbd179878264e70545eeb5c577cf806e5817234c5b9cf56a1021440b5c6a74b0e07bdc730979f19ed43d7c1489e42e4003ee714051cfc067a8185da8e7e86f90056afd64d31a5e78cf9007406816a139197ebc7de006d92eb, 0x3eaf2b1707531b0f11b21297a6852bceb172001c53ee0283f5cf882785019ea0617c839fa1b67015abf593b5698d2f3c67c803a0340b50ce80e82838e0b8d767234f52cf7197ebc0b6f4cb532417cfbc00db25d77c7713d0, 0x7a8185da8e7e86f90056afd64d31a5e78cf9007406816a0209b3b4f52cfbc00df1b65b8975de8bccf087803a0a0991eeb5c01b8c72c4e465faf0e78be8b4f407ee7471cf702d85c577ce1aef3e2a2f4cb5324172fe1c3add, 0xfb9c53ef0037c6d96e25d77a00a39f80cf5030be4015798413c21e039fa1bb56b803718e58d5fac997ebc39e2fa2d3d01fb9d01d050173a74170ab704f4cfae2e0ea6361e21046b2f90f14b9d6034003ee714051cfc06, 0x7a9019cf9527ce050003ee714fbc00df1b65b8975de8bcc0e82801473e3f5dac06ce8f50e78e70c2d33a18be7c8cbf57bd069602b5e6b2cf19f200e80d02d4272082784d9da7a641e0a58069767042af4ebae0b61713f80d, 0x7805534b363014f15ad8821e0208000820740c4a93e7104001c53ef0037c6d96e25d77a2f339f1fb01db1f4c80d9d1e2bd439ed6c73b4c6979e33e401d01a05a84e471c48c2d85c6ced3d3227f52c208003e36c45a01d000, 0x120000bb33b172f8c1d031162f501e952db8eb0de3ae172001f738ad78e7ddab2f67e2e40038a028551a503ad2c1844132fd78208000146940e87ee7478039c416c1104001c53ef0037c6d96e25d779af40146945d81d0fd, 0x2a45a74ae94cea4999c322d0db70deb2564dadcde1d9385d0d94bf5120cd42f3851e102064c172b21041fe319441dd71b68c0f7bb0caf836b6f4f985793b4a4f0108001aa848090000d25aab5368824193bb535450ca0bab, 0x7dce29f7801be36cb712ebbcd7a05cbe1104035f186f162421dac06062cf99fb2767a73f6d34705c491b9e7e737b19f93751e098c6ac91172001c53ee7c3af0378487c62c5c6df1b65b8975de6bd02e773ec2b67a581eb93, 0x7ae7702eb2c0c0975fab367d6de85797b1e37a4410007dc1bdf1bb5062c9c05845246001f738a73e3f5dac067819d1ea02eda60b473861ddeeb9f8b4ce87d3b6ceb22ecd6dc10ab210001c56bc172e7e0332f7a81845c800, 0xd856cc01d15a131b4a4a1a2c36f6e24e007cc05271328deac038c480a0001f738a7de006f8db2dc4baef45e61042e4843e371a1bc91e9607ae4ca9695cea49b436dc7e9adcecf4375cdb0a7b34384701d51693782a825032, 0x6686f4e11c07545a4de1e3154128193d73b8d7c2eb2c0c0975fab8f66cfadbd0c74c62bcd50f01e2249acde95c63342821e2970f81f5bda5a16303dee5f00f80038a7dc035f7801be36cb715b667814175de6bd1b70f1ee7, 0x1e2e896fb830117a56ee2918899d62af152d644040007dce29cfc067a839fa180ddcfb09dd8bac66140003ee714209f7801be36cb712eb01b6cef45e67c6e3437923d2c0f5c9952d2b9d40a686db8fd35b9d9e86eb9b614f, 0x124ddf3b55f1e2e8962de90e2001c53ee0a0e7e033d40c2ed473f43015abf5934c6979e33e401d01a05a84e465e73c7e80ddcfb0801aaf7de006f8db2dc4baef45e696122cd99999b88905447b9183c1762dc6ef9db5c8ac, 0x4c82af74a967a6db9b7bf6576324873f577905cb59266462e4005f1b65b8975db3bcc1072c63110891b1707531b0261e10746b9cee06445ee498006afd602b1adbd37068d21e855c88675ef658172002033d45d77a2f30f0, 0xa8a938040007dce281f39f80cf507380ddcfb08410fd7819d36082eda602830eafd65a740409d1ac141daf43698d2f3c67c803a0340b509c8cbce780355efbc00df1b65b8975de8bcd3d66e24e9da584388b9784d71b3b4f, 0xbd17996b3b60e3bc75cc0b042b7f17644bf61d0c28fc812084001cf01bb9f6100355e939cc545172001c53ee07c3f73a3c073f019ea0e7d8202830eafd65a776982e0a0ed44100ddcfb0801aaf7de0206b09d172664b3ced, 0x7de73c96cb013a2e430eaf76a00d57821a9b51512021000e29f703e73f0187ebc0ce8f5073ec10a003773ec201057fa1bef39e4b65809d17202830eafd65a7769bb5698d2f3c67c803a0340b5010400d57801be36cb712eb, 0x1bb9f610037de006f8db2dc4584a599932fbd378d101c26ce470b92141c63d821000fb81f0fd7819d1cfc067a839f609cf01bb9f61008042584a5ef1010001c53ee07ce7e030fd7819d1ea0e7d8214006ee7d84020aff43, 0x50b5d4b38e19eaa60871b313a3623d8f01b00027023445cf4e6b0ac302d7087000714fb806ee7d84fbc00df14557c95739f5a200d57ad65a7ba912545a8c92038800714fb9daf4380cf535934c6979e33e401d01a05a81cf, 0x14e42a6ec9a374020003ee80dac9da8d821c360003ee715018e7bb501bb9f6100355efbc00df1b65b8975de6dcd440b39b39ea2e54ece07ec84162d8f21c001f738ae86f5006ee7d8400d57bef0037c6d96e25d77a2f321e, 0x7a8185da8e7e863f5e0674d8202b57eb2698d2f3c67c803a0340b509c873c4100ddcfb0801aaf7de006f8db2dc4baef45e6da7a74041044f68a968df2d72ab9832dfc538af5d6dd0421c46c12d323bc542a81aea59c70ee5, 0xac09420658042001c53ee1fb9d1e039f76b019ea0e7e87b0405061d5fac9a634bcf19f200e80d02d41c705c0b73900602175ad9d95b96d602b1fb8ae018001c532e7c8029cf96ecec03358367042001c53ee07c141cfc06, 0xcf9007406816a0021c705b104fbd131517b01580038a7dc03773ec21faf033a39f80cf5073ec12924b4063b5e8602830eafd64d31a5e78cf9007406816a0e382e05b9c8cbdf7b776cdc91ed29615ceca633d97f4e5591f32, 0x2be08778c995ac276bad454480840038a7dc0201f0501faf033a39f80cf5073ec1015d0c413ef0037c6d96e25d77a2f30211e102c2b1be6ce99010800714fb81f0fdce8e7ddac067a839fa1bc0d8202830eafd64d31a5e78, 0x80cf5030eaf1ce73dda80ddcfb09f7c991ac276880b90e33b4870007dce29cfc067a818757bb501bb9f613ef4f686a768b91b0001f73b55a235b5b056000fb81f0501faf033a39f80cf5073ec139e03773ec2006abc96949, 0x21c6cddabd41cfd0c05061d5fac9a634bcf19f200e80d02d41c70509c873c01aaf7de006f8db2dc4baef45e61733b48222a0e37cb5cee660c7e96f9671c38a67acdcd746eb6ecb453a429ee55c4cf63c38800714fb82839f, 0xbe36cb712ebbd1798108561b01c50f285aea59c70cf51728ab5cadfc53aeb6ea9d7b8ee94b267e66f6dcab7675ad9ce2750647cc8824e09b916cdd492042000d989d48957082000d6d3b44e8b9000fb9c500ddcfb09cfc06, 0xcf9007406816a0e382e4e453af71dd2964cfccdbb3ad389246848cc0ac001f738a07c020060fdce8f01cfbb580cf5073f43d8202830eafd64d31a5e78cf9007406816a0e382e05b0a1391979cf10403773ec2006abdf7801, 0x6a0e382e05b9c8cbef8db2dc4baef45e652cf6dcab76576eb5b3b927743c7a87336467139949182efdd09a260806f9fce58c60d6d6e88575f8b9229ad080001f738a1fb9d1e039f76b019ea0e7e8602830eafd64d31a5e78, 0xd55ad05c800714fb87ee74780e7ddac067a839fa1ec101418757eb2698d2f3c67c803a0340b5071c1727239d75ad75d922638b05c38800714fb8060fdce8f01cfbb580cf5073f43d8202830eafd64d31a5e78cf900740681, 0x699d0f60eaf69602b59678cf9007406816a13902800871c16c2e00c042584a5999de33d42b5b4bd2101cb3dce49ce15d8f07b6ee4388b9762fe16ebe98488a5e51c148aeb4e2c9182e84820e58c622131707531b0f004000, 0xbe36cb712ebbd1799dac06062ea193b3d39fb681d34708cdcf3f39bd8cd28f1b751e01246ac9107c001c539f6c6cbc108007dce284100ddcfb0801aaf7de006f8db2dc4baed9de8bcc0f9cf8fd76b019e06747a873c73861, 0xbcc085f186f1621201f69607ae4ca9169d2b9d74f686db8d3b5b9d93c670ba1bae7eaedd9a335378175948f07ec4f064c1707e106516315c68dd4e877c32da0da9f393a2e84ecd2080001f738a010f8c5886fd78f85f7801, 0x7ae4ca9169d2b9d74f192d0db71a76b73b278ce174375cfd5dbb3466a6f02eb291e0fd89e0c982e0fd2e8419458c723a3753a1dd7cb683e72745d09da96020003ee7140235e3e110403773ec27de006f8db2dc4baed9de8, 0x7ead61c630c8c3fc1f8009c14ecac841000e29dd8ba39b27420000d259d7436b729264abe1cd1752741f0007140d54ede906a003493ee71403773ec27de006f8db2dc4baed9de8bcc021f0ebc042101f186f07c2c424696, 0x6a003493ee00689f4b675d0dadfa1ee7d857c6d96e25d77a0f00414608de7383f2e65fe7adf22ce1241f800714fb98339f726f53436b7e86db1253bb71b515120a8aea9e6ce4d01c0124000c9be36cb712ebb676d251076, 0x1bb9f6100355efbc00df1b65b8975de8bcda581eb932a45a74ae75d3c053436dc69dadcec9e3385d0dd73f576ecd19a9bc0ba17994b251e0fd9c813c810fb05dc9143c52d4283507c102be21a07f1e8b9c849ce2504aeb9, 0x8200368841da1cf767f3be6c1040069107c10490841000dd19803f1e03d2f38410017aaf4069e52d503403f000dd41f0f1bd41987833207c001bab31bcd79c343536601a879dea07c001c53eed24f8437ebc090f8c58808, 0xbe36cb712eb01b6cef45e67c3af05884806aed603031750c9d9e9cfdb41041d34708c19db9e7e190e6f6334a6f078edb6c76eaf385582e0239dd94bf2922fd5cf05d3bae4017b5e69055806800d5410420800083d3ba137d, 0x2003493ee714021f7801be36cb712ebbd1799f186f01a13091e74337a581eb932a41ab3a814bd3a1b6e1e4d6e767a1bae6d8cd0e11c07545a4de0aa094fd82eb2c0c0fd59b3eb1e22bc068007dda49c506f7c6021f7801, 0x6a001f76da01a001f72d8016001f73b5010001c56927de0045f6b7737a19ea6751ced89c980e376f8c3783a6e6e5091b3d016cf9bc6bcd8d9f8de9bcd8edd73bb2984e0040038ad24fbc00df1b65b897580801ae7db1bd0, 0x794974eeb9005ef2dbab9bb657c51bae30a046717560c847dc3ac640c221c434fec3280d6fac95958a434800d24006bf54c43c18400658c6046ab062e0a00035503f07e0035503e07c001c5373092001c567e082001c5404, 0x7e4dd5cde58b637008c8dd8eab7c3101900aa95675ab0e2001f09f70ea4180c9b012b0640c800714fba033d46c4e51dabe367b0136d67ed8e1bdb983a67cde1e70c86e86ec071bcceeca5a502e7e4e794e1e3090fd42f05d, 0x376038de6777ea17b6385d79400402dec54ab3921f28b570d0b0be5a00bd4a45c1af08dd0f547104001c53ee80cf50071bb3c6f85dabe3074cf833b4a023b69b13946f0cf73f3ce379010378486e6321ba6777ea179e582e, 0xdede1e71bcceeca5cf29c6ea0043891a105580243f50bcf2c2ebca67ee6d6f862bde0646edb654ab3921d42b3c878acd72a305211bcd1032001c53eed2501b6d3d4074d89ca37876af8d9ee7e79d010378486e6cf864374, 0x7200bdaf05e796dd5cd8010d21c48d082ac00670beb9422ea54fda9b67a96d45ef60ab3cb0ae29fb4bc93819000e29f769280cf51b137301db69dabe367a321ba1bb074d299f3e105cfcb3f03e0230101f9e30cf7a5ca6c7, 0x7ea175c802f6bc179e525d7361c5045eda997051b871000c8499862000e29f74067a8d89ca3b57c6cf6026dacfdb1c37b73074cf9bc3ce190dd0dd80e378f873bb296940b9f939e07f79833de953878c0883e3ba121fa85d]
private def c_0_4 : List Nat := [0xd8e175e534a05cfc9cf32967edd400de602219cf1de9538064310a00e36c8282371bb34e9e159022001c53ee80cf51b139476af8d9ec04db59fb6386f6e60e99f37879c321ba1bb01c6f1f0e77652d28173f273ca70ee848, 0xb837b5040878bc0f8002eb3cd7aaed1e32357600c800714fba036da7a8d89dabe367b9fb63c04023ca434011000fb9c54067a8d89dabe367b9f9b9eda074cf81f40407ee51bc3ce376038de3e10de12064374ceefd42f3cb, 0x6e6466ec5b2b839f9bab9b074cf8075da0a019d70609be18596bdc900abd4388007dce2a036da7a80e9b13946f0ed5f1b3dcfcf38dd80e379010378486e6cf864374ceefd42f3cbd728454fda90ce0030de175c0140005b2, 0x320f838e58bb446478dd8032001c53ee76af8d9e8c880cf51b1404db59fb63b940dedcc1d33e6f0f39ba1bb01c6f33bb296940b9f939e3ba121fa85d7200bdaf39b07d96038871000e29f7406db4ed5f1b3d190dd1ea362, 0x7a8d89b9e58232038dd9e31e19f9bab9b074cf8280675c0b7ef862b5aea2c1f000714fb9dabe367a322033d46c50136d67ed8ee5037b73074cf9bc3ce6e86ec071bcceeca5a502e7e4e78ee8487ea175c802f6bcdd5cdaeb, 0x486b3a9d050000e29f700103379a033d401c6eef41e3db4ed5f1b3d190dd1b13731e00e99f34a05cfc931b948081bdbc67e79c6f33bb9ed8eca5bab9bcb04641f5e9b62a716be2e1040f80038a7dd01b6d3b57c6cf464374, 0x220f88d001190dd00cde6bd03c0071bb3c61c41d33e6940b9f9263809b1dca06f6f0f38de677652e78ee8487ea175c802f6bc179e525d796cfdcdde95388dc30a080d22096bd60c82a9521850a8e5650f4d1af052033800, 0x190dd1b9b9b3760380081103379af403e23419c348110001a7175ec00ab816fe2cc56ea4348003c63c131ad7ac190b208695c0b7f0106900185c34ba90d20035ce170d2001c53eed25019ea3626e7b69dabe367b9f9babe1, 0x15e001c53ee0d2b0c38d3c104000632330e2001b4a9b0d2001f830ebf019c0038a7dca9567243a840f800011de5c2779819753a37052f5022002d95f15bc0640038a7dced5f1c067a80e99f34a7c20b9f96da6c4cf73f375, 0xe264637ff150042bc5c8be1b03ff2907c3fc4358441fcba234578003fa9f0863079359714a0ff00035506a0cce0360005e2004354005f8b5bc005d8becb8c1c5f000b8d8416f8be000bf976e03176002e7f251720038b5b9, 0x3cc3ff2907c3fd17082000b77746dcdcf5ee2f80038a7dd019ea36202237ddabe367a2981d33e694f84173f2db59f9ba8c86e8dcdcd9bb01c00779709de7b13a33f0d1bc377cb57097c3b7d71007d7e033dad104602e46fd, 0x21c001f738a15f79a033d46c4ed5f1b3d809b6b3f6c7bce1a1758111be298643940dedcc1d33e6f0f39ba1bb01c6f1f0e77652d28173f273c774243f50bae4017b5e736004c05c8b9e00c020021b04601f3f0bf019c5f5ad, 0x21c002e400221cc1c7fe5c4183fc005d0ca4b958466a21c0002fe8db92e1a558677e181afc30ab5b9a172b07b9817c000af02379af3aeb20817f46dc970d2ac33bf0c0d7e186b0aca19a0876d5b98ba482000b72bdd7b642, 0xe294e8a6000e29f701115e4102fc067a8d886fbb57c6cf45303a67cd29f082e7e5b68643746e66ec07001301720018040044601f3f00cf7e2d68ffc1a43972debbbcb8176e2c0be002d6e6acd0b9989dbbba36f6442f9, 0x9360a45780007e1a8267290c2001f180864e1241883a728de20300d67a105ba8ac190dd055ec767cd281a9bb0df6b5f08af0be12017677652badf93f5bd0225cf05d0bc98f356683bae41e52e66260bd2ede914c8dc3085f, 0x7ae768ed861de620b4690e6aeb945cdd060e17c0011309202ed686115e22572aebbd6602e41e41e2b98015de2319750688c830184002dd71f6b73566821cb9905a90626baef4deab7ab14781e36134b6e3dc022e8160c4a3, 0xe86db03487120934c898006425d4820007147087f80018c288510007dc3646f8007ddd0c57800d259d4308000def8ed68010110180583167ac9c0683a01c6ec6403508294824b94736d299f374d8edd42fef505a0cdab3f2, 0x3289312f0019bf36b1763195c93000c1abbb2531600448c005f8b5a22572aebbd76eae8180b90b9983802bbd97706aed2318b0908005fcbbaff9180016b779913d1a439abae517374183913000fb9c53b52a8f53436b7, 0x3c0276a21410019732dddc600c06fae422304ec000047e17e033dad264bc9da04bc218b181918cd800b252efb90bd983aebcd19a899b136038618e62fc5ac408c000b5d7d18993300001337e6d5fc4bdf85ff5dabbb16132, 0x2789751bd4c0be001f70901200034b0617c7b73436b715fa55fa03d726db07f9c07547f4f19520de765d71bc15453d9a014094fd99606066cfae0426323445d3e4cd92050e628ec16a346d40b5001a4934143001a1b5b8ba, 0x42001f85f8b5a005f186f0bfa581eb932a4184ce695d0db71fa6b73b22bc6f8a275cdb0a7b341fe701d51132439ab3410e5ccc4d8faebbd37aadec88613846e6dc7ca57009193b62c5045abe164a2402413d7eae142e8a6, 0x2a239da634bcf055a00e80d02d42723d52d6fd4842dd7459d8ee8ab1e0dee051932da003496f02d6001c52bb2d20034967c2ac003496b22a20034974c2a00034900a01400349407294003493631a20034928716a00349021, 0x1a49bb173000344a539f78a3f410f4080c028a81511ced31a5e782ad007406816a13935e6747805a4b685bda6170063db73b5694b3b17f0e58e0add794fa51496d0005a47ee74043af03d8661a2529cfbc5e8101805150, 0xcf055a00e80d02d42726bcce8f036985c018f71dd2964ce5ccbaba55bab16c81750003f73a021d781ec3339f1a2f160300a2a0544a51e7382e08bb193815230661382ce53a85175001a48a714e000fb8b3967000c849c138, 0x2a239da634bcf055a00e80d02d42726747805b4babd52d6fd8172dd742fd4bd3df18876f3b367d603100039f1a2f14108c4732f746200073eb156eaeb52c99ec817a000bac6894a73ef147e821e81018051502a239da634b, 0x302a7b9b00c46d400692de26c0006926ba6b800692c7a5d40000a1e03f73a021d781ec330d1294e7de2f4080c540a88e7698d2f3c156803a0340b509c8f54b5908157029c11932da0006894a73ef147e821e8101805150, 0x1746d44ed4437c001f70d636a0007ee74043af03daeb0cc344a539f78bd020300a2a054473b4c6979e0ab401d01a05a84e4780004623ad6cc3c0b685bda6170bab9135ca59e9b8372cf70b48a6e7c6d4ac56ca7884862000, 0x37c76c875eb5ca6f8001cc39a76ced800d254f2b61cf3b60006320f39e001f72c339a001c50693980007e821e8039c5139f0162d6fc5ad002486f4deacd59a0872ea626baedec88613846e6dc7ca57009193b620c588a0c4, 0xd2ce4c3099cd0c44f5ba5215edb089800398005cf8b537c02ce6d6c3e00034926237c001f85f8b5a0042fb9f1fa0845a80be8039c511be5cd9a972921de676f46dd06aec1f9285f0003f410f401ce289cf80b16b7e2d6801, 0x7eb531c285d4ba1289e13c000fb96b1f50017e0ed90e3e0208899130017e2d6ae5243bcf46b57e4ac1ee81f0226208ed80010402c410003e0f8c0433d00276cf88821040034921e3e2000f83e3002020edb3d4a476c00001, 0x80758006960c3b71e239fd0dadc57e957e80f5c9b6c1fe701d51fd3c653d9a10c1e127501800adb428eb145000e7dc9952d2c187436b715edb1e23f41fe0f512edc3b2ebb4a9c07546f0550145d698d083eb9a7610a297b, 0x6680509e1453ad458a4a0f4f936df5b70174b107847a7ec5642533b2780034921a41e00349149292001cfb932a5a5830e86d6e2bdb63c47e83fc1ea25db8765d7695380ea8de0aa3c6051029d6406779b835f7209f066d7c, 0x73fa1b5b8afd2afd01eb936d83fce03aa3fa78d129d90285489e0a67ec175fa847b08cd9f5a634f945acd9ea40a6d653ccd1f04f00039f72654b4b061d0dadc57b6c788fd07f83d44bb70ecbaed2a701d51bc1547f4f194f, 0x116000785e6de43ac45800d2c185e26dc73fa1b5b8afd2afd01eb936d83fce03aa29e549129d975cb9adeb09b8ebadf93ebb08d15fa88b3b00ac2e9a688cfd918a5a14d53015800d24890eb000d24a14a2800d2c1876e3c4, 0x4f822c531a6064fd8ee05d4ba969fab7a08f610d50902f6cda0406a18eb52a3568184ae41502a000758a702a87f1fc4902a000da4610c2000e294d1a6000187436b715ebaebd8ba98b2404589266a77a6984a3b85ed2eb7a, 0xb80c40eb14e2860ad31a7c98b2405a08b1d96a0158007dc3384580073ee4ca96960c3a1b5b8af6d8f11fa0ff07a8976e1d975da54e03aa3782aadeb09ca47f4f194f668051735c0b8f845758013ea4f0a29d629c50c15a63, 0xd0db71fa6b715edb0a7b341fe948e03aa3c60a8a082b27833a66a7c6e03c1018e140a0a8001fd219278708007dc38467000b7ac27296960c3b71e239fd0dadc57e957e80f5c9b6c1fe701d51fd3c653d9a2253b2050a92e6, 0x986505084850c46c09e0007a8504a34d734c719080002a92165492d34c0034921428c00349146282000a4a0f90b3b8be13c0002e8da89da880ac003167e0c4edeb09c22b9ae3923b8194800b9f789a581eb930c26734a814, 0x2a02d47393c140938d80d641f3b8be4e928c6bc4a4951ac000d83d46c439c6b499a206d46b0007a8d88a80013966ceba4ee3325f27d8441ac001f715f2a8c9db16bb0882d06b485088001ea3621ce5400082b1882a07a93c, 0xca570091b102277a6f55cd276c581500880c02dea0d60924f1e296873639d9eb4a01c6ec6404141678cfeb746ea4307811d93a189028e11f08429194528730c150002929ea4212728325908000715d089e0007a8c59f8362, 0x6403e00002ade5876f405fbd23e33561f5ccb7f0e02a00017f6eef2c3b7a172921c39ae96fe291f00037961dbd017d72ae9cce17c006f2c3b7a36061f5c417c003f0bf16b42f9dbcd59a0872e6626c7d75dbd910c2708dc7, 0xc59870b528a84292945001a4940a10001019ea00b0100049da523e2cf5f18e71746d6ba1db001019ea00805639df1b6267a1246410c6e84ec005eec0ebec918005fc20725652610484000f8c70f9889800cc0c5b3666d, 0x64e3f40515004239f5dbd07803b07d151d781565c214d0e86a112672db391c10830b7b4c67c23e70f72ca0a8184339090a60a34f4ac0d70001446b960814144001763270290d0007dcf090a0001a42dab8211000e285b0b6, 0x71c031edb950b6170b4928e48ee9918d212e003497501a4002033d4010f8c0683a6c4cf5a504919097dba4b81e02d8004067a8020b03e36c4cf4690b612f5004b800014980764b82c0002033d4010b82f4aebbd130d08b62, 0x1019ea00b0100a833b0ebf1ae779004300baef42dfc56b818b63b2279ad845c0ca571f14cabd1a004310a0400808a293b1ae25c5b0fd014540688214c09bde06742a2f140c6bc970228780ef6eed6f5741c32739242147, 0xde4c3afc6b900860175de85bf8ad705e9957a34008b616a035b100e376e6c249ec3c67f7410b6001019ea1b09322d8e58fd014540688214c0582bdbc0ce8545e2818d792e02ac0e1e051f5738e01816c2b0b6001a482b056, 0xbd0b7f15ae0bd32af46b1616a39c511141882d80002a0cf2af46b0e008c5afc6b9de460175de85bf8af1d913cd6c23291db80cf5005ae0b8171c0089716c35c5a80d6c4038ddb9b0927b0f19fdd0425c004067a802c15067, 0x2279ad84652246c79705c06212af469db12e2d9f180d074d88071bb1aecf5a50493c67f46425f6e924078097001019ea0087c6035b100e376cf5cd8493d87f420c946ea3e86b80080cf500582a0cfbc9875f8d72010c02eb, 0xbd0b7f15ae0bd22da074bc2e024e1ea11000e29509db0000875e0fdce8f006880a2c051d0ac4128e001c569d2c00001d34a4da9f1f9145001a493c8d7001019ea008054c3afc067d73bc8021805d77a16fe295e98ed8b62b, 0xd78d302ab4bcf055a00e80d02d427214771c031edb950b6170ba9693b6eb5b3bdc7743e86917a646e97991e74220ac5d1b514169a84ac003000010ebc1fb9d1e005505419c021805d7bc868bd080c5400515116ac3afc6b9, 0x803a0340b509c8eb82dbc02c06000093b2182e8510a049cd6c2b4ee2ec6667a1450000a833cabd1a83ca4c067a802c046f261d7e35c804300baef42dfc56b82f4e290025147e80a2a0344108b51ce98137bc0ce8545e2818, 0xcf055a00e80d02d42723ae0b6f00b01503000045024e0ad3b8ccc121071b0a3c0a1e03339256c4ce5e8000fdce80875e05b780540bb1587055b109267e7051c000fdce80875e0d1010f16033d42a0028a88e7698d2f3c156, 0x1075de362c128e8550f15b19f0385b0007dda490f21e001a410f2875b15c10f000564ff9feabb43c001c529842a0007ee74043af02d8d19c8028a3d6c81499c7872428e001b4aa84220007ee74043af068bd401439da634b, 0x4282d8000d1010f16033d42a0028a88e7698d2f3c156803a0340b509c83f73a02a0cec3afc6b9de4010c02ebbd0b7f15bc00d80875e0557a02d405ae0bd32af46b16002581d714516c5e8620a818433a7719929d36e09211, 0x2279ad84652246c79705c062171e55e8d011019ea09729283c6b81816cf8c06b6201ccf5cd8494167b020b7523a3ea4b0180000a833ef200860175de81fa028a80d1042f033a3d0d781545b00c2110f51a0927a70285610c, 0x7ec771f0b366790212ea3d0d431dbd4d73545ecae5401be1623f43e124060000617e8bada2bf50ba179fb3ca14c8dc4b8b6000e284b8970009758f2b64b15304b800054c3afc067d73bc8021805d77a16fe295e98ed8b62b, 0x62154281a0f26345898800054c383380462d7e35cef2300baef42dfc578ec89e6b5c17a714af4002c232912363c061cfbc4d2c8941eb932a4184ce695d0db71fa6b73b22bdd736c29e6f47fa526687005b1691f211ec21db, 0xa364ac988001fe187436b715ef8d7a3e168a1287c9db3b89751ed5428e0034b061db8f8f436b715fa55fa03d726db07f9c0754830f19520de765d71bd29e0518f0b6b7b2207c847b0876d55af93b8cf1f5db147a4f931a94, 0x5125a3502604c00037be35e8b816f801d2c0f5c99520c26734a814d0db71fa6b73b282cf60af75cdb0a79bd1fe9499a1c07546f055131bdc48f0431728e121fa85d0bcfd9c83ca7d8128532a746ea4136b25a8e4f50cd00, 0x2c04c4d414787e8d0493d38182b08f21428e0005425c818f4c780ac6ee51c0039f1a2f14a5150014d6dc10ab262001f193101101818b3d64e0341d00e37632020849736d299f20b3d878d063746ea3c08f11d1f5b8249269, 0x114bd00097535cf2d4b38372dc91ee1a51e0478b48a62d5cf99217a270664d441870e2f67bb1ebdd81d53cf030d3d0e58ba9645e80041481829d9bc468306e8bd0001fa087a00e7ce9af04639f1a2f1603150014545e0108, 0x351041c61a530c0001530ebf019c023163012af46eb9de4baef42dfc578a5705e9cd78ef32113242063252eec9c0987ee74780529cf8d178a087a04062a0028a88e7698d2f3c156803a0340b507a051dc705cd7816e7208c, 0x803a0340b5028ee382dce4118bbb272df32e644b29372e8696263830408548a0a823c8661fceee4856c4ea4815d30d1b216ace5d0001141512127709d4320025a48c3a86e85d09d9b8854003693a8750003ee2ca5940017d, 0xd01a05a84e428ee382d85c2f4eb5b3b9223a3e8c317491d0405411e3033bf92383372a585741c72a838943230300034920e41c00335e64294e7e031500145447ee747802283611d1f461810ebc1a2f17a00e7698d2f3c156, 0xbf793b7caf7df5c0f7e702dfdc040c00005419f7930ebf1ae4021805d77a16fe2b5c17a714cabd1ac5b35e3bcc844c90818c94bbb2702673e3f405150294344108b580cf033a15178af435e7401141b073b4c6979e0ab401, 0x2f4001c53ef4a46726c9740005d1f180101002d9e83e4a40f800026002e7c5a82a01644eb9174000fb967113001a493a02a000e29528260000a833b0ede401255ef7bf0c58c068dd72baef42dfc56061728f8c7044d77642, 0x60b6d2f400300ae196f97a7cc6190c97a001c25702eec9d9c6db2f7e448550c800dcfc3792f186afc5f87f14e21c490a800c6999d749860018af163f02f40001f6963165e81f0007dce29da9547a9a1b5bf436d8a9521974, 0xe1200cc02ebb66c17205b4bd0c580297a112bff276715f2bfadedf663cb8af717a0000601f70900b72175db3bd0c17202ffc9d9c57caf7b7a5e97f31ec0a8658b97a001c271fdef60b6d2f72e24320000c03ee1372175db3, 0x2e7de269644a0f5c99520c26734ae86db8fd35b9d93ee2bdd736c29e6f47fa523802d9d50f908f6110caa03c6771f0b366790212386a27da8cba54e6d13f4af14603456894d0b252001f715a2b4001c52a64320000c03e, 0x74038ddb726e8e6c9d84169482cfb9e33fa3c1ba91d20c5793b2727e52413193b00123e4c2612bc0000c03ee1200d8b17ac94014c02ebb66c17202f7ca4bdaf42aab68226fb2e2bdcc7b1a30ecd6b9ae0310c2b8a1f8611, 0x5557db1a2e261d8a2f766b63cb9ae03102520220300b7a84ed9ebe378a2d4738d6144450158c401600094c067a802c0401807dc24019805d62258b17ac94016d9b05c80bdf292f6c68c3b35de870c00757950191d1129327, 0x97b0b46dc970db1255bf00cf7e30330ab5b9a172b07b9802c0001807c0178480362c60175db3bd0c16da6402f59297be525ec02c7c18661c02c0001807c00d8b17ac94017849805d76cd82e405ef9497b5b4bd0e1800889, 0x7144ec9d8006d2ae09d800b903e175de8252001832e4b903e00000b1956f173018bd5c95ab8d600002c655bc189c95abdeabaab99878b5188000058cab780605ab0761f6fc62000cd59ad830b5000b9984310b800600000b, 0x4480009d97a2a9a58c322467af8d132292f4001c56927dcadd14800d24a4d130002f45534b18643c4ecba2594b7519120007dcb6d0f0007dcb70c30002765d1ea68680dadf4b0af34669db62594b7374bd000715b34ba000, 0x5ebc95abde8e53afd835f8c708ab5cf030092af7bf02df3c077d6fedf83580000b1956f0620d6460c3eeadbf6aec1f928c4000dfade66acd64a4bd22f009beeeaefae8dbe5180002f40137da24df5d1b7ca2f00177801317, 0xb5a4a517a2f00031005b7eb78bd46b231bf18e1230d60008cede3bf6fcbd46522ade48d709629bd0c7975f29c276eb192f6b8cc5d7965ecbeb9d23000de4b857a5d3c26c791a800b7f6c17b233000c1ad6a310016f1dfb7e, 0x5edbeb81efce05bfb80a2f000310058ca6fd6f3797466afbe792c34df472519a2f4af7236b6e24ae001bf246df600b34e5d62894d2b800cad9518c253000bf5765f848c001bf5bcb5a4a51797abaa0137df46df5be494800, 0x6fd6f2fc6384af722f5a58e4bc0dabde8baa89394ae15d091b5fe20957bdf816f9e03beb7f6fc4b4002e85ba5ec960002ebdc57a12b80018802c6537eb7895ef45d55d7ca570a2fb917435fa2448cbf655ef7c4f6eb1c6f9, 0x62e310002fddf600b2e3174b80006b22f18802c6537eb78969126f2e8cd5dd4ef9e4b0d3116fa3928cd2e66062f9c58c2ff5dd7c1178006fcbf77d802ccec5d8a6704a69700037ebd175575dc85fa891120001ac310058ca, 0xcc0c3d8866b4660007c306ba772175a300003597fdc0c137cd7022f00002c6566bcc8c5f302e6621702d8e561acc7894800b7b2217c8d600002c6537eb783106b12945e8c12d224de5d19abef9e4b0d37d1c946697330664, 0xbeb891772f08eb7d318b054e4001335f05dcbc310266000c057fe364cc001198caca69713031a5d7771198006fd6f2d95c15ea9800037eb79bc80caf54b57052e000de5c278eade5eb8292d000768c633600263595516230, 0x1cc17c2770008cf2ba72459959da5d3bad7998f3194c177736a6661eb9b35b065d582971df5c48bc2fa3056038c53a000467959da0caca697130006ba575975de8bb8c66eee6d4ccb9972a724e400335b065d591f052e3, 0xdf7beb7cf4600576d182e6cc09e400004006ed119e574e48b37defadf3d193a2e1be8c072b2eb4c0c7b5ef294ee00ae42305eb8f13b80063d6f6fa004006ed1166fbdf5be7a33174cd77987e23cd6b898adf5e5a9df97a77, 0x195955185adcb8c3d3900046795d39266cdd9b18ba330008cc0200376995d3922cdf7beb7cf46bad9593a2ebe52b875ea60be8c7adea774f2c5d335de61f88d7172d4fe9980027fe5dcbf9827f001cb97c27f00001001bb4, 0x310058ca6fd6f094ae5cc0c5f38b184a6c798a66745f6c6f82e0e0188b10eb95e8ea710274dfdbf37d6f9c78ba3a35d32520032ae70466329da0040069cb3263c61f98129b186296c733ae8df774f7d746df29d0003b4, 0xb63be9746f9ba7d18948000163298b8c45ca4a5bf65663cc513c8d645f70304e705c091b11235c248bc006676fd6f2d8df05c188b10eb95e8ea576620c79bed746faba7be7a327900031005b7e48cbf6fc6b946ab7f14a77, 0xcaf9577cb18df5bed2e65d624970006fbcb49700066ecd894d1a8ca63cc5f2aa35000971305dc5d68d40061345e8bc006f2c29756ea2e245e000058ca6fd6f094a770080098be6ece0c618db204cc94d17c88ab19ad80efb, 0x164a72ab1e45e3106537eb789dd8d80246a9733766fe52b879d6fbdf5be7a32665caba53cdef5035453b800bab75171281000bf981e374f200005929cae3106566be78c4311e205be998003b400800eee66ecd9bcd8bef6, 0xe799993ca855217bd7f638c6d8dd82a79000b956fd51c458817a29000002f2ab1e45e311bf5bc5d3752df746617be7046fa5bfbf3806fe50a0018c37eb799bf7defadf3d1aea2e94f2a153c80062ec42f7ae25db88542800, 0x5c2c782a2f4b897bb03af84ee003a30f8df25eb7d6fb4cc0006200b194df894e57caac7917a774f39af3226662198142adfbe78897f3a9c764a4005f6c4b8217a12350a0013b80b2539558f22fcae310652e5cc0c6338e65, 0xe28b716e000e2997a98000550040616d9a189e6b75260032965160ca40005bc4b9710bd0f85037bb03af850a001bf6e3b78c1b2ab1e45f95c652e14ef836ffaf74f2972e217a1f0a06f76075f09dc0031b6359393c800, 0x11e0035529b53600394b516a41a14d8002a1abe030c8063d11b937401c6ec7811e21878d061fd93ca68000c401632949e9667b01b5dbe35305b8056bc7805443d86690e1d4bbb8c2ec6a0c9c4c1185dc0017731a67a24177, 0x475505530007dcb2550800714a7d4e80025202ede3065d7720bd31346777c010c4194bdd48177d5e5414d69607ae4c30bedd53a547fe86db8a6f5b9e440e2bde09c010eea847a0c5385dc006aa8bea70003c07c39bf3808f, 0x6279a0622dfc72dfb71e424ef6f18331e45f95c6566150abaf94dc85c45eaf7607df6be37d60bdf3d18bbdff53a0e00421e542a999ebe3550ab8bb800d24ab157000714fbb66a8e5b75c556000d249ad54000715b354fa59, 0x54aa39578003902de5328e001a49472790004a46229d0700210f2a154ccf5f1aa855c0e000313cd18342a6615fd92b3617a4ee000622df25202dbf6556279a371dbc60cc7917e57c845dc2a279c1b7fd7b97700002c94e55, 0x1170198329e38c11114ab634c7584ed45088001c52b656c001ce1cb174eee54ab6000da54f29e000fb9632b20009e50f4062e9b8d570b438cabd5850e3724dea1cda2baabc003ee2ba574001b113129958000714abd57800, 0x116ac822229576750614859644b55d8004f202b4b4062f45d1bf6e3b78c195788b2b41115c1af3d0aee4292d30b2ca41901580000868ba13ad726b1945760034b4066fd6f1471a6b003f15bc835700034914856e000ad2b2, 0xd2cf8de2a982dcf420321e0149e7a01152a2b00a0946286aed608b453c71914a8e560b127357356eaec003ee598b1000293d2d0199ebe3014545bf5bca829227495f3226169fcfa544b04003ee2be57c0000ad2d018bd306, 0x71f455e085d024e413a8000179572b8c41944348d49d83c3c1b82634eb44e890224ea000a86af18802c6500880c32018b27e88dc9ba00e376105cd8f020a81cf19f66eb2708d2c00016f18317ab90bac7c1746fdb8d49b3d, 0x1f00009480bcaac4f3417763c8bede306188b7d3baf652195c656615fd9b0bd0f8b9175140aebc0f71142838577abca82c0d2c0f5c98617dbaa74a8141ffa1b6e07dd6e81cff0af668701d51e33ec9d5b8b364fa0c144887, 0x920006517a636970bb8000176f1bf129caac7917b13cd099b718c45be3e0bbdff1f000005e5563c8bd408382ee000bb8c45be02ede129caac4f3430663c8bf2b8ca4eebd93ab1b6358c87c64dba8a05755eec42c0d88662, 0xd2c0f5c98617dbaa74a8ffd0db735ba073fc7b057b34380ea8f1a756ee4348d6824ee0014d6960c3b73579507263ff4abed07ba1b5b8af380ea9061e3d52cd07811e1c29d400233bbe53c00049014d89f1bd4062cd36e14f, 0x55eb1c4584457b03c524424706beb0a8e34cad90958036a9c6b5844001a4938a71000310058ca4eea4d9ee96d76f8d4c16e7a002b5e3c00f6230360855028507811e21908d3b80021a3e88d4305020006200b195abca829a, 0x50a0018f00bb78df894a66ba8c1970977b90ba86566262197f38b135c053cba6e3188e7c7e95029434410a7980c851e0674e80545e2bd0d7816ba686c10a39db394730267a7238e69e16c2e29635d62f9c3d314c5a9b726e, 0x5e8328223e350aa695de7433621c3687608ad8993b717a80c549a6d513b701e8ff40e7b0e04607547ca3151c0400800013cd6fa1830845750114002857c60bb4fb71d3c4f34b33d6ea1055d80066db2457a9a000051a503a, 0x10ba7f430b1d3d0cdea69667a03820828d8e110001e31e192b06adfc58b81775e9ce2479066e0924a50143f28300b8353e105000068b6264ef5018a937dba576e03d10e1b5039ec8361100000bb784a5832e12ef9398f123, 0x78901b5795135ca635e05b9c8031e2e3635e7b5cb3a552cb75edd9d5825a53c25577561f99a450731c1638007dcebd60800d25c8d60000656c90a1142000604cf40f57a0017a62c0179572b8c4194345428442781175b86c, 0xcf055a00e80d02d41c705c57ae31c19ae58eeb563800d76f10043c57c6a60b774080dabca8b4c6979e0ab401d01a05a838e0b9af02dce4018bd334142580c8d952c751d06d58134aaf03c539b9283259638007c7aedc705c, 0x2793a9ba00e376cf81402800002f2b8ca2343e094e5562788efb31ec1048d7a62c6fd9a371dff1f56f117a66ba8c1970977b90bab1bae029e5d062044d76f11f1eaf78aa60b73d00d82140440643c9e4a8f4028e455a634b, 0x1959898865f4ef8df1b1741880807d2c77c2f01d38781faf8c378c5050550309a3526fb514686db9aa47f86d75dadcdeb4515ecf0b48f918f0bc9f3856be2dc84d01354641acac7000f007ea857c6e9f4b32767ad0064031, 0x10f1030edc294551498ffd2afb41ee86d6e2bce01ec40faa512be1534d14350fa234a8063bc16bc08a4a94128d3616700001795ede37e2539558f22f6279a1330f8c1188d70df6246bd3166e3bfe5df38b06c9d752e42ea, 0x44a0f4a9686db89647fe95d6e765039ec0da2bdd71c037aea8f19bc59c7603f04810e680c1462012e04981f30bd14a303ec28207144d1a260001f7009012003a1b8f7ea0bc1835f720dc5f6009012000ca9828a460800049, 0x326a0625b5c5aeb5c0019e33b95d6b800093a5a033d45c2310058ca1a2c9d9ea8501a0e8071bb0820d46439b67c81cf61e36eadd07d11a1e07fcc1000092c7805dbc6fc4a5335d42e831065154010528309a3526fb40a3c4, 0x385066001c0001243da815bc00024e9680cf50a88e7698d2f3c156803a0340b5071c5d4d72967a6e0dcb3dce485a4b539de7c509c3adb0001275dbe3d2c5b9e006c0163294c6bc90f01b5795178a310a39082c19289887b, 0xb9af02d80c0d802c654872529e50f1746fdb8ede306188b6db3b921f44695eb8c2ec509602dec94230d401c0e10b45b8d3130406b9c2b1fc3c049f2415c070006921fc3f8003ee1a634c0037eb790c22610a1f661216c83, 0xd8d2f3c156803a0340b509c8b5dc705b0b8071d6b662ea6b94b3d3706f70c099e2d43f9b726e55e22d592bd2222922123835f5a64b1b9038000248fa234af47f000092f034b4067a854473b4c6979e0ab401d01a05a838e, 0x789a5b4a26e00012405929caac4ede37e63c8bf342661f188efb608246bd3166e3bfeb80a7dd460cb84bbdc85d595c65671c9cb1d77b03b898dd8863a261a5a0321e7a860b5dbe3d5ef154c16e7a09e473951d78f01a6487, 0x8604306200b6fd6f004406304f51f1eaf78a39ca8b5b1f65d8c9c2d0e5130be18a906628000490163284286c63d750625bc576e7ca80d10430190a15122af142d0f0218604cf4228a4290a492d884518d7894928b1c0039f, 0x3b281cf60af380ea8f19fd59c12043bf57831882e8520d41f5c8335a6a0bd01b5e1b60700018a7803f5f1982527aa4c500009202c94b135c053d8f1235e8b846506c10a9b8041827c6a61e86bc0f6b1c7d11a31462800049, 0xc10b84bb81c102bdb38e4a6300700000b25395589e681f188d70977becc7b041235e98b2de37e45e99aea174dc6c1b2b8c41957fc0e31863592b30dc43159d0cdebb1fa1b4c106f2a8020309a35260f4a9686db89647feb7]
private def c_0_5 : List Nat := [0x644000655bcba6c4f343062ef9298bb18ce2b5c0066ab5ac41638000176f0651290fa0707c10e62ec633818a0017207c00221c002e4129016df97e97a21c3e00023116ac403e80025202c655bccaf95589e6860c3e2fb623, 0x7bb71039ec3fccd843a9a1f446886ca70da0035546366c002f7607246be31cb34000bbef71236018e5990006639c598800626c6b30b3100197b2fb2f5df7b891b00c72cc000620c46b7d9780062ec6338e70cc65e9885ad, 0x660c43315bc0fa5df273315aedfb71b32b88cd17a2e2bed8b17b303bff8e836930d2c609f1a982dcf435e3c01081ec362de4283c08c90c8441b400293d524c0000495e802d8f5d4188b8b160cace866f5d86d30402030930, 0x1081ed6f35b33a5d8c9c4b5bc000248c4016328781192190896f00001632862129038c88c52eb58eb92e9b1e6277517533062198836933c46b8af7334601710368000926289480b194b1d722ebba6c7aea2ea18807191313, 0xdac6ae23345c4b8efb623c58bdaffadece866f5d8fd304a14aa0080c2a4c1ee86db83ff5ba0715e701d51e33fac89b82635109f28a86d0001246200b19446501b220001246200b1944c34b18280cf8f57bc5530f40a8ebc, 0xde1876e1d975da57436b715e701d51bc154310f19fe01632903a85b78cd5bb9de6e01288d10d3b8f5dafa635112752ea56a2a24866b7a29283e8497b9c0590b20003144a4058ca58eb9175dd363d7518981c5aedfb718c4, 0x6e8468868f093a590000491a2a143780b5d774d8f5d418832b4b03d72654830a937dba57436dc1ffadceca073fc2bce03aa3c65907811993a4354d37109021d44bf57829c02e812720590000491a2e4ca9696526fb47f83d, 0xd01a05a84e4d78211e05bc1e04661110d1746d44eb676b8991eeb4f33c6514b40b888420bb33771cf71c14170b6560531d14106e2d03a45b27440004918802c650d12c80220303164ecf40680e3761046439b40e7f8f1b75, 0x824a59338ae142524af92d32824cb03ae83ce0e1f3950b6170661b836ee49e4a225b363c36800234216112de001a48fc1f8000124b23e3d764c1e23c52dca63a0406d5e5446200b194baee9b1eba8f408ab4c6979e0ab401, 0x4cdc97355ad0301f4000490384a46200b1956f03e98a5d6b1d722d7ba6c7aea06d5205935dbc47c7abde2a982dcf40984062a24575e740780d30420556979e0ab401d01a05a84e43a2ddcfc3666b64688682c33a5d8a12de, 0x5c4be2e298a0019bb383017680102a31e636c6afc604cad8bd8984b61cc0334666c9b9b583aeec1a59000670cdced0024880a8c7b1931b6357e175e566264cc25b0ecd0bbf26e5b5d4c2ee28a10004a4058ca6fd6f379357, 0x6409c825b0ec9b6b72e307c958357718a0019c3370a1603811785f82c96f5da0040079b5775ffc2a62919b0a63f8372daf6df771b086fa5c5be6eef463140033866d6319b980bb4096c3b06dadcb79717b30f62b6ff0862f, 0x58698ab6069000ed173434bbed5cdb80000592b273082c8001c53ee7c8f8dda0040079bb380a1314c04b229f7e0b25358ca4679553a00264094d8c558b63bed566fac79be574746ba6284000a12c99bb383017697e30218a, 0x60cbbd90230b90c4d75964c477a1702e5c406dc002e45d7798b2000714fb9f23e37680114fac94d6bcf56dc85d613ee9854230001c53ee142f91f1bb4008fbdf804b5b0a1c33df8b5a4632e9645fd7ff941b7b72baef3069, 0x7dcf91f1bb4008284992f20d26dd1aa335dec80dc5f853eb2535918dc5ab6e406900032989b1fc308c334b1cb5b959881b80001a4650a1264bc9da004007ceb7defadf3d1aef918bf18b0dbe6cbb8bf975dffb72b80db800, 0x6021b40012918802c6537e0381b72b31eb7b2213f87dbad74d75f295c3af70972d5c57db11b0a5d03e08766a62e4637198a038000ba3a953a1a450e96346a4cbfa594753608c00001087950b3d54c284003c40d21a40038a, 0x60643ad7e375d23e00031e639860870005fc204010f800002ede37e2523100e2e5b5a999188ca0dac798985407195aea65e5c6c62e417a5e79bc3e800b78df9336e31956f64465546174d3f97ad7a00b96b172319bb38642, 0x5a06dc006960c3a1b5b89428ce4d498ff21c460991fb3e46dcdc271b36460006924e66e0000af98546c7d8d798a6dc00538a54af899000d2c187436b715f65938cc2b2634c8c000564b12cb5934e243800603c206287c12f, 0x1a1b5b8af1a2a16ea5bc66a779b806a094e414a3c10bb629c7d331ae088fe52204400349148290000a42179ca520006960c3a1b5b8af07a1bf6e1d9726548a30942306d4db9d198b6b1388b7984460003ee596744003ee, 0xd2ca4df68ff07a1bc30edc3b2ebb4ae86d6e2bce03aa3782a80e0c40176f1bf1295cb6b53317a460c7aea2e9cbe830f1e5619481d42b18cc48c727313c405d3718221e0478f94c2b2634c11000d247c8f90004d097e491f2, 0xd2c187436b7726a4c7f83d0deacacda0f1ae4c8e71fba8b26c54132000758a74dd3f0001f70e01c00034b061d0dadc5792918807172dad5269646897a2e802ede231044acaa31d61515dc6bccdb366d411000092345c9952, 0x75cc4f101eccac32903a59346a158c662463938ba6e32913605a29e044380db9f8264738b3ac49bb64d2124f4db589f62d4044000dbe960c3a1b5b8e007a1becda0f1ae73a9852a5a8b0a041ce000738fdd459362a0e7000, 0x64088003695487ec0069242e738006960c3a1b5b8afb2634ce8cc2b2c2d1078d7b014fd51132001a5830edc03831005dbc6fc4a572dad4cc5e91831eba8ba72f8d1726a4c7fe957da0f7436b715e701d520c3c6548379d9, 0x1a21bc0e0c40176f1bf1295cb6b53317a460c7aea2e94622071bb03cbebed89e202e9b8f4b03d726548309a3526fb74ae86db89647feb73b27b057bae380ea8f19bc4182a88c0222b4504991ce56e6e138cda544a9cfdd89, 0xa8250c53ccf050001471a6b0e428dc4cf0500002480bb784a46201c5cb6b4bd23063d959bf26646372175b13c4175174881c6ec0f2f8ca6319393b8d10440220303164e0a00680e08a2155d86c73681cf611a1f506c11000, 0x6a1af0065ad4f25d37182875ad9c8d0fa1fd06d472b071955ca12c014e6e591b2a92c4d0a0c0f05000024c062a2d31a5e782ad007406816a16b53ca1ecbe5d371a312e6b6cd72966ccf4dc1d8b23c604b50281162505a2af, 0xd01a05a838e0b9af02dce401802d8f65619421446129626df86201c5cb6b771dbc718e0c8c1763506b88d3ad284b021a87a8611307d9849064c8006aa8064600019e57b108520a4000127a04062a2d31a5e782ad00740681, 0x1483b07d0f66cef760c1e104400024ebb18807172929627881f1bc42dcf003600b63d9586508580dabca893078b6b4ba5bc462290990a72153624299114800024ebb7c6f10b73c0260f154c74080dabca8b4c6979e0ab401, 0x1240e0c40176f1bf1295cb6b53317a460c7aea2e96278832b231b90bac65081c6ec0f2f822d76f11f1eaf78aa60b73d0261018a8915d79d01e01476982304286c6979e0ab401d01a05a84e471c16c2e02838c6bcf4127, 0xb5a9983e8225bf88189b1fba754794ae204400005dbc6fc4a46201c5cb6b5336e346384301822246c7adec88ba69ff5ef2d0440009480b6fc3100e2e5b5bb8f01e2cb788c7080ca1f05e91831e62795811671630c6b2f022, 0x63d7503ee2c463b8f08603103959749771498df252536278db38b030403e86511a62e48cba182088184d1a93713b712cbaa59c78c220007ccbdb250a40017ff06af61020000e0c45d2b8aa887d00002ede37e2523100e2e5, 0x4f25448aebce80f00a3b4c10a1b00634b1fd9e1c63832ad007406816a1391c709e0b6171d68282846bd6032a3dae59d2a965baf6d60be82d29553c3bab0fccd228398e0080000490176f1bf12918807172dad4cc08970dd3, 0xba81f7086031038b32b1774a79c727277040000248c4038b949480bb78dfad6a66044b86e9b134625dd8f5d40fb843166e3c06204526365d38dd7014f247958ba0cac9494f38b030401135dbc47c7abde2a982dcf4098406, 0x5de0880012918807172dad016dfade266044b86e98205e80e0100000176f1bf12918807172dad4cc08970dd363d7503eae9627b8d18e10c0648c1065fcbcbbc1000004002ede12918807172a316fd6b771a66044b86e9b1e, 0x7dce7dc9bd4789b73436b7e87a5b4abf46d8709d59c07558a7139eb0500020306b0440019413b04000175ee2bcc0700000bb7832862129038b96d6820de4010bd23063cc4d17dd4c26ba43ee2904494d8be710160032fe5e, 0x5000255e8d009bc805e27c52b7ef55e85c0baf0edc1b65765832f500ad1adadfc04037b3c82273ef134b03d7260a142861526fb498695d0db707f83fd6e790fb8af6d07003bbaa7c2d15055847d6a3c0da6ca3606c0038a, 0xd2c345c9a931fe4c05786f002a69a2b3c1f43e6c22a03b90211ecd6aa057051a4dacfca82206b000fb969844001bc970de86d00e03506e7c20e4006aa8c20e0004abd1ab857a60abe2bd532b4660cbeae2028050001d0302, 0xde4b86f42e5cd6d1afd305be36cb1462a5c16d96fdfb6fceff436dc80cfd35be9607ae4ca90af324a4f4a9d93d89287f87675c700debaa3c66f01c9f6c5cc41035c05f27cc358480121742f3f67942992ea37a9602400049, 0x60dbc970de85cb9ada35fa60b8a3152e0b6c34404bd40c2035c983a6c4038ddb3d736cf8f184106a320f620b6eadd07d11d1e01af171f720d29404800092a1570a062327fc3580009234437cabd1a06c05828e59b742fb06, 0x2b02e20bd6b14084aa38b80001275dbe37885b9e008a0d8a635e406d5e544983c50e8291ae18134a636280a40001275dbe37885b9e008a0d83e88e90685c290006924f61f4003ee5a21ac00049957a340d80b051cb36e85f, 0x29d2d2889fa170000c398e882ce5918961880002480b0360a315628303bc970de81e0d19705b65f2f00366bc2617e982db26fc0056fdfbe59b761045021261cc73246dcce59199005c269c15767b816cb48a6e713da82b37, 0xcd60245262e62ec0c0c6495f6c42e03c47c6a635e6bb1084c0b774078b01b579511ced31a5e782ad007406816a1391e008a0d81f435bd077e851b3b5c7bad3c781193026954b0b80e01ca1110a13b0406248a2070509c167, 0x21227095f2415ca5933f3397433049d6b8d671050457012000331768901980044b25a646081288c5071000f8000604d2c101880002480b0360a3146f25c37a16fdfbbf52af46804041cb36e85f60cb973234660b8a9705b6, 0xb6cb7efdb7e77e0275dbc47c7abde2a982dcf40984060d61f4a8ebce80f007386c114d31a5e782ad007406816a13905262e620212e02f91703e88e8c4718e0cce976158278b03ae75a16c2e142580c8d950f80e10b833100, 0x138e3303e6012001a300b0360a2fd305c51bc970de85bf7ee55e8de59b742fb06008083152e5cd799181809cb1821882fbc5cf997b64901200024cabd1a06c05828e59b742fb06de4b86f42e5cd6d1afd305b658a3152e0, 0x40c1804ef95ebbeb7e6fee03c08332e55559af3206bc5cc400c658e0ac5f83f0801200381f047cdc1b8406b0018e3307035dcf9ae3e425ee198004abd1a06c05828e59b742fb06008083146f25c37a16fe2a68d7eafdb05, 0x178bb7901b5c37a172809c140a3966dd0bf8a255e8ddee01335b1003196323e310ccbc6e22f96136cf30ef962fbeb846fce0fbfb82f01e041c000664c94c5c3300003602c1472cdba17f1462a5c1bc970de8957a377b804, 0x192342550570019d07eebb3361143707e6c4c9dea031527b701e8ff3fc7b0e04627548187c000ce83f75d9742a818549e864b23ff5bb4515e5a47c9db3b89751ed551700033a0fdd77a599f03107429000671cc4c0c3e800, 0x7a802c0d828c558a3792e1bd1abca80c8e88038ddb747367f8f1a062327b3411000001273a19bd763f4378a42a802030a931700f4a96dc1fe114240f83b27b0e03f50ae219d73aa0ba6f4de2067ece429932905e779af119, 0x2a2f8de2a982dcf4073b676b9af1e00fb7ba604ca0551081b2104520e6188cc99d82f131c10bd0e60009869601206d70ef2200cf5f1a982dcf435e3c00aa212111000001274b4061a2c9d9e80d082401ba90d20600024c06, 0x6eed6c7d10d33a5da1844b144450969943090fa0d4b27073ad012418b31c8d58730001277901b5c202c1462a5e17117cdb30138a2f44abd1a01078119200434398730001cf57950534aec398000924c34b214233019ea33d, 0xaa425ad8f023243211115000674bb193896424000490178c404e471adbc80d828c518a9705d6e59b76e0aea00817cbd60a5c37a255e8d5e17117cdb30ae4c34b4067a840df1eaf78aa60b73d01ce5475e3c00aa21036073, 0x7a54b6e0ff08a120eca077ea175c81de23280c94800093bc80dae1bd04c34b4067a84549e3c573639d9e80e376321039e33fadd0781192192748a8000924c34b4067a80277901b5c37a1b132e1fa54010bd07805475e085, 0x17d73a19b14815c7e954010185498b89101bd4283d2a5b707f8481f0be0ec9ec40e7f9fae070ba179c83ec0469b53ed1c0ae0002481b0160a3966dd0137057560a0bfbc970de822b9d0cdebb1483f4aa0080c2a4c5c06f, 0x1e0431b3bdd8450585111417b0fa214b235680a310bd00114a259700e60002481b5c202c1462a5e1713966dd0137057560a0bf8a039929ca415c98696207019f1eaf78aa60b7151d78f002a8840d8a05ae18133c65229057, 0x7c6a60b70e7d78f002a86c10a2f4310f8206678d83832302b07d11a860274a28bd001a48a5903000fb8b08f80001274b4067a8cf5f18e7036b87793d02dcf14a88090160a315628bd12af468040e64b4c9b8c6b6e08c08fe, 0x21880c648df951434681290001240581b0518ab146f25c37a09869680cf505eeaf2a0323a232701c6edba39b0827b1039e33fa431bae822342f400049261a5a033d401206c05828e59b7715628de4b86f44abd1a0119e951, 0xe0baafa8040be5eb176f2c50b86f42aac14b7f150180fa15f2c646c28bec5ee74337aec520fd2a802030a931701bd4283d2a5a1b6e0ff08a1235b9d93d881ce03f575cea82e85e37a6f0febf6720fb19482f3bca2536b5e, 0xdf84a4bd2f1cd77109931068d6db23af925200255e8dde5bdf7cefa264001f364a2520037900b0360a3142e1bd0aa804dc1e59b742fe2a0098b83817a5d57d494e4a5dd9c43eb176219603800009202c0d828e59b7404dc1, 0x5eec22db66b2645eb7e06bdfdc0b8086b0001c37900b0360a3142e1bd0aa972809b83cb36e85f0084a57b018c8d94b358575ee5e97507dc741f4006f201606c146285c37a1552e501382b966dd0bf8a970004e07c0b80efe, 0x530f403608a75ad9c15151d783e88e8c40f6e31c193d2ec64c564e42c0ebac305c206e4a2582528a0034974e0fa0017b6525eec22db66bdc61c0006f201606c146285c37a1552e5013cb36e85fc54b80020700fb9117b652, 0x29e00024e9680cf519ebc52a2f8c73b4c6979e0ab401d01a05a80fa23a2786238329600024801013bc80dae1bd0b9405828e59b742f86bc518a9702aa0e001771e6b61194b2381804ce9dcd83d15e02203327148f500687d, 0x316a4c37a8507a54b436dc4863ff5b9d915eeb8e01bd7550a4f19fd1f211ec22b33b6771f0a9a678fae0423d0f04f931a7cd4753a2a22026d4543c000d2d019ea0a40d8228a595001c7b10594f2c20002491d1f41b04541c, 0xc2a4df69302a5b71218ff0f07b105d0268afd43705d0bd071c83ec04e9b64b0270001ad82c88de402c0d828c50b86f42aa012b97966dd0bf8a97007000bb8f35b08ca448f2381804d82ae0e74337aec520fd10c55004061, 0x5541c002ee3cd64747d308ca43f5f186f18a09f4b0a464ecf41893ce8e038ddb743d882cf19fd1e0430a7be10981ee0b0270003f542be3de406d70de85ca02c1472cdba17c35e28c54b8004aaa0e001771e6b04d828aa008, 0x80c44dea1617c2f0019b561fa09cbbbd70dea14c136201c6eefaadd1d4dfd6286005a78d82b5f7e4f60fc9da01f49c078006d203c07800715b60c1000714fccbb800093bc80dae1bd0b9405828e59b742f86bc518a970009, 0x380dddb89bd0ba179d50ab060fd9c83ca3b02a8536a046e6a864b25a8ed689e8a2a0080c9b0ea00002c0d82801e4c33a07804f7d407800093bc80dae1bd0b9405828e59b742f86bc518a9700095541c002ee3cd77074b0a4, 0x82ccdc078007c6aed4d187000124a280f0020277901b5c37a17280b051cb36e85f0d78a3152e05541c002ee3cd6c232964703009b055c12a8020a5061316a4df69301fef1112952d0db7121e740f0a6b5b9d9a04115d73f5, 0x5c0aa838005dc79ad84652c8e060134abd1a004a280f1d5a5852406428f507810c30e3f4a80d10420a8b6bc02a2f15e86bc0b5d342ded30b938cbabdd0f6032c31ae796a58f89037b9558b496a481cf9b74ed04aa2896c4e, 0x82d2c19b91623702a5936e2927a94551c10c00024930d2d019ea308ca5abca80c8e88c9c071bbda8e6c209ec3fa82f63b7510c3e88ecac4131943d8797c30703607900012404ef2036b86f42e50160a3966dd0be1af1462a, 0xb8f91c0c4abd1a52d0a34f1e04314b16d43416f6985c704f70d70862d47bdb751f51421800049d2ccf5e2bdd03602c04e0a7c7019ea1511ced31a5e782ad007406816a0d3d37a96de4b86f42141e0d71e816e0518aa55e8d, 0x514a0e64cce2023a80004901606c145f50f04c31462a013bc970de85cbcb36e85f0d6b815507000bb8f35b08ca448d82c880f2cf5f1e9680cf51e29511ced31a5e782ad007406816a1390b73c01141b14c6bc0f60a9e8664, 0x9101e59ebe3d2d019ea3c52a239da634bcf055a00e80d02d427216e78022836298d780a889dc75e191c0c5c1008219d6b671f44761b0c4718e0c5616075c16c2e2c07243aa8f9f972ce954b2675bab16c688600122189286, 0xd2c5b9e008a0d8a635e07b7a0f16031517a8bed8e5c7c8f2af46bad6ce825020fa23a311c619326a1cc41c678d27e87500009202c0d828bea1e098628c54027792e1bd0b97966dd0be1ad702aa0e001771e6b61194891b05, 0x261a5a0307967a545f1bc55305bb5e3c00f61b0450861d452d04205402d723418126c20c3945289e6103c00009202c0d828bea1e3792e1bd0b97966dd0be1af1462a5c00255507000bb8f3593061194891b059101e59ebe3, 0x52c9bf9c00c7b86b9e59692d5cf9c3bb96dcc8d5ad865145311082591110aab30512c262608460001277901b5c37a17280b051cb36e85f0d78a3152e0012aa838005dc799335b08b8ebc329123c8f2af46df560b22189078, 0x14da811bab5192c9668b5a27a5668053a2c64d8e8d2908c0002480504c02c04e0a0360a315628de4b86f43c0ce89b95d86c2610190a1501a2084152647a83c08615178af435e05ae9a1187396d7ba1ecc0b4f0b7b4c2e21a, 0x64e1e420827001aaa1b87900012402826016026e081b051cb36eef25c37a255e8d08c3f5f186f534aeccd8a408a120aa0080c262d49b776e254b6e2431fe0c0ec9c07aceb9d505d0bc6f4de1e33fa761fb390795021949aa, 0x52c99c498726db0ad4611796a09c0040e8202747d8468833010b079001a48a68460001277900b0360a3142e1bd0aa804ae5e59b742f86bc54b8038005dc79ad8465224791c0c0461f409de06740d82289826e29701b57f44, 0x61171d7865224791ee0cabd1a1e013ba77360f45780880cc9c523d401a1f54c16e7a01b0453ad6ce0a8a8ebc1f44746207b718e0c9e97628464c564e42c0eb82d85c580e4991b2a0f24a0a79fa8344304e8fb0582ba1ec2e, 0xbd00117286b01f910948055fbb8f35866621960078000d7bc80581b0518a170de8554b9404f2cdba17f152e05be0103800501ebf70a02701e00024ef2036b86f42e50160a3966dd0be1af1462a5c00255507000bb8f3266b, 0xe7cc8c3587057b02c4b33788505c5006b000fb8380700002886cd420e00034b4063629004c06b1407c4514970d600024e9680c544cf1818853b44b1913092055e9100d60024463662409c0000903602c1472cdba17f792e1, 0x360a3146f25c37a16f8045fb8a97767162f85000def01391b2c026e59b742fcabd1ba5852406226850c3bd41e03f4a80d10420a873bc02a2f15e86bc0b5d344286c7ba51cc099e9c8d3c0638e52c16c2e3dc35cf2cb4bb9, 0xc51bc970de85be0117ee2a5dd9c58be1400209804dc15c1cb36e86b2a80203098b526fb4980ff788894a96dc4879d14d1d9090115d73f56ee6f45585d0bc2a9fb3ca8102982523764b346a395949f4eab0ac40d60002480b, 0x1fa5dc37a85304d88071bb67a0d7a39ec40e78dba1ff1e01c0000492343e81315401052830a937da4c00a0ff788894a96dc4879d0629ec40f40811b45046001128480dcfd60d85d0bce41f60234db2541180009202c0d828, 0x9202c0d828c51bc970de85be0117ee2a5dd9c58bdef01391891e58c141ac7d11a047a58524067a81c04286c0f0038a80d12a22795eb83046000f62078361e000049d2d019ea0a423402c0d828c558a07d6f25c37a1e0033, 0x4ec1411ba77360f45780880c44d938a47a80343ea982dcf404286c75ad9ca8ebc28e3e88d2bd018e309e976285391c705b0b8b0191b2a0d703e059281e106c160ae14024e1f023000004819620d61ac00692715d2835800, 0x1e106c160ae14024e1f070001913052e1cb191d7cdc45e0bc738e4a62e1ac0000b0360a011b46bf4c141180009202c04e4401e06c1472cdba17f146f25c37a16fe2a0084c97eee3df992b7f2eee039c732f0262fc0f2c614, 0x7721e40038a0f21e4003c07b80bb4eb991584fde9b3a3821e400049db8f50070210c3a59c60fd1a2460a8151706279d69429c8d35e00ac75c171a39600b6b0195323de406d70de82ec02c14628c541b02672cdbb03e05928, 0x51cb36eef25c37a1c1918158278b03ae75a16c2e0700c440cb10560f299eb62c5198e96489e70ac00024edc7a803810861d2ce307e8d1230540a8b8313ceb4a14e469af00563ae0b8d1cb005b580ca991bc50f2e58b49bf, 0x1d83e9b3a146b8f76fc99ec7102cbd337c9505d770f64059c60c08c0e000024edc7a80387ebc069a2140581b0518a31506c0c3a58a815157a15831000093b71ea00e1a339030e962a05447ebc0042d1da6801016026e081b, 0x4f607f2301f0001254b0fd780084688952c0eb9ee05b0b85a79f3b964625841800093b71ea00e1faf0005809c88d340d828c54d1b142e0de56d8358850c3a5868bc52a054570b470997a16fdfb6fc08c07f2cdba17c02062, 0x1a239de015178b390360850e0468510df6ce851ae34f056f748c98133ca5937e46884bec4181f2c08ef8601f0001276e3d401c34672061d2c540a88fd780d1da6b8e7b816c2e73835cf4cb543198807c0f800d2407c0f800, 0x1fe0f4a96863b2ebb5b9bd15e701d513d378e044300027ce9dcd83d15e022030a47a81b042b671fc1c00004901606c1462a012d1b142e0de56d835b7e002b86f42dfbf77eb2260a957a376e3d40c2d35a380ed2c1307e950, 0x7a8547579500fad037a9877361b0428111f41e03c0000921c043130115a587d4066b8f51e29680e000024870261a59c640627af50ddbad1fa344109ec40ef01e2f4d0d82148d41b1140033a19bd762907e9540101854986f, 0x380ea8f18393ec728966382e868e808390001241462ac501c2fd3466fc1e33a19bd762919c0fd0ec550040615261bd428ff07ba18ecb613d9add9e0af0dc7001c3aa3ec728de6387025d0d192ba020e0000490e04c34b406, 0xd607c380380724c34b4067a8545a51501901f4dd9876e9b51cd9e31f4468781ec40e7fc0f80001606c14628c54b83795b65c37a16fdfbbf4d1807f2cdba17f3a19bd762907e8762a802030a930de3fc1ee863b27b35b8af, 0xc705eb25644c54bbb38b17cb1bc970de8261a5a033d42a2d28a80c80fa6ecc3b74da8e6cf18fa2343c0f62073fe0e4006dc7a8d2c0734c1ce0e00004904602c04e4401e06c1472cdba17f1462a5c1bc970de85bed1afddb6, 0x2e98281ce74337aec523381fa5500406152668c5c06f50a3fc1e95208a120ec9ec40e701fabcf754175f61bc7eca25368aa094a9d92d0156e4ae8d06b0001240580900806c1472cdba17c1180fc5007c996fcdfdc0781703, 0x3462e037a851fe0f4a9045090765b09ec40e701fabaa0ba178de3f67d82a9c0a894daa9e80ab72574681c00009208c0580900806c1472cdba17c07e2803e4cb7e6fee03c0b81e382f592b2262a5dd9c58be30cb1705755f5, 0x720e4003690720e4003d218675f470390001241180b0120100d828e59b742f80fc5007c996fcdfdc0781703c705eb25644c54bbb38b17c61962e0aeabea5d30567f80255b3c0380721af3a19bd762919c0fd2a802030a93, 0x6ce5d54b58b1faf002e1ae42816ca83d32d582937e8e5bf850314c72201880004901606c1462a0139100272cdba17c1180fc5007c996fcdfdc0781703c705eb252eece2c5f2c0380e1bc970de85bf8507d11a0c41140038a, 0x19e20ecc4425ba2805124d7f116aabaa703e0000581b0518a804e44009cb36e85f04603f1401f265bf37f701e05c0f1c17ac94bbb38b17cb00e0386dc0c3a5b792e1bd0f51a6b47098038a3a791a3392e0aea2e8e381c845, 0xc51bc970de85bf8a80264404607c996fcdfdc0781703c705d0bd2eac957d57767162f963186140701c36e3d40c2d35a380ed2da38260fd1a29e4a3a1e072f027200c71c1b04285b08ad71b398133c5d5eea964df62cb4862, 0x7a8d1da681f0120387ebc00aa02c0d828c518a836061d2c345e29502a203f966dd0bfbc970de85be01042823ca4456f7e145ec2f4bd63800abf411800092a05ae18133c652290230001240780b01382ae081b051cb36e85f, 0x997a255e8d718d6dc11941e01cc801991f027415cee4a2114006385fb98177317ce20e400049db8f51a3b4d01608f2c08401391c0f80e1faf002a861d2c345e29502a206d70ef20997a084b5b1e04308c90007000024edc, 0x78015430e962a05457084cbd0114bb19d89702cca0ec0ac1140004900806c05828e59b742fe28c5403c11e5803e02723ae0b62bdc1c97adc615f38ef2bac0076e3d468ed344200e1faf002a86c0c3a5868bc52a054473ae1, 0xdba17ef44abd1a0101cee32e85e82ba79ce2c5c228a222837c88119056dddad97633b12c969943092c9c1ceb3a86e8fa0ac13873aadc983720ac00049db8f51a3b4d01608f2c084de406c14628c54b82eb009c8e07c070fd, 0xc518a9702e100808f2c647b62bdc1c02b68d7e802af9c71710bd2ea6019372fb170460002481f01202c11e470360a31462a5c16c57bef2bac0076e3d468ed372c08401c3f5e00551a339030e9678a540a88e75c213007f2c, 0x2d23c08f181328f6ddcc234dfcf88689d1f6c8db3c4112c6ba60bd32d4114006dc7a8d1c0700c1a339000d863e2842ab5873620e290039000da4e9038001bc9a35fab6cc157be2e0560000f80f016026e081b051cb36e85f, 0x9202c11e2e01e06c14628c54b800f82b008bf76e061d2dcb36e85fdc998177665de4099ea00e054b86f434d68e1333894707375813b051faf01c705c0b6030460090aa1b068ce478a540a88e704382a55e8d72d62392079, 0xad45d8d41c487f130eb1ba2924b68b02700012407e60db8f51a3b4d01606c14628c54bbb3888c03e024070fd78015430e961a2f14a81511ceb877904ce59b742fde8957a3402423150479ad97635102a1f9914653bc2b000, 0x1faf002a8d19c81874b3c52a054410ae1de413007dc1e59b742fde8957a340262edc8bf41302a22798177671cca230a380c71c16c2e039bac09d82df508aa59339757b6e55d6b672d2435dd7331a4c8f990561e033049b5b, 0xa0f5b8d8a16ac8040000743186b4d889881b06494057001cb36edf55d37d83a18c35b144d88982510642b000d2404008000d24fdc22800d2d019ea3666b65081c80009202c0d828c518a97001f0460af6e3d468ed340480e, 0x2a0544b001f04ebdc0581b0518a3152e00460ac363c51ce08570ef2098027055c1e59b76f42df1e03b0663776ccd6c1cf2415c01cbb2c008a24d4b267e66e4991b2a6daf6c081553b61582be4204c0a889b05ad5634e22ca, 0x3e0242abc504206d70ef209802ee0828e59b76f44abd1adddb335b073c905710d00e5d9602964cfccc28c0a6db095edb9d2924b4ca155920e20f3aab74a911628070001276e3d469a0387ebc01a3391d705c68e16c30e96, 0x2a054410b23655cc82b0b01f4435e9bb18146b86494925a615d6bdc82d0694b2673ce4a1edba53b6b15222a20ae15c001914233e82b8006b8d9ca0056000124086dc7a8d34070fd780346723ae0b8d1c2d861d2c540a8960, 0xae1899586b35ceb4a11c170415c003d37068d8ca40a87a27435800093b71ea34d01c3f5e00d19c8eb82e3470b61874b1502a2581e28ad160ee5e996935cf71b3a961a418800049db8f51a680e1faf00360d19c81874b3c5, 0x75c171a385b0c3a58a81512c0f14738215c21442bbba2d2299eda9672c1e79c73e328c8e26c0a21e2e84eb6787a6b9e9bca2d484962b6ead69f828800093b71ea00e1a3391d7061d2c540a8b4d0a23f5e005c68e16cb00e7, 0x1a3391d71582e01702d9600d839ddd16914cf6d4b396e71cf99bb87192e75d69ae794b742b9b50c41880004921a2e84eb6eb454ed3f212ad6188000490c3a58a815181d058419b388215c00049db8f51a680e1faf0068ce4]
private def c_0_6 : List Nat := [0x718e08ca06246c2c195f51382eb5c897545615dee0ba36a2745353b00e00024edc0c3a59ea00e2a05440fef2036b86f44abd1a02c14628c55cb36e85f0137070534d68e1307ebc00aab801182b04e040038512ece30ca382, 0x7a68ed2644100e000248fa21a2b1c19813290380800009209c0581b0518a3152e003e08c15edc7a8d1da680901c3f5e00550d834672061d2c540a88e75c3bc82660ab83cb36e85fbd12af4696075c16c080070a25d8b8158, 0x5c37a07800900f949a3b4d03e3f5e00550984310d38c3025b4360d19c8f1655e8d8150387d3672eaf742bb3702000024edc7a8d1da681f0120387ebc00aa02c0d828c518a836061d2c345e29502a201c082146b82acc0994, 0xb8d1f6985b0d8346723c56ce990baadb7baa5937bdc2d3cf9c382759433dd20513dc15c0040e8344b4288002be52430e960467b8e3ba4adeb7556d9504e0034969a04600024edc0c3a59ea00e2a05440581b0518ab146f2, 0x718e08989810204b60b0571f4144139757b6eb4b49e7774cac580100001276e061718f50070d19c9a58a8151e59b754b26f72cf70f3969e7ceb5c39ae3dcec9d202759409c00049db81874b3d401c540a8b8c302d347ebc0, 0x78a041ad993de406d70de82ecddda3b4d1faf002a84c158f4d1a24b87a09c0004901201f296dc7a8d1da681f01c3f5e005501606c14628c541b068ce40c3a58a81515c3bc82660ae59b76f44abd1a3c08616d43416f6985c, 0xe66031603db72ae4822b9d646db4ed9554561449415b0ae86a0d0933670f4038001746d44ed3f42c8f2b7bc9500b76d385700103a298ba36a2754044142c8f2b7bc95941440004903fb7030e967a8038a815101201f290d1, 0x52c01c006dc7a803868ce404eeb8ba80700e00024edc7a80387ebc00c3a5868bc5020d99bb82c15c07ca815101201f2935b327bc80dae1bd05d805828c558a07d03968ed342a86c9c839c1084cc15cb36ecabd1a16f6985c, 0xf6430fec160c4003556df0ae000248e41caf2c28800526cf413800092e7c7e95029434410c062a2f17a03501cfa05a66806970073c15602000024edc7a8185a6b4701da587e9501a2f00a8bc59c80401396075c16c03f24, 0xd80b9f92630c5948861fd4f92402b800092040c387c3fc4360d062000124080a430ef8d9393c04fa58643740625a1ca378082f38dd9bc0a2e6cf60fa06aa1437bf673cb75f93f54da15c26062ca47f886a7d92815c00049, 0x99a3853a94e3ab980ba1a3a0c0780005d720b84a4a0f4fb106e381e5e14c6e205203c0025441a9280783100009201c083e304ea140f80901606c1462ac51bc970de8d2c2919383119061c9e1bb6e83e9cd9e31e07b02bb56, 0x75407cfe9520de765d71bc155bc80dae1bd078c05828c518a8f613050a03c04e0ae59b742fae0957a3402169094d15fab3564a1b8ec05d0bc3c06493d306e41f602f4dad78310951a007a86490025058295c45e0bc47be71, 0xedbd0739b1554cc4849f6004605d60e600030e86d6e5d035873becbdb1c00504c90cc5cd50e60003d1d38381cc00541ace1ace984383810c003691821ac0004900e15c308107c609caa0ff011a55f683dd0dadc579c0, 0x75c6f0556f2036b86f41e350ad8405828c518a8f600f01382b966dd0beb816fcabd1a078193f63b8d7c2ea5d47afd5c7b7a08f610ed890534cf1f5c081f498d3e49492005466c1aa101fc1d95f36f81ea92480861ccae01e, 0x6c207c05809c1406c1462a957a340f10c3c02e84eb356ee778251dc7209751e85d0c0cb1bd3f5810cf0d51db18ed669fd522b865a6b01e000124038570c2041f18272a83fc046957da0f7436b715e701d501f3fa548379d9, 0x9ad3a108aab8f824a1e853c0e220d0c3e90828c15a713a2a8ab987800011ca4a0f0e61cc004d65574ae3e0cd0e60024850819a11c000490ae020aa15200e041f18277da3fc3783d3b2eb830e95d0dadc579c07546f055285, 0xdef8c2b8272a83fc046957da0f430e86d6e2bce06f2bd0ea8f180903d9480f9fe3b2549d71bc154129fb0326be177051dc47afd4edb2c53431d428607d698c86a5d6f46aae097b0e66dcafe2ac503e8356465c0b7d078d7, 0x7d698c2ebf518f828edb8f47ad7c351fec8c78cf62e0957a343995f0f1252480151e024866c1a6b214f038883430fa078a314437015e53bac745102b3b193ece72b75453541580009206c05828e59b742fcabd1ab8403810, 0xb88935782f14d4f0738d1640810c0004903602c1472cdba026e085700e040043e3d2a550a90277da3fc3783d3b2eb830e86d6e2bce03aa3782a8250323b8975bd17b35407b2901f7eccb14d10dc558a07d6f25c37a142860, 0x15e701d51bc154129fb060810a15b0b2c6780acae009b820c8ee25d6f45ecd501eca407d4d10dc503eb792e1bd0fad3185d7ea31f051db71e8f4351fec8c78cf62df9292400a8f012506821b590a692303d5211068555c3e, 0x3c6010780926b30f439853b7b71303d525e2220d0a1187c1e2a0a504d496670d9c2ce14c00692c7c1e0006928da1cc0004903602c1472cdba17e55e8d36f8a82b80800e041f1e950de0f4ec9542a409df68ff75c187436b7, 0x8635d079b72bf8a82b80800e041f1e950de0f4ec9542a409df68ff75c187436b715e701d51bc154129fb060810a15b0b2c6780acae009b820c8ee25d6f45ecd529a0bafd463e0a3b6e3d1eef25c37a03501f03d948ff646, 0x920240f65203e01c083e30ae09df69540105483783d3b2eb8308ffd2ba1b5b8af380ea8de0aa094fd99629a21a175fa8c771e06c05828e59b77792e1bd01a8ff1e308614e0b49f03a10c0004903602c1472cdba17e55e8d, 0x7a01c0481eca47f8aa152020f8c13bed1fe1bcecbae0c3a57436b715e701d51bc155bc80dae1bd078d42b610178281472cdbb8a16fe2a957a34250327ec771af8606588f5f5c08534cf13190d05657021847acc83c15800, 0xdc7607813d7eae142e85e14c325c83ca810fb017a5d46e9b53eb5e087240310121a105a86052079712a5af05e23dd2467193d335061d5cc05d0d19f800e00024e86d6e2e84e90d33f52dad15932b3482180009207c2b808, 0x5db79338ae25dd8a80480009202f79004957a340dae10517a396628c55b742f809b838280781f00e041f186f50a09c2b954010185f6e951fe0f4a96863d87675bbae15ed84e03aa3c66f05501eca47f815be1120cd592848, 0xdd00f00039b07a0360302b00007b2ae5703ec6014000cbac418966603e00187b17cb8078003f06fd6f007aec016072f325c4cd8c99065525ec3f2e01b00002c0e009b90fc2de3bf45403c006f200f79af3aeb5c378b13e29, 0x8773ee404707cea57e8ca46a3573766f62fce9826fbdc77bb7d2f2df37bf08625e8cbf983a24c6e148290005d2b8b12852000df80198008e00025af56fc10c0019b261a5a033d47c6d881383506a0036e00e078038003ee, 0xcac02c655bcb779083005fe62356e1e5e040c412c63c2f4b1f34ae90c000189ae8c7818000260b7ac7b1900bb7894d7f671cdd92c102f6b9e17c005bdc6571394a6063d6f02905300815c002606fd6f021afdb9014c0000b, 0x42f8c13f29d2c291938c830e4f020b7423441b6391e9481a07687384c20034000d550a839800092084c391a01c0ad429063ee189f082d7e4a253b4970c40002482101c0acfb98720c21c3ac1d0c4002dee32b89ca53031e, 0x78223c4387f000013210730f4bcb37e6d5febb6ffdecbfafc12e3010f4001da004bed7bf01bf0194c5d2e30f004153306594601e8003b4008baf94dba5c57daf7e037e03298bb0f0059832cdc860c1cc0004962ebfaf7db0, 0xd0dadc57e951162505a08309076043bf53401742f3f67214ca0404a05e77992b5e1da4904540b106001f70d91b63772a88a000187436b715ef8c139541fe0234a9307c2d14250f91007712ea56aa820c0038a5682000029c, 0x9076043a894ec0c1fa9a0a34d782e85e282519fb408574326550db14743e994423a2afd64017b42efc4783000194b07aad11e0002483dd2c1876e2073ee468834a4114000248082a854810be304e3fc379d975c6f055061, 0x4c032b2b5bdc65710058d5cdd6f3948040a56e57f6426fc8d497f3adf7beb7cf463ee1a030e86d6e2bc1086f3b25500415275c4c14dbe304e3ff4addf5c2c5ef7aedc16bdc3d5b050a3603f9bc3cc71455083114ddd4d371, 0x5603b3a0a464ca6c181540101847fe86d6e2bce03aa1b07883f830000011bf5bc4c032adee3246b9b897f3adf7beb7cf46b89ca42900b1ab6e57f642042f8c13e563ee1a0aa0080c3a547fe86d6e2bc181c07540c000049, 0xcffb0df12c90ae001a3edcd6fa2f67e7de76daf9eac9d22e8c2dc081ca173648570000ac0703540e0c018000092011bf5bc4c032adee3246b9bf9d6fbdf5be7a300b0af6e46a85fcdcc5ef7dba0c0c7b2b5c4042189f1a85, 0xd21d302b85bd0da6f5becedd7d0964eecddba91fdbc87f9aa2016a66c0d602b800d2101db1ebb0afd31ce05beadadf45ecfcfbcef9ee91d90e01e46b5810e99e63c30b6001f12c90b60036e39c0aed33a134b6c99e33e401, 0xc42b9c2d80001607007aec1aadf9d4db919406ed6a66bccb84368546279bb103175fcbb6f781b00002c0e00f5d83546529d036b841406d63cc4d29e56be99bd79deec0ebe01839f0aeaa15701b001a482b857000d8f5dc07, 0xbe03c0005fcab95c0fb180be0018be70cb894d8a05f00002c0e00f5d83546537e7537982a488caac5f376706028cf1e2e80a800005de7bcc07007aec1aadf9d4db9194c782a253cdd9bd8bafe5e77bc2daed0a800170e20, 0x5fd948312f74a98f18906200193576233ce0188006605d80080d8006fcea59980b03973edc81b01e150078000a8bdb293085ef8f02a000c858ed7bb07ca41500001b01607007aec1aaccdbf3a917c3282a746df3beb7de67, 0x3218b220680ff929760020c40017f06d5fec612a07f0019c7382ec0da002d901c4af90b1863b5ca06d8baffce19c576068000df9d4819b64baee985403618b212f75ff939df2ecbb81880037e7521500d819b64baee9af6, 0x666df9d480fb640657581cba6188345ad1139ab342e6bacc480780053a1a1f18271428eb4b0832fe1a0001744b268e6c083000a75cf857550ab8340006fcea6d901c5d60643128bc7022735b105cd758310006fcea6d92eb, 0x1efc14580153ba59c99520c24c34a97f75c1d8314fd2063e2d445d1062180b44081a2640b00006a1b80b3e102c0000b04e7d60580015d56f66443000106a8abf9ce56f35441800b0283ca4cd61060000702b10c4f831000, 0x6a09d059f702c0220303119029193982376dd0c38413fa78c860f020c4776395e0ec9c60a84e09805800049d78085f18b104ea15f080880c0c4640a4304d1dba02e3c63c1f94904c6138000497c609d1d02b0de038ec835, 0x3263e02cc4b0980007ee747800b810ebc73f018051502a2131c900a000fbb496e909800024868b5ac419980f7e1707712eb1139a189257c88a2d846525ecaab0adf6c858d00e2e6bd2b8e4431fbeb6f57c60f7c6a141580e, 0x53ac432228b6119497b2aa02ce7c7e950294344108100aeaa2033c0ce9d00a8bd09c9af347055098032c19033e354cd78940473b4d989d41f2500b0000920875e0101a3391cfc062a05447ee7478000405160da642098da8, 0x45124e9162e84ecfb9dc5f04780035e49c4188a00003c00a9d2a8529499302fe0511d06210735d9c21f10e000009031f15c037000602be6e20590001a2d6aec004078270000921a2d6b3301efc2e081cdc495d75801, 0x780f0000af01efc199e4409da5993c06d5e2484900053a03c373f0667910345adb83b8975801c94c5c0f06d0b36cc491f112a08cd79279ae248004ed47c27675c8b310452460950001b800d701be2281188f9173b44e892, 0x19a258001492bf66c4a80000240d0fcd71240019980f7e1707712ebc8813b253170da166d980153a0f15095a789a581388747440c4183c000ccc07bf0b83b8975e4409d9298b86d0b36cc6b29d0dc21f4b09b125018070e7, 0x7dc2704e00058cb316b5a41380005789512c2784e08b41e9c66b4c854434c4c53e12c0004a89c13c83c7c4d69082e84f00015e27138cc8b3234c4f00015f66e659b5138000248af50af8c8a11123326e599de4c2e424950a, 0xcb18c7238d6612c22e264409d9298b81e0da1657fdb395b8658c83c550504a31437c61bd4282b01c0d413a0b3b226d069540101874a8ff2a5a19d76b715e701d51e3124258faab2588272a059954428938da69966d40b000, 0x56433aa01b6144139079491af35a68211080382d50ef0800034b061d0dadc57ccbb34780270006200632c0660780019980f7e17057586802cea532816000ccc07bf0b83b880e068b5ab9af4ae35d62273431f4ae0054e816, 0xac3780e3b2f8c13835d2ce4ca9061261a547fbaed0c18b5b8af380ea8de1e31541004acfc55a845fb3859fe5982359c08000024b932a4f8c13835d2c3fc1586f01c765d7061d2ba1b5b8af380ea8de0aa50a248009f5, 0x5420c4640a43040e8ddb7430ede27e9bc1583e028da80620015400e75200ca1946282ccc07bf0b820712bee25d76cd82db45c77d574e408e20589cdf65bebb33226553a0f00db175ff91b270d65eebe7065c408026c04040, 0x1544c031305c807dd42db409c0c87c82f094325a2bf5708d78480770bc63db44087d9208092bf4ec352c60590000ac3780e3b2f8c1383560a771afb904ba91c6485da9efd50c84e0001241586f01c765f1827002a7404406, 0x4e7dcec840c891d7276525ff98105831d2ce4ca9061261a547fe860c5ade7e8af2063e0e05a8755174f19fd0b2dddb810623a9f131ca5a2c7a418800726549f182706ba587f82b0de038ecbae0c3a57436b715e701d51bc, 0x91e2646a476a0e9355fcd70dc1000002706ac159a9de094771c825d48e176a7bf54321000004966603df85c103895dd4ee25d76cd82db45c77d574e408e205801939becb7d76664002a755414128c50df186f50a0ac07035, 0x7e1707712ebb66c16da2575c77d574df6c809963881c002a75cfbc4d2c8941eb932a4a140703504e1849817fd2a7dc7f9d9475a19d76b715e701d51bc3c62a8200f009c0c87c82f094d15fab5e0ee179b44087d804832a76, 0x74de0dd9bc50ad8428841d8e0d4173297e4775cf02e000124040a430f018c106f7c609dea362e8edd00702b3b20e9bc1bb378a15b0851083b1c1ab05002d7c19ef5090045fac9c0bab3c5052f9ae49c08800092ea59980f, 0x66603df85c1753b8975db360b6d171e408e20712ba9d7c61bd4282b01c608c3b6237609cfb9d920dd1cf1a3a6e83c00882e7c23a1ab02d4ba91df954f3b4864088000920205218780c60837be304ef51b17476e8038159d9, 0x5a030084e478b019ea0e72a09941703c036bff272f706652411d8224e8443c6ca05a0000088f9da6cd07d1d35e49e6b833000006a9d833e20b800021d783f5e0147c959818405503191f2904c05a00024c067a8020522a1, 0x5c77d57493906210004406542f50370112a034473bc505a6bc4a02311f3b4d989d41f2500880001efc1d4b33b83b8975db360b902388160076d12bae3beaba49c831080a755086e0220875e01c5d9992fb2df01029068bd0, 0xc1401f22318c94bb0010310018e016afec899097baffc9c0b40001102cccc07bf0b820731de6405ca2c90afe0360b8006640780b417000cc18e18bafec600b40001666603df85c1dc495d75a9d7531c401db35d8c16da640, 0x5e2aa0a9dc6be1a92e8c9120de81e000093addcde867a818473e96148f8c3780e30ed88dd82741a7fba391f21a78dba49e1e00cc0001102cccc07bf0b82073712575d60b972e380360b436e4d5fe953210315ec0b80000b, 0x6cef74ca48b8142899bced82c6cc200000923c17b6520662bc1e39f1fa528688217819d3a03d0d78c8d9505511a15a1191f078000249051e02bdf186f0560381a9826c409d939d980c3ff4a9523801d9d73aa6bc6f0f19f6, 0x83efd4f19200bb059b8b900249f648012001a59e202773ee4c7f93044aa69a28c708200024b3301efc2e0a570383c17600209ec833783315fb8975a9d73e3f4a814a1a2085544067819d3a01517a1af03705511b08c9035c, 0x66a31463c061ffa55143f53bc175c803c0001259980f7e17052b81c5d800827b20cdebaf712ff4a80c57b6520662bd8d488b7b7747803c080f8c37a850560381a9826c409d939d941a7fa030ffd2a548209c011c1f8243aa, 0x94288506b609400057ceb3628f8e70989db24e4495f35e37eb284a00012457b777e00054e83c73e3f4a814a5510181c9516b61b88398c9122886f9129d75c2451b139c8409bc98080000248af6eef8c37835304d8813b27, 0x528064d5241ae0480004905cbb00133301efc2e084f6419bd2b81c5d7b880b0115cb8e17fa540639097b6520662beeeae35d37d40937723f88401a9d73e3f4a814a1a2085544067819d0a8b5b7a1af03705511a632118ec, 0x5d800827b20cdebaf71016022b971c2ff4a80c7212f6ca40cc57ddd5c6c6a442e9beb6f57c607aa2bc70c2fecce00c0937723e100253e30560381a9826c409d93b3541a7fa030ffd2a1a8444b13801d8ef1e33ecd794e457, 0x5febd997a54ca4c4984dbd0520002482e5d8ccc07bf0b83b8827b20bbb9bc010030220580e2575d6a7572ae9c7199d7fa54c840c57b6520660485d09d36a3f08553f28c252b7a711af30009000092ccc07bf0b8295c0e02e, 0x80000a4a0f15e03df833353a1b843c8b64e28b57ced0800005d09d36a3ec8553f28c252b7a711af300148000220599980f7e17040e0295178e00c0180000440b63b05cbb19980f7e170427b20cdebc40101cdc495d75854, 0x7e0ccee0ee25d604b1d818c881ff1c01c09ec8337831cb0078148afc6391c6b2f16037d2eeae395b86588dfd41e52538840550504a33e30dea141580e06a609b14d604ec9d34a5f41a82e030ff547a56920321f20bc5357a, 0xc6391c6b2f16037d3715dd5c6bac01016c779103fcadc32c46fee38cb095d4eaa8282519f186f50a0ac07035304d8813b274d297ceca0d4170187fe95a48548e01de75cea8780923c69c02500053a0b9760030040580880f, 0xc7007027b20cde0c72c01e0522bc2004a0dc21f4b32780dabc2609435f250119b39173b451040001a5a0306e15e0042612704722c515401be1300000110735cf884c0001245781101efc199dc10380b97604f6419bc0c031, 0x2db8975e3bc881ff1c65803c00c00a9d15e0a4202101ae1336e01013732d498a21be8eaa00290002bc07bf0002ccd4e86101aaa03757011437c11c8b0980014e82e5d800c0101602203df8333b83b8975812c760632207f, 0x3c2244184a4d297c148461af458a41f3a24058006924460a40002e5d8ccc07bf0b8213d9066f022070090180638c7238d6053adf433d40c239c4d80e0240000880f7e0ccee081c05cbb027b20cde0480c031c6391c6b002, 0x422a652fd7b03c0019980f7e17040e0120ae0392baa1d2c185e20277263ff4a83507ba1b5b8af380ea8f1a253b2549d723a05cbb027b20cde00906a852b4bc40181102db897580153aef98d658c62bfd80a8bc717f449206, 0x3c66f055016910c052a642062c600c28bc2ab9574af63ed99f2901e08040cf8cd70220001e80e3fcf134b0277263ff4a8350c3a1b5b8af380a1441a694bf45938a7da24dc5f6201d474901784000000414a1008c35e6c083, 0x36bff32aec09f9bd900180001a2d68160019af350680240019980f7e17040e6e24aebac00a9d0220b97600309e009902f1cdf774092a10ae569e269644a0f54280e06ae4c13861d2a765068ff2a48eb433aed6e2bce03aa, 0x753b8de6bc6030c17285f4b851636b018001706d92fc03000346cabb78e1833811000ccc07bf0b82bad2bee2038044092e502c06c0c5b375203c0001102c06c0c3a98e2c1401e405d8bff3281b0000459980f7e17071e638, 0x7b6ee50e09f2373101200061b81d4b28c7b6fa0b48bc5bab4ad382e00003ede1f12060054ecd72fe568a0e96a81018221270f14381c01e0019971e2ff036002dedbc769b0b46dc9c9f81b626e795772975ae13018d408db2, 0x53a0791d14647025149b3dd2c291f1a982dcf42032a12a20435e3c09c9878468247aa5ac8413145c6b63623f048000248a47802375e074e800434b30dc0e0cc57eb5da603017079e71c91ee1a9328090781052d3116fcc21, 0x872c2733257b920cc5780153b01950bd401aaa2b8044ae21ac1c50e35e49cf41539692bc8102e00012407dbc7e1b17903a9b65b0b62018768bb1f281c8687240b6605ff9097f5c95ed93586dcb5c606e1cb09ccc95c19aeb, 0x92e7c57d9c2ca380224d010c40a40838000e7c57801ae037cfa844b386e2bfcc816e0c4006c2d88062e4bb428697e8cd1603a0550d97e8e61a80a80009203dda2ecd8bc81d4816cc0f96de3f0b640721a1c90360617fe42, 0x36063214396137d2e4af6c10bfb26b0db96b8efae21ccc95c198af002a741202e73ef134b22507aa14070357266081397fd2a7f8eca0d1fe5491d1c075cea8f19bc15405418ab21160e0dc57f16ea9e65032b0a1ac12000, 0x9b0520e03ae552ea8189e33793940a886afe37c5bcc802a000248af7c609d42bf00028611f8999900c451031000e2818831000a7d1d55006200007dbc7e1b17903a9b64baf616c402ced1766607ca0721a1c95fe9524431a, 0x2614c444c9de5c11c24e9ae0c40000fd85b100c3b45d8f96de3f0d8bc81d4db20390d0e4816cc0bff212feb92bdb26b0db9695e1c83315e06d7580153ae7de269644a0f54280e06ae4cc10272ffa54ff1d941a3fca923a, 0xd88061da2ec7ca0721a1c902d9817fe425fd7257b64d61b72d71e210370e584e664ae0cc57aeb4a80054ec88be8c68120294201180a80880ca845232701a1f54c16e7a0aa0a8ebc7801bab861e11a37c18c899d82600a800, 0x3c250d78250533ae7c9ce062034001c816f24c188002baadc9550b05200024a382f85c22643f32861517079890eb946025d6a171f50250001b8578010528402357006237e44cec1300900004901f6f1f86c5e40ea6d96c2, 0x12407818768bb1f2dbc7e1b17903a9b640721a1c902d9817fe425fd7257b64d61bb0b625cb5c781c0dc396139992b83315ebad2a00153a022032a1148c9c0687d5305b9e80105505475e3c09c81b83a61e11a090171f1, 0x75c60857e95380ea8de0aa0020795b8249ae288f8cc8afe2dc0f00073e40c7c0860480000f08b04865c12c8116e2626a81e00029c35cd804a00000cd79f22885bc800480000086e9af3e4511f116ea9e08d70064f5c2c01e, 0x66c25868afccd72d71ae9c0f54710df5c1005406b9f789a581ea8501c0d5c998204e5ff4a9fe41a3fd1d076380ea8f181e28697e8b27d6e2fb08fea33e40747817e66a1a80680073ee4ca93c404e0d74b0ff07a894071d9, 0x5ccc22e681500003df2dbc7e1b17903a9b640721a257768bb00c5c95ca05b301c901a1b57f02dc84c357be5001a0002480f768bb362f207536f1f85b24ae07172816cc0f961a1c9037b0b62018b92a757fe425fcbda1ce4d, 0x95601c04e8d03979af382008eb84c05c1b9ebf709629b72c792c6135c40340000fb78ed362bf05d9c81d4db20380340901502c06f3200d00003407be5b78fc362f207536c80e434768bb00b6603938ed7f01b001b0b625c9, 0xbce35570ebd02d9bb386325ff6f6446424fe62b968090000357f0bb0e616c0b000b5a5900480001bbc8024ab00e0275f68dbcc5e8102ebbf060029807001a5898015000036fc012000035bf5bcbe38297a80f00003779004, 0x1958880da46cc19c577253631846f831e1ac06c0000d00e026fc2f5c140f86500b02cbaef3746df3beb7de67cb217c0d800cdd8c80b48802c001da003604bd6e401600001c06dad46382805b0e012dfae46e34cc5eadcde6, 0xe03424df804d88829a465d7982f32ed62e73316657bdebf80e406226735ea01e07454438824038001f7050048000e602637c0aab501e000baef31cc04ce7f4b22507a0388218b3b21c27881c00001c06809bf0bd70503e, 0x3401b7ebf0bacc0043bda0800e0250018986f01c00003403809bf0bd70500b07c3280d81c24c09575f29b90c818e8520360000380d0137e17ae0a07c3280d80b03849af325ce8cc837ce60dadbe98befbe7999812800, 0x487a19d76b76c22be149c0b08121d53eb810f854d1e341898d4a6a30d54580e97e03a0000380dd8bc82d6811dc77c40d80000e03404df8c4406f8480300a096f35e8b6602d6fb05c14997163d1c800810aaf7cc171d77009, 0x4e7f8869e3418321ba0f023d2781680001a01c24809036ed362f2048d983116c2d88062fc5bc07d8297d6d661b94184df45c379af42dfc58bbb38f1eb9609ae4b9f789a591283d50a0381ab9304e184986953fc7647f952, 0x23c5a453423773cf87190d6466b84fbd38825a91c36e8d8a290957805c00006807093019ea0081480240dbb4d8bc8123660c45b0b62018bf16f01f60a5f5b5986e506137d170de6bd0b7f162eece3725f182b01c608c39bb, 0xd880600ddf8b79b179003ec14be9da246dacc3728309be8b86f35e8cc18896fe2c5dd9c468bd028ee382e4062a05475a821d780304606cb921f2723c5054f531b2f77a36c78f5cbbda09800a9672c1e7923dce70604ca0f0, 0x61b94184df45c379af4660c44b7f162eece2345e814772a08591f32e3d72e723db2d2f7133ebc018ee8040a4118f16031502a20a9ea0e7c6c2a08f1026b72d8bb1a81270fc1880001a1240381d010290168fd78004004ec2, 0xc44b7f162eece2345e814771c172031502a3ad410ebc0182303e4e478af52e5c238763c1adf242ec6a1600ae826c8d9509325d0fe0f9ba0640000380d092074168fd020027616c403006efc5bcd8bc801f60a5f4ed1236d6, 0x72af6dd6b672d24347d3dc77499c6932306308c190f0198c71add8dc0e6a16ec1374a4b8f6c1a0120000380d0920240c01bbf16f362f2007d82986e50b92434040a405a3f5e0010d85b117d3b448db5984df45c379af4660, 0xe03424809b78ed362ec2b920600df20d897e31103e48d82b306d65f4c36e5e506137d170f1ebcd7a16fe2cc34bbb3881d0110188982d148f507e9501a20840802a780545e2bd0d793903e06c28e2300638ed6a17017175, 0x1e32ade043bf00758331e62795b3422c62039b34dbe5d2baaeac05009790100190000118f313cb58c8410cacac8cc0f804000ed002003032bd52d5c10080000481bb7a12d853061959573430f03a00006df1c157b40d800, 0x88000048280800000780b5d7798e65bc77e07c17032066102690330000e12504000009df18210700001899206600018904064000520310000a81682e05c0035534105c0000803505a000308a40540000a81903e00006809, 0x3984ec2304c09c1402a05600013c0a8510a8000e61cd37d5b42880009e8982800006a13c0001530c1380013b09413000015070128250007dc128250004b6b729e84a0004ece602e064110230460013529e96708c0001c25b, 0x61017c0000960e16c0000f016baef30125c832b2964ddaac5d75057caa1602c80001b843296dd0b04cedbf2c5e578576afec1b9097b8580018432931eb7cbe2e25ce600c6ef0e4d5db7fd7bafec84160003155d56bc2b800, 0x1e02d75de6024b92de3571941002b0590cbc9f940680d59c4358005fec61775f00d4000068bb0d000006e0d0ca0000780b5d7798092e41941642de6a58e17f04e4e5dc194332ffc841640000d1021980000dbfe19400009, 0x6c41f80007c80da589807c000e29ce07c0000843c000277adf6a0740941d80002ad0c1d0000490e61cc0011923595c3980001e02d75de6024b9065652c9a17f6ae6a5d415c37058caa1c00000961e1b8000020ac1b400033, 0x41003b0003984ec3b13c1060b84305009d5b43b00001e02d75de6024b92de35739832ae1865e4e103940680d59c49d87627820c170860a013ab688700013cdf0860004ece607e0880c83fcd4106000189a70fe0003c07c, 0xcd7a884f000715a49f71a413800024eb5136000248e512c0002488e09e5804a80011dac04980006a1240a8902a224800406d2c4c0480002a00d41a80005a23827ce411e0006883511c000278fd11a0000780b5d779865076, 0x39abc180d6cc84368408fa0d90c840800b78ed361018d8827c5001b016e198b5e65d6602f15b961abfb286421ac2840000701bb1790643be3829e3ee4140000068187697e04e38613d82b2830d13e00006809bf0e1ae4b08, 0x61195b04dc0638a357466dbc379af008122614ce681e10200006e5203602e445bd1024ecc32261456e52c2f6c8580d80ae2c997d57c08100099ce61cdada2880000d09394810ebc0102907ebc003632a43c88b91939339cc, 0x6ae2081f0b9301722dc8d55fd90b01af75ff97737b105e4c7722dee5f01a4002eb5c3af4c0047e5a0f83d0690d20000381b016285bf0cacaac5c40a6646176cbd0810000240d80b1959558bdc361edf85081d4599a963b1f, 0xa70145cdb960e96174f29b5e1603d00001201c068a1e129986531ecacc4334b13cd0bace6aea0af6f83d30b0b044c0f07a000bf2fc64360cc4c7304b45995c3d00001a024508d1b7b2200da7f01607440b0e0d379aebf09, 0x534d14209eb0e43c4835846bd0b1f581a1ea9b24981a0002057f62cbc8b7c408005dcb82f288100003450f090f57c7052f50f4000038a1e129980207a096208c007a00001c048a1e1299989e6863c011ab8cacacc433487a]
private def c_0_7 : List Nat := [0x126dee32b88b8794818b836c9dfa2a5ebc240180504007118b0665b0023a5d8c2e207242f6c1d92d6fdea5c0b985ae69bee08973b9f789a581eb93be8a14138617da4c34a8ffd0db701feb73c87dc57b683801ddd53e1, 0x874a548f0e2452d6cea993a73048fd03f83c07000049b7a040108d12a02903d99e3341e5c6383230a58c98ac8ac5809a39507e0033766c11809c0000d01384311b0704400187316cb40700000d00eb8575df1c14069cd01a, 0x60cbd53281c00001c04849143019ea3ad020029c7021d78345e29502a23f5e00081481eaf35e75d6b871901a63cc4e02852be9722e7db90381552c0cacad21d8811a044b8af76075f01817be5260f9a90f17abb68d41392f, 0x1c0480be13d181f6f9195be80f053df63541401e001c24899cd03c07800007012036fc60a5ebc2401ee700a096d9f0dbcc99444b055f5c3c5ae40b89c4180f12771c538b80500003450810014e383481c0177c70501a, 0x3600005b8603d79839000012036fc09f07e18444de6cc802c4e60a006bd41f80001a27efc70903cbd705061000036fc2eb04a0597a9800a60fc0000d00e2840e5f800a02c2181ebcd79d75825b900f97e92f63ac802901c, 0x144003490a0140001909441400004e0348440d00036916427000316194c3d886571180000480bb919c7268824a6c1ee188100001c05de6e13bcf46a660960758f004cac08338a536357803b80001a1cb0501b140bd583265, 0x148c7989804cd02058b13b30c8998d88c19595af1dc4cd321c8d2925d36bedf2f86176df296100a373c5f0555ef9081a0a214d088318138612fc7a813000fb8658a600012404f091495b5098a00274f45424299c6b48e35b, 0xe137c4058d178b018a81517a839c040a60687363edcfb724b4c2ca08f22884c4df14e000631ac144001f7034068001909570680000484901a01c1f81bbe21dc05de6e13bcf46a66043af068bc580c540a88fd780f5073808, 0xde7a37848d178b018a81517a839c040ad8fa2bc968a29402b40000dbe202edcdcf8fa6163ccdf1302bc0000d00fbcf468d178b019ea0e72a0020550ab9404b4d9c859d2250568006425bc558006424885500009203779e8d, 0x78b019ea0e70102b4488eb1302a8500ab90a4b4a495fa102600000701a345e295080cf50040989c5214d99279522600004900e036f880bb7373c68bc580c540a8bd41ce0209698595337c93898906260000c612224400049, 0x8ae49ea3ad78a39c0ddf101779b84ef3d1a9983b813b7b75c53898104730df65590ec3d1666a58ec272b60951b5b0b12da1b4e965e2091d605ca092792a04c0000d00ef50d340f38c2280b81700001c068a7de7a37848d1, 0x458c42eae695d21dc00313c659842280000e02c1ff09de7a353301e13012c0eb1e0098c810731ce294c0b80001a02424807020346724062a0544051737b65a5ee008148e3b5a821d78031dd7331a40701f8fd780e5591f32, 0x118ba7348130019ab342e815a0000680b02d9bb385dbb738c97fdbd9119093f98ae5a22800011b90c38c065ccdd779902e9cb61dc00077b78ed2e4818022c5986b0abc9943342e9daa04400009096075830ca63cc4c22e56, 0x4cd79970ebd114070005c80a65e84c0bebcc2b40e0007141080b800092024688109c8029ed9697b8020524062a0545c76b5043af0063ba1a5cccb981c07e04d75f295c3af40d00b02e046e45cf0ee2282997ab722f92c0ad, 0x2e0000680780c006e9828cab6f004042979078759cb25a6ce42cd21561080004900e006de4060102945f8da6b66c28499d3be2aa2243e36619231042000124488a29794246d028000024038ca61e02dbf5bc03835414317, 0x1240480d002328688109c8f6c4065561f6f40b80bb783f5ca821647cc8040a480c540a8b8ed6a5a5ee6bc018eeb99bc5780f507381d038bacb201bba68b3352c714e730df309cad7032961151a0a02107b0775f6a520f, 0xd6a0875e00c774349ea17375a04c00dbc6fc05ef8e0a5ea04c0004901203400dbc010292031502a2041c76b51a3391ed9697b80875e00c775ccc058801956f6446554fec3ce8017bf018712872086892f3ae25c3af796817, 0x88b338548170001248610dca407000007012124078ca63d9598831303202e033d41cf6f0da89d174df83d2660099a3348815244ecc3226637514288a8b9f33885817000124068d1021390053db2d2f70040a480c540a8b8e, 0xbcd79d75ae1d7b73edcf2d21a96171652c06bd81d8000920240c80f19402e033d41cf6f04e821d78345e29502a23f5e0008148c7989e5662005ef32ebb9173f1905521a42c0e6526b6c1cc9845cd49e4bd0d525e09cd4295, 0x63ec272b5c0ca4a34210ad08a730e69bea76244144bc3a036ab60280000340381901e02e033d41cf6f0da89d174345e2950011722e7b1d2766191301ca8b5d5adb6d470525401559d3410be0450019732db1c0840002480d, 0x32000248092a16f1bf00f0163280c8280e407975dcf0a64346a80602d949a1b1760f9af2bb1000c0000680900e1240c80f19402e033d41cf6f0da89d174df8040a42a05475af33bf005edec88caa9fd8783b4cd9a163e6a, 0x2d2f71dd0d2647cc80980600c0000301900c00006819be20a00d01b0320004f80507e0a00000b0320a025ec213e287625e70220640004901a01c0480b00373c2398021a0fb295f80cec1f3465c6261a414000016bac415e6, 0x1af01708d11e24849b23780eb84a896136018053dc018040b48130180000af3e0260001687902000016b9601800027a960140002781500c0180004980cf50040a41fa54068821020028a8ebc9c8031c717372af6f5abad, 0x6bee407483f08a9f1440479320a80000e40c11c0000e3fa11400078056fac1f800054ea8150000561e00702d3800ec003e30420b40000e042038000081480ac0001b0700c47f8280005505201b0001e1428190001e015813, 0xc9a17f6ae6a5d415c37058caa0300000c02603c6507302416f3566858e17d89f3cc1393a4402a6024f3216b70cc1d01783b07e11423ca70180003c07c3760fc0000e3d80ec000491f40bc000130321fb3a0280760a9af02f, 0xba179fb3ca0d20ec0003812e1a4000491581840000e3b21600002b0821040001b0565482b8000560f41e80005689428800055af04687b108f021806c0760001c0151900a80000f016baef30125c8328438760b378006652, 0xb219793f280d01ab3880c00003c05aebbcc7301d8022761182604e0a01501d8005d603c05de0b79799abb8b024b90e60ca0e016f3566858e17d89f3ccad827274886039083302f0779d01705107a15c2085818eeb9fa861, 0xce80b82883d0ae0a019046d6e1601e13c10e1d8260590e0e42f005b0bb9ab342c77ea17d8ff3ccad938212b9b473e0b383c0001e0169de0980003c03c0780003c06208c000078ca0e602d75de6024b92de3570180ec20056, 0x1cad08000013c1602c000034314850fc000048622c21f40004f0f839c3d0000c40e41c8000f8d983c8000c4d6c390002601880008e02af1426000054131ba02a0000e04807d0980001980f016baef30125c873065074, 0x10e1d82a8590e17802d993cd59a16385f627cf32b609c9d220ceb018259083302f0fa1f81608010224c4a89705226c52cde0520000687c120ac04d8001200a41480009e2b84b80000e2ac4a80012001c9389300001ca0881, 0x24b92de3577177801d85505995f2b06e33ac54216d50ad8272964eb8064c9044b0721903b4520fa0000397c0ec0003148c0720002491a058000078ca0660301e02ad78235e04870981c83c8391241e805aebbcc0497237e, 0xd7782de5e66aee2c198125c83280603c055af04684c124f00394870520ec3e8550582572be560dc6758f3150852236a856c1394b2719360314b2106c0cc0300002901e3281980c0780ab5e08d78121c2607212402d75de6, 0x293240508001204b44f8008820e50789429c25e4d09b0002409c097000240d989400001c7a88e00001c7588700001c4a07d0002382d0560002382a855000e2b660550001248c83b0001e0c382c0000550a029000bac0780b, 0xd82961808b0fa21c4709b29208e5c8a70460000394314e000480230460000388b116000480073be2940000f016baef30125c832ade0700b79ab342c70bec7d89f3ccad8272748807610980e420cc1b21807d10e2384d89f, 0xa20f42b858076121d73f50aa1742f3f67941a40600001c6f42a80005aa681d8000e00480780b5d77997205bcd0c4e4466a0bf93980e420cdcf18f8ca58f95821609b780a41603bd782342a87a1242182b0840f6f00c08a1, 0xba0001c0710ac0000383c0780006322d078002de00f016baef33573980cc35b8b0da1c0060230780a83d09d1746d69d80c0001248602300003c65012016baef32e4b78d5c35b8b0661b43805b58f95af01cc01808f3a02e, 0xe13002d8231099a014bd510c2580302900013d488860000253d0840001240490b0e20001701f12403c6500bb861942017d0db3d43680000ea783680000e2d036000120720358000c40d406ce90d2000480a20bc003491cf, 0x11e1741e0125c8731bf5bc13a2e8da8fbad69c4a4c8f0d21ac4008112b5aa9f86c0da1c414cc010c212bc3d5af221e7ada10ecb3401029000e295888700013d42086000dfade27105c1e87d81f11e03c05aebbcc04972071, 0x2543b4f50e20004800d56c1b40002e0f41301c87e0d25384b88e41e2524d0390000e43f08e0720004f9499201b00002e01e02d75de60d64ec270500a81500000f1940082006b0000300780b5d77982b02e0f42442f01f, 0x46616d89ac7cb99572b31c03e0000a9cd0180000780b5d7798092e439832ade00c0781582e82e0f407c2f091052150360390800113966dcaac703765658e010000150080100002e0f41301c89312a1da3d88e1841b438839, 0x525a42402d572e15ebbe10761067c0390781344402f0ed21a1f054050000248a30a8000189a2078000189aa0720003c01b1f20b4000380620b45b02900003c05aebbcc0100602e0ac0cc092e4b78d5c65040cdae2f9d070, 0xd59c40f80003e03c05aebbcc0100602e0ac0cc092e4b78d5c6538bbc01c02de6acd0b1c2ff3c62795b04e4e910c07212f60cc0a2f0db860007c002eb01e02ef02f0bcc0301e82e0a21602bbae0aa15823028ce80d0e60ca, 0x3980b81901f0ac0a26881f000098e600c0680b80f8560513440600007090c1400006262c0f80001e02d75de6024b900200c0e80bb5b85627807c4186b0080000780b5d77980200c05c15819dbc6ae3280f8590cbc9f94068, 0xcd39541206e08595813000012c401200000e9980f80000803c6537eb78bd429dc8e220082000200001f8801e00001f8680c00003c05b7eb78baef31cc0080980601f03c158120040000541c0240480002781503c07800026, 0xf80e81780005803c6502a0e60fc098291660b417c9dcae0cc1680001c81c1980001c0bc178000924650349d05e0004802d05a001b49c305a0003c06f052000098450519481400001c7f81400001e3282066de748cd8fb13, 0x3804a0a08200004849238100000130336f1bf6c4019c380f00202407c0200f1940f18a847cd325c200410852601e000012a08210000121248e84100003804a0b0800013065563c0f0000491320ec0000e3640e400078, 0xf01f28f04200001c20841001a492f04100002524840000038da03c000758a74d407600003839072001f72bc072000078ca0e604c0cdbc6fdb100670e03c0080901f00802edc8390768601e65658e0cc2004192f26021033, 0x6f00cc0780b0096f1bf6c4019c380f00202407c13020b9e070650730880642713b0940e41a03b9a862268aa2a9283c1e040aeb5f0e8841084116b1846ac487c23c99032000071b608e0000aad508c0004800735e1140000d, 0x2a26009800b78dfb6200ce1c0780100401e02c0901f04c0805f5cfb7204c1603f0540701402d0321742f0294e20bc1980ec840380000e3ec0380000e3ee0cc0007c0f1450178000f81e28b8290000b01f82a0260a42c02f, 0x561e00680721c0640002b028050002272760500001b02804c005bc6fdb100670e03c0080901f04c4ec1000409c0383d0130a02745d1b5aeb514a48190d220038d3f038038000070380700036952e070000074700640004f, 0x8f657c0c80001a1e015d960500000687898a07000078976064005bc6fdb100670e03c0080901f04c038170440e9adc9d82013a2e8da814a8a5240c88103629c20828af80700a00000e0a014000d240d81400000e5180d800, 0x19c380f00202407c1302e0881fc0201941e9c4a481c0504063d8d30680a40a0000561e2c70290001e25b8280002802ece10380000a00e0e9adc9e5bc6fdb100670e03c0080901f04c1fc170200080645004103822c47028, 0x16f1bf6c4019c380f00202407c1300401e02edc93b01c1d01705107a15c0987fd6e160223ae028270530919a94f4502c4032861389b8a755f15100e0000ac3c019032001c558ead4a940c8000280383a6b72796f1bf6c4, 0x7060640002e0f4130400810280500007c09e0540680755e0500004f4f204c000780600440000dc220380000f01600af3804b7810c0901103b0140600000803c05b7eb79b100670e03c0080900ebc57200ec0563d9c529802, 0xca416f3517a023af0170270f61e82600e17d6f222c5613a5e40f8262e23b83f02600018a46826000189c601f0002504fc4503c0022444f0c60740008d7800b82608f03207008061014eb80305c00c0003135c03800031035, 0x6fd6f01318432607c391792e408c76b2388e0a01489a08a0a81300006a18806ce60540003100d9060a40009001a1f0d3028000010065c801ec6c6531ecac02c015e65c204989df4d7b73edca58bce0897172d4fe090302f7, 0x1e02c0200cb9e329bf5bc30864c0f8722e46781182889f08c3202b0001248f028000010065c801ec6c6531ecac02c015e65c204989df4d7b73edca58bce0897172d4fe090302f7ca416f3517a023af017027124130070be, 0x176e4015e65c204989df4d7a032e7a58bce0897172d4fe1806531ecad720122f7ca416f3517a0220b846bc00ebaf243b1b04e1ec4907a09976c070beb780781302b88b1584e9798260b00f8282481e40f0000f928016000, 0xbccb8409313be9af40200cb9f6e52c5e7044b8b96a7fb90090302f7ca416f3517a022235e002e09823f5e31b17c5e4bc0190380419d324014098160a902f3300500009e0540b8170001240aa0e05800027a9504c0000200f, 0xbce0897172d4fe1806531ecad720122f7ca416f3517a0220b846bc00ebaf243b1b04e1ec4904c24d76c070be6fd6f00f00a646ce62b1843260ac0f8100e45c91c8ed0540a44d00a0001881ab82020000078ca63d95805802, 0x10041b335b3266a09244c010000248a40ea2148611e8470e8080176b8678c6c48020003948f2e823cdba96c0b5d0892b676cae70f2b4202e003948f31e8ca991f320200000200f0176e4015e65c204989df4d7a032e7a58, 0x14624cd1a803e1c8bc9720460a191c4f0c8022118101e605c76819038c903f20827427e33008000055ee81c0001f1b381900179af38f202e00048010020001da0038af164f781000005404008001019ea03a1a2f14108fd, 0x141c80803700c00027a1d0200003e0490c40355c00a0000100780bb7200af32e1024c4efa6bd01973d2c5e7044b8b96a7f0c03298f656b900917be520b79a8bd01105c235e0075d7921d8d8270f624826126bb60385f5bc, 0xb729605f012b9000af36bd5c379c6537eb78c7989b1bcac08afa0245c5cb53f8605ee03b2905bcd45d0bd5db023af01708d0981e8490130f609de04870ea0500318d33c074bcc4f010ce5079490d315a2201b0fa114d4255, 0xa60589331d6400200100000e1480400001e02c0200cb9f720015e6d7ab86f3812b722f92c0061145e8568085d39a403000012230040000180100780b17c04ae4002bcc328036550dcc5c56ddb2f40180000401e02c065cf, 0x3798060000020080600e3981580783202134c00800062670080000709480780002a2080700009e7c0060000040040080000e19c0500001b7c404000004bd41f00400c00006e0a008002de00f01632802002bce032e4006, 0xcd0c7d89e5b9116f57f31dbecbcb03dee5f0004003b40060180400b01d79807801002000013b40060180404b016356dcdcf5fc16f216525ee03c0000276800c0300809602c052ebe536e6e7a580b6ba7296d501c00005aeb, 0x2b4680a001bcc0500000400dda0060100280584b018356dcdc8b9e96000e6ecb99c3193205ff222dee5bc840393fae901ebc36ef2d0020000698a01e00006e0401c000013b40060180404b01972005db91aa02809001, 0x1120833200300001f628070000040380700001f900070000040400400cf1d7eee303027986e500020000100400800001008010000008020160318b180bc412c0501870d79d86812b721df2800e5fc35b210020000358600e, 0x280301000800a650020000180400ec18018000060080d0050000080380300a00c0000804a0180280001a027055f15ea01784803]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5 ++ c_0_6 ++ c_0_7
set_option maxRecDepth 400000 in
private theorem chk_0 : checkSymLeaf 746529 432800 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 3162 103 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 432800 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
