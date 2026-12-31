import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private theorem hmB_0 : autsB_0.all (isAutWord 7 105120) = true := by decide
private def ptags_0 : List Nat := [0x4d04b0002d04b0005304b0003304b, 0x4e04b0007104b0005904b0006504b, 0x3614b0005914b0002d14b0006c04b, 0x5c0630003c0630001e0630000f063, 0x1003918b1001d18b0007c6630006c063, 0x1c00f28b0c03528b0c00f28b1c03918b, 0x5d4710005147101400f48b1003938b, 0x51a710005d8710004d8710005d6710, 0x4de710005dc710004dc710005da710, 0x5e2710005e0710004e0710005de710, 0x526710005e4710005a471000564710, 0x5d48100051481000568710005a6710, 0x5da810005d8810005d681000516810, 0x5e0810005de8100051e810004dc810, 0x5e4810005a481000564810005e2810, 0x5d491000568810005a681000526810, 0x51c910004dc91000516910004d6910, 0x564910005e291000520910004e0910, 0x5a691000526910005e4910005a4910, 0x568a1000526a10005d6a1000568910, 0x55ac1000568b10005a6b1000526b10, 0x59cc100055cc10004dcc10005dac10, 0x55ed1000568c10005a6c1000526c10, 0x568d10005a6d1000526d100059ed10, 0x5a6e1000526e10005e0e10004e0e10, 0x560f1000520f10004e0f1000568e10, 0x52701000568f10005a6f1000526f10, 0x5146180045461800569010005a7010, 0x516618004d66180049661800456618, 0x45c6180045a6180059861800458618, 0x4606180045e618004dc6180049c618, 0x564618005e2618005a0618004e0618, 0x5a661800526618005e4618005a4618, 0x516818004568180045481800568618, 0x4da8180045a8180045881800398818, 0x45e8180055c8180049c8180045c818, 0x5a481800564818005e281800460818, 0x568818005a681800526818005e4818, 0x456918005149180049491800454918, 0x518918004989180045891800496918, 0x51a918004da9180049a9180045a918, 0x45e918004dc9180049c9180045c918, 0x4e0918004a0918004609180049e918, 0x5a491800564918005e291800520918, 0x568918005a691800526918005e4918, 0x564a1800596a1800516a1800496a18, 0x568a18005a6a1800526a18005a4a18, 0x568b1800526b18005a4b1800564b18, 0x55ac180051ac180049ac180045ac18, 0x55cc180049cc180045cc180059ac18, 0x5a6c1800526c18005a4c1800564c18, 0x564d180059ed180045ed1800568c18, 0x568d18005a6d1800526d18005a4d18, 0x564e18004e0e18004a0e1800460e18, 0x568e18005a6e1800526e18005a4e18, 0x564f18005a0f18004a0f1800460f18, 0x568f18005a6f1800526f18005a4f18, 0x5a701800527018005a501800565018, 0x45a520005965200045652000569018, 0x51c5200045c5200055a5200051a520, 0x564520005e2520004605200045e520, 0x5a652000526520005e4520005a4520, 0x496720004567200049472000568520, 0x45a720004987200045872000516720, 0x4dc7200049c7200045c7200049a720, 0x4a0720004607200049e7200045e720, 0x5e4720005a472000564720005e2720, 0x45492000568720005a672000526720, 0x496920004569200051492000494920, 0x45a920005189200049892000458920, 0x45e9200049c9200045c9200049a920, 0x5e2920004a0920004609200049e920, 0x526920005e4920005a492000564920, 0x564a2000516a2000568920005a6920, 0x568a20005a6a2000526a20005a4a20, 0x5a6b2000526b20005a4b2000564b20, 0x4dcc200045cc200045ac2000568b20, 0x5a6c2000526c20005a4c2000564c20, 0x564d200059ed200045ed2000568c20, 0x568d20005a6d2000526d20005a4d20, 0x526e20005a4e2000564e2000460e20, 0x5a4f2000564f2000460f20005a6e20, 0x5a50200056502000568f2000526f20, 0x59462800454628005a702000527020, 0x59a6280055a6280045a62800456628, 0x5e2628004606280045e6280045c628, 0x526628005e4628005a462800564628, 0x5948280045482800568628005a6628, 0x458828005968280055682800456828, 0x59a8280055a8280045a82800598828, 0x59e8280055e8280045e8280045c828, 0x5a482800564828005e282800460828, 0x568828005a682800526828005e4828, 0x59ac28005a6a2800596a2800456a28, 0x59ed280045ed28005a4c280045cc28, 0x5a502800564f2800460f2800460e28, 0x556730005d473000594730005a7028, 0x45a73000598730005d673000596730, 0x45c7300059a7300055a7300049a730, 0x5dc7300055c7300051c730004dc730, 0x4e0730004607300059e730004de730, 0x5e4730005a473000564730005e2730, 0x456a3000568730005a673000526730, 0x5e2a3000596a3000556a3000516a30, 0x5a6a30005e4a30005a4a3000564a30, 0x5a6b30005a4b3000564b30005e2b30, 0x5a6c300045cc300059ac3000568b30, 0x5e2d300059ed300045ed3000568c30, 0x460e3000568d30005a6d30005a4d30, 0x5a6e30005a4e3000564e30005e2e30, 0x5e2f30005a0f3000520f3000460f30, 0x456a3800569030005a7030005e3030, 0x564a38005e2a38005d6a3800496a38, 0x568a38005a6a38005e4a38005a4a38, 0x5e4b38005a4b3800564b38005e2b38, 0x55ac380045ac3800568b38005a6b38, 0x5dcc38004dcc380045cc38005dac38, 0x5e4c38005a4c3800564c38005e2c38, 0x4ded380045ed3800568c38005a6c38, 0x5ded380059ed380055ed380051ed38, 0x5a6d38005e4d3800564d38005e2d38, 0x4e0e38004a0e3800460e3800568d38, 0x5a4e3800564e38005e2e38005e0e38, 0x460f3800568e38005a6e38005e4e38, 0x5a0f3800560f3800520f38004a0f38, 0x5a4f3800564f38005e2f38005e0f38, 0x5a503800565038005e3038005e4f38, 0x456a4000569038005a7038005e5038, 0x5e4a4000564a40005e2a40005d6a40, 0x5a4b4000564b40005e2b4000568a40, 0x5dac400045ac40005a6b40005e4b40, 0x5e2c40005dcc400059cc400045cc40, 0x59ed400045ed40005e4c4000564c40, 0x460e40005a6d40005e4d40005e2d40, 0x5a6e40005e4e40005e2e40005e0e40, 0x5e4f40005e2f40005a0f4000460f40, 0x496a4800456a48005e5040005e3040, 0x5a4b48005e2b48005e4a48005e2a48, 0x4dcc480045cc480045ac48005e4b48, 0x45ed48005e4c48005e2c480051cc48, 0x5e2e4800460e48005e4d48005e2d48, 0x5e4f48005e2f4800460f48005e4e48, 0x5e2b50005e5048005a5048005e3048, 0x526b50005e4b50005a4b5000564b50, 0x5a4d6000564d60005e2d6000568b50, 0x568d60005a6d6000526d60005e4d60, 0x5e4e60005a4e6000564e60005e2e60, 0x5e2f6800568e60005a6e6000526e60, 0x526f68005e4f68005a4f6800564f68, 0x565070005e307000568f68005a6f68, 0x5a707000527070005e5070005a5070, 0x5a507800565078005e307800569070, 0x569078005a707800527078005e5078, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xa9462010a1462010994620109146201, 0x9c46201094462010b9462010b146201, 0xbcc62010b4462010ac462010a446201, 0x91882010bd862010bd462010bd06201, 0xb1882010a9882010a18820109988201, 0xbd482010bd082010bcc82010b988201, 0xa44a20109c4a2010944a2010bd88201, 0xa48a20109c8a2010b44a2010ac4a201, 0xbd8a2010bd4a2010bd0a2010bcca201, 0xac4c2010a44c20109c4c2010944c201, 0xbd4c2010bd0c2010bccc2010b44c201, 0xace22010a4a220109ca22010bd8c201, 0xbda82010bd662010b5622010b522201, 0xbcc83010a48830109c883010bdaa201, 0x91ca3010bd883010bd483010bd08301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd0a3010bcca30109c8a3010b9ca301, 0xac4e3010944e3010bd8a3010bd4a301, 0xacce3010a48e30109c8e3010b44e301, 0xb54e3010bd0e3010b50e3010bcce301, 0xa4a230109ca23010bd8e3010bd4e301, 0xbd663010b5623010b5223010ace2301, 0x9a0c4010920c4010bdaa3010bda8301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd4c4010bd0c4010bccc4010a48c401, 0xacd04010a49040109c904010bd8c401, 0xbd904010bd504010bd104010bcd0401, 0xbdaa4010bda84010bd664010a4a2401, 0xa24e50109a4e5010924e50108a4e501, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xb54e5010bd0e5010bcce5010a48e501, 0xb45250109c525010bd8e5010bd4e501, 0xbd125010bcd25010a49250109c92501, 0xa4a250109ca25010bd925010bd52501, 0xbd665010b5625010b5225010ace2501, 0x925060108a506010bdaa5010bda8501, 0xb2506010aa506010a25060109a50601, 0xb4506010ac50601094506010ba50601, 0xbcd06010acd06010a49060109c90601, 0xbd506010b5506010bd106010b510601, 0xacd26010a49260109c926010b452601, 0xbd526010bd126010b5126010bcd2601, 0xace26010a4a260109ca26010bd92601, 0xbda86010bd666010b5626010b522601, 0xa25070109a50701092507010bdaa601, 0x94507010ba507010b2507010aa50701, 0xacd07010a49070109c907010a450701, 0xb5507010bd107010b5107010bcd0701, 0xac52701094527010bd907010bd50701, 0xbcd27010acd27010a49270109c92701, 0xbd527010b5527010bd127010b512701, 0xace27010a4a270109ca27010bd92701, 0xbda87010bd667010b5627010b522701, 0xac5280109c52801094528010bdaa701, 0xbcd28010acd28010a49280109c92801, 0xbd528010b5528010bd128010b512801, 0xace28010a4a280109ca28010bd92801, 0xbda88010bd668010b5628010b522801, 0xace29010a4a290109ca29010bdaa801, 0xbda89010bd669010b5629010b522901, 0x728831106a88311062883110bdaa901, 0x72c831106ac8311062c831108288311, 0x6a8a31108308311082c831107ac8311, 0x6aca3110828a31107a8a3110728a311, 0x834a311082ca31107aca311072ca311, 0x73543110831431107b1431107b8a311, 0xac1431107b943110935431108354311, 0x735631108b163110831631107b16311, 0x62cc4110628c41107b9631108356311, 0x830c41107b0c411082cc41106acc411, 0x73544110831441107b144110734c411, 0xb39441107b944110935441108354411, 0x73564110831641107b164110b3d4411, 0xb39641107b964110ab5641108356411, 0xb4184110b3d84110b4164110abd6411, 0x941a511093565110935451108314511, 0x7b16611093546110835461107354611, 0x935661108356611073566110ab16611, 0xbb5441908314419093d661107b96611, 0x7b164190bc144190bbd44190bb94419, 0xbbd64190bb9641907b964190bb56419, 0xbb9a4190bc184190bbd84190bc16419, 0x828e5190728e5190bbdc4190bc1a419, 0x834e519082ce519072ce519062ce519, 0xbb9651907b96519083565190bb94519, 0xbc1a5190bb9a5190bc165190bbd6519, 0xb3147190831471907b147190bbdc519, 0xab9471907b947190835471907354719, 0x8b167190831671907b167190b394719, 0xab5671908356719073567190ab16719, 0xb418719093d87190b39671907b96719, 0x62d062108290621093dc71909c9a719, 0x7b9062107350621082d0621072d0621, 0xbbdc6210bb9a6210bc186210bbd6621, 0x9354821073548210b31482108314821, 0x73568210831682107b1682107b94821, 0x6a92729093dc8210939682107b96821, 0x6ad2729062d272907a9272907292729, 0x9ad2729082d272907ad2729072d2729, 0x7b94929083567290831672907352729, 0x7b96929083569290735692908316929, 0x7a928310729283106a9283109c16929, 0x7ad2831072d283106ad283108292831, 0x73528310831283107b12831082d2831, 0x93d68310935483107b9283108352831, 0x7b9493107354931093dc8310941a831, 0x7b9693109b569310835693107356931, 0x729283906a92839062928390a39a931, 0x6ad2839062d28390829283907a92839, 0x7b12839082d283907ad2839072d2839, 0x7b92839083528390735283908312839, 0x7b9483908354839073548390b314839, 0x7b168390a41483909c1483909bd4839, 0x8356839073568390b31683908316839, 0x7b149390a41683909c1683907b96839, 0x7b94939083549390735493908314939, 0x7b169390b4149390b3d49390abd4939, 0xab56939083569390735693908316939, 0xa4169390b3969390ab9693907b96939, 0x7b149410b4189390b4169390ac16939, 0xab54941083549410735494108314941, 0xa39494109b9494107b949410b354941, 0x7b1694109c1494109bd49410ab94941, 0x7b96941083569410735694108316941, 0xac1694109bd69410b3969410ab96941, 0xabdc9410b41a9410ac1a9410a41a941, 0x529020004a902000429020003a902, 0x3b1020006a902000629020005a902, 0x5b102000531020004b10200043102, 0x4b902000439020006b10200063102, 0x4c102000639020005b90200053902, 0x421820003a1820006e1020006c902, 0x621820005a182000521820004a182, 0x531820004b182000431820006a182, 0x4b9820006b182000631820005b182, 0x4c182000639820005b98200053982, 0x6e1820006d9820006c98200054182, 0x5aa0200052a020004aa0200042a02, 0x6ca020004c2020006aa0200062a02, 0x6ca820005ca820006e2020006da02, 0x6cb020005cb020006e2820006da82, 0x4c3820006e3020006db020006d302, 0x6dc8200065b820005cb8200054382, 0x4a90a0004290a0003a90a0006e582, 0x6a90a0006290a0005a90a0005290a, 0x5310a0004b10a0004310a0003b10a, 0x4b90a0006b10a0006310a0005b10a, 0x4c10a0006390a0005b90a0005390a, 0x6e10a0006d90a0006d10a0006c90a, 0x5218a0004a18a0004218a0003a18a, 0x4318a0006a18a0006218a0005a18a, 0x6318a0005b18a0005318a0004b18a, 0x6c98a0005418a0004c18a0006b18a, 0x42a0a0006d98a0006598a0006d18a, 0x62a0a0005aa0a00052a0a0004aa0a, 0x6ca0a0005420a0004c20a0006aa0a, 0x6da0a00065a0a0006d20a0006520a, 0x5ca8a0005428a0004c28a0006e20a, 0x6e28a0006da8a0006d28a0006ca8a, 0x65b0a0006d30a0006cb0a0004c30a, 0x5cb8a0004c38a0006e30a0006db0a, 0x6e50a0006dc8a00065b8a0006538a, 0x5ba9200053a9200043a920006e58a, 0x6da9200065a920006d29200063a92, 0x5bb1200053b1200043b120006e292, 0x653120006cb120005431200063b12, 0x6e3120006db1200065b120006d312, 0x653920005cb92000543920004c392, 0x6e5920006e5120006dc9200065b92, 0x5ba1a00053a1a0004ba1a00043a1a, 0x6521a0006ca1a0005421a00063a1a, 0x6e21a0006da1a00065a1a0006d21a, 0x63b1a0005bb1a00053b1a0004bb1a, 0x6d31a0006531a0006cb1a0005431a, 0x4c39a0006e31a0006db1a00065b1a, 0x65b9a0006539a0005cb9a0005439a, 0x542a20006e59a0006e51a0006dc9a, 0x6daa200065aa20006d2a2000652a2, 0x65ba2000653a20005cba20006e2a2, 0x5cbaa0006e5a20006e5220006dca2, 0x6e52a0006dcaa00065baa000653aa, 0x5cbb2000543b20004c3b20006e5aa, 0x6e5320006dcb200065bb2000653b2, 0x240000000c000000040006e5b2, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xb4000000a40000009c00000094, 0xec000000d4000000c4000000bc, 0x13c0000012400000114000000f4, 0x174000001640000014c00000144, 0x19c00000194000001840000017c, 0x234000001d4000001c4000001ac, 0x55400000334000002540000024c, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x7940000078400000774000005fc, 0x894000007bc000007ac000007a4, 0x8b4000008ac000008a40000089c, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0x9b4000009ac000009a400000994, 0xa1c000009fc000009e4000009cc, 0xa6400000a5400000a4400000a2c, 0xab400000aac00000aa400000a6c, 0xaec00000adc00000ac400000abc, 0xbd400000bcc00000bc400000bb4, 0xc1c00000c1400000c0400000bec, 0xce400000cdc00000cd400000c2c, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xe6c00000e6400000e5c00000e3c, 0xef400000e9400000e8c00000e7c, 0x100400000ffc00000ff400000efc, 0x102c000010240000101c00001014, 0x10640000105c0000105400001044, 0x108c000010840000107c00001074, 0x10b4000010ac000010a400001094, 0x1124000011140000110c00001104, 0x11540000113c000011340000112c, 0x1184000011740000116c00001164, 0x11a40000119c000011940000118c, 0x11cc000011c4000011bc000011b4, 0x122400001214000011f4000011e4, 0x132c00001324000012440000123c, 0x138c000013740000135c00001344, 0x14540000143c000014340000139c, 0x14ac0000149c000014840000146c, 0x1564000015540000154c00001544, 0x15a400001594000015840000157c, 0x15cc000015c4000015bc000015ac, 0x1604000015fc000015f4000015dc, 0x1764000016540000161c0000160c, 0x17ac0000179c0000178400001774, 0x19840000188c0000188400001874, 0x19ac000019a4000019940000198c, 0x19d4000019c4000019bc000019b4, 0x1aac00001aa4000019e4000019dc, 0x24340000242c0000242400002314, 0x245c000024540000244c0000243c, 0x246c]
private def c_0_0 : List Nat := [0xaa0bec002ddb116cec22955f6a46c32734ee2057d800b66a794e84d096d62b78004cb6cee02ddae29b145573b835d2bad8452b5dec3578b155eac5d8cb1f5bf172912b4b740057050d8b80057bb2056ab7800a955bd32a65, 0x90d689158a67048c25285b180001590c50b628005b35355bdabb595f648abba6a4da2c2bd0002455d56e10c2463d971d77000428908f45c35d400265b66a6ab7b596aebed6edc0b6899aaa8b04ef52edadc1a99552a7553, 0xaf40a54edb4b76d59abdba09a12ec7b5a660c85a103fb72b4c922671669dedb5b8b6ed08005b353d5e814a9db18d5c26d8f5f962ac6000b1442da082b21866140d8a000a02c519768362800029074c86c7800b66a7abd029, 0xb66a794ed7a053631a1048b1ed69ac330642b1c1fad3c5ebf99063067e0b0cc90d4fad0800265056424cc281c6000132ad369ea74259244ceb48590b358a9dd38892b0cd52c21730feb31808f3094a37178004cb632d9a9e, 0x2dcb32c60004cb6cd4f34263c121ac35a5bb6214eb305c2c841fb4f5a6c9f17afeb18cfc84e314ee9aac3125b08b68ca8f9598a04b704a5e0cc0000b0166adb1880005866486a7db18002d9a9e53a12026b57af40016ed88, 0xaa154eaa5555505c1aa8922dc0f13962f000995a12ddb116cd4f29d63cb1c2435a6b0cc0173276760fda22ffb189dd3554bb0c496a65845a55381ed504cf54c4b55456f555980004ca2c059aa854456492a802b4be87995b, 0xc5e2cec60b0128d5daa84b12a0f13c330000995ac35ab66b76c4342660a781d34453ac841733bc5e2cd7fdb4550afea5db6b0d532dbd84a9d6e2a85b9aa76eaaa5bbaaf632acd5ab1800132a9e0749dd38d4bb0d532c254e, 0xb736eade5beb7e0e9a2285078129a632f000994849231ecb8da20004cb5e9ac35a6856cd4f29db696edabb1e65f6e82583a6896e6c62744ee2cd978004cb6dadc5b7b18002d9a9e6600e9a12ddb10a75ad358642d101733b, 0xb196e57d800b67702da29d53cb7597a9a5f75bdabb592449a85826d4e76d6e0b445b6b70908f46b0b845982e640b801f83d6a65b8492f85483dd6e8004cad0ad9a9eb816d2bd35a6b0cc1979224d42cc582a857f6d6e0d8c, 0xb67701985c1b696d597add092d0857ac61242c58087f104a45ac0004da999a2122242b71a100065eb76d9ac25862d1abb590922bd39b30000b76d9b5a6b01314d049b76d5edd2fb4e82cc592c265e00132db3b816d2dadc1, 0xa9b8c8002a153e0b71780007a0f9aa58c000d21a683eaf4002d9dc0661705630926b4d61acb2f536135349214cc9f0588826035bc003586b36cd982fbb756edab29a53612dad000b66cc17ddba5bad62ddb56534131ac000, 0x2429c2d9b305f76eade5c0b82b18493585ba12991b0169a0ac3f83bb7aaa14a2c72b38cc0026565ed61acb5aade12134926b66a72e0330b82b184954ba996d2daadd0975e82558c63f8bc163405584256dacc5aa3e03faeb, 0x2e8a1147a891e6c20002656b4d61acdb3b80cc2e0db4b6acbd6e8b458c24ab78485389a493632c66a0d5e10907cc8d913541620a81689656caf0002654fcb19419096538bd5e34033266d842940feaf00035a65f5bc24269, 0x6b2af1628926b41354e04bb18c7c1682c574ae800265b67701985c1578b144935a6b0d66da5b565eb754da6f4d01209329c6100ec1f56f646d20849245aad6800265094a1084923652b4b1790d5755bc0026569ad55aa04a, 0x67ad0084acc5aa656c23581689d934a70b0c49ac42db5acbac7c1745ecbac00356b66aa998586b10bad448f72e8b59ac00065f6cd3b2c015ecc0002ba65eb76d9db46aed64248b04e6d0adaabc000cbd6edb3b80cc2e0b58, 0x96d5884b4455a5c479ac75d8569ac8005796cd9784d53812dab5b4b6ad0ee05c15d62496ea6d4cc485a22695b8b685a0f554ab897602d2dcb7d7c8f76b000197add092d09a18004cab76d9a9cb18d4d9784b63ed0c1682c, 0x538b757602d058d015b9090569ad760006b0af2d9b2f09aa7025b56b696d5a1dc0b82bac492dd63eb7c1f3226000a95435954abb17600065eaf0932da5b83dc7c2f95d85b9760004cb6cee05c1578cbc26aeb1256d2daa9c, 0x58c89a003e212bf552884106c358e195686002d9dc0b82af19784d5d624ada5b553812dab2ba5bad0dac2ec1689a56227a2424982503c5a60f58fafd05a2119cb0d62a655760004cad62d9dc0b82af19784d5d624ada5b5, 0x9aa7025b565d69d9980b45d60015e5b365e1354e04b6acbad5d2ddb81704492ec1602bd34a7a242499a1b1f07a0f969b000782053e2eb00099597abc09b6cd4e04b6acbb057a6924d702e0aeb124b115d0b0b696d56e82d, 0x16cd97aeb536bb17ddbab761214e2dd0540b55b343000bad97abcb66a6d762fbb756ec2426924c9f934121539702e0add106bf41f0966a8b4c4903c4f4cc0005b35d6a6d5e32f4ea2d13b2c10902c9ab2ec000af197db3, 0x4cacbed9aeb536bb17ddbab762bda1abc1689a093048b696d42528421248da02a221ad6000265b66cbd75a9b5d8beedd5bb090a716e849b81706da5b55789a49327e660b104957a0942c541909686c89a003e63ebf4ccb30, 0x5081fc84a97680d04cdaba0016cd75a9b5babb17ddbab7612586db4b6ace58a9956b000132aeb65eaf1980b44d16cd4daec5f76eadd8af090a716e849b81706da5b5686c881f31f6b0d219c8922129e55202b21aadda1800, 0x5d8beedd5bb090a716e849b81706da5b5578cc05a26f4d04995d02d63eb7c1f0f7610b68491094f2cd0252ba000995a1b2fb66bad4daec5f76eadd848578cc05a26824c9fd4e2dd0936d2daaba6440f97e88461ad6025279, 0xb696d55e109056a0d4212661a00132aba65f6cd75a9b5d8beedd5bb0916f2da5b55796f5542b61649a15b9262489fd6d109688cfccdb08094c8d7183c1e6b1d4495961000175db3526bb13ca970fec2000265b66cbd75a9b, 0x760f95d2bc680d05981235a44913427e16866d3d2945301fc91800506a1087b300016cd97aeb536bb17ddbab761214e2dd093702e0abc6100a99103e61ace59484a1249e93c8b461000132b2fb66bad4daec5f76eadd848, 0x5d6a6d762fbb756eede049090a718402d5c4c881d923672d6186dbd5516f8ad5bf58e48c0026565f6cd75a9b5d8beedd5bb0916d2daabc09448c84a8350849891800b66bad4daec5f76eadd84a5ba12597848538c2016b22, 0xae5646b88f34e4a3947aeb5ba001759264d09f85a15e4eca514c07f5d600134a7f1685793aa9352e1fd75800506a10932dd000996af570b2367d5d26b4e43cd5e000246996a5da2a9968ea6da40fe24980aba0016cd6eb2f, 0x6b6a81ae84c5d95c479a8e5e2bed7d8004cabed3728d1649a07c92450e3cd6d2fb000bec922674fa2c8ae275526a5c3fafb0009a13f0b22bc5713a31b6301fd7d800504a0c922ec000a814fadd6b6d74262dd0009956e909, 0x5d8b753928e5deaeaafd604eb5885a56356959014a93676570cdb1865e00132aec5f6426b9591b415c5842ba1e69c9868004ea2d0592c161000141926248b697d8004caa81adb5d098bb084d72b3d5c57d8f34e4bb000265, 0x32a42540b58000996bf29b526424932dc5b49d45a2c1106c39492fdc600f84b33121a4399534300099586aec5bb5cac8da0ae2a6c2432f1e69ad40aba2b09d5498b4582ad04182961cacc4132f000996c8a9bae55c6d030d, 0x7443990a850901341533265e0001628221c4356db0d000a0c932da5b8434873405d800132aa05babb186b2f2129ad41a8124c6556d57eb08a6c243436b1615440921eed216ba875ea0f8ba3545ba00132d4ba98aeaa6da0, 0x68600132d79aed5e1ad0004ca0e99084809ad5d9b1206b200132b3f0789ac4ad6b61acbc16aa150a0e887321090135abb32640cd88583d15ca89a82c8abd57eb02c0ad4669365621075a58cd63ac9596b3b43000c354fa82, 0x90d0d5002a05a0ed6f3522e29c946a8e5c6254492bfabc9d5ac8b26ac48141a821eed0c002656aecc890283504435ac8004ca0f19fe2f074c84243436b20b026b57240b8cb88f35bd5eeb85710555cab9d746b4a554919a, 0xacaa54cd15a61cc3400565acf5940003c4d6255ac82a5bc5c5718ae57eb005933105ac3546a825ce4387badb61a0013283c5400a96f1714e4a397189515c4815fd5e4eaa0c5933105aa35410f76b20013283c67f8bc1d321, 0x4f49e45a27a000b798f1716b20009182ac5e12186b1e61a00132b4361a481719711e6b7ab802a052a79868004cad65a183c4d6256b5b0d5420a41703a5bcced5b971520b8cb80ae6a4afeaf55fac15a85926cac55a598d63, 0x5bac8d71a7a5d8a6eb85a52dc9e8002e3646badac848092d75760000540a5a0aeb00099575add5c6a814f84c6babec79d70510a253d27a0009956eae3646a81adb345d83ceb8288536c359cb41092d6414a894f4bac002eb, 0x5d89e9ae04961b5c5365722129ad4087facf6117e5855f624986800c6056d6f567000995502bc536bb13d35c0923cd35a816b0b757db1e5f8661868000740edaaafb00048cac5842dcd66c3998b13642c5d8eb1ab74002a0, 0x52cf9868002460e81d8956a55aeb5569ade0014dd673302099931e0740ed7db521249d559abf32aa4c41b1810a578cdaabace00132afc61e0e81dafb6a4254492bf58157eb026c1075898b56332b592b38004caa815e29b, 0x929c94728f5c6bbeb356761ea4ccc08232a1fd59d66000578ae29461c6543f998104aceb380051ea394ba982bd598002654f4d71502bc5361257630d4e4a3ab3b01502426b95a0ae2aeaafd60ac558eb2566ad15bd8f02a, 0x680b9adc199b72c2add174b76a314584b5160017c340682b9814999ade9f87cd700009a53f880ade002b382b078b8d7319a682cb81483b53c11eb400008f6cc2380051aa801504c076c8ab38004f4d715030d53e1315e29b, 0x644cd54c03e3320a59428b000be0cb881ae00ad46aa0098c881f28b4e4a2c0002b104a054b90c2bca2d4c02967cb48849245b2a2c0031d636ab0aeaf812ac056630c16224d76ac315d529abda1b5f6ceda5a0b5d6d884db7, 0x51cbf02632207ca2d7334068265814a7f2143e53f2d33325d183a8b000b7976d675f8a397c2a005466140a972bcc6d8ea985160a55733e10820c84ac2a94a2c002de5db5a17e1975f0a2eb8346056660ba28d540a5c2615e, 0x62f5cebcd74af15d957000536c3d49a7e5fc56cac28b5123dcb90f92e8b51458005dabcd6f2a05160a9462fc076c882629f0520e99628b00099479a81518661a0a8c00065814a982b15f94a28c000b795002a5dabe2b3a8d, 0x53612545ad44e0a24ac294a9a2153ad4ba98a2c00265246af13d35c540a6c24b0dacca2d4f84c2bca513f9581f35c541d722135cd91aaeae856dad57b5a800132b0e6acbf0902e32e23cebdaed55cab8002655e95c4ae572, 0x2e23d8acac751600189b1c096c459a19a058d01458004caaf186d664f4a5d4c2811e6a214495e4f400132d6661a9e9ae2a0578a6c24a8b5c0bb937a882b63ccac30f62ccc14a0833322155c27a000996b330d4f4d71502bc, 0x6680b317b4051600150ab84d85614a2d462e56c412a84e60a9462d9000ae1362762b05b842ac0100255812d40001fc495a7b4cae000298b18d2150000096131ae2980009954fa7a578c054c2811e75c544d72212a2caf2f4, 0xb1aaa139d8eb2065d46566000a2d3d2bc530d6c26b0a6189aea52815715280026c2dcc35a7b5112a0ed39d4a0000f41fb5061a001328f32135c6b930c000cd19b02c61400132a7a578a854fa8b530a816ca6b1e75c6b9109, 0x61b69da7b5a2e35ed4356700048d32d664f69ac79b0cae2a2ab9573ae959eb42f3af6d694a95d62c2055402932ed06b30002b63d8b8ac7ad0001328f3c5c56c7b27cace00091ab84d8560b758452b61d86d8969f62cb8895, 0x4ca48d5e27b534a2c79b0cae2a1d765725155ceba299ad15edad2955245754c800532a58aea9900099545a7a57952ab32811e6c31365671249eeb835b6141353d800096d719b0b3058ae6b80004ca48eb8d72ae75d1365a6, 0xe84a355ae00014515d5e63d56383a2e0d56b38005f6bf0240496bb598001580fe9b2a50002b6208cc2a853200091abc4f6a694ca6b502ae1362742b05bac2292b0f626c5d8db1d640ad882580aa041a8c63265d3d800, 0x4f4af15029c534bed8f048092d75ac0004f4af148b16516a82b329c5160013da7a578a794aa902baa357784b6940f41fb535160015e28b4f6c8d80b0c4d6a66a529162d59942a95aced613b88457f5c163afc244121aea7b, 0x5a6599e576000cf99e99605ca52b90004f6b8d392bc53ca554815a6b0a0484d66b415c55d2771029b55402932ecfab38004cb5cab30004ca42484800104661543580009ed71a72578c0545882330aa1ac29552056945800, 0xaf20015e28b4f69c971d76212a055c082580afd39998acea3549282106c64ae8845e4be5560491ee6696db3124b5e0005675169ed3927a57959ad05715755d959b3a6762541631e538a68240496bb5d80057205465d4d31a, 0x5ca357c9706765756590924aa0941000acec598ba8b4f69c95e35c5e057146aef5f0130af2956062493babf108c0c0028b4f6b8d3927a57959ebb109502ae0411986b09cebc2986b75e426848664cc416567000a3d4a159, 0x600c541f2b863e9d8cc885554a840056762cc5d5e2915169ed3927a5f8255412a153ea3d4a03b53057977af92bac10492bf58020d410004f69c945d675f82558b317578a4571a7a074c0c26b5b6babfd78d8f64212caf2de, 0xac8a0945aa1000996b1a8b000996b12820009ed3927a578a2eb3a9162ec59412a1090d6daeaf1092a554815d51a12d7815e628ae13b8b0108afd3d00050559d8b317578a4545a7b4e49e950a9f51ea514c0492bcbbd7915d, 0x4cb5315e0004cb52d510004f40a09104953c9c4240b06b611c59aa24f6001adb5d24a11c002652476681c80008f646d2828072c8c140005789ed392e34f4a8540909acd682b2571574a2eafd605049e80007f32b57eb026c, 0x595d99e29e32ca618db1d5de65c4095d5595e00002e058cf2bb000676ce8165670000aecdd6300099491d95ac400091db0ac0002afd60abe00132db1a98001328f3a96002a6b235c65b981b24608000b754eaa554181800, 0xace42d6dadc5a24299e19a622b3825af0b0c3dec30002475fac30005f15e96dadc1f35f80026521848171d7a0009e81429b53559d3e266af0cf4cbb1d638c54cb080678b19622b105a2ccaf29e6b6bc026d7800159d3d028, 0xb0c002a6d4b2b0b315d303af000180a7a05159ac95a0ac95c545db2505532afabaac1652d7562b2d65ecc59907358ebc16e5740013d028536a6ab3d782196199f33d05c4294f2da4fea60cdb115deb3d8e15d1eebe6bc000, 0x332a0188ace24b52c0027a0500accbb39682d001499653ca718da7f09843d9a02c3329fac40004e29e81428a53d66d8f0390909ec5835b166afd512bca9ac12bc2fa5f361884d92649652ccd62b3165acba7b000b716d8f9, 0x4f40a14529e53a9ec1e03a6475c1aab4c6a60ac4b84809aafd9934a5440b15e26eaf05c97ca7b0009e81428a53c9ec15829a96c8d71b412dc5614ab0232e9ec0027a050a794eb010780ac14ae367152c2404d5f8cd989d88, 0x59e4987badab34001a7b4e07b6540027a0780eda6d910001218f3595f76200027a050a754f27b6bad7026a7b0009c53d02853c9eec403c074c8eb83556a60ad5b0974f60013d5880560a59fd88000c7b188486b762000271, 0x5305b99a3115bebd97bb0c2b8565682cf24cc300027a050c06cf1595ee9c0b70b4b4c9d5515a7578c0ecf8004f40a180a946369fc932684fc20c5a2c1552a88ae2bc510c0ecf0004f40a180d955305b99a3115bebd98615c, 0x900a94e02d674c9acd018550b91860af58e9d934881544499632bc5a6248b95a651169d81818000120579214d2c300027a050a72cd30c58e3d890ada4d22d137a681ee0616f818000994918180300013d028538c06cfd95, 0xce93d0285a9528ac195ae2cd15cd731655d13435a24c492bdadaad0b50001236b4d6800265ae75cc00293528b52cfac658a2d16a00063d6698608158f67c002b6550210adb16b340013d3010780a024b5d6b8bc98aae2, 0x5f80a885a9d53c9a94002907563d9fb2d09a6681e35761cc5942920af4d719b0f31660b13627852c1fd3c0004f69e81435d6b8bc97102ab10a7016b3ab22c799301807cd35802d4b2aa60b73344d86555c59f58cb145a018, 0x4f0bf1a0341052a714f03b644cb82603c6acc39572844d6cc087895058b3551b341062b95fa780009957e278680d041490a538a7934a7f07666d9132e61ec5c2603c6aca109057a6b6cd0798b40589b13ca970fe9e000265, 0x4f606024a7a050b798f03c602bedaab545385bc262fa5ee9c19895b2b024c4c31662eadccca960009ec0c0494f40a01582a646b8d763416809e01e29c32c1314a27f668d148790a0589f96999962256cac2f35105c93c800, 0x166cc00026e50e2cc5958358ab095187f55d5fd668004cb601570004cb6095180053ca75a7b4eb2a0fd43b522e6a5c0027a0780e9a6296000b798f03c2e00e9aaa7b0009e8158296709e40027b0301253cb1e52c0ec0c000, 0x6700b99b2bb0962c933a6e08e9a96d8b0ad0aa1338004ce9b8920f75c09b80035b4f40a14f29d646c05a603f694d3daa04b59a5cd9834dae359884ad65aa49166800b06a8d5757f32b666c9598b2965eb159669a0013a277, 0x6420b8b92e05542c962085b000014ab150935a00027a0515c6b326c57099ccad62b4f699338004d8a895e571acc424caa95a9f546a9d544dcaa0ad2c762c488aeadc5ea3d2b1000aaa2c0912a74dc001ada7a050a794eae3, 0x6895f4aeaf5b000007a2dc5a03d4af2f6afa00143a922baa1c0057baf856abeac7af80000c35d4f40a14f296b360e566a676289b14b8926b6a76b8d66ae75d18e568500d6823922af6b1d691595c2bd41758064f5a00003f, 0x58bf0cba95500d688757b4fa56c0d3130340013d02853c0613ca7b4ce99c0027a0500614f29652ed75ada9dae359ab9d744d8a895e59b072b3533d68af8d6aa7a87aa212ea9b13aa9601545551604893526700056963b16, 0x560a991ae35d8d05a0278078a70cb04c5289fd9a34521e4281627e5a66658895b2b0bcd4417250e00024a7a0500ed8f02b5d8a702603e68a99c0027a0515c6b3573ae80614ea9e4ce12026a7b0560a591ae366cd059fb43, 0x6b95c6b3573ae806191ae36720b59a3265300f9443005a95f2cf35a2bca4d438004ce9e81582a6729bc0027a05012533a875bcc781e3235f6d55aa29c2de131502894e0d20498985809bd51172578bbebc2670001253d028, 0x52e0013d02803499daed914dec78242895395c6b3573ae89b1512bc030c981f300af8d6ac2294a9f616a8d53aa8a20af3172b4aa1865555100013d028510bd14c15a5bec58aea880009e81401a4ced76c8a6f63c12144a9c, 0x580a1c000184f40a2b8d6603499daed914dec782429c512a1c84a8805ac881f2975d8b518aac732a5654a01a000bb0ad2ec000b1d8299a5a84896e0f45eebd4aeaec000d75711211eab716a00063caa179af4619619690f8, 0x32ea55860004f40a14f29d6bad7026a6f0000680c27a05099d37b5d6b9646cdb1e07212143aa2579536a7304aa0a215d31521354aa9d5452eaa1865554ce000ad2c72423d56e297000a895e54d32ad35922880009d8578b4, 0xaf05bacab30544af19800003099d37a7a050a798604852c9e6cd83959ad6d4e81a5c6c10b7595660a895e304000a76d3595648cc2a92a2b4f5415e54e64800133a6f4f40a14f01a0309ec15829646b8da0b3f68752d7e158, 0x166afc0c0004f40a00d5834ce9bd4f30c090d6d4b279648a8d982f1608062cd83959aa8957288124af2bfb1457553884d50aa7551372a82b2b1c910f45b80600030403099d37a7a050a798604852c9e6cd83959ad6d4e81a, 0x969dc580b35829e44a0936aad497f96e100bc57830f2bca580027a05006139a6c63cbf133a791009e400198104ab4ac31a32e2055f2790000697e0b015ed75338001022018e81a0009e81426753c9bd860486b60613b8b0, 0x4ca48ed4b30000996d5324000bb97695c6180013d0284d957d4128b0309cd60a7912824daab5212a5b971af055eb3440880616c10000184f40a148b0fac857084995636b38428f754ab340027a05006139a6c534a6dada98, 0x5d0000860f65d55d00031d62b52da11962b220155d730009e814286534a6c25a986b8a2aa595a5a24947aad2ad000163afcaef52c0029a536c90b7330b4d656d4273690d45a930d1269d9ad0001289dd6183e126d41a4000, 0x2e2ba1acb26ad0bb18ead11ea9f1691591f0bd6b40004f40a14d29b514a6016b5b5c4ab1a10b0ad00013d02850d5a1adb1163ed16b999a5d0b1ea5d755c4b707aae800065cad2ac5c4205335745d0b70912e80004287a2e8, 0x5b842d638006029e8142862e2a694db5964e0b2b9d7458ec1abea895ee0b87aae15b8486b98004f40a14329a536569452f65eea60acb115beb40ae0f959f5d00031d638c556899b2449f133159100aaeb98006029e814286, 0x6b49b1432c71245c6cad680009e81429a536c0543171ad00f6b9ac75a95d1332d3af65647cb1d5ec569638005ee5698e996100aaebd800aea4287a3465c2a2426d74000b71532d0100565332f71eab50002c75f952ebaad4, 0x6149dd3655f504a2d3988152b59084995602c4c0d311ad02558657cb00001632a65623d13e0812b2c76be0004f40a00c29b534c2948a7c61ec3ab230c1086554031dad03d5782fa2bd5cc0027a050a694dabab5b6b084b01, 0x584251a916e5c6bbd58573522c3ab20842b86558e58000020040b0bae60013d028030a694db4507ad1826a761689e561279000a593d0284d957d4128b030a694da9e4ee135820b3ae7601a334507ac100027a0500614da9a, 0x4f40a00c29b534c293655f504a2d39ac558760840591106c4d7f198b28ccac10004f40a14da9a07a0b18fa9853c0b81fb28b2800188b1832b592c880061ec3841d820009e8140184e69e44aa6cabea0945a9b09a9d85a093, 0xac843186195af85c6c0000b2e9e814018536a698526cabea0945a73103660cc31163ac30cb15955766000313633590cad980009e814018534a6d9933105965c0027a050061398934d8251a95732dcc3d872ef5e0572cb000, 0x61565ec899863ac4ccbb0c5585693c800126252b9d73000b100c27a050a46b25adb58d6971aaf212a91668b4560a947bacd000b8d782cd59a0013d0280309cd3c8954d957d4128b534a6ec030ab0565acbd985229f187b0e, 0x6400babb33832a662a6d6259a0000c27a050a59808820fea454b0004f40a00c29a5362544959552c0000c27a0509cd4b2791602bd61a79000a593d0284d957d4128b0309cd4d29b6081315027912b601622cd1015cd628b4, 0x544af13d028030a694dacd4cc9b491577aced09a235b5b8a60258f453c9a9402e15e38c4173366415e01f83d514d31761714d40013caa25789e814018534a6c5829658c2bdada98096a7938a6a2449f0403145fe0fc49b4f, 0xb2a24933a665d83d1822895e20f6ca04d242ba1992670009e8140f4ae8bc58f1216080013d02850c9b180a9b535654492674ccb696e2d408e3d57e2f2684bb00057c4ceac9538f54f8200ad31d4ce00191ae32e2b3400279, 0x32a99eb42ec0009e81429a536c05432675d09f133095af8068402b263a569338005d0bc5762e80009e8142895f0be8268f55e0c4d6d8f72b8b39760001e95f56d2dc59ec4c7a84b5ecbbc7bae80009e8142864d8a694db01, 0xb6d520166180013281602c0013d028030a694d90961559d850002475e98500059a9a93caa25789e814018534a6dada98096c12bc2f15e05bd7f9592bcc3d788000309e81428a5d8a454a95a6080013d028ae35980c109, 0x3d0af2ca6280013caa25795e13d028030a6d4d04b5e0a614f2666149b4ae3146400fc1eb0d6a6b2049125618a6000279544af2bc27a0500614da9a096bc14c29e4ccc2aa6d4eaa09b6ca576694656a92ce12449586314, 0x66cbbd8733809aa79503444feb707aafa5f25780a8150009a56d01502ca9567ab802a0009181502a0007a1265f4b6c7ab44000bc18795c6700013caa257806136acdaf09993527a050a694d84b166bc187a985f05bd8a336, 0x5e2056b8aec6095994884c540424b8ae8694662cb815000135a227f5b85647aafa6940000c26d59a9993caa25795e00ab365f45bc7a159594054000f52e056965b360000613326d59a9e5512bcaf0c2978a6a4f40a14d29b, 0x2b655352fc63ca895e0f6698b8ccc301124d198983d68a2cd4c2af530002bc16e646d30000184da9993d028ae3599a60f62b6c05638921ec0000c26d4cc9e81429a536b8d851985d0d30000184da9993527a050a694dacd, 0x5789e814018534a6c3fd78698b36ca87f000a895e54da9d54171b0a5301fd80aba1255483f800564a9c7aa9800006136a664d49e5512bc4f40a14d29b02ac797e5951ecd3171b0a53012da535b02a0013ca7a0500614da9a, 0xfe0013ca7a0500614d29b4cc9b40a87f1ecb8d85304530ba1502b802a0013c8184cc9b40a87f4d49e81429a536c0576304b08a45505856b23d87b0004f20613326d02a1fd3527a050a694db2359ad657e5951ecc04002a2, 0x4d40613d02850c1fc7b32359ad657e15baf65658e88132eaf83f8004f40a2b8d66030a1976109522b1cad8f60009e814571acc061430154d49e5512bc534a6d71aec608426c2291a9e13133d85aa2d6ccc553b2f551a5555, 0x24a2d177ab01ee11c002675c60613caa25781fea6aba4f40a14d29bace6613e30a4d4bf00aa9658ab1953893216cf8852ca5b421423b0f168ae000279544af03fd4da9d5400c27a0515e1a6323aa4d6ad5a670009e40aa96, 0x5b05bad2b526a2a781fac70000613caa25781fea6a675c6ae93d028534a6eb39984f8cf99e8472140b93f84700099d718184f2a895e07fa9aae93d028534a6eb39984f8c280aa964d4cf99e90ab2866d6e2a65b4c3d64847, 0x216b356dadc5e23d0932f85e0ce18630e16611c000154d49e5512bc0ff53533ae35749e814018534a6eb39985f8ae04a27c614a5885adb5b8b2c8533c05a66963b0e0962cd782a41eeb34002655dabcd6f04b6aebbabf0f3, 0x6225715c0004ceb8c239094f2a895e07fa9a6540aa964f40a00c29a53612dadaef6229a967aa516820d6226a000499532da1683dd5826a00099d71a79544af03fd4d02aa593527a0500614d29b57559ccc27c5f8c295c047, 0x4f40a00c29b534055ae04b4dece59a02d08e0013caa25780554b07fa9a99d7184732a425352f0626ae15d2cd5f03dcae2ce02a000af0f95a0b34002db54a495522ce106ae800279544af03fd4d4ceb8c239954d4c4d782ef, 0xfe0000ab154f40a00c29b5349bd500f62dd5a2d3291b4e20539a670009e814018536a680aa6f54024aca97112a9b4490004f40a00c29b53405537aa01245b9360920009e814018536a680ab5c096c458aaf25de5743f800, 0x6b812d37d954d45c19135105a0f58fa6a0009e8145a60fe11c0c26dc5d69133a6ab4e9e4cada04d400091da24f20013d028030a6d4d59502ad71ae84d4ecd2049b524d400132da34ce000238156b8d743f8924ceb15630b4, 0x6ba1354d5675bc65543d7f55c4240027a0500614da9a02ad7025aef5e41fc23b5d09a9bd5c27c4cc660ad56facec00931092e00f96dad21f0424000155e411dae35d6143d54b2b8000b6d6e12652c0013d028030a6d4d015, 0x4dea81ae35d09a3d8b71584d5656bfa9155c5c4cc2875bc05400265b029a80007f08e9e814018536a680ab5c096d75792ef21266148a7c32ac294b0f8216b699f10a2120000aaf24d49e8140182138bac1aa30fe11dae29b, 0x96a258458569a2480029e076d54b7a7016824d5b8f6000136c429d12400014566ae256148b1662e0ad9db3a3321fc0001859811c00015030060002652464800c0002120540a8001240540a8000fe11d3d028030a6d4d015, 0x6445b8912865f85c48480002a0614b26b050d642529b534a453e04d09759c90dad5b49a6d60b415ed6952a6d56e3d486af65be3dc7b00002a0a03f995b08a458b3170940aeb1b1e6b2b781c89253ca707b03b332d559896f, 0xb4e9e55e5a0606424000185989ac1429a5365c6ca96e512b50ac8f463a998ad08132eab07b000030a5935828124b307b02b536a6948a7c09a12c85a9e212c7c1633db5b6b1ad2862e23d6a5ae21240013e29a5360f41f351, 0x1240000c26b050a6d4d04d24c56d663592e3654b72895a85647a31d4cc20457ac624c0000c29b53559c26e2e5bca1d512bca9a56181acc24c0000c0924d60a015998536b30268f64db8bab796e24d69ad22a54ce2d13b2a2, 0x7ad1d348002b6655489260000540c26b0501298f3595bcb30ad87f32ac5c84a7b074bed90aff6aad4d4ea7105c25eb82c456e2148480053ca501db552de9c17088512666d5b9090000540c26b1244249304a6b2b796615b, 0x614da9aacf654b72cc32aa2148a944ec201438000309ac14109536a6ab39265985c6ca96e4d4a25379595a8c757f8f42b4bd87c9745a69e8000184f83d2beadc60c3d41eaf668e5d1378004d2c9c1633305c9a80003f, 0xc5d676ce03950e9a5352882dcb31aa19569a25148ac310024d7f90900169aa9351690a8ad3abca9d54144000536a6ab3dad50ea20b75a65416b1ad287000a454a5a71009d950000030a796658c32ad4ec20934ecd36c2a88]
private def c_0_1 : List Nat := [0x5eabdd6e2da1f0ae800018050a694dd66aed5c59296e59856c3fab80000601402b534a6f172aeaecc94b72cc3301fd570000318b936a9a536a8d6616eb2aa215700033065548aa30000604926b0504254da9aace12d3d26d, 0x1256b551acc1ec9b71716eb4ca82d635a1240000c2cc4d60a14d29b1ec5c6ca96e5129bc7b0000309ac14109056a6d4d04b1249a5572b8546b30b8d952dcae96a5744ccb4ebd8f92b2bd98e95a4d20000c29a5369f137d74, 0x1e8c753315a32e205562690000601429a53759ab89095985b87b30daecc80848003301fc848000309ac141090569a4490f65986603f89200159ab8a9a5365bad35952e29b5505ab6b43d8000184d29ac14109056a6d4d04b, 0x6135828534a6c49109b5aa8d662b82dd69acaaae2e29b55035ab5842400028534a6ecab0d2e2ab957000030b313582850c5c537a7ca96bf2baadc2163d5712b80000613582850cb5134d7b5ee9987a95a5a29bc00159, 0x30c01a4a9707ed2d4b8000309ac1410955c5c54d29b124ae971aba000b8c16b2607c0f5a4ae3000c899a83e058c99718000309ac1410955cd654d04c1609e9630af5740014da9aace9b71759d2dd672caa88072c3543aae, 0x5c0a5c000185989ac1429b53442557171b2a5b9ac892574a7945297160b19539224f85684031d5740014bae864cbbc1633552e0000c3265d8b44870f55a4bbc0015a334c15760000305cc1eaf55fd5f53e1592b4c7574000, 0xd4c1fb206a80b193093128b194b8000309ac1429b534426b3892598d6557171574a5d71b420989e93d000030ae9332cc4d60a14da9a212ab8b8d952dcd66b389253ca294b8f5684b6d6e2a74f43d059e315eaa90160f7, 0x61e6558b1996624997d83b538a51aa84c2dec013809310b6696287f0000540c04a6b2b318f02853ca553da71ae16689300003024935828536a6884d674f4654935845229b71759d55d6701ca8752f6314a8814eed36c2909, 0x5123d13f99b2b2c193880021363194a700000b4163402120000a8180fe9ac1404a63cd656f03b598cb97d95b6aad514e16f05aa253833f2b024c4c317528adccd8920000540c26b0502488484a056c79acade664b30ad87f, 0x50e0000c07f4d60a04929b53559ed690967e9c138a8764c5c71716eb4ca2186aa06b56b049000534a6c1f03d6a25b94317164e0b944a7a3369fc7a10f5a6a1c003065935bc87a7a000a694da664da5c6cab262dc0f59382e, 0x4d60a04929d53559d4f07f4e20b1a028761a0f4b72865145c5762ef50056c7aa7c4e20014d3272e29b71716e510a1c000184d60a04929d53559d4f07f67e0b938a8707ac9cb8e2e2dca213880064cc7cb884bc5cc80b730d, 0x2b03e57a271000d019582a53c0a41fb2d24c0000a8180fe9ac1409253aa793884a63cd656f27b074b30ada8a65a5601731652a499a019a1240000c26b0502494f29d0fea6938a876560b01733f4e20001f83d6a6a1c00018, 0x50b3138a9d5d60a94e32e682d013c03b07c56ccb2d5652d154a10d0985616dae25e63e1388000301fd358284e2a794e2704e20000a8184d60a03f89224cb30252eb052d0596b3f0740fd7e2d668c56ccb90d09aa556d2e1, 0x57cae4cb27f21443d69aa507aa5d8f88310813025b1252e0000c0154d61293883c5f82483f82853abac153416806593f90a21eb4d3427e52e66441ab94d00014a31b2b65617a2f35125c8ba30752e0000a8184d61284907f, 0x949c41e2fc4d0a5d75829682cfd5ed8a32ea00872a45a4a29502bb12c21441b204fa12c26b104d0000161994faa800029563856cac2f45e6a28b9173612a28000150309a13584a4e20f17e0920fe0a14f29c054425a0b40, 0x5b6b70850f95d2480003406820b8cd90a4feab8002fc6acc394bb406820b81629e63e0f81eb546a2254b72ad52e0013290b514cd19f920214b714b8003340b54028a0015d4b8afc4fa00143b2b4e20000a8181241fd35828, 0x509a14d29b1241fd3e10b5b84295ea7d4db8b8798af2dcc86ca8931e600132ade5f89b71729a4f8a454da97096bb98792055c25485aad1e65b96dadc54e3e485094556d48498f30009956f3236aebb9879205985615710b, 0x6b49f4000184d60a13429a5361fd4f1580580b99f9580000613582853c9a14d29b1241fda02711e665cac29567e480cb31d2b00000c07f576d01340924d60a0cba9550043952120638b384195800056cac62e2400000c26b, 0x5345613810967e3d8173401e665ccb31d6344803f8000301fd358284d0a694d958212cfd380921ed6b53ea914f83ced610a6b4b71430f52e2b8aa58f6000061358284d01fd4d29b2b09c07b5ad212cfc49196528482d62b8, 0x5349b0b7095b2a4240001512557939a911043d80001802a1fc4955e5995293b0ae5289d5498851e60000c0150fe24aaf276538a7966270b195294cb53528c5c42ac016224d7e0ae00048c57092000061358280fe2493429b, 0x2b65c5811580000544955e2b09d13431e64e2c41fac06a6258ac000abc0e97db556a69dc4ba6800157943b54640c9c2584d0760e9a3a7712e2515f9580000540c07f1255794d1095989c6a5299522480000150fe24aaf273, 0x162b015f883240002af58f0749a026b534e8c801ea7d000054ac1200fe24aaf26c2dc5c6c7895074135602bf6a0c804b27100157acab4f69c9d01f8966a4b084b9710000540c1200fe24aaf26c2b0d64b704a162a055454a, 0x247638ac0002476249300002a0603f892abca056c9200000543f892abc2b94da9d094d641582a680424000150301fc4955e4d84814e0ae2dc426ca83c502b64570000300543f892abc480ac27159849aa519862cc5d3eafc, 0xa94a4d3aa9b53abec932eb330c597e083162afc930000300545707f12557884acca94a4d3ab1e162aa15f95b106c589300002a0603f892abc2b94da9d4d85b884a8124152ac258724d62ec6958b20a644115b5d6aa084800, 0x24c0000c0150fe24aaf29b53a3cd6629910456d75aa824c0000c0151e61fc4955e5995285729362ec641729910456da0aa832e424000150301fc4955e15c9d484acca94a4c93276528214570000300545707f12557884acc, 0x55065c5700002a2498b08357e2c6b82fc4e00000c01515c3cc9302e5981fc492fb2b066441b3f57ea6458afc2b00000c0150fe24aaf2cca94a498b2705325600001802a3cc3f892abcb32a529d536bec933165f820c58abf, 0xfe24aaf0f34e62b9363595f80f1409205ba0a53c3432120000a8ae0fe2c44aafc1e60000c0150fe24aaf2cca943cc7b10915cb09600b1ae02097e0ae0000600a8ae1e64981707f1255796654a2b09dd4aa70532208adb41, 0x543f892abd5287b0f35322b884b594d8481462eb32ea548480002a0607987f125579360ae2dc2c53984a5024814c95b090aa2c7aeb2e2a748480002a0603f892abc3cd39ac057e42425281a94c598b8831e60000a818, 0x1e61fc4955e4d82b8b734e69e4244b2c24ea068b8a7612c0000a87f125579360ae2dcd39a79091ec3cc4b2c14e80684c2776a40f84b000580afc4b1090000547987f125579360ae2dd528410f6580afc8483c69cd3c4b0f6, 0xfeca99104c5fac7c4182c4fca387c920001596b20f600048eb48f300048eb50ae000b02af27312cd401d29e4ec0ec4c35112c0015fd5e4e6425a883b12e9dc4b00002a0603f892abc2b87b28112c0f04aa730fe0000a8f6, 0x5dc480003475fa13441afe2b60015fac0abc9cc1db540784801d1265865617e883108c24900001642cda4958000498592fe10621583926000d1d7e8b4106bf8930000fe0614e28f508480900002400b58f84c164d2490000, 0x21cca173029542aa18b1592dc0001702c6505c40007f106b21838f851abe0af2e005c0b19416e000b02af2730742613b15b0001fd5fac0abc9cc9029d53c9dc1d26824c0f14815b164561902fe2e00b841b21556c1c2415e, 0x60e434cdb2821a0000c03b6aa0f0171714e8ca197a740000ed9132c0980e94fa740000a814b2c4e2000248486969c0000180feb015f8b224157939a9d53c9dc1fa681660f139281520a14b7312108b21838f851abe0b8b35, 0x644bb42490d0001feaf2732dc0ec4b56b15c3cd6026cabea0945b550784354e276098c88152a85675954a57910ac5c868000315793996e076d541e2c057e2c84b56b15c3cd3655f504a2d38271566ccab2a74526a0c41ac8, 0x5266d4ab2a4e00b59896e0001fd64b176324815415a5f4be4b79591f2b28ad800632c5d49997ae58c1a082932ca5090000abc9b2afa8251625939d6b15c3cc7b2bf580480ad90d5fac7c41b17632668422775580ecad15d, 0x212bf5930b205acd44b000abc9d8cb2b4c60bada0a9532e2580007f030afd6055e4e75ad3655f504a2c4b0ae1e63d8869092b620d493166302153b2c30749a04b83c2b09c94096e550d60cb32c6860e80007f2b2be95595a, 0x69e4241d00015c3cc2480002a1fc1d2bf58157939896526c5d8c92063caa02515aaf2be9480482b21257fb185c40fccd3275fc0b8593330900003f83a57eb02af273106a498b31810a2598f2a82b2be95595a336a5593849, 0x5a2438af2a05ce0a40007f0300e8242fc63c12415aad105578152eb5d4d01a0a76ade6588781a63ac6d67ac233257441aa90540003f8184e4a04410490000540c0b10949ac24000abc9b2afa825169ceb583a0903d824b4e, 0x940003faad0920000c26b0760000a8920540003f83a0520a81e0954e40a4000290755781503b5f6d553b0930540001483aabca793bd700540000c07f074122af31e5f812415aad1040a94ea9e4ee0a440b3f5d2d058eb1c, 0x5f448000109aaf56486800aab55aac109000a895e0f600025ac20f300025ab88b20002582483b544af2a682bb362481c84732ad36d95aea99580570000515784b02a12c0003fa7212c0002483b0940ac1e31e1240000a84a, 0x4d60000c2da4d00000c5863320003fab221a00015082074208000290541244904715c2cab31951e76147b54faa354eaa03b0940ad8f2deab4c5c8695b2e03d4b70f30000616c16e000480ac16f62856c0007f5f25600007f, 0x2e49ac0007f55e9cc000185ac9c8000185ae9c40003c2de999650f44e00004b120104124cc2a82b20ec2526b536a698d56732a9ac0009624020824998550564869583320ec2529b53499ab39221e865571268630438422b6, 0x30a913c000030b453a800030b713a000030b6d390000301febe2700002581429a0521201531e0760f13dd705580a00029c53e0a01400002a2c458800104434ac1200926601daa82b29ad8f16f4e0d5538b531f225d39273, 0xbf4588af68e5d141a852bac71460002b8c6d3e8851eea1142800030a954200012cc78580b15360a13801a15e9f19b8f54e49d13a90f1e89f993b355064901e95d5fa4900007f5f0a0c002784fa2113f000030b393e800, 0x12cc7858849050a6eb38b0644490caa91102c698ca951000f946b262b2578162e52480004b31e160c894d828248a399382c64cb90b9924000c78580b10500f59302c66ab9425afd518b114688463ac70af28e0001fd58a8d, 0x51e655482fe52421549b1d4f8568140000fe0614c293000c9d7f02c10ab918eb1b2baa480009615ea6c1f83d5fe5c4403354f84894800012cc7858ac615eb154da91100bfd8c31a130574ad3275c80b147800030a9d47000, 0x5069a80009663c1214da9a07ac9816a9e07e2c5472c558ca3d3b90e15ea313c27d5a4bfc25813334489890130002598f048534a6d9383d16249163028518a782584c66a0a00009663c2c42482853759d472c558c2bd3504b, 0x666a480001852c9a8000f82ba9f41400012cc782429a5362c593ae507ac98140134d4b114628d3323e4872905089f44181300006167a900000615328c00025858048536a6816a9e07e0f40d0af518c157f84b334c48af15c, 0x534a6c588134e02bcb9a7c5263d4922724e83d170aef21e0f593813000200ad31d2e60004b31e090a694d8b10260b1932e407a5cd4928e58ab181431d6382140980012c1214da9a0582c1a4b000962041415d60c9a98d99b, 0x21a664582e2248655478814fc4399303d60ca48af28463620cae2730260000c2cd5240018eb1c2bca3c000965222058d3192bc4900009663c1214d29bace2c42481332aa45478811604914ab0005a0f9930130002598f048, 0x15c00015095074248000290540ec2489215c12815847164b7ab31951e65713da6b5285642500012ca514a00012ca2535800104124cc12021a9ac40813128c00582de2b25bd8595c0002598f0b10901254da9aace04c90158, 0x502bf01e29a5365609030e63612caf30f0780000c281502001622734d69ec002851eea41358001622557e0f30000a8490ae124002af029534a6c1d0aeb18d4c49a76586a1c4a35415c002af029534a6c1d29e4eea1c4a354, 0x63657541aa95be20c25a905dc3e479800030b404a8002b048023a8f0902055610d32e2540984800011c7984821a120000471e6480ac28f3329f93d8846360f0af048160a413e2e21f242d460131262bc4a34b0900004b047, 0x582481d01310412058b1d6389d440196582aad479595dcaa8258835da9f47c0f300025815029534a6c4903a0262c4410f363a200cb276556a3cacaee0961359984d00025815029534a6c4103a0902c44095a586b0840095, 0x5fe2bd6f1702b4c2d4b0005029989033650e00136a661e8a04000185a89bc0009609a12551a6f1e60004b02a1242082683a0522c424013536a68160f3102568cbac34ee2018d95d5da12c2633509a0004b04d0540a54d29b, 0x4cca1826849534a6cca95c2b43d58d31952ab2cac83e51ac984282c56ea580009650ca1cae3361049994380012ca1826a6f50e120412870002494b2c651a2044a300160b78ac8821040018eb0b10424cb7a8d10400049880, 0x50ea1c000822b8121438001e61342483a4daa88b9abc32b5353780009a9bc242702e65cc002664de4814095912a9bc0015a1ea9d53780012c136b8a86acc3cd438134cca5937a812405687aa751e60004b571acc3cd43813, 0x108a913983c0009d1340f52405618a0f7520a9000096536a8400096534a800004a53aa7c00096522a7400296538a7000299330a7000298092a640002a52e0e94c00012413458afc52e0002528752c0004b29a53759d37813, 0x2409d47aaa40003d09015d61c2c090b4b5520001d03c54e0004b02a4f8a4d48a9a5360f07aa744eaa053f28351aa953595d54cc380a04b61e0f00007f560a980031d636254ae8f4240a94002fc4f8a4c90158078a04b7a8f, 0x4fac70418170009940b8170003e547819520064002744d02547c28354ebb547819096c3d550005dabb825aa70002597e0924f8a694da9354e121380941ea24d65a724e89f87a28354a3dd522a609621587aa4000a907a2a9, 0x1fc8610c000be18daad58aabc860835a0b3c7c90c000b78242aa214bf14baab506a3570aac4e4a393aa6a4fcbb87baaa00024c242972160a19631c12821562aac000aa80caa65dca9c2581761c9d4aeaab00005c14278, 0x536a9136e2e5bcaa82431d12ac6caea8354e9cc862ab218000cc8f9508aac4208351ec641caab0003e4ccb16072a418d95e5560004b049076656b3564b575c545b24504cc2afda8b4cd341cd63536a693e5672164299f039, 0x5dac7c7c03d2b0b247b9250002584904932b59ab8d6702c3d01c90a506b853933e6784954502c5c0c807b83d590058000180fed1092800ace9d1340f5216560adb3d5c40b092adf63e058b92c902c0004b2fc1249f148a9a, 0x4e83d485ae2218000150b10742c4002a0542a753e2fc2182480b0494dab78ca9250724293928e67ccf0b90945140b163b0e096bb9900f707ab200b00067ccf016972000bf2b3a974e89a14610b126cf99eaca05866d8784b, 0x2593e10c4da2bc58849546a454d29b1604941c90a4e4b8590b376783e54502c54cb815204b620aa800085130c195200012c9f14d29b4e89a085b3e67ab899102caec3e16fa9e4fe9cc2583e336c498288424a002bbd75, 0x2c11d560390720013883951c5b84a039000a31388934e200150aa01621254e995ace9f156039214a38b733e678aa9452c460a25d560004f8a85500b1092a74cad672189b53a28c4e2488858af554cdd9eac505ca913faac, 0x3320002503a4da99957173078431588000940595800008e5b9572af0009c55604a0743d95682a09299936995ace6608601655c0002554d55aab4000961e6a4556800094a8156000094a853880008ea714f8392dc00025298, 0x929a1460f75069cc2612432a06947a9202c21159b0560c0f55c0004e2ab02556752e12562a8454c6647cb3e67a9a14602c05c3dd5956f5be058262b324a1300009315e2c04a34b5660004b29e564000cc90b4f8660cba8f, 0x51c9d440ab80009c55604a52e12562a8454cae07ca8351a3dd42aba50f59d4e99550a0002529751a124cb1985c205857aba000ae48527c102658cc31d32c0001482b0540ed5c8004fca158e2850001295627152ea99422c5, 0x2bcc6c41000124a3024882166aa0b815a2b25bd85882000ae4cc2694da2cc00092518b11630491042044a2b93309a547b1c4eac01530831602cd3eaed1f0208002ac4e359d5c2ba2164299f2bb00013546095100ae80004d, 0x2c424998574ae0492c6588a344099651ec719f33c54c20c8727d1660004104d0926615d0800342bd8eac55fe65c4c33e67ab4c87892000208400af126bfc4100009aa3441082000249462c458c208ac15c1f2a3d48084, 0x982cd5c0482b2b194688102ea3d5395900012937aba1660014c84a3305cd3684c09800156271acc2cab384852eae15d2bb1665656328d1021300ba8f54e130002ba57012026880034c758dac5050a0d53a731f220d48159, 0x6a4c34b7a895720004b29b535654901585025bd343506a49ec4bab0000ab138d675500002517354e0002526d4de0004b5a64d200156271b2a570002b02b2a58ad000094ac40b1591e656400299094a615627150a058cc173, 0x265c07a8934e89d47a27e506a2535aa5552a98258145c0bf8b883d2e00004b28657c0013483a4deab958da754eaa15dabd4d20004b5acb5aaf400298094ae55d80012ca6d4d595b4c9f14883a4db6a149b30560c90b8351, 0x55359133a8b4f2a095f26700025aafabe00025ad02a90002594d29bb2aa214480012d6b6d6324660a694dda65116a18683d4ecd4049a880001280b27c57c5c0862860002593602a50c9f149849ae359948995534a6c24270, 0xa1943525248a28b24002bf586b1c005eb58371807810584b0c005c8b92b08005c2b88b04005c2a237295f800bdd75d44dd9bb976d54800bd97b544800bab8600680d000568ae269104a7d432794d2000252674f200144da4, 0x95a9056880059f4b121a519f8b40002444a53f5678008f972967000408808ae2cd000916eeacc0017aeebacb00005512a2500048d12a250018670daca0017ae945dd552b1d64a4ba2b4e123a4aa16b24005ebbbaaa563d29, 0x4a8b656d0008cf2b16aad900091923d0c5b000168245bd690d28d0ba1b4fe34caea82912972d15ac93a8aad74af49e912635ae0028ed204c6b5c0047d986b556b0005a98a56aad5001899202d500189b13ad40009192a468, 0x5b80016d2464914b56d8005af4ba8ca4d49f45e86a475b40029cd3ba3693527519a1a9216b8005a0916f5a4cb94b5e97ada48894aa05419f2b068fa644bf50d608004aeb0960dc6582002f5d2aa5f49929540a82992922d8, 0x5ceb8d732dd5d1722e4dcbb9b73d21a4aa4b4bd2fa5048b4d2842575d2002e1dc55d0002fec655ce002e147b5cc0030846c5c6002ead2ba5943286a485ba00160ad048b7aea05414a34aa97d1b48943286adb49eb668ca54, 0x46800006deb5a091560c969b28f16e2525d34be9751c48694685c76a7f2b9272d15acb04002525bab8d732e75d1722e4ae9b94ba4002e75c6b99292dd5d1722e4dcbb9b73d302e9a1b41a8825f4b090924d27a6897974800, 0x2c9768005589c54c04a532ab9369730743d956a66078432b3abd57211d012eb5d8001129c35d4bac0023743e7da0eaea000a65682dc0008d11ba253ec7a8e1c3c5a00000aa3746e00091a3746e0000aa3446800091a34, 0x5e2001562710940e81526d55c5cc7b2ad4cc0f08656757aae4238493d486a0e2f10017befee105df2c25ba5e5e0002eaa4948531d7780055f7ad65dd959a80a48ace8f8b0561dda5b8bb1542ed0989e54faee000bb6b32ed, 0xa64e32f200056957aee44a0351e5eb5977656747c586b06ed2345e28e16e2a85da1314fa7943487e292c30000551c238000129562714da9981d2ae2e60f086567054124e1a255e03d956abd57211ef72895d73651a2f1, 0x2b493161af445e896f5acbbb2aa6ed2f65828e17c2dc3a8aa21c2f75860014c9d43a8000ad23844b7691a2dc878aa17baf8000a64fcaf70014a294ddd5eabd800509a149197a80002a8bd178005e4bcd542f4000a64e1af3, 0x478bc57e16e41e5b80021941f135078005f90717e0003d27521cafc000a64f49e900056957a3445e8951badc550bb4262fa53f0693ca0f43f1497d8005327617d0005b2be6f3de9bd0be4002f8bd4be4004929aab557c000, 0x17097800f0212c25ba5e43200006a3cbd693163aa95985ba6696e000569262c75877ad54af6bbd782f25e65f2bb965dd9bb40351e2f1922bd17da2f4ae5b907d42a8698aa0263a034812216e0000551da0f0008d11280d, 0xbb2bec002e65c695d264cd48b1f26123e5f60026ccc74a0b32ebddcbb376d770008dd2cf13629480b70002d5c44b0c0061ec408ec002af44a0351e5eb597764b74b04337691a2ec46eb71542ed098a7d3ca1a40487e2916e, 0x850c0c0023446e8690fc286040012e25ba62c040061d47cbf0005e29233511f2fb000b8d732fbbfabbe584b74bcbbc002e65c719684c745a8b716acf397b2b17725749933522acc8f930aee23dbb729d7dcee4c73a1285d7, 0x5e142685c678dd2de5829a5378512f237c27847095d7bb376eee5dd48777a9552cbc09112ad019811a97dafc4a698663d43468b41315676027e64b9ed878c0c23998306a44da9bc82860c000964688dd4d29b6056550da20, 0xbbcb3129de096f78af225e923352f323b5f2b0cc1de75a0c1122307a573fd2318300091295a54a609769dd3949cc1c005e2bc97997ccc05babed2ac6a608002f5d1fa0090d68000094a64c198300025977e18c3386e3ca25, 0x3dac10002c9bd691125d2ca5745521aa9a1777af05e2bc6946f2c6995cbe6f3ad143200006acabd68f0b74c730686563a45a514a58250ca1a929245142dc00163deb4974ee8aa4a48f42d8200098f366f5acbbb2aa6ed2f6, 0x44e8dd1a1f63927aa22b0700005513a2700048d13a27000b26f5acbbb286686a4349545154ddabbd782f12c14a720581a19000abd83aa8610c2581b03000a64fb309000a64f5308000abd822f7606c1c0004a606c0c00299, 0xd80018723c98f3352bb0f00121e40a5761c003130040138630ce1b012002540080138751f23d9ea024002af610c258130d001342472d561800157a3446ec1d542ed098ac54fa7943487d8530b000abd13a068b8c2800299, 0x92480ac10d3322c17131500056957ac94a4b0529c81bd6b2eeca1958f7691b80d610c2583b0201257120a209a2b616ca6260325d6acbd45e84a122fa52ca7d88abd576c4d3cb14000128b8313000a64cab110009c55606c, 0x63ec958080050a179ba8d11a4c8d922781f0c94002984f09e0002984e6c900029851cc8c002ac4e21782f000c4c2f05d31e63e0014c2c463c000253176320004b29a53789827b17000a618b3160003a473ac462c000250b1, 0x592b0529c81616c3e43a61a87509682caa554be47cd348894a80c6a95ec057e30100056957ac94a41b10cac758294e40a34bd6b2eecdda46e0358a2a85da13158b1553ea153cb1643487d850094833456c2d94c4c064bb19, 0x9c42832b00012994b29000a85505674f814017ab260c5c8852744fe42ccdb3d652001bab73184308000861331484c8002462644c80064ea09938004cb585938006140cd8a0005300ed8500001a5b90cac7bd6b2eecdda, 0x61602580a434a31a65724161f21d30d43a854352252ba16b457c25b9b691a5f22f0bc87d0d2d050ac583623446ebdd7d302848c210931409959145b2757c2646132965714959223659100e50c2000ab0b932c00048d11a23, 0x4deab95895c54eaa156abd61aaec610002b8af0ae0005445700015a1845704129f50c9e4610002dcb2560a5301a86563deb597766ed481616c3186aa8098bb54f8c2184000ad2af2dc0350cac7bd6b2eecdda592b0529c81, 0x50a9b53303a55c5cc1e10c56e0a9532841f248487ae1544000252ac4e20585884953a9f08656732a3d4911202b0b887a26812a438af32660c0f4af000c3c8f7104a85869e4005eb597764b721958f76964ac14a72046103a, 0x5a00014c9c940d0855e00001ab28b72191852466a2795937ad63aa9bbd7827acd35f690e4850d488aec00013028a9c0004a530ab13883a1ecab55726d2e69994995e4e89d55128150648146aa52ba05182b0607a0500004a, 0xa64f1b0c00005519232000a64e62d00009a55796e43230a6a5eb59776563dda01ab29542a75a1258c1a3761287d13b01413088c1800532725808004d2abef5acbbb25b90cac7bb4b2406a3461086986c6b48aaed13abc, 0x58eaa6ef5e0bc97997cacbbb376913ad040c7d51a21a617086359d445e91587c8791c7a620a0fa8550d315404c695690183000abd3495a92d2064c23743e9151930c8451c8faa5e88683ea15434c496e981f5000a64fa9f5, 0x55149f50005b9782e75ccb8d22aee99a95cc18005ceb8e584b74bc5b8002c901b7ad6516e432b1d54ddebc030a48cd44f260e7aabb5f69163d4bf48890e960c2000abd3495a3065b90c8c29a803565491476b0d64deb, 0x8ed2b9272f85acb45838004e2ab0252e6468b9d13a3760f59ab384c164a753e0162189b41ca6743e8190d45c5f6002f14d49228fd63800184b9d71ae6592c3922c6b8e49795d80044e7d50ca2900186b0e4efc3ab5652219, 0x62ab416a3195aac7e6d2dc4b95203631664a308002ac4e2a602529955c9b4b983a1ecab53303c21959d5eab908e7250342265200184af7550c98002c918460ef5ae655377af02bb58eb052980d5f6b769652ba3890d28d0b, 0x486911294fb58e0028dd264b0b04005c25d18430b5c7c2eaec002af4d256af580d592309732e35ce60d14aa940d77af02bb58eb057da374a687d2f30748943286a435b74aa4551ba4c93e8cd3a64d08994b015511d125285, 0x5923095ddc25d0b0ae55cbb9b73d63d2f48894967d4149897e8dd35494966832c7000b9d648c2577709742c2b9490d28ac79f9505262e9a3892d63800184aeee12e858572ae5dcdb9e94181a5e582b1e8e5274b2b2400251, 0x59e00164e15bed80167800c1f7f964800184aeee12e85ceb0ae55cbb9b73d64ac748ab3d74a4b60e98192a434a33f163800a354952c325000b3c612bbb855069aa514be95e8d507494c1c002c748ab9d64ae99faba4002e7, 0x47200091a39472000ad26955e8d50d3078b4c9504aa75a0cb5970005327b5968003c67b6211ed0018610cb2500089d0345a60e0000aa3546a0000aa3146200091a3146200126245a38ba4002cfbed85701acf000b3f07e01, 0x6680019e33e39a734002993847080033149b24e6b241664002344ad482cc4002bbb84cc28e5274aecc0002af4d2aeee123142acba9da58a928e510b2f550c30fec276600014c9fd3fa0014ca314727e8f0c2765e0000aa39, 0xb84ba173ac2b94cc23b4fca1d1ae6351ca5c8d50d2574ad41e7d2465ad48999263974cd954308578cc00015a4d2abd03235452ac5822bc842709684e25ab290e69fb3c4cd05c0d01caf299b000530cd19a000092a3163196, 0x6649052b4b99889359d000c3186b0e21994d2911fa3d00b3c97e339000b5aea33800056957a69577709742e758572914b304628559753b4b141d1ca2166ccbd92aa85a0c30fec43660001032278b6cd80015a4d2abd14abb, 0x6820000c3b56820002527c6800000aa2644c00157a69b848c50ab2e65c00157a695774ba8c23142a9367d264a0a8e510b3667e00157a69a1d1d99d2bb66495a9751846285526c75483329325074728859b33b000ce65d626, 0x4c6465543085784640015a4d2abd14abbb84ba173ac2b94cb92ba1a46a81982421384b42712d59488988cabc232000ad2b15777097684c53ed02b228b64eaf8e690a3c4cd13a2681703421d14e792465a08d52320014c341, 0xc54937162d66764640062d48ccec0050ea0e9612edd1a0b74d26b38660000ad26955f1ae632c7c08b3c612bbb84ba173ac2b9572ee698345290e874fc8eccc2e8dd3670ce99dcb567e95a7d24649b4e91aa1a4aecba93d22, 0x66549132119000568612bbb84ba173ac2b9460d14ae9233502a0d3565d4be97256232000ad2af4d2b1f022cf184aeee12e85ceb0ae55cbb9a60d14919a5f46918a1565c92a9d50e8eccc11ca2166cce65d2d4c4cb5520cb9, 0x577709742e75857288ca4ba1a90d2547f98a60d14a4c4aecba7ed26a5f4b52aad95f14fd6c332a48991970002b4b1f022cf184aeee12e85ceb0ae51834524652250d48692a62c7fa769312bb2e9fb49a96a555b2be29fad8, 0x98a7518a393606f606b450009c556299094a6118a390749b5332ae1ec5cc8604755b59d5e9fa3c2ae50aa2184ed1000508a8e971a1800660cfd26a5b8e92cd6ab420011fa6224167e00265484482cc00015a58f811678c2]
private def c_0_2 : List Nat := [0x904299a34d15f189a7000530a49a68004e89a04a8f8548a0d422a62e8a49832920005d04c2a62e80014c34a698000250164f8c758e27510ad214634a00048485b466900009110a66ed180030a0640c8002ac4e212997d67, 0x56934aaf42a8c55ddc2472885a23458b6cd997a8506480592b3955013168209618d31a034e678cf99610b3d871ccd2b24e49d22142a60ad3ca512d2340d5c9b50000ab01a8350009949191a2340013886b69e000ad340, 0x98a7eb228b64eaf9a0319c4ccf19f1e821671ccd4428549c982a7d234294950356c00d40012314a2940029717a2f963353000d4123474966b55a880099320d6ab50000abd34a15462aeda1a39442d419b3326732e16ab43, 0xb84ba173ac2b9460d1491949743286c7748692a62c7f65d25a8dd34a728c50aa45684d0da8a5ca112d91ca21688d162db3665ea1500b25672aa02631f412d4d6ab0c698b425c4436640d4eb3343e6324723ce06a00176aa8, 0x7fe59a273e82240ec000490760ad472c61002bd3e10b68c0ac00265200400002652464708e0002468d91b0005328c4f0c423d0002a6d4eaa04640004d092a1ccc10c4daae1a428c12a200268002b49a557ac7c08b3c612bb, 0x1022c16228d224c7147b0052a20c1f27d5fa12d7017107e58969bf52543bdf43e94260ec002651de3bc0009652aa54000964ec448002ac4e2a6210d95544ac42415958c0ac57b1a630bfc140985069cd69962106fd57f17d, 0x987a91a19808e56558882b2a86a10ab80903ce0ac0c34c5998e881050b19418af5fe589fabff2fa62400299094a615627150e132211db88a8d88e1008423ccacab110565426d55aa954c8c8f6330ae059aa23126201d81a, 0x2543bdf3be94260ec00299094a6138aac50eac43c84c3d48d0cc0472b220acaa1a842ae059aa20903cd6302b15e2f58eb1b5fe65cdb828130f5941a7334e58841c167eabf8be84b7eefe20099432800156271094a654c287, 0x2468c0c4800094a654c2ac4e2a1c261ea4686602395956220acaa1a8423cc26d55aa954c8c8f6166a89742c259cb571344207676c804452388d8c4994034204582c451a4498e28f60020c4ba7d5fa12d7017107e58969bf5, 0x2593b9a7000a64252985589c6108f350e56558882b2a13026d55aa954c8c8f63302cd51626034204582c451a4498e28f60020c4ba7d5fa12d7017107e58969bf52543bdf3be94266500026520a414002652464608c000, 0xc358719cac3476b56786265ceb997180d4687a90d1e8842c390083b312462229053e076cca2c634e0ac57b1d636bfc140985069cd69962106fd57f0ef2fa12dfdbf82cc6ddf383e254b481d800abc0a54d29b05a0b1951b7, 0x18f039bc87b18e001562710b28640030a53209412800094a141d02a4daab9332935449d07aab02e657823a0940c864ca000094a654c2715583cd4395956220aca84c09b556aa5532323db0c229330ae059aa209011d929cc, 0xa1d1d992b390772ea2e2a85db8998ca9f6800c8ca2b1608b4120d6463ed4d814b95160950cb2757c31d181013c4cf99610b5649c93a3234ee4b06535f6f2338808004e21813b800884f4850a3000048c508a100030ae1078, 0x6760d4002e71840d5282c7c08b3d5ddc25d0b0ae5183a1943521a4aa5f4b662c7fa36d097dad86732e16a9e200056957a695ce0d50fa3718494163e0459eaeee12e8585728c1a2948892e632e9a5f4ba8e2435f68d50d30d, 0xb840d712b0f462855229015e12c12825330781300603c040d4002c9bfe60c002af4d38951e4724728859b10100030ae12e8576b9cc1ac2b94b1f022cf06a4068650d3c490d252d6a733163fafb672b53132d54838aa5c62c, 0x192cf9e31c459e002584c74a72dd30c829912a23cc9847b3d51f49a8f493964800a1943638a4f4b945a41c6e48cb1c005c201eac0001e2c1f7daee1e200078afb60fbb6788001e2bd7760f1000bd7758f100055e9a4612bb, 0xa7cc613a2682604d8a438e63400156271094a62b384c02c9f08534867ca38e58e117c329e73180001295627153014542d67098d280b27c59ed209a9474e4a39c727e25eba4002ac4e21294c285ace1313e27451842c5e0e0, 0xb92afc072e6c3386e64482c3d88161ca847b3d67023e49526a85d0d49c038004989b8b5595000094a65852ac4e359c260164f9258fccaa5cf8670de1ec40b0e4c4a84f33ce7aac90a2bf0ec22f93509527033a16b6434ae9, 0x2189b533913138891a1b6687104da31411f41bdaa354000061d4b54000994a09410002343c40c68c000150a5686d0c00234234cb9a1800030ebd970002462704e0004ca48c89913000bc2e1528a52bd59500f021712e35c8, 0xa359c260164f843136ae9a7cc613a2682604d8a438e5d20015627109559859567098a76b228b504af80b27c2189b533c0d0f86d0abb548b621cb0b6f6a800156271094a630ce1bc3b59859567098a76b228b504af80b27c, 0x2189b542b4a954b9f0ce1bc3a9e6798519eabf30f6205872a14e839acc2c933a214732064b4985932698d2533f29851c2cc3b08bd2702701caa685ad98dc8c50a8694b9219aa152354ba42a83373902cab80e00012956271, 0xc3386f0ee1ec40b0e4c2799eabf27049a58e9396cd0baceb24ec4f39507e6f7289098a740b27c2189b41cd6616499d10a1568a1440753d6309d1342cf2164c0a433daecac9ca86a01c0014c2995589c58504aace1300b27c, 0x90403807000954b9f0ce1bc3b87b102c356095e4c279bff80301603c0b25930e0661c94e7aafc9c126963a4ea16b663700e9bc0cd2780e0012d256a62066000252994e2ab15830e4af25929dffc0180b01e054c381a552e7, 0x4620d6ee9e24728859780e44a80a2780e0000392f46b92c9312bdc2b897195fac201c002ffab0c0180b0180ec08038002ac4e21291cd67098a740b27c2189b41cd6616499d10caa560c3af72894628559b0094af25930a53, 0x8e1526a3b304c098a9e9aa00030ae12bb06b774f1183c0180b01e04c0b81f04e0a1653de8624ba769292c470a8e0cd312418de520002d9c182c8004e09da9602a800b848c50aa344351381c80055e9a4615c257789587a15, 0x9bc904a40009d51b96aa6700030ae12bb06b774f1183c0180b01e04c0b81f04e0a165834d524dc1d4e92e549a907e5313323540012c25f9287e4000c2b84aec1addd3c460f00602c0781302e07c13828592d6a7291925258, 0xbba78912a0207336577183c0180b01e044705217a41b3547461c1e0000a64e89d1000a64f01aa00030ae12bb06b774f14b75dc60f00602c0781302c7c90415703e09c142c8a41aaa1692a9dd394b3526a41f94ce9892dc93, 0xb8460f00602c0781302a894b925531a6016582305e095120017c2d64c74f69f2624a897e90a89000038f0267c4ab28a432ac3a9e67aafc93528d2e1480013aa502d54ce00134aaf2b403a5ba2f1857095de2561e85518835, 0x560001449aa3a2aa2202d05600014c9e151200134aaf468869839e000003b12aca06b774612bbb852dcf02672909323e4c24769e561ced9eabf251a895612724f263290002ee30fbb6942eadd7bb2ac000035bba788612bb, 0xc07811654d8a7cbf23e48249497e5ab4a0009a5578c2b84aef12b0f2908f118a153c1259282ca06b774f125c5f126131ac39f292e3e4c2476c680025f4b135d8c0009452652c2e9000abd34a0644e85518ab0840b4180aa8, 0x9840398c549a8ec698d0004d2abc615c25760d6ee9e2c4ac3ca423c462854f04964a060f00602c0781302b1a69498d300b2c0d82305e0963400134aaf18570b12abb61e8c50a9483c08f24d53b06b774f14964a060f00602, 0x92c940c1e00c0580f02605470ac2614c8c3b87f03e21c12ba561e0a9180224c0b2634906504cf4a94f66b2634b7520070002b49a557835185896e12bb61e52118a152028bd1e1e092d774f125030780301603c088e1584c8, 0x5c73652f0b25ab3ce7510147a8fa538b200136670cdc4bc97277101000bc232ae65c73652f4b75dd42a63a505df29a4423d48d3d695a3e48f1dc5900055e9a4ad035bba788612bbb858956530f46285407148478405179e0, 0x61f8713cb1a000ce6782d561e0015830f56000312e2361e001582b0000ac158000560c3f122b00018970d30f0018970cab0000aeee130e99a8fcc180006b30a3e00e5ce3095ddc2202c3a4b2502900005923f20200178465, 0x9e93b9204e59d498c020006a897e594c848ad50004d4956931aa0006952800249c48339a75a62008003132d448339a75e299d53953134a00129802a3d47d3d4028004d2abc610358f930ae12bb4ae60d0aa3101c8fcf02b0, 0x6b3224100e5ce3095ddc2202c3a4b2506ac0001acc8904039738c25777092ba5e92c405aa8004d2abd0aa31b848691a3085130992000040889a270070000156acf347a012510060013365b80400f2765400200cd511f4e8, 0x46285583b580000381addd3c549d2aad6a5ad092435800003973835bba788615c25b2be29fa5b606d5a9d50c49cd5c0000e5ce0d6ee9e218570928303a36b5e9cd0b684921ab00001c0d6414c86aad592616e8e48fdaa800, 0x2dd40d18a15c587819cad4c4cb5520e2a6ac002a400e06b774f13574c4d6198b2547b296522415a8b566b4b8c54d67162d6676d5c0024d4b71d259ad56b2000ad26955f520070c2b8498998b56a814d1262354345ba7e358, 0x5ccb8d30a579b2d5c0015a4d2abc072e706b774f10c2b855258c25f4b07e5abb506ad4323aa4b4834ee5ca4c46ac0d0d16ea074fd23ad1a5c8c50ab076ac00157a696a00381addd3c430ae13566a35069fd34c5a9552652e, 0x45f4e90924d5acb456d23142acbd9b2a864abe9681fd8828480015a55e9a51780e4523095da214720d6ee9e28ea9065c83340cd422cad142533d53b5b3fa8480029939881913c236b60029fd3c4bcd680025f4b14d1ac000, 0xc294c8210420019cb255aa8f67835f000abd34a3142acd9ae80001c0d6ee9e26b942d25539a36d092435c000b69232d6a5acc92b35c00056957a6901c8a4612bb4428e573a5eb8495c1addd3c4d6a9a24aa1b3f285a4b, 0xbba78992b396beb53133195aa9065c62ac58ced6b350664d0931256a5b49518a15688d1597c5b50aaa0262095a07f5a634e84ecf19f021726668c5c48636e55ce19e82e678002ac4e212dce000094e7dca8004e2ab016393, 0x55e84807229184aed10a39b8495c1addd3c4d7118a15688d75a2b2f8b6c959c99e55013104e26632b657c340432cc9a124d4ad4e9a724e67ccb28690b5649c93a34f2724b0a538633c0013495a55e039148c25768851c835, 0x53c9c93a06b0a65289893971c1ac002af4d2d6cfeb5b000abd34a064428e580a12846d38002993f48480026955e3095da214737092b80e06b774f119ea191d525a41a774ea5ccb4494d7685d1c48eb59a825b33c0013495a, 0x79ca78002692b4abc1addd3c543007229184aed10a395ce97ae125740cd756d52ea32b65accca69caa0261fd6b6d0211cce4ab3f6a022f8b2c503590a39c9d19e90b53c001562710d61ac000960d61ac00567678cf81690b, 0x56885922896d70002715581a43480055e9a4ad0c2b84aedab25701cb9d2f3586ae8841addd3c467a3b4a690a9296ad3ba694e525d0c96c9214f3259708656da4d42ad12994c465ed4d5404c5a0d00359d63eecd0648e0, 0x48b1f1ab0004d25695780e5ce0d6ee9e2184aeee13564ae9791ca216ae8a5ac29e9972d5254d7a7692e8624861e819aeb4e5b54b95404c5b31d0feb5b680b56672559fb50117afa0d31658a35c4e49d09c94a214e5d9629e, 0x9fae55cfbcf22c2adcf8002b51048b09f79e379e73a920c45800298752ea400018764ea40035553c039739f13f91159f0a8668f3864b9f00048c540a800032864b5f72a0014c2c66be00182308550d5c002f096f33639a4c, 0x75e0002526673e000ad26955e30ae12bb4ae931aaa9e4c003973b03a8297e83a5992b3611f3564533f50d235948b5518a153c11681dcf0412a7da02a7028c116835350c7a2b228b64eaf9cf9d73accf8f40002b4d554f260, 0x4f8a454d29b1eb0041402c506b940cc130003d4142e480200058b1c4ea4898009458ab1842bfb0001218eb1b5fe57449a7358c211fc0005309f93f00043682610be8000ec9da8f47ac0014c28d76a0014c28c7640014c293, 0x5be12d7f03d6504315bd67092724e74f021c0014cb0a03a074002a852ca7d88b404d09fa0a275828000254134daa047a9208280002528702605a098000940593e3488260580004a2e01200b0b14f8485fc3fb82704c00096, 0x3a439808e49e03020b2724e89d4a513129a4d5d4b660ec1f9f1076000061f13e2000ebc7a94c25c561b327b1d1058002984f69ec00271558129512744d0a153326d1ea0e9571730784897110e2bc480b795b054a11530f7, 0x2183feae55b213552a99192b8dedf11a71603999bbb32425313a304000a61d9bb3000061d9bb3000ab02d3e2000259bdb7b000a9eae87e000569578c2b84d5c3600e452aed2ba35498d5537b9f55c05158baf7acfa154414, 0x16025190b3312612d3b34907e05c0004a5309c2150002b49a5578c2b84d5c072294348d610be840c051824f06a7068002af4d2569ca80e45230ae12bb4ae8691aa4c6aa0d6ee9e254e1f9821d73ad0859f2060640eda0286, 0x21e9c1380000262c559ac451a9c155ae54e00014c26e4dc0000c26e4dc000ad296626aa14fb11680a9dbdbe234e250582b3600c79d93b5854210908176369d8002ac4e205c0b80012c1214b81954cb94162e402e9c94710f, 0xbba789cab136a61213b15c23354eaa26e30ed7d918af26c4b908b627f607a00987000ab00f01e000a61fc2110005695429653ec45a02a7128acd80322764614c3c132424b49abdc4e0c8508987000129382700002c53928e, 0xa59a026f75f0512b2625f096e620c01c80780f0004deaa14b29f622d012b2625f096e622d90d80d60b2724e85289894d1e8b84e801e26a078002966809bdd7ba971e3106601e7b2078002692b4aa14b29f622d0153835, 0x55e568072291857090d2d0842f39031f1076f3da00ab22c4580027155813c7a0009492942784f000abcad2564c4be12dcc45b21b1263558340756810e550a9d4b301412a7da04f062261d37baf828f586001e82c4853a01e, 0x5f096e620766a6e56972d948e079ab86c4528d47011654e535f401d30e00134aaf2b42bda98c2b84d5c0722957695d0d235498d541addd3c4aa153a96578fa15989353ed013b3235fec84a613625c611d9b820f853400269, 0x22cf3c549f188a4580015a4d2abdca80e452b9c1addd3c430954296578d013b14726a339d4a700009c42985300056957b5553c965304d801d2551f4a45aa30ae12e7606aed2bb564993f6a0d404bf51e839e8a4c95a92262, 0x4d2abcad0c2b8403973b036aaa793024c9faaed2bd414bf41d2ccd892a8fa522d56ad502a39e8a4c95a922625f096e6207672aa16972d948e079ab86c4528691a8f494acfda99876bec79d90e6174dcdbc0530a8df5382d0, 0x92a03973835bba7886123e94b2916a2d522d4ee9d5354949612850da171da5ad1c48e9056b62a30e4580024dc5661c0015a4d2abdaaa9e4b29824acd847c038612bbb848d50d2576ac8a5ab91661e8195e421550b408b000, 0x9fb506a022940c97ea3a70a4c95a9252e4c4be12db3f94cb656aa4799caac002af4d28c50ac5a4e0001aa80e5ce0d6ee9e2184aee9dd3aa6a9292c2504bd43685c76a8f47123ad64b693637cb44827a00035553c965304d8, 0x49535e9da4c46ac0d0d2576ae5ba7ed40a8e8a50325657908538524a5caa026262562d016caf848e96e6747e5aa736524a6214758fbacf22c000ad26955e45992b5553c9812c80e5ce0d4612bbb847a1262356068692b96e, 0x5840d48b47c985732e75cfba17499c1484aec68c1a505568f673ced4be458004a694ea796aa3e9d53b92e2ab00129a53ad547d396754d89dc98d4f0002b49a55780e5ce0d4612bbb84d554f2594c13608b325556c6265cb5, 0xa6567abe504a2eb21e1027335030ae0001281d29709211c572a302604c00096546a8c002e75c621d679520eeff8bebff77c2a9678002462a85500068cb3cb4955818b3c003fe2f7001df8a859e000612bbb84ba0072e7, 0x29030ae12bb4aec69739834a00191a2154348c403aa75e489938282874c217684c2c2a7d67d6457ca2d93a8200056957a69185708a42344340d63e4c257695cc1a7042a8c40731a5ce9400300754ea257684c2c2a7c57282, 0x1ccd7d728004c896e982cf0013aa41ad550400134aaf2b45218d4f39ea30ae123406b1f2612bb4ae60d0aa1a46203973a5000c01d53a40098d000a28562a2f84eb23504d2005a6817e3e19200b00056957a6901c0d63e4c2, 0x3c530a3e23e8ee5218d16e1857091a2bb4ae60d0aa1a462b9d2800600ea9d7d014098d007e12e4e8c8c850ca67ccf1e79fe77c0014c3787620000c3b16f00008f4393f87ec83b3e6660013290720e0013292323c478000e5, 0x7fe0000c3b0760000ad26955e02c615c25765212bb1a9db3d40716e4680d63e4c23068550d2315ce9400300754ebe97901444c8bd72b337b2f70000c22900d63e4c2b84aed2b983480c69d8bbe7b2000ad26955e0381addd, 0x22cc68072e706b1f2611834a139e76ddd3c53d51f4775de93a40247504b3ea449501690176a3442a8691880600ea9c2629fac8a2d93abe2dcbe97922645eef9ecc0123d0e21c9f33e8cf9df000530ffe0080046e470543b0, 0x5da8d10aa1a46201803aa7098a7eb228b64eaf9a001450a5b97d2f244c8bd7791649d2024aa47504b3e75d487b8ef8550910f90e6089b0698f6600c383e67d19f2820004b93932325e9f9ec8002b49a5578c2b84aeca4257, 0x45ebbd742c2b997388b5dd3c53d676a3e8ee02d412d667091e433be5caccdd88fc25c9d19190a194cf9e79fc00c002e8dd377c000ad2af4d202c07035bba78a6147c290c6a7aa3e8ee30ae12bb4af3b679ae730694273a40, 0xb845b9262ee016000072e706a3095ddc28f9308a425763460d2800647b29a53aab5aa8f97c4ea9dd3a13180600056934aaf185708a423406b1f2612bb4ae60d0aa1a4620398d2e74a001803aa7480131a016e5f4bc80a226, 0x21959d5eab908e125189e142b098f400055e9a56b2f800cd552c80b01c0d6ee9e2184aecf453b4aa98d25258a3942e3b54746285568a39442cdb16b395a98996aa41c552e71616e00056914948000018072e706b774f10c2, 0x6aa865df3626f43fc173cf7b800138aac3f8cf99e9fb05d51d5906d05c000648cb63cef80012e25a9d19c00097731923b330013ea82a646340016b2f85a290716e2a9738b1410005589c42503a0549b5571731ecab53303c, 0x9f491d2a52e826000ad26955e019aa8c2b84aecb7257a8e961265036ae8691aad64b203805a295ce0d6ee9e2462855282404e07a0f02a80980c8ca2e564ace5683405a989941476928c6999b53670f7208800550131a0006, 0x3c4d45ee52e61a91d2acfd834000ad26955e039738c2312462e12bb4af51c0324ca068691a80b4520d6ee9e2a18c69caa4743ec369745c550178192095a0d8d820a17a10580000e06b774f14136a34b923a559fb04c0050c, 0x6482553ad0834c6986b023b87799e1dc00056934aaf1857095da5700c93281a1a46a03805a295ce0d6ee9e2313059a8d2e48e9567ea1f61b171540325a106a0b0004d230ae12bb4af51c033555caa152650301cb9c1addd, 0x734c10bb3d06d822cee000094e69cd0002b49a5578c2b84aed2b80649940d0d23501c02d14ae706b774f1351a5c91d2acfd46ec362e2a8064b420d41a00056957a691857095da57a8e019aba1a46a9300700b452b9e2d426, 0x550b40ee00055e5693480e185046e12bb2dc95cc1ca45a83d2528066ab51d2c24ca068691aad65f002d14ae706b774f103b504d014347694f2523fb3882c771099668354318d39548e8dd86d2e8b8aa02f032412c556810c, 0x498b597c00e0168a6819dc5aace5032fb4e104cee0004d230ae12bb2dc95c0324ca06b597c3554b202c072e706b774f1411826c357daa864accd58b533b87700015a4d2abc615c200c5b9aba1a46a03805a293b88195e421, 0xc8d40700b4528197da70a809892a524822000615c257695c0324c8e402c07035bba78a524a68e8ce51fad167ebee67b9aa80b440000e06b774f12418ea9357c2d64c4b459839a00056934aaf1857095d96e4ae86803235, 0x56934aaf06b774f14115a2b556a4b867602c1db4064a30ae10066aeaed2ba1a46a930072299fb501310694a9416922194809c0f42a80d60c8ca35372acd1bc8e482c003154b96778b19d8002b49a5578c2b84aed2ba1a, 0xa670591ba1f61ac0a2e2a85db5901283232882558ad0516d4d93abe83543282b0472a1b21cbe25651219e90b3f8c8de78e62dc00156271aed1200000e5ce3095db796f43761c800550ac4072e7184aed0cbbe7b8de46ec1a, 0x8ed2d4b724d8ea9065ccb44b6d42a3a474727728e35d44200134aaf4427700015a4d2abc033554b203805a295ce0d6ee9e2184aeee12f85ac5b92623543495dab9dc4c736168ad4c4cb5608b250772e14fb40504ce23b24a, 0x84319c002af065194000c2b84019abc165a20380594852c1301dc4b89a00157a6957912c000c2b84aed2b806498d5525258a0f0e40026955e86a0b0002b48d56880000cd552c835bba788612bb01603a9d53b49496286d0b, 0xc4c038ca032184aed73a5e43e8dc033554b28a6e124a72b4ed1aa1a6aec341db04850a7da03d004ace20d4b94832523fc6c67ccf4ef448460ac863be28de000859fc646f3c7346c00030ae10066af0596880e0165223281d, 0x5a80c8072e743e8dcb70066aa965148c2b851be3b3324838aa5c987432d0a9d235434d5d8683b850bb54fb4004b59145b2757c31d181dd67a42cebb238d8328638002b4abd3480b40cc9504aa75a00d6ee9e2672b565c014, 0x2b4abd3480b40cc9504aa75a00d6ee9e2672b565c01401c650190c2576b9d2f21f46e940035c218f43286a195b6ef91aa1a6aec341db7b850d0012b388340c80015a55e9a405a0664a82553ad006b774f13395ab2e00a626, 0x1749063b4a74954ed1ab5761b11d9e1d73f871de3814000abd3495a01681992a0954eb401addd3c4ce56acb8029898033554b203914ae7185708194bb9e29063b24a72b4ed1ab5761a0ed823408d8cfa2390a2449d019000, 0x654ea9da4a4b142e3b54749acc92db9a9680500015a55e9a40700b452018615c246a86a2e032000abcad26900cd552c80e0168a573835bba788615c240c65192b39413899538145a00c85eb536bec799a4bb9e22c0730ca, 0x18e901381e83c10995404c328b9592b39042b41a0626632c7c61a410db37559353890cf4859d76471b0650c3000ab03686d000dd5b98c318600134aaf42a31c002af4d25b8033554b203973835bba788612bb46e87d2f014, 0x3c40380594849ad0a6ea464914b5188c74809c0f41e0550132329945cac95683406a6ce1ee0ca000050b70c2b8401910b5757695e0b2d1498d552c835bba7880700b29143685c76a0f3f19931a432935a12466a295a96a31, 0x194b663a5035aa0cd31cb868461e08a484e14b46500002830ae12bb44295e0b0065a29301addd3c403805948194c6a5cd41a7e61d31a706a104c6500055e9a50318700030cb70c2b8401910b5757695e0b2d16aa9641addd, 0x1c02ca411606a61e25a70842aa2922d04c938a675404aa75c000c32dc30ae122182c01968835bba7880700b29032920e268eb1d19cb4230e91924270a5a328000c32dc30ae12bb44295e0b0065a29301addd3c403805948, 0x2b44320980055efa1f40006708640581d21cb41543115dae6866b6226a9a04a93710aa4208800432c79d90cb26ad89cd0006a630137bd65da000615c282c0196880e016520c39d74e14b9180001857080335757695e0b2d1, 0x1d2996ac7f186019260c2b84aed2bb1a490d552c96e49b460eb83b680a7d92a196af05968835bba788a4338822fa210aa70fd194ca2b182757176ae550cefaadbdc6f6424ae41a2331bc3f0004d354e378004d35520d000, 0x6092ec1700055e8263c8004430e46547f186019260c2b84aed2b814928c692400e94cb54b73554b20d6ee9e2a494b9ac86c3af311a85036661f8eb800212de8968cd764dec0037a6cc334a5bb221200005a210290e465494, 0xbba789184b849b3110cb2589ad01aa82e180c79d90cb2964d5d982e00001910a4c1857095da570290e46549463403a532d518719dabc165a20d6ee9e2016521aab7b3ae8c463a404e07a0f02a805d1e65c2d077cf71e7b38, 0x8421f800035bba788033554b2038654a65aa8840a4399291fc61a4c1857095da57634921184b82dc9366207e666d41abc165a20b9729e8a48c58170004430e46547f186019260c2b84aed2b814928c692416e01d2996a835, 0x5a20d6ee9e201c02ca42855627a154526896ce56a87e9712e526a48988328000c30285b910c391857095da5700c9301addd3c4038654a68ff2516ab1a4908c25c24d9880b83f02e00030ae10066af0596880e016520ca10e, 0xc4cde9b98b66f600192a195aac651096e1860b8650c2b84aed2bd4789ad014fc6700cd5d68835bba7880700b290d5537aae562ebdeb2a7828334603e86f5044744bb6489ecac17a3005ddcc9d700030ae10066aeaed2bc16, 0x57c02d542d08732523fb40185708033576aa03973abb1ac3986eb5f6462f485bd567c77a08800432884b70c305c328615c257695ea3c6700cd54361d777cdec733e821a75c0029821a434000e71ccc913c3231f0fa000319, 0x19430ae12bb4af51e26b4053f19e1cb5782cb4405b253af491188c74807a2132a8ac8a19df2d0516c9d5f4116f61b55944867a42d392745004c48518b7b8cf1a30b618071de61c70009a5a334600088626a8653f59145b27, 0x1c0d6ee9e22dcd0a532211860b8650c2b84aed2bd478ce019abc165a202ca4355432936621c730f12d382a8a48ac4eb86c77cfa1bd9c70005698a9d7000019aaa592dc9368c4c44320381addd3c4d0a5362694e8846182e, 0x8ce1d99c2ed03ce542414d7d0c79b30ba20ef1c0f0001857080335782cb440700b29061e25c21550b418a8001857095da214ae0baa38142dd058032d106b774f100e016521a14a65aa71d6ccb84c661ea02704c5490e3800, 0xbba7880700b2909d9be8a10ed168458004d222c3b0004431354f80b028019261c79f430ae12bb4ae0baa3d054c44580716e4b6cfe532d59c4b41543118e470a1cc7f06b774f150c5b2d552cd1848f4fe6206c8ea30c65340, 0x89aa7c0a24c38f3e95da5705d51e82a6222c5b92db3f94cb56712d0550c4553b158731fd6ccc40d80d6ee9e2a1830c654676aa965ca8487d0dedf12b20a822c6035f29a2522f01e0005685814d00119c615c282c01968835, 0x8ff29e9fad90d80d6ee9e2a1919daa8566f43319227b2b05e8c01777325e8005c27c41595905469edf5bf0a10ec1dda3056000ab02b0560000397388b1500c84a0004d22404580001c02ca40c2b848860b0066aeb461081e, 0x5c06107aa6a5c29d0c001e000129409800009a448891000884b70c305c328615c257695ea380649871e82a5b989135a001e4def586000b0293e93111601ccfe532d59c45220b3575a3085683af8280e84a29f550c458cc39, 0x7ee5e8002651e43c80015a2424840001400c885261c79f430ae12bb4ae0baa3d054c44580716e4b6cfe532d59c430c6544d680a7dabc165a202ca44215a0aa18881e0749bdd7c142f439c550910f8c915b27b812a95c9958, 0x9f54152d86c4c53119fad9a7f29a3fad59c4c540f47954eac4ebad072afa1bd97a17a3902b30479cf41e79f003c0005e8e40ac1580044d562a19a00c2b84aed2b806498038059486aaec9dab342424d590bb32c447879108, 0x4d89a800096b2471c004391857080335757695e0b2d14980d6ee9e201c02ca444b480ce6936264913ea5ca564832502b0004425b86182e19430ae12bb4af51c0a44d53f19e1c8065a29301addd3c4d54072e7016458e3d0c, 0x1cb9c0596e02830c175471940782b1c7551591352b1516c9d5f26ca4d215188c73c109992b395a18996aa4197002a5ca19664ce1a9bbe7b8d886b0dd1fef56361dd67a050002489f54152b262a7e9b00026ab269a800096, 0x57c251542b150a75d5da574991ca109c24e0c561ccc59aed552ccdf6804592b5244c951d313e89c4b54e6ca494c428eb3341709d06490b78ef199e9f203c00110c4d680a7e338c2b84019ababb4af05968a4c06b774f1355, 0x4e10e662afb49807a7d248a48c548b4e3a80d5e25aa8562a14ebc216aa9666fc4d68119c363e84c6b66713be432735bd10a17e9d1343241f00b8002210160518798718570a0b0065a2038a435789671d3544d53f59145b27, 0x18570910c1600cb440700b290d5c0a30f896aa158a8557695d2647230f084e12fb8733166bb554b337c0f4fa4900ba81d4777c8c172ad539b292531d66687ec5c3c703c000615c25768852b8065a20380594882c05187987, 0x63486686c165a2521abc4b55061e10a706aa9666fc4d68119e922300d8734852744d05309b13071e0b800006442930615c257695c0a4399ae03805b0f5f607a83b1a06b774f150ba1ab44a441630e9c1a835148f4b817000, 0x6af1ca1cc4d6800526fcd798ac3cc3afb896c5610aa8384ac54281ea171da83b1a5ca0b9234ce5aa7365210a6687ec5c2741a842de533d3ca0500002e06b774f101ea1601910a4c1857095da570290e66b80e016c3d7dd07]
private def c_0_3 : List Nat := [0x74c3740004a74832800271040080001c74d4aa02629fac8a2d93abe01c02ca40c21421d83bc06186003136281280006a1e5794158002ac07c0b80015a24407800035bba7880700b290019aa8c25777092ca21498b460b257, 0x9c78a44a0c3794080ee8ca35c3743386906cdd616c1005e0800015a05e0bc0004a05e0bc002a154159c8626d16214017ab22e44293a268518488858af126acda5ae258a0f87c1264e60bc0027106c0d8002710ce19c0004a, 0x496b59a853b9becc9312fb4c94fc1000001cb56534a4016aa16832530e07558a85098d014f9d700cd540a5494b15217391606a308851c46687ed3a2681d22e08581e1f0cf591393890b7d5927f7380b842afe0ad314e7184, 0x5a0c94c381d38e9a94fd64516c9d5f014184aedcb39130a1b861b820f855db80940009947606e0001294c9990ce0013886e0ac0015628a05e00005aa85a0c94033550295252c54806b774f100e5ab29a3a02039b3325b247, 0x4d25b475000016aa16832503a131a041338e9a8033550295252c54806acb19f33c56442c17b930ac9c93a280296485708675c0e71880941864c46ecc501854cc28ca1280002539b1ba001328ea1860015404c68042d4000b, 0x6a0756832504138a672540bd38c4a10a6687ed3a2681d242c7c33d649120e70d24ff3140619b3ca328d28715204f87eb6301800005b2530eaa026340826a7d589d738e9a8612bb06a328a90dd7783ac750f22aef7865000, 0x5a3059abc2188e61cb1b257ead4cbebbb1ba0001addd3c4038059481857080330f98a61c4a24ba76b460b45d1940028650d4902500015a15e080001c74d4aa02629fac8a2d93abe562a15a01d700cd540a5494b152005916, 0x562a14263403ae71d350066aa052a4a58a900d6ee9e2214cd0fda744d00807490b03c3e19eb93890b7d3fb9c336bf84c0ca1ba92e869d6192f60760fd194000ad2b31fa0014c04a24a3b00032201c02ca40c25777080353b, 0xa91524df835bba78805b395ab2e16a32500cd552c2b20ac9d0a585b4974ee33a8525ae59a9b826cc6a474b3b6a0458002971ca39d620e90009d15901406b774f150ca1a16c9ab980b60013885b0b60013883f1ba000062a8, 0xa774e525d0c128d6560a50a694c93205b000019aa814a92962a400e016520615c255013158b400183299633e678ac88582f7261593a14b242b85908671bab81ce3100b692e9dad182cd5e1098764b1e58311688c03000014, 0x6b774f10066aa02c0724a4b11da5a99e0b60000a035bba7880700b290b9c615c200c0302da4c5a3059ab86748112e93b395ab2e16c2d66a14b5364769f8ce8060004d2c343380000cd540a5494b15201addd3c4039738c2, 0x2b48bc7f8000280d6ee9e201c02ca40066aa3095ddc201895d1c9dc0b74ed25d0ca1b2d84a47f98b46ccf23118e329aec5b65ea1592b398caaa0262d06a6b54feb40970ce1df219734d88728ff79e0300015a68832800014, 0xd6ee9e200c30ae12bb4ae16e9da4ba1b430072e74bd4d29c9dc4720300a00b290d55a130f69cd755404c5af4b8feb5b680b663a626632b5667255a813f4348ff5f4d7212a724e84589c94a258e189280055ec508b000, 0x6701acef39a3acf387205b00003892ca65aa0d6ee9e200c30ae12bb4ae16e9da4ba1b43173a5ea687711c80c02802ca435569cd755404c5af4b8feb5b680b6667255a813f4348ff5f4d7212a724e84589c94a214e5d960ff, 0x497431acd194a14d2992640d60000601406b774f100e016520033555ce3095ddc24ae9791c9dc0b74ee9cd3449743286cb624b29a3fad51fec9587cb85b69350ca3118e32a625328b6cbd42b5377d1955404c3fab41a0443, 0x30ae12310161ac639e006b774f13395ab2e10cb0f01c0196894882c9c0ca3573d00502da4ca1092e33d48a92031aab596853128c47648ee55a806c1d2dec7f80000cd540a05ba92962a400c06b774f100e5ce30a9dd39, 0x1cb9c615c20168c463a503c0ce587e261ff2e58d2419283fc000c2b848c40586b18e7801addd3c4ce56acb8c4cb5187b2582c019abad13d00502da4ca1092e26b408ce0390c8ff5aca0999c76670d4dcab6226a4d93a0ff, 0x55159192cb84d4ac56828b48ee5593ad66a0af92d86c1d34c4bd37b17af89594480a8cf5be9df1421da130320009a557b0226200134aaf43e4940006b0180d6ee9e299f2e58a91600001835a4c6aa0502dd494b00d6ee9e2, 0xa929600580e064c3e6bafb6340c80011606b774f100e8ea0c9208320000502d8ffa4e01835a4ca1092e26a9f8ce30ae135782cb45aad494b15201addd3c40397380b8ed29a3fc945aa9918d4ad46e49433afb2621f8191c7, 0x4b152006035bba7880700b290c3e6bcdf30ebee25a30842aa16a9c239aac4ebca494d1d08533450a2e02a2474329d1340e5838d407c1160d8c91b98cb1840015791622c0018503022c000ad2260a80000306b498d540a05b, 0x5ab8986106b00cd540a05ba929600600b01c0d58aafb99e905184940160006103202816c7fd2700c1ad265080180d6ee9e201d29a3a34248eb58728000640502d8ffa4e01835a4ca1092e26b408e430ae135782cb45aad49, 0xa1a038005c2a6d4e28a24d49d44e86a48018000035eb01602c00528a52bd40580006a038035dd3c40500605ba9352035a4c8cf4207fd2706430872ad50172e123a195acd41acb420d93123b07e62cdec668cb63c018000e5, 0x3a6f5c3f0002b4abc03807000abd34b070d600157a160b60013488d06a000035eba154269dd3a49e93686ad65ea91e958320005691901400142a84dc201d4aa8924da6f44d27248a1a03800509a14032e12f5a5744d23a4f, 0x202394002af4d23206400044a80a270c8000568530c2000018195eb01cb2eecdda0160528480d0749bdcfab12b80d452bd675eaa153aad0b61e035cd94a68dc92b0995719a0742800e2c83db2a5949386da79a1aada700c8, 0x6804f84913583446637892000e7eaa93e0000818032269624d5390b32ed009b0001fe079a009226b0688cc6f1fe000250f326a000ad092124000ad26e1fe000035eba154269ca4d0160500686b9c13659fa539332ae330c8, 0x2a60004b56c2a4000035eb5eb4241953949cb768524d040a140581401c5701aaad0f03942daa71fe4d90b89227c52d82a681f0531920831fe00182b06130d1dce4196246c8a60002b4d20a58002b44f89f0000941349f000, 0x63abfcd8828130c90b6b9c5be6dc172d227e515c2879000a642528709866059aa22b2ac4578805fec6c4c0835fc5b4002ac0be394002ac0c8190000321b2d7c6c0c201616c470e511c000a9d6d2a60004b1532a600132d6e, 0xbd7424190d96be3629ca4e5bb4292690d646308058145ea3fca92be2a669d93a8b11c1e55396e0f20001028553ed02b214b03cc449b34c12a0b8a60852dc0018294c370530000d934e19072b5f04043591a855384f83c880, 0x6bf7ae8550949d4346690d646a7da014b216079343371f0c906b96e67acd588b9c12ad3442b4760c5e86b8004e2ab01e97a00001af5d01a1a03965dd9bb5428ed3d81fe978fecd992d2ca36a3f2dc002a4d483fe3fc00006, 0x21a0806c53949a9383cb50a549704a4b68e31f8472a71aea709f080124c757f95c050260d3b245a65b5ce2df36e0b969185910b297e4664a69469a07900012938aac62e4a85d16e30a0009b859196d78b700000ca9c1925c, 0x15e123170b1522a49a410a4e49d5708f92e80655330663620caea730320000caa454c0640015a3326640004a5546640029932c658002a852ca7d8884854ec79922781fa3e19188e000018195eba154240580d50a365afb23, 0x36e0b8cf00021ac8c7c26833c52da029c050c74d70002b4678cf0005300accf00021ac8d922781f0658000db63cc913c08e0403f4eb8f84e8659908f9538ae0ba0003320647c8002b40640c8000940640c80012c9f08626d, 0x54124ca847bfaaeee11cf3a508219a3131246050a1a11a860dfc342347c2229d3000061da1bf000a651a1ea435070dc00002a10020000c308f0d900054e6b8cb35f040c8d42a6833c52d7fb40124b484c16d2b8e70d3adf, 0x5777090d21841b0c61841f3f487c0a8123fe0000a9ff02a00091a2e3fe001785c257708118b0e36475afe9dd83e7c106c4186877d0e9df000b99719de46d170ef8002468ccef000bfa624eb4403ba00091a2a3ac0007b2ad, 0x3be8acf09db442758ffc5a3be002fe9df3b67755ddc283f10106a368b71050e9e686a8ac005fdb840a87b04955a654239d33be784ed9003ba7fe2d234234295109bf8803391b91c45474c0001876c8a800123456884005fd, 0x4308da2e0120017f409213416aeee11cf3a47fe2c23631316621a183e10d409800bfaaeee11d3074a5c248133be754e79d28410ccffa3131286106a1a869160fd21f024048005c244275a211ff00074c0983a52e126fedc2, 0xa754ecec0464bae12a3d4937c27c0004a532a5009d0a50e3ce1bd05482761d0bf32a27600009662ea694d84f94c2e0e9800094ab138a872b2ac441595099754090130017f55ddc202482d0981386107cf81db44275a18c43, 0x7b68384496579a224000c9349290b280034468d8e8c9000a65562980949c543ab158c04e850c92b227e860f31056542604daab552a99191ec66059aa20562bd7f89834e12d5c04863a0a16f9b7058c6e11a3923cf9507165, 0x50e130cc0b3544565588ad157416642454894704f8005589c54ca98094a1cacab10986605982b52804e3ad0c1e620aca84daab552a99191eca89630af5fe260d384b5701218e8285be6dccbb1b5ccb8d0c09f20e64cf33e5, 0x5702cd51048a154323a8505644482d01a1002bce9b1d636a517f82835826139ad32da4b025adf36e0f96913811209a11a3923cf95d3a0e13e0980004a4e2a655604b50e130fd107326f95d3b8441c27c1345704c0014c84a, 0x6ce4dc4f8005321294384c3302cd511595622045831c60020c4bafd1120014cb0a094a6138aac5cca1d5895910565571a1862e1300e19808e100181b85cebaa6ca29672725030138e81382790194c3cc26d55aa954c8c8f6, 0x5c647a3ac2f0b232c9b8ad08cd9c838005321294c271558b8c8f3178e929879a8756256441595098136aad54aa64647b198166a89622c651a448408b01121418e28f60012e3a88312eb802c8cb4fa0b0b8c2e07e2b022ad3, 0x9d268c3e8c97b6164002e75ccb8cd14778d51c6eadf0be37dd31df2bf138af9df94c17d2fd4c8bf92cafadfb346000d12479873392724492b2ad291a20012024324e9b496525cb234400138aac0a22fc97b6232e00156271, 0x10413426198166a88e3047060b9913595370b9d754d9452ce4e4a0602708c4f88015ebfc4c2d38e8ae02431d0509ccb684b5be0b079d55aa954c8c8f603469cdb83e5a441c9631b3a6b8c8f1010b232c9bba715a2ae1b997, 0x15a000252ac4e2a6543ab12b220aca99808e131272d648c91e9752b4627850ac1b13e000252ac4e2a6543ab12b220aca99808e1329d53549abe16b25548d47295a313c28560d87d000a61852990949c55631794ca1d58959, 0x370b9d754d9452ce4e4a060271d25304f1e6136aad54aa64647b2e34300982c9e60fa27e86c775b62b554c885ec919191e3913108281de2242014a0c932701413000094ab138a9950eac4ac882b2a6602384c4627850ac1b, 0x80f00cb2c7749c68a9d4800e69346d2476c920c97a5b968088002e75ccb8d784d916531d2f25096f221772f59574a5299070004682cc21204001329020b20015630a094a6538b1750e5657304c0386602384056220aca830, 0x224204580890a0c758e28f60012cd08975c100cb898e07f150110005321294c2715591d079a8756256441595098136aad54aa64647b1985702cd51048034200579a763ac6d7f8281309cd6996d096b7cdb83e5a514cc6822, 0x8eeb6c56aa9910bd9232323c7226218503e07988942c1008754a0c932701411000614a64252985589c54395962e41d1484c202c94e4ab1105654cc04740c04c274a60603cc26d55aa954c8c8f644cb995e102044b116328d, 0x672725030138e82b554c885ec91e9652b48cbd5662439f53f12b04e000c28252ac5329c571ae609ea1c2601c33011c202b12b220aca830370098111de62eb9d754d9452ce4e4a060271d2530f309b556aa5532323da8650d, 0x7cb4839ad691120d272e8a754ee8e2c24b691083cb499092920a5896a1cc005ca98441c0004a50eac4ac88209a91e8e52e49c92d7c3ee9b495097cad0e600156271532129439595cc130cc04756220aca9b85cebaa6ca29, 0x37136480a29672725030138e80988102209c1cc3e89f0260014c84a5309c5563178e929879a8756256441595098136aad54aa64647b1985702cd510485ceb9971d0a8ea141591121002bd8eaff05026139ad32da12d6f9b7, 0x89681878440980015a3ea08800006016b754e31d36205006deb9b3258c3a276026c809c208e71dc0e0c973a04c002af0380700030a0680700004a5589c58529950eac4ac882b2a6602384c5ceb998b84f080070182ea, 0x4a68dc92b090612ae3308f04d3805923d9320d0200130009a5578400800014caeb08000134aaf4040d00000654f7ac072cbbb376a8550943202c06a5346e49584cab8cd4c1f794a29209a6f0b232eb2a79a3b47ab0e4d830, 0x5649fdce02e10ac48a6013000a9c0cb4c12a2158317a68e530538300000181907e2e8c8ccf145016a9d86196bd74252750da14a15af8cd0409343c80e597766ed00d5384f8262ba100c6c492ff0f420cae29034e4e432013, 0x5c1cc00323622aa085ab506a2943c06b09d3642780046e494de40e09c000ad082060000030320fc5d0cb35f040c8ef5d0949cb768524d50a02c0a00e54e6b809a9f68035c8594b03cd409b2f5060c455ab3d14ae4e242df, 0x61959016cd930e89d80c2005a000035eba154249b80e597766ed21901603529a3724ac2655c6604c2ca6f2ca32f3cd3c8340800b40055e052a694d83a5bc2bc912ff68e21425b12050b901682c66a0a40019614a29cd3b47, 0x1616d0c81401a1ae6ccde4a665e55c669e601c592795941ac000060641f8ba35f50a080098935fe21406deb01c02c0a2cbbb37682d83053ed0027a906460789b3af50c65a84a4ea1b4286690d49a8701aabe34ec9c14a8b, 0x4831d644a4605a0000300bbd719a39a539b3258d90160000183f2850657ac072cbbb376805814a1542406a4d49d434ba35f646080669960260c02d89353ed017f81e10a4d827a900e60593402d0d604c00006bd742a84937, 0x4ae02e55a53a12be16b2f5a5691d2ad409fb50528b5491551e65b304c413c00006bd742a8480b01a1f83c8135f0b5a9caf5a5691d2ad0d8d52bd27cc402c8f97e4d49b52c9652535aa0b6a0a514bf32c09800bab29a3a488, 0x16036594abc3a94d652e34ae13d2686b49c1ce8c52c6a292128c7695d5069fb324c098aa404f00001af5d0901691d2952aa829443980000c13c05cab4a77ae852dd4a53f6a0a516a94aa454cb5ead083580000d7ac072e3, 0x3da1f400006bd603a0b23401a8f63b2ca4f28941a2f48381e8004ae8d28f43c80000d7ae84d2b5eab592748098c8f83980000d7ae8500b0d61ce95d2c4909465746947a1ac0000b5ba94a354af47c1ac00006bd603a85509, 0xa54d403580e82c8d1240794ad4c1ab87a0fb4c67987e9eab551f08011e8941a2f48381e80049c94698c4780000c0392ba5a9fc200004f39eab551f48891691c3f00000d7ac07234016050069e00fa16d5387d000a64e6227, 0xa9095c6480093d3611f09f00001af5d0909e1cd23b5001d0591a00d6ae1f44009f59429d1da795873d51f49e11e23c00054068bd20e0a700001af5d090e691d6b24e9101f94f34a13e000035eba1213c39a475ac93a8524d, 0x40d0880200048a94e33102000ab138a98094a65732e361cab9369730743d956a66078432b3abd57211d73a344ae868f54723d0aa406af65988ca39b0700ab5679a3d944010fb30200800157a0c1ae000035eb01c98931d1e, 0x9c556299094b9971b0e46889d43d6754ea74e49ea32a11d0b209009084b8288434010002ac4e2a602529955c9b4b983a1ecab53303c21959d5eab908eb9d732e361c0124b2374bc87d281f68e4aa406af62042c9149c9, 0x8fd3112735001d0591a00b0280363589f1932718cad55873951d98744e7816501c1ae011589d7618b4142c4261008cea1c709907d3529fac8a2d93abe0f101c389a52a2d31fa1542f0e75dc99d1410644f800614a6411823, 0x46802c0a00d5aa146440a71900d17a308046071789c755013142a6a3aec314fd64204a2da632757c1e20199c29ee89f815421a0011a22536a68201902000ab1388510a20000301309e1aef5d0aa121cd23ad649a23e9807a, 0x4cc0f08656757aae4238494627850ac1b2720012aa636a04bc004b68e28f84f8008d52bd1f07a0000180984f0d77ae855090e691d6b35049a9383d4c411f4c04fa3f21b39464cd892a8f83580000c04c27a3f0a97ac07416, 0x55c5cc1e10c56e0b1512742bc3d49016f2b60a9422a64d03dd6f84b5fc0f5940f655b59d5eab908e125129c3272bc4085c4b8c03ee42ebb933655fa354369320e50a5ea032899ef018001562710940e81526d55c5cc7b2ad, 0x5f09357acc40a203016c779ea8f80600000c04c27a3f0a97ac0741646802c0a50901a29c640345e8c201181c5e2030e3aa80989a8ebb0c53f5908128b698c9d5f078806670a7ba27e0550060000949c5562f050a9b53303a, 0x3aec316823e884c20ea1c70989a94fb40ac8a2d93abe0f101ca8bf42d10c885b2329a5d22f00400001af5d0aa121ad6e81309e1e84f92f5f09351fcb09ca0329510d1293100600000cb540984f47f7ae855095ba1e84f92f, 0x632aa0262b150ad31a039d348c6d8297a60c6a4063a256414c07800558030060002e44293a09521666d9e80c0000180984fbd603a0b2340160500686b5ba1e84f92f5f00324e46b5aab0e72a3b30e89cf02ca1ae0123bab1, 0xbd603965dd9bb4c2c048675501314f9c74d44951bc16469038ab564516c9d5f07b562a142734c3af3cd1ea799532a16523e632b8e7a25e9d403c0802373c4c4a81a404a64982b6a67acf8bd0708909e82480055818408000, 0xd6cf99e1cd2160be182724e89f58289426e4b1053e605e00134a0012800158a8566871066bc60d60000350d550ac542d0aa128641299267acfa241da390cd1590cd0a4f21bc8be04a001560520a4001348990c20000300d, 0x1e434002af59a2640000603802c2dadd09e1e84f92f5f17ac072cbbb376892a3782c8d20706755013158a8553e139a61bb35f434e3a6aac8a2d93abe0f6d0006b0ba15424048495aa0165406147b3d51f47a1ae096141d4, 0x9b13d0d780f68c0700780055e810a500000d7ac072cbbb3768098040ceaa0262b150aa7e0b23438e9aab228b64eaf83c04e6984951bc0e016c3006b0b09e0516e87a35ed182d81c05e1517945287426411c7747d3d67a02d, 0x4f2d1a542ca0b60716aae30926e42480000d7ae8490d02613c39a475ac938072cbbb37680206755013158a8553f0591a1c74d559145b2757c1e02734c24a8de0700b618035858140a8bca2943a1325281187e9108f653a3e, 0x4b4b3c360e9a612b8dd24860d310bd3d90a2c148495d17ec907480000c03ef5d0921a04c2787348eb592700e597766ed0040ceaa0262b150aa7e0b23438e9aab228b64eaf83c04e6984951bc0e01ac2c058149b13d4d7a3d, 0xa14034ae86c02147aa2ba24901b4389510f32d55936e0d01a0002a8098ac542b4c680a7dd19a8338c15cf17a656c195900c2ba002624d64909583c94c00001af5d0aa1293542b4053e03965dd9bb4864dc9bb9fd51a51d45, 0x6981ecab10d0e691d6b350a549352700f0121251f4959526bd1eb460fd3cc2d81c1d2531ec8512ba1a00825e1aae88389512da010002982da5b4003782ca3c8b68000fef08b280000c8f4e3a6a5501314fd64516c9d5f5eb, 0x67e03c00006bd603a85509016946a0d3f4a498295d205ea9212bb5095d1a6a43324c403c00006bd603809c16468b2eecdda0160528550901a13c0230b4a68dc9286738eaa02626a56275d4fb4050b59145b2757c1e02740e, 0x8da94c07af85acbd695a52a8150528a5f90b32e8fb304ae98aa381300001af580e01604c024668da94c07af85acbd695a52a8150528a5f90b32e8fb304ae98aa380400001af5d0aa1202d2680fa554b17aa52a8297e42ccb, 0x55128c2a2f28743540001309f7ac3e8809dc324000061ab4a9a85eba121243450a1929212b0790f2000035eba12bd695a474aa1e86a8000f493a6c49547c1a000006bd74257c2d65eb4ad23a550f412400006bd603805c66, 0x5e50e8868005ba1cc3980000c35409deb01d0591a2cbbb37680581401aaa1538670b678003ce5938b547480000d7ae8481309e1243450a49a0391a2cbbb3768058141aad413189f0e69483cd306ae200478c926219d1f1aa, 0x21627591bd21a26340049c9cab54bc0005625c0e0c427a4274b800000c04c27a3dbd60391a00401605006ab16184353caca914340b81c1884f484e9720005684e89d0010e9e495d2e0000ad09a2ba000680d16be34000054, 0x2613c3980b1d2c31588d50937ac07234008b2eecdda029424069722e03446852a48e27d2e18e874648aec425a13d51f1cb79a64c0015a4486480023421a706212272f13d433a3e31b2a4c7000550131a02b13887059f442, 0x4465d60002f0000180984f0fb7ac0735782c8d0022cbbb376805814a1223d23a3724a19c98d2a38eaa0261aa4d4ac54fd64516c9d5f10d9528f43f0611a0f24e0c427a42744780000d7ae8489f94629c3f4a747a65400006, 0xb6aac03aca4f20bc00006bd62000984f0fa039ab8d5a121243441646801165dd9bb402c0a00d32a9724008f8eeb2853a3b952b0e4e23724a19c989c7550130d526a56275d4fc26ac80bd4595564efe55f17c0c26361d3b7, 0xbd742a8484949a86405cf59e672ce6b3d2151213a2685643e09e85264832c3094c17ed91b11340c20015952a7243943080000c04c27849bd603a0b234597766ed00b028035ab87d1000bd1f0c99ea9711ecc62e4aa153867, 0x6da3240000638e9a82629fac8a2d93abe680ac424deb01c035680fc0c27299f32c67842ce5ab25007b8cd3239e814ca6b941de4113c2c812f1783e8876da23c0026910e21c002692c21f400006098d007e2d00e6ac5429d7, 0x758fb49a131000782104f4062634002710620c400104186db5fa1551de5a0aa3df262001b2362268410001c74d41314fd64516c9d5f340562cf99633c216ac9401ee3349d191cdd25a53429b941de4113c2c812f1783e887, 0x1205d4b40900001fde0968001149fe16a26c001841c74d41314fd64516c9d5f340046ac5429d749b0591a219192cd0850bd4e89a07c01e27a42d9213667a32dc9c485be9fdce19b624bf89898d4285a1fa0c30fb1708e0a8, 0xac8a2d93abe680ac4344164688f498a3e6a6ce254ca70a88fc1a4018a424092936116554b41612a301c988004e2ab0b0d9540e821a9161000a60b41680009a4b5136000abd348901200014c0901200030c3ff8a44d8b521f, 0x50a35424804597766ed00b02942a8480d9ea8fd859e093816c0e3195868ed651299531dd8f96a6e8340b50009a54a92396a000c67132854325a99199633c4f4948cb174e21af134252000688b96e85a80030838e9a82629f, 0x46802c0a4168b471d350e9098a7eb228b64eaf9a02b150a3540984f092b2eecddaa131711b91c8022a1f6a3f95327235b1f1ae635f51282689a0c6800530634c6800030ea8c680000c3a6f580e610131a002302613c39ab1, 0x75c545fa16847e69654c9c698c7d8c9546c0e149413b4e84ec0030838e9a82629fac8a2d93abe1164d811c16468efc1b15136b01cca80038e9a82629fac8a2d93abe6804949b08ba7edc5a7836564c180603600001af580e, 0x68071d3545a27630c973f44e8484852e1643110b393b00001af580e46802c0a4168b40702d80402613c74b0804623ce3a6a098a7eb228b64eaf9a0073562a15861d71ab42424868597766ed00d31a4949b08b32a55477c07, 0xa43b8003f4098d014f9c74d4ac4eba7424242970b216591107728029859caa05131adb4770004d2634c68002d255477bdf31a0000301309e8f80680bbd74268500e028b2eecdda00812474b0c0e68d20b30804623c9884c, 0x67c0644ac5d31e1c4002993204ec0000601a02ef5d09a140380a2cbbb37680201309e12474b0c0e68d20b30804623c989c74d41314fd64516c9d5f34056275c3424d27661c3ecf37e85f07712e2170059ec008903bd59364, 0x1204949b08b2aa3bcb41612a2f74770002b48a04780000d7ac0730838e9a87484c53f59145b2757cd001181309e1cc05b0c5621260b234008b2eecdda02942a8480d11e4c4b50ee17c1c443b5f64701e2d02021652c9d85b, 0x11e3b8308410820015889d098d0126cf30829d19192121434590b7c1f2145ea14c08200026340562a14eba1921652d9ea681d8e4c7c1965be32c20904082001560410820000323ebd603965dd9bb500406a3d95329c1a452, 0x2623bdb20510a7395591256584293a13d2aa13a093856986bc9880000d7ac072cbbb376a8550901623c9482d9500d0481310012a65383412023c00006324ac44e80d44e44ce3a6a098a7eb228b64eaf839849bd742a8480b, 0x6684293a27f27a215f62fe0620c4002710841080000602613cc9deba1542424a4d05f4c0389921d2ac44e80d44e44c0730838e9a82629fac8a2d93abe68008c39a85016c306a86882c8d0022cbbb37682d81c0833d67a23d, 0x53f59145b2757cac44eacbbb376913c016801ccebd090921a005a3d1dd3d0188ef11e108b0136276b8c16b234ae504bbcee762c907408f00007885b222760013495f26c001f83fc2f81080004c680ac542b640a61095932c, 0x2631380691361071d350e9098a7eb228b64eaf95889d597766ed22780208c39a8561875c6a86800823cb523e0fc3209b1787e0108aac0c09c551a604e00001af5d090fd1dc3f00000d7ac0741646864a2700d22671d3504c, 0x6bc2e80d8004e206c0d80000cbc80484c6803e8e3a6a53f59145b2757c126f580e9528f4e207e67ccb19e13610c42d591ee656da5c60ef0fc0013488610c0000300b0297ac0741646804c27993a1542424a4d05f4c038992, 0x5c60bc000061d37ac07193610131a002305e04c27873562a14ebd0aa1212526c164680110c80b0280369807122689c4e992263138272f21f40243f23e38b3d67a33d67c8f53c831036cd0854a85949d1344761f04d066b24, 0x2277ae85509092934058680e69480db505eb3106a80e82c8d0022cbbb3768b930804671c2626a53f59145b2757d0041782d069148481251df395b205105a000035eb01cb8c16a575ab3a81680000d7ac0700d4ce9e52baca, 0xc2831041000569078310000180984f0e77ae8480b0921a12901b6a091c06a2705b3d51f4771d2c30074164680100a0a705e3201185b038104178005320bc17800468894e19ea8740bc0000602613cc90e956227406a27, 0xc04c27873bd7424058490d09480db5048e27e86d0a49abd6620e9562a15860d501d0591a004597766ed21902803489a2713a64816cf59e68f82882f4ce5e12ba3724a19e7f5448a4131728313fad0084c3b0826383f02d, 0x46e49433cfea894c279c5c098b94189fd0e2145a04432e03f0309cb1a21055a90910e06c0000605a04c278730163a5865eb01c8d00a1728853d56804e0000181680bbd74240984f0921a039a52a14934073570e34c017800, 0x360000300b0297ac072340263a58602f21a1380d8130000181681309e1cef5d0901612434252036d412389fa1b42926af59883a558a856183540741646801165dd9bb48640a00d47d1de54aca47a8ed61ca093895c4030b, 0x92c8fc2080000d7ac0983203742416a47a1abd40b50a0160343d4b295787529acaa829452fccb914cfda124fa720bc000060260c80d816bd742405ad66a14a92725c13f2ad29a524a35041680000d7ae84d2b5babd5272d6, 0x13e97006a3e8eeb291dac394097a7f544562b95429fd61942926b505eb31254a3d0d01cc97d1e4b34c1324e40a20c686804432051afb2332c3345fb7a0ac0e1594270c816ccf104260138002af0700e00030a0700e0004d9, 0x44413c000060260c80b00b92c94e55849bd74252709f4b80351f4775948ed61ca001cb2eecdda4bd3f818d440e605158b0c3fab94270d117cf4ce0bca8765742700000d7ac072cbbb376809c9606405805a5395612684a4e, 0x64971a8016008052f5d0aa120354288e5ca1c46585604eaca138e50c8745be3cf1a2701afbc717009c0030a53209c1380000d42a84a1950a239728cb6f41c400061074188470bf0c400142ac00c40004389c8b6184002af, 0x19ede9e90cd0fc0a8150000949c5562854da9981d2ae2e60f0862b75449d0af0f52405bcad82c054a11532681eeb7c25afe07a5c5592b652617c6993f6c60a8002651f61f8000e50c8df03d00000ca9c2780b0b6aa018813, 0x49a1a1274779531ea8689f5948f497a5c476d4161af59413112f4fea894792c831a609927205109caa153a9661216c27b400c409d37bda75e37c6787a5641581537d04209c0000652cd015450aa1286438a6f7b4ebdeb0df, 0x2906c0b03203742416a4705e94a5589f4aabe286d0a4bc77a5bc3b1ae7d22633d67c8b2241da8acaca1482e0780015394a5504051f8409b20a80000602605819004bd603965dd9bb402c0a50aa120364b25395612439a3e]
private def c_0_4 : List Nat := [0x50a4360dac383a131a003c9fd4792cd3007b0ec248310ad2dc6bc4c459158bd2176924ec500464e445ea22e56ce09c0027108c1180015a23e1580015a474124001fc3e4cf41e80000d7ac072cbbb376809cd946e4960e80b, 0xfef003d0004d25a438800562a14bd2176924ec500464e4d9c8b85f000018098160160c80d82f4a52ad1f02d4aabe2f5d0948e27d2e50a49abd4072cbbb37690c81401a09c2a10147e0a9650345e936578b0c4768dc92840, 0x3af4292aaf849a27d2cd3001ab291dac35eb1f92e0044335128f2e54c80f64dc3b47a124188569e72dc6bc4c0bf159164520e2108ba94f0fc23e020b56981ec12825000abd3488f11e000de23743f010478005301e83f000, 0x3aec30272f253e1511f83404a0f2290710845d4a787e808274ab40004a000031c74d4aa02629fac8a2d93abe0160518604e0260597905406406ef5d0905a91c17a529568fa3b83483603965dd9bb44951bc1d47eac542b40, 0x52c13c1885b53ed00203119e61882485604a001ec92e4ea1580029865c1240026955ecd8200000681001e80000d7ac072cbbb376892a37026058058320360bd294ab01b42416a4747d1dd6523b5860100a1c7550131352b1, 0x68bd17603d3aec30e384c0789a94fc520e2108ba94f0fd0104e95680009400006026058058320360bd294ab01b7ae8482d48e8fa3baca476b0c13af5a149557c24d98827d2e00401cb2eecdda0280942c83d09c9e6502a7, 0x4a57ac070279fc77a1d9f43e6cf81380000d7ac07259a609928f1de8767f0fdb3e04e0000301302c02c1901b05e94a5580dbd742416a4747d1dd6523b5869557c09f4b8010072cbbb37680a23724a0967f25e9401511f82a, 0x360bd294ab082096f580e597766ed12546e0b52aaf8a1291c4fa5ca149357a8040280342a10147e0a81a2f45d80f5654f53aec320e9c70988ed1ea6a53eb0e4dc9f04f148388422ea53c3f40413a55a000270000180581b, 0x5651219e90b38a7d191c431a22e4553ca008000035eb01cb2eecdda026058058320360bd294ab08297a7f03101a0941382a44e051861fd5a110c1e80044e61c92a37612c061103c0002ca7aaca4f20a80000602605805832, 0xc389e40980000d7ac06acb0174268500ebb2052ed0040260c80b01b05a91c17a524ab2ad7c09f4b81051b92504a09c1518744e0f0e3aa80989a958b0c04cb401ea9f681082505640b607161a8b476c9d652be5c71dc94864, 0x360000360fa133d80dd49a9097d2c318a794e5992620360000360fa154267b2604b34f69f53ba7497d26a4f5f0b5a5aa625eacc00d800008aed1c9dc6ba0580060f9540500000600831d18dc292d1acf0242c4aac187c73, 0x40ec81280000c01063a31b8404d2860f5ce0527b509a14b28f00164a606d1d81c5860940980093128126d3a49c9725b0250008ed1f2c393528e4c4a04b807000006c1f42a84cf68db1f17481b6a151d7aa58630cfe9ca4d, 0x6904a1390082580bc00006550ac54284c68075d33af0a154250c8096684293a2682163e19eb24890ac93f8855204dcc2ca847b3d679a3e25c14a5194e0dae3c168000089015404c53f70a0b23418e8c4d81b581809c00121, 0x30a0165402f2ba2181c805000aa026340698cf99633c64242d5919a0329c93a32b4fac781783d05e00002240550ac54284c6803f58f1859500bd95a0307a0e4ae840000abd34839072001562712dc0f40015a05e0bc004a8, 0x80000469690801000007f77a1000000418e8c4ae88689e0f40015a4700b400006026bc2855090120115ddc248095ce3aa80989a958a9f680a16b2025516c9d5f02705ad319f32c678c8485ab23349c93a3234fa1000cb1e, 0x68acbd42ac958f434e3aa80989a97ba9f6815902b28b64eaf830b4304a0f42004284d0a0e884e05e1ad9a1c421438466a7479042c0e00055e880270005507b0f5b3e084001348400800014c0400800030c08d2d21003d175, 0x6809c94810b018cf5594480180000346d8cc0124b2504a69840d81b00004c028b20398940280000c04d7850aa12024020c7462aeee1496164ca8152505949343401c47d3d91da79a753791c9dc1952a52982d58738279a4e, 0x30eac1e8004ca48c8802f0012a05c0bc0100a80000448071d352a8098a7eb228b64eaf813ab150ad31a002567ccb19e321564e4ccd0dd0329f59031e30b2a01781c10c0e40e0002b40700e00013426f130080380015404c, 0xb84aed2bc7282c8d063a3184c0bce883d78c0bc0015a1520f400004b84aed2bc7218f05918a3484c745202a8562a14263403ae0719a10a4e89a0858f867ac90659859500a8e43c687837817bc707a420178005300f41e800, 0x69875c1432430b2a0e433405432ee12bb4ae99e3946d8cc0bdab9d48f8f19298de2f0f1c201fb054002a4a63a8098a76a419d61000000448009c0601c550131a010a4e842d9ea68562a15a61d7050c90c2ca8390cd0150cb, 0x18aa0262b150ad31a01d7b84aed2ba675e11ce3350aa120240e10a4e89a01432430b2a0152f73ee5e273a4105f3993101c0013ae50a4105e000030095e142685473036011200270180715404c6804293a10b67a9a158a85, 0x94f2991f2d59d13b8098130013aa72a6302600003004577708098058cd1b40da3482c9012baa80380252982d5ee13a3e4286ae014002670125e01525f944100048002f099c04ce793a90417ce64c40a80000600806d20027, 0x5ce941a02b16a6ce1eab4618c1ddd4b630ac158002652641580015a23a0bc002b15ce8d1ab0545e404d1ecf59db3ce7382ab9e0bdabc3c0813ae73264054001428568022f85f996080002e55ceb980bc004ed9ce97c15000, 0x5d031c02a31469058642e7584941a02b104e95c1502247e7816845a8db1ce52ace61f195abc4505e0f42b4f10b6906a49f9054001302599b016c0000418f70a0b23146909810a4248071d352a8098a7eb228b64eaf8028c8, 0x562a15a60c700a8c6e123482c32173a50018aed2bb565de1500983947a45a7acf39ce8f96a9f7006cf99633c2167e0cd2740d15013e82f5f01a5c682f0004a8964a605e0000300448071d352a8098a7eb228b64eaf95ddc2, 0x8e72956730f8cb1e4f15dfbc378ef2af907ad4d9c0564c07e2a4b3d67c97d2c44821ecd15934d0bed94458a88c80a8002ac0d417c00285a8150434b651c03898f0560013c42da41a927e41e8000089015404c6800a883027, 0x7000b800004577709740c700a8c51a416190b9d612405500bc1123f5a00a96732d05400003004480aa026340054418e3a6a53f59145b2757cac412abbb84ba0638054628d20b0c85ceb09281d704e0312b82247e7822d46d, 0xa0c6de887035adfc018004e2ab0c2ca69484a02816e0a00014c04a05e0bc000964f8a694daff642d2c852744d042c7c27312ec15a3884096c719a99b05e0015404c680cf59f44821eac93a2680a44ec9713805cc14d61a8, 0xa01063a315777091a41648095c138c8550130062e756275da025050a095a602a8cc1511f8070260e5782ef47a45a852199eb3cd1f2d50071dc1710b3969d19190a2505353f02f1f22f99633c26e8158f2b2334765830cc, 0x4724e456a8646231e0da8953f59145b2757c2a88f34004aaa14290b4e49d19190a29acb19e321564a01c999a1f23759030563c2808b8976cf144231e4317521a84023fc1bde382a00106cd51d187004c0026943001c00006, 0xc0142a003202bd0020342722b54323118f06d44a9fac8a2d93abe47ebc020a509ec6a816c1d09caa0ebd0aa12865a06255777086407106a01e27a3996e7440982a67c4293a01e2770f8b63f22eb0003f09d054000022bb, 0x9c4e456b4004aa255450aa12aec1502e89e7725b81308c42d3a3232145359633c642ac9403933343e46eb2060ac7916897a75144f22d66a09712709f0260015433d67c4293a01e2770f90f43f1fe118005c257677817000, 0x5b0741513915ad0012a8955142a84a1950ca7d3927464642896b2c642b861eab250051cb58537e4e38a79378049f8d802a000abc1502a000c281b82a00001802a3f5e0010018414a13d880af4068151188c78366a816c1d, 0x50c86416aa804b074eb84e0268fa7a4f547a0a80f10b2964ec7633d67cec93419689032d3faa48a062a011a029e031f913732e5b26e0680260000300547e04d1f4f547b3d001841202bd01a0540088c463c1b354bc1284f6, 0x5d0aec1a2e78e6941612f0054b38110376b15251c9dc8b6118002af4020dc000068db199305c25d0aee6cd3536496573ace5840a800006006014020c746215080a3f0820d17a2f04a04e60d8ada1342a7b2855126a94fb40, 0x79f4f87fa600a600252e260106c97848c91abd40400000c0115d91e0271b63300300b526a3a600a40a92860f9f3426852191964e1b3852000ab02285200001063a315768e4ee44f0a0000030138db1980180500831d18dc2, 0x57713c550520a7365ac1b259cb9d6105200001809c6d3f71992fab1668a140280418e94129af7c1eb9c0a4f88f80228523c19a7e4299c885614c00006026c323e2b16691b6330030093652826196e154e89ca17af386f0e0, 0x17a124308c30a40014c1650c2000030138db198018050088c66c82a044b42a48ff886d618647c0a60000305067ae4d5404c680cf88527456275d340f85bec90e3a6a53f59145b2757ca1409c6d8cc00c0280418e8c6e12e8, 0x4a0b097802a59c08968358a928e4ee1fd89518a2dc2731458e06bf72ae07800006550ac59f33467a71d3504c53f59145b2757c04e36c66006014020c7462aeee10500a401c7509189c468170a50a694129ae70291f11e055, 0x6b15251c9dc3fb16e13c498f2589523f763c55c4bc0d8c662c1100000caa15884c68009542a9f3ae71d350460271b63300300a01063a31b84ba15db3d67ce4e243342149fd3a26810a0789d8f85bee717f0980a489573c73, 0xa614c0029714c46d9705300001a36c660b73b82900000c0795404c68042d3a10a658a019e19a56209590ab21bae4d9039c5fac4170b2329aa154f9c74d404e36c66006014020c7463709742bb9b20a8111b25a0b9d612ce, 0xa31d18a255e706c1100000c11809c6d8cc00c0280418e8c55ddc238eaa02626a562a7da0564516c9d5f01e2169d1918224a094d30ae70291f112a3c0aa4b4290be0a71381a80709313ca08aa7620780015a0a614c00235, 0x60115ddc25d0b0883a509572c992cd96b005aa4a604b34d409800008b9d2800364a31d18a40513364a41876030800280000c01063dc25d0aec0280302719a3681e044b9d282c2054b39ac5493b8cbc0180000807944846, 0x268d12b8273c0d5dab0545e40584e1138030f08301e1bc1ecb68222a2014000187c2088002987600780000418f7097381382c8c51a003576ba1611076af0992b8055501314f9c74d4c953807d02c0580026915c05800006, 0xc00e55cb264a01002aca44a8f01a61dc3e14178039c4342a6cac34a72323e0085ea15667a413f31c2a4a59a774e92780500001801cab964c94020c7463709742bb5ce9416110700a71d5404c4d4ac54fb40ac8a2d93abe, 0x9651b51f80500000c0348799b2ae3323f00800003004b84aec01b259652ac02808c3ab29738164a004d13a5701200c0000600a00e55cb264a01063a315777080da3482c9012b9e05500240e2f74a60b42747c850d5c04000, 0x5c67800b0760365f5f8bfe2ec0580029803606c0007f78806c002692cc05800003a4f526a425f3f2c62a0d3f4aad4004a629ad24d20813000b59a825b01200001c8799a6c971ae75ccba1612ce20e60c0400000601a43ccd, 0x9ac06c000035507c42634056321e669c25a09812c85ba835000dc954becf99e1cda4c42e672566474b8730b93c8f280d8005ee7dea081b00000e66c87364b9a0b23429112ce3a6a5501314fd64516c9d5f2b13ae61e109c2, 0x4a3336439b25cd0591a1486af12d542b13aea16a3d404ad491f425992a16cc3c210a80580d81600000e4385438e9a95404c53f59145b2757d334e11b25ce62450c3c03749ea4d484bec62a0d3f3f09559eb3e6a0024e7262, 0x440018529903e07c001032351140f00055e9a50801c00000c03509a14b697a81b00005809a604b34d40b00000601a43ccd36404d30541a8097e935474ad491312f9bcb78d28de102d77e399e202c000018134c15052fd26, 0x550ac54284c680d90168395acac99610a6689d1340d427e118248005306fc230004e21941c8004e2ab03182d0017aee160fc2a71d352a8098a7eb228b64eaf958a853ae1b1f437a6cc3183a941045029d707b04e00132946, 0x64eaf958a85a774ea8e258a9351d304d8670d4c13d240923601a8a50a0d7d8f3348501399f33c3ceb58f205203c0014b8d67a62f5622c61b21385f4d898cbe261a550a4001428d86bec786984e5ac140000db1b54e827000, 0x5f09880d81ea0e93e3450f48f2f16a9cd94ccd0851eb1b02f13a2687965389f8ce68209c00006550131a05ebb84bc2439b22900700ac5830ec9568615c1eba16118359c07924c6d582ce56ab0f84807e329c74d4a7eb228b, 0xc00e84d0a5ae1240000300c020028044b34ee9d25804f4902481ea134297aa4d5ac09c00507a0a93c2480000c00c028084b34ed2c547a394e80205b38e9a95404c53f59145b2757ca1643ccd384d00eb9b25cefa004a5b, 0x4e00003003bd742a848325b606e86ad649c0980000300a01243ccd364b9d731872900200b03c6168dc92b26550b041342265209ea4d483f2c612c53ba721242850849cb66875034b698a8cb314900580001c02b16028000, 0xa608ec3cac39380c800006006aed7c2d65eb4ba8f255a8350132262a8809c00006007336439b20080140b5eb0160997d80f04eb59292f5a5c058000060177aea05414a297e65c8aa8e09e952f504e0000350a660d097c262, 0x95641ef2de34a577ef085300000d26d1948c95a968520000700ac590a0000ee2390926f604849000a64c304900001a5946d47e0f000016065856f5a57b840c80000602d4268500e10095d71abb9fcb291e02701e93655c66, 0x562094132bbb84bfd90c6030842a04a744d06d0dc94974a15416943a7416c000187c81540000300c61d138160640995da393b8140f134e551258d92e7b84ba1612d95f2d682950f49d4ea9ad1c48e14c04b5ba0414c00006, 0x1801a2702c0c8132bb69caa0262b150a61d4fa393b92581e1fd846125a600c364b9ee12e8584d6c83cab6b0075a00530b6185afb1e7641393f0e2292188a1144a6946e8ca560a60014c22a0c40015889303218400069, 0xa1d4b92305b0000180198744e058190265768e4ee05069caa02629f92c0f0fec230926c973dc25d0b09ad907956d60e12b168009429cfaa6550126a609794396aa4f8f11ba5351b0a896d2441e66052a304ec0327359a053, 0xb84ba16135b20f2adac34004a14029af85ad4e42da54a5c1a12a861a6abfd90c6030842a04a744d06d0dc94329215406000006a15afb1e7649f8329421c45243106800036427535a38be28ba550ca00001d32a813e927a55, 0x82c8d0539e983c0e10c87d10edbdbd181196c90190004d2abcdc0260000181900ca134280d80c00000d6d81ba1ab592724da7406c0000600689c0b03204caeda72a8098ac54298753e8e4ee4960787f611849698030d92e7, 0x688957a0265501314fc1646901e0199c07800001806018bc26381601c95e7f2e357609c07cab1014268524da611983c978068bc512af404caa0ebb5050b4fe95256a3c992a33e89ca530289c74d41314fd64516c9d5f031, 0x5e8098e3a6a5501314fd64516c9d5f2f16800960b1020628d0539e983c13c11ce50220f03c15506d170204f547a3259a10a0c22562a98f0460000300301931c0b2f001c95d71abb04f3f807cab1014268524da611983c978, 0x50b3969f873016865a852a1a05312b051a3c992805467d00c81189d06cde81e0cd278ec8190005300f01e000030eb41e0002b44501b00000c00c064c702cbc0072575c6aec13cfe01f2ac40509a14936984660f25e01a225, 0x461f443b6f6f460465b240180000300350abc2855094322741b37a0783349e3b206c0000300302c03263af001c95d71abb04f3f807cab1014268524da611983c97844a0c41a2f482c8d0539e983c0e0132a8098d01789d7, 0x6058062f098f4268500e1008651a4164aeb8d5dcfe04e02c1880f49b2ae335300e61e69f9789ca8941a2f15e829d428263d271d5404c83c9a8eba9f6800e2b228b64eaf8192f548f3468f50da021453251fa88341f4036, 0x5c6aee7f01159402d30a3724a19e55c668b8aa026073128ac5a04520a8574132799a63401393c27a9d01300053009c13800030ea0138002b44441300000c0300b50901c06d2bb0b5760441180001805b0ae0f4bc03c00006, 0x9620380000b01a030000060060580600fa1203a850230368d20b0264ae44d71abb9fc045652230169851b9250cf14a55c665501304c873562d013c89d9a63401e13c27a9d00580000c00c0780ea120300b0230368d20b257, 0x280392f4cd61e010c1ca500a0201eb262908dc92c225a0a59a03388e601c0dc58046fadf502200e0013292322a08c0026941a06c0000b02c058005c29820580000b0280500000bc4a0440000b64a03c0000b01c03800615, 0x196c78cb01a04e001328fe04c000030030220380580f02c0500625e00860e528050113358783d8e6c98a412546f08968296680ce003c5c234885f6c58036089f60070009a5058220009949d01b0000180601101e00c05816, 0x34eae02431d050c6d398835fc12d6f9b707cb48952835ccb8d18b0e23011d6acf0402589fa9691def9df4a130620000300c0060440701401603d0ca5e00860e528050113358783d00f1e553ab16a665232c7353813013362, 0x5ab899732e388a414f81db063084092189710d0c2a13a1917cd605a2706441238304800156271530a64256185cea1c26325398034c495945311482b39c4cac44104d3302cd512c60562bd7f8985a63cecad55aa954c8c8f6, 0x5be6dc1f2d22540908d0a637ed8052044a32090002985329c4252ac50e56426ab11043ceca84caab552a99191ec69ccc0b3544b18158af5fe2615c04863a0a18da73106bf825adf36e0f9692d3c30b9c06989452c94e6339, 0x37ed80518435ac0ac00299094ab14c27101a4611883b1e6a1cacab11056542604daab552a99191ec6615c0b354412192e18c358719cac3476b9d71ae65d0b0967317c4cb18d382b15ec758daff05026139ad317420d7f04b, 0x9e0c5f13024034204582c451a4498e28f6002e8418974fabf425ae00585c41fad32540ae229f03ec194189411defd4b142143108e1b045158d84120005301295627137ed80510a3714b5a968630c146418800530ab08d0a6, 0xa0218783d8e6c98a423726aa702602757073ce90eb048fd9fa17b04e000252984e2a655600d231861739894620ec79a872b2ac441595098136aad54aa64647b2293302cd5132539986b0e3395868ed71ae65d0b09672d5, 0x3560c6050310009a4b20310009947882c0000300880b01e0380a0034bd33403c7954eac4129d700860e52805010c3c1e9632769d0853215c25881580000c0440780e0060580580c02897a668078f2a9d682b13ae010c1ca5, 0x61e0f403c7954eac5a9ad08e6c98a423705c8846144004ed01430310561c5fb3ba2fc79dfb82e00003c060030220180701402c978c1c734420b88d4cd00f1e553ad05620119314824a8dd4fb4050c0adfb1562fc0b1f03fd, 0x26afd8bd97e7fcfe8bc8310000300181101603c070144bc010c1ca500a02266b0f07a01e3caa7562d4d683262908dda0286056fd8bf3f77760c4158002b42ac1880000c00c0880b01e0300b00e0289780218394a014044cd, 0x94a014044cd61e0f403c7954eac5a9ad03ae65232c7364c5211ba1905d114f382b53809d5c4400460c475b62196c78cb01a0340000301101e00c0600e0280592f00464d33403c7954eb40a41838e67740280846f114f382b, 0x96609e87031098079a002b4b2ce084549a90c58363660340000e02e02b090188005327541700002c0300701401600d2f4cd672b540d4b300a02002303582922925194b693e9c827000018060030220380a00b01e97802183, 0x61e0f403c7954eac5a9c656800ad9c1086cc09c0000e02803c0601100c00d2f1838e60119312546e0c40f01e0000180601101c0500580301e9780218394a014044cd61e0f403c7954eac5a99948cace56ac7364c4951b81a, 0x7d009c9aa9c5700ac759766cc3c8a736b4f06785d8070000300181101603c0701404e4d52f0043072940280899ac3c1e8078f2a9d58b535a11959314846efd9b797e056000060030220380a00b01e9780218394a014044cd, 0x220380a0030160692f4cd672b54c1ca561e020028045b32cc19a413f35252c81e00f4140380001e0440180b0180500725e00a020024cd61e60e5281a5b2ce56acb3066904fcd490020f403c7954eac5a99d73291947a06c, 0x1cb080f0000180597401e00001c0346d0340000180c00a03c0b00e3061052b8070000380780c0160440a01600697a6680400a60c0433961f29581ad45aa06803e2bc54904fcd494b34ea8e01ea0b43c04a4700a0000780c, 0xc0440b0050060a92b80430602130473a829252fd07a4d51d3602ba480100000c01e0440280300c010c1a608e7506a01e24be98a932f94a3796efde3bc20ac0000f04e0440280c0544041500001c05801b0e04e0000f014, 0xa835019c251bbf786f1de55f298834d2446231d202703d0aa2b246550cd4d6828b64eaf83b8ce68cd95ea9060540000881e00a0180700c8cc011670133b88e639af029007632808846aa0fe8120009a4090080000380780c, 0x17436871377062000034ca3b88e636ad538eaa02626a3fab414fc23ac80de3ca8b64eaf8508760ef03e069bd6986918db052f4c1a309a973905c1580000c52006b255ceb8d732d16070592bb57077526a3a9f680965304d8, 0x380b80ac2506400016a850d20c58f0e01b02f5bf03400001816a8549e944f15dfbc378ef2af95e108e3283288675a2082e9f41a418b1e1c03605eb7e064001429cf3b71040acfa062c78700bd188f38190000d20b58ce26, 0x67008545b2757c1dc6740f6ca67c0db81042000032855c729961b255618711dc6d5ceb9806ae8584b3a331f98e6bc0f14850554d5305493b88e63853ba7493d28ddfbc378ef2af929000a53d234aab5815a120640741a4fa, 0x5618711dc6d5ceb9806ae8584b3a331f98e6bc0f14850554d5305493b88e63853ba7493d28ddfbc378ef2af929000a53a850640252accca38d4d188c7484d162db2f9f51941bc7938eaa0260694d47f56834c53ed0221d64, 0x6bec8dd79a705224c1b0004d284c1a000074ac45087654f16e3c83200001971ae75cc035742c294cb0d92ab0c388ed674668db1cd781e23f321415148a6a982a4a393b80841d2b11421d953c5b8f2084000065c729961b25, 0x7ac4840b81700005d088170005680b817000bc01908e550a9e3c80803aa59a028518e0d011076a5d4662c82306cb58168da0635001c3b228e4b5f501d0003805e8fd6fc69c2f8380002395429653ec442434054ea146988c, 0x88af5461022000bc019285550a9d4b47953ed018884803b16c508171fa24d91baf34e0a41117a03a000ad02204400156022044000240b115e24d59bf851cb15fd922050d2d3983e24c088002a852ca7d88b40626a9dd93b5, 0x76a448a68d91022241330073825d700282c4fdcbf17d0523847154004c0014c0290520003fbc505200138aac2e20a00004a248098002f0290b9c700bd18808a219cf3b6f38110005e052173ae631275a2082605c749d4905, 0xc4ca145d2f0290c6573ae651273ced9003114ba8cc411a608c0aa215ac0b418d401c2ddc2e0287ab115a991c96cea462828000164c6385050000031522a6bc1682854a278aefde1bc77957c9485ceb8d7329f098089afb1e, 0xc548a9abe64ea2d61b255618711dc735e0b4142c6d5c6b9d7300d5d0b09672598cc944f15dfbc378ef2af92915901135f63cec8890d905110d189d6a5d466208d33a4b5812031680d32a01472969f8708624e451012000, 0x67c608010005e052171a393b80c973ae6044cbce79006bf0aa208181b2098118151deea41482c0300002562e04c0000c3e3030000032c364aac30e23b8cd1cd71ae75cc035742c259c5495f15364ea2c1356462209012000, 0x584b3a369f990a946399e2bbf786f1de55f2bc01547029000b134a7042966a4a393b80c94281d3ae7f56842306f1e41215c1421d8670c155b10c3bc0d37a6d03e01838e1313534c81e55cd2150636c14bd30610a1c19a3b8, 0x1c40c4c05391b2ddc1cab2224160ae37255a0600e8758b302e3c888372e803907460c0840012313c074002691140600000602203239af02912916aa85328439588085500340000694cb0d92ab0c388ee332e35ceb9806ae8, 0x3c0140300e01e030348128cc011670133b88e639af0290d7d8f3b276a388c00d96fc0e5591120b0571bcaad0300743ac598171e43e2a73fab419a3d384acb0e782200002c0880e02803c34af0290c3c600b66bec79d93b5, 0x2a4af8a9b275160640ec413ad10c801db08cf542c820000058061d239ef480e8000995914f81900003c072f054eb40101dc4725700c01d55a24a1287527d02cde87c032f4d909d0030000028030180503104603606c00011, 0x1c05801c66008b3809a574ad46528c733c577ef0de3bcabe4348120443906e37e072ac82c379036080a11434e80800034073e0c0100200000440f00500c0380780c02800c0b466008b3809a574731cd7814854e7f568018, 0x290c3c7a4a59480841053905a0c58f3244f06587237e0445d1542a752c0e937b9f55cad90947953e0d45287854a9edc9c2380e561701841ea2d170a74300080002b150a75e9dd391b236991b244f03e01100002207802806, 0x472bc0a430f9494d6a02560d3465984ca0051c0068209fb4125785049f1e69caa705a0c55882263cd4dbf0e40400000581103c0140300301c03c0b00d8cc011670134ae95a8ca518e678aefde1bc77957c8690247711caf0, 0x4e8b84c002200004407805006bc0a4256a64084281948f2a9d588221b0d7d8f06504600002cfa04291af38210000167d50e4900840000e02c0780300302202c0280f8ccb3928c733c577ef0de3bcabe40900402695dac1dc, 0x160440f006006038078168ccb3928c733c577ef0de3bcabe52b9dc472bc0a430f0474ba8ccca4aa0356b0da63cc913c1961b94ec110d9550a9d4b03a4dee7d572b64251e54f83514a1e152a7b72708e039585c06107c0b4, 0x5a091afb1e17438dba37704608c0000b022038078143b88e4a430f180df011b7e1c00e937b9f55cac4ae08b150ebd542a755a38e0a2128f21ed922b64f708e042a5726560c22e01f02d13a2e13000900005c0baac811800, 0x1e8098142a21e09a01502c7123b4160005300b0160000fef0c1600094b2909502a000a6142028000a6153026000ab0330240000380b01103c01801c6659c946399e2bbf786f1de55f295d780f494b2929751999495406ad6, 0x4aa0a00004a6ec0a00000504c0a142aa21e09bd573b24d00a41b17f506098002984d60d8000111e817c122b24ee0b01a37c6e802816000016046522d594a2d98f8ba014004cb0b701400016839a720d00001601c04401941, 0xa6406c134733c577ef0de3bcabe4091dc472bc0a40286f80b41a2d6a72ac92a85ba380700a8508f2a9cfead084a0742132c7aa7dc0e8000160440f00601f199674733c577ef0de3bcabe57830f1e8028143746a60b6662d6, 0x472bc0a40234ac028108508f2a9d588e01c2d7c050000220780300e02c0163300459c04d2ba56a64946399e2bbf786f1de55f20487a01b0580980e85e5ac0b5bf3770140280001103c0380b00600a00c07c66008b3809a57, 0x50a0092b0d4a64085afb1e038054280e117434a3cad654e0b4feb346ef0941201f05c1315a29f1822843b0776e70343e002000044058056600080100000a0380881e00c03c1046659c946399e2bbf786f1de5024010099dc, 0x94a8c0e80002c0300280e66895e9a35a3b88e42633e568a7da010b1421d83ba72501034341bd0140000581103c0580300501e03007466008b3809a573b88e639af0290c3cf10f494b29128ddfbc378ef2af904008805032, 0x296509393902800500001600a03c07014018a146a31e1a4b59afa57a68d6a9d5320d2ddc320105649dc0501d04020444b1d638a54109a636c6cdd1c153726260c00a000ab021821000015d9285680d30a58684e408000299, 0xa0380880f018520ee239064a16a0b0f1a8d7d8f0e1174029538178f22843b45b0140000280e02ca146a31e1a4b59d935f4af4d2a0b5a0140b5bb85f5649dc0a3405380800500001e2058eb1c34c6d8d9ba20400000792d, 0x292e2c0b80003c02c030160060440780c04e03802a57a69505ad1dc4731cd7814861eb387a4a5949198192850154ba8cb30994955290018e0b5815a4f05a8480a4fa0d20c58f196180385bf00a0000700a82e84a0500000b, 0x256061af36004400400265266088002a7098081a02b11c65340d8ec284084002a7562d00129d763c6587c99929a0bc1000000c02c0882d01b1cd7830f1e929233069062c799227832c301bf0e14dee7d572a510aa4015144, 0x300000580e03c0180181100a03c0b0128ccb38020134aed60ee2398e6bc0a430f1e92965252ea32cc2652550031c006ad649e0b40bcfa0380542847954eac4fe81484a71c2601903e9a945b2757c0805d0216bec8ccf0c0]
private def c_0_5 : List Nat := [0x4faa4041810000078088060160580780e00aa152bd34a82d68ee2398e6bc187ace6bec8c5e8184240527e2480673e92a0e25ac06c0bd3a286515a019e06005c0001e02201807c735e0b395404c5a0d0085b3d67c7acf2bd2, 0xa0180701601ea163300459c04d2bd34a82d68091dc4731cd781481e9296520ba02e38c0d8220201423caa70427f40a017000058070052834d27e2480673e834a546eeb5816810a741915905770ee3c93a72286515a029c, 0x55cac5d7aa88288480a4fc4900cc0681817438c0d822020004000037acc913daa52b02147c2904e8508a00460300000f00500c0380b466008b3809a57a69505ad01763cc913c19611c3f4eb8210403e00eab802e0000881e, 0x2905715687880eaa00426f73eebe0a3d655cc3d240339f40352a2d609cc915b27b54ae4cac1845c03e05a2745c2600040000220780300e00a05a3300459c04d2b802a69505ad0126b07711c8f494b2923980a00205d37b9f, 0x3c0180701600a00e3300459c04d2b802a68004042851b0d7d8f0650020000880602c038028034af4d1ad1dc4731cd37b9f562f59542120293f0045199943700680800002c0600f0220180b0050740d452c735e0ac553c79, 0x5f0d692dd19a649580400002c0392bc854838a8012d95f0d6b15b320a40080000300b4be96a624ab5000100002202c0701603c018018058ccb38020134aed6239af061f29400d2da5f21520b309689196ca554a950000800, 0x6d8da0bb00200002c0701603c0180180502203e332ce00804d2bb583b88e639af0290c3e522d55a83d2528010d800804262a6550004a5b4ab4e69705b0bc140ca47954e7f40a04c0402e8690e76ea0040001601c00c02a57, 0x6f34e55f10618c109ea80200002c0f00601c0440180501e032522d4002b71a80128cc011670133b88e639af0290c3c7a4a5a8095697486998179234ad9f40342847954eac4eb9fd6a6050e384c4d4d0010338174349b186e, 0xbc200c0000b03c0180700302203c02816948b5000adc6a004a3300459c04d2b9dc4731cd7814861e00834a54a5d4652aa47a6b3f65781c02a140ca47954eac4fead06a6052129c70980640fa6a68008145b381c40c593856, 0x381a002004000060220780581600a038024668e729252ace5e07896a2d5026c3d2bb58002b70012f85f2d6af2de300694642a416658a82962b002000035df]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5
private theorem chk_0 : checkSymLeaf 1581345 105120 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 2286 89 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 105120 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
